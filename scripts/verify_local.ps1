<#
.SYNOPSIS
Local verification suite for Forkline (replaces GitHub Actions CI).
Runs zero-warning Rust tests, release CLI+VPI build, parallel clean-room corpus,
Python VPI E2E, and optional local external oracles (Questa/NVC/GHDL + VCD, Z3 + cvc5, fst2vcd) when installed.
#>
[CmdletBinding()]
param(
    [switch]$SkipRelease,
    [switch]$SkipCargo
)

$ErrorActionPreference = "Stop"
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
Push-Location $RepoRoot

try {
    $env:RUSTFLAGS = "-D warnings"

    if (-not $SkipCargo) {
        Write-Host "=== [1/6] Workspace Clippy Lint Gate (-D warnings) ===" -ForegroundColor Cyan
        cargo clippy --workspace --all-targets --quiet -- -D warnings
        if ($LASTEXITCODE -ne 0) { throw "cargo clippy failed (exit $LASTEXITCODE)" }

        Write-Host "=== [2/6] Workspace & Clean-Room Corpus Tests (RUSTFLAGS=-D warnings) ===" -ForegroundColor Cyan
        cargo test --workspace --quiet
        if ($LASTEXITCODE -ne 0) { throw "cargo test failed (exit $LASTEXITCODE)" }
    }

    if (-not $SkipRelease) {
        Write-Host "=== [3/6] Release Build (forkline CLI + forkline_vpi) ===" -ForegroundColor Cyan
        cargo build --release -p forkline-cli -p forkline-cocotb --quiet
        if ($LASTEXITCODE -ne 0) { throw "cargo build --release failed (exit $LASTEXITCODE)" }
    }

    $ForklineBin = if (Test-Path "target\release\forkline.exe") {
        "target\release\forkline.exe"
    } else {
        "target\debug\forkline.exe"
    }

    # Auto-discover local Z3 / cvc5 solver binaries early (FORKLINE_SOLVER_DIR first, then WinGet)
    $solverDirs = @()
    if ($env:FORKLINE_SOLVER_DIR) {
        foreach ($d in ($env:FORKLINE_SOLVER_DIR -split ";")) {
            if ($d -and (Test-Path $d)) { $solverDirs += $d }
        }
    }
    if (-not (Get-Command z3 -ErrorAction SilentlyContinue) -and $env:LOCALAPPDATA) {
        $z3Cand = Get-ChildItem -Path "$env:LOCALAPPDATA\Microsoft\WinGet\Packages\Microsoft.Z3*" -Recurse -Filter "z3.exe" -ErrorAction SilentlyContinue | Select-Object -First 1
        if ($z3Cand) { $solverDirs += $z3Cand.DirectoryName }
    }
    if (-not (Get-Command cvc5 -ErrorAction SilentlyContinue) -and $env:LOCALAPPDATA) {
        $cvc5Cand = Get-ChildItem -Path "$env:LOCALAPPDATA\Microsoft\WinGet\Packages\*cvc5*" -Recurse -Filter "cvc5.exe" -ErrorAction SilentlyContinue | Select-Object -First 1
        if ($cvc5Cand) { $solverDirs += $cvc5Cand.DirectoryName }
    }
    if ($solverDirs.Count -gt 0) {
        $env:PATH = (($solverDirs | Select-Object -Unique) -join ";") + ";" + $env:PATH
    }

    Write-Host "=== [4/6] Parallel Clean-Room Corpus (FORKLINE_VERIFY_VM=1) & TVR v3 ===" -ForegroundColor Cyan
    $env:FORKLINE_VERIFY_VM = "1"
    try {
        & $ForklineBin test -j 4 --stop 1ms corpus
        if ($LASTEXITCODE -ne 0) { throw "forkline test corpus (VERIFY_VM=1) failed (exit $LASTEXITCODE)" }
    } finally {
        Remove-Item Env:FORKLINE_VERIFY_VM -ErrorAction SilentlyContinue
    }
    & $ForklineBin tvr --corpus corpus
    if ($LASTEXITCODE -ne 0) { throw "forkline tvr failed (exit $LASTEXITCODE)" }

    Write-Host "=== [5/6] Python Dual-TB E2E (VPI + Custom TB SDK + Real Async cocotb) ===" -ForegroundColor Cyan
    $PyCmd = $null
    $pyCandidates = @()
    $localPy = Get-Item -Path "$env:LOCALAPPDATA\Programs\Python\Python*\python.exe" -ErrorAction SilentlyContinue | Sort-Object FullName -Descending
    foreach ($lp in $localPy) { $pyCandidates += $lp.FullName }
    $pyCandidates += @("py", "python3", "python")
    foreach ($cand in $pyCandidates) {
        if ((Test-Path -LiteralPath $cand) -or (Get-Command $cand -ErrorAction SilentlyContinue)) {
            $prevEap = $ErrorActionPreference
            $ErrorActionPreference = "Continue"
            $ok = $false
            try {
                & $cand -c "import sys" >$null 2>$null
                $ok = ($LASTEXITCODE -eq 0)
            } catch {
                $ok = $false
            } finally {
                $ErrorActionPreference = $prevEap
            }
            if ($ok) {
                $PyCmd = $cand
                break
            }
        }
    }
    if ($PyCmd) {
        & $PyCmd corpus\10_cocotb_spi_dut\test_spi_vpi.py
        if ($LASTEXITCODE -ne 0) { throw "Python VPI E2E failed (exit $LASTEXITCODE)" }
        & $PyCmd corpus\10_cocotb_spi_dut\test_spi_custom_tb.py
        if ($LASTEXITCODE -ne 0) { throw "Python Custom TB SDK E2E failed (exit $LASTEXITCODE)" }
        $prevEap = $ErrorActionPreference
        $ErrorActionPreference = "Continue"
        & $PyCmd -c "import cocotb" >$null 2>$null
        $hasCocotb = ($LASTEXITCODE -eq 0)
        $ErrorActionPreference = $prevEap
        if ($hasCocotb) {
            & $PyCmd corpus\10_cocotb_spi_dut\test_spi_cocotb.py
            if ($LASTEXITCODE -ne 0) { throw "Real async cocotb E2E failed (exit $LASTEXITCODE)" }
        } else {
            Write-Host "  [SKIP] cocotb Python package not installed locally" -ForegroundColor Yellow
        }
    } else {
        Write-Host "  [SKIP] No Python interpreter found on PATH" -ForegroundColor Yellow
    }

    Write-Host "=== [6/6] Optional Local External Oracles (4-Way Diff + VCD / Z3+cvc5 / fst2vcd) ===" -ForegroundColor Cyan
    if ($PyCmd -and (Test-Path "scripts\diff_oracle.py")) {
        & $PyCmd -u scripts\diff_oracle.py --forkline $ForklineBin --corpus --negative --smith 15 --vcd --jobs 4
        if ($LASTEXITCODE -ne 0) { throw "4-way differential oracle failed (exit $LASTEXITCODE)" }
    } elseif (Get-Command ghdl -ErrorAction SilentlyContinue) {
        $workDir = Join-Path ([System.IO.Path]::GetTempPath()) "forkline_ghdl_oracle"
        New-Item -ItemType Directory -Force -Path $workDir | Out-Null
        Push-Location $workDir
        try {
            $benches = @(
                @("01_alu_pkg_chain\tb_cr01_alu_pkg_chain.vhd", "tb_cr01_alu_pkg_chain"),
                @("02_tristate_i2c_bus\tb_cr02_tristate_i2c_bus.vhd", "tb_cr02_tristate_i2c_bus"),
                @("03_uart_tx_rx\tb_cr03_uart_tx_rx.vhd", "tb_cr03_uart_tx_rx"),
                @("04_async_fifo_bram\tb_cr04_async_fifo_bram.vhd", "tb_cr04_async_fifo_bram"),
                @("05_parity_pipe_fi\tb_cr05_parity_pipe_fi.vhd", "tb_cr05_parity_pipe_fi"),
                @("06_psl_arbiter\tb_cr06_psl_arbiter.vhd", "tb_cr06_psl_arbiter"),
                @("07_formal_cov_hole\tb_cr07_formal_cov_hole.vhd", "tb_cr07_formal_cov_hole"),
                @("10_cocotb_spi_dut\tb_cr10_spi_ctrl.vhd", "tb_cr10_spi_ctrl")
            )
            foreach ($b in $benches) {
                Remove-Item -Force work-obj08.cf -ErrorAction SilentlyContinue
                ghdl -a --std=08 (Join-Path $RepoRoot "corpus\$($b[0])")
                if ($LASTEXITCODE -ne 0) { throw "ghdl -a failed on $($b[1])" }
                ghdl -e --std=08 $b[1]
                if ($LASTEXITCODE -ne 0) { throw "ghdl -e failed on $($b[1])" }
                ghdl -r --std=08 $b[1] --stop-time=1ms --assert-level=error
                if ($LASTEXITCODE -ne 0) { throw "ghdl -r failed on $($b[1])" }
            }
            Write-Host "  [PASS] GHDL differential oracle (8/8 clean-room benches)" -ForegroundColor Green
        } finally {
            Pop-Location
        }
    } else {
        Write-Host "  [SKIP] ghdl not installed locally" -ForegroundColor Yellow
    }

    $availSolvers = @()
    foreach ($s in @("z3", "cvc5")) {
        if (Get-Command $s -ErrorAction SilentlyContinue) { $availSolvers += $s }
    }
    if ($availSolvers.Count -gt 0) {
        $solverResults = @{}
        foreach ($s in $availSolvers) {
            $rOk = (& $ForklineBin formal --top cr06_psl_arbiter --cycles 5 --psl --solve $s --verify-witness --json corpus\06_psl_arbiter | ConvertFrom-Json)
            if ($LASTEXITCODE -ne 0 -or $rOk.solver_status -ne "unsat") { throw "$s expected unsat on cr06_psl_arbiter, got $($rOk.solver_status)" }
            $rBug = (& $ForklineBin formal --top cr06_psl_arbiter -gG_BUG=true --cycles 4 --psl --solve $s --verify-witness --json corpus\06_psl_arbiter | ConvertFrom-Json)
            if ($LASTEXITCODE -ne 0 -or $rBug.solver_status -ne "sat" -or -not $rBug.witness_verified) { throw "$s expected sat+verified witness on buggy cr06_psl_arbiter, got status=$($rBug.solver_status) verified=$($rBug.witness_verified)" }
            $rReach = (& $ForklineBin formal --top cr07_formal_lock --cycles 6 --target r_state=ST_UNLOCKED --solve $s --verify-witness --json corpus\07_formal_cov_hole | ConvertFrom-Json)
            if ($LASTEXITCODE -ne 0 -or $rReach.solver_status -ne "sat" -or -not $rReach.witness_verified) { throw "$s expected sat+verified witness on ST_UNLOCKED, got status=$($rReach.solver_status) verified=$($rReach.witness_verified)" }
            $rDead = (& $ForklineBin formal --top cr07_formal_lock --cycles 6 --target r_state=ST_DEAD --solve $s --verify-witness --json corpus\07_formal_cov_hole | ConvertFrom-Json)
            if ($LASTEXITCODE -ne 0 -or $rDead.solver_status -ne "unsat") { throw "$s expected unsat on ST_DEAD, got $($rDead.solver_status)" }
            $solverResults[$s] = "$($rOk.solver_status)/$($rBug.solver_status)/$($rReach.solver_status)/$($rDead.solver_status)"
        }
        $uniqueVerdicts = ($solverResults.Values | Select-Object -Unique)
        if ($uniqueVerdicts.Count -ne 1) { throw "Dual-solver disagreement: $($solverResults | ConvertTo-Json -Compress)" }
        Write-Host "  [PASS] Formal SMT oracle + closed-loop --verify-witness ($($availSolvers -join ' == '): 4/4 proofs & replayed witnesses)" -ForegroundColor Green
    } else {
        Write-Host "  [SKIP] neither z3 nor cvc5 installed locally" -ForegroundColor Yellow
    }

    if (Get-Command fst2vcd -ErrorAction SilentlyContinue) {
        $tmpFst = Join-Path ([System.IO.Path]::GetTempPath()) "forkline_cr03.fst"
        $tmpVcd = Join-Path ([System.IO.Path]::GetTempPath()) "forkline_cr03.vcd"
        & $ForklineBin sim --top tb_cr03_uart_tx_rx --stop 600ns --wave $tmpFst corpus\03_uart_tx_rx | Out-Null
        fst2vcd $tmpFst -o $tmpVcd
        if ($LASTEXITCODE -ne 0 -or -not (Test-Path $tmpVcd) -or -not (Select-String -Path $tmpVcd -Pattern 'r_tx_st' -Quiet)) {
            throw "fst2vcd validation failed on $tmpFst"
        }
        Remove-Item -Force $tmpFst, $tmpVcd -ErrorAction SilentlyContinue
        Write-Host "  [PASS] fst2vcd waveform oracle" -ForegroundColor Green
    } else {
        Write-Host "  [SKIP] fst2vcd not installed locally" -ForegroundColor Yellow
    }

    Write-Host "ALL LOCAL CHECKS PASSED." -ForegroundColor Green
} finally {
    Pop-Location
}
