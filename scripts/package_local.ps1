<#
.SYNOPSIS
Local release packager for Forkline (zero GitHub Actions CI required).
Builds release `forkline.exe` + `forkline_vpi.dll`, bundles the dual-TB Python SDK,
generates an auditable Tool Verification Report (`tvr.json` + `tvr.html`), and
writes `SHA256SUMS.txt` under `dist/forkline-<ver>-windows-<arch>/`.
#>
[CmdletBinding()]
param(
    [switch]$SkipBuild
)

$ErrorActionPreference = "Stop"
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
Push-Location $RepoRoot

try {
    $env:RUSTFLAGS = "-D warnings"

    # Extract workspace version from Cargo.toml
    $cargoToml = Get-Content (Join-Path $RepoRoot "Cargo.toml") -Raw
    $verMatch = [regex]::Match($cargoToml, 'version\s*=\s*"([^"]+)"')
    $Version = if ($verMatch.Success) { $verMatch.Groups[1].Value } else { "0.1.0" }
    $Arch = if ($env:PROCESSOR_ARCHITECTURE) { $env:PROCESSOR_ARCHITECTURE.ToLowerInvariant() } else { "x86_64" }
    if ($Arch -eq "amd64") { $Arch = "x86_64" }

    if (-not $SkipBuild) {
        Write-Host "=== [1/4] Release Build (forkline CLI + forkline_vpi) ===" -ForegroundColor Cyan
        cargo build --release -p forkline-cli -p forkline-cocotb --quiet
        if ($LASTEXITCODE -ne 0) { throw "cargo build --release failed (exit $LASTEXITCODE)" }
    }

    $BundleName = "forkline-$Version-windows-$Arch"
    $DistDir = Join-Path $RepoRoot "dist"
    $BundleDir = Join-Path $DistDir $BundleName

    Write-Host "=== [2/4] Assembling Bundle ($BundleDir) ===" -ForegroundColor Cyan
    if (Test-Path $BundleDir) { Remove-Item -Recurse -Force $BundleDir }
    New-Item -ItemType Directory -Force -Path (Join-Path $BundleDir "bin") | Out-Null
    New-Item -ItemType Directory -Force -Path (Join-Path $BundleDir "lib") | Out-Null
    New-Item -ItemType Directory -Force -Path (Join-Path $BundleDir "docs") | Out-Null

    Copy-Item (Join-Path $RepoRoot "target\release\forkline.exe") (Join-Path $BundleDir "bin\forkline.exe")
    Copy-Item (Join-Path $RepoRoot "target\release\forkline_vpi.dll") (Join-Path $BundleDir "lib\forkline_vpi.dll")
    Copy-Item (Join-Path $RepoRoot "pyproject.toml") (Join-Path $BundleDir "pyproject.toml")
    if (Test-Path (Join-Path $RepoRoot "LICENSE")) {
        Copy-Item (Join-Path $RepoRoot "LICENSE") (Join-Path $BundleDir "LICENSE")
    }
    Copy-Item (Join-Path $RepoRoot "README.md") (Join-Path $BundleDir "README.md")
    Copy-Item (Join-Path $RepoRoot "docs\ROADMAP.md") (Join-Path $BundleDir "docs\ROADMAP.md")
    Copy-Item -Recurse (Join-Path $RepoRoot "python") (Join-Path $BundleDir "python")
    # Strip any __pycache__ from staged python tree
    Get-ChildItem -Path (Join-Path $BundleDir "python") -Directory -Recurse -Filter "__pycache__" |
        Remove-Item -Recurse -Force -ErrorAction SilentlyContinue

    Write-Host "=== [3/4] Generating Qualification TVR Inside Bundle ===" -ForegroundColor Cyan
    $ForklineBin = Join-Path $BundleDir "bin\forkline.exe"
    & $ForklineBin tvr --corpus corpus --out (Join-Path $BundleDir "tvr.json") --html (Join-Path $BundleDir "tvr.html")
    if ($LASTEXITCODE -ne 0) { throw "forkline tvr failed (exit $LASTEXITCODE)" }

    Write-Host "=== [4/4] Computing SHA256SUMS.txt & Archive ===" -ForegroundColor Cyan
    $SumLines = New-Object System.Collections.Generic.List[string]
    Get-ChildItem -Path $BundleDir -File -Recurse | Sort-Object FullName | ForEach-Object {
        $rel = $_.FullName.Substring($BundleDir.Length + 1).Replace('\', '/')
        $hash = (Get-FileHash -Algorithm SHA256 -Path $_.FullName).Hash.ToLowerInvariant()
        $SumLines.Add("$hash  $rel")
    }
    $SumFile = Join-Path $BundleDir "SHA256SUMS.txt"
    [System.IO.File]::WriteAllLines($SumFile, $SumLines, (New-Object System.Text.UTF8Encoding($false)))

    $ZipPath = Join-Path $DistDir "$BundleName.zip"
    if (Test-Path $ZipPath) { Remove-Item -Force $ZipPath }
    Compress-Archive -Path $BundleDir -DestinationPath $ZipPath -CompressionLevel Optimal

    $ZipHash = (Get-FileHash -Algorithm SHA256 -Path $ZipPath).Hash.ToLowerInvariant()
    Write-Host ""
    Write-Host "Packaged: $ZipPath" -ForegroundColor Green
    Write-Host "SHA-256 : $ZipHash" -ForegroundColor Green
    Write-Host "Files   : $($SumLines.Count) entries recorded in SHA256SUMS.txt" -ForegroundColor Green
}
finally {
    Pop-Location
}
