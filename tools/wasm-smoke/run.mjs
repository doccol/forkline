import { readFile } from "node:fs/promises";

const path = process.argv[2];
if (!path) {
  console.error("usage: node run.mjs <file.wasm>");
  process.exit(2);
}
const bytes = await readFile(path);
const { instance } = await WebAssembly.instantiate(bytes, {});
const rc = instance.exports.smoke();
console.log(`wasm-smoke rc=${rc}`);
process.exit(rc);
