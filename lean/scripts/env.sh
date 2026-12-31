# Source this file from Bash. It locates the pinned toolchain and sets LEAN_PATH.
LEAN_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
export LEAN_ROOT
export LEAN_NUM_THREADS=4 VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1

toolchain=$(tr -d '[:space:]' < "$LEAN_ROOT/lean-toolchain")
elan_lean=""
for candidate in "${ELAN_HOME:-$HOME/.elan}/bin/elan" "$(command -v elan || true)"; do
  if [ -n "$candidate" ] && [ -x "$candidate" ]; then
    elan_lean=$candidate
    break
  fi
done
if [ -n "$elan_lean" ]; then
  LEAN_BIN=$("$elan_lean" run --install "$toolchain" lean --print-prefix)/bin
elif command -v lean > /dev/null; then
  LEAN_BIN=$(lean --print-prefix)/bin
else
  echo "Lean was not found. Install Elan, or put Lean ${toolchain##*:v} on PATH." >&2
  exit 1
fi
case "$("$LEAN_BIN/lean" --version)" in
  *"version ${toolchain##*:v},"*) ;;
  *) echo "This project needs $toolchain." >&2; exit 1 ;;
esac
export LEAN_BIN
export PATH="$LEAN_BIN:$PATH"

# The dependency directories exist only after Lake has resolved the manifest,
# so build.sh and verify.sh call this function again once they do.
set_lean_path() {
  local entry
  LEAN_PATH="$LEAN_ROOT/.lake/build/lib/lean"
  for entry in "$LEAN_ROOT"/.lake/packages/*/.lake/build/lib/lean; do
    if [ -d "$entry" ]; then LEAN_PATH="$LEAN_PATH:$entry"; fi
  done
  export LEAN_PATH
}
set_lean_path
