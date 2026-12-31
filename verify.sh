#!/usr/bin/env bash
# Reproduce the Lean verification and the exact-arithmetic certificates.
set -euo pipefail

usage() {
  cat <<'TEXT'
Usage: ./verify.sh [--python-only | --lean-only] [--keep-export]

  --python-only  run only the exact-arithmetic certificates
  --lean-only    run only the Lean build and kernel checks
  --keep-export  keep lean/frontier_b_export.ndjson (about 540 MB)
TEXT
}

run_python=1 run_lean=1 keep_export=0
for argument in "$@"; do
  case "$argument" in
    --python-only) run_lean=0 ;;
    --lean-only) run_python=0 ;;
    --keep-export) keep_export=1 ;;
    -h|--help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
done
if [ "$run_python$run_lean" = 00 ]; then
  usage >&2
  exit 2
fi

root=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1

# Run a command with its output in lean/logs/NAME.log and stop at the first failure.
run_logged() {
  local name=$1 start=$SECONDS status=0
  shift
  "$@" > "logs/$name.log" 2>&1 || status=$?
  printf '%s exit %d (%ds)\n' "$name" "$status" "$((SECONDS-start))" | tee -a "logs/$name.log"
  if [ "$status" -ne 0 ]; then
    tail -n 35 "logs/$name.log" >&2
    exit "$status"
  fi
}

find_tool() {
  if [ -x "$LEAN_BIN/$1" ]; then echo "$LEAN_BIN/$1"; else command -v "$1" || true; fi
}

check_lean() {
  source "$root/lean/scripts/env.sh"
  cd "$LEAN_ROOT"
  mkdir -p logs
  "$LEAN_BIN/lean" --version

  run_logged check_definitions python3 scripts/check_definitions.py
  run_logged check_sources python3 scripts/check_sources.py
  run_logged build scripts/build.sh
  set_lean_path
  run_logged VerifyAxioms nice -n 10 "$LEAN_BIN/lean" -DwarningAsError=true VerifyAxioms.lean
  run_logged check_axioms python3 scripts/check_axioms.py
  grep -E '^(Checked|Dependency closure)' logs/VerifyAxioms.log

  # The replay is serial, in batches of six to eight modules.
  local checker number=0 label batch
  checker=$(find_tool leanchecker)
  if [ -z "$checker" ]; then
    echo 'leanchecker was not found next to lean or on PATH.' >&2
    exit 1
  fi
  while IFS=' ' read -r -a batch; do
    number=$((number+1))
    label=$(printf 'leanchecker_%02d' "$number")
    run_logged "$label" nice -n 10 "$checker" -v "${batch[@]}" < /dev/null
  done < logs/batches.txt
  run_logged leanchecker_root nice -n 10 "$LEAN_BIN/lean" -DwarningAsError=true ReplayRoot.lean
  run_logged check_replay python3 scripts/check_replay.py

  local exporter external name roots=() export_file=frontier_b_export.ndjson
  exporter=$(find_tool leanexport)
  external=$(find_tool con-ron)
  if [ -n "$exporter" ] && [ -n "$external" ]; then
    while IFS= read -r name; do roots+=("$name"); done < logs/theorems.txt
    export_terms() { nice -n 10 "$exporter" FrontierB -- "${roots[@]}" > "$export_file"; }
    run_logged leanexport export_terms
    if [ ! -s "$export_file" ]; then
      echo 'The export is empty.' >&2
      exit 1
    fi
    run_logged con-ron nice -n 10 "$external" --jobs=4 "$export_file"
    grep -E 'accepted [1-9][0-9]* declarations \(--verified\)' logs/con-ron.log
    run_logged check_export python3 scripts/check_export.py
    if [ "$keep_export" = 0 ]; then rm -f "$export_file"; fi
  else
    echo 'leanexport or con-ron is not installed. The optional external check was not run.'
  fi
  echo 'All Lean checks passed'
}

if [ "$run_python" = 1 ]; then
  python3 "$root/certificates/verify_certificates.py"
fi
if [ "$run_lean" = 1 ]; then
  check_lean
fi
