#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

if (( $# > 1 )); then
  echo 'Usage: bash scripts/check.sh [--scan|--test]' >&2
  exit 2
fi
case "${1-}" in
  --scan|--test|-h|--help) exec python3 -B scripts/audit.py "$@" ;;
  '') ;;
  *) echo "Unknown option $1" >&2; exit 2 ;;
esac

python3 -B scripts/audit.py --scan
if [[ -f FROZEN_STATEMENTS_SHA256SUMS ]]; then
  (cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
fi
pkg=.lake/packages/mathlib
if [[ ! -f "$pkg/.lake/build/lib/lean/Mathlib.olean" ]]; then
  if [[ -L .lake || -L .lake/packages || -L "$pkg" ]]; then
    echo 'Missing Mathlib.olean in a linked dependency tree. Check the cache.' >&2
    exit 1
  fi
  lake exe cache get
fi
lake --no-cache build BertschFermiGas RegistrySolution
python3 -B scripts/audit.py
