#!/usr/bin/env bash
# Fails if any audited theorem uses an axiom other than the three standard ones.
set -euo pipefail
out=$(lake env lean scripts/Axioms.lean 2>&1)
echo "$out"
# Long constant names wrap onto continuation lines that start with a space; join them so the
# report parser below sees one report per line.
joined=$(printf '%s\n' "$out" | awk '/^ / { printf " %s", $0; next }
  { if (NR > 1) print ""; printf "%s", $0 } END { print "" }')
n=$(grep -c "depends on axioms" <<<"$joined" || true)
expected=$(grep -c "^#print axioms" scripts/Axioms.lean)
if [ "$n" -ne "$expected" ]; then
  echo "expected $expected axiom reports, got $n"; exit 1
fi
bad=$(grep "depends on axioms" <<<"$joined" | sed 's/.*\[\(.*\)\].*/\1/' | tr ',' '\n' \
  | sed 's/ //g' | grep -v -x -E 'propext|Classical.choice|Quot.sound' || true)
if [ -n "$bad" ]; then
  echo "non-standard axioms found: $bad"; exit 1
fi
echo "axiom audit passed: $n theorems, standard axioms only"
