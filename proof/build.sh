#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
python3 sync_results.py
out=$(mktemp -d .typeset.XXXXXXXX)
trap 'rm -rf "$out"' EXIT
for pass in 1 2; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" interval.tex
done
if grep -E 'Overfull|undefined references|Citation .* undefined|Reference .* undefined|Rerun to get' "$out/interval.log"; then
  exit 1
fi
pages=$(pdfinfo "$out/interval.pdf" | awk '/^Pages:/ {print $2}')
pdfinfo -f 1 -l "$pages" "$out/interval.pdf" | awk -v n="$pages" '
  /^Page +[0-9]+ size:/ { if ($4 >= $6) exit 1; sizes++ }
  /^Page +[0-9]+ rot:/  { if ($4 != 0) exit 1; rotations++ }
  END { if (!n || sizes != n || rotations != n) exit 1 }
'
mv -f "$out/interval.pdf" interval.pdf
echo "Verified $pages upright portrait pages."
