"""Run the statement checks with private proof bodies loaded, and check each axiom list."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
source = (root / 'Audit.lean').read_text()
header, body = source.split('\n', 1)
if header != 'module' or not body.lstrip().startswith('import FiveMinus\n'):
    sys.exit('Unexpected audit header')

# In module mode Lean can see a private theorem as an opaque axiom.
# Running the same commands in an ordinary import environment loads all
# proofs once, including Mathlib's private lemmas. The proof modules
# themselves are unchanged.
run = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=root, input=body,
                     text=True, stdout=subprocess.PIPE)
print(run.stdout, end='')
if run.returncode:
    sys.exit(run.returncode)
expected = re.findall(r'^#print axioms (\S+)', source, re.M)
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
if not expected or sorted(expected) != sorted(name for name, _ in reports):
    sys.exit('The axiom reports differ from the requested checks')
for name, entries in reports:
    extra = {a.strip() for a in entries.split(',')} - {'propext', 'Quot.sound', 'Classical.choice'}
    if extra:
        sys.exit(f'Unexpected axioms in {name} — {sorted(extra)}')
print(f'{len(reports)} axiom reports verified')
