"""Convert the stored JSON to a whitespace stream for audit_flat.cpp."""
import gzip
import json
from pathlib import Path

with gzip.open(Path(__file__).with_name("flat-d2834.json.gz")) as f:
    scale, terms = json.load(f)
print(scale)
for weight, spokes, chords in terms:
    print(weight, len(spokes), len(chords), *spokes, *(v for e in chords for v in e))
