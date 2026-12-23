"""Recompute standard API token cost from the recorded per-request usage."""
import csv
from collections import Counter
from decimal import Decimal
from pathlib import Path

directory = Path(__file__).resolve().parent
rates = {
    "gpt-6.3-astra": (8, Decimal("0.40"), 40),
    "gpt-6.2-sol": (2, Decimal("0.10"), 10),
}
requests = Counter()
amount = Counter()
stats = Counter()
with (directory / "usage.csv").open(encoding="utf-8", newline="") as handle:
    for row in csv.DictReader(handle):
        model = row["model"]
        i, c, o = (int(row[key]) for key in ("input", "cached_input", "output"))
        if not i >= c >= 0 or o < 0:
            raise ValueError(row)
        uncached, cached, output = rates[model]
        if i > 272_000:
            uncached *= 2
            cached *= 2
            output *= Decimal("1.5")
        cost = ((i - c) * uncached + c * cached + o * output) / 1_000_000
        if cost != Decimal(row["usd"]):
            raise ValueError(row)
        requests[model] += 1
        amount[model] += cost
        stats[row["session"]] += 1
for model in sorted(amount):
    print(f"{model}  {requests[model]:,} requests  ${amount[model]:,.7f}")
print(f"Codex  {len(stats)} sessions  {sum(requests.values()):,} requests  ${sum(amount.values()):,.7f}")
