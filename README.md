# The 5−ε colour theorem

For every finite simple planar graph $G$ and every real $x \ge 5-\epsilon$,
we have $P_G(x)>0$, with $\epsilon=10^{-10^{10^5}}$.

[Hexagon publication](https://hexagonmath.org/2612.06522v1) · [Read the paper](proof/interval.pdf) · [Palomar verification (v1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000092&version=1)

[Read the Lean statement](lean/FiveMinus/Challenge.lean) · [Follow the proof in Lean](lean/PROOF.md) · [Research transcripts](https://github.com/kim-em/five-minus-epsilon/tree/transcripts)

The same width works for every graph. Section 10 proves a stronger bound.
The [main Lean file](lean/FiveMinus/Interval.lean) gives both bounds and
a separate existence proof using continuity.

## Check the statement

The [Comparator challenge](lean/FiveMinus/Challenge.lean) uses Mathlib's simple graphs
and Tau Ceti's chromatic polynomial. Its local predicate `IsPlanar` describes
a drawing by simple arcs in the plane. Its single proof placeholder lets readers inspect the statement
independently of the proof. The [solution](lean/FiveMinus/Solution.lean)
proves that statement from the formalization. The challenge is separate
from the solution's imports.

[Comparator configuration](lean/comparator.json) · [Palomar metadata](lean/formalization.yaml)

## Reproduce the results

Use the pinned stock Lean toolchain through Elan.

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=3 lake build FiveMinus FiveMinus.Solution
python3 audit.py
```

The [Lean instructions](lean/README.md) describe the audit. The
[paper instructions](proof/README.md) cover pdfLaTeX, the independent
C++ certificate check, and the generation of Appendix B from the
[correspondence table](proof/results.txt).

## Credits and licences

Kim Morrison is the formalization author and maintainer. AI assistants
contributed to the mathematics, Lean development, verification and writing.
The paper credits Astra 6.3 and Fable 5.2 for the manuscript.

The [paper](proof/interval.tex) and PDF are licensed under
[CC BY 4.0](proof/CC-BY-4.0.txt). Code and data are licensed under
[Apache-2.0](LICENSE). See the [catalogue notice](proof/catalogue-LICENSE.txt)
for the source of configuration D2834.
