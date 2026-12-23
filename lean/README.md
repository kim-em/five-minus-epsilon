# The 5−ε colour theorem

For every finite simple planar graph and every real x ≥ 5 − ε, the
chromatic polynomial is strictly positive at x. One width works for all
graphs.

[Interval.lean](FiveMinus/Interval.lean) gives the public results.
The [proof crosswalk](PROOF.md) links each section of the paper to the
corresponding declarations.

| Declaration in FiveMinus | Conclusion |
| --- | --- |
| `chromaticPolynomial_pos` | Tau Ceti's polynomial is positive throughout the headline interval with ε = 10^(−10^100000) |
| `exists_uniform_interval` | A separate existence proof using continuity on a finite family |
| `exact_interval` | The larger width ε = 1 / (665627240 × 3^121148 × 40^(66562722 × 3^121148)) |
| `five_minus_epsilon_exact` | The larger width written out in the hypothesis |

## Reproduce the proof

Run these commands from the directory containing this file with Elan
installed. Lake uses the stock release in [lean-toolchain](lean-toolchain)
and the Mathlib and Tau Ceti revisions in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build
python3 audit.py
```

The first command fetches cached Mathlib dependencies. Limiting concurrency
helps with memory use during the large certificate checks. The project
includes all its certificate data in Lean. It requires no separate data
generator, optimisation solver or C++ executable.

[audit.py](audit.py) runs the commands in [Audit.lean](Audit.lean)
with private proof bodies loaded, then checks each list of axioms.
Lean's module view can display a private Mathlib theorem as an axiom.
The driver loads the same compiled proof modules using an ordinary
import so that Lean follows the dependencies of these theorems too. It
also checks the order of the quantifiers, the larger numerical width with
real powers, and the closed endpoint. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The numerical argument in §10 uses `exactWidth` and `headlineWidth`
from [SharpTransfer.lean](FiveMinus/SharpTransfer.lean). Some general
lemmas use the coarser indexing and width in [Theorem.lean](FiveMinus/Theorem.lean).
Use the statements in [Interval.lean](FiveMinus/Interval.lean) for the
bounds proved in the paper.

## How Lean checks the finite calculation

* [Rim coverage](FiveMinus/CertificateRimCoverage.lean) shows that every
  proper noncrossing partition of the fourteen positions occurs in the
  30,537-row batch. [Partition identity](FiveMinus/CertificatePartitionIdentity.lean)
  transfers equality of rows to arbitrary names for the colour classes.
* [Patch expansion](FiveMinus/CertificatePatchChecked.lean) verifies the signed
  expansion along nineteen internal edges. [Patch trace](FiveMinus/FlatPatchTrace.lean)
  checks component labels and contact masks against the ten-vertex graph.
  The [double-wheel identity](FiveMinus/CertificateDoubleWheel.lean)
  states the result separately for one arbitrary proper noncrossing partition.
* [Packing](FiveMinus/CertificatePacking.lean) treats a batch as coefficients
  of successive powers of two. Bounds on the coefficients let Lean recover
  the equality at each row. [Concrete rows](FiveMinus/CertificateConcrete.lean)
  gives the scaled identity, including the four images of the 25,399 test
  terms and the signed residual.
* [Validity](FiveMinus/FlatValidity.lean) checks the test drawings. The
  [residual check](FiveMinus/CertificateResidualChecked.lean) verifies the
  required rim conditions for the residual terms.
  [FlatConcreteChecked](FiveMinus/FlatConcreteChecked.lean) combines the
  numerical identity with the geometric and positivity arguments.
* The data elaborators emit literals and lists. The kernel checks the
  proofs about those values.

## Credits

Kim Morrison is the author and maintainer of this formalization.
AI assistants contributed to proof development, verification and exposition.
The Lean formalization is licensed under [Apache-2.0](../LICENSE).
