# The 5−ε colour theorem in Lean

The links use declaration names as written inside their namespaces. Start with
[`bounded_replacements`](FiveMinus/Interval.lean#L22). It supplies the same geometric result to
[`exists_uniform_interval`](FiveMinus/Interval.lean#L27) and [`exact_interval`](FiveMinus/Interval.lean#L31).
The first proof uses continuity. The second gives a numerical interval and
implies [`uniformInterval`](FiveMinus/Interval.lean#L35) by shrinking it.

## 1. How far below five?

[`chromaticPolynomial_pos`](FiveMinus/Interval.lean#L54) is the simple graph theorem, with
[`headlineWidth`](FiveMinus/SharpTransfer.lean#L59) as the numerical width. [`exact_interval`](FiveMinus/Interval.lean#L31)
uses the larger width from §10. Each includes the left endpoint.

[`five_minus_epsilon_exact`](FiveMinus/Interval.lean#L60) writes out the larger width in full.

For the drawing convention see [`PlaneDrawing`](FiveMinus/Drawing.lean#L19) and [`IsPlanar`](FiveMinus/Drawing.lean#L31).
[`contractionClosed`](FiveMinus/Contraction.lean#L320) and [`eulerBound`](FiveMinus/EulerProof.lean#L17) supply the
geometry for [`five_colour`](FiveMinus/Five.lean#L40). [`sphericalTriangulation_of_maximal`](FiveMinus/Triangulation.lean#L242)
passes to cyclic orders and faces internally.

## 2. What the outside can see

[`inclusion`](FiveMinus/Extensions.lean#L137) expands the extension count.
[`word_count`](FiveMinus/Rim.lean#L119) and [`vector_count`](FiveMinus/Rim.lean#L129) interpret boundary words.
[`Coupled`](FiveMinus/Gluing.lean#L32) and [`chrom_eq`](FiveMinus/Gluing.lean#L92) justify gluing, including repeated
positions. [`augmentation`](FiveMinus/DiscFrame.lean#L75) and [`reduceInsert`](FiveMinus/Join.lean#L82) realise a
forest on the free side and reduce its identifications.
[`repetition`](FiveMinus/Recurrence.lean#L115) gives the first-repetition expansion at a vertex.

## 3. Why a reserve suffices

[`HasReserve`](FiveMinus/Cone.lean#L29) singles out the empty filling. In [`Template`](FiveMinus/Qualitative.lean#L70)
a bounded list of signed terms records each expansion. Unused positions
have zero effect. [`Template.eventually_small`](FiveMinus/Qualitative.lean#L80) proves continuity
at five in the form needed to spend the reserve.
[`exists_template_width`](FiveMinus/Qualitative.lean#L99) takes a common neighbourhood over
the finite set of templates. This avoids choosing canonical graph labels.
[`exists_qualitativeWidth`](FiveMinus/Qualitative.lean#L154) applies it to actual patches.
[`interval_of_unavoidable`](FiveMinus/SharpCoverage.lean#L63) handles the induction on graph size,
and [`qualitative_of_unavoidable`](FiveMinus/SharpTransfer.lean#L17) supplies the width.

## 4. Finding a bounded replacement

[`light_residue_length`](FiveMinus/MillerLadder.lean#L33) and [`level_cycle_or_band`](FiveMinus/MillerShell.lean#L110)
implement the sparse layers and the intermediate band.
[`exists_short_separator_for_faces`](FiveMinus/Miller.lean#L103) proves the rounded version for
zero-one face weights. [`disc_separator`](FiveMinus/MillerCrossing.lean#L362) cuts the cap away.
[`rotationSystem_separatorStep`](FiveMinus/MillerDisc.lean#L61) transfers the result to discs.
[`separatorStep_descend`](FiveMinus/Separator.lean#L143) checks both invariants, including the
piecewise linear threshold when the cut produces several children.
[`boundedDisc_of_separator`](FiveMinus/Separator.lean#L220) and [`sphereSeparators`](FiveMinus/Descent.lean#L12) give
the size bounds. [`DiscSystem.findReserve`](FiveMinus/SharpCoverage.lean#L16) finds a replacement
in the resulting disc. [`unavoidable_of_regions`](FiveMinus/SharpCoverage.lean#L36) assembles
the two ingredients.

## 5. Turning failure into a linear inequality

[`exists_normalized_zero_witness`](FiveMinus/Cone.lean#L204) gives the separating functional.
[`Critical.restrict`](FiveMinus/Minimal.lean#L67) transfers a witness to a smaller test family.
[`Decomposition.extraction`](FiveMinus/Extract.lean#L109) constructs the critical subgraph inside
a patch without reserve.

## 6. An area budget for a critical disc

[`faceWeight_le_of_order_pos`](FiveMinus/Area.lean#L99) bounds the weight on a face of positive
order. [`area_le_of_no_bounded_reserve`](FiveMinus/Area.lean#L209) adds the inequalities and
[`exists_bounded_reserve`](FiveMinus/Area.lean#L226) takes the contrapositive. For the induction
see [`Critical.induction`](FiveMinus/CriticalInduction.lean#L27), [`score_of_chord`](FiveMinus/PlaneMapExclusions.lean#L183)
and [`score_of_isolated_interior`](FiveMinus/PlaneMapExclusions.lean#L217).

## 7. What can surround a vertex of degree five?

[`next_contact_zero`](FiveMinus/StarObstruction.lean#L97), [`prev_contact_zero`](FiveMinus/StarObstruction.lean#L111)
and [`opposite_star_zero`](FiveMinus/StarObstruction.lean#L230) implement the two local tests.
[`star_union_eq`](FiveMinus/Four.lean#L59) and [`four_fives_obstruction`](FiveMinus/Four.lean#L77) give the contradiction.
[`degree_three_of_interior_K4`](FiveMinus/CriticalFour.lean#L131) and [`noFourFives`](FiveMinus/ChartTests.lean#L182)
handle the choice of numbering, allowing one diagonal. For the central
star the paper uses positivity of a proper subgraph. The Lean proof
obtains the stronger lower bound of twice the four-vertex deletion value
from the bound of three on the number of attachments.

[`Face.enlarged_strong`](FiveMinus/Split.lean#L165) records what is gained by restoring a split.
[`Configuration.large_identification_bound`](FiveMinus/Split.lean#L260) and
[`Configuration.small_identification_bound`](FiveMinus/Split.lean#L278) compare the two sizes
of the identified graph. [Restoration](FiveMinus/ChargesRestoreGraph.lean)
and [induction](FiveMinus/ChargesRestoredInduction.lean) justify applying
these inequalities after changing the graph.

## 8. Paying for the vertices of degree five

[`weighted_slots`](FiveMinus/ChargesArea.lean#L24) accounts for the 106 units.
[`LinkEmbedding.charge320`](FiveMinus/ChargesArea.lean#L129) bounds the charge on a vertex.
[`other_corners_cover`](FiveMinus/ChargesArea.lean#L249) checks that the assigned corners fit,
including multiplicities of repeated visits.
[`marked_count320`](FiveMinus/ChargesArea.lean#L271) collects the savings.

## 9. From the boundary to the flat patch

[`SingleVisit.adjacent_contacts`](FiveMinus/ChargesContact.lean#L23) identifies the neighbouring
contacts. [`contact_budget`](FiveMinus/ChargesContact.lean#L41) and [`single_contacts_le`](FiveMinus/ChargesContact.lean#L71)
use the excess of contacts over two, summed over all interior vertices
with positive excess. The paper restricts the sum to fives. The additional
nonnegative terms are accounted for on the Lean side.

[`secondLayer_independent`](FiveMinus/ChargesFlat.lean#L238), [`secondLayer_at_first`](FiveMinus/ChargesFlat.lean#L258)
and [`layer_edge_count`](FiveMinus/ChargesFlat.lean#L308) bound the two layers.
[`area_of_flat_layers`](FiveMinus/ChargesFlat.lean#L349) and [`area_of_flat_exclusion`](FiveMinus/ChargesFlatMap.lean#L193)
convert the excluded wheel to an area estimate. [`area320`](FiveMinus/ChargesArea.lean#L348)
closes the arithmetic with intercept 2.83 and slope 1/320.
[`localStep_of_flat`](FiveMinus/LocalComplete.lean#L23) applies the estimate to the actual disc.

## 10. How much of an interval?

[`card_shortArcProper_le_of_three`](FiveMinus/ShortArcs.lean#L162) counts shortened arcs.
[`proper_cycle_rank`](FiveMinus/SharpPatch.lean#L36) and [`Decomposition.rimBounds`](FiveMinus/SharpPatch.lean#L54)
apply the result to rim coordinates. [`Word.columnMass_le`](FiveMinus/SharpPatch.lean#L15)
bounds column mass. [`det_le_column_norms`](FiveMinus/IntegerDeterminant.lean#L18),
[`independent_integer_weights`](FiveMinus/IntegerDeterminant.lean#L60) and
[`exists_integer_solution`](FiveMinus/IntegerDeterminant.lean#L121) keep a common integer scale.
[`integerReduction`](FiveMinus/IntegerReduction.lean#L74) constructs the identity.
[`IntegerReduction.pos`](FiveMinus/IntegerReduction.lean#L51) spends the error after gluing.

[`integerWidth_control`](FiveMinus/IntegerWidth.lean#L31) and [`integer_transfer`](FiveMinus/IntegerWidth.lean#L41)
establish the sufficient width. [`exact_le_integerWidth`](FiveMinus/SharpWidth.lean#L12) weakens
it to a convenient formula. [`exactWidth_formula`](FiveMinus/SharpTransfer.lean#L53) evaluates
the small constants symbolically. [`rounded_le_exact`](FiveMinus/RoundedWidth.lean#L12) gives
the numerical comparison used by [`headline_le_exact`](FiveMinus/SharpTransfer.lean#L61).
[`headline_pos`](FiveMinus/SharpTransfer.lean#L64) proves strict positivity of the width itself.

## Appendix A. Checking the flat replacement

[Coverage](FiveMinus/CertificateRimCoverage.lean) enumerates the proper
noncrossing partitions. [Expansion](FiveMinus/CertificatePatchChecked.lean)
checks the patch and [packing](FiveMinus/CertificatePacking.lean) recovers
individual coefficients from exact integer identities.
[`concrete_pattern_identity`](FiveMinus/CertificatePartitionIdentity.lean#L55) and
[`concrete_partition_identity`](FiveMinus/CertificateDoubleWheel.lean#L12) expose the resulting
identities. [Validity](FiveMinus/FlatValidity.lean) checks the drawings and
[the residual proof](FiveMinus/CertificateResidualChecked.lean) checks
the remaining terms. [`excluded`](FiveMinus/FlatConcreteChecked.lean#L58) and
[`excludeHole`](FiveMinus/Interval.lean#L16) apply the identity to the critical witness.

<!-- Generated by proof/sync_results.py -->
## Appendix B. Index by result

The keys are LaTeX labels. Each name is relative to `FiveMinus`.

| Label | Result | Lean declarations |
| --- | --- | --- |
| thm:main | The theorem | `chromaticPolynomial_pos` |
| lem:basis | Boundary expansion | `Filling.inclusion`, `Filling.word_count`, `onPattern_injective` |
| lem:glue | Gluing | `Outside.Forests.chrom_eq`, `RimExterior.Annulus.restrict` |
| eq:repeat | First repetition | `repetition` |
| def:reserve | Reserve | `HasReserve` |
| lem:spend | Spending the reserve | `Qualitative.Template.eventually_small`, `Patch.exists_qualitativeWidth` |
| prop:finite | Finite unavoidability | `qualitative_of_unavoidable` |
| prop:area | Linear area bound | `Area.area_le_of_no_bounded_reserve` |
| def:critical | Criticality | `TestFamily.Critical` |
| lem:extract | Extraction | `TestFamily.extract`, `Decomposition.extraction` |
| lem:inherit | Inheritance | `TestFamily.Critical.restrict`, `PlaneMap.RotationSystem.Disc.Critical.cut` |
| eq:potential | Face weights | `PlaneMap.RotationSystem.Disc.deficiency_eq`, `Area.CriticalSkeleton.order_add_weight_le` |
| eq:add | Additivity | `PlaneMap.RotationSystem.Retained.Facial.filling_score` |
| lem:critical | Critical area bound | `PlaneMap.RotationSystem.all_larger`, `localStep_of_flat` |
| lem:four | Four fives | `four_fives_obstruction`, `PlaneMap.RotationSystem.Chart.noFourFives` |
| lem:split | Splitting | `Split.Configuration.restrictions` |
| eq:split | Restoring the path | `Split.Configuration.score_eq` |
| eq:budget | Degree identity | `Discharge.degree_identity` |
| eq:saving | Savings | `Discharge.LinkEmbedding.charge320`, `Discharge.DiscCounts.area320` |
| eq:contacts | Contact count | `Discharge.DiscCounts.contact_budget` |
| prop:flat | Flat replacement | `Certificate.concrete_partition_identity`, `FlatHole.excluded` |
| sec:width | Explicit width | `exactWidth_formula`, `headline_le_exact`, `exact_interval` |
| eq:norms | Mass and variation | `Word.columnMass_le`, `expansion_variation` |
<!-- End of Appendix B index -->
