module

public import FiveMinus.Split

@[expose] public section

/-! The two applications of splitting at positions 2 and 3 around a single-contact five. -/

namespace FiveMinus

/-- Both splittings describe the same disc of order `m` and score `score`.
At position 2 the flanks are 1 and 3, with the opposite five at 4.
At position 3 the flanks are 2 and 4, with the opposite five at 1. -/
structure SinglePair (m : ℕ) (score : ℝ) where
  facesAtTwo : ℕ
  facesAtThree : ℕ
  atTwo : Split.Configuration (Fin facesAtTwo)
  atThree : Split.Configuration (Fin facesAtThree)
  aroundTwo : atTwo.Neighborhood
  aroundThree : atThree.Neighborhood
  validAtTwo : atTwo.Valid
  validAtThree : atThree.Valid
  orderAtTwo : atTwo.result.order = m
  orderAtThree : atThree.result.order = m
  scoreAtTwo : atTwo.result.score = score
  scoreAtThree : atThree.result.score = score
  oppositeAtTwo : aroundTwo.yzInteriorFive
  oppositeAtThree : aroundThree.yzInteriorFive
  oneContactAtOne : aroundTwo.aRimContacts = 1
  contactsAtThree : aroundTwo.bRimContacts = aroundThree.xRimContacts

theorem SinglePair.bound {m : ℕ} {score : ℝ} (p : SinglePair m score) :
    2.83 + (1 / 320 : ℝ) * m ≤ score := by
  have base : (2.83 : ℝ) = 283 / 100 := by norm_num
  have rate : (1 / 320 : ℝ) = Split.rho := by norm_num [Split.rho]
  rw [base, rate]
  by_contra! bad
  have badAtTwo : p.atTwo.result.score < 283 / 100 + Split.rho * p.atTwo.result.order := by
    simpa only [p.scoreAtTwo, p.orderAtTwo] using bad
  have badAtThree : p.atThree.result.score < 283 / 100 + Split.rho * p.atThree.result.order := by
    simpa only [p.scoreAtThree, p.orderAtThree] using bad
  have outAtTwo :=
    (p.atTwo.restrictions p.validAtTwo p.aroundTwo badAtTwo).2 p.oppositeAtTwo
  have outAtThree :=
    (p.atThree.restrictions p.validAtThree p.aroundThree badAtThree).2 p.oppositeAtThree
  have combined := outAtTwo.combinedRim
  rw [p.oneContactAtOne, p.contactsAtThree, outAtThree.xRim] at combined
  omega

end FiveMinus
