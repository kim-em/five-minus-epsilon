module

public import FiveMinus.CertificateChords
public import Mathlib.Data.List.Sort

@[expose] public section

/-! The doubled wheel's signed component expansion. -/

namespace FiveMinus.Certificate

abbrev Edge := Fin 10 × Fin 10
abbrev Row := ℕ × ℤ

/-- The internal edges of the eight-cycle and its two adjacent centres. -/
def patchEdges : List Edge :=
  [(8, 9), (0, 1), (0, 9), (1, 2), (1, 9), (2, 3), (2, 8), (2, 9), (3, 4), (3, 8),
    (4, 5), (4, 8), (5, 6), (5, 8), (6, 7), (6, 8), (6, 9), (7, 0), (7, 9)]

/-- The rim contacts at the eight cycle vertices. The centres have no contacts. -/
def patchContacts : Array ℕ := #[7, 28, 48, 224, 896, 3584, 6144, 12289, 0, 0]

/-- The no-edge partition, with the vertex label in each four-bit field. -/
def patchSingleton : ℕ := 0x9876543210

def mergeDigits (old new : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, code =>
    let v := code % 16
    (if v == old then new else v) + (mergeDigits old new fuel (code >>> 4) <<< 4)

/-- Identify the two label classes of an edge. -/
def mergeLabels (e : Edge) (code : ℕ) : ℕ :=
  mergeDigits ((code >>> (4 * e.1.val)) % 16) ((code >>> (4 * e.2.val)) % 16) 10 code

/-- The total after evaluating the monomial named by each row. -/
def evalRows (f : ℕ → ℤ) (rows : List Row) : ℤ := (rows.map (fun r => r.2 * f r.1)).sum

def combineHead (x : Row) : List Row → List Row
  | [] => if x.2 == 0 then [] else [x]
  | y :: ys =>
    if x.1 == y.1 then
      let c := x.2 + y.2
      if c == 0 then ys else (x.1, c) :: ys
    else if x.2 == 0 then y :: ys else x :: y :: ys

private theorem evalRows_combineHead (f : ℕ → ℤ) (x : Row) (ys : List Row) :
    evalRows f (combineHead x ys) = x.2 * f x.1 + evalRows f ys := by
  cases ys with
  | nil => by_cases h : x.2 = 0 <;> simp [combineHead, evalRows, h]
  | cons y ys =>
    by_cases h : x.1 = y.1
    · have hzero (hc : x.2 + y.2 = 0) : x.2 * f y.1 + y.2 * f y.1 = 0 := by rw [← add_mul, hc, zero_mul]
      by_cases hc : x.2 + y.2 = 0
      · simp [combineHead, evalRows, h, hc, ← add_assoc, hzero hc]
      · simp [combineHead, evalRows, h, hc, add_mul, add_assoc]
    · by_cases hzero : x.2 = 0 <;> simp [combineHead, evalRows, h, hzero]

def mergeRows {α : Type*} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeRows le n xs (y :: ys) else y :: mergeRows le n (x :: xs) ys

private theorem mergeRows_perm {α : Type*} (le : α → α → Bool) (n : ℕ) (xs ys : List α) :
    (mergeRows le n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => simp [mergeRows]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeRows]
      | cons y ys =>
        simp only [mergeRows]
        split
        · exact (ih xs (y :: ys)).cons x
        · exact List.perm_cons_append_cons y (ih (x :: xs) ys)

def mergeRuns {α : Type*} (le : α → α → Bool) : List (List α) → List (List α)
  | x :: y :: xs => mergeRows le (x.length + y.length) x y :: mergeRuns le xs
  | xs => xs

private theorem mergeRuns_perm {α : Type*} (le : α → α → Bool) (xs : List (List α)) :
    (mergeRuns le xs).flatten.Perm xs.flatten := by
  match xs with
  | [] => exact List.Perm.nil
  | [x] => exact List.Perm.refl _
  | x :: y :: xs =>
    simp only [mergeRuns, List.flatten_cons, ← List.append_assoc]
    simpa only [List.append_assoc] using
      (mergeRows_perm le (x.length + y.length) x y).append (mergeRuns_perm le xs)

def mergeAll {α : Type*} (le : α → α → Bool) : ℕ → List (List α) → List α
  | 0, xs => xs.flatten
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | n + 1, x :: y :: xs => mergeAll le n (mergeRuns le (x :: y :: xs))

private theorem mergeAll_perm {α : Type*} (le : α → α → Bool) (n : ℕ) (xs : List (List α)) :
    (mergeAll le n xs).Perm xs.flatten := by
  induction n generalizing xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    match xs with
    | [] => exact List.Perm.nil
    | [x] => simpa only [mergeAll, List.flatten_cons, List.flatten_nil, List.append_nil] using List.Perm.refl x
    | x :: y :: xs =>
      exact (ih (mergeRuns le (x :: y :: xs))).trans (mergeRuns_perm le _)

def sortRows {α : Type*} (le : α → α → Bool) (xs : List α) : List α :=
  mergeAll le (Nat.log2 xs.length + 1) (xs.map (fun x => [x]))

private theorem sortRows_perm {α : Type*} (le : α → α → Bool) (xs : List α) :
    (sortRows le xs).Perm xs := by
  unfold sortRows
  have hflat : (xs.map (fun x => [x])).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  simpa only [hflat] using mergeAll_perm le (Nat.log2 xs.length + 1) (xs.map (fun x => [x]))

/-- Sort by monomial and add adjacent coefficients, omitting zero coefficients. -/
def groupRows (rows : List Row) : List Row :=
  (sortRows (fun a b => a.1 <= b.1) rows).foldr combineHead []

theorem evalRows_groupRows (f : ℕ → ℤ) (rows : List Row) :
    evalRows f (groupRows rows) = evalRows f rows := by
  have h (xs : List Row) : evalRows f (xs.foldr combineHead []) = evalRows f xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldr_cons, evalRows_combineHead, ih]
      rfl
  rw [groupRows, h]
  exact ((sortRows_perm _ _).map _).sum_eq

/-- Off and on cases for the next edge in the signed expansion. -/
def edgeCases (e : Edge) (rows : List Row) : List Row :=
  rows ++ rows.map (fun r => (mergeLabels e r.1, -r.2))

/-- Assemble the next signed coefficient table. -/
def edgeStep (e : Edge) (rows : List Row) : List Row := groupRows (edgeCases e rows)

/-- A contact code contains sorted fifteen-bit components. Its high bit marks a
nonempty component even when the rim contact mask is empty. -/
def contactCode (code : ℕ) : ℕ := Id.run do
  let mut groups := 0
  for i in List.range 10 do
    let label := (code >>> (4 * i)) % 16
    groups := groups ||| ((patchContacts[i]! ||| 16384) <<< (15 * label))
  let masks := (List.range 10).map (fun i => (groups >>> (15 * i)) % 32768)
  return (sortRows (fun a b => a >= b) masks).foldr (fun a c => a + (c <<< 15)) 0

def contactListAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, code =>
    if code == 0 then [] else code % 16384 :: contactListAux fuel (code >>> 15)

def contactList (code : ℕ) : List ℕ := contactListAux 10 code

theorem contactList_length (code : ℕ) : (contactList code).length ≤ 10 := by
  have h (n code : ℕ) : (contactListAux n code).length ≤ n := by
    induction n generalizing code with
    | zero => simp [contactListAux]
    | succ n ih =>
      simp only [contactListAux]
      split <;> simp [ih]
  exact h _ _

/-- Combine label partitions that induce the same list of contact sets. -/
def contactStep (rows : List Row) : List Row :=
  groupRows (rows.map (fun r => (contactCode r.1, r.2)))

/-- A component contributes five less the number of distinct names it meets. -/
def componentFactor (p : Pattern) (contacts : ℕ) : ℤ := 5 - (distinctNames p (decode contacts) : ℤ)
where decode (mask : ℕ) : List Rim := (List.finRange 14).filter (fun i => mask.testBit i.val)

/-- Evaluate a product of the contact factors for the components of an edge subset. -/
def contactEval (p : Pattern) (code : ℕ) : ℤ :=
  ((contactList code).map (componentFactor p)).prod

/-- The original signed edge subset expansion, without any coefficient grouping. -/
def patchExpansion : List Row := patchEdges.foldl (fun rows e => edgeCases e rows) [(patchSingleton, 1)]

/-- The grouped coefficient table for the same double-wheel expansion. -/
def groupedExpansion : List Row := contactStep
  (patchEdges.foldl (fun rows e => edgeStep e rows) [(patchSingleton, 1)])

theorem evalRows_edgeStep (f : ℕ → ℤ) (e : Edge) (xs : List Row) :
    evalRows f (edgeStep e xs) = evalRows (fun i => f i - f (mergeLabels e i)) xs := by
  rw [edgeStep, evalRows_groupRows]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [edgeCases, List.map_cons, List.cons_append, evalRows, List.map_append, List.map_cons,
      List.sum_cons, List.sum_append, neg_mul] at ih ⊢
    rw [mul_sub, ← ih]
    ring

theorem evalRows_edgeCases (f : ℕ → ℤ) (e : Edge) (xs : List Row) :
    evalRows f (edgeCases e xs) = evalRows (fun i => f i - f (mergeLabels e i)) xs := by
  rw [← evalRows_edgeStep, edgeStep, evalRows_groupRows]

theorem evalRows_contactStep (f : ℕ → ℤ) (xs : List Row) :
    evalRows f (contactStep xs) = evalRows (fun i => f (contactCode i)) xs := by
  rw [contactStep, evalRows_groupRows]
  simp only [evalRows, List.map_map]
  rfl

/-- Grouping the signed expansion preserves its evaluations. -/
theorem groupedExpansion_eval (p : Pattern) :
    evalRows (contactEval p) groupedExpansion =
      evalRows (fun i => contactEval p (contactCode i)) patchExpansion := by
  have h (es : List Edge) (a b : List Row) (hab : ∀ f, evalRows f a = evalRows f b) :
      ∀ f, evalRows f (es.foldl (fun rows e => edgeStep e rows) a) =
        evalRows f (es.foldl (fun rows e => edgeCases e rows) b) := by
    induction es generalizing a b with
    | nil => exact hab
    | cons e es ih =>
      apply ih
      intro f
      rw [evalRows_edgeStep, evalRows_edgeCases, hab]
  rw [groupedExpansion, evalRows_contactStep, patchExpansion]
  exact h _ _ _ (fun _ => rfl) _

end FiveMinus.Certificate
