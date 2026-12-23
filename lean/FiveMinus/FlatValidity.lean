module

public import FiveMinus.FlatConcrete
public import FiveMinus.CertificateShapeSymmetry
public import FiveMinus.CertificateTestShapes

@[expose] public section

/-! The supplied tests and all their symmetric images meet the drawing hypotheses. -/

namespace FiveMinus.Certificate

private theorem decoded_valid (groups : List (List ℕ))
    (hvalid : ∀ codes ∈ groups, ∀ c ∈ codes, (decodeTest c).valid = true)
    (t : Test) (ht : t ∈ groups.flatMap (List.map decodeTest)) : t.valid = true := by
  obtain ⟨codes, hcodes, hmem⟩ := List.mem_flatMap.mp ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
  exact hvalid codes hcodes c hc

private theorem images_valid (ts : List Test) (hvalid : ∀ t ∈ ts, t.valid = true)
    (t : Test) (ht : t ∈ rimSymmetries.flatMap (fun f => ts.map fun q => q.relabel f)) :
    t.valid = true := by
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp ht
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact valid_symmetry q (hvalid q hq) hf

private theorem rawFlatTests_valid (t : Test) (ht : t ∈ rawFlatTests) : t.valid = true := by
  unfold rawFlatTests at ht
  exact decoded_valid flatCodeGroups (fun _ hg _ hc => flatTest_valid hg hc) t ht

theorem flatDrawnTests_valid (t : Test) (ht : t ∈ flatDrawnTests) : t.valid = true := by
  unfold flatDrawnTests at ht
  exact images_valid rawFlatTests rawFlatTests_valid t ht

end FiveMinus.Certificate
