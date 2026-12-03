import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

/-! Independent 16-gate, one-NOT construction for the 6×6 truth table 2124036933.
The desk unit asks for at most twenty gates. The certificate below checks the stronger size. -/

namespace PEqualNP.Outside.L_meta_135831

open PEqualNP.CircuitLowerBounds

private def candidate : Circuit :=
  ⟨[ ⟨.or, [8, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [12, 5]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.or, [7, 16]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [9, 18]⟩,
    ⟨.and, [15, 17]⟩,
    ⟨.and, [4, 19]⟩,
    ⟨.and, [13, 14]⟩,
    ⟨.and, [20, 1]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [21, 24]⟩,
    ⟨.or, [26, 25]⟩ ], 27⟩

private theorem gateBasis : PEqualNP.MetaComplexity.FanInTwo candidate := by
  intro g hg
  simp only [candidate, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 candidate := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem gateCount : candidate.size = 16 := by decide +kernel
theorem notCount : PEqualNP.NotBracket.notCount candidate = 1 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem tableCorrect :
    PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit 2124036933 (6 * i.val + j.val)) candidate := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

end PEqualNP.Outside.L_meta_135831

theorem PEqualNP.Outside.L_meta_135831 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2124036933 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_135831.candidate, PEqualNP.Outside.L_meta_135831.gateBasis,
   PEqualNP.Outside.L_meta_135831.earlier,
   by decide +kernel, by decide +kernel, PEqualNP.Outside.L_meta_135831.tableCorrect⟩
