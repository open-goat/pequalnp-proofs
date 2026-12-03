import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135851_aux

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.and, [16, 1]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.not, [23]⟩, ⟨GateOp.and, [24, 21]⟩], 25⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem s0 : C0.size ≤ 14 := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_135851_aux

open PEqualNP.Outside.L_meta_135851_aux in
theorem PEqualNP.Outside.L_meta_135851 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C)) :=
  ⟨C0, m0, r0, s0, e0⟩
