import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73305

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.or, [18, 5]⟩], 19⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73305

theorem PEqualNP.Outside.L_meta_73305 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 10 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624353 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73305.C0, PEqualNP.Outside.L_meta_73305.m0,
    PEqualNP.Outside.L_meta_73305.r0, by decide, ?_⟩
  decide +kernel
