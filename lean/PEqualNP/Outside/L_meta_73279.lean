import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73279

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [8, 15]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [17, 9]⟩, ⟨GateOp.or, [12, 18]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73279

theorem PEqualNP.Outside.L_meta_73279 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622435 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73279.C0, PEqualNP.Outside.L_meta_73279.m0,
    PEqualNP.Outside.L_meta_73279.r0, by decide, ?_⟩
  decide +kernel
