import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73213

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [13, 6]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [9, 16]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [19, 15]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73213

theorem PEqualNP.Outside.L_meta_73213 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 14 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620389 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73213.C0, PEqualNP.Outside.L_meta_73213.m0,
    PEqualNP.Outside.L_meta_73213.r0, by decide, ?_⟩
  decide +kernel
