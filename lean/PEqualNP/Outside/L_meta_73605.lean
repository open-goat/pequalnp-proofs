import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73605

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [8, 7]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [17, 4]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73605

theorem PEqualNP.Outside.L_meta_73605 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24757743 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73605.C0, PEqualNP.Outside.L_meta_73605.m0,
    PEqualNP.Outside.L_meta_73605.r0, by decide, ?_⟩
  decide +kernel
