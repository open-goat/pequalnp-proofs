import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73277

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [9, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [14, 9]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.or, [21, 12]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73277

theorem PEqualNP.Outside.L_meta_73277 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622434 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73277.C0, PEqualNP.Outside.L_meta_73277.m0,
    PEqualNP.Outside.L_meta_73277.r0, by decide, ?_⟩
  decide +kernel
