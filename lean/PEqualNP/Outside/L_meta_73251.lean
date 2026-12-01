import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73251

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 14]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

end PEqualNP.Outside.L_meta_73251

theorem PEqualNP.Outside.L_meta_73251 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 15 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621419 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73251.C0, PEqualNP.Outside.L_meta_73251.m0,
    PEqualNP.Outside.L_meta_73251.r0, by decide, ?_⟩
  decide +kernel
