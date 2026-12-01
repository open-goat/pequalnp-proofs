import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120106

open PEqualNP.CircuitLowerBounds

/-- An 8-gate circuit found by SAT-based exact synthesis: inputs 0..4 are the rows and
5..9 the columns; gate `k` writes wire `10 + k`, the output is the last gate. -/
def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120106

theorem PEqualNP.Outside.L_meta_120106 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398274 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120106.witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_120106.witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
