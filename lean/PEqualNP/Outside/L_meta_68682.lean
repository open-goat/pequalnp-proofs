import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68682

open PEqualNP.CircuitLowerBounds

-- Wires 0 through 5 are row inputs and 6 through 11 are column inputs.
-- The first eight gates share column unions, then each row selects its union.
-- The finite checks follow lean/PEqualNP/Outside/L_meta_61966.lean at
-- c58c4f7c57d79aa86dde7a99d3751b9b54337879, with a new circuit for this matrix.
def circ : Circuit :=
  ⟨[⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.or, [15, 7]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.or, [17, 6]⟩,
    ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.and, [1, 18]⟩,
    ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.and, [5, 15]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [22, 23]⟩,
    ⟨GateOp.or, [24, 25]⟩,
    ⟨GateOp.or, [26, 27]⟩,
    ⟨GateOp.or, [29, 28]⟩], 30⟩

end PEqualNP.Outside.L_meta_68682

open PEqualNP.Outside.L_meta_68682 in
theorem PEqualNP.Outside.L_meta_68682 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      C.size ≤ 24 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61794031419 (6 * i.val + j.val)) C := by
  refine ⟨circ, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, circ]
  · decide
  · decide
