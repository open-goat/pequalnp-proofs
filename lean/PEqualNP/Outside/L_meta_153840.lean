import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153840

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool,
    PEqualNP.CircuitLowerBounds.Circuit.eval
      ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
        ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩,
        ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
        ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
        ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
        ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩,
        ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 1]⟩], 12⟩
      (List.ofFn x) = (14771803466355440892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_153840

theorem PEqualNP.Outside.L_meta_153840 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771803466355440892 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact
    ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 5]⟩,
       ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩,
       ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 4]⟩,
       ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩,
       ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 2]⟩,
       ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩,
       ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 1]⟩], 12⟩,
     by simp [PEqualNP.MetaComplexity.FanInTwo],
     by decide,
     PEqualNP.Outside.L_meta_153840.witness_ok⟩
