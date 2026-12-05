import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165203_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165203_aux

theorem PEqualNP.Outside.L_meta_165203 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020505831444224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165203_aux.witness, PEqualNP.Outside.L_meta_165203_aux.h_fan, by decide,
    by decide +kernel⟩
