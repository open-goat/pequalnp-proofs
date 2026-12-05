import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156809_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [8, 4]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.or, [7, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_156809_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156809 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297818387188285440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_156809_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156809_aux.witness], by decide, ?_⟩
  decide +kernel
