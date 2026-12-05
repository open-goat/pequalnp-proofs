import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150737_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150737_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150737 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374687574904996095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_150737_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_150737_aux.witness], by decide, ?_⟩
  decide +kernel
