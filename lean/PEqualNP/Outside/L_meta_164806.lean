import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164806_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [9, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_164806_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084990226802592458 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_164806_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_164806_aux.witness], by decide, ?_⟩
  decide +kernel
