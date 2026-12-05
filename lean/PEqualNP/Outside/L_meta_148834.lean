import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148834_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.or, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_148834_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148834 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189027015294720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_148834_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148834_aux.witness], by decide, ?_⟩
  decide +kernel
