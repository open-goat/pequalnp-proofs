import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_157929_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157929 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3399936244479623168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_157929_aux.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157929_aux.witness], by decide, ?_⟩
  decide +kernel
