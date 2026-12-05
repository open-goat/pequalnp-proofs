import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148185_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_148185_aux

open PEqualNP.Outside.L_meta_148185_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148185 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977905739762176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
