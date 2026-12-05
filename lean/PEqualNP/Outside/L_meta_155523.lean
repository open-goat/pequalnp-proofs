import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155523_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155523_aux

open PEqualNP.Outside.L_meta_155523_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155523 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14970177095731298496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
