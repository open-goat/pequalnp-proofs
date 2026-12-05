import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155380_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_155380_aux

open PEqualNP.Outside.L_meta_155380_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321829888788004863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
