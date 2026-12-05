import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155425_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 8]⟩], 13⟩

end PEqualNP.Outside.L_meta_155425_aux

open PEqualNP.Outside.L_meta_155425_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155425 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378256649745641228 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
