import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145347_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.not, [2]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [13, 11]⟩], 14⟩

end PEqualNP.Outside.L_meta_145347_aux

open PEqualNP.Outside.L_meta_145347_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145347 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446479847321440175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
