import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141348_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_141348_aux

open PEqualNP.Outside.L_meta_141348_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742961313021692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
