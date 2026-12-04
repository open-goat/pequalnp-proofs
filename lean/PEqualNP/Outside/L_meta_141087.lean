import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141087_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_141087_aux

open PEqualNP.Outside.L_meta_141087_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492829455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
