import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155932_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_155932_aux

open PEqualNP.Outside.L_meta_155932_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155932 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263507979403212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
