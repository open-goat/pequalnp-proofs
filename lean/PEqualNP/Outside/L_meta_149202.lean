import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149202_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_149202_aux

open PEqualNP.Outside.L_meta_149202_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027742977 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
