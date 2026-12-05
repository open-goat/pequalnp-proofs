import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148783_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_148783_aux

open PEqualNP.Outside.L_meta_148783_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148783 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446557152437862570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
