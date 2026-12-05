import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166969_aux
open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [5, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_166969_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_166969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009285041404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166969_aux.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_166969_aux.witness]
  · decide
  · decide
