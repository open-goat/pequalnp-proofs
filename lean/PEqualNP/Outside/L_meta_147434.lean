import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147434_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [10]⟩], 11⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_147434_aux

open PEqualNP.Outside.L_meta_147434_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147434 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432070682122978765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
