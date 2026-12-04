import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146593_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [5, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146593_aux

theorem PEqualNP.Outside.L_meta_146593 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2306018933758533632 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146593_aux.witness, PEqualNP.Outside.L_meta_146593_aux.basis, by decide, ?_⟩
  decide +kernel
