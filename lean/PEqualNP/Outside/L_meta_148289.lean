import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148289 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432334754780860108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨(⟨[⟨.not, [2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩], 10⟩ : PEqualNP.CircuitLowerBounds.Circuit),
    ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
