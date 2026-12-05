import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155408_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [9, 12]⟩], 13⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (11577066522262110336 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155408_aux

theorem PEqualNP.Outside.L_meta_155408 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577066522262110336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_155408_aux.wit, PEqualNP.Outside.L_meta_155408_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_155408_aux.wit_val⟩
