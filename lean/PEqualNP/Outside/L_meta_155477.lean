import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155477_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (10232053007147568639 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155477_aux

theorem PEqualNP.Outside.L_meta_155477 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10232053007147568639 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_155477_aux.wit, PEqualNP.Outside.L_meta_155477_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_155477_aux.wit_val⟩
