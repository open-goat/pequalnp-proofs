import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54965

open PEqualNP.CircuitLowerBounds

-- In the first branch, inputs 1 and 2 can trigger acceptance, but input 5
-- blocks both, and input 2 is blocked by either input 0 or input 1.
-- The second branch accepts input 0 paired with any of inputs 3, 4, and 5.
def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 12]⟩,
    ⟨.and, [0, 13]⟩, ⟨.or, [11, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_54965

-- Finite evaluation and gate membership follow the proof pattern in
-- lean/PEqualNP/Outside/L_meta_24157.lean at 0e8e8310e1679406387f51649a09548653765296.
theorem PEqualNP.Outside.L_meta_54965 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (116410 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_54965.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_54965.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
