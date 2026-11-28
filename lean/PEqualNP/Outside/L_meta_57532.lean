import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57532

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [1, 6]⟩,
    ⟨.or, [0, 1]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩,
    ⟨.not, [5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [11, 12]⟩,
    ⟨.or, [0, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [7, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_57532

theorem PEqualNP.Outside.L_meta_57532 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409527 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨L_meta_57532.circuit, ?_, by decide, by decide +kernel⟩
  intro gate member
  simp only [L_meta_57532.circuit, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
