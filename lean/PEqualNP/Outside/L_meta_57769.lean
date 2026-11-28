import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57769

open PEqualNP.CircuitLowerBounds

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 3]⟩,
    ⟨.or, [7, 0]⟩, ⟨.or, [8, 4]⟩,
    ⟨.and, [7, 4]⟩, ⟨.and, [0, 3]⟩,
    ⟨.or, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 13]⟩], 14⟩

lemma shape : PEqualNP.MetaComplexity.FanInTwo circuit := by
  intro gate member
  simp [circuit] at member
  rcases member with h | h | h | h | h | h | h | h | h <;> subst gate <;> simp

end PEqualNP.Outside.L_meta_57769

theorem PEqualNP.Outside.L_meta_57769 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815975351 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57769.circuit, PEqualNP.Outside.L_meta_57769.shape, by decide, ?_⟩
  decide +kernel
