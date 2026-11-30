import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_98490_aux

def W : Circuit :=
  { gates := [⟨GateOp.and, [4, 1]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.and, [11, 2]⟩, ⟨GateOp.and, [12, 0]⟩, ⟨GateOp.or, [10, 13]⟩], output := 14 }

end PEqualNP.Outside.L_meta_98490_aux

theorem PEqualNP.Outside.L_meta_98490 : let F : List Bool → Bool := fun l => (List.range 3).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧ o < 7 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 7 → w ≠ 0) ∧ (7 ≤ w → ∀ g ∈ C.gates[w - 7]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 7 → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) := by
  refine ⟨PEqualNP.Outside.L_meta_98490_aux.W, 10, ?_, by decide, ?_, by decide, ⟨{1, 3, 4, 5, 6, 7, 8, 9, 10}, by simp, ?_⟩, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_98490_aux.W] at hg
    rcases hg with h | h | h | h | h | h | h | h <;> subst h <;> simp
  · decide +kernel
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [PEqualNP.Outside.L_meta_98490_aux.W]
  · decide +kernel
