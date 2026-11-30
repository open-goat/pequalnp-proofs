import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93719

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ladder : Circuit :=
  ⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [6, 10]⟩], 11⟩

def out (n : ℕ) : ℕ := if n = 2 then 8 else 11

theorem mono : Monotone2 ladder := by
  intro g hg
  simp only [ladder, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem closed2 : ∃ T : Set ℕ, out 2 ∈ T ∧ ∀ w ∈ T, (w < 6 → w < 2 ∨ (3 ≤ w ∧ w < 3 + 2)) ∧
    (6 ≤ w → ∀ g ∈ ladder.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ T) := by
  refine ⟨{0, 1, 3, 4, 6, 7, 8}, by simp [out], ?_⟩
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ladder]

theorem closed3 : ∃ T : Set ℕ, out 3 ∈ T ∧ ∀ w ∈ T, (w < 6 → w < 3 ∨ (3 ≤ w ∧ w < 3 + 3)) ∧
    (6 ≤ w → ∀ g ∈ ladder.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ T) := by
  refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11}, by simp [out], ?_⟩
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ladder]

theorem vals : ∀ n : ℕ, 2 ≤ n → n ≤ 3 → ∀ u v : Fin 3, u.val < n → v.val < n →
    (ladder.wires (PEqualNP.Represents.oneEach u v)).getD (out n) false =
      xor (decide (u.val = 0)) (decide (v.val = 0)) := by
  intro n h1 h2
  interval_cases n <;> decide

end PEqualNP.Outside.L_meta_93719

open PEqualNP.Outside.L_meta_93719 in
theorem PEqualNP.Outside.L_meta_93719 : ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ → ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 3 → (∃ T : Set ℕ, o n ∈ T ∧ ∀ w ∈ T, (w < 6 → w < n ∨ (3 ≤ w ∧ w < 3 + n)) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ T)) ∧ ∀ u v : Fin 3, u.val < n → v.val < n → (C.wires (PEqualNP.Represents.oneEach u v)).getD (o n) false = xor (decide (u.val = 0)) (decide (v.val = 0)) := by
  refine ⟨ladder, out, mono, by decide, fun n h1 h2 => ⟨?_, vals n h1 h2⟩⟩
  interval_cases n
  · exact closed2
  · exact closed3
