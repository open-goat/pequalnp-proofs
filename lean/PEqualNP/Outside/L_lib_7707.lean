import Mathlib.Logic.Function.Defs

theorem PEqualNP.Outside.L_lib_7707 :
    let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 : Fin 3, (3 : Nat).testBit a.val = true ∧ (5 : Nat).testBit x2.val = true ∧ (6 : Nat).testBit x3.val = true ∧ a ≠ x3 ∧ b ≠ x2 ∧ (keep = false ∨ x2 ≠ x3); ∀ a b : Fin 3, (fits true a b ↔ (55 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (8 : Nat).testBit (3 * a.val + b.val) = true) := by
  dsimp only
  have hf3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by intro ⟨v, hv⟩; omega
  intro a b
  rcases hf3 a with rfl | rfl | rfl <;> rcases hf3 b with rfl | rfl | rfl
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨2, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨2, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 1, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 1, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, h0, h1, h2, h3, h4, h5⟩
      rcases hf3 x2 with rfl | rfl | rfl
      ·
        exact absurd rfl h4
      ·
        exact absurd h1 (by decide)
      ·
        rcases hf3 x3 with rfl | rfl | rfl
        ·
          exact absurd h2 (by decide)
        ·
          exact absurd rfl h3
        ·
          rcases h5 with hk | hne
          · cases hk
          · exact absurd rfl hne
    · refine ⟨fun _ => rfl, fun _ => ⟨⟨2, 2, by decide⟩, fun h => ?_⟩⟩
      rcases h with ⟨x2, x3, h0, h1, h2, h3, h4, h5⟩
      rcases hf3 x2 with rfl | rfl | rfl
      ·
        exact absurd rfl h4
      ·
        exact absurd h1 (by decide)
      ·
        rcases hf3 x3 with rfl | rfl | rfl
        ·
          exact absurd h2 (by decide)
        ·
          exact absurd rfl h3
        ·
          rcases h5 with hk | hne
          · cases hk
          · exact absurd rfl hne
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 2, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 2, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · exact ⟨fun _ => rfl, fun _ => ⟨0, 2, by decide⟩⟩
    · exact ⟨fun h => absurd ⟨0, 2, by decide⟩ h.2, fun h => by cases h⟩
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, h0, h1, h2, h3, h4, h5⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, h0, h1, h2, h3, h4, h5⟩
      exact absurd h0 (by decide)
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, h0, h1, h2, h3, h4, h5⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, h0, h1, h2, h3, h4, h5⟩
      exact absurd h0 (by decide)
  · constructor
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h with ⟨x2, x3, h0, h1, h2, h3, h4, h5⟩
      exact absurd h0 (by decide)
    · refine ⟨fun h => ?_, fun h => by cases h⟩
      exfalso
      rcases h.1 with ⟨x2, x3, h0, h1, h2, h3, h4, h5⟩
      exact absurd h0 (by decide)
