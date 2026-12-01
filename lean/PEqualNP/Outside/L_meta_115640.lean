import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_115640 : ∃ T : Finset (Fin 42), T.card = 21 ∧
  (∀ x y : Fin 42, (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x y → x ∈ T ∨ y ∈ T) ∧
  ∀ T' ⊆ T, (∀ x y : Fin 42, (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x y → x ∈ T' ∨ y ∈ T') → T ⊆ T' := by
  refine ⟨Finset.univ.filter (fun x : Fin 42 => (x : ℕ) < 21), by decide, ?_, ?_⟩
  · intro x y h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact Or.inl (by simp [h.1])
    · exact Or.inr (by simp [h.1])
  · intro T' hT' hc x hx
    have hx21 : (x : ℕ) < 21 := by simpa using hx
    have hy : (x : ℕ) + 21 < 42 := by omega
    have hadj : (SimpleGraph.fromRel fun (a b : Fin 42) => (a : ℕ) < 21 ∧ 21 ≤ (b : ℕ) ∧ ((b : ℕ) + 21 - (a : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]).Adj x ⟨(x : ℕ) + 21, hy⟩ := by
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ⟨hx21, ?_, ?_⟩⟩
      · intro h
        have := congrArg Fin.val h
        simp at this
      · show 21 ≤ (x : ℕ) + 21
        omega
      · show ((x : ℕ) + 21 + 21 - (x : ℕ)) % 21 ∈ [0, 5, 7, 17, 20]
        have h42 : ((x : ℕ) + 21 + 21 - (x : ℕ)) = 42 := by omega
        rw [h42]
        decide
    rcases hc x _ hadj with h | h
    · exact h
    · exfalso
      have h2 := hT' h
      have h3 : ((⟨(x : ℕ) + 21, hy⟩ : Fin 42) : ℕ) < 21 := by simpa using h2
      simp at h3
