import Mathlib

theorem OG.S689c39ace8b066e8d9ccd147266cec96 : ∀ (n : ℕ) (f g : Fin n → Fin n) (a b c : Fin n), g a = f b → g b = f c → g c = f a → (∀ x, x ≠ a → x ≠ b → x ≠ c → g x = f x) → (∀ x y, g x = g y → x = y) → g a = a → g b = b → c ≠ a → c ≠ b → a ≠ b → ∀ (u v : ℕ → Fin n), u 0 = c → v 0 = c → (∀ i, u (i + 1) = g (u i)) → (∀ i, v (i + 1) = f (v i)) → ∀ k : ℕ, ((u (k + 1) = c ∧ ∀ j : ℕ, j ≤ k → u j = c → j = 0) ↔ (v (k + 3) = c ∧ ∀ j : ℕ, j ≤ k + 2 → v j = c → j = 0)) := by
  classical
  intro n f g a b c hg1 hg2 hg3 hagree hginj hga hgb hca hcb hab u v hu0 hv0 hue hve k
  have hfb : f b = a := by rw [← hg1, hga]
  have hfc : f c = b := by rw [← hg2, hgb]
  set d : Fin n := g c with hd_def
  have hfa : f a = d := hg3.symm
  have hda : d ≠ a := by
    intro hh
    rw [hd_def, ← hga] at hh
    exact hca (hginj c a hh)
  have hdb : d ≠ b := by
    intro hh
    rw [hd_def, ← hgb] at hh
    exact hcb (hginj c b hh)
  have hu1 : u 1 = d := by rw [show u 1 = g (u 0) from hue 0, hu0]
  have v1 : v 1 = b := by rw [show v 1 = f (v 0) from hve 0, hv0, hfc]
  have v2 : v 2 = a := by rw [show v 2 = f (v 1) from hve 1, v1, hfb]
  have v3 : v 3 = d := by rw [show v 3 = f (v 2) from hve 2, v2, hfa]
  have uiter : ∀ m, u m = g^[m] c := by
    intro m
    induction m with
    | zero => simp [hu0]
    | succ m ih => rw [show u (m + 1) = g (u m) from hue m, ih, Function.iterate_succ_apply']
  have viter : ∀ m, v m = f^[m] c := by
    intro m
    induction m with
    | zero => simp [hv0]
    | succ m ih => rw [show v (m + 1) = f (v m) from hve m, ih, Function.iterate_succ_apply']
  have f3c : f^[3] c = d := by
    have h3 : (3 : ℕ) = ((1 : ℕ) + 1) + 1 := by omega
    rw [h3]
    simp only [Function.iterate_succ', Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hfc, hfb, hfa]
  have vshift : ∀ m, v (m + 3) = f^[m] d := by
    intro m
    rw [viter, Function.iterate_add, Function.comp_apply, f3c]
  have track : ∀ (B : ℕ) (Hs : ∀ j, 1 ≤ j → j < B → u j ≠ a ∧ u j ≠ b ∧ u j ≠ c),
      ∀ t, t + 1 ≤ B → u (t + 1) = f^[t] d := by
    intro B Hs t
    induction t with
    | zero =>
      intro _
      rw [show u (0 + 1) = g (u 0) from hue 0, hu0, hd_def]
      simp [Function.iterate_zero]
    | succ t ih =>
      intro ht
      have hle1 : t + 1 ≤ B := by omega
      have e1 : f^[t] d ≠ a := by
        intro hc
        exact (Hs (t + 1) (by omega) (by omega)).1 (by rw [ih hle1]; exact hc)
      have e2 : f^[t] d ≠ b := by
        intro hc
        exact (Hs (t + 1) (by omega) (by omega)).2.1 (by rw [ih hle1]; exact hc)
      have e3 : f^[t] d ≠ c := by
        intro hc
        exact (Hs (t + 1) (by omega) (by omega)).2.2 (by rw [ih hle1]; exact hc)
      rw [show u (t + 1 + 1) = g (u (t + 1)) from hue (t + 1), ih hle1,
        hagree (f^[t] d) e1 e2 e3]
      rw [Function.iterate_succ_apply']
  have stick : ∀ (x : Fin n), g x = x → ∀ j j', j ≤ j' → u j = x → u j' = x := by
    intro x hx j j'
    induction j' with
    | zero =>
      intro hle hju
      have hj : j = 0 := Nat.le_zero.mp hle
      subst hj
      exact hju
    | succ m ih =>
      intro hle hju
      rcases Nat.lt_or_ge j (m + 1) with hjm | hjm
      · rw [show u (m + 1) = g (u m) from hue m, ih (Nat.le_of_lt_succ hjm) hju, hx]
      · have hj : j = m + 1 := Nat.le_antisymm hle hjm
        subst hj
        exact hju
  by_cases hret : ∃ i, i ≥ 1 ∧ u i = c
  · have hex : ∃ i, i ≥ 1 ∧ u i = c := hret
    have hspec := Nat.find_spec hex
    have hmin : ∀ j, j < Nat.find hex → ¬(j ≥ 1 ∧ u j = c) := fun j hj => Nat.find_min hex hj
    set r := Nat.find hex with hr_def
    obtain ⟨hr1, hrc⟩ := hspec
    have sticka : ∀ j j', j ≤ j' → u j = a → u j' = a := stick a hga
    have stickb : ∀ j j', j ≤ j' → u j = b → u j' = b := stick b hgb
    have hnc : ∀ j, 1 ≤ j → j < r → u j ≠ a ∧ u j ≠ b ∧ u j ≠ c := by
      intro j hj1 hj2
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        have h1 := sticka j r (by omega) hc
        rw [hrc] at h1
        exact hca h1
      · intro hc
        have h1 := stickb j r (by omega) hc
        rw [hrc] at h1
        exact hcb h1
      · exact fun hc => hmin j (by omega) ⟨hj1, hc⟩
    have hurr : u r = f^[r - 1] d := by
      rw [show r = (r - 1) + 1 from by omega]
      exact track r hnc (r - 1) (by omega)
    have hfrc : f^[r - 1] d = c := hurr.symm.trans hrc
    have hvrc : v (r + 2) = c := by
      rw [show r + 2 = (r - 1) + 3 from by omega, vshift (r - 1), hfrc]
    have vnc : ∀ m, 1 ≤ m → m < r + 2 → v m ≠ c := by
      intro m hm1 hm2
      cases m with
      | zero => exact absurd hm1 (by omega)
      | succ m' =>
        cases m' with
        | zero => rw [v1]; exact Ne.symm hcb
        | succ m'' =>
          cases m'' with
          | zero => rw [v2]; exact Ne.symm hca
          | succ m''' =>
            have hm3 : m''' + 1 < r := by omega
            rw [show m''' + 1 + 1 + 1 = m''' + 3 from by omega, vshift m''',
              ← track r hnc m''' (by omega)]
            exact (hnc (m''' + 1) (by omega) hm3).2.2
    have fu : (u (k + 1) = c ∧ ∀ j : ℕ, j ≤ k → u j = c → j = 0) ↔ k + 1 = r := by
      constructor
      · intro h
        by_contra hne
        rcases Nat.lt_or_ge (k + 1) r with hlt | hge
        · exact (hnc (k + 1) (by omega) (by omega)).2.2 h.1
        · exact absurd (h.2 r (by omega) hrc) (by omega)
      · intro h
        rw [h]
        refine ⟨hrc, ?_⟩
        intro j hj hju
        rcases Nat.eq_zero_or_pos j with hj0 | hjp
        · exact hj0
        · exact absurd hju ((hnc j hjp (by omega)).2.2)
    have fv : (v (k + 3) = c ∧ ∀ j : ℕ, j ≤ k + 2 → v j = c → j = 0) ↔ k + 3 = r + 2 := by
      constructor
      · intro h
        by_contra hne
        rcases Nat.lt_or_ge (k + 3) (r + 2) with hlt | hge
        · exact vnc (k + 3) (by omega) (by omega) h.1
        · exact absurd (h.2 (r + 2) (by omega) hvrc) (by omega)
      · intro h
        rw [h]
        refine ⟨hvrc, ?_⟩
        intro j hj hju
        rcases Nat.eq_zero_or_pos j with hj0 | hjp
        · exact hj0
        · exact absurd hju (vnc j hjp (by omega))
    rw [fu, fv]
    omega
  · have hnc1 : ∀ i, i ≥ 1 → u i ≠ c := fun i hi hc => hret ⟨i, hi, hc⟩
    have hdc : d ≠ c := fun hc => hnc1 1 (by omega) (by rw [hu1]; exact hc)
    by_cases hhit : ∃ j, j ≥ 1 ∧ (u j = a ∨ u j = b)
    · have hjex : ∃ j, j ≥ 1 ∧ (u j = a ∨ u j = b) := hhit
      have hj01 := Nat.find_spec hjex
      have hj0min : ∀ j, j < Nat.find hjex → ¬(j ≥ 1 ∧ (u j = a ∨ u j = b)) := fun j hj => Nat.find_min hjex hj
      set j0 := Nat.find hjex with hj0_def
      obtain ⟨hj01p, hj01v⟩ := hj01
      have hnc0 : ∀ j, 1 ≤ j → j < j0 → u j ≠ a ∧ u j ≠ b ∧ u j ≠ c := by
        intro j hj1 hj2
        exact ⟨fun hc => hj0min j (by omega) ⟨hj1, Or.inl hc⟩,
          fun hc => hj0min j (by omega) ⟨hj1, Or.inr hc⟩, fun hc => hnc1 j hj1 hc⟩
      have hjo : j0 = (j0 - 1) + 1 := by omega
      have fsucc : f^[j0] d = f (f^[j0 - 1] d) := by rw [hjo, Function.iterate_succ']; rfl
      have fsucc2 : f^[j0 + 1] d = f (f^[j0] d) := by rw [Function.iterate_succ']; rfl
      have huj0 : u j0 = f^[j0 - 1] d := by
        rw [hjo]
        exact track j0 hnc0 (j0 - 1) (by omega)
      have hy : f^[j0 - 1] d = a ∨ f^[j0 - 1] d = b := by rw [← huj0]; exact hj01v
      have key : ∀ N t, t ≤ N → f^[t] d = c → False := by
        intro N
        induction N with
        | zero =>
          intro t ht0 hfc0
          have ht : t = 0 := by omega
          subst ht
          simp only [Function.iterate_zero] at hfc0
          exact hdc hfc0
        | succ N ih =>
          intro t htN hfc0
          by_cases hle : t + 1 ≤ j0
          · exact hnc1 (t + 1) (by omega) (by rw [track j0 hnc0 t hle]; exact hfc0)
          · have hj0le : j0 ≤ t := by omega
            rcases hy with ha | hb
            · rcases Nat.lt_or_ge t (j0 + 1) with hlt | hge
              · have htj : t = j0 := by omega
                rw [htj, fsucc, ha, hfa] at hfc0
                exact hdc hfc0
              · have fdj0 : f^[j0] d = d := by rw [fsucc, ha, hfa]
                have hdesc : f^[t] d = f^[t - j0] d := by
                  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show j0 ≤ t by omega)
                  rw [hs, show j0 + s = s + j0 from by omega, Function.iterate_add,
                    Function.comp_apply, fdj0]
                  have hts : s + j0 - j0 = s := by omega
                  rw [hts]
                rw [hdesc] at hfc0
                exact ih (t - j0) (by omega) hfc0
            · rcases Nat.lt_or_ge t (j0 + 2) with hlt | hge
              · have htj : t = j0 ∨ t = j0 + 1 := by omega
                rcases htj with htj | htj
                · rw [htj, fsucc, hb, hfb] at hfc0
                  exact Ne.symm hca hfc0
                · rw [htj, fsucc2, fsucc, hb, hfb] at hfc0
                  exact hdc.symm (Eq.trans (Eq.symm hfc0) hfa)
              · have fdj01 : f^[j0 + 1] d = d := by rw [fsucc2, fsucc, hb, hfb, hfa]
                have hdesc : f^[t] d = f^[t - (j0 + 1)] d := by
                  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show j0 + 1 ≤ t by omega)
                  rw [hs, show (j0 + 1) + s = s + (j0 + 1) from by omega, Function.iterate_add,
                    Function.comp_apply, fdj01]
                  have hts : s + (j0 + 1) - (j0 + 1) = s := by omega
                  rw [hts]
                rw [hdesc] at hfc0
                exact ih (t - (j0 + 1)) (by omega) hfc0
      have hvnc : ∀ m, 1 ≤ m → v m ≠ c := by
        intro m hm
        cases m with
        | zero => exact absurd hm (by omega)
        | succ m' =>
          cases m' with
          | zero => rw [v1]; exact Ne.symm hcb
          | succ m'' =>
            cases m'' with
            | zero => rw [v2]; exact Ne.symm hca
            | succ m''' =>
              rw [show m''' + 1 + 1 + 1 = m''' + 3 from by omega, vshift m''']
              exact fun hc => key (m''' + 3) m''' (by omega) hc
      exact ⟨fun h => absurd h.1 (hnc1 (k + 1) (by omega)),
        fun h => absurd h.1 (hvnc (k + 3) (by omega))⟩
    · have hsafe : ∀ j, 1 ≤ j → u j ≠ a ∧ u j ≠ b ∧ u j ≠ c := by
        intro j hj1
        refine ⟨fun hc => hhit ⟨j, hj1, Or.inl hc⟩, fun hc => hhit ⟨j, hj1, Or.inr hc⟩,
          fun hc => hnc1 j hj1 hc⟩
      have huc : ∀ t, u (t + 1) = f^[t] d :=
        fun t => track (t + 1) (fun j hj1 _ => hsafe j hj1) t (Nat.le_refl (t + 1))
      have hvnc : ∀ m, 1 ≤ m → v m ≠ c := by
        intro m hm
        cases m with
        | zero => exact absurd hm (by omega)
        | succ m' =>
          cases m' with
          | zero => rw [v1]; exact Ne.symm hcb
          | succ m'' =>
            cases m'' with
            | zero => rw [v2]; exact Ne.symm hca
            | succ m''' =>
              rw [show m''' + 1 + 1 + 1 = m''' + 3 from by omega, vshift m''', ← huc m''']
              exact hnc1 (m''' + 1) (by omega)
      exact ⟨fun h => absurd h.1 (hnc1 (k + 1) (by omega)),
        fun h => absurd h.1 (hvnc (k + 3) (by omega))⟩
