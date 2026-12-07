import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_764

open MvPolynomial PEqualNP.ProofComplexity

lemma rename_derivable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : V → W) (hφ : ∀ u v, G.Adj u v → H.Adj (φ u) (φ v)) (D : ℕ)
    {p : MvPolynomial V (ZMod 3)} (hp : PC3Derivable (color3System G) D p) :
    PC3Derivable (color3System H) D (MvPolynomial.rename φ p) := by
  induction hp with
  | @ax p hp hdeg =>
    have hdeg' : (MvPolynomial.rename φ p).totalDegree ≤ D :=
      (MvPolynomial.totalDegree_rename_le φ p).trans hdeg
    rcases hp with ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · apply PC3Derivable.ax _ hdeg'
      left
      refine ⟨φ v, ?_⟩
      simp
    · apply PC3Derivable.ax _ hdeg'
      right
      refine ⟨φ u, φ v, hφ u v huv, ?_⟩
      simp
  | zero =>
    simpa using PC3Derivable.zero
  | add _ _ ihp ihq =>
    rw [map_add]
    exact PC3Derivable.add ihp ihq
  | smul c _ ihp =>
    rw [map_smul]
    exact PC3Derivable.smul c ihp
  | @mulX j p _ hdeg ihp =>
    rw [map_mul, MvPolynomial.rename_X]
    have hdeg' : (X (φ j) * MvPolynomial.rename φ p).totalDegree ≤ D := by
      rw [← MvPolynomial.rename_X, ← map_mul]
      exact (MvPolynomial.totalDegree_rename_le φ (X j * p)).trans hdeg
    exact PC3Derivable.mulX (φ j) ihp hdeg'

lemma rename_refutable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : V → W) (hφ : ∀ u v, G.Adj u v → H.Adj (φ u) (φ v)) (D : ℕ)
    (h : PC3Refutable (color3System G) D) :
    PC3Refutable (color3System H) D := by
  have h1 := rename_derivable φ hφ D h
  simpa [PC3Refutable] using h1

def cycleMap (k i : ℕ) : ℕ :=
  if i < k then i else if (i - k) % 2 = 0 then k - 2 else k - 1

lemma cycleMap_lt {k : ℕ} (hk : 3 ≤ k) (i : ℕ) : cycleMap k i < k := by
  unfold cycleMap
  split_ifs <;> omega

lemma cycleAdj_ne {k i j : ℕ} (hk : 3 ≤ k) (hi : i < k) (hj : j < k)
    (h : cycleAdj k i j) : i ≠ j := by
  rcases h with h | h
  · intro heq
    subst heq
    by_cases h1 : i + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at h
      omega
    · have : i + 1 = k := by omega
      rw [this, Nat.mod_self] at h
      omega
  · intro heq
    subst heq
    by_cases h1 : i + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at h
      omega
    · have : i + 1 = k := by omega
      rw [this, Nat.mod_self] at h
      omega

lemma cycleMap_step {k k' : ℕ} (hk : 3 ≤ k) (hkk' : k ≤ k')
    (hko : k % 2 = 1) (hk'o : k' % 2 = 1) {i : ℕ} (hi : i < k') :
    cycleAdj k (cycleMap k i) (cycleMap k ((i + 1) % k')) := by
  by_cases h1 : i + 1 < k
  · have hlt : i + 1 < k' := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hm1 : cycleMap k i = i := by unfold cycleMap; simp [show i < k by omega]
    have hm2 : cycleMap k (i + 1) = i + 1 := by unfold cycleMap; simp [h1]
    rw [hm1, hm2]
    left
    exact Nat.mod_eq_of_lt h1
  · by_cases h2 : i + 1 = k
    · by_cases heq : k = k'
      · subst heq
        rw [h2, Nat.mod_self]
        have hm1 : cycleMap k i = i := by unfold cycleMap; simp [show i < k by omega]
        have hm2 : cycleMap k 0 = 0 := by unfold cycleMap; simp [show 0 < k by omega]
        rw [hm1, hm2]
        left
        rw [h2, Nat.mod_self]
      · have hlt : i + 1 < k' := by omega
        rw [Nat.mod_eq_of_lt hlt, h2]
        have hm1 : cycleMap k i = i := by unfold cycleMap; simp [show i < k by omega]
        have hm2 : cycleMap k k = k - 2 := by unfold cycleMap; simp
        rw [hm1, hm2]
        right
        have hsub : k - 2 + 1 = i := by omega
        rw [hsub, Nat.mod_eq_of_lt (by omega)]
    · by_cases h3 : i + 1 < k'
      · rw [Nat.mod_eq_of_lt h3]
        by_cases hp : (i - k) % 2 = 0
        · have hp1 : (i + 1 - k) % 2 ≠ 0 := by omega
          have hm1 : cycleMap k i = k - 2 := by
            unfold cycleMap; simp [show ¬ i < k by omega, hp]
          have hm2 : cycleMap k (i + 1) = k - 1 := by
            unfold cycleMap; simp [show ¬ i + 1 < k by omega, hp1]
          rw [hm1, hm2]
          left
          have hsub : k - 2 + 1 = k - 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
        · have hp1 : (i + 1 - k) % 2 = 0 := by omega
          have hm1 : cycleMap k i = k - 1 := by
            unfold cycleMap; simp [show ¬ i < k by omega, hp]
          have hm2 : cycleMap k (i + 1) = k - 2 := by
            unfold cycleMap; simp [show ¬ i + 1 < k by omega, hp1]
          rw [hm1, hm2]
          right
          have hsub : k - 2 + 1 = k - 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
      · have hlast : i + 1 = k' := by omega
        rw [hlast, Nat.mod_self]
        have hp : (i - k) % 2 ≠ 0 := by omega
        have hm1 : cycleMap k i = k - 1 := by
          unfold cycleMap; simp [show ¬ i < k by omega, hp]
        have hm2 : cycleMap k 0 = 0 := by
          unfold cycleMap; simp [show 0 < k by omega]
        rw [hm1, hm2]
        left
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub, Nat.mod_self]

lemma cycleMap_adj {k k' : ℕ} (hk : 3 ≤ k) (hkk' : k ≤ k')
    (hko : k % 2 = 1) (hk'o : k' % 2 = 1) {i j : ℕ} (hi : i < k') (hj : j < k')
    (h : cycleAdj k' i j) : cycleAdj k (cycleMap k i) (cycleMap k j) := by
  rcases h with rfl | rfl
  · exact cycleMap_step hk hkk' hko hk'o hi
  · exact Or.symm (cycleMap_step hk hkk' hko hk'o hj)

def gmMap (k k' r r' : ℕ) (hk : 3 ≤ k) (hr : 1 ≤ r) (u : Fin (r' * k' + 1)) :
    Fin (r * k + 1) :=
  if h : u.val < r' * k' then
    let l := u.val / k'
    let i := u.val % k'
    let l' := if l ≤ r' - r then 0 else l - (r' - r)
    ⟨l' * k + cycleMap k i, by
      have hcomm : u.val < k' * r' := lt_of_lt_of_eq h (Nat.mul_comm r' k')
      have hl : l < r' := Nat.div_lt_of_lt_mul hcomm
      have hl' : l' < r := by
        dsimp [l']
        split_ifs <;> omega
      have hm : cycleMap k i < k := cycleMap_lt hk i
      have hmul : (l' + 1) * k ≤ r * k := Nat.mul_le_mul_right k hl'
      linarith⟩
  else
    ⟨r * k, by omega⟩

lemma gmMap_val_lt {k k' r r' : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r)
    (u : Fin (r' * k' + 1)) (h : u.val < r' * k') :
    (gmMap k k' r r' hk hr u).val =
      (if u.val / k' ≤ r' - r then 0 else u.val / k' - (r' - r)) * k +
        cycleMap k (u.val % k') := by
  unfold gmMap
  simp [h]

lemma gmMap_val_apex {k k' r r' : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r)
    (u : Fin (r' * k' + 1)) (h : u.val = r' * k') :
    (gmMap k k' r r' hk hr u).val = r * k := by
  unfold gmMap
  have hnot : ¬ u.val < r' * k' := by omega
  simp [hnot]

lemma gmMap_adj {k k' r r' : ℕ} (hk : 3 ≤ k) (hkk' : k ≤ k')
    (hko : k % 2 = 1) (hk'o : k' % 2 = 1) (hr : 1 ≤ r) (hrr' : r ≤ r')
    (u v : Fin (r' * k' + 1))
    (h : (genMycielski k' r').Adj u v) :
    (genMycielski k r).Adj (gmMap k k' r r' hk hr u) (gmMap k k' r r' hk hr v) := by
  rcases h with ⟨_, h⟩
  have hkpos : 0 < k := by omega
  have hk'pos : 0 < k' := by omega
  rcases h with ⟨hu, hv, hcy⟩ | ⟨hu, hv, hlev, hcy⟩ | ⟨hu, hv, htop⟩ | ⟨hv, hu, htop⟩
  · have hu' : u.val < r' * k' := by nlinarith
    have hv' : v.val < r' * k' := by nlinarith
    have hdu : u.val / k' = 0 := Nat.div_eq_of_lt hu
    have hdv : v.val / k' = 0 := Nat.div_eq_of_lt hv
    have hmu : u.val % k' = u.val := Nat.mod_eq_of_lt hu
    have hmv : v.val % k' = v.val := Nat.mod_eq_of_lt hv
    have hgu : (gmMap k k' r r' hk hr u).val = cycleMap k u.val := by
      rw [gmMap_val_lt hk hr u hu', hdu, hmu]
      simp
    have hgv : (gmMap k k' r r' hk hr v).val = cycleMap k v.val := by
      rw [gmMap_val_lt hk hr v hv', hdv, hmv]
      simp
    have hcy' := cycleMap_adj hk hkk' hko hk'o hu hv hcy
    have hltu := cycleMap_lt hk u.val
    have hltv := cycleMap_lt hk v.val
    have hne : gmMap k k' r r' hk hr u ≠ gmMap k k' r r' hk hr v := by
      intro heq
      have := congrArg Fin.val heq
      rw [hgu, hgv] at this
      exact cycleAdj_ne hk hltu hltv hcy' this
    refine ⟨hne, Or.inl ⟨?_, ?_, ?_⟩⟩
    · rw [hgu]; exact hltu
    · rw [hgv]; exact hltv
    · rw [hgu, hgv]; exact hcy'
  · have hgu := gmMap_val_lt hk hr u hu
    have hgv := gmMap_val_lt hk hr v hv
    set lu := u.val / k'
    set lv := v.val / k'
    set lu' := if lu ≤ r' - r then 0 else lu - (r' - r)
    set lv' := if lv ≤ r' - r then 0 else lv - (r' - r)
    have hlu : lu < r' := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu (Nat.mul_comm r' k'))
    have hlv : lv < r' := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hv (Nat.mul_comm r' k'))
    have hlu' : lu' < r := by dsimp [lu']; split_ifs <;> omega
    have hlv' : lv' < r := by dsimp [lv']; split_ifs <;> omega
    have hmu : cycleMap k (u.val % k') < k := cycleMap_lt hk _
    have hmv : cycleMap k (v.val % k') < k := cycleMap_lt hk _
    have hcy' : cycleAdj k (cycleMap k (u.val % k')) (cycleMap k (v.val % k')) :=
      cycleMap_adj hk hkk' hko hk'o (Nat.mod_lt _ hk'pos) (Nat.mod_lt _ hk'pos) hcy
    have hdivu : (gmMap k k' r r' hk hr u).val / k = lu' := by
      rw [hgu, mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hmu, add_zero]
    have hmodu : (gmMap k k' r r' hk hr u).val % k = cycleMap k (u.val % k') := by
      rw [hgu, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmu]
    have hdivv : (gmMap k k' r r' hk hr v).val / k = lv' := by
      rw [hgv, mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hmv, add_zero]
    have hmodv : (gmMap k k' r r' hk hr v).val % k = cycleMap k (v.val % k') := by
      rw [hgv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmv]
    by_cases hbot : lu' = 0 ∧ lv' = 0
    · have hgu0 : (gmMap k k' r r' hk hr u).val = cycleMap k (u.val % k') := by
        rw [hgu, hbot.1]; simp
      have hgv0 : (gmMap k k' r r' hk hr v).val = cycleMap k (v.val % k') := by
        rw [hgv, hbot.2]; simp
      have hne : gmMap k k' r r' hk hr u ≠ gmMap k k' r r' hk hr v := by
        intro heq
        have := congrArg Fin.val heq
        rw [hgu0, hgv0] at this
        exact cycleAdj_ne hk hmu hmv hcy' this
      refine ⟨hne, Or.inl ⟨?_, ?_, ?_⟩⟩
      · rw [hgu0]; exact hmu
      · rw [hgv0]; exact hmv
      · rw [hgu0, hgv0]; exact hcy'
    · have hlev' : lu' + 1 = lv' ∨ lv' + 1 = lu' := by
        dsimp [lu', lv'] at hbot ⊢
        split_ifs at hbot ⊢ <;> omega
      have hne : gmMap k k' r r' hk hr u ≠ gmMap k k' r r' hk hr v := by
        intro heq
        have := congrArg (fun x => x.val / k) heq
        rw [hdivu, hdivv] at this
        omega
      refine ⟨hne, Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩
      · rw [hgu]; have : (lu' + 1) * k ≤ r * k := Nat.mul_le_mul_right k hlu'; linarith
      · rw [hgv]; have : (lv' + 1) * k ≤ r * k := Nat.mul_le_mul_right k hlv'; linarith
      · rw [hdivu, hdivv]; exact hlev'
      · rw [hmodu, hmodv]; exact hcy'
  · have hgu := gmMap_val_apex hk hr u hu
    have hgv := gmMap_val_lt hk hr v hv
    have hmv : cycleMap k (v.val % k') < k := cycleMap_lt hk _
    have hlv' : (if v.val / k' ≤ r' - r then 0 else v.val / k' - (r' - r)) = r - 1 := by
      split_ifs <;> omega
    have hgv' : (gmMap k k' r r' hk hr v).val = (r - 1) * k + cycleMap k (v.val % k') := by
      rw [hgv, hlv']
    have hltv : (gmMap k k' r r' hk hr v).val < r * k := by
      rw [hgv']
      have : (r - 1 + 1) * k = r * k := by congr 1; omega
      linarith
    have hdivv : (gmMap k k' r r' hk hr v).val / k = r - 1 := by
      rw [hgv', mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hmv, add_zero]
    have hne : gmMap k k' r r' hk hr u ≠ gmMap k k' r r' hk hr v := by
      intro heq
      have := congrArg Fin.val heq
      omega
    refine ⟨hne, Or.inr (Or.inr (Or.inl ⟨hgu, hltv, ?_⟩))⟩
    rw [hdivv]; omega
  · have hgv := gmMap_val_apex hk hr v hv
    have hgu := gmMap_val_lt hk hr u hu
    have hmu : cycleMap k (u.val % k') < k := cycleMap_lt hk _
    have hlu' : (if u.val / k' ≤ r' - r then 0 else u.val / k' - (r' - r)) = r - 1 := by
      split_ifs <;> omega
    have hgu' : (gmMap k k' r r' hk hr u).val = (r - 1) * k + cycleMap k (u.val % k') := by
      rw [hgu, hlu']
    have hltu : (gmMap k k' r r' hk hr u).val < r * k := by
      rw [hgu']
      have : (r - 1 + 1) * k = r * k := by congr 1; omega
      linarith
    have hdivu : (gmMap k k' r r' hk hr u).val / k = r - 1 := by
      rw [hgu', mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hmu, add_zero]
    have hne : gmMap k k' r r' hk hr u ≠ gmMap k k' r r' hk hr v := by
      intro heq
      have := congrArg Fin.val heq
      omega
    refine ⟨hne, Or.inr (Or.inr (Or.inr ⟨hgv, hltu, ?_⟩))⟩
    rw [hdivu]; omega

end PEqualNP.Outside.L_pcx_764

theorem PEqualNP.Outside.L_pcx_764 :
  ∀ k k' r r' D : ℕ, 3 ≤ k → k ≤ k' → k % 2 = 1 → k' % 2 = 1 → 1 ≤ r → r ≤ r' →
  PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski k' r')) D →
  PEqualNP.ProofComplexity.PC3Refutable (PEqualNP.ProofComplexity.color3System (PEqualNP.ProofComplexity.genMycielski k r)) D := by
  intro k k' r r' D hk hkk' hko hk'o hr hrr' href
  exact PEqualNP.Outside.L_pcx_764.rename_refutable
    (PEqualNP.Outside.L_pcx_764.gmMap k k' r r' hk hr)
    (PEqualNP.Outside.L_pcx_764.gmMap_adj hk hkk' hko hk'o hr hrr')
    D href
