import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6956_aux

def W : List ℕ := [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2]

def bitT (x : Fin 6 → Bool) : Bool :=
  Nat.testBit ((1834928149 : Nat) + (2619473699 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)

def wt (x : Fin 6 → Bool) : ℕ := W.getD (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) 0

def cov (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop := ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

instance (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Decidable (cov c x) := by unfold cov; infer_instance

theorem hW0 : ∀ x : Fin 6 → Bool, bitT x = false → wt x = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hcube : ∀ c : Fin 6 → Fin 3, (∀ x : Fin 6 → Bool, cov c x → bitT x = true) →
    (∑ x : Fin 6 → Bool, if cov c x then wt x else 0) ≤ 2 := by decide +kernel

theorem hsum : 28 < ∑ x : Fin 6 → Bool, wt x := by decide +kernel

end PEqualNP.Outside.L_lib_6956_aux

open PEqualNP.Outside.L_lib_6956_aux in
theorem PEqualNP.Outside.L_lib_6956 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1834928149 : Nat) + (2619473699 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro hx
  obtain ⟨cover, hcard, h⟩ := hx
  have hin : ∀ c ∈ cover, ∀ x : Fin 6 → Bool, cov c x → bitT x = true := fun c hc x hcx => (h x).2 ⟨c, hc, hcx⟩
  have h1 : ∀ x : Fin 6 → Bool, wt x ≤ ∑ c ∈ cover, (if cov c x then wt x else 0) := by
    intro x
    by_cases hb : bitT x = true
    · obtain ⟨c, hc, hcx⟩ := (h x).1 hb
      have hs := Finset.single_le_sum (f := fun c : Fin 6 → Fin 3 => if cov c x then wt x else 0)
        (fun _ _ => Nat.zero_le _) hc
      have e : (if cov c x then wt x else 0) = wt x := ite_eq_left_iff.mpr (fun hn => absurd hcx hn)
      rw [e] at hs; exact hs
    · rw [hW0 x ((Bool.not_eq_true _).mp hb)]; exact Nat.zero_le _
  have h2 : ∑ x : Fin 6 → Bool, wt x ≤ ∑ c ∈ cover, ∑ x : Fin 6 → Bool, (if cov c x then wt x else 0) := by
    rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun x _ => h1 x)
  have h3 : ∑ c ∈ cover, ∑ x : Fin 6 → Bool, (if cov c x then wt x else 0) ≤ cover.card * 2 := by
    have := Finset.sum_le_card_nsmul cover (fun c => ∑ x : Fin 6 → Bool, (if cov c x then wt x else 0)) 2
      (fun c hc => hcube c (hin c hc))
    simpa [smul_eq_mul] using this
  have h4 := hsum
  omega
