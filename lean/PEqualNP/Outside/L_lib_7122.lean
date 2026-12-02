import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7122_aux

def pts : List ℕ := [2, 5, 12, 15, 23, 27, 29, 35, 38, 41, 42, 49, 50, 63]

def zs : List ℕ := [0, 7, 10, 11, 22, 26, 31, 34, 34, 43, 34, 51, 34, 59, 7, 0, 13, 13, 21, 31, 21, 37, 37, 37, 46, 37, 54, 37, 10, 13, 0, 13, 31, 31, 28, 46, 46, 44, 46, 60, 60, 60, 11, 13, 13, 0, 31, 31, 31, 43, 46, 43, 46, 59, 59, 31, 22, 21, 31, 31, 0, 31, 31, 51, 54, 59, 59, 51, 54, 31, 26, 31, 31, 31, 31, 0, 31, 59, 59, 59, 59, 59, 59, 59, 31, 21, 28, 31, 31, 31, 0, 59, 60, 57, 60, 57, 60, 31, 34, 37, 46, 43, 51, 59, 59, 0, 34, 43, 43, 51, 51, 59, 34, 37, 46, 46, 54, 59, 60, 34, 0, 46, 46, 54, 54, 54, 43, 37, 44, 43, 59, 59, 57, 43, 46, 0, 43, 57, 59, 59, 34, 46, 46, 46, 59, 59, 60, 43, 46, 43, 0, 59, 34, 59, 51, 37, 60, 59, 51, 59, 57, 51, 54, 57, 59, 0, 51, 59, 34, 54, 60, 59, 54, 59, 60, 51, 54, 59, 34, 51, 0, 59, 59, 37, 60, 31, 31, 59, 31, 59, 54, 59, 59, 59, 59, 0]

def P (j : Fin 14) : Fin 6 → Bool := fun i => (pts.getD j.val 0).testBit i.val

def Zp (j k : Fin 14) : Fin 6 → Bool := fun i => (zs.getD (j.val * 14 + k.val) 0).testBit i.val

def bitT (x : Fin 6 → Bool) : Bool :=
  Nat.testBit ((713871487 : Nat) + (3852969930 : Nat) * 4294967296) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)

def cov (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop := ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

theorem hP : ∀ j : Fin 14, bitT (P j) = true := by decide +kernel

theorem hZ : ∀ j k : Fin 14, j ≠ k → bitT (Zp j k) = false := by decide +kernel

theorem hspan : ∀ j k : Fin 14, j ≠ k → ∀ i : Fin 6, P j i = P k i → Zp j k i = P j i := by decide +kernel

theorem one (ci : Fin 3) (u v w : Bool) (hu : ci = 2 ∨ ci = if u then 1 else 0)
    (hv : ci = 2 ∨ ci = if v then 1 else 0) (h : u = v → w = u) : ci = 2 ∨ ci = if w then 1 else 0 := by
  revert ci; cases u <;> cases v <;> cases w <;> simp_all

theorem span (c : Fin 6 → Fin 3) (a b z : Fin 6 → Bool) (ha : cov c a) (hb : cov c b)
    (h : ∀ i, a i = b i → z i = a i) : cov c z := fun i => one (c i) (a i) (b i) (z i) (ha i) (hb i) (h i)

end PEqualNP.Outside.L_lib_7122_aux

open PEqualNP.Outside.L_lib_7122_aux in
theorem PEqualNP.Outside.L_lib_7122 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((713871487 : Nat) + (3852969930 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro hx
  obtain ⟨cover, hcard, h⟩ := hx
  have hc : ∀ j : Fin 14, ∃ c ∈ cover, cov c (P j) := fun j => (h (P j)).1 (hP j)
  choose f hf hfc using hc
  have inj : ∀ j k, f j = f k → j = k := by
    intro j k e
    by_contra hne
    have hz : cov (f j) (Zp j k) := span _ _ _ _ (hfc j) (by rw [e]; exact hfc k) (hspan j k hne)
    have h2 := (h (Zp j k)).2 ⟨f j, hf j, hz⟩
    have h3 := hZ j k hne
    unfold bitT at h3
    rw [h3] at h2
    exact Bool.false_ne_true h2
  have hle : (Finset.univ : Finset (Fin 14)).card ≤ cover.card :=
    Finset.card_le_card_of_injOn f (by intro j _; exact hf j) (by intro j _ k _ e; exact inj j k e)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega
