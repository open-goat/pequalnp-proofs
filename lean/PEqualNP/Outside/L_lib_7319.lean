import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7319_aux

theorem mob : ∀ T S : Finset (Fin 4),
    (∑ v ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter (fun v => ∀ j, v j = true → j ∈ T),
      Finset.prod S (fun j : Fin 4 => if v j = true then (1 : ZMod 2) else (0 : ZMod 2)))
      = if S = T then 1 else 0 := by
  decide +kernel

theorem hcard : ∀ W : Finset (Fin 4), W ≠ ∅ → W ≠ Finset.univ →
    (W.card = 1 ∨ W.card = 2 ∨ W.card = 3) := by
  decide

end PEqualNP.Outside.L_lib_7319_aux

open PEqualNP.Outside.L_lib_7319_aux in
theorem PEqualNP.Outside.L_lib_7319 :
let hammingWeight (v : Fin 4 → Bool) : ℕ := ((Finset.univ : Finset (Fin 4)).filter (fun i : Fin 4 => v i = true)).card
let mu (v : Fin 4 → Bool) : ℚ :=
  if hammingWeight v = 0 then (0 : ℚ)
  else if hammingWeight v = 1 then (3 : ℚ) / 32
  else if hammingWeight v = 2 then (2 : ℚ) / 32
  else if hammingWeight v = 3 then (1 : ℚ) / 32
  else (4 : ℚ) / 32
let walsh (S : Finset (Fin 4)) (v : Fin 4 → Bool) : ℚ :=
  Finset.prod S (fun k : Fin 4 => if v k = true then (-1 : ℚ) else (1 : ℚ))
let evalF2 (coeff : Finset (Fin 4) → ZMod 2) (v : Fin 4 → Bool) : ZMod 2 :=
  Finset.sum (Finset.univ : Finset (Finset (Fin 4))) (fun T : Finset (Fin 4) =>
    coeff T * Finset.prod T (fun j : Fin 4 => if v j = true then (1 : ZMod 2) else (0 : ZMod 2)))
(mu (fun _ : Fin 4 => false) = (0 : ℚ)) ∧
(∀ y : Fin 4 → Bool, (∃ a : Fin 4, y a = true) → (0 : ℚ) < mu y) ∧
(Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) mu = (1 : ℚ)) ∧
(∀ U : Finset (Fin 4), (U.card = 1 ∨ U.card = 2 ∨ U.card = 4) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh U z) = (0 : ℚ)) ∧
(∀ V : Finset (Fin 4), V.card = 3 →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun z : Fin 4 → Bool => mu z * walsh V z) = (-1 : ℚ) / 4) ∧
(∀ c : Finset (Fin 4) → ZMod 2,
  (∀ R : Finset (Fin 4), 3 < R.card → c R = (0 : ZMod 2)) →
  (∀ p : Fin 4 → Bool, (0 : ℚ) < mu p → evalF2 c p = (0 : ZMod 2)) →
  ∀ Q : Finset (Fin 4), c Q = (0 : ZMod 2)) ∧
(∀ nu : (Fin 4 → Bool) → ℚ,
  nu (fun _ : Fin 4 => false) = (0 : ℚ) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) nu = (1 : ℚ) →
  (∀ W : Finset (Fin 4), (W.card = 1 ∨ W.card = 2 ∨ W.card = 3) →
    Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun q : Fin 4 → Bool => nu q * walsh W q) = (0 : ℚ)) →
  Finset.sum (Finset.univ : Finset (Fin 4 → Bool)) (fun r : Fin 4 → Bool => nu r * walsh (Finset.univ : Finset (Fin 4)) r) = (-1 : ℚ)) := by
  intro hammingWeight mu walsh evalF2
  have h2 : ∀ y : Fin 4 → Bool, y ≠ (fun _ => false) → (0 : ℚ) < mu y := by
    simp only [mu, hammingWeight]; decide +kernel
  refine ⟨by simp only [mu, hammingWeight]; decide +kernel,
    fun y ⟨a, ha⟩ => h2 y (fun h => by rw [h] at ha; simp at ha),
    by simp only [mu, hammingWeight]; decide +kernel,
    by simp only [mu, hammingWeight, walsh]; decide +kernel,
    by simp only [mu, hammingWeight, walsh]; decide +kernel, ?_, ?_⟩
  · intro c hR hp Q
    have key : ∀ T, c T = evalF2 c (fun _ => false) := by
      intro T
      have e1 : c T = ∑ v ∈ (Finset.univ : Finset (Fin 4 → Bool)).filter
          (fun v => ∀ j, v j = true → j ∈ T), evalF2 c v := by
        simp only [evalF2]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, mob T]
        simp
      rw [e1, Finset.sum_eq_single (fun _ => false)]
      · intro b _ hb; exact hp b (h2 b hb)
      · intro h; exact absurd (by simp) h
    rw [key Q, ← key Finset.univ]; exact hR _ (by decide)
  · intro nu h0 h1 hW
    have hw : ∀ v : Fin 4 → Bool, ∑ W : Finset (Fin 4), walsh W v
        = if v = (fun _ => false) then 16 else 0 := by
      simp only [walsh]; decide +kernel
    have tot : ∑ W : Finset (Fin 4), ∑ q, nu q * walsh W q = 0 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hw]; simp [h0]
    rw [Fintype.sum_eq_add ∅ Finset.univ (by decide)
      (fun W ⟨a, b⟩ => hW W (hcard W a b))] at tot
    have e : ∑ q, nu q * walsh ∅ q = 1 := by simp [walsh, h1]
    linarith
