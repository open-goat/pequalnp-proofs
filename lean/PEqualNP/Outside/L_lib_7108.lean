import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7108

def wt : List Nat := [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0]

def bits (n : Fin 64) : Fin 6 → Bool := fun i => Nat.testBit n.val i.val

def mem (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

instance (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Decidable (mem c x) := by
  unfold mem; infer_instance

theorem code_bits : ∀ n : Fin 64, (∑ i : Fin 6, if bits n i then 2 ^ (i : Nat) else 0) = n.val := by
  decide +kernel

theorem wt_pos : ∀ n : Fin 64, 0 < wt.getD n.val 0 → Nat.testBit ((2673749704 : Nat) + (1698595951 : Nat) * 4294967296) n.val = true := by
  decide +kernel

theorem wt_total : (∑ n : Fin 64, wt.getD n.val 0) = 33 := by
  decide +kernel

theorem cube_bound : ∀ c : Fin 6 → Fin 3, (∀ n : Fin 64, mem c (bits n) → Nat.testBit ((2673749704 : Nat) + (1698595951 : Nat) * 4294967296) n.val = true) →
    (∑ n : Fin 64, if mem c (bits n) then wt.getD n.val 0 else 0) ≤ 2 := by
  decide +kernel

end PEqualNP.Outside.L_lib_7108

open PEqualNP.Outside.L_lib_7108 in
theorem PEqualNP.Outside.L_lib_7108 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2673749704 : Nat) + (1698595951 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have hin : ∀ c ∈ cover, ∀ n : Fin 64, mem c (bits n) → Nat.testBit ((2673749704 : Nat) + (1698595951 : Nat) * 4294967296) n.val = true := by
    intro c hc n hm
    have := (h (bits n)).2 ⟨c, hc, hm⟩
    rwa [code_bits n] at this
  have step1 : ∀ n : Fin 64, wt.getD n.val 0 ≤ ∑ c ∈ cover, (if mem c (bits n) then wt.getD n.val 0 else 0) := by
    intro n
    by_cases hw : 0 < wt.getD n.val 0
    · have hT := wt_pos n hw
      rw [← code_bits n] at hT
      obtain ⟨c, hc, hm⟩ := (h (bits n)).1 hT
      have := Finset.single_le_sum (f := fun c => if mem c (bits n) then wt.getD n.val 0 else 0)
        (fun _ _ => Nat.zero_le _) hc
      have hm' : mem c (bits n) := hm
      simp only [hm', ↓reduceIte] at this
      exact this
    · omega
  have step2 : (∑ n : Fin 64, wt.getD n.val 0) ≤ ∑ c ∈ cover, ∑ n : Fin 64, (if mem c (bits n) then wt.getD n.val 0 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun n _ => step1 n)
  have step3 : (∑ c ∈ cover, ∑ n : Fin 64, (if mem c (bits n) then wt.getD n.val 0 else 0)) ≤ ∑ c ∈ cover, 2 :=
    Finset.sum_le_sum (fun c hc => cube_bound c (hin c hc))
  rw [wt_total] at step2
  simp only [Finset.sum_const, smul_eq_mul] at step3
  omega
