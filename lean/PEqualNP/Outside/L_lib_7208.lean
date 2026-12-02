import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7208

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2500674583 : Nat) + (2843364212 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 16 → Nat := ![1, 4, 10, 16, 19, 28, 31, 34, 37, 41, 46, 49, 54, 56, 59, 61]
def missing : Fin 16 → Fin 16 → Nat := ![![0, 5, 11, 17, 17, 29, 29, 35, 33, 33, 47, 33, 55, 57, 57, 57], ![5, 0, 12, 20, 23, 20, 30, 32, 5, 45, 44, 48, 22, 60, 62, 60], ![11, 12, 0, 8, 27, 30, 30, 42, 47, 42, 42, 58, 62, 58, 58, 62], ![17, 20, 8, 0, 17, 20, 30, 50, 48, 57, 62, 48, 50, 48, 58, 60], ![17, 23, 27, 17, 0, 30, 27, 50, 55, 57, 62, 17, 55, 58, 27, 57], ![29, 20, 30, 20, 30, 0, 30, 62, 60, 60, 62, 60, 62, 60, 62, 60], ![29, 30, 30, 30, 27, 30, 0, 62, 55, 57, 62, 57, 62, 62, 27, 29], ![35, 32, 42, 50, 50, 62, 62, 0, 39, 42, 42, 50, 50, 58, 58, 62], ![33, 5, 47, 48, 55, 60, 55, 39, 0, 45, 47, 33, 55, 60, 57, 45], ![33, 45, 42, 57, 57, 60, 57, 42, 45, 0, 47, 57, 62, 57, 57, 57], ![47, 44, 42, 62, 62, 62, 62, 42, 47, 47, 0, 62, 62, 62, 62, 62], ![33, 48, 58, 48, 17, 60, 57, 50, 33, 57, 62, 0, 55, 57, 57, 57], ![55, 22, 62, 50, 55, 62, 62, 50, 55, 62, 62, 55, 0, 62, 62, 62], ![57, 60, 58, 48, 58, 60, 62, 58, 60, 57, 62, 57, 62, 0, 58, 60], ![57, 62, 58, 58, 27, 62, 27, 58, 57, 57, 62, 57, 62, 58, 0, 57], ![57, 60, 62, 60, 57, 60, 29, 62, 45, 57, 62, 57, 62, 60, 57, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside : ∀ i : Fin 16, label (pt (positive i)) := by
  unfold label
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ i j : Fin 16, i ≠ j →
    ¬label (pt (missing i j)) ∧ ∀ h : Fin 6, pt (missing i j) h = pt (positive i) h ∨ pt (missing i j) h = pt (positive j) h := by
  unfold label
  decide +kernel

end PEqualNP.Outside.L_lib_7208

open PEqualNP.Outside.L_lib_7208 in
theorem PEqualNP.Outside.L_lib_7208 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2500674583 : Nat) + (2843364212 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro H
  obtain ⟨cov,hsize,heq⟩ := H
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at heq
  have select (i : Fin 16) : ∃ c : ↥cov, fits c.val (pt (positive i)) := by
    obtain ⟨c,hc,hf⟩ := (heq _).mp (inside i)
    exact ⟨⟨c,hc⟩,hf⟩
  choose g hg using select
  have inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    obtain ⟨hbad,hrow⟩ := apart i j hne
    apply hbad
    apply (heq _).mpr
    refine ⟨(g i).val, (g i).property, ?_⟩
    intro h
    rcases hrow h with e | e
    · rw [e]
      exact hg i h
    · rw [e, hij]
      exact hg j h
  have bound := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin, Fintype.card_coe] at bound
  omega
