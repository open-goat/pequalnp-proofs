import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7028

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2701059364 : Nat) + (3902678781 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![5, 8, 15, 23, 32, 39, 41, 42, 49, 50, 52, 59, 61, 62]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 12, 7, 7, 33, 7, 33, 47, 53, 54, 53, 57, 53, 60], ![12, 0, 12, 30, 40, 47, 40, 40, 57, 58, 60, 58, 60, 60], ![7, 12, 0, 7, 47, 47, 47, 47, 57, 58, 60, 47, 47, 47], ![7, 30, 7, 0, 54, 7, 57, 58, 53, 54, 54, 27, 53, 54], ![33, 40, 47, 54, 0, 33, 40, 40, 48, 48, 48, 58, 60, 60], ![7, 47, 47, 7, 33, 0, 47, 47, 53, 54, 54, 47, 53, 54], ![33, 40, 47, 57, 40, 47, 0, 43, 57, 58, 60, 57, 57, 60], ![47, 40, 47, 58, 40, 47, 43, 0, 58, 58, 60, 58, 60, 58], ![53, 57, 57, 53, 48, 53, 57, 58, 0, 48, 53, 57, 57, 60], ![54, 58, 58, 54, 48, 54, 58, 58, 48, 0, 54, 58, 60, 58], ![53, 60, 60, 54, 48, 54, 60, 60, 53, 54, 0, 60, 60, 60], ![57, 58, 47, 27, 58, 47, 57, 58, 57, 58, 60, 0, 57, 58], ![53, 60, 47, 53, 60, 53, 57, 60, 57, 60, 60, 57, 0, 60], ![60, 60, 47, 54, 60, 54, 60, 58, 60, 58, 60, 58, 60, 0]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem inside : ∀ i : Fin 14, label (pt (positive i)) := by
  unfold label
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem apart : ∀ i j : Fin 14, i ≠ j →
    ¬label (pt (missing i j)) ∧ ∀ h : Fin 6, pt (missing i j) h = pt (positive i) h ∨ pt (missing i j) h = pt (positive j) h := by
  unfold label
  decide +kernel

end PEqualNP.Outside.L_lib_7028

open PEqualNP.Outside.L_lib_7028 in
theorem PEqualNP.Outside.L_lib_7028 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2701059364 : Nat) + (3902678781 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro H
  obtain ⟨cov,hsize,heq⟩ := H
  change ∀ x, label x ↔ ∃ c ∈ cov, fits c x at heq
  have select (i : Fin 14) : ∃ c : ↥cov, fits c.val (pt (positive i)) := by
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
