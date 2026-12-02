import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7090

def pt (p : Nat) (i : Fin 6) : Bool := p.testBit i.val
def label (a : Fin 6 → Bool) : Prop :=
  Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (∑ i : Fin 6, if a i then 2 ^ (i : Nat) else 0) = true
def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)
def positive : Fin 14 → Nat := ![8, 13, 14, 17, 18, 28, 31, 32, 39, 43, 51, 52, 57, 62]
def missing : Fin 14 → Fin 14 → Nat := ![![0, 12, 12, 0, 2, 12, 30, 40, 47, 42, 59, 60, 56, 60], ![12, 0, 15, 29, 30, 29, 29, 45, 47, 47, 63, 61, 61, 63], ![12, 15, 0, 30, 30, 30, 30, 44, 47, 47, 63, 60, 63, 30], ![0, 29, 30, 0, 19, 29, 29, 49, 55, 59, 49, 53, 49, 63], ![2, 30, 30, 19, 0, 30, 30, 48, 55, 59, 19, 48, 59, 30], ![12, 29, 30, 29, 30, 0, 30, 60, 63, 63, 63, 60, 61, 60], ![30, 29, 30, 29, 30, 30, 0, 63, 63, 63, 63, 63, 63, 63], ![40, 45, 44, 49, 48, 60, 63, 0, 37, 42, 49, 48, 56, 60], ![47, 47, 47, 55, 55, 63, 63, 37, 0, 47, 55, 55, 63, 63], ![42, 47, 47, 59, 59, 63, 63, 42, 47, 0, 59, 63, 59, 63], ![59, 63, 63, 49, 19, 63, 63, 49, 55, 59, 0, 55, 59, 63], ![60, 61, 60, 53, 48, 60, 63, 48, 55, 63, 55, 0, 61, 60], ![56, 61, 63, 49, 59, 61, 63, 56, 63, 59, 59, 61, 0, 63], ![60, 63, 30, 63, 30, 60, 63, 60, 63, 63, 63, 60, 63, 0]]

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

end PEqualNP.Outside.L_lib_7090

open PEqualNP.Outside.L_lib_7090 in
theorem PEqualNP.Outside.L_lib_7090 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2669111290 : Nat) + (1180453595 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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
