import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7180

def tbl : Nat := (3549054340 : Nat) + (4143705054 : Nat) * 4294967296

def toVec (k : Fin 64) : Fin 6 → Bool := fun i => Nat.testBit k.val i.val

def fooling : Finset (Fin 64) :=
  {⟨7, by omega⟩, ⟨10, by omega⟩, ⟨19, by omega⟩, ⟨25, by omega⟩, ⟨28, by omega⟩,
   ⟨31, by omega⟩, ⟨33, by omega⟩, ⟨34, by omega⟩, ⟨36, by omega⟩, ⟨40, by omega⟩,
   ⟨45, by omega⟩, ⟨46, by omega⟩, ⟨48, by omega⟩, ⟨58, by omega⟩}

lemma code_toVec (k : Fin 64) :
    (∑ i : Fin 6, if toVec k i then 2 ^ (i : Nat) else 0) = k.val := by
  revert k
  decide

lemma fooling_card : fooling.card = 14 := by decide

lemma fooling_ones : ∀ a ∈ fooling, Nat.testBit tbl a.val = true := by decide

set_option maxRecDepth 100000 in
lemma fooling_sep :
    ∀ a ∈ fooling, ∀ b ∈ fooling, a ≠ b →
      ∃ z : Fin 64, Nat.testBit tbl z.val = false ∧
        ∀ i : Fin 6, toVec a i = toVec b i → toVec z i = toVec a i := by
  decide

end PEqualNP.Outside.L_lib_7180

theorem PEqualNP.Outside.L_lib_7180 :
¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3549054340 : Nat) + (4143705054 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  classical
  rintro ⟨cover, hcard, hcov⟩
  have hex : ∀ a : { x // x ∈ PEqualNP.Outside.L_lib_7180.fooling },
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if PEqualNP.Outside.L_lib_7180.toVec a.val i then 1 else 0) := by
    intro a
    have h1 := PEqualNP.Outside.L_lib_7180.fooling_ones a.val a.prop
    rw [← PEqualNP.Outside.L_lib_7180.code_toVec a.val] at h1
    exact (hcov (PEqualNP.Outside.L_lib_7180.toVec a.val)).mp h1
  choose pick hpick_mem hpick_cov using hex
  have hinj : Function.Injective pick := by
    intro a b hab
    by_contra hne
    have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
    obtain ⟨z, hz0, hzagree⟩ := PEqualNP.Outside.L_lib_7180.fooling_sep a.val a.prop b.val b.prop hne'
    have hz_cov : ∀ i : Fin 6, pick a i = (2 : Fin 3) ∨ pick a i = (if PEqualNP.Outside.L_lib_7180.toVec z i then 1 else 0) := by
      intro i
      have ha := hpick_cov a i
      have hb := hpick_cov b i
      rw [← hab] at hb
      by_cases h2 : pick a i = (2 : Fin 3)
      · exact Or.inl h2
      · right
        have ha' : pick a i = (if PEqualNP.Outside.L_lib_7180.toVec a.val i then 1 else 0) := ha.resolve_left h2
        have hb' : pick a i = (if PEqualNP.Outside.L_lib_7180.toVec b.val i then 1 else 0) := hb.resolve_left h2
        have hveq : PEqualNP.Outside.L_lib_7180.toVec a.val i = PEqualNP.Outside.L_lib_7180.toVec b.val i := by
          cases h1 : PEqualNP.Outside.L_lib_7180.toVec a.val i <;>
          cases h2' : PEqualNP.Outside.L_lib_7180.toVec b.val i <;>
          simp [h1, h2'] at ha' hb'
          · rfl
          · rw [ha'] at hb'; exact absurd hb' (by decide)
          · rw [ha'] at hb'; exact absurd hb' (by decide)
          · rfl
        rw [hzagree i hveq, ha']
    have hz_true : Nat.testBit PEqualNP.Outside.L_lib_7180.tbl z.val = true := by
      rw [← PEqualNP.Outside.L_lib_7180.code_toVec z]
      exact (hcov (PEqualNP.Outside.L_lib_7180.toVec z)).mpr ⟨pick a, hpick_mem a, hz_cov⟩
    rw [hz0] at hz_true
    exact Bool.false_ne_true hz_true
  have hle : Fintype.card { x // x ∈ PEqualNP.Outside.L_lib_7180.fooling } ≤ cover.card := by
    have hsub : Finset.univ.image pick ⊆ cover := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨a, _, rfl⟩ := hc
      exact hpick_mem a
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h1
    exact h1
  rw [Fintype.card_coe, PEqualNP.Outside.L_lib_7180.fooling_card] at hle
  omega
