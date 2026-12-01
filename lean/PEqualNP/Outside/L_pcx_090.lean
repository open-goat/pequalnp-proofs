import Mathlib

namespace PEqualNP.Outside.L_pcx_090_aux

abbrev V := Fin 4 → ZMod 2

def polar (u v : V) : ZMod 2 :=
  u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma finite_polar : ∀ u v w : V,
    u ≠ 0 → v ≠ 0 → v ≠ u →
    polar u v = 0 → polar u w = 0 → polar v w = 0 →
    w = 0 ∨ w = u ∨ w = v ∨ w = u + v := by
  decide

lemma orthogonal_card (S : Set V)
    (h : ∀ u ∈ S, ∀ v ∈ S, polar u v = 0) : S.ncard ≤ 4 := by
  classical
  have cover : ∃ u v : V, S ⊆ {0, u, v, u + v} := by
    by_cases hu : ∃ u ∈ S, u ≠ 0
    · obtain ⟨u, huS, hu⟩ := hu
      by_cases hv : ∃ v ∈ S, v ≠ 0 ∧ v ≠ u
      · obtain ⟨v, hvS, hv0, hvu⟩ := hv
        refine ⟨u, v, ?_⟩
        intro w hw
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          finite_polar u v w hu hv0 hvu (h u huS v hvS) (h u huS w hw) (h v hvS w hw)
      · refine ⟨u, 0, ?_⟩
        intro w hw
        by_cases hw0 : w = 0
        · simp [hw0]
        · have hwu : w = u := by
            by_contra hn
            exact hv ⟨w, hw, hw0, hn⟩
          simp [hwu]
    · refine ⟨0, 0, ?_⟩
      intro w hw
      have hw0 : w = 0 := by
        by_contra hn
        exact hu ⟨w, hw, hn⟩
      simp [hw0]
  obtain ⟨u, v, hcover⟩ := cover
  have h₁ := Set.ncard_insert_le (0 : V) ({u, v, u + v} : Set V)
  have h₂ := Set.ncard_insert_le u ({v, u + v} : Set V)
  have h₃ := Set.ncard_insert_le v ({u + v} : Set V)
  have h₄ : Set.ncard ({u + v} : Set V) = 1 := Set.ncard_singleton _
  have hbound := Set.ncard_le_ncard hcover
  omega
end PEqualNP.Outside.L_pcx_090_aux

theorem PEqualNP.Outside.L_pcx_090 :
    ∀ (A : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2)) (c : ZMod 2),
      (∀ y ∈ A, y 0 * y 1 + y 2 * y 3 = c) →
      Set.ncard (A : Set (Fin 4 → ZMod 2)) ≤ 4 := by
  classical
  intro A c hc
  by_cases hA : (A : Set (Fin 4 → ZMod 2)).Nonempty
  · obtain ⟨a, ha⟩ := hA
    have hpolar : ∀ u ∈ A.direction, ∀ v ∈ A.direction,
        PEqualNP.Outside.L_pcx_090_aux.polar u v = 0 := by
      intro u hu v hv
      have hau : u + a ∈ A := A.vadd_mem_of_mem_direction hu ha
      have hav : v + a ∈ A := A.vadd_mem_of_mem_direction hv ha
      have hauv : (u + v) + a ∈ A :=
        A.vadd_mem_of_mem_direction (A.direction.add_mem hu hv) ha
      have h₀ := hc a ha
      have h₁ := hc (u + a) hau
      have h₂ := hc (v + a) hav
      have h₃ := hc ((u + v) + a) hauv
      simp only [Pi.add_apply] at h₁ h₂ h₃
      dsimp [PEqualNP.Outside.L_pcx_090_aux.polar]
      linear_combination h₃ - h₁ - h₂ + h₀
    have hbound := PEqualNP.Outside.L_pcx_090_aux.orthogonal_card
      (A.direction : Set (Fin 4 → ZMod 2)) hpolar
    apply le_trans (Set.ncard_le_ncard_of_injOn (fun y => y - a) ?_ ?_) hbound
    · intro y hy
      exact A.vsub_mem_direction hy ha
    · intro x hx y hy hxy
      simpa only [sub_add_cancel] using congrArg (fun z => z + a) hxy
  · have hempty : (A : Set (Fin 4 → ZMod 2)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    simp [hempty]
