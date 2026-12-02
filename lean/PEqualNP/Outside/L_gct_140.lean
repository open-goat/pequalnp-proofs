import Mathlib
import PEqualNP.Defs

open PEqualNP.RiffleRank

theorem PEqualNP.Outside.L_gct_140 : (∀ (F : Type) [Field F], PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F)) := by
  intro F _
  let e (i a : Fin 3) : ℤ := if a = i then 1 else 0
  let p (i j b c : Fin 3) : ℤ :=
    if (b = i ∧ c = j) ∨ (b = j ∧ c = i) then 1 else 0
  let s (i b c : Fin 3) : ℤ := if c = i then (if b = i then 1 else -1) else 0
  let A : Fin 6 → Fin 3 → ℤ :=
    ![e 0, e 1, e 2, fun a => e 0 a + e 1 a, fun a => e 0 a + e 2 a, fun a => e 1 a + e 2 a]
  let C : Fin 6 → Fin 3 → Fin 3 → ℤ :=
    ![s 0, s 1, s 2, p 0 1, p 0 2, p 1 2]
  let D : Fin 6 → Fin 3 → Fin 3 → ℤ :=
    ![fun _ => e 0, fun _ => e 1, fun _ => e 2, p 0 1, p 0 2, p 1 2]
  have hz : ∀ a b c d : Fin 3, pairId (Fin 3) ℤ a b c d =
      ∑ i, A i a * C i b c * D i b d := by decide +kernel
  let φ := Int.castRingHom F
  refine ⟨fun i a b c d => φ (A i a) * φ (C i b c) * φ (D i b d),
    fun i => ⟨fun a => φ (A i a), fun b c => φ (C i b c),
      fun b d => φ (D i b d), fun _ _ _ _ => rfl⟩, ?_⟩
  intro a b c d
  have h := congrArg φ (hz a b c d)
  simpa [pairId, apply_ite] using h
