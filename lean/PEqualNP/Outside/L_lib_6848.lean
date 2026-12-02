import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6848
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((1322053987 : Nat) + (2744944052 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![52, 1, 37, 8, 42, 56, 25, 61, 13, 47, 6, 26, 23, 50]
private def off : Fin 14 → Fin 14 → Nat := ![![52, 4, 53, 4, 32, 48, 16, 53, 4, 38, 4, 16, 20, 48], ![4, 1, 33, 9, 2, 9, 9, 9, 9, 3, 2, 2, 3, 2], ![53, 33, 37, 4, 32, 32, 9, 45, 45, 45, 4, 2, 7, 32], ![4, 9, 4, 8, 10, 24, 9, 9, 9, 9, 2, 10, 2, 2], ![32, 2, 32, 10, 42, 58, 9, 41, 9, 43, 2, 10, 2, 58], ![48, 9, 32, 24, 58, 56, 24, 60, 9, 41, 2, 24, 16, 48], ![16, 9, 9, 9, 9, 24, 25, 29, 9, 9, 2, 24, 17, 16], ![53, 9, 45, 9, 41, 60, 29, 61, 29, 45, 4, 24, 21, 48], ![4, 9, 45, 9, 9, 9, 9, 29, 13, 45, 4, 9, 7, 2], ![38, 3, 45, 9, 43, 41, 9, 45, 45, 47, 7, 10, 7, 35], ![4, 2, 4, 2, 2, 2, 2, 4, 4, 7, 6, 2, 7, 2], ![16, 2, 2, 10, 10, 24, 24, 24, 9, 10, 2, 26, 31, 58], ![20, 3, 7, 2, 2, 16, 17, 21, 7, 7, 7, 31, 23, 54], ![48, 2, 32, 2, 58, 48, 16, 48, 2, 35, 2, 58, 54, 50]]
private theorem ones : ∀ i : Fin 14, lit (bits (one i)) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gaps : ∀ a b : Fin 14, a ≠ b →
    ¬ lit (bits (off a b)) ∧ ∀ i : Fin 6,
      bits (off a b) i = bits (one a) i ∨ bits (off a b) i = bits (one b) i := by
  decide +kernel
private theorem bound (C : Finset (Fin 6 → Fin 3))
    (hC : ∀ x : Fin 6 → Bool, lit x ↔ ∃ c ∈ C, fits c x) : 14 ≤ C.card := by
  classical
  have pick (i : Fin 14) : ∃ c : ↥C, fits c.val (bits (one i)) := by
    obtain ⟨c, hc, h⟩ := (hC _).1 (ones i)
    exact ⟨⟨c, hc⟩, h⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    obtain ⟨bad, mix⟩ := gaps a b ne
    apply bad
    apply (hC _).2
    refine ⟨(f a).val, (f a).property, ?_⟩
    intro i
    rcases mix i with h | h
    · rw [h]; exact hf a i
    · rw [h, eq]; exact hf b i
  simpa using Fintype.card_le_of_injective f inj
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1322053987 : Nat) + (2744944052 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6848

theorem PEqualNP.Outside.L_lib_6848 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1322053987 : Nat) + (2744944052 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6848.certificate
