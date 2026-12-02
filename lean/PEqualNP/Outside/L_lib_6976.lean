import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6976
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((515297878 : Nat) + (4050643211 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![23, 18, 27, 54, 9, 43, 15, 6, 20, 45, 53, 60, 40, 33]
private def off : Fin 14 → Fin 14 → Nat := ![![23, 19, 19, 22, 3, 3, 7, 7, 22, 5, 55, 22, 0, 3], ![19, 18, 19, 22, 0, 3, 3, 22, 16, 0, 16, 16, 0, 0], ![19, 19, 27, 19, 11, 11, 11, 3, 16, 11, 19, 24, 8, 3], ![22, 22, 19, 54, 0, 34, 7, 22, 22, 36, 52, 52, 34, 34], ![3, 0, 11, 0, 9, 11, 11, 0, 0, 13, 5, 8, 8, 41], ![3, 3, 11, 34, 11, 43, 11, 3, 0, 41, 37, 41, 41, 41], ![7, 3, 11, 7, 11, 11, 15, 7, 5, 13, 5, 13, 8, 3], ![7, 22, 3, 22, 0, 3, 7, 6, 22, 5, 5, 22, 0, 0], ![22, 16, 16, 22, 0, 0, 5, 22, 20, 5, 52, 52, 0, 0], ![5, 0, 11, 36, 13, 41, 13, 5, 5, 45, 37, 44, 41, 37], ![55, 16, 19, 52, 5, 37, 5, 5, 52, 37, 53, 52, 36, 37], ![22, 16, 24, 52, 8, 41, 13, 22, 52, 44, 52, 60, 44, 36], ![0, 0, 8, 34, 8, 41, 8, 0, 0, 41, 36, 44, 40, 41], ![3, 0, 3, 34, 41, 41, 3, 0, 0, 37, 37, 36, 41, 33]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((515297878 : Nat) + (4050643211 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6976

theorem PEqualNP.Outside.L_lib_6976 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((515297878 : Nat) + (4050643211 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6976.certificate
