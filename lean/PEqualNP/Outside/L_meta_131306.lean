import Mathlib
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131306_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

private def padded (C : Circuit) : Circuit := relabel 6 8 (Fin.castLE (by decide)) C

private lemma padded_fan (C : Circuit) (fan : FanInTwo C) : FanInTwo (padded C) := by
  intro g hg
  obtain ⟨g₀, hm, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan g₀ hm).1, by simpa [relGate] using (fan g₀ hm).2⟩

private lemma padded_count (C : Circuit) : PEqualNP.NotBracket.notCount (padded C) =
    PEqualNP.NotBracket.notCount C := by
  simp [PEqualNP.NotBracket.notCount, padded, relabel, List.filter_map, relGate, Function.comp_def] <;> rfl

private lemma padded_eval (C : Circuit) (x : Fin 6 → Bool) :
    (padded C).eval (List.ofFn x ++ [false, true]) = C.eval (List.ofFn x) := by
  let π : Fin 6 → Fin 8 := Fin.castLE (by decide)
  have init : Rel 6 8 π (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    by_cases hw : w < 6
    · have hw' : w < (List.ofFn x).length := by simpa using hw
      rw [show wmap 6 8 π w = w by simp [wmap, hw, π], List.getD_append _ _ _ _ hw']
    · rw [show wmap 6 8 π w = w - 6 + 8 by simp [wmap, hw]]
      rw [List.getD_eq_default _ _ (by simp <;> omega),
        List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hw)]
  exact (rel_fold 6 8 π C.gates _ _ init).2.2 C.output

private def row (m : Nat) (i : Fin 6) : Bool := m.testBit i.val

private lemma rise02 : row 0 ≤ row 2 := by
  intro i
  fin_cases i <;> decide

private lemma rise23 : row 2 ≤ row 3 := by
  intro i
  fin_cases i <;> decide

private lemma rise37 : row 3 ≤ row 7 := by
  intro i
  fin_cases i <;> decide

private lemma chain_bits :
    (18418590646284278299 : Nat).testBit (tableIndex (row 0)) = true ∧
    (18418590646284278299 : Nat).testBit (tableIndex (row 2)) = false ∧
    (18418590646284278299 : Nat).testBit (tableIndex (row 3)) = true ∧
    (18418590646284278299 : Nat).testBit (tableIndex (row 7)) = false := by
  decide

lemma lower (C : Circuit) (fan : FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (18418590646284278299 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨r, mono, bound, noFall⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (padded C) (padded_fan C fan)
  have strict {x y : Fin 6 → Bool} (hxy : x ≤ y)
      (hx : C.eval (List.ofFn x) = true) (hy : C.eval (List.ofFn y) = false) : r x < r y := by
    refine lt_of_le_of_ne (mono hxy) ?_
    intro eq
    have hout : (padded C).eval (List.ofFn y ++ [false, true]) = true :=
      noFall x y hxy eq (padded C).output ((padded_eval C x).trans hx)
    rw [padded_eval, hy] at hout
    contradiction
  have first := strict rise02 ((correct _).trans chain_bits.1)
    ((correct _).trans chain_bits.2.1)
  have middle := mono rise23
  have last := strict rise37 ((correct _).trans chain_bits.2.2.1)
    ((correct _).trans chain_bits.2.2.2)
  have cap := bound (row 7)
  rw [padded_count] at cap
  by_contra h
  have small : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases small with h₀ | h₁
  · rw [h₀] at cap
    simp at cap
    omega
  · rw [h₁] at cap
    simp at cap
    omega

end PEqualNP.Outside.L_meta_131306_aux

theorem PEqualNP.Outside.L_meta_131306 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (18418590646284278299 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C :=
  PEqualNP.Outside.L_meta_131306_aux.lower
