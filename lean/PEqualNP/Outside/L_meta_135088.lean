import Mathlib
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_135088

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers

private def inputWire (i : Fin 6) : Fin 8 := i.castSucc.castSucc

private def pad (x : Fin 6 → Bool) : Fin 8 → Bool :=
  Fin.snoc (Fin.snoc x false) true

private theorem eval_pad (C : Circuit) (x : Fin 6 → Bool) :
    (PermInputs.relabel 6 8 inputWire C).eval (List.ofFn x ++ [false, true]) =
      C.eval (List.ofFn x) := by
  have hlist : List.ofFn (pad x) = List.ofFn x ++ [false, true] := by
    rw [pad, ofFn_snoc, ofFn_snoc, List.append_assoc]
    rfl
  have hcomp : pad x ∘ inputWire = x := by
    funext i
    simp [pad, inputWire]
  have hEval :
      (PermInputs.relabel 6 8 inputWire C).eval (List.ofFn (pad x)) =
        C.eval (List.ofFn (pad x ∘ inputWire)) :=
    (PermInputs.rel_fold 6 8 inputWire C.gates _ _
      (PermInputs.rel_init 6 8 inputWire (pad x))).2.2 C.output
  simpa only [hlist, hcomp] using hEval

private theorem fan_relabel (C : Circuit) (fan : FanInTwo C) :
    FanInTwo (PermInputs.relabel 6 8 inputWire C) := by
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  simpa [PermInputs.relGate] using fan a ha

private theorem count_relabel (C : Circuit) :
    PEqualNP.NotBracket.notCount (PermInputs.relabel 6 8 inputWire C) =
      PEqualNP.NotBracket.notCount C := by
  simp only [PEqualNP.NotBracket.notCount, PermInputs.relabel, List.filter_map, List.length_map]
  rfl

private def row (m : Nat) (i : Fin 6) : Bool := m.testBit i.val

private theorem chain :
    row 11 ≤ row 43 ∧ row 43 ≤ row 47 ∧ row 47 ≤ row 63 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> decide

private theorem values :
    (72044347502820090 : Nat).testBit (tableIndex (row 11)) = true ∧
    (72044347502820090 : Nat).testBit (tableIndex (row 43)) = false ∧
    (72044347502820090 : Nat).testBit (tableIndex (row 47)) = true ∧
    (72044347502820090 : Nat).testBit (tableIndex (row 63)) = false := by
  decide

end PEqualNP.Outside.L_meta_135088

open PEqualNP.Outside.L_meta_135088 PEqualNP.MetaComplexity.Helpers

theorem PEqualNP.Outside.L_meta_135088 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (72044347502820090 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan eval
  let D := PermInputs.relabel 6 8 inputWire C
  have dEval (x : Fin 6 → Bool) :
      D.eval (List.ofFn x ++ [false, true]) =
        (72044347502820090 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) :=
    (eval_pad C x).trans (eval x)
  obtain ⟨rank, mono, bound, stable⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D (fan_relabel C fan)
  have fall {x y : Fin 6 → Bool} (xy : x ≤ y)
      (hx : D.eval (List.ofFn x ++ [false, true]) = true)
      (hy : D.eval (List.ofFn y ++ [false, true]) = false) : rank x < rank y := by
    refine lt_of_le_of_ne (mono xy) ?_
    intro eq
    have output : D.eval (List.ofFn y ++ [false, true]) = true :=
      stable x y xy eq D.output hx
    exact Bool.noConfusion (hy.symm.trans output)
  obtain ⟨h01, h12, h23⟩ := chain
  obtain ⟨v0, v1, v2, v3⟩ := values
  have r01 := fall h01 ((dEval _).trans v0) ((dEval _).trans v1)
  have r12 := mono h12
  have r23 := fall h23 ((dEval _).trans v2) ((dEval _).trans v3)
  have cap : rank (row 63) < 2 ^ PEqualNP.NotBracket.notCount C := by
    simpa only [D, count_relabel C] using bound (row 63)
  by_contra! h
  have small : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by
    omega
  rcases small with zero | one
  · simp [zero] at cap
    omega
  · simp [one] at cap
    omega
