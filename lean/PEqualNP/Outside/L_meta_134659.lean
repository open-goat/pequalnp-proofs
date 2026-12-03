import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_134659

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

private def embed (i : Fin 6) : Fin 8 := ⟨i.val, by omega⟩

private theorem padRel (x : Fin 6 → Bool) :
    Rel 6 8 embed (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  by_cases hw : w < 6
  · have hlen : w < (List.ofFn x).length := by simpa using hw
    rw [wmap, dite_eq_left hw]
    change (List.ofFn x ++ [false, true]).getD w false = (List.ofFn x).getD w false
    rw [List.getD_append _ _ _ _ hlen]
  · rw [wmap, dite_eq_right hw]
    have oldEnd : (List.ofFn x).length ≤ w := by simp; omega
    have newEnd : (List.ofFn x ++ [false, true]).length ≤ w - 6 + 8 := by
      simp
    rw [List.getD_eq_default _ _ newEnd, List.getD_eq_default _ _ oldEnd]

private theorem padEval (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 embed C).wires (List.ofFn x ++ [false, true])).getD
      (relabel 6 8 embed C).output false = C.eval (List.ofFn x) :=
  (rel_fold 6 8 embed C.gates _ _ (padRel x)).2.2 C.output

private theorem padFan (C : Circuit) (fan : FanInTwo C) :
    FanInTwo (relabel 6 8 embed C) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  exact ⟨(fan g₀ hg₀).1, by simpa [relGate] using (fan g₀ hg₀).2⟩

private theorem padCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 embed C) = PEqualNP.NotBracket.notCount C := by
  obtain ⟨gs, w⟩ := C
  unfold PEqualNP.NotBracket.notCount relabel
  change ((gs.map (relGate 6 8 embed)).filter _).length = (gs.filter _).length
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases hg : g.op = GateOp.not <;> simp [relGate, hg, ih]

private def row (i : Nat) (j : Fin 6) : Bool := i.testBit j.val
private def target (x : Fin 6 → Bool) : Bool :=
  (17149687373546063109 : Nat).testBit (tableIndex x)

private theorem chain :
    row 0 ≤ row 1 ∧ row 1 ≤ row 21 ∧ row 21 ≤ row 23 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> decide

private theorem values :
    target (row 0) = true ∧ target (row 1) = false ∧
    target (row 21) = true ∧ target (row 23) = false := by
  decide

end PEqualNP.Outside.L_meta_134659

theorem PEqualNP.Outside.L_meta_134659 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (17149687373546063109 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan computes
  open PEqualNP.Outside.L_meta_134659 in
  let D := PEqualNP.MetaComplexity.Helpers.PermInputs.relabel 6 8 embed C
  open PEqualNP.Outside.L_meta_134659 in
  obtain ⟨rank, mono, cap, stable⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D (padFan C fan)
  open PEqualNP.Outside.L_meta_134659 in
  have hev (x : Fin 6 → Bool) :
      (D.wires (List.ofFn x ++ [false, true])).getD D.output false = target x :=
    (padEval C x).trans (computes x)
  open PEqualNP.Outside.L_meta_134659 in
  have rises {x y : Fin 6 → Bool} (hxy : x ≤ y) (hx : target x = true)
      (hy : target y = false) : rank x < rank y := by
    refine lt_of_le_of_ne (mono hxy) ?_
    intro heq
    have hf := stable x y hxy heq D.output ((hev x).trans hx)
    rw [hev y, hy] at hf
    contradiction
  open PEqualNP.Outside.L_meta_134659 in
  obtain ⟨h01, h12, h23⟩ := chain
  open PEqualNP.Outside.L_meta_134659 in
  obtain ⟨v0, v1, v2, v3⟩ := values
  have r01 := rises h01 v0 v1
  have r12 := mono h12
  have r23 := rises h23 v2 v3
  open PEqualNP.Outside.L_meta_134659 in
  have bound := cap (row 23)
  open PEqualNP.Outside.L_meta_134659 in
  change rank (row 23) < 2 ^ PEqualNP.NotBracket.notCount
    (PEqualNP.MetaComplexity.Helpers.PermInputs.relabel 6 8 embed C) at bound
  open PEqualNP.Outside.L_meta_134659 in
  rw [padCount] at bound
  by_contra h
  have hc : PEqualNP.NotBracket.notCount C = 0 ∨ PEqualNP.NotBracket.notCount C = 1 := by omega
  rcases hc with hc | hc <;> rw [hc] at bound <;> norm_num at bound <;> omega
