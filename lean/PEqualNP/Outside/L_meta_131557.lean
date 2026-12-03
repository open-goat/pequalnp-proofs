import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131557_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.Helpers.PermInputs
open PEqualNP.NotBracket (notCount)

private def embed (i : Fin 6) : Fin 8 := ⟨i, by omega⟩

private theorem padded (x : Fin 6 → Bool) :
    Rel 6 8 embed (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  by_cases hw : w < 6
  · have hl : w < (List.ofFn x).length := by simpa using hw
    simp only [wmap, dite_eq_left hw]
    change ((List.ofFn x ++ [false, true]).getD w false) = (List.ofFn x).getD w false
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  · have hl : (List.ofFn x).length ≤ w := by simp; omega
    have hp : (List.ofFn x ++ [false, true]).length ≤ wmap 6 8 embed w := by
      simp [wmap, hw]
    rw [List.getD_eq_default _ _ hp, List.getD_eq_default _ _ hl]

private theorem relabel_eval (C : Circuit) (x : Fin 6 → Bool) :
    (relabel 6 8 embed C).eval (List.ofFn x ++ [false, true]) = C.eval (List.ofFn x) :=
  (rel_fold 6 8 embed C.gates _ _ (padded x)).2.2 C.output

private theorem relabel_fan (C : Circuit) (fan : FanInTwo C) :
    FanInTwo (relabel 6 8 embed C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan g0 hg0).1, by simpa [relGate] using (fan g0 hg0).2⟩

private theorem relabel_count (C : Circuit) :
    notCount (relabel 6 8 embed C) = notCount C := by
  simp only [notCount, relabel, List.filter_map, List.length_map]
  congr 1

theorem two_falls (C : Circuit) (fan : FanInTwo C) {a b c d : Fin 6 → Bool}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (ha : C.eval (List.ofFn a) = true) (hb : C.eval (List.ofFn b) = false)
    (hc : C.eval (List.ofFn c) = true) (hd : C.eval (List.ofFn d) = false) :
    2 ≤ notCount C := by
  let D := relabel 6 8 embed C
  obtain ⟨r, mono, bound, wires⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) D (relabel_fan C fan)
  have fall {x y : Fin 6 → Bool} (xy : x ≤ y)
      (hx : C.eval (List.ofFn x) = true) (hy : C.eval (List.ofFn y) = false) : r x < r y := by
    refine lt_of_le_of_ne (mono xy) ?_
    intro eq
    have on : D.eval (List.ofFn x ++ [false, true]) = true := (relabel_eval C x).trans hx
    have off : D.eval (List.ofFn y ++ [false, true]) = false := (relabel_eval C y).trans hy
    have on' : D.eval (List.ofFn y ++ [false, true]) = true := wires x y xy eq D.output on
    rw [off] at on'
    contradiction
  have h₁ := fall ab ha hb
  have h₂ := mono bc
  have h₃ := fall cd hc hd
  have h₄ := bound d
  change r d < 2 ^ notCount (relabel 6 8 embed C) at h₄
  rw [relabel_count] at h₄
  by_contra h
  have hle : 2 ^ notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end PEqualNP.Outside.L_meta_131557_aux

theorem PEqualNP.Outside.L_meta_131557 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (5787251356213395520 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C fan hC
  exact PEqualNP.Outside.L_meta_131557_aux.two_falls C fan
    (a := ![false, true, true, false, false, false])
    (b := ![true, true, true, false, false, false])
    (c := ![true, true, true, false, true, false])
    (d := ![true, true, true, true, true, false])
    (by decide) (by decide) (by decide)
    ((hC _).trans (by decide)) ((hC _).trans (by decide))
    ((hC _).trans (by decide)) ((hC _).trans (by decide))
