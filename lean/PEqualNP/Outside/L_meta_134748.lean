import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_134748

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers.PermInputs

-- The relabelling bridge and rank argument follow lean/PEqualNP/Outside/L_meta_134498.lean
-- at 7857fdbe7f65a382eab1547ae94172ad75afae67, with the descending chain adapted below.
private def embed : Fin 6 → Fin 8 := Fin.castLE (by decide)

private theorem fan_relabel (C : Circuit) (fan : FanInTwo C) :
    FanInTwo (relabel 6 8 embed C) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  exact ⟨(fan g₀ hg₀).1, by simpa [relGate] using (fan g₀ hg₀).2⟩

private theorem not_relabel (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 embed C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only
  induction C.gates with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.filter_cons, relGate]
    split <;> simp_all

private theorem eval_relabel (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 embed C).wires (List.ofFn x ++ [false, true])).getD
        (wmap 6 8 embed C.output) false = C.eval (List.ofFn x) := by
  have init : Rel 6 8 embed (List.ofFn x) (List.ofFn x ++ [false, true]) := by
    refine ⟨by simp, by simp, ?_⟩
    intro w
    unfold wmap
    split
    · rename_i hw
      have hl : w < (List.ofFn x).length := by simpa using hw
      show (List.ofFn x ++ [false, true]).getD w false = _
      exact List.getD_append _ _ _ _ hl
    · rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
  exact (rel_fold 6 8 embed C.gates _ _ init).2.2 C.output

private theorem two_falls (C : Circuit) (fan : FanInTwo C) {a b c d : Fin 6 → Bool}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (ha : C.eval (List.ofFn a) = true) (hb : C.eval (List.ofFn b) = false)
    (hc : C.eval (List.ofFn c) = true) (hd : C.eval (List.ofFn d) = false) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  obtain ⟨rank, mono, bound, stable⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) (relabel 6 8 embed C) (fan_relabel C fan)
  rw [not_relabel] at bound
  have rise {x y : Fin 6 → Bool} (xy : x ≤ y) (hx : C.eval (List.ofFn x) = true)
      (hy : C.eval (List.ofFn y) = false) : rank x < rank y := by
    refine lt_of_le_of_ne (mono xy) ?_
    intro eq
    have preserve := stable x y xy eq (wmap 6 8 embed C.output)
    rw [eval_relabel, eval_relabel, hx, hy] at preserve
    exact Bool.false_ne_true (preserve rfl)
  have first := rise ab ha hb
  have middle := mono bc
  have last := rise cd hc hd
  have cap := bound d
  by_contra hn
  have hle : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hp : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle
  omega

private def point (mask : ℕ) : Fin 6 → Bool := fun i => mask.testBit i

theorem prove (C : Circuit) (fan : FanInTwo C)
    (evalC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      (3731453056622053376 : Nat).testBit (tableIndex x)) :
    2 ≤ PEqualNP.NotBracket.notCount C := by
  refine two_falls C fan (a := point 11) (b := point 27) (c := point 31) (d := point 63)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) ?_ ?_ ?_ ?_
  · revert i; decide
  · revert i; decide
  · revert i; decide
  · rw [evalC]; decide
  · rw [evalC]; decide
  · rw [evalC]; decide
  · rw [evalC]; decide

end PEqualNP.Outside.L_meta_134748

theorem PEqualNP.Outside.L_meta_134748 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (3731453056622053376 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  exact PEqualNP.Outside.L_meta_134748.prove
