import Mathlib
import PEqualNP.Defs.UniformTemplate

open PEqualNP.UniformTemplate

namespace PEqualNP.Outside.L_lib_7432_aux

private def rules : List Rule :=
  [.prev 45, .prev 62, .prev 80, .prev 44, .eq 1 2, .eq 1 3, .eq 2 3, .lt 2 1, .E 1 2, .and 5 1, .ex 1 10, .not 1, .not 11, .and 8 13, .ex 2 14, .not 15, .and 12 16, .and 5 17, .ex 1 18, .and 19 9, .ex 2 20, .and 1 21, .and 5 22, .ex 1 23, .and 6 22, .ex 1 25, .and 7 2, .ex 2 27, .and 5 28, .ex 1 29, .and 7 3, .ex 2 31, .not 2, .not 28, .not 30, .and 24 26, .and 34 35, .and 33 37, .and 36 38, .and 22 39, .ex 3 40, .ex 2 41, .ex 1 42, .or 4 43, .or 1 17, .and 1 11, .and 46 2, .and 5 17, .not 32, .and 26 49, .ex 3 50, .not 22, .and 1 52, .not 51, .and 53 54, .and 5 55, .ex 1 56, .or 47 48, .and 55 19, .and 17 57, .or 59 60, .or 58 61, .and 22 24, .and 26 34, .and 64 35, .ex 3 65, .and 63 66, .and 46 3, .not 67, .and 68 69, .ex 3 39, .ex 2 71, .not 72, .and 1 73, .and 5 74, .ex 1 75, .and 74 19, .and 17 76, .or 77 78, .or 70 79, .not 44]

private def reached : List Nat := iter 6 3 32357 rules 7 (rules.map fun _ => 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem reached_fixed :
    PEqualNP.UniformTemplate.round 6 3 32357 rules reached = reached := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem reached_full : getRel reached rules.length = 2 ^ (6 ^ 3) - 1 := by
  decide +kernel

private theorem iter_fixed (n r m : Nat) (rs : List Rule) (s : List Nat)
    (hs : PEqualNP.UniformTemplate.round n r m rs s = s) (k : Nat) :
    iter n r m rs k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, hs, ih]

private theorem iter_add (n r m : Nat) (rs : List Rule) (a b : Nat) (s : List Nat) :
    iter n r m rs (a + b) s = iter n r m rs b (iter n r m rs a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add, iter]
  | succ a ih => rw [Nat.succ_add, iter, iter, ih]

private theorem answer_of_fixed (n r m : Nat) (rs : List Rule) (a b : Nat) (s : List Nat)
    (hclock : rs.length * n ^ r = a + b)
    (hreach : iter n r m rs a (rs.map fun _ => 0) = s)
    (hfixed : PEqualNP.UniformTemplate.round n r m rs s = s)
    (hfull : getRel s rs.length = 2 ^ (n ^ r) - 1) :
    answer n r m rs = true := by
  unfold answer
  simp only [hclock, iter_add, hreach, iter_fixed n r m rs s hfixed, hfull, beq_self_eq_true]

private theorem accepts : answer 6 3 32357 rules = true :=
  answer_of_fixed 6 3 32357 rules 7 17489 reached rfl (Eq.refl reached) reached_fixed reached_full

private theorem formed : WellFormed 3 true rules = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem uncolorable : threeCol 6 32357 = false := by decide +kernel

end PEqualNP.Outside.L_lib_7432_aux

theorem PEqualNP.Outside.L_lib_7432 :
let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 45, PEqualNP.UniformTemplate.Rule.prev 62, PEqualNP.UniformTemplate.Rule.prev 80, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.and 5 1, PEqualNP.UniformTemplate.Rule.ex 1 10, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 8 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.and 12 16, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.ex 1 18, PEqualNP.UniformTemplate.Rule.and 19 9, PEqualNP.UniformTemplate.Rule.ex 2 20, PEqualNP.UniformTemplate.Rule.and 1 21, PEqualNP.UniformTemplate.Rule.and 5 22, PEqualNP.UniformTemplate.Rule.ex 1 23, PEqualNP.UniformTemplate.Rule.and 6 22, PEqualNP.UniformTemplate.Rule.ex 1 25, PEqualNP.UniformTemplate.Rule.and 7 2, PEqualNP.UniformTemplate.Rule.ex 2 27, PEqualNP.UniformTemplate.Rule.and 5 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.and 7 3, PEqualNP.UniformTemplate.Rule.ex 2 31, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.not 28, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 24 26, PEqualNP.UniformTemplate.Rule.and 34 35, PEqualNP.UniformTemplate.Rule.and 33 37, PEqualNP.UniformTemplate.Rule.and 36 38, PEqualNP.UniformTemplate.Rule.and 22 39, PEqualNP.UniformTemplate.Rule.ex 3 40, PEqualNP.UniformTemplate.Rule.ex 2 41, PEqualNP.UniformTemplate.Rule.ex 1 42, PEqualNP.UniformTemplate.Rule.or 4 43, PEqualNP.UniformTemplate.Rule.or 1 17, PEqualNP.UniformTemplate.Rule.and 1 11, PEqualNP.UniformTemplate.Rule.and 46 2, PEqualNP.UniformTemplate.Rule.and 5 17, PEqualNP.UniformTemplate.Rule.not 32, PEqualNP.UniformTemplate.Rule.and 26 49, PEqualNP.UniformTemplate.Rule.ex 3 50, PEqualNP.UniformTemplate.Rule.not 22, PEqualNP.UniformTemplate.Rule.and 1 52, PEqualNP.UniformTemplate.Rule.not 51, PEqualNP.UniformTemplate.Rule.and 53 54, PEqualNP.UniformTemplate.Rule.and 5 55, PEqualNP.UniformTemplate.Rule.ex 1 56, PEqualNP.UniformTemplate.Rule.or 47 48, PEqualNP.UniformTemplate.Rule.and 55 19, PEqualNP.UniformTemplate.Rule.and 17 57, PEqualNP.UniformTemplate.Rule.or 59 60, PEqualNP.UniformTemplate.Rule.or 58 61, PEqualNP.UniformTemplate.Rule.and 22 24, PEqualNP.UniformTemplate.Rule.and 26 34, PEqualNP.UniformTemplate.Rule.and 64 35, PEqualNP.UniformTemplate.Rule.ex 3 65, PEqualNP.UniformTemplate.Rule.and 63 66, PEqualNP.UniformTemplate.Rule.and 46 3, PEqualNP.UniformTemplate.Rule.not 67, PEqualNP.UniformTemplate.Rule.and 68 69, PEqualNP.UniformTemplate.Rule.ex 3 39, PEqualNP.UniformTemplate.Rule.ex 2 71, PEqualNP.UniformTemplate.Rule.not 72, PEqualNP.UniformTemplate.Rule.and 1 73, PEqualNP.UniformTemplate.Rule.and 5 74, PEqualNP.UniformTemplate.Rule.ex 1 75, PEqualNP.UniformTemplate.Rule.and 74 19, PEqualNP.UniformTemplate.Rule.and 17 76, PEqualNP.UniformTemplate.Rule.or 77 78, PEqualNP.UniformTemplate.Rule.or 70 79, PEqualNP.UniformTemplate.Rule.not 44]
(PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧
  PEqualNP.UniformTemplate.answer 6 3 32357 T = true ∧
  PEqualNP.UniformTemplate.threeCol 6 32357 = false) := by
  exact ⟨PEqualNP.Outside.L_lib_7432_aux.formed,
    PEqualNP.Outside.L_lib_7432_aux.accepts, PEqualNP.Outside.L_lib_7432_aux.uncolorable⟩
