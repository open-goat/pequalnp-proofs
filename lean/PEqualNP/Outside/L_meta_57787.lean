import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57787_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : List Gate :=
  [{ op := GateOp.or, inputs := [5, 4] }, { op := GateOp.and, inputs := [1, 2] },
    { op := GateOp.or, inputs := [6, 0] }, { op := GateOp.or, inputs := [2, 6] },
    { op := GateOp.and, inputs := [0, 9] }, { op := GateOp.not, inputs := [1] },
    { op := GateOp.and, inputs := [3, 11] }, { op := GateOp.not, inputs := [6] },
    { op := GateOp.or, inputs := [12, 7] }, { op := GateOp.or, inputs := [14, 8] },
    { op := GateOp.not, inputs := [15] }, { op := GateOp.or, inputs := [10, 16] }]

def out : ℕ := 17

theorem wit_fan : FanInTwo ⟨wit, out⟩ := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  <;> simp

theorem wit_eval : ∀ i j : Fin 6,
    (⟨wit, out⟩ : Circuit).eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
      (17076 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_57787_aux

open PEqualNP.Outside.L_meta_57787_aux in
theorem PEqualNP.Outside.L_meta_57787 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (17076 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨⟨wit, out⟩, wit_fan, by decide +kernel, wit_eval⟩