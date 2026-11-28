import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_56928

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  { gates := [{ op := GateOp.or, inputs := [0, 1] }, { op := GateOp.or, inputs := [3, 5] },
      { op := GateOp.or, inputs := [0, 2] }, { op := GateOp.or, inputs := [8, 5] },
      { op := GateOp.or, inputs := [1, 4] }, { op := GateOp.and, inputs := [10, 1] },
      { op := GateOp.or, inputs := [10, 9] }, { op := GateOp.not, inputs := [12] },
      { op := GateOp.and, inputs := [8, 10] }, { op := GateOp.or, inputs := [13, 6] },
      { op := GateOp.and, inputs := [15, 7] }, { op := GateOp.or, inputs := [16, 14] }],
    output := 17 }

theorem fan : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ev : ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165562 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_56928

theorem PEqualNP.Outside.L_meta_56928 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165562 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_56928.C, PEqualNP.Outside.L_meta_56928.fan, by decide, PEqualNP.Outside.L_meta_56928.ev⟩
