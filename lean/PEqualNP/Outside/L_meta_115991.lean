import PEqualNP.Defs

/-! A witness for `L-meta-115991`: The two-lit function of the graph H on 6 points with mask 33824 on shared wires has an AND/OR/NOT circuit of fan-in two with at most 5 gates

    synthesized by `scratch/witness/wit.c` (exhaustive over AND/OR/NOT formulas), then
    re-verified on every constrained input before this file was written. -/

namespace PEqualNP.Outside.L_meta_115991_aux

open PEqualNP.CircuitLowerBounds

def C : Circuit where
  gates := [{ op := GateOp.and, inputs := [5, 0] },
      { op := GateOp.and, inputs := [4, 1] },
      { op := GateOp.or, inputs := [7, 6] },
      { op := GateOp.and, inputs := [3, 2] },
      { op := GateOp.or, inputs := [9, 8] }]
  output := 10

theorem C_fan : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, by decide⟩ <;> simp

theorem C_size : C.size ≤ 5 := by decide

theorem C_rep : ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (33824 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  decide

end PEqualNP.Outside.L_meta_115991_aux

theorem PEqualNP.Outside.L_meta_115991 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 5 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (33824 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨PEqualNP.Outside.L_meta_115991_aux.C, PEqualNP.Outside.L_meta_115991_aux.C_fan, by decide,
    PEqualNP.Outside.L_meta_115991_aux.C_rep⟩
