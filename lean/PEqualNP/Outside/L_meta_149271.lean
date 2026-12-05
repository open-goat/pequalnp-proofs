import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_149271 :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (187647121207215 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨⟨[
    { op := .or, inputs := [5, 2] },
    { op := .not, inputs := [6] },
    { op := .or, inputs := [7, 0] },
    { op := .not, inputs := [4] },
    { op := .and, inputs := [9, 8] }
  ], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | h
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩
    · exact ⟨Or.inr (Or.inr rfl), by decide⟩
    · exact ⟨Or.inl rfl, by decide⟩
    · cases h
  · intro x
    simp only [Circuit.eval, Circuit.wires, GateOp.eval, List.foldl_append, List.getD_append,
      List.length_nil, zero_add, List.map_nil, Bool.not_true, Bool.and_false, decide_false,
      List.foldl_nil, List.getD_nil]
    revert x
    decide
