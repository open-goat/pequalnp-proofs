import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99047

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [15] }
  ],
  output := 17 }

end PEqualNP.Outside.L_meta_99047

theorem PEqualNP.Outside.L_meta_99047 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (33512560632205311 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17908828354811850752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99047.witness, ?_, by decide, ?_, 17, 16, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99047.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99047.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
