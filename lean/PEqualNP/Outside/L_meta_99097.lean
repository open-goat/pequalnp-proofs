import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99097

open PEqualNP.CircuitLowerBounds

def witnessOps : List Gate := [
  { op := GateOp.or, inputs := [2, 2] },
  { op := GateOp.and, inputs := [3, 5] },
  { op := GateOp.or, inputs := [2, 4] },
  { op := GateOp.and, inputs := [0, 3] },
  { op := GateOp.or, inputs := [1, 7] },
  { op := GateOp.and, inputs := [8, 9] },
  { op := GateOp.and, inputs := [0, 6] },
  { op := GateOp.or, inputs := [11, 12] },
  { op := GateOp.or, inputs := [5, 9] },
  { op := GateOp.and, inputs := [10, 14] },
  { op := GateOp.or, inputs := [11, 15] },
  { op := GateOp.and, inputs := [13, 16] },
  { op := GateOp.not, inputs := [16] }]

def witness : Circuit := { gates := witnessOps, output := 0 }

theorem witnessAll : ∀ g ∈ witness.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness, witnessOps, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by simp [Set.mem_insert_iff, Set.mem_singleton_iff], by decide⟩

theorem witnessReads : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g →
    ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hg a ha
  have hk : k < 13 := by
    have h1 := (List.getElem?_eq_some_iff.mp hg).1
    simpa [witness, witnessOps] using h1
  interval_cases k <;> (simp [witness, witnessOps] at hg; subst hg; simp at ha; omega)

theorem witnessT1 : ∀ x : Fin 6 → Bool,
    (witness.wires (List.ofFn x)).getD 18 false =
      (14355444298373119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

theorem witnessT2 : ∀ x : Fin 6 → Bool,
    (witness.wires (List.ofFn x)).getD 17 false =
      (12285996257935138816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_99097

theorem PEqualNP.Outside.L_meta_99097 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (14355444298373119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (12285996257935138816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨PEqualNP.Outside.L_meta_99097.witness, ?_, ?_, ?_, 18, 17, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_meta_99097.witnessAll
  · decide
  · exact PEqualNP.Outside.L_meta_99097.witnessReads
  · decide
  · decide
  · exact PEqualNP.Outside.L_meta_99097.witnessT1
  · exact PEqualNP.Outside.L_meta_99097.witnessT2
