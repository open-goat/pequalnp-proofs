import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156349

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

def circuit : Circuit :=
  { gates :=
      [ { op := GateOp.not, inputs := [3] },
        { op := GateOp.or, inputs := [2, 6] },
        { op := GateOp.not, inputs := [0] },
        { op := GateOp.or, inputs := [7, 4] },
        { op := GateOp.and, inputs := [8, 9] } ],
    output := 10 }

theorem circuit_fanInTwo : FanInTwo circuit := by
  intro g hg
  unfold circuit at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by decide⟩
  · exact ⟨by simp, by decide⟩

theorem circuit_size : circuit.size ≤ 5 := by decide

theorem circuit_eval :
    ∀ x : Fin 6 → Bool,
      circuit.eval (List.ofFn x) =
        (6148909193678377045 : ℕ).testBit (tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_156349

theorem PEqualNP.Outside.L_meta_156349 :
    PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (6148909193678377045 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_156349.circuit,
    PEqualNP.Outside.L_meta_156349.circuit_fanInTwo,
    PEqualNP.Outside.L_meta_156349.circuit_size,
    PEqualNP.Outside.L_meta_156349.circuit_eval⟩
