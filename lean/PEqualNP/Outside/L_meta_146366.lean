import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146366

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 8]⟩
  ], 11⟩

lemma witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) =
      (14738254669348077499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_146366

theorem PEqualNP.Outside.L_meta_146366 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254669348077499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_146366.witness,
    PEqualNP.Outside.L_meta_146366.witness_fanInTwo, ?_,
    PEqualNP.Outside.L_meta_146366.witness_eval⟩
  decide
