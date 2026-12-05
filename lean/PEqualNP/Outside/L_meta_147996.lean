import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147996_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.and, [5, 10]⟩], 11⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (18431262709472296960 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_147996_aux

theorem PEqualNP.Outside.L_meta_147996 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431262709472296960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_147996_aux.witness, PEqualNP.Outside.L_meta_147996_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_147996_aux.witness_eval⟩
