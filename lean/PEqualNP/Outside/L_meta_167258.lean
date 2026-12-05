import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167258_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

lemma witness_fit : FanInTwo witness := by
  simp [witness, FanInTwo]

lemma witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = (17361471121260566015 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167258_aux

theorem PEqualNP.Outside.L_meta_167258 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361471121260566015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_167258_aux.witness, PEqualNP.Outside.L_meta_167258_aux.witness_fit, by decide, PEqualNP.Outside.L_meta_167258_aux.witness_eval⟩
