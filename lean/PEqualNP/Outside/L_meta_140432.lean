import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140432

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩], 10⟩

theorem witness_fanin : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_eval : ∀ x : Fin 6 → Bool,
    witness.eval (List.ofFn x) = (6148895929387699404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_140432

theorem PEqualNP.Outside.L_meta_140432 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148895929387699404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_140432.witness,
    PEqualNP.Outside.L_meta_140432.witness_fanin, by decide,
    PEqualNP.Outside.L_meta_140432.witness_eval⟩
