import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 11]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134284_aux

theorem PEqualNP.Outside.L_meta_134284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302613440609378511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134284_aux.witness (by decide +kernel)
