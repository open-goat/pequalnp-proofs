import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134853_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 8]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [16, 13]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134853_aux

theorem PEqualNP.Outside.L_meta_134853 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3698915930271510768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134853_aux.witness (by decide +kernel)
