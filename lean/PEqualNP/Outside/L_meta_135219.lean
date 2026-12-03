import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135219_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 3]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135219_aux

theorem PEqualNP.Outside.L_meta_135219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363611467053664162 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135219_aux.witness (by decide +kernel)
