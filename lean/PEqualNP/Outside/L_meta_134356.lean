import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134356_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134356_aux

theorem PEqualNP.Outside.L_meta_134356 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17154772908038156561 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134356_aux.witness (by decide +kernel)
