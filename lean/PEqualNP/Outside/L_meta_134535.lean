import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134535_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.and, [13, 7]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.and, [8, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134535_aux

theorem PEqualNP.Outside.L_meta_134535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072279775921118464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134535_aux.witness (by decide +kernel)
