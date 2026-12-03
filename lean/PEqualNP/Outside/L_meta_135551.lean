import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.or, [16, 15]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_135551_aux

theorem PEqualNP.Outside.L_meta_135551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6379449732372650922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135551_aux.witness (by decide +kernel)
