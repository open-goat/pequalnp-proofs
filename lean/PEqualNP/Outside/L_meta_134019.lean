import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134019_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [3, 13]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134019_aux

theorem PEqualNP.Outside.L_meta_134019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996504327857435104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134019_aux.witness (by decide +kernel)
