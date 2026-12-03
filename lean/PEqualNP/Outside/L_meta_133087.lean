import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133087_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [15, 14]⟩,
    ⟨.and, [16, 6]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_133087_aux

theorem PEqualNP.Outside.L_meta_133087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1083959766736764072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133087_aux.witness (by decide +kernel)
