import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132507_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [7, 10]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [16, 11]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132507_aux

theorem PEqualNP.Outside.L_meta_132507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630465711034304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132507_aux.witness (by decide +kernel)
