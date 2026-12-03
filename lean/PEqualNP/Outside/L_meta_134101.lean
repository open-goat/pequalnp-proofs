import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134101_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [4, 11]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [3, 14]⟩,
    ⟨.and, [12, 16]⟩,
    ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134101_aux

theorem PEqualNP.Outside.L_meta_134101 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506654749630136234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134101_aux.witness (by decide +kernel)
