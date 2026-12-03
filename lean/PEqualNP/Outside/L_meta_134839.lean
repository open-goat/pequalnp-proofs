import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134839_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 12]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_134839_aux

theorem PEqualNP.Outside.L_meta_134839 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587190659392668983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134839_aux.witness (by decide +kernel)
