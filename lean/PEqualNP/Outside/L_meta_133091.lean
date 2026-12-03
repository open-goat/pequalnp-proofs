import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133091_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [16, 11]⟩,
    ⟨.and, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133091_aux

theorem PEqualNP.Outside.L_meta_133091 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835074729404927786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133091_aux.witness (by decide +kernel)
