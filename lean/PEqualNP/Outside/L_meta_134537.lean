import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134537_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [11, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 0]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.and, [17, 15]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_134537_aux

theorem PEqualNP.Outside.L_meta_134537 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530225421225353 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134537_aux.witness (by decide +kernel)
