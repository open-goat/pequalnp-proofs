import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133100_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 14]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [17, 16]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_133100_aux

theorem PEqualNP.Outside.L_meta_133100 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868329326784806690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133100_aux.witness (by decide +kernel)
