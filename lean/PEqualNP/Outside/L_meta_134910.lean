import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134910_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [9, 15]⟩
  ], 16⟩

end PEqualNP.Outside.L_meta_134910_aux

theorem PEqualNP.Outside.L_meta_134910 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4539768337541912000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134910_aux.witness (by decide +kernel)
