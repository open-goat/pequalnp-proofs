import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135155_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_135155_aux

theorem PEqualNP.Outside.L_meta_135155 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867051035788577288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_135155_aux.witness (by decide +kernel)
