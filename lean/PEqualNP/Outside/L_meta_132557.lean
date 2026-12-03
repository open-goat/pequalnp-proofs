import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [0, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132557_aux

theorem PEqualNP.Outside.L_meta_132557 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (768526372754184584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_132557_aux.witness (by decide +kernel)
