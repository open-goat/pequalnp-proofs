import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132029
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132029

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132029 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18438580933268393352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132029.wit (by decide +kernel)
