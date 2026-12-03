import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132377
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132377

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699992544352373506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132377.wit (by decide +kernel)
