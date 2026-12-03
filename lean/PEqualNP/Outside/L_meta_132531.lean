import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132531
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132531

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16195175105621384703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132531.wit (by decide +kernel)
