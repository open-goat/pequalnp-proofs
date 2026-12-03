import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133417
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133417

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133417 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376772443407669 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133417.wit (by decide +kernel)
