import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133003
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133003

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444764336308123511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133003.wit (by decide +kernel)
