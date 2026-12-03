import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133032
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133032

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13825411971553243376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133032.wit (by decide +kernel)
