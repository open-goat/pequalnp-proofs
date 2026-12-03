import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133111
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133111

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17271239725277365711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133111.wit (by decide +kernel)
