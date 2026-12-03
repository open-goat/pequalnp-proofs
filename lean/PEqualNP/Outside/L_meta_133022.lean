import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133022
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133022

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133022 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3713274036571668234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133022.wit (by decide +kernel)
