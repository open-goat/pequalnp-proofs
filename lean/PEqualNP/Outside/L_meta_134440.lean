import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134440
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134440

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134440 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17428949253479159295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134440.wit (by decide +kernel)
