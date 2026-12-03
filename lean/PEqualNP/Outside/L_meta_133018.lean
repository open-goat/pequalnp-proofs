import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133018
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133018

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18295504931703944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133018.wit (by decide +kernel)
