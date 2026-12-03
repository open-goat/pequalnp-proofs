import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134473
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134473

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134473 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14705040441679740510 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134473.wit (by decide +kernel)
