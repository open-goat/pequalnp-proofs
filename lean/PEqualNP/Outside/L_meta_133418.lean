import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133418
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133418

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374742776216499199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133418.wit (by decide +kernel)
