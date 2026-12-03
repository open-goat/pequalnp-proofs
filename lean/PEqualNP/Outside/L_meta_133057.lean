import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133057
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133057

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (69182097125132480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133057.wit (by decide +kernel)
