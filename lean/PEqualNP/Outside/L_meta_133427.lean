import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133427
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133427

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6876433829933525504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133427.wit (by decide +kernel)
