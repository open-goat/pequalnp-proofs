import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133428
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [12]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133428

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17798263112761026319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133428.wit (by decide +kernel)
