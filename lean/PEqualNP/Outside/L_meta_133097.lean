import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133097
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133097

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16104976804841788160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133097.wit (by decide +kernel)
