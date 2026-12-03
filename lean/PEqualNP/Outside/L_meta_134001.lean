import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134001
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [7, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134001

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446368843639267491 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134001.wit (by decide +kernel)
