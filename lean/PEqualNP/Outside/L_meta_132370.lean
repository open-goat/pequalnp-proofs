import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132370
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132370

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132370 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14978145527065742588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132370.wit (by decide +kernel)
