import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132369
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132369

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433139472725158439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132369.wit (by decide +kernel)
