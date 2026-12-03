import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132018
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132018

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374957470616319606 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132018.wit (by decide +kernel)
