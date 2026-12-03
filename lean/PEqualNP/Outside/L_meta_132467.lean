import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132467
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132467

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845557530556236366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132467.wit (by decide +kernel)
