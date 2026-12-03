import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134458
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134458

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9179743142271041728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134458.wit (by decide +kernel)
