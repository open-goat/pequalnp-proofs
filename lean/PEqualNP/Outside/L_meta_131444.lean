import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131444
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131444

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10453230035865374719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131444.wit (by decide +kernel)
