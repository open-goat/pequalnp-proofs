import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131493
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_131493

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_131493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158702809285198165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131493.wit (by decide +kernel)
