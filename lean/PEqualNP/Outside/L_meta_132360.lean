import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132360
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132360

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511108056838559197 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132360.wit (by decide +kernel)
