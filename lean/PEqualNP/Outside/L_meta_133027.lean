import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133027
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [11]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133027

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746975829142931978 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133027.wit (by decide +kernel)
