import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132969
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132969

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11530622488816242447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132969.wit (by decide +kernel)
