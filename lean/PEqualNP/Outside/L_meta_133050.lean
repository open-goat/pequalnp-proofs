import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133050
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133050

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133050 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71996316805613636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133050.wit (by decide +kernel)
