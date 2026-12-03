import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133430
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133430

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133430 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71117133974536192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133430.wit (by decide +kernel)
