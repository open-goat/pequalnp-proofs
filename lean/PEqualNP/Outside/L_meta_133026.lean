import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133026
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133026

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133026 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15852908770966547114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133026.wit (by decide +kernel)
