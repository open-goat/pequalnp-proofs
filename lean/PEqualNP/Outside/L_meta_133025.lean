import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133025
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [7, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133025

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133025 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423007455850375253 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133025.wit (by decide +kernel)
