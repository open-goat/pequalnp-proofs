import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134412
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134412

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4553208996077830144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134412.wit (by decide +kernel)
