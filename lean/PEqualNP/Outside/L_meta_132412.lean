import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132412
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [7, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132412

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15914947331833716974 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132412.wit (by decide +kernel)
