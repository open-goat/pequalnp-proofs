import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134462
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134462

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967265239006335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134462.wit (by decide +kernel)
