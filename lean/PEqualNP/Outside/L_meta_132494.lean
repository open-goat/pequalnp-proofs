import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132494
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132494

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132494 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742977650427137 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132494.wit (by decide +kernel)
