import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132000
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132000

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132000 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433739999364107485 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132000.wit (by decide +kernel)
