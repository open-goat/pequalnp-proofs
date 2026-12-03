import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134410
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134410

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413099606294335247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134410.wit (by decide +kernel)
