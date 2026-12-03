import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134570

open PEqualNP.CircuitLowerBounds

def gates : List Gate :=
   [⟨.and, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [17, 16]⟩]

def circ : Circuit := ⟨gates, 18⟩

end PEqualNP.Outside.L_meta_134570

theorem PEqualNP.Outside.L_meta_134570 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650592148366323 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13)) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134570.circ (by decide +kernel)
