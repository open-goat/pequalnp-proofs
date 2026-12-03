import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134856

open PEqualNP.CircuitLowerBounds

def gates : List Gate :=
   [⟨.and, [0, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.and, [16, 12]⟩]

def circ : Circuit := ⟨gates, 17⟩

end PEqualNP.Outside.L_meta_134856

theorem PEqualNP.Outside.L_meta_134856 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650099832923911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12)) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134856.circ (by decide +kernel)
