import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160443_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160443_aux

theorem PEqualNP.Outside.L_meta_160443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17271286635182424063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160443_aux.ckt, PEqualNP.Outside.L_meta_160443_aux.basisC, by decide, by decide +kernel⟩
