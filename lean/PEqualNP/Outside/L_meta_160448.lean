import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160448_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160448_aux

theorem PEqualNP.Outside.L_meta_160448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281127084425135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_160448_aux.ckt, PEqualNP.Outside.L_meta_160448_aux.basisC, by decide, by decide +kernel⟩
