import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160391_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160391_aux

theorem PEqualNP.Outside.L_meta_160391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5696858980816473871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_160391_aux.ckt, PEqualNP.Outside.L_meta_160391_aux.basisC, by decide, by decide +kernel⟩
