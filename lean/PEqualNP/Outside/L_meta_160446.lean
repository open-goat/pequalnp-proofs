import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160446_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160446_aux

theorem PEqualNP.Outside.L_meta_160446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17942333214567694336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160446_aux.ckt, PEqualNP.Outside.L_meta_160446_aux.basisC, by decide, by decide +kernel⟩
