import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160455_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [8, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160455_aux

theorem PEqualNP.Outside.L_meta_160455 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073624287914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160455_aux.ckt, PEqualNP.Outside.L_meta_160455_aux.basisC, by decide, by decide +kernel⟩
