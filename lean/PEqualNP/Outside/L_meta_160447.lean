import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160447_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [2, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160447_aux

theorem PEqualNP.Outside.L_meta_160447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445894120903864560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160447_aux.ckt, PEqualNP.Outside.L_meta_160447_aux.basisC, by decide, by decide +kernel⟩
