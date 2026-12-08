import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160452_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [9, 10]⟩], 11⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160452_aux

theorem PEqualNP.Outside.L_meta_160452 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046526356392247296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_160452_aux.ckt, PEqualNP.Outside.L_meta_160452_aux.basisC, by decide, by decide +kernel⟩
