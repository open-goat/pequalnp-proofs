import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160457_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160457_aux

theorem PEqualNP.Outside.L_meta_160457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916149564758032384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_160457_aux.ckt, PEqualNP.Outside.L_meta_160457_aux.basisC, by decide, by decide +kernel⟩
