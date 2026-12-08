import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160449_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 11]⟩], 12⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160449_aux

theorem PEqualNP.Outside.L_meta_160449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427321935239774122 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_160449_aux.ckt, PEqualNP.Outside.L_meta_160449_aux.basisC, by decide, by decide +kernel⟩
