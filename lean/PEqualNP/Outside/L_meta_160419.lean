import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160419_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩
lemma basisC : FanInTwo ckt := by
  simp [ckt, FanInTwo]
end PEqualNP.Outside.L_meta_160419_aux

theorem PEqualNP.Outside.L_meta_160419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574286364153217024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_160419_aux.ckt, PEqualNP.Outside.L_meta_160419_aux.basisC, by decide, by decide +kernel⟩
