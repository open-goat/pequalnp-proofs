import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132402_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 9]⟩], 18⟩

end PEqualNP.Outside.L_meta_132402_aux

theorem PEqualNP.Outside.L_meta_132402 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212945417776529418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132402_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132402_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
