import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132142_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_132142_aux

theorem PEqualNP.Outside.L_meta_132142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14772314236835399116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132142_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132142_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
