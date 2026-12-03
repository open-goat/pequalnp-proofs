import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132462_aux

theorem PEqualNP.Outside.L_meta_132462 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14423340939281891391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132462_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132462_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
