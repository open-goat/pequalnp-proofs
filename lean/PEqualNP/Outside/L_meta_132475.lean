import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132475_aux

theorem PEqualNP.Outside.L_meta_132475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838266817403456499 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132475_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132475_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
