import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132239_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132239_aux

theorem PEqualNP.Outside.L_meta_132239 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (255301699454413312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132239_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132239_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
