import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133416_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [10]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133416_aux

theorem PEqualNP.Outside.L_meta_133416 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16351134169413857199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133416_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133416_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
