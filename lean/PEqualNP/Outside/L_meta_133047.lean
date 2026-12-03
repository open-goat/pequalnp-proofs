import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133047_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133047_aux

theorem PEqualNP.Outside.L_meta_133047 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264098200517492800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133047_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133047_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
