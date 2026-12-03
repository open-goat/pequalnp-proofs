import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133018_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133018_aux

theorem PEqualNP.Outside.L_meta_133018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18295504931703944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133018_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133018_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
