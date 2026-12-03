import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133004_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_133004_aux

theorem PEqualNP.Outside.L_meta_133004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3710121601440481104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133004_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133004_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
