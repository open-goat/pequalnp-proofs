import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133001_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133001_aux

theorem PEqualNP.Outside.L_meta_133001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4551730889536618496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133001_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133001_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
