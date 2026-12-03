import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133020_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133020_aux

theorem PEqualNP.Outside.L_meta_133020 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12440353969244819541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133020_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133020_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
