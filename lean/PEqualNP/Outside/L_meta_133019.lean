import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133019_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133019_aux

theorem PEqualNP.Outside.L_meta_133019 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226103839486848750 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133019_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133019_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
