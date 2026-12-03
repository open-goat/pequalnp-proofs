import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132196_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [11, 2]⟩, ⟨.not, [12]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132196_aux

theorem PEqualNP.Outside.L_meta_132196 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11569641956229451535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132196_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132196_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
