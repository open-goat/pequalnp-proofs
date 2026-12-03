import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134340_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134340_aux

theorem PEqualNP.Outside.L_meta_134340 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18280587737680958933 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_134340_aux.witness,
   by simp [PEqualNP.Outside.L_meta_134340_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
