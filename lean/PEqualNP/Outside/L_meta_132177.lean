import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132177_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132177_aux

theorem PEqualNP.Outside.L_meta_132177 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445242879559349041 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132177_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132177_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
