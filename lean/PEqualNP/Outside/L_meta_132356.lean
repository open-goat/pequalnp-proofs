import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132356_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [11, 2]⟩, ⟨.not, [12]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132356_aux

theorem PEqualNP.Outside.L_meta_132356 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14767356164586894688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132356_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132356_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
