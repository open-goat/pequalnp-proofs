import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132560_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132560_aux

theorem PEqualNP.Outside.L_meta_132560 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16126368822865387359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132560_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132560_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
