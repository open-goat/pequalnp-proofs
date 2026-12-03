import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133114_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [11, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [16, 12]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_133114_aux

theorem PEqualNP.Outside.L_meta_133114 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11595338482435735744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133114_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133114_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
