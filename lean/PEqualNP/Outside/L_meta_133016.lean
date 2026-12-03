import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133016_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133016_aux

theorem PEqualNP.Outside.L_meta_133016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17447757667235442607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133016_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133016_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
