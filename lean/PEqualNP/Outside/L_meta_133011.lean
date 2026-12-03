import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133011_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133011_aux

theorem PEqualNP.Outside.L_meta_133011 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5796966107292239142 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133011_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133011_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
