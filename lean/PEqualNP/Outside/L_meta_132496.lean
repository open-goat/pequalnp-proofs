import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132496_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132496_aux

theorem PEqualNP.Outside.L_meta_132496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (286541869955611888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132496_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132496_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
