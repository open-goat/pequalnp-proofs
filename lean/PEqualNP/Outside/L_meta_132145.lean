import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132145_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132145_aux

theorem PEqualNP.Outside.L_meta_132145 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14626225918335172821 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132145_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132145_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
