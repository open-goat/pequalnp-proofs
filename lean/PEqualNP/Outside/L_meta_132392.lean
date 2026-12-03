import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132392_aux

theorem PEqualNP.Outside.L_meta_132392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12320910632592085008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132392_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132392_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
