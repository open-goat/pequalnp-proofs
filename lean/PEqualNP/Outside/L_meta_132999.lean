import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132999_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132999_aux

theorem PEqualNP.Outside.L_meta_132999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480194018440196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132999_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132999_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
