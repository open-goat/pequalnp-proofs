import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133040_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133040_aux

theorem PEqualNP.Outside.L_meta_133040 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505391414743955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133040_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133040_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
