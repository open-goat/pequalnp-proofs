import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [12]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_132404_aux

theorem PEqualNP.Outside.L_meta_132404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373276909975555533 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132404_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132404_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
