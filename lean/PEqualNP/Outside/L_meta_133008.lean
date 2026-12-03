import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133008_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [8]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133008_aux

theorem PEqualNP.Outside.L_meta_133008 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13883471389436609283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133008_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133008_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
