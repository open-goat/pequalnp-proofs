import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133072_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_133072_aux

theorem PEqualNP.Outside.L_meta_133072 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158444209209262986 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133072_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133072_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
