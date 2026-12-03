import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133052_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133052_aux

theorem PEqualNP.Outside.L_meta_133052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446468336724921582 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133052_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133052_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
