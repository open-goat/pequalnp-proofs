import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132407_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132407_aux

theorem PEqualNP.Outside.L_meta_132407 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465774028452812117 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132407_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132407_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
