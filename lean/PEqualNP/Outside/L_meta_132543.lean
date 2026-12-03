import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132543_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 11]⟩], 16⟩

end PEqualNP.Outside.L_meta_132543_aux

theorem PEqualNP.Outside.L_meta_132543 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18207191964152799392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132543_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132543_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
