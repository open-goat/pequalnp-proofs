import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132555_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [10]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132555_aux

theorem PEqualNP.Outside.L_meta_132555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (721264382602015266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132555_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132555_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
