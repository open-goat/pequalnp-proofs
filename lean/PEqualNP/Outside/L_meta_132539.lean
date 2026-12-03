import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 12]⟩], 16⟩

end PEqualNP.Outside.L_meta_132539_aux

theorem PEqualNP.Outside.L_meta_132539 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2859547719912861568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132539_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132539_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
