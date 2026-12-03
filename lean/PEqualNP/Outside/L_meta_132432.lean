import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132432_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132432_aux

theorem PEqualNP.Outside.L_meta_132432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653254005306753020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132432_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132432_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
