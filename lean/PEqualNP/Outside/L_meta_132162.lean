import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [3]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [13, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132162_aux

theorem PEqualNP.Outside.L_meta_132162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14738254681172082831 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132162_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132162_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
