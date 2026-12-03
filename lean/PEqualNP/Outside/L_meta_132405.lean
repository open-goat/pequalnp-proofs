import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132405_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132405_aux

theorem PEqualNP.Outside.L_meta_132405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12460524401540728695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132405_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132405_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
