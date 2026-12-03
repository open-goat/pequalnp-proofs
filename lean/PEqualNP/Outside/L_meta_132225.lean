import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132225_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [14, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132225_aux

theorem PEqualNP.Outside.L_meta_132225 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6152005534739364464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132225_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132225_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
