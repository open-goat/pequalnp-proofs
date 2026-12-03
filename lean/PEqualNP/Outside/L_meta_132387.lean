import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132387_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132387_aux

theorem PEqualNP.Outside.L_meta_132387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9835992940307498055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132387_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132387_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
