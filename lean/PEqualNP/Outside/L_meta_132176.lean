import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132176_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [12, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [14, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132176_aux

theorem PEqualNP.Outside.L_meta_132176 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16126510436729195155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132176_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132176_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
