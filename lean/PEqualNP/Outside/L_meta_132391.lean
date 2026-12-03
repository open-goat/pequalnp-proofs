import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132391_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [8]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [15, 11]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132391_aux

theorem PEqualNP.Outside.L_meta_132391 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12313109537514062595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132391_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132391_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
