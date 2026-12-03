import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132375_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [12, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132375_aux

theorem PEqualNP.Outside.L_meta_132375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437737703114212339 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132375_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132375_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
