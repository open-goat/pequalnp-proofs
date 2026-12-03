import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [3]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132361_aux

theorem PEqualNP.Outside.L_meta_132361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365599780517279350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132361_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132361_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
