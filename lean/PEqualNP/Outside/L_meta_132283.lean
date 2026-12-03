import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132283_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 10]⟩], 17⟩

end PEqualNP.Outside.L_meta_132283_aux

theorem PEqualNP.Outside.L_meta_132283 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9765905672234858240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132283_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132283_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
