import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132528_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [13, 9]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132528_aux

theorem PEqualNP.Outside.L_meta_132528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608477256319135980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132528_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132528_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
