import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132534_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132534_aux

theorem PEqualNP.Outside.L_meta_132534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1032461554311557360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132534_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132534_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
