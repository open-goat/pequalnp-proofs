import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132491_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [12, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132491_aux

theorem PEqualNP.Outside.L_meta_132491 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15132025113402851498 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132491_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132491_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
