import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132194_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132194_aux

theorem PEqualNP.Outside.L_meta_132194 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428798948471746581 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132194_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132194_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
