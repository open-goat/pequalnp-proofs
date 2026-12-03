import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132458_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132458_aux

theorem PEqualNP.Outside.L_meta_132458 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432758693810032730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132458_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132458_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
