import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132468_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132468_aux

theorem PEqualNP.Outside.L_meta_132468 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14680345000472282453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132468_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132468_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
