import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132479_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 0]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132479_aux

theorem PEqualNP.Outside.L_meta_132479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (713037579454592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132479_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132479_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
