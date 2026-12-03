import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134913_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_134913_aux

theorem PEqualNP.Outside.L_meta_134913 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289003276224565247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_134913_aux.witness,
   by simp [PEqualNP.Outside.L_meta_134913_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
