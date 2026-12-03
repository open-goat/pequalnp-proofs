import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133006_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133006_aux

theorem PEqualNP.Outside.L_meta_133006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17159817321362483951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133006_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133006_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
