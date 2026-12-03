import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133415_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133415_aux

theorem PEqualNP.Outside.L_meta_133415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12144176262230296567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133415_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133415_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
