import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132570_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [15, 10]⟩], 16⟩

end PEqualNP.Outside.L_meta_132570_aux

theorem PEqualNP.Outside.L_meta_132570 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8390894890837475842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132570_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132570_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
