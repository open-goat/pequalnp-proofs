import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132531_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 2]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132531_aux

theorem PEqualNP.Outside.L_meta_132531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16195175105621384703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132531_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132531_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
