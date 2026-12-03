import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133061_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133061_aux

theorem PEqualNP.Outside.L_meta_133061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10199955540490825856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133061_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133061_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
