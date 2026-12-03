import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132419_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132419_aux

theorem PEqualNP.Outside.L_meta_132419 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9852469707428268544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132419_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132419_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
