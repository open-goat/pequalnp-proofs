import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132446_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [13, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [16, 14]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132446_aux

theorem PEqualNP.Outside.L_meta_132446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3672809123307061248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132446_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132446_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
