import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132281_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [4]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132281_aux

theorem PEqualNP.Outside.L_meta_132281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259495391869556160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132281_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132281_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
