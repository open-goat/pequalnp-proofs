import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132175_aux

theorem PEqualNP.Outside.L_meta_132175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446735492359319712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132175_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132175_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
