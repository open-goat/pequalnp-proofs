import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133092_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133092_aux

theorem PEqualNP.Outside.L_meta_133092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1745805597015181312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133092_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133092_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
