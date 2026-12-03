import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132459_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_132459_aux

theorem PEqualNP.Outside.L_meta_132459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13776665212057848836 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132459_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132459_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
