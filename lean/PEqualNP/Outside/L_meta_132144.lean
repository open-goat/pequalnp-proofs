import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [9]⟩, ⟨.and, [15, 8]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132144_aux

theorem PEqualNP.Outside.L_meta_132144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406471595270138980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132144_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132144_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
