import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132515_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132515_aux

theorem PEqualNP.Outside.L_meta_132515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838957879635978922 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132515_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132515_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
