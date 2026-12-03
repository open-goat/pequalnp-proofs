import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [14, 13]⟩], 15⟩

end PEqualNP.Outside.L_meta_132557_aux

theorem PEqualNP.Outside.L_meta_132557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (768526372754184584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132557_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132557_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
