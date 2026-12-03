import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132500_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132500_aux

theorem PEqualNP.Outside.L_meta_132500 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373747496742354949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132500_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132500_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
