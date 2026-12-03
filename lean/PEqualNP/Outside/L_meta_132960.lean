import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132960_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [11, 3]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132960_aux

theorem PEqualNP.Outside.L_meta_132960 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994813483938020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132960_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132960_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
