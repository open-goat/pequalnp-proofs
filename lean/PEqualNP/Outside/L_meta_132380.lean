import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [13, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132380_aux

theorem PEqualNP.Outside.L_meta_132380 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2373362846621748428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132380_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132380_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
