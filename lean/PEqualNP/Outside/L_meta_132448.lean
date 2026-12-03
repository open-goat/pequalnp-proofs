import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132448_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 6]⟩, ⟨.not, [15]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132448_aux

theorem PEqualNP.Outside.L_meta_132448 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363770792914509277 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132448_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132448_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
