import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132369_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132369_aux

theorem PEqualNP.Outside.L_meta_132369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433139472725158439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132369_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132369_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
