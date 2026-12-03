import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132554_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [8]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 10]⟩], 16⟩

end PEqualNP.Outside.L_meta_132554_aux

theorem PEqualNP.Outside.L_meta_132554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442241521766957043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132554_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132554_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
