import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [0]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132148_aux

theorem PEqualNP.Outside.L_meta_132148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70639158754329792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132148_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132148_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
