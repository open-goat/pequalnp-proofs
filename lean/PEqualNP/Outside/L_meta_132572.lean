import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132572_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132572_aux

theorem PEqualNP.Outside.L_meta_132572 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14467603005006921935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132572_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132572_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
