import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133044_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [15, 1]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133044_aux

theorem PEqualNP.Outside.L_meta_133044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378627493546164292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133044_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133044_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
