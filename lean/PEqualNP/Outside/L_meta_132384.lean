import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [12]⟩, ⟨.not, [3]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_132384_aux

theorem PEqualNP.Outside.L_meta_132384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3471990319890493440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132384_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132384_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
