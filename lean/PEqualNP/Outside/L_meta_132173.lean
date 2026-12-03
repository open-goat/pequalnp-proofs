import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132173_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132173_aux

theorem PEqualNP.Outside.L_meta_132173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919132902608792800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132173_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132173_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
