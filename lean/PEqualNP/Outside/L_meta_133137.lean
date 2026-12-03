import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133137_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [15, 10]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 7]⟩], 18⟩

end PEqualNP.Outside.L_meta_133137_aux

theorem PEqualNP.Outside.L_meta_133137 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13498752631632635823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133137_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133137_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
