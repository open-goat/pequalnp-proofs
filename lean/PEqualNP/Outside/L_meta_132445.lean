import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [15, 12]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132445_aux

theorem PEqualNP.Outside.L_meta_132445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746756987437776880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132445_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132445_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
