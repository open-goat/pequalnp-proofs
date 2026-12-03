import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133120_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [14, 12]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133120_aux

theorem PEqualNP.Outside.L_meta_133120 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12465018686995694660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133120_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133120_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
