import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133084_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [6]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_133084_aux

theorem PEqualNP.Outside.L_meta_133084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17167897705393966670 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133084_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133084_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
