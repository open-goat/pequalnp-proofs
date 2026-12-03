import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133090_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_133090_aux

theorem PEqualNP.Outside.L_meta_133090 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17712464692112212202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133090_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133090_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
