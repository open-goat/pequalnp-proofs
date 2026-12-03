import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133113_aux

theorem PEqualNP.Outside.L_meta_133113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17167914218981691151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133113_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133113_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
