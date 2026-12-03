import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132364_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [13, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132364_aux

theorem PEqualNP.Outside.L_meta_132364 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14915058626019162111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132364_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132364_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
