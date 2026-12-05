import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164248_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164248_aux

theorem PEqualNP.Outside.L_meta_164248 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3744518752003634167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164248_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164248_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
