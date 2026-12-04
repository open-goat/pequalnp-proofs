import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139643_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 7]⟩], 8⟩

theorem witness_mono : Monotone2 witness := by
  simp [Monotone2, witness]

theorem witness_fanin : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_139643_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139643 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422762114489437320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_139643_aux.witness, PEqualNP.Outside.L_meta_139643_aux.witness_fanin, by decide, ?_⟩
  decide +kernel
