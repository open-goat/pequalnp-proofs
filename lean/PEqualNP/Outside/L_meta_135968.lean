import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135968_aux

-- one explicit circuit (engine/families/xcirc: annealing / exact synthesis on the points the statement asks for)
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 13]⟩], 15⟩

end PEqualNP.Outside.L_meta_135968_aux

open PEqualNP.Outside.L_meta_135968_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135968 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 10 ∧ C.depth 6 ≤ 5 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (7641107365077101226 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨witness, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
