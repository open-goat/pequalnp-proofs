import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay proof pattern: 4af28c95770544f80b99316d1310b2a65819ae14,
-- lean/PEqualNP/Outside/L_meta_131043.lean; witness replaced by the posted circuit.
theorem PEqualNP.Outside.L_meta_135548 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12677903386025186773 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or, [1, 5]⟩,
        ⟨.or, [2, 3]⟩,
        ⟨.or, [0, 4]⟩,
        ⟨.and, [2, 3]⟩,
        ⟨.not, [9]⟩,
        ⟨.not, [8]⟩,
        ⟨.or, [2, 4]⟩,
        ⟨.or, [0, 10]⟩,
        ⟨.and, [6, 13]⟩,
        ⟨.and, [12, 14]⟩,
        ⟨.and, [7, 15]⟩,
        ⟨.or, [11, 16]⟩],
      output := 17 }
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel)
