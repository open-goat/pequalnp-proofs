import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_140

def leftFactors (F : Type) [Field F] : Fin 6 → Fin 3 → F :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

def coefficients (F : Type) [Field F] : Fin 3 → Fin 3 → Fin 6 → F :=
  ![![![1, 0, 0, 0, 0, 0], ![0, -1, 0, 1, 0, 0], ![0, 0, -1, 0, 1, 0]],
    ![![-1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 1]],
    ![![-1, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0]]]

def supports (F : Type) [Field F] : Fin 3 → Fin 3 → Fin 6 → F :=
  ![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 0, 1, 0, 1, 0]],
    ![![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1]],
    ![![1, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0]]]

set_option maxHeartbeats 800000 in
lemma construction (F : Type) [Field F] :
    PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) := by
  refine ⟨fun i a b c d => leftFactors F i a * coefficients F b c i * supports F b d i,
    fun i => ⟨leftFactors F i, fun b c => coefficients F b c i,
      fun b d => supports F b d i, fun _ _ _ _ => rfl⟩, ?_⟩
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [PEqualNP.RiffleRank.pairId, Fin.sum_univ_succ,
      leftFactors, coefficients, supports]

end PEqualNP.Outside.L_gct_140

theorem PEqualNP.Outside.L_gct_140 :
    ∀ (F : Type) [Field F], PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) :=
  PEqualNP.Outside.L_gct_140.construction
