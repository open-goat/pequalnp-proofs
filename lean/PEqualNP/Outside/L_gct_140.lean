import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_140

open PEqualNP.RiffleRank

noncomputable def ind {F : Type} [Zero F] [One F] (p : Prop) [Decidable p] : F :=
  if p then 1 else 0

noncomputable def A (F : Type) [Field F] (i : Fin 6) (a : Fin 3) : F :=
  match i.val with
  | 0 => ind (a = 0)
  | 1 => ind (a = 1)
  | 2 => ind (a = 2)
  | 3 => ind (a = 0) + ind (a = 1)
  | 4 => ind (a = 0) + ind (a = 2)
  | _ => ind (a = 1) + ind (a = 2)

noncomputable def C (F : Type) [Field F] (i : Fin 6) (b c : Fin 3) : F :=
  match i.val with
  | 0 => (ind (b = 0) - ind (b = 1) - ind (b = 2)) * ind (c = 0)
  | 1 => (- ind (b = 0) + ind (b = 1) - ind (b = 2)) * ind (c = 1)
  | 2 => (- ind (b = 0) - ind (b = 1) + ind (b = 2)) * ind (c = 2)
  | 3 => ind (b = 0) * ind (c = 1) + ind (b = 1) * ind (c = 0)
  | 4 => ind (b = 0) * ind (c = 2) + ind (b = 2) * ind (c = 0)
  | _ => ind (b = 1) * ind (c = 2) + ind (b = 2) * ind (c = 1)

noncomputable def D (F : Type) [Field F] (i : Fin 6) (b d : Fin 3) : F :=
  match i.val with
  | 0 => ind (d = 0)
  | 1 => ind (d = 1)
  | 2 => ind (d = 2)
  | 3 => ind (b = 0) * ind (d = 1) + ind (b = 1) * ind (d = 0)
  | 4 => ind (b = 0) * ind (d = 2) + ind (b = 2) * ind (d = 0)
  | _ => ind (b = 1) * ind (d = 2) + ind (b = 2) * ind (d = 1)

noncomputable def g (F : Type) [Field F] (i : Fin 6) : Fin 3 → Fin 3 → Fin 3 → Fin 3 → F :=
  fun a b c d => A F i a * C F i b c * D F i b d

end PEqualNP.Outside.L_gct_140

open PEqualNP.Outside.L_gct_140

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_gct_140 : ∀ (F : Type) [Field F],
    PEqualNP.RiffleRank.RiffleRankLe 6 (PEqualNP.RiffleRank.pairId (Fin 3) F) := by
  intro F _i
  refine ⟨g F, ?_, ?_⟩
  · intro i
    refine ⟨A F i, C F i, D F i, ?_⟩
    intro a b c d
    rfl
  · intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [g, A, C, D, ind, PEqualNP.RiffleRank.pairId, Fin.sum_univ_six]
