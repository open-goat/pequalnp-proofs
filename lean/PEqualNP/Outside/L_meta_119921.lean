import PEqualNP.Defs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

theorem PEqualNP.Outside.L_meta_119921 :
    ¬ (PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 5) => (1048575 : ℕ).testBit (5 * u.val + v.val)) 0) := by
  rintro ⟨⟨gates, output⟩, _, hsize, hrep⟩
  have hlength : gates.length ≤ 0 := hsize
  have hgates : gates = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlength)
  subst gates
  have h00 := hrep 0 0
  have h11 := hrep 1 1
  change ([true, false, false, false, true, false, false, false, false] : List Bool).getD output false =
    true at h00
  change ([false, true, false, false, false, true, false, false, false] : List Bool).getD output false =
    true at h11
  have hout : output < 9 := by
    by_contra! hout
    have hinput : ([true, false, false, false, true, false, false, false, false] : List Bool).length ≤
        output := hout
    exact Bool.false_ne_true ((List.getD_eq_default _ false hinput).symm.trans h00)
  interval_cases output <;> first
    | exact Bool.false_ne_true h00
    | exact Bool.false_ne_true h11
