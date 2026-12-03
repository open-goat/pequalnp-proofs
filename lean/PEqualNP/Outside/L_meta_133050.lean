import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

/-!
# L-meta-133050

Six-input truth table `71996316805613636` has an AND/OR/NOT circuit with 12 gates.

The sketch gates are wired up in order, starting at wire index 6 (inputs are wires `0`–`5`):

| gate | op  | inputs | output |
|------|-----|--------|--------|
| 1    | OR  | 0, 2   | 6      |
| 2    | AND | 1, 3   | 7      |
| 3    | AND | 4, 5   | 8      |
| 4    | NOT | 8      | 9      |
| 5    | AND | 0, 9   | 10     |
| 6    | OR  | 3, 10  | 11     |
| 7    | AND | 7, 9   | 12     |
| 8    | OR  | 1, 4   | 13     |
| 9    | NOT | 11     | 14     |
| 10   | AND | 13, 14 | 15     |
| 11   | AND | 6, 12  | 16     |
| 12   | OR  | 15, 16 | 17     |

`ReplayCol.hasCircuitSize_of_colReplay` checks fan-in two, the size bound `12`, and the
column replay on all `2 ^ 6` inputs; `by decide +kernel` discharges the boolean side condition.
-/

theorem PEqualNP.Outside.L_meta_133050 :
    (PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool =>
        (71996316805613636 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    ⟨[⟨.or, [0, 2]⟩,
      ⟨.and, [1, 3]⟩,
      ⟨.and, [4, 5]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [0, 9]⟩,
      ⟨.or, [3, 10]⟩,
      ⟨.and, [7, 9]⟩,
      ⟨.or, [1, 4]⟩,
      ⟨.not, [11]⟩,
      ⟨.and, [13, 14]⟩,
      ⟨.and, [6, 12]⟩,
      ⟨.or, [15, 16]⟩], 17⟩
    (by decide +kernel)
