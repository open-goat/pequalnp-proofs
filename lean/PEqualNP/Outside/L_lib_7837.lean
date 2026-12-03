import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_7837 :
    let feasible := fun (a b c : Fin 3) => (List.range 81).any (fun k => (6 : Nat).testBit c.val && (a.val != ((k / 3) % 3)) && (b.val != ((k / 9) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 27) % 3)) && (((k / 3) % 3) != ((k / 9) % 3)) && (((k / 9) % 3) != ((k / 27) % 3))); ∀ a b c : Fin 3, feasible a b c = (114517270 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  dsimp only
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
