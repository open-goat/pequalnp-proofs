import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Outside.L_lib_7379

def color9 (k : Fin 288) (i : ZMod 9) : Fin 3 :=
  let word : ℕ := (if k.val < 99 then (if k.val < 18 then 99864 else 99940) else (if k.val < 180 then 99428 else (if k.val < 261 then 100420 else 104580)))
  Fin.ofNat 3 ((word >>> (2 * ((i.val + k.val) % 9))) % 4)

def color10 (k : Fin 160) (i : ZMod 10) : Fin 3 :=
  let word : ℕ := (if k.val < 60 then (if k.val < 10 then 279620 else 397860) else (if k.val < 110 then 403044 else 397604))
  Fin.ofNat 3 ((word >>> (2 * ((i.val + k.val) % 10))) % 4)

def color11 (k : Fin 88) (i : ZMod 11) : Fin 3 :=
  let word : ℕ := (if k.val < 44 then (if k.val < 22 then (if k.val < 11 then 1606724 else 1598564) else (if k.val < 33 then 1590852 else 1599044)) else (if k.val < 66 then (if k.val < 55 then 1673284 else 1590820) else (if k.val < 77 then 1598052 else 1597988)))
  Fin.ofNat 3 ((word >>> (2 * ((i.val + k.val) % 11))) % 4)

end PEqualNP.Outside.L_lib_7379

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_7379 : (let balanced := fun (m : ℕ) =>
  ∃ (n : ℕ) (cs : Fin n → ZMod m → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod m, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod m,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod m, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)
balanced 9 ∧ balanced 10 ∧ balanced 11) := by
  refine ⟨?_ , ?_ , ?_ ⟩
  · refine ⟨288, PEqualNP.Outside.L_lib_7379.color9, by decide, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨160, PEqualNP.Outside.L_lib_7379.color10, by decide, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨88, PEqualNP.Outside.L_lib_7379.color11, by decide, ?_, ?_, ?_⟩ <;> decide +kernel
