import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7514_aux

open PEqualNP.UniformTemplate

private def rules : List Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119]

private def s0 : List Nat := rules.map fun _ => 0

-- Iteration lemmas adapted from lean/PEqualNP/Outside/L_lib_7449.lean
-- at 21faa2429c0eccfd3eae45a3e323e11eedce2844 (Apache-2.0).
-- The round certificates below are for the posted ten-vertex graph.
private theorem iterate_add (n r m : Nat) (T : List Rule) (a b : Nat) (s : List Nat) :
    iter n r m T (a + b) s = iter n r m T b (iter n r m T a s) := by
  induction a generalizing s with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (round n r m T s)

private theorem iterate_fixed (n r m : Nat) (T : List Rule) (s : List Nat)
    (h : round n r m T s = s) (k : Nat) : iter n r m T k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter, h, ih]

private theorem answer_of_fixed (n r m : Nat) (T : List Rule) (k : Nat) (s : List Nat)
    (bound : k ≤ T.length * n ^ r)
    (reach : iter n r m T k (T.map fun _ => 0) = s) (fixed : round n r m T s = s) :
    answer n r m T = (getRel s T.length == 2 ^ (n ^ r) - 1) := by
  have clock : T.length * n ^ r = k + (T.length * n ^ r - k) := by omega
  unfold answer
  rw [clock, iterate_add, reach, iterate_fixed _ _ _ _ _ fixed]

private def s1 : List Nat := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0xf8fe3f8fe3f8fe3f8fe3f8fe3, 0x0, 0x40100401004010040100401, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x40100401004010040100401, 0x0, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x40100401004010040100401, 0x40100401004010040100401, 0xffbfeffbfeffbfeffbfeffbfe, 0xfffffffffffffffffffffffff, 0x0, 0x1, 0x3ff, 0x1, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step1 : round 10 2 29701506797642 rules s0 = s1 := by
  decide +kernel

private def s2 : List Nat := [0x0, 0x0, 0x0, 0x0, 0x40100401004010040100401, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x40100401004010040100401, 0x40100401004010040100401, 0xffbfeffbfeffbfeffbfeffbfe, 0xfffffffffffffffffffffffff, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0x741d0741d0741d0741d0741d, 0xf8be2f8be2f8be2f8be2f8be2, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0xf8fe3f8fe3f8fe3f8fe3f8fe3, 0x0, 0x40100401004010040100401, 0x8010020040080000000000800, 0xffffffffffffc0000000ffc00, 0x200c0380f000000000ff000, 0xff3fcff3fcff3fcff3fcff3fc, 0xc0300c0300c0300c0300c03, 0x80200802008020080200802, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400800, 0xffffffffffffffffffffffc00, 0x200c0380f03e0fc3f8ff000, 0xff3fcff3fcff3fcff3fcff3fc, 0xc0300c0300c0300c0300c03, 0x80200802008020080200802, 0x80200802008020080200802, 0x80200802008020080200802, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x40100401004010040100401, 0x80200802008020080200802, 0x0, 0x80200802008020080200802, 0xc0300c0300c0300c0300c03, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc0300c0300c0300c0300c03, 0xc0300c0300c0300c0300c03, 0xff3fcff3fcff3fcff3fcff3fc, 0xfffffffffffffffffffffffff, 0x0, 0x801, 0xfffff, 0xc03, 0x0, 0x0, 0x0, 0xc03, 0x0, 0x0, 0x0, 0xc03, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step2 : round 10 2 29701506797642 rules s1 = s2 := by
  decide +kernel

private def s3 : List Nat := [0x0, 0x0, 0x0, 0x0, 0xc0300c0300c0300c0300c03, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xc0300c0300c0300c0300c03, 0xc0300c0300c0300c0300c03, 0xff3fcff3fcff3fcff3fcff3fc, 0xfffffffffffffffffffffffff, 0x0, 0x801, 0xfffff, 0x7001c, 0x771dc771dc771dc771dc771dc, 0x77ddf77ddf77ddf77ddf77ddf, 0x8822088220882208822088220, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0xf8fe3f8fe3f8fe3f8fe3f8fe3, 0x0, 0x40100401004010040100401, 0x8000000000080000000000000, 0xffc0000000ffc000000000000, 0xf00000000000000, 0xf03c0f03c0f03c0f03c0f03c0, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x802008020080200802008020, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400000, 0xffffffffffffffffffff00000, 0x200c0380f03e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x100401004010040100401004, 0x100401004010040100401004, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xc0300c0300c0300c0300c03, 0x802008020080200802008020, 0x0, 0x802008020080200802008020, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0xf73dcf73dcf73dcf73dcf73dc, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000801, 0xffc0000000fffff, 0x8c000000008c23, 0x0, 0x0, 0x0, 0x8c000000008c23, 0x0, 0x0, 0x0, 0x8c000000008c23, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step3 : round 10 2 29701506797642 rules s2 = s3 := by
  decide +kernel

private def s4 : List Nat := [0x0, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0xf73dcf73dcf73dcf73dcf73dc, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000801, 0xffc0000000fffff, 0xc1000000007001c, 0xf73dcf73dcf73dcf73dcf73dc, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0xf8fe3f8fe3f8fe3f8fe3f8fe3, 0x0, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x100401004010040100401004, 0x100401004010040100401004, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x100401004010040100401004, 0x100401004010040100401004, 0x0, 0x0, 0x0, 0x9c2709c2709c2709c2709c27, 0x9c2709c2709c2709c2709c27, 0xf63d8f63d8f63d8f63d8f63d8, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000801, 0xffc0000000fffff, 0x8c000000008c23, 0x400000, 0x3ff00000, 0x400000, 0x8c000000408c23, 0x0, 0x0, 0x0, 0x8c000000408c23, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step4 : round 10 2 29701506797642 rules s3 = s4 := by
  decide +kernel

private def s5 : List Nat := [0x0, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x100401004010040100401004, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x9c2709c2709c2709c2709c27, 0x9c2709c2709c2709c2709c27, 0xf63d8f63d8f63d8f63d8f63d8, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000801, 0xffc0000000fffff, 0xc1000000007001c, 0xf73dcf73dcf73dcf73dcf73dc, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0xf8fe3f8fe3f8fe3f8fe3f8fe3, 0x0, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x701c0701c0701c0701c0701c0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x701c0701c0701c0701c0701c0, 0xfffffffffffffffffffffffff, 0x0, 0x8010020040000100200000000, 0xffffffffff003ffffc0000000, 0x200c0380003e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x100401004010040100401004, 0x0, 0x100401004010040100401004, 0x0, 0x701c0701c0701c0701c0701c0, 0x701c0701c0701c0701c0701c0, 0x9c2709c2709c2709c2709c27, 0x79de779de779de779de779de7, 0x8621886218862188621886218, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000801, 0xffc0000000fffff, 0x8c000000008c23, 0x400000, 0x3ff00000, 0x400000, 0x8c000000408c23, 0x10020040000000000000000, 0x3fffffff000000000000000, 0x1c0701c0000000000000000, 0x1c0701c008c000000408c23, 0x10080000000000000000, 0xfffff000000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step5 : round 10 2 29701506797642 rules s4 = s5 := by
  decide +kernel

private def s6 : List Nat := [0x0, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x100401004010040100401004, 0x701c0701c0701c0701c0701c0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x9c2709c2709c2709c2709c27, 0x79de779de779de779de779de7, 0x8621886218862188621886218, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000801, 0xffc0000000fffff, 0xc1000000007001c, 0xf73dcf73dcf73dcf73dcf73dc, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0xf8fe3f8fe3f8fe3f8fe3f8fe3, 0x0, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x0, 0x10020040000000000000000, 0x3fffffff000000000000000, 0x23697886000000000000000, 0xbfafebfafebfafebfafebfafe, 0x8621886218862188621886218, 0x8621886218862188621886218, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100200000000, 0xffc0000000003ffffc0000000, 0x3e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0x0, 0x8621886218862188621886218, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x100401004010040100401004, 0x8621886218862188621886218, 0x8721c8721c8721c8721c8721c, 0x701c0701c0701c0701c0701c0, 0x0, 0x701c0701c0701c0701c0701c0, 0x8fe3f8fe3f8fe3f8fe3f8fe3f, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x80000000000801, 0xffc0000000fffff, 0x8c000000008c23, 0x8000000000000100200400000, 0xffc0000000003fffffff00000, 0x87000000000021c8721c00000, 0x870000000008e1c8721c08c23, 0x10020040000000000000000, 0x3fffffff000000000000000, 0x1c0701c0000000000000000, 0x871c0701c008e1c8721c08c23, 0x400010080002000000000000, 0xffc00fffff003ff0000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step6 : round 10 2 29701506797642 rules s5 = s6 := by
  decide +kernel

private def s7 : List Nat := [0x0, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x8721c8721c8721c8721c8721c, 0x701c0701c0701c0701c0701c0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8fe3f8fe3f8fe3f8fe3f8fe3f, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x80000000000801, 0xffc0000000fffff, 0xc1000000007001c, 0xf73dcf73dcf73dcf73dcf73dc, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0xf8fe3f8fe3f8fe3f8fe3f8fe3, 0x0, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100200400000, 0xffc0000000003fffffff00000, 0x6c0000000000381205e100000, 0xfc7f1fc7f1fc7f1fc7f1fc7f1, 0x0, 0x10020040000000000000000, 0x3fffffff000000000000000, 0x23697886000000000000000, 0xbfafebfafebfafebfafebfafe, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x0, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step7 : round 10 2 29701506797642 rules s6 = s7 := by
  decide +kernel

private def s8 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x0, 0x0, 0x180601806018060180601806, 0x180601806018060180601806, 0x180601806018060180601806, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x180601806018060180601806, 0x180601806018060180601806, 0xfe7f9fe7f9fe7f9fe7f9fe7f9, 0xfffffffffffffffffffffffff, 0x0, 0x400800, 0x3ffffc00, 0x601800, 0x0, 0x0, 0x0, 0x601800, 0x0, 0x0, 0x0, 0x601800, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step8 : round 10 2 29701506797642 rules s7 = s8 := by
  decide +kernel

private def s9 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x180601806018060180601806, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x180601806018060180601806, 0x180601806018060180601806, 0xfe7f9fe7f9fe7f9fe7f9fe7f9, 0xfffffffffffffffffffffffff, 0x0, 0x400800, 0x3ffffc00, 0x1e170000, 0x785e1785e1785e1785e1785e1, 0x79de779de779de779de779de7, 0x8621886218862188621886218, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x8000000000000100200000000, 0xffc0000000003ffffc0000000, 0x3e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200000001, 0xfffffffffffffffffc00003ff, 0x200c0380f03e0fc000003fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0xfffffffffffffffffffffffff, 0x180601806018060180601806, 0x200802008020080200802008, 0x0, 0x200802008020080200802008, 0x380e0380e0380e0380e0380e, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x380e0380e0380e0380e0380e, 0x380e0380e0380e0380e0380e, 0xfc7f1fc7f1fc7f1fc7f1fc7f1, 0xfffffffffffffffffffffffff, 0x0, 0x200400800, 0xfffffffc00, 0x380e03800, 0x0, 0x0, 0x0, 0x380e03800, 0x0, 0x0, 0x0, 0x380e03800, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step9 : round 10 2 29701506797642 rules s8 = s9 := by
  decide +kernel

private def s10 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x380e0380e0380e0380e0380e, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x380e0380e0380e0380e0380e, 0x380e0380e0380e0380e0380e, 0xfc7f1fc7f1fc7f1fc7f1fc7f1, 0xfffffffffffffffffffffffff, 0x0, 0x200400800, 0xfffffffc00, 0x205e170000, 0x785e1785e1785e1785e1785e1, 0x7bdef7bdef7bdef7bdef7bdef, 0x8421084210842108421084210, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x8000000000000100000000000, 0xffc0000000003ff0000000000, 0x3e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100000000001, 0xfffffffffffffff00000003ff, 0x200c0380f03e000000003fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0xfffffffffffffffffffffffff, 0x380e0380e0380e0380e0380e, 0x401004010040100401004010, 0x0, 0x401004010040100401004010, 0x781e0781e0781e0781e0781e, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x781e0781e0781e0781e0781e, 0x781e0781e0781e0781e0781e, 0xf87e1f87e1f87e1f87e1f87e1, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x1e0781e07800, 0x0, 0x0, 0x0, 0x1e0781e07800, 0x0, 0x0, 0x0, 0x1e0781e07800, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step10 : round 10 2 29701506797642 rules s9 = s10 := by
  decide +kernel

private def s11 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x781e0781e0781e0781e0781e, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x781e0781e0781e0781e0781e, 0x781e0781e0781e0781e0781e, 0xf87e1f87e1f87e1f87e1f87e1, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x381205e170000, 0xf87e1f87e1f87e1f87e1f87e1, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080000000000001, 0xffffffffffffc0000000003ff, 0x200c0380f000000000003fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x781e0781e0781e0781e0781e, 0x0, 0x0, 0x0, 0x781e0781e0781e0781e0781e, 0x0, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x7c1f07c1f07c1f07c1f07c1f, 0x7c1f07c1f07c1f07c1f07c1f, 0xf83e0f83e0f83e0f83e0f83e0, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x1e0781e07800, 0x1, 0x3ff, 0x1, 0x1e0781e07801, 0x0, 0x0, 0x0, 0x1e0781e07801, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step11 : round 10 2 29701506797642 rules s10 = s11 := by
  decide +kernel

private def s12 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x781e0781e0781e0781e0781e, 0x40100401004010040100401, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x7c1f07c1f07c1f07c1f07c1f, 0x7c1f07c1f07c1f07c1f07c1f, 0xf83e0f83e0f83e0f83e0f83e0, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x381205e170000, 0xf87e1f87e1f87e1f87e1f87e1, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080000000000000, 0xffffffffffffc000000000000, 0x200c0380f00000000000000, 0xf03c0f03c0f03c0f03c0f03c0, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x802008020080200802008020, 0x802008020080200802008020, 0x802008020080200802008020, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x781e0781e0781e0781e0781e, 0x0, 0x0, 0x0, 0x781e0781e0781e0781e0781e, 0x40100401004010040100401, 0x802008020080200802008020, 0x842108421084210842108421, 0x0, 0x0, 0x0, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xf03c0f03c0f03c0f03c0f03c0, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x1e0781e07800, 0x80000000000001, 0xffc0000000003ff, 0x84000000000021, 0x841e0781e07821, 0x0, 0x0, 0x0, 0x841e0781e07821, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step12 : round 10 2 29701506797642 rules s11 = s12 := by
  decide +kernel

private def s13 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x781e0781e0781e0781e0781e, 0x842108421084210842108421, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xf03c0f03c0f03c0f03c0f03c0, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x381205e170000, 0xf87e1f87e1f87e1f87e1f87e1, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000001, 0xffc0000000003ff, 0xc1000000000001c, 0xc731cc731cc731cc731cc731c, 0xc0300c0300c0300c0300c0300, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc0300c0300c0300c0300c0300, 0xfffffffffffffffffffffffff, 0x0, 0x8010020040000000000000000, 0xffffffffff000000000000000, 0x200c0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x781e0781e0781e0781e0781e, 0x0, 0x0, 0x0, 0x781e0781e0781e0781e0781e, 0x842108421084210842108421, 0x0, 0x842108421084210842108421, 0x0, 0xc0300c0300c0300c0300c0300, 0xc0300c0300c0300c0300c0300, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xcff3fcff3fcff3fcff3fcff3f, 0x300c0300c0300c0300c0300c0, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x1e0781e07800, 0x80000000000001, 0xffc0000000003ff, 0x84000000000021, 0x841e0781e07821, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0xc030000000000000000000000, 0xc0300000000841e0781e07821, 0x4020000000000000000000000, 0xfffff00000000000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step13 : round 10 2 29701506797642 rules s12 = s13 := by
  decide +kernel

private def s14 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x781e0781e0781e0781e0781e, 0x842108421084210842108421, 0xc0300c0300c0300c0300c0300, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xcff3fcff3fcff3fcff3fcff3f, 0x300c0300c0300c0300c0300c0, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x381205e170000, 0xf87e1f87e1f87e1f87e1f87e1, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000001, 0xffc0000000003ff, 0xc1000000000001c, 0xc731cc731cc731cc731cc731c, 0x0, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x6c23600000000000000000000, 0xedbb6edbb6edbb6edbb6edbb6, 0x2008020080200802008020080, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0x0, 0x20040000000000000000, 0xfffff000000000000000, 0xc0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0x0, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x781e0781e0781e0781e0781e, 0x0, 0x0, 0x0, 0x781e0781e0781e0781e0781e, 0x842108421084210842108421, 0x2008020080200802008020080, 0x284a1284a1284a1284a1284a1, 0xc0300c0300c0300c0300c0300, 0x0, 0xc0300c0300c0300c0300c0300, 0x2fcbf2fcbf2fcbf2fcbf2fcbf, 0xeffbfeffbfeffbfeffbfeffbf, 0x1004010040100401004010040, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x1e0781e07800, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x284002840000000000a1, 0x284002841e0781e078a1, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0xc030000000000000000000000, 0xc0300284002841e0781e078a1, 0x4020000000000000000000000, 0xfffff00000000000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step14 : round 10 2 29701506797642 rules s13 = s14 := by
  decide +kernel

private def s15 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x781e0781e0781e0781e0781e, 0x284a1284a1284a1284a1284a1, 0xc0300c0300c0300c0300c0300, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x2fcbf2fcbf2fcbf2fcbf2fcbf, 0xeffbfeffbfeffbfeffbfeffbf, 0x1004010040100401004010040, 0xfffffffffffffffffffffffff, 0x0, 0x100200400800, 0x3fffffffffc00, 0x381205e170000, 0xf87e1f87e1f87e1f87e1f87e1, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x97800c1000000000001c, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0x1004010040100401004010040, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x6c23600000000000000000000, 0xedbb6edbb6edbb6edbb6edbb6, 0x0, 0x1004010040100401004010040, 0xfffffffffffffffffffffffff, 0x0, 0x40000000000000000, 0x3ff000000000000000, 0x380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x781e0781e0781e0781e0781e, 0x0, 0x0, 0x0, 0x781e0781e0781e0781e0781e, 0x284a1284a1284a1284a1284a1, 0x0, 0x284a1284a1284a1284a1284a1, 0xc0300c0300c0300c0300c0300, 0x1004010040100401004010040, 0xd0340d0340d0340d0340d0340, 0x2fcbf2fcbf2fcbf2fcbf2fcbf, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x100200400800, 0x3fffffffffc00, 0x1e0781e07800, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x284002840000000000a1, 0x284002841e0781e078a1, 0x8010000040000000000000000, 0xfffff003ff000000000000000, 0xd034000340000000000000000, 0xd0340287402841e0781e078a1, 0x4020000000000000000000000, 0xfffff00000000000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step15 : round 10 2 29701506797642 rules s14 = s15 := by
  decide +kernel

private def s16 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x781e0781e0781e0781e0781e, 0x284a1284a1284a1284a1284a1, 0xd0340d0340d0340d0340d0340, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x2fcbf2fcbf2fcbf2fcbf2fcbf, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x100200400800, 0x3fffffffffc00, 0x381205e170000, 0xf87e1f87e1f87e1f87e1f87e1, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xf73dcf73dcf73dcf73dcf73dc, 0x8010020040000100200400000, 0xffffffffff003fffffff00000, 0x200c0380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x87a1e87a1e87a1e87a1e87a1e, 0x80200802008020080200802, 0x180601806018060180601806, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x97800c1000000000001c, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0x0, 0x8010000040000000000000000, 0xfffff003ff000000000000000, 0x6c23600086000000000000000, 0xedbb6edbb6edbb6edbb6edbb6, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8c2308c2308c2308c2308c23, 0x100401004010040100401004, 0x100401004010040100401004, 0x9c2709c2709c2709c2709c27, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step16 : round 10 2 29701506797642 rules s15 = s16 := by
  decide +kernel

private def s17 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x9c2709c2709c2709c2709c27, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf63d8f63d8f63d8f63d8f63d8, 0x8010020040000100200000000, 0xffffffffff003ffffc0000000, 0x200c0380003e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x200000000, 0xffc0000000, 0x2040000000, 0x2048120481204812048120481, 0xdfb7edfb7edfb7edfb7edfb7e, 0x882208822088220882208822, 0xa82a0a82a0a82a0a82a0a82a, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x9c2709c2709c2709c2709c27, 0x0, 0x0, 0x0, 0x0, 0xa82a0a82a0a82a0a82a0a82a, 0xa82a0a82a0a82a0a82a0a82a, 0xa82a0a82a0a82a0a82a0a82a, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xa82a0a82a0a82a0a82a0a82a, 0xa82a0a82a0a82a0a82a0a82a, 0xf57d5f57d5f57d5f57d5f57d5, 0xfffffffffffffffffffffffff, 0x0, 0x80000200000800, 0xffc00ffc00ffc00, 0xa8000a8000a800, 0x0, 0x0, 0x0, 0xa8000a8000a800, 0x0, 0x0, 0x0, 0xa8000a8000a800, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step17 : round 10 2 29701506797642 rules s16 = s17 := by
  decide +kernel

private def s18 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x9c2709c2709c2709c2709c27, 0xa82a0a82a0a82a0a82a0a82a, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xa82a0a82a0a82a0a82a0a82a, 0xa82a0a82a0a82a0a82a0a82a, 0xf57d5f57d5f57d5f57d5f57d5, 0xfffffffffffffffffffffffff, 0x0, 0x80000200000800, 0xffc00ffc00ffc00, 0xc10002040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfbfeffbfeffbfeffbfeffbfef, 0x401004010040100401004010, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xf63d8f63d8f63d8f63d8f63d8, 0x8010020040000100200000000, 0xffffffffff003ffffc0000000, 0x200c0380003e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x200000000, 0xffc0000000, 0x2040000000, 0x2048120481204812048120481, 0xdfb7edfb7edfb7edfb7edfb7e, 0x882208822088220882208822, 0xa82a0a82a0a82a0a82a0a82a, 0x100000000000, 0x3ff0000000000, 0x3e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040000100000400001, 0xffffffffff003ff003ff003ff, 0x200c0380003e0003f8003fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x9c2709c2709c2709c2709c27, 0x0, 0xfffffffffffffffffffffffff, 0xa82a0a82a0a82a0a82a0a82a, 0x401004010040100401004010, 0x0, 0x401004010040100401004010, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0xe83a0e83a0e83a0e83a0e83a, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x0, 0x0, 0x0, 0xe83a0e8000e800, 0x0, 0x0, 0x0, 0xe83a0e8000e800, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step18 : round 10 2 29701506797642 rules s17 = s18 := by
  decide +kernel

private def s19 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x9c2709c2709c2709c2709c27, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0xe83a0e83a0e83a0e83a0e83a, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf63d8f63d8f63d8f63d8f63d8, 0x8010020040000100200000000, 0xffffffffff003ffffc0000000, 0x200c0380003e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x200000000, 0xffc0000000, 0x2040000000, 0x2048120481204812048120481, 0xdfb7edfb7edfb7edfb7edfb7e, 0x882208822088220882208822, 0xa82a0a82a0a82a0a82a0a82a, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040000000000400001, 0xffffffffff00000003ff003ff, 0x200c038000000003f8003fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x9c2709c2709c2709c2709c27, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xf13c4f13c4f13c4f13c4f13c4, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x1, 0x3ff, 0x1, 0xe83a0e8000e801, 0x0, 0x0, 0x0, 0xe83a0e8000e801, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step19 : round 10 2 29701506797642 rules s18 = s19 := by
  decide +kernel

private def s20 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x9c2709c2709c2709c2709c27, 0xe83a0e83a0e83a0e83a0e83a, 0x40100401004010040100401, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xf13c4f13c4f13c4f13c4f13c4, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf63d8f63d8f63d8f63d8f63d8, 0x8010020040000100200000000, 0xffffffffff003ffffc0000000, 0x200c0380003e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x200000000, 0xffc0000000, 0x2040000000, 0x2048120481204812048120481, 0xdfb7edfb7edfb7edfb7edfb7e, 0x882208822088220882208822, 0xa82a0a82a0a82a0a82a0a82a, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0x100401004010040100401004, 0x0, 0x0, 0x0, 0x0, 0x0, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0x0, 0x8010020040000000000400000, 0xffffffffff00000003ff00000, 0x200c038000000003f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x9c2709c2709c2709c2709c27, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0x40100401004010040100401, 0x0, 0x40100401004010040100401, 0x0, 0x100401004010040100401004, 0x100401004010040100401004, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xf03c0f03c0f03c0f03c0f03c0, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x1, 0x3ff, 0x1, 0xe83a0e8000e801, 0x400000, 0x3ff00000, 0x400000, 0xe83a0e8040e801, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step20 : round 10 2 29701506797642 rules s19 = s20 := by
  decide +kernel

private def s21 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x9c2709c2709c2709c2709c27, 0xe83a0e83a0e83a0e83a0e83a, 0x40100401004010040100401, 0x100401004010040100401004, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xf03c0f03c0f03c0f03c0f03c0, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf63d8f63d8f63d8f63d8f63d8, 0x8010020040000100200000000, 0xffffffffff003ffffc0000000, 0x200c0380003e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x200000000, 0xffc0000000, 0x2040000000, 0x2048120481204812048120481, 0xdfb7edfb7edfb7edfb7edfb7e, 0x882208822088220882208822, 0xa82a0a82a0a82a0a82a0a82a, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x701c0701c0701c0701c0701c0, 0x701c0701c0701c0701c0701c0, 0xfffffffffffffffffffffffff, 0x0, 0x8010020040000000000000000, 0xffffffffff000000000000000, 0x200c0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0x0, 0x701c0701c0701c0701c0701c0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x9c2709c2709c2709c2709c27, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0x40100401004010040100401, 0x701c0701c0701c0701c0701c0, 0x705c1705c1705c1705c1705c1, 0x100401004010040100401004, 0x0, 0x100401004010040100401004, 0x7edfb7edfb7edfb7edfb7edfb, 0x7fdff7fdff7fdff7fdff7fdff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x10020040000000000000001, 0x3fffffff0000000000003ff, 0x1c1705c10000000000001c1, 0x1c1705c10e83a0e8000e9c1, 0x400000, 0x3ff00000, 0x400000, 0x1c1705c10e83a0e8040e9c1, 0x10080000000000000000, 0xfffff000000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step21 : round 10 2 29701506797642 rules s20 = s21 := by
  decide +kernel

private def s22 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x9c2709c2709c2709c2709c27, 0xe83a0e83a0e83a0e83a0e83a, 0x705c1705c1705c1705c1705c1, 0x100401004010040100401004, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x7edfb7edfb7edfb7edfb7edfb, 0x7fdff7fdff7fdff7fdff7fdff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf63d8f63d8f63d8f63d8f63d8, 0x8010020040000100200000000, 0xffffffffff003ffffc0000000, 0x200c0380003e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x200000000, 0xffc0000000, 0x2040000000, 0x2048120481204812048120481, 0xdfb7edfb7edfb7edfb7edfb7e, 0x882208822088220882208822, 0xa82a0a82a0a82a0a82a0a82a, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x10020040000000000000001, 0x3fffffff0000000000003ff, 0x2369788600000000000001c, 0xbfafebfafebfafebfafebfafe, 0x8020080200802008020080200, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x0, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x9c2709c2709c2709c2709c27, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0x705c1705c1705c1705c1705c1, 0x0, 0x705c1705c1705c1705c1705c1, 0x100401004010040100401004, 0x8020080200802008020080200, 0x8120481204812048120481204, 0x7edfb7edfb7edfb7edfb7edfb, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x10020040000000000000001, 0x3fffffff0000000000003ff, 0x1c1705c10000000000001c1, 0x1c1705c10e83a0e8000e9c1, 0x8000000000000000000400000, 0xffc000000000000003ff00000, 0x8100000000000000020400000, 0x811c1705c10e83a0ea040e9c1, 0x10080000000000000000, 0xfffff000000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step22 : round 10 2 29701506797642 rules s21 = s22 := by
  decide +kernel

private def s23 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x9c2709c2709c2709c2709c27, 0xe83a0e83a0e83a0e83a0e83a, 0x705c1705c1705c1705c1705c1, 0x8120481204812048120481204, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x7edfb7edfb7edfb7edfb7edfb, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xf63d8f63d8f63d8f63d8f63d8, 0x8010020040000100200000000, 0xffffffffff003ffffc0000000, 0x200c0380003e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x200000000, 0xffc0000000, 0x2040000000, 0x2048120481204812048120481, 0xdfb7edfb7edfb7edfb7edfb7e, 0x882208822088220882208822, 0xa82a0a82a0a82a0a82a0a82a, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x10020040000000000000001, 0x3fffffff0000000000003ff, 0x2369788600000000000001c, 0xbfafebfafebfafebfafebfafe, 0x0, 0x8000000000000000000400000, 0xffc000000000000003ff00000, 0x6c0000000000000001e100000, 0x7c5f17c5f17c5f17c5f17c5f1, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8c2308c2308c2308c2308c23, 0x200802008020080200802008, 0x200802008020080200802008, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step23 : round 10 2 29701506797642 rules s22 = s23 := by
  decide +kernel

private def s24 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf43d0f43d0f43d0f43d0f43d0, 0x8010020040000100000000000, 0xffffffffff003ff0000000000, 0x200c0380003e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x100000000000, 0x3ff0000000000, 0x3810000000000, 0xe0781e0781e0781e0781e0781, 0x1f87e1f87e1f87e1f87e1f87e, 0x882208822088220882208822, 0xc8320c8320c8320c8320c832, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0x0, 0x0, 0x0, 0x0, 0xc8320c8320c8320c8320c832, 0xc8320c8320c8320c8320c832, 0xc8320c8320c8320c8320c832, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc8320c8320c8320c8320c832, 0xc8320c8320c8320c8320c832, 0xf37cdf37cdf37cdf37cdf37cd, 0xfffffffffffffffffffffffff, 0x0, 0x80100000000800, 0xfffff00000ffc00, 0xc832000000c800, 0x0, 0x0, 0x0, 0xc832000000c800, 0x0, 0x0, 0x0, 0xc832000000c800, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step24 : round 10 2 29701506797642 rules s23 = s24 := by
  decide +kernel

private def s25 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xc8320c8320c8320c8320c832, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xc8320c8320c8320c8320c832, 0xc8320c8320c8320c8320c832, 0xf37cdf37cdf37cdf37cdf37cd, 0xfffffffffffffffffffffffff, 0x0, 0x80100000000800, 0xfffff00000ffc00, 0xc13810000070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfdff7fdff7fdff7fdff7fdff7, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xf43d0f43d0f43d0f43d0f43d0, 0x8010020040000100000000000, 0xffffffffff003ff0000000000, 0x200c0380003e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x100000000000, 0x3ff0000000000, 0x3810000000000, 0xe0781e0781e0781e0781e0781, 0x1f87e1f87e1f87e1f87e1f87e, 0x882208822088220882208822, 0xc8320c8320c8320c8320c832, 0x200000000, 0xffc0000000, 0xfc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040000000200400001, 0xffffffffff00000fffff003ff, 0x200c038000000fc3f8003fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0x0, 0xfffffffffffffffffffffffff, 0xc8320c8320c8320c8320c832, 0x200802008020080200802008, 0x0, 0x200802008020080200802008, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0xe83a0e83a0e83a0e83a0e83a, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x0, 0x0, 0x0, 0xe83a0e8000e800, 0x0, 0x0, 0x0, 0xe83a0e8000e800, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step25 : round 10 2 29701506797642 rules s24 = s25 := by
  decide +kernel

private def s26 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0xe83a0e83a0e83a0e83a0e83a, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf43d0f43d0f43d0f43d0f43d0, 0x8010020040000100000000000, 0xffffffffff003ff0000000000, 0x200c0380003e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x100000000000, 0x3ff0000000000, 0x3810000000000, 0xe0781e0781e0781e0781e0781, 0x1f87e1f87e1f87e1f87e1f87e, 0x882208822088220882208822, 0xc8320c8320c8320c8320c832, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040000000000400001, 0xffffffffff00000003ff003ff, 0x200c038000000003f8003fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xf13c4f13c4f13c4f13c4f13c4, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x1, 0x3ff, 0x1, 0xe83a0e8000e801, 0x0, 0x0, 0x0, 0xe83a0e8000e801, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step26 : round 10 2 29701506797642 rules s25 = s26 := by
  decide +kernel

private def s27 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xe83a0e83a0e83a0e83a0e83a, 0x40100401004010040100401, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xf13c4f13c4f13c4f13c4f13c4, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf43d0f43d0f43d0f43d0f43d0, 0x8010020040000100000000000, 0xffffffffff003ff0000000000, 0x200c0380003e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x100000000000, 0x3ff0000000000, 0x3810000000000, 0xe0781e0781e0781e0781e0781, 0x1f87e1f87e1f87e1f87e1f87e, 0x882208822088220882208822, 0xc8320c8320c8320c8320c832, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0x100401004010040100401004, 0x0, 0x0, 0x0, 0x0, 0x0, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0x0, 0x8010020040000000000400000, 0xffffffffff00000003ff00000, 0x200c038000000003f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0x40100401004010040100401, 0x0, 0x40100401004010040100401, 0x0, 0x100401004010040100401004, 0x100401004010040100401004, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xf03c0f03c0f03c0f03c0f03c0, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x1, 0x3ff, 0x1, 0xe83a0e8000e801, 0x400000, 0x3ff00000, 0x400000, 0xe83a0e8040e801, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step27 : round 10 2 29701506797642 rules s26 = s27 := by
  decide +kernel

private def s28 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xe83a0e83a0e83a0e83a0e83a, 0x40100401004010040100401, 0x100401004010040100401004, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xec3b0ec3b0ec3b0ec3b0ec3b, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xf03c0f03c0f03c0f03c0f03c0, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf43d0f43d0f43d0f43d0f43d0, 0x8010020040000100000000000, 0xffffffffff003ff0000000000, 0x200c0380003e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x100000000000, 0x3ff0000000000, 0x3810000000000, 0xe0781e0781e0781e0781e0781, 0x1f87e1f87e1f87e1f87e1f87e, 0x882208822088220882208822, 0xc8320c8320c8320c8320c832, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x1, 0x3ff, 0x1c, 0x701c0701c0701c0701c0701c, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x701c0701c0701c0701c0701c0, 0x701c0701c0701c0701c0701c0, 0xfffffffffffffffffffffffff, 0x0, 0x8010020040000000000000000, 0xffffffffff000000000000000, 0x200c0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0x0, 0x701c0701c0701c0701c0701c0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0x40100401004010040100401, 0x701c0701c0701c0701c0701c0, 0x705c1705c1705c1705c1705c1, 0x100401004010040100401004, 0x0, 0x100401004010040100401004, 0x7edfb7edfb7edfb7edfb7edfb, 0x7fdff7fdff7fdff7fdff7fdff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x10020040000000000000001, 0x3fffffff0000000000003ff, 0x1c1705c10000000000001c1, 0x1c1705c10e83a0e8000e9c1, 0x400000, 0x3ff00000, 0x400000, 0x1c1705c10e83a0e8040e9c1, 0x10080000000000000000, 0xfffff000000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step28 : round 10 2 29701506797642 rules s27 = s28 := by
  decide +kernel

private def s29 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xe83a0e83a0e83a0e83a0e83a, 0x705c1705c1705c1705c1705c1, 0x100401004010040100401004, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x7edfb7edfb7edfb7edfb7edfb, 0x7fdff7fdff7fdff7fdff7fdff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0x0, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf43d0f43d0f43d0f43d0f43d0, 0x8010020040000100000000000, 0xffffffffff003ff0000000000, 0x200c0380003e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x100000000000, 0x3ff0000000000, 0x3810000000000, 0xe0781e0781e0781e0781e0781, 0x1f87e1f87e1f87e1f87e1f87e, 0x882208822088220882208822, 0xc8320c8320c8320c8320c832, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x10020040000000000000001, 0x3fffffff0000000000003ff, 0x2369788600000000000001c, 0xbfafebfafebfafebfafebfafe, 0x8020080200802008020080200, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x0, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe83a0e83a0e83a0e83a0e83a, 0x0, 0x0, 0x0, 0xe83a0e83a0e83a0e83a0e83a, 0x705c1705c1705c1705c1705c1, 0x0, 0x705c1705c1705c1705c1705c1, 0x100401004010040100401004, 0x8020080200802008020080200, 0x8120481204812048120481204, 0x7edfb7edfb7edfb7edfb7edfb, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x80100200000800, 0xfffffffc00ffc00, 0xe83a0e8000e800, 0x10020040000000000000001, 0x3fffffff0000000000003ff, 0x1c1705c10000000000001c1, 0x1c1705c10e83a0e8000e9c1, 0x8000000000000000000400000, 0xffc000000000000003ff00000, 0x8100000000000000020400000, 0x811c1705c10e83a0ea040e9c1, 0x10080000000000000000, 0xfffff000000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step29 : round 10 2 29701506797642 rules s28 = s29 := by
  decide +kernel

private def s30 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xbc2f0bc2f0bc2f0bc2f0bc2f, 0xe83a0e83a0e83a0e83a0e83a, 0x705c1705c1705c1705c1705c1, 0x8120481204812048120481204, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x7edfb7edfb7edfb7edfb7edfb, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x80100200000800, 0xfffffffc00ffc00, 0xc13812040070000, 0xf17c5f17c5f17c5f17c5f17c5, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xf43d0f43d0f43d0f43d0f43d0, 0x8010020040000100000000000, 0xffffffffff003ff0000000000, 0x200c0380003e00000000000, 0xf83e0f83e0f83e0f83e0f83e0, 0x7c1f07c1f07c1f07c1f07c1f, 0x401004010040100401004010, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x100000000000, 0x3ff0000000000, 0x3810000000000, 0xe0781e0781e0781e0781e0781, 0x1f87e1f87e1f87e1f87e1f87e, 0x882208822088220882208822, 0xc8320c8320c8320c8320c832, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x10020040000000000000001, 0x3fffffff0000000000003ff, 0x2369788600000000000001c, 0xbfafebfafebfafebfafebfafe, 0x0, 0x8000000000000000000400000, 0xffc000000000000003ff00000, 0x6c0000000000000001e100000, 0x7c5f17c5f17c5f17c5f17c5f1, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8c2308c2308c2308c2308c23, 0x401004010040100401004010, 0x401004010040100401004010, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step30 : round 10 2 29701506797642 rules s29 = s30 := by
  decide +kernel

private def s31 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf03c0f03c0f03c0f03c0f03c0, 0x8010020040000000000000000, 0xffffffffff000000000000000, 0x200c0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x40000000000000000, 0x3ff000000000000000, 0x86000000000000000, 0x2188621886218862188621886, 0xde779de779de779de779de779, 0x842108421084210842108421, 0x1846118461184611846118461, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x0, 0x0, 0x0, 0x0, 0x1846118461184611846118461, 0x1846118461184611846118461, 0x1846118461184611846118461, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1846118461184611846118461, 0x1846118461184611846118461, 0xe7b9ee7b9ee7b9ee7b9ee7b9e, 0xfffffffffffffffffffffffff, 0x0, 0x40080000000000001, 0x3ffffc0000000003ff, 0x61184000000000061, 0x0, 0x0, 0x0, 0x61184000000000061, 0x0, 0x0, 0x0, 0x61184000000000061, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step31 : round 10 2 29701506797642 rules s30 = s31 := by
  decide +kernel

private def s32 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x1846118461184611846118461, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x1846118461184611846118461, 0x1846118461184611846118461, 0xe7b9ee7b9ee7b9ee7b9ee7b9e, 0xfffffffffffffffffffffffff, 0x0, 0x40080000000000001, 0x3ffffc0000000003ff, 0x86c1000000000001c, 0xe7b9ee7b9ee7b9ee7b9ee7b9e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf03c0f03c0f03c0f03c0f03c0, 0x8010020040000000000000000, 0xffffffffff000000000000000, 0x200c0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x40000000000000000, 0x3ff000000000000000, 0x86000000000000000, 0x2188621886218862188621886, 0xde779de779de779de779de779, 0x842108421084210842108421, 0x1846118461184611846118461, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020000000100200400800, 0xfffffffc00003fffffffffc00, 0x200c0000003e0fc3f8ff000, 0xff3fcff3fcff3fcff3fcff3fc, 0xc0300c0300c0300c0300c03, 0x80200802008020080200802, 0x80200802008020080200802, 0x80200802008020080200802, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x1846118461184611846118461, 0x0, 0x0, 0x0, 0x1846118461184611846118461, 0x0, 0x80200802008020080200802, 0x80200802008020080200802, 0x0, 0x0, 0x0, 0x18c6318c6318c6318c6318c63, 0x18c6318c6318c6318c6318c63, 0xe739ce739ce739ce739ce739c, 0xfffffffffffffffffffffffff, 0x0, 0x40080000000000001, 0x3ffffc0000000003ff, 0x61184000000000061, 0x800, 0xffc00, 0x800, 0x61184000000000861, 0x0, 0x0, 0x0, 0x61184000000000861, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step32 : round 10 2 29701506797642 rules s31 = s32 := by
  decide +kernel

private def s33 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x1846118461184611846118461, 0x80200802008020080200802, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x18c6318c6318c6318c6318c63, 0x18c6318c6318c6318c6318c63, 0xe739ce739ce739ce739ce739c, 0xfffffffffffffffffffffffff, 0x0, 0x40080000000000001, 0x3ffffc0000000003ff, 0x86c1000000000001c, 0xe7b9ee7b9ee7b9ee7b9ee7b9e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf03c0f03c0f03c0f03c0f03c0, 0x8010020040000000000000000, 0xffffffffff000000000000000, 0x200c0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x40000000000000000, 0x3ff000000000000000, 0x86000000000000000, 0x2188621886218862188621886, 0xde779de779de779de779de779, 0x842108421084210842108421, 0x1846118461184611846118461, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x800, 0xffc00, 0x70000, 0x701c0701c0701c0701c0701c0, 0x6018060180601806018060180, 0x0, 0x0, 0x0, 0x0, 0x0, 0x6018060180601806018060180, 0xfffffffffffffffffffffffff, 0x0, 0x8010020000000100200400000, 0xfffffffc00003fffffff00000, 0x200c0000003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x1846118461184611846118461, 0x0, 0x0, 0x0, 0x1846118461184611846118461, 0x80200802008020080200802, 0x0, 0x80200802008020080200802, 0x0, 0x6018060180601806018060180, 0x6018060180601806018060180, 0x18c6318c6318c6318c6318c63, 0x78de378de378de378de378de3, 0x8721c8721c8721c8721c8721c, 0xfffffffffffffffffffffffff, 0x0, 0x40080000000000001, 0x3ffffc0000000003ff, 0x61184000000000061, 0x800, 0xffc00, 0x800, 0x61184000000000861, 0x10020000000000000000000, 0x3ffffc00000000000000000, 0x18060000000000000000000, 0x18060061184000000000861, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step33 : round 10 2 29701506797642 rules s32 = s33 := by
  decide +kernel

private def s34 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x1846118461184611846118461, 0x80200802008020080200802, 0x6018060180601806018060180, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x18c6318c6318c6318c6318c63, 0x78de378de378de378de378de3, 0x8721c8721c8721c8721c8721c, 0xfffffffffffffffffffffffff, 0x0, 0x40080000000000001, 0x3ffffc0000000003ff, 0x86c1000000000001c, 0xe7b9ee7b9ee7b9ee7b9ee7b9e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xf03c0f03c0f03c0f03c0f03c0, 0x8010020040000000000000000, 0xffffffffff000000000000000, 0x200c0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x40000000000000000, 0x3ff000000000000000, 0x86000000000000000, 0x2188621886218862188621886, 0xde779de779de779de779de779, 0x842108421084210842108421, 0x1846118461184611846118461, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x800, 0xffc00, 0x70000, 0x701c0701c0701c0701c0701c0, 0x0, 0x10020000000000000000000, 0x3ffffc00000000000000000, 0x23697800000000000000000, 0x9fa7e9fa7e9fa7e9fa7e9fa7e, 0x8721c8721c8721c8721c8721c, 0x8721c8721c8721c8721c8721c, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100200400000, 0xffc0000000003fffffff00000, 0x3e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x0, 0x8721c8721c8721c8721c8721c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x1846118461184611846118461, 0x0, 0x0, 0x0, 0x1846118461184611846118461, 0x80200802008020080200802, 0x8721c8721c8721c8721c8721c, 0x87a1e87a1e87a1e87a1e87a1e, 0x6018060180601806018060180, 0x0, 0x6018060180601806018060180, 0x9fe7f9fe7f9fe7f9fe7f9fe7f, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x40080000000000001, 0x3ffffc0000000003ff, 0x61184000000000061, 0x8000000000000100200400800, 0xffc0000000003fffffffffc00, 0x87800000000021e87a1e87800, 0x87800000611861e87a1e87861, 0x10020000000000000000000, 0x3ffffc00000000000000000, 0x18060000000000000000000, 0x87980600611861e87a1e87861, 0x400000000002000000000000, 0xffc0000000003ff0000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step34 : round 10 2 29701506797642 rules s33 = s34 := by
  decide +kernel

private def s35 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x1846118461184611846118461, 0x87a1e87a1e87a1e87a1e87a1e, 0x6018060180601806018060180, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x9fe7f9fe7f9fe7f9fe7f9fe7f, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x40080000000000001, 0x3ffffc0000000003ff, 0x86c1000000000001c, 0xe7b9ee7b9ee7b9ee7b9ee7b9e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xf03c0f03c0f03c0f03c0f03c0, 0x8010020040000000000000000, 0xffffffffff000000000000000, 0x200c0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x40000000000000000, 0x3ff000000000000000, 0x86000000000000000, 0x2188621886218862188621886, 0xde779de779de779de779de779, 0x842108421084210842108421, 0x1846118461184611846118461, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100200400800, 0xffc0000000003fffffffffc00, 0x6c0000000000381205e170000, 0xfc7f1fc7f1fc7f1fc7f1fc7f1, 0x0, 0x10020000000000000000000, 0x3ffffc00000000000000000, 0x23697800000000000000000, 0x9fa7e9fa7e9fa7e9fa7e9fa7e, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8c2308c2308c2308c2308c23, 0x1004010040100401004010040, 0x1004010040100401004010040, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step35 : round 10 2 29701506797642 rules s34 = s35 := by
  decide +kernel

private def s36 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xe0380e0380e0380e0380e0380, 0x8010020000000000000000000, 0xfffffffc00000000000000000, 0x200c0000000000000000000, 0xc0300c0300c0300c0300c0300, 0x3fcff3fcff3fcff3fcff3fcff, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x20000000000000000000, 0xffc00000000000000000, 0x97800000000000000000, 0x97a5e97a5e97a5e97a5e97a5e, 0x685a1685a1685a1685a1685a1, 0x842108421084210842108421, 0x284a1284a1284a1284a1284a1, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x0, 0x0, 0x0, 0x0, 0x284a1284a1284a1284a1284a1, 0x284a1284a1284a1284a1284a1, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x284a1284a1284a1284a1284a1, 0x284a1284a1284a1284a1284a1, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x284002840000000000a1, 0x0, 0x0, 0x0, 0x284002840000000000a1, 0x0, 0x0, 0x0, 0x284002840000000000a1, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step36 : round 10 2 29701506797642 rules s35 = s36 := by
  decide +kernel

private def s37 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x284a1284a1284a1284a1284a1, 0x284a1284a1284a1284a1284a1, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x97800c1000000000001c, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe0380e0380e0380e0380e0380, 0x8010020000000000000000000, 0xfffffffc00000000000000000, 0x200c0000000000000000000, 0xc0300c0300c0300c0300c0300, 0x3fcff3fcff3fcff3fcff3fcff, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x20000000000000000000, 0xffc00000000000000000, 0x97800000000000000000, 0x97a5e97a5e97a5e97a5e97a5e, 0x685a1685a1685a1685a1685a1, 0x842108421084210842108421, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010000040000100200400800, 0xfffff003ff003fffffffffc00, 0x20000380003e0fc3f8ff000, 0xff3fcff3fcff3fcff3fcff3fc, 0xc0300c0300c0300c0300c03, 0x80200802008020080200802, 0x80200802008020080200802, 0x80200802008020080200802, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x284a1284a1284a1284a1284a1, 0x0, 0x80200802008020080200802, 0x80200802008020080200802, 0x0, 0x0, 0x0, 0x28ca328ca328ca328ca328ca3, 0x28ca328ca328ca328ca328ca3, 0xd735cd735cd735cd735cd735c, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x284002840000000000a1, 0x800, 0xffc00, 0x800, 0x284002840000000008a1, 0x0, 0x0, 0x0, 0x284002840000000008a1, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step37 : round 10 2 29701506797642 rules s36 = s37 := by
  decide +kernel

private def s38 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x284a1284a1284a1284a1284a1, 0x80200802008020080200802, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x28ca328ca328ca328ca328ca3, 0x28ca328ca328ca328ca328ca3, 0xd735cd735cd735cd735cd735c, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x97800c1000000000001c, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe0380e0380e0380e0380e0380, 0x8010020000000000000000000, 0xfffffffc00000000000000000, 0x200c0000000000000000000, 0xc0300c0300c0300c0300c0300, 0x3fcff3fcff3fcff3fcff3fcff, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x20000000000000000000, 0xffc00000000000000000, 0x97800000000000000000, 0x97a5e97a5e97a5e97a5e97a5e, 0x685a1685a1685a1685a1685a1, 0x842108421084210842108421, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x800, 0xffc00, 0x70000, 0x701c0701c0701c0701c0701c0, 0x5014050140501405014050140, 0x0, 0x0, 0x0, 0x0, 0x0, 0x5014050140501405014050140, 0xfffffffffffffffffffffffff, 0x0, 0x8010000040000100200400000, 0xfffff003ff003fffffff00000, 0x20000380003e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x284a1284a1284a1284a1284a1, 0x80200802008020080200802, 0x0, 0x80200802008020080200802, 0x0, 0x5014050140501405014050140, 0x5014050140501405014050140, 0x28ca328ca328ca328ca328ca3, 0x78de378de378de378de378de3, 0x8721c8721c8721c8721c8721c, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x284002840000000000a1, 0x800, 0xffc00, 0x800, 0x284002840000000008a1, 0x10000040000000000000000, 0x3ff003ff000000000000000, 0x14000140000000000000000, 0x140285402840000000008a1, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step38 : round 10 2 29701506797642 rules s37 = s38 := by
  decide +kernel

private def s39 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x284a1284a1284a1284a1284a1, 0x80200802008020080200802, 0x5014050140501405014050140, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x28ca328ca328ca328ca328ca3, 0x78de378de378de378de378de3, 0x8721c8721c8721c8721c8721c, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x97800c1000000000001c, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe0380e0380e0380e0380e0380, 0x8010020000000000000000000, 0xfffffffc00000000000000000, 0x200c0000000000000000000, 0xc0300c0300c0300c0300c0300, 0x3fcff3fcff3fcff3fcff3fcff, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x20000000000000000000, 0xffc00000000000000000, 0x97800000000000000000, 0x97a5e97a5e97a5e97a5e97a5e, 0x685a1685a1685a1685a1685a1, 0x842108421084210842108421, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x800, 0xffc00, 0x70000, 0x701c0701c0701c0701c0701c0, 0x0, 0x10000040000000000000000, 0x3ff003ff000000000000000, 0x23600086000000000000000, 0xadab6adab6adab6adab6adab6, 0x8521485214852148521485214, 0x8521485214852148521485214, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100200400000, 0xffc0000000003fffffff00000, 0x3e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x0, 0x8521485214852148521485214, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x284a1284a1284a1284a1284a1, 0x80200802008020080200802, 0x8521485214852148521485214, 0x85a1685a1685a1685a1685a16, 0x5014050140501405014050140, 0x0, 0x5014050140501405014050140, 0xadeb7adeb7adeb7adeb7adeb7, 0xfdff7fdff7fdff7fdff7fdff7, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x284002840000000000a1, 0x8000000000000100000400800, 0xffc0000000003ff003ffffc00, 0x8580000000002160021685800, 0x85800284002861600216858a1, 0x10000040000000000000000, 0x3ff003ff000000000000000, 0x14000140000000000000000, 0x85940285402861600216858a1, 0x400000000002000000000000, 0xffc0000000003ff0000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step39 : round 10 2 29701506797642 rules s38 = s39 := by
  decide +kernel

private def s40 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x284a1284a1284a1284a1284a1, 0x85a1685a1685a1685a1685a16, 0x5014050140501405014050140, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xadeb7adeb7adeb7adeb7adeb7, 0xfdff7fdff7fdff7fdff7fdff7, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0x0, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x97800c1000000000001c, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xe0380e0380e0380e0380e0380, 0x8010020000000000000000000, 0xfffffffc00000000000000000, 0x200c0000000000000000000, 0xc0300c0300c0300c0300c0300, 0x3fcff3fcff3fcff3fcff3fcff, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x20000000000000000000, 0xffc00000000000000000, 0x97800000000000000000, 0x97a5e97a5e97a5e97a5e97a5e, 0x685a1685a1685a1685a1685a1, 0x842108421084210842108421, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100000400800, 0xffc0000000003ff003ffffc00, 0x6c0000000000381001e170000, 0xfc7f1fc7f1fc7f1fc7f1fc7f1, 0x0, 0x10000040000000000000000, 0x3ff003ff000000000000000, 0x23600086000000000000000, 0xadab6adab6adab6adab6adab6, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x200000000, 0xffc0000000, 0xfc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0x200802008020080200802008, 0x200802008020080200802008, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x284a1284a1284a1284a1284a1, 0x85a1685a1685a1685a1685a16, 0x200802008020080200802008, 0x87a1e87a1e87a1e87a1e87a1e, 0x5014050140501405014050140, 0x0, 0x5014050140501405014050140, 0xafebfafebfafebfafebfafebf, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x284002840000000000a1, 0x8000000000000100200400800, 0xffc0000000003fffffffffc00, 0x87800000000021e87a1e87800, 0x87800284002861e87a1e878a1, 0x10000040000000000000000, 0x3ff003ff000000000000000, 0x14000140000000000000000, 0x87940285402861e87a1e878a1, 0x400000000002000000000000, 0xffc0000000003ff0000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step40 : round 10 2 29701506797642 rules s39 = s40 := by
  decide +kernel

private def s41 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x284a1284a1284a1284a1284a1, 0x87a1e87a1e87a1e87a1e87a1e, 0x5014050140501405014050140, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xafebfafebfafebfafebfafebf, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x20000080000000000001, 0xffc00ffc0000000003ff, 0x97800c1000000000001c, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xe0380e0380e0380e0380e0380, 0x8010020000000000000000000, 0xfffffffc00000000000000000, 0x200c0000000000000000000, 0xc0300c0300c0300c0300c0300, 0x3fcff3fcff3fcff3fcff3fcff, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x20000000000000000000, 0xffc00000000000000000, 0x97800000000000000000, 0x97a5e97a5e97a5e97a5e97a5e, 0x685a1685a1685a1685a1685a1, 0x842108421084210842108421, 0x284a1284a1284a1284a1284a1, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100200400800, 0xffc0000000003fffffffffc00, 0x6c0000000000381205e170000, 0xfc7f1fc7f1fc7f1fc7f1fc7f1, 0x0, 0x10000040000000000000000, 0x3ff003ff000000000000000, 0x23600086000000000000000, 0xadab6adab6adab6adab6adab6, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8c2308c2308c2308c2308c23, 0x2008020080200802008020080, 0x2008020080200802008020080, 0x3fcff3fcff3fcff3fcff3fcff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step41 : round 10 2 29701506797642 rules s40 = s41 := by
  decide +kernel

private def s42 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x3fcff3fcff3fcff3fcff3fcff, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc0300c0300c0300c0300c0300, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x20000000000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff7fdff7fdff7fdff, 0x4010040100401004010040100, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x10000000000000000000000, 0x3ff00000000000000000000, 0x23600000000000000000000, 0x8da368da368da368da368da36, 0x725c9725c9725c9725c9725c9, 0x40100401004010040100401, 0x4050140501405014050140501, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x3fcff3fcff3fcff3fcff3fcff, 0x0, 0x0, 0x0, 0x0, 0x4050140501405014050140501, 0x4050140501405014050140501, 0x4050140501405014050140501, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x4050140501405014050140501, 0x4050140501405014050140501, 0xbfafebfafebfafebfafebfafe, 0xfffffffffffffffffffffffff, 0x0, 0x10000000000000000000001, 0x3ff000000000000000003ff, 0x10100000000000000000101, 0x0, 0x0, 0x0, 0x10100000000000000000101, 0x0, 0x0, 0x0, 0x10100000000000000000101, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step42 : round 10 2 29701506797642 rules s41 = s42 := by
  decide +kernel

private def s43 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x3fcff3fcff3fcff3fcff3fcff, 0x4050140501405014050140501, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x4050140501405014050140501, 0x4050140501405014050140501, 0xbfafebfafebfafebfafebfafe, 0xfffffffffffffffffffffffff, 0x0, 0x10000000000000000000001, 0x3ff000000000000000003ff, 0x2360000000000000000001c, 0x8fa3e8fa3e8fa3e8fa3e8fa3e, 0xcff3fcff3fcff3fcff3fcff3f, 0x300c0300c0300c0300c0300c0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xc0300c0300c0300c0300c0300, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x20000000000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff7fdff7fdff7fdff, 0x4010040100401004010040100, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x10000000000000000000000, 0x3ff00000000000000000000, 0x23600000000000000000000, 0x8da368da368da368da368da36, 0x725c9725c9725c9725c9725c9, 0x40100401004010040100401, 0x4050140501405014050140501, 0x20040000000000000000, 0xfffff000000000000000, 0xc0380000000000000000, 0xe0380e0380e0380e0380e0380, 0x1fc7f1fc7f1fc7f1fc7f1fc7f, 0x1004010040100401004010040, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8000020040080100200400800, 0xffc00fffffffffffffffffc00, 0xc0380f03e0fc3f8ff000, 0xff3fcff3fcff3fcff3fcff3fc, 0xc0300c0300c0300c0300c03, 0x80200802008020080200802, 0x80200802008020080200802, 0x80200802008020080200802, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x3fcff3fcff3fcff3fcff3fcff, 0x0, 0xfffffffffffffffffffffffff, 0x4050140501405014050140501, 0x1004010040100401004010040, 0x0, 0x1004010040100401004010040, 0x5054150541505415054150541, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x5054150541505415054150541, 0x5054150541505415054150541, 0xafabeafabeafabeafabeafabe, 0xfffffffffffffffffffffffff, 0x0, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x14100141000000000000141, 0x0, 0x0, 0x0, 0x14100141000000000000141, 0x0, 0x0, 0x0, 0x14100141000000000000141, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step43 : round 10 2 29701506797642 rules s42 = s43 := by
  decide +kernel

private def s44 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x3fcff3fcff3fcff3fcff3fcff, 0x5054150541505415054150541, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x5054150541505415054150541, 0x5054150541505415054150541, 0xafabeafabeafabeafabeafabe, 0xfffffffffffffffffffffffff, 0x0, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x2360008600000000000001c, 0xafabeafabeafabeafabeafabe, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xc0300c0300c0300c0300c0300, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x20000000000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff7fdff7fdff7fdff, 0x4010040100401004010040100, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x10000000000000000000000, 0x3ff00000000000000000000, 0x23600000000000000000000, 0x8da368da368da368da368da36, 0x725c9725c9725c9725c9725c9, 0x40100401004010040100401, 0x4050140501405014050140501, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8000020000080100200400800, 0xffc00ffc00ffffffffffffc00, 0xc0000f03e0fc3f8ff000, 0xff3fcff3fcff3fcff3fcff3fc, 0xc0300c0300c0300c0300c03, 0x80200802008020080200802, 0x80200802008020080200802, 0x80200802008020080200802, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x3fcff3fcff3fcff3fcff3fcff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x5054150541505415054150541, 0x0, 0x0, 0x0, 0x5054150541505415054150541, 0x0, 0x80200802008020080200802, 0x80200802008020080200802, 0x0, 0x0, 0x0, 0x50d4350d4350d4350d4350d43, 0x50d4350d4350d4350d4350d43, 0xaf2bcaf2bcaf2bcaf2bcaf2bc, 0xfffffffffffffffffffffffff, 0x0, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x14100141000000000000141, 0x800, 0xffc00, 0x800, 0x14100141000000000000941, 0x0, 0x0, 0x0, 0x14100141000000000000941, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step44 : round 10 2 29701506797642 rules s43 = s44 := by
  decide +kernel

private def s45 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x3fcff3fcff3fcff3fcff3fcff, 0x5054150541505415054150541, 0x80200802008020080200802, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x50d4350d4350d4350d4350d43, 0x50d4350d4350d4350d4350d43, 0xaf2bcaf2bcaf2bcaf2bcaf2bc, 0xfffffffffffffffffffffffff, 0x0, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x2360008600000000000001c, 0xafabeafabeafabeafabeafabe, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xc0300c0300c0300c0300c0300, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x20000000000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff7fdff7fdff7fdff, 0x4010040100401004010040100, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x10000000000000000000000, 0x3ff00000000000000000000, 0x23600000000000000000000, 0x8da368da368da368da368da36, 0x725c9725c9725c9725c9725c9, 0x40100401004010040100401, 0x4050140501405014050140501, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x800, 0xffc00, 0x70000, 0x701c0701c0701c0701c0701c0, 0x2008020080200802008020080, 0x0, 0x0, 0x0, 0x0, 0x0, 0x2008020080200802008020080, 0xfffffffffffffffffffffffff, 0x0, 0x8000020000080100200400000, 0xffc00ffc00ffffffffff00000, 0xc0000f03e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x3fcff3fcff3fcff3fcff3fcff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x5054150541505415054150541, 0x0, 0x0, 0x0, 0x5054150541505415054150541, 0x80200802008020080200802, 0x0, 0x80200802008020080200802, 0x0, 0x2008020080200802008020080, 0x2008020080200802008020080, 0x50d4350d4350d4350d4350d43, 0x70dc370dc370dc370dc370dc3, 0x8f23c8f23c8f23c8f23c8f23c, 0xfffffffffffffffffffffffff, 0x0, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x14100141000000000000141, 0x800, 0xffc00, 0x800, 0x14100141000000000000941, 0x20000000000000000000, 0xffc00000000000000000, 0x20000000000000000000, 0x14120141000000000000941, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step45 : round 10 2 29701506797642 rules s44 = s45 := by
  decide +kernel

private def s46 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x3fcff3fcff3fcff3fcff3fcff, 0x5054150541505415054150541, 0x80200802008020080200802, 0x2008020080200802008020080, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x50d4350d4350d4350d4350d43, 0x70dc370dc370dc370dc370dc3, 0x8f23c8f23c8f23c8f23c8f23c, 0xfffffffffffffffffffffffff, 0x0, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x2360008600000000000001c, 0xafabeafabeafabeafabeafabe, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xc0300c0300c0300c0300c0300, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x20000000000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff7fdff7fdff7fdff, 0x4010040100401004010040100, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x10000000000000000000000, 0x3ff00000000000000000000, 0x23600000000000000000000, 0x8da368da368da368da368da36, 0x725c9725c9725c9725c9725c9, 0x40100401004010040100401, 0x4050140501405014050140501, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x800, 0xffc00, 0x70000, 0x701c0701c0701c0701c0701c0, 0x0, 0x20000000000000000000, 0xffc00000000000000000, 0x97800000000000000000, 0x97a5e97a5e97a5e97a5e97a5e, 0x8721c8721c8721c8721c8721c, 0x8721c8721c8721c8721c8721c, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000080100200400000, 0xffc0000000ffffffffff00000, 0xf03e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x0, 0x8721c8721c8721c8721c8721c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x3fcff3fcff3fcff3fcff3fcff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x5054150541505415054150541, 0x0, 0x0, 0x0, 0x5054150541505415054150541, 0x80200802008020080200802, 0x8721c8721c8721c8721c8721c, 0x87a1e87a1e87a1e87a1e87a1e, 0x2008020080200802008020080, 0x0, 0x2008020080200802008020080, 0xd7f5fd7f5fd7f5fd7f5fd7f5f, 0xf7fdff7fdff7fdff7fdff7fdf, 0x802008020080200802008020, 0xfffffffffffffffffffffffff, 0x0, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x14100141000000000000141, 0x8000000000000100200400800, 0xffc0000000003fffffffffc00, 0x87800000000021e87a1e87800, 0x87941001410021e87a1e87941, 0x20000000000000000000, 0xffc00000000000000000, 0x20000000000000000000, 0x87941201410021e87a1e87941, 0x400000000002000000000000, 0xffc0000000003ff0000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step46 : round 10 2 29701506797642 rules s45 = s46 := by
  decide +kernel

private def s47 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x3fcff3fcff3fcff3fcff3fcff, 0x5054150541505415054150541, 0x87a1e87a1e87a1e87a1e87a1e, 0x2008020080200802008020080, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xd7f5fd7f5fd7f5fd7f5fd7f5f, 0xf7fdff7fdff7fdff7fdff7fdf, 0x802008020080200802008020, 0xfffffffffffffffffffffffff, 0x0, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x2360008600000000000001c, 0xafabeafabeafabeafabeafabe, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xc0300c0300c0300c0300c0300, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x20000000000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff7fdff7fdff7fdff, 0x4010040100401004010040100, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x10000000000000000000000, 0x3ff00000000000000000000, 0x23600000000000000000000, 0x8da368da368da368da368da36, 0x725c9725c9725c9725c9725c9, 0x40100401004010040100401, 0x4050140501405014050140501, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100200400800, 0xffc0000000003fffffffffc00, 0x6c0000000000381205e170000, 0xfc7f1fc7f1fc7f1fc7f1fc7f1, 0x802008020080200802008020, 0x20000000000000000000, 0xffc00000000000000000, 0x97800000000000000000, 0x97a5e97a5e97a5e97a5e97a5e, 0x0, 0x802008020080200802008020, 0xfffffffffffffffffffffffff, 0x0, 0x80000000000000, 0xffc000000000000, 0xf00000000000000, 0xf03c0f03c0f03c0f03c0f03c0, 0xfc3f0fc3f0fc3f0fc3f0fc3f, 0x802008020080200802008020, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x3fcff3fcff3fcff3fcff3fcff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x5054150541505415054150541, 0x0, 0x0, 0x0, 0x5054150541505415054150541, 0x87a1e87a1e87a1e87a1e87a1e, 0x0, 0x87a1e87a1e87a1e87a1e87a1e, 0x2008020080200802008020080, 0x802008020080200802008020, 0x280a0280a0280a0280a0280a0, 0xd7f5fd7f5fd7f5fd7f5fd7f5f, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x14100141000000000000141, 0x8000000000000100200400800, 0xffc0000000003fffffffffc00, 0x87800000000021e87a1e87800, 0x87941001410021e87a1e87941, 0x20000080000000000000, 0xffc00ffc000000000000, 0x28000280000000000000, 0x87941281412821e87a1e87941, 0x400000000002000000000000, 0xffc0000000003ff0000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step47 : round 10 2 29701506797642 rules s46 = s47 := by
  decide +kernel

private def s48 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x3fcff3fcff3fcff3fcff3fcff, 0x5054150541505415054150541, 0x87a1e87a1e87a1e87a1e87a1e, 0x280a0280a0280a0280a0280a0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xd7f5fd7f5fd7f5fd7f5fd7f5f, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x10000040000000000000001, 0x3ff003ff0000000000003ff, 0x2360008600000000000001c, 0xafabeafabeafabeafabeafabe, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xc0300c0300c0300c0300c0300, 0x8010000000000000000000000, 0xfffff00000000000000000000, 0x20000000000000000000000, 0x8020080200802008020080200, 0x7fdff7fdff7fdff7fdff7fdff, 0x4010040100401004010040100, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x10000000000000000000000, 0x3ff00000000000000000000, 0x23600000000000000000000, 0x8da368da368da368da368da36, 0x725c9725c9725c9725c9725c9, 0x40100401004010040100401, 0x4050140501405014050140501, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000100200400800, 0xffc0000000003fffffffffc00, 0x6c0000000000381205e170000, 0xfc7f1fc7f1fc7f1fc7f1fc7f1, 0x0, 0x20000080000000000000, 0xffc00ffc000000000000, 0x97800c10000000000000, 0xd7b5ed7b5ed7b5ed7b5ed7b5e, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8c2308c2308c2308c2308c23, 0x4010040100401004010040100, 0x4010040100401004010040100, 0x7fdff7fdff7fdff7fdff7fdff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step48 : round 10 2 29701506797642 rules s47 = s48 := by
  decide +kernel

private def s49 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x7fdff7fdff7fdff7fdff7fdff, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8020080200802008020080200, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x6c00000000000000000000000, 0x6c1b06c1b06c1b06c1b06c1b0, 0x93e4f93e4f93e4f93e4f93e4f, 0xc0300c0300c0300c0300c03, 0x80e0380e0380e0380e0380e03, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x7fdff7fdff7fdff7fdff7fdff, 0x0, 0x0, 0x0, 0x0, 0x80e0380e0380e0380e0380e03, 0x80e0380e0380e0380e0380e03, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x80e0380e0380e0380e0380e03, 0x80e0380e0380e0380e0380e03, 0x7f1fc7f1fc7f1fc7f1fc7f1fc, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000000000000801, 0xffc00000000000000000fffff, 0x80c0000000000000000080e03, 0x0, 0x0, 0x0, 0x80c0000000000000000080e03, 0x0, 0x0, 0x0, 0x80c0000000000000000080e03, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step49 : round 10 2 29701506797642 rules s48 = s49 := by
  decide +kernel

private def s50 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x7fdff7fdff7fdff7fdff7fdff, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x80e0380e0380e0380e0380e03, 0x80e0380e0380e0380e0380e03, 0x7f1fc7f1fc7f1fc7f1fc7f1fc, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000000000000801, 0xffc00000000000000000fffff, 0x6c0000000000000000007001c, 0x7f1fc7f1fc7f1fc7f1fc7f1fc, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x6c00000000000000000000000, 0x6c1b06c1b06c1b06c1b06c1b0, 0x93e4f93e4f93e4f93e4f93e4f, 0xc0300c0300c0300c0300c03, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x10020040080100200400000, 0x3fffffffffffffffff00000, 0x200c0380f03e0fc3f800000, 0xfe3f8fe3f8fe3f8fe3f8fe3f8, 0x1c0701c0701c0701c0701c07, 0x100401004010040100401004, 0x100401004010040100401004, 0x100401004010040100401004, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x7fdff7fdff7fdff7fdff7fdff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x0, 0x80e0380e0380e0380e0380e03, 0x0, 0x100401004010040100401004, 0x100401004010040100401004, 0x0, 0x0, 0x0, 0x81e0781e0781e0781e0781e07, 0x81e0781e0781e0781e0781e07, 0x7e1f87e1f87e1f87e1f87e1f8, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000000000000801, 0xffc00000000000000000fffff, 0x80c0000000000000000080e03, 0x400000, 0x3ff00000, 0x400000, 0x80c0000000000000000480e03, 0x0, 0x0, 0x0, 0x80c0000000000000000480e03, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step50 : round 10 2 29701506797642 rules s49 = s50 := by
  decide +kernel

private def s51 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x7fdff7fdff7fdff7fdff7fdff, 0x80e0380e0380e0380e0380e03, 0x100401004010040100401004, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x81e0781e0781e0781e0781e07, 0x81e0781e0781e0781e0781e07, 0x7e1f87e1f87e1f87e1f87e1f8, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000000000000801, 0xffc00000000000000000fffff, 0x6c0000000000000000007001c, 0x7f1fc7f1fc7f1fc7f1fc7f1fc, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x6c00000000000000000000000, 0x6c1b06c1b06c1b06c1b06c1b0, 0x93e4f93e4f93e4f93e4f93e4f, 0xc0300c0300c0300c0300c03, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x781e0781e0781e0781e0781e0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x781e0781e0781e0781e0781e0, 0xfffffffffffffffffffffffff, 0x0, 0x10020040080100200000000, 0x3ffffffffffffffc0000000, 0x200c0380f03e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x7fdff7fdff7fdff7fdff7fdff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x0, 0x80e0380e0380e0380e0380e03, 0x100401004010040100401004, 0x0, 0x100401004010040100401004, 0x0, 0x781e0781e0781e0781e0781e0, 0x781e0781e0781e0781e0781e0, 0x81e0781e0781e0781e0781e07, 0xf9fe7f9fe7f9fe7f9fe7f9fe7, 0x601806018060180601806018, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000000000000801, 0xffc00000000000000000fffff, 0x80c0000000000000000080e03, 0x400000, 0x3ff00000, 0x400000, 0x80c0000000000000000480e03, 0x10020040080000000000000, 0x3fffffffffc000000000000, 0x1e0781e0780000000000000, 0x80de0781e0780000000480e03, 0x2010080400000000000000, 0x3fffffffffc000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step51 : round 10 2 29701506797642 rules s50 = s51 := by
  decide +kernel

private def s52 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x7fdff7fdff7fdff7fdff7fdff, 0x80e0380e0380e0380e0380e03, 0x100401004010040100401004, 0x781e0781e0781e0781e0781e0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x81e0781e0781e0781e0781e07, 0xf9fe7f9fe7f9fe7f9fe7f9fe7, 0x601806018060180601806018, 0xfffffffffffffffffffffffff, 0x0, 0x8000000000000000000000801, 0xffc00000000000000000fffff, 0x6c0000000000000000007001c, 0x7f1fc7f1fc7f1fc7f1fc7f1fc, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x6c00000000000000000000000, 0x6c1b06c1b06c1b06c1b06c1b0, 0x93e4f93e4f93e4f93e4f93e4f, 0xc0300c0300c0300c0300c03, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x400000, 0x3ff00000, 0x1e100000, 0x785e1785e1785e1785e1785e1, 0x0, 0x10020040080000000000000, 0x3fffffffffc000000000000, 0x23697886c10000000000000, 0xffbfeffbfeffbfeffbfeffbfe, 0x601806018060180601806018, 0x601806018060180601806018, 0xfffffffffffffffffffffffff, 0x0, 0x100200000000, 0x3ffffc0000000, 0x3e0fc00000000, 0xfc3f0fc3f0fc3f0fc3f0fc3f0, 0x3c0f03c0f03c0f03c0f03c0f, 0x200802008020080200802008, 0x0, 0x601806018060180601806018, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0x7fdff7fdff7fdff7fdff7fdff, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x0, 0x80e0380e0380e0380e0380e03, 0x100401004010040100401004, 0x601806018060180601806018, 0x701c0701c0701c0701c0701c, 0x781e0781e0781e0781e0781e0, 0x0, 0x781e0781e0781e0781e0781e0, 0x87e1f87e1f87e1f87e1f87e1f, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8000000000000000000000801, 0xffc00000000000000000fffff, 0x80c0000000000000000080e03, 0x100200400000, 0x3fffffff00000, 0x1c0701c00000, 0x80c00000000001c0701c80e03, 0x10020040080000000000000, 0x3fffffffffc000000000000, 0x1e0781e0780000000000000, 0x80de0781e07801c0701c80e03, 0x2010080400000000000000, 0x3fffffffffc000000000000, 0xfffffffffffffffffffffffff, 0x0, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step52 : round 10 2 29701506797642 rules s51 = s52 := by
  decide +kernel

private def s53 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x7fdff7fdff7fdff7fdff7fdff, 0x80e0380e0380e0380e0380e03, 0x701c0701c0701c0701c0701c, 0x781e0781e0781e0781e0781e0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x87e1f87e1f87e1f87e1f87e1f, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8000000000000000000000801, 0xffc00000000000000000fffff, 0x6c0000000000000000007001c, 0x7f1fc7f1fc7f1fc7f1fc7f1fc, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8020080200802008020080200, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x8000000000000000000000000, 0xffc0000000000000000000000, 0x6c00000000000000000000000, 0x6c1b06c1b06c1b06c1b06c1b0, 0x93e4f93e4f93e4f93e4f93e4f, 0xc0300c0300c0300c0300c03, 0x80e0380e0380e0380e0380e03, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x100200400000, 0x3fffffff00000, 0x381205e100000, 0xf87e1f87e1f87e1f87e1f87e1, 0x0, 0x10020040080000000000000, 0x3fffffffffc000000000000, 0x23697886c10000000000000, 0xffbfeffbfeffbfeffbfeffbfe, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x8c2308c2308c2308c2308c23, 0x8020080200802008020080200, 0x8020080200802008020080200, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step53 : round 10 2 29701506797642 rules s52 = s53 := by
  decide +kernel

private def s54 : List Nat := [0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8010020040080100200400801, 0x200c0380f03e0fc3f8ff3fe, 0x6c23697886c1381205e17001c, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8c2308c2308c2308c2308c23, 0x8c2308c2308c2308c2308c23, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x8010020040080100200400801, 0xfffffffffffffffffffffffff, 0x200c0380f03e0fc3f8ff3fe, 0xffbfeffbfeffbfeffbfeffbfe, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0x40100401004010040100401, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x8c2308c2308c2308c2308c23, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0xfffffffffffffffffffffffff, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xfffffffffffffffffffffffff, 0x0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem step54 : round 10 2 29701506797642 rules s53 = s54 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem stable : round 10 2 29701506797642 rules s54 = s54 := by
  decide +kernel

private theorem reached0 : iter 10 2 29701506797642 rules 0 s0 = s0 := rfl

private theorem reached1 : iter 10 2 29701506797642 rules 1 s0 = s1 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 0 s0) :=
      iterate_add _ _ _ _ 0 1 _
    _ = _ := by
      rw [reached0]
      exact step1

private theorem reached2 : iter 10 2 29701506797642 rules 2 s0 = s2 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 1 s0) :=
      iterate_add _ _ _ _ 1 1 _
    _ = _ := by
      rw [reached1]
      exact step2

private theorem reached3 : iter 10 2 29701506797642 rules 3 s0 = s3 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 2 s0) :=
      iterate_add _ _ _ _ 2 1 _
    _ = _ := by
      rw [reached2]
      exact step3

private theorem reached4 : iter 10 2 29701506797642 rules 4 s0 = s4 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 3 s0) :=
      iterate_add _ _ _ _ 3 1 _
    _ = _ := by
      rw [reached3]
      exact step4

private theorem reached5 : iter 10 2 29701506797642 rules 5 s0 = s5 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 4 s0) :=
      iterate_add _ _ _ _ 4 1 _
    _ = _ := by
      rw [reached4]
      exact step5

private theorem reached6 : iter 10 2 29701506797642 rules 6 s0 = s6 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 5 s0) :=
      iterate_add _ _ _ _ 5 1 _
    _ = _ := by
      rw [reached5]
      exact step6

private theorem reached7 : iter 10 2 29701506797642 rules 7 s0 = s7 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 6 s0) :=
      iterate_add _ _ _ _ 6 1 _
    _ = _ := by
      rw [reached6]
      exact step7

private theorem reached8 : iter 10 2 29701506797642 rules 8 s0 = s8 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 7 s0) :=
      iterate_add _ _ _ _ 7 1 _
    _ = _ := by
      rw [reached7]
      exact step8

private theorem reached9 : iter 10 2 29701506797642 rules 9 s0 = s9 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 8 s0) :=
      iterate_add _ _ _ _ 8 1 _
    _ = _ := by
      rw [reached8]
      exact step9

private theorem reached10 : iter 10 2 29701506797642 rules 10 s0 = s10 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 9 s0) :=
      iterate_add _ _ _ _ 9 1 _
    _ = _ := by
      rw [reached9]
      exact step10

private theorem reached11 : iter 10 2 29701506797642 rules 11 s0 = s11 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 10 s0) :=
      iterate_add _ _ _ _ 10 1 _
    _ = _ := by
      rw [reached10]
      exact step11

private theorem reached12 : iter 10 2 29701506797642 rules 12 s0 = s12 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 11 s0) :=
      iterate_add _ _ _ _ 11 1 _
    _ = _ := by
      rw [reached11]
      exact step12

private theorem reached13 : iter 10 2 29701506797642 rules 13 s0 = s13 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 12 s0) :=
      iterate_add _ _ _ _ 12 1 _
    _ = _ := by
      rw [reached12]
      exact step13

private theorem reached14 : iter 10 2 29701506797642 rules 14 s0 = s14 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 13 s0) :=
      iterate_add _ _ _ _ 13 1 _
    _ = _ := by
      rw [reached13]
      exact step14

private theorem reached15 : iter 10 2 29701506797642 rules 15 s0 = s15 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 14 s0) :=
      iterate_add _ _ _ _ 14 1 _
    _ = _ := by
      rw [reached14]
      exact step15

private theorem reached16 : iter 10 2 29701506797642 rules 16 s0 = s16 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 15 s0) :=
      iterate_add _ _ _ _ 15 1 _
    _ = _ := by
      rw [reached15]
      exact step16

private theorem reached17 : iter 10 2 29701506797642 rules 17 s0 = s17 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 16 s0) :=
      iterate_add _ _ _ _ 16 1 _
    _ = _ := by
      rw [reached16]
      exact step17

private theorem reached18 : iter 10 2 29701506797642 rules 18 s0 = s18 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 17 s0) :=
      iterate_add _ _ _ _ 17 1 _
    _ = _ := by
      rw [reached17]
      exact step18

private theorem reached19 : iter 10 2 29701506797642 rules 19 s0 = s19 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 18 s0) :=
      iterate_add _ _ _ _ 18 1 _
    _ = _ := by
      rw [reached18]
      exact step19

private theorem reached20 : iter 10 2 29701506797642 rules 20 s0 = s20 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 19 s0) :=
      iterate_add _ _ _ _ 19 1 _
    _ = _ := by
      rw [reached19]
      exact step20

private theorem reached21 : iter 10 2 29701506797642 rules 21 s0 = s21 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 20 s0) :=
      iterate_add _ _ _ _ 20 1 _
    _ = _ := by
      rw [reached20]
      exact step21

private theorem reached22 : iter 10 2 29701506797642 rules 22 s0 = s22 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 21 s0) :=
      iterate_add _ _ _ _ 21 1 _
    _ = _ := by
      rw [reached21]
      exact step22

private theorem reached23 : iter 10 2 29701506797642 rules 23 s0 = s23 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 22 s0) :=
      iterate_add _ _ _ _ 22 1 _
    _ = _ := by
      rw [reached22]
      exact step23

private theorem reached24 : iter 10 2 29701506797642 rules 24 s0 = s24 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 23 s0) :=
      iterate_add _ _ _ _ 23 1 _
    _ = _ := by
      rw [reached23]
      exact step24

private theorem reached25 : iter 10 2 29701506797642 rules 25 s0 = s25 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 24 s0) :=
      iterate_add _ _ _ _ 24 1 _
    _ = _ := by
      rw [reached24]
      exact step25

private theorem reached26 : iter 10 2 29701506797642 rules 26 s0 = s26 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 25 s0) :=
      iterate_add _ _ _ _ 25 1 _
    _ = _ := by
      rw [reached25]
      exact step26

private theorem reached27 : iter 10 2 29701506797642 rules 27 s0 = s27 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 26 s0) :=
      iterate_add _ _ _ _ 26 1 _
    _ = _ := by
      rw [reached26]
      exact step27

private theorem reached28 : iter 10 2 29701506797642 rules 28 s0 = s28 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 27 s0) :=
      iterate_add _ _ _ _ 27 1 _
    _ = _ := by
      rw [reached27]
      exact step28

private theorem reached29 : iter 10 2 29701506797642 rules 29 s0 = s29 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 28 s0) :=
      iterate_add _ _ _ _ 28 1 _
    _ = _ := by
      rw [reached28]
      exact step29

private theorem reached30 : iter 10 2 29701506797642 rules 30 s0 = s30 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 29 s0) :=
      iterate_add _ _ _ _ 29 1 _
    _ = _ := by
      rw [reached29]
      exact step30

private theorem reached31 : iter 10 2 29701506797642 rules 31 s0 = s31 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 30 s0) :=
      iterate_add _ _ _ _ 30 1 _
    _ = _ := by
      rw [reached30]
      exact step31

private theorem reached32 : iter 10 2 29701506797642 rules 32 s0 = s32 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 31 s0) :=
      iterate_add _ _ _ _ 31 1 _
    _ = _ := by
      rw [reached31]
      exact step32

private theorem reached33 : iter 10 2 29701506797642 rules 33 s0 = s33 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 32 s0) :=
      iterate_add _ _ _ _ 32 1 _
    _ = _ := by
      rw [reached32]
      exact step33

private theorem reached34 : iter 10 2 29701506797642 rules 34 s0 = s34 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 33 s0) :=
      iterate_add _ _ _ _ 33 1 _
    _ = _ := by
      rw [reached33]
      exact step34

private theorem reached35 : iter 10 2 29701506797642 rules 35 s0 = s35 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 34 s0) :=
      iterate_add _ _ _ _ 34 1 _
    _ = _ := by
      rw [reached34]
      exact step35

private theorem reached36 : iter 10 2 29701506797642 rules 36 s0 = s36 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 35 s0) :=
      iterate_add _ _ _ _ 35 1 _
    _ = _ := by
      rw [reached35]
      exact step36

private theorem reached37 : iter 10 2 29701506797642 rules 37 s0 = s37 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 36 s0) :=
      iterate_add _ _ _ _ 36 1 _
    _ = _ := by
      rw [reached36]
      exact step37

private theorem reached38 : iter 10 2 29701506797642 rules 38 s0 = s38 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 37 s0) :=
      iterate_add _ _ _ _ 37 1 _
    _ = _ := by
      rw [reached37]
      exact step38

private theorem reached39 : iter 10 2 29701506797642 rules 39 s0 = s39 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 38 s0) :=
      iterate_add _ _ _ _ 38 1 _
    _ = _ := by
      rw [reached38]
      exact step39

private theorem reached40 : iter 10 2 29701506797642 rules 40 s0 = s40 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 39 s0) :=
      iterate_add _ _ _ _ 39 1 _
    _ = _ := by
      rw [reached39]
      exact step40

private theorem reached41 : iter 10 2 29701506797642 rules 41 s0 = s41 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 40 s0) :=
      iterate_add _ _ _ _ 40 1 _
    _ = _ := by
      rw [reached40]
      exact step41

private theorem reached42 : iter 10 2 29701506797642 rules 42 s0 = s42 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 41 s0) :=
      iterate_add _ _ _ _ 41 1 _
    _ = _ := by
      rw [reached41]
      exact step42

private theorem reached43 : iter 10 2 29701506797642 rules 43 s0 = s43 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 42 s0) :=
      iterate_add _ _ _ _ 42 1 _
    _ = _ := by
      rw [reached42]
      exact step43

private theorem reached44 : iter 10 2 29701506797642 rules 44 s0 = s44 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 43 s0) :=
      iterate_add _ _ _ _ 43 1 _
    _ = _ := by
      rw [reached43]
      exact step44

private theorem reached45 : iter 10 2 29701506797642 rules 45 s0 = s45 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 44 s0) :=
      iterate_add _ _ _ _ 44 1 _
    _ = _ := by
      rw [reached44]
      exact step45

private theorem reached46 : iter 10 2 29701506797642 rules 46 s0 = s46 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 45 s0) :=
      iterate_add _ _ _ _ 45 1 _
    _ = _ := by
      rw [reached45]
      exact step46

private theorem reached47 : iter 10 2 29701506797642 rules 47 s0 = s47 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 46 s0) :=
      iterate_add _ _ _ _ 46 1 _
    _ = _ := by
      rw [reached46]
      exact step47

private theorem reached48 : iter 10 2 29701506797642 rules 48 s0 = s48 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 47 s0) :=
      iterate_add _ _ _ _ 47 1 _
    _ = _ := by
      rw [reached47]
      exact step48

private theorem reached49 : iter 10 2 29701506797642 rules 49 s0 = s49 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 48 s0) :=
      iterate_add _ _ _ _ 48 1 _
    _ = _ := by
      rw [reached48]
      exact step49

private theorem reached50 : iter 10 2 29701506797642 rules 50 s0 = s50 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 49 s0) :=
      iterate_add _ _ _ _ 49 1 _
    _ = _ := by
      rw [reached49]
      exact step50

private theorem reached51 : iter 10 2 29701506797642 rules 51 s0 = s51 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 50 s0) :=
      iterate_add _ _ _ _ 50 1 _
    _ = _ := by
      rw [reached50]
      exact step51

private theorem reached52 : iter 10 2 29701506797642 rules 52 s0 = s52 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 51 s0) :=
      iterate_add _ _ _ _ 51 1 _
    _ = _ := by
      rw [reached51]
      exact step52

private theorem reached53 : iter 10 2 29701506797642 rules 53 s0 = s53 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 52 s0) :=
      iterate_add _ _ _ _ 52 1 _
    _ = _ := by
      rw [reached52]
      exact step53

private theorem reached54 : iter 10 2 29701506797642 rules 54 s0 = s54 := by
  calc
    _ = iter 10 2 29701506797642 rules 1 (iter 10 2 29701506797642 rules 53 s0) :=
      iterate_add _ _ _ _ 53 1 _
    _ = _ := by
      rw [reached53]
      exact step54

theorem answer_checked : answer 10 2 29701506797642 rules = false := by
  rw [answer_of_fixed _ _ _ _ 54 s54 (by decide) reached54 stable]
  decide

theorem well_formed : WellFormed 2 true rules = true := by
  decide +kernel

theorem color_checked : threeCol 10 29701506797642 = true := by
  unfold threeCol
  apply List.any_eq_true.mpr
  exact ⟨10855, List.mem_range.mpr (by decide), by decide +kernel⟩

end PEqualNP.Outside.L_lib_7514_aux

theorem PEqualNP.Outside.L_lib_7514 :
    let T : List PEqualNP.UniformTemplate.Rule :=
  [PEqualNP.UniformTemplate.Rule.prev 120, PEqualNP.UniformTemplate.Rule.prev 79, PEqualNP.UniformTemplate.Rule.prev 83, PEqualNP.UniformTemplate.Rule.prev 86, PEqualNP.UniformTemplate.Rule.prev 93, PEqualNP.UniformTemplate.Rule.prev 96, PEqualNP.UniformTemplate.Rule.prev 99, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.ex 1 5, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.or 14 7, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.ex 1 16, PEqualNP.UniformTemplate.Rule.not 17, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 19, PEqualNP.UniformTemplate.Rule.and 10 20, PEqualNP.UniformTemplate.Rule.ex 2 21, PEqualNP.UniformTemplate.Rule.or 5 22, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 18, PEqualNP.UniformTemplate.Rule.and 11 17, PEqualNP.UniformTemplate.Rule.or 12 13, PEqualNP.UniformTemplate.Rule.and 27 28, PEqualNP.UniformTemplate.Rule.and 29 25, PEqualNP.UniformTemplate.Rule.not 25, PEqualNP.UniformTemplate.Rule.and 29 31, PEqualNP.UniformTemplate.Rule.not 4, PEqualNP.UniformTemplate.Rule.and 8 33, PEqualNP.UniformTemplate.Rule.ex 1 34, PEqualNP.UniformTemplate.Rule.and 9 35, PEqualNP.UniformTemplate.Rule.ex 2 36, PEqualNP.UniformTemplate.Rule.not 37, PEqualNP.UniformTemplate.Rule.and 33 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.and 27 2, PEqualNP.UniformTemplate.Rule.not 13, PEqualNP.UniformTemplate.Rule.and 42 40, PEqualNP.UniformTemplate.Rule.and 41 43, PEqualNP.UniformTemplate.Rule.and 8 39, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 10 46, PEqualNP.UniformTemplate.Rule.ex 2 47, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 3 49, PEqualNP.UniformTemplate.Rule.or 50 39, PEqualNP.UniformTemplate.Rule.and 8 24, PEqualNP.UniformTemplate.Rule.ex 1 52, PEqualNP.UniformTemplate.Rule.and 9 53, PEqualNP.UniformTemplate.Rule.ex 2 54, PEqualNP.UniformTemplate.Rule.not 55, PEqualNP.UniformTemplate.Rule.and 24 56, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 58, PEqualNP.UniformTemplate.Rule.and 10 59, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.and 16 61, PEqualNP.UniformTemplate.Rule.and 8 7, PEqualNP.UniformTemplate.Rule.ex 1 63, PEqualNP.UniformTemplate.Rule.and 10 64, PEqualNP.UniformTemplate.Rule.ex 2 65, PEqualNP.UniformTemplate.Rule.and 16 66, PEqualNP.UniformTemplate.Rule.or 62 67, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.not 69, PEqualNP.UniformTemplate.Rule.and 8 16, PEqualNP.UniformTemplate.Rule.ex 1 71, PEqualNP.UniformTemplate.Rule.and 9 72, PEqualNP.UniformTemplate.Rule.ex 2 73, PEqualNP.UniformTemplate.Rule.not 74, PEqualNP.UniformTemplate.Rule.and 16 75, PEqualNP.UniformTemplate.Rule.and 70 76, PEqualNP.UniformTemplate.Rule.or 67 77, PEqualNP.UniformTemplate.Rule.or 2 26, PEqualNP.UniformTemplate.Rule.and 26 12, PEqualNP.UniformTemplate.Rule.and 26 2, PEqualNP.UniformTemplate.Rule.and 80 5, PEqualNP.UniformTemplate.Rule.or 3 82, PEqualNP.UniformTemplate.Rule.and 81 39, PEqualNP.UniformTemplate.Rule.or 82 84, PEqualNP.UniformTemplate.Rule.or 4 85, PEqualNP.UniformTemplate.Rule.or 1 32, PEqualNP.UniformTemplate.Rule.or 87 30, PEqualNP.UniformTemplate.Rule.and 88 5, PEqualNP.UniformTemplate.Rule.and 30 57, PEqualNP.UniformTemplate.Rule.and 44 51, PEqualNP.UniformTemplate.Rule.or 90 91, PEqualNP.UniformTemplate.Rule.or 89 92, PEqualNP.UniformTemplate.Rule.and 87 6, PEqualNP.UniformTemplate.Rule.and 32 78, PEqualNP.UniformTemplate.Rule.or 94 95, PEqualNP.UniformTemplate.Rule.and 87 7, PEqualNP.UniformTemplate.Rule.and 32 62, PEqualNP.UniformTemplate.Rule.or 97 98, PEqualNP.UniformTemplate.Rule.or 93 96, PEqualNP.UniformTemplate.Rule.or 100 99, PEqualNP.UniformTemplate.Rule.not 101, PEqualNP.UniformTemplate.Rule.ex 1 102, PEqualNP.UniformTemplate.Rule.not 103, PEqualNP.UniformTemplate.Rule.and 8 93, PEqualNP.UniformTemplate.Rule.ex 1 105, PEqualNP.UniformTemplate.Rule.and 93 106, PEqualNP.UniformTemplate.Rule.and 8 96, PEqualNP.UniformTemplate.Rule.ex 1 108, PEqualNP.UniformTemplate.Rule.and 96 109, PEqualNP.UniformTemplate.Rule.or 107 110, PEqualNP.UniformTemplate.Rule.and 8 99, PEqualNP.UniformTemplate.Rule.ex 1 112, PEqualNP.UniformTemplate.Rule.and 99 113, PEqualNP.UniformTemplate.Rule.or 111 114, PEqualNP.UniformTemplate.Rule.and 10 115, PEqualNP.UniformTemplate.Rule.ex 1 116, PEqualNP.UniformTemplate.Rule.ex 2 117, PEqualNP.UniformTemplate.Rule.not 118, PEqualNP.UniformTemplate.Rule.and 104 119]
(PEqualNP.UniformTemplate.WellFormed 2 true T = true ∧
  PEqualNP.UniformTemplate.answer 10 2 29701506797642 T = false ∧
  PEqualNP.UniformTemplate.threeCol 10 29701506797642 = true) := by
  exact ⟨PEqualNP.Outside.L_lib_7514_aux.well_formed,
    PEqualNP.Outside.L_lib_7514_aux.answer_checked,
    PEqualNP.Outside.L_lib_7514_aux.color_checked⟩
