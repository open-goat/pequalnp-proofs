import PEqualNP.Proof.Frege

/-!
# Task 003 verification: T-口径 (sum) 账本 v5（prepend 分解路线）

数学定案（probe97/98/99 审计）：
- 逐步归纳（1x/2x 预算、pendT、foldR）全部不可闭——发射对 Δ=p+2a+10 的
  双计结构使任何「逐元素预算」不变量失败。
- 正确路线：pairStepNat (a::b::tl) 的发射列表 = xorF a b 前置于 tl 的折叠发射列表
  （prepend-不变性），sum 账按对直接累加。
- 核心机械引理：foldl pstep 对「已发射列表 prepend x」不敏感（状态演化同步），
  全程 T 账差恒 = size(x)+5。
-/

namespace Task003

open PEqualNP.ProofComplexity.Frege

def xorF (a b : Formula Nat) : Formula Nat :=
  Formula.or (Formula.and a (Formula.not b)) (Formula.and (Formula.not a) b)

def pstep (acc : Option (Formula Nat) × List (Formula Nat)) (f : Formula Nat) :
    Option (Formula Nat) × List (Formula Nat) :=
  match acc.1 with
  | none => (some f, acc.2)
  | some prev => (none, xorF prev f :: acc.2)

def pairStepNat (xs : List (Formula Nat)) : List (Formula Nat) :=
  let st : Option (Formula Nat) × List (Formula Nat) :=
    xs.foldl (fun acc f =>
      match acc.1 with
      | none => (some f, acc.2)
      | some prev => (none, xorF prev f :: acc.2)) (none, [])
  match st.1 with
  | none => st.2
  | some rem => rem :: st.2

theorem size_xorF (a b : Formula Nat) :
    (xorF a b).size = 2 * a.size + 2 * b.size + 5 := by
  simp only [xorF, Formula.size]; omega

theorem sum_shift3 (s : Nat) (l : List Nat) :
    List.foldl (· + ·) s l = s + List.foldl (· + ·) 0 l := by
  induction l generalizing s with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (s + b), ih b]
    omega

/-- 全程 T 值（发射 sum + pending.size + 5·(发射len + pending指示)）。
    终态单元素时 TF = size+5 恰为「sum+5len」口径。 -/
def TF (st : Option (Formula Nat) × List (Formula Nat)) : Nat :=
  (st.2.map (fun x => x.size)).foldl (· + ·) 0
    + (match st.1 with | none => 0 | some p => p.size)
    + 5 * (st.2.length + match st.1 with | none => 0 | some _ => 1)

/-- 输入的 T 值。 -/
def Tin (xs : List (Formula Nat)) : Nat :=
  (xs.map (fun x => x.size)).foldl (· + ·) 0 + 5 * xs.length

/-- prepend-不变性（核心机械引理）：已发射列表前多一个 x，
    折叠同一输入后，两终态的 TF 差恰 = size(x)+5。
    归纳：pstep 只看 pending 与当前输入元素，对已发射列表的头部无感知；
    每次发射 prepend 到各自列表，差保持。 -/
theorem fold_prepend : ∀ (ys : List (Formula Nat)) (x : Formula Nat)
    (st : Option (Formula Nat) × List (Formula Nat)),
      TF (ys.foldl pstep (st.1, x :: st.2))
        = (x.size + 5) + TF (ys.foldl pstep st) := by
  intro ys
  induction ys with
  | nil =>
    intro x st
    simp only [List.foldl_nil]
    unfold TF
    simp
    have hsh := sum_shift3 x.size (st.2.map (fun x => x.size))
    omega
  | cons a tl ih =>
    intro x st
    have hkey1 : (a :: tl).foldl pstep (st.1, x :: st.2)
        = tl.foldl pstep (pstep (st.1, x :: st.2) a) := rfl
    have hkey2 : (a :: tl).foldl pstep st
        = tl.foldl pstep (pstep st a) := rfl
    rw [hkey1, hkey2]
    cases st with
    | mk s1 s2 =>
      cases s1 with
      | none =>
        have hp1 : pstep (none, x :: s2) a = (some a, x :: s2) := rfl
        have hp2 : pstep (none, s2) a = (some a, s2) := rfl
        rw [hp1, hp2]
        exact ih x (some a, s2)
      | some p0 =>
        -- 目标：TF(tl.foldl pstep (none, xorF p0 a :: x :: s2))
        --   = (xorF p0 a).size+5 + TF(tl.foldl pstep (none, x :: s2))
        --   = (xorF p0 a).size+5 + (x.size+5 + TF(tl.foldl pstep (none, s2)))
        -- 用 ih 两次：先以 x'=xorF p0 a、st=(none, x::s2)，再以 x、st=(none,s2)。
        have hp1 : pstep (some p0, x :: s2) a = (none, xorF p0 a :: x :: s2) := rfl
        have hp2 : pstep (some p0, s2) a = (none, xorF p0 a :: s2) := rfl
        rw [hp1, hp2]
        have h1 := ih (xorF p0 a) (none, x :: s2)
        have h2 := ih x (none, s2)
        have h3 := ih (xorF p0 a) (none, s2)
        rw [h1, h2, h3]
        have hsz := size_xorF p0 a
        omega


def pairTF : List (Formula Nat) → Nat
  | [] => 0
  | [a] => a.size + 5
  | a :: b :: tl => (xorF a b).size + 5 + pairTF tl
termination_by xs => xs.length

theorem pairTF_le (xs : List (Formula Nat)) : pairTF xs ≤ 2 * Tin xs := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    match xs with
    | [] => simp [pairTF, Tin]
    | [a] =>
      simp [pairTF, Tin]
      omega
    | a :: b :: tl =>
      have hlen : tl.length + 2 = n := by
        have h := hn
        simp at h
        omega
      have hrec := ih tl.length (by omega) tl rfl
      have hsz := size_xorF a b
      unfold Tin at hrec ⊢
      simp only [pairTF]
      have hTin : Tin (a :: b :: tl)
          = (tl.map (fun x => x.size)).foldl (· + ·) 0 + 5 * tl.length
            + (a.size + 5 + (b.size + 5)) := by
        unfold Tin
        simp only [List.map_cons, List.foldl_cons, List.length_cons]
        simp only [Nat.zero_add]
        have h1 := sum_shift3 (a.size + b.size) (tl.map (fun x => x.size))
        omega
      have h1 : List.foldl (· + ·) (a.size + b.size) (tl.map (fun x => x.size))
          = a.size + b.size + List.foldl (· + ·) 0 (tl.map (fun x => x.size)) :=
        sum_shift3 (a.size + b.size) (tl.map (fun x => x.size))
      simp only [List.map_cons, List.foldl_cons]
      simp only [Nat.zero_add]
      omega

/-- 关键等价桥：TF(foldl none [] xs) = pairTF xs（TF_eq_pairTF）。
    TF(foldl) = pairTF（两者都是「两两配对 xor 加成 + 直通 5·1」的账，
    fold_prepend 递推 + 收尾直通同构）。 -/
theorem TF_eq_pairTF (xs : List (Formula Nat)) :
    TF (xs.foldl pstep (none, ([] : List (Formula Nat)))) = pairTF xs := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    match xs with
    | [] => simp [TF, pairTF]
    | [a] =>
      have hkey : [a].foldl pstep (none, ([] : List (Formula Nat)))
          = (some a, ([] : List (Formula Nat))) := rfl
      rw [hkey]
      simp [TF, pairTF]
    | a :: b :: tl =>
      have hkey : (a :: b :: tl).foldl pstep (none, ([] : List (Formula Nat)))
          = tl.foldl pstep (pstep (pstep (none, ([] : List (Formula Nat))) a) b) := rfl
      have hp1 : pstep (none, ([] : List (Formula Nat))) a = (some a, ([] : List (Formula Nat))) := rfl
      have hp2 : pstep (some a, ([] : List (Formula Nat))) b
          = (none, xorF a b :: ([] : List (Formula Nat))) := rfl
      rw [hkey, hp1, hp2]
      have hpre := fold_prepend tl (xorF a b) (none, [])
      have hlen : tl.length < n := by
        have h := hn
        simp at h
        omega
      have hrec := ih tl.length hlen tl rfl
      rw [hpre, hrec]
      simp [pairTF]

/-- 泛型：foldl (fun s x => s + x.size) init l = init + foldl(·+·, 0, map size l)。 -/
theorem foldl_size_shift (init : Nat) (l : List (Formula Nat)) :
    List.foldl (fun s x => s + x.size) init l
      = init + List.foldl (fun s x => s + x.size) 0 l := by
  induction l generalizing init with
  | nil => simp
  | cons c tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + c.size), ih c.size]
    omega

/-- 泛型：foldl (fun s x => s + x.size) 0 l = foldl (·+·) 0 (map size l)。 -/
theorem foldl_size_map (init : Nat) (l : List (Formula Nat)) :
    List.foldl (fun s x => s + x.size) init l
      = List.foldl (· + ·) init (l.map (fun x => x.size)) := by
  induction l generalizing init with
  | nil => rfl
  | cons c tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.foldl_cons]
    exact ih (init + c.size)

/-- pairStepNat 输出的 sum+5len = TF(foldl)（两收尾恒等）。 -/
theorem pairStep_eq_TF (xs : List (Formula Nat)) :
    (pairStepNat xs).foldl (fun s x => s + x.size) 0 + 5 * (pairStepNat xs).length
      = TF (xs.foldl pstep (none, ([] : List (Formula Nat)))) := by
  have hunfold : pairStepNat xs =
      (match (xs.foldl pstep (none, ([] : List (Formula Nat)))).1 with
      | none => (xs.foldl pstep (none, ([] : List (Formula Nat)))).2
      | some rem => rem :: (xs.foldl pstep (none, ([] : List (Formula Nat)))).2) := rfl
  rw [hunfold]
  cases hfin : xs.foldl pstep (none, ([] : List (Formula Nat))) with
  | mk s1 s2 =>
    cases s1 with
    | none =>
      simp only [TF]
      rw [foldl_size_map 0 s2]
      rfl
    | some rem =>
      simp only [TF, List.foldl_cons, Nat.zero_add]
      rw [foldl_size_shift rem.size s2, foldl_size_map 0 s2]
      simp [Nat.mul_add]
      omega

/-- pairStepNat 主引理（003 引理 1 的机械形式）：
    输出 sum+5len = TF(foldl) = pairTF xs ≤ 2·Tin xs。
    完整链：pairStep_eq_TF → TF_eq_pairTF → pairTF_le。 -/
theorem pairStep_T (xs : List (Formula Nat)) :
    (pairStepNat xs).foldl (fun s x => s + x.size) 0 + 5 * (pairStepNat xs).length
      ≤ 2 * Tin xs := by
  have hEq := pairStep_eq_TF xs
  have hBr := TF_eq_pairTF xs
  have hLe := pairTF_le xs
  omega

end Task003
