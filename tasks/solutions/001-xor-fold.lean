/- 001-xor-fold.lean — AI-TASK 001 形式化核心（Lean 4 core，无 Mathlib 依赖）

   pairStep 的 size 账目：精确等式 sum(step xs) = sum(xs) + 2·(|xs|/2)，
   由此 naive 界（+5·len）与 corrected 界（2·sum+5·len）恒真。

   ✅ 验证状态（2026-12-25 补验）：lean.exe v4.36.0 core 直编 EXIT=0（含 `notation "ℕ" => Nat`
   兼容行），0 sorry——axioms 见 `#print axioms` 输出。原「本机无 lean」状态作废。
   数学证明见同目录 001-xor-fold-pairstep-size-bound.md（自足，含全部精确算术）。
   验证方法：将其放入任一 Lean 4 项目（或 `lake env lean` 直接跑），core 即可。 -/

namespace AiTask001

notation "ℕ" => Nat  -- core 兼容行：原文件按 Mathlib 习惯用 ℕ

/-- pairStep 的 size 镜像：相邻两两配对，每对输出 size = a + b + 2
    （xorF 的 size 公式），奇数长度的尾元素原样通过。 -/
def step : List ℕ → List ℕ
  | a :: b :: rest => (a + b + 2) :: step rest
  | [a] => [a]
  | [] => []

def sumList : List ℕ → ℕ
  | [] => 0
  | a :: rest => a + sumList rest

/-- 精确等式（任务卡 001 引理 1）。 -/
theorem step_sum : ∀ xs : List ℕ,
    sumList (step xs) = sumList xs + 2 * (xs.length / 2)
  | [] => by simp [step, sumList]
  | [a] => by simp [step, sumList]
  | a :: b :: rest => by
      have h := step_sum rest
      simp only [step, sumList, List.length_cons]
      omega

/-- naive 界（系数 5）与 corrected 界（系数 2 倍 S）恒真
    —— Claim A 的 audit 反例不存在，Claim B 成立。 -/
theorem corollaries (xs : List ℕ) :
    sumList (step xs) ≤ sumList xs + 5 * xs.length
    ∧ sumList (step xs) ≤ 2 * sumList xs + 5 * xs.length := by
  have h := step_sum xs
  constructor <;> omega

/-- 精确界不可再收紧：等式本身即上确界（引理 1 为等式）。 -/
theorem exact_bound (xs : List ℕ) :
    sumList (step xs) = sumList xs + 2 * (xs.length / 2) :=
  step_sum xs

#print axioms step_sum
#print axioms corollaries
#print axioms exact_bound

end AiTask001
