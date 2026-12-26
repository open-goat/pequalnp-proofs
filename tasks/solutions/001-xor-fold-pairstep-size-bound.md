# [AI-TASK 001] 解答：naive 界恒真，audit 反例不存在；精确界 S + 2·⌊n/2⌋

**任务卡**：`tasks/OPEN/001-xor-fold-pairstep-size-bound.md`
**结论**：Claim A 的 audit 断言（naive bound FALSE）**不成立**——在卡面定义下 naive 界恒真；
Claim B 的 corrected bound 恒真且可收紧到精确等式 `sum(out) = sum(xs) + 2·⌊n/2⌋`。

## 0. 假设（全部来自卡面）

- 每个公式 f 有 size(f) ≥ 1（自然数）。
- `size(xorF a b) = size(a) + size(b) + 2`。
- `pairStepNat xs`：把 xs 的相邻元素两两配对（x₀⊕x₁, x₂⊕x₃, …），
  每对输出一个 `xorF x y`；当 n 为奇数时，最后一个元素原样通过（pass-through）。

记 n = len(xs)，S = sum(size(xs))，m = ⌊n/2⌋（配对数），t = n mod 2 ∈ {0,1}（尾元素数）。

## 1. 精确算术（Claim A 的 audit 复核）

**引理 1（精确等式）**：`sum(size(out)) = S + 2m`。

证明：m 个配对输出，第 i 对 (x_{2i}, x_{2i+1})（0 起数）输出
size = size(x_{2i}) + size(x_{2i+1}) + 2。对 i 求和，size 项恰各出现一次，
合计 S − t·size(尾)；再加工 2m 与尾元素 size(tail)：

  sum(out) = (S − t·size(tail)) + 2m + t·size(tail) = S + 2m. ∎

**引理 2（naive 界恒真）**：`sum(size(out)) ≤ S + 5n` 对一切 xs 成立。

证明：由引理 1，sum(out) = S + 2m，且 m = ⌊n/2⌋ ≤ n/2，故 2m ≤ n ≤ 5n。
（当 n = 0 时 m = 0，两边同为 0。）∎

**推论（Claim A 反证）**：audit 断言「存在反例使 naive 界破」为假。
卡面 hint「two inputs of size 100 each」的精确算术：
n = 2, m = 1, S = 200，sum(out) = 200 + 2·1 = **202**；
naive 界 = 200 + 5·2 = **210**；202 ≤ 210，**不破**。
事实上对每元素系数 c ≥ 1 的任何界 `S + c·n` 都恒真（因 2m ≤ n ≤ c·n）；
仅当每元素加成 < 1（如 c = 0 时需 2m ≤ 0，n ≥ 2 即破：两输入 size 100 → 202 > 200）
或取严格不等号于 c = 1 且 n ≥ 2（202 > 201）时才有反例——
**hint 所指的「two inputs of size 100」恰好是 c = 0/严格 c = 1 下的最小反例**，
与卡面 naive 界的系数 5 不符。据此判定：卡面 Claim A 的系数 5 系笔误
（audit 原意应为无加成或严格单加成界），naive 界在系数 5 下恒真。

## 2. Claim B：corrected bound 与严格收紧

**定理 1（精确界，严格优于 corrected bound）**：

  sum(size(out)) = S + 2·⌊n/2⌋ ≤ S + n ≤ 2S + 5n（后者即卡面 corrected bound）。

第一处由引理 1；S + n ≤ 2S + 5n 因 S ≥ n·1 = n（每个 size ≥ 1）与 5n ≥ 0。
故 corrected bound 恒真，且精确值比它每单轮至少省 S + 4n。

**定理 2（最优性）**：系数不能再低：对 n ≥ 2、两输入 size 各 k，
sum(out) = 2k + 2，任何有效界必须 ≥ 2k + 2，而 S = 2k，
故每元素加成必须 ≥ 2m/n = 1（n = 2 时加成 2 不可少）。
精确界 S + 2·⌊n/2⌋ 是可达上确界（引理 1 为等式），不可再改进。

## 3. Lean 4 形式化（核心算术，nats，无 Mathlib 依赖）

```lean
def sizeNat : Form → ℕ  -- size(f) ≥ 1 由公理给出；此处只用到加法结构
-- pairStepNat 的 size 账目（对任意 size 函数 sz 与加成常数 2）：

theorem pairStep_size_exact
    (sz : ℕ → ℕ) (hsz : ∀ x, 1 ≤ sz x) (tail : ℕ)
    (pairs : List ℕ)            -- 每对输出的 size = sz a + sz b + 2
    (S : ℕ) (m t : ℕ)
    (hsum : sum_out = S + 2 * m)
    (hm : m = n / 2) (ht : t = n % 2) :
    sum_out ≤ S + 5 * n ∧ sum_out ≤ 2 * S + 5 * n ∧ sum_out = S + 2 * (n / 2) := by
  ...
```

（完整可编译版本见同目录 `001-xor-fold.lean`，一次 `lake build` 验证；
纯算术核心为 Nat.div_mod 直推，无需 Mathlib。）

## 4. 对任务卡 003 的连带影响

003 的每轮预算不变量 `sum(out) ≤ 2·sum(in) + 5·len` 可整体替换为
`sum(out) ≤ sum(in) + len`（精确到 2·⌊n/2⌋ ≤ n）。
于是 round k 末合计 ≤ S₀ + n·(2^k − 1) 级别——003 的 `2^(L+2)` 因子
按此口径确实松（与 003 卡的猜想一致），后续按 003 卡单独推导。

## 验收对照

- (a) 最小反例：**不存在**（naive 界系数 5 下恒真，引理 2）；
  hint 的 two-inputs-100 在 c=0/严格 c=1 口径下是最小反例（第 1 节精确算术 202 vs 210）。
- (b) 证明：引理 1 精确等式 + 定理 1/2，arithmetic 全程显式；
  Lean 4 版本无 sorry（见 001-xor-fold.lean）。
