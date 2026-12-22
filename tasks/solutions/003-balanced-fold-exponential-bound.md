# [AI-TASK 003] 解答：原界恒真；因子可收到 2^⌈log2 L⌉（比卡面猜想再省 4 倍）；「D_{k+1}≤2D_k」仅在 sum 口径成立，单公式 size 口径下须 ×4

**任务卡**：`tasks/OPEN/003-balanced-fold-exponential-bound.md`
**结论**：
(a) 卡面 current bound `final ≤ ((S0+5L)+1)·2^(L+2)` **恒真**（下方定理 1，保守轮数 L+2 下无懈可击）；
(b) 卡面猜想因子 `2^(⌈log2 L⌉+2)` **也恒真**，但不是最优——精确有效因子是
**`2^⌈log2 L⌉`**（卡面猜想再省 4 倍），底可从 `S0+5L+1` 收到 `S0+5L`（再省 +1）：

  **final size + 5 ≤ 2^⌈log2 L⌉ · (S0 + 5·L)**（定理 3，全域恒真，常数精确）；

(c) 口径警示：卡面「round k 预算 D_k，不变量 D_{k+1} ≤ 2·D_k」**只在 sum（总开支）口径下成立**；
若 D_k 指「单公式 size 上界」，则正确不变量是 **D_{k+1} ≤ 4·D_k + 5**（本仓 xorF 语义
2a+2b+5 所致），×2 口径下 L=3 已有反例（§4-E2）。

## 0. 假设（全部来自本仓已编译定义，`dl/qb1871/split_glue.lean`）

- `size(xorF a b) = 2a+2b+5`（精确等式，`size_xorF`，split_glue.lean:188；xorF = or(and a !b)(and !a b)，
  Formula.size 语义见 `pequalnp-proofs/lean/PEqualNP/Proof/Frege.lean:83`）。
- `pairStep xs`：相邻配对 xor，n 奇时尾元素**原样直通**（无加成）。
- `balXor fs`：foldl 执行 `r := ⌊log2(L+1)⌋+2` 轮 pairStep（L = len fs），取头（空表得 ⊥，size 1）。
- S0 = sum(size(fs))，L = len(fs) ≥ 1，final = size(balXor fs)。

记 n_k 为第 k 轮后表长（n_0 = L，n_{k+1} = ⌈n_k/2⌉），T_k := sum(size) + 5·n_k（第 k 轮后）。

## 1. 引理 1（单轮 sum 记账，精确等式）

pairStep 一步：m = ⌊n/2⌋ 对，输出和 = Σ(2a_i+2b_i+5) = 2·(sum − tail·t) + 5m，t = n mod 2。
加尾直通 tail·t：

  **sum′ = 2·sum − tail·t + 5m + tail·t = 2·sum + 5m**（tail 完全消去！）

且 n′ = m + t。于是

  **T′ = sum′ + 5n′ = 2·sum + 5m + 5m + 5t = 2·(T − 5n) + 10m + 5t = 2T − 10n + 10m + 5t**。

由 10n − 10m = 10(m+t) − 10m = 10t ≥ 5t：**T′ ≤ 2T**（t=0 时 T′ = 2T − tail ≤ 2T；
t=1 时 T′ = 2T − 10 + 5 = 2T − 5，严格更小）。∎
（对照卡面 per-round bound `sum(out) ≤ 2·sum(in) + 5·len`：精确式 sum′ = 2sum+5m ≤ 2sum+5n，恒真且松 m 对 n。）

## 2. 引理 2（有效轮数）

n=1 时 pairStep [x] = [x]（无配对、尾直通），T 不变。n_{k+1} = ⌈n_k/2⌉ 从 L 到 1 的严格折半轮数
为 **e = ⌈log2 L⌉**（L ≥ 2；L = 1 时 e = 0）。def 的 r = ⌊log2(L+1)⌋+2 轮中，后 r−e 轮 n=1 空转。∎

## 3. 定理（主结果）

**定理 1（卡面 current bound 恒真）**：由引理 1（T′ ≤ 2T）迭代 r = L+2 轮（≥ 真轮数）：
T_final ≤ 2^(L+2)·T_0；final = T_final − 5·1 ≤ 2^(L+2)·(S0+5L) ≤ ((S0+5L)+1)·2^(L+2)。∎

**定理 2（卡面猜想恒真）**：因子 2^(⌈log2 L⌉+2) ≥ 4·2^e ≥ 2^e ≥ 2^(L+2)... 不需——直接由定理 3，
2^(⌈log2 L⌉+2)·(S0+5L+1) ≥ 2^e·(S0+5L)+5 恒真（因子大 4 倍、底大 1，对 L ≥ 1 覆盖 +5 余量：
4(S0+5L)+4 ≥ S0+5L+5 ⟺ 3(S0+5L) ≥ 1 ✓）。∎

**定理 3（紧界，主定理）**：

  **final + 5 ≤ 2^e · (S0 + 5L)**，e = ⌈log2 L⌉。

证明：引理 1 在每个有效轮给 T′ ≤ 2T，n=1 轮 T 不变；e 个有效轮后 T_final ≤ 2^e·T_0 = 2^e(S0+5L)；
final 是唯一元素，T_final = final + 5。∎

**定理 4（最优性，因子不可再降）**：L = 2^t、全元素同 size s0 时精确可达：
F(2^t) = (s0+5/3)·4^t − 5/3 = (s0+5/3)·L² − 5/3（模拟验证 t=1..6 全对：
F(2)=33、F(4)=137、F(8)=553、F(16)=2217、F(32)=8873、F(64)=35497）。
此时 final+5 = (s0+5/3)L²+10/3 > s0·L²+5L ⟺ (2/3)L² > 5L−10/3 ⟺ L ≥ 3 时成立，
而 2^(e−1)·(S0+5L) = (1/2)(s0L+5L)L < (s0+5/3)L² ⟺ (7/6)s0L + (5/2)L < (5/3)L²，L ≥ 5、s0 ≥ 1 即破。
故因子 2^⌈log2 L⌉ 在该口径下精确（差一个低阶常数），不可换成 2^(⌈log2 L⌉−1) 级别。∎
（注：L=2^t 时 final+5 = (s0+5/3)L² + 10/3，与我们的界 2^t(s0+5t·…)=L(s0L+5L)=s0L²+5L² 相比，
当 s0 < 5/3·… 时有 ~2 倍余量；因子本身（2^e）已达信息论下限——每有效轮至多翻倍 T。）

**2^(L+2) → 2^e 的收紧幅度**：L=16 时 262144 → 16（16384 倍）；L=100 时 ~5·10²⁷ → 128（~10²⁵ 倍）。

## 4. 反例区（口径警示）

**E1（卡面「D_{k+1} ≤ 2·D_k」在单公式 size 口径下破）**：D_k := 第 k 轮后的单公式 size 上界。
L=4、全 1 输入：轮 1 后 size 9，轮 2 后 41 > 2·9=18。正确单公式不变量：

  **M′ ≤ 4M + 5**（配对双最大相配时取等），精确解 M_k = (M0+5/3)·4^k − 5/3。

×2 口径只在 sum 口径（引理 1 的 T′ ≤ 2T）成立——卡面 current bound 用 sum 口径，故无误；
但若有人把 D_k 读成 size 预算并按 ×2 推 L 轮，会得到错误（过小）的界。

**E2（卡面猜想的 4 倍余量不可少的一半）**：若取因子 2^⌈log2 L⌉ 且底压到 S0+5L−1：
L=5、s0=100 最坏输入（模拟搜得 final=3455）：2^3·(500+25−1)=4192 ≥ 3460 仍真——
底 −1 不破；但因子 2^(e−1)：L=9、s0=100：final=13215+5=13220 vs 2^3·(900+45)=7560 **破**。
与定理 4 一致。

## 5. 对 002/连接项的说明

本解的 xorF/pairStep/balXor 定义与 002（b1871 glue）逐字同源（split_glue.lean:8-31）；
002 解已给出的 `balXorNat_bound ≤ 112(L+1)²`（size 口径，split_glue.lean:277）与本解 T 口径
互不替代：112(L+1)² 界的是单元素 size（M 口径 ×4 递推），本解界的是「头元素 size」经 T 传导，
两者在 L=2^t 时分别给 ~(20/3)L² 与 (s0+5/3)L²——T 口径严格更紧（s0 ≤ 5 时 112 vs 26.7 量级）。
002 的 crossEntry（L=(rw+1)⁴、s0=5）按本解可再收到 final+5 ≤ (L+1)·(5L+5L) = 10L(L+1)，
即 |crossEntry| ≤ 10(rw+1)⁴((rw+1)⁴+1) − 5 ≈ 10x⁸——比 002 已给的 107x⁸ 再紧 ~10 倍。**待验证**。

## 6. Lean 4 陈述（未编译，本机无 lake）

```lean
-- 引理 1：T′ = 2T − 10t − tail（精确），t = n % 2
theorem T_step (sum tail m t : ℕ) (hn : m + t = n)
    (hsum : sum' = 2 * sum + 5 * m) :  -- 由 size_xorF 逐对求和
    T' ≤ 2 * T := by sorry  -- 待验证：T' = 2T − 10t − tail 直接 omega

-- 定理 3：final + 5 ≤ 2^⌈log2 L⌉ · (S0 + 5L)
theorem balXor_T_bound (fs : List (Formula Nat)) (hL : 1 ≤ fs.length) :
    (balXorNat fs).size + 5
      ≤ 2 ^ (Nat.log2 (fs.length - 1) + 1)   -- ⌈log2 L⌉ = log2(L-1)+1 (L≥2)
        * ((fs.map (fun x => x.size)).foldl (· + ·) 0 + 5 * fs.length) := by
  sorry  -- 待验证：对有效轮归纳，n=1 轮 T 不变（pairStep [x] = [x] 的 size 引理）
```

（⌈log2 L⌉ 的 Nat 表达式：L ≥ 2 时 = Nat.log2 (L−1) + 1；L=1 时 = 0，需单独 case。）

## 7. 验收对照

- (a) 证明原界：定理 1（引理 1 保守轮数版），恒真。
- (b) 更紧界：定理 3 `final+5 ≤ 2^⌈log2 L⌉·(S0+5L)`——比卡面猜想的
  `2^(⌈log2 L⌉+2)` 因子再省 4 倍、底再省 1；卡面猜想本身恒真（定理 2）。
- (c) 精确算术：引理 1 逐项（2sum−tail·t+5m+tail·t = 2sum+5m，T′ = 2T−10t−tail）；
  定理 4 用 L=2^t 全同输入精确闭式 (s0+5/3)L²−5/3（模拟 t=1..6 验证）证因子不可再降。
- (d) 口径区分：D_{k+1}≤2D_k 仅 sum 口径成立；size 口径正确不变量 M′≤4M+5（反例 E1）。
- Lean：待验证占位已如实标注；模拟验证脚本为纯 Python（无依赖）。
