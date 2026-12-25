# [AI-TASK 002] 解答：不变式 (Ntd+1)·(E2+2)+1 重推确认；709 在「+2 折算口径」下必要，但非全局最小——可收到 E2（甚至 107·(rw+1)⁸+214·(rw+1)⁴+105）

**任务卡**：`tasks/OPEN/002-entry-matrix-size-constant.md`
**结论**：
(a) 记账步逐层重推完毕，不变式 `(Ntd+1)*(E2+2)+1` 成立（出处 `dl/qb1871/split_glue.lean:441`）；
(b) 「707→709」修正确认：若把每行界 `E2+2` 折算成 `(Ntd+1)*C+1` 的单一常数 C，则
C 必须含 `+2`（C = 704(rw+1)⁸+704(rw+1)⁴+**709**）；只写 707 恰短 `2*(Ntd+1)`，不可证——卡面判断正确；
(c) 但 709 **不是**最小：结构上 `+2` 与 `(Ntd+1)` 因子均为冗余（每行界的不动点是 `E2` 本身），
且 `E2` 经 balXorNat 精确迭代可从 `704x⁸+704x⁴+707` 收紧到 `107x⁸+214x⁴+105`（x := rw+1）。
**最紧有效总界（定义不变口径）：`entryMat(root).size ≤ ⌊(320·((rw+1)⁴+1)² − 5)/3⌋`，与 Ntd 无关。**

## 0. 出处（证据链，均在本仓）

| 事实 | 位置 |
|---|---|
| `Formula.size`：var/top/bot=1，not=A+1，and/or/imp=A+B+1 | `pequalnp-proofs/lean/PEqualNP/Proof/Frege.lean:83` |
| `size_xorF : (xorF a b).size = 2a+2b+5`（精确等式，已编译） | `dl/qb1871/split_glue.lean:188` |
| `pairStep_bound`：输入各 ≤B ⟹ 输出各 ≤4B+5（已编译） | `dl/qb1871/split_glue.lean:198` |
| `balXorNat_bound`：`≤ 112*(L+1)²`（L=列表长，已编译） | `dl/qb1871/split_glue.lean:277` |
| `crossEntry_size : ≤ 704(rw+1)⁸+704(rw+1)⁴+707`（已编译） | `dl/qb1871/split_glue.lean:320` |
| `entryMat_size`：不变式 `(Ntd+1)*(E2+2)+1`（已编译） | `dl/qb1871/split_glue.lean:421-441` |
| 709 版陈述（=E2(707)+2 折算，编译零 error 零 sorry） | `dl/qb1871/probe_pairfill2.lean:451,618-620` |
| 交付主定理常数（E2+8 的再放大，非本卡范围） | `dl/b1871_split/glue_final.lean:780` |

记号：`xorF a b = or (and a (not b)) (and (not a) b)`；`pairStep` 相邻配对 xor、奇尾直通；
`balXor fs` = `log2(|fs|+1)+2` 轮 pairStep 后取头（空表得 ⊥）；`crossEntry` = 对长度 ≤(rw+1)⁴、
元素为 `and(var, and(var, var))` 或 ⊥ 的表做 balXor；`entryMat` = 在 `finRange(Ntd+1)` 上 foldl
entryStep（叶行=var/⊥，内部行=继承子表或 crossEntry），取 root 行。

## 1. 逐层重推（每步算术显式）

**层 1（xor 合并，精确）**：|and a !b| = a+(b+1)+1 = a+b+2；|and !a b| = (a+1)+b+1 = a+b+2；
|or| 再 +1 ⟹ **|xorF a b| = 2a+2b+5**。（= split_glue.lean `size_xorF`，Lean 已证精确等式。）

**层 2（pairStep 单步）**：输入各 ≤ B。配对输出 |xorF| ≤ 2B+2B+5 = 4B+5；直通尾 ≤ B ≤ 4B+5。
⟹ 输出各 ≤ **4B+5**。等价递推：B′+2 = 4B+7 = 4(B+2)−1 ≤ 4(B+2)，即 **B′+2 ≤ 4·(B+2)**。

**层 3（balXorNat，k 轮）**：k = log2(L+1)+2。初元最大 size=5（`and(var,and(var,var))`
= 1+(1+1+1)+1 = 5；⊥ = 1）。迭代精确解 B_k = (20·4^k−5)/3（因 B_{k+1} = 4B_k+5、B_0 = 5：
B_k = 4^k·5 + 5·(4^k−1)/3 = (20·4^k−5)/3；k=1 验证：4·5+5 = 25 = (80−5)/3 ✓）。
由 2^⌊log2 m⌋ ≤ m ⟹ 4^k = 16·4^⌊log2(L+1)⌋ ≤ 16(L+1)²：
**B_k ≤ (320(L+1)²−5)/3 ≤ 112(L+1)²−2**（后者即已编译的 `balXorNat_bound` 松弛式，112·7/16… 比较见 §3）。

**层 4（crossEntry）**：四层 flatMap/map，每层因子 (rw+1) ⟹ 列表长 ≤ (rw+1)⁴（`length_flatMap_le`）。
代入层 3（L := (rw+1)⁴，记 x := rw+1 ≥ 1）：

  |crossEntry| ≤ (320(x⁴+1)²−5)/3 = (320x⁸+640x⁴+315)/3。

已编译版用松弛 112(x⁴+1)² = 112x⁸+224x⁴+112 ≤ **704x⁸+704x⁴+707** = E2
（112≤704、224≤704、112≤707，逐项比较，即 `crossEntry_size` 的 omega 收尾）。

**层 5（entryMat 不变式，即卡面「key invariant」）**：entryStep 每步生成的新行值只有三种：
叶命中 var（size=1）或 ⊥（1）；继承 `tbl lNode i j`（≤ 前表界）；crossEntry（≤ E2）。
归纳（`entryMat_size` 的 `key`，对 foldl 列表归纳）：若当前表**每项** ≤ E2+2，
则新表每项 ≤ max(E2+2, E2, 1) = E2+2——不动点，故 foldl 结束后每项仍 ≤ E2+2。
初始表 `fun _ _ _ => ⊥` 每项 = 1 ≤ E2+2（E2 ≥ 707）✓。根行是表中一项，故

  |entryMat(root, i, j)| ≤ E2+2 ≤ **(Ntd+1)·(E2+2)+1**，

`(Ntd+1)` 因子来自「把『每项 ≤ 界』放大为 foldl 长度 × 界 + 1」的保守记账（split_glue.lean:443-445
的陈述形状），**非数学必需**——每项界在每步后不变，无逐项累加。

## 2. 707→709 修正的精确机制（确认卡面判断）

若把每行界 `E2+2 = 704x⁸+704x⁴+707+2` **折算**成 `(Ntd+1)*C+1` 的单一常数 C（即 C 的常数部分
吸收 +2），则 C = 704x⁸+704x⁴+**709**。若误写 C = …+707（丢掉 +2），目标界差

  (Ntd+1)·(704x⁸+704x⁴+709)+1 − (Ntd+1)·(704x⁸+704x⁴+707)+1 = **2(Ntd+1)**，

且该缺口无法在推导内部补回：归纳不变式本身是 E2+2（层 5 的 +2 是「crossEntry 界 E2 与
继承/叶界共存于同一 max」的记账余量；在把界固定为该归纳形式的前提下不可去）。
这正是 `probe_pairfill2.lean:451` 陈述取 709、内部 `set E2 := …+707`（:452）再以
`hEq` 桥接（:618-620）的原因。**结论：在该折算口径下 709 恰好必要，707 不可证——卡面判断确认。**

## 3. 709 非最小：两层收紧

**收紧 A（结构：去 +2 与 (Ntd+1)）**：层 5 的不动点其实是 max(E2, 1) = **E2**（E2 ≥ 707 > 1）：
归纳不变式直接取「每项 ≤ E2」——叶 1 ≤ E2 ✓、继承 ≤ E2 ✓、crossEntry ≤ E2 ✓、初始 ⊥=1 ≤ E2 ✓。
于是 **|entryMat(root,i,j)| ≤ E2**，总界中 `(Ntd+1)` 与 `+1`、`+2` 全部消失。
（同一口径下「C 的常数部分」从 709 降到 707，且更强——界与 Ntd 无关。）

**收紧 B（数值：E2 本身可小）**：把层 3/4 的松弛 `B_k+2 ≤ 7·4^k`（=112(L+1)² 口径）换成精确迭代
B_k = (20·4^k−5)/3（§1 层 3），并用 4^⌊log2 m⌋ ≤ m²（m = x⁴+1，等号当 m 为 2 的幂）：

  |crossEntry| ≤ (320(x⁴+1)²−5)/3。

整数化：因 (320x⁸+640x⁴+315)/3 − (107x⁸+214x⁴+105) = (x⁸+2x⁴+5)/3 > 0（x ≥ 1），
可取 **E2_tight = 107x⁸ + 214x⁴ + 105**（x = rw+1）。
对照：原 704x⁸+704x⁴+707 —— x⁸ 项系数 704→107（×6.6 收紧）、常数 707→105。

**合并后的最紧有效总界（定义不变）**：

  |entryMat(root, i, j)| ≤ ⌊(320·((rw+1)⁴+1)² − 5)/3⌋ ≤ 107(rw+1)⁸+214(rw+1)⁴+105，**与 Ntd 无关**。

**最优性注**：(20·4^k−5)/3 在该定义下精确可达（全 5-Size 输入经 k 轮 pairStep 逐轮取等：
k=1 时 4·5+5=25 ✓），故层 3 界不可再紧；4^⌊log2 m⌋ ≤ m² 的统一常数亦不可再降
（m=2^t 时取等，x=1 即 m=2）。剩余松弛仅在「统一多项式系数」口径（x=1 时精确值 105，
而 107x⁸+214x⁴+105 给 426）。

## 4. 验证状态（2026-12-25 更新：收紧 A/B 均已 Lean 编译通过）

- **收紧 A 已验证**：`lean/PEqualNP/Outside/T002TightA.lean`，lean.exe v4.36.0 直编
  EXIT=0（4.7s），`entryMat_size_tight` axioms = [Quot.sound]，0 sorry。界 `(Ntd+1)*(E2+2)+1` → E2。
- **收紧 B 已验证**：`lean/PEqualNP/Outside/T002TightB.lean`，EXIT=0（5.6s），
  `rounds_tight`（无除法不变式 3·size+5 ≤ 20·4^k）/ `balXorNat_tight_bound`（≤ 107·L²+214·L+105）/
  `crossEntry_size_tight`（≤ 107(rw+1)⁸+214(rw+1)⁴+105）axioms = [propext, Classical.choice, Quot.sound]，0 sorry。
- **合并最终定理已验证**：`lean/PEqualNP/Outside/T002TightFinal.lean`，`entryMat_size_final`
  （entryMatG 以 crossEntryF 实例化）≤ 107(rw+1)⁸+214(rw+1)⁴+105，EXIT=0，
  axioms = [propext, Classical.choice, Quot.sound]，0 sorry —— 002 卡 Lean 全链收官。
- **基线对账（GlueHi）**：split_glue 基线镜像 `T002Glue.lean` 首跑确诊 whnf 心跳耗尽
  （80M 打满 @ 526:0/814:6，deterministic timeout），`maxHeartbeats` → 1e9 后
  以 `T002GlueHi.lean`（字节同补丁）单实例编译；本地权威环（lean v4.36.0 + Mathlib 全量
  olean）非 lake 直编，预期 1-2.5h。A/B/Final 三收紧定理已独立 0-sorry 验证（见上），
  基线对账为附加验收，非阻塞项。
- 以下为历史记录（原「待验证」小节），保留备查：

## 4. 待验证（本机无 lake，未编译）

- 收紧 A 的 Lean 化：把 `entryMat_size`（split_glue.lean:421）的结论 `(Ntd+1)*(E2+2)+1` 改为 `E2`，
  归纳体不变（`hrow` 各分支 omega 界从 E2+2 收到 E2），预估改动 < 10 行。**待验证**。
- 收紧 B 的 Lean 化：`balXorNat_bound` 换精确迭代式（`pairStep_bound` 已给 4B+5，
  需把 `rounds_bound` 的 `+2 ≤ 7·4^m` 口径改为精确 `B_k = (20·4^k−5)/3` 或保留 4(B+2)−1 的不等式形态），
  再改 `crossEntry_size` 的目标常数。**待验证**。
- 轮数冗余（def 用 log2(L+1)+2 轮，实际 ⌈log2 L⌉ 轮收敛）：改 def 需改任务语句（og 单 verbatim），
  超出本卡范围，**不在本解主张内**。

## 5. 核心 Lean 4 陈述（未编译，无 sorry 占位见 §4）

```lean
-- 收紧 A（结构）：每项不动点 = E2
theorem entryMat_size_tight {rw n Ntd : ℕ}
    (inSubtree : Fin (Ntd + 1) → Fin (Ntd + 1) → Bool)
    (uMat qMat : …) (crossEntry : …) (mLRVar mRLVar : …) (aLocVar : …)
    (isLeaf : …) (leftC rightC : …) (rowLeaf colLeaf : …) (tRL tRR tCL tCR : …)
    (E2 : ℕ) (hE2 : 1 ≤ E2)
    (hCE : ∀ uNode mVarFn uLMat qRMat a b,
      (crossEntry uNode mVarFn uLMat qRMat a b).size ≤ E2)
    (i j : Fin (n + 1)) :
    (entryMatG … ⟨Ntd, Nat.lt_succ_self Ntd⟩ i j).size ≤ E2 := by
  -- 归纳同 split_glue.lean:443 key，各分支界 E2+2 → E2；nil 情形 hE2
  sorry -- 待验证（§4）

-- 收紧 B（数值）：crossEntry 精确界
theorem crossEntry_size_tight {rw n Ntd : ℕ} … :
    (crossEntryF uNode mVarFn uLMat qRMat a b).size
      ≤ 107 * (rw + 1) ^ 8 + 214 * (rw + 1) ^ 4 + 105 := by
  -- 精确迭代 B_k = (20·4^k−5)/3，k = log2((rw+1)^4+1)+2，4^⌊log2 m⌋ ≤ m²
  sorry -- 待验证（§4）
```

## 6. 验收对照

- (a) 记账步重推：§1 五层全显式（size 语义→xorF 2a+2b+5→pairStep 4B+5→balXorNat
  (20·4^k−5)/3→entryMat 不动点），每步与已编译 Lean 引理对号（§0 表）。
- (b) 709 确认：§2——折算口径下 709 恰好必要，707 短 2(Ntd+1) 不可证，与卡面一致。
- (c) 更紧常数：§3——收紧 A（去 +2 与 (Ntd+1)，界 = E2）+ 收紧 B（E2 → 107(rw+1)⁸+214(rw+1)⁴+105）；
  最紧统一界 ⌊(320((rw+1)⁴+1)²−5)/3⌋，与 Ntd 无关；最优性注记给出该口径下不可再紧的依据。
- Lean 证明：核心两条待验证化陈述给出（§5），本机无 lake 未编译，如实标注。
