# 001-xor-fold.lean 编译验证记录（2026-12-25）

- 命令（cwd=仓库根 `J:\p=np\pequalnp-proofs`）：
  `J:\p=np\elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe tasks\solutions\001-xor-fold.lean`
- 结果：**EXIT=0**（ExitCode 直读），零 error 零 sorry
- axioms：step_sum / corollaries / exact_bound 均为 [propext, Quot.sound]
- 修改：+`notation "ℕ" => Nat`（core 兼容行）；[a] 分支删多余 `; omega`（simp 已闭）
- 过程：首跑 2 处 synthInstanceFailed（ℕ 记号）→ 修；次跑 1 处 no goals → 修；三跑 EXIT=0
- 注：他会话独立在 task/001-xor-fold 分支做过 c43c50「real compile fix」，两路结论一致