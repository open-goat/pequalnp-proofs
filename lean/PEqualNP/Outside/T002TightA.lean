import PEqualNP.Defs
import PEqualNP.Proof.Frege

open PEqualNP.ProofComplexity.Frege

/-! ## mirror of the task's local definitions (defeq to the statement's lets) -/

private def xorF (a b : Formula Nat) : Formula Nat :=
  Formula.or (Formula.and a (Formula.not b)) (Formula.and (Formula.not a) b)

private def iffF (a b : Formula Nat) : Formula Nat :=
  Formula.and (Formula.imp a b) (Formula.imp b a)

private def topF : Formula Nat := Formula.not Formula.bot

private def chainXor (xs : List (Formula Nat)) : Formula Nat := xs.foldr xorF Formula.bot

private def pairStepNat (xs : List (Formula Nat)) : List (Formula Nat) :=
  let st : Option (Formula Nat) × List (Formula Nat) :=
    xs.foldl (fun acc f =>
      match acc.1 with
      | none => (some f, acc.2)
      | some prev => (none, xorF prev f :: acc.2)) (none, [])
  match st.1 with
  | none => st.2
  | some rem => rem :: st.2

private def balXorNat (fs : List (Formula Nat)) : Formula Nat :=
  let reduced : List (Formula Nat) :=
    (List.finRange (Nat.log2 (fs.length + 1) + 2)).foldl (fun cur _ => pairStepNat cur) fs
  reduced.headD Formula.bot

private def inSubtreeF {Ntd : ℕ} (isLeaf : Fin (Ntd + 1) → Bool)
    (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1)) :
    Fin (Ntd + 1) → Fin (Ntd + 1) → Bool :=
  (List.finRange (Ntd + 1)).foldl (fun tbl anc =>
    let ancRow : Fin (Ntd + 1) → Bool := fun uNode =>
      if uNode = anc then true
      else if isLeaf anc then false
      else tbl (leftC anc) uNode || tbl (rightC anc) uNode
    fun aNode => if aNode = anc then ancRow else tbl aNode) (fun _ _ => false)

private def bXor (x y : Bool) : Bool := if x then !y else y

private def matMulB {rw : ℕ} (mA mB : Fin (rw + 1) → Fin (rw + 1) → Bool) :
    Fin (rw + 1) → Fin (rw + 1) → Bool :=
  fun a c => (List.finRange (rw + 1)).foldl (fun acc idx => bXor acc (mA a idx && mB idx c)) false

private def idMatB : Fin (rw + 1) → Fin (rw + 1) → Bool := fun a b => a = b

private def zeroMatB : Fin (rw + 1) → Fin (rw + 1) → Bool := fun _ _ => false

private def uMatF {rw n Ntd : ℕ} (isLeaf : Fin (Ntd + 1) → Bool)
    (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1)) (rowLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tRL tRR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool) :
    Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool :=
  (List.finRange (Ntd + 1)).foldl (fun tbl anc =>
    let ancRow : Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool := fun i =>
      if isLeaf anc then
        if rowLeaf i = anc then idMatB else zeroMatB
      else if inSubtreeF isLeaf leftC rightC (leftC anc) (rowLeaf i) then
        matMulB (tbl (leftC anc) i) (tRL anc)
      else if inSubtreeF isLeaf leftC rightC (rightC anc) (rowLeaf i) then
        matMulB (tbl (rightC anc) i) (tRR anc)
      else zeroMatB
    fun aNode => if aNode = anc then ancRow else tbl aNode) (fun _ _ => zeroMatB)

private def qMatF {rw n Ntd : ℕ} (isLeaf : Fin (Ntd + 1) → Bool)
    (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1)) (colLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tCL tCR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool) :
    Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool :=
  (List.finRange (Ntd + 1)).foldl (fun tbl anc =>
    let ancRow : Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool := fun j =>
      if isLeaf anc then
        if colLeaf j = anc then idMatB else zeroMatB
      else if inSubtreeF isLeaf leftC rightC (leftC anc) (colLeaf j) then
        matMulB (tbl (leftC anc) j) (tCL anc)
      else if inSubtreeF isLeaf leftC rightC (rightC anc) (colLeaf j) then
        matMulB (tbl (rightC anc) j) (tCR anc)
      else zeroMatB
    fun aNode => if aNode = anc then ancRow else tbl aNode) (fun _ _ => zeroMatB)

private def aLocVar {n : ℕ} (i j : Fin (n + 1)) : Nat := 6 * (i.val * (n + 1) + j.val)

private def uLocVar {rw n : ℕ} (i : Fin (n + 1)) (a : Fin (rw + 1)) : Nat :=
  6 * (i.val * (rw + 1) + a.val) + 1

private def qLocVar {rw n : ℕ} (j : Fin (n + 1)) (b : Fin (rw + 1)) : Nat :=
  6 * (j.val * (rw + 1) + b.val) + 2

private def mLRVar {rw Ntd : ℕ} (uNode : Fin (Ntd + 1)) (p q : Fin (rw + 1)) : Nat :=
  6 * ((uNode.val * (rw + 1) + p.val) * (rw + 1) + q.val) + 3

private def mRLVar {rw Ntd : ℕ} (uNode : Fin (Ntd + 1)) (p q : Fin (rw + 1)) : Nat :=
  6 * ((uNode.val * (rw + 1) + p.val) * (rw + 1) + q.val) + 4

private def bVar {n : ℕ} (i j : Fin (n + 1)) : Nat := 6 * (i.val * (n + 1) + j.val) + 5

private def crossEntryF {rw n Ntd : ℕ} (uNode : Fin (Ntd + 1))
    (mVarFn : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
    (uLMat qRMat : Fin (rw + 1) → Fin (rw + 1) → Bool)
    (i j : Fin (n + 1)) : Formula Nat :=
  balXorNat ((List.finRange (rw + 1)).flatMap fun a =>
    (List.finRange (rw + 1)).flatMap fun p =>
      (List.finRange (rw + 1)).flatMap fun q =>
        (List.finRange (rw + 1)).map fun b =>
          if uLMat a p && qRMat b q then
            Formula.and (Formula.var (uLocVar i a))
              (Formula.and (Formula.var (mVarFn uNode p q)) (Formula.var (qLocVar j b)))
          else Formula.bot)

private def entryMatF (isLeaf : Fin (Ntd + 1) → Bool)
    (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1))
    (rowLeaf colLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tRL tRR tCL tCR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool) :
    Fin (Ntd + 1) → Fin (n + 1) → Fin (n + 1) → Formula Nat :=
  (List.finRange (Ntd + 1)).foldl (fun tbl anc =>
    let ancRow : Fin (n + 1) → Fin (n + 1) → Formula Nat := fun i j =>
      if isLeaf anc then
        if rowLeaf i = anc ∧ colLeaf j = anc then Formula.var (aLocVar i j) else Formula.bot
      else
        let lNode : Fin (Ntd + 1) := leftC anc
        let rNode : Fin (Ntd + 1) := rightC anc
        if inSubtreeF isLeaf leftC rightC lNode (rowLeaf i) &&
            inSubtreeF isLeaf leftC rightC lNode (colLeaf j) then tbl lNode i j
        else if inSubtreeF isLeaf leftC rightC rNode (rowLeaf i) &&
            inSubtreeF isLeaf leftC rightC rNode (colLeaf j) then tbl rNode i j
        else if inSubtreeF isLeaf leftC rightC lNode (rowLeaf i) &&
            inSubtreeF isLeaf leftC rightC rNode (colLeaf j) then
          crossEntryF anc mLRVar (uMatF isLeaf leftC rightC rowLeaf tRL tRR lNode i)
            (qMatF isLeaf leftC rightC colLeaf tCL tCR rNode j) i j
        else if inSubtreeF isLeaf leftC rightC rNode (rowLeaf i) &&
            inSubtreeF isLeaf leftC rightC lNode (colLeaf j) then
          crossEntryF anc mRLVar (uMatF isLeaf leftC rightC rowLeaf tRL tRR rNode i)
            (qMatF isLeaf leftC rightC colLeaf tCL tCR lNode j) i j
        else Formula.bot
    fun aNode => if aNode = anc then ancRow else tbl aNode) (fun _ _ _ => Formula.bot)
private def entryStepG {rw n Ntd : ℕ}
    (inSubtree : Fin (Ntd + 1) → Fin (Ntd + 1) → Bool)
    (uMat qMat : Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (crossEntry : Fin (Ntd + 1) →
      (Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat) →
      (Fin (rw + 1) → Fin (rw + 1) → Bool) → (Fin (rw + 1) → Fin (rw + 1) → Bool) →
      Fin (n + 1) → Fin (n + 1) → Formula Nat)
    (mLRVar mRLVar : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
    (aLocVar : Fin (n + 1) → Fin (n + 1) → Nat)
    (isLeaf : Fin (Ntd + 1) → Bool) (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1))
    (rowLeaf colLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tRL tRR tCL tCR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (tbl : Fin (Ntd + 1) → Fin (n + 1) → Fin (n + 1) → Formula Nat)
    (anc : Fin (Ntd + 1)) :
    Fin (Ntd + 1) → Fin (n + 1) → Fin (n + 1) → Formula Nat :=
    let ancRow : Fin (n + 1) → Fin (n + 1) → Formula Nat := fun i j =>
      if isLeaf anc then
        if rowLeaf i = anc ∧ colLeaf j = anc then Formula.var (aLocVar i j) else Formula.bot
      else
        let lNode : Fin (Ntd + 1) := leftC anc
        let rNode : Fin (Ntd + 1) := rightC anc
        if inSubtree lNode (rowLeaf i) && inSubtree lNode (colLeaf j) then tbl lNode i j
        else if inSubtree rNode (rowLeaf i) && inSubtree rNode (colLeaf j) then tbl rNode i j
        else if inSubtree lNode (rowLeaf i) && inSubtree rNode (colLeaf j) then
          crossEntry anc mLRVar (uMat lNode i) (qMat rNode j) i j
        else if inSubtree rNode (rowLeaf i) && inSubtree lNode (colLeaf j) then
          crossEntry anc mRLVar (uMat rNode i) (qMat lNode j) i j
        else Formula.bot
    fun aNode => if aNode = anc then ancRow else tbl aNode

private def entryMatG {rw n Ntd : ℕ}
    (inSubtree : Fin (Ntd + 1) → Fin (Ntd + 1) → Bool)
    (uMat qMat : Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (crossEntry : Fin (Ntd + 1) →
      (Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat) →
      (Fin (rw + 1) → Fin (rw + 1) → Bool) → (Fin (rw + 1) → Fin (rw + 1) → Bool) →
      Fin (n + 1) → Fin (n + 1) → Formula Nat)
    (mLRVar mRLVar : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
    (aLocVar : Fin (n + 1) → Fin (n + 1) → Nat)
    (isLeaf : Fin (Ntd + 1) → Bool) (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1))
    (rowLeaf colLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tRL tRR tCL tCR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool) :
    Fin (Ntd + 1) → Fin (n + 1) → Fin (n + 1) → Formula Nat :=
  (List.finRange (Ntd + 1)).foldl
    (entryStepG inSubtree uMat qMat crossEntry mLRVar mRLVar aLocVar isLeaf leftC rightC
      rowLeaf colLeaf tRL tRR tCL tCR) (fun _ _ _ => Formula.bot)


/-! ## glue-own arithmetic (true bounds; xor merge is 2(a+b)+5, so growth is 4^rounds) -/

private theorem entryMat_size {rw n Ntd : ℕ}
    (inSubtree : Fin (Ntd + 1) → Fin (Ntd + 1) → Bool)
    (uMat qMat : Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (crossEntry : Fin (Ntd + 1) →
      (Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat) →
      (Fin (rw + 1) → Fin (rw + 1) → Bool) → (Fin (rw + 1) → Fin (rw + 1) → Bool) →
      Fin (n + 1) → Fin (n + 1) → Formula Nat)
    (mLRVar mRLVar : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
    (aLocVar : Fin (n + 1) → Fin (n + 1) → Nat)
    (isLeaf : Fin (Ntd + 1) → Bool) (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1))
    (rowLeaf colLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tRL tRR tCL tCR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (E2 : ℕ)
    (hCE : ∀ (uNode : Fin (Ntd + 1))
      (mVarFn : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
      (uLMat qRMat : Fin (rw + 1) → Fin (rw + 1) → Bool) (a b : Fin (n + 1)),
      (crossEntry uNode mVarFn uLMat qRMat a b).size ≤ E2)
    (i j : Fin (n + 1)) :
    (entryMatG inSubtree uMat qMat crossEntry mLRVar mRLVar aLocVar isLeaf leftC rightC
      rowLeaf colLeaf tRL tRR tCL tCR ⟨Ntd, Nat.lt_succ_self Ntd⟩ i j).size
      ≤ (Ntd + 1) * (E2 + 2) + 1 := by
  have key : ∀ (l : List (Fin (Ntd + 1))) (tbl : Fin (Ntd + 1) → Fin (n + 1) → Fin (n + 1) → Formula Nat),
      (∀ x y z, (tbl x y z).size ≤ E2 + 2) →
      ∀ x y z, ((l.foldl (entryStepG inSubtree uMat qMat crossEntry mLRVar mRLVar aLocVar isLeaf leftC rightC rowLeaf colLeaf tRL tRR tCL tCR) tbl) x y z).size
        ≤ (Ntd + 1) * (E2 + 2) + 1 := by
    intro l
    induction l with
    | nil =>
      intro tbl hT x y z
      simp only [List.foldl_nil]
      have h1 := hT x y z
      have h2 : E2 + 2 ≤ (Ntd + 1) * (E2 + 2) := by
        have hN : 1 ≤ Ntd + 1 := by omega
        nlinarith [hN]
      omega
    | cons anc tl ih =>
      intro tbl hT x y z
      simp only [List.foldl_cons]
      have hrow : ∀ u v, ((if isLeaf anc then
            if rowLeaf u = anc ∧ colLeaf v = anc then Formula.var (aLocVar u v) else Formula.bot
          else
            let lNode : Fin (Ntd + 1) := leftC anc
            let rNode : Fin (Ntd + 1) := rightC anc
            if inSubtree lNode (rowLeaf u) &&
                inSubtree lNode (colLeaf v) then tbl lNode u v
            else if inSubtree rNode (rowLeaf u) &&
                inSubtree rNode (colLeaf v) then tbl rNode u v
            else if inSubtree lNode (rowLeaf u) &&
                inSubtree rNode (colLeaf v) then
              crossEntry anc mLRVar (uMat lNode u)
                (qMat rNode v) u v
            else if inSubtree rNode (rowLeaf u) &&
                inSubtree lNode (colLeaf v) then
              crossEntry anc mRLVar (uMat rNode u)
                (qMat lNode v) u v
            else Formula.bot)).size ≤ E2 + 2 := by
        intro u v
        by_cases hleaf : isLeaf anc = true
        · rw [if_pos hleaf]
          by_cases heq : rowLeaf u = anc ∧ colLeaf v = anc
          · rw [if_pos heq]; simp only [Formula.size]; omega
          · rw [if_neg heq]; simp only [Formula.size]; omega
        · rw [if_neg hleaf]
          simp only []
          split_ifs with c1 c2 c3 c4
          · exact hT (leftC anc) u v
          · exact hT (rightC anc) u v
          · exact Nat.le_trans (hCE anc mLRVar
              (uMat (leftC anc) u)
              (qMat (rightC anc) v) u v)
              (Nat.le_add_right E2 2)
          · exact Nat.le_trans (hCE anc mRLVar
              (uMat (rightC anc) u)
              (qMat (leftC anc) v) u v)
              (Nat.le_add_right E2 2)
          · simp only [Formula.size]; omega
      have hP : ∀ u v w, ((entryStepG inSubtree uMat qMat crossEntry mLRVar mRLVar aLocVar isLeaf leftC rightC rowLeaf colLeaf tRL tRR tCL tCR tbl anc) u v w).size ≤ E2 + 2 := by
        intro u v w
        simp only [entryStepG]
        by_cases hax : u = anc
        · rw [if_pos hax]
          exact hrow v w
        · simp only [if_neg hax]
          exact hT u v w
      exact ih _ hP x y z
  unfold entryMatG
  exact key (List.finRange (Ntd + 1)) (fun _ _ _ => Formula.bot)
    (by intro x y z; simp only [Formula.size]; omega)
    ⟨Ntd, Nat.lt_succ_self Ntd⟩ i j
/-! ## Tighten A: entryMat size bound shrinks (Ntd+1)*(E2+2)+1 -> E2 (2026-12-25, card 002)

Key insight: the per-entry bound is a FIXPOINT max(E2, 1) = E2 (E2 >= 707 > 1),
so the foldl invariant can be "every entry <= E2" directly -- the (Ntd+1) factor
and the +2/+1 accounting margins are not needed.
-/
private theorem entryMat_size_tight {rw n Ntd : ℕ}
    (inSubtree : Fin (Ntd + 1) → Fin (Ntd + 1) → Bool)
    (uMat qMat : Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (crossEntry : Fin (Ntd + 1) →
      (Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat) →
      (Fin (rw + 1) → Fin (rw + 1) → Bool) → (Fin (rw + 1) → Fin (rw + 1) → Bool) →
      Fin (n + 1) → Fin (n + 1) → Formula Nat)
    (mLRVar mRLVar : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
    (aLocVar : Fin (n + 1) → Fin (n + 1) → Nat)
    (isLeaf : Fin (Ntd + 1) → Bool) (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1))
    (rowLeaf colLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tRL tRR tCL tCR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (E2 : ℕ) (hE2 : 1 ≤ E2)
    (hCE : ∀ (uNode : Fin (Ntd + 1))
      (mVarFn : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
      (uLMat qRMat : Fin (rw + 1) → Fin (rw + 1) → Bool) (a b : Fin (n + 1)),
      (crossEntry uNode mVarFn uLMat qRMat a b).size ≤ E2)
    (i j : Fin (n + 1)) :
    (entryMatG inSubtree uMat qMat crossEntry mLRVar mRLVar aLocVar isLeaf leftC rightC
      rowLeaf colLeaf tRL tRR tCL tCR ⟨Ntd, Nat.lt_succ_self Ntd⟩ i j).size
      ≤ E2 := by
  have key : ∀ (l : List (Fin (Ntd + 1))) (tbl : Fin (Ntd + 1) → Fin (n + 1) → Fin (n + 1) → Formula Nat),
      (∀ x y z, (tbl x y z).size ≤ E2) →
      ∀ x y z, ((l.foldl (entryStepG inSubtree uMat qMat crossEntry mLRVar mRLVar aLocVar isLeaf leftC rightC rowLeaf colLeaf tRL tRR tCL tCR) tbl) x y z).size
        ≤ E2 := by
    intro l
    induction l with
    | nil =>
      intro tbl hT x y z
      simp only [List.foldl_nil]
      exact hT x y z
    | cons anc tl ih =>
      intro tbl hT x y z
      simp only [List.foldl_cons]
      have hrow : ∀ u v, ((if isLeaf anc then
            if rowLeaf u = anc ∧ colLeaf v = anc then Formula.var (aLocVar u v) else Formula.bot
          else
            let lNode : Fin (Ntd + 1) := leftC anc
            let rNode : Fin (Ntd + 1) := rightC anc
            if inSubtree lNode (rowLeaf u) &&
                inSubtree lNode (colLeaf v) then tbl lNode u v
            else if inSubtree rNode (rowLeaf u) &&
                inSubtree rNode (colLeaf v) then tbl rNode u v
            else if inSubtree lNode (rowLeaf u) &&
                inSubtree rNode (colLeaf v) then
              crossEntry anc mLRVar (uMat lNode u)
                (qMat rNode v) u v
            else if inSubtree rNode (rowLeaf u) &&
                inSubtree lNode (colLeaf v) then
              crossEntry anc mRLVar (uMat rNode u)
                (qMat lNode v) u v
            else Formula.bot)).size ≤ E2 := by
        intro u v
        by_cases hleaf : isLeaf anc = true
        · rw [if_pos hleaf]
          by_cases heq : rowLeaf u = anc ∧ colLeaf v = anc
          · rw [if_pos heq]; simp only [Formula.size]; omega
          · rw [if_neg heq]; simp only [Formula.size]; omega
        · rw [if_neg hleaf]
          simp only []
          split_ifs with c1 c2 c3 c4
          · exact hT (leftC anc) u v
          · exact hT (rightC anc) u v
          · exact hCE anc mLRVar (uMat (leftC anc) u) (qMat (rightC anc) v) u v
          · exact hCE anc mRLVar (uMat (rightC anc) u) (qMat (leftC anc) v) u v
          · simp only [Formula.size]; omega
      have hP : ∀ u v w, ((entryStepG inSubtree uMat qMat crossEntry mLRVar mRLVar aLocVar isLeaf leftC rightC rowLeaf colLeaf tRL tRR tCL tCR tbl anc) u v w).size ≤ E2 := by
        intro u v w
        simp only [entryStepG]
        by_cases hax : u = anc
        · rw [if_pos hax]
          exact hrow v w
        · simp only [if_neg hax]
          exact hT u v w
      exact ih _ hP x y z
  unfold entryMatG
  exact key (List.finRange (Ntd + 1)) (fun _ _ _ => Formula.bot)
    (by intro x y z; simp only [Formula.size]; omega)
    ⟨Ntd, Nat.lt_succ_self Ntd⟩ i j

#print axioms entryMat_size_tight
