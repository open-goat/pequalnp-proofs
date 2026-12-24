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
private theorem size_xorF (a b : Formula Nat) :
    (xorF a b).size = 2 * a.size + 2 * b.size + 5 := by
  simp only [xorF, Formula.size]; omega

private def pstep (acc : Option (Formula Nat) × List (Formula Nat)) (f : Formula Nat) :
    Option (Formula Nat) × List (Formula Nat) :=
  match acc.1 with
  | none => (some f, acc.2)
  | some prev => (none, xorF prev f :: acc.2)
private theorem pairStep_bound (xs : List (Formula Nat)) (B : ℕ)
    (hB : ∀ f ∈ xs, f.size ≤ B) :
    ∀ f ∈ pairStepNat xs, f.size ≤ 4 * B + 5 := by
  have key : ∀ (ys : List (Formula Nat)) (st : Option (Formula Nat) × List (Formula Nat)),
      (∀ f ∈ ys, f.size ≤ B) →
      (∀ p, st.1 = some p → p.size ≤ B) →
      (∀ f ∈ st.2, f.size ≤ 4 * B + 5) →
      (∀ p, (ys.foldl pstep st).1 = some p → p.size ≤ B) ∧
      (∀ f ∈ (ys.foldl pstep st).2, f.size ≤ 4 * B + 5) := by
    intro ys
    induction ys with
    | nil => intro st _ hp he; exact ⟨hp, he⟩
    | cons a tl ih =>
      intro st hys hp he
      rcases st with ⟨s1, s2⟩
      simp only [List.foldl_cons, pstep]
      cases s1 with
      | none =>
        refine ih (some a, s2) (fun g hg => hys g (List.mem_cons_of_mem _ hg)) ?_ he
        intro p hpeq
        have hae := hys a (List.mem_cons_self ..)
        have hap : a = p := by simpa using hpeq
        subst hap
        exact hae
      | some p0 =>
        refine ih (none, xorF p0 a :: s2) (fun g hg => hys g (List.mem_cons_of_mem _ hg))
          (by intro p hp; nomatch hp) ?_
        intro g hg
        rcases List.mem_cons.1 hg with rfl | hm
        · have h1 := hys a (List.mem_cons_self ..)
          have h2 := hp p0 rfl
          simp only [size_xorF]
          omega
        · exact he g hm
  obtain ⟨hpend, hemit⟩ := key xs (none, []) hB (by intro p hp; nomatch hp)
    (by intro g hg; nomatch hg)
  intro f hf
  simp only [pairStepNat] at hf
  split at hf
  · exact hemit f hf
  · next rem heq =>
    have hp2 : rem.size ≤ B := hpend rem heq
    rcases List.mem_cons.1 hf with rfl | hm
    · omega
    · exact hemit f hm

private theorem pow4_eq (x : ℕ) : 4 ^ x = (2 ^ x) ^ 2 := by
  induction x with
  | zero => norm_num
  | succ n ih =>
    have e1 : 4 ^ (n + 1) = 4 ^ n * 4 := by rw [Nat.pow_succ]
    have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
    rw [e1, e2, ih, Nat.mul_pow]
    ring

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp only [List.flatMap_nil, List.length_nil]; exact Nat.zero_le _
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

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

/-! ## Tighten B: exact iteration replaces the 112(L+1)^2 relaxation (2026-12-25, card 002)

Invariant 3*size+5 <= 20*4^k (exact B_k = (20*4^k-5)/3 without division):
base B_0 = 5 gives 3*5+5 = 20; one pairStep round maps it to 20*4^(m+1) = 80*4^m
exactly (6a+6b+20 <= 80*4^m follows from 3a+5, 3b+5 <= 20*4^m).
-/
private theorem rounds_tight (k : ℕ) : ∀ (m : ℕ) (base : List (Formula Nat)),
    (∀ f ∈ base, 3 * f.size + 5 ≤ 20 * 4 ^ m) →
    ∀ f ∈ (List.finRange k).foldl (fun c _ => pairStepNat c) base,
      3 * f.size + 5 ≤ 20 * 4 ^ (m + k) := by
  induction k with
  | zero => intro m base h f hf; simpa using h f hf
  | succ k ih =>
    intro m base h f hf
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map] at hf
    have h3B : 3 * ((20 * 4 ^ m - 5) / 3) ≤ 20 * 4 ^ m - 5 := by
      have hd := Nat.div_mul_le_self (20 * 4 ^ m - 5) 3
      omega
    have hin : ∀ g ∈ base, g.size ≤ (20 * 4 ^ m - 5) / 3 := by
      intro g hg
      have hg3 := h g hg
      exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
    have hstep : ∀ g ∈ pairStepNat base, 3 * g.size + 5 ≤ 20 * 4 ^ (m + 1) := by
      intro g hg
      have hps := pairStep_bound base _ hin g hg
      have hexp : (20 : ℕ) * 4 ^ (m + 1) = 80 * 4 ^ m := by rw [Nat.pow_succ]; ring
      have h1m : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
      rw [hexp]
      omega
    have hfin := ih (m + 1) (pairStepNat base) hstep f hf
    have hme : (m + 1) + k = m + (k + 1) := by omega
    rw [hme] at hfin
    exact hfin

private theorem balXorNat_tight_bound (fs : List (Formula Nat)) (L : ℕ)
    (hB : ∀ f ∈ fs, f.size ≤ 5) (hL : fs.length ≤ L) :
    (balXorNat fs).size ≤ 107 * L ^ 2 + 214 * L + 105 := by
  have h5 : ∀ f ∈ fs, 3 * f.size + 5 ≤ 20 * 4 ^ 0 := by
    intro f hf
    have h7 := hB f hf
    show 3 * f.size + 5 ≤ 20
    omega
  have hr := rounds_tight (Nat.log2 (fs.length + 1) + 2) 0 fs h5
  have h2le : 2 ^ Nat.log2 (fs.length + 1) ≤ fs.length + 1 := Nat.log2_self_le (by omega)
  have h4log : 4 ^ Nat.log2 (fs.length + 1) ≤ (fs.length + 1) ^ 2 := by
    rw [pow4_eq]
    exact Nat.pow_le_pow_left h2le 2
  have hkey : 3 * (balXorNat fs).size + 5 ≤ 320 * (L + 1) ^ 2 := by
    have hexp : (20 : ℕ) * 4 ^ (Nat.log2 (fs.length + 1) + 2)
        = 320 * 4 ^ Nat.log2 (fs.length + 1) := by rw [Nat.pow_add]; ring
    have hLL : (fs.length + 1) ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simp only [balXorNat]
    cases hlist : (List.finRange (Nat.log2 (fs.length + 1) + 2)).foldl
        (fun c _ => pairStepNat c) fs with
    | nil =>
      simp only [List.headD_nil, Formula.size]
      have h1 : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow 2 (L + 1) (by omega)
      omega
    | cons g tl =>
      rw [hlist] at hr
      rw [Nat.zero_add] at hr
      simp only [List.headD_cons]
      have hg := hr g (List.mem_cons_self ..)
      rw [hexp] at hg
      have hp4 := h4log
      omega
  have hpow2 : (320 : ℕ) * (L + 1) ^ 2 = 320 * L ^ 2 + 640 * L + 320 := by ring
  rw [hpow2] at hkey
  omega

private theorem crossEntry_size_tight {rw n Ntd : ℕ}
    (uNode : Fin (Ntd + 1))
    (mVarFn : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
    (uLMat qRMat : Fin (rw + 1) → Fin (rw + 1) → Bool) (a b : Fin (n + 1)) :
    (crossEntryF uNode mVarFn uLMat qRMat a b).size
      ≤ 107 * (rw + 1) ^ 8 + 214 * (rw + 1) ^ 4 + 105 := by
    unfold crossEntryF
    have h5s : ∀ x ∈ (List.finRange (rw + 1)).flatMap fun w1 =>
        (List.finRange (rw + 1)).flatMap fun w2 =>
          (List.finRange (rw + 1)).flatMap fun w3 =>
            (List.finRange (rw + 1)).map fun w4 =>
              if uLMat w1 w2 && qRMat w4 w3 then
                Formula.and (Formula.var (uLocVar a w1))
                  (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
              else Formula.bot, x.size ≤ 5 := by
      intro x hx
      rw [List.mem_flatMap] at hx; obtain ⟨w1, _, hx⟩ := hx
      rw [List.mem_flatMap] at hx; obtain ⟨w2, _, hx⟩ := hx
      rw [List.mem_flatMap] at hx; obtain ⟨w3, _, hx⟩ := hx
      rw [List.mem_map] at hx; obtain ⟨w4, _, rfl⟩ := hx
      split
      · simp only [Formula.size]; norm_num
      · simp only [Formula.size]; norm_num
    have hmap : ∀ w1 w2 w3 : Fin (rw + 1),
        ((List.finRange (rw + 1)).map fun w4 =>
            if uLMat w1 w2 && qRMat w4 w3 then
              Formula.and (Formula.var (uLocVar a w1))
                (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
            else Formula.bot).length ≤ rw + 1 := by
      intro w1 w2 w3
      rw [List.length_map, List.length_finRange]
    have hlen : ((List.finRange (rw + 1)).flatMap fun w1 =>
        (List.finRange (rw + 1)).flatMap fun w2 =>
          (List.finRange (rw + 1)).flatMap fun w3 =>
            (List.finRange (rw + 1)).map fun w4 =>
              if uLMat w1 w2 && qRMat w4 w3 then
                Formula.and (Formula.var (uLocVar a w1))
                  (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
              else Formula.bot).length ≤ (rw + 1) ^ 4 := by
      have h3 : ∀ w1 w2 w3 : Fin (rw + 1),
          ((List.finRange (rw + 1)).map fun w4 =>
              if uLMat w1 w2 && qRMat w4 w3 then
                Formula.and (Formula.var (uLocVar a w1))
                  (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
              else Formula.bot).length ≤ rw + 1 := fun w1 w2 w3 => hmap w1 w2 w3
      have h2 : ∀ w1 w2 : Fin (rw + 1),
          ((List.finRange (rw + 1)).flatMap fun w3 =>
              (List.finRange (rw + 1)).map fun w4 =>
                if uLMat w1 w2 && qRMat w4 w3 then
                  Formula.and (Formula.var (uLocVar a w1))
                    (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
                else Formula.bot).length ≤ (rw + 1) * (rw + 1) := by
        intro w1 w2
        have h := length_flatMap_le (List.finRange (rw + 1)) _ (rw + 1) (fun w3 _ => h3 w1 w2 w3)
        rwa [List.length_finRange] at h
      have h1 : ∀ w1 : Fin (rw + 1),
          ((List.finRange (rw + 1)).flatMap fun w2 =>
              (List.finRange (rw + 1)).flatMap fun w3 =>
                (List.finRange (rw + 1)).map fun w4 =>
                  if uLMat w1 w2 && qRMat w4 w3 then
                    Formula.and (Formula.var (uLocVar a w1))
                      (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
                  else Formula.bot).length ≤ (rw + 1) * ((rw + 1) * (rw + 1)) := by
        intro w1
        have h := length_flatMap_le (List.finRange (rw + 1))
          (fun w2 => (List.finRange (rw + 1)).flatMap fun w3 =>
            (List.finRange (rw + 1)).map fun w4 =>
              if uLMat w1 w2 && qRMat w4 w3 then
                Formula.and (Formula.var (uLocVar a w1))
                  (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
              else Formula.bot)
          ((rw + 1) * (rw + 1))
          (fun w2 _ => h2 w1 w2)
        rwa [List.length_finRange] at h
      calc ((List.finRange (rw + 1)).flatMap fun w1 =>
            (List.finRange (rw + 1)).flatMap fun w2 =>
              (List.finRange (rw + 1)).flatMap fun w3 =>
                (List.finRange (rw + 1)).map fun w4 =>
                  if uLMat w1 w2 && qRMat w4 w3 then
                    Formula.and (Formula.var (uLocVar a w1))
                      (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
                  else Formula.bot).length
          ≤ (rw + 1) * ((rw + 1) * ((rw + 1) * (rw + 1))) := by
            have h0 := length_flatMap_le (List.finRange (rw + 1))
              (fun w1 => (List.finRange (rw + 1)).flatMap fun w2 =>
                (List.finRange (rw + 1)).flatMap fun w3 =>
                  (List.finRange (rw + 1)).map fun w4 =>
                    if uLMat w1 w2 && qRMat w4 w3 then
                      Formula.and (Formula.var (uLocVar a w1))
                        (Formula.and (Formula.var (mVarFn uNode w2 w3)) (Formula.var (qLocVar b w4)))
                    else Formula.bot)
              ((rw + 1) * ((rw + 1) * (rw + 1)))
              (fun w1 _ => h1 w1)
            rwa [List.length_finRange] at h0
        _ = (rw + 1) ^ 4 := by ring
    have hbb := balXorNat_tight_bound _ ((rw + 1) ^ 4) h5s hlen
    have hp : (rw + 1) ^ 8 = ((rw + 1) ^ 4) ^ 2 := by rw [pow_two, ← Nat.pow_add]
    rw [hp]
    exact hbb

/-! ## Final: combined A+B — entryMat root size, Ntd-independent polynomial bound (card 002)

entryMat(root,i,j).size <= 107*(rw+1)^8 + 214*(rw+1)^4 + 105
  := entryMat_size_tight instantiated at E2 = 107*(rw+1)^8+214*(rw+1)^4+105,
     with crossEntry_size_tight as the per-crossEntry bound.
-/
private theorem entryMat_size_final {rw n Ntd : ℕ}
    (inSubtree : Fin (Ntd + 1) → Fin (Ntd + 1) → Bool)
    (uMat qMat : Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (mLRVar mRLVar : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
    (aLocVar : Fin (n + 1) → Fin (n + 1) → Nat)
    (isLeaf : Fin (Ntd + 1) → Bool) (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1))
    (rowLeaf colLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tRL tRR tCL tCR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool)
    (i j : Fin (n + 1)) :
    (entryMatG inSubtree uMat qMat crossEntryF mLRVar mRLVar aLocVar isLeaf leftC rightC
      rowLeaf colLeaf tRL tRR tCL tCR ⟨Ntd, Nat.lt_succ_self Ntd⟩ i j).size
      ≤ 107 * (rw + 1) ^ 8 + 214 * (rw + 1) ^ 4 + 105 :=
  entryMat_size_tight inSubtree uMat qMat crossEntryF mLRVar mRLVar aLocVar isLeaf leftC
    rightC rowLeaf colLeaf tRL tRR tCL tCR _ (by exact Nat.succ_le_of_lt (by positivity))
    (fun uNode mVarFn uLMat qRMat a b => crossEntry_size_tight uNode mVarFn uLMat qRMat a b) i j

#print axioms entryMat_size_final
