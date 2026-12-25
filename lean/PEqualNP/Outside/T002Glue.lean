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

private theorem rounds_bound (k : ℕ) : ∀ (m : ℕ) (base : List (Formula Nat)),
    (∀ f ∈ base, f.size + 2 ≤ 7 * 4 ^ m) →
    ∀ f ∈ (List.finRange k).foldl (fun c _ => pairStepNat c) base,
      f.size + 2 ≤ 7 * 4 ^ (m + k) := by
  induction k with
  | zero => intro m base h f hf; simpa using h f hf
  | succ k ih =>
    intro m base h f hf
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map] at hf
    have hm1 : 2 ≤ 7 * 4 ^ m := by
      have h1 := Nat.one_le_pow m 4 (by norm_num)
      omega
    have hexp : 7 * 4 ^ (m + 1) = 28 * 4 ^ m := by rw [Nat.pow_succ]; ring
    have hstep : ∀ g ∈ pairStepNat base, g.size + 2 ≤ 7 * 4 ^ (m + 1) := by
      intro g hg
      have hps := pairStep_bound base (7 * 4 ^ m - 2)
        (fun x hx => by have h7 := h x hx; omega) g hg
      rw [hexp]
      omega
    have hfin := ih (m + 1) (pairStepNat base) hstep f hf
    have hme : (m + 1) + k = m + (k + 1) := by omega
    rw [hme] at hfin
    exact hfin

private theorem pow4_eq (x : ℕ) : 4 ^ x = (2 ^ x) ^ 2 := by
  induction x with
  | zero => norm_num
  | succ n ih =>
    have e1 : 4 ^ (n + 1) = 4 ^ n * 4 := by rw [Nat.pow_succ]
    have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
    rw [e1, e2, ih, Nat.mul_pow]
    ring

private theorem balXorNat_bound (fs : List (Formula Nat)) (L : ℕ)
    (hB : ∀ f ∈ fs, f.size ≤ 5) (hL : fs.length ≤ L) :
    (balXorNat fs).size ≤ 112 * (L + 1) ^ 2 := by
  have h5 : ∀ f ∈ fs, f.size + 2 ≤ 7 * 4 ^ 0 := by
    intro f hf
    have h7 := hB f hf
    show f.size + 2 ≤ 7
    omega
  have hr := rounds_bound (Nat.log2 (fs.length + 1) + 2) 0 fs h5
  have hpos : 0 < fs.length + 1 := by omega
  have h2le : 2 ^ Nat.log2 (fs.length + 1) ≤ fs.length + 1 := Nat.log2_self_le (by omega)
  have h4log : 4 ^ Nat.log2 (fs.length + 1) ≤ (fs.length + 1) ^ 2 := by
    rw [pow4_eq]
    exact Nat.pow_le_pow_left h2le 2
  have hfin : 7 * 4 ^ (Nat.log2 (fs.length + 1) + 2) ≤ 112 * (fs.length + 1) ^ 2 := by
    rw [Nat.pow_add]
    nlinarith [h4log]
  have hLL : (fs.length + 1) ^ 2 ≤ (L + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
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
    omega

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ m) : (l.flatMap f).length ≤ l.length * m := by
  induction l with
  | nil => simp only [List.flatMap_nil, List.length_nil]; exact Nat.zero_le _
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem crossEntry_size {rw n Ntd : ℕ}
    (uNode : Fin (Ntd + 1))
    (mVarFn : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
    (uLMat qRMat : Fin (rw + 1) → Fin (rw + 1) → Bool) (a b : Fin (n + 1)) :
    (crossEntryF uNode mVarFn uLMat qRMat a b).size
      ≤ 704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707 := by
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
    have hbb := balXorNat_bound _ ((rw + 1) ^ 4) h5s hlen
    clear h5s hlen
    have hsq : ((rw + 1) ^ 4 + 1) ^ 2 = (rw + 1) ^ 8 + 2 * (rw + 1) ^ 4 + 1 := by ring
    rw [hsq] at hbb
    omega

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
/-! ## size-transport helpers -/

private theorem FLE_trans {V : Type} {φ : Formula V} {s₁ s₂ : ℕ}
    (h : FregeSizeLE φ s₁) (hle : s₁ ≤ s₂) : FregeSizeLE φ s₂ :=
  ⟨h.choose, h.choose_spec.1, le_trans h.choose_spec.2 hle⟩

private theorem foldr_max_le (l : List ℕ) (E : ℕ) (h : ∀ x ∈ l, x ≤ E) :
    l.foldr max 0 ≤ E := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000000 in
theorem OG.Split.Saae9c80fa3f3f8fb920f385c28c95db4 :
    (open PEqualNP.ProofComplexity.Frege in
∃ K : ℕ, ∀ {V : Type} (A B C D : Formula V),
  let i (X Y : Formula V) : Formula V :=
    Formula.and (Formula.imp X Y) (Formula.imp Y X)
  let b (u : ℕ) (X Y : Formula V) : ℕ := K * (u + X.size + Y.size + 2)
  let b3 (u : ℕ) (X Y Z : Formula V) : ℕ := K * (u + X.size + Y.size + Z.size + 2)
  (∀ u v : ℕ, FregeSizeLE (Formula.imp A B) u → FregeSizeLE (Formula.imp B C) v →
      FregeSizeLE (Formula.imp A C) (b3 (u + v) A C B)) ∧
  (∀ u v : ℕ, FregeSizeLE (i A B) u → FregeSizeLE (i B C) v → FregeSizeLE (i A C) (b3 (u + v) A C B)) ∧
  (∀ u : ℕ, FregeSizeLE (i A B) u → FregeSizeLE (Formula.imp A B) (b u A B)) ∧
  (∀ u : ℕ, FregeSizeLE (i A B) u → FregeSizeLE (i B A) (b u A B)) ∧
  (∀ u : ℕ, FregeSizeLE (i A B) u →
      FregeSizeLE (i (Formula.and A D) (Formula.and B D)) (b3 u A B D) ∧
      FregeSizeLE (i (Formula.and D A) (Formula.and D B)) (b3 u A B D) ∧
      FregeSizeLE (i (Formula.imp D A) (Formula.imp D B)) (b3 u A B D) ∧
      FregeSizeLE (i (Formula.imp A D) (Formula.imp B D)) (b3 u A B D))) →
    (open PEqualNP.ProofComplexity.Frege in
∃ K : ℕ, ∀ {V ι : Type} (f g : ι → Formula V) (l : List ι) (H : Formula V) (s : ℕ),
  ((∀ x ∈ l, FregeSizeLE (Formula.imp (f x) (g x)) s) →
      FregeSizeLE (Formula.imp (bigAnd (l.map f)) (bigAnd (l.map g)))
        (K * (l.length * (s + 2) + (bigAnd (l.map f)).size + (bigAnd (l.map g)).size + 2))) ∧
  ((∀ x ∈ l, FregeSizeLE (Formula.imp H (f x)) s) →
      FregeSizeLE (Formula.imp H (bigAnd (l.map f))) (K * (l.length * (s + 2) + H.size + 2))) ∧
  (∀ (x : Formula V) (l' : List (Formula V)), x ∈ l' →
      FregeSizeLE (Formula.imp (bigAnd l') x) (K * ((bigAnd l').size + x.size + 2)))) →
    (open PEqualNP.ProofComplexity.Frege in
∃ K : ℕ, ∀ {V ι : Type} (lI : List ι) (f g : ι → Formula V) (s : ℕ),

  let i (X Y : Formula V) : Formula V :=
    Formula.and (Formula.imp X Y) (Formula.imp Y X)
  let pairStep (xs : List (Formula V)) : List (Formula V) :=
    let st := xs.foldl (fun a f => match a.1 with | none => (some f, a.2) | some p => (none, Formula.or (Formula.and p (Formula.not f)) (Formula.and (Formula.not p) f) :: a.2)) (none, [])
    match st.1 with | none => st.2 | some r => r :: st.2
  let b (fs : List (Formula V)) : Formula V :=
    (List.finRange (Nat.log2 (fs.length + 1) + 2)).foldl (fun c _ => pairStep c) fs |>.headD Formula.bot
  ((∀ y ∈ lI, FregeSizeLE (i (f y) (g y)) s) →
      FregeSizeLE (i (b (lI.map f)) (b (lI.map g)))
        (K * ((lI.map fun y => (f y).size + (g y).size).foldr (· + ·) 0
          + 15 * lI.length ^ 2 + s + 2)))) →
    (open PEqualNP.ProofComplexity.Frege in
∃ K : ℕ, ∀ {V ι : Type} (lI : List ι) (f g : ι → Formula V) (x₀ : ι) (s : ℕ),

  let i (X Y : Formula V) : Formula V :=
    Formula.and (Formula.imp X Y) (Formula.imp Y X)
  let pairStep (xs : List (Formula V)) : List (Formula V) :=
    let st := xs.foldl (fun a f => match a.1 with | none => (some f, a.2) | some p => (none, Formula.or (Formula.and p (Formula.not f)) (Formula.and (Formula.not p) f) :: a.2)) (none, [])
    match st.1 with | none => st.2 | some r => r :: st.2
  let b (fs : List (Formula V)) : Formula V :=
    (List.finRange (Nat.log2 (fs.length + 1) + 2)).foldl (fun c _ => pairStep c) fs |>.headD Formula.bot
  (x₀ ∈ lI → (∀ y ∈ lI, y ≠ x₀ → FregeSizeLE (i (f y) Formula.bot) s) →
      FregeSizeLE (i (b (lI.map f)) (f x₀))
        (K * ((lI.map fun y => (f y).size).foldr (· + ·) 0
          + 15 * lI.length ^ 2 + s + (f x₀).size + 2)))) →
    (open PEqualNP.ProofComplexity.Frege in
∃ K k : ℕ, ∀ (m : ℕ) (X B : Fin m → Fin m → Formula ℕ),
  let i (X Y : Formula ℕ) : Formula ℕ :=
    Formula.and (Formula.imp X Y) (Formula.imp Y X)
  let rr := List.finRange m
  let pairStep (xs : List (Formula ℕ)) : List (Formula ℕ) :=
    let st := xs.foldl (fun a f => match a.1 with | none => (some f, a.2) | some p => (none, Formula.or (Formula.and p (Formula.not f)) (Formula.and (Formula.not p) f) :: a.2)) (none, [])
    match st.1 with | none => st.2 | some r => r :: st.2
  let b (fs : List (Formula ℕ)) : Formula ℕ :=
    (List.finRange (Nat.log2 (fs.length + 1) + 2)).foldl (fun c _ => pairStep c) fs |>.headD Formula.bot
  let M := (rr.flatMap fun p => rr.map fun q => max (X p q).size (B p q).size).foldr max 0
  FregeSizeLE
    (Formula.imp
      (bigAnd (rr.flatMap fun p => rr.map fun q =>
        i (b (rr.map fun r => Formula.and (X p r) (B r q)))
          (if p = q then Formula.not Formula.bot else Formula.bot)))
      (bigAnd (rr.flatMap fun p => rr.map fun q =>
        i (b (rr.map fun r => Formula.and (B p r) (X r q)))
          (if p = q then Formula.not Formula.bot else Formula.bot))))
    (K * (m + 2 + M) ^ k)) →
    (open PEqualNP.ProofComplexity.Frege in
∀ rw : Nat, ∃ C e : Nat,
  ∀ (n Ntd : Nat)
    (isLeaf : Fin (Ntd + 1) → Bool)
    (leftC rightC : Fin (Ntd + 1) → Fin (Ntd + 1))
    (rowLeaf colLeaf : Fin (n + 1) → Fin (Ntd + 1))
    (tRL tRR tCL tCR : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool),
    let inSubtree : Fin (Ntd + 1) → Fin (Ntd + 1) → Bool :=
      (List.finRange (Ntd + 1)).foldl (fun tbl anc =>
        let ancRow : Fin (Ntd + 1) → Bool := fun uNode =>
          if uNode = anc then true
          else if isLeaf anc then false
          else tbl (leftC anc) uNode || tbl (rightC anc) uNode
        fun aNode => if aNode = anc then ancRow else tbl aNode) (fun _ _ => false)
    let rootNode : Fin (Ntd + 1) := ⟨Ntd, Nat.lt_succ_self Ntd⟩
    (∀ uNode : Fin (Ntd + 1), isLeaf uNode = false →
      (leftC uNode).val < uNode.val ∧ (rightC uNode).val < uNode.val ∧ leftC uNode ≠ rightC uNode) →
    (∀ uNode vNode : Fin (Ntd + 1), isLeaf uNode = false → isLeaf vNode = false → uNode ≠ vNode →
      leftC uNode ≠ leftC vNode ∧ leftC uNode ≠ rightC vNode ∧
      rightC uNode ≠ leftC vNode ∧ rightC uNode ≠ rightC vNode) →
    (∀ uNode : Fin (Ntd + 1), inSubtree rootNode uNode = true) →
    (∀ i : Fin (n + 1), isLeaf (rowLeaf i) = true ∧ isLeaf (colLeaf i) = true) →
    (∀ i1 i2 : Fin (n + 1), i1 ≠ i2 → rowLeaf i1 ≠ rowLeaf i2) →
    (∀ j1 j2 : Fin (n + 1), j1 ≠ j2 → colLeaf j1 ≠ colLeaf j2) →
    let topF : Formula Nat := Formula.not Formula.bot
    let iffF (a fB : Formula Nat) : Formula Nat :=
      Formula.and (Formula.imp a fB) (Formula.imp fB a)
    let xorF (a fB : Formula Nat) : Formula Nat :=
      Formula.or (Formula.and a (Formula.not fB)) (Formula.and (Formula.not a) fB)
    let pairStep (xs : List (Formula Nat)) : List (Formula Nat) :=
      let st : Option (Formula Nat) × List (Formula Nat) :=
        xs.foldl (fun acc f =>
          match acc.1 with
          | none => (some f, acc.2)
          | some prev => (none, xorF prev f :: acc.2)) (none, [])
      match st.1 with
      | none => st.2
      | some rem => rem :: st.2
    let balXor (fs : List (Formula Nat)) : Formula Nat :=
      let reduced : List (Formula Nat) :=
        (List.finRange (Nat.log2 (fs.length + 1) + 2)).foldl (fun cur _ => pairStep cur) fs
      reduced.headD Formula.bot
    let bXor (x y : Bool) : Bool := if x then !y else y
    let matMulB (mA mB : Fin (rw + 1) → Fin (rw + 1) → Bool) :
        Fin (rw + 1) → Fin (rw + 1) → Bool :=
      fun a c =>
        (List.finRange (rw + 1)).foldl (fun acc idx => bXor acc (mA a idx && mB idx c)) false
    let idMatB : Fin (rw + 1) → Fin (rw + 1) → Bool :=
      fun a b => if a = b then true else false
    let zeroMatB : Fin (rw + 1) → Fin (rw + 1) → Bool := fun _ _ => false
    let aLocVar (i j : Fin (n + 1)) : Nat := 6 * (i.val * (n + 1) + j.val)
    let uLocVar (i : Fin (n + 1)) (a : Fin (rw + 1)) : Nat :=
      6 * (i.val * (rw + 1) + a.val) + 1
    let qLocVar (j : Fin (n + 1)) (b : Fin (rw + 1)) : Nat :=
      6 * (j.val * (rw + 1) + b.val) + 2
    let mLRVar (uNode : Fin (Ntd + 1)) (p q : Fin (rw + 1)) : Nat :=
      6 * ((uNode.val * (rw + 1) + p.val) * (rw + 1) + q.val) + 3
    let mRLVar (uNode : Fin (Ntd + 1)) (p q : Fin (rw + 1)) : Nat :=
      6 * ((uNode.val * (rw + 1) + p.val) * (rw + 1) + q.val) + 4
    let bVar (i j : Fin (n + 1)) : Nat := 6 * (i.val * (n + 1) + j.val) + 5
    let uMat : Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool :=
      (List.finRange (Ntd + 1)).foldl (fun tbl anc =>
        let ancRow : Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool := fun i =>
          if isLeaf anc then
            if rowLeaf i = anc then idMatB else zeroMatB
          else if inSubtree (leftC anc) (rowLeaf i) then
            matMulB (tbl (leftC anc) i) (tRL anc)
          else if inSubtree (rightC anc) (rowLeaf i) then
            matMulB (tbl (rightC anc) i) (tRR anc)
          else zeroMatB
        fun aNode => if aNode = anc then ancRow else tbl aNode) (fun _ _ => zeroMatB)
    let qMat : Fin (Ntd + 1) → Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool :=
      (List.finRange (Ntd + 1)).foldl (fun tbl anc =>
        let ancRow : Fin (n + 1) → Fin (rw + 1) → Fin (rw + 1) → Bool := fun j =>
          if isLeaf anc then
            if colLeaf j = anc then idMatB else zeroMatB
          else if inSubtree (leftC anc) (colLeaf j) then
            matMulB (tbl (leftC anc) j) (tCL anc)
          else if inSubtree (rightC anc) (colLeaf j) then
            matMulB (tbl (rightC anc) j) (tCR anc)
          else zeroMatB
        fun aNode => if aNode = anc then ancRow else tbl aNode) (fun _ _ => zeroMatB)
    let crossEntry (uNode : Fin (Ntd + 1))
        (mVarFn : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
        (uLMat qRMat : Fin (rw + 1) → Fin (rw + 1) → Bool)
        (i j : Fin (n + 1)) : Formula Nat :=
      balXor ((List.finRange (rw + 1)).flatMap (fun a =>
        (List.finRange (rw + 1)).flatMap (fun p =>
          (List.finRange (rw + 1)).flatMap (fun q =>
            (List.finRange (rw + 1)).map (fun b =>
              if uLMat a p && qRMat b q then
                Formula.and (Formula.var (uLocVar i a))
                  (Formula.and (Formula.var (mVarFn uNode p q)) (Formula.var (qLocVar j b)))
              else Formula.bot)))))
    let entryMat : Fin (Ntd + 1) → Fin (n + 1) → Fin (n + 1) → Formula Nat :=
      (List.finRange (Ntd + 1)).foldl (fun tbl anc =>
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
        fun aNode => if aNode = anc then ancRow else tbl aNode) (fun _ _ _ => Formula.bot)
    let entryA (i j : Fin (n + 1)) : Formula Nat := entryMat rootNode i j
    let abEqI : Formula Nat :=
      bigAnd ((List.finRange (n + 1)).flatMap (fun i =>
        (List.finRange (n + 1)).map (fun j =>
          iffF
            (balXor ((List.finRange (n + 1)).map (fun s =>
              Formula.and (entryA i s) (Formula.var (bVar s j)))))
            (if i = j then topF else Formula.bot))))
    let baEqI : Formula Nat :=
      bigAnd ((List.finRange (n + 1)).flatMap (fun i =>
        (List.finRange (n + 1)).map (fun j =>
          iffF
            (balXor ((List.finRange (n + 1)).map (fun s =>
              Formula.and (Formula.var (bVar i s)) (entryA s j))))
            (if i = j then topF else Formula.bot))))
    let h2CookSoltysTaut : Formula Nat := Formula.imp abEqI baEqI
    FregeSizeLE h2CookSoltysTaut (C * (Ntd + n + 2) ^ e)) := by
  intro c1 c2 c3 c4 c5
  obtain ⟨K4, k4, h4⟩ := c5
  obtain ⟨K1, h1⟩ := c1
  obtain ⟨K2, h2⟩ := c2
  intro rw
  refine ⟨(K4 + 2) ^ 8 * (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 715) ^ (k4 + 26),
    2 * k4 + 26, ?_⟩
  intro n Ntd isLeaf leftC rightC rowLeaf colLeaf tRL tRR tCL tCR inSubtree rootNode
    hh1 hh2 hh3 hh4 hh5 hh6
  intro topF iffF xorF pairStep balXor bXor matMulB idMatB zeroMatB aLocVar uLocVar qLocVar
    mLRVar mRLVar bVar uMat qMat crossEntry entryMat entryA abEqI baEqI h2CookSoltysTaut
  have hG1 : 1 ≤ Ntd + n + 2 := by omega
  have hE21 : 1 ≤ 704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707 := by omega
  have hXsize : ∀ i j : Fin (n + 1),
      (entryMat rootNode i j).size
        ≤ (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 2) + 1 := by
    intro i j
    have hCE' : ∀ (uNode : Fin (Ntd + 1))
        (mVarFn : Fin (Ntd + 1) → Fin (rw + 1) → Fin (rw + 1) → Nat)
        (uLMat qRMat : Fin (rw + 1) → Fin (rw + 1) → Bool) (a b : Fin (n + 1)),
        (crossEntry uNode mVarFn uLMat qRMat a b).size ≤ 704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707 := by
      intro uNode mVarFn uLMat qRMat a b
      exact crossEntry_size uNode mVarFn uLMat qRMat a b
    exact entryMat_size inSubtree uMat qMat crossEntry mLRVar mRLVar aLocVar
      isLeaf leftC rightC rowLeaf colLeaf tRL tRR tCL tCR
      (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) hCE' i j
  have h4' := h4 (n + 1) (fun p q => entryMat rootNode p q) (fun p q => Formula.var (bVar p q))
  let M := ((List.finRange (n + 1)).flatMap fun p => (List.finRange (n + 1)).map fun q =>
    max (entryMat rootNode p q).size (Formula.var (bVar p q)).size).foldr max 0
  have hbind : FregeSizeLE (Formula.imp abEqI baEqI) (K4 * (n + 3 + M) ^ k4) := h4'
  have hM : M ≤ (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 2) + 1 := by
    apply foldr_max_le
    intro x hx
    rw [List.mem_flatMap] at hx; obtain ⟨p, _, hx⟩ := hx
    rw [List.mem_map] at hx; obtain ⟨q, _, rfl⟩ := hx
    refine max_le ?_ ?_
    · exact hXsize p q
    · simp only [Formula.size]; omega
  have hbig : (Ntd + 1) + (n + 3) ≤ (Ntd + n + 2) ^ 2 := by
    have hX : 2 ≤ Ntd + n + 2 := by omega
    calc (Ntd + 1) + (n + 3) ≤ 2 * (Ntd + n + 2) := by omega
      _ ≤ (Ntd + n + 2) * (Ntd + n + 2) := Nat.mul_le_mul hX (le_refl _)
      _ = (Ntd + n + 2) ^ 2 := (Nat.pow_two _).symm
  have hEmax8 : (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 2) + 1
      ≤ (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) := by
    have h6 : 0 < (Ntd + 1) * 6 := Nat.mul_pos (by omega) (by norm_num)
    have hsplit8 : (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8)
        = (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 2) + (Ntd + 1) * 6 := by ring
    omega
  have hn3 : n + 3 + M ≤ (Ntd + n + 2) ^ 2 * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) := by
    have hstep2 : (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) + (n + 3)
        ≤ ((Ntd + 1) + (n + 3)) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) := by
      have hge : (n + 3) ≤ (n + 3) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hsplit9 : ((Ntd + 1) + (n + 3)) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8)
          = (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) + (n + 3) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) := by ring
      calc (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) + (n + 3)
          ≤ (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) + (n + 3) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) :=
            Nat.add_le_add_left hge _
        _ = ((Ntd + 1) + (n + 3)) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) := hsplit9.symm
    have tmul : ((Ntd + 1) + (n + 3)) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8)
        ≤ (Ntd + n + 2) ^ 2 * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) :=
      Nat.mul_le_mul hbig (le_refl _)
    calc n + 3 + M ≤ (Ntd + 1) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) + (n + 3) := by omega
      _ ≤ ((Ntd + 1) + (n + 3)) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) := hstep2
      _ ≤ (Ntd + n + 2) ^ 2 * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) := tmul
  have hpow1 : (n + 3 + M) ^ k4
      ≤ (Ntd + n + 2) ^ (2 * k4) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) ^ k4 := by
    have h := Nat.pow_le_pow_left hn3 k4
    rw [Nat.mul_pow, ← Nat.pow_mul] at h
    exact h
  have hE2le : ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) ^ k4 ≤ ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) ^ (k4 + 26) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hGle : (Ntd + n + 2) ^ (2 * k4) ≤ (Ntd + n + 2) ^ (2 * k4 + 26) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have t1le : (K4 + 2) ≤ (K4 + 2) ^ 8 :=
    Nat.le_pow (b := 8) (by norm_num)
  have hK4le : K4 ≤ (K4 + 2) ^ 8 := le_trans (by omega) t1le
  have hfinal : K4 * (n + 3 + M) ^ k4
      ≤ (K4 + 2) ^ 8 * (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 715) ^ (k4 + 26) * (Ntd + n + 2) ^ (2 * k4 + 26) := by
    have t2 : K4 * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) ^ k4 ≤ (K4 + 2) ^ 8 * (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 715) ^ (k4 + 26) :=
      Nat.mul_le_mul hK4le hE2le
    have t3 : K4 * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) ^ k4 * (Ntd + n + 2) ^ (2 * k4)
        ≤ (K4 + 2) ^ 8 * (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 715) ^ (k4 + 26) * (Ntd + n + 2) ^ (2 * k4) :=
      Nat.mul_le_mul_right _ t2
    have t4 : (K4 + 2) ^ 8 * (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 715) ^ (k4 + 26) * (Ntd + n + 2) ^ (2 * k4)
        ≤ (K4 + 2) ^ 8 * (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 715) ^ (k4 + 26) * (Ntd + n + 2) ^ (2 * k4 + 26) :=
      Nat.mul_le_mul_right _ hGle
    calc K4 * (n + 3 + M) ^ k4 ≤ K4 * ((Ntd + n + 2) ^ (2 * k4) * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) ^ k4) :=
          Nat.mul_le_mul_left _ hpow1
      _ = K4 * ((704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 707) + 8) ^ k4 * (Ntd + n + 2) ^ (2 * k4) := by ring
      _ ≤ (K4 + 2) ^ 8 * (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 715) ^ (k4 + 26) * (Ntd + n + 2) ^ (2 * k4) := t3
      _ ≤ (K4 + 2) ^ 8 * (704 * (rw + 1) ^ 8 + 704 * (rw + 1) ^ 4 + 715) ^ (k4 + 26) * (Ntd + n + 2) ^ (2 * k4 + 26) := t4
  exact FLE_trans hbind hfinal
