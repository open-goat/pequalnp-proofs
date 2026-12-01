import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_112107__k11

inductive Move {w : ℕ} (a : Finset (BitVec w)) : BitVec w → Prop where
  | neg (x) (hx : x ∈ a) : Move a (~~~x)
  | meet (x y) (hx : x ∈ a) (hy : y ∈ a) : Move a (x &&& y)
  | join (x y) (hx : x ∈ a) (hy : y ∈ a) : Move a (x ||| y)

inductive Reach {w : ℕ} : Finset (BitVec w) → ℕ → BitVec w → Prop where
  | done {a x k} (hx : x ∈ a) : Reach a k x
  | step {a k x y} (hop : Move a x) (h : Reach (insert x a) k y) : Reach a (k+1) y

theorem reach_mono {w k : ℕ} {a b : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a k t) (hab : a ⊆ b) : Reach b k t := by
  induction h generalizing b with
  | done hx => exact .done (hab hx)
  | @step a k x y op h ih =>
    apply Reach.step (x := x)
    · cases op with
      | neg x hx => exact .neg _ (hab hx)
      | meet x y hx hy => exact .meet _ _ (hab hx) (hab hy)
      | join x y hx hy => exact .join _ _ (hab hx) (hab hy)
    · exact ih (Finset.insert_subset_insert _ hab)

inductive StepExpr (w : ℕ) where
  | neg (x : BitVec w)
  | meet (x y : BitVec w)
  | join (x y : BitVec w)
  deriving DecidableEq

def StepExpr.args {w : ℕ} : StepExpr w → List (BitVec w)
  | .neg x => [x]
  | .meet x y | .join x y => [x,y]

def StepExpr.value {w : ℕ} : StepExpr w → BitVec w
  | .neg x => ~~~x
  | .meet x y => x &&& y
  | .join x y => x ||| y

theorem StepExpr.move {w : ℕ} (e : StepExpr w) {a : Finset (BitVec w)}
    (h : e.args.toFinset ⊆ a) : Move a e.value := by
  cases e with
  | neg x => exact .neg _ (h (by simp [StepExpr.args]))
  | meet x y => exact .meet _ _ (h (by simp [StepExpr.args])) (h (by simp [StepExpr.args]))
  | join x y => exact .join _ _ (h (by simp [StepExpr.args])) (h (by simp [StepExpr.args]))

def StepExpr.ordered {w : ℕ} : StepExpr w → Bool
  | .neg _ => true
  | .meet x y | .join x y => decide (x.toNat ≤ y.toNat)

def StepExpr.before {w : ℕ} (e : StepExpr w) (b : Finset (BitVec w)) :=
  (b.erase e.value) ∪ e.args.toFinset

inductive Trim {w : ℕ} (target : BitVec w) : ℕ → Finset (BitVec w) → Prop where
  | done : Trim target 0 {target}
  | step {k b} (e : StepExpr w) (order : e.ordered = true) (used : e.value ∈ b)
      (fresh : e.value ∉ e.before b) (next : Trim target k b) :
      Trim target (k+1) (e.before b)

theorem trim_of_reach {w k : ℕ} {a : Finset (BitVec w)} {t : BitVec w} (h : Reach a k t) :
    ∃ l ≤ k, ∃ b ⊆ a, Trim t l b := by
  induction h with
  | done hx => exact ⟨0, Nat.zero_le _, _, Finset.singleton_subset_iff.mpr hx, .done⟩
  | @step a k x y op _ ih =>
    obtain ⟨l,hl,b,hb,proof⟩ := ih
    by_cases sub : b ⊆ a
    · exact ⟨l, by omega, b, sub, proof⟩
    have fresh : x ∉ a := by
      intro hx
      apply sub
      simpa [Finset.insert_eq_of_mem hx] using hb
    have used : x ∈ b := by
      by_contra hn
      apply sub
      intro q hq
      rcases Finset.mem_insert.mp (hb hq) with rfl | hq'
      · exact False.elim (hn hq)
      · exact hq'
    have aux (e : StepExpr w) (order : e.ordered = true) (hv : e.value = x) (ha : e.args.toFinset ⊆ a) :
        ∃ l' ≤ k+1, ∃ b' ⊆ a, Trim y l' b' := by
      have hh : e.before b ⊆ a := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq
        · obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
          exact (Finset.mem_insert.mp (hb hm)).resolve_left (hv ▸ hne)
        · exact ha hq
      refine ⟨l+1,by omega,_,hh,.step e order (hv ▸ used) ?_ proof⟩
      exact fun hw => fresh (hv ▸ hh hw)
    cases op with
    | neg x hx => exact aux (.neg x) rfl rfl (by simpa [StepExpr.args] using hx)
    | meet x y hx hy =>
      by_cases order : x.toNat ≤ y.toNat
      · exact aux (.meet x y) (by simp [StepExpr.ordered,order]) rfl
          (by simp [StepExpr.args,Finset.insert_subset_iff,hx,hy])
      · exact aux (.meet y x) (by simp [StepExpr.ordered,Nat.le_of_not_ge order])
          (BitVec.and_comm _ _) (by simp [StepExpr.args,Finset.insert_subset_iff,hx,hy])
    | join x y hx hy =>
      by_cases order : x.toNat ≤ y.toNat
      · exact aux (.join x y) (by simp [StepExpr.ordered,order]) rfl
          (by simp [StepExpr.args,Finset.insert_subset_iff,hx,hy])
      · exact aux (.join y x) (by simp [StepExpr.ordered,Nat.le_of_not_ge order])
          (BitVec.or_comm _ _) (by simp [StepExpr.args,Finset.insert_subset_iff,hx,hy])

theorem trim_card {w k : ℕ} {t : BitVec w} {b : Finset (BitVec w)} (h : Trim t k b) :
    b.card ≤ k+1 := by
  induction h with
  | done => simp
  | @step k b e order used _ _ ih =>
    have hargs : e.args.toFinset.card ≤ 2 := by
      cases e <;> simp [StepExpr.args] <;> apply Finset.card_le_two
    have herase := Finset.card_erase_of_mem used
    have hunion := Finset.card_union_le (b.erase e.value) e.args.toFinset
    unfold StepExpr.before
    omega

theorem trim_reach {w k : ℕ} {t : BitVec w} {b : Finset (BitVec w)} (h : Trim t k b) :
    Reach b k t := by
  induction h with
  | done => exact .done (by simp)
  | @step k b e order used fresh next ih =>
    refine .step (e.move (Finset.subset_union_right)) (reach_mono ih ?_)
    intro q hq
    by_cases eq : q = e.value
    · simp [eq]
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩))

def choices {w : ℕ} (xs : List (BitVec w)) : List (StepExpr w) :=
  xs.flatMap fun x => .neg x :: xs.flatMap fun y => if x.toNat ≤ y.toNat then [.meet x y, .join x y] else []

theorem choice_mem {w : ℕ} (xs : List (BitVec w)) (e : StepExpr w)
    (h : e.args.toFinset ⊆ xs.toFinset) (order : e.ordered = true) : e ∈ choices xs := by
  cases e with
  | neg x =>
    have hx : x ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    exact List.mem_flatMap.mpr ⟨x,hx,by simp⟩
  | meet x y =>
    have hx : x ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    have hy : y ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    have hxy : x.toNat ≤ y.toNat := of_decide_eq_true order
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y,hy,by simp [hxy]⟩)⟩
  | join x y =>
    have hx : x ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    have hy : y ∈ xs := List.mem_toFinset.mp (h (by simp [StepExpr.args]))
    have hxy : x.toNat ≤ y.toNat := of_decide_eq_true order
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y,hy,by simp [hxy]⟩)⟩

def children {w : ℕ} (xs : List (BitVec w)) (e : StepExpr w) : List (List (BitVec w)) :=
  e.args.sublists.map fun drop => e.value :: xs.filter (fun x => decide (x ∉ drop))

theorem child_mem {w : ℕ} (xs : List (BitVec w)) (e : StepExpr w) (b : Finset (BitVec w))
    (hx : xs.toFinset = e.before b) (used : e.value ∈ b) :
    ∃ ys ∈ children xs e, ys.toFinset = b := by
  let drop := e.args.filter fun x => decide (x ∉ b)
  have hm : drop ∈ e.args.sublists := List.mem_sublists.mpr (List.filter_sublist)
  refine ⟨_,List.mem_map.mpr ⟨drop,hm,rfl⟩,?_⟩
  ext q
  simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]
  have hxs : q ∈ xs ↔ (q ≠ e.value ∧ q ∈ b) ∨ q ∈ e.args := by
    rw [← List.mem_toFinset, hx]
    simp [StepExpr.before]
  have hd : q ∈ drop ↔ q ∈ e.args ∧ q ∉ b := by simp [drop]
  rw [hxs, hd]
  by_cases hq : q = e.value
  · subst q
    simp [used]
  · simp [hq]
    tauto

theorem children_nodup {w : ℕ} {xs ys : List (BitVec w)} {e : StepExpr w}
    (hxs : xs.Nodup) (he : e.value ∉ xs) (hys : ys ∈ children xs e) : ys.Nodup := by
  obtain ⟨drop,_,rfl⟩ := List.mem_map.mp hys
  apply List.nodup_cons.mpr
  exact ⟨fun h => he (List.mem_filter.mp h).1, hxs.filter _⟩

def run {w : ℕ} (prune : List (BitVec w) → Bool) (t : BitVec w) :
    ℕ → List (BitVec w) → Bool
  | 0, xs => decide (t ∈ xs)
  | k+1, xs =>
      decide (t ∈ xs) ||
        (decide (xs.length ≤ k+2) && prune xs &&
          (choices xs).any fun e => decide (e.value ∉ xs) &&
            (children xs e).any (run prune t k))

theorem run_trim {w l : ℕ} {t : BitVec w} {b : Finset (BitVec w)}
    {p : List (BitVec w) → Bool}
    (hp : ∀ (xs : List (BitVec w)) (k : ℕ), Reach xs.toFinset k t → p xs = true)
    (h : Trim t l b) (xs : List (BitVec w)) (hb : xs.toFinset = b) (hx : xs.Nodup) (k : ℕ) (hk : l ≤ k) :
    run p t k xs = true := by
  induction h generalizing k xs with
  | done =>
    have hmem : t ∈ xs := List.mem_toFinset.mp (hb ▸ Finset.mem_singleton_self t)
    cases k <;> simp [run,hmem]
  | @step l b e order used fresh rest ih =>
    cases k with
    | zero => omega
    | succ k =>
      have parent := Trim.step e order used fresh rest
      have card : xs.length ≤ k+2 := by rw [← List.toFinset_card_of_nodup hx,hb]; have := trim_card parent; omega
      have ppass : p xs = true := hp xs (l+1) (hb ▸ trim_reach parent)
      have he : e ∈ choices xs := choice_mem xs e (by rw [hb]; exact Finset.subset_union_right) order
      have ne : e.value ∉ xs := by intro hj; exact fresh (hb ▸ List.mem_toFinset.mpr hj)
      obtain ⟨ys,hys,hyb⟩ := child_mem xs e b hb used
      have hr : run p t k ys = true := ih ys hyb (children_nodup hx ne hys) k (by omega)
      have any : (choices xs).any (fun g => decide (g.value ∉ xs) &&
          (children xs g).any (run p t k)) = true := by
        apply List.any_eq_true.mpr
        exact ⟨e,he,by simp [ne,List.any_eq_true.mpr ⟨ys,hys,hr⟩]⟩
      simp only [run, decide_eq_true card, ppass, Bool.true_and, any, Bool.or_true]

def runInitial {w : ℕ} (p : List (BitVec w) → Bool) (t : BitVec w) (k : ℕ)
    (xs : List (BitVec w)) : Bool :=
  xs.sublists.any (run p t k)

theorem runInitial_of_reach {w k : ℕ} {t : BitVec w} {xs : List (BitVec w)}
    {p : List (BitVec w) → Bool}
    (hp : ∀ (ys : List (BitVec w)) (l : ℕ), Reach ys.toFinset l t → p ys = true)
    (nodup : xs.Nodup) (h : Reach xs.toFinset k t) : runInitial p t k xs = true := by
  obtain ⟨l,hl,b,hb,hh⟩ := trim_of_reach h
  let ys := xs.filter fun q => decide (q ∈ b)
  have hym : ys ∈ xs.sublists := List.mem_sublists.mpr (List.filter_sublist)
  have hyb : ys.toFinset = b := by
    ext q
    simp only [ys, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right,fun hq => ⟨List.mem_toFinset.mp (hb hq),hq⟩⟩
  exact List.any_eq_true.mpr ⟨ys,hym,run_trim hp hh ys hyb (nodup.filter _) k hl⟩

theorem reach_more {w k : ℕ} {a : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a k t) : Reach a (k+1) t := by
  induction h with
  | done hx => exact .done hx
  | step o _ ih => exact .step o ih

def nonconstant {w : ℕ} (a : Finset (BitVec w)) :=
  (a.erase 0).erase (BitVec.allOnes w)

theorem reach_nonconstant {w k : ℕ} {a : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a k t) (ht : t ≠ 0) (ht' : t ≠ BitVec.allOnes w) :
    Reach (nonconstant a) k t := by
  induction h with
  | done hx => exact .done (Finset.mem_erase.mpr ⟨ht',Finset.mem_erase.mpr ⟨ht,hx⟩⟩)
  | @step a k x t hop rest ih =>
    have hh := ih ht ht'
    by_cases live : x ∈ a
    · rw [Finset.insert_eq_of_mem live] at hh
      exact reach_more hh
    by_cases z : x = 0
    · subst x
      have eq : nonconstant (insert 0 a) = nonconstant a := by ext; simp [nonconstant] <;> tauto
      rw [eq] at hh
      exact reach_more hh
    by_cases o : x = BitVec.allOnes w
    · subst x
      have eq : nonconstant (insert (BitVec.allOnes w) a) = nonconstant a := by
        ext; simp [nonconstant] <;> tauto
      rw [eq] at hh
      exact reach_more hh
    have eq : nonconstant (insert x a) = insert x (nonconstant a) := by
      ext q
      by_cases hq : q = x <;> simp_all [nonconstant]
    rw [eq] at hh
    apply Reach.step (x := x) _ hh
    cases hop with
    | neg x hx =>
      apply Move.neg
      by_cases hz : x = 0 <;> by_cases ho : x = BitVec.allOnes w <;> simp_all [nonconstant]
    | meet x y hx hy =>
      apply Move.meet
      · by_cases hz : x = 0 <;> by_cases ho : x = BitVec.allOnes w <;> simp_all [nonconstant]
      · by_cases hz : y = 0 <;> by_cases ho : y = BitVec.allOnes w <;> simp_all [nonconstant]
    | join x y hx hy =>
      apply Move.join
      · by_cases hz : x = 0 <;> by_cases ho : x = BitVec.allOnes w <;> simp_all [nonconstant]
      · by_cases hz : y = 0 <;> by_cases ho : y = BitVec.allOnes w <;> simp_all [nonconstant]

theorem run_of_necessary {w k : ℕ} {t : BitVec w} {xs : List (BitVec w)}
    {p : List (BitVec w) → Bool}
    (hp : ∀ (ys : List (BitVec w)) (l : ℕ), Reach ys.toFinset l t → p ys = true)
    (nodup : xs.Nodup)
    (necessary : ∀ x ∈ xs, p (xs.filter (· != x)) = false)
    (h : Reach xs.toFinset k t) : run p t k xs = true := by
  obtain ⟨l,hl,b,hb,hh⟩ := trim_of_reach h
  have all : xs.toFinset ⊆ b := by
    intro x hx
    by_contra missing
    have sub : b ⊆ (xs.filter (· != x)).toFinset := by
      intro q hq
      have ne : q ≠ x := fun eq => missing (eq ▸ hq)
      simp [ne, List.mem_toFinset.mp (hb hq)]
    have yes := hp _ l (reach_mono (trim_reach hh) sub)
    rw [necessary x (List.mem_toFinset.mp hx)] at yes
    contradiction
  exact run_trim hp hh xs (Finset.Subset.antisymm all hb) nodup k hl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private theorem index_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem index_lt {n : ℕ} (x : Fin n → Bool) : tableIndex x < 2 ^ n := by
  induction n with
  | zero => simp [tableIndex]
  | succ n ih =>
    rw [index_succ, pow_succ]
    have h := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

private theorem bit_index {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (tableIndex x).testBit i.val = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have hlt := index_lt (fun i : Fin n => x i.castSucc)
    rw [index_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · change Nat.testBit (_ + _) j.val = x j.castSucc
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih _ j

private def rowInput {n : ℕ} (row : Fin (2 ^ n)) (i : Fin n) : Bool :=
  row.val.testBit i.val

private theorem index_rowInput {n : ℕ} (row : Fin (2 ^ n)) :
    tableIndex (rowInput row) = row.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact bit_index (rowInput row) ⟨i, hi⟩
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (index_lt _) hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le row.isLt hp)]

def frontierInputColumn (n : ℕ) (i : Fin n) : BitVec (2 ^ n) :=
  BitVec.ofNat (2 ^ n) (tableIndex (fun row : Fin (2 ^ n) => rowInput row i))

def frontierAvailable (n : ℕ) : Finset (BitVec (2 ^ n)) :=
  insert 0 (insert (BitVec.allOnes (2 ^ n)) (Finset.univ.image (frontierInputColumn n)))

def frontierBasis (n : ℕ) : List (BitVec (2 ^ n)) :=
  List.ofFn (frontierInputColumn n) ++ [0, BitVec.allOnes (2 ^ n)]

theorem frontierBasis_toFinset (n : ℕ) :
    (frontierBasis n).toFinset = frontierAvailable n := by
  ext c
  simp [frontierBasis, frontierAvailable, List.mem_ofFn, Finset.mem_image, or_left_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem frontierBasis_seven :
    frontierBasis 7 =
      ([226854911280625642308916404954512140970, 272225893536750770770699685945414569164,
        320265757102059730318470218759311257840, 338958311018522360492699998064329424640,
        340277174703306882242637262502835978240, 340282366841710300967557013907638845440,
        340282366920938463444927863358058659840, 0, 340282366920938463463374607431768211455] :
        List (BitVec 128)) := by
  decide

theorem frontierInputColumn_bit {n : ℕ} (i : Fin n) (row : Fin (2 ^ n)) :
    (frontierInputColumn n i).getLsbD row.val = row.val.testBit i.val := by
  rw [frontierInputColumn, BitVec.getLsbD_ofNat, bit_index _ row]
  simp [rowInput, row.isLt]

private def readRow {w : ℕ} (row : Fin w) (cols : List (BitVec w)) : List Bool :=
  cols.map fun c => c.getLsbD row.val

private theorem readRow_getD {w : ℕ} (row : Fin w) (cols : List (BitVec w)) (i : ℕ) :
    (readRow row cols).getD i false = (cols.getD i 0).getLsbD row.val := by
  have hzero : (0 : BitVec w).getLsbD row.val = false := BitVec.getLsbD_zero
  simpa only [readRow, hzero] using
    (List.getD_map cols (0 : BitVec w) (fun c => c.getLsbD row.val) (n := i))

private def gateColumn {w : ℕ} (cols : List (BitVec w)) (g : Gate) : BitVec w :=
  let args := g.inputs.map fun i => cols.getD i 0
  match g.op with
  | .and => args.getD 0 (BitVec.allOnes w) &&& args.getD 1 (BitVec.allOnes w)
  | .or => args.getD 0 0 ||| args.getD 1 0
  | .not => ~~~(args.getD 0 0)
  | _ => 0

private def pushColumn {w : ℕ} (cols : List (BitVec w)) (g : Gate) : List (BitVec w) :=
  cols ++ [gateColumn cols g]

private abbrev FrontierOp (g : Gate) : Prop :=
  g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not

private theorem gateColumn_bit {w : ℕ} (row : Fin w) (cols : List (BitVec w)) (g : Gate)
    (hop : FrontierOp g) (hlen : g.inputs.length ≤ 2) :
    (gateColumn cols g).getLsbD row.val =
      g.op.eval (g.inputs.map fun i => (readRow row cols).getD i false) := by
  have hread (i : ℕ) : (readRow row cols)[i]?.getD false = (cols[i]?.getD 0)[row.val] := by
    rw [← List.getD_eq_getElem?_getD, readRow_getD, BitVec.getLsbD_eq_getElem row.isLt,
      List.getD_eq_getElem?_getD]
  obtain ⟨op, args⟩ := g
  rcases hop with rfl | rfl | rfl <;>
    rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩ <;>
    simp_all [gateColumn, GateOp.eval, row.isLt]

private theorem getD_mem_available {α : Type} (a : Finset α) (cols : List α) (d : α)
    (hd : d ∈ a) (hcols : ∀ c ∈ cols, c ∈ a) (i : ℕ) : cols.getD i d ∈ a := by
  by_cases hi : i < cols.length
  · rw [List.getD_eq_getElem cols d hi]
    exact hcols _ (List.getElem_mem hi)
  · rw [List.getD_eq_default cols d (by omega)]
    exact hd

private theorem gateColumn_move {w : ℕ} (a : Finset (BitVec w))
    (cols : List (BitVec w)) (g : Gate) (hop : FrontierOp g)
    (hzero : (0 : BitVec w) ∈ a) (hones : BitVec.allOnes w ∈ a)
    (hcols : ∀ c ∈ cols, c ∈ a) : Move a (gateColumn cols g) := by
  let args := g.inputs.map fun i => cols.getD i 0
  have hargs : ∀ c ∈ args, c ∈ a := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact getD_mem_available a cols 0 hzero hcols i
  rcases hop with h | h | h
  · simp only [gateColumn, h]
    exact Move.meet _ _ (getD_mem_available a args _ hones hargs 0)
      (getD_mem_available a args _ hones hargs 1)
  · simp only [gateColumn, h]
    exact Move.join _ _ (getD_mem_available a args _ hzero hargs 0)
      (getD_mem_available a args _ hzero hargs 1)
  · simp only [gateColumn, h]
    exact Move.neg _ (getD_mem_available a args _ hzero hargs 0)

private theorem reach_columns {w : ℕ} (gs : List Gate) (a : Finset (BitVec w))
    (cols : List (BitVec w)) (o s : ℕ) (hzero : (0 : BitVec w) ∈ a)
    (hones : BitVec.allOnes w ∈ a) (hcols : ∀ c ∈ cols, c ∈ a)
    (hop : ∀ g ∈ gs, FrontierOp g) (hs : gs.length ≤ s) :
    Reach a s ((gs.foldl pushColumn cols).getD o 0) := by
  induction gs generalizing a cols s with
  | nil => exact Reach.done (getD_mem_available a cols 0 hzero hcols o)
  | cons g gs ih =>
    cases s with
    | zero => simp at hs
    | succ s =>
      have hmove := gateColumn_move a cols g (hop g List.mem_cons_self) hzero hones hcols
      refine Reach.step hmove (ih (insert (gateColumn cols g) a) (pushColumn cols g) s
        (Finset.mem_insert_of_mem hzero) (Finset.mem_insert_of_mem hones) ?_ ?_ (by simpa using hs))
      · intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact Finset.mem_insert_of_mem (hcols c h)
        · have he : c = gateColumn cols g := List.mem_singleton.mp h
          subst c
          exact Finset.mem_insert_self _ _
      · exact fun g hg => hop g (List.mem_cons_of_mem _ hg)

private theorem readRow_fold {w : ℕ} (row : Fin w) (gs : List Gate) (cols : List (BitVec w))
    (hok : ∀ g ∈ gs, FrontierOp g ∧ g.inputs.length ≤ 2) :
    readRow row (gs.foldl pushColumn cols) = (Circuit.mk gs 0).wires (readRow row cols) := by
  induction gs generalizing cols with
  | nil => rfl
  | cons g gs ih =>
    have hg := hok g List.mem_cons_self
    change readRow row (gs.foldl pushColumn (pushColumn cols g)) =
      (Circuit.mk gs 0).wires (readRow row cols ++
        [g.op.eval (g.inputs.map fun i => (readRow row cols).getD i false)])
    rw [ih (pushColumn cols g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))]
    have hpush : readRow row (pushColumn cols g) = readRow row cols ++
        [g.op.eval (g.inputs.map fun i => (readRow row cols).getD i false)] := by
      simp only [readRow, pushColumn, List.map_append, List.map_cons, List.map_nil,
        gateColumn_bit row cols g hg.1 hg.2]
    rw [hpush]

private theorem readRow_inputs {n : ℕ} (row : Fin (2 ^ n)) :
    readRow row (List.ofFn (frontierInputColumn n)) = List.ofFn (rowInput row) := by
  rw [readRow, List.map_ofFn]
  congr 1
  funext i
  exact frontierInputColumn_bit i row

theorem reach_of_hasCircuitSize {n s T : ℕ}
    (h : HasCircuitSize n (fun x => T.testBit (tableIndex x)) s) :
    Reach (frontierAvailable n) s (BitVec.ofNat (2 ^ n) T) := by
  obtain ⟨C, hfan, hsize, hC⟩ := h
  have hok (g : Gate) (hg : g ∈ C.gates) : FrontierOp g ∧ g.inputs.length ≤ 2 := by
    simpa only [FrontierOp, Set.mem_insert_iff, Set.mem_singleton_iff] using hfan g hg
  let cols := List.ofFn (frontierInputColumn n)
  have hcols : ∀ c ∈ cols, c ∈ frontierAvailable n := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hzero : (0 : BitVec (2 ^ n)) ∈ frontierAvailable n := Finset.mem_insert_self _ _
  have hones : BitVec.allOnes (2 ^ n) ∈ frontierAvailable n :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hreach := reach_columns C.gates (frontierAvailable n) cols C.output s hzero hones hcols
    (fun g hg => (hok g hg).1) hsize
  have hout : (C.gates.foldl pushColumn cols).getD C.output 0 = BitVec.ofNat (2 ^ n) T := by
    apply BitVec.eq_of_getLsbD_eq
    intro r hr
    let row : Fin (2 ^ n) := ⟨r, hr⟩
    change ((C.gates.foldl pushColumn cols).getD C.output 0).getLsbD row.val = _
    rw [← readRow_getD, readRow_fold row C.gates cols hok, readRow_inputs]
    change C.eval (List.ofFn (rowInput row)) = _
    rw [hC]
    change T.testBit (tableIndex (rowInput row)) = _
    rw [index_rowInput, BitVec.getLsbD_ofNat]
    simp [row, hr]
  rwa [hout] at hreach

variable {w : ℕ}

private def rowDifferences (d : ℕ) (x : BitVec w) : BitVec w :=
  x ^^^ x.rotateRight d

private def differenceCoverage (d : ℕ) (xs : List (BitVec w)) : BitVec w :=
  xs.foldl (fun seen x => seen ||| rowDifferences d x) 0

def separated (shifts : List ℕ) (xs : List (BitVec w)) (target : BitVec w) : Bool :=
  shifts.all fun d =>
    let needed := rowDifferences d target
    (needed &&& differenceCoverage d xs) == needed

private def rotatedIndex (w d i : ℕ) : ℕ :=
  if i < w - (d % w) then (d % w) + i else i - (w - (d % w))

private theorem rotatedIndex_lt (d : ℕ) {i : ℕ} (hi : i < w) :
    rotatedIndex w d i < w := by
  unfold rotatedIndex
  split <;> omega

private theorem rowDifferences_bit_false (d i : ℕ) (x : BitVec w) (hi : i < w) :
    (rowDifferences d x).getLsbD i = false ↔
      x.getLsbD i = x.getLsbD (rotatedIndex w d i) := by
  have hRotated : (x.rotateRight d).getLsbD i = x.getLsbD (rotatedIndex w d i) := by
    rw [BitVec.getLsbD_rotateRight]
    by_cases h : i < w - (d % w) <;> simp [rotatedIndex, hi, h]
  rw [rowDifferences, BitVec.getLsbD_xor, hRotated]
  cases x.getLsbD i <;> cases x.getLsbD (rotatedIndex w d i) <;> decide

private theorem foldl_coverage_bit_false (xs : List (BitVec w)) (d i : ℕ) (acc : BitVec w) :
    (xs.foldl (fun seen x => seen ||| rowDifferences d x) acc).getLsbD i = false ↔
      acc.getLsbD i = false ∧ ∀ x ∈ xs, (rowDifferences d x).getLsbD i = false := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, BitVec.getLsbD_or, Bool.or_eq_false_iff,
      List.forall_mem_cons, and_assoc]

private theorem reach_agree_on_rows {a : Finset (BitVec w)} {k : ℕ} {target : BitVec w}
    (hReach : Reach a k target) {i j : ℕ} (hi : i < w) (hj : j < w)
    (hAgree : ∀ x ∈ a, x.getLsbD i = x.getLsbD j) :
    target.getLsbD i = target.getLsbD j := by
  induction hReach with
  | done hx => exact hAgree _ hx
  | step hMove _ ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · cases hMove with
      | neg x hx =>
        simp only [BitVec.getLsbD_not, hi, hj, decide_true, Bool.true_and, hAgree x hx]
      | meet x y hx hy => simp only [BitVec.getLsbD_and, hAgree x hx, hAgree y hy]
      | join x y hx hy => simp only [BitVec.getLsbD_or, hAgree x hx, hAgree y hy]
    · exact hAgree z hz

private theorem covered_of_reach {xs : List (BitVec w)} {k : ℕ} {target : BitVec w}
    (d : ℕ) (hReach : Reach xs.toFinset k target) :
    rowDifferences d target &&& differenceCoverage d xs = rowDifferences d target := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases hSeen : (differenceCoverage d xs).getLsbD i with
  | false =>
    have hInputs := ((foldl_coverage_bit_false xs d i 0).mp hSeen).2
    have hAgree : ∀ x ∈ xs.toFinset, x.getLsbD i = x.getLsbD (rotatedIndex w d i) := by
      intro x hx
      exact (rowDifferences_bit_false d i x hi).mp (hInputs x (List.mem_toFinset.mp hx))
    have hTarget := (rowDifferences_bit_false d i target hi).mpr
      (reach_agree_on_rows hReach hi (rotatedIndex_lt d hi) hAgree)
    simp only [Bool.and_false, hTarget]
  | true => simp only [Bool.and_true]

theorem separated_of_reach (shifts : List ℕ) {xs : List (BitVec w)} {k : ℕ} {target : BitVec w}
    (hReach : Reach xs.toFinset k target) : separated shifts xs target = true := by
  unfold separated
  rw [List.all_eq_true]
  intro d _
  exact beq_iff_eq.mpr (covered_of_reach d hReach)

def pickRows {w : ℕ} (rs : List (Fin w)) (x : BitVec w) : BitVec rs.length :=
  (BitVec.ofBoolListLE (rs.map (fun i => x.getLsbD i.val))).cast (by simp)

theorem pickRows_bit {w : ℕ} (rs : List (Fin w)) (x : BitVec w) (i : ℕ) (hi : i < rs.length) :
    (pickRows rs x).getLsbD i = x.getLsbD (rs[i].val) := by
  simp only [pickRows, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

theorem pickRows_neg {w : ℕ} (rs : List (Fin w)) (x : BitVec w) :
    pickRows rs (~~~x) = ~~~(pickRows rs x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pickRows_bit _ _ _ hi, BitVec.getLsbD_not, decide_eq_true hi, decide_eq_true rs[i].isLt, Bool.true_and]

theorem pickRows_meet {w : ℕ} (rs : List (Fin w)) (x y : BitVec w) :
    pickRows rs (x &&& y) = pickRows rs x &&& pickRows rs y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, pickRows_bit _ _ _ hi]

theorem pickRows_join {w : ℕ} (rs : List (Fin w)) (x y : BitVec w) :
    pickRows rs (x ||| y) = pickRows rs x ||| pickRows rs y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, pickRows_bit _ _ _ hi]

theorem reach_pickRows {w k : ℕ} {a : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a k t) (rs : List (Fin w)) :
    Reach (a.image (pickRows rs)) k (pickRows rs t) := by
  induction h with
  | done hx => exact .done (Finset.mem_image_of_mem _ hx)
  | @step a k x y op _ ih =>
    refine .step (x := pickRows rs x) ?_ (by simpa only [Finset.image_insert] using ih)
    cases op with
    | neg x hx => rw [pickRows_neg]; exact .neg _ (Finset.mem_image_of_mem _ hx)
    | meet x y hx hy => rw [pickRows_meet]; exact .meet _ _ (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
    | join x y hx hy => rw [pickRows_join]; exact .join _ _ (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)

private def constantProjection {w : ℕ} (rs : List (Fin w))
    (a : Finset (BitVec w)) : Finset (BitVec rs.length) :=
  insert 0 (insert (BitVec.allOnes rs.length) (a.image (pickRows rs)))

private theorem constantProjection_mem {w : ℕ} {rs : List (Fin w)}
    {a : Finset (BitVec w)} {x : BitVec w} (hx : x ∈ a) :
    pickRows rs x ∈ constantProjection rs a := by
  simp [constantProjection, Finset.mem_image_of_mem (pickRows rs) hx]

private theorem constantProjection_insert {w : ℕ} (rs : List (Fin w))
    (x : BitVec w) (a : Finset (BitVec w)) :
    constantProjection rs (insert x a) = insert (pickRows rs x) (constantProjection rs a) := by
  ext y
  simp [constantProjection, Finset.image_insert, or_assoc, or_left_comm, or_comm]

private theorem move_constantProjection {w : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {x : BitVec w} (hm : Move a x) :
    Move (constantProjection rs a) (pickRows rs x) := by
  cases hm with
  | neg x hx =>
    rw [pickRows_neg]
    exact .neg _ (constantProjection_mem hx)
  | meet x y hx hy =>
    rw [pickRows_meet]
    exact .meet _ _ (constantProjection_mem hx) (constantProjection_mem hy)
  | join x y hx hy =>
    rw [pickRows_join]
    exact .join _ _ (constantProjection_mem hx) (constantProjection_mem hy)

private theorem move_without_or_already_projected {w : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {x z : BitVec w}
    (hz : pickRows rs z = BitVec.allOnes rs.length) (hm : Move a x) :
    Move (a.erase z) x ∨ pickRows rs x ∈ constantProjection rs a := by
  cases hm with
  | neg x hx =>
    by_cases he : x = z
    · right
      simp [he, pickRows_neg, hz, constantProjection]
    · exact .inl (.neg _ (Finset.mem_erase.mpr ⟨he, hx⟩))
  | meet x y hx hy =>
    by_cases hex : x = z
    · right
      rw [pickRows_meet, hex, hz, BitVec.allOnes_and]
      exact constantProjection_mem hy
    · by_cases hey : y = z
      · right
        rw [pickRows_meet, hey, hz, BitVec.and_allOnes]
        exact constantProjection_mem hx
      · exact .inl (.meet _ _ (Finset.mem_erase.mpr ⟨hex, hx⟩)
                    (Finset.mem_erase.mpr ⟨hey, hy⟩))
  | join x y hx hy =>
    by_cases hex : x = z
    · right
      simp [pickRows_join, hex, hz, constantProjection]
    · by_cases hey : y = z
      · right
        simp [pickRows_join, hey, hz, constantProjection]
      · exact .inl (.join _ _ (Finset.mem_erase.mpr ⟨hex, hx⟩)
                    (Finset.mem_erase.mpr ⟨hey, hy⟩))

private theorem move_without_zero {w : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {x z : BitVec w}
    (hz : pickRows rs z = 0) (hm : Move a x) :
    Move (a.erase z) x ∨ pickRows rs x ∈ constantProjection rs a := by
  cases hm with
  | neg x hx =>
    by_cases he : x = z
    · right
      simp [he, pickRows_neg, hz, constantProjection]
    · exact .inl (.neg _ (Finset.mem_erase.mpr ⟨he, hx⟩))
  | meet x y hx hy =>
    by_cases hex : x = z
    · right
      simp [pickRows_meet, hex, hz, constantProjection]
    · by_cases hey : y = z
      · right
        simp [pickRows_meet, hey, hz, constantProjection]
      · exact .inl (.meet _ _ (Finset.mem_erase.mpr ⟨hex, hx⟩)
                    (Finset.mem_erase.mpr ⟨hey, hy⟩))
  | join x y hx hy =>
    by_cases hex : x = z
    · right
      rw [pickRows_join, hex, hz]
      change (0#rs.length ||| pickRows rs y) ∈ _
      rw [BitVec.zero_or]
      exact constantProjection_mem hy
    · by_cases hey : y = z
      · right
        rw [pickRows_join, hey, hz]
        change (pickRows rs x ||| 0#rs.length) ∈ _
        rw [BitVec.or_zero]
        exact constantProjection_mem hx
      · exact .inl (.join _ _ (Finset.mem_erase.mpr ⟨hex, hx⟩)
                    (Finset.mem_erase.mpr ⟨hey, hy⟩))

private theorem move_without_constant {w : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {x z : BitVec w}
    (hz : pickRows rs z = 0 ∨ pickRows rs z = BitVec.allOnes rs.length) (hm : Move a x) :
    Move (a.erase z) x ∨ pickRows rs x ∈ constantProjection rs a := by
  rcases hz with hz | hz
  · exact move_without_zero rs hz hm
  · exact move_without_or_already_projected rs hz hm
theorem reach_save_constant {w k : ℕ} (rs : List (Fin w))
    {a : Finset (BitVec w)} {t z : BitVec w}
    (hz : pickRows rs z = 0 ∨ pickRows rs z = BitVec.allOnes rs.length) (hReach : Reach a k t) :
    Reach (a.erase z) k t ∨ t = z ∨
      ∃ l < k, Reach (constantProjection rs a) l (pickRows rs t) := by
  induction hReach with
  | @done a t k ht =>
    by_cases htz : t = z
    · exact .inr (.inl htz)
    · exact .inl (.done (Finset.mem_erase.mpr ⟨htz, ht⟩))
  | @step a k x t hm htail ih =>
    rcases move_without_constant rs hz hm with hExisting | hGone
    · rcases ih with h | h | ⟨l, hl, h⟩
      · left
        refine .step hExisting (reach_mono h ?_)
        intro y hy
        simp only [Finset.mem_erase, Finset.mem_insert] at hy ⊢
        tauto
      · exact .inr (.inl h)
      · right
        right
        refine ⟨l + 1, by omega, .step (move_constantProjection rs hm) ?_⟩
        simpa only [constantProjection_insert] using h
    · right
      right
      refine ⟨k, Nat.lt_succ_self k, reach_mono (reach_pickRows htail rs) ?_⟩
      rw [Finset.image_insert]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hGone
      · simp [constantProjection, hy]

private theorem move_erase_or_constant {w : ℕ} (rows : Bool → List (Fin w))
    {a : Finset (BitVec w)} {x z : BitVec w}
    (hzero : pickRows (rows false) x = 0)
    (hone : pickRows (rows true) x = BitVec.allOnes _)
    (hm : Move a z) :
    Move (a.erase x) z ∨ ∃ b, pickRows (rows b) z = 0 ∨ pickRows (rows b) z = BitVec.allOnes _ := by
  cases hm with
  | neg u hu =>
    by_cases hx : u = x
    · exact Or.inr ⟨false, Or.inr (by simp [pickRows_neg, hx, hzero])⟩
    · exact Or.inl (.neg _ (Finset.mem_erase.mpr ⟨hx, hu⟩))
  | meet u v hu hv =>
    by_cases he : u = x
    · exact Or.inr ⟨false, Or.inl (by simp [pickRows_meet, he, hzero])⟩
    by_cases he' : v = x
    · exact Or.inr ⟨false, Or.inl (by simp [pickRows_meet, he', hzero])⟩
    exact Or.inl (.meet _ _ (Finset.mem_erase.mpr ⟨he,hu⟩) (Finset.mem_erase.mpr ⟨he',hv⟩))
  | join u v hu hv =>
    by_cases he : u = x
    · exact Or.inr ⟨true, Or.inr (by simp [pickRows_join, he, hone])⟩
    by_cases he' : v = x
    · exact Or.inr ⟨true, Or.inr (by simp [pickRows_join, he', hone])⟩
    exact Or.inl (.join _ _ (Finset.mem_erase.mpr ⟨he,hu⟩) (Finset.mem_erase.mpr ⟨he',hv⟩))

theorem reach_save_two {w k : ℕ} (rows : Bool → List (Fin w))
    {a : Finset (BitVec w)} {t x : BitVec w}
    (hzero : pickRows (rows false) x = 0)
    (hone : pickRows (rows true) x = BitVec.allOnes _)
    (hn : ∀ b, pickRows (rows b) t ≠ 0 ∧ pickRows (rows b) t ≠ BitVec.allOnes _)
    (hr : Reach a k t) :
    Reach (a.erase x) k t ∨
      ∃ b l, l + 2 ≤ k ∧ Reach (constantProjection (rows b) a) l (pickRows (rows b) t) := by
  have htx : t ≠ x := fun h => (hn false).1 (h ▸ hzero)
  induction k generalizing a with
  | zero =>
    cases hr with
    | done ht => exact Or.inl (.done (Finset.mem_erase.mpr ⟨htx,ht⟩))
  | succ k ih =>
    cases hr with
    | done ht => exact Or.inl (.done (Finset.mem_erase.mpr ⟨htx,ht⟩))
    | @step _ _ z _ hm hrest =>
      rcases move_erase_or_constant rows hzero hone hm with hmove | ⟨b,hzc⟩
      · rcases ih hrest with h | ⟨b,l,hl,h⟩
        · left
          refine .step hmove (reach_mono h ?_)
          intro q hq
          simp only [Finset.mem_erase, Finset.mem_insert] at hq ⊢
          tauto
        · right
          refine ⟨b,l+1,by omega,.step (move_constantProjection (rows b) hm) ?_⟩
          simpa only [constantProjection_insert] using h
      · rcases reach_save_constant (rows b) hzc hrest with h | he | ⟨l,hl,h⟩
        · have hback : Reach a k t := reach_mono h (by
            intro q hq
            simp only [Finset.mem_erase, Finset.mem_insert] at hq
            tauto)
          rcases ih hback with h | ⟨c,j,hj,h⟩
          · exact Or.inl (reach_more h)
          · exact Or.inr ⟨c,j,by omega,h⟩
        · subst z
          exact False.elim (hzc.elim (hn b).1 (hn b).2)
        · have hmem : pickRows (rows b) z ∈ constantProjection (rows b) a := by
            rcases hzc with h | h <;> simp [constantProjection,h]
          rw [constantProjection_insert, Finset.insert_eq_of_mem hmem] at h
          exact Or.inr ⟨b,l,by omega,h⟩

private theorem raiseFuel {w s k : ℕ} {a : Finset (BitVec w)} {t : BitVec w}
    (h : Reach a s t) (hle : s ≤ k) : Reach a k t := by
  induction hle with
  | refl => exact h
  | step _ ih => exact reach_more ih

private theorem required_card {w s : ℕ} {t : BitVec w} {a needed : Finset (BitVec w)}
    (h : Reach a s t) (hneed : ∀ x ∈ needed, ¬ Reach (a.erase x) s t) :
    needed.card ≤ s + 1 := by
  obtain ⟨l,hl,b,hba,ht⟩ := trim_of_reach h
  have sub : needed ⊆ b := by
    intro x hx
    by_contra hmiss
    have hb : b ⊆ a.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => hmiss (e ▸ hy),hba hy⟩
    exact hneed x hx (raiseFuel (reach_mono (trim_reach ht) hb) hl)
  have hs := Finset.card_le_card sub
  have hi := trim_card ht
  omega

private theorem noErase_of_rows {w s i j : ℕ} {t x : BitVec w} {a : Finset (BitVec w)}
    (hi : i < w) (hj : j < w) (hne : t.getLsbD i ≠ t.getLsbD j)
    (heq : ∀ y ∈ a.erase x, y.getLsbD i = y.getLsbD j) :
    ¬ Reach (a.erase x) s t := by
  intro hr
  exact hne (reach_agree_on_rows hr hi hj heq)

namespace FiveMemo0
def NoTrimThrough {w : ℕ} (t : BitVec w) (budget : ℕ) (xs : List (BitVec w)) : Prop :=
  ∀ l ≤ budget, ¬ Trim t l xs.toFinset

def sameFrontier {w : ℕ} (xs ys : List (BitVec w)) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) && ys.all (fun y => decide (y ∈ xs))

theorem sameFrontier_toFinset {w : ℕ} {xs ys : List (BitVec w)}
    (h : sameFrontier xs ys = true) : xs.toFinset = ys.toFinset := by
  obtain ⟨hxy, hyx⟩ := Bool.and_eq_true_iff.mp h
  ext q
  simp only [List.mem_toFinset]
  exact ⟨fun hq => of_decide_eq_true (List.all_eq_true.mp hxy q hq),
    fun hq => of_decide_eq_true (List.all_eq_true.mp hyx q hq)⟩

def PruneSound {w : ℕ} (t : BitVec w) (prune : List (BitVec w) → Bool) : Prop :=
  ∀ xs k, Reach xs.toFinset k t → prune xs = true

def cheapReject {w : ℕ} (prune : List (BitVec w) → Bool) (t : BitVec w)
    (budget : ℕ) (xs : List (BitVec w)) : Bool :=
  decide (t ∉ xs) &&
    (decide (budget + 1 < xs.length) ||
      match budget with
      | 0 => true
      | 1 => (choices xs).all fun e => decide (e.value ≠ t)
      | _ + 2 => !prune xs)

private theorem cheapReject_refutes {w budget l : ℕ} {t : BitVec w}
    {prune : List (BitVec w) → Bool} (hp : PruneSound t prune)
    {xs : List (BitVec w)} (hn : xs.Nodup) {b : Finset (BitVec w)}
    (hb : xs.toFinset = b) (hl : l ≤ budget) (ht : Trim t l b)
    (hcheck : cheapReject prune t budget xs = true) : False := by
  have hAnd := Bool.and_eq_true_iff.mp hcheck
  have ha : t ∉ xs := of_decide_eq_true hAnd.1
  have hlen : xs.length ≤ budget + 1 := by
    rw [← List.toFinset_card_of_nodup hn, hb]
    exact le_trans (trim_card ht) (by omega)
  have htest := hAnd.2
  simp only [decide_eq_false (not_lt_of_ge hlen), Bool.false_or] at htest
  cases ht with
  | done =>
    exact ha (List.mem_toFinset.mp (hb ▸ Finset.mem_singleton_self t))
  | @step l b e order used fresh next =>
    cases budget with
    | zero => omega
    | succ budget =>
      cases budget with
      | zero =>
        have hz : l = 0 := by omega
        subst l
        cases next
        have he : e ∈ choices xs := choice_mem xs e
          (by rw [hb]; exact Finset.subset_union_right) order
        have hne : e.value ≠ t := of_decide_eq_true (List.all_eq_true.mp htest e he)
        exact hne (Finset.mem_singleton.mp used)
      | succ budget =>
        have hr : Reach xs.toFinset (l + 1) t :=
          hb.symm ▸ trim_reach (Trim.step e order used fresh next)
        have hpass := hp xs (l + 1) hr
        simp [hpass] at htest

theorem cheapReject_sound {w budget : ℕ} {t : BitVec w}
    {prune : List (BitVec w) → Bool} (hp : PruneSound t prune)
    {xs : List (BitVec w)} (hn : xs.Nodup)
    (h : cheapReject prune t budget xs = true) : NoTrimThrough t budget xs :=
  fun _ hl ht => cheapReject_refutes hp hn rfl hl ht h

def sharpChildren {w : ℕ} (lower : ℕ) (xs : List (BitVec w)) (e : StepExpr w) :
    List (List (BitVec w)) :=
  if xs.length = lower + 2 then
    [e.value :: xs.filter (fun x => decide (x ∉ e.args))]
  else children xs e

theorem sharpChildren_subset {w lower : ℕ} {xs ys : List (BitVec w)} {e : StepExpr w}
    (h : ys ∈ sharpChildren lower xs e) : ys ∈ children xs e := by
  unfold sharpChildren at h
  split at h
  · rw [List.mem_singleton] at h
    subst ys
    exact List.mem_map.mpr ⟨e.args, List.mem_sublists.mpr (List.Sublist.refl _), rfl⟩
  · exact h

theorem sharpChild_mem {w lower l : ℕ} {t : BitVec w} (xs : List (BitVec w))
    (e : StepExpr w) (b : Finset (BitVec w)) (hn : xs.Nodup) (hb : xs.toFinset = e.before b)
    (used : e.value ∈ b) (ht : Trim t l b) (hl : l ≤ lower) :
    ∃ ys ∈ sharpChildren lower xs e, ys.toFinset = b := by
  by_cases htight : xs.length = lower + 2
  · have ha : e.args.toFinset.card ≤ 2 := by
      cases e <;> simp [StepExpr.args] <;> apply Finset.card_le_two
    have hsize : (e.before b).card = lower + 2 := by
      rw [← hb, List.toFinset_card_of_nodup hn, htight]
    have hsum := Finset.card_union_add_card_inter (b.erase e.value) e.args.toFinset
    change (e.before b).card + ((b.erase e.value) ∩ e.args.toFinset).card = _ at hsum
    have hpos : 0 < b.card := Finset.card_pos.mpr ⟨e.value, used⟩
    have herase := Finset.card_erase_of_mem used
    have hchild := trim_card ht
    have hzero : ((b.erase e.value) ∩ e.args.toFinset).card = 0 := by omega
    have hdis := Finset.card_eq_zero.mp hzero
    have hnot (q : BitVec w) (hq : q ∈ b.erase e.value) : q ∉ e.args := by
      intro hq'
      have hh := Finset.mem_inter.mpr ⟨hq, List.mem_toFinset.mpr hq'⟩
      rw [hdis] at hh
      exact Finset.notMem_empty q hh
    refine ⟨e.value :: xs.filter (fun x => decide (x ∉ e.args)), by simp [sharpChildren, htight], ?_⟩
    ext q
    simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    have hxs : q ∈ xs ↔ (q ≠ e.value ∧ q ∈ b) ∨ q ∈ e.args := by
      rw [← List.mem_toFinset, hb]
      simp [StepExpr.before]
    constructor
    · rintro (rfl | ⟨hq, hnone⟩)
      · exact used
      · exact ((hxs.mp hq).resolve_right hnone).2
    · intro hq
      by_cases he : q = e.value
      · exact Or.inl he
      · exact Or.inr ⟨hxs.mpr (Or.inl ⟨he, hq⟩), hnot q (Finset.mem_erase.mpr ⟨he, hq⟩)⟩
  · simpa [sharpChildren, htight] using child_mem xs e b hb used

def rejectSharp {w : ℕ} (closed : List (BitVec w) → Bool) (t : BitVec w)
    (lower : ℕ) (xs : List (BitVec w)) : Bool :=
  decide (t ∉ xs) && (choices xs).all fun e =>
    decide (e.value ∈ xs) || (sharpChildren lower xs e).all closed

private theorem rejectSharp_refutes {w lower l : ℕ} {t : BitVec w}
    {closed : List (BitVec w) → Bool}
    (hc : ∀ ys, ys.Nodup → closed ys = true → NoTrimThrough t lower ys)
    {xs : List (BitVec w)} (hn : xs.Nodup) {b : Finset (BitVec w)}
    (hb : xs.toFinset = b) (hl : l ≤ lower + 1) (ht : Trim t l b)
    (hcheck : rejectSharp closed t lower xs = true) : False := by
  obtain ⟨ha, hall⟩ := Bool.and_eq_true_iff.mp hcheck
  cases ht with
  | done =>
    exact (of_decide_eq_true ha) (List.mem_toFinset.mp (hb ▸ Finset.mem_singleton_self t))
  | @step l b e order used fresh next =>
    have he := choice_mem xs e (by rw [hb]; exact Finset.subset_union_right) order
    have hne : e.value ∉ xs := fun h => fresh (hb ▸ List.mem_toFinset.mpr h)
    have hbranch := List.all_eq_true.mp hall e he
    simp only [decide_eq_false hne, Bool.false_or] at hbranch
    have hsmall : l ≤ lower := by omega
    obtain ⟨ys, hy, hys⟩ := sharpChild_mem xs e b hn hb used next hsmall
    have hchild := List.all_eq_true.mp hbranch ys hy
    exact hc ys (children_nodup hn hne (sharpChildren_subset hy)) hchild l hsmall (hys.symm ▸ next)

theorem rejectSharp_sound {w lower : ℕ} {t : BitVec w}
    {closed : List (BitVec w) → Bool}
    (hc : ∀ ys, ys.Nodup → closed ys = true → NoTrimThrough t lower ys)
    {xs : List (BitVec w)} (hn : xs.Nodup) (hcheck : rejectSharp closed t lower xs = true) :
    NoTrimThrough t (lower + 1) xs :=
  fun _ hl ht => rejectSharp_refutes hc hn rfl hl ht hcheck

def CutSound {w : ℕ} (t : BitVec w) (cut : ℕ → List (BitVec w) → Bool) : Prop :=
  ∀ xs l budget, l ≤ budget → xs.Nodup → Trim t l xs.toFinset → cut budget xs = true

def cutReject {w : ℕ} (cut : ℕ → List (BitVec w) → Bool) (t : BitVec w)
    (budget : ℕ) (xs : List (BitVec w)) : Bool :=
  cheapReject (fun _ => true) t budget xs || !cut budget xs

theorem cutReject_sound {w budget : ℕ} {t : BitVec w}
    {cut : ℕ → List (BitVec w) → Bool} (hp : CutSound t cut)
    {xs : List (BitVec w)} (hn : xs.Nodup) (h : cutReject cut t budget xs = true) :
    NoTrimThrough t budget xs := by
  rcases Bool.or_eq_true_iff.mp h with hb | hb
  · exact cheapReject_sound (fun _ _ _ => rfl) hn hb
  · intro l hl ht
    have pass := hp xs l budget hl hn ht
    simp [pass] at hb

theorem noReach_of_needed {w budget : ℕ} {t : BitVec w} {xs : List (BitVec w)}
    {p : List (BitVec w) → Bool} (hp : PruneSound t p)
    (needed : ∀ x ∈ xs, p (xs.filter fun y => decide (y ≠ x)) = false)
    (bad : NoTrimThrough t budget xs) : ¬ Reach xs.toFinset budget t := by
  intro reach
  obtain ⟨l, hl, b, hb, ht⟩ := trim_of_reach reach
  have hsub : xs.toFinset ⊆ b := by
    intro x hx
    by_contra hmiss
    have hfilter : b ⊆ (xs.filter fun y => decide (y ≠ x)).toFinset := by
      intro y hy
      have hne : y ≠ x := fun e => hmiss (e ▸ hy)
      simp [hne, List.mem_toFinset.mp (hb hy)]
    have hpass := hp _ l (reach_mono (trim_reach ht) hfilter)
    rw [needed x (List.mem_toFinset.mp hx)] at hpass
    contradiction
  exact bad l hl ((Finset.Subset.antisymm hsub hb).symm ▸ ht)

variable {w : ℕ}

private def rowDifferences (d : ℕ) (x : BitVec w) : BitVec w :=
  x ^^^ x.rotateRight d

private def differenceCoverage (d : ℕ) (xs : List (BitVec w)) : BitVec w :=
  xs.foldl (fun seen x => seen ||| rowDifferences d x) 0

def separated (shifts : List ℕ) (xs : List (BitVec w)) (target : BitVec w) : Bool :=
  shifts.all fun d =>
    let needed := rowDifferences d target
    (needed &&& differenceCoverage d xs) == needed

private def rotatedIndex (w d i : ℕ) : ℕ :=
  if i < w - (d % w) then (d % w) + i else i - (w - (d % w))

private theorem rotatedIndex_lt (d : ℕ) {i : ℕ} (hi : i < w) :
    rotatedIndex w d i < w := by
  unfold rotatedIndex
  split <;> omega

private theorem rowDifferences_bit_false (d i : ℕ) (x : BitVec w) (hi : i < w) :
    (rowDifferences d x).getLsbD i = false ↔
      x.getLsbD i = x.getLsbD (rotatedIndex w d i) := by
  have hRotated : (x.rotateRight d).getLsbD i = x.getLsbD (rotatedIndex w d i) := by
    rw [BitVec.getLsbD_rotateRight]
    by_cases h : i < w - (d % w) <;> simp [rotatedIndex, hi, h]
  rw [rowDifferences, BitVec.getLsbD_xor, hRotated]
  cases x.getLsbD i <;> cases x.getLsbD (rotatedIndex w d i) <;> decide

private theorem foldl_coverage_bit_false (xs : List (BitVec w)) (d i : ℕ) (acc : BitVec w) :
    (xs.foldl (fun seen x => seen ||| rowDifferences d x) acc).getLsbD i = false ↔
      acc.getLsbD i = false ∧ ∀ x ∈ xs, (rowDifferences d x).getLsbD i = false := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, BitVec.getLsbD_or, Bool.or_eq_false_iff,
      List.forall_mem_cons, and_assoc]

private theorem reach_agree_on_rows {a : Finset (BitVec w)} {k : ℕ} {target : BitVec w}
    (hReach : Reach a k target) {i j : ℕ} (hi : i < w) (hj : j < w)
    (hAgree : ∀ x ∈ a, x.getLsbD i = x.getLsbD j) :
    target.getLsbD i = target.getLsbD j := by
  induction hReach with
  | done hx => exact hAgree _ hx
  | step hMove _ ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · cases hMove with
      | neg x hx =>
        simp only [BitVec.getLsbD_not, hi, hj, decide_true, Bool.true_and, hAgree x hx]
      | meet x y hx hy => simp only [BitVec.getLsbD_and, hAgree x hx, hAgree y hy]
      | join x y hx hy => simp only [BitVec.getLsbD_or, hAgree x hx, hAgree y hy]
    · exact hAgree z hz

private theorem covered_of_reach {xs : List (BitVec w)} {k : ℕ} {target : BitVec w}
    (d : ℕ) (hReach : Reach xs.toFinset k target) :
    rowDifferences d target &&& differenceCoverage d xs = rowDifferences d target := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases hSeen : (differenceCoverage d xs).getLsbD i with
  | false =>
    have hInputs := ((foldl_coverage_bit_false xs d i 0).mp hSeen).2
    have hAgree : ∀ x ∈ xs.toFinset, x.getLsbD i = x.getLsbD (rotatedIndex w d i) := by
      intro x hx
      exact (rowDifferences_bit_false d i x hi).mp (hInputs x (List.mem_toFinset.mp hx))
    have hTarget := (rowDifferences_bit_false d i target hi).mpr
      (reach_agree_on_rows hReach hi (rotatedIndex_lt d hi) hAgree)
    simp only [Bool.and_false, hTarget]
  | true => simp only [Bool.and_true]

theorem separated_of_reach (shifts : List ℕ) {xs : List (BitVec w)} {k : ℕ} {target : BitVec w}
    (hReach : Reach xs.toFinset k target) : separated shifts xs target = true := by
  unfold separated
  rw [List.all_eq_true]
  intro d _
  exact beq_iff_eq.mpr (covered_of_reach d hReach)

theorem trim_tight_closed {w k : ℕ} {t : BitVec w} {b : Finset (BitVec w)}
    {P : BitVec w → Prop} (h : Trim t k b) (tight : b.card = k+1)
    (meet : ∀ x y, P x → P y → P (x &&& y)) (join : ∀ x y, P x → P y → P (x ||| y))
    (base : ∀ x ∈ b, P x) : P t := by
  induction h with
  | done => exact base _ (by simp)
  | @step k b e order used fresh rest ih =>
    have he := Finset.card_erase_of_mem used
    have hu := Finset.card_union_le (b.erase e.value) e.args.toFinset
    have lim := trim_card rest
    have bp : 0 < b.card := Finset.card_pos.mpr ⟨_,used⟩
    have hd : e.args.toFinset.card ≤ 2 := by
      cases e <;> simp [StepExpr.args] <;> apply Finset.card_le_two
    change ((b.erase e.value) ∪ e.args.toFinset).card = _ at tight
    have nneed : e.args.toFinset.card = 2 := by omega
    have nt : b.card = k+1 := by omega
    apply ih nt
    intro q hq
    by_cases eq : q = e.value
    · subst q
      have par (x) (hx : x ∈ e.args) : P x :=
        base x (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
      cases e with
      | neg x => simp [StepExpr.args] at nneed
      | meet x y => exact meet _ _ (par x (by simp [StepExpr.args])) (par y (by simp [StepExpr.args]))
      | join x y => exact join _ _ (par x (by simp [StepExpr.args])) (par y (by simp [StepExpr.args]))
    · exact base q (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨eq,hq⟩))

def directionalGap {w : ℕ} (d : ℕ) (x : BitVec w) : BitVec w :=
  x &&& ~~~(x.rotateRight d)

def monotoneCoverage {w : ℕ} (d : ℕ) (xs : List (BitVec w)) (t : BitVec w) : Bool :=
  let needed := directionalGap d t
  (needed &&& xs.foldl (fun acc x => acc ||| directionalGap d x) 0) == needed

theorem gap_zero {w : ℕ} (d i : ℕ) (x : BitVec w) (hi : i < w) :
    (directionalGap d x).getLsbD i = false ↔
      (x.getLsbD i = true → x.getLsbD (rotatedIndex w d i) = true) := by
  have hrot : (x.rotateRight d).getLsbD i = x.getLsbD (rotatedIndex w d i) := by
    rw [BitVec.getLsbD_rotateRight]
    by_cases h : i < w - (d % w) <;> simp [rotatedIndex,hi,h]
  simp only [directionalGap,BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true hi,
    Bool.true_and,hrot]
  cases x.getLsbD i <;> cases x.getLsbD (rotatedIndex w d i) <;> decide

theorem directional_fold {w : ℕ} (xs : List (BitVec w)) (d i : ℕ) (acc : BitVec w) :
    (xs.foldl (fun seen x => seen ||| directionalGap d x) acc).getLsbD i = false ↔
      acc.getLsbD i = false ∧ ∀ x ∈ xs, (directionalGap d x).getLsbD i = false := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,BitVec.getLsbD_or,Bool.or_eq_false_iff,List.forall_mem_cons,
      and_assoc]

theorem monotoneCoverage_tight {w k : ℕ} {xs : List (BitVec w)} {t : BitVec w}
    (d : ℕ) (h : Trim t k xs.toFinset) (tight : xs.toFinset.card = k+1) :
    monotoneCoverage d xs t = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  cases cc : (xs.foldl (fun seen x => seen ||| directionalGap d x) 0).getLsbD i with
  | true => simp only [Bool.and_true]
  | false =>
    let j := rotatedIndex w d i
    let P := fun x : BitVec w => x.getLsbD i = true → x.getLsbD j = true
    have inputs := ((directional_fold xs d i 0).mp cc).2
    have pm (x y : BitVec w) (hx : P x) (hy : P y) : P (x &&& y) := by
      simp only [P,BitVec.getLsbD_and,Bool.and_eq_true_iff] at *
      exact fun ⟨a,b⟩ => ⟨hx a,hy b⟩
    have po (x y : BitVec w) (hx : P x) (hy : P y) : P (x ||| y) := by
      simp only [P,BitVec.getLsbD_or,Bool.or_eq_true_iff] at *
      exact Or.imp hx hy
    have target : P t := trim_tight_closed h tight pm po (fun x hx =>
      (gap_zero d i x hi).mp (inputs x (List.mem_toFinset.mp hx)))
    have hz := (gap_zero d i t hi).mpr target
    simp only [Bool.and_false,hz]

def tightFilter {w : ℕ} (d : ℕ) (t : BitVec w) (k : ℕ) (xs : List (BitVec w)) : Bool :=
  if xs.length = k+1 then monotoneCoverage d xs t else separated [d] xs t

theorem tightFilter_ok {w l k : ℕ} {t : BitVec w} (d : ℕ) (xs : List (BitVec w))
    (hl : l ≤ k) (nodup : xs.Nodup) (h : Trim t l xs.toFinset) :
    tightFilter d t k xs = true := by
  unfold tightFilter
  split
  · rename_i eq
    have card := List.toFinset_card_of_nodup nodup
    have bound := trim_card h
    exact monotoneCoverage_tight d h (by omega)
  · exact separated_of_reach [d] (trim_reach h)

inductive MemoTree (α : Type) where
  | leaf (value : α)
  | fork (even odd : MemoTree α)

def MemoTree.get {α : Type} : MemoTree α → ℕ → α
  | .leaf x, _ => x
  | .fork even odd, n =>
    if n % 2 = 0 then even.get (n / 2) else odd.get (n / 2)

structure IndexedBuckets where
  size : ℕ
  tree : MemoTree (List ℕ)

def IndexedBuckets.get (buckets : IndexedBuckets) (i : ℕ) : List ℕ :=
  if i < buckets.size then buckets.tree.get i else []

def indexedEmpty : IndexedBuckets := ⟨0, .leaf []⟩

def indexedUnpack {w : ℕ} (columns : MemoTree (BitVec w)) (code : ℕ) : List (BitVec w) :=
  (List.range (code % 16)).map fun i => columns.get (code / 2 ^ (4 + 12 * i) % 4096)

def indexedHash {w : ℕ} (xs : List (BitVec w)) : ℕ :=
  xs.foldl (fun acc x =>
    let v := x.toNat
    let h := (v + v / 524288 + v / 137438953472 + v / 144115188075855872) % 65536
    acc + h * (2 * h + 1)) 0

def IndexedSound {w : ℕ} (t : BitVec w) (columns : MemoTree (BitVec w))
    (budget : ℕ) (buckets : IndexedBuckets) : Prop :=
  ∀ i < buckets.size, ∀ code ∈ buckets.tree.get i,
    NoTrimThrough t budget (indexedUnpack columns code)

theorem indexedEmpty_sound {w budget : ℕ} {t : BitVec w} {columns : MemoTree (BitVec w)} :
    IndexedSound t columns budget indexedEmpty := by
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

def indexedLookup {w : ℕ} (columns : MemoTree (BitVec w)) (memo : IndexedBuckets)
    (xs : List (BitVec w)) : Bool :=
  (memo.get (indexedHash xs % memo.size)).any fun code =>
    decide (code % 16 = xs.length) && sameFrontier xs (indexedUnpack columns code)

theorem indexedLookup_sound {w budget : ℕ} {t : BitVec w} {columns : MemoTree (BitVec w)}
    {memo : IndexedBuckets} {xs : List (BitVec w)}
    (hknown : IndexedSound t columns budget memo)
    (h : indexedLookup columns memo xs = true) : NoTrimThrough t budget xs := by
  unfold indexedLookup IndexedBuckets.get at h
  split at h
  · rename_i hi
    obtain ⟨code, hm, hok⟩ := List.any_eq_true.mp h
    have hset := sameFrontier_toFinset (Bool.and_eq_true_iff.mp hok).2
    intro l hl hTrim
    exact hknown _ hi code hm l hl (hset ▸ hTrim)
  · simp at h

def indexedChild {w : ℕ} (cut : ℕ → List (BitVec w) → Bool) (t : BitVec w)
    (columns : MemoTree (BitVec w)) (memo : IndexedBuckets) (lower : ℕ)
    (xs : List (BitVec w)) : Bool :=
  cutReject cut t lower xs || indexedLookup columns memo xs

theorem indexedChild_sound {w lower : ℕ} {t : BitVec w}
    {cut : ℕ → List (BitVec w) → Bool} {columns : MemoTree (BitVec w)}
    {memo : IndexedBuckets} (hp : CutSound t cut) (hm : IndexedSound t columns lower memo)
    (xs : List (BitVec w)) (hn : xs.Nodup) (h : indexedChild cut t columns memo lower xs = true) :
    NoTrimThrough t lower xs := by
  rcases Bool.or_eq_true_iff.mp h with hc | hc
  · exact cutReject_sound hp hn hc
  · exact indexedLookup_sound hm hc

def indexedSlice (buckets : IndexedBuckets) (start count : ℕ) : List ℕ :=
  (List.range count).flatMap fun i => buckets.get (start + i)

def checkIndexedSlice {w : ℕ} (cut : ℕ → List (BitVec w) → Bool) (t : BitVec w)
    (columns : MemoTree (BitVec w)) (memo buckets : IndexedBuckets) (lower start count : ℕ) : Bool :=
  (indexedSlice buckets start count).all fun code =>
    let xs := indexedUnpack columns code
    decide xs.Nodup && rejectSharp (indexedChild cut t columns memo lower) t lower xs

theorem checkIndexedTable_sound {w lower chunks chunkSize : ℕ} {t : BitVec w}
    {cut : ℕ → List (BitVec w) → Bool} {columns : MemoTree (BitVec w)}
    {memo buckets : IndexedBuckets} (hp : CutSound t cut) (hm : IndexedSound t columns lower memo)
    (hpositive : 0 < chunkSize) (hsize : buckets.size ≤ chunks * chunkSize)
    (hchecks : ∀ i < chunks,
      checkIndexedSlice cut t columns memo buckets lower (i * chunkSize) chunkSize = true) :
    IndexedSound t columns (lower + 1) buckets := by
  intro idx hidx code hcode
  have hc : idx / chunkSize < chunks :=
    (Nat.div_lt_iff_lt_mul hpositive).mpr (lt_of_lt_of_le hidx hsize)
  have hmem : code ∈ indexedSlice buckets (idx / chunkSize * chunkSize) chunkSize := by
    apply List.mem_flatMap.mpr
    refine ⟨idx % chunkSize, List.mem_range.mpr (Nat.mod_lt _ hpositive), ?_⟩
    rw [Nat.div_add_mod']
    simpa only [IndexedBuckets.get, hidx, ite_true] using hcode
  obtain ⟨hnd, hproof⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (hchecks _ hc) code hmem)
  exact rejectSharp_sound (indexedChild_sound hp hm) (of_decide_eq_true hnd) hproof

abbrev core5Rows : List (Fin 32) := [6, 6, 6, 6, 6, 6, 6, 7, 7, 9, 9, 9, 9, 9, 9, 9, 11, 11, 13, 13, 14, 14, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20, 20, 20, 20, 21, 24, 24, 24, 24, 24, 24, 26, 28, 2, 3, 4, 5, 10, 12, 16, 3, 5, 1, 3, 5, 8, 10, 12, 16, 3, 10, 5, 12, 10, 12, 1, 3, 5, 10, 12, 16, 2, 3, 5, 10, 12, 16, 3, 3, 4, 5, 10, 12, 16, 5, 3, 5, 8, 10, 12, 16, 10, 12]
def core5Basis : List (BitVec 100) := [17545778312956014134693986176, 361849378102657288405102297599, 726290089142387151910158991871, 1090323060804293545690937687552, 159704087627065095965391192064]
def core5Target : BitVec 100 := 1125899906842623
def core5Columns : MemoTree (BitVec 100) :=
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 0) (.leaf 376645713925167245166356987392))
                (.fork (.leaf 17545778312956860741199069056) (.leaf 1083128762434376349582771552767)))
              (.fork
                (.fork (.leaf 5010402579212342650262978944) (.leaf 726290089142387151927338861055))
                (.fork (.leaf 356838673291989197672616558080) (.leaf 1107946210369709401857102708735))))
            (.fork
              (.fork
                (.fork (.leaf 567313640194048) (.leaf 713677346879126300524581748224))
                (.fork (.leaf 159704087627065095965391978496) (.leaf 1090323060804293547924316487168)))
              (.fork
                (.fork (.leaf 12612742263260851385580651007) (.leaf 733484387512304348018322177536))
                (.fork (.leaf 361849378102657290604125553151) (.leaf 1262639890694618367176359280639)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 2199023255552) (.leaf 536350103783687244805956435968))
                (.fork (.leaf 17623451796871883558703071231) (.leaf 1090323060804293545690937687552)))
              (.fork
                (.fork (.leaf 12535371010801009354109354495) (.leaf 726290089142387710479510012415))
                (.fork (.leaf 361849378102657006896034284031) (.leaf 1250027148431357520154468548096))))
            (.fork
              (.fork
                (.fork (.leaf 1123718327697408) (.leaf 726290089142386584596518797823))
                (.fork (.leaf 172316834613267765073278926848) (.leaf 1090400734288208293613085393023)))
              (.fork
                (.fork (.leaf 17545778312956014134697131904) (.leaf 893265846391828160115281756160))
                (.fork (.leaf 361849378102658130631273415167) (.leaf 1267650600228229399280235839487))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 1048064) (.leaf 516542760919054012163030188032))
                (.fork (.leaf 17545778312957137801217834880) (.leaf 1090323060804292982740984266240)))
              (.fork
                (.fork (.leaf 5010704810668090732486590975) (.leaf 726290089142387433419227005439))
                (.fork (.leaf 356838673291990037699500178944) (.leaf 1107946512601164587040380026879))))
            (.fork
              (.fork
                (.fork (.leaf 848822711353855) (.leaf 713677346879126859076488658432))
                (.fork (.leaf 159781761110979841671072579711) (.leaf 1090323060804293550088715763200)))
              (.fork
                (.fork (.leaf 17545778312956014117514116992) (.leaf 873381434506190833540019257344))
                (.fork (.leaf 361849378102657855718742491647) (.leaf 1267572926744313532072694120320)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 281509068013568) (.leaf 553895882096643258940650422144))
                (.fork (.leaf 159704087627065093748923826176) (.leaf 1090323060804293545725028990464)))
              (.fork
                (.fork (.leaf 12535371010801574468726292991) (.leaf 731223125192082314659274686336))
                (.fork (.leaf 361849378102657288405102100991) (.leaf 1255037853242025610852863836159))))
            (.fork
              (.fork
                (.fork (.leaf 5010402579212061158375686016) (.leaf 726290089142387151910158205439))
                (.fork (.leaf 177327539423936977307625849343) (.leaf 1102858431815094555045043109760)))
              (.fork
                (.fork (.leaf 17545778312956295626585276415) (.leaf 910811624704784174249975742336))
                (.fork (.leaf 374384451604945211807309496192) (.leaf 0)))))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 196608) (.leaf 381656423458777720934793215488))
                (.fork (.leaf 17545778312957135636554317696) (.leaf 1088139471967987383937471086591)))
              (.fork
                (.fork (.leaf 5010407302155004780587777536) (.leaf 726290089142387151927603363839))
                (.fork (.leaf 356838673291989197706707010047) (.leaf 1107946512601164305531312013311))))
            (.fork
              (.fork
                (.fork (.leaf 567331084304384) (.leaf 713677346879126304888268259839))
                (.fork (.leaf 159704087627065095965394337792) (.leaf 1090323060804293550054624460799)))
              (.fork
                (.fork (.leaf 17545778312956011918226620288) (.leaf 746097134498507298635277729280))
                (.fork (.leaf 361849378102657290604390645759) (.leaf 1262640192926074396716115427839)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 2216468413952) (.leaf 541360511085842249586547359743))
                (.fork (.leaf 159704087627064528651750998016) (.leaf 1090323060804293545690937688063)))
              (.fork
                (.fork (.leaf 12535371010801009371550580608) (.leaf 726290089142387710496157204991))
                (.fork (.leaf 361849378102657288387922428415) (.leaf 1250104821915273387362010267263))))
            (.fork
              (.fork
                (.fork (.leaf 1125865547104256) (.leaf 726290089142387149711135736319))
                (.fork (.leaf 177327539423935855805765517823) (.leaf 1095333463383505606849312325504)))
              (.fork
                (.fork (.leaf 17545778312956295609670696832) (.leaf 905801222125572113091604054015))
                (.fork (.leaf 361849378102658132795672691199) (.leaf 1267650600228229401496702157311))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 3146239) (.leaf 534088841463466053638457131007))
                (.fork (.leaf 17623149565415856166166069247) (.leaf 1090323060804293545690934541824)))
              (.fork
                (.fork (.leaf 12535371010801009354106208640) (.leaf 726290089142387710462065902079))
                (.fork (.leaf 356838975523445227246727463423) (.leaf 1107946512601165427033172344831))))
            (.fork
              (.fork
                (.fork (.leaf 1121501861379584) (.leaf 713754718131586142556052783615))
                (.fork (.leaf 164714797160675004420188012544) (.leaf 1090323363035749575265049640575)))
              (.fork
                (.fork (.leaf 17545778312956014134693985792) (.leaf 891004584071606685325053657087))
                (.fork (.leaf 361849378102658128431985918463) (.leaf 1267650600228228834183063011327)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 283708355510272) (.leaf 713677346879126300524581486592))
                (.fork (.leaf 159704087627065095965391192448) (.leaf 1090323060804293547889960943104)))
              (.fork
                (.fork (.leaf 12535375733743952976319348224) (.leaf 731300496444542156690746769407))
                (.fork (.leaf 361849378102657288405103084031) (.leaf 1255115224494485448520384053759))))
            (.fork
              (.fork
                (.fork (.leaf 5010402579212063357662331264) (.leaf 726290089142387151910159188479))
                (.fork (.leaf 356838673291989197672615706624) (.leaf 1107868839117249559825630625664)))
              (.fork
                (.fork (.leaf 17545778312956579249310924672) (.leaf 1070516020171115498197194047488))
                (.fork (.leaf 374384753836401241381421449215) (.leaf 0))))))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 384) (.leaf 381656418735835335898845937663))
                (.fork (.leaf 17545778312956860741202214911) (.leaf 1088139467245044440315258143231)))
              (.fork
                (.fork (.leaf 5010402579212342650266124799) (.leaf 726290089142387151927603102207))
                (.fork (.leaf 356838673291989197706707009536) (.leaf 1107946507878222487809001783295))))
            (.fork
              (.fork
                (.fork (.leaf 567313643340287) (.leaf 713677346879126304888268259328))
                (.fork (.leaf 159704087627065095965392240128) (.leaf 1090323060804293550054624460288)))
              (.fork
                (.fork (.leaf 17545773590013070512481042816) (.leaf 746097129775565199403902631935))
                (.fork (.leaf 361849378102657290604389794303) (.leaf 1262639895417561310764216614400)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 2216467365888) (.leaf 541360511085842249586544213504))
                (.fork (.leaf 159704087627063974463530860544) (.leaf 1090323060804293545690937687936)))
              (.fork
                (.fork (.leaf 12535371010801009371550318976) (.leaf 726290089142387710479510274047))
                (.fork (.leaf 361849378102657006930125586943) (.leaf 1250104821915273387362009219199))))
            (.fork
              (.fork
                (.fork (.leaf 1123718328745472) (.leaf 726290089142386588960205570559))
                (.fork (.leaf 177249865940021107883617812352) (.leaf 1090400734288209415114946772607)))
              (.fork
                (.fork (.leaf 17545778312956014134697132031) (.leaf 905801222125572113091600907776))
                (.fork (.leaf 361849378102658130631274266623) (.leaf 1267650600228229401496700059136))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 3145728) (.leaf 521553465729722102861425476095))
                (.fork (.leaf 17546080544412043708805939199) (.leaf 1090323060804293264215960976896)))
              (.fork
                (.fork (.leaf 5010704810668090732489736703) (.leaf 726290089142387433419491246591))
                (.fork (.leaf 356838975523445227246727463039) (.leaf 1107946512601164872844952207359))))
            (.fork
              (.fork
                (.fork (.leaf 1121501860331520) (.leaf 713754718131586142556052783231))
                (.fork (.leaf 164714490206277157106586157440) (.leaf 1090323060804293550088715763711)))
              (.fork
                (.fork (.leaf 17545778312956014134692938112) (.leaf 885994176769451680561909989887))
                (.fork (.leaf 361849378102657855719006732799) (.leaf 1267650600228228279994842873855)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 281509071159807) (.leaf 553973253349103100972121718783))
                (.fork (.leaf 159704087627065095965391192064) (.leaf 1090323060804293545725028990975)))
              (.fork
                (.fork (.leaf 12535375733743952976319151616) (.leaf 731300491721599213068533826047))
                (.fork (.leaf 361849378102657288405102297599) (.leaf 1255037857964968550111125700096))))
            (.fork
              (.fork
                (.fork (.leaf 5010402579212061158377980415) (.leaf 726290089142387151910158991871))
                (.fork (.leaf 179511132983184961181445062144) (.leaf 1102935803067554397076515192831)))
              (.fork
                (.fork (.leaf 17545778312956577084647407488) (.leaf 910811926936240203824087498751))
                (.fork (.leaf 374384749113458297759208505855) (.leaf 0)))))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 786432) (.leaf 381656423458778002443864375295))
                (.fork (.leaf 17545778312957135653465751424) (.leaf 1090323060804292424189077356032)))
              (.fork
                (.fork (.leaf 5010407302155004780588563968) (.leaf 726290089142387433385135702527))
                (.fork (.leaf 356838673291990037699499327488) (.leaf 1107946512601164307747779379199))))
            (.fork
              (.fork
                (.fork (.leaf 848822708207616) (.leaf 713677346879126859076488396800))
                (.fork (.leaf 159704087627065095965394338303) (.leaf 1090323060804293550072068570624)))
              (.fork
                (.fork (.leaf 17545778312956011935670730624) (.leaf 746097134498507865948921069567))
                (.fork (.leaf 361849378102657851355055718911) (.leaf 1262640197649017340338328370815)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 281474976710656) (.leaf 541360511085842816900184407552))
                (.fork (.leaf 159704087627064814456323178496) (.leaf 1090323060804293545708117556736)))
              (.fork
                (.fork (.leaf 12535371010801574468723147136) (.leaf 726290093865330095532371935231))
                (.fork (.leaf 361849378102657288405099151360) (.leaf 1250104821915273389578476585087))))
            (.fork
              (.fork
                (.fork (.leaf 5010402579212061158374834560) (.leaf 726290089142387151910155845632))
                (.fork (.leaf 177327539423935855805766565887) (.leaf 1095333765614961636423424278527)))
              (.fork
                (.fork (.leaf 17545778312956295626582130560) (.leaf 905801222125572394600668921344))
                (.fork (.leaf 361849382825600232027315240959) (.leaf 1267650600228229401496703205375))))))
        (.fork
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 17179869184) (.leaf 534166212715925053478381224447))
                (.fork (.leaf 17623451796871881342234657279) (.leaf 1090323060804293545690936639488)))
              (.fork
                (.fork (.leaf 12535371010801009354106470272) (.leaf 726290089142387710462066163711))
                (.fork (.leaf 361849075871201258830990344576) (.leaf 1247843554872108687457941127679))))
            (.fork
              (.fork
                (.fork (.leaf 1121535951634432) (.leaf 726212717889927309878686908800))
                (.fork (.leaf 172239458637866103120474145152) (.leaf 1090400432056753387722409770623)))
              (.fork
                (.fork (.leaf 17545778312956014134693986176) (.leaf 891004886303062156330347004415))
                (.fork (.leaf 361849378102658128431986769919) (.leaf 1267650600228229119987635191807)))))
          (.fork
            (.fork
              (.fork
                (.fork (.leaf 562949953421312) (.leaf 713677346879126300524581487103))
                (.fork (.leaf 159704087627065095965391388672) (.leaf 1090323060804293547907405053440)))
              (.fork
                (.fork (.leaf 12612742263260851385577505279) (.leaf 733484387512304348018321980928))
                (.fork (.leaf 361849378102657288405103149055) (.leaf 1255115229217428392142596996735))))
            (.fork
              (.fork
                (.fork (.leaf 5010402579212063357663182720) (.leaf 726290089142387151910159253503))
                (.fork (.leaf 356838673291989197672615707135) (.leaf 1107869141348705589399742578687)))
              (.fork
                (.fork (.leaf 17545778312956579249314070527) (.leaf 1075526724981783588929680638463))
                (.fork (.leaf 376645713925167245166356200960) (.leaf 0))))))))
def core5Cut : ℕ → List (BitVec 100) → Bool := tightFilter 50 core5Target

theorem core5CutSound : CutSound core5Target core5Cut :=
  fun xs _ _ hl hn ht => tightFilter_ok 50 xs hl hn ht

def core5Table2 : IndexedBuckets := ⟨1,
  .leaf [57182192499, 53692531731, 45372736787, 42152297747]⟩

def core5Check2 (i : ℕ) : Bool :=
  checkIndexedSlice core5Cut core5Target core5Columns indexedEmpty core5Table2 1
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check2_0 : core5Check2 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Check2All (i : ℕ) (hi : i < 1) : core5Check2 i = true := by
  have h : (List.range 1).all core5Check2 = true := by
    rw [show List.range 1 = [0] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      core5Check2_0]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Sound2 : IndexedSound core5Target core5Columns 2 core5Table2 := by
  exact checkIndexedTable_sound (chunks := 1) (chunkSize := 4) core5CutSound
    indexedEmpty_sound (by decide) (by decide) core5Check2All

def core5Table3 : IndexedBuckets := ⟨16,
  .fork
    (.fork
      (.fork
        (.fork
          (.leaf [219949041583412])
          (.leaf [229827195110260, 227641058460948, 219945550808340, 219945819243796, 244133733008660, 219944477328660]))
        (.fork (.leaf [219954139038612, 219931590460388]) (.leaf [219933469508468, 219945819571412])))
      (.fork
        (.fork
          (.leaf [219922999279716, 219922999148756, 172652590334356, 222153162294132, 243050862150548, 230926706344948, 240835735979220, 222148064838868])
          (.leaf [172655274689396]))
        (.fork
          (.leaf [233117138223204, 229818603339988, 224342521873268, 219946354410356, 222153161900948, 219944475362228, 245233244505364])
          (.leaf [224321045201172, 219922998952212, 219922998690116, 243050862543732]))))
    (.fork
      (.fork
        (.fork
          (.leaf [219924609302852, 230926706738036, 240835199108372])
          (.leaf [219954407474036, 244134269879508]))
        (.fork
          (.leaf [])
          (.leaf [219954139038580, 247443808781172, 219944475362244, 244133732877588, 244134269748500])))
      (.fork
        (.fork
          (.leaf [184747217977412, 172655542861892, 182548194721956, 172655005991076, 177050636583268, 172653663813988, 172652590072212, 246332756133140, 243038784652564, 219944477394196])
          (.leaf [183650390705012, 225442033501044]))
        (.fork
          (.leaf [219931590460404])
          (.leaf [182548194984820, 183647706612596, 172655006253940, 225442033107908, 172652590335012, 243038784783572]))))⟩

def core5Check3 (i : ℕ) : Bool :=
  checkIndexedSlice core5Cut core5Target core5Columns core5Table2 core5Table3 2
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check3_0 : core5Check3 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check3_1 : core5Check3 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check3_2 : core5Check3 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check3_3 : core5Check3 3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Check3All (i : ℕ) (hi : i < 4) : core5Check3 i = true := by
  have h : (List.range 4).all core5Check3 = true := by
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      core5Check3_0, core5Check3_1, core5Check3_2, core5Check3_3]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Sound3 : IndexedSound core5Target core5Columns 3 core5Table3 := by
  exact checkIndexedTable_sound (chunks := 4) (chunkSize := 4) core5CutSound
    core5Sound2 (by decide) (by decide) core5Check3All

def core5Table4 : IndexedBuckets := ⟨64,
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork (.leaf []) (.leaf [999971769866584133, 900847489496055909, 986460970984473461]))
            (.fork
              (.leaf [])
              (.leaf [900892578064171925, 995515449238946709, 900892578064171973, 900894781652927701])))
          (.fork
            (.fork (.leaf [900911282648974549]) (.leaf [900839792915120229, 995468170239214453]))
            (.fork
              (.leaf [900892578064433301])
              (.leaf [900932151891525733, 900839792915185941, 900892578064368501, 900892578064434037, 900894777087689589]))))
        (.fork
          (.fork
            (.fork
              (.leaf [932417775455764645, 986460970984210597, 900839792914661653, 995468170775823221, 1045079247282832789])
              (.leaf [900932153502007397, 900839794525274373]))
            (.fork
              (.leaf [900911274325246053, 900892578332607349, 900892578601042805, 900894777624298357])
              (.leaf [900898075622310053, 900884881482777461, 900892580748526453])))
          (.fork
            (.fork (.leaf [900896976110682181, 995468170238951589]) (.leaf [900911282648843541]))
            (.fork
              (.leaf [932417775455764549, 900892578064171173, 900892578064565109, 995515449239339893])
              (.leaf [999971770403192901, 900892579137912901, 941372189560995941, 900892579406349173])))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [900804602634633317, 900804602634436821, 900892579943220085, 900918966343238629, 900896976111469781])
              (.leaf [995536331368497253, 900892581553832821]))
            (.fork
              (.leaf [900892578064171749, 932417775456552149])
              (.leaf [945875789188366613, 707185010011472229, 900892579138700501])))
          (.fork
            (.fork
              (.leaf [1004475369493692485, 900892578064172005, 900892578064172037])
              (.leaf [707203709226778981, 900892578064172101]))
            (.fork
              (.leaf [900892580211655541])
              (.leaf [918906967982276709, 900900266054189157, 900892569473056869, 900892569472794837, 900900266054189269, 995515440647569621, 900892575111381877, 900892576185123701, 900918968222286709, 918906983016104821, 900900281088017269, 900892584506622901, 900892578064172117, 900892578064172165]))))
        (.fork
          (.fork
            (.fork
              (.leaf [909939351146135653, 900892571083407557, 900932153503449973, 900932173368066933, 1000019061753316629])
              (.leaf []))
            (.fork
              (.leaf [950432173965247349, 941451362989572981])
              (.leaf [1045017661744677749, 1045007768555946869, 1045007766140027941, 999971769866585301])))
          (.fork
            (.fork (.leaf []) (.leaf [900804602634502341, 900932151891394837, 707196004054008165]))
            (.fork
              (.leaf [941424974710506357, 954935773592617845])
              (.leaf [900892578064171685, 900839792914662149, 900891478552544117, 909899777318912885, 923410576201024373, 963942972847358837, 977453771729470325]))))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [999973968889577541, 932417775455765365, 936921375083135861, 986463170007466869, 909918469016585077, 900892581016961909, 909899777319306101])
              (.leaf [1013529839157051493, 900932151891394773, 999971769866322277, 900892579137913717]))
            (.fork
              (.leaf [900892569473122517, 900904672692077429])
              (.leaf [900896976110682997, 900898075622310773, 900901374157194101])))
          (.fork
            (.fork
              (.leaf [900892578064171829, 900889279529288565, 932417776529507189])
              (.leaf [999971769866322085, 927914175828394869, 900892578869478261]))
            (.fork
              (.leaf [900892569472795157, 900892569472795221, 900839792914662085, 900892578064171845, 900892578064171877, 900892576990430069, 900892577258865525, 900892577795736437, 900888180017660789, 882878179554689909, 887381779182060405, 905396177691542389, 914403376946283381, 918906976573653877, 900893677575799669, 900894777087427445, 900895876599055221, 932422173502276469, 900899175133938549, 900900274645566325, 918914673155048309, 900914568296727413, 900892579674784629, 900902476084740981, 900892583432881013, 900892578064237429, 900892578064302965, 900932179813794677, 900892578064171941, 900892578064171957, 918906976573653941, 900900274645566389, 900892578064171989, 900902473668822053, 900892580480091173])
              (.leaf [707185015113188213, 707227898482590581, 900902473668821877, 900903573180449653, 900906871715332981, 900896977184424821, 900892580480090997, 900892578064172069, 900892578064172085]))))
        (.fork
          (.fork
            (.fork
              (.leaf [986460975547613253, 900907971226960757, 999971769866584949, 900892582627967861])
              (.leaf []))
            (.fork (.leaf [900892581822268277, 909899777318912917]) (.leaf [])))
          (.fork
            (.fork
              (.leaf [900916767319982965, 900892578064172021])
              (.leaf [900847489496056085, 900858484612333845, 219954139038580]))
            (.fork
              (.leaf [244133732877588])
              (.leaf [900933251403022437, 900911261170467029, 900892571083407573, 900892583969751925])))))
      (.fork
        (.fork
          (.fork
            (.fork (.leaf [900932160483165045]) (.leaf []))
            (.fork
              (.leaf [747717405584064581, 707194904542380101, 707185008938451013, 707185008935501989, 707185008937730405])
              (.leaf [707185008935698501, 707185008935567509, 752221005211435365, 707185008938451301, 707205908250035061, 792806187007279989, 891885378809430901, 900892578601304949, 900892578064565141, 900892579943220197])))
          (.fork
            (.fork (.leaf [900892578064171509]) (.leaf [986508262869107605]))
            (.fork (.leaf []) (.leaf [900892578064433317]))))
        (.fork
          (.fork
            (.fork
              (.leaf [900839794525274389, 783798987752538469, 945928574337876853, 941424976589554549])
              (.leaf [1008978969121062981, 995486861936623685, 909899781882315637, 900892578064171909]))
            (.fork (.leaf [900880483436266357, 986508262869500789]) (.leaf [968446572474729333])))
          (.fork
            (.fork
              (.leaf [900892578064499573, 941424974710506469, 900892582629672213])
              (.leaf [707185010011472213, 900892578064172133]))
            (.fork
              (.leaf [923410567609647317, 900911269762237301])
              (.leaf [900892579406348453, 986508241392828693, 900892578064171573]))))))⟩

def core5Check4 (i : ℕ) : Bool :=
  checkIndexedSlice core5Cut core5Target core5Columns core5Table3 core5Table4 3
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_0 : core5Check4 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_1 : core5Check4 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_2 : core5Check4 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_3 : core5Check4 3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_4 : core5Check4 4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_5 : core5Check4 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_6 : core5Check4 6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_7 : core5Check4 7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_8 : core5Check4 8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_9 : core5Check4 9 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_10 : core5Check4 10 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_11 : core5Check4 11 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_12 : core5Check4 12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_13 : core5Check4 13 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_14 : core5Check4 14 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check4_15 : core5Check4 15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Check4All (i : ℕ) (hi : i < 16) : core5Check4 i = true := by
  have h : (List.range 16).all core5Check4 = true := by
    rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      core5Check4_0, core5Check4_1, core5Check4_2, core5Check4_3, core5Check4_4, core5Check4_5,
      core5Check4_6, core5Check4_7, core5Check4_8, core5Check4_9, core5Check4_10, core5Check4_11,
      core5Check4_12, core5Check4_13, core5Check4_14, core5Check4_15]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Sound4 : IndexedSound core5Target core5Columns 4 core5Table4 := by
  exact checkIndexedTable_sound (chunks := 16) (chunkSize := 4) core5CutSound
    core5Sound3 (by decide) (by decide) core5Check4All

def core5Table5 : IndexedBuckets := ⟨64,
  .fork
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [3690055999754339156854, 3690056034943811519350])
              (.leaf [3690055999754876027766, 4317439005826099250038, 4096078076941585417430]))
            (.fork
              (.leaf [3690132613729662861382, 4077631280082725568614, 3690055999750848053462, 3690055999750848053798, 3690055999753265415030, 3690055999755681334134, 3690055999757291946870, 3690056030545765008246, 4169865053236422837110, 4206758541383841940342])
              (.leaf [3985397612499327320950, 4243652029531261043574, 900892578064171925])))
          (.fork
            (.fork
              (.leaf [4391225982120937456502, 4538799934710613869430, 3690164138933499003766])
              (.leaf [3690056025048206869366, 4501906446563194766198]))
            (.fork
              (.leaf [3689839791778454044774, 3690055999750848185206, 3690055999753802285942, 3690056007456020824950, 3690056022849183613814, 4114524821015294182262])
              (.leaf [4188311797310132388726, 900892578064434037]))))
        (.fork
          (.fork
            (.fork
              (.leaf [4040544137151329534022, 3690055999750848053414, 900839792914661653, 3690055999750848053766, 3690055999758902559606])
              (.leaf [3690056045938927797110, 4059184588794165527414]))
            (.fork (.leaf [4409672726194647008118, 900892578601042805]) (.leaf [])))
          (.fork
            (.fork
              (.leaf [4077437625298748637254, 2896629809808990994790, 3690056017351625474934, 4280644596870482297718, 3690132613734228362454])
              (.leaf [3690055999750848053734]))
            (.fork
              (.leaf [3690055999750848053302, 3690065006950102794310, 900892578064171173, 3690137117329290232694, 900892578064565109])
              (.leaf [3690055999750845038662, 3690055999750848053606])))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [4280545517678680146086, 3690055999755949769590, 3690056038242346402678, 3690204671323700790134, 3764036683614812701558, 900892579943220085])
              (.leaf [3690055999750848054102, 3690056041540881286006, 3690227189321837642614]))
            (.fork
              (.leaf [3690055999750848053542, 3690055999750849233782, 3690096584932643898230])
              (.leaf [3690055999754070720662, 3690164086141904945414, 3690055999750848512886, 3690055999750849364854, 3690065059735252304758, 3690087577733389157238, 3690150628128172344182, 3690195664124446049142, 3690213678522955531126, 4465012958415775662966, 4594140166931742524278])))
          (.fork
            (.fork
              (.leaf [3690055999750849430390, 3690074066934507045750, 4428119470268356559734, 900892578064172005])
              (.leaf [4096078076941584629830, 3690055999757828817782, 3690056001958462686070, 3690177649725936567158, 3690209174923328160630, 3819376915835941356406, 4077631359256154145654]))
            (.fork
              (.leaf [3690055999750848053670, 4077716901260795118454])
              (.leaf [3690055964560567566438, 3690218182113991524454, 3690056026139127120070, 900892569472794837, 3690055999750848053558, 3690055999750848053974, 3690218182129025352566]))))
        (.fork
          (.fork
            (.fork
              (.leaf [3690056028346741752694, 4612586911005452075894, 3690132613729663648982])
              (.leaf [3690055999750848053910]))
            (.fork (.leaf []) (.leaf [4280351810109553705302])))
          (.fork
            (.fork (.leaf [3690055999750848053878]) (.leaf []))
            (.fork
              (.leaf [3690186656925191308150, 4483459702489485214582, 941424974710506357])
              (.leaf [909899777318912885]))))))
    (.fork
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [999971769866321989, 3690055999750848053638, 3690055999750848053894, 3690055999750848316278, 3690056033844299891574, 932417775455765365])
              (.leaf [900932151891394661, 3690055999750848053478, 3690055999750848053830, 3690055999750848775030, 900892579137913717]))
            (.fork
              (.leaf [3690055999751923237750, 3690218208510861968246])
              (.leaf [3690055999750849299318, 3690056047038439424886, 4262098773604970595190, 900896976110682997])))
          (.fork
            (.fork
              (.leaf [3819183208266814914710, 3690055999750848054006])
              (.leaf [4095884369372458188870, 3690055999750848053382, 3690056004148894564502, 4022291100646746424182, 3690056018451137889494]))
            (.fork
              (.leaf [3690055999750848053254, 3690055999750848053270, 3690055999750848053286, 3690055999750848053366, 3690055999750848053430, 3763842976045686259910, 3690087524948239646918, 3690055999750848315590, 3690055999750848053494, 3690096532147494388054, 3690056009646452703574, 3690055999750848774486, 3690055999752996979574, 3690056019550648730486, 3690056029446253380470, 3690128110130035491702, 900892578064171893, 4151418309162713285494, 918906976573653877, 900894777087427445, 900900274645566325, 900892578064171957])
              (.leaf [3690056018442545725542, 3690074014149357535382, 3690055999750848053622, 3690055999750848054054, 900902473668821877, 900892580480090997, 3690056026152281899894, 900892578064172069]))))
        (.fork
          (.fork
            (.fork (.leaf [4372779238047227904886, 1049558665173730517]) (.leaf [3690055999750848054038]))
            (.fork
              (.leaf [3690056027247230124918, 3690168642526681826166, 4335885749899808801654, 4520353190636904317814, 1018033454894089077])
              (.leaf [3726949487898267156582, 3690055999752460108662, 617113019881423733, 3690055999755144463222, 3690173146126309196662, 3690222685722210272118, 4132971565089003733878, 4557246678784323421046, 4631033655079161627510, 4077631351559572751222, 1017986168376656757])))
          (.fork
            (.fork
              (.leaf [3690056043739904541558, 4298992261752389698422])
              (.leaf [4446566214342066111350, 4575693422858032972662, 3690164157618752127862]))
            (.fork (.leaf [3690055999750848053526, 3690056032744788263798, 4225205285457551491958]) (.leaf [])))))
      (.fork
        (.fork
          (.fork
            (.fork
              (.leaf [1049558652285682901, 1049587256502585045])
              (.leaf [3690056007447429447942, 1049511365768250581]))
            (.fork
              (.leaf [2896629796608943652934, 3690132560944513351782, 3690055999752458666086, 707185008937730405, 3690055999750848053942, 3690056050336974308214, 4040737844725019378550])
              (.leaf [3690056018451137101894])))
          (.fork
            (.fork
              (.leaf [4040737844711864598630, 3690164138918463078614, 4040737844726898426742])
              (.leaf [3690055999750848512262, 3690055999750848053702, 3690055999753533850486, 3690056031645276636022]))
            (.fork (.leaf []) (.leaf [3690055999751921795142, 3689947913359791161622]))))
        (.fork
          (.fork
            (.fork
              (.leaf [3690055999756755075958, 3690056039341858030454, 3856270403983360459638, 4354332493973518353270])
              (.leaf [3690055999750848053334, 3690055999750848184422, 3690055999756218205046, 3690056037142834774902, 3690245203720347124598, 3727143195467393598326, 4280631086071600186230]))
            (.fork
              (.leaf [3690056001949871308870, 3690055999754607592310, 3690200167724073419638, 900923371905942389, 1018033467782136693])
              (.leaf [3690218129337433391206, 833338578553340789, 3690056004157485941622])))
          (.fork
            (.fork
              (.leaf [3690056009655044080502, 3690056016252113847158, 3690123606530408121206, 3690182153325563937654, 3690191160524818678646])
              (.leaf [3690055999750848053718, 3690055999752728544118, 3690055999758097253238, 4280640093270854927222]))
            (.fork
              (.leaf [3690159635327427085174, 4280545517678680933238])
              (.leaf [3856076696414234018054, 3690055999750849102710]))))))⟩

def core5Check5 (i : ℕ) : Bool :=
  checkIndexedSlice core5Cut core5Target core5Columns core5Table4 core5Table5 4
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_0 : core5Check5 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_1 : core5Check5 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_2 : core5Check5 2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_3 : core5Check5 3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_4 : core5Check5 4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_5 : core5Check5 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_6 : core5Check5 6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_7 : core5Check5 7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_8 : core5Check5 8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_9 : core5Check5 9 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_10 : core5Check5 10 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_11 : core5Check5 11 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_12 : core5Check5 12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_13 : core5Check5 13 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_14 : core5Check5 14 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check5_15 : core5Check5 15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Check5All (i : ℕ) (hi : i < 16) : core5Check5 i = true := by
  have h : (List.range 16).all core5Check5 = true := by
    rw [show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      core5Check5_0, core5Check5_1, core5Check5_2, core5Check5_3, core5Check5_4, core5Check5_5,
      core5Check5_6, core5Check5_7, core5Check5_8, core5Check5_9, core5Check5_10, core5Check5_11,
      core5Check5_12, core5Check5_13, core5Check5_14, core5Check5_15]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Sound5 : IndexedSound core5Target core5Columns 5 core5Table5 := by
  exact checkIndexedTable_sound (chunks := 16) (chunkSize := 4) core5CutSound
    core5Sound4 (by decide) (by decide) core5Check5All

def core5Table6 : IndexedBuckets := ⟨8,
  .fork
    (.fork
      (.fork
        (.leaf [3690055999750848053350, 3690055999754339156854, 3690056018451137102710, 3690056026147718497142, 3690056030545765008246, 4169865053236422837110])
        (.leaf [3690055999750848053318, 3690055999750848053686]))
      (.fork
        (.leaf [3690055999750848053510, 3690055999754070721398, 3690056036043323147126, 3690164138927054455670, 4040737844720455975798, 4077631332867875079030])
        (.leaf [3690055999750848053862])))
    (.fork
      (.fork
        (.leaf [3690055999750848053398, 3690055999750848053446, 3690055999750848053590, 3690218182122582901622, 900923377274651509])
        (.leaf [3690132613729662862198, 4298992261752389698422, 1049558657654392021]))
      (.fork
        (.leaf [])
        (.leaf [707185012428833653, 3690055999755412898678, 900870587831616373, 3690182153325563937654, 4096078076941584630646, 4280545517678680146806, 1018033460262798197])))⟩

def core5Check6 (i : ℕ) : Bool :=
  checkIndexedSlice core5Cut core5Target core5Columns core5Table5 core5Table6 5
    (i * 4) 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check6_0 : core5Check6 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Check6_1 : core5Check6 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Check6All (i : ℕ) (hi : i < 2) : core5Check6 i = true := by
  have h : (List.range 2).all core5Check6 = true := by
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.all_cons, List.all_nil, Bool.true_and,
      core5Check6_0, core5Check6_1]
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem core5Sound6 : IndexedSound core5Target core5Columns 6 core5Table6 := by
  exact checkIndexedTable_sound (chunks := 2) (chunkSize := 4) core5CutSound
    core5Sound5 (by decide) (by decide) core5Check6All

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5Necessary : ∀ x ∈ core5Basis,
    separated [50] (core5Basis.filter fun y => decide (y ≠ x)) core5Target = false := by
  simp only [core5Basis, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem core5RootChecked :
    rejectSharp (indexedChild core5Cut core5Target core5Columns core5Table6 6)
      core5Target 6 core5Basis = true := by
  decide +kernel

theorem core5ProjectedNoReach : ¬ Reach core5Basis.toFinset 7 core5Target := by
  apply noReach_of_needed (fun _ _ h => separated_of_reach [50] h) core5Necessary
  exact rejectSharp_sound (indexedChild_sound core5CutSound core5Sound6) (by decide) core5RootChecked

end FiveMemo0

private def adaptiveBasis0 : Finset (BitVec 23) :=
    ([693589, 2303590, 4995192, 7356288, 8372224, 0, 8388607] : List (BitVec 23)).toFinset
private def adaptiveTarget0 : BitVec 23 := 8369504
private abbrev fiveMemoRows0 : List (Fin 23) := [5, 5, 5, 5, 5, 5, 5, 6, 6, 8, 8, 8, 8, 8, 8, 8, 10, 10, 12, 12, 13, 13, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20, 20, 20, 20, 21, 22, 1, 2, 3, 4, 9, 11, 14, 2, 4, 0, 2, 4, 7, 9, 11, 14, 2, 9, 4, 11, 9, 11, 0, 2, 4, 9, 11, 14, 1, 2, 4, 9, 11, 14, 2, 2, 3, 4, 9, 11, 14, 4, 2, 4, 7, 9, 11, 14, 9, 11]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound0 {s : ℕ} (h : Reach adaptiveBasis0 s adaptiveTarget0) : 8 ≤ s := by
  by_contra! hSmall
  have hr := reach_pickRows (raiseFuel h (by omega : s ≤ 7)) fiveMemoRows0
  have ht : pickRows fiveMemoRows0 adaptiveTarget0 = FiveMemo0.core5Target := by
    decide +kernel
  rw [ht] at hr
  have hn := reach_nonconstant hr (by decide +kernel) (by decide +kernel)
  have hb : nonconstant (adaptiveBasis0.image (pickRows fiveMemoRows0)) =
      FiveMemo0.core5Basis.toFinset := by decide +kernel
  rw [hb] at hn
  exact FiveMemo0.core5ProjectedNoReach hn

private def adaptiveBasis2 : Finset (BitVec 23) :=
    ([693589, 2303590, 4995192, 7356288, 8372224, 0, 8388607] : List (BitVec 23)).toFinset
private def adaptiveTarget2 : BitVec 23 := 8369504
private abbrev fiveMemoRows2 : List (Fin 23) := [5, 5, 5, 5, 5, 5, 5, 6, 6, 8, 8, 8, 8, 8, 8, 8, 10, 10, 12, 12, 13, 13, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 18, 18, 18, 18, 18, 18, 19, 20, 20, 20, 20, 20, 20, 21, 22, 1, 2, 3, 4, 9, 11, 14, 2, 4, 0, 2, 4, 7, 9, 11, 14, 2, 9, 4, 11, 9, 11, 0, 2, 4, 9, 11, 14, 1, 2, 4, 9, 11, 14, 2, 2, 3, 4, 9, 11, 14, 4, 2, 4, 7, 9, 11, 14, 9, 11]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound2 {s : ℕ} (h : Reach adaptiveBasis2 s adaptiveTarget2) : 8 ≤ s := by
  by_contra! hSmall
  have hr := reach_pickRows (raiseFuel h (by omega : s ≤ 7)) fiveMemoRows2
  have ht : pickRows fiveMemoRows2 adaptiveTarget2 = FiveMemo0.core5Target := by
    decide +kernel
  rw [ht] at hr
  have hn := reach_nonconstant hr (by decide +kernel) (by decide +kernel)
  have hb : nonconstant (adaptiveBasis2.image (pickRows fiveMemoRows2)) =
      FiveMemo0.core5Basis.toFinset := by decide +kernel
  rw [hb] at hn
  exact FiveMemo0.core5ProjectedNoReach hn

private def adaptiveBasis1 : Finset (BitVec 24) := ([1387093, 4607078, 128, 9990392, 14712576, 16744448, 0, 16777215] : List (BitVec 24)).toFinset
private def adaptiveTarget1 : BitVec 24 := 16739040

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired1_2 {s : ℕ} :
    ¬ Reach (adaptiveBasis1.erase (128 : BitVec 24)) s adaptiveTarget1 := by
  have heq : ∀ y ∈ adaptiveBasis1.erase (128 : BitVec 24),
      y.getLsbD 3 = y.getLsbD 7 := by
    have hErase : adaptiveBasis1.erase (128 : BitVec 24) = ([1387093, 4607078, 9990392, 14712576, 16744448, 0, 16777215] : List (BitVec 24)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 3) (j := 7) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows1 : List (Fin 24) := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound1 {s : ℕ} (h : Reach adaptiveBasis1 s adaptiveTarget1) : 9 ≤ s := by
  have hz : pickRows adaptiveRows1 (128 : BitVec 24) = 0 ∨
      pickRows adaptiveRows1 (128 : BitVec 24) = BitVec.allOnes _ := Or.inl (by decide +kernel)
  have ht : adaptiveTarget1 ≠ (128 : BitVec 24) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows1 hz h).resolve_left
    (adaptiveRequired1_2 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows1 adaptiveBasis1 = adaptiveBasis0 := by decide +kernel
  have hTarget : pickRows adaptiveRows1 adaptiveTarget1 = adaptiveTarget0 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound0 hr
  omega

private def adaptiveBasis3 : Finset (BitVec 24) := ([1387181, 4607174, 8, 9990384, 14712576, 16744448, 0, 16777215] : List (BitVec 24)).toFinset
private def adaptiveTarget3 : BitVec 24 := 16739016

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired3_2 {s : ℕ} :
    ¬ Reach (adaptiveBasis3.erase (8 : BitVec 24)) s adaptiveTarget3 := by
  have heq : ∀ y ∈ adaptiveBasis3.erase (8 : BitVec 24),
      y.getLsbD 0 = y.getLsbD 3 := by
    have hErase : adaptiveBasis3.erase (8 : BitVec 24) = ([1387181, 4607174, 9990384, 14712576, 16744448, 0, 16777215] : List (BitVec 24)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 0) (j := 3) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows3 : List (Fin 24) := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound3 {s : ℕ} (h : Reach adaptiveBasis3 s adaptiveTarget3) : 9 ≤ s := by
  have hz : pickRows adaptiveRows3 (8 : BitVec 24) = 0 ∨
      pickRows adaptiveRows3 (8 : BitVec 24) = BitVec.allOnes _ := Or.inl (by decide +kernel)
  have ht : adaptiveTarget3 ≠ (8 : BitVec 24) := by decide +kernel
  obtain ⟨l, hl, hr⟩ := ((reach_save_constant adaptiveRows3 hz h).resolve_left
    (adaptiveRequired3_2 (s := s))).resolve_left ht
  have hBasis : constantProjection adaptiveRows3 adaptiveBasis3 = adaptiveBasis2 := by decide +kernel
  have hTarget : pickRows adaptiveRows3 adaptiveTarget3 = adaptiveTarget2 := by
    decide +kernel
  rw [hBasis, hTarget] at hr
  have hChild := adaptiveBound2 hr
  omega

private def adaptiveBasis4 : Finset (BitVec 49) := ([375299968903850, 7035585875187, 106070154473532, 65728, 430460916334336, 554156007751680, 562947805937664, 0, 562949953421311] : List (BitVec 49)).toFinset
private def adaptiveTarget4 : BitVec 49 := 562943403618432

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveRequired4_0 {s : ℕ} :
    ¬ Reach (adaptiveBasis4.erase (375299968903850 : BitVec 49)) s adaptiveTarget4 := by
  have heq : ∀ y ∈ adaptiveBasis4.erase (375299968903850 : BitVec 49),
      y.getLsbD 6 = y.getLsbD 7 := by
    have hErase : adaptiveBasis4.erase (375299968903850 : BitVec 49) = ([7035585875187, 106070154473532, 65728, 430460916334336, 554156007751680, 562947805937664, 0, 562949953421311] : List (BitVec 49)).toFinset := by
      decide +kernel
    rw [hErase]
    simp only [List.mem_toFinset, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true] <;> decide +kernel
  exact noErase_of_rows (i := 6) (j := 7) (by decide) (by decide)
    (by decide +kernel) heq

private abbrev adaptiveRows4 : Bool → List (Fin 49)
  | false => [0, 2, 4, 8, 10, 12, 14, 16, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47]
  | true => [1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveBound4 {s : ℕ} (h : Reach adaptiveBasis4 s adaptiveTarget4) : 11 ≤ s := by
  have hZero : pickRows (adaptiveRows4 false) (375299968903850 : BitVec 49) = 0 := by decide +kernel
  have hOne : pickRows (adaptiveRows4 true) (375299968903850 : BitVec 49) = BitVec.allOnes _ := by decide +kernel
  have hLabels : ∀ b, pickRows (adaptiveRows4 b) adaptiveTarget4 ≠ 0 ∧
      pickRows (adaptiveRows4 b) adaptiveTarget4 ≠ BitVec.allOnes _ := by
    intro b
    cases b <;> decide +kernel
  obtain ⟨b, l, hl, hr⟩ := (reach_save_two adaptiveRows4 hZero hOne hLabels h).resolve_left
    (adaptiveRequired4_0 (s := s))
  cases b
  · have hBasis : constantProjection (adaptiveRows4 false) adaptiveBasis4 = adaptiveBasis1 := by decide +kernel
    have hTarget : pickRows (adaptiveRows4 false) adaptiveTarget4 = adaptiveTarget1 := by
      decide +kernel
    rw [hBasis, hTarget] at hr
    have hChild := adaptiveBound1 hr
    omega
  · have hBasis : constantProjection (adaptiveRows4 true) adaptiveBasis4 = adaptiveBasis3 := by decide +kernel
    have hTarget : pickRows (adaptiveRows4 true) adaptiveTarget4 = adaptiveTarget3 := by
      decide +kernel
    rw [hBasis, hTarget] at hr
    have hChild := adaptiveBound3 hr
    omega

private abbrev adaptiveRootRows : List (Fin 128) := [2, 3, 4, 5, 6, 7, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 32, 33, 34, 35, 36, 37, 38, 39, 48, 49, 50, 51, 52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 80, 81, 82, 83, 96, 97, 100, 101, 112, 113]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem adaptiveLower (s : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938449240934081957729445888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s) : 11 ≤ s := by
  have hr := reach_pickRows (reach_of_hasCircuitSize h) adaptiveRootRows
  rw [← frontierBasis_toFinset] at hr
  have hBasis : (frontierBasis 7).toFinset.image (pickRows adaptiveRootRows) =
      adaptiveBasis4 := by
    rw [frontierBasis_seven]
    decide +kernel
  have hTarget : pickRows adaptiveRootRows (BitVec.ofNat 128 340282366920938449240934081957729445888) =
      adaptiveTarget4 := by decide +kernel
  rw [hBasis] at hr
  change Reach adaptiveBasis4 s
    (pickRows adaptiveRootRows (BitVec.ofNat 128 340282366920938449240934081957729445888)) at hr
  rw [hTarget] at hr
  exact adaptiveBound4 hr

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit where
  gates :=
    [⟨.and, [2, 4]⟩,
     ⟨.and, [1, 5]⟩,
     ⟨.or, [1, 2]⟩,
     ⟨.or, [7, 8]⟩,
     ⟨.or, [6, 10]⟩,
     ⟨.or, [3, 11]⟩,
     ⟨.or, [0, 6]⟩,
     ⟨.and, [9, 13]⟩,
     ⟨.or, [5, 14]⟩,
     ⟨.or, [4, 15]⟩,
     ⟨.and, [12, 16]⟩]
  output := 17

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem witnessBits (a b c d e f g : Bool) :
    witness.eval [a, b, c, d, e, f, g] =
      (340282366920938449240934081957729445888 : ℕ).testBit
        ((if a then 1 else 0) +
       (if b then 2 else 0) +
       (if c then 4 else 0) +
       (if d then 8 else 0) +
       (if e then 16 else 0) +
       (if f then 32 else 0) +
       (if g then 64 else 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938449240934081957729445888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · intro x
    simpa [List.ofFn_succ, tableIndex, Fin.sum_univ_succ, Nat.add_assoc] using
      witnessBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

end PEqualNP.Outside.V_meta_112107__k11

theorem PEqualNP.Outside.V_meta_112107__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938449240934081957729445888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938449240934081957729445888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_112107__k11.upper, PEqualNP.Outside.V_meta_112107__k11.adaptiveLower⟩
