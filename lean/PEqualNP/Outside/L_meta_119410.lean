import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_119410

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bRun (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem bRun_append (a b : List Gate) (w : List Bool) :
    bRun (a ++ b) w = bRun b (bRun a w) := by unfold bRun; rw [List.foldl_append]

theorem bRun_prefix (gs : List Gate) : ∀ w, ∃ t, bRun gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [bRun]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, bRun_append]
      change bRun gs (w ++ [_]) = _
      rw [ht]; simp
    · simp [hl]

theorem bRun_length (gs : List Gate) (w : List Bool) : (bRun gs w).length = w.length + gs.length := by
  obtain ⟨t,ht,hl⟩ := bRun_prefix gs w
  rw [ht,List.length_append,hl]

theorem bRun_keep (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (bRun gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := bRun_prefix gs w
  rw [ht]; simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

def bHas {n : ℕ} (p : List Gate) (P : (Fin n → Bool) → Prop) : Prop :=
  ∃ i, i < n+p.length ∧ ∀ x, (bRun p (List.ofFn x)).getD i false = true ↔ P x

def bGrow (p q : List Gate) (s : ℕ) : Prop :=
  ∃ g : List Gate, q = p ++ g ∧ Monotone2 ⟨g,0⟩ ∧ g.length ≤ s

def B {n : ℕ} (s : ℕ) (P : (Fin n → Bool) → Prop) : Prop :=
  ∀ p : List Gate, ∃ q, bGrow p q s ∧ bHas q P

theorem bGrow_zero (p : List Gate) : bGrow p p 0 := ⟨[],by simp [Monotone2]⟩

theorem bGrow_chain {p q r : List Gate} {s t : ℕ} (a : bGrow p q s) (b : bGrow q r t) :
    bGrow p r (s+t) := by
  rcases a with ⟨g,rfl,lg,hg⟩
  rcases b with ⟨h,rfl,lh,hh⟩
  refine ⟨g++h,by simp,?_,by simpa using Nat.add_le_add hg hh⟩
  intro z hz
  rcases List.mem_append.mp hz with old | new
  · exact lg z old
  · exact lh z new

theorem bGrow_le {p q : List Gate} {s t : ℕ} (a : bGrow p q s) (le : s ≤ t) : bGrow p q t := by
  obtain ⟨g,h,lg,hs⟩ := a
  exact ⟨g,h,lg,hs.trans le⟩

theorem bGrow_keep {n s : ℕ} {p q : List Gate} {P : (Fin n → Bool) → Prop}
    (g : bGrow p q s) (h : bHas p P) : bHas q P := by
  rcases g with ⟨l,rfl,_,_⟩
  obtain ⟨i,hi,hread⟩ := h
  refine ⟨i,by simp only [List.length_append]; omega,?_⟩
  intro x
  rw [bRun_append,bRun_keep _ _ _ (by simpa [bRun_length] using hi)]
  exact hread x

theorem bHas_congr {n : ℕ} {p : List Gate} {P Q : (Fin n → Bool) → Prop} (h : bHas p P)
    (e : ∀ x, P x ↔ Q x) : bHas p Q := by
  obtain ⟨i,hi,hread⟩ := h
  exact ⟨i,hi,fun x => (hread x).trans (e x)⟩

theorem b_congr {n s : ℕ} {P Q : (Fin n → Bool) → Prop} (h : B s P)
    (e : ∀ x, P x ↔ Q x) : B s Q := by
  intro p
  obtain ⟨q,g,w⟩ := h p
  exact ⟨q,g,bHas_congr w e⟩

theorem b_mono {n s t : ℕ} {P : (Fin n → Bool) → Prop} (h : B s P) (le : s ≤ t) : B t P := by
  intro p
  obtain ⟨q,g,w⟩ := h p
  exact ⟨q,bGrow_le g le,w⟩

theorem b_emit {n : ℕ} (p : List Gate) (z : Gate) (legal : Monotone2 ⟨[z],0⟩) :
    ∃ q, bGrow p q 1 ∧ bHas (n:=n) q (fun x =>
        z.op.eval (z.inputs.map fun i => (bRun p (List.ofFn x)).getD i false) = true) := by
  refine ⟨p++[z],⟨[z],rfl,legal,by simp⟩,n+p.length,by simp,?_⟩
  intro x
  rw [bRun_append]
  change ((bRun p (List.ofFn x)) ++ [_]).getD (n+p.length) false = true ↔ _
  have hl : (bRun p (List.ofFn x)).length = n+p.length := by rw [bRun_length,List.length_ofFn]
  rw [←hl]; simp

theorem b_true {n : ℕ} : B (n:=n) 1 (fun _ => True) := by
  intro p
  obtain ⟨q,g,h⟩ := b_emit (n:=n) p ⟨.and,[]⟩ (by simp [Monotone2])
  exact ⟨q,g,bHas_congr h (by simp [GateOp.eval])⟩

theorem b_false {n : ℕ} : B (n:=n) 1 (fun _ => False) := by
  intro p
  obtain ⟨q,g,h⟩ := b_emit (n:=n) p ⟨.or,[]⟩ (by simp [Monotone2])
  exact ⟨q,g,bHas_congr h (by simp [GateOp.eval])⟩

theorem b_input {n : ℕ} (i : ℕ) :
    B 1 (fun x : Fin n → Bool => (List.ofFn x).getD i false = true) := by
  by_cases hi : i < n
  · intro p
    refine ⟨p,bGrow_le (bGrow_zero p) (by decide),i,by omega,?_⟩
    intro x
    rw [bRun_keep p _ i (by simpa using hi)]
  · apply b_congr b_false
    intro x
    rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]
    simp

theorem b_emit_and {n : ℕ} {p : List Gate} {P Q : (Fin n → Bool) → Prop}
    (hp : bHas p P) (hq : bHas p Q) :
    ∃ q, bGrow p q 1 ∧ bHas q (fun x => P x ∧ Q x) := by
  obtain ⟨i,_,hi⟩ := hp
  obtain ⟨j,_,hj⟩ := hq
  obtain ⟨q,g,h⟩ := b_emit (n:=n) p ⟨.and,[i,j]⟩ (by simp [Monotone2])
  exact ⟨q,g,bHas_congr h (fun x => by simp [GateOp.eval,← hi x,← hj x])⟩

theorem b_emit_or {n : ℕ} {p : List Gate} {P Q : (Fin n → Bool) → Prop}
    (hp : bHas p P) (hq : bHas p Q) :
    ∃ q, bGrow p q 1 ∧ bHas q (fun x => P x ∨ Q x) := by
  obtain ⟨i,_,hi⟩ := hp
  obtain ⟨j,_,hj⟩ := hq
  obtain ⟨q,g,h⟩ := b_emit (n:=n) p ⟨.or,[i,j]⟩ (by simp [Monotone2])
  exact ⟨q,g,bHas_congr h (fun x => by simp [GateOp.eval,← hi x,← hj x])⟩

theorem b_and {n s t : ℕ} {P Q : (Fin n → Bool) → Prop} (hp : B s P) (hq : B t Q) :
    B (s+t+1) (fun x => P x ∧ Q x) := by
  intro p
  obtain ⟨q,g,h⟩ := hp p
  obtain ⟨r,f,e⟩ := hq q
  obtain ⟨u,a,b⟩ := b_emit_and (bGrow_keep f h) e
  exact ⟨u,bGrow_chain (bGrow_chain g f) a,b⟩

theorem b_or {n s t : ℕ} {P Q : (Fin n → Bool) → Prop} (hp : B s P) (hq : B t Q) :
    B (s+t+1) (fun x => P x ∨ Q x) := by
  intro p
  obtain ⟨q,g,h⟩ := hp p
  obtain ⟨r,f,e⟩ := hq q
  obtain ⟨u,a,b⟩ := b_emit_or (bGrow_keep f h) e
  exact ⟨u,bGrow_chain (bGrow_chain g f) a,b⟩

theorem b_any {n : ℕ} {α : Type} [DecidableEq α] (I : Finset α) (F : α → (Fin n → Bool) → Prop)
    (s : ℕ) (h : ∀ i ∈ I, B s (F i)) :
    B (I.card*(s+1)+1) (fun x => ∃ i ∈ I, F i x) := by
  induction I using Finset.induction_on with
  | empty => simpa using (b_false (n:=n))
  | @insert a I ha ih =>
    have r := b_or (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))
    apply b_mono (b_congr r (fun x => by simp))
    rw [Finset.card_insert_of_notMem ha,Nat.add_mul]; omega

theorem b_all {n : ℕ} {α : Type} [DecidableEq α] (I : Finset α) (F : α → (Fin n → Bool) → Prop)
    (s : ℕ) (h : ∀ i ∈ I, B s (F i)) :
    B (I.card*(s+1)+1) (fun x => ∀ i ∈ I, F i x) := by
  induction I using Finset.induction_on with
  | empty => simpa using (b_true (n:=n))
  | @insert a I ha ih =>
    have r := b_and (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))
    apply b_mono (b_congr r (fun x => by simp))
    rw [Finset.card_insert_of_notMem ha,Nat.add_mul]; omega

theorem b_finish {n s : ℕ} {P : (Fin n → Bool) → Prop} (h : B s P) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x, C.eval (List.ofFn x)=true ↔ P x := by
  obtain ⟨q,⟨z,eqn,legal,size⟩,i,hi,read⟩ := h []
  simp only [List.nil_append] at eqn
  subst q
  exact ⟨⟨z,i⟩,legal,size,read⟩


theorem bBatch {n : ℕ} {α : Type} [DecidableEq α] (I : Finset α) (p : List Gate)
    (F : α → (Fin n → Bool) → Prop) (s : ℕ)
    (make : ∀ i ∈ I, ∀ q : List Gate, (∀ P : (Fin n → Bool) → Prop, bHas p P → bHas q P) →
      ∃ r, bGrow q r s ∧ bHas r (F i)) :
    ∃ q, bGrow p q (I.card*s) ∧ ∀ i ∈ I, bHas q (F i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨p,by simpa using bGrow_zero p,by simp⟩
  | @insert a I ha ih =>
    obtain ⟨q,gr,avail⟩ := ih (fun i hi => make i (by simp [hi]))
    obtain ⟨r,gr',new⟩ := make a (by simp) q (fun _ hp => bGrow_keep gr hp)
    refine ⟨r,?_,?_⟩
    · simpa [Finset.card_insert_of_notMem ha,Nat.add_mul] using bGrow_chain gr gr'
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact new
      · exact bGrow_keep gr' (avail _ hi)

theorem b_thresholds {n : ℕ} {α : Type} [DecidableEq α] (I : Finset α) (F : α → (Fin n → Bool) → Prop)
    [∀ i x, Decidable (F i x)] (s : ℕ) (h : ∀ i ∈ I, B s (F i)) (p : List Gate) :
    ∃ q, bGrow p q (I.card*s + 2*(I.card+1)^2+2) ∧
      ∀ j : ℕ, bHas q (fun x => j ≤ (I.filter fun i => F i x).card) := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨q,g,t⟩ := b_true (n:=n) p
    obtain ⟨r,f,z⟩ := b_false (n:=n) q
    refine ⟨r,bGrow_le (bGrow_chain g f) (by simp),?_⟩
    intro j
    by_cases hj : j=0
    · exact bHas_congr (bGrow_keep f t) (by simp [hj])
    · exact bHas_congr z (by simp [hj])
  | @insert a I ha ih =>
    obtain ⟨q,g,old⟩ := ih (fun i hi => h i (by simp [hi]))
    obtain ⟨r,f,new⟩ := h a (by simp) q
    let T (j : ℕ) (x : Fin n → Bool) := j ≤ ((insert a I).filter fun i => F i x).card
    obtain ⟨u,d,allT⟩ := bBatch (Finset.range (I.card+1)) r (fun j => T (j+1)) 2 (by
      intro j hj v keep
      obtain ⟨v',e,meet⟩ := b_emit_and (keep _ new) (keep _ (bGrow_keep f (old j)))
      obtain ⟨v'',e',join⟩ := b_emit_or (bGrow_keep e (keep _ (bGrow_keep f (old (j+1))))) meet
      refine ⟨v'',bGrow_chain e e',bHas_congr join ?_⟩
      intro x
      have hn : a ∉ I.filter (fun i => F i x) := by simp [ha]
      dsimp [T]
      by_cases hx : F a x
      · simp [Finset.filter_insert,hx,hn]; omega
      · simp [Finset.filter_insert,hx])
    have total := bGrow_chain (bGrow_chain g f) d
    refine ⟨u,bGrow_le total ?_,?_⟩
    · rw [Finset.card_insert_of_notMem ha,Finset.card_range]
      nlinarith
    · intro j
      by_cases zj : j=0
      · exact bHas_congr (bGrow_keep d (bGrow_keep f (old 0))) (by simp [zj])
      · by_cases small : j ≤ I.card+1
        · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zj
          exact allT j (Finset.mem_range.mpr (by omega))
        · apply bHas_congr (bGrow_keep d (bGrow_keep f (old j)))
          intro x
          have aa := Finset.card_filter_le I (fun i => F i x)
          have bb := Finset.card_filter_le (insert a I) (fun i => F i x)
          rw [Finset.card_insert_of_notMem ha] at bb
          omega

theorem b_threshold {n : ℕ} {α : Type} [DecidableEq α] (I : Finset α) (F : α → (Fin n → Bool) → Prop)
    [∀ i x, Decidable (F i x)] (s k : ℕ) (h : ∀ i ∈ I, B s (F i)) :
    B (I.card*s + 2*(I.card+1)^2+2) (fun x => k ≤ (I.filter (fun i => F i x)).card) := by
  intro p
  obtain ⟨q,g,all⟩ := b_thresholds I F s h p
  exact ⟨q,g,all k⟩

end PEqualNP.Outside.L_meta_119410

namespace PEqualNP.Outside.L_meta_119410

def triN (t : ℕ) := t * (t - 1) / 2

def edgeIndex (i j : ℕ) := triN (max i j) + min i j

def edgeBit {v : ℕ} (x : Fin (v * (v-1) / 2) → Bool) (i j : Fin v) : Bool :=
  decide (i ≠ j) && (List.ofFn x).getD (edgeIndex i.val j.val) false

def highSet {v : ℕ} (k : ℕ) (x : Fin (v * (v-1) / 2) → Bool) : Finset (Fin v) :=
  Finset.univ.filter fun i => k - 1 ≤ (Finset.univ.filter fun j => edgeBit x i j = true).card

theorem edgeBit_comm {v : ℕ} (x : Fin (v * (v-1) / 2) → Bool) (i j : Fin v) :
    edgeBit x i j = edgeBit x j i := by
  simp only [edgeBit, edgeIndex, max_comm i.val j.val, min_comm i.val j.val, ne_comm]

theorem edgeBit_lt {v : ℕ} (x : Fin (v * (v-1) / 2) → Bool) {i j : Fin v} (h : i.val < j.val) :
    edgeBit x i j = (List.ofFn x).getD (j.val * (j.val - 1) / 2 + i.val) false := by
  have hn : i ≠ j := by rintro rfl; omega
  simp [edgeBit, edgeIndex, triN, max_eq_right h.le, min_eq_left h.le, hn]

theorem triN_step (t : ℕ) : triN (t+1) = triN t + t := by
  simp only [triN, ← Nat.choose_two_right, Nat.choose_succ_succ' t 1, Nat.choose_one_right, Nat.add_comm]

theorem triN_mono : Monotone triN :=
  monotone_nat_of_le_succ fun t => by rw [triN_step]; omega

theorem triN_unique {i j r s : ℕ} (hij : i < j) (hrs : r < s)
    (he : triN j + i = triN s + r) : i = r ∧ j = s := by
  have cut : ∀ a b c : ℕ, a < b → b < c → triN b + a < triN c := by
    intro a b c hab hbc
    have hm := triN_mono (show b + 1 ≤ c by omega)
    rw [triN_step] at hm
    omega
  rcases lt_trichotomy j s with h | h | h
  · have bad := cut i j s hij h
    omega
  · subst s
    omega
  · have bad := cut r s j hrs h
    omega

theorem orderedEdge_inj {i j r s : ℕ} (ha : i ≠ j) (hb : r ≠ s)
    (h1 : edgeIndex i j = edgeIndex r s) (h2 : decide (i < j) = decide (r < s)) :
    i = r ∧ j = s := by
  by_cases h : i < j
  · have g : r < s := of_decide_eq_true (by simpa [h] using h2.symm)
    apply triN_unique h g
    simpa [edgeIndex,max_eq_right h.le,min_eq_left h.le,max_eq_right g.le,min_eq_left g.le] using h1
  · have h' : j < i := by omega
    have g : s < r := by
      by_contra! ng
      have hr : r < s := by omega
      simp [h, hr] at h2
    have := triN_unique h' g (by simpa [edgeIndex,max_eq_left h'.le,min_eq_right h'.le,max_eq_left g.le,min_eq_right g.le] using h1)
    exact ⟨this.2,this.1⟩

theorem high_card_budget {v k : ℕ} (x : Fin (v * (v-1) / 2) → Bool) :
    (highSet k x).card * (k-1) ≤ 2 * (List.ofFn x).count true := by
  classical
  let H := highSet k x
  let nbr (i : Fin v) := Finset.univ.filter fun j => edgeBit x i j = true
  let F := H.sigma nbr
  let I := (Finset.univ.filter (fun i : Fin (v*(v-1)/2) => x i = true)).image Fin.val
  let f (p : (i : Fin v) × Fin v) := (edgeIndex p.1.val p.2.val, decide (p.1.val < p.2.val))
  have size : F.card ≤ (I ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨i,j⟩ := p
      have h := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      change decide (i ≠ j) && (List.ofFn x).getD (edgeIndex i.val j.val) false = true at h
      have hv := (Bool.and_eq_true_iff.mp h).2
      have hin : edgeIndex i.val j.val < v * (v-1) / 2 := by
        by_contra! hn
        rw [List.getD_eq_default _ _ (by simpa using hn)] at hv
        contradiction
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_image.mpr ⟨⟨_, hin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩, Finset.mem_univ _⟩
      simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,hin] using hv
    · rintro ⟨i,j⟩ ha ⟨r,s⟩ hb he
      have ine : i ≠ j := by
        have := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).2
        simpa [edgeBit] using (Bool.and_eq_true_iff.mp this).1
      have rne : r ≠ s := by
        have := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2
        simpa [edgeBit] using (Bool.and_eq_true_iff.mp this).1
      obtain ⟨h₁,h₂⟩ := orderedEdge_inj (fun e => ine (Fin.ext e)) (fun e => rne (Fin.ext e)) (congrArg Prod.fst he) (congrArg Prod.snd he)
      cases Fin.ext h₁
      cases Fin.ext h₂
      rfl
  have d : H.card * (k-1) ≤ F.card := by
    rw [Finset.card_sigma]
    calc
      H.card * (k-1) = ∑ _i ∈ H, (k-1) := by simp
      _ ≤ ∑ i ∈ H, (nbr i).card := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
  have ci : I.card = (List.ofFn x).count true := by
    rw [List.count_ofFn]
    exact Finset.card_image_of_injective _ Fin.val_injective
  change H.card * (k-1) ≤ _
  calc
    H.card * (k-1) ≤ F.card := d
    _ ≤ _ := size
    _ = 2 * (List.ofFn x).count true := by simp [Finset.card_product,ci,Nat.mul_comm]

theorem high_card_le {v k : ℕ} (hk : 3 ≤ k) (x : Fin (v * (v-1) / 2) → Bool)
    (bound : (List.ofFn x).count true ≤ k*(k-1)/2+k) : (highSet k x).card ≤ k+3 := by
  have d := high_card_budget (k:=k) x
  have div : 2 * (k*(k-1)/2) ≤ k*(k-1) := by omega
  by_contra! h
  have big := Nat.mul_le_mul_right (k-1) (show k+4 ≤ (highSet k x).card by omega)
  rw [Nat.add_mul] at big
  omega

theorem clique_mem_high {v k : ℕ} (x : Fin (v * (v-1) / 2) → Bool) (S : Finset (Fin v)) (sz : S.card = k)
    (ok : ∀ i ∈ S, ∀ j ∈ S, i.val < j.val → edgeBit x i j = true) : S ⊆ highSet k x := by
  intro i hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← sz, ← Finset.card_erase_of_mem hi]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hne (Fin.ext he.symm)) with h | h
  · exact ok i hi j hmem h
  · rw [edgeBit_comm]
    exact ok j hmem i hi h

end PEqualNP.Outside.L_meta_119410

namespace PEqualNP.Outside.L_meta_119410

def CliqueOn {α : Type*} (P : α → α → Prop) (S : Finset α) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, P i j

theorem cliqueOn_subset {α : Type*} {P : α → α → Prop} {S T : Finset α}
    (hT : CliqueOn P T) (hST : S ⊆ T) : CliqueOn P S :=
  fun i hi j hj => hT i (hST hi) j (hST hj)

def CliqueAfterDeleting {α : Type*} [DecidableEq α]
    (P : α → α → Prop) (H : Finset α) (b : ℕ) : Prop :=
  ∃ S ⊆ H, CliqueOn P S ∧ (H \ S).card ≤ b

theorem missingPair {α : Type*} [DecidableEq α] {P : α → α → Prop}
    {H : Finset α} {b : ℕ} (h : ¬ CliqueAfterDeleting P H b) :
    ∃ a ∈ H, ∃ c ∈ H, ¬ P a c := by
  classical
  by_contra! good
  exact h ⟨H, Finset.Subset.rfl, good, by simp⟩

theorem erase_missing_clique {α : Type*} [DecidableEq α] {P : α → α → Prop}
    {H : Finset α} {a : α} {b : ℕ} (ha : a ∈ H)
    (h : ¬ CliqueAfterDeleting P H (b + 1)) : ¬ CliqueAfterDeleting P (H.erase a) b := by
  rintro ⟨S, hS, hc, hd⟩
  have sub : S ⊆ H := hS.trans (Finset.erase_subset _ _)
  rw [Finset.card_sdiff_of_subset hS] at hd
  apply h
  refine ⟨S, sub, hc, ?_⟩
  rw [Finset.card_sdiff_of_subset sub]
  have := Finset.card_erase_add_one ha
  omega

theorem recover_smaller_clique {α : Type*} [DecidableEq α] {P : α → α → Prop}
    {U V S : Finset α} {a : α} {b : ℕ}
    (hs : CliqueOn P S) (hd : (U \ S).card ≤ b + 1)
    (hVU : V ⊆ U) (haU : a ∈ U) (haS : a ∉ S) (haV : a ∉ V) :
    CliqueAfterDeleting P V b := by
  refine ⟨V ∩ S, Finset.inter_subset_left, cliqueOn_subset hs Finset.inter_subset_right, ?_⟩
  have sub : V \ (V ∩ S) ⊆ (U \ S).erase a := by
    intro i hi
    obtain ⟨hV, hI⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_erase.mpr ⟨fun e => haV (e ▸ hV),
      Finset.mem_sdiff.mpr ⟨hVU hV, fun hS => hI (Finset.mem_inter.mpr ⟨hV, hS⟩)⟩⟩
  have := Finset.card_le_card sub
  have := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨haU, haS⟩)
  omega

theorem clique_small_obstruction {α : Type*} [DecidableEq α] (P : α → α → Prop)
    (b : ℕ) (H : Finset α) (h : ¬ CliqueAfterDeleting P H b) :
    ∃ U ⊆ H, U.card ≤ 2 ^ (b + 2) - 2 ∧ ¬ CliqueAfterDeleting P U b := by
  classical
  induction b generalizing H with
  | zero =>
    obtain ⟨a, ha, c, hc, hpair⟩ := missingPair h
    let U : Finset α := {a, c}
    have aU : a ∈ U := by simp [U]
    have cU : c ∈ U := by simp [U]
    refine ⟨U, ?_, ?_, ?_⟩
    · exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hc)
    · have le := Finset.card_insert_le a ({c} : Finset α)
      simpa [U] using le
    · rintro ⟨S, hS, hgood, hd⟩
      have heq : S = U := Finset.eq_of_subset_of_card_le hS (by
        rw [Finset.card_sdiff_of_subset hS] at hd
        omega)
      subst S
      exact hpair (hgood a aU c cU)
  | succ b ih =>
    obtain ⟨a, ha, c, hc, hpair⟩ := missingPair h
    obtain ⟨A, hA, sizeA, badA⟩ := ih (H.erase a) (erase_missing_clique ha h)
    obtain ⟨B, hB, sizeB, badB⟩ := ih (H.erase c) (erase_missing_clique hc h)
    let U := insert a (insert c (A ∪ B))
    have aU : a ∈ U := by simp [U]
    have cU : c ∈ U := by simp [U]
    have AU : A ⊆ U := by intro i hi; simp [U, hi]
    have BU : B ⊆ U := by intro i hi; simp [U, hi]
    refine ⟨U, ?_, ?_, ?_⟩
    · apply Finset.insert_subset ha
      apply Finset.insert_subset hc
      exact Finset.union_subset (hA.trans (Finset.erase_subset _ _)) (hB.trans (Finset.erase_subset _ _))
    · have ins1 := Finset.card_insert_le a (insert c (A ∪ B))
      have ins2 := Finset.card_insert_le c (A ∪ B)
      have un := Finset.card_union_le A B
      have hp : 2 ≤ 2 ^ (b + 2) := by
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ b + 2 by omega)
      change (insert a (insert c (A ∪ B))).card ≤ 2 ^ (b + 1 + 2) - 2
      rw [show b + 1 + 2 = (b + 2) + 1 by omega, pow_succ]
      omega
    · rintro ⟨S, _, hgood, hd⟩
      by_cases haS : a ∈ S
      · have hcS : c ∉ S := fun hcS => hpair (hgood a haS c hcS)
        exact badB (recover_smaller_clique hgood hd BU cU hcS
          (fun hmem => Finset.notMem_erase _ _ (hB hmem)))
      · exact badA (recover_smaller_clique hgood hd AU aU haS
          (fun hmem => Finset.notMem_erase _ _ (hA hmem)))

theorem clique_iff_small_tests {α : Type*} [DecidableEq α] (P : α → α → Prop)
    (H : Finset α) (k : ℕ) (hsize : H.card ≤ k + 3) :
    (∃ S ⊆ H, S.card = k ∧ CliqueOn P S) ↔
      ∀ U : Finset α, U.card ≤ 30 → ∃ T ⊆ H ∩ U,
        CliqueOn P T ∧ k ≤ (H \ U).card + T.card := by
  classical
  constructor
  · rintro ⟨S, hS, hs, hg⟩ U _
    refine ⟨S ∩ U, ?_, cliqueOn_subset hg Finset.inter_subset_left, ?_⟩
    · intro i hi
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨hS ha, hb⟩
    · have sub := Finset.card_le_card (Finset.sdiff_subset_sdiff_left (u := U) hS)
      have := Finset.card_sdiff_add_card_inter S U
      omega
  · intro tests
    obtain ⟨T, hT, _, hkt⟩ := tests ∅ (by simp)
    have hT0 : T = ∅ := by simpa using hT
    have hcard : k ≤ H.card := by simpa [hT0] using hkt
    let b := H.card - k
    have hb : b ≤ 3 := by dsimp [b]; omega
    have repaired : CliqueAfterDeleting P H b := by
      by_contra hn
      obtain ⟨U, hU, hu, hbad⟩ := clique_small_obstruction P b H hn
      have hup : 2 ^ (b + 2) ≤ 2 ^ (3 + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hu30 : U.card ≤ 30 := by norm_num at hup; omega
      obtain ⟨S, hS, hg, hs⟩ := tests U hu30
      have sub : S ⊆ U := hS.trans Finset.inter_subset_right
      apply hbad
      refine ⟨S, sub, hg, ?_⟩
      rw [Finset.card_sdiff_of_subset sub]
      rw [Finset.card_sdiff_of_subset hU] at hs
      have sz := Finset.card_le_card hU
      dsimp [b]
      omega
    obtain ⟨S, hS, hg, hd⟩ := repaired
    rw [Finset.card_sdiff_of_subset hS] at hd
    obtain ⟨Q, hQ, hq⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by dsimp [b] at hd; omega)
    exact ⟨Q, hQ.trans hS, hq, cliqueOn_subset hg hQ⟩

end PEqualNP.Outside.L_meta_119410

namespace PEqualNP.Outside.L_meta_119410

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev GraphInput (v : ℕ) := Fin (v * (v - 1) / 2) → Bool

private def PairTest {v : ℕ} (x : GraphInput v) (i j : Fin v) : Prop :=
  i.val < j.val → edgeBit x i j = true

private theorem circuitEdge {v : ℕ} (i j : Fin v) :
    B 1 (fun x : GraphInput v => edgeBit x i j = true) := by
  by_cases h : i = j
  · exact b_congr b_false (by intro x; simp [edgeBit,h])
  · exact b_congr (b_input (edgeIndex i.val j.val)) (by intro x; simp [edgeBit,h])

private theorem circuitPair {v : ℕ} (i j : Fin v) :
    B 1 (fun x : GraphInput v => PairTest x i j) := by
  by_cases h : i.val < j.val
  · exact b_congr (circuitEdge i j) (by intro x; simp [PairTest,h])
  · exact b_congr b_true (by intro x; simp [PairTest,h])

private theorem circuitHigh (v k : ℕ) (i : Fin v) :
    B ((v+2)^3) (fun x : GraphInput v => i ∈ highSet k x) := by
  classical
  have b := b_threshold (Finset.univ : Finset (Fin v))
    (fun j (x : GraphInput v) => edgeBit x i j = true) 1 (k-1)
    (fun j _ => circuitEdge i j)
  apply b_congr (b_mono b ?_)
  · intro x
    simp [highSet]
  · simp only [Finset.card_univ, Fintype.card_fin, Nat.mul_one]
    nlinarith [Nat.zero_le (v^3)]

private theorem circuitInside {v : ℕ} (k : ℕ) (T : Finset (Fin v)) :
    B ((v+2)^4) (fun x : GraphInput v => T ⊆ highSet k x) := by
  classical
  have b := b_all T (fun i (x : GraphInput v) => i ∈ highSet k x)
    ((v+2)^3) (fun i _ => circuitHigh v k i)
  apply b_congr (b_mono b ?_)
  · intro x
    exact ⟨fun h i hi => h i hi, fun h i hi => h hi⟩
  · have ht : T.card ≤ v := by simpa using Finset.card_le_univ T
    calc
      _ ≤ v * ((v+2)^3+1) + 1 := by gcongr
      _ ≤ (v+2)^4 := by nlinarith [Nat.zero_le (v^3)]

private theorem circuitClique {v : ℕ} (T : Finset (Fin v)) :
    B ((v+2)^4) (fun x : GraphInput v => CliqueOn (PairTest x) T) := by
  classical
  have ht : T.card ≤ v := by simpa using Finset.card_le_univ T
  have row (i : Fin v) : B ((v+2)^2) (fun x : GraphInput v => ∀ j ∈ T, PairTest x i j) := by
    apply b_mono (b_all T (fun j (x : GraphInput v) => PairTest x i j) 1
      (fun j _ => circuitPair i j))
    calc
      _ ≤ v * (1+1) + 1 := by gcongr
      _ ≤ (v+2)^2 := by nlinarith [Nat.zero_le (v^2)]
  apply b_mono (b_all T (fun i (x : GraphInput v) => ∀ j ∈ T, PairTest x i j)
    ((v+2)^2) (fun i _ => row i))
  calc
    _ ≤ v * ((v+2)^2+1) + 1 := by gcongr
    _ ≤ (v+2)^4 := by nlinarith [Nat.zero_le (v^4), Nat.zero_le (v^3)]

private theorem circuitOutside {v : ℕ} (k : ℕ) (U T : Finset (Fin v)) :
    B ((v+2)^4) (fun x : GraphInput v => k ≤ (highSet k x \ U).card + T.card) := by
  classical
  let I := (Finset.univ : Finset (Fin v)) \ U
  have b := b_threshold I (fun i (x : GraphInput v) => i ∈ highSet k x) ((v+2)^3)
    (k-T.card) (fun i _ => circuitHigh v k i)
  apply b_congr (b_mono b ?_)
  · intro x
    have eqn : I.filter (fun i => i ∈ highSet k x) = highSet k x \ U := by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [eqn]
    omega
  · have hi : I.card ≤ v := by simpa using Finset.card_le_univ I
    calc
      _ ≤ v * ((v+2)^3) + 2*(v+1)^2+2 := by gcongr
      _ ≤ (v+2)^4 := by nlinarith [Nat.zero_le (v^3)]

private theorem circuitLocal {v : ℕ} (k : ℕ) (hv : 3 ≤ v) (U T : Finset (Fin v)) :
    B ((v+2)^5) (fun x : GraphInput v => T ⊆ highSet k x ∧
      CliqueOn (PairTest x) T ∧ k ≤ (highSet k x \ U).card + T.card) := by
  apply b_mono (b_and (circuitInside k T) (b_and (circuitClique T) (circuitOutside k U T)))
  have hpos : 0 < (v+2)^4 := by positivity
  calc
    _ ≤ 5 * (v+2)^4 := by omega
    _ ≤ (v+2) * (v+2)^4 := Nat.mul_le_mul_right _ (by omega)
    _ = (v+2)^5 := by ring

private theorem circuitFoldBound {v s p q : ℕ} (h : s ≤ (v+2)^p) :
    s * ((v+2)^q+1) + 1 ≤ (v+2)^(p+q+2) := by
  have bump (a : ℕ) : (v+2)^a+1 ≤ (v+2)^(a+1) := by
    rw [pow_succ]
    have pos : 0 < (v+2)^a := by positivity
    have hh := Nat.mul_le_mul_left ((v+2)^a) (show 2 ≤ v+2 by omega)
    omega
  calc
    _ ≤ (v+2)^p * (v+2)^(q+1) + 1 := by gcongr; exact bump q
    _ = (v+2)^(p+q+1) + 1 := by rw [← pow_add]; congr 2
    _ ≤ _ := bump (p+q+1)

private def localTest {v : ℕ} (k : ℕ) (U : Finset (Fin v)) (x : GraphInput v) : Prop :=
  ∃ T ⊆ highSet k x ∩ U, CliqueOn (PairTest x) T ∧ k ≤ (highSet k x \ U).card + T.card

private theorem circuitSet {v : ℕ} (k : ℕ) (hv : 3 ≤ v) (U : Finset (Fin v)) (hu : U.card ≤ 30) :
    B ((v+2)^37) (localTest k U) := by
  classical
  have b := b_any U.powerset (fun T (x : GraphInput v) => T ⊆ highSet k x ∧
    CliqueOn (PairTest x) T ∧ k ≤ (highSet k x \ U).card + T.card)
    ((v+2)^5) (fun T _ => circuitLocal k hv U T)
  have hc : U.powerset.card ≤ (v+2)^30 := by
    rw [Finset.card_powerset]
    calc
      _ ≤ 2^30 := Nat.pow_le_pow_right (by decide) hu
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  apply b_congr (b_mono b (circuitFoldBound (q:=5) hc))
  intro x
  constructor
  · rintro ⟨T, hU, hH, hC, hK⟩
    exact ⟨T, Finset.subset_inter hH (Finset.mem_powerset.1 hU), hC, hK⟩
  · rintro ⟨T,hT,hC,hK⟩
    exact ⟨T,Finset.mem_powerset.2 (hT.trans Finset.inter_subset_right),
      hT.trans Finset.inter_subset_left,hC,hK⟩

private theorem circuitLevel (v k r : ℕ) (hv : 3 ≤ v) (hr : r ≤ 30) :
    B ((v+2)^69) (fun x : GraphInput v =>
      ∀ U ∈ (Finset.univ : Finset (Fin v)).powersetCard r, localTest k U x) := by
  classical
  have b := b_all ((Finset.univ : Finset (Fin v)).powersetCard r) (localTest k)
    ((v+2)^37) (fun U hU => circuitSet k hv U ((Finset.mem_powersetCard.1 hU).2.le.trans hr))
  have hc : ((Finset.univ : Finset (Fin v)).powersetCard r).card ≤ (v+2)^30 := by
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    calc
      _ ≤ v^r := Nat.choose_le_pow _ _
      _ ≤ (v+2)^r := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hr
  exact b_mono b (circuitFoldBound (q:=37) hc)

theorem graphTestsCircuit (v k : ℕ) (hv : 3 ≤ v) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ (v+2)^80 ∧ ∀ x : GraphInput v,
      C.eval (List.ofFn x) = true ↔ ∀ U : Finset (Fin v), U.card ≤ 30 →
        ∃ T ⊆ highSet k x ∩ U, CliqueOn (fun i j => i.val < j.val → edgeBit x i j = true) T ∧
          k ≤ (highSet k x \ U).card + T.card := by
  classical
  have b := b_all (Finset.range 31) (fun r (x : GraphInput v) =>
    ∀ U ∈ (Finset.univ : Finset (Fin v)).powersetCard r, localTest k U x)
    ((v+2)^69) (fun r hr => circuitLevel v k r hv (by have := Finset.mem_range.1 hr; omega))
  have hc : (Finset.range 31).card ≤ (v+2)^5 := by
    rw [Finset.card_range]
    exact le_trans (by decide : 31 ≤ 2^5) (Nat.pow_le_pow_left (by omega) _)
  have hcost : (Finset.range 31).card * ((v+2)^69+1) + 1 ≤ (v+2)^80 :=
    (circuitFoldBound (q:=69) hc).trans (Nat.pow_le_pow_right (by omega) (by decide))
  apply b_finish
  apply b_congr (b_mono b hcost)
  intro x
  constructor
  · intro allSets U hU
    exact allSets U.card (Finset.mem_range.2 (by omega)) U
      (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,rfl⟩)
  · intro allSets r hr U hU
    apply allSets U
    have h := (Finset.mem_powersetCard.1 hU).2
    have lt := Finset.mem_range.1 hr
    omega

end PEqualNP.Outside.L_meta_119410

open PEqualNP.Outside.L_meta_119410

theorem PEqualNP.Outside.L_meta_119410 : (∃ c : ℕ, ∀ v k : ℕ, 3 ≤ k → k ≤ v →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ (v + 2) ^ c ∧
    ∀ x : Fin (v * (v - 1) / 2) → Bool,
      k * (k - 1) / 2 ≤ (List.ofFn x).count true → (List.ofFn x).count true ≤ k * (k - 1) / 2 + k →
      (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) := by
  refine ⟨80, ?_⟩
  intro v k hk hkv
  obtain ⟨C, hmono, hsize, test⟩ := graphTestsCircuit v k (by omega)
  refine ⟨C, hmono, hsize, ?_⟩
  intro x _hlo hhi
  have criterion := clique_iff_small_tests (fun i j : Fin v => i.val < j.val → edgeBit x i j = true)
    (highSet k x) k (high_card_le hk x hhi)
  constructor
  · intro accepted
    obtain ⟨S, _, hs, cl⟩ := criterion.mpr ((test x).mp accepted)
    refine ⟨S, hs, ?_⟩
    intro i hi j hj hij
    have e := cl i hi j hj hij
    rwa [edgeBit_lt x hij] at e
  · rintro ⟨S, hs, cl⟩
    have good : CliqueOn (fun i j : Fin v => i.val < j.val → edgeBit x i j = true) S := by
      intro i hi j hj hij
      rw [edgeBit_lt x hij]
      exact cl i hi j hj hij
    exact (test x).mpr (criterion.mp ⟨S, clique_mem_high x S hs good, hs, good⟩)
