import PEqualNP.Defs
import Mathlib.Analysis.SpecificLimits.Normed

namespace PEqualNP.Outside.L_meta_171481

open Classical
open MetaComplexity

private inductive T (A : Type)
  | lit (i : A) (neg : Bool)
  | fork (c : Bool) (l r : T A)

private abbrev R (A : Type) := Bool ⊕ T A
private abbrev Atom (A : Type) := Bool ⊕ (A × Bool)

private def op (c x y : Bool) := if x = c then c else y

private theorem opComm (c x y : Bool) : op c x y = op c y x := by
  cases c <;> cases x <;> cases y <;> rfl

private def ev {A} (x : A → Bool) : T A → Bool
  | .lit i b => xor (x i) b
  | .fork c l r => op c (ev x l) (ev x r)

private def valR {A} (x : A → Bool) : R A → Bool := Sum.elim id (ev x)

private def wt {A} (w : A → ℕ) : T A → ℕ
  | .lit i _ => w i
  | .fork _ l r => wt w l + wt w r

private abbrev sz {A} := @wt A (fun _ => 1)
private def cost {A} : R A → ℕ := Sum.elim (fun _ => 0) sz

private theorem szPos {A} (t : T A) : 0 < sz t := by
  induction t <;> simp_all [sz, wt]

private def merge {A} (c : Bool) : R A → R A → R A
  | .inl a, q => if a = c then .inl c else q
  | .inr t, .inl b => if b = c then .inl c else .inr t
  | .inr t, .inr u => .inr (.fork c t u)

private theorem valMerge {A} (x : A → Bool) (c) (p q : R A) :
    valR x (merge c p q) = op c (valR x p) (valR x q) := by
  rcases p with a|p
  · by_cases h : a = c <;> simp [merge, valR, op, h]
  rcases q with b|q
  · rw [opComm]
    by_cases h : b = c <;> simp [merge, valR, op, h]
  · rfl

private theorem costMerge {A} (c) (p q : R A) :
    cost (merge c p q) ≤ cost p + cost q := by
  cases p <;> cases q <;> simp [merge, cost, sz, wt] <;> split <;> simp

private def useAtom {A} (s : Bool) : Atom A → R A
  | .inl b => .inl (xor b s)
  | .inr (i,b) => .inr (.lit i (xor b s))

private def readA {A} (x : A → Bool) : Atom A → Bool
  | .inl b => b
  | .inr (i,b) => xor (x i) b

private def bitCost {A} : Atom A → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

private theorem valUse {A} (x : A → Bool) (s) (v : Atom A) :
    valR x (useAtom s v) = xor (readA x v) s := by
  rcases v with b|⟨i,b⟩
  · rfl
  · simp [useAtom, readA, valR, ev]

private theorem costUse {A} (s) (v : Atom A) : cost (useAtom s v) = bitCost v := by
  rcases v with b|⟨i,b⟩ <;> rfl

private def substT {A B} (p : A → Atom B) : T A → R B
  | .lit i b => useAtom b (p i)
  | .fork c l r => merge c (substT p l) (substT p r)

private theorem valSub {A B} (p : A → Atom B) (x : B → Bool) (t : T A) :
    valR x (substT p t) = ev (fun i => readA x (p i)) t := by
  induction t <;> simp_all [substT, ev, valUse, valMerge]

private theorem costSub {A B} (p : A → Atom B) (t : T A) :
    cost (substT p t) ≤ wt (fun i => bitCost (p i)) t := by
  induction t with
  | lit i b => exact (costUse b (p i)).le
  | fork c l r hl hr => exact (costMerge c _ _).trans (Nat.add_le_add hl hr)

private theorem wtSum {A S} [Fintype S] (w : S → A → ℕ) (t : T A) :
    (∑ s, wt (w s) t) = wt (fun i => ∑ s, w s i) t := by
  induction t <;> simp_all [wt, Finset.sum_add_distrib]

private theorem wtBound {A} (w : A → ℕ) (a b : ℕ) (h : ∀ i, a * w i ≤ b)
    (t : T A) : a * wt w t ≤ b * sz t := by
  induction t <;> simp_all [wt, sz, Nat.mul_add, Nat.add_le_add]

private abbrev Seed (A : Type) := (A → Bool) × Bool

private def proj {A} (s : Seed A) (i : A × Bool) : Atom A :=
  if s.1 i.1 = i.2 then .inr (i.1, s.2) else .inl s.2

private def pairX {A} (x : A × Bool → Bool) (i : A) := xor (x (i,false)) (x (i,true))

private theorem pairRead {A} (s : Seed A) (x : A → Bool) :
    pairX (fun i => readA x (proj s i)) = x := by
  funext i
  cases h : s.1 i <;> cases hb : s.2 <;> cases hx : x i <;> simp [pairX, proj, readA,h,hb,hx]

private theorem marg {A} [Fintype A] [DecidableEq A] (i : A) (g : Bool → ℕ) :
    2 * (∑ s : A → Bool, g (s i)) = Fintype.card (A → Bool) * (g true + g false) := by
  let e := Equiv.funSplitAt i Bool
  have h := e.sum_comp (fun p => g p.1)
  change (∑ s : A → Bool, g (s i)) = _ at h
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_congr e]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_bool]
  ring

private theorem margTwo {A} [Fintype A] [DecidableEq A] (i j : A) (hne : j ≠ i) (g : Bool → Bool → ℕ) :
    4 * (∑ s : A → Bool, g (s i) (s j)) =
      Fintype.card (A → Bool) * ((g true true + g true false) + (g false true + g false false)) := by
  let e := Equiv.funSplitAt i Bool
  let j' : {v // v ≠ i} := ⟨j,hne⟩
  have h := e.sum_comp (fun p => g p.1 (p.2 j'))
  change (∑ s : A → Bool, g (s i) (s j)) = _ at h
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_bool]
  have h₁ := marg j' (g true)
  have h₂ := marg j' (g false)
  nlinarith only [h₁,h₂]

private theorem liveSum {A} [Fintype A] [DecidableEq A] (i : A × Bool) :
    2 * (∑ s : Seed A, bitCost (proj s i)) = Fintype.card (Seed A) := by
  let g (v : Bool) : ℕ := if v = i.2 then 2 else 0
  have h := marg i.1 g
  rw [Fintype.sum_prod_type]
  have e (f : A → Bool) : (∑ b : Bool, bitCost (proj (f,b) i)) = g (f i.1) := by
    by_cases hv : f i.1 = i.2 <;> simp [g, bitCost, proj, hv]
  simp_rw [e]
  rw [h]
  cases hi : i.2 <;> simp [g, hi, Seed]

private def otherW {A} [DecidableEq A] (s : Seed A) (i : A × Bool) (v : Bool) (j : A × Bool) :=
  if j = i ∨ (s.1 i.1 ≠ i.2 ∧ s.2 = v) then 0 else bitCost (proj s j)

private theorem otherSum {A} [Fintype A] [DecidableEq A] (i j : A × Bool) (v : Bool) :
    8 * (∑ s : Seed A, otherW s i v j) ≤ 3 * Fintype.card (Seed A) := by
  by_cases he : j = i
  · simp [otherW, he]
  let g (a b : Bool) : ℕ := if b = j.2 then (if a = i.2 then 2 else 1) else 0
  have e (f : A → Bool) : (∑ b : Bool, otherW (f,b) i v j) = g (f i.1) (f j.1) := by
    by_cases hi : f i.1 = i.2 <;> by_cases hj : f j.1 = j.2 <;> cases v <;>
      simp [otherW, proj, bitCost, g, he, hi, hj]
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  simp only [Seed, Fintype.card_prod, Fintype.card_bool]
  by_cases h : j.1 = i.1
  · simp_rw [h]
    have hh := marg i.1 (fun b => g b b)
    have hij : j.2 ≠ i.2 := fun eq => he (Prod.ext h eq)
    have hg : g true true + g false false = 1 := by
      cases hi : i.2 <;> cases hj : j.2 <;> simp_all [g]
    rw [hg, Nat.mul_one] at hh
    omega
  · have hh := margTwo i.1 j.1 h g
    have hg : (g true true + g true false) + (g false true + g false false) = 3 := by
      cases hi : i.2 <;> cases hj : j.2 <;> simp [g,hi,hj]
    rw [hg] at hh
    omega

private def Small {A} [Fintype A] [DecidableEq A] (t : T (A × Bool)) : Prop :=
  ∃ u : Seed A → R A, (∀ s x, valR x (u s) = ev (fun j => readA x (proj s j)) t) ∧
    16 * (∑ s, cost (u s)) ≤ 7 * Fintype.card (Seed A) * sz t

private theorem litSmall {A} [Fintype A] [DecidableEq A] (i : A × Bool) (b c : Bool)
    (t : T (A × Bool)) : Small (.fork c (.lit i b) t) := by
  let p (s : Seed A) (j : A × Bool) : Atom A :=
    if j = i then .inl (xor (!c) b) else proj s j
  let u (s : Seed A) := merge c (useAtom b (proj s i)) (substT (p s) t)
  refine ⟨u, ?_, ?_⟩
  · intro s x
    simp only [u, valMerge, valUse, valSub, ev]
    by_cases hi : readA x (proj s i) = xor (!c) b
    · congr 2
      funext j
      by_cases hj : j = i
      · subst j
        simpa only [p,ite_true,readA] using hi.symm
      · simp [p,hj]
    · have hc : xor (readA x (proj s i)) b = c := by
        revert hi
        cases readA x (proj s i) <;> cases b <;> cases c <;> decide
      simp [hc,op]
  · have bound (s : Seed A) :
        cost (u s) ≤ bitCost (proj s i) + wt (otherW s i (xor c b)) t := by
      by_cases h : s.1 i.1 ≠ i.2 ∧ s.2 = xor c b
      · have hs : useAtom b (proj s i) = .inl c := by
          simp only [proj, ite_eq_right h.1, useAtom, h.2]
          cases c <;> cases b <;> rfl
        simp [u, hs, merge, cost]
      · have eq : (fun j => bitCost (p s j)) = otherW s i (xor c b) := by
          funext j
          by_cases hj : j = i <;> simp [p,otherW,hj,h,bitCost]
        have hs := costSub (p s) t
        rw [eq] at hs
        exact (costMerge c _ _).trans (Nat.add_le_add (costUse _ _).le hs)
    have hb := Finset.sum_le_sum (s := Finset.univ) fun s _ => bound s
    rw [Finset.sum_add_distrib, wtSum] at hb
    have hw := wtBound (fun j => ∑ s, otherW s i (xor c b) j) 8
      (3 * Fintype.card (Seed A)) (fun j => otherSum i j _) t
    have hl := liveSum i
    have hp := Nat.mul_le_mul_left (Fintype.card (Seed A)) (show 1 ≤ sz t from szPos t)
    simp only [sz,wt] at *
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at *
    omega

private theorem forkSmall {A} [Fintype A] [DecidableEq A] (t : T (A × Bool)) :
    1 < sz t → Small t := by
  induction t with
  | lit i b => simp [sz,wt]
  | fork c l r hl hr =>
    intro _
    cases l with
    | lit i b => exact litSmall i b c r
    | fork d l₁ l₂ =>
      cases r with
      | lit i b =>
        obtain ⟨u,he,hs⟩ := litSmall i b c (.fork d l₁ l₂)
        refine ⟨u, fun s x => (he s x).trans (opComm _ _ _), ?_⟩
        simpa only [sz,wt,Nat.add_comm 1] using hs
      | fork e r₁ r₂ =>
        obtain ⟨u,hu,hs⟩ := hl (by change 1 < sz l₁ + sz l₂; have := szPos l₁; have := szPos l₂; omega)
        obtain ⟨v,hv,ht⟩ := hr (by change 1 < sz r₁ + sz r₂; have := szPos r₁; have := szPos r₂; omega)
        refine ⟨fun s => merge c (u s) (v s), fun s x => by simp [valMerge,hu,hv,ev], ?_⟩
        have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => costMerge c (u s) (v s)
        rw [Finset.sum_add_distrib] at h
        exact (Nat.mul_le_mul_left 16 h).trans (by simpa [sz,wt,Nat.mul_add] using Nat.add_le_add hs ht)

private theorem pick {S : Type} [Fintype S] [Nonempty S] (g : S → ℕ) :
    ∃ s, Fintype.card S * g s ≤ ∑ s, g s := by
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  exact ⟨s, by simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hs j (Finset.mem_univ _)⟩

private theorem thin {A} [Fintype A] [DecidableEq A] (t : R (A × Bool)) :
    ∃ (s : Seed A) (u : R A),
      (∀ x, valR x u = valR (fun j => readA x (proj s j)) t) ∧
      16 * (cost u - 1) ≤ 7 * (cost t - 1) := by
  cases t with
  | inl b => exact ⟨default,.inl b,fun _ => rfl,by simp [cost]⟩
  | inr t =>
    cases t with
    | lit i b =>
      refine ⟨default, useAtom b (proj default i), fun x => valUse x _ _, ?_⟩
      rw [costUse]
      cases proj (default : Seed A) i <;> simp [bitCost]
    | fork c l r =>
      obtain ⟨u,he,hs⟩ := forkSmall (.fork c l r)
        (by change 1 < sz l + sz r; have := szPos l; have := szPos r; omega)
      obtain ⟨s,h⟩ := pick fun s => cost (u s)
      refine ⟨s,u s,he s,?_⟩
      have hh := (Nat.mul_le_mul_left 16 h).trans hs
      rw [Nat.mul_left_comm, Nat.mul_right_comm 7, Nat.mul_comm _ (Fintype.card (Seed A))] at hh
      have H := Nat.le_of_mul_le_mul_left hh Fintype.card_pos
      change 16 * (cost (u s) - 1) ≤ 7 * (sz (.fork c l r) - 1)
      omega

private def Ix (A : Type) : ℕ → Type
  | 0 => A
  | d+1 => Ix A d × Bool

private instance ixFin (A) [Fintype A] : (d : ℕ) → Fintype (Ix A d)
  | 0 => ‹Fintype A›
  | d+1 => letI := ixFin A d; inferInstanceAs (Fintype (Ix A d × Bool))

private theorem ixCard (A) [Fintype A] (d) : Fintype.card (Ix A d) = Fintype.card A * 2^d := by
  induction d with
  | zero => simp [Ix]
  | succ d ih =>
    change Fintype.card (Ix A d × Bool) = _
    simp [ih,pow_succ,Nat.mul_assoc]

private def foldX {A : Type} : (d : ℕ) → (Ix A d → Bool) → A → Bool
  | 0, x => x
  | d+1, x => foldX d (pairX x)

private theorem iterateThin {A} [Fintype A] (h : (A → Bool) → Bool) (d) (t : R (Ix A d))
    (ht : ∀ x, valR x t = h (foldX d x)) :
    ∃ u : R A, (∀ x, valR x u = h x) ∧ 16^d * (cost u - 1) ≤ 7^d * (cost t - 1) := by
  classical
  induction d with
  | zero => exact ⟨t,ht,by simp only [pow_zero,one_mul]; exact Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨s,v,he,hc⟩ := thin (A := Ix A d) t
    obtain ⟨u,hu,hs⟩ := ih v (fun x => (he x).trans ((ht _).trans
      (congrArg (fun y => h (foldX d y)) (pairRead s x))))
    refine ⟨u,hu,?_⟩
    calc
      16^(d+1) * (cost u - 1) = 16 * (16^d * (cost u - 1)) := by ring
      _ ≤ 16 * (7^d * (cost v - 1)) := Nat.mul_le_mul_left _ hs
      _ = 7^d * (16 * (cost v - 1)) := by ring
      _ ≤ 7^d * (7 * (cost t - 1)) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring

private abbrev Tok (A : Type) := Option (Bool ⊕ Atom A)

private def code {A} : T A → List (Tok A)
  | .lit i b => [some (.inr (.inr (i,b)))]
  | .fork c l r => code l ++ code r ++ [some (.inl c)]

private def runTok {A} (x : A → Bool) (s : List Bool) : Tok A → List Bool
  | none => s
  | some (.inr a) => readA x a :: s
  | some (.inl c) => match s with
    | r :: l :: t => op c l r :: t
    | _ => []

private theorem runCode {A} (x : A → Bool) (t : T A) (s : List Bool) :
    (code t).foldl (runTok x) s = ev x t :: s := by
  induction t generalizing s <;> simp_all [code, ev, runTok, readA]

private theorem codeLen {A} (t : T A) : (code t).length + 1 = 2 * sz t := by
  induction t <;> simp_all [code, sz, wt]; omega

private theorem tableCount {A : Type} [Fintype A] (s : ℕ)
    (h : ∀ f : (A → Bool) → Bool, ∃ t : R A, (∀ x, valR x t = f x) ∧ cost t ≤ s) :
    2^Fintype.card A ≤ (5 + 2 * Fintype.card A) * (2*s+1) := by
  classical
  let m := 2*s+1
  let decode (w : Fin m → Tok A) (x : A → Bool) :=
    ((List.ofFn w).foldl (runTok x) []).headD false
  have sur : Function.Surjective decode := by
    intro f
    obtain ⟨t,ht,hs⟩ := h f
    obtain ⟨w,hl,hw⟩ : ∃ w : List (Tok A), w.length ≤ m ∧
        ∀ x, w.foldl (runTok x) [] = [f x] := by
      rcases t with b|t
      · exact ⟨[some (.inr (.inl b))],by simp [m],fun x => congrArg (fun z => [z]) (ht x)⟩
      · have := codeLen t
        change sz t ≤ s at hs
        exact ⟨code t,by dsimp [m]; omega,fun x => (runCode x t []).trans (congrArg (fun z => [z]) (ht x))⟩
    let ws := w ++ List.replicate (m-w.length) none
    have len : ws.length = m := by simp [ws]; omega
    let v (i : Fin m) := ws[i.val]'(by rw [len]; exact i.isLt)
    have hv : List.ofFn v = ws := by
      apply List.ext_getElem
      · rw [List.length_ofFn,len]
      · intro i h₁ h₂
        rw [List.getElem_ofFn]
    refine ⟨v,?_⟩
    funext x
    have nop (k : ℕ) : (List.replicate k (none : Tok A)).foldl (runTok x) [f x] = [f x] := by
      induction k <;> simp_all [List.replicate_succ,runTok]
    change ((List.ofFn v).foldl (runTok x) []).headD false = _
    rw [hv,show ws = _ from rfl,List.foldl_append,hw,nop]
    rfl
  have hh := Fintype.card_le_of_surjective _ sur
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at hh
  have hc : Fintype.card (Tok A) = 5 + 2 * Fintype.card A := by
    simp [Tok,Atom]; omega
  rw [hc] at hh
  let z := 5 + 2 * Fintype.card A
  have hp : z ≤ 2^z := (Nat.lt_two_pow_self).le
  have hh' := hh.trans (Nat.pow_le_pow_left hp m)
  rw [← pow_mul] at hh'
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh'

private def Layer (A : Type) : ℕ → Type
  | 0 => A
  | d+1 => Layer A d ⊕ Ix A (d+1)

private instance layerFin (A) [Fintype A] : (d : ℕ) → Fintype (Layer A d)
  | 0 => ‹Fintype A›
  | d+1 => letI := layerFin A d; inferInstanceAs (Fintype (Layer A d ⊕ Ix A (d+1)))

private theorem layerCard (A) [Fintype A] (d) :
    Fintype.card (Layer A d) + Fintype.card A = 2 * (Fintype.card A * 2^d) := by
  induction d with
  | zero => change Fintype.card A + Fintype.card A = _; simp; omega
  | succ d ih =>
    change Fintype.card (Layer A d ⊕ Ix A (d+1)) + _ = _
    rw [Fintype.card_sum,ixCard,pow_succ,← Nat.mul_assoc (Fintype.card A)]
    omega

private def root {A : Type} : (d : ℕ) → A → Layer A d
  | 0, a => a
  | d+1, a => .inl (root d a)

private def lastL {A : Type} : (d : ℕ) → Ix A d → Layer A d
  | 0, a => a
  | _+1, a => .inr a

private def bottom {A : Type} : (d : ℕ) → Layer A d → Option (Ix A d)
  | 0, a => some a
  | _+1, .inl _ => none
  | _+1, .inr a => some a

private theorem botLast {A : Type} (d) (i : Ix A d) : bottom d (lastL d i) = some i := by
  cases d <;> rfl

private theorem lastBot {A : Type} {d} {l : Layer A d} {i} (h : bottom d l = some i) :
    l = lastL d i := by
  cases d with
  | zero => exact Option.some.inj h
  | succ d =>
    cases l with
    | inl l => contradiction
    | inr j => exact congrArg Sum.inr (Option.some.inj h)

private def wire {A : Type} : (d : ℕ) → Layer A d → Bool → Layer A d → Prop
  | 0, _, _, _ => False
  | d+1, .inl l, b, .inl j => wire d l b j
  | d+1, .inl l, b, .inr j => l = lastL d j.1 ∧ b = j.2
  | _+1, .inr _, _, _ => False

private theorem wireNe {A : Type} (d) (l j : Layer A d) (b) (h : wire d l b j) : l ≠ j := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    rcases l with l|l <;> rcases j with j|j
    · exact fun e => ih l j h (Sum.inl.inj e)
    · exact Sum.inl_ne_inr
    all_goals contradiction

private abbrev St := Bool → Bool
private def out (v : St) := xor (v false) (v true)
private def Cons {A : Type} {d} (v : Layer A d → St) :=
  ∀ l b j, wire d l b j → v l b = out (v j)

private theorem witness {A : Type} (d) (y : Ix A d → St) :
    ∃ v : Layer A d → St, Cons v ∧ (∀ i, v (lastL d i) = y i) ∧
      ∀ a, out (v (root d a)) = foldX d (fun i => out (y i)) a := by
  induction d with
  | zero => exact ⟨y, fun _ _ _ h => h.elim, fun _ => rfl, fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨v,hv,hl,hr⟩ := ih (fun i b => out (y (i,b)))
    refine ⟨Sum.elim v y, ?_, fun _ => rfl,hr⟩
    rintro (l|l) b (j|j) h
    · exact hv l b j h
    · obtain ⟨rfl,rfl⟩ := h
      exact congrFun (hl _) _
    all_goals contradiction

private theorem forced {A : Type} (d) (v : Layer A d → St) (hv : Cons v) (x : Ix A d → Bool)
    (hl : ∀ i, out (v (lastL d i)) = x i) :
    ∀ a, out (v (root d a)) = foldX d x a := by
  induction d with
  | zero => exact hl
  | succ d ih =>
    apply ih (fun l => v (.inl l)) (fun l b j h => hv (.inl l) b (.inl j) h) (pairX x)
    intro i
    have h (b : Bool) := (hv (.inl (lastL d i)) b (.inr (i,b)) ⟨rfl,rfl⟩).trans (hl (i,b))
    exact congrArg₂ xor (h false) (h true)

private abbrev Addr (a : ℕ) := Bool × Fin a
private abbrev Color (a d : ℕ) := Unit ⊕ (Bool ⊕ Layer (Addr a) d)
private abbrev Pos (m q : ℕ) := Fin m × Fin q
private abbrev Dom {a d} (m q : ℕ) : Color a d → Type
  | .inl _ => Fin m
  | .inr (.inl _) => Fin a → Bool
  | .inr (.inr _) => Fin q × St

private instance domFin {a d} (m q) : (c : Color a d) → Fintype (Dom m q c)
  | .inl _ => inferInstanceAs (Fintype (Fin m))
  | .inr (.inl _) => inferInstanceAs (Fintype (Fin a → Bool))
  | .inr (.inr _) => inferInstanceAs (Fintype (Fin q × St))

private abbrev Vert (a d m q : ℕ) := (c : Color a d) × Dom m q c

private def glue {a} (l r : Fin a → Bool) (i : Addr a) := if i.1 then r i.2 else l i.2

private noncomputable def req {a d m q} (z : Pos m q) (h : (Addr a → Bool) → Bool) :
    (c e : Color a d) → Dom m q c → Dom m q e → Atom (Ix (Addr a) d)
  | .inl _, .inr (.inr l), t, w =>
    if (t,w.1) = z then
      match bottom d l with
      | some i => .inr (i,!(out w.2))
      | none => .inl true
    else .inl false
  | .inr (.inr l), .inr (.inr j), w, v =>
    .inl (decide (∀ b, wire d l b j → w.2 b = out v.2))
  | .inr (.inl b), .inr (.inr l), u, w =>
    .inl (decide (∀ i, root d (b,i) = l → u i = out w.2))
  | .inr (.inl false), .inr (.inl true), u, v => .inl (h (glue u v))
  | _, _, _, _ => .inl true

private theorem reqBudget {a d m q} (h : (Addr a → Bool) → Bool) (u v : Vert a d m q) :
    (∑ z : Pos m q, bitCost (req z h u.1 v.1 u.2 v.2)) ≤ 1 := by
  rcases u with ⟨(_|(_|l)),u⟩ <;> rcases v with ⟨(_|(_|j)),v⟩
  all_goals try (change (∑ _ : Pos m q, (0:ℕ)) ≤ 1; simp)
  · change Fin m at u
    change Fin q × St at v
    apply le_trans (Finset.sum_le_sum (g := fun z : Pos m q => if (u,v.1) = z then 1 else 0) _)
    · rw [Finset.sum_ite_eq]; simp
    · intro z _
      by_cases e : (u,v.1) = z
      · cases hh : bottom d j <;> simp [req,e,hh,bitCost]
      · simp [req,e,bitCost]
  · rename_i b t
    cases b <;> cases t <;> simp [req,bitCost]

private abbrev Valid {a d m q} (z : Pos m q) (h : (Addr a → Bool) → Bool)
    (x : Ix (Addr a) d → Bool) (v : (c : Color a d) → Dom m q c) :=
  ∀ c e, c ≠ e → readA x (req z h c e (v c) (v e)) = true

private theorem reqIff {a d m q} (z : Pos m q) (h : (Addr a → Bool) → Bool)
    (x : Ix (Addr a) d → Bool) :
    (∃ v, Valid z h x v) ↔ h (foldX d x) = true := by
  classical
  constructor
  · rintro ⟨v,hv⟩
    let s (l : Layer (Addr a) d) := (v (.inr (.inr l))).2
    let w (b : Bool) := v (.inr (.inl b))
    have hs : Cons s := by
      intro l b j e
      have hh := hv (.inr (.inr l)) (.inr (.inr j)) (by simpa using wireNe d l j b e)
      exact (of_decide_eq_true hh) b e
    have hl (i) : out (s (lastL d i)) = x i := by
      have hh := hv (.inl ()) (.inr (.inr (lastL d i))) (by simp)
      simp only [req, botLast] at hh
      split at hh
      · change xor (x i) (!(out (s (lastL d i)))) = true at hh
        cases ha : x i <;> cases hb : out (s (lastL d i)) <;> simp_all
      · contradiction
    have rootEq := forced d s hs x hl
    have hw (b : Bool) (i : Fin a) : w b i = foldX d x (b,i) := by
      have hh := hv (.inr (.inl b)) (.inr (.inr (root d (b,i)))) (by simp)
      exact ((of_decide_eq_true hh) i rfl).trans (rootEq _)
    have he : glue (w false) (w true) = foldX d x := by
      funext ⟨b,i⟩
      cases b <;> exact hw _ _
    exact he ▸ hv (.inr (.inl false)) (.inr (.inl true)) (by simp)
  · intro hh
    obtain ⟨s,hs,hl,hr⟩ := witness d (fun i b => if b then false else x i)
    have hr' (i) : out (s (root d i)) = foldX d x i := by simpa [out] using hr i
    let v : (c : Color a d) → Dom m q c
      | .inl _ => z.1
      | .inr (.inl b) => fun i => foldX d x (b,i)
      | .inr (.inr l) => (z.2,s l)
    refine ⟨v,?_⟩
    rintro (u|(b|l)) (v'|(e|j)) hn
    all_goals try rfl
    · have ze : (z.1,z.2) = z := rfl
      cases hb : bottom d j with
      | none => simp [req,v,ze,hb,readA]
      | some i =>
        have hj := lastBot hb
        subst j
        simp [req,v,ze,botLast,hl,out,readA]
    · cases b <;> cases e <;> try rfl
      have he : glue (fun i => foldX d x (false,i)) (fun i => foldX d x (true,i)) = foldX d x := by
        funext ⟨b,i⟩; cases b <;> rfl
      simpa only [req,v,readA,he] using hh
    · simp only [req,v,readA,decide_eq_true_eq]
      rintro i rfl
      exact (hr' _).symm
    · exact decide_eq_true (fun b he => hs l b j he)

private noncomputable def edgeR {a d m q} (z : Pos m q) (h : (Addr a → Bool) → Bool)
    (u v : Vert a d m q) : R (Ix (Addr a) d) :=
  if u.1 = v.1 then .inl false else
    merge false (useAtom false (req z h u.1 v.1 u.2 v.2)) (useAtom false (req z h v.1 u.1 v.2 u.2))

private theorem edgeBudget {a d m q} (h : (Addr a → Bool) → Bool) (u v : Vert a d m q) :
    (∑ z : Pos m q, cost (edgeR z h u v)) ≤ 2 := by
  by_cases he : u.1 = v.1
  · simp [edgeR,he,cost]
  simp only [edgeR,ite_eq_right he]
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Pos m q))) fun z _ =>
    costMerge false (useAtom false (req z h u.1 v.1 u.2 v.2)) (useAtom false (req z h v.1 u.1 v.2 u.2))
  simp only [costUse,Finset.sum_add_distrib] at hb
  exact hb.trans (Nat.add_le_add (reqBudget h u v) (reqBudget h v u))

private theorem edgeTrue {a d m q} (z : Pos m q) (h : (Addr a → Bool) → Bool)
    (x : Ix (Addr a) d → Bool) (u v : Vert a d m q) :
    valR x (edgeR z h u v) = true ↔ u.1 ≠ v.1 ∧
      readA x (req z h u.1 v.1 u.2 v.2) = true ∧ readA x (req z h v.1 u.1 v.2 u.2) = true := by
  by_cases e : u.1 = v.1
  · simp [edgeR,e,valR]
  · simp [edgeR,e,valMerge,valUse,op]

private abbrev N (n : ℕ) := n * (n-1) / 2
private abbrev E (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private theorem nextN (j : ℕ) : N j + j = N (j+1) := by
  simp only [N,← Nat.choose_two_right]
  simpa [Nat.add_comm] using (Nat.choose_succ_succ j 1).symm

private theorem monN {i j} (h : i ≤ j) : N i ≤ N j := by
  simpa only [N,← Nat.choose_two_right] using Nat.choose_le_choose 2 h

private theorem edgeLt {i j k : ℕ} (h : i < j) (h' : j < k) : N j + i < N k :=
  (Nat.add_lt_add_left h _).trans_le ((nextN j).le.trans (monN h'))

private def idx {n} (e : E n) : Fin (N n) :=
  ⟨N e.val.2.val + e.val.1.val,edgeLt e.property e.val.2.isLt⟩

private theorem idxInj {n} : Function.Injective (@idx n) := by
  rintro ⟨⟨i,j⟩,h⟩ ⟨⟨u,v⟩,h'⟩ he
  have hh := congrArg Fin.val he
  change N j.val + i.val = N v.val + u.val at hh
  change i.val < j.val at h
  change u.val < v.val at h'
  rcases lt_trichotomy j.val v.val with hl|hl|hl
  · have := edgeLt h hl; omega
  · have e : j = v := Fin.ext hl
    subst v
    have : i = u := Fin.ext (by omega)
    subst u; rfl
  · have := edgeLt h' hl; omega

private noncomputable def liftE {A n} (p : E n → R A) (j : Fin (N n)) : R A :=
  if h : ∃ e, idx e = j then p h.choose else .inl false

private theorem liftIdx {A n} (p : E n → R A) (e : E n) : liftE p (idx e) = p e := by
  have he : ∃ e', idx e' = idx e := ⟨e,rfl⟩
  simp only [liftE,dite_eq_left he,idxInj he.choose_spec]

private abbrev GraphPred {n} (k : ℕ) (x : Fin (N n) → Bool) :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
    (List.ofFn x).getD (N j.val + i.val) false = true

private noncomputable def graph {a d m q n} (g : Fin n ≃ Vert a d m q) (z : Pos m q)
    (h : (Addr a → Bool) → Bool) :=
  liftE (fun e : E n => edgeR z h (g e.val.1) (g e.val.2))

private theorem graphBudget {a d m q n} (g : Fin n ≃ Vert a d m q)
    (h : (Addr a → Bool) → Bool) (j : Fin (N n)) :
    (∑ z : Pos m q, cost (graph g z h j)) ≤ 2 := by
  by_cases e : ∃ u, idx u = j
  · obtain ⟨u,rfl⟩ := e
    simp only [graph,liftIdx]
    exact edgeBudget _ _ _
  · simp [graph,liftE,e,cost]

private theorem graphRead {a d m q n} (g : Fin n ≃ Vert a d m q) (z : Pos m q)
    (h : (Addr a → Bool) → Bool) (x : Ix (Addr a) d → Bool) (i j : Fin n) (hl : i < j) :
    (List.ofFn (fun k => valR x (graph g z h k))).getD (N j.val + i.val) false =
      valR x (edgeR z h (g i) (g j)) := by
  let e : E n := ⟨(i,j),hl⟩
  rw [List.getD_eq_getElem, List.getElem_ofFn]
  · exact congrArg (valR x) (liftIdx (fun t => edgeR z h (g t.val.1) (g t.val.2)) e)
  · rw [List.length_ofFn]; exact (idx e).isLt

private theorem graphIff {a d m q n} (g : Fin n ≃ Vert a d m q) (z : Pos m q)
    (h : (Addr a → Bool) → Bool) (x : Ix (Addr a) d → Bool) :
    GraphPred (Fintype.card (Color a d)) (fun k => valR x (graph g z h k)) ↔
      h (foldX d x) = true := by
  classical
  rw [← reqIff z]
  constructor
  · rintro ⟨S,hs,had⟩
    have ok (u v : Vert a d m q) (hu : g.symm u ∈ S) (hv : g.symm v ∈ S) (hn : u ≠ v) :
        u.1 ≠ v.1 ∧ readA x (req z h u.1 v.1 u.2 v.2) = true := by
      have hne : g.symm u ≠ g.symm v := fun H => hn (g.symm.injective H)
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · have H := had _ hu _ hv hlt
        rw [graphRead _ _ _ _ _ _ hlt,g.apply_symm_apply,g.apply_symm_apply,edgeTrue] at H
        exact ⟨H.1,H.2.1⟩
      · have H := had _ hv _ hu hlt
        rw [graphRead _ _ _ _ _ _ hlt,g.apply_symm_apply,g.apply_symm_apply,edgeTrue] at H
        exact ⟨Ne.symm H.1,H.2.2⟩
    let col (i : S) := (g i).1
    have inj : Function.Injective col := by
      intro i j he
      by_contra hne
      have hn : g i ≠ g j := fun e => hne (Subtype.ext (g.injective e))
      exact (ok (g i) (g j) (by simp) (by simp) hn).1 he
    have sur := ((Fintype.bijective_iff_injective_and_card col).2 ⟨inj,by simp [hs]⟩).2
    have allC (c : Color a d) : ∃ w : Dom m q c, g.symm ⟨c,w⟩ ∈ S := by
      obtain ⟨i,rfl⟩ := sur c
      exact ⟨(g i).2,by simp [col]⟩
    choose w hw using allC
    exact ⟨w, fun c e hn => (ok ⟨c,w c⟩ ⟨e,w e⟩ (hw c) (hw e)
      (fun he => hn (congrArg Sigma.fst he))).2⟩
  · rintro ⟨w,hw⟩
    let v (c : Color a d) := g.symm ⟨c,w c⟩
    have hi : Function.Injective v := fun _ _ he => congrArg Sigma.fst (g.symm.injective he)
    refine ⟨Finset.univ.image v, by rw [Finset.card_image_of_injective _ hi,Finset.card_univ], ?_⟩
    intro i hi j hj hij
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hj
    have hn : c ≠ e := fun he => (Nat.ne_of_lt hij) (congrArg (fun t => (v t).val) he)
    rw [graphRead _ _ _ _ _ _ hij,show g (v c) = ⟨c,w c⟩ from g.apply_symm_apply _,
      show g (v e) = ⟨e,w e⟩ from g.apply_symm_apply _,edgeTrue]
    exact ⟨hn,hw c e hn,hw e c hn.symm⟩

private def dual {A} : T A → T A
  | .lit i b => .lit i (!b)
  | .fork c l r => .fork (!c) (dual l) (dual r)

private theorem dualVal {A} (x : A → Bool) (t : T A) : ev x (dual t) = !(ev x t) := by
  induction t with
  | lit i b => cases h : x i <;> cases b <;> simp [dual,ev,h]
  | fork c l r hl hr =>
    simp only [dual,ev,hl,hr]
    cases c <;> cases ev x l <;> cases ev x r <;> rfl

private theorem dualSz {A} (t : T A) : sz (dual t) = sz t := by
  induction t <;> simp_all [sz,dual,wt]

private def negR {A} : R A → R A := Sum.map Bool.not dual

private theorem negVal {A} (x : A → Bool) (t : R A) : valR x (negR t) = !(valR x t) := by
  cases t <;> simp [negR,valR,dualVal]

private theorem negCost {A} (t : R A) : cost (negR t) = cost t := by
  cases t <;> simp [negR,cost,dualSz]

private def mapDM {n A} (p : Fin n → R A) : DMFormula n → R A
  | .lit i b => if b then p i else negR (p i)
  | .and l r => merge false (mapDM p l) (mapDM p r)
  | .or l r => merge true (mapDM p l) (mapDM p r)

private theorem mapVal {n A} (p : Fin n → R A) (x : A → Bool) (t : DMFormula n) :
    valR x (mapDM p t) = t.eval (fun i => valR x (p i)) := by
  induction t with
  | lit i b => cases b <;> simp [mapDM,DMFormula.eval,negVal]
  | and l r hl hr | or l r hl hr =>
    simp only [mapDM,valMerge,hl,hr,DMFormula.eval]
    cases l.eval (fun i => valR x (p i)) <;> rfl

private theorem mapBudget {n A S} [Fintype S] (p : S → Fin n → R A)
    (hp : ∀ i, (∑ s, cost (p s i)) ≤ 2) (t : DMFormula n) :
    (∑ s, cost (mapDM (p s) t)) ≤ 2 * t.leaves := by
  induction t with
  | lit i b => cases b <;> simpa [mapDM,DMFormula.leaves,negCost] using hp i
  | and l r hl hr | or l r hl hr =>
    apply (Finset.sum_le_sum (fun s _ => costMerge _ (mapDM (p s) l) (mapDM (p s) r))).trans
    simpa only [Finset.sum_add_distrib,DMFormula.leaves,Nat.mul_add] using Nat.add_le_add hl hr

private theorem vertCard (a d m q) : Fintype.card (Vert a d m q) =
    m + 2 * 2^a + Fintype.card (Layer (Addr a) d) * (q*4) := by
  rw [Fintype.card_sigma]
  simp [Color, Fintype.sum_sum_type, Dom, St]
  ring

private abbrev V (d : ℕ) := Vert (2*d) d (4^d) (2^d)
private abbrev K (d : ℕ) := Fintype.card (Color (2*d) d)
private abbrev vertices (d : ℕ) := Fintype.card (V d)

private theorem addrCard (d : ℕ) : Fintype.card (Addr (2*d)) = 4*d := by
  simp [Addr]; ring

private theorem verticesBounds (d) : 4^d ≤ vertices d ∧ vertices d ≤ (3+32*d)*4^d := by
  have hl := layerCard (Addr (2*d)) d
  rw [addrCard] at hl
  have hL : Fintype.card (Layer (Addr (2*d)) d) ≤ 2*(4*d*2^d) := by omega
  have he : (2:ℕ)^(2*d) = 4^d := by rw [pow_mul]; rfl
  change 4^d ≤ Fintype.card (Vert (2*d) d (4^d) (2^d)) ∧ _
  simp only [vertices,V,vertCard,he]
  refine ⟨by omega,?_⟩
  calc
    _ ≤ 4^d+2*4^d+(2*(4*d*2^d))*(2^d*4) := by gcongr
    _ = 3*4^d + (32*d)*(2^d*2^d) := by ring
    _ = _ := by rw [← mul_pow]; ring

private theorem powerBalance (d k : ℕ) :
    7^d * (2*(k*4^d)^4) = 128^d * (2*k^4*14^d) := by
  have e : ((4:ℕ)^d)^4 = 256^d := by rw [← pow_mul,Nat.mul_comm d,pow_mul]; rfl
  have f : (7:ℕ)^d * 256^d = 128^d * 14^d := by rw [← mul_pow,← mul_pow]; rfl
  rw [mul_pow,e]
  calc
    _ = (2*k^4)*(7^d*256^d) := by ring
    _ = _ := by rw [f]; ring

private abbrev budget (d : ℕ) := 1 + 2*(3+32*d)^4*14^d

private theorem tableSmall (d) (t : DMFormula (N (vertices d)))
    (ht : t.leaves ≤ (N (vertices d))^2)
    (hf : ∀ x, t.eval x = true ↔ GraphPred (K d) x) (h : (Addr (2*d) → Bool) → Bool) :
    ∃ u : R (Addr (2*d)), (∀ x, valR x u = h x) ∧ cost u ≤ budget d := by
  classical
  let g := (Fintype.equivFin (V d)).symm
  let p (z : Pos (4^d) (2^d)) := graph g z h
  have hb := mapBudget p (graphBudget g h) t
  obtain ⟨z,hz⟩ := pick fun z => cost (mapDM (p z) t)
  let v := mapDM (p z) t
  have hv (x) : valR x v = h (foldX d x) := by
    rw [show valR x v = _ from mapVal (p z) x t]
    exact Bool.eq_iff_iff.mpr ((hf _).trans (graphIff g z h x))
  obtain ⟨u,hu,hs⟩ := iterateThin h d v hv
  refine ⟨u,hu,?_⟩
  have hp : Fintype.card (Pos (4^d) (2^d)) = 8^d := by
    simp only [Pos,Fintype.card_prod,Fintype.card_fin,← mul_pow]; rfl
  have hn : N (vertices d) ≤ vertices d * vertices d :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hl : t.leaves ≤ ((3+32*d)*4^d)^4 := calc
    _ ≤ (vertices d * vertices d)^2 := ht.trans (Nat.pow_le_pow_left hn 2)
    _ = (vertices d)^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (verticesBounds d).2 4
  have hZ : 8^d * cost v ≤ 2*((3+32*d)*4^d)^4 := by
    rw [← hp]
    exact (hz.trans hb).trans (Nat.mul_le_mul_left _ hl)
  have fin : 128^d * (cost u - 1) ≤ 128^d * (2*(3+32*d)^4*14^d) := calc
    _ = 8^d * (16^d * (cost u - 1)) := by rw [← Nat.mul_assoc,← mul_pow]; rfl
    _ ≤ 8^d * (7^d*(cost v-1)) := Nat.mul_le_mul_left _ hs
    _ ≤ 7^d * (8^d*cost v) := by rw [Nat.mul_left_comm]; gcongr; exact Nat.sub_le _ _
    _ ≤ 7^d * (2*((3+32*d)*4^d)^4) := Nat.mul_le_mul_left _ hZ
    _ = _ := powerBalance _ _
  have := Nat.le_of_mul_le_mul_left fin (by positivity)
  unfold budget; omega

private theorem large (n₀ : ℕ) : ∃ d, n₀ ≤ d ∧ (5+8*d)*(2*budget d+1) < 16^d := by
  have asym := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt (R := ℝ) 12
    (r₁ := 14) (r₂ := 16) (by norm_num)
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.1 (asym.bound (by norm_num : (0:ℝ) < 1))
  let d := max b (max n₀ 100)
  have h0 : n₀ ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hd : 100 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have hr := hb d (le_max_left _ _)
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^12*14^d),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 16^d),one_mul] at hr
  have hlim : d^12 * 14^d ≤ 16^d := by exact_mod_cast hr
  have hq : 35*d ≤ d^2 := by rw [pow_two]; gcongr; omega
  have h₁ : 5+8*d ≤ d^2 := by omega
  have h₂ : 3+32*d ≤ d^2 := by omega
  have hdpos : 0 < d := by omega
  have hpos : 0 < d^8*14^d := by positivity
  have hin : 2*budget d+1 ≤ d^9*14^d := calc
    _ ≤ 2*(1+2*(d^2)^4*14^d)+1 := by unfold budget; gcongr
    _ ≤ 7*(d^8*14^d) := by
      rw [show 2*(1+2*(d^2)^4*14^d)+1 = 3+4*(d^8*14^d) by ring]; omega
    _ ≤ d*(d^8*14^d) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  refine ⟨d,h0,?_⟩
  calc
    _ ≤ d^2*(d^9*14^d) := Nat.mul_le_mul h₁ hin
    _ = d^11*14^d := by ring
    _ < d^12*14^d := by gcongr <;> omega
    _ ≤ _ := hlim

private theorem finish (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ ∃ k, ¬ HasLeafSize (N n) (fun x => decide (GraphPred k x)) ((N n)^2) := by
  obtain ⟨d,hd,hbig⟩ := large n₀
  have hn : d ≤ (4:ℕ)^d := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) d)
  refine ⟨vertices d,hd.trans (hn.trans (verticesBounds d).1),K d,?_⟩
  rintro ⟨t,ht,hf⟩
  have H := tableCount (budget d) (tableSmall d t ht (fun x => by rw [hf]; simp))
  rw [addrCard,pow_mul] at H
  change 16^d ≤ (5+2*(4*d))*(2*budget d+1) at H
  rw [← Nat.mul_assoc] at H
  exact hbig.not_ge H

end PEqualNP.Outside.L_meta_171481

theorem PEqualNP.Outside.L_meta_171481 : (∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧ ∃ k : ℕ,
  ¬ PEqualNP.MetaComplexity.HasLeafSize (n * (n - 1) / 2) (fun x : Fin (n * (n - 1) / 2) → Bool => decide (∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) ((n * (n - 1) / 2) ^ 2)) := by
  exact PEqualNP.Outside.L_meta_171481.finish
