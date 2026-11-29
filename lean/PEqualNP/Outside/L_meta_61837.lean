import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61837.Helpers

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end PEqualNP.Outside.L_meta_61837.Helpers

namespace PEqualNP.Outside.L_meta_61837.LRAT

noncomputable section

def neg (l : Nat) : Nat :=
  match Nat.beq (Nat.mod l (nat_lit 2)) (nat_lit 0) with
  | true => Nat.add l (nat_lit 1)
  | false => Nat.sub l (nat_lit 1)

def bit (T l : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight T l) (nat_lit 1)) (nat_lit 1)

def setBit (T u : Nat) : Nat := Nat.lor T (Nat.shiftLeft (nat_lit 1) u)

theorem bit_eq_testBit (T l : Nat) : bit T l = T.testBit l := by
  have h : Nat.land (Nat.shiftRight T l) 1 = (T >>> l) % 2 := Nat.and_one_is_mod _
  unfold bit
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Bool.eq_iff_iff,
    decide_eq_true_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem bit_setBit (T u l : Nat) : bit (setBit T u) l = (bit T l || decide (u = l)) := by
  have h : setBit T u = T ||| (1 <<< u) := rfl
  rw [h, bit_eq_testBit, bit_eq_testBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

def litVal (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def ClauseSat (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litVal a l = true

def FormulaSat (F : List (List Nat)) : Prop := ∃ a : Nat → Bool, ∀ c ∈ F, ClauseSat a c

theorem litVal_neg (a : Nat → Bool) (l : Nat) : litVal a (neg l) = !litVal a l := by
  have hn : neg l = if l % 2 = 0 then l + 1 else l - 1 := by
    unfold neg
    cases hb : Nat.beq (Nat.mod l 2) 0 with
    | false =>
      have h1 : ¬ (l % 2 = 0) := Nat.ne_of_beq_eq_false hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; rfl
    | true =>
      have h1 : l % 2 = 0 := Nat.eq_of_beq_eq_true hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
  rw [hn]
  unfold litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h1, h2, h]
    cases a (l / 2) <;> rfl
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), h1, h2, h3]
    cases a (l / 2) <;> rfl

inductive Trie where
  | nil : Trie
  | node (v : Option Nat) (l r : Trie) : Trie

namespace Trie

def get (t : Trie) : Nat → Option Nat :=
  Trie.rec (motive := fun _ => Nat → Option Nat) (fun _ => none)
    (fun v _ _ ihl ihr k =>
      Bool.rec
        (Bool.rec (ihr (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1))) (ihl (Nat.div k (nat_lit 2)))
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        v (Nat.beq k (nat_lit 0))) t

def root (t : Trie) : Option Nat := Trie.rec (motive := fun _ => Option Nat) none (fun v _ _ _ _ => v) t
def left (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ l _ _ _ => l) t
def right (t : Trie) : Trie := Trie.rec (motive := fun _ => Trie) .nil (fun _ _ r _ _ => r) t

def set (fuel : Nat) : Trie → Nat → Option Nat → Trie :=
  Nat.rec (motive := fun _ => Trie → Nat → Option Nat → Trie) (fun t _ _ => t)
    (fun _ ih t k o =>
      Bool.rec
        (Bool.rec (.node t.root t.left (ih t.right (Nat.sub (Nat.div k (nat_lit 2)) (nat_lit 1)) o))
          (.node t.root (ih t.left (Nat.div k (nat_lit 2)) o) t.right)
          (Nat.beq (Nat.mod k (nat_lit 2)) (nat_lit 1)))
        (.node o t.left t.right) (Nat.beq k (nat_lit 0))) fuel

def All (P : Nat → Prop) : Trie → Prop
  | .nil => True
  | .node v l r => (∀ c, v = some c → P c) ∧ All P l ∧ All P r

theorem All.get {P : Nat → Prop} :
    ∀ {t : Trie} {k : Nat} {c : Nat}, All P t → t.get k = some c → P c
  | .nil, _, _, _, h => by simp [Trie.get] at h
  | .node v l r, k, c, ⟨hv, hl, hr⟩, h => by
    change Bool.rec (Bool.rec (r.get _) (l.get _) _) v _ = some c at h
    cases h0 : Nat.beq k 0
    · rw [h0] at h
      cases h1 : Nat.beq (Nat.mod k 2) 1
      · rw [h1] at h; exact All.get hr h
      · rw [h1] at h; exact All.get hl h
    · rw [h0] at h; exact hv c h

theorem All.root {P : Nat → Prop} {t : Trie} (h : All P t) :
    ∀ c, t.root = some c → P c := by
  cases t with
  | nil => intro c hc; cases hc
  | node v l r => exact h.1

theorem All.left {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.left := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.1

theorem All.right {P : Nat → Prop} {t : Trie} (h : All P t) : All P t.right := by
  cases t with
  | nil => trivial
  | node v l r => exact h.2.2

theorem All.set {P : Nat → Prop} :
    ∀ (fuel : Nat) {t : Trie} (k : Nat) {o : Option Nat},
      All P t → (∀ c, o = some c → P c) → All P (Trie.set fuel t k o)
  | 0, _, _, _, ht, _ => ht
  | fuel + 1, t, k, o, ht, ho => by
    change All P (Bool.rec (Bool.rec (.node t.root t.left (Trie.set fuel t.right _ o))
      (.node t.root (Trie.set fuel t.left _ o) t.right) _) (.node o t.left t.right) _)
    cases h0 : Nat.beq k 0
    · cases h1 : Nat.beq (Nat.mod k 2) 1
      · exact ⟨ht.root, ht.left, All.set fuel _ ht.right ho⟩
      · exact ⟨ht.root, All.set fuel _ ht.left ho, ht.right⟩
    · exact ⟨ho, ht.left, ht.right⟩

end Trie

theorem bit_land (x y l : Nat) : bit (Nat.land x y) l = (bit x l && bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_and x y l

theorem bit_xor (x y l : Nat) : bit (Nat.xor x y) l = (bit x l ^^ bit y l) := by
  rw [bit_eq_testBit, bit_eq_testBit, bit_eq_testBit]
  exact Nat.testBit_xor x y l

theorem bit_zero (l : Nat) : bit 0 l = false := by
  rw [bit_eq_testBit]; exact Nat.zero_testBit l

theorem bit_pow (u l : Nat) : bit (Nat.shiftLeft 1 u) l = decide (u = l) := by
  have h : Nat.shiftLeft 1 u = 1 <<< u := rfl
  rw [bit_eq_testBit, h, Nat.one_shiftLeft, Nat.testBit_two_pow]

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => setBit (mask ls) l

theorem bit_mask : ∀ (c : List Nat) (l : Nat), bit (mask c) l = true ↔ l ∈ c
  | [], l => by simp [mask, bit_zero]
  | x :: xs, l => by
    rw [mask, bit_setBit, Bool.or_eq_true, bit_mask xs l, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩

abbrev Cont := Trie → Nat → Bool → Nat → Nat → Nat → Bool

def stepRead (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F P)
    (Nat.beq id (nat_lit 0))

def stepUnit (k : Cont) (db : Trie) (id C F P x : Nat) : Bool :=
  Bool.rec false (k db id true C (setBit F (neg x)) 0) (Nat.beq P (Nat.shiftLeft (nat_lit 1) x))

def stepClause (k : Cont) (db : Trie) (id C F D : Nat) : Bool :=
  Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
    (Bool.rec (k (db.set 64 (Nat.sub id (nat_lit 1)) (some C)) 0 false 0 0 0) true
      (Nat.beq C (nat_lit 0)))
    (Nat.beq (Nat.xor D (Nat.land D F)) (nat_lit 0))

def stepHint (k : Cont) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (stepClause k db id C F) (db.get x)

def tokenStep (k : Cont) (x : Nat) : Cont := fun db id mode C F P =>
  Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P (nat_lit 0)))
    mode

def stop : Cont := fun _ _ _ _ _ _ => false

def runS (e : Cont) (toks : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e (fun x _ k => tokenStep k x) toks

def runWord (W M fuel w : Nat) (k : Cont) : Cont :=
  Nat.rec (motive := fun _ => Nat → Cont) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def fuelW : Nat := 1024

def runW (e : Cont) (W : Nat) (words : List Nat) : Cont :=
  List.rec (motive := fun _ => Cont) e
    (fun w _ k => runWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def entryIn (db : Trie) (e : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun q lits _ =>
      Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q (nat_lit 1)))) e

def verify (B : List (List Nat)) : Cont := fun db _ _ _ _ _ =>
  List.rec (motive := fun _ => Bool) true (fun e _ ih => Bool.rec false ih (entryIn db e)) B

def loadF : List (List Nat) → List Nat → Trie → Trie
  | [], _, t => t
  | _ :: _, [], t => t
  | c :: cs, q :: qs, t =>
    loadF cs qs (Bool.rec (t.set 64 (Nat.sub q 1) (some (mask c))) t (Nat.beq q 0))

def loadB : List (List Nat) → Trie → Trie
  | [], t => t
  | [] :: es, t => loadB es t
  | (q :: lits) :: es, t => loadB es (t.set 64 (Nat.sub q 1) (some (mask lits)))

def check (F : List (List Nat)) (fk : List Nat) (toks : List Nat) : Bool :=
  runS stop toks (loadF F fk .nil) 0 false 0 0 0

def checkW (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadF F fk .nil) 0 false 0 0 0

def checkFirst (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) : Bool :=
  runW (verify B) W words (loadF F fk .nil) 0 false 0 0 0

def checkSeg (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat)) : Bool :=
  runW (verify B') W words (loadB B .nil) 0 false 0 0 0

def checkLast (B : List (List Nat)) (W : Nat) (words : List Nat) : Bool :=
  runW stop W words (loadB B .nil) 0 false 0 0 0

section Soundness

variable (a : Nat → Bool)

def MaskSat (m : Nat) : Prop := ∃ l, bit m l = true ∧ litVal a l = true

def BitsFalse (F : Nat) : Prop := ∀ l, bit F l = true → litVal a l = false

def EntriesSat (B : List (List Nat)) : Prop := ∀ e ∈ B, ClauseSat a e.tail

def HintInv (C F P : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) →
    BitsFalse a F ∧ (P = 0 ∨ ∃ w, bit P w = true ∧ litVal a w = true)

theorem witness_U {F D : Nat} (hF : BitsFalse a F) (hD : MaskSat a D) :
    ∃ w, bit (Nat.xor D (Nat.land D F)) w = true ∧ litVal a w = true := by
  obtain ⟨w, hwD, hwv⟩ := hD
  have hwF : bit F w = false := by
    cases hb : bit F w
    · rfl
    · rw [hF w hb] at hwv; exact absurd hwv (by simp)
  exact ⟨w, by rw [bit_xor, bit_land, hwD, hwF]; rfl, hwv⟩

def Good (Q : Prop) (k : Cont) : Prop :=
  ∀ db id mode C F P, db.All (MaskSat a) → (mode = true → HintInv a C F P) →
    k db id mode C F P = true → Q

theorem stop_good (Q : Prop) : Good a Q stop := by
  intro _ _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop])

theorem tokenStep_good {Q : Prop} {k : Cont} (hk : Good a Q k) (x : Nat) :
    Good a Q (tokenStep k x) := by
  intro db id mode C F P hdb hinv h
  change Bool.rec (stepRead k db id C F P x)
    (Bool.rec (stepUnit k db id C F P x) (stepHint k db id C F x) (Nat.beq P 0)) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F P) (k db id true C C 0) (Nat.beq x 0))
      (k db (Nat.succ x) false C F P) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F P hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C 0 hdb (fun _ hC => ⟨hC, Or.inl rfl⟩) h
    · rw [hi] at h
      exact hk db _ false C F P hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    cases hP : Nat.beq P 0
    ·
      rw [hP] at h
      change Bool.rec false (k db id true C (setBit F (neg x)) 0)
        (Nat.beq P (Nat.shiftLeft 1 x)) = true at h
      cases hu : Nat.beq P (Nat.shiftLeft 1 x)
      · rw [hu] at h; exact absurd h (by simp)
      · rw [hu] at h
        refine hk db id true C _ 0 hdb (fun _ hC => ⟨?_, Or.inl rfl⟩) h
        obtain ⟨hF, hPw⟩ := hinv hC
        rcases hPw with hP0 | ⟨w, hw, hwv⟩
        · rw [hP0] at hP; exact absurd hP (by simp)
        · rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          subst hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | rfl
          · exact hF l hl
          · rw [litVal_neg, hwv]; rfl
    ·
      rw [hP] at h
      change Option.rec false (stepClause k db id C F) (db.get x) = true at h
      cases hg : db.get x with
      | none => rw [hg] at h; exact absurd h (by simp)
      | some D =>
        rw [hg] at h
        have hD : MaskSat a D := Trie.All.get hdb hg
        change Bool.rec (k db id true C F (Nat.xor D (Nat.land D F)))
          (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0 0) true
            (Nat.beq C 0))
          (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
        cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
        · rw [hU] at h
          refine hk db id true C F _ hdb (fun _ hC => ⟨(hinv hC).1, Or.inr ?_⟩) h
          exact witness_U a (hinv hC).1 hD
        · rw [hU] at h

          have hCsat : MaskSat a C := by
            apply Classical.byContradiction
            intro hn
            have hC : ∀ y, bit C y = true → litVal a y = false := by
              intro y hy
              cases hv : litVal a y
              · rfl
              · exact absurd ⟨y, hy, hv⟩ hn
            obtain ⟨w, hw, _⟩ := witness_U a (hinv hC).1 hD
            rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
            exact absurd hw (by simp)
          cases hC0 : Nat.beq C 0
          · rw [hC0] at h
            exact hk _ _ false 0 0 0
              (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
          · obtain ⟨w, hw, _⟩ := hCsat
            rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
            exact absurd hw (by simp)

theorem runS_good {Q : Prop} {e : Cont} (he : Good a Q e) :
    ∀ toks : List Nat, Good a Q (runS e toks)
  | [] => he
  | x :: xs => tokenStep_good a (runS_good he xs) x

theorem runWord_good {Q : Prop} (W M : Nat) {k : Cont} (hk : Good a Q k) :
    ∀ fuel w, Good a Q (runWord W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good a Q (Bool.rec (tokenStep (runWord W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep_good a (runWord_good W M hk fuel _) _
    · exact hk

theorem runW_good {Q : Prop} {e : Cont} (he : Good a Q e) (W : Nat) :
    ∀ words : List Nat, Good a Q (runW e W words)
  | [] => he
  | w :: ws => by
    have h := runWord_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW_good he W ws) fuelW w
    exact h

theorem clauseSat_of_maskSat {c : List Nat} (h : MaskSat a (mask c)) : ClauseSat a c := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mp hl, hv⟩

theorem maskSat_of_clauseSat {c : List Nat} (h : ClauseSat a c) : MaskSat a (mask c) := by
  obtain ⟨l, hl, hv⟩ := h
  exact ⟨l, (bit_mask c l).mpr hl, hv⟩

theorem verify_good (B : List (List Nat)) : Good a (EntriesSat a B) (verify B) := by
  intro db _ _ _ _ _ hdb _ h
  induction B with
  | nil => intro e he; simp at he
  | cons e es ih =>
    change Bool.rec false (List.rec (motive := fun _ => Bool) true
      (fun e _ ih => Bool.rec false ih (entryIn db e)) es) (entryIn db e) = true at h
    cases he : entryIn db e
    · rw [he] at h; exact absurd h (by simp)
    · rw [he] at h
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · cases e' with
        | nil => simp [entryIn] at he
        | cons q lits =>
          change Option.rec false (fun D => Nat.beq D (mask lits)) (db.get (Nat.sub q 1)) = true
            at he
          cases hg : db.get (Nat.sub q 1) with
          | none => rw [hg] at he; exact absurd he (by simp)
          | some D =>
            rw [hg] at he
            have hD := Trie.All.get hdb hg
            rw [Nat.eq_of_beq_eq_true he] at hD
            exact clauseSat_of_maskSat a hD
      · exact ih h e' he'

theorem loadF_all : ∀ (F : List (List Nat)) (fk : List Nat) {t : Trie}, t.All (MaskSat a) →
    (∀ c ∈ F, ClauseSat a c) → (loadF F fk t).All (MaskSat a)
  | [], _, _, ht, _ => ht
  | _ :: _, [], _, ht, _ => ht
  | c :: cs, q :: qs, t, ht, hF => by
    unfold loadF
    apply loadF_all cs qs _ (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    cases Nat.beq q 0
    · exact Trie.All.set 64 _ ht (fun c' hc' => by
        cases hc'; exact maskSat_of_clauseSat a (hF c List.mem_cons_self))
    · exact ht

theorem loadB_all : ∀ (B : List (List Nat)) {t : Trie}, t.All (MaskSat a) →
    EntriesSat a B → (loadB B t).All (MaskSat a)
  | [], _, ht, _ => ht
  | [] :: es, _, ht, hB => loadB_all es ht (fun e he => hB e (List.mem_cons_of_mem _ he))
  | (q :: lits) :: es, t, ht, hB => by
    unfold loadB
    apply loadB_all es _ (fun e he => hB e (List.mem_cons_of_mem _ he))
    exact Trie.All.set 64 _ ht (fun c' hc' => by
      cases hc'; exact maskSat_of_clauseSat a (hB _ List.mem_cons_self))

end Soundness

theorem check_sound (F : List (List Nat)) (fk toks : List Nat) (h : check F fk toks = true) :
    ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runS_good a (stop_good a False) toks _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkW_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkFirst_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (B : List (List Nat)) (h : checkFirst F fk W words B = true) :
    ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B := fun a ha =>
  runW_good a (verify_good a B) W words _ _ false 0 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

theorem checkSeg_sound (B : List (List Nat)) (W : Nat) (words : List Nat) (B' : List (List Nat))
    (h : checkSeg B W words B' = true) : ∀ a, EntriesSat a B → EntriesSat a B' := fun a hB =>
  runW_good a (verify_good a B') W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

theorem checkLast_sound (B : List (List Nat)) (W : Nat) (words : List Nat)
    (h : checkLast B W words = true) : ∀ a, EntriesSat a B → False := fun a hB =>
  runW_good a (stop_good a False) W words _ _ false 0 0 0
    (loadB_all a B (t := .nil) trivial hB) (by simp) h

def unpackWord (W M fuel w : Nat) (rest : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => rest)
    (fun _ ih w => Bool.rec (Nat.land w M :: ih (Nat.shiftRight w W)) rest (Nat.beq w (nat_lit 1)))
    fuel w

def unpack (W : Nat) (words : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun w _ ih => unpackWord W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) 1024 w ih)
    words

def decodeF (toks : List Nat) : List (List Nat) :=
  List.rec (motive := fun _ => List (List Nat)) []
    (fun x _ acc =>
      Bool.rec (List.rec (motive := fun _ => List (List Nat)) [[x]] (fun c cs _ => (x :: c) :: cs) acc)
        ([] :: acc) (Nat.beq x (nat_lit 0)))
    toks

end

end PEqualNP.Outside.L_meta_61837.LRAT

namespace PEqualNP.Outside.L_meta_61837.LRAT.LinkN

open PEqualNP.Outside.L_meta_61837.LRAT

structure Model where
  op : ℕ → ℕ
  s1 : ℕ → ℕ
  s2 : ℕ → ℕ
  so : ℕ
  w : ℕ → ℕ → Bool

def Model.sv (n : ℕ) (M : Model) (j k r : ℕ) : Bool :=
  if k < n then r.testBit k else if k < n + j then M.w (k - n) r else false

def gfun (t : ℕ) (a b : Bool) : Bool :=
  if t = 0 then a && b else if t = 1 then a || b else if t = 3 then !a else true

structure Valid (n s : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) (M : Model) : Prop where
  op_lt : ∀ j < s, M.op j < 4
  not_eq : ∀ j < s, M.op j = 3 → M.s1 j = M.s2 j
  s1_le : ∀ j < s, M.s1 j ≤ n + j
  s2_le : ∀ j < s, M.s2 j ≤ n + j
  so_le : M.so ≤ n + s
  w_eq : ∀ j < s, ∀ r, R r →
    M.w j r = gfun (M.op j) (M.sv n j (M.s1 j) r) (M.sv n j (M.s2 j) r)
  out_eq : ∀ r, R r → M.sv n s M.so r = g r

def Model.pad (n : ℕ) (M : Model) (j : ℕ) : Prop :=
  M.op j = 2 ∧ M.s1 j = n + j ∧ M.s2 j = n + j

instance (n : ℕ) (M : Model) (j : ℕ) : Decidable (M.pad n j) := by
  unfold Model.pad; infer_instance

structure NF (n s : ℕ) (M : Model) : Prop where
  pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j
  padOp : ∀ j < s, M.op j = 2 → M.pad n j
  noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j
  noPadRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i
  ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j)
  notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i
  used : ∀ j, j + 1 < s → ¬ M.pad n j → ∃ i, j < i ∧ i < s ∧ (M.s1 i = n + j ∨ M.s2 i = n + j)
  out : 0 < s → M.so = n + s - 1 ∨ M.pad n (s - 1)

section formula
variable (n s : ℕ)

def wd : ℕ := 2 ^ n + n + s + 2

def ix (kd j a : ℕ) : ℕ := (kd * (s + 1) + j) * wd n s + a

def P (v : ℕ) : ℕ := 2 * v + 2

def Q (v : ℕ) : ℕ := 2 * v + 3

def L (v : ℕ) (b : Bool) : ℕ := if b then P v else Q v

def pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun b => (List.range b).map fun a => (a, b)

def fOp : List (List ℕ) :=
  (List.range s).map fun j => [P (ix n s 0 j 0), P (ix n s 0 j 1), P (ix n s 0 j 2),
    P (ix n s 0 j 3)]

def fSrcAlo : List (List ℕ) :=
  [1, 2].flatMap fun e => (List.range s).map fun j =>
    (List.range (n + j + 1)).map fun k => P (ix n s e j k)

def srcEq (e j k r : ℕ) : List (List ℕ) :=
  if k < n then [[Q (ix n s e j k), L (ix n s (e + 3) j r) (r.testBit k)]]
  else if k < n + j then
    [[Q (ix n s e j k), Q (ix n s (e + 3) j r), P (ix n s 3 (k - n) r)],
     [Q (ix n s e j k), P (ix n s (e + 3) j r), Q (ix n s 3 (k - n) r)]]
  else [[Q (ix n s e j k), Q (ix n s (e + 3) j r)]]

def fSrcEq (rows : List ℕ) : List (List ℕ) :=
  [1, 2].flatMap fun e => (List.range s).flatMap fun j => rows.flatMap fun r =>
    (List.range (n + j + 1)).flatMap fun k => srcEq n s e j k r

def gateCl (j r : ℕ) : List (List ℕ) :=
  [[Q (ix n s 0 j 0), Q (ix n s 3 j r), P (ix n s 4 j r)],
   [Q (ix n s 0 j 0), Q (ix n s 3 j r), P (ix n s 5 j r)],
   [Q (ix n s 0 j 0), P (ix n s 3 j r), Q (ix n s 4 j r), Q (ix n s 5 j r)],
   [Q (ix n s 0 j 1), P (ix n s 3 j r), Q (ix n s 4 j r)],
   [Q (ix n s 0 j 1), P (ix n s 3 j r), Q (ix n s 5 j r)],
   [Q (ix n s 0 j 1), Q (ix n s 3 j r), P (ix n s 4 j r), P (ix n s 5 j r)],
   [Q (ix n s 0 j 2), P (ix n s 3 j r)],
   [Q (ix n s 0 j 3), P (ix n s 3 j r), P (ix n s 4 j r)],
   [Q (ix n s 0 j 3), Q (ix n s 3 j r), Q (ix n s 4 j r)]]

def fGate (rows : List ℕ) : List (List ℕ) :=
  (List.range s).flatMap fun j => rows.flatMap fun r => gateCl n s j r

def fOutAlo : List (List ℕ) := [(List.range (n + s + 1)).map fun k => P (ix n s 6 0 k)]

def outEq (g : ℕ → Bool) (k r : ℕ) : List (List ℕ) :=
  if k < n then (if r.testBit k = g r then [] else [[Q (ix n s 6 0 k)]])
  else if k < n + s then [[Q (ix n s 6 0 k), L (ix n s 3 (k - n) r) (g r)]]
  else if g r = true then [[Q (ix n s 6 0 k)]] else []

def fOutEq (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) :=
  rows.flatMap fun r => (List.range (n + s + 1)).flatMap fun k => outEq n s g k r

def fOut : List (List ℕ) :=
  if s = 0 then [] else [[P (ix n s 6 0 (n + s - 1)), P (ix n s 7 (s - 1) 0)]]

def fPad : List (List ℕ) :=
  (List.range s).flatMap fun j =>
    [[Q (ix n s 7 j 0), P (ix n s 0 j 2)], [Q (ix n s 7 j 0), P (ix n s 1 j (n + j))],
     [Q (ix n s 7 j 0), P (ix n s 2 j (n + j))], [P (ix n s 7 j 0), Q (ix n s 0 j 2)],
     [P (ix n s 7 j 0), Q (ix n s 1 j (n + j))], [P (ix n s 7 j 0), Q (ix n s 2 j (n + j))]]

def fPre : List (List ℕ) :=
  (List.range (s - 1)).map fun j => [Q (ix n s 7 (j + 1) 0), P (ix n s 7 j 0)]

def fPadRd : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range j).flatMap fun i =>
    [[Q (ix n s 7 i 0), Q (ix n s 1 j (n + i))], [Q (ix n s 7 i 0), Q (ix n s 2 j (n + i))]]

def fNot : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range (n + j + 1)).map fun k =>
    [Q (ix n s 0 j 3), Q (ix n s 1 j k), P (ix n s 2 j k)]

def fNotNot : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range j).map fun i =>
    [Q (ix n s 0 j 3), Q (ix n s 0 i 3), Q (ix n s 1 j (n + i))]

def fOrd : List (List ℕ) :=
  (List.range s).flatMap fun j => (List.range (n + j + 1)).flatMap fun k =>
    (List.range (k + 1)).map fun l =>
      [Q (ix n s 1 j k), Q (ix n s 2 j l), P (ix n s 7 j 0)] ++
        if l = k then [P (ix n s 0 j 3)] else []

def fUsed : List (List ℕ) :=
  (List.range (s - 1)).map fun j =>
    ((List.range (s - 1 - j)).map fun t => P (ix n s 1 (j + 1 + t) (n + j))) ++
    ((List.range (s - 1 - j)).map fun t => P (ix n s 2 (j + 1 + t) (n + j))) ++
      [P (ix n s 7 j 0)]

def enc (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) :=
  fOp n s ++ fSrcAlo n s ++ fSrcEq n s rows ++ fGate n s rows ++ fOutAlo n s ++
    fOutEq n s g rows ++ fOut n s ++ fPad n s ++ fPre n s ++ fPadRd n s ++ fOrd n s ++
    fUsed n s ++ fNot n s ++ fNotNot n s

end formula

def rowFun (n : ℕ) (f : (Fin n → Bool) → Bool) (r : ℕ) : Bool := f fun i => r.testBit i

def meaning (n : ℕ) (M : Model) (kd j a : ℕ) : Bool :=
  if kd = 0 then M.op j == a else if kd = 1 then M.s1 j == a else if kd = 2 then M.s2 j == a
  else if kd = 3 then M.w j a else if kd = 4 then M.sv n j (M.s1 j) a
  else if kd = 5 then M.sv n j (M.s2 j) a else if kd = 6 then M.so == a
  else if kd = 7 then decide (M.pad n j) else false

def val (n s : ℕ) (M : Model) (x : ℕ) : Bool :=
  meaning n M ((x - 1) / wd n s / (s + 1)) ((x - 1) / wd n s % (s + 1)) ((x - 1) % wd n s)

theorem val_ix (n s : ℕ) (M : Model) {kd j a : ℕ} (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s kd j a + 1) = meaning n M kd j a := by
  have hw : 0 < wd n s := Nat.succ_pos _
  unfold val ix
  rw [Nat.add_sub_cancel]
  have h1 : ((kd * (s + 1) + j) * wd n s + a) / wd n s = kd * (s + 1) + j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : ((kd * (s + 1) + j) * wd n s + a) % wd n s = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have h3 : (kd * (s + 1) + j) / (s + 1) = kd := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have h4 : (kd * (s + 1) + j) % (s + 1) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]

theorem litVal_P (a : ℕ → Bool) (v : ℕ) : litVal a (P v) = a (v + 1) := by
  unfold litVal P
  rw [show (2 * v + 2) / 2 = v + 1 by omega, show (2 * v + 2) % 2 = 0 by omega]
  cases a (v + 1) <;> rfl

theorem litVal_Q (a : ℕ → Bool) (v : ℕ) : litVal a (Q v) = !a (v + 1) := by
  unfold litVal Q
  rw [show (2 * v + 3) / 2 = v + 1 by omega, show (2 * v + 3) % 2 = 1 by omega]
  cases a (v + 1) <;> rfl

theorem litVal_L (a : ℕ → Bool) (v : ℕ) (b : Bool) : litVal a (L v b) = (a (v + 1) == b) := by
  cases b <;> simp [L, litVal_P, litVal_Q]

theorem cs_cons (a : ℕ → Bool) (l : ℕ) (c : List ℕ) :
    ClauseSat a (l :: c) ↔ litVal a l = true ∨ ClauseSat a c := by
  simp [ClauseSat]

theorem cs_nil (a : ℕ → Bool) : ClauseSat a [] ↔ False := by simp [ClauseSat]

theorem cs_of_mem {a : ℕ → Bool} {c : List ℕ} {l : ℕ} (h : l ∈ c) (hl : litVal a l = true) :
    ClauseSat a c := ⟨l, h, hl⟩

section vlemmas
variable {n s : ℕ} (M : Model) {j a : ℕ}

theorem wd_lt1 (h : a ≤ n + s + 2) : a < wd n s := by
  have := Nat.one_le_two_pow (n := n); unfold wd; omega
theorem wd_lt2 (h : a < 2 ^ n) : a < wd n s := by unfold wd; omega

theorem v_op (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 0 j a + 1) = (M.op j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_s1 (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 1 j a + 1) = (M.s1 j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_s2 (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 2 j a + 1) = (M.s2 j == a) := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_w (hj : j ≤ s) (ha : a < wd n s) : val n s M (ix n s 3 j a + 1) = M.w j a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_u1 (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s 4 j a + 1) = M.sv n j (M.s1 j) a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_u2 (hj : j ≤ s) (ha : a < wd n s) :
    val n s M (ix n s 5 j a + 1) = M.sv n j (M.s2 j) a := by
  rw [val_ix n s M hj ha]; simp [meaning]
theorem v_so (ha : a < wd n s) : val n s M (ix n s 6 0 a + 1) = (M.so == a) := by
  rw [val_ix n s M (Nat.zero_le _) ha]; simp [meaning]
theorem v_pad (hj : j ≤ s) : val n s M (ix n s 7 j 0 + 1) = decide (M.pad n j) := by
  rw [val_ix n s M hj (wd_lt1 (by omega))]; simp [meaning]

end vlemmas

def Model.src (M : Model) (e j : ℕ) : ℕ := if e = 1 then M.s1 j else M.s2 j

theorem v_src {n s : ℕ} (M : Model) {e j a : ℕ} (he : e = 1 ∨ e = 2) (hj : j ≤ s)
    (ha : a < wd n s) : val n s M (ix n s e j a + 1) = (M.src e j == a) := by
  rcases he with rfl | rfl
  · exact v_s1 M hj ha
  · exact v_s2 M hj ha

theorem v_u {n s : ℕ} (M : Model) {e j a : ℕ} (he : e = 1 ∨ e = 2) (hj : j ≤ s)
    (ha : a < wd n s) : val n s M (ix n s (e + 3) j a + 1) = M.sv n j (M.src e j) a := by
  rcases he with rfl | rfl
  · exact v_u1 M hj ha
  · exact v_u2 M hj ha

section sound
variable {n s : ℕ} {g : ℕ → Bool} {rows : List ℕ} {M : Model}
  (hrows : ∀ r ∈ rows, r < 2 ^ n) (hv : Valid n s g (· ∈ rows) M) (hn : NF n s M)
include hv

theorem src_le {e j : ℕ} (he : e = 1 ∨ e = 2) (hj : j < s) : M.src e j ≤ n + j := by
  rcases he with rfl | rfl
  · simpa [Model.src] using hv.s1_le j hj
  · simpa [Model.src] using hv.s2_le j hj

theorem s_fOp : ∀ c ∈ fOp n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOp, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  have := hv.op_lt j hj
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_P, v_op, beq_iff_eq, or_false]
  omega

theorem s_fSrcAlo : ∀ c ∈ fSrcAlo n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fSrcAlo, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨e, he, j, hj, rfl⟩ := hc
  have hle := src_le hv he hj
  apply cs_of_mem (List.mem_map.2 ⟨M.src e j, List.mem_range.2 (by omega), rfl⟩)
  rw [litVal_P, v_src M he (by omega) (wd_lt1 (by omega))]
  simp

include hrows in
theorem s_fSrcEq : ∀ c ∈ fSrcEq n s rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fSrcEq, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨e, he, j, hj, r, hr, k, hk, hc⟩ := hc
  have hr' := hrows r hr
  unfold srcEq at hc
  split_ifs at hc with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_L, v_src M he, v_u M he,
      or_false]
    by_cases hs : M.src e j = k
    · right; rw [hs]; simp [Model.sv, h1]
    · left; simp [hs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
    · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_src M he, v_u M he, v_w,
        or_false]
      by_cases hs : M.src e j = k
      · rw [hs]
        have : M.sv n j k r = M.w (k - n) r := by simp [Model.sv, h1, h2]
        rw [this]
        cases M.w (k - n) r <;> simp
      · simp [hs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_src M he, v_u M he, or_false]
    by_cases hs : M.src e j = k
    · right; rw [hs]; simp [Model.sv, h1, h2]
    · left; simp [hs]

omit hv in
theorem gate_fact (t : ℕ) (ht : t < 4) (x a b : Bool) (hw : x = gfun t a b) :
    ((!(t == 0) || !x || a) = true) ∧ ((!(t == 0) || !x || b) = true) ∧
    ((!(t == 0) || x || !a || !b) = true) ∧ ((!(t == 1) || x || !a) = true) ∧
    ((!(t == 1) || x || !b) = true) ∧ ((!(t == 1) || !x || a || b) = true) ∧
    ((!(t == 2) || x) = true) ∧ ((!(t == 3) || x || a) = true) ∧
    ((!(t == 3) || !x || !a) = true) := by
  interval_cases t <;> cases x <;> cases a <;> cases b <;> simp_all [gfun]

include hrows in
theorem s_fGate : ∀ c ∈ fGate n s rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fGate, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨j, hj, r, hr, hc⟩ := hc
  have hr' := hrows r hr
  have G := gate_fact _ (hv.op_lt j hj) _ _ _ (hv.w_eq j hj r hr)
  simp only [gateCl, List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8, G9⟩ := G
  simp only [Bool.or_eq_true, or_assoc] at G1 G2 G3 G4 G5 G6 G7 G8 G9
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_w, v_u1, v_u2,
      or_false, or_assoc] <;> assumption

theorem s_fOutAlo : ∀ c ∈ fOutAlo n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOutAlo, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  have := hv.so_le
  apply cs_of_mem (List.mem_map.2 ⟨M.so, List.mem_range.2 (by omega), rfl⟩)
  rw [litVal_P, v_so M (wd_lt1 (by omega))]
  simp

include hrows in
theorem s_fOutEq : ∀ c ∈ fOutEq n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOutEq, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨r, hr, k, hk, hc⟩ := hc
  have hr' := hrows r hr
  have ho := hv.out_eq r hr
  unfold outEq at hc
  by_cases h1 : k < n
  · rw [if_pos h1] at hc
    by_cases h2 : r.testBit k = g r
    · rw [if_pos h2] at hc; simp at hc
    · rw [if_neg h2] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_so, or_false]
      by_cases e : M.so = k
      · rw [e] at ho
        simp only [Model.sv, if_pos h1] at ho
        exact absurd ho h2
      · simp [e]
  · rw [if_neg h1] at hc
    by_cases h3 : k < n + s
    · rw [if_pos h3] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_L, v_so, v_w, or_false]
      by_cases e : M.so = k
      · rw [e] at ho
        simp only [Model.sv, if_neg h1, if_pos h3] at ho
        right; rw [ho]; simp
      · simp [e]
    · rw [if_neg h3] at hc
      by_cases h4 : g r = true
      · rw [if_pos h4] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_so, or_false]
        by_cases e : M.so = k
        · rw [e] at ho
          simp only [Model.sv, if_neg h1, if_neg h3] at ho
          rw [h4] at ho
          exact absurd ho Bool.false_ne_true
        · simp [e]
      · rw [if_neg h4] at hc; simp at hc

include hn

theorem s_fOut : ∀ c ∈ fOut n s, ClauseSat (val n s M) c := by
  intro c hc
  unfold fOut at hc
  split_ifs at hc with hs
  · simp at hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_P, v_so, v_pad, or_false, beq_iff_eq,
      decide_eq_true_eq]
    exact hn.out (by omega)

theorem s_fPad : ∀ c ∈ fPad n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPad, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨j, hj, hc⟩ := hc
  have h1 := hn.padOp j hj
  have h2 := hn.noF j hj
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_s1, v_s2, v_pad,
      or_false, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq]
    unfold Model.pad at *
    tauto

theorem s_fPre : ∀ c ∈ fPre n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPre, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_pad, or_false,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  by_cases h : M.pad n (j + 1)
  · exact Or.inr (hn.pre j (by omega) h)
  · exact Or.inl h

theorem s_fPadRd : ∀ c ∈ fPadRd n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fPadRd, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  obtain ⟨j, hj, i, hi, hc⟩ := hc
  have h1 := hn.noPadRd j hj i hi
  rcases hc with rfl | rfl <;>
  · simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_s1, v_s2, v_pad, or_false,
      Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
    tauto

theorem s_fOrd : ∀ c ∈ fOrd n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fOrd, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, k, hk, l, hl, rfl⟩ := hc
  by_cases hlk : l = k
  · rw [if_pos hlk]
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.cons_append, List.nil_append, cs_cons, cs_nil, litVal_Q,
      litVal_P, v_s1, v_s2, v_op, v_pad, or_false, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      decide_eq_true_eq, beq_iff_eq]
    by_cases hp : M.pad n j
    · exact Or.inr (Or.inr (Or.inl hp))
    · have := hn.ord j hj hp
      omega
  · rw [if_neg hlk]
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.append_nil, cs_cons, cs_nil, litVal_Q, litVal_P, v_s1, v_s2,
      v_pad, or_false, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
    by_cases hp : M.pad n j
    · exact Or.inr (Or.inr hp)
    · have := hn.ord j hj hp
      omega

theorem s_fNot : ∀ c ∈ fNot n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fNot, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, k, hk, rfl⟩ := hc
  have := hv.not_eq j hj
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, litVal_P, v_op, v_s1, v_s2, or_false,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq]
  omega

theorem s_fNotNot : ∀ c ∈ fNotNot n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fNotNot, List.mem_flatMap, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, i, hi, rfl⟩ := hc
  have := hn.notNot j hj i hi
  simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [cs_cons, cs_nil, litVal_Q, v_op, v_s1, or_false,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  tauto

theorem s_fUsed : ∀ c ∈ fUsed n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fUsed, List.mem_map, List.mem_range] at hc
  obtain ⟨j, hj, rfl⟩ := hc
  by_cases hp : M.pad n j
  · apply cs_of_mem (l := P (ix n s 7 j 0)) (by simp)
    rw [litVal_P, v_pad M (by omega)]
    simpa using hp
  · obtain ⟨i, hji, hi, h | h⟩ := hn.used j (by omega) hp
    · apply cs_of_mem (l := P (ix n s 1 (j + 1 + (i - j - 1)) (n + j)))
      · apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.2 ⟨i - j - 1, List.mem_range.2 (by omega), rfl⟩
      · rw [litVal_P, v_s1 M (by omega) (wd_lt1 (by omega)),
          show j + 1 + (i - j - 1) = i by omega]
        simpa using h
    · apply cs_of_mem (l := P (ix n s 2 (j + 1 + (i - j - 1)) (n + j)))
      · apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_map.2 ⟨i - j - 1, List.mem_range.2 (by omega), rfl⟩
      · rw [litVal_P, v_s2 M (by omega) (wd_lt1 (by omega)),
          show j + 1 + (i - j - 1) = i by omega]
        simpa using h

include hrows in

theorem enc_sat : ∀ c ∈ enc n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  simp only [enc, List.append_assoc, List.mem_append] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact s_fOp hv c h
  · exact s_fSrcAlo hv c h
  · exact s_fSrcEq hrows hv c h
  · exact s_fGate hrows hv c h
  · exact s_fOutAlo hv c h
  · exact s_fOutEq hrows hv c h
  · exact s_fOut hv hn c h
  · exact s_fPad hv hn c h
  · exact s_fPre hv hn c h
  · exact s_fPadRd hv hn c h
  · exact s_fOrd hv hn c h
  · exact s_fUsed hv hn c h
  · exact s_fNot hv hn c h
  · exact s_fNotNot hv hn c h

end sound

section circuit
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_61837.Helpers

def xr (n r : ℕ) : List Bool := List.ofFn fun i : Fin n => r.testBit i

def nm (n j a : ℕ) : ℕ := if a < n + j then a else n + j

def code (n : ℕ) (g : Gate) (j : ℕ) : ℕ × ℕ × ℕ :=
  match g.op, g.inputs with
  | .and, [] => (2, n + j, n + j)
  | .and, [a] => (0, nm n j a, nm n j a)
  | .and, a :: b :: _ => (0, nm n j a, nm n j b)
  | .or, [] => (1, n + j, n + j)
  | .or, [a] => (1, nm n j a, nm n j a)
  | .or, a :: b :: _ => (1, nm n j a, nm n j b)
  | .not, a :: _ => (3, nm n j a, nm n j a)
  | _, _ => (2, n + j, n + j)

def gateAt (C : Circuit) (j : ℕ) : Gate := C.gates.getD j ⟨.and, []⟩

def ofCirc (n s : ℕ) (C : Circuit) : Model where
  op j := (code n (gateAt C j) j).1
  s1 j := (code n (gateAt C j) j).2.1
  s2 j := (code n (gateAt C j) j).2.2
  so := if C.output < n + C.gates.length then C.output else n + s
  w j r := if j < C.gates.length then (C.wires (xr n r)).getD (n + j) false else true

theorem xr_length (n r : ℕ) : (xr n r).length = n := by simp [xr]

theorem xr_getD (n r a : ℕ) (ha : a < n) : (xr n r).getD a false = r.testBit a := by
  simp [xr, List.getD_eq_getElem?_getD, ha]

theorem code_le (n : ℕ) (g : Gate) (j : ℕ) :
    (code n g j).1 < 4 ∧ (code n g j).2.1 ≤ n + j ∧ (code n g j).2.2 ≤ n + j := by
  have h : ∀ a, nm n j a ≤ n + j := fun a => by unfold nm; split_ifs <;> omega
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [code, h]

theorem code_not (n : ℕ) (g : Gate) (j : ℕ) (h : (code n g j).1 = 3) :
    (code n g j).2.1 = (code n g j).2.2 := by
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp_all [code]

theorem code_eval (n : ℕ) (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2) (j : ℕ) (S : ℕ → Bool) (hS : S (n + j) = false) :
    g.op.eval (g.inputs.map fun i => S (nm n j i)) =
      gfun (code n g j).1 (S (code n g j).2.1) (S (code n g j).2.2) := by
  rcases g with ⟨op, ins⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  rcases hop with rfl | rfl | rfl <;>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;>
    simp_all [code, GateOp.eval, gfun]

theorem wire_gate (C : Circuit) (x : List Bool) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
        (wiresFrom (C.gates.take j) x).getD i false) ∧
    ∀ i, (wiresFrom (C.gates.take j) x).getD i false =
      if i < x.length + j then (C.wires x).getD i false else false := by
  have hsplit : C.gates = C.gates.take j ++ (gateAt C j :: C.gates.drop (j + 1)) := by
    rw [gateAt, List.getD_eq_getElem _ _ hj, List.cons_getElem_drop_succ, List.take_append_drop]
  set V := wiresFrom (C.gates.take j) x with hV
  have hVl : V.length = x.length + j := by
    rw [hV, length_wiresFrom, List.length_take]; omega
  set e := (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => V.getD i false)
  have hw : C.wires x = wiresFrom (C.gates.drop (j + 1)) (V ++ [e]) := by
    rw [wires_eq]
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append]; rfl
  have hpre : ∀ i < x.length + j + 1, (C.wires x).getD i false = (V ++ [e]).getD i false := by
    intro i hi
    rw [hw, getD_wiresFrom _ _ _ (by simp [hVl]; omega)]
  refine ⟨?_, ?_⟩
  · rw [hpre _ (by omega), ← hVl, getD_snoc_eq]
  · intro i
    split_ifs with hi
    · rw [hpre i (by omega), List.getD_append _ _ _ _ (by omega)]
    · exact List.getD_eq_default _ _ (by omega)
  where
    getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by simp

theorem wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.gates.length := by
  rw [wires_eq, length_wiresFrom]

theorem ofCirc_sv (n s : ℕ) (C : Circuit) (j r k : ℕ) (hj : k < n + C.gates.length)
    (hk : k < n + j) : (ofCirc n s C).sv n j k r = (C.wires (xr n r)).getD k false := by
  unfold Model.sv
  by_cases h6 : k < n
  · rw [if_pos h6, wires_eq, getD_wiresFrom _ _ _ (by rw [xr_length]; exact h6),
      xr_getD n r k h6]
  · rw [if_neg h6, if_pos hk]
    simp only [ofCirc, show k - n < C.gates.length by omega, if_true]
    congr 1
    omega

theorem valid_ofCirc (n s : ℕ) (g : ℕ → Bool) (R : ℕ → Prop) (C : Circuit) (hC : FanInTwo C)
    (hsz : C.gates.length ≤ s) (hev : ∀ r, R r → C.eval (xr n r) = g r) :
    Valid n s g R (ofCirc n s C) where
  op_lt j _ := (code_le n _ j).1
  not_eq j _ h := code_not n _ j h
  s1_le j _ := (code_le n _ j).2.1
  s2_le j _ := (code_le n _ j).2.2
  so_le := by simp only [ofCirc]; split_ifs <;> omega
  w_eq j hj r _ := by
    by_cases hjl : j < C.gates.length
    · have hmem : gateAt C j ∈ C.gates := by
        rw [gateAt, List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl
      have hg := hC (gateAt C j) hmem
      obtain ⟨h1, h2⟩ := wire_gate C (xr n r) j hjl
      rw [xr_length] at h1 h2
      have hS : ∀ i, (wiresFrom (C.gates.take j) (xr n r)).getD i false =
          (ofCirc n s C).sv n j (nm n j i) r := by
        intro i
        rw [h2 i]
        unfold nm
        split_ifs with hi
        · rw [ofCirc_sv n s C j r i (by omega) hi]
        · simp [Model.sv]
      simp only [hS] at h1
      have hw : (ofCirc n s C).w j r = if j < C.gates.length then
          (C.wires (xr n r)).getD (n + j) false else true := rfl
      rw [hw, if_pos hjl, h1, code_eval n _ hg.1 hg.2 j (fun k => (ofCirc n s C).sv n j k r)
        (by simp [Model.sv])]
      rfl
    · have hga : gateAt C j = ⟨.and, []⟩ := by
        rw [gateAt, List.getD_eq_default _ _ (by omega)]
      simp [ofCirc, hjl, hga, code, gfun]
  out_eq r hr := by
    rw [← hev r hr, Circuit.eval]
    have hso : (ofCirc n s C).so =
        if C.output < n + C.gates.length then C.output else n + s := rfl
    rw [hso]
    split_ifs with ho
    · by_cases h6 : C.output < n
      · simp only [Model.sv, if_pos h6]
        rw [wires_eq, getD_wiresFrom _ _ _ (by rw [xr_length]; exact h6), xr_getD n r _ h6]
      · rw [ofCirc_sv n s C s r _ ho (by omega)]
    · rw [List.getD_eq_default _ _ (by rw [wires_length, xr_length]; omega)]
      simp [Model.sv]

end circuit

def phi (n d k : ℕ) : ℕ := if k < n then k else if k < n + d then k + 1 else k

def rd (n d t j k : ℕ) : ℕ :=
  if k = n + d then (if t = 0 then n + j else if t = 1 then n else phi n d (t - 2)) else phi n d k

def tval (n : ℕ) (M : Model) (d t r : ℕ) : Bool :=
  if t = 0 then false else if t = 1 then true else M.sv n d (t - 2) r

def mv (n s : ℕ) (M : Model) (d t : ℕ) : Model where
  op j := if j = 0 then 2 else if j ≤ d then M.op (j - 1) else M.op j
  s1 j := if j = 0 then n else if j ≤ d then phi n d (M.s1 (j - 1)) else rd n d t j (M.s1 j)
  s2 j := if j = 0 then n else if j ≤ d then phi n d (M.s2 (j - 1)) else rd n d t j (M.s2 j)
  so := rd n d t s M.so
  w j r := if j = 0 then true else if j ≤ d then M.w (j - 1) r else M.w j r

def Model.Read (n s : ℕ) (M : Model) (d : ℕ) : Prop :=
  (∃ j, d < j ∧ j < s ∧ (M.s1 j = n + d ∨ M.s2 j = n + d)) ∨ M.so = n + d

def TgtOk (n d t : ℕ) : Prop := t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t - 2 < n + d)

section move
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}

theorem sv_shift (hd : d < s) {i k r : ℕ} (hi : i < d) (hk : k ≤ n + i) :
    (mv n s M d t).sv n (i + 1) (phi n d k) r = M.sv n i k r := by
  unfold Model.sv phi
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + i
    · simp only [if_neg h6, if_pos (show k < n + d by omega), if_neg (show ¬ k + 1 < n by omega),
        if_pos (show k + 1 < n + (i + 1) by omega), if_pos h7, mv,
        if_neg (show ¬ k + 1 - n = 0 by omega), if_pos (show k + 1 - n ≤ d by omega)]
      congr 1 <;> omega
    · simp only [if_neg h6, if_pos (show k < n + d by omega), if_neg (show ¬ k + 1 < n by omega),
        if_neg (show ¬ k + 1 < n + (i + 1) by omega), if_neg h7]

theorem sv_later {j k r : ℕ} (hj : d < j) (hkd : k ≠ n + d) :
    (mv n s M d t).sv n j (phi n d k) r = M.sv n j k r := by
  unfold Model.sv phi
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + d
    · simp only [if_neg h6, if_pos h7, if_neg (show ¬ k + 1 < n by omega),
        if_pos (show k + 1 < n + j by omega), if_pos (show k < n + j by omega), mv,
        if_neg (show ¬ k + 1 - n = 0 by omega), if_pos (show k + 1 - n ≤ d by omega)]
      congr 1 <;> omega
    · simp only [if_neg h6, if_neg h7]
      by_cases h8 : k < n + j
      · simp only [if_pos h8, mv, if_neg (show ¬ k - n = 0 by omega),
          if_neg (show ¬ k - n ≤ d by omega)]
      · simp only [if_neg h8]

theorem sv_rd (ht : TgtOk n d t) {j k r : ℕ} (hj : d < j)
    (htr : k = n + d → M.w d r = tval n M d t r) :
    (mv n s M d t).sv n j (rd n d t j k) r = M.sv n j k r := by
  unfold rd
  by_cases hkd : k = n + d
  · rw [if_pos hkd]
    have hw := htr hkd
    have hold : M.sv n j k r = M.w d r := by
      unfold Model.sv
      simp only [if_neg (show ¬ k < n by omega), if_pos (show k < n + j by omega)]
      congr 1; omega
    rw [hold, hw]
    unfold tval
    rcases ht with rfl | rfl | ⟨h2, hc⟩
    · simp [Model.sv]
    · simp [Model.sv, mv, show 0 < j by omega]
    · simp only [if_neg (show ¬ t = 0 by omega), if_neg (show ¬ t = 1 by omega)]
      rw [sv_later hj (by omega)]
      unfold Model.sv
      by_cases h6 : t - 2 < n
      · simp [h6]
      · simp only [if_neg h6, if_pos (show t - 2 < n + j by omega), if_pos hc]
  · rw [if_neg hkd]
    exact sv_later hj hkd

theorem valid_mv (hv : Valid n s g R M) (hd : d < s) (ht : TgtOk n d t)
    (htr : M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) :
    Valid n s g R (mv n s M d t) where
  op_lt j hj := by
    simp only [mv]; split_ifs
    · omega
    · exact hv.op_lt _ (by omega)
    · exact hv.op_lt _ hj
  not_eq j hj h3 := by
    simp only [mv] at h3 ⊢
    by_cases h0 : j = 0
    · rw [if_pos h0] at h3; omega
    · by_cases h1 : j ≤ d
      · simp only [if_neg h0, if_pos h1] at h3 ⊢
        rw [hv.not_eq (j - 1) (by omega) h3]
      · simp only [if_neg h0, if_neg h1] at h3 ⊢
        rw [hv.not_eq j hj h3]
  s1_le j hj := by
    simp only [mv]; split_ifs with h0 h1
    · omega
    · have := hv.s1_le (j - 1) (by omega); unfold phi; split_ifs <;> omega
    · have := hv.s1_le j hj
      unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  s2_le j hj := by
    simp only [mv]; split_ifs with h0 h1
    · omega
    · have := hv.s2_le (j - 1) (by omega); unfold phi; split_ifs <;> omega
    · have := hv.s2_le j hj
      unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  so_le := by
    have := hv.so_le
    simp only [mv]; unfold rd phi; rcases ht with rfl | rfl | ⟨_, _⟩ <;> split_ifs <;> omega
  w_eq j hj r hr := by
    by_cases h0 : j = 0
    · subst h0; simp [mv, gfun]
    · by_cases h1 : j ≤ d
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have e1 := sv_shift (M := M) (t := t) hd (i := i) (r := r) (by omega)
          (hv.s1_le i (by omega))
        have e2 := sv_shift (M := M) (t := t) hd (i := i) (r := r) (by omega)
          (hv.s2_le i (by omega))
        simp only [mv, if_neg h0, if_pos h1, Nat.add_sub_cancel] at e1 e2 ⊢
        rw [e1, e2]
        exact hv.w_eq i (by omega) r hr
      · have e1 := sv_rd (s := s) (M := M) ht (j := j) (k := M.s1 j) (r := r) (by omega)
          (fun h => htr (Or.inl ⟨j, by omega, hj, Or.inl h⟩) r hr)
        have e2 := sv_rd (s := s) (M := M) ht (j := j) (k := M.s2 j) (r := r) (by omega)
          (fun h => htr (Or.inl ⟨j, by omega, hj, Or.inr h⟩) r hr)
        simp only [mv, if_neg h0, if_neg h1] at e1 e2 ⊢
        rw [e1, e2]
        exact hv.w_eq j hj r hr
  out_eq r hr := by
    have e := sv_rd (s := s) (M := M) ht (j := s) (k := M.so) (r := r) hd
      (fun h => htr (Or.inr h) r hr)
    simp only [mv] at e ⊢
    rw [e]
    exact hv.out_eq r hr

theorem pad_mv0 : (mv n s M d t).pad n 0 := by simp [Model.pad, mv]

theorem pad_mv_shift (hv : Valid n s g R M) {i : ℕ} (hi : i < d) (hd : d < s) :
    (mv n s M d t).pad n (i + 1) ↔ M.pad n i := by
  have h1 := hv.s1_le i (by omega)
  have h2 := hv.s2_le i (by omega)
  simp only [Model.pad, mv, if_neg (show ¬ i + 1 = 0 by omega), if_pos (show i + 1 ≤ d by omega),
    Nat.add_sub_cancel]
  unfold phi
  constructor
  · rintro ⟨a, b, c⟩; refine ⟨a, ?_, ?_⟩ <;> split_ifs at b c <;> omega
  · rintro ⟨a, b, c⟩; refine ⟨a, ?_, ?_⟩ <;> split_ifs <;> omega

theorem pad_mv_later {j : ℕ} (hj : d < j) (h : M.pad n j) : (mv n s M d t).pad n j := by
  obtain ⟨a, b, c⟩ := h
  simp only [Model.pad, mv, if_neg (show ¬ j = 0 by omega), if_neg (show ¬ j ≤ d by omega)]
  refine ⟨a, ?_, ?_⟩ <;> unfold rd phi <;> split_ifs <;> omega

end move

def ind (n : ℕ) (M : Model) (j : ℕ) : ℕ := if M.pad n j then 0 else 1

def muf (s : ℕ) (a : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range s, (s - j) * a j

def ssum (s : ℕ) (M : Model) : ℕ := ∑ j ∈ Finset.range s, M.s1 j

def meas (n s : ℕ) (M : Model) : ℕ := (s * (n + s) + 1) * muf s (ind n M) + ssum s M

theorem muf_lt (s : ℕ) (a b : ℕ → ℕ) (d : ℕ) (hd : d < s) (hb0 : b 0 = 0)
    (hsh : ∀ i < d, b (i + 1) = a i) (hle : ∀ j, d < j → j < s → b j ≤ a j)
    (hpos : 0 < a d ∨ ∃ i < d, 0 < a i) : muf s b < muf s a := by
  have base : ∑ j ∈ Finset.range (d + 1), (s - j) * b j <
      ∑ j ∈ Finset.range (d + 1), (s - j) * a j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hb0, Nat.mul_zero, Nat.add_zero]
    have e1 : ∑ i ∈ Finset.range d, (s - (i + 1)) * b (i + 1) =
        ∑ i ∈ Finset.range d, (s - (i + 1)) * a i :=
      Finset.sum_congr rfl fun i hi => by rw [hsh i (Finset.mem_range.1 hi)]
    have e2 : ∑ i ∈ Finset.range d, (s - i) * a i =
        ∑ i ∈ Finset.range d, (s - (i + 1)) * a i + ∑ i ∈ Finset.range d, a i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [show s - i = (s - (i + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    rw [e1, e2]
    have : 0 < ∑ i ∈ Finset.range d, a i + (s - d) * a d := by
      rcases hpos with h | ⟨i, hi, h⟩
      · have : 0 < (s - d) * a d := Nat.mul_pos (by omega) h
        omega
      · have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)
        omega
    omega
  have step : ∀ m, d + 1 ≤ m → m ≤ s → ∑ j ∈ Finset.range m, (s - j) * b j <
      ∑ j ∈ Finset.range m, (s - j) * a j := by
    intro m hm hms
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m + 1 = d + 1
      · rw [h]; exact base
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have := ih (by omega) (by omega)
        have : (s - m) * b m ≤ (s - m) * a m :=
          Nat.mul_le_mul_left _ (hle m (by omega) (by omega))
        omega
  exact step s (by omega) le_rfl

theorem ssum_le {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M) :
    ssum s M ≤ s * (n + s) := by
  calc ssum s M ≤ ∑ j ∈ Finset.range s, (n + s) :=
        Finset.sum_le_sum fun j hj => by
          have := hv.s1_le j (Finset.mem_range.1 hj); have := Finset.mem_range.1 hj; omega
    _ = s * (n + s) := by simp

theorem meas_mv {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}
    (hv : Valid n s g R M) (hv' : Valid n s g R (mv n s M d t)) (hd : d < s)
    (hpos : ¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) : meas n s (mv n s M d t) < meas n s M := by
  have hlt : muf s (ind n (mv n s M d t)) < muf s (ind n M) := by
    apply muf_lt s (ind n M) (ind n (mv n s M d t)) d hd
    · simp [ind, pad_mv0]
    · intro i hi; simp only [ind, pad_mv_shift hv hi hd]
    · intro j hj _
      unfold ind
      by_cases h1 : (mv n s M d t).pad n j
      · simp [h1]
      · have h2 : ¬ M.pad n j := fun h => h1 (pad_mv_later hj h)
        simp [h1, h2]
    · rcases hpos with h | ⟨i, hi, h⟩
      · left; simp [ind, h]
      · right; exact ⟨i, hi, by simp [ind, h]⟩
  have b1 := ssum_le hv'
  unfold meas
  have : (s * (n + s) + 1) * muf s (ind n (mv n s M d t)) + (s * (n + s) + 1) ≤
      (s * (n + s) + 1) * muf s (ind n M) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
  omega

def sw (M : Model) (j : ℕ) : Model :=
  { M with s1 := fun i => if i = j then M.s2 j else M.s1 i,
           s2 := fun i => if i = j then M.s1 j else M.s2 i }

theorem valid_sw {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (j : ℕ) : Valid n s g R (sw M j) where
  op_lt := hv.op_lt
  not_eq i hi h3 := by
    have := hv.not_eq i hi h3
    simp only [sw]; split_ifs with h
    · subst h; exact this.symm
    · exact this
  s1_le i hi := by
    simp only [sw]; split_ifs with h
    · subst h; exact hv.s2_le i hi
    · exact hv.s1_le i hi
  s2_le i hi := by
    simp only [sw]; split_ifs with h
    · subst h; exact hv.s1_le i hi
    · exact hv.s2_le i hi
  so_le := hv.so_le
  w_eq i hi r hr := by
    have := hv.w_eq i hi r hr
    have hsv : ∀ k, (sw M j).sv n i k r = M.sv n i k r := fun k => rfl
    simp only [hsv]
    simp only [sw]
    split_ifs with h1
    · subst h1
      by_cases h3 : M.op i = 3
      · rw [this, hv.not_eq i hi h3]
      · rw [this]; unfold gfun
        simp only [if_neg h3]
        split_ifs <;> simp [Bool.and_comm, Bool.or_comm]
    · exact this
  out_eq r hr := hv.out_eq r hr

theorem pad_sw {n : ℕ} {M : Model} {j : ℕ} (i : ℕ) : (sw M j).pad n i ↔ M.pad n i := by
  simp only [Model.pad, sw]
  split_ifs with h
  · subst h; constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, c, b⟩
  · rfl

theorem meas_sw {n s : ℕ} {M : Model} {j : ℕ} (hj : j < s) (hlt : M.s2 j < M.s1 j) :
    meas n s (sw M j) < meas n s M := by
  have hind : ind n (sw M j) = ind n M := by funext i; simp [ind, pad_sw]
  unfold meas
  rw [hind]
  have : ssum s (sw M j) < ssum s M := by
    apply Finset.sum_lt_sum
    · intro i _
      simp only [sw]; split_ifs with h
      · subst h; omega
      · exact le_rfl
    · exact ⟨j, Finset.mem_range.2 hj, by simp [sw, hlt]⟩
  omega

section triv
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M) {j : ℕ}
  (hj : j < s)
include hv hj

theorem copy_tgt {k : ℕ} (hk : k ≤ n + j) (hw : ∀ r, R r → M.w j r = M.sv n j k r) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  by_cases hk' : k < n + j
  · refine ⟨k + 2, Or.inr (Or.inr ⟨by omega, by omega⟩), fun r hr => ?_⟩
    rw [hw r hr]; simp [tval]
  · refine ⟨0, Or.inl rfl, fun r hr => ?_⟩
    rw [hw r hr]; simp [tval, Model.sv, show ¬ k < n by omega, hk']

omit hv hj in
theorem const_tgt (c : Bool) (hw : ∀ r, R r → M.w j r = c) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  cases c
  · exact ⟨0, Or.inl rfl, fun r hr => by rw [hw r hr]; simp [tval]⟩
  · exact ⟨1, Or.inr (Or.inl rfl), fun r hr => by rw [hw r hr]; simp [tval]⟩

theorem op2_triv (h2 : M.op j = 2) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r :=
  const_tgt true fun r hr => by rw [hv.w_eq j hj r hr, h2]; simp [gfun]

theorem false_src
    (h : (∀ r, R r → M.sv n j (M.s1 j) r = false) ∨ (∀ r, R r → M.sv n j (M.s2 j) r = false)) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hop := hv.op_lt j hj
  have hw := hv.w_eq j hj
  by_cases h0 : M.op j = 0
  · refine const_tgt false fun r hr => ?_
    rw [hw r hr, h0]
    rcases h with h | h <;> simp [gfun, h r hr]
  · by_cases h1 : M.op j = 1
    · rcases h with h | h
      · exact copy_tgt hv hj (hv.s2_le j hj) fun r hr => by rw [hw r hr, h1]; simp [gfun, h r hr]
      · exact copy_tgt hv hj (hv.s1_le j hj) fun r hr => by rw [hw r hr, h1]; simp [gfun, h r hr]
    · by_cases h3 : M.op j = 3
      · have he := hv.not_eq j hj h3
        refine const_tgt true fun r hr => ?_
        rw [hw r hr, h3]
        rcases h with h | h
        · simp [gfun, h r hr]
        · rw [he]; simp [gfun, h r hr]
      · exact op2_triv hv hj (by omega)

theorem true_src
    (h : (∀ r, R r → M.sv n j (M.s1 j) r = true) ∨ (∀ r, R r → M.sv n j (M.s2 j) r = true)) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hop := hv.op_lt j hj
  have hw := hv.w_eq j hj
  by_cases h0 : M.op j = 0
  · rcases h with h | h
    · exact copy_tgt hv hj (hv.s2_le j hj) fun r hr => by rw [hw r hr, h0]; simp [gfun, h r hr]
    · exact copy_tgt hv hj (hv.s1_le j hj) fun r hr => by rw [hw r hr, h0]; simp [gfun, h r hr]
  · by_cases h1 : M.op j = 1
    · refine const_tgt true fun r hr => ?_
      rw [hw r hr, h1]
      rcases h with h | h <;> simp [gfun, h r hr]
    · by_cases h3 : M.op j = 3
      · have he := hv.not_eq j hj h3
        refine const_tgt false fun r hr => ?_
        rw [hw r hr, h3]
        rcases h with h | h
        · simp [gfun, h r hr]
        · rw [he]; simp [gfun, h r hr]
      · exact op2_triv hv hj (by omega)

theorem notnot_triv {i : ℕ} (hi : i < j) (h3 : M.op j = 3) (hi3 : M.op i = 3)
    (he : M.s1 j = n + i) : ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have hle := hv.s1_le i (by omega)
  refine copy_tgt hv hj (k := if M.s1 i < n + i then M.s1 i else n + j) (by split_ifs <;> omega)
    fun r hr => ?_
  have e1 : M.sv n j (n + i) r = M.w i r := by
    unfold Model.sv
    simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
      show n + i - n = i by omega]
  rw [hv.w_eq j hj r hr, h3, he, e1, hv.w_eq i (by omega) r hr, hi3]
  simp only [gfun, show ¬ (3 : ℕ) = 0 by omega, show ¬ (3 : ℕ) = 1 by omega, if_true, if_false,
    Bool.not_not]
  unfold Model.sv
  by_cases h6 : M.s1 i < n + i
  · simp only [if_pos h6]
    by_cases h7 : M.s1 i < n
    · simp [h7]
    · simp only [if_neg h7, if_pos (show M.s1 i < n + j by omega)]
  · simp only [if_neg h6, if_neg (show ¬ M.s1 i < n by omega), if_neg (show ¬ n + j < n by omega),
      if_neg (show ¬ n + j < n + j by omega)]

theorem same_src (h3 : M.op j ≠ 3) (he : M.s1 j = M.s2 j) :
    ∃ t, TgtOk n j t ∧ ∀ r, R r → M.w j r = tval n M j t r := by
  have := hv.op_lt j hj
  by_cases h2 : M.op j = 2
  · exact op2_triv hv hj h2
  refine copy_tgt hv hj (hv.s1_le j hj) fun r hr => ?_
  rw [hv.w_eq j hj r hr, ← he]
  unfold gfun
  simp only [if_neg h3]
  split_ifs <;> first | omega | cases M.sv n j (M.s1 j) r <;> rfl

end triv

theorem pad_w {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    {i : ℕ} (hi : i < s) (hp : M.pad n i) {r : ℕ} (hr : R r) : M.w i r = true := by
  rw [hv.w_eq i hi r hr, hp.1]
  simp [gfun]

theorem exists_nf {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (h : ∃ M, Valid n s g R M) :
    ∃ M, Valid n s g R M ∧ NF n s M := by
  classical
  have hex : ∃ m, ∃ M, Valid n s g R M ∧ meas n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, hv, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid n s g R M' → meas n s M' < meas n s M → False := by
    intro M' h1 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', h1, rfl⟩
  have hmv : ∀ d t, d < s → TgtOk n d t →
      (M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) →
      (¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) → False := by
    intro d t hd ht htr hpos
    have hv' := valid_mv hv hd ht htr
    exact hmin _ hv' (meas_mv hv hv' hd hpos)
  have htriv : ∀ d < s, ¬ M.pad n d →
      (∃ t, TgtOk n d t ∧ ∀ r, R r → M.w d r = tval n M d t r) → False := by
    intro d hd hnp ⟨t, ht, hw⟩
    exact hmv d t hd ht (fun _ => hw) (Or.inl hnp)
  have padOp : ∀ j < s, M.op j = 2 → M.pad n j := by
    intro j hj h2
    by_contra hnp
    exact htriv j hj hnp (op2_triv hv hj h2)
  have noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j := by
    intro j hj hnp
    by_contra hc
    have hF : M.s1 j = n + j ∨ M.s2 j = n + j := by tauto
    refine htriv j hj hnp (false_src hv hj ?_)
    rcases hF with h | h
    · exact Or.inl fun r _ => by rw [h]; simp [Model.sv]
    · exact Or.inr fun r _ => by rw [h]; simp [Model.sv]
  have padRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i := by
    intro j hj i hi hpi
    by_contra hc
    have hT : M.s1 j = n + i ∨ M.s2 j = n + i := by tauto
    have hnp : ¬ M.pad n j := fun hp' => by
      rcases hT with h | h
      · have := hp'.2.1; omega
      · have := hp'.2.2; omega
    have e : ∀ r, R r → M.sv n j (n + i) r = true := by
      intro r hr
      unfold Model.sv
      simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
        show n + i - n = i by omega]
      exact pad_w hv (by omega) hpi hr
    refine htriv j hj hnp (true_src hv hj ?_)
    rcases hT with h | h
    · exact Or.inl fun r hr => by rw [h]; exact e r hr
    · exact Or.inr fun r hr => by rw [h]; exact e r hr
  have notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i := by
    intro j hj i hi h3 hi3 he
    exact htriv j hj (fun hp => by have := hp.1; omega) (notnot_triv hv hj hi h3 hi3 he)
  have ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j) := by
    intro j hj hnp
    by_contra hc
    by_cases he : M.s1 j = M.s2 j
    · exact htriv j hj hnp (same_src hv hj (fun h3 => hc (Or.inr ⟨h3, he⟩)) he)
    · exact hmin _ (valid_sw hv j) (meas_sw hj (by omega))
  have pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j := by
    intro j hj hp1
    by_contra hnp
    exact hmv (j + 1) 1 hj (Or.inr (Or.inl rfl))
      (fun _ r hr => by rw [pad_w hv hj hp1 hr]; simp [tval]) (Or.inr ⟨j, by omega, hnp⟩)
  have rd : ∀ j < s, ¬ M.pad n j → M.Read n s j := by
    intro j hj hnp
    by_contra hc
    exact hmv j 0 hj (Or.inl rfl) (fun h => absurd h hc) (Or.inl hnp)
  refine ⟨M, hv, {
    pre := pre
    padOp := padOp
    noF := noF
    noPadRd := padRd
    ord := ord
    notNot := notNot
    used := ?_
    out := ?_ }⟩
  · intro j hj hnp
    rcases rd j (by omega) hnp with h | h
    · exact h
    · exfalso
      by_cases hl : M.pad n (s - 1)
      · have hall : ∀ m, m < s → M.pad n (s - 1 - m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hl
          | succ m ih =>
            intro hm
            have := pre (s - 1 - (m + 1)) (by omega)
              (by rw [show s - 1 - (m + 1) + 1 = s - 1 - m by omega]; exact ih (by omega))
            exact this
        exact hnp (by have := hall (s - 1 - j) (by omega); rwa [show s - 1 - (s - 1 - j) = j by omega] at this)
      · rcases rd (s - 1) (by omega) hl with ⟨i, hi1, hi2, _⟩ | h'
        · omega
        · omega
  · intro hs
    by_cases h6 : M.pad n (s - 1)
    · exact Or.inr h6
    · rcases rd (s - 1) (by omega) h6 with ⟨j, hj1, hj2, _⟩ | h
      · omega
      · left; omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem link (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (C : Circuit) (hC : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    FormulaSat (enc n s (rowFun n f) rows) := by
  have hv := valid_ofCirc n s (rowFun n f) (· ∈ rows) C hC hsz (fun r _ => hev _)
  obtain ⟨M, hM, hnf⟩ := exists_nf ⟨_, hv⟩
  exact ⟨val n s M, enc_sat hrows hM hnf⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem lower_of_unsat (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc n s (rowFun n f) rows)) :
    ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
      s + 1 ≤ C.size := by
  intro C hC hev
  by_contra h
  exact hU (link n s f rows hrows C hC (by omega) hev)

theorem sat_of_check (a : ℕ → Bool) (F : List (List ℕ))
    (h : F.all (fun c => c.any fun l => litVal a l) = true) : FormulaSat F := by
  refine ⟨a, fun c hc => ?_⟩
  have := List.all_eq_true.1 h c hc
  obtain ⟨l, hl, hv⟩ := List.any_eq_true.1 this
  exact ⟨l, hl, hv⟩

end PEqualNP.Outside.L_meta_61837.LRAT.LinkN

namespace PEqualNP.Outside.L_meta_61837.LRAT.LinkN

open PEqualNP.Outside.L_meta_61837.LRAT

def lexWord (B : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => lexWord B a m * B + a m

theorem lexWord_lt {B : ℕ} {a : ℕ → ℕ} : ∀ m, (∀ i < m, a i < B) → lexWord B a m < B ^ m
  | 0, _ => by simp [lexWord]
  | m + 1, h => by
    have ih := lexWord_lt m (fun i hi => h i (by omega))
    have hm := h m (by omega)
    have h2 : (lexWord B a m + 1) * B ≤ B ^ m * B := Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul, Nat.one_mul] at h2
    simp only [lexWord, pow_succ]
    omega

theorem lexWord_congr {B : ℕ} {a b : ℕ → ℕ} :
    ∀ m, (∀ i < m, a i = b i) → lexWord B a m = lexWord B b m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [lexWord, lexWord_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem lexWord_lt_of {B : ℕ} {a b : ℕ → ℕ} {j : ℕ} (hab : ∀ i < j, a i = b i) (hj : b j < a j) :
    ∀ m, j < m → (∀ i < m, b i < B) → lexWord B b m < lexWord B a m
  | 0, h, _ => by omega
  | m + 1, hjm, hb => by
    by_cases h : m = j
    · subst h
      simp only [lexWord, lexWord_congr m hab]
      omega
    · have ih := lexWord_lt_of hab hj m (by omega) (fun i hi => hb i (by omega))
      have hm := hb m (by omega)
      have h2 : (lexWord B b m + 1) * B ≤ lexWord B a m * B := Nat.mul_le_mul_right _ ih
      rw [Nat.add_mul, Nat.one_mul] at h2
      simp only [lexWord]
      omega

def lexKey (n s : ℕ) (M : Model) (j : ℕ) : ℕ := M.s1 j * (4 * (n + s + 1)) + M.s2 j * 4 + M.op j

def lexB (n s : ℕ) : ℕ := 4 * (n + s + 1) * (n + s + 1)

theorem lex3 (K x1 y1 z1 x2 y2 z2 : ℕ) (hy : y1 * 4 + z1 < K) (hz : z1 < 4)
    (h : x1 < x2 ∨ (x1 = x2 ∧ (y1 < y2 ∨ (y1 = y2 ∧ z1 < z2)))) :
    x1 * K + y1 * 4 + z1 < x2 * K + y2 * 4 + z2 := by
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · have : (x1 + 1) * K ≤ x2 * K := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · omega
  · omega

section keys
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model}

theorem lexKey_lt (hv : Valid n s g R M) {j : ℕ} (hj : j < s) : lexKey n s M j < lexB n s := by
  have h1 := hv.s1_le j hj
  have h2 := hv.s2_le j hj
  have h3 := hv.op_lt j hj
  have : M.s1 j * (4 * (n + s + 1)) ≤ (n + s) * (4 * (n + s + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  have e : (n + s) * (4 * (n + s + 1)) + 4 * (n + s + 1) = 4 * (n + s + 1) * (n + s + 1) := by
    ring
  unfold lexKey lexB
  omega

def meas2 (n s : ℕ) (M : Model) : ℕ :=
  lexB n s ^ s * muf s (ind n M) + lexWord (lexB n s) (lexKey n s M) s

theorem lexWord_lt_pow (hv : Valid n s g R M) :
    lexWord (lexB n s) (lexKey n s M) s < lexB n s ^ s :=
  lexWord_lt s fun _ hi => lexKey_lt hv hi

end keys

theorem meas2_mv {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {d t : ℕ}
    (hv : Valid n s g R M) (hv' : Valid n s g R (mv n s M d t)) (hd : d < s)
    (hpos : ¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) : meas2 n s (mv n s M d t) < meas2 n s M := by
  have hlt : muf s (ind n (mv n s M d t)) < muf s (ind n M) := by
    apply muf_lt s (ind n M) (ind n (mv n s M d t)) d hd
    · simp [ind, pad_mv0]
    · intro i hi; simp only [ind, pad_mv_shift hv hi hd]
    · intro j hj _
      unfold ind
      by_cases h1 : (mv n s M d t).pad n j
      · simp [h1]
      · have h2 : ¬ M.pad n j := fun h => h1 (pad_mv_later hj h)
        simp [h1, h2]
    · rcases hpos with h | ⟨i, hi, h⟩
      · left; simp [ind, h]
      · right; exact ⟨i, hi, by simp [ind, h]⟩
  have b1 := lexWord_lt_pow hv'
  have : lexB n s ^ s * muf s (ind n (mv n s M d t)) + lexB n s ^ s ≤
      lexB n s ^ s * muf s (ind n M) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
  unfold meas2
  omega

theorem meas2_sw {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {j : ℕ}
    (hv : Valid n s g R M) (hj : j < s) (hlt : M.s2 j < M.s1 j) :
    meas2 n s (sw M j) < meas2 n s M := by
  have hind : ind n (sw M j) = ind n M := by funext i; simp [ind, pad_sw]
  unfold meas2
  rw [hind]
  have hk : lexKey n s (sw M j) j < lexKey n s M j := by
    have h1 := hv.s1_le j hj
    have : (M.s2 j + 1) * (4 * (n + s + 1)) ≤ M.s1 j * (4 * (n + s + 1)) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    simp only [lexKey, sw, if_pos rfl, ↓reduceIte]
    omega
  have := lexWord_lt_of (B := lexB n s) (a := lexKey n s M) (b := lexKey n s (sw M j)) (j := j)
    (fun i hi => by simp [lexKey, sw, show i ≠ j by omega]) hk s hj
    (fun i hi => lexKey_lt (valid_sw hv j) hi)
  omega

def tsw (n j k : ℕ) : ℕ := if k = n + j then n + j + 1 else if k = n + j + 1 then n + j else k

def xsw (n : ℕ) (M : Model) (j : ℕ) : Model where
  op i := if i = j then M.op (j + 1) else if i = j + 1 then M.op j else M.op i
  s1 i := if i = j then M.s1 (j + 1) else if i = j + 1 then M.s1 j
    else if j + 1 < i then tsw n j (M.s1 i) else M.s1 i
  s2 i := if i = j then M.s2 (j + 1) else if i = j + 1 then M.s2 j
    else if j + 1 < i then tsw n j (M.s2 i) else M.s2 i
  so := tsw n j M.so
  w i r := if i = j then M.w (j + 1) r else if i = j + 1 then M.w j r else M.w i r

section xsw
variable {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} {j : ℕ}

theorem sv_xsw_low {i i' k r : ℕ} (hk : k < n + j) (hi : j ≤ i) (hi' : j ≤ i') :
    (xsw n M j).sv n i k r = M.sv n i' k r := by
  unfold Model.sv
  by_cases h6 : k < n
  · simp [h6]
  · simp only [if_neg h6, if_pos (show k < n + i by omega), if_pos (show k < n + i' by omega),
      xsw, if_neg (show k - n ≠ j by omega), if_neg (show k - n ≠ j + 1 by omega)]

theorem sv_xsw_early {i k r : ℕ} (hi : i < j) : (xsw n M j).sv n i k r = M.sv n i k r := by
  unfold Model.sv
  by_cases h6 : k < n
  · simp [h6]
  · by_cases h7 : k < n + i
    · simp only [if_neg h6, if_pos h7, xsw, if_neg (show k - n ≠ j by omega),
        if_neg (show k - n ≠ j + 1 by omega)]
    · simp only [if_neg h6, if_neg h7]

theorem sv_xsw_late {i k r : ℕ} (hi : j + 1 < i) :
    (xsw n M j).sv n i (tsw n j k) r = M.sv n i k r := by
  unfold tsw
  by_cases h1 : k = n + j
  · subst h1
    simp only [if_pos rfl, ↓reduceIte]
    unfold Model.sv
    simp only [if_neg (show ¬ n + j + 1 < n by omega), if_pos (show n + j + 1 < n + i by omega),
      if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + i by omega), xsw,
      show n + j + 1 - n = j + 1 by omega, show n + j - n = j by omega,
      if_neg (show j + 1 ≠ j by omega), if_pos rfl, ↓reduceIte]
  · by_cases h2 : k = n + j + 1
    · subst h2
      simp only [if_neg h1, if_pos rfl, ↓reduceIte]
      unfold Model.sv
      simp only [if_neg (show ¬ n + j + 1 < n by omega), if_pos (show n + j + 1 < n + i by omega),
        if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + i by omega), xsw,
        show n + j + 1 - n = j + 1 by omega, show n + j - n = j by omega, if_pos rfl, ↓reduceIte]
    · simp only [if_neg h1, if_neg h2]
      unfold Model.sv
      by_cases h6 : k < n
      · simp [h6]
      · by_cases h7 : k < n + i
        · simp only [if_neg h6, if_pos h7, xsw, if_neg (show k - n ≠ j by omega),
            if_neg (show k - n ≠ j + 1 by omega)]
        · simp only [if_neg h6, if_neg h7]

theorem tsw_le {i k : ℕ} (hi : j + 1 ≤ i) (hk : k ≤ n + i) : tsw n j k ≤ n + i := by
  unfold tsw; split_ifs <;> omega

theorem tsw_eq_iff {i k : ℕ} (hi : j + 1 < i) : tsw n j k = n + i ↔ k = n + i := by
  unfold tsw; split_ifs <;> omega

variable (hv : Valid n s g R M) (hj : j + 1 < s) (h1 : M.s1 j < n + j) (h2 : M.s2 j < n + j)
  (h3 : M.s1 (j + 1) < n + j) (h4 : M.s2 (j + 1) < n + j)
include hv hj h1 h2 h3 h4

theorem valid_xsw : Valid n s g R (xsw n M j) where
  op_lt i hi := by
    simp only [xsw]; split_ifs
    · exact hv.op_lt _ hj
    · exact hv.op_lt _ (by omega)
    · exact hv.op_lt _ hi
  not_eq i hi h := by
    simp only [xsw] at h ⊢
    split_ifs at h ⊢ with a b c
    · exact hv.not_eq _ hj h
    · exact hv.not_eq _ (by omega) h
    · rw [hv.not_eq i hi h]
    · exact hv.not_eq i hi h
  s1_le i hi := by
    simp only [xsw]; split_ifs with a b c
    · omega
    · omega
    · exact tsw_le (by omega) (hv.s1_le i hi)
    · exact hv.s1_le i hi
  s2_le i hi := by
    simp only [xsw]; split_ifs with a b c
    · omega
    · omega
    · exact tsw_le (by omega) (hv.s2_le i hi)
    · exact hv.s2_le i hi
  so_le := tsw_le (by omega) hv.so_le
  w_eq i hi r hr := by
    by_cases a : i = j
    · subst a
      have e1 : (xsw n M i).s1 i = M.s1 (i + 1) := by simp [xsw]
      have e2 : (xsw n M i).s2 i = M.s2 (i + 1) := by simp [xsw]
      have e3 : (xsw n M i).op i = M.op (i + 1) := by simp [xsw]
      have e4 : (xsw n M i).w i r = M.w (i + 1) r := by simp [xsw]
      rw [e1, e2, e3, e4, sv_xsw_low h3 le_rfl (Nat.le_succ i),
        sv_xsw_low h4 le_rfl (Nat.le_succ i)]
      exact hv.w_eq (i + 1) hj r hr
    · by_cases b : i = j + 1
      · subst b
        have e1 : (xsw n M j).s1 (j + 1) = M.s1 j := by simp [xsw]
        have e2 : (xsw n M j).s2 (j + 1) = M.s2 j := by simp [xsw]
        have e3 : (xsw n M j).op (j + 1) = M.op j := by simp [xsw]
        have e4 : (xsw n M j).w (j + 1) r = M.w j r := by simp [xsw]
        rw [e1, e2, e3, e4, sv_xsw_low h1 (Nat.le_succ j) le_rfl,
          sv_xsw_low h2 (Nat.le_succ j) le_rfl]
        exact hv.w_eq j (by omega) r hr
      · by_cases c : j + 1 < i
        · have e1 : (xsw n M j).s1 i = tsw n j (M.s1 i) := by simp [xsw, a, b, c]
          have e2 : (xsw n M j).s2 i = tsw n j (M.s2 i) := by simp [xsw, a, b, c]
          have e3 : (xsw n M j).op i = M.op i := by simp [xsw, a, b]
          have e4 : (xsw n M j).w i r = M.w i r := by simp [xsw, a, b]
          rw [e1, e2, e3, e4, sv_xsw_late c, sv_xsw_late c]
          exact hv.w_eq i hi r hr
        · have e1 : (xsw n M j).s1 i = M.s1 i := by simp [xsw, a, b, c]
          have e2 : (xsw n M j).s2 i = M.s2 i := by simp [xsw, a, b, c]
          have e3 : (xsw n M j).op i = M.op i := by simp [xsw, a, b]
          have e4 : (xsw n M j).w i r = M.w i r := by simp [xsw, a, b]
          rw [e1, e2, e3, e4, sv_xsw_early (by omega), sv_xsw_early (by omega)]
          exact hv.w_eq i hi r hr
  out_eq r hr := by
    have e : (xsw n M j).so = tsw n j M.so := rfl
    rw [e, sv_xsw_late hj]
    exact hv.out_eq r hr

omit hv hj in
theorem ind_xsw : ind n (xsw n M j) = ind n M := by
  funext i
  unfold ind
  have hp : (xsw n M j).pad n i ↔ M.pad n i := by
    by_cases a : i = j
    · subst a
      simp only [Model.pad, xsw, if_pos rfl, ↓reduceIte]
      omega
    · by_cases b : i = j + 1
      · subst b
        simp only [Model.pad, xsw, if_neg a, if_pos rfl, ↓reduceIte]
        omega
      · by_cases c : j + 1 < i
        · simp only [Model.pad, xsw, if_neg a, if_neg b, if_pos c, tsw_eq_iff c]
        · simp only [Model.pad, xsw, if_neg a, if_neg b, if_neg c]
  by_cases h : M.pad n i
  · simp [h, hp.2 h]
  · have h' : ¬ (xsw n M j).pad n i := fun h' => h (hp.1 h')
    simp [h, h']

theorem meas2_xsw (hlt : lexKey n s M (j + 1) < lexKey n s M j) :
    meas2 n s (xsw n M j) < meas2 n s M := by
  unfold meas2
  rw [ind_xsw h1 h2 h3 h4]
  have hk : lexKey n s (xsw n M j) j = lexKey n s M (j + 1) := by simp [lexKey, xsw]
  have := lexWord_lt_of (B := lexB n s) (a := lexKey n s M) (b := lexKey n s (xsw n M j))
    (j := j)
    (fun i hi => by
      simp [lexKey, xsw, show i ≠ j by omega, show i ≠ j + 1 by omega,
        show ¬ j + 1 < i by omega])
    (by rw [hk]; exact hlt) s (by omega)
    (fun i hi => lexKey_lt (valid_xsw hv hj h1 h2 h3 h4) hi)
  omega

end xsw

def LexNF (n s : ℕ) (M : Model) : Prop :=
  ∀ j, j + 1 < s → ¬ M.pad n j → M.s1 (j + 1) ≠ n + j → M.s2 (j + 1) ≠ n + j →
    M.s1 j < M.s1 (j + 1) ∨ (M.s1 j = M.s1 (j + 1) ∧ (M.s2 j < M.s2 (j + 1) ∨
      (M.s2 j = M.s2 (j + 1) ∧ M.op j = 0 ∧ M.op (j + 1) = 1)))

theorem nf_of_min2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) : NF n s M := by
  classical
  have hmv : ∀ d t, d < s → TgtOk n d t →
      (M.Read n s d → ∀ r, R r → M.w d r = tval n M d t r) →
      (¬ M.pad n d ∨ ∃ i < d, ¬ M.pad n i) → False := by
    intro d t hd ht htr hpos
    have hv' := valid_mv hv hd ht htr
    exact hmin _ hv' (meas2_mv hv hv' hd hpos)
  have htriv : ∀ d < s, ¬ M.pad n d →
      (∃ t, TgtOk n d t ∧ ∀ r, R r → M.w d r = tval n M d t r) → False := by
    intro d hd hnp ⟨t, ht, hw⟩
    exact hmv d t hd ht (fun _ => hw) (Or.inl hnp)
  have padOp : ∀ j < s, M.op j = 2 → M.pad n j := by
    intro j hj h2
    by_contra hnp
    exact htriv j hj hnp (op2_triv hv hj h2)
  have noF : ∀ j < s, ¬ M.pad n j → M.s1 j ≠ n + j ∧ M.s2 j ≠ n + j := by
    intro j hj hnp
    by_contra hc
    have hF : M.s1 j = n + j ∨ M.s2 j = n + j := by tauto
    refine htriv j hj hnp (false_src hv hj ?_)
    rcases hF with h | h
    · exact Or.inl fun r _ => by rw [h]; simp [Model.sv]
    · exact Or.inr fun r _ => by rw [h]; simp [Model.sv]
  have padRd : ∀ j < s, ∀ i < j, M.pad n i → M.s1 j ≠ n + i ∧ M.s2 j ≠ n + i := by
    intro j hj i hi hpi
    by_contra hc
    have hT : M.s1 j = n + i ∨ M.s2 j = n + i := by tauto
    have hnp : ¬ M.pad n j := fun hp' => by
      rcases hT with h | h
      · have := hp'.2.1; omega
      · have := hp'.2.2; omega
    have e : ∀ r, R r → M.sv n j (n + i) r = true := by
      intro r hr
      unfold Model.sv
      simp only [if_neg (show ¬ n + i < n by omega), if_pos (show n + i < n + j by omega),
        show n + i - n = i by omega]
      exact pad_w hv (by omega) hpi hr
    refine htriv j hj hnp (true_src hv hj ?_)
    rcases hT with h | h
    · exact Or.inl fun r hr => by rw [h]; exact e r hr
    · exact Or.inr fun r hr => by rw [h]; exact e r hr
  have notNot : ∀ j < s, ∀ i < j, M.op j = 3 → M.op i = 3 → M.s1 j ≠ n + i := by
    intro j hj i hi h3 hi3 he
    exact htriv j hj (fun hp => by have := hp.1; omega) (notnot_triv hv hj hi h3 hi3 he)
  have ord : ∀ j < s, ¬ M.pad n j → M.s1 j < M.s2 j ∨ (M.op j = 3 ∧ M.s1 j = M.s2 j) := by
    intro j hj hnp
    by_contra hc
    by_cases he : M.s1 j = M.s2 j
    · exact htriv j hj hnp (same_src hv hj (fun h3 => hc (Or.inr ⟨h3, he⟩)) he)
    · exact hmin _ (valid_sw hv j) (meas2_sw hv hj (by omega))
  have pre : ∀ j, j + 1 < s → M.pad n (j + 1) → M.pad n j := by
    intro j hj hp1
    by_contra hnp
    exact hmv (j + 1) 1 hj (Or.inr (Or.inl rfl))
      (fun _ r hr => by rw [pad_w hv hj hp1 hr]; simp [tval]) (Or.inr ⟨j, by omega, hnp⟩)
  have rd : ∀ j < s, ¬ M.pad n j → M.Read n s j := by
    intro j hj hnp
    by_contra hc
    exact hmv j 0 hj (Or.inl rfl) (fun h => absurd h hc) (Or.inl hnp)
  refine {
    pre := pre
    padOp := padOp
    noF := noF
    noPadRd := padRd
    ord := ord
    notNot := notNot
    used := ?_
    out := ?_ }
  · intro j hj hnp
    rcases rd j (by omega) hnp with h | h
    · exact h
    · exfalso
      by_cases hl : M.pad n (s - 1)
      · have hall : ∀ m, m < s → M.pad n (s - 1 - m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hl
          | succ m ih =>
            intro hm
            have := pre (s - 1 - (m + 1)) (by omega)
              (by rw [show s - 1 - (m + 1) + 1 = s - 1 - m by omega]; exact ih (by omega))
            exact this
        exact hnp (by
          have := hall (s - 1 - j) (by omega)
          rwa [show s - 1 - (s - 1 - j) = j by omega] at this)
      · rcases rd (s - 1) (by omega) hl with ⟨i, hi1, hi2, _⟩ | h'
        · omega
        · omega
  · intro hs
    by_cases h6 : M.pad n (s - 1)
    · exact Or.inr h6
    · rcases rd (s - 1) (by omega) h6 with ⟨j, hj1, hj2, _⟩ | h
      · omega
      · left; omega

theorem lex_of_min2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False) : LexNF n s M := by
  have hnf := nf_of_min2 hv hmin
  intro j hj hnp ha hb
  have hnp1 : ¬ M.pad n (j + 1) := fun h => hnp (hnf.pre j hj h)
  have f0 := hnf.noF j (by omega) hnp
  have f1 := hnf.noF (j + 1) hj hnp1
  have l1 := hv.s1_le j (by omega)
  have l2 := hv.s2_le j (by omega)
  have l3 := hv.s1_le (j + 1) hj
  have l4 := hv.s2_le (j + 1) hj
  have h1 : M.s1 j < n + j := by omega
  have h2 : M.s2 j < n + j := by omega
  have h3 : M.s1 (j + 1) < n + j := by omega
  have h4 : M.s2 (j + 1) < n + j := by omega
  have o0 := hv.op_lt j (by omega)
  have o1 := hv.op_lt (j + 1) hj
  have o0' : M.op j ≠ 2 := fun h => hnp (hnf.padOp j (by omega) h)
  have o1' : M.op (j + 1) ≠ 2 := fun h => hnp1 (hnf.padOp (j + 1) hj h)

  have hx : lexKey n s M (j + 1) < lexKey n s M j → False := fun hlt =>
    hmin _ (valid_xsw hv hj h1 h2 h3 h4) (meas2_xsw hv hj h1 h2 h3 h4 hlt)
  have hK : ∀ y z : ℕ, y < n + j → z < 4 → y * 4 + z < 4 * (n + s + 1) := by
    intro y z hy hz; omega
  by_contra hc
  rcases lt_trichotomy (M.s1 j) (M.s1 (j + 1)) with e1 | e1 | e1
  · exact hc (Or.inl e1)
  · rcases lt_trichotomy (M.s2 j) (M.s2 (j + 1)) with e2 | e2 | e2
    · exact hc (Or.inr ⟨e1, Or.inl e2⟩)
    · by_cases e3 : M.op j = M.op (j + 1)
      ·
        have hw : ∀ r, R r → M.w (j + 1) r = M.sv n (j + 1) (n + j) r := by
          intro r hr
          have hs : ∀ k, k < n + j → M.sv n (j + 1) k r = M.sv n j k r := by
            intro k hk
            unfold Model.sv
            by_cases h6 : k < n
            · simp [h6]
            · simp only [if_neg h6, if_pos hk, if_pos (show k < n + (j + 1) by omega)]
          rw [hv.w_eq (j + 1) hj r hr, hs _ h3, hs _ h4, ← e1, ← e2, ← e3,
            ← hv.w_eq j (by omega) r hr]
          unfold Model.sv
          simp only [if_neg (show ¬ n + j < n by omega), if_pos (show n + j < n + (j + 1) by omega),
            show n + j - n = j by omega]
        obtain ⟨t, ht, htw⟩ := copy_tgt hv hj (k := n + j) (by omega) hw
        have hv' := valid_mv hv hj ht (fun _ => htw)
        exact hmin _ hv' (meas2_mv hv hv' hj (Or.inl hnp1))
      · have q0 := hnf.ord j (by omega) hnp
        have q1 := hnf.ord (j + 1) hj hnp1
        have n0 := hv.not_eq j (by omega)
        have n1 := hv.not_eq (j + 1) hj
        have : M.op j = 0 ∧ M.op (j + 1) = 1 ∨ M.op (j + 1) < M.op j := by omega
        rcases this with h | h
        · exact hc (Or.inr ⟨e1, Or.inr ⟨e2, h⟩⟩)
        · apply hx
          unfold lexKey
          exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inr ⟨e1.symm, Or.inr ⟨e2.symm, h⟩⟩)
    · apply hx
      unfold lexKey
      exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inr ⟨e1.symm, Or.inl e2⟩)
  · apply hx
    unfold lexKey
    exact lex3 _ _ _ _ _ _ _ (hK _ _ h4 o1) o1 (Or.inl e1)

theorem exists_nf2 {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} (h : ∃ M, Valid n s g R M) :
    ∃ M, Valid n s g R M ∧ NF n s M ∧ LexNF n s M := by
  classical
  have hex : ∃ m, ∃ M, Valid n s g R M ∧ meas2 n s M = m := by
    obtain ⟨M, h1⟩ := h
    exact ⟨_, M, h1, rfl⟩
  obtain ⟨M, hv, hm⟩ := Nat.find_spec hex
  have hmin : ∀ M', Valid n s g R M' → meas2 n s M' < meas2 n s M → False := by
    intro M' h1 h3
    exact Nat.find_min hex (hm ▸ h3) ⟨M', h1, rfl⟩
  exact ⟨M, hv, nf_of_min2 hv hmin, lex_of_min2 hv hmin⟩

section formula
variable (n s : ℕ)

def lexBase (j : ℕ) : List ℕ :=
  [P (ix n s 7 j 0), P (ix n s 1 (j + 1) (n + j)), P (ix n s 2 (j + 1) (n + j))]

def fLex : List (List ℕ) :=
  (List.range (s - 1)).flatMap fun j =>
    (List.range (n + j + 1)).flatMap fun a =>
      ((List.range a).map fun b => [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) b)] ++ lexBase n s j) ++
      (List.range (n + j + 1)).flatMap fun c =>
        ((List.range c).map fun d =>
          [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) d)] ++
            lexBase n s j) ++
        [[Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) c),
            Q (ix n s 0 j 1)] ++ lexBase n s j,
         [Q (ix n s 1 j a), Q (ix n s 1 (j + 1) a), Q (ix n s 2 j c), Q (ix n s 2 (j + 1) c),
            Q (ix n s 0 (j + 1) 0)] ++ lexBase n s j]

def enc2 (g : ℕ → Bool) (rows : List ℕ) : List (List ℕ) := enc n s g rows ++ fLex n s

end formula

theorem s_fLex {n s : ℕ} {g : ℕ → Bool} {R : ℕ → Prop} {M : Model} (hv : Valid n s g R M)
    (hn : NF n s M) (hl : LexNF n s M) : ∀ c ∈ fLex n s, ClauseSat (val n s M) c := by
  intro c hc
  simp only [fLex, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  obtain ⟨j, hj, a, ha, hc⟩ := hc
  have hj1 : j + 1 < s := Nat.add_lt_of_lt_sub hj
  have hj0 : j < s := Nat.lt_of_succ_lt hj1
  have hb1 : ClauseSat (val n s M) (lexBase n s j) ↔
      M.pad n j ∨ M.s1 (j + 1) = n + j ∨ M.s2 (j + 1) = n + j := by
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [lexBase, cs_cons, cs_nil, litVal_P, v_pad, v_s1, v_s2, or_false,
      beq_iff_eq, decide_eq_true_eq]
  have happ : ∀ c', ClauseSat (val n s M) (lexBase n s j) →
      ClauseSat (val n s M) (c' ++ lexBase n s j) := fun c' ⟨l, hl', hv'⟩ =>
    ⟨l, List.mem_append_right _ hl', hv'⟩
  have hfront : ∀ c', (∃ l ∈ c', litVal (val n s M) l = true) →
      ClauseSat (val n s M) (c' ++ lexBase n s j) := fun c' ⟨l, hl', hv'⟩ =>
    ⟨l, List.mem_append_left _ hl', hv'⟩
  by_cases hesc : M.pad n j ∨ M.s1 (j + 1) = n + j ∨ M.s2 (j + 1) = n + j
  · rcases hc with ⟨b, hb, rfl⟩ | ⟨c', hc', ⟨d, hd, rfl⟩ | rfl | rfl⟩ <;>
      exact happ _ (hb1.2 hesc)
  have hnp : ¬ M.pad n j := fun h => hesc (Or.inl h)
  have L := hl j hj1 hnp (fun h => hesc (Or.inr (Or.inl h)))
    (fun h => hesc (Or.inr (Or.inr h)))
  have hop0 := hn.padOp j hj0
  rcases hc with ⟨b, hb, rfl⟩ | ⟨c', hc', ⟨d, hd, rfl⟩ | rfl | rfl⟩ <;> apply hfront <;>
    simp (disch := (first | omega | (apply wd_lt1; omega) | (apply wd_lt2; assumption))) only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, litVal_Q, v_s1, v_s2, v_op, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] <;> omega

theorem enc2_sat {n s : ℕ} {g : ℕ → Bool} {rows : List ℕ} {M : Model}
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hv : Valid n s g (· ∈ rows) M) (hn : NF n s M)
    (hl : LexNF n s M) : ∀ c ∈ enc2 n s g rows, ClauseSat (val n s M) c := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact enc_sat hrows hv hn c h
  · exact s_fLex hv hn hl c h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem link2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (C : Circuit) (hC : FanInTwo C) (hsz : C.size ≤ s)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    FormulaSat (enc2 n s (rowFun n f) rows) := by
  have hv := valid_ofCirc n s (rowFun n f) (· ∈ rows) C hC hsz (fun r _ => hev _)
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact ⟨val n s M, enc2_sat hrows hM hnf hlx⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem lower_of_unsat2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc2 n s (rowFun n f) rows)) :
    ∀ C : Circuit, FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) →
      s + 1 ≤ C.size := by
  intro C hC hev
  by_contra h
  exact hU (link2 n s f rows hrows C hC (by omega) hev)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in

theorem size_of_unsat2 (n s : ℕ) (f : (Fin n → Bool) → Bool) (rows : List ℕ)
    (hrows : ∀ r ∈ rows, r < 2 ^ n) (hU : ¬ FormulaSat (enc2 n s (rowFun n f) rows)) :
    ∀ t : ℕ, HasCircuitSize n f t → s + 1 ≤ t := by
  rintro t ⟨C, hC, hs, hev⟩
  exact (lower_of_unsat2 n s f rows hrows hU C hC hev).trans hs

end PEqualNP.Outside.L_meta_61837.LRAT.LinkN

namespace PEqualNP.Outside.L_meta_61837.LRAT.Promise
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def repRow (n u v : ℕ) : ℕ := 2 ^ u + 2 ^ (n + v)

theorem repRow_testBit {n u : ℕ} (hu : u < n) (v i : ℕ) :
    (repRow n u v).testBit i = (decide (i = u) || decide (i = n + v)) := by
  have h : repRow n u v = 2 ^ (n + v) ||| 2 ^ u := by
    have := Nat.two_pow_add_eq_or_of_lt (i := n + v) (b := 2 ^ u)
      (Nat.pow_lt_pow_right (by norm_num) (by omega)) 1
    rw [mul_one] at this
    rw [← this, repRow, add_comm]
  rw [h, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_comm]
  congr 1 <;> exact decide_eq_decide.mpr eq_comm

theorem repRow_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    (List.ofFn fun i : Fin (n + m) => (repRow n u v).testBit i) = oneEach u v := by
  have hu := u.2
  apply List.ext_getElem
  · simp [oneEach]
  · intro i h1 h2
    rw [List.getElem_ofFn, repRow_testBit hu]
    simp only [oneEach, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
    split_ifs with h
    · have hne : ¬ i = n + (v : ℕ) := by omega
      simp [Fin.ext_iff, hne]
    · have hne : ¬ i = (u : ℕ) := by omega
      have hiff : i = n + (v : ℕ) ↔ i - n = (v : ℕ) := by omega
      simp [Fin.ext_iff, hne, hiff]

def repRows (n m : ℕ) : List ℕ :=
  (List.finRange n).flatMap fun u => (List.finRange m).map fun v => repRow n u v

def gMask (n m M r : ℕ) : Bool := M.testBit (m * Nat.log2 (r % 2 ^ n) + Nat.log2 (r / 2 ^ n))

theorem gMask_row {n m : ℕ} (M : ℕ) (u : Fin n) (v : Fin m) :
    gMask n m M (repRow n u v) = M.testBit (m * u + v) := by
  have hlt : 2 ^ (u : ℕ) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) u.2
  have h1 : repRow n u v % 2 ^ n = 2 ^ (u : ℕ) := by
    rw [repRow, pow_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have h2 : repRow n u v / 2 ^ n = 2 ^ (v : ℕ) := by
    rw [repRow, pow_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  rw [gMask, h1, h2, Nat.log2_two_pow, Nat.log2_two_pow]

end PEqualNP.Outside.L_meta_61837.LRAT.Promise

namespace PEqualNP.Outside.L_meta_61837.LRAT.PromiseN
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_61837.LRAT
  PEqualNP.Outside.L_meta_61837.LRAT.LinkN PEqualNP.Represents
theorem promiseN_lower (n s : ℕ) (g : ℕ → Bool) (rows : List ℕ) (hrows : ∀ r ∈ rows, r < 2 ^ n)
    (hU : ¬ FormulaSat (enc2 n s g rows)) (C : Circuit) (hC : FanInTwo C)
    (hev : ∀ r ∈ rows, C.eval (List.ofFn fun i : Fin n => r.testBit i) = g r) :
    s + 1 ≤ C.size := by
  by_contra h
  have hv := valid_ofCirc n s g (· ∈ rows) C hC (by simp only [Circuit.size] at h; omega)
    (fun r hr => hev r hr)
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact hU ⟨val n s M, enc2_sat hrows hM hnf hlx⟩

end PEqualNP.Outside.L_meta_61837.LRAT.PromiseN

namespace PEqualNP.Outside.L_meta_61837

open PEqualNP.Outside.L_meta_61837.LRAT PEqualNP.Outside.L_meta_61837.LRAT.LinkN

def rows : List ℕ := [520,48,514,65,264,136,513,33,80,68,34,72,516,144,257,36,66,40,260,132,258,129,528,130,272]

def F : List (List ℕ) :=
  enc2 10 5 (PEqualNP.Outside.L_meta_61837.LRAT.Promise.gMask 5 5 4293632) rows

def fld (T wd i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight T (Nat.mul wd i)) (Nat.sub (Nat.shiftLeft 1 wd) 1)

def FB : ℕ := 0x3ff8001c0000000000000000000007fe000000000000000000000000008a000000000000000000000000008200000000000000000000000000fe00000000000000000000000001f000000040000000000000000007c00000000000000000000000003c000200000000000000000000038000400000000000000000000060000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff80008000000000000000000ff00000000000000000000003fc0009000000000000000000fe00044000000000000000007e000bc000000000000000007c0011600000000000000000f000004000000000000000038001ff000000000000000018000000000000000000000100020100200804040821120000000000000000000000000000000000000000023e0000000000000000000ff00000000000000000001f00000000000000000003e0000000000000000000f80000000000000000003c0000000000000000001c0000000000000800001800200000000000000020000040100808104224ffceffbffefff3ff007e0003fff6006004007bddedebcf7bb40007ffffffff80000009fdf1f80007ffffffffffffffffffe001ffffffffffffffff800ffffffffffffffff7fffcf3df3ce04081020408080040400202001030008106040810a143830ffc289c4a271389c4e48c39234e48d39234e271289c4a271389c4e271b81cde0713fbccfef2769cdfaff7e9fdfafb7ebe5f0517cbfdfeff7fff0c27430bf48e7179ff486ff77bf5feff7bbfdceed03bddeeff7fbfff86132910c02234199d8237e18df863f698dd86d32085cae57699fdfec01930044e229a857ec05ff80fee15fbd5eef74b100eef77bbddfeff680001d000203f044000e8001c400388006800088001be00260007a9d0a0001eec3aa00075008a000140002000054100a8601f4a0be8027fa40ff0214000e002500038005c000e0847080350214000ffff70003dffdc400ffff70013edbdc000e00140003a221d200e8fd70273fffdfef6804144120107902800104231007fe08001fffbd007ffef801fffa4227ffe3001e1080007910f421ffdbc427ffefff822000210002040000c00801be8000fff0803ffc400fff5013ffd8e00210003fe1e10fd12013ffdffe00050000140400500207d8e01ff8007fe101ffa007fe8c130000740f81ffbfa7feffc50001e8001200078000f0001a40034800bf00050003fc003c000bf120f0003ffb73d0007f010d4001e0000c0006a200f4801ec413d8047f8e0ffff88440dd00221036400b80179089d045e6e890017ffe67007fff97811fffe66207fff9f140ec4020003fc41fc21fffefe027fffbfffc08806ff002013e421c04cc0e88b7fc01c3fff4af0fffc7223fff4cfefffd338bfff0880fffdfbdbfff79f5fffdfff84405243ef00084001081144fb8101ffe1007ff8811ffe0327ff81c0e7600125f9ff0ffe5d77ff9ffc002c0000300a00cc0081bc003ff2b0ffc023ff6eeffd28a14080ffdbfbff0eeffdffffff

def fkG : ℕ → ℕ → ℕ → List ℕ := fun fuel =>
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ _ => [])
    (fun _ ih b c => Bool.rec (0 :: ih (Nat.shiftRight b 1) c)
      (Nat.add c 1 :: ih (Nat.shiftRight b 1) (Nat.add c 1)) (Nat.beq (Nat.land b 1) 1)) fuel

def fk : List ℕ := fkG 10923 FB 0

def LTN : ℕ := 0x92c63d0c92528a2dc186b1046861b810549b184d8c8e411255e9ae938faa6ba0929292ae082684125461492c7aedc28ced35a21047497b0822ce3e841261c7c59768a2da1869209026ea482509b100c37d56594796494b4dd40e3e925eea30b04138824482344948208b259d9562a411c0c3524e18824ea2f34d681a741270e38f0208c125314664516a4d88945ac4120390255f684118411892ee5199aad752ceea2f2867a88228f4309e981c7e2ad514d750cad28b78c3488252000872018e3c8d388dbe034e89c7c9c896e7ca208f27a65b850e4db8a679a718209800096e5cb9069565838fe3d0a34f5e1b0a7a175196abb7071e9150e6e5c0e401b7f0dc29720141289c88671e81c7b145c0e3e6e44282451c79a29cc00050415820902094a3ca535db7082195910744d6cb6f840004493851dd3936a19d918966a039c779373115a724a6b0e4c61a830da38f13932861b092ef55ee4331061a639066a4b1046c823ae7cb3d0b28cea2b2c494038f539129c99639054974145b1bf5071ec6e54104a9569ccbb465f24545c0006411934e424ba4e3c90d8469ff82094927d0d746a4b861a0e3e0d3d6720dc134cd3849b0b576eb501a09a461a486768c380824269c020891c780f42a9b0a4e4c4122e2a10412455ae32f960946493c69df35e1c8228ab1469ff0c37061bcab2d411b0c38871e238f555aab6fe5f95105621c7c8e3ec822e937669dfc41d49274517130cf1a7394658c74365dab4fe061aecb9d67b28c358e3dccf646e10bf1a0000c30ce34de24ddd3598ab4f663a1a6f8d394a6af8a65020a13d18acdc209126e313732a2fb8429433d128eea4bb663ab5e1861b6493438fb1e800f411056324a118680f41cab1061c934fe5cb94411f30d3186b0f408823b61bd3972cc3448238873a45a5861be30e120929e8494974c3c36a4337ea6198a7a024d6c2afb18e84dc1a8ac5186b8f420acdd6229b8ff21951188a8c4b8e404c3507a0a4b35272654696fcb07e58c5338f40cabd05667b8ffa19cf14cb8ac74563c61a038f32089924e49276619a411ea6b2935969b9055872ac7186f6c3bb65eeb3190d39892b74dc530f099738dc1b71feb90f2196b0d758ac45b7f4928c61aa495b251d93920a2fa51d6a92b5563aaed06ed43d23df902fd418018c13162991150938f0a8eed56d8abce55ea2af75876adf9c725f3f201f95304cb8a934562c72064941411d3561dc814e40b82624214e194d14e78a938c34461aa30d930ce186b4e3e27a013d019e814f4189b284e4528bb14d5cd3b87c07c00c21ceb14d7249f9251cd3827a07498328bb94d66acd5567630ed18774c45265ebb4ee5b952e5c373e1bd17de90304ca86b40c37471fe41152091924d8c35269bd34e39c77ce3d67a094d862723145daa3ae62a133591a8fed77a725e39ef9cf84f50e7e34c5a3a311c08261c7e924d49286494430cf9c7bcf4167a13411ba59ad3d20a3b35587aac455da2cba465eb36fa1c87ae4c272e14542a2a2d15898b4445a2a314d18a71c7b98694e3c671e538f39c7b4f41a7a0f3d08a08e52552a3ac51d7a92b14d64abd56221351f9b942f48e7e983f5021ad30d6c8834c5698209030cf249e9a714e3d28222411220899045092a84a34251a53950a3b25257b3dd5a78cd47b6a43b55e1ab0cdd9a6ed4b7e75e900f4867a43bd47e09270552842343398c34669bf34e19a74945dea32f52592af4559a0acd1566a2bb518a86cf5867aeb4eeda82ed4786abfb5dedb7b4dbdb6df4b70e1bf42dfb9722d396f1cb7ce5db73edbf1c60925054a82a9c212e194f0ce886b3c399a1ccf0e688a6b45a2e2d4d5db90002124dca2ae515928ad94574a2be516128b194594a2ce619b30d3986acd39e822d4119208f1255693684dc8a72453d229ea84f54a8d294966a4ca5265a9b2d56a0acce6221b2e5997e8d4796acbb5dfdb872dda171ffb90f9c87ee4bd725fb930dcb7ae5bf73dfbf4c60a97064b8329c32d21cd910688a64c542e2a1f15978b44c5a3e2d2f16a78c44462263117188f04148412c30da208f1c83904ac928a494f28ab145a0a2d2517330d09a72cd39a71f73d0da088d044a82274114a08a9045e8230411fa4aa926d2936a49b5a4dbd28d696694b37a6ca53952a32e525729b2956a2ab6d55e7ab3b55d9caecf576aabbb56662b333599b2ccf9669eb37159b9acddd66fcb38f59f8acfcd67eeb3ff5a072d3c569e6b4f75a7fad43d6de2b6f35b7badbfd6e1ec37661c1314d18a74c73a65cc32e9597b8cc566632b3595a78ed4166a3d36f71b7badc9a6e4e376e5c8b6e7bc73deb9f69e88ef44e7a8f3e009f006f80e7e51412160a8905458322c192a0ca508478425432a619d30d0586b6c39a61d09106c92735565ecbb7761f

def lt (i : ℕ) : ℕ := fld LTN 17 (Nat.sub 809 i)

def TB : ℕ := 0x2bb7365dbaacb8001c720e08290825904a482563905208ec5698411441218a8b08244822e411b55f64533956b8390328b739368929ae44a1046c539d565aab1420938e3e471fa411f51790e3ec104aa33a208c84120104d150f51e526ba471fe390155aa8e3c4a2e230e31c7a945ac10569ba81c79a4b1936229ad024a539008e3ce38f738f4a4bbdb7c2e43d34e2c625cc35e69c7495792504e3ea7a053d04a6c60f4167a0f73e59e8055dba71ed38f19e845b7f27a13497b1e80ca2d87a196e109a6fc9272493f34e7a7a64d37a71f1186c9a705b85230db249e92525c836411338f09c796198a493b38fbb4efc30d071eb720d0c35619e871ef3d03a59dc61ba104d34e6a6b44f41a69c334e49a72c208e41232092b910c822a61a151854565cc33692f74d85861bd270e9ba930ce8002461bee7bf55ee8c34ce3be30d730d3c128cc34630e1535db525cd3a70cac72211250cc356938655a7c54254776619f6e5cb932e0916a33300019a740e3e6dfa9249a986b619da61a969df26e65a7fe7a154f46a4ddcc34a9ad851e5b2f95f90269d15179861adc8149acd82b1c5a5d3620d40724a3b4f5a09a4000424a2924dd59ba516d4dc6a8c2df952cbb5663ab972ce3e492e96e5c0c33e1b08186e5199372a597ba7a1671ff90499b83704d31868b6fe1c97e9477519634f5df96304cb86c2c622c30d49e986fd4208dd25dca32d5768c5359b840dda9726daac71f8d3107504150412537169c99535d12521af0e966b65ceb92f609950ce64e45aacb1b8516dfd519db96f59738df9d6a0337068001082394d86a6c65391acbdc4d85292eda7fcdbe986ba80008e3e8ab1169fc80015562ae43f72dfaad75c896fd4182b12ad515db89676525d33d9545f4c37b61c93114db7c0fcb00413a08f18e86d487411d4214dc878a2fb55e8aafb5af0cf45f495730e4e006114cb4d7434f1de8bc208f61e1b902de91efd405b7fc339c30d238f4495bbd205f90030d26632c562d66fcf80f867a8822d9768f4475176a8bb9c80704a28429432a545def51e867624ba1a92ccbd76bbdc32b61ceb10748a648c35945d8abcf865a28ee9ab0e39043d0ba08ed569ce5ca8b44dd87c8240ab0f5667b1d09b7bb00318ac4b0f0a09150cc46221b4eede91cfc688262a9abd57b8c3b565d2bf4c62d1638f828ac9456ca2ba515f28b09458ca2ca516728b9ab3459acadc9d82a9435a62a16411628ab945a4f4309acb55a8ab371ea3f24e61048145c1475edda87c07441a220d238fa208d272614d5cc3bb663a4154d877504c4558eb2f919eb2dca06ecdc1248c350abd559a7ad039a772dc9b1c7824dd935b2ab6d6ecebd11a194e4118495b26e6186f4c45265eb37076108f0e744983a6e454694ab0e55ea3150d9ec8e3fc7a87bf1c20ca410461c7928eb94764ab10576830dddaefcdbe872613d13e1ace92a94a3b292b5599caed559b8b0dd5c986f4868243c151e311e92ab4963a92b1972ed4866ac3396f1cf94fca286b68c368a2de9aca51d62dc3db872e3fd73df3d201e93f0545865ac34121cce49424b3526ca54d64b6f361c1b3175a82ee3fe7a43bd83e2a4e412828b528eb559aab3776abcb7e81cb84e7c27e51c1216092706458674c39a620db168f0c368c3509298966e4e48a92b959a8dbdb722d3916dc994fd308329c35d21cdb65da186710491044693684a3427a45465ea3b35257aadb1666cb3ff5a7fb31659abad3f86a3fb7271f8cafd2986534359a2a2e411c38f3208954966a6b3576a31cdda770d3ba6ded37269b950fc637e543f8c6005304c78323c3416ab2c494f30d31a729044e936a49b5a6e414964abce55e830ed187a6d4786a3d351f9bb40f8037f14c32a22b1e38f638f1208a53d189e905676accf9972ccc576abfb92f1c97ce5be7a27415120a97064484234212a1ccd16a78c4b462987204411e49b72cccd67e2b3f359fbad3c569e6b4f7621bb14d597eacd6467ae351e5aafcf5027e38c192e109630d8186e1a7110456822d4118a4da528d2a32e56682bbb56662b3735b7bb10d58874c53765ccb31719ab8d3c669fdb5059a8f6d57b6bbfb6f71cbb4e7c373ed3d10df980fd258012c01060a8d0d6c8a874569e314e104c186f0e3f09270494b34e71c7a0f436822f411aa08fd255092aa4975a4dbd28d6946e4e54a7aa54994a6ac53652ad415dd8b38f5b78b0e098884cb98662c33dd1aaf0d5966bcb376e1bb72dfb87a41bd40dea0ef60e7e60bf9061d0b188a18700e3f872008233411ea4c1928d4946f4f45a7aa14696a4cb5a87b35d5aef2d77a6e50b7669bf38f4417a803d81df004fd237f1841212090d064a8331c218e20cd106c8a6bc54202094186c104710450927c494030cd18680c34469be34e01a718d39071ee3d031e820f4247a144117208c9046c82384b34259bd36509c9057672bb3d6dfcc3d2629db15098e68c736639db2e9197b2cd5766acb35d19eaccf576abd35de1b870dd9c6ed0b7e6dbf72e5c373de39ef5e880f5017a833d809f00efc647e943f88dfc8104e28271c198a10c50d68873444212210b14c88a67c539a2b1d15968b4745a5a311324cb9266c933e49a324d3926ac935e49b324db926ec937a49c324e39272c939e49d36dfc

def lget (xs : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ ih n => Bool.rec (ih (Nat.sub n 1)) a (Nat.beq n 0)) xs

def DUL : List ℕ := [0x1cd82609822649075dd775f3b75dd735c99240789bc6225473624e235e5795e5795f3d95c9924078194622547324ce235c992407819462254734d0e235f2ecb0d42adbc05a2c37d4d5ada61c0270a0c9, 0x194622547324ce235c90a6e9b1cc992407819462254734bce235c93264901e065188951cc93388d778de378c6278de3389e3265b11e065188951cdb46c4d79c339256707bdef7bc6526582ba18218982, 0x661630542d0b020595650f4320d9ce8382d6e0206e1b80d9b8024090542d0b02008c1f0f4320d82f4ac150b42c0812b4ac3d0c8360be9a1e29a1e2b3242b5ad0651ceb424e121887384a1235c9924078, 0x802307c3d0c8360bc15a7889158150b42c080bb2ec3d0c8360bee900036000f00542d0b02008cdc0f4320d82f0829c07ed80542d08c1f0f4360bf445482c549520f5520d82f7a8150b42c080236603d, 0x17ced1dd0020881034214001109810210690b7430002c00036bac2d0b02008c3d0c8360bc2f0b42cadc2d922b85382d0b18a08d8a6298a628201193e0542d0b02008c1f0f4320d82f0b48c024150b42c, 0x1cb74d5352040d085354d5f9040841a4fd5c0e57a970205705c1707e8845c08a458d558c822040d0851e47826040841a4b659901839665996604426210080ad420781e2088103421028110981021069, 0xaf9e401cc52245620881034210281109810210693058360d839658360d83211830e0c40fcf0208810342102811098102106983e1485021852bb851a180658701c02040d0865870026040841a732c20b3, 0xaf64a0364a09a73a0a8220682a81c4539ca2054350eb950c2650c841a6baaeaba1ec391186f208810342102811098102106941a3e2061e87a1e8788d0d48c26c822040d0840a04426040841a5e48b482, 0x2b9876c0b69f101434c632ccf218e315067150c63289f11c5d1986d170cb2b8183f85f3b4772b4c63289f11c5d1986d170cb2b881bb66920a72086bc046bc040841a6ee8f671a7e9fa7e9f1a700af6bd, 0x5f2bf2a4da0e0c40fc5a318ca27c47174661b45c32cae75348cd1d2810471996c686018c63196b025bcb372cb736cdb3289f9712a3f5af394f53d4ca6a4f13988a458d5380e03289f11c5d1986d170cb, 0x4651273cbe1ec3911840318ca27c47174661b45c32cae7dd066e9ba328ba0a88d0d48c284c63289f11c5d1986d170cb2ba109f61f8b4c687d0a0951319089158c63289f11c5d1986d170cb2b95b3057c, 0x1c87264128268fe17c4e1dd297f195651936484e7f18f6384ebbccabbd9933a4b6659992ef131af1808fc96dc196d14d25c671a4174e6b6e70a6e5b9953359d2dd32a744e5c42e54e46519465191b519, 0x491244912449124491e15815b3061549c9e368383103f3c09e90e3283e327555a5b1a1b8702620a42ccb78d1a345d2a3f4e55d5743c4e6228d50cd384e1e261db02d90183a0641c721a02b334330cc68, 0x77cce9aac2c0e6d86e023f2ae90a2f451d6799d3a4a308822eb75b64e52c710b953947901120c0302f8221ec390ed3e7b1eb7dd064ecba0a88d0d48c284f63da56886108fd230c10a094194908915924, 0x258b8260852948e2220882098c34002e1da280b176a172821725a172bca02c4962e098214a5238882bca02c4969d4982148e2bca02c4962e098214a5238882bca02c4962e098214a523888b02c09b9a8, 0x2f45e1e87f1f97d1087d18c5b182a1bcf0ed4753d4af4c3caf281e779cb8215e7bcaf2bc8af280b1258b8260852948e220af280b1258b8260852948e223542bca02c4962e098214a523888b0e16280b1, 0x1087d18c5b183551785b0fcd01787a1fc7e114421f46316c60748bd1f845b1045180bd70c5e1e87f62d8b62c7d3965f1787a1f4d58885e1e87f1fa22182c616cbd2f45e1e87f1f8451087d18c5b18140, 0x2505f4dd5e4a4611d4514dc3e0f06b1486a1eb5816c5e1fc601fc7e1e9ca0007f1f845a887da89853e05e1e87f1f8451087d18c5b1807a525251787a1fc7e114421f46316c60178bd3a05e1e87f1f845, 0xfcf018475144710f83c1ac521a89474aff686017a623c4c94669b3669c31446b771af395ea7706b229163556361875144710f83c1ac6a250b67428a838711a82b25cac2b0611d4511c43e0f06b1486a, 0x518903e0f1121eca8118ac18475144710f83c1ac521a89441a25a263e1d48d3088c284611d4511c43e0f06b1486a2528ba928b8b461320e1224ac18475144710f83c1ac521a894306d9c506a410e9, 0x13dab6c0b61f0761245733c6c0ad722d4b5154531347c1304a1d84915c4f268fe17d721dcb5154531f04c1287615c4fb7b5b33ac8b206ab7f5c3f209a1e3da1c94451d314452c56a31d5c42e54e72800, 0x8fc551d0251d04b2d456154531347c1304a1d84915c4f5815b304572a4da0e1720fc5514c7c130761245713e0b7520f5696c6844fc60a45bcb32dc4d1d9174a8fd39453414e6228001347c1304a1d849, 0x77cce15f5fb7e4f808fc13e428bd14905e074c4d126548e22e14d394b0b972876901122f8225c8392d4b5154531347c1304a1d84915c4f7adf7418ba0a88d3a8ea154531347c1304a1d84915c4f95610, 0x9425094000580c1001272a438b2aca003040015a00000290b3d940045cfdd9eaa000a33c4a3228d528f1bc6ef9789873acb6be6f90710733d73445113bcef06f6314128269734451100129a3b05b79a8, 0x6a97b00000001a833a8fb5afdaaad5aa6a8000fc0000000114001d6907640023095366000f7c68004480007422447623bcef001764180bb2c0b0a835b2eaab56a9b2c009540e94173095112265094250, 0x7d6d97d5f523db47c61647c3f6d270bfdd28227074ad8d430d7a73c23dc32ddda608b72dc8f7aaf585d1f394e56266f81d4f624d52aa5783b109d51f405014fd2e00d444f53f510aa4d17b00daa55534, 0x5f52b091d8a6a699a66a9aab38f6abaaeb5c02dcad292a4adbceaddc0612b9c03a19e78494eb9eda23c8f00dc75652d565c77329bab12f73403585a44bd617373e8b7335197f00d7f521466117f78ed9, 0x495496ca609f4bb6dc054c4e82ec24092e9932b637115454d037024456f6a72c483e80975f8a034572e3562d522cdafc4a5f6629d739fd889650908a9f2c66e0b634434015502f0d1541584aced01540, 0xa29d059966a2b0939cc731c9739ce7574c74013c3f95e4dd004009a4f2f7c1eeab1647bab03b1eebc4681d0a1393613d5a769222e629dba898a76f3fd01024310c3e1023e18543357d04d26c949494d2, 0xa2de431425320e1314c53210e60d5bc51f256df2964b4461043a4b42d1044621475359d69d4c11c05b25888d6cc4d5ab87474d56f669b34d535291704a9dc8d92a5c1fa478e66d5864791e6d649599b0, 0x77df39cb17b8a029c60980a09a1e718be62d1a4a782887824a9b254a8e6ca0943ae4066ee2450d434e539ab6611bcb22c8a81bc6f600b2879f7a262587a89bb09b591263089b26d26591e4792a4842be, 0x90e0b98e048120b96a4e721d58c64ecdb4b62237468db36e376a5d15a0f53d5d16a4a243d0552ce03810543d0d789ab6b10d435abc301c38d811b05415181070ad3b9285a4f92b4ad5a4eec5ae077df3, 0x8e2308e1195ba0a4656e796e3899cf73c4022c9d59c401009d4c1eca320c6e9baa330b29812358ea298a6360d687e2895a28c661f19014421561914c1d1087867757d7c5f277168f4588b01685a588f4, 0x68a700000068d3001380681a10606068910007206868001fcce01a06957be2f0be13a9bb5d66d9966760b934c9b5e8705c193e5b65eaed7a27719c6c29b97f9d67fac96e74a9d274, 0xe400000068000000040c00000004880079800000008800000000000f300000001210015c04c000ec000010b000f605d5755c0000000001240395755c00000de0009e06883000000000000000, 0x31e000000031d1b80801801c709c01005000440c4030080000000000000000000000000000000000378000000036b0000000000dc000dc400dbf690036a0036edb777ddb75dd000dcb6cdcc00, 0x260852948e22078258781e0851e08e220962e098214a5238882e098214a523888254852548e220851cc8e1cca52388823888222fe0c17300511000ef008015c80000802000000080200802de63900400, 0x1087d18c5b0547a1fc7e114421f46316c601fc2c0b02c0b02c16c2c1f8200802008020080451087d18c5b180421f46316c601f43d0f43d18c5b1805b180602bca02c4962e098214a523899280b125890, 0x1488220875144710f83c1ac8120481144710f83c1ac521a894084210f021084210843e0f06b1486a2503c1ac521a8111ac261a89404010252cd210942f45e1e87f1f8451087d18c5b1805e1e87f1f845, 0x670000000000000000000000000000000000000000000000000000000000000000000000120ac18475144710f83c1ac521a8942b0611d4511c43e0f06b1486a25082208511c43e0f06b, 0x19f67d9f67d9f67d9f67d9565595655956559565194651946519464d9364d9364d92649926499164591645906419063d8f6380000000060000000000000000000000000000b44000000000000, 0x64d926459063d8e678183748b318ca27c47174661b45c32cae470d42088103421b4e5209810210690542d0b02008c1f0f4320d82f388d74ce2c470ab0c1730c0efb5afdaaad5aa6a89ee6894e3c80200, 0x2643d264ab2642c080232403d24036240781e0781e07819465194651946218862188620f4950d8951cc361ccab0d893178e22bca02c4962e098214a52383003c0f0cc180d08f0d08f025363343303d94, 0xb4bd0b02c0b02c0b02c0b02c2b0000802008020080202b0611d4511c42308c23210232b01f0f81f07c1f2101f0003d2103d2b0611d4511c43e0f06b000320c8364c8bd1787a1fc7e114421f4630002d, 0x170cb2b882208822048111c5d1986d170cb2b82108421170212d4661b40a32cae1b41132cae0985c32cae040102b8842088103421024090981021069054150541505415054150542d0b42d0b42d0b42d, 0x6459063d8e67a7b9a2538f28fcbc0baa706a5603a5298a5a999feb1912976feb255293876e5ac2e6916467ba116f94ab5d96515a55dda0318ca27c47174661b45c32cae530fb078c63289f11c5d1986d, 0x194951cce22a83b301560cc008648025e003515da3a8e11cef0021a0c0adcc51112d665ecd73b425250001a43316123000fa1d184000a55448f6559464d926459063d8e6799fb52658a9096559464d92, 0x154242fcf9440d74fdf60909a4b8369980aa402f07d320bc0037d1c1dcfb03484029233a8354cc320d034ca56b2408f0541f1a4822040d0842604024028111805f5c532546a51880046c931889924078, 0x7b40e0511d0b9c55e737248cc288a33c81c06c5010cdd160ff030700682f000344cafa420a622d554d0aa47c8200105414ae0ccaecc0691de3a2406254478194951cce22b91fc88090548d7602f3d819, 0x7d00f0380e06615504de3789e0a4830a632862337656a8156ad3b68d3e3421ca721d7530cd330d3828c41106063ac912440f06c6806c0f10c4e10e7e4e953abd6d65d8c6f61c6d8f7688130757a02c12, 0x11c5713c4c1287615c4f364661986d1b46d1245713e8da368454ce4392c2b32cca0d7e40d03a158c4892279a787c1f088229d362951cf33ccc0671214855c04c130edfb5d90b42cf602c0b05e217d2c1, 0x2f586189511966f2594f23cd93f83322c0f160301a8305cd113bd113bd113bcef061722d45514c4d1f04c128761245713d722d45514c4d1f04c128761245713cb5154531347c1304a1d84915c4f1f076, 0x4d9084a08c0802c5241f6c932261a422cbe059131dd1035d34000c71807d18c5e0b45857c2f027245ac0f3365c3940024e3a4b63a1dc540c1366b818078003fce048d0f320cd3448f09132345892f4ab, 0x225512a91f56034428622d08f865511cc787fc90be91f4fea5518c55fd2e440934f9517a4738ad2e4b4353e9de2ac090d82300015098210400d028110902c0b42008c3d0c800090ab0d15d1846a1d4d4, 0x4f9423e4d421082204c23151308a6718c7a0d87d0bcc51e4153443421477c8d1f554ab2f434240fa2ae3a054000d0bd4c40f4b91f24c512f88f0f06a1d4941843e1ac1e1dc1a1de3a266a63884644c33, 0x114b31085b2cc5b70863ca02372c6016c0007cab0b5de2f4894fc8c4282b534a94bc97168d9190ab3241641cfdb3c248adff47c184408f33c77554aa75058560d919c1d27459480000694c234004832a, 0x4426470841446a218001846b8ecdf204696763b1c4522b11c0006547caf2a8a03d80f47cd546c908e8aa3b0dd0ac8b374ca32c671648615aa624c23355710d08434489674a8560243a8b02a4ab6b420, 0x2acfd310381508b4a43a063203ff2d38c0f2ff2b53067268bf4c89853c2b092fc0b51f68018000e309c343eddd1a0ac078344a4a14ec1b3605f36065001ae218000242db3c658588d1ec0001c00944b2, 0x3340f22d5641d2322c4803c8b800cfb34fb08caa23ddd4413f4c82612021028c8320103210703c380e11c190cf4706c024e33580f0bd717093055d4d0d8ab7786938448b342f078d9224bc224560bca1, 0x28d90dc8f4414e5451058d51441845448c5451058d514420e5451070c905080c000370691306837364375301a440aa0dccd4946412c1a5301a190247d8a11191b23ca6102d12fc2b0301a5314c12df6, 0xc41bc1d531292a951440fa2a929440aa31000b3db16bc95068ec03e198002a00099a9ace2c51006899479631e2ce2a92922d1009416240561e0b1275298013e699105453e479634d4aa3d90f8025c, 0x4a41a01c4b0ad5a068356b416729de7086f17d270ac070cc1a0bc150db270921903c598686f4fa19509a04a41f5080d37d000d000310264f8ed37c1a1584b03e19164ec0693e0591023d293d93e6d1b1, 0x18dae3fc64298461901a19c1a058bf698460684b059072fc164804001c180e8fa778ab0e036708ab0c8354c8367084b0d9c2bf100091320d434231ad4c9c20d85f6b53201d3212c1a568469e63b2088c, 0x881e170e701c2b3b0ff2fc395cc7b480071d04b2fc2b0e4bf100350e84b1ec33068331ecfaa41c2400191ed8d709de0c91e0d4244cad2400240ac35365233e83a5718d4c8342dce706a1a2984b36473, 0x30d9480330683701c3906859364074814c2fc5901c3a48007164ff12d570acbf558641b4a801c2b1001e12e19059200ac3a8b0bf16835480c4a9e902ac59480c5284ab708df08400078ab77978226fb, 0x23411000bf0cce7164860ae6431129158fa3b60d72c9f708fa2ac000fca11dc11100fa118222a8770cc6701d4c0588619cbf0cc670cc4b698d919d20218bf2a41a5301a6801622c722fcf01ec8638d29, 0x2fc1a05a1a01c5403c1a0e92749c4b39cbf27c6d07942164e7068bf058bf164bf39ccd6981e0cc1a164ff000720cc6739cc419c334404b3741a31e6412e641b00c0e4679907b0444b3fc8b1188d3fd4c, 0x3ec7b4281037c0d046513ed0a158fb7242f710001bcbe0cc5637c0d67456118ba39e510ac071e4070ac1a01c8d0580f2fd281648b0694c00219000160ae013e98d686790cd2701c1a031a61ec3901da6, 0x6b41f001320dc7719e5c3b8df3e85619c80045ff26400b3aa52d10012caa3b9a612cdf12c89164fb0ac563ec33119201ec10868df0cc560440d0d00063651428581ed0a0ac4b1581037c39158fb42856, 0x9e880429780e44b37d7809811029c9120391ec8069c562fcd9068d637c56440c6285ff440c612c807fd1f318a11ddff23c46068565cca137ce92001a150721010a16480164004806737c4b2008617cbd, 0x4719d098612086a57461148750295d1ac0d350d4028100440d0851c098110f03e25c270010a5e0483c04b0686703cdf5e0a8148be120ba084225e0ba3151f3682611826350802e83712c5937c111de51, 0xd55c0acfa37c385c4240001f7083817d8d0d45f2001308e90092790e03217c9a2a0d919c4b19c590686737d78a446920048470d41586114475204ac43b1f000511c4c71c4101483c034511ac3e08469, 0x2742b37d5c0ac0c0dc5907a645e0894418640077250c861848000371602b1203337cfa0d08012c1037d86400c947c7719c482008669c3737c611ed9d23c934012937d0020048160483ea904c9c22aefb, 0x6b4820005f07dad114e60984b2180d674fb9e8800cc2b2fc330404607dc412c1e0d0700d4ba0cc8d0281711848530330d035118fd12c33064463e8df0894c37c33000380ac8012c9d37d4c274332744b, 0x3e856500772a8004ca5e6b82b119ae0ac80120ed159423640d6b80a28456b4c0a0018d2a011034563503c0f800218464a4115e0263500a948a8219c908a1a00178350000d8320d0863682b5c4383e81f, 0x6b445346a71210711907364bf4201e2de9119cab158462fcdf15880420670acbf5c4fa2dc462244019d0837d713e8774a4b307dad0e040089713e89b6b4fa77836000f4774b00ad0e508df0a9ae0242b, 0x6b8fb2dc2624c100280d0002b5e022a44ac2dc80944b23d08049c670e067118ab15880190d4080673c02b2acdc3ecfa3ed8d6b409159272ac150d82f4102d3e98d19c56530fb2ad8d1585663438724f0, 0x24fb2fc9e0d080100ba3e82b2e80d6359d3517815a7a4282222c4802400636643489e1584b3e8972e8473ec4b608670dcfa634fb0ac672fc463e98d158fb08cbf364bf19cab0d85619cfa634bf3ec64, 0x49c592e9ae49c861183a0deca22dae119ae944563682b0d0da120fb0ac463ec377742b164fa028fa3ecd92e90a084482c8728b10a2e86736422224673ecd9508463e80a158fb3b04837e1a024fb3b067, 0x2007003c372dcd43682b118c4030592fc1a0acfa118fa0884b634a8088703e85f1187b3e8bd1182a2f532068352001a0ac1a1202b2fc80030590ac223a83906880118590ac2244cdf3a83907127200bf, 0x302212cdc000b4084460884b0d4d42d0221182212cfa2d0fa6b4002f4d42d0bf22c8003cbf3e8152ac213e8460a0480ac592001a1c03526c4b024800d44b030383b41a2001a0e47b0ac0f12c801187b, 0x3642b2fca437c9a068bf118fb0e4bf2e8463fc6725c1a22d4c2fc221190801c6e02006444ef004161640f2ac11774860304b5304603c862000f22c861ec4b3b40a0304b3650a274fa12c0c2fc4b3642b, 0x4ed71000bf2e83a1640f218bf0e8d92fc350e8d92001a1210a120ba0e4373ecb70e80f0e02b118863ed1c37d4c5e0460e0df5e010725783f8ad674bf0690a2fcdf1190a3ed0a118350e8fb3b0bf12c46, 0xdc3a20035119ad0e8fa62cbb0e0bd0d14d5482b2fcd81198d0be240d42b3e8bf12cff000351203a19c5f2ac2b2243f71235228b317cbf12cbf0e44619cbf12cdd4ec352fd0a0e8bf118bf3604844c8b, 0x1ec7719c5e2004b49c673e97212c353e8ab0fc930784b364403e8a128438374400780c0fd4d12c0d6342c000350403a19c100d4fa53502c9b253c00d4284b19c260e14d1203a19d2319c3512c8b48c67, 0x34d95c4a64a62b2344b5c435150385c47b024001344f15c5514c4a00076118a10c89f1583519c7b12d710d5710e0800d437098671ecab168d912dcb408d22cc4915838130402d4ab15838090002ac7f, 0x2b3e8471718d1909b0453249c670d4c849cb549c670e0670e00f0dc6722c3f09c0f0687206086080ab4c9784a4ab4c8461203a365783e8b71ec6d0e0463e8ec19c355e0fa118a119cb73684819d26, 0x12cd40280f0dc0d36411b41490d0f012c67158a96b800119ae25c643c0dd078480e8370ac465e0d903c3736440000670acc537438118ec171711ec2b2fcdd59c4b0980f0dcddc85714c82b3e8ab4c811, 0x100ea098640712c074220482a0502506cc004c3b02c1703819030340340f0ccdd19c0901005365f62d45514c4d1f04c128761245713c000e957364bf5e2d03684b1580f118bfb40fa3c0340e1ae36856, 0x1c09455a0460511b612a5d520e31b2821041a149cc76342d0f4360bc5a25c32560bd08c383502c081421ec8d44ce3]

def du (x : ℕ) : ℕ := fld TB 17 (Nat.sub 889 (fld (lget DUL (Nat.div x 64)) 10 (Nat.mod x 64)))

def SYK : ℕ := 0x9709ac135a06b4cd800003358e6b28d6f9ae236066c91240a496496292dd26024c94ae295d12c4a58c4b4296919533d20002626404e789f313f22868c049ac435ac6b94d95247e4900920d243a490493e929527b24f949fe9409282a50e4a34947529925594ab8957d2bd258f4b6c9b294c12ae159fabafd7d932a369d8dcc9ca13b287a46f4b1e9abe2b000000140030014002c00880f602a605940f301ea85190a4415542c706810d081d403b587a70fd223ac4788912124224e449f895d12c026484cb0998133e28505190a7a181e30486450cba1f443e9481d907420ec42b485790e621d05154a6094c429c45688b2096772d365a90b6416d12eaa5d60bb817732f945f34c06183f30a861a4c481892312c6b34d8d9b1e3f4e8a31162a34f47108e81244a4924930926525124a7496692d126124cb49a4944529325294a5e94c529aa55b4ad095dd2c8a5984b4e96a52f4a5fe4c8c992532f26674cd499b533826734cec99e533e267f4d04a02140728d75370a6e977c2f4f5f70bf8985734ee69f0d47db573bf4789cf4be07040e681d303bc00080020008001c00400100022005c00f802000460094013004b009c015c02d005d00c0018c033013202ac07800f782d305ee0c0018c031b078c0f241e783d209b41458298855e0ad416442ca05970b3416742d4064e0cc01998334866c0d261a5834c06990d381a7836786de0dc21bc038407140eb81db83b887ad0f5e1ec03eb87e00fd61fbc3fc08101026206440e0828105420ac417083111ca23cc483090f1228247849b09421290252c4a8895a12c426284cc89c9139627b44fd8a02141c284050e0a26147029645328aa715542ab455b0ab915782afc5610ac516aa2d785c88c1e192c330c6720ced1a0a34386c48d8c1b2436546cf0da11b4836987110e431cb6399073b0e781cf239ec7578eca1da63ba07750eeb1dda3dd47bb8f841f0e3e7c7d20fa71fb03f6c7ee8ffc1ffc40d481c103d20e041dc83c90b021c043a496192db271e4e549e893d7287a5148a2c14612994537ca7294e729d053b8a8015032a0c5430a9095242a4c54a8ac395902b245658acf95a82b545760b1f16432c88591cb2496622cca59b8b4c169e2d405af0b5f16bf2d8a5b2cb66974c2eb45d84bbc977b2f105e80bd197a92f705eecc07181230286084c15182c305a60d8c20985730c0618cc32988131086218c46991136246c54d999b393ab07578eb09d643ad475b4eb81f643f3682c90ffa20544108839117a2c745ba8cc51aaa3a347be8f95203240f48429211242a48a494292ad25b24b9498c9391276a4f349ea93f127f25014a08942128525174a4094b12b125654ad695e52be25924b3696992d525b04b6696e52dfa5dd4bc097b1300a64c4c9e994932aa6584cb69985342a6d04db89b8937227364e709d2d3b927b74fb69f853f2280b5020a075432a87d50fea4114e029dc5412aa11579aaf555feacf95df2c315beaba01792af51606cc0e185bb0d2620ac45d8f6322564a4cb3da3d347c69e4d3d5aa7b5586e16e3c5d1c3dec7ed8fdbe05240e383640030006800f0024005400f0021004800cc01c8042008a014402a007b01b004a4096012f026a04e00a08147029405340a9815c02e205e80df81c2039007680f181e903e207e0103821c045008d0127826a05280a5c14d02ac055e0b0416182c4059a0b5816c82f105e80bf41860312062a0c90193832a065a0ccc1cb039907380e7c1d103a807560eb81d883b4076c0f001e183d107b00f6c1ef03e107c60f901f303ed0816105c20e842908c4133826884d409ac137427304e809d2144028985180a38147c29285280a5614cc2a4854c0a9e15442a9055b0ac215902b385690ae016202c585a00b4616982d485ab0b5e198c334066f0cea19e033d867e0d0e1a2834686900d361a7c35286ae0d681af436d86e40dec1be437e06ff0e141c4438d07680eda1dc03b987740f061e483cc079b0f521ea83d907b60fa81fb03f887f20fe8201040f882d106020cc41a083a10aa216c447089a116a23b4477090912162430493893c12a625504b90975132626944e189c5139827444e909d813ea27f050b0a1d145828f854a8aa415602acc5700af2165c2d845b20b6716e02dd85bf8b82170a2e205cd0ba317d02fdc5fd0c001806301860c0c1b184230906300c991938327c6528cc0198c33246660ccf19a2334866a0cdb19e033d867d8d111a3a34806910d741aee35e86be0d801b0636186c78d981b3636806d18e011c5c39007210e451c9e394872a8e5e1cce39a87368e721ce63a5c74e8ea01d463a987588eb21d683b887738f451ede3dc47b90f741f323e847dd0fd51fce3fa87f60ff620164074813102f206e40e8820904720924128826905020ac416482f906220ca41b885390a92154431486e10e221d643ec89d116d22f2483c9199254258c4b3096712d225aa4b7897212e726044c14984130b26d64e189c4938c27304e6c9d393aa275a4ec09d993bc278a4f389ea13da27ba50d0a1d143f28805118a24144c28b65178a30147628f85214a4a1497294c531ca6494d929d65420a8495152a3c549ca9e15842b125628ac6159b2b385690ad595ad2b745700ae795d22baa5768af695f92bf657f0aff16022c6a58dcb2316562cb85990b33966b2ce05a3cb4896922d285b04b6716e92e805d3cba917572eb65d9cbb497722eea5dd8bbc178b2f2e5e68bce97a52f565f04be397cc2f9e5f4cbea97e53000600cc0318083016603cc0f1823306660ecc2b185930ba61d4c3c188331146260c4e18a5315062b8c5898b431c263e4c7e190e334e6c08d829b0c36306cb4da71b5136a87020e059c1438467098e479d103aaa756ceb39d733af875fcec11d883b167650f799ef53e887d28fa81f533eb27d88fb29f683f0c7e48fcc209a413a82d505c20d041a6835907420eb41dc840d0832109423684850dba2024422885d11aa25045308a6d14f22a145488a9d15522ad45608acd161231c463c8cdd19d233d46808d191a4a34c46d48db51b9a37c4734900d206243948b491e123fa4864910922d24624934936929125724b2497a930526524cf49b69375270a4ef4a0e942d291a5254a8895292a6a5674b3c96f12e725d04bf69991363a6d24e309c6d39ca75d4ebe9d8d3f527f64ff29ff13ffa83250cca19d43428b65218a44148b2979537ca6fd4e6a9e853dca7d1507aa305472aaad56b2ade562eacb159aab83572aae615de2bcb579cb0416092c3359b2b3b96782d575b80b7cd702ae2f5c6aba097732f0a5e62bd257c12faf5fa0bfa9828b05d60bec33189db13d634ec6fd94132be6580cb359a5b38167d4d20da6134c469ded3eda80b5046a14d435a9bb5396abcd581ab6b58e6c7edcbdb9db79570b0e22dc7bb96972eae82dd163a537506ea15d74bb077980f499e94bd477b1ef7e1f203e647f62ff6e020c044809b022607ac10782e106d60f8c2390014003800e001d005a00c001a8036007800fc024005300be020404980f00240048c093013b028805240a8015902e607040e281c70394072c0e701d103a8075c0f101e603dc07c80fa81fb04080878117026104e60a7415002a9058c0b1c16802dc05c80bac17702f306060c1818a0317063c0c841a2835a06c00e101d203b707740f5c1f483ea08321080215842c085e10ec223844a08c81194237047008f4129c26804d709d813b827a85010a3c1484293852e0a6014dc29c853a0aa815602ad056c0ae416082cb059f0b4e16c42e085c70ba017642f705f70cca19ac33706950dba1b9c38107160e2e1d483b507800f181e3c3ca879e0f421eb03dc07cb0fa21f683ee880a101a20584110825109e216043e08f412062420487092a128225704af896312d825d04bd898c134e26a04e309c8139c27bc4f809f613fe28205058a11147429405298a6b15002a085460a8f153c2a8457a8af815f62c405928b2b16982d3c5a90b6d16e62de45be0b8b171c2e505cb8b9d17402e985f88bf417fa2ffc6048c0c182a308c6130c3c1908321c6468c90192632886520ca7195032d065e8cbf19a0335466c0cf319f233fc6810d081a28345c68d0d1f1a7635046ab0d5c1adc35c46bb0d791afa36746d38db61ba837686ee0ddd1bde380c70f8e341c6e38e871e8e3f1cb039807308e701cea3a447548eab1d583ab87608ec41d9a3b4076b0ed91db83b7c7720ee51ddc3c0c7848f211e663d507b48f961f683edc7de0fbd1fb43f907fc0ff92010403480a101620624110834106a20e241d4844908c211e425484c109e2142429085310ae216442cc85e10bf2190433886890d421ae436887190ec21f043f487f1119223844a08971140228445ec8f2925625744af096792d425b04b98986932926644ce09a0934d26c44dd09c4138e273a4ed89df13dc27be4f98a1b143c28845138a2a145728f25220a4c94a929765330a6694d329b653d0a8295182a7e5514aa4154e2aa255b0abd95932b305664ad095b72b8c575caf215e62bce57a4af515f02c08585cb0e961f2c765900b2516742cec59e4b5096a62d605b08b6216ca2da65b50b6d16e62de45c1cb8b17282e9c5d50bae97632ed45db0bbe177e2f0a5e34bd317b22f6a5ef8be197c92fb85fdcc089827305e60d4c1c1839309c61acc4398893118627cc5598b3317a6348c6a98e4326464d0cd51a2b35b86c18d979b3536766cfcdb01b84372c6eb8df69bf037f27038e089c4a38a6726ce5c9ce039d27428e899ef03de47c08f829f1a3e3a7cb0f9f1f473e9a7d58fae1f5f3ece7dacfc41f8c3f1c7e54feb9fdd3fc67f98ff41ff23ff68005008201f406e823906ca0f1421884790922133427885210a5a17b433e86f50e321c943f887f910a221a443a88a511da26544d08a3d14922e345d48bb119a234346ec8de51bfa382470a8e391caa3ac47828f651ed23f147fa903921e245d48bc9209248a497495a92c125c24cc49a8936127324f44a00945128ca5384a8c951d2a825524aa695b92bb257d4b2097092ea25e64bfa9ab135926bb4d7c9b7d378a7004e069c4938ea72d4ea29df93cfa7c34f8c9f253e627cf4fa29f793f827f350fca291459a8bf5184a311468a8d351f6a3f9485290b5238a47548f29315274a5254b3a97052f6a6394d6a9c753a6a7814feaa065416a87150eaa215446a8cd51daa3c54fcaa895572aba55d4abad5782b085614ac6558eab2f5676ae255c62baa577aaf415f02be157ccafa15f4abeb57e4afe1606ac2e58e0b2e1684ad1b5a7eb5156b92db45bbcb7bd703ae315c76b8f9720ae7a5d0cba6175b2ecb5deabca17952f2b5e5cbcc9799af4b5eb0bee97f42fed5fdcc09d814b03f60bcc1b184530b961a8c36d86f30e76278c5418a931866310c6618fdb23d6492ca11942b2ce65accb65986330e6706ce359d8b3ba6780cf499f6344d689ed159a3db49d698ad321a64b4dd69bed41da94352b6a62d4d1aa035436a98d5bdab9b5766af2d605ad7b5c76c5ad8d9b20b6456e28dc75b9337416eb0dd65bae375e6ec4dde9bcbb7dd6fc6e0a1c1bb85b70c8e215c46b8cd72a8e6c5d073a11745ee8c1d2aba687548ec05e07bc6c78def3cde993d387aa6f555eb9bd747b5af835f7ebf067e36fdd5fce3fa27f68ff25ff24008804700e201f40478095021a04940c2818b042a08b411c825106520fa423c84c1098e13f4281858d0b261660019003600bc01d80410088011c02b005900fc0210043808d011e024004b009f014a02b805d00e101f804440940134028605540ba017702fa06000c78195038807340ee81e503fa07f8112822b047a0900121825e04c809fc15082a205640b2416702cf05a40b7816f82e205ca0bb417a82f805f20be8190032306600cd419f834206a80d741b3039e074a0ea81da83b907780f381f003e707fe1008208841a0838108c21f044d08a0116422e046808e811d82448498095a12d825e04c809c613ac27f05070a1414d029b05400a86155c2ae856d0af216642cf05ac0b5c17102e685df0bca186030d86360c8a192c32806510ca8195c32d06710d561ac436c06e30dd21bcc38287070e261c6438e07290e581cd439c073b0eec1de83c487a40f621ee43e707d30fc61f983f507fa1002200c414884010862124426085110bc21c04398879112222a44578904120a244448a894e12c225b84b7897e130226884e509da13b627744f089e313c827d04ff0a13142e286c5118a29147629105230a471494294852a8a5614b8297c5368a6e14fa2a4854c0a9b15902bb05778b0716142c345890b1616682cdc59e8b43168c2d205a48b5816b62ee05dd8bbe17b82f7c5f28beb17dc30086110c27185a30cc6240c5418dc31bc6518cb719c2339c6750cf719f0342c68f0d381a9435346ac8d5f1ac435a06b58d731b3e36e06dc8dc81bae377c6f30df11bea37ec6fe8e131c5038ac7188e3c1c7c398c7388e8b1d1c3a5074d0ec71e5a3d8c7bd8f7e1f023e287c80f931f403f307f30ff01fe63fd4802901120e641e083e9083210c424884d90b62172432c87510ef21ea44108851113222c446c891113022b645a88b811732352471c8f392112430492095e92c025844b2096492d125c04b9497512f326084c5098e932226584cd099d135026be4d909b3936826dc4dc09b893b9277e4f209e813e927d84fbca15944f28a25168a33947028e451e0a41148e29225258a4d149c296a5320a6814dc29e253dca90152c2a7c551caa8155a2ac655bcabe95812b0c5678ada15c22b865724ae615db2bbc57ccafb15f82c0a5850b0b16202c4c58bcb1916532cbe59a0b35166d2d065a18b4616952d3a5a8cb5b16c02d8e5b40b6b96dd2dc65be0b7d97092e145c34b8817192e5c5cf4ba117432eb25d90bb6976f2ee85e08bc897932f505ebcbdb97bd2f885f38be817df2fce5facbf697f12fe85fe4bfe980730146060c10183c30966168c2e185f30c461bcc489895314e62e8c6498cc319e63ecc7f19103226645cc94992b325864f8ca0194432ac6648cd819bf33906c80d909b4536966d8cdb31b8737146e34dc81b93373e6ee8dea9be437d46fccdfb1c1738347074e101c5938c47190e329c6b38dc71d0e449c8c39247254e4c1c9e39427290e539caa39a87374e719ce639d87410e839d0d3a2c7464f789ef43e107c38f8a1f173e407c8cf931f2e3e6a7ce0f9d9f403ec67db8fb89f743eee7e24fc59f913f287f38fe81fd13fa67f80ff49fec40148065033a0884116827104fa0ac416882dd05d20ca41c483d1087a127426084d909c2139427684fd0a0a14242b485750bc217a432686590cca19c434486950dd21c0438687310e7a1d243aa8761111a22c446488e111f22414488891d125224d44a68989135a26e458c8b3916822e545e48be117ca2fa46268c55199a37046ea8e611ce23a947568f411eb23f2483690e9224244e48a4915122fa46148de91c123b2495494c92b125fa4c849a29369271a4e749e095592ad25614ae695e12bfa5804b0696192ca25954b4696a12d6a5be4b88972d2eba5da4bc697a12f7a6044c0e9a2d34726914d349a8d354a6af4d6a9b0536226c94d989b9537426f74df69c5138e27274e509cad39827374e7a9d993b4277b4f149e413eca81f5048a0f9420a842508ea16542fa86050c2a1ad438a883510aa281450a8b05190a3654812928526aa5794c4298b531aa65d4cca9a35352a6bd4e2a9ca5396a7654efa9fa5436a999537aa715562aad15692af4560aaca559bab3c5682ad4d5d0abab5758aeb55ebabe257e8afed6182c3d587eb2b966b2cdb59deb3c5679ad595ac6b7096e32dc75bdab7d16ffae145cc4ba05743ae885d12ba3d7642ed75dc0bcb1796af305e80bd097a32f4a5eaebd857b22f705ee4be117c5afd35fc8bfad7fa300c6042c0dd822b04760b4c1b5839307e6144c2f5866b0ce6240c5058ba317d6300c6098c6318e6334c81d92a325564e0ca45954b2b2656acbb997eb306669acdf99bfb3806704cf259e5b3ed67eed055a23b45868c4d195a4934986936d271a6534d169dad3fda8335166a30d465a8e351e6a5cd4f5aa935556ab6d585ab7357f6b58d705ae835d26bb8d86db1536546cc0da35b58b6ba6db6db79b8b37296e84dd59bc037a16f54df09be737da6fc0df99bf4b7ec6fdcdfedc0238347086e209c46389771a0e34dc7cb8fa7242e515caab95672c0e589cb1b96b72e4e689cd5b9cc7424e899d20ba5c74dcea25d59bb0f7632ecadd96bb317680ed25daabb7c76feee15de53bed77f4f415e9f3d407ad6f5b9ec4bd9b7b60f6e5ede3dbf7b84fa21f48be937d82fb89f9fbf667ef6fe5dfd23fba7fceffaa007402680db027a06a416c82ff06160e9c1df83d1086e10f425d84cd0b0e1708009003400a00190038007c0128026004d00b8019003c008001060224045008c013202a005580b0016802dc06000c6019203a807600f201e603d007b00f901fc03fc0810105020e043808b8122024e04cc0a3015202ca05ac0b7017c030606180c881920330069c0d501b0036c070c0e801d603b2077c0f081e403ce07a00f681f703f4080010082090414083410f8222044808a81168236046e08e411d02420492095412c025f04c0098c133826c04f209f0140828805160a3414c029905460a9415382ae05680ad815c02be058a0b2016882d505ae0b6016e82e105d00bf01840309061c0c6818e8328065e0cc419a0339068e0d441af836906d80dbc1b9037506f00dec1bf038107100e4c1d083a6074e0eb41d983bd07900f281e583f007e40fd81fc8408081c104c20a0416083010882130431086410d4220844f08a6115822f846b08e211dc23c847c0900120c246048f0924125424b849a0936127825084a4094c12a425c84bf0984132c26984d909b8137c27004e709de13c427c04fb0a08143428905150a2e14b429c053d0aa615642ae05680ae615d82c805930b5416e02e505d60bd617c02f885f90bf4180c309061e0c6018f831f86420c90197434a06970d341a8435206ad0d661b0036186c60d921b3036906d50db41bb437786f80dfc1c04384870b0e1c1c4038e871f0e461cbc399073e0e941d343a987560eb21d883b2876f0f221e5c3d587bc0f7e1f203ec87df0fdc1fcc403880c105820bc4190836106e2108423084b10ae218443a88881128225845008a3116422ec45f08c411c4239047388ea11e0240048b8924129a25f44c0098d132e26844d589ae136226dc4dd09bd138027404e989d413bc279c4f509fa140a283c50a8a19145c29245340a7414ec2a245458abe158e2b4456b8ada15c62b985748afa16502ce85a00b75170c2ec85da8bc017822f105e38bca17ac2f645f10bea17da2fc06128c36187230f46208c4518a231686308c6218c631a46358c6c18e431d463d8c7e1924325464d8ca6196232e46610cc719c633a46760cf51a12343468b0d181a3834a86960d2f1a6034c869d0d531ac835946c58d8e1b3436706d68db01b6436f06df8dc21b8a372c6e70dd11ba637646f00de91bd837c86fc0e041c1438947168e3b1c8c39687348e6b1cde39e873e0e821d103a287498e961d383a7c7568eb81d763b3c7690ed51db63b8c7730ee91de83bdc77d0f051e183c3c78a8f171e363c787900f391e783cfc7a10f4b1e9c3d5c7ad0f5d1ed63db07b98f781f1a3e687d18fa61f503ed87eb8fd91fbc3f847f48fed1ff63ffc805100e2072417084010a5216242e085d90c221b6437c87290e721e244308869124224a44ac89b914622a445608af116122c645d88bc117a231046388d191bb23c447988f8920c241c484890a92172434486c9171234246a48e4927925124c649bc94b12a525564b1c96812da25d24bb497b12ff26024c1c987131026224c5898b932026464cbc9989335266e4d849b2936d26e64df49c1938b27244e509cd13a927584ebc9da93bb278e4f789f013e327f65010a0394102832507ca129428286e510ca23944928a6518ca32146a28da51fca40948729165240a49949d294652b0a5b94b8297c532ca6914de29c25390a7794f32a04541ca86951a2a465494a9595332a6c54e4aaa155d2ae455d4abc157e2b06562cad495ae2b6056f4ae415d12bc05784af615ff2c165838b08161a2c5058e0b1e96482c985954b3196712cea59e8b4016852d345a70b5396a92d665ae0b6616cf2da45b7cb7596ec2dde5bd0b7a96fa2e025c10b87971c2e4a5ca8b9817312e685cfcba317482e925d4cbb117682ee25de8bbf978e2f325e7cbdd17c02f905f2cbf117e82fd45fb0bf717ff3026606cc12183a307c6100c21184530906134c28985530b06190c35186c30f461ecc3e987e31006238c47989331426288c5518b2317862fcc6898d431ae6360c7318ea31e063ccc7b18ff320a641cc85990d32406488c919927325c64ccc9c193932906540ca9195332b865a0cd499ad33826708cf01b0d361c6c3cd889b30366c6cf0da11b4836b46d74db11b6936d66db0db91b7536f06decdbf1b8137186e54dcc9b9c374a6ec0dd89bb4376e6ef4de01bc237866f30de71bcf37a46f50deb9bd837b26f6cdee9bde37c06f84df39bfb38047010e029c1c384a70a0e179c35387070ece209c4438987134e2a9c5638b8717ce339c6838e271cce3b9c7a38fa7200e419c86395a72b8e579cb0397072f0e611cc4398a731ce659cce39a07344e6b9cda39de73c8e7a9cf639f073ece7f1d063a38747ce929d2e3a6874dce9d1d3d3a867518ea49d4c3ab475d0ebb1d793b0a761cec71d913b2e78d0f601ee83dda7bd8f7c9efb3e087c28f859f113e507ca4f959f2f3e627cc8f9a1f373e8c7de8fbe9f8a3f1e7e70fcf1fa13f467ea4fd69fb03f667ef0fdf9fc23f8a7f20fe51fd93fbc7f88ff29fe73fd67fbcffa9ff83ffc8011003a016404a80c501ea05e40c881a9037208d4128825904ba099413682b9057a0b1419a8375072a0ed41e083cd07b20fd4200844908aa12a426484d509f2144428a85810b1216642d285b10b7216f42e485d50c821ab436286d10eb21d743b4876d0eea1de43c287910f3a1ea43da87c10f9a1f643f2882d110222644ac8a5515e22c445a28b9917722fb46088c29186230d46208c51192a32846548d391ac235946b68d711b2a36746de8dc91ba2378470c8e291c5a38d471e8e451ca239647448e991d723be47968f351eda3e047ce8fb91f9a404480a90ed222a44b489e915d2302469491a927125d24c349a69355274a4f249f69419298255e4b1696392d125a54b5897212f925f44c129829306a6104c2698dd31d26434cca9a5134ba69d4d409a99355a6b14da89b6536da6e34dd29bcd37aa7134e349ca5397a73a4e769cf139f273f4e849d513aba75a4ede9dc13baa7784ef89e113c627924f389e753d427a94f549ed13db27bd4fa09fb53f7a802501ea0514102823504aa099414a83050aca171431286950e8a1dd44028865112a23d44828925128a25544f28a2514ea2a9456a8bc518aa32d46928e951d8a3b947929005202a41d484290d521ea44d48aa9195248a4a5495292b525ca4d149ea93f528ea5294a5a94c52e6a5d94be297e5308a6254c5298c5328a6694cf29a05344a6954d329ab5358a6b94d929b95382a7114e4a9cc53a4a7554f0a9f153eea81d5062a155430a86550d2a1e5444a89d5142a2b546aa8f9528aa5454baa9855342a6c54e0a9c953c2a85550eaa215452a8b554aaab555c2ac7559aab5556baadc55ceaba557b2af955f6abf158d2b1e564cacc159c2b4a569aad655b2ab6856e2add15bbab7956f4adf55c5ab8f5748aed95dfabc557a8af595eeabdf57c6afbd5faabfa57fcb0056022c1c583cb07d615ac2d5868b1196292c5458b0b1a9635ac7c590ab239651aca95954b2ad681ad0a5a18b43d693ad2d5a60b4e56a0ad4b5aa8b5a56b62d755af6b6056c52d8e5b1eb6896d42db75b72b6e96e42dcc5ba4b7516eaade35bceb7b16f82df25bf8b82d7072e1a5c4cb90d7222e475cd0b9b97382e715cf8ba297462ead5d60baf1764aeca5da2bb4d76a2ed65db2bb75770aee35ddebbed77f2f0c5e20bc7d79a2f375e72bce979e2f3d5ea6bd557ad2f5b5ebcbd997b3af6f5ee2bdcd7be2f7d5efcbe0d7c7afa25f76bef97e02fc65f8ebf257ea2fd55fbebfc5806b01e605ac0cd81ab0416090c171830306660dcc1bd838b093612cc261858b0b36180c36187030ea61e0c3e587e31086216c475891b12c629ac5718af317f630ec6258cab19b6352c6b58db31c0638ac7218ea31da63bac7818f1b1e963fcc805905320d642cc87990fb2226448c8a1915b22e648cc91d925324b649ec96192d325b64d4c9b1944328b6534cabd95db2bd65e0cbd997bb2fa6612cc6198db321664accc5999b3426690cd319a733786716ce419ccb39c673cce7d9d0b3c36788cf919f3b3f067e6cfd99fc3405681ad051a163435686cd179a2fb46168c8d1c5a3eb47f6918d291a53b4a969aed3c1a7a34fe6a12d45da90b5226a8cd541aad355f6ac8d5c1abe35886b16d645ac935936b3ad681ad935ca6b9ad73daef35e86c30d879b1236276c60d909b25b64e6cacd98db3336676cd0d9b1b3c36826d0eda29b48b6a86d68db0db67b6d26db0db81b7836f26de6dc25b85370c6e20dc5db8f371f6e50dcadb9837336e6adce1ba3b7506ea4dd4dbabb75f6ed6ddb1bc137b36f6cdef1befb7e26fd0e01dc06b80f7026e05dc17b831706ae0d9c26385e70cee1a5c39b87770fee205c43b888711ce275c5038b5717ce301c6238e571fae401c81b90c721ce455c8bb91b724ee4b5c99b93f728ee529cad396672d4e629cccb99b7350e6b9cd839b7737ae785cf3b9ea73d8e7e5cfe3a14742ee869d103a28745ae8b9d18ba32747ce935d2a3a5674d2e9a9d38ba7774fae9fdd403a8b752aea79d56bab07568ead5d5e3ac3758aebc9d7bbaf8761aec41d893b16765ceccdda1bb4b76c2ede5dc8bb94772eee75dd33bbe7782ef1ddefbbeb77dcf001e01bc06783cf081e13bc2d7872f0ede1e3c3e787ef109e243c5178c0f1e1e40bc877932f271e4fbcae79b0f391e7cbcfc7a04f439e9d3d447a9af57deb13d657ae2f5d9ebd3d7f7b00f60dec5bda17b7af6f9ee73dd47bc0f799efdbe167c4af8f5f21be497c9ef96df32be667ce0f9cdf3cbe7c7d14fa39f4bbeac7d5afabdf69bedc7dc8fbc5f803f027e06fc25f863f1e7e3efcb5f9ebf4e7ed0fdf9fc53f907f6eff3dfec3fde7fc0ffb5ffb3ff98023005a014c03580d701b2040408c814302aa059c0b68191033a07940f781fd0432098c1348275055e0adc15e82d505da0bcc1878311066a0cec1a3835306e20ddc1c783ad07ea116c23f84850916124424b849d094612a425784b509b215142a885b70bf000c0027005400ac016003400a4015402d806500d001a4036006e00de01c803a807d0104024804a80980134026c04e009e0142028805500ad016202c805980b6017202f405f00c20186032c06600ce019e034806a80db01bc039007380ed01de03d407c01040210042c086811402340474092812b025c04c0098813d027c05000a2814c029c053c0ac015b02bc057c0b1016802fc06240c5018c033606740cf01a1034806b40d981b9037807000e601cf03a607600ee01ea03d607c00f981f403ec07e410182100426085810c8227045e08c01188233048a0918125024c04a2094812a025b04d009b4138027204ec0a001410285051c0a4414b029b05380aac15882ba05780b0016102cb05b60b8017182e705d80bbc17802ff06040c14186830f06260c6418f832606520cb8199033606740cf019e834106900d241a5834d069c0d581ab836306ce0da01b5838507140e381c8039807400ea41e083d307a80f701ee83e807de0fcc1fc03fc080a103420f8427085010b821c043d08881124226045508ae116c236847d08fe121824c849d095412bc25804b3097012f826284d809e4143028a051b0a4814a8297853e0a7e15182a5054d0a9c15582b0056f0af815fc2c2858d0b6416d42dd85be0b8417182e585cf0ba617602ee05e20bd017cc2fa05fd0c001818304860c0c1e185430e86210c481894313862a0c5818b431786330c7218f032386560cce19b433806720ce819dc34306920d441aa035806b70d721ae836886e00dd41bd037d87120e2a1c8039287260e5a1cb839887340e821d0c3a207460e8e1d243af87640ece1db03bb877d0f0c1e203c5078b0f501eb83d987b70f821f083e287cd0faa1fb43f807f50ff21fec3ff08141036207841a883d10a42190433886a10da21d843d887f110422144458897113a229845408ac116e22e046088c3118e232446508cc119a234046988d511ac236046c88db11b8237846f88e811e423d847b88f911f423f4483890d1226246048d892d126024cc49d893e128a25284a6095712cc25a44b989781308261c4c5898f133426704da09c413aa27884f90a01143e28805128a2f146828d451c8a3f148229345310a7114ee29e45418a8615282a8c5548ac115882b2c5670ad415b22b745740af115ec2bdc57e0afd15fc2c045810b0416182c4c58b8b1816322c7458f8b2216622cf05a10b4516a62d505ab8b5d16c62d985b48b6a16fc2e105c48ba917582ebc5da0bbd179a2f405e98be717e62ff06040c10185430c061a8c3f188031086258c4e18a0315c62e0c5d18cc31b463c0c811918325c6508cab195c33146640ccb199a33386698cdc19bc33c867e0d151a4634986948d341a6c34e469f0d441a8e35406b38d701af636086c28d911b2e36886d28daa1b6637586f10de31bca37a06f70df41bee37f06ff0e021c0e38347080e121c2c386470e0e301c8839247260e621cd839d073b8e7f1d0a3a5474f0ea81d543ad475f0ec91dae3b607708ef11df03be477d8efc1dfc3c047830f0a1e1c3c4878c0f1d1e483c9c7950f301e6c3d207a88f601ecc3da07b70f761f303e6c7ce0f9d1f3c3eac7d70fb11f803f0c7e30fc91f9e3f4c7eb0feb2004405c80d1020204640a48161032206640d081e103e2098413c829105320b64184832106720d241ac837907a210a425c85010a32156431c86510d321ba439087910f721f243e888091072220447c8989134227a450c8a41149229845408aa915a22b845748af916222c845988b3916f22e845f08be917e22fe46008c11185231646448ca1195232e46688ce119d234046988d611ad235c46c08d911b5237046fc8e091c4239647388e811d423ac47688ee11df23d047b08f711f523ee47e88fe92002406481890392092428485890c921f24424890913922a245a48c09191236247448f091e923e247e490892312492496493892b925824b2496c92e926124cc499c934126a24d849c893b127824f649f8941128425104a2c947129025284a6494e129f25444aa095492ae255e4ac895a92b825764b1496592f025f24bf09861313262a4c6898e1325264c4c9c994132a26564cb899b133b267a4cf89a2134726924d289a8935326ac4d649ae136026d84ddc9bd138027224e789d093a427644ee89e093c227964f3c9f293e827e04fc49f913f527f04ff8a00940a281a504ca0b141c284450b8a189439287c5104a22945f28c451bca39947e29005210a431498293c527ca5014a1295052bca5914ba29865318a6b14e629d853b4a7c94fa29f853f4a7f95012a08542ca87150f2a24545ca8d951d2a5054b4a9815382a825508aa595572ab85580ab315692aee55e8abe158d2b2a5680ad295a72b5856c4adc15bf2ba857b8af795f52c005820b0896152c32586cb1196292c5858d8b1c963a2c7e5908b22964d2c9e5940b2c16592ccc59b0b3796732cfa5a08b44968b2d1c5a40b4996962d2e5a7cb5516ad2d6a5ae4b5e96c32dc05bdcb7f17062e185c4cb8f97222e4e5cacb9697362e6e5ce4b9d17452e965d40ba8975c2ebc5d98bb597772f0e5e50bd117ac2f5c5ef0be917d62fb25f84bf997fa302a60a4c18183430a0614cc33186730d061c8c411894312e6264c5318b73180630cc6318da31b66378c7398ed31f06404c81190832286468c8e991f324c64a8c96992f326c64e8c9d993c327a64fcca11945328c651cca5194b329a6538ca8995432ae6568cae995e32be6580cb1996632d265a8cb5996c32de65c8cba997832f665f8cc09984330e6628cc6999033266650cca999633306664cce199e333e6688cd299a8335666b8cd899b2336866dccdd19bd3380670cce299c633926730ce719cf33a46754ceb99d833b66774cef19df33c26790cf319e733d467b4cf819f233e667d0cfb19f933f867fcd009a02340a6820d059a0d341c6844d099a14342e6868d0e9a1f3440688cd131a29345868bcd191a34346a68e0d1d9a3e3482690cd231a49349a693cd291a5534b06964d2d9a5e34c46990d341a6a34da69c4d399a7734f269f4d401a83350c6a20d461a8f35246a50d4c1a9b353c6a84d521aa735546ab4d581ab3356c6ae4d5e1abf35846b0cd679ad135a86b64d701ae335cc6ba0d761aef35e46bd0d7c1afb35fc6c04d849b14362e6c8cd929b2736526cc8d9d1b4736946d58dab9b6e36de6de8dbe9b8037046e3cdc91b9737406e84dd11ba4374e6ea0dd51bab37666ee4ddf9bc5378c6f20de49be337d86fc4dfa9bf837f86ffce039c0a3832707ce139c29385870c4e191c34386e70f8e201c43388c711ce281c5838b67178e379c7f392272c8e599cb6397672f8e5f9cc039907328e661ccd39a67358e6d9cdf39c47394e759ced39f473f4e809d023a067424e861d183a347478e909d223a5074ace969d313a6c74e4e9f9d403a90752cea79d513aa4754ceab9d603ad875c8ecb1d983b367678ed09da43b4e76a8ed69db03b6676d8edc9dbc3b7e7708ee29dc83b967738ee89dd43bae7768eee9de03bc67798ef49dec3bdc77bcef91df53bf077eceff1e013c08781cf051e0d3c1e7840f099e163c327870f0f9e223c4a78a0f159e2e3c6278ccf1b9e3a3c7a78fcf211e453c90792cf271e513ca8795cf2d1e5d3cc0798cf331e693cd879bcf391e753cf079ecf3f1e813d087a1cf451e8d3d207a4cf4b1e993d387a7cf511ea53d507aacf571eb13d687ae0f5d9ebe3d827b0cf621ec63d927b30f679ed23daa7b60f6d9ede3dc27b90f729ee63dce7ba8f759eee3dde7bdcf7c1efa3df87bfcf879f103e327c88f981f3d3e7e7d04fa49f523eaa7db4fb81f733eec7df0fbf9f803f047e0cfc81f973f347e74fcf9fa03f447e90fd31faa3f567eb0fdb1fb93f967f50fed1fdc3fbe7f90ff52003401a804d00da01c403c80850112024404e80a1015a02e406680d101b203a40788101022204640928131027a05240aa816102da06140d881c1039a07640f081e503e207f41048215049209541408285051a0a6415282ed05f20c14188831d06420d541be839d07ba0fa4210845108c211d424084a5096212d429a85390a8a15442ac855d0afa16342ca85ad0b8a17d42fc86050c22187431286290c6a198435086b90f1a1f843f687f512ca25c44be89c513a227744f489f513fa28045068a19144a2b645728b0116422cc45a88b5d16da2de45c08ba5177a2f545f88bf91812306460e8c39188a316462e8c6518d231d463e8c8d195a32e46848d351a8235346b48d751af236046c28d911b5a36c46dc8ddd1bd237b46fa8e011c1a38447188e411cba39d47428ea91d7a3b147648ed51dc23bb47868f151e3a3c847948f3d1e9a3d447b88f891f423eb47da8fd11faa3f747f49001204a40a481a90412092415482c906120f24234848909d215242d486090cd21b243f48829109223a44d48a0916d231a46448cc91ad236247148e491ed23e248f494692a125524bb4978933526724de49d493e1281a51c4a4494d129da53e4a8295152a4a5604ae495d52c5258d4b6e96ed2dea5c54ba297d52fc26164c32987130fa6224c4a989d314262b4c5c98c1318a6334c6898f532026504cae9999334266b4cdc99c533a26774cf499f534026834d0c9a2135526b84d789afd36026cd4da69b5937326ea4dd69bb937a26f64df29be937ea7014e049c11382a7064e129c29386270f4e2a9c79390a7244e669cd13a227454e8c9d213a7a7524eb09d653af27604ec29d893b227694ed89db53b8a77a4efe9e093c3a7894f169e353c8a7934f2a9e593cca79a4f409e893d2a7a64f569eb93d8a7b24f729ee93df27bf4f809f113e3a7ca4f9a9f493eaa7d64fae9f713f027e24fc69f953f3a7e84fd69fb13f8a7f24fe89fd53fba7fa4ffaa00140328095014a031408a8175034a085415a82c505ea0c541aa8385076a0fd422284a509aa141429a85550daa1b9438287350f2a1e944228875110a23144ba8985134a26d44fa8a55150a2ad45728b45170a2e545ea8be5182a31946628cd519ca35546d28dd51c0a38d47328ef51eaa3e147ea8ff5206a4154872914522ea46948fa922524aa4994982936526ea4ed49e29405286a5114a7a95352aaa5614ada95c52baa57d4b0296152c8a5a14b4a96a52d6a5b54b7a97252e8a5fd4c2a9915324a64d4cc299d5342a6914d529b35368a6d54dda9c35390a7414e8a9d453aea7894f2a9eb53e0a7cd4fcaa005406a8215082a125426a891514aa2a545aa8c551b2a375470a8fd5212a455490a92d5272a5654aea96552d2a6054c4a98d534aa7554f6aa095432a8d551caa41549aa95552caa6554d2a9c553eaaa55592ab75578aaf555f2abf5580ab0d564aaca559eab4d56a2ad855b6ab755712ae555dcac015812b0b561cac3d5882b115624ac4d58a2b205648acc959a2b365674ad115a32b47569ead415ab2b5c56bead895b32b6b56dcadd95c02b85570cae215c52b915724ae6d5cf2ba3574cae9d5d7abb05766aee55e12bc85798af3d5e8abd257aaaf695edabea57d8afc55fb2bf7580eb029608ac13582cb06560eac225848b0956142c35586cb0dd61cac3a5880b10d623ac485892b131627ac5558b6b1796302c6158c8b19d636ac7258e6b1d963cac7f5904b21d6442c8a5916b24564a2c975934b27164eaca05944b2956532cac5960b2c965aacb75976b2f9660acc4598eb3296662ccd59a0b34d66a2cdc59bcb37d6712ce559d0b3ad6792cf459eeb3e96802d065a16b4416892d135a2ab46168e2d1e5a42b4916952d315a66b4d969e2d425a8eb5216a72d515aacb5696aead605accb5a96b5ad6d5ae0b5cd6ba2d775af0b5f96c1ad845b0eb62d6c62d8d5b22b64d6caad965b32b6716cfada45b4ab6ad6d72db15b7cb7056e1adc45b92b7296e5adcf5bb0b76d6ee2de15bc4b7916f52deb5becb7dd6fcadfa5bfcb801701ae085c20b84570bae1d5c40b88d7142e295c58b8c971a2e385c72b8f571fae465c92b929726ae4f5ca0b94d72b2e585cb2b97172fae615ccab9997352e6b5ce4b9cd73a2e775cfaba0d745ae925d2aba6974dae9e5d42ba91753aea95d54baad7562eb35d6ebae575eaebe5d84bb157662ece5daabb6976faee75dd0bba57762eee5de4bc057822f075e1abc4d78b2f195e36bc717912f3e5e86bd317a82f525ec6bda17b4af6a5edabdd97bbaf795ef4bdfd7c2af885f18be357c72f905f22be517cbaf9a5f3abe817d1afa65f52beb17d9afb55f82bf117e42fca5f9abf597ecafdc5fcabfa57fbaffa5ffac001800b003600cc025805b00f6026c05580c301b603ec089811b0246054c0bd81830396078c101821304b609cc15182bb06360d2c1d583c307a60f6c1fd84030816108c2158433087611ac24184cb09c613ec29585430ab6168c2e985e30c3618cc325867b0d561c2c391874b0ec61dac3cd87b30ff6200c40988731116228c45988d311f624cc4a5897b1326268c4d589c3139627ec5098a231476290c5298a7b15362acc5658aeb15f62c4c5958b4316b62dcc5c58b9b17862f4c5f98c0b1836314c62d8c7b1926338c6758cf31a16348c6a18d531b06366c6e58de31c26392c7298e5b1ce63a0c7458eab1d863ccc7bd8f931f463eac7e18fd32046418c841909b2196438c875910b2316468c8dd91d32406486c931927325e64c2c991933b26d64e8c9d993d327c64feca299473294652eca7595032a76558cacd95bb2b86578cafd960b2c4658ecb29968b2d365a8cb6996db2dc65becb89972b2e865d4cbad978b2f46600cc059813303660ecc21985330b661ecc4998ab31e6648cc9d995332c665accbd99b33396678ccfd9a0b34566a2cd519abb35a66bacd819b1336366cccda59b5b36c66decdc99bab37b6708ce199c3b393672cce819d133a5674ecea19d5b3ae6760ced19dc33bd6782cf159e333cc679ecf559ecb3db67bccf859f1b3ef67e4cfe59fdb3fc67fed009a03b4086816d039a08b4176834d075a103423684cd0a5a17b4326870d0eda1f34416884d111a25345068a6d165a2db45c68ccd1a1a35b46e68e4d1cda3a34776900d209a4234866912d23da4ab497693cd285a5534ad6960d2cda5b34b96978d2fda61b4c66996d339a6a34da69bcd381a71b4e669d4d3c5a7d35006a06d415a87b5106a26d495a96b5386a74d515aa435496aacd571ab4356a6ad6d5c9ac135856b0cd629ac835946b2ed669ad1b5a66b52d6c5ada35b56b70d6edadf35c46b90d745ae9b5d56bacd761aecb5dd6bbed789af235e66bd6d7b9af8b5f46beed7e9afeb6006c06d819b04b60c6c1ed849b0ab61d6c42d8c9b19b6396c78d921b28b6556caed969b2db65c6cbad9a5b37366f6ce4d9d5b3db67e6d08da41b49b6966d32da71b4eb69f6d44da95b55b6b66d6edae1b5cb6bd6d7edb01b62b6c66d92db2db6636cd6daadb89b7236e76dd2dba9b7636ed6deadbd9b7cb6fc6dfedc09b82b7076e10dc35b8737116e34dc81b9137236e58dcf9ba2374a6e9add51baab75a6eb6dd81bb0b7656ed0ddb9bb7b7716ee8dde1bbeb7836f0cde25bc6378f6f24de61bcd379b6f3ede89bd1b7a46f50deb5bd837b76f72def5bdf37bf6f86df15be437cb6f98df45beab7d76fb2df85bf6b7f06fe4dfd5bfc37fd6ffce005c05380c7020e059c0cb81c703ee089c12b8297056e0e1c1cb83a707ae101c2238467092e135c27b85270aae165c2d386270d4e1b5c38387670f2e1f1c4238917128e255c4d38a3714ce2a5c5638af7164e2e1c5db8c1718ce31dc6538d271ace35dc6cb8dc71bee381c7138e871d4e3adc7738f471eae3d9c7c38fe71fee419c84b90f7224e461c8e391e7248e4a9c97b930726ce4e5c9e39437290e52dca7395172aee575cb3b96872d8e5bdcba397872f6e5f9cc0b984730ee635cc7b9907326e659cce399f734ce6d1cdd39c07386e719ce4b9cf73a4e755cec39db73bce791cf2b9e673d6e7b5cf839f373ece7fdd013a04740ae821d053a1d7446e8a5d1aba3b7478e911d23ba4a74a0e965d2f3a5f74c4e995d35ba7374e8e9e9d433a8c751eea49d4bba987536ea85d53baaa756ceae5d5fbac27588eb21d65bace75a2eb51d6bbada75baeb81d71bae675d8ebbdd7abafb75fcec11d82bb097614ec4dd8e3b1f7644ec95d963b34766eece9d9e3b3d768ced31da6bb4e769eed49da9bb5876b6ed79db23b6776d4edaddb6bb7076e6edd9dc13b887716ee39dcb3b9a7740ee85dd1bba97758eebddd93bb57770eeeddde3bbd7788ef2dde63bcd779eef41de9bbd677b2ef71df13be577d0efb1df8bbf777faf025e063c12782af061e0dbc217848f099e153c2f7860f0cde1b3c3a788af12de29bc5478aef169e2ebc6378ccf1a5e393c7578f2f1ede3fbc84790cf229e46bc907922f24de4b3ca2794af2a1e55bcb27968f2d9e5bbcba797af30de633cc97996f331e67bcd279a8f355e6dbcde79c0f385e73bcea79daf3c1e7abcf679fef421e85bd117a28f45de8d3d1d7a72f4ede9e3d3f7a82f50dea33d4a7aa0f551eab3d597ab8f5a1ebbbd7d7b0af619ec53d8c7b24f64decabd987b3cf691ed33da77b54f6cdedb3db77b76f715ee43dcb7ba2f75deed3ddd7bc6f79def43de97bdaf7bdef93df57bfcf805f01be047c0ef829f083e137c2af865f0dbe1c7c3ef889f143e2e7c62f8d1f1c3e3a7c78f8fdf22be467c98f949f2abe587cbcf985f33be697cd4f9b5f3b3e7f7d04fa15f45be947d34fa75f503ea37d4cfaa9f573eb27d6afae1f5dbebe7d88fb1df653ecc7d9afb41f6a3ed67db2fb79f6fbee37dcafba1f75beee7de0fbd1f7bbefa7e1efc49f8abf187e40fc85f923f277e54fcc1f99bf367e72fcedf9e3f427e8afd21fa4bf4b7ea2fd51fac3f5a7ebafd81fb1bf697ee4fdd9fbbbf787ef2fdf5fc03f817f08fe1dfc63f8d7f24fe4dfcabf967f32fe7dfd1bfa57f50fea9fd5bfae7f66fed5fdebfc07f82ff0dfe2bfc77f96ff31fe93fd57fc2ffa5ff73fef7fe0ffcdffe3fff80050016005c00d8029005e00d401d804100b2017c03280790146029c05680b3017202fc06280cb01a2037407180e501d203bc07a80fb01fe0414083811f025604c409b814f02a2056c0b0816b02e605e40bf81970336068c0d781b5037607640f881f303ee080410182050412086c10f8221044e08a4119823f048a092c12b825d04da09bc13e8281050e0a341498299053e0a9415482ab05620afc16082c305920b3c16d82e305ce0bdc17c8305062e0c74192832f06820d341ab835906be0df41c18389072e0e6c1d083b307720f141e583d307ae0f741ef83ef07f610042028407081210342098419083e1094214842b086211042218449089e1154230846708da134c26f84e509d613c427b85090a1e145428d85210a4e14b429985390a7e152c2ab855d0ac615a42b785750af616042cf85a50b5616c42de85c90b9e17542ed85e10bce17b42f985ff0c0a182c30886170c3a188c314862f0c6a18ec32086470c9a194c32c

def LIK : ℕ := 0x10000000078eb000038ba00001a5d00000b85000004530000016a0000006e0000001f0000000500000000000000000000000000000000000000000000000000000000

def FSK : ℕ := 0xf1d600007174000034ba0000170a000008a6000002d4000000dc0000003e0000000a0000000000000000000000000000000000000000000000000000000000000000

def OFK : ℕ := 0x140000000c89000008890000053600000257000000d80000004a0000001a000000050000000000000000000000000000000000000000000000000000000000000000

def symK (c l : ℕ) : ℕ := fld SYK 15 (Nat.sub 8745 (Nat.sub (Nat.add (fld OFK 32 l) c) (fld FSK 32 l)))

def nA (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k st c l : ℕ) (as bs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun h t _ => ih h wb k st c l t bs) as

def nB (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k st c l : ℕ) (as bs : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun h t _ => ih wa h k st c l as t) bs

def q1 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k x : ℕ) (as bs : List ℕ) : List ℕ :=
  Nat.add 131072 x :: ih wa wb k (Bool.rec 1 2 (Nat.beq x 0)) 0 0 as bs

def s1 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k st c l : ℕ) (as bs : List ℕ) : List ℕ :=
  Bool.rec (q1 ih (Nat.shiftRight wa 10) wb k (lt (Nat.land wa 1023)) as bs) (nA ih wa wb k st c l as bs)
    (Nat.beq wa 1)

def s3 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k st c l : ℕ) (as bs : List ℕ) : List ℕ :=
  Bool.rec (Nat.add 131072 (lt (Nat.land wb 1023)) :: ih wa (Nat.shiftRight wb 10) k 2 0 0 as bs)
    (nB ih wa wb k st c l as bs) (Nat.beq wb 1)

def a2 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k y md : ℕ) (as bs : List ℕ) : List ℕ :=
  Bool.rec (Nat.add 131072 y :: ih wa wb k 3 0 0 as bs) (Nat.add 131072 y :: ih wa wb (Nat.add k 1) 0 0 0 as bs)
    (Nat.beq md 1)

def a1 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k y md : ℕ) (as bs : List ℕ) : List ℕ :=
  Bool.rec (a2 ih wa wb k y md as bs) (Nat.add 131072 y :: Nat.add 131072 (du y) :: ih wa wb k 2 0 0 as bs)
    (Nat.beq md 0)

def a0 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k x : ℕ) (as bs : List ℕ) : List ℕ :=
  a1 ih wa wb k (Nat.div x 3) (Nat.mod x 3) as bs

def s2c (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k c l : ℕ) (as bs : List ℕ) : List ℕ :=
  Bool.rec (ih wa wb k 2 c l as bs) (a0 ih wa wb k (symK c l) as bs) (Nat.blt c (fld LIK 32 l))

def s2 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k st c l : ℕ) (as bs : List ℕ) : List ℕ :=
  Bool.rec (s2c ih wa (Nat.shiftRight wb 1) k (Nat.add (Nat.mul 2 c) (Nat.land wb 1)) (Nat.add l 1) as bs)
    (nB ih wa wb k st c l as bs) (Nat.beq wb 1)

def s23 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k st c l : ℕ) (as bs : List ℕ) : List ℕ :=
  Bool.rec (s2 ih wa wb k st c l as bs) (s3 ih wa wb k st c l as bs) (Nat.beq st 3)

def s123 (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ) (wa wb k st c l : ℕ) (as bs : List ℕ) : List ℕ :=
  Bool.rec (s23 ih wa wb k st c l as bs) (s1 ih wa wb k st c l as bs) (Nat.beq st 1)

def run (kend : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ := fun fuel =>
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ)
    (fun _ _ _ _ _ _ _ _ => [])
    (fun _ ih wa wb k st c l as bs =>
      Bool.rec (s123 ih wa wb k st c l as bs)
        (Bool.rec (Nat.add 131072 k :: ih wa wb k 1 0 0 as bs) [] (Nat.beq k kend))
        (Nat.beq st 0))
    fuel

def dec (as bs : List ℕ) (k kend : ℕ) : List ℕ :=
  run kend 4000000 1 1 k 0 0 0 as bs

def sa0 : List ℕ := [
0x1b14005eec40017bb0c005ee048a22789a250017b8122889e268967e0017b8122889e268967e87c005eec78a22789a2513e7d002f3002eb002f8002ea002f0002ec002f1002e3002e6002e2002ef002ee002f6002e8002e1002e7002e9002e0002f4002ed002f2002e5002f5002e4002f7002ca002bd002b50032600329,
0x1166190b00051f13594fa4b92761c0009daa5940c2402c7b80009daa594900b1ee15c003adaa5949c40ca0274e73a0d315c69002780027700276002750027400273002720027100270002bc002c2002b9002b40017b002059e00081677002059d80081675000489d0005ee730017b9c8005ee710017b9c0005eec60017b,
0x10dc1142459595440004c055f306827046210000912c731451b0a4002ac095984b104480001f2ac2475c000a56612cab6780a0141c0918e000295984b2ad9e0280507024639620000b3b03b7554e120430016612cab678482cc410004b678b31042f0014e120691304300016070246396221c08000071911b12c0042173,
0x135c9e300ae2d5043201c17c130001f2244d1a02d090011ec001fc2f2cc950002f25456000265982f2cd9d0007f7f0b3371f2001661fc2f2cc0912c005987f2bcb31200912c4100166098f9000030fcf82b57c0c53f001359fc000244b83c000244b145f8080002dc24074d6390320f86208916376530004c0541a3ad47,
0x142033004904000042033004906a000420335489069c003ac0c0f0bc0004304166084061e80010c1059821019a00007913807378001e443040260002f0c5662cc2600c000684c220b71501405c683f1b4102468b42809000068b705c280901900015220b7050171a028090e00002f0c566098ad2d003158004888960497,
0x11d07e0ac521b4770ed0a02c00058080242a0e83d16c741f82b1486d1dc3b4280b0b80009c0c0b03c42457214003aca0424575b00009c0c0b03c6a40010c10085660180009c33005522c97f3d4492400042033124902900042033004906a40042033004904e400420335fc904e000420333d49073c00420332c89048000,
0x144c0a03c233c800220173f0685880022017150684e800220174f06874800220172486835000220283f0684b40022028150682f40022017100683d0002940a08c1e1140b0f4c30008805c141a0a80008805c141a0a7000168bdd500016020090a83a18c0d0f45b1d07e0ac521b4770ed0a00016020090a83a18c0d0f45b,
0x13f01317c9e7440007c171501c1a0fc04c5f278a8001351044b0bc005613b1b84e0a8501c000120410b42a1ac009fc0044c250200a3b4002946936425144860001f21858001223f05425cd7278831f4b5410c817c1c04c003ac9c3a05740ca0274e734c9b000274e0690280f8bc0005869428b1000160540a03d0a67000,
0x1555073c800058521b4771140b0a8630200d0243a5083b0b800058630200d0ec2e330be17110354673b00007c1c17c58000b7158130743e374d6188240180007c54070683f0130e00007c170a04c09054070680c0fc1000007c17130241501c1a03e0c0fc1884004c0007c171501c1a0fc04c5f278d40001f05c5407068,
0x11640009c3c0b059215274bd3434621000270f00c0b08526c000cc3c0302c164154a800058c311408028230008922844158000cd2a0dc1116415000090a8e21bd610ec580014749d2f595aa3e92e5417d61c0022017050392a0000cc631486d1dc4502c080b80d334090e8000cc630202e0355541cec0003318c080b8cd,
0x11440a03d1436425431b2769db5c91708c0b11400058510280f450d90950c6c9da76d7245c1e21d0500051028d944cec000611ade35dd2c27c811945a10c003ddeb110af0001f141f10e00030d050b0331a40e064543794e000c34142c1a40e064543794e014001445467804561b01b9244a130544f7000270f02c03033,
0x1000271644c068150dc11425cf000271644c068150dc1142520000271644c068150dc1142500000594201a055a8000271644c068150dc11425a7000f77ac0413c44000271644c068150457e0dd092140009c591301a054110dd0940ce74d150270a049cd12752e15cfa594000588a2c44c3581c000510280f44d9c00016,
0x14f0140901300002484265d4913123f000265d63f0a4002312331c347ac001858d10c007ac1428c072cca9800007ac1428c0713cea2cca9000882289711d1a5880009c591301a054370440009c591301a0543704509000271644c068150dc1142538000271644c068150dc11425a9000271644c068150dc11424573a0a0,
0x1000a5145140941e0ac521b4771140b0f42e000270542c270d31648549d2f15ca03e8d14a8003bc072bc64018000ccb401c6a010b30bc00054ef2d06a190260014772db6000eb34c573a0a039c9d40c9c3f400130153acbc00027054a12150339d345409c280573e8d149dc4000881501405d3a000b705454101b43f092,
0x1000e9210001b1a5000ce254001cd4e001516c1584ed484a123505241b9302a850000041fcb3104000fcad5f0f87b52631091385d3484030c4001204f1100001cc70d8000803d0780b114771b4520ac2e0180044c51364233b0000585103d14094230241e0ac521b4771140b0f4002940f0241e0ac521b4771140b0f486,
0x10000653800018a90001b538a9002db9b00051a470015966c00b7e040017ab680080e49002489ac0057a15001e7704006126a001b95ac007fed80003455c00198e50015a8080011a1f0009950c007a2de0004b800002ecde001127dc001d4ee002d966800631f6002aeb74002b19300137524003710d000b863400535f8,
0x19682f000066980006f0c6980052c2f00006a9800019760001ba99760030d0bc0001aaf0001babf0e0009f0bc0001aa9000062c00006cb0aa4004b02f00006ab000019330001b4ceac001770bc000198d000067f00006d8d7f00078c2f00006ac00001a9e0001ba7ab00006b0bc00019a5000063280006cca694001842f,
0x1a9c0001a980001ba9e980005a0bc00019571e80055c1b0007a06c0096c2f00006aa80001a9c0001baaa9c000650bc0001a1f24c0087c1b0009306c007902f00006ac400019ca0001bac5ca000600bc002bc06800008001b000af06c0056c2f000065740001a960001ba595d000810bc0001aa8000061f00006c7caa000,
0x1001ad58c0001aad0001bab65d001960bc000199b00006a680006d9ba6800c3c2f000068140006e05978007882f000068040001a990001b806990025c0bc0001a6b00006a740006e6ba74007f42f0000657c0001a9b0001b57e9b001fe0bc0001aab000067240006eab724006842f000069a9a00026a06c006801b00006,
0x16bc29001ae0a4006b4290001001cd8001f104000838100020d0400083010001f00400076410001bd040006bc10001ae040006b410000078319d001bd674006bd9d001ae674006b59d000077c1ba001d96e8006f5ba001ae6e8006b5ba0000776622001bd888006be22001af590006b964001ad5900001daf58c006b963,
0x10a58e000443e4004c4f90020f3e4007c8f90020f15800159f2000201120f001f208000110437c80001c02268001c49a000d8268007c49a0020e268008349a0020c268007c09a001d9268006f49a001af268006b89a001ad2680001c291c40036029001f10a400838290020d0a40083029001f00a40076429001bd0a400,
0x1054bf21457280001301551c854800013027054bf21457281c3000270548515ca0274fd9e80051dcc6d800130152fe2bb31f3b48eb1a40001d2350530491516c128521584ec500a40007d3f538f7010540000604043084002cc03098310bc000bc31098ad00cb4158000bc092cc7f12c00098f90004b2ad9e0900a0141c,
0x102063034090a83a5082e3f8003ac01069441a4000580818c0d0242a0ea860ecc30001602063034090a83a5083b0b02e0001602063034090a83a5083b0b80b3f8003ad4426d94000160200d0242a0e801178000806e0c44117c270743b00113334080a8b20f05e0004c62ce0c7663c6b1920000130bf51c856a40013027,
0x10101f678500009735cb70901d0c83e0c03518822458dd0480001c4e2680007c310e0fc1403f00c001b8504ed2350530491514a1482a89a0001f0c43814003484ad310910fc0007c310e0fc140035d400144732e00912c340c4ab3f04d008002e04b0d0310091b2300348545000881a0cf3401700016004200bc0005801,
0x1540a0000eb2709d40ce72809b0007f370840bc002102f08000234c501cb63e40009c15470330dc1a044000551c0cc370682704457000150cc37044a4000270551c0cc3706811424570002747011424571656c000eb0cc11424571a400200152ac8913581130130003f00c013e0ad38526244c43bc003e43f00c0108400,
0x12c833000883247b1a02d000160782b0200b16dd50001608c1e0b82b0200b16c451de42000160782e0ac0802c6316c451ddbc000a508c0a0782e0ac0b16c451de7c000160282e170670210f0ed0a53c001048d13807010b3000120b6441931f01c56000272749c26c3b3b0000583b2c400130270549c215274b90339d34,
0x134c599000051e3b61c003044e0e5586c06e2a83409800004c105d2350530545484ec43500392a8930000a00402138410102f0000a488de0096b2241325cd7278c02b8b5410c817c050000f0299c1300c0f0004202c1300c0f059001080b03c16485595aa3e92e5417d884004202c1300c0f0fd0000f028018bc2c0f00c,
0x148d415213b140000c4ce3a4030fc64084000bcb31cc000f1573a843000160ec084290f3545c19d105c0fb7a80044c51029e97400009c3c2709d4000f061670282a1451486c0044c0a171e93c800058180282a1140b0f47e1d05b7a50e0001603c1859c0a0a8514505c4403b0f47e1d05b0b80009d0958057270a0274e8,
0x11483d0ac7e1d00002ca5035681b47716c520f42b1f87430c000ec2c0580d0242a0e942020630000b294090e842218002244d0b4882dc1d1a0241ec0007c891342d07468091ac0001f0b41d09030088680f8620c8356380007c2d074240c0221a03e188320d5ef0002d1c92217c1c25cd00640067804561b04c15149128,
0x1670002ac2d220682f4002ac2d220684b4001342d220683d0002242d220683500013472220682a000224722206829c0002ca5035531d0521f83d16c771b4c3001130342a021d00003b0580d0205153c0044c0d024087a80044c3a334083cc0044c0d020518180044c0d0e8083b40002c3b0580d0242a0e9680206d1dc5b,
0x10642c0341533568108090f02a0303a0cc00538de09c0e0642c034cd5a0090f02a0e8331a4544e40800027035680243c0a83a4e4080ac5b00027035680242a0e9390202b16c3b00016020b1001130200a43161001130200f028f3000160200f060d908c0a3687402c5e1b47716c520f42b000160200f060d908c0a1790a,
0x109c0e0e0190b00d054bf3356810a80026d0b380c0e8574a80009c2c054bf030574a859000270b0152840c2900009c2c054bf4721028411000270b0152fd1c8401115c0009c2c054bf8401115ca000027054bf15ca0165a8000270b01504457281032749c000270b015044572809c4a8003ac572816c0014e3782703838,
0x115c15470a140ca02409c39d380002715c0c068152fd1c2749c39cd33a00009c570301a054bf4709d270e734ce82140009c570301a054bf4709b0002715c0c2fd1c425602709d39ce834c59280003ac5726d3d0014e378892ac4d0b472475dc12a448ba12220b709c680900e2580009c2c4700c15c9b165730014e37889,
0x10343a020b9000a51080d0e80a0b086000410040a05c020bc0009c59595aa49d344b9505f52f6a4002dc300883e1883509032074c2000a50e86902442218002dc300d4220c8620f8240746f0004d0b4724758f1288809c6833c57030380010806815471a8000270550b4a9cf0002715c0c068152fd1c2849d270e700027,
0x15f4e84240009c593e8d149d2e5f539000272fc8515ca0164fa3449c275274b97d3a10939cd3000272fc85164fa345274b97d69c0044c081083a034523355318c0c000b7050170d4c020cb5278ae17c0a04800030a10dc430000c0b027004490000c0b0270044915c000302c3ac572f000030270044915c850000c05842,
0x10c0d6458220c81d3918e000172213c1a1ef0001f090dd0d4303591608832074e475c0005c88150686b00005c88050688900007c24374680d4303591608832074e48240005c1a024680e00005c4c2dc24150146d0fc85213844dd04800098061602904856060001306313c041100009cbf21457280593e8d12709d49d2e,
0x11b477114002940f0601e02c3d218001301a0040f08c1802a80364da0945e0001603c230600a364da0945e5550a020001cc840bc00130270549c215274b8a04a80013027054852fc0013147054852900005c882486882c0005d223007d32097410d720c5f0e41c2d4190001a054111a40005c88050688280007c2437435,
0x16d8000580f08c0a368986c4254303b020001301a0040f0600a078da261b10950c178002940103c180790a218001301a098100041b080856d9380001603c230600a364980950c17955428080002703c230600a4e03b0004c068260400106c20215b6424e8000160ec086700009c0f08c0a215ab69cd9368980943b02052,
0x1078080ac450b877908000680a08c1e0202b170673c0ec000b7090320d4620c01d0883e2580005cb709001050280d440048000680a0219c000a50780b0ac740f4fe000a50040f0941e218001301a164e8af8001301a098100041b080001301a098100041b081270004c068260400106c20214001301a098100041b08085,
0x1410c817c1c748004888220c9735cb5410c817c1c49400090b70743e188e20c0960000a0580105c140bc002dc240743e18813374d61344415800058230201e1dc450b83b16c2b3ed703546743c5c44000028160201e1dc450b85b0adbc0000a2942302c1e1dc450b85b0aec000016028080b85c19cf03303b5840005823,
0x1230011a02011017134c701434000381380700cc42b4915608c00468080441400005c1403c01134110e8511cc6c61515288530d0020001403c011b130545244a1580980005001144731b130544c7491283dc0007c9e1f48332c5f070d40000a0580f430450f41c091d10001f2787d20ccb17c1c4e80007c8220c9735cb5,
0x105c4d31c050d0000e12301c3f00c782b491230011a0201100205c0f144000e12301c3f00c782b491230011a0201100205c0f1440600016230011a00e080440081708400058011440f450d90950c6c9da76d7245c0a08c000e12301c3f00c782b4f824526230011a00f0804400817144c70003848c3f00c782b4f824526,
0x1249b307424390d60c83e11c68000012cc141388c1a06c140440e000004080343a0a8b9000012cc4e230681b0501103801c00004b31388c1a06c140440e007040002cc4e1100704005134e5000381380700c782b491230011a084080000e04e01c031e0ad2448c0046808044008000e1230fc031e0ad2448c0046808044,
0x12809d270e734d034f400004333a0572809d270e734d030b03c000010cce815ca02749c39cd340c2c0f085000072680009c331646a23c2c04000004333a0572809d270690000112c0700c6c0d0460b402000010b03c0304c00027164bf2149c4b9343455015cfa2809d49d1c6d80051c4c2fcbc0001f05e870a0544f0fc,
0x12b8b53201c380001580206c214187c000781e441158070bc001e079104f9000160ec0a08c1e0f4740202e0ac5c19cda0940009c373a11c8ae6e714000587800404104790980005801010411b02f0000f010411e5538d940014000580a08c1e0202b1d03d0b8f0170670ec52368002940a08c180780b0f4c3000eb3a057,
0x10b90a43d4f000a50280d0949802c5b0f41e218000582c0040c2840a03425178000b027030904d0d1543100002c0040c420eb40c9b0002c09c010303c0000a2dce020c170d4400b01200041034041ac000a4411e43b0f47408c180b468038da1ec000a4790b4394184a158001e48f1a82752810001220049735c9e20c7d,
0x10780816d1808c1819c5c43cbe354000580a0ed0a4602e19c5c43cbe354f3000160283b0f41e020740b8d52f85243c5b260000580b0780816dd50001602c0d0f41e1d02e904000580a0ec3d078081d02e354be1485b260671710a43c000580a034252603b3c800058180280d094232617245c3b16c3d078000580a0ec08,
0x10ac000800a0ec1e0205b43c2e0adea000160280b078081145b261d6000200283b0780816d180001602c1e1145b460180b87788c000580b0784516c8e0ba41000160283b0780816d1808c1819c5c43c000580b0f41e1145b904000580a0ec3d0780816d1808c1819c5c43c000580a078081145b0b8776f0000580a0ec3d,
0x1200010a83a03409744002941e02c740acfe0002c004413e410000b7090350c0220c83e1881d3d800488110712536c000582303c51450da260250f409060b9000a508c3d0601e0ac0b30c00140461c1284902900001140341b053095244a0c73480007c061404a000200283b0780816c3d0b8000800a0ec1e0205b0f42e,
0x12cd350a0170503500c50098fc2a8100001a3a4460d9450a03905c1400c02000e90d80d050290001a120ea10c0009c0106837044d33a0e7274a01309042c0009c0106811240a4000160042a0e80d024f300027004110dc1a34ce839c9d2804c42cbf15c00058010a83a0340902c450ac1e000a50a80902c450ac1e21800,
0x12fca1b44bc000363a40f00c5001c0000c5001c21485d3244f82b5267b57c48d414c1586c1285213b2a84b00001069a506c365140d00001068e906d45034562cc1400c50098000041a06d45034562cc1400c50098c42a8000041a06c0d158b305003140262aab8000162cd3505c140d403140263f0aa0766f000160680d,
0x10988500010480266ac0004120099ab2f0000412009a7b00016004601940f5dc81185e356e5b971e265a97080000587f0044b1042f00010480269ec85000271640106837044332fca1000271640106837044332fca12400009c594d0d13e95049d2e4bd3800027164bf15d032708534ca0344e73e89d49d2e424e8000eb,
0x117c9e2b832458d6000b7004170a03905035090dd0480007c280e435090680c03e04c22075d80001f05c35090680c03e0881d8200007c37068170a035090680c03e0881d2000007c1c1a07d20cc8300d7410b50e00007c1a05c35090dd1a07d20c300c8c80f81c278ae188c035d04391162d42207400041200980004120,
0x10c0130883e824000dc1a05c280e5190d424374681f4830c0c80f81c300d72d41f390220001f0dc1a05c280e5190d424374681f4830c0c80f81c300d72d4e40881d0001f1a07d20cc8070c035cb517c9e2b9d20001f05c681f4833201c300d72d45f278ae5880007d190d4243747d20c303203e04c1c300d72d4e40881d,
0x13205f29c00488110a039070132f40007c1a05c681f483070d400122044280e413071d10001f05c390d4241a03004c3e08a0b0001f0e4350903004c3e0898e000b7004170a03905035090120001f0cc37068170a039464350901c1a07d20c3035cb5390220f80007c170a0390d4241a03004c220f9ac0001f0a0390d424,
0x1595aa3e9274d0d14ba3a000160041a08c0f0290c26051451b20940005807068641581b0482d1c42303c18094084e8000581c0780b0ac451d03d149620001f070580001f04437068170a039070680900007c110dc1a05c280e41c1a0240d40007c110dc1a05c280e41c1a0240d4e20001f05c1c1a09735cc020cae2d504,
0x1070d6390320f830188220d46804c7d20cd72d4c0374c884c002dc24004320f830188220d46f0001f02801034180501711c0e000a502c860786d2e8740cd525fc2b0f45e000160040f2c4000583708c0a0202e170674290f53c000584908c0a0784202c080ac45170671d07e0f45b14877000274803708c0b0b8ed00147,
0x1000370901525c130f86211ca62291d0c83507480068110001f1a0c020cb50707d0e00021837340f1038002dc240b48a0f862088300c8350cc19000372181e0ac76174290002f104b31180009003059a5034aa071350000d0dcc1230460d1211b007000160901c18caa6e0c7018003047601c460002761c594800007c24,
0x10cc630346d2c8cd1dc2e0001602063034491094f000eb0dc1115c9c26c8500015158240b43800c50000504ec9a00015158240b43800c503103f0001507c2d0e0031407800220054560902d228720bc0021837054562ac6804c002dc240545604c06000860dc15158ab1a01311c890003709015158ab1a01311c89070ca,
0x10b43800cc40fc6e490ef00056329403bcb408400054560902d0e0021b8ef04000054560902d0e0023bc1001c8a00015158240b438008ef228050001509c090a83a0209c26c0f335000b80009c5915c9c42560274e834e400014772dcc000380387204c090a83a0203318c0d2c8002940b18c0d1d02b30c00058090e808,
0x11e44200015158240b4383bc00054560b4380a4ef09800054560e0290342606c2c04c0c0f03300015158240b43800c001582d26800054560902d0e0033103f00015158ca00d400d8c40fcef0c400054560902d0e0033103f1b800054560b4030d8c40fc78000560b4030d8780c42f00015158240b438008050001515824,
0x1000150580f0282302188000a503c0a0601e0b03d21800054ea0b44809c680382903c7908c18094da0680044c0f028230941a3b0000542d09c680382903c7908c18094da068410dc3d0002d058680382903c7908c18094da1043d0ec001580e0a4130082106d530001509c0f0601e0941a0dc33218001582d0382904c39,
0x1584000580a02c230783d1d0180205c19c3b094000580a02c230783d1d0180205c19c3b0945b000240581c0783d588002dc24074120c0350f8620883232c00054560902d0a47903c0e00015158240b4291e40f03868000150580a03c23238ec00015158240b43800015158240b43801c000541603c0a08c18094da0b03d,
0x1088352787d0703e188003bc075006c000150580d2c400054560902d0a4791e0001582d0a4791e076000561e4782cc760bc00054160280f0602a3b000054160280f0600b08c00054160280f0600b08c3d000560b4291e478174000b4ca0a4791741b000150580a03c0b08c3d1d0180001602823078080ac2e170670ec42,
0x13408329c00220171009e3d00007c2407417100d00f8620d4220c0320002d0a46c31c0700015158240b4290bc00054160242a0e84203400294420340b1486d1d0c30001515824328682ac8904cc835d04278c02b8b51f44707000054560902d0a4790002d328291e4ef06c0007c240b41d1a0c825c320c0c02b85f20cb5,
0x10901d0a40906c260343e1a01311c2b0001509c0c124338a5522c82c0dc590000c0cd522c82c420eb51c5926c0007c2429643024170a03902c0d0a83a1d01c1a02e0001f0902d058090a0390200d0a83a1001c2f40007c240740905c280342a0e84003800220402b8474b400220173407d2a00022017340b53500022017,
0x10542f1b0000bc0912c000bc091902600017468e0340db0102913c150380005c290245123c2f000091902f2cc26000122a05600015158240b42900015158240b4291a000054560902d0a46804c00054560901d0a40906c261001c0f86830d0a43cd5330be441703ed1604cf3001470b03c2f000054113ac331a40005456,
0x1136456062e60a1207c040a401018000102900406232a33de1e570d29a320c8e668700a084000a4010180a08451450d9095b2769db5c9170800001029004061388c0d809000a822814128170a04d468e0340db090040a44f054000a40608021024002281405c2807c040a4150bc000a4f733826000290bc4e31c0900004,
0x139c69000151e4100cd522c97f3d5be1246a00079040331246a3a160274e723c002a08a051111c84a05c2860c4d915818b9828491a380d036c2401029000a8340240102906c8c3de1e570d2014000102906c051040d000a82281444472128170a183136456062e60a12468e0340db090040a44f0008a051111c84a05d83,
0x107c0400c4f0fc09084060000400c3f02421018b465545618b622d213845a00479000a50600b08c3d30c00010030fc09084062d195515862da5722d2105400548b25fcf51242c420eb51c370cc1500033548b25fcf51242c420eb51c370540c000150cd522c97f3d4490b1083ad470dc0c24000054333ac3715ce85809d,
0x10040000c3f028210040b114062d195515862d88b484e116860080000281602c45094184303d0a98902000010030fc0a08401018b465545618b622d21384790008a051111c91d63d54128171341f0100313c07024002284a07c050180022814444724758f5504a05c4d07c0400c4f0fc0908400229111c91d63d541284d,
0x1051111c91d63d54128170a04d340240100313c070001405c0a0bc01000a822814444724758f5504a05c4d0900400c4f0fc0a07021000a8229111c91d63d54128240100313c3f0281c0841501800054270cd522c97f3d5be0689015c590001509c330f0bc000a822814444724758f5504a05c4d0900400c4f0fc0a07021,
0x1004330f01a240b2548f50002716534345274b92f5413800051095140282344ca50f40b1b4521dc4521c0103c00048a813c000504a05c1f0100313c8a0983f0000400c4f0983f05801000030983f004060008a0504a05c1f0100313c260fc0a0008a0504a07c0400c4f0983f054060001405c0313c260fc0a004002a08a,
0x10ccb215c59000275c457165032809c34c9d21534344e75412f425656a97d8640009c0c15c592f0000040c5c4330f0000040c0cc3c2fc5700001030330f0bf15c5900001031710cc3c2c8000040c0cc3c2c85700001030330f0b215c5900001031710cc3c2c95200001030330f0b25485700001030330f0b25485716400,
0x12a0d00900400c1b232a33de1e5717934a668712101c00090034843f0148f958204d451364980957245d1402823060aa0700b1b4521dc450040008051364980940a02c870040d0304c1a4000040c13057164000040c5c43300001031710cc5700001031710cc57164000040c5c4332c8000040c5c4332c8570000103171,
0x1241032809c34d34344fa39d502c8000d4b7260f60763200001040030fc57164b40840616804484bc00001185e35dc8156e5ba5e5c7899603c20368980606500001040030fc57164b40840616804484bc5143c0001207c100fc8c0cc611ade31685600001384030fcb408406168414846022d95515862d804000122a000,
0x1075d4000120041000c3f394570d88c000120041000c3f394570d88c0cc00048010403f55c8c1580004801041572304c044211b87f01000048b7041572304c044211b87f01044000120041000c3f394570d88c164330000c004570cc3c000120041000c3f394570d88c16433044000d4b7364f60752b0010815c590cc3c,
0x10cc000480100c3f13c26000120041000c3f394570d833164110002101856008ab000120041000c3f15c550cc59044210185a0100009c594d0d13e9274bd504e00009c571643c40ca0270d321534344fa49d2f540e72fc1a00012420100cc21289920089021432090300881d73c00048b70402128992008850c8240c022,
0x115c550847f0444c164040180009c59344fa4b939000352dc32090d639030188224581d4ac0009c57130590f0855413434503280fa39c9c274d32c800048b7040212899200832090d639030188224581d215cf0002715c4c1643c215504d0d140ca03e89c274d32c8e839c003ac571303c2f00004801040030fce515c36,
0x18dc240600600012004100fd5708456000211580600889000160200d5a03a0ac091f83b16c3d1dc2a00027164d13e9390010815c4c1643c2753434503280fa270d339c0042057130590f09d4d0d140ca03e89c34ce73a00009c57130592149d40ca0271d4000120041055c6e15c550847f0444c16404000120041055c6e,
0x1164a0270bc40ca10001604408060230281e1142b170671f83d14825000eb15ca027103274d339d6d000160680803c1808c0a0b8d90f4da0940004801040053b9f7569f864c1a0085803c5108c0a2f100000122dc103946e014040180004801040030fce515c36000011b0041a42f00012004101b8550847f4fc0407575,
0x116400058110680803c1808c0a094000482704005131493b90d068021600f06023028592f000048010400715c05230040442f0cc000480104057014110cc373b9f7569f864c1a0085803c5108c0a28459000120041015c053b9f7569f864c1a0085803c5108c0a284592f000058110680803c1808c0a1147e0940009c57,
0x10001207c66010bb2648c6948d1d424074000041103c1a0600a08c250001207c660108d0901d3d80004801040030fce5000120041000c3f39421000120041055c6e715656a8fa0847f0108523033000010404f51173714211fc042f00004801040030fce515c00048010405701411131493b90d068370085803c1808c0a,
0x10cc24234940080004801040030fc3600012004100fc560302115406000120041000c3f0d811000120041000c3f0d804000010304c1643c00012004100100c1b8211547f1a40004801040040306e084551fc3300012004100306e084550182003c6500001040030fc340d80404400004111641a284b2710003ac9d15d6d,
0x12380f1442500012004050441b080240080f2f400048010141106c20090020c80f074220c0620f80005811028230608e03c0b09408144000d4b709032074220c06f00012004100fc050105501c060001001c0610d1b06800058332c8080e863034cd1dc09000010d0043a82f0001207c10014041543309006000122dc55,
0x10fc04044240cc020001602824034a78281c260253c80004801040050441b080240cc020c80f00012004050441b0800203cd400012004100141106c20090020c80f0742200012004050441b080240083203c1d088e3000a50600f02c1e218000580a08c8e0900f02d2d7605126167431805a44212408000010440a08c18,
0x1000a502c0d108521b4c300012004100fc660140401c0609000004340102f00012004100fc660140401c2400806000010d0041042f0001207c101980501024008f61cc0004801040030fc040440004801040030fc040442400012004100141106c20090020c85103c000480104066014041b81b10424140000480104003,
0x10480104066014040300706c200900202c1e0202b14c000480100c340140401c1b104240080d00012004100fc050300712c4602823160000040c1104810c00048010403f0d0050100c01800004a402c0d0b8ec000010200d0b99c000012900b0342e584000583302063034771486d0b87e330be171100ac670783d1145b,
0x118c33034521dc6d0b85b1143d1f8cc2f81e171100ac0004801040030fc04000160600a08c8e02c1e0202b0944517067330fb1f97e000160600a08c8e02c1e0202b09445170673ec7e5f85b000160600a08c8e02c1e0202b09445170671f97e16c3d00035004243d86f0001200410198050100c06c200900203c2518c00,
0x10f8620c0220c81d358dd38c0004816014560300706c2d1c4250686408c084e8000040c1243c00001030490f033000120045609006000120041000c3f03058000120041000c3f030580240000458024e20a96803400014560081b7700004801040051580c01c58008090180000408024630cc0d334421dca40a80005808,
0x1020630001603c1802c090b0250a80818cda59d0c0ac000580f02c090b0250a808369674302b0b80004801040030fc58000010203a0342b0b82a000120041000c3f160090001205810014561603a024060000515844009dc000120041000c3f030000580b028230783d020740ac453c05c19c52330fb1f83b000352dc24,
0x109071060090a8000040f02425218000480101456044241c4180242c0a83c020000041103c180242c0942a0f0081442b0001603c1802c090b0250a8081442b0b8000580b0202b0785c19cd52f8741487e3303b1b5103ec4516c3d00016060080b85c19cd52f8cc0ed103ed6100012058051582406c7103c1802c090b02a,
0x101c241c41802400058180202e17067354be3303b3ed61000160600b020230782b17067354be1d0521f8cc0ecfb0f45b000160600b020230782b17067354741487e0ecfb0f45b1dc0004816014560901b1c40f02c090b0080b8e3000a50600b08cc30001603c0b0242c09408364da2610c0ac2e00012004100145604407,
0x10f45b000160600a0202b08c1e0b85c19c4516d0f1dd703ec3b00243028230b85c19c1a4290f5c0cc3ecd53b40004816040051586e0901b1400f0600b028080a8000580f0600b028080a83c0942e000160600a0202e3c05c19c3b584000581802c0a0202b1d02e0785c19cd52f8521b5100ec3d16c00048010400515811,
0x12680004801040030fc000481604005158111b82406c5003c1802c0a02000058110600b028080ac230785c19c2516c000581802c0a0202b08c1e170670945b0ec000481604005158110901b1c41802c0a0202b08c1e1706710800058110600a0202b08c1e0b85c19c4258400058110600b028080ac230785c19c1a0dc8e,
0x10140004801040000480104006000120041001000048010400401400004100a42c0104811000004100a42c010481100c000120041001005018000480104009000010402902421010000046c0102f000120041002405000120041002405010000480104009014040d00004801040090140423c0004801040090145800012,
0x1000010100618065104000fc3100cf82b48f1a800048010100602400048010100602407000270242c6a01808c0f02c080001602c1e0ac7e148451d03d16dbc0003500432090300883e1bc000fc010c40401836024030003f004310100600c211e4000fc3100c791a8000040401809030600003f0c40323c790001200406,
0x11180700012004731b0b8288534a436028290344b000160280d02c450ac521b477144254303d078080003f00431010060d80a00c00004040180a24c5a10400058060282002c180a8450202b078000182002c2a1143d0ac1e0b8002940f02d17060860000a080980f50b0205b0782e00035004242986f000010100618065,
0x10b82a000a50280b0ac45060c30002703c0b0202b114510782a0f1000f4d90b80002c080ac1e170671487e1b5103305b2f83d114fb0583b1d000048162e1152896a14d29028290cc0f02c21008081143e18824060e3000a50280b0ac450607416cc3000120040401843034000040d18ccd0a83a02000048011b0360a4ef,
0x400048160180a0a44303c0b0840833c18]

def sb0 : List ℕ := [
0x22cde06bccde06accde06a4cde06b8cde06a8cde06b0cde06bf4de06b74de06ab4de06a34de06b54de06a22de77b85bcef30b79deee6f3bc14df64de19b397c537a113cde28b257a53784ea2a89af37ed57e53782da2b7cde4b5e54dfb63816febaf516fa16f9a6f726f6a6fea6fda6f3a6f7a6ff26f066fa66f966f,
0x4433b1849709d45416d15db1e2e725cef7bef5de4353bcdd5f0d4c3ac59ffe32f6ebdb6f6fbdb6b1b28add7dd77b5778577e9778f17fd8c567b184176310cec613a8a82da2bb637bdf7aef41a9de6e6f035ae6f0352e6f035ce6f0354e6f0358e6f0350e6f035f66f035766f035b66f035366f035d66f035566f035,
0xac57d8affe32f6ebdb6f6fbdb6b1b288d8d3ebfebbc6bbf94bda4bec95b8f4d2f8d2fc01ffb1e497159ec6925c20bb1c49710cec6125c2751505b4576c78b9c973bdefbd7781f224cef375730e8967ac57ff197b75edb7b7dedb58d94484bbd77f577c577c8978dc7a00fa897cd2ffb1e497159ec6925c20bb1c497,
0xcd77a5779977f177e177fe779e77ae77ce7792978897fd8c567b184176310cec613a8a82da2bb63fbd779ef03e4353bc61d32cf58afb15fc7bffc65edd7b6dedf7b6d636511b19bd7a497d90a25f3ecf1783778a97e497e897af17900ffd8c567b184176310cec613a8a82da2bb63c5cef7bef5de07d0933bc61d52cf,
0x16b1b288d8d01bf6bbcabbdcbbe4bbe8bbe0bbdf3bd94bde4bfec62b3d8c20bb188676309d45416d15db1d24d926f7bef5de07d8933bc61d02cfff1b58d9446c70f5eb5df95df65de25de45de05df79dfb9df4a5e825ff63159ec6105d8c433b184ea2a0b68aed8e926f7bef5de07c0933bcfc5c553b28d7561d1b19097,
0x6926c939ceeef03e235e519150bd47bc753cd8c73b5cee926c939ceeef03e235e519150be47bfb53cd8c73b5cee926c939ceeef03e23530ea567ff8cbdbaf6cd5b651512faad9d77d577f977a977b177a1778697fb17fd8c567b184176310cec613a8a82da2bb63a49b24e73b7bd06b77b0d7ef1de30ea167ff8cbdb,
0x3f63db1dde07d06af788d794645627bcf539d97cd8eef03e235e519150bc27bf753ed97cd8eef03e235e514d6c2f71efc34eb65f363bbd86a46bca322a17d8f7aea79b2f9b1dde07c46bca322a17f58ddb3e8b3eef03efbdca29ad85e63de869e6c639dae77493649ce7777b0d48d79464542fd1ef9d4f3631ced73b,
0xf28c8a80c0f5e17f58c753cd67953059f7781f024fef728c8aa0970bfac7da9f6b3c553dde07c86bf7b9464542fb56e55bbd4eea9dcb3eef03e835fbc42df2960b7ca482df29728c8a85f6addea7754f5dd875c07ec07cc07f407e407c407f807d807e807e6c639dae7739db24e926219d8c20bb184ea2a2b3d8c16d15,
0x1b2cfbbc0fa127f7b946454068faf0bfac7ba9f1b3ca9d2cfbbc0f9127f7b94535b412e17f58f0d39d67953259f77b0d50d7ef728c8a80d375e17f58d753d567953c59f7781f41afde012e24280f9567c1af28a6b617dab72ada1a732b2b3c8b3eef61ac1afdee5191501a01bc2feb1cea716cf2a70b3eef03ec49fde,
0x7f7bc0fbe0fbd0fbcf2b87bf6287658d55760ee0abde57a0efc3b0aaf955dc3bc0a1d0860f00adcbc932b442a1e72f0d8676bfa5fa716b45af26bb1cf53ce2cd4b7a6489d081f9b5b1d58ec1e73b3c07e89a0c3d2e7b497192ed4ccb7a410a5ff5b4e255bd394d2f368fbbefbbf94645406d7af0bfac67a9c1b3ca9,
0x792bb257f9ef3f4f4b4256d2e5720ef03b509a07601d904cfdb54ae61a0e2afa9cafe12fba589fa1d90ae17de760f98d78d44d64d54d68d6cd4cd74d5cd5ef5de3bc61d3e5bab1590271adb1af1a89ac9aa9ad1ad9a99ae9ab9abde07c7c5c4fd0e8c3aa9c2f84aff7aef2ef7a1ef69430db40c4ddef3defbdef7def,
0x1bf2fde5d3cb9a94edeae5ca83b6f29c6dbcbd472ef65dc3c023944aebe67bc617a9beae503f363256473dd978e634b5c5cb401ece67ac2b557a15615d207c514f2bc5ec29e6ff58a0589d0f7ec2c6aabe5570aafe1db876a1dc15760ee83bbcaf8022ef7de235c81f0cf7e459c96f596ed4a5779efa4af895c92b8a57,
0xe0e3b525af7a569f2d3e8e7a8e7c8e7f0c9967f99f9d5ce439b5b3b069c3ce5e7d0d3d398f0f1e4d9f473f4f4bc1c61b85c0787c9fff76a3728c8a85f3edd66beae98a836539f41bbbc0fa60b8d166de4b612735b6d070bedede5e3cb9a81e5e5cb951b6de4e5cbd072e7a05b7b9b7b84c17f36f2588939c9b6aa07c38,
0x18eef0eeff6ef76efb6ef36efd6ef56ef96ef16efe6ef1fcc2bb7573bd296f77acd339cbbbcbba9cf291de812ec25e24687742b85fd633e5bab915f2cfacc093bbd297de07c0e150d29f529f36b9d23a4ab21b72e2d3a5f7694b0f4fef5f7b135def7864cb218c18aba7d197483a7e487242d828829d85e7d0ca3b11d,
0x1d5af1a8253a8abe9e035fd5bcd6d8d78d44d64d54d68d6cd4cd74d5cd5ef61aa1a9876eb3f82b9897b1af1a89ac9aa9ad1ad9a99ae9ab9abde3bcaa5e75004cd7b703fa0dc6b72adb58fef03efd4fba58c0fb1af1a89ac9aa9ad1ad9a99ae9ab9abde39ef1107bbcef2e968c9ef2bdcad72b1cae193f6562939b8faeef,
0x131ee8f547b1558c9145c4b99ce5da837ee9f013f69fa96b1c6b7019030a4c1f7defb4873259ca2b518397ea5cef16f1af1672bd67a4f59e29e2eb8573d57bd80c962d8384717caa73a802620d87456c1aed63635e35135935535a35b35335d357357bdf78b8be027f52d63fbc739e0269d3ba5daac0d79d2f712f5daf,
0xecf78a4d8d78d44d64d54d68d6cd4cd74d5cd5ef167799de1a83ec49a1a824e0d7ef0397ddccad024fc7fc6fc4bd5381c3057ee2ae2f02737291a1705d123dc539c18af605a838313d121c2b76224227c25c26c27bd684a84b92d2e070627a26224227c27bd684a848f897aa71c969756288e368136c55d2dc7b63de29,
0x1e2931ee8f547b1558ec7b5e275ec75e5b5f2b5e77ce8d7535af19228bf11c2c046dd2f8b2fb32f052fa12fbe2f2e024bc4b99cfe05a5fe65e665ff25f825e426f179b9f03f2a5e4037b2a9efb3cfb3e5b3d6b3c01d6acea0099af5c5441b0ee20fb58cd5b47aff56c81be35bcd6d31bfb1bc107e032063e6f87390d7,
0x6217415f6be132197818fd5c237924d0ebd67a265fdd9fa8de99da875b6bc05e31f24f70bb2488e764ca75f172a555b12343a363e9cfa15c3b3c4b23c17f83795f6bdf73ef5de07d297daa0ae8aa415f02bc2a82ac057f95795b9500affe5c507f133cb33c333d233e7d3cfd3c12e9ef58cf2f4f2283d3dae3dc7b63d,
0x3bf331d7512b4428ae71a77e52abe8e7ecf472b434e30c85f06c9b078f5117a395ab72f1a77e5de118e7e819656885edce34efcd8c73f7f4b2b442bae71a77e58cb3f5f4b2b4428ae71a77e52a432cfdbd2cad0d38c3217c1b26e0cb5107a395ae72f1a77e51e3cfdee8f3686cb6b2c0c613bfa209dbd1293e3af1ddd1,
0x6a15963d2c71b2facb6b2eacbc58e8b1f2fa23297d8be85f7cfae7db3ee23915e679e21451bd49732fd269f3346674c69b5302bf3d64da83ea83e1adb097a12efe6097756ff8b952aade81838ae24d127093435049c1afde2b442bae71a77e5c3e78f3f4f4b4256d0daf5ab5ada4ead4ad72d52d4d2744d02b5bb9c69,
0x84ec0c49b57a3da3b1d7178f3c1e74e7b4bea97a56f48114bc766b9ec3f2e79a376b7abe5f44652fb17d0bef9f5cfb67dc8530c7cb6060f93ed09b4cb1e9638d97d65b597565e2c73b5832033fd2fd3e0be6a0a5ceca85f92ef25ee4b9c97d92e9912c7528163a7ad09f4430c7da072de502da346ed3dc9b9e5272c7,
0x3763b62b6279fb97b9d1b1026cba411f5a0654941309192dcdd324bc7ad032a4a09848c9666e992215be0b1336f8b2e7976b7e01f8f3f1d7e3efc73f8f7f1dfe3ffc78716db9b6c6dbeb6dadbd71d5b656de5b6583ec47c4674f23b2ce15a1487bb1307d0608712db8b6c2db117eccac95a2b056f2d813ba29d13822,
0x9597cb2e16d9be1e59fdf65a06235a2198abc5142e1e1a1dde5cd8972e9deb40ca92826205c96c24e7fcca7f5a06549413d26c96624e8ff027eb40ca9282752325a753e34854feb40ca9282704a4b0b753ebaef5a067c9413102e634a567faca7f5a067c9413d26cc676ea3f809fad032a4a09fc8c963093981baf87b1,
0x180aff2af2b72a015ffcbf13ed4ff54eb19c78b3691d43a7eef55ac08bb0c645142e1e18761bdf3625cba741efb0b1821fe9ae135ffe3bfc7bf8e7f1f7e3afc79f8e3f1d0602019efc9fa0658038c326fee3d6cb9a890cbedadb736d8db7d6db5b7ae3ab6cadbcb6d89ae9ec2351504b6c515e162db1b2fd65dacbd597,
0x1379021a3ce3c93cd3cb3cf3c8bcaf573eacb3b0e927225e42b89fa1d1595305f6adb1af1a89ac9aa9ad1ad9a99ae9ab9abdec353bd4faef41a8857d81f1fcc2b9de949ad0a285c395e6f9b97801d27be253b163471dcc5893cf3c38e7921c7872c0e3fec7417615473de7b8affede0e03a04b27bd15482be057855055,
0x2bfd0e182b488f1467062b8712326993db5b02cce843e305c9db0f18cac3b64b0b7788bfd19d2759e28976fb37b21033d9182ec75d97258893f117fa33a4eb3c512edf66f6460bfdb6ee3b7192dcdde22ff46749d678bfa9dbe774b67af3b3e5bab1f6e35bd06d8d78d44d64d54d68d6cd4cd74d5cd5ef03ea7cdd1c71,
0xd48e2467384adf07c0cd8d216aa60d6d84bd097756ff8be24d127093049c1a897672bd79af55e2bcb2a97b88bfd19d2759e2bf97b51551c393baff65f66f642067b2e03dd95d9089f09709d090a565d4b8471b4a43fb6ae1c48c9ba4d327e93b012eebcbfbb7dbb79bb7b1caede8b6da921f121f621f3ad2759007fd,
0x6efad7d519abec22cc294ae4aa4ad98f275884204437817964ad95a1cb2ca3223a6169c64e33f9ecb40b6cb16fec721fcac95a2b0560f425df2d81138ee8a744eb459fce1168e09d81890e596519e74e23a6170db3f8d3a81627589f6882be05785505580aff2af2b72a015ffcbf101c4093ae8d74fc4bd5380b80959f,
0x1886e1ccad6582646fb1582b796c08a708e89c1128187dc3a495f1621fcf65938e9c6435e579beb9da49c71dac5ad16ba42e3444d7388d2b872cb35f5466afaab588e985a71938cfe7b2d02db2c5bfb0cbb45af9592b71743d14eb45c0c4210221b27347605e5822f21f6bed5f556b98540b13a4204437817964ad95a1c,
0x5b5b52b2cb4f4e639838d74d1874e35ce3ab1d5ccfabb0f8b5c4b71662d3d38590b416ee97f901c761fc9840886e1c9b2f3b5f6d605a4d7fcafc0c46b13c9dcb2e9047019f9fadb58bf46666656676655537cfca32ada6b630f26194735defbd86a76b8674fa439c144b71662d3d38590b416ee97f901c761fc9840,
0x12e18257159026c39cd5b651d56c6c7d39c52706a0fa9f5defbcf79cd74d4cd6cd68d54d64d44d78d58d492786a86ac15d42bf5c7804172f59f50bd50be6b3f8524d79e525eae76b067fa5fa7c161943cf12a12be2a7a29ec597635d96bd1622d039a87e0b774f50f80e3b288618fb40ed60cff4bf489f78fbe0b0ca1e7,
0x1b195310cefa76d3bc63ae9facc6dd1b385c0181f9b214df88d3b0281d8f46f4b0559df9e9e282f77af95d1c9a7cac29feea327864fd959685a39a1ff8d7187eb1ecf5f597d731863021e3d129629aa2f4ecfe45f7ca6798f4f2d72e1ea31631c1e14935e7e1cf69bd5b4dee6b61a3767e897b6ac7fb0e8fb7439c63,
0x1e49d3e07df7aef2e97c9d8a76713d89aa7729dd277faac9ddc4ce3bc53beb3bc527292d0f9a179d673c2fdc2f5c2f9c2f1c2f6a54652e8fb43f69826b9ef1fec3a095fd5b1590263edb28b0e7a1cfaadf0e718cb86363e9cfc93635e35135935535a35b35335d357357bc86b77bef53e07d335c0bfb0f3c38e7921c7,
0xa044f9eb79e1b5fad6eb5e8cc8cc040108a7e0a7f7279e70c9fa63e11fe712af5e19de761d61688f2abecabef1b8c6ed25021b6158c68c703105f206b428a171636436c29bfd62662816275d07f1f686a634d99a333a664c0afcf57376671550e843078054dc6f0ce711ce225d4ebe2e24687645479e8cf09a62bcd67,
0x13aafb5147d82b1bdd79af6cad5e2bd9796552f4caaa895131d8c4fa27355d63b68eca3ba8994fd55dc3882c4976046d973515b6fadbab6f5c6d6df4a8db796d95b736db13c1ad0a2bc285d5c337c3cb3fbecb415b13cd2bdc6c24f022ec1fbec0bab87a9d54eca74f3f58e49d2317a1f62ef00be34902d9735102fec,
0x3f19e4794a7d4cf09a62bcd67635e35135935535a35b35335d357357bc99d924f0d69f724fb3b6ceeb3b8cec33b74ef126893849a1a824e0d7ef5de3bd369d4ba702aded394b7e30f996831d2d2e896bfb4eb658ac7219d3eaba7d121c90a83841751b546dc16c1740ed6e97436c34b9a6b6a347c3b303fa060fe5c12,
0x39935b6e6db1b6fadb6b6f5c756d95b796df4a98a817b9397cc440fe5f904ff00b7e6bcd398fcfc5785e234812d9a3c0bc59d8744395aed05a378f588ded0dedca9978cc465ef39d84f96c343e511bb94ba380a9b8473f137fe37ae37b237ac37f03786b6c25e84bbf9825dd5bfe2ea75f172a555b12343b743f215c6a,
0x1f52e69adad057d44661f161f961f561f549e2973f7f4bd030549c38cfd7d2f40c15263ad9fb7a5e81815a216d867f2b9e427937065aa4ca4b9fbdd1f40c0b262eb34634434723a91df5129023a95430de864855aa61f7eae849ff62df1d9c4015d8e9e58669b1e4d94afc9cc23e9c5cfc2f8e41761408db2e6a3a144,
0x26adb28cab69faba79df1e9fc93635e35135935535a35b35335d357357bd06b77bef75a04f3141281ef38f453ced49612d85b864cb69652c433a7d7f921c839c14ec2f3e86dad9367d1cfd3d2dd87e8860a93f15751d61fb61f361fd030549f2973f40cbd030549ec973f67a3e818130fae971d2eda5cb4bc1b71a5e79,
0x1c7da14434cc9973766d697152bf84b927225de1bc9ebc4fd0e90970bfac686bf7aef124f0d41f0576063f561bd0075ab1a612b871788361d21afa25f35b356cf9ceefe0af93c4b7ea97b28fb0f8d8e55b635e35135935535a35b35335d357357bc493c358353bd7781f7de50e80bf4a10a68edabb9e8ff61d158dabb55,
0xdf4d1f6817ccbd030c02e347e0f8de929e0e1f8a049d746bbee2ae3fe37e23e25ea9c89182e02567ea4618bb8a73af0bcb241e8dd37831ae8e14e70f935855ef8c722ec2f5ab27364f6c9fd9387276ee3938a4df0bdc36aaa87405c482698ae4794a7e49cda70ec99631d132e8cb232ca4818f865afcfae72b59c993e,
0x409a9ce9afcd7b558d6d94544beab65f3a0dbce7256473b4bfc5ed2d88da631ceb463a301aec6bc6a26b26aa6b46b66a66ba6ae6af78ef03ebbd86bf7a9f1da49ae26b42d85a7a57a58b71612d25a6d7875c3a5931759a31a21a391d48efa894811d4aa186f432c9a5590da733a5d38d56f72c2d3a5d769ab05ade6b,
0x898ee746c4b9f859457c658e98d18b8518df42cdad8eac75733eae9c2ab7d297481e5bd87c5ae9a5da12dc598b61642cff38ea89a060a1d0860f00a74a6f0ce7012f112ed29dd7f24e9f03e83550e80ab2d8429a34dedcf47fb0e886aa9f35b6b1f24d8d78d44d64d54d68d6cd4cd74d5cd5ef61afde30e840ebda6ef,
0xdc97d3ed92fa7d325f4f864be9f5497d3e892fa7de25f4fb84be9f4097d3e7e2fa7ddc5f4f9b8be9f37475eae61d7bce6ba6a66b66b46aa6b26a26bc6ac6aba58a4f946ef287792635dfe0bc8f035b756ca9556f005ec49824fef35a30df2bc2e2c6c86d85478bcb33140b13af8bb13b102e813643dd87c3fd5da0c0f8,
0x50d59ebd0d69ebd0d71ebc127025c127f75e0937baf049ddd7c1aedd7c1a80978351baf8357e2ff79aebfef55d7fde3e2ff7b1cbe9f2397d3e872fa7cf65f4f86cbe9f3597d3eab2fa7c965f4f9ccbe9f6997d3e932fa7dc65f4fa8cbe9f6197d3e7d2fa7cba5f4f874be9f7a97d3e752fa7d6a5f4fb14be9f4297d3e,
0x1f4ee21bfd3b086ff4edc1bc1f583783e306f07da0de0f941bdd3b906f74ec41bdd3b606f74ee81bf12780df893006fc49ffd7e24dfebc7abdfd78f573faf1eafbf5f69dafd7da773f5f69d8fd7da77df5fdd5dbebfbabd7d7f7572faf449e7d7a24c3ebd127ef5e89377af849dbd7c24d5ebe1272f5f09317af435e7af,
0x5f1bdb3bbc6facecf1beb3bdc6facee71beb3b1c6f2cedb1bcb3bac6f2cecb1bcb3bcc6fccee31bf33b0c6fccefd1bf33b746f4cecd1bd33b546f4cee51bd33b146f8cef91be33ba46f8cec91bc92688de493046f249fc37924ee1bc33b386f0cef61bc33b986f0cec61bf0d7a1bf0d6a1bf0d4a1bf0d721bfd3b486f,
0x652e8ef949a3be52a8ef948a3be52c8ef94923be5288ef94823be52f0ef949c3be52b0ef948c3be52d0ef94943be5290ef94843be52e0ef94983be52a0ef94883be52c0ef94903be5280ef94803be52326f9eafa4df3d5d49bfb3b926fecec49bfb3b626fecee89bc8d489bc8d709bc8d509bdb3b826f6cec09bdb3b,
0x4ef08573bc9dde7799bbcef13779dec6ef3bc8dde77a1bbcef0e77ca5d9df293677ca4c15e522cef94b33be524cef94a33be520cef94bd3be5274ef94ad3be5234ef94b53be5254ef94a53be52e4ef94993be52a4ef94893be52c4ef94913be5284ef94813be52f8ef949e3be52b8ef94b63be5258ef94a63be5218ef,
0x5ad3d5a72054838cbd030bb8f272abb4ab21b4e674bb96169f43d44346344ed3ef4f7b569dad3f5a729aea6b03ec1f50fb368613da7c78f744fc44f4838cb2d128ec4749d63ad0af972f04aff0af8dce0c3005675bd1f1833ddec39c9a7cac020b9f41fa7d283f4f8907e9f3c0fd3e381fa7cd03f4fbbbbe9f1de6eef,
0xe0f6c40bcd6952bc2e211fee7bbf5abb7f99f926ea3aea2a63ea3d9d823dc3a986851340bf633b2178167401803ffdf3d375c8167e594218e7ecf476aee7e5fe6f264d9cd7932c63a265d196465c98fe8034cc1abb7f99f926da3a7ebe96f93752ed2deb2dda131f8d10d1f5151021b6db8c7d0fb07d03ed4d6535f5a7,
0xaa7653a79fac724e918e18d5579c2b42c39658265c66c6447158fe564ad1582b796c08b17ce94e89c1168e6242d78cea98dbad1dee827164f063d19711d28ea68d3a675ce9f119d531e31d75c5d0f5ee9dd5ba270b90c6ed142768e5030fd1b2c76cbb11b7d41821c5b6e6db1b6fadb6b6f5c756d95b796df4a8169e3,
0xa556e3db1ef1498f747aa3d0d9483243e41ec26a6530c10b18fad027fd5e0ce92c39658265c66c64470d8fe564ad1582b796c08a744e08943ac7d1a7fd9f3d9ffd5c6f40a75e81f0d2289aa721967bde47cc0881a02301011acff0c23f90312ac7c1cb469964c747b464179d33aa749a3ff311d28ef8d709ae263a9d,
0x3fddf9d77eeefbb3eed42b8386edebb613d804575f6a703da3ce3c93cd3cb3cf3c8bccbcf8f6619b276c7f6267136750baee75cdf3277c9d8a76a9dca7749d9beb89fea935855b771c9c393fb27764f6c9cd93eb27564f8ea02aad784c5c3eec9f593cd8fc5776830858c614be762a984ae3a0c4e10b933cf827517712,
0x740dcbd86392156b46b90b28dd1340c6ba475328e1afcbdc7e8d7293963d227802a651c3e8af16556bbc17c20da070736a3688a2e5da1e78df02103d0c9f4954994937c0840f4f2b814eddc7270e4fec9dd93db27364fac9d5938f1b4b1bad96196e7a308feb6ac6b3fd699ff1660022270f613ded4e07b4bae03dc5d7,
0x32584b4f4e1642cff24dc86e8034cc0b262eb9d26898e7050dab809808e95aac0d7e7aeff86b3fc7c5e9acfb607c348d67fb1d40575af08516be97b73db298c23f844e1ed1c7fe092d71a77e49b3e8e7e9e970e3e4b5c69df926ea3aea25688563ce5e26e7716e13f4cbd9ae863f63e2eb9d33aa74cf95f0d2f63f44,
0x1bb15b1dceb58a1ca8a5d58e624433aad579e579e7dbda31de6db9b6165dccbd99737c993d890b5f24b9e80a2631847f1e762270f781a3fba58ea0297284307ab228574fd46220065fcadaaf73c1499c7d03b00ef419d286908716db9b6c6dbeb6dadbd71d5b656de5b7d2ac47c994811d4e7b4bea9751021b346ed7ad7,
0x180ef5c726832033e0be6aa565969e9cc73080568858c1f1a521b29023ae1dc7da101f261a252047566bafc95aa5ace4f2d5ad71f6813e8003ad027f55e0cb88df1165d4fe36f836fdd6f2d6f3b535bcec0d6fc0f83b1fcea1ca8b46defadf0336b7b13419f0462787bf620adc3132f865ef4b9da7a5d8aedcfc0f87b1,
0x241a3fba541a301012100036670708bbe5c54305cfb20ae1e384fd9aecea9d268842acd7ff9e9eca3b11d77ae4f8013e840000a8cd706ae64d452db8b6f2cbd5976b2eeaa5972b2e365facb85b6c4a48c7280a2dc2bc29fdf659be1e58e4d064067c17cd4f453d8b2ec6ba78f8f4fef5f7a135def4f7b3f2761863ed0,
0x131ae3a271d58ec42b02ae6d691ea8a2bf008cdd91771f8347e512c8f0ba329c6409e87e4eb7e30a5fc62abcaa7e3955df1af8d9569567c6084de01d48108f2ea402dd2d46668cce98d36a64864d745a0d1726a550a814123480dded7d08000bebafaf7f195ad5e3d64f5ca0c1eb853a53241e646b80a26341ec3a426,
0xfb9668a5d208c87bb086a2aff74ee906030ceb83da41da731976f2f5bd01ce4f14bec97afee8b6b75af466465e14dd2390104ebe19de761dc3ac2c0c497c814366d5297196fd01c9bf4c9f60654fa833833432c32a99e1f93a9257e30a5fc62abcaa7e3955df1af8d9569567c6084de2faebeb479c79279679179979,
0x3a2a0fbc182ec32478da58dcc52253083e7cc567c6d71847f0ad71ea8a5a0d1726a55328141234817804c934ecf06f80c38c65e42fd6f6235a14521b614df678e8106c76b428a4300f79becf1c6dfb33eba175ec47cb7f1fbf1f6099da21380eca7b50d17b1662b056c09521972f90106b428a437f77cd8be11c76c4f3,
0x11b16b1745011ca28397ea5c75c2b9bc6bc59caf59e93d678a78bd9cd3064b141cbf52e3ae15d5e2ce57acf49eb3c53c5ece6983258a3ede704c67b070714f35b6d734dd1bb2fde5d3cb9c12f9f60e00e678a78f34dbdbdd20f6f380df3ec1c3ed426704ce1b3d59ab5ac9ac8537e237adf599d4d8b16ff16f09d45416,
0x6763a06235a0badf3987dc32e89e39fdb89ed682e826cc3cc6d745f2d1cb6b461f70c2eae19fc389e82b275ad05d04d987dc35d1de39fcdb1edebbba42b307c2728384fa0c0f84b8f19da7ce70be35c56b131d4eaa7653a79fac724e918e18b6f895e70ad0a43dd8d63e829e38dbf647ac72f3bb6279fb96793b97b9d,
0x1ed4f1bf413f5a04d19b065c46678ea78de129fd6813d66c197119c5e49c6f904fd6813b82e0cb88ca6434f1bfcbbd6813d66c19e02e711a56e15f5a04ee0b833c05ca614adfc5f1249e790927c676b1b3856b41747e730fb86871b279fc3b1c92bdb79dcf503eded187dc3f36dcdb0b2f66de9b6e65eccba9b6665cfe,
0x90f7605c42377eb24fe044248743503544267b9defedef3b0b7bd10921d0d40d510571f9b2ed685142ed7ce6fae76fefa4f6b428a170f0cf3a5cc98ba57bbe271d407efb39f1fd769ef01a4823c7ebc7c11afe86fbb5835733079e83b4e49c639786a028a0a8cd7004e80c7c747b5e39be1e5a0eb409a3360cb88ccf,
0x3c8689a061b75c33f06cec3f926e0cb5107a3d10b262eb9d33affafa15a5d787d34bb5c332584b71662cbd33d38590b10e7f93b0fe6886050bc8740c6ba2c79faf715f927cd3aaedb4634723a5204755d63a5055f908500522a49b9c9878e860204f88abd41dfa743f5bde816d96ff5daac42808784fa98898eba385,
0x2762037a21863a3f9e424eb40726c597a5fe4067fa5fa4ecdeafe6b48d9fc84af8aa7b165cc749ba8ed10c0ad10b28dd2367f299227663a4dd477527e880e3e34cae78749912c74aafa3940a93f739fd93df2f019fe97e93b3cd4d73ac977ba64bceb63ada7a509f5a2ca20c7151a742eb9d33a4750ebfeba037285,
0x4687c067fa5fa44fbc7d63e9d9e6a5e1b0e89a0619a34e99d73a175c35e78c9c94d1dd149f0dc4f389890da94089ea22f4734d6d168fa27da27d827cba6d18dce895ef15ffb9d415d27c9d63ad09b5b1d58eea9748114bae67d5d5d1a376987c5ae51db050bec9612dc598b2f4cf4e1642ce0d879cb5f215fe44cd31f,
0x4747b44327c6995ce2eb9d33aa759a3e93e11b2d8db1519c4492693f2e9f369e05636b2eb53c25ed9e097fcf8a5313a45780300900642b03f364e6bea6bccb866fbabd20bd12ab57b6be05f29b0a6d247b3bc472dd11c6d2a88268cdc44844e84a84e8074e3a661b61ae1be1ad39fd932dcef25d863940735df46c143c,
0x268dda0bec9612dc5a7a70b216d2ca5b215fe5071863ae424ebe7bd03b487d83e81f74b102a0e3b0d738297f92ef25ee4b9c97d92eca10c74c9f1a65738bae74cea9d668a3a87544303b5539e87d83e81f6a6b2dce40a762c977ba64bceb63ade996ca20c72f24f38a88b4f90d1340c0b263a3da39a34e99d73a174593,
0x64b0967f975194b9d9de5fcadf03b2b7c804ade8adef742b79297c52f631e88607f2569d6b8d3879d74bb6972d2f06dc6974f7a13d6d998e593f593f44c744e8fe7e7b2b4eb5c3cbcd5be07352eaa5c0db952fd31dde118f449b5b1d58ec828b356b327e89a18e89d1fcfcf736a863e196ef2c36e1930ca73dccf1cf,
0x381888850354f82c5f3b4e24e38e31ea1c41c4dd2398e658f8e74591c023fd4fde3e30101dec76814bdc9730073e2bdc4ed89de2b9faf715c1c6f1af1cf14f12b442db0c69d72f5cd2cb632db27c17ba06e7f3f3df049eb889d22b00900642ba254fb9abf29b491ece11c6d027acd9c44923ea891e5e2cf30fc7c79da,
0x469c61a7b165cc749ba8ede4fd126d14c7c98e2eb9d33aa759a28ea1d6237ff22cd5a506f20de89a1509e502cf6c0b10a76b2fa23297df3eb9f6cfb90bc86e6b05cfa2c4589d2237039187a060f8ecea58c58b22b39a6dea799b72e3232ecc5fa7171ed596099f195becdf5c66c645ee59cac9584714e5030fb866e91c,
0x475b6510638b4c54740c2c1b9da43e81f4a6b205ed6ca4bb28031cc21c17b966efaa3357d2bebacae9ca7422cc2a814a8b8f9c792a92b663c9d5fae0f7d919d5310ce898f18ebaa5ef0311aaa4910e21e24f0bd8709edb45748af915bb7eed94eeeddcefc98377b5c063dae17c1d7197d7a40caf6b7a568bc361eee7,
0x182ced13267e4ac026b2bceee85600c8563e3077fabbb8db8cb88b8f388b9ce4a3985e33442f4cd9fef8af0b93773a676441dd8b479866ec839551868fca7177745d6a9a75081ea443d54e1412349f449cf4beed102ba8ca5c94be2976525e3e0a7c5a66160ddc1b9dadd2eba5cb4b86979e7d4b981da43e81f481675b,
0x24ea415328e1802e840c1dd6819d2504db14cbf018f7d19c1c572e5ea39770eb40ce92827d2332c40bf3f3c1c972e5e839770eb40ce9282718a65d66746b9f3fad033a4a09b629963758f6319c1c2f7adbedcbb82817b068380e8e549656e8deebcd7b656af15ecbcb2a97a656c389e042060ed1ec7b4d938ce399feeb,
0x2eb2ba795af9d38ad6179e73263380d24042060e7c139659ddb15b11b16b14450452eac7285a47f5eaa6ab01a481f1b271f2cc827eb4bf38f9a6b6a344347c3aa20437eb5f8b3fce3ad0069d74cc0b45014bfee9edd751eeba660d5dbfccfc93751d751eb40ce9282784a65e6678f47f3fed1c0dc076b9975cc715d67b,
0x60729641c61030743896dc5b6365facbb597ab2e565f2cb85b6eaa597624380bdf4e316fec40b2649cb8dac3d386d7eb5c040178448a88bbc35e1d84a0c5de0621a4766a5750daaad24041f1c5d8cea988677d3a26369de31e9c5cfc2be01cbcf1cbb6de3af1abb7e15cbc6115f9db2e7e1408ca9ff3cfc09466afa57d,
0x12b3324dd5d6bc14df72b2a2a063bfc052f933926e3be60af284f738ee747161b2e2996f9704fe04f518eef1fd92b02da2fe21be860bf360d2824c012d9ba11a4ca9fc420643656e60c808368cba105c744e9186aeac160c5215c1bfaaf4d6b35fcd697dda3dee961e932c43b13124d0717bd21970572984aa1608b516,
0xdef4865c15ca612a85822d45a0729641c6103073e36c42c6b3a59d3b333a5d58ec4504550a43691fd7aa9aac069207c6d5ebd9b7a6da9b6a03bfd8c5db4f7d50f4f37bd37bcec55ef75efd5ef8def3b6d7bd43701a4808554f858f989677115114115418bbea87a6766a5750d2a9ffc779e987cfc8b0bc9331f51d4b2,
0x41cbcf1973f0bb0dc1cbcf1973f0a353e2b59cc98cf54f9f9f8ef2bc8023e7e4585e57f9120fc3a964566646e3bea318a6fb9594b8a6591e814be4f64bee7284f738ee72fc986109fd31dfe3d94578fc17e6c1a50498025b3742349953f8840c86cadcc1901091ed66bf9ae16b4beed1ef74b0f499621d898926838,
0x6093004b66e846932a7f108190d95b98320210307296d2c8388b51681c432e0ae5309542c19621d89892683887010b3f502df4f933e631b587a780802811f842f9c915117787612873e69ee90f555560621a481435f179d6b19a4f0b1f31272cbab1db8de22a22a8521b4aaa6a96a7df1b15ace64c650602103076c37,
0xe0ef5572984aa16313124d0719b1c3d9e9973f0a043c3750d386e7e7e057bde7a68023e7e41532c2f24cc7d5120fc3a964cd614caccc937575a318a6fba25b5654540c723d02972adf26725f739427b9c02bc773a38b0d9827adbe31c813e463c996f1ed53f353f0b5fcd7369d66be9ad2fbb43d37bd3de9860bf360d2,
0x6587b0de6e785afe6b9b4eb35f4d64e557697dda706fa06182fcd834a093004b66e846932a7f108190d95b983202100a408efa8a47723a1a31a2f433dedef426b89ad26b7defef47a6c1b242ad7c37f55c1de0dd0db34d6d468f875c3aa20437b53e65a0c55d13ac7545b4b296974da2439216c1518703907082e840,
0x29ce69773f15bd20b96f6a565bd00e96f6a3a4bc32cb9fa103074da4e734bb51d25cea7e34434723a91df5129023be1d70ebd0c90ab5f0df42060ef55d86e761a57021e1ba869c373f3f02bdef3d34011f3f20a9961792663ea8907e1d4b266b0a6566649babad18c537dd12dab2a2a06391e814b956f93393415eac3,
0x1626833b550e0bd732b33333cfd37ae084c7398e98e1b66ff58998a6770311aa50e7da85010818390272c0e444844e84a84c46cb9de2ce27a1739cc5d515cec8b72bd40e645143b35ecdf0f2d01081839f119d5310cefa744c78c5f1371c1cb8cea988677d3a26369de31d74a38b9f857c994811d7a19215688510af,
0x6fa7e12ae5fa49ef034021c9f1fdd2158dab79ed068d67fbc3f6bc40b479806321f7c5d89d8fe750e545636f62783397cf69027f0311a35a7b6a9193c3dfb0bab1c265f0cbde973b4f4baac819f0354f87b1bb15b1dceb58a1ca8a5d58e6266f3d56cbcf873665666664c7538c9c66fae758881396964f4395145bf71f,
0x47b3ef6154c2a64e01e3d7269993da4af8cb74aa8aaf2ab2ae4f64d33273490a5fc65ba5545579559577c603a91eb380a9b8eb3fdac76d1dbe22eceecdecbecfecd24fbc28b7f642378aafa55e4ab9e6255df2b962d55cf222af0301574183ed6f97cf6fe22eceecdecbecfecfda2f2f9e5f894d99b7dac393bae9b336,
0x2246901bf6ec394a5e6c2d67488e36ada43652031bd9cd3b57956af6f8d816af505c7bfd5b0479c79279a79679e7917997989ec1c07472bb2bd7aaf2ca8de4bd978af35e995e2781073c6f829aa904113046f0d9926e6b881a03246b705dc48e25dcdb962188881b29107b099da7f9066d3f15df3cd3ca3c843a787eb,
0x26e0380e8e57657af55e5951bc97b2f15e6bd32bc4f020e7bfb648f8ea59091a414e3941bf6ec8b82916b3a4495432da5ba6d8a8e9708e36813d66ce2249045136be99e8cf5a7b15d8bb89586b86e0380e8e57657af55e5951bc97b2f15e6bd32bc4f020e79753e974a102022899dc011e08bb8911131ba1b464115b4,
0x4d28212685132d908c2787050828f25d891a963079479e3ebcbee0596e8130db52a5ccb9dc88cb93618b270308e36b5f0272a3f0cd939928188256c443897776e6dc315f9fe016fcd79a731f991f8f2264e4af2322f2c83d515c531560640e14056d168f96e5d46a4e5548a091a406f808cdd9074f86ca4304182c35c,
0x3018e218bc9647ca281b290b1b8380e8e57657af55e5951bc97b2f15e6bd32bc4f020e7a68b8e0a15405114b7426c32c74e0cc0986ccb8471b409ca8c8256d7e7f805bf35e69cc7e7e2bc2f11a63c1ea8ae298ab032070a02968d4aa65028246901be02337641a69eb0f0fed7f5f7a605ee4cd2c12f905fd7de9817b93,
0x837c06f9466ecbd47fda7dc7bfd5ae9f0be9c7fc0839e89ecdcce9f4698f32814123480df0119bb22e9f0d94858dffb7048f313d8380e8e57657af55e5951bc97b2f15e6bd32bc4f020e7a3a7f2a5e30bb894637ca978c2ee24d071109d3e1b290b1b8380e8e57657af55e5951bc97b2f15e6bd32bc4f020e7a31b846,
0xb9232b26d020f81702a0580a017cb72ea4e514123480dfb762d1e6011e082289931ba18bb89514c37bf6c1ca52ec5cd8471b41b29018dece69dabcab57b7c6c0b57a8290742c11e71e49e69e59e79e45e65e41c07472bb2bd7aaf2ca8de4bd978af35e995e27810800227bb71f98843dcc2b1e6b20f54545048d2626,
0x253940c3ee1a0621080006ebc54e5006f75f7a7ff57626713b89c4f7e042000479c79279a79679e791799796a9932d90ca3984613c144528d4b194bb26c1e5177833d49dceed9f3d436a1c50f887f73119726c315c964aa0f0359c911e2b3dc2b563f31ef2fee3897776e1dcdb81946298b20bf67ecf50f54fd5979132,
0x6a9140a008f0448d226374306caa61ca52d14cbb8fc238da395e5b12c8f026d8a47d54f361934a5108f7b5818deceaf2d501f193aaab7803c7aec9ddc4cb74aa8aaf2ab2a9aa9f4f8380e8e546f75e6bdb2b578af65e5954bd32a6083058713c0840004f34f2cf3cf30e44cd960995becdf5c66c662b056cac9584744e,
0x15fae0f034fa98fa744c78c75d10cf4342a612a8ba0ca39828f25d890f28f3c7d7e05d4a425ebb915d574c2bb2ebc8ea9b502f14dd936a4ddd62d9601b44675e218f84eb46b5665bb91987bb92e180ab20d4baf716dacaccb3b995416f37013204adf3c83e264199c8de4658d3644f0afc03b45a3e434dc972ea35272,
0x1c7c08a260f3dcd7da3d99e8cf72a4133c669ed4f4dcd701203d27af9b9200b74a51c7641ef420009b4fa3ce99d53a4d14750e8217fe4a3b11de9eddebe813e8000de3c21bbbcb0d8c77a6b70c98697dda91ec7a6f7a7bd309baf1c743760d838541a2729c353dc79a6e50882ef61da864e327e93b070c2af5043bbcb,
0xa22ef0f0311aa409cb7555c9e22a4d73459b5b1d58ea7d7305e05242ad30cf984001d8dd3ebf82f9aa95f31d3d484f5816d32d782ddd34588b00e81da061000763709ec022bafb5381ed2eb80f7175ffbbf3aefdddf767ddb97608a260f1f27ea22e99d2fcffce84000f93e74cea9d268afcffca5ae5ab5ace4db1b93e,
0x1db8fc33ee178536a113cbe3d20cf8f6a53e3ca40f8f69fde3e863df6e15eef26e7242ad0d2279d5d3e8d1343f260357a8365530beeeb908191771f8c83656e12c8f4c1a753e7d53d068d67f91b3d331f532447d02ff9af40d80d5ea9baba9081922b845cdee318d974b0e2b8f8cbb4f60846dfb191bf9893971b587a7,
0x83258a8305878012d19434208256ce33f24140e080b1ca1311ec8289a0c4405f075c065fcbe0f45d9f9e69465594e57941545495654553976267bd71a438608a260f3dca27da8d9eaceb292de41293da692d2785e48362d7602f18c84da18286d5d64e026359fe7a99e17925b5602f18c6b3fd59309883444e1ee87b,
0x16754eb345344b27ce99d53a4d1ff9cb54b56b59c9e3e6c6e4fa89a111a1c244eb77ddb68ae915eddbc5d9114eeeddacbacfacb56a75fa0400bddfc92d9293da48283c10163942623c98c8379051341888018f6befe2067c32a1a4c82b04cf8810baeb11785212c13780802b0aaa501e9f0ccf9426e26ca8cd290cf62d6,
0xf54431937e19a0c0c450d57af66de9b6f83b6ce3dbaab12b19cef674dd2df195fe394748e7c162f9d6f1f857af1abb72ed8457e76cbc79e3f1d9f5c08bb02e9caf2598fe987e8deccaccccc8cc8bf5b6be7ec0673c29facb2c46df555f994180ed6f57cbe88cc5f7cfae7db3e9829e74c89638b3568a090d506e428ae7,
0x6b3b88b83aad8db42a1b6f5cf31d6fb5ecb90c6cf3032ec42ee7e0873665664c71e742bfb36370311437aa4daf264916b3a16388b0e6ccacc8cce4cb9631c48be12814a8a290cb79c5c7ce3c954959b12e5d3a81890e6ccacc98e695a953ce857f66c681d78f9e16359dc994daf1c72c8109367f9f114915c2f0942d2,
0x1ea903e14f136f7430dbcf5bcf3032f5ade76e6b7e00a4f0ac066b7ae376e9cdd3e8cf1e7e2cfb9ec50ee7accf9c6ec6da150d50e7dd520a69f3ce75bd1e3ca8a38c7aa9c5d58e7434cbbcda19d564bcf441ed346821e8d999fc0c4d8db42a1aa1cfbaa410e4cc89e7d7a731d38dc9b679df38ec4199f695a950afec0b1,
0x155b033a0c0f8bb13b6ce3e9c74395156f5c6cf3432ea65e8cbb12c19d3d38cf733f14df635e35439f3f97e411e9b1311003588f93e4bd4180e96d3d55a150d0bcf88f476d9c7d38f5396f5c6e5c6465cf3832ef32867a3cfc03c9efce1361e9ccf9de790677e9821e8d31c6e8dfeb13f8d3a71bb33fb1b82d0a86a873e,
0x271bb1a80e96d3685f7bb8dea94342f7f4e09b32b322fd9831d106f9b977c3f2a3f33f80e96d2633c99245ace858e22bef671bb1b686e35437aa0bd813e087a3609311003688faeef59e6c96371181b7bf5449f80e96d2633c992457dece37636d0a86f54179f1b9d6b1ace97563b11541f1b3cd0cba9fe65d4cbd197,
0x170ba17117472862cfb54f0a6e91c4181f18e385d42ebd8dd89d88174d1409b494e151bcc256fb608c1cfacf077837c1fe0c087043421e4f7693718d565545579557c614bf8cb712403a90053ddc45e445f845e93d8adbe26320dad3687d5cc046a8b10c4f0670197f17de4dc6b05efa76d3a07924fa3caf1cb9931059f,
0x1a26850ccc2d7bd74884866b4dd0607c3d8dd8ed8ad8ee746c5ac7516515f0362d6328a043f4fc4ce2abe95792ae7989577cae58b55747ef3c88abc0c055f00b0fedfe043cf01db58e0ffedaf7aeac67d830c9e3d072124127e25e27ed29cdc0f606b75edd79033baeeebc39a396397c798e98e58b18858dba27111631b,
0x2bd322d45a0719621c432e0ba59070f4cfcde4f1d230db44414ec285e43933d0a215a21651bc69a6489d751a268439658267c656fae8d90f7634aa34c2e826c865bcf52b26d89b7c6db1b6ba2f965cc98a0623797acd7231d2fbb410dc7a6f7a7bd9f9bc9e966d121932d8ea8b11641c20ae0a4391870397a676142f21,
0xed6c550b51ba6f0b1f13b070f035537c4d2d56084de3f18aaaf8e7c6cab7e3955e558480752043da3362706643521a10e087f837c1de0cf06416f62323e4c1621b6498665af20a48281c109a746a18aaca92a8a82af29cab28cad2bf260df37617804c6036959cf4beed3cb3b9fb5b518eb02dade92d1c05405159f30,
0x11a06d095be026d8a3e7e43ded61d4b2c550b514df70b1ffde837867b83d4d093165de136009d161e042000355a9ae6b6da049e74bf7e2a8df8bda82c3de2c3ff7dff79ff79a9bfdedfde53c7f797aefdfafdf60e1e06ab509cec7cff7c58f6c3dbf76da2ba457b76c681b409b6286cf566adeb2eb36b26b2ffdd4ec7b,
0x19f1ca0d9eba7ae1eb28d2e6367ee33149b931863125f11aa9df3a3848a062a161a0e1b24c362371a06d095be026d8a3e7e43ded61d4b2c550b514df70b0003e830467af84ea1b3feb3e1c3dd7759f706c930cf53424c597784d802745878108000d54634c684aa1618a7e22818b8c49341c3797f8dc77c5c532e237,
0x39b3e985ecf5d3d70d9c9ebc7ad1eb87ac1b3864fa4ba4da49a4ea4aa4ca4b68c78da59203006af5a06c840caceb8ddcebaf99e69e78a4c7a8780f03327b31ee4f5d24d275240f0243c6d2c90189b3f6b3e14bd370b553013088408017a024d4362d762194cc06af5206fa26360ca9fc503150b0618df02137afc67e3,
0x981da79aefa6815b5b5b7c63c337ed9f82da594b4ba21932caea8b11601c838415c1487582c0eeb56b53b12d72d726744303b4eade2a5f94b982b97b28031dcc1b4eb02da5f621be84da804f718f2658c744cbc18f46591965240c7c32e7cbfe1b70ed73b3aa06ed675ace18a176d4b1ba108fb6226901b2a99771f84b,
0x1a751590c7e83535f9ae565fa35c04fbbb113480357a836553e11f210327c6e5dc7ed3af1b2b770d712c8f3667b06193c7b715e0ae4360d5b0c87244db475734b2dcb11cfadcff96f2756d25d76a8fae31d0fb07d03ed4d6535f5a76b4f569e4cb18e8997831e8cb232ca4818f865c7208dfc371c7436e1dae79d9fd0,
0x32d5c2a7054fb55c8f5f26727f2b649029ec913a7063cc94b06d3cf979e2f385e7e46f5874c3186ea1b133e86ac38050b00f382b0c3242ad2ecf86e7b0f2b9f1d62e7b98369e8960e1e043923f5f4b26da3bfd1f86398c7d98f0b1f5639ac7b58f307d549acbae374de4c6ffe016fcd398fc2f23c82012d9af3579f8,
0xef8de05aa9b088402008e904087dc77701b3536eeddbb802585e4998fab7a952df87cfcaff7d3732a7f6c4c7444133710ca6640d80d5eafffd76a317aaf425380e1bb809ebb4483f1599926eaeaa6cba92be90ea591b8ef8840c998b8ab65c5c38b8317a31ab2a2a063816c73ad18a6fb8b8a65015b95a5b1b2b74ca7,
0x7f2b649029ec913a7063cc94b06d3cf979e2f385e7e46f5874c3186ea1b133e86ac38050b00f382b0c3b070f021c91fafa5936d1dfe8fc31cc63ecc7858fab1cd63dac79824d65d71ba6f399939ff35b0eab9f1b9fcd5c16baa89f8c48ced4326e93db5f49a64e6d5ec446e16a2c7c4cabbb2ec023ec3e066c694f04a,
0x143ee3bb80d9a9b776eddc012c2f24cc7d5bd4a96fc3e7e57fbe9b9953fb6263a22099b886533206c06af57ffebb518bd57a129c070ddc04f5da241f8accc9375755365d495f48752c8dc77c42064cc5c55b2e2e1c5c18bd18d59515031c0b639d68c537dc5c53280adcad2d8d95ba653cb570a9c153ed5723d7c99c9,
0x599beeb661c97e4c2fc1ae0357a8365538dae42064f8dcbb8fc6752d78d95bb86b896478b4e4960c3278f433a72f05721b06ad86766ecfb97169f1561cfa210e489b68eae6965faaf35705aeaa27e31233b50c9ba4f6d7d269939b57b111b85a8b1f132aeecbb008fb0f819b1a53c12b7c6f02d54d84420100474820,
0x660d10c2c1c3c081fafa5936d1dfe8fc31cc63ecc7858fab1cd63dac7871aeb7bad9eb77adbeb7c90397f8d70135eec44d200d5ea0dbed7111f210327c6e4cb65175e3656ee1ae23698e953b06193c7a3b44a7b46c15c86c1ab6186e615e409b68eae6965b97c39f895ae7f2d7aa3ccdd75b471faabeb67adc38ef5b,
0x4b2371df108193317156cb8b8717062f4635654540c702d8e75a314df71714ca02b72b4b63656e994f2d5c2a7054fb55c8f5f26727f2b649029ec913a7063cc94b06d3cf979e2f385e7e46f5874c3186ea1b133e86ac38050b00f382b0c3242ad1ecffae7b0e2b9f1d22e7b99139faa3ccdd99ba38c9acbafeaa374de,
0x1e2735705aeaa27e31233b50c9ba4f6d7d269939b57b111b85a8b1f132aeecbb008fb0f819b1a53c12b7c6f02d54d8442010047482043ee3bb80d9a9b776eddc012c2f24cc7d5bd4a96fc3e7e57fbe9b9953fb6263a22099b886533206c06af57ffebb518bd57a129c070ddc04f5da241f8accc9375755365d495f4875,
0xbaf2edfc42cce8203a60d3b2e4b6127b0e21c17952a080ea32b686e316da70e20392e778d78b399e29e2ae0b9ce54573ba2c8bc67513eb8a655c8ede6dd417a4af99dc2fa667934d2dbf5cb996999ec1c34938c551bde8a655c67934d25a81996072f65805ab87da395d95595995e24dd76a2c1a765cfa66b6dab070,
0x2f65cdbc82f70894f839fb9cacded44388f17bfbdbf7cb8f9775e3dbd1fe04e273f6cdfa67c47b2c02d5c3c66313debd714cab8cf2698717ede6db417a4be05e65d667b070f19d44fae29957071bedf6e5cdb42ce929e6770166fd7b8e7cb33a080e9834dc64b184a1cfd1cf91cffecfeb37966fc47b2c02d5c3ed5797,
0x878c22db5673e1c1c4ac4cc48c4e4494cab925ea6ea73f03781dc0ce07b03581bdd7303208372b847dcccdec0b570b0e270178fa0e98376db2599bb61c46a6e4106e95c7b0527319dbb375ba3760df7192c2ddb06a6e4106e95c7b71a798c069fe337f5debd719e4d30e0fdbcdba2ce65e667b070f19fae0e2fcbab97,
0x512b9aea56729e1b2902183cd55a448dfc280802b09439f6a1aa8d240af2a9140c3e3c3b60eef2b8557c0973fe1643e8aaa8dea9bc40ff65f66f6657306bb8edc676d98c1dd25b9bb173ef605ad83871151bd5377d93d995cc1a6e3319a2496309966f87d8cced9bfef61c006ff4fe8fd05cfcccdec0b570b0e27b37,
0xf2579fcbb1c08642bb5a4e0eddc7d1eb64fadac3b0199e1c8aae35bae93c6dfb0e3410f46e050e7c82e3576b49c1df2f7a3d05d3b4d582d6f35eda71aefd93c2c71c246e017157e22b85e1584a0633a43cfaaa6ab7a780d297c815fab0dc09bfa0cae6d0eee1dd48532727dcf7ab1a653d71f4b29a57745ec92fe2fce,
0x727b65293daaac36520ed18418108f2e3a84cfe301585b00c955324e2f081ea7728a0531d40513c10f728e4d1c67ad9831f78fa27d7e9fe9019070387d9fa34f882fd1af651b822f7de283de1af2f6340da081ec0c136c58d96adeb2eb36b28d88256c3ded6b0707c578cbc6de38dadd6bd19c3cf3dcf62bafa4e5ba,
0x2e1e04207b0e5c9f42cdc6f75e4bcf85b13c9dcb378f85d42ebd88f9776276205dfceca2ea28158d84e701081ec3a0ac1dc5ecc47b39f06f1cec69c49c71c51c63d438838ea2ba2854d26c04207b0ce73c04d3a404748f9cecf2daf4054a7103582f42f9f6cb325501abd4df654853a1b5c177125881058c355f55653d,
0x1c79f039e6651380b125df81081ec306f9bb181da79743cfc1cc20f0bb569eb4e5a7f73ecda9b3451d3b0dc1acba5dab269fa9302207ff3fe1847f089a4050dab0197f587111f781081ec306f9bb181da5eb7d6e5dce0b864a872472514b93e857038ee29d22a7bca79e4d1fcc58d340bb46c75d455f9ecd307528db0,
0x61abc29bf1181cf338e9d86b3cf9441d330dd34e5d3469d3a60d393486a7050dabfa99eec40dfad0136edff694c6b3fc308fe11348037ccc5ce70c979758387111f0b125df81081ec306f9bb181da72bb12b7c1f0333798d216aa64f168345c9a954ca0532bb12b7c1f0333798d2b41a2e4d4aa550f891a40b5536fe,
0x14bdd79727293a93693cf3f17bc7bd89feadc4f83135cc9cdc2b423db6cfe8511ba72a9fa15b9e009acaf8fbceef257c120ea46a48c30bc74ec37e0b874cc3560bb86d12cb579017f0d11c6d69a72e9a34e9d3069fda65a69b3c353824895e7bb1037eb404dbb18080801091fd29d83845ed1ec427f8fb69af51af01af,
0x1b36f4db732f665d4db332eb71dc73fa763a051b1d0310b26862fa290b60b4e99d73a1742f3e713be6eb938bc13ded4e07b01ee2ebff77e75dfbbbeecfbb3e6e4d3f52ff8611fc226901b9fc42064361d286ca434ed5abaaadbe3605aba94d06a0941c8290620c942538f6032fecf3d082438a64cf8b5eabd9786f15e,
0xf0ec0c46aa9d6214040fc7da9d96f3b553594d685b0b4f4af4b16e2c25a4b439659afa23a617cdb536cccb9fd3b1d028d8f9592b796c0a2b056979f29c1144e50e4dc43803bc54acabb8188d5221d0d4041cf262783c93368538503cf8450ecd7b7198e3a50fb5448504382f13f6cb1e1c8a23940c32e1f9b6e6d8597,
0xc04d7bbeeecc0881a0230101ca9801df5ffcff844d20373f895f48840c8734dc361d2dd4dea760e1c40197f67932ab2bb2b44d0304180839e395f42090e29933e2d7aaf65e1bc5792f75e8bc469b6774e7dbda845f36dc6238e3bfd971b68582653df541e92b796c0add138933014560adee91cb4529c1168eb0a2704e,
0xbe28e3c397a9d54eca74f23b2c93a463862fd6636d0a43dd9a7d886e46e61c43803bc5fe6e9595760151672584b71662cbd38590b5fc92156993451bfea628bae74cea9d23a8741e2cf95f355f041d4a3779bcb6c495f42723e867b6daed13ae15c511cf60b3ac9c2e7f1af46bc1acba53a7da4bab9698eaddab269b55,
0x1014e95212911df8a9b54fef3eaaa032fecf0a38ec15d946866fddc495f43ea373ae15c73d82ceb2639ff0ff8d7a35974a74fb497572d31d5bb564d36aa835d7bbeeec40d0118080e54c00efaffe7fc226901b9fc42064363f3724b79fba9bd4ec1c0065fd9e39ef42090e29933e2d7aaf65e1bc5792f75e8bc51c76,
0x10c86cba5ba9bd4ec1c388032fecf265565765689a0608301073c72be84121c53267c5af55ecbc378af25eebd178a38edf93efc0dcfe2a6d5390819114ef3e361d286ca4816e1370f781767093a80b70c9f49749b49349d495499490197f67851c7613eff2617e0d706e7f46d721032339346363f36032fec75085f9b,
0xa5655d10d805c8d459c9612dc598b2f4e1642d7f228dff490ab59853159345d73a6754e91d43a0f167caf9aaf820ea51bbcde5b624afa1391f433db6d7689d70ae288e7b059d64e173f8d7a35e0d65d29d3ed25d5cb4c756ed5934fd4daac04d06baf77ddd98110340460203953003bebff9ff0c23f844d20373f884,
0x3e92193dc3e4a3e3b78a71e545381767093ac7cf80b7949549d49349b49749f490c9416e67d89f66f8a7b652955b8f6c7ba3d51ec5560901e9204d5b922a0a128b031109f3fc1b5c0197f678785e48362d76d75c84da18fb70137a9be28e3c397a9d54eca74f23b2c93a463862fd6636d0a43dd9a7de21c01de2ff37,
0x223de03a92d2605b8ba299e3c27a7a7fae9f5f3e67d9471d84fb0197f67982dd28b8c813d28020c744405e8134c76862ea3a31e399380f38dc065fd9e68a71c1fc5bd8a00831d11017a04d31da18ba8e8c078d1f2f9fcf9f416e032fecf0a38ec67d89f78eb02ddb87c76f14e3ca8a702ece1275949549d49349b49749,
0x5febd2f7887236956e1af718b73bb23df392693eac6994d7c52f97abba2f440f918d367e081739812b354f3fee53c49246efcbcb20dceb6ccc7c04f6535e3cd35b4da31a21a391df0eb8760c71d282afcad89c30059c9e82020b7ba37c4503015309542c526249a0e09f39efc9837c068c7c66ec8100d1f0d1f9551,
0x42b93eda1487bb02e211bbf6c27e52764afc30f2615349b47d82bef9f0dce241100c532aef5cf6033a4a8879b1361397b03606857bd9ed260a9e8c42a49425f10e4d184a84214013409c6c2c4c0c744405e8134c76862ead50e8f5556f5800cbfb3c4180839ef42090e29933e2d7aaf65e1bc5792f75e8bc07c6496c7,
0x7971cf6d13ae059d64fc6bd1acba53a7da4bab9698eaddab269fa9b5541aebddf776206808c04072a60077d7ff3fe1847f089a406e7f106210322d03e7c6c7e6e4867d9471d8503823f3e07c64dd4dea760e0032fecf289a060e7bd082438a64cf8b5eabd9786f15e4bdd7a2f69465594e579415454956545510b7cc4f,
0x543704d63480968c80047d15a16fbd536eb94b29a53ce91b0cdc9d80789ab69d8b2f4cf4e1642d1c82377f24855acc2c9a2eb9d53a4750e99f7c157cce3ae58d2bed8173d3d74a3ba7173f0b44d030c043c67c4085c45e14dd653ee38e86efe490ab4c9a591bcfef3757ccfbe083a946afa13902b1b0fa96d8922b8a2,
0x301005c33259da5553544368b7c069206b5cfba6b85d3c3b1940cc9e05cf4fc73b278173d3c9c045d8f8d85d3c339965cefabf3ea2dc53443299e03480968c808234fc040178561280a2bc29ba37fac4fe34e9a415db388d2bed8173d30cc45bf4e022ec0ba786618157b2e77d459516f80d2025a32020443e3d3899f,
0x3bb1de14dd3189bfd6266299d3f8d3a8162743dff9f3f9f916ec2dcd29a924db180968c02b2781203c3934612a0a3409c6c2c0c4405e8134c76862eab4b2433ec503837530197f6788301073da519565395e50551525595154f603258b3580dd0d42dc85bfa16bd57b2f0de2bc97baf5845e048714c99f1319f50499,
0x3d1af1a639266020094096628ae63a63bb1de14dd3189bfd6266299d3f8d3a81627701a482633c0ac6c324517e5d593f69b5518080889a406e7f108190d95b8017dec064b166b01ba1a85b90b7f42090e29933e237baf35eabc57b2f25eba9bd4ec22f00cbfb3cfe9ccc9c6821e8d78d31c93301004a04b3145731d31,
0x5f66f642067b2e03dd95d946ce1178065fd9e4a6812d1879bc27bf9fc1c62dd5366a4936c601593c0948b79200b74a51c76140e084c479207268a828616e94d0270b030cd3f10742bc0d395764ade35eb3d278bd9cd3ba9d83845e0197f67929a11a519565395e505515255951548d80968c0c962cd6fe9ccc9c6821,
0x187276b6dada66a64a65a352718e3c3916093e9c64e3479593cdf5ceadc371e4d3d8ec4eaa433a0ed38cce46e80d176817fc250e19e041a330a6f71bd5204e5bc2c71c250e19e0411cddc3b50ee83b2c6aabe5570723db0f6cddbd76ff65f67765766ec7c5ce732202744447b654545729dddb0f6fddbb76c52805ffd9,
0x149980802096e6bb38e8db37cdcbc72d02a4ea812ceaae05fe198f4f01a482847ce5796c66ba1974e137b558098811134820bf7530197f679fcd9471d836520a0704213e50988f243414250e0634a32aca72bca0aa2a4ab2a2ab3d3bf4ce3410f46922ec68537b8db4217d84be7df5493301004a04b3aab8663d3c06920,
0x776bd30e137b55ba9c384b31fdd99599e7ea4cc051582b1c6a0ed38c7585139430db145731d317854718c50122e9bfd6266299d3f8d3a81627503121c9dae6679fa71a087a35a352718e4998080250c36c96628ae63a62f0a6e98c51e2f2cdfeb13314ce9fc69d40b13b20be6920c0c420cefd3043d1a63bcc58c42fb,
0x123c90509418d28cab29caf282a8a92aca8aafb52d3569f131d4217e6c053a514af2e5f13c086420e3476b1d95131df44e6ab947751329faabe476313d4dd8c12dc9338b7405f037433845e94d08025a37f3651c760d948281c1087b942623c91505094581888505f0197f69465594e579415454956545503481ba1b3c,
0x13c95cb8cea98898f18eba7e19c2fe670de9e7ed47888fa2f21c9444f3ed03065896d450e64b3b56b591432d356981d8dbeb3d628ad47ad3369c74ec343a661be1ae1a8fb9702cf06b2e94e9f69969269fa904912b98110340460202005ff0c23f844d203692df417c0968d60e1c48bc032fecf25349b38a0706d3426,
0x4611fd60e117b3c94d08e8d17dbe2ac4ac52c62c59171faac38ea173cd1bb52584b71662cbd33d38590b5fc92156b30b268bae754e91d43af82af99f03a946859f321e62c98681a8c0b2c132e3363343847019b93f133e2ee564ade5b022722b05677568a53822d1d138272818652dd10e86921b699a6a0c0c47c4dc7,
0xf376c7b04862b92c2ddb1ec12776c9666ee4d704a22b94171a09a6284fa760e1fcd9471d836520a07074a32aca72bca0aa2a4ab2a2aadf3c0d4bec25ed996c27310be0cb12a2e92ced5bd65d66d6450cb4d5a6d11456a3d699b4e3a761a1d330df0d70d059e0d65d29d3ed32d24d3f52092257302206808c040400bfe,
0x5dd5a294e08a2704e872cb04cb8cd8c8bdcb39592b796c0a2b05611c5382289ca00899cf987dc37b22660912e065c469ab1aa6176271bf413d87130311aa44283ad026ab812c8ae633b743eb59facfa5b9a997d94f50be50becd90e5ab5acf3626c3ded6067497eb3d606d61d6813f91825d15ce69c4f63d825515c96,
0xf18eba38521eec596e57d895be0f9f90ea590a6fb906429159a21a4c49341c054c2550b184d8424c013a1891790606a96f044ef790a739e433a7de42be5ee0a36a761fc93ad96f44d030881f3e9ee9686f0140709f58fa7679aa837b9ed34439b819cb2167cc8798b26a3658265c66c644744cf8bb9592b796c0a2b056,
0xb94d3c5652e299605b6310a654b7e7204ab5d50ab8de593ad562d92be94157f63698dede7956833c737ceca570abac4855d0eef2f9cbb317d8eb4044f8c727d83c9337028181397b6aaedad8cb8c8df66fab7df19099b2ce8d864fa1bd837a05d5b29172676918664cc7d5375754540c71b572754f7eba98e86898921,
0x2f93031bd18d10d1c8ec1893ac74c8dafcad89c3005185f0f3164d454f3db2bc433e57322fa00d01cebae9d6f9dc67bfcf130ffa603044107e78820dcc1ad3454c5ff39f172e7b17749666ea756186da001c0cf8c373b53c59c52a0d139a671f1bcc6971e69bd91961795fe6f5e6919d50de326566646e3be5365d576,
0x961792797f99ac2995999152df8dc77c61a144896d59495f48b8a65033965c4bd29219ee4095639be76baa1566a2a55f595fd8d8c65c3334a27da54a7b0ef8abac4c55ea55745f2c693fce38a75c1031020a0610930b784e5edaab498926838db502745845e6f40b8eb2449f5cc178176e3c5759ec9d2fca651c3005,
0x44adf07cfc8752c8537dc832148ace53510d26249a0e02a612a85803e324b7613610931d1988830354b782007d59843078a0622fb484a013a222a5b80cbfb3cb08bdb3db99711d431786dc1b4852b51b53b1d343665030680e600bf4eb301cae60d17f887cc60ee92dcdd0d76d7b579dae90f9e2aa99a9c7c8c9b78153,
0x65344adf07cfc8752c8537dc832148ace93124d07015309542c01f1925b96f00fab30860f140c2425309b0849888a96e032fecf3a345f61117afa6e13612ce52ed9d30bfb0bede817384cb7db5b197191becdf56fbe32133659d1b0c98664cc7d5375754540c71b572754f7eba98e86898921e31d7470a43dd8b2dcafb,
0x461e4c290a8b3b02b0e5546711a560e2b82e7c57b89d825b13bc565ea9ce8b22c5dd8b70bf32dcafb12b7c1f3f21d4b214df720c8522b3a4c15207c649250916e5bc03eacc2183c90d184a842140112871b0b13031d11152dfa345f610e1178065fd9e4a6df4dc26c259caf54bb6708e368e17f6d6c1c265b95f604e8,
0x80a263f96f1b3a8d4eb6abcf5cbe4f9f54e2ea359fe38ae463ff9d9f2dd58c0404e2bfe7659822fb4b6d59e20cd5941234908be2eb548742d80fcd955902b1b55d781acde1319cae63dec1b29050383f0be10a68e108406a9c408c23fb4a32aca72bca0aa2a4ab2a2aaa327ffddabaed2dcc1fc9837edd80d223e2d1e6,
0x6fc1ea8a19bb20d34f49026add218c83500a9b88d36c2a9849029ac82838cca9948a091a4fa722f8c7688beb638ae9925e2104538284b83d59aa36ce72dae1bd3a8026a1ecb620de761b290de91af48bf0842075e8c9a5204922f843da3234db182c43dec410a0f0547390819561a0230101b74f145d0bcf9bd55c75,
0x869a7b42000aa351721a2d2c9148ca727275323689f98087aa81cf57039fbc097e083f4efc1477511bb96e835794c1f7833b693f11a4202994aa3516805615206c0b15c57b67ca12bf00e665cc3d5145dc7e105d219bb212e0f35f61a69e9204cfe31c57b546800169f4efc14775ba08ddca32c748d5e5211961027afb,
0x72862a985bd88248b20a0e332a452ca72bca0a92a106e502da293963e5f44652fb17d0bef9f5cfb67da85658f4b1c6cbeb2dacbab2f163a2c733ce28dc42ea5a99d31a664d99a332fd269d73082e9041a8bed027763d515752753b52352952518726b2683372c5319bb2ee2f9c5e4ebe0ebef6bfd97195747d4ac27317,
0x5df29b2ea4afa42ee24299ee2e099585dd18e69b9060089828186838fa1d3a20a6941b0e946b9a943622f843da3dec410a0707e5b96f7519e7bcd3e359fe1134968be28beb638ae9925e211a519565395e50551525595155cf5a0cf55407521a2fca2f80a9b9ce5a18d0e6901cf32df6799fbb39293db3b65c91a6d978,
0x98725368663b68b87711b5055f97d127d433e3bd82289b406d5d343cf70c289c96556af3f16aa80ea4f45f0874f1293db3b65c91a6d85530b7b0a0f0531ba1b4141c0c3a2fad8e2ba649788d76a15570cf7a60a96134b15b944d2261138898c760763617d04581f2f3f15e478641f3f2d5af7f9bd4a96fc498752c8dc,
0x1e4b5f71481e2882ab319053653e9df82901903664986f0c118cabb70ad1786c364db9ef3459f7c10d9d62fdcc715cf27d814b17e6d168947623a80ae0d93ac74766cb7cc5fab52b5349da4c6d66d018de8b8749d63a646d7e4016527c9b90d732e23a862f0db83690a7606cf13062fd5a95a9a4ed2636ae9a1e7b944d0,
0x3b45a254df2dcba939450296e583d3d3945022ec4d985c3c32a6e8eb0424d0a265b211bb946a58d0cbf0bcfc779e9abc8f03cf4d1a8c9a92c1f71dc88cb93618b27036bee29c14938eca551a8b90d169f4efc1480c81b324c378608d6e1840004b3ec5d1f2cd1409be56ee5318be61a144f71dc014f119726c3164e06,
0x1d20ab70d948b8be0cde6c8d36d64141c6714519f79e82a19a74f68c82141e0b4e72ee3f46cc6b3fc22692717e9271c9d3d69cccb9841748206cc57e012ee3f097078717e0006c5f1ea8a19bb232afcbb0d34f7b2b8b7ccafa3c655d1f52fd0949ec583315bb26dd739db2e48d36c2a98591aebe44c9c919593bf0a0e33,
0xfe2bc8f340c10602100005329546a794d6805615206c0b15c540640d99261bc3046b73fc7e3d23c855e68a43dd9486d24017108ddd446ee5ba0d4b1a0fbb690f3d346a326a4b07dc772232e4d862c9c0dafb8a7834c08400014ca551a8b402b0a9036058ae2a03206cc930de18235b893d8047d9a73e1e2ee3f46cc44,
0x75d7c89939232b20a0e33da2d12a6f96e5d49ca28246902f946e51318ec840e0d00b638ae9925e3009eff383d3d3022f17c027c5471c7aa22d3619a19c1933ea0ca9f60664fa34870c0c613bfa209dbd1293e3af1ddd1305d05d483c772232e4d862c9c0dafb27a09545d20fbfb517c7e32f51a6fc2f3fc02df9af34e6,
0xbc36cc3686e61bc0540501ce0da0e3b15f685a4cd2656b56b443b5984cfb2584b71662cbd33d38590b0bae754eb3453451d43a0d9982dfca550c30328bbd0304e9eb4e665cc20ba4f8be57e012ee3f097078f17c7aa2866ec8cabf2ec34d3decae2df32be8f195747d4a4a4f62c198add936eb9ced972469b6154c2c8,
0x1b70cab08de18c3664cbeb853f0bcff00b7e6bcd39bf15e47817903406f2efd95c5be657d1e32ae8c6a32752fd0949ec583315bb26dd739db2e48d36d91aebe44c9c9190a6b277e141c67c531560640e14056d1689537cb72ea35272aa65228145b1c574c92f19b591bf39ee65e1f726b69af7a4b460b14774b296ff2f,
0x4840cab0912f840ebda0230101113482adc3652612f81d8db717c18b638ae9925e322df0016946e0127b0083b28e76d1908195611134884be04beb638ae9925e336a263dc75c3a4eb1d623720abf200b04bf56a56a693b498daaab75291e5317f42881e3b8029e232e4d862c9c0dc96bec9e82551741963a7ed463b,
0x9e57b95ae5639596ecdc91642a450993863d75cef9d1840ebdac23010111349aadf897cdf021378324d25193de56795ee56b958e570c9fcbb8b92dd9b88d36c4124593bf0a0e332a4502993d9a4de56795ee56b958e565bb3724590a9141234817d12fece70de9d40132dae20de76a1ecb66f098cc1621ef6141e0a8e7,
0x8f6319da3a8ce515d79bba4fdcded276e6d693a32a85f293db36949c395519c4695cb37a959122cd98c1dd85192dcdd10097184389fe73856b8ae09c2d1c5324bc45459d815cacffab8de81f0d25a9cb3ebafc18ef9d1d61103404008d67f844d26ab7d25fa49c7292fd3abcf68346b3fc22690d5bcc1c9ecd26f2b,
0x80e41d038ec300b0d0e5aa5ab5a95a9a4f90f5ae3ed08002ed3afb76bc16254f44575b59b3c3ee4d7bd25a305b4b296a2c459986d0de02a0280e41d038ec1a71864dc86d5ae81840cb5eb54b56b52b534980466f2a5c6bb50aab7a669192ffc57625ffc5d84e44ad159d37989e95bbcb716102bad8e2ba41116732c6eb,
0x2a5a8b116c85c0540501c83a071d860161a1cb54b56b52b5e43d6b8fb420003b4ea03a799cf82da594b51622c68dbcb3b9c0720e81d12a76634c257c566cbb32dd45297c297cc02c3438fb420007e8e740e37ff98a5feb54b52b5c7da100002b79ceb68fabb59b31194bee4d7bd25a305b4b296a2c45b215a1bc05405,
0xe6cc4652fae7db3ec16d2ca5a5d51622d90a03907082c0e3b0c02c34396a96ad6bc87ad71f684000768ad3e5a782da594b51622dab9c0720e81d12a76634c257c549e3dd46a97f297cc02c3438fb420007e8e740e37ff92a5feb54b52b5c7da10002c27ac0b69c5e3cffadc76769cfabb59b31194beb9f77a4b460b696,
0xf5ae5a978b7de818400137d9457bda7e44f3eaed2c0b6b367a594b68180837cbe88ca5f62fa17df3eb9f6cfa502cf628dc42e81da83e81f60b69652d4588b10280e41d03a254ecc6984af8af475d46697fa97f1f05868740c200079ee417fe4697f402c3430004dadd1c32dc5e3cee1930ff5b8eced3b98e39e7d5da,
0x5c16c16077213b1ad52d7ad72d4bc5bef40c20009beced43a73e982ddd24334588b1a3780a039c16071d912a5e24578d3bf212be2b365ba8bd2f98400137dbe4fd450c45d73a6754eb3457e56c4e1ffcdd2fe840004b9e7d5da3e9ee9da5f11973eef4968c162195754588b642e02a0280e705b0581dc84ec2b56b54b5,
0x1b3ee42f212758ea8b116461c0e3b0bc5bef40c20003b53d66e7c1f60b77490cd1622c68d90280e70581c7644a9ae71a77e4257c566cbe8eba8c32ffd2fcdf6610003e4fd450c45d73a6754eb3457e56c4e1ffc832fe84000c89f7d5457a1274be9042977b4e838fabb4a4dc4662fae7db3ec16ee92195754588b64280e,
0xc0e3b0ccb2f3e8712a12be2b365cc754cb75115eefbc65f0cf3357e46ac1144daf8dc5892179bb92f984000d3d78dd3d04d95233d99eac6b29d3662f90600bc94dd826a335040f267e46624aa1c21f068c7b061ffce017c802f684000f9351021b4e534bfeb6904297692edb10e79f576b36797d1194bec5f7cfae7d,
0xd791e7e8f85e32406cd4c7cfc8b0bcb56bdfe6f52a5bf28c5eabd094c752c8accc8dc77ca6cba92be92c6b29e67a33dca904dd3d78cd3d56795b64695b14cf71452ca5c132b0bba31cd373f7163177120d9480c98d81cb40fd0e9d010e9e6838699f7f6d467233069ea7d27bb48e9c7a7f7afbda2c458d1b9f912611b,
0xbcb716102bad8c8222ce658dd63d8c6768ea33af37dcdb7368caa17b66c39551cb36448b370a310097112fce5c50b47162ba2a2ce28af749f693ad27ca4e949ce234af52b3183ba4b7374c21c4ed15b856e09cc92f1c0acdf70637162485e6e07961265f289a44c22711318ec0ec6cf59efc82012d98bcff00b7e3bc,
0x32e3738028f9785c9b99c16aa6c2634a788c70861f117f17c096cd1e430c835202100070685328545ea52374ded7dbe35f1df8cfc72aacab3e3155e55f8be2bd32fc57610e9e021be0e5e45e79e49e71e51e5db5b67396863432527b18addb3b65c91a6d978ca18aa61182c43dec410a0f0531ba1b4141c0c592fd2b7,
0x41e9e9ca28117605c3c34d99537475029d7b041810fb418218420008f2bcfc179fe9f4c3665fd18f393f958a8e6e755ce05257e01c71f4e7e28639eac32ee3f6a8a737169897079866867064cfa832a7d81993e818c277f4413b7a2f1ddd11e64a4c174142cf4dd03080035c60cb0517b163e26609c388f1b71371d71,
0xefa3f4febfd5da75f6ed782f6b6a57cc75816d66ccfa77a4b47015014ad740c20774c1601c7678cf953fe13efa3f4febfd04e7c71d0dea88b4cb241eb0cd0ce0c99f50654fb03327d03184efe88276f45e3bba3ccbe60ba0a6100007809545d0b677e77834f4cb91938346a58394e298ab032070a02968d4aa052dcb,
0xb5aa5af5ae5ae768d6ff3a27a6cbf11b994c56ec44a9adc3c04aa2e85b30e003652ff61439d42877e779e9abc320d5eadfc8e45823d515c531560640e14052d1f21a2e5d46a553281412349abd8ba99c9a35a5e0d40d92131784c8c70f02100009525441483904a0d41682a574160c0df0119bb2649f198b0309ec2b,
0xd41682a574106f80969c92ecbe1e025517483ecc8357ab72bf00ac11ea8ae298ab032070a02968d4aa650285dc7e1234825c1ed5ec79929175526e97d22c67268d69783496bc8581dc8649a8d9d9d6aaaa99a5e2df60c5f6cbec93a1e04200060c0df0119bb25a5f2c9a97f597f0fa65a8b116b0ccc321d03b196ad4ec,
0x73451d43a5f9ff9f65fd0800223458f89f78e7ab71371d7197100a3e7175ce99d8412b7c0b5532783d514b4ca05048d20a48c70f021000037c055ab106b7b1acff072fb8781080016958378cc58e0ae5c43800dfe9fd1fadf533b2975b7f61439d42877e1ef9a332591608f54545063429f123488c12a4a88290720941,
0x8227a8aca2b85fd0ba7cb23aa1d76c56d79831b3565b50f762bcf5386cb73de599ad181adefcef3d30d43d515c531560640e14052d068b9352a9940a12685091a4265b23205f5bd88ddcba0dc6a58c24aa198d068c7b0619df71cbe9cbeb4bc1a81b240986fbcd6fa04200060c0df0119bb29b491df51175ce99d53a,
0x2641a8c1c3c0840002549510520e41283505a0a95d05927c87c1a14ca551a8b90d16805615206c0b15c52c1f23e51ea353466f6a5ced50cc0cf82b6b6a565970cdf367a5a5d20e10530073a93a74315c227044f51594570bfa174f9647543aed8adaf306366acb6a1ef9e73d4d07d563a31c3c0840073a93a74315c227,
0x112349abd8ba99c9a35a592131784c8c418188e1e04200060c0df0119bb22d6ec9245312d8c70509c210c0ed3769d7dbb5e0a8e35d6e1c6a515971bdb6b7ae5f565f2e5fad6f05bba4cb51622c1c47767d4b82c77755c01c43a07545d11d8d6a96bd6b96b216851adc50e750f227a389bc82547aa237b742d9df9de7a6,
0x1ee5fd0800313198e49db306f808cdd916b7fc98a46adc041bec84001943ea799b72e3171ed755133658267c66c64471ef713332ed16bf96c0822242cbdb6cf2b25629ca1c9b88510b55492d5d72eaf8bc4eed5156154157e55e56e5617bcf41c478db89b8eb8cb8f447fbe2dce99d846f02d54c9e372f8f5453532814,
0xa41c82506a0b4152ba0969c93e0dd0db836c1ce84f909dd73fc152f1d9f036d4af84f3e95e5fc05073a93a74315c2fe85d3e591d50ebb62b6bcc18d9ab2da87be79cf5edceab1ec63a30ed30ca0cf828f4f6b6a57cc79f95816d5e4f40c37a4fa7014b450166d018de8c68868e47523bea3e1d70ee82bd0f7a3d3d7ff9,
0x520e32cfa77a5017016c3632e76f9c59bbcbe6589d63aa2c45ab5b90e461c0e3b075b8711dd771b71371d71171e71163bbaae54533ba290b5b6842873a878389bc82547aa237b742d9df9de7a63df346648f5f23906ab22c11ea8ae298ab0235390385014b47c868b9751a954ca450288cd03070f02100009525441,
0x1836c867d7f772f9f9b52e06dbbc231cfd032c057e75bfdf6760eb7d0807698657a7e0a16678fa95965a12b6b0cb70c98723d8f4bef6f7a7bd9f9bc9984eb7fbecec1d6fa101f26a204378e34e7d5bd38b56f6da873f415ab106b7b1acff089a47e5f21000037c05695831da619a19f05071d49752b613c9c3e5fbe5f,
0x1e8333da98f18eba469e8690cee26a21d9939a3890a832f7c9adb3c42885aaa496aeb97762b5f1789ddaa2ac2a82afcabcadcac2f7de39eadc4dc75c65c7a26d6e467fbe2dce99d84e696f02d54c9e0f545794da9940a091a41491883038781080001be02eea230f2dd070508651cd33de86b5488490a0f06e86d8e97,
0xc90b5be87810800183206f6cc1be023376433de20d6f642000d94f377fab9827771b71371171e71570ff7c5785c9b99dd10e45d911341eb6d0850e751c4de68f5446f6e85b3ef3d32b8845e1e15af3df34664724643559160f14c558190385014b41a2e5d46a4e554ca45028e1e04200012a4a88290720941a82d054a,
0xac8f296bb7f61439d42877e77864b8843dcd5d9fe41ea8a7c8688c12a4a88290720941a82d054ae823376467b135f2d357b5cdc2778988affa66e285bbf0c8992c11ea8adc972123497add867f4f655bd3eb738b97a8bbe9ec31d9e3cb20dce502cf7963e99470c1861c6fb7ff3fcbe7adcb4e499e5fc4c6635a5e0d,
0x1f86e39046f40c1f04e38e30e353a96696769606a9439f209b49c6827b4e209ee31d2a7ce6409bda469554800280ac2f5ad787573ec69e849ef13d227084f635ff4d828fa9bf26dbebec18f68c1ea0de8bf9174e5916c08bed5723d0297c9fcaf91bd61942bb9e98750da2278596b6a827e8c7a78f210004b2f8700193e,
0x146682070f060c308fed29d94c00e54c602037eb0868348400189b40bdadfeb75816d36b72195745a27d3bd305bba4cb51622ce0b60a80b80a0388740e2b53b1ad52d7ad72d7257c0fbd0308000257ca63c4c7f86f457e000db8fe2bee10a69a55500501584a1cf90626a38f75b275c57c663b4c75b4e735ecd77d347d,
0xd836f432ff067cc1439f6a14176be0437a3d3d7ff9295f12447a45918cd27b912aa0b9ccf89e257e8c7a15439f4be02692b54add2b104ea15dda84951b5121c006ff4fe8fd6fa33d1464a3ec5b11e5282e7dafb0281dbce7fb61e141e08d37a5e874c2f4b7babd2cd81ac79e966947f7493096f6e5221aaa71e1f649,
0x93ac754588b20e105b0521c8c381c7634afe81809223d22c8c6693dc895505ce67c4e12f4afddaf8108001bf3a03ef1e9647e495fa59da429ad51a401405612873ed4280953cc57e647789eae4146766677f463d8116725396613e6e70294a6fa6b561a764beed27375e99e8c7a7f7afbd49ae26b09aef7a7bd8d1ec9,
0x4657c09a4ad52b74ad42b092a36a243800dfe9fd1fadf467a28c947d8b94a0b9f6bec0a076fed87850782e5234dc3a6d3166669c0d9e563cf4a3fba4984b7b79ed4afd068c040400ffe7fc359fe11348fadf1366b7be533d22be8cd070f02100030640ded9837c0466ecb136fa68fb40bfadf75be9652d2e9b455d196,
0x190385014b47c868b9352a9940a091a4d5ee0b77499c9a301cc928c3070f02100009525441483904a0d41682a574106f808baad2b0622d45a0753371a8c8b078a62ac0c81c280a5a352a9940a1268515f80448d2132d91771fb57b11bb944b83c67268c6a58c3cc94b24878479c2c361899f43210000baad2b063bae0c3,
0x104651b3b2657c5d4f5bad2f06a30c1c3c0809525441483904a0d41682a574160c81bdb306f808cdd93a8f47663a9ec5967a2992277c5425625469c6193751d80030db8067f329ea70d98add9e599ac89754535bd0ce0c8711ddf05a883c90812a3d94b51fdae82873a96cc2877e779e986a32791608f545714c5581,
0xf6cc1be02337648c418188e1e04200060de331631ba1c4776a20f242971ff4fe8fd6fa04a8f4cec5d94b51ad982fed741439d4b66143bf3f1de7a6348394f7cd18d464c8b22c11ea8ae298ab032070a02b68b41a2e4d4aa6522814123482f5d36ba1b045fb24bf261c8f73f25a724acaf8ab66322e0a45d2a912611b,
0x37d8140ede73fda45bc3c7a3f22ffa3141e0d2f43a6d36af59a70358f3d2cd28fee92612dee47af93393d92c9308443554e1e11e70b0d87ac3a618c365fdae7133e8741a30101ca9d94fff3fe1847f12156844d210b28dbeb7c4d9adef94cf06ca4d95f1a7186992274f453d8b2d663d996a65f4749ba8eba8e1b740d,
0x6e87fbd872aa3ff4fe8fd6fa463827e747a0ba8b32a26a271a163933e631b5967436ba31d1991900b11491511778608abc3e8561d61285c6da1319a6ce90d55a851d4d26aa913cc27424ef09c413813495aa56e95a85776a12546d4487001bfd3fa3f5beba9b33d14694dfd37323251f62d88f2963060b9f64edd83ab9,
0xee6a82821032d8589818e81b2b734cfd544f1bee6080ea4084f96136820c04200060d89b7d3bd3a594b196a2c45a8170150710e81c76178bb9cc2000b15f198ed31ca63e4c7898f11b3e85ce729cc5d51645d8a743ef96f9053473dc100a3e44d366d5c236e8c70fa9f436f80d24042000f42f151670a0f04e340ad31,
0x6c66163e63487115114fcef3d34012c2f24cc7d5120fc566649babad18d59515031c8f5f267275874c3186c90ba6eb31eccb532c5707ede57cb3b46208bd0b55280f4d3662fabcbfc6e3be2e2997b240fb12447b7bb226840cf8c6de5f47854b7e257d21ceb46c92695d4fc320804b66bf1ca54a46a32425f11953f843,
0x14d1a66b24e81838781080004a92a20a41c82506a0b4152ba08baad2b0688d1631bac124138b9823483948b8291739c570495421c244e45d17b9c16840790f0a1cea503887cc140c0b2f8c087da31c3c0840002549510520e41283505a0a95d0429546a01585481b02c571591b4f4cb977834fc2d13f3a3d05d459951,
0x112550cc683463ddeb7061e84000b4ac184dbe72fea88b18dda1982da594b51622d8bbc140720e81cc144a9d869072cfa9703824957069df922e0a6a2e88257c54f45d444951af216855b3c7c161a11439d43c1c4de412a3d511bdba02affe06a3247ae4791608d4f68b47cb28246901b991f6e58a6c27cb7abdacf4ce,
0x2352c60f14db8bd74dae86c117ec92fc98723dcfc89308d9d85e7d0e63bd1d75115eefbc55f136e2eab4bc1aa7a4881a133f28ba5530fd984000c1a7667698657a7e0a161a1303d1f1509589580665a99645a8b40e7defef47a67e4ec2f3e8601d4457bbee157c6a24d0aca091a406df6b932d919046ee5d06e352c6,
0x1455855055f95795b9585efbc73d5b89b8eb8cb8e2e8d19abcff7c5b9d3384adf03337816aa64f168b93532814462070f021000400f848ecdc028f90b553611080432a7f6c4c74108190abef2278f2f8d95b86e9bc03a90213e584c8c70f0210003069d9e9b7126e07a2afe509342848d2036fb5c996c8c823772e837,
0xf26e21442d560414eb6ab035d068812100022f75e93d070212c1241381373b1757cba1b83cabeee111e298b22c9b42a45118e111b8121c478db89b8eb8ab98ba67744c16b6d0918b1a1e7b80901ea828581888a55f53d24099f945d2a9255f14b4dbc0013b3fc9f243492cbdf44db3d091ba6d62a7b575cbabe2f13bb5,
0x11c8bb504c16b6d09aa789ddaa2ac2a82afcabcadcaea52abeee4465c9b0c59381888f11c4bbbb70ee6ddb10c5316479132724649164da3e5b9752722a652288c304181c3c0840004538284b87c301b48f3253fd3b2cd7d519d3111d30ac62154c4fab8e23932fc65c093cfe1d8e8106c745ae36abcf84495b2b14e50,
0x30c348096cdd104984042000fe98bd5fd999e8d78d41da718e731d314048ba6ff58998a6743d836f8e205463a3301004e1785d0ac3ac250e7d2fb01a5552045eebd67a6f2c1e49984e219dc4d4521061a8ba0cbebd1a963079e9b8fd89c2102fcbdaaafa87268833542cf10a216aeaf8a375cbb4927fbe2dcec5d33ba2,
0x27e0af7bcf4d5e4010a9961792663eb7f9120fccd614caccc937575371df2525cac804b6514b2a2ac2d9704caa643c960cc56ec9b75ce769253a6c897f17e719183de8959627e8ae6ba59a6eeda771171e7199dada62b257e185ea4d57eaade9fe07cfc8752c8533dc4a4f603b1b0804bacfb1428cc0e1e17e6c3f8f4,
0x2c2ee8c0e9397396863439a4073c3a00dccb7d9e67eecea643c9293db3b65ca4a799d79bee6db9b2e6ed9b966e4944025df39714c0c8af8e9fb69fd69ef055a789a7d927024e6176274aca13ca7609f05f9b0fe3d21869012d9ba20930808400006dc9cb3b333b8e222822b84a06197e7008c67cfdf4b2c46df690dc37,
0x2e7de3f41b70ec067dfd3b333b010040875ebf46bc6a88c116c250e7c28e637a43bd3ff00b7e6edede69cc7e7e2bc2f20366a6dddffac776eddc011f3f2bfcdeaa317aaf425380e1bb5793d5fffaee027aed120fc3a9646e3be5365d7227bab5aa9aaacf2b6c8d2b7247b1764ad8bd194c5e8dba2e949728a67b8b8265,
0x5dc60888f1644d0819f29fb8f0a96fc4afa439a6e234db0a8b3b357d18e1e0fe3d22dbf669a404b66e8824c20865f9b18084001eabe6e3ae316df36387b3d32e7e154ab8dcf876033efe9db029ed9da31008109c6f46bc6a88f84748bd0b6118cd4290f3eaab01a48223b48ec0e939495f33daafef4f0430d24042000,
0x27b8734dc4a4f6234db0804b85459c612e2738d813812d9ba209317e6c3f8f44d5fede90d67e32f7bcff57273bb802bb394cb0bc95e4f579c1bb4483f3188532b33264ad8bc94ac5d292e55ab45b28a5961d006ea47ecea643cb49983315bb1737685e494e4644a5774576b4fcb4f824ee3eaa7c64ca9e31246904e2e,
0x29e3738635212835cd55abeae0326bba2d09188303878108000a062a160096cdd10498bf0c821ee6fa6c4479b7555f21a2509976766dcc1ba29cece2fbc3b726e789f173b8c1111e2c89a1033e53f71e152df895f48734dc469b615167078a5b7cb6e04b66e8824c5f9b0fe3d2357ff11e0f9f9152df8752c895f4853,
0x1e82c186161d63aef682ec2811767576cfda6cc5f7e3bcaf23c2f07cfc8b0bcaff152df9bd4752c8accc8dc77c4afa4a6cba9eaceab6ae6abeab44c533dc514b29704ca39a6e6177460737372527b18addb3b11a6db2e61462012e225f9c2a2ce5c5ef192ccdd30a8276bafe2719977526b33ef16f1af1672bd67acf1,
0x8d2ab85a7248326bba26d5fd08adba3106070f021000140c542c012d9ba209317e19043dcdf4d888f36eaabe4344a132ececdb98374539d99e27c5cee3044478b226840cf94fda5b7cb6e04b66e8824c5f9b0fe3d330bc6a7a532a7f0d8b5d909b4344def96f91f9b7d70518e1e04200012a4a88290720941a82d054a,
0x19d9aecdd63aef682ec28117675769b367ec5f7e3bcaf0bc1f3f22c2f2bfcdea3a964566646e3be5365d4f56755b57355f55a26299ee28a594b82656177460737372527b18addb3b65cc28c4025c44bf39717bc64b3374c2a09daebf8ea4d667de2de35e2ce57acf59e29e3738635212835cd5dabf1e152df895f4873,
0x9fcdb1d02a4eebd7951b8db438188d556c71d0a5b9c2eccebd2b8c1241381373ba2c5d5f23f2e86e09eafa31c3c0840005456af757c6b3fc485eadbff6b20aa16de29e042000a7581ae8344090800282b99d8181da36fad86298a90be84717775e263abf7e19043dcdb111e6dfe966dd557c8689183709bc084001453,
0x343def13bb5bd5f8cda858850f28bb59eca1d49335dc88cb93618b2703111e23897776e6ddb10c53164791327246491641542dbed168f90d3725cba8d49caa854ca45029a0830781080028a753d099f945d2a9b5ac470777ed9fc69d8002d6b11c1d9af67f7d9642000b5ac47077fed9fcf65c0010e5966bea8c88e985,
0xc619318e0a109c210514a305f146532774cf36ebc4fc084000b1bd9a134ea70004c4401afbba039fecdf67e19c4bb1582b796c089c5fcf3f9e2704e08b47284e6e86a5a7dc4ba8ea24f990890e0a8f37029b9b8e551c13fadd11bdd9d74bdad6f419151c2cc419a88256c8dd5f172eba578bae74ceca560a82d6dfd9aa,
0x11d4b22b332371df12be929b2ea7ab3aadab9aafaad1314cf71452ca5c1328e69b985dd181d8d8949ec62b76cec469b6cb932fc062012e225f9c2a2ce5c5ef1985413b5d7f138ccbba93599f78b78d78b395eb3d27acf14f1b9c31a90941ae6a4620c0e1e0420002818a858bf360096cdd104327d0736616343cf7076,
0x87e371df2eaf6a96af84ca96fc949729704ca07636257d25321e73b196999c735d5f925f9c4f445738bc93fe274ad21386491a2e644a1c173e54b508f32521c084b04904e04ca1c5cee30444789188303878108000a060096cdd10498758ebbda0bb0a045d9d5da6cd9fb17df8ef2bc8f0bc1f3f22c2f2bfc54b7e6f5,
0x2aea94972b2012d9452ca8ab0b6a643c960cc56ec9b75cc929d3644bf8b5e2256589fa2b9aedfe3776d1b8ef832b2e0995d479d93e7e760a966acf5dc6dc4dc75c45c79c533667070492ae606d6d56dc6298ac95f8617a94638780e5a07b34d2025b374412610432fcd8c042000fcaf633951a422f8fcaf200dfe8f112,
0xcecd7670f9fe8a1df2379e4fb35ff09439f20fe98bd919e667a37d14c739897c737fac4cc4cd7de370205e12873e40f8014f7e4f7e709b97f233d2cf05a58e384a1cf906ccd3d38781080037d1fa7f5fe8033892a87c206ae654161bd5e7b42c575f690dc373f057bde7a68021532c2f24cc7d5120fccd614caccc937,
0x747284e6e86e062354485010800292bf56b40a93bfabf2a381aa286e49b9df60d6fcf80767ed87be7d8bc6b586799ae6bf463a3323301005d0ac3ac250e7d2fa4d7ed2fc0f9f90ea5909afd55d9a694318d7cadbd1afbf904025b35f8641b6f5050f4d8589818e888eb6ff41cd40d099f945d2a99d5fd0418084001453,
0x470508651cc14528ca64eecdb78cda851a96344287945dc2cf527711bb119726c33574b257c7033974898b8e25dddb8ff7c56dd7386299d90256f9e44c9c8de46416aa6b2279b45a3e5b9751a9396522814d0bb5f02100043977d6bea8cc22cc2b4a89b68e58a742d7ee36d0c560aceebcb6044e01cff66fb389c13822,
0x41be6ec4e1086076905f146679b75ad7de27e0420005d98a5cfdc14d283630cf3c051e70dfbe276df62b6d6e46b6dee27a2a8b095084d8589888cb5f3784c7bda146495aecc52e7ec267e5174aa6766f13f02100010afa98898eba2a1f219826a34cc90aeddaf8108002924ebb5ab45b9f5693306a5f2f5dd4468c374,
0x7ecd8db8db42c8df02873e4081038ee22e36b5e9b4bd6991b5233fdea2f72ca594d253bf14ae7e6ba690a6da55578401405617b6d8921299e638e12873ed42af2a9140c203bae0c3936e36bfa1286000b41fad9e3ed080036679eadc4dc75c65c6e74ce0b553279940a231c3c0840009d3f71dc931910a3220ada091a4,
0x150e7da86aab4ac5bef4c534d20a8de4308d4b1bb081d8d95e5521e64a650bb9dda184478bdb645be9a004c33d897c48102d6694b3ef3c0e09255c9f52e0b9ce226f455164584a8421401361626063a2220e7d6be81a133f28ba5528c4181c3c0840002549510520e41283505a0a95d06766bb314b9fbfe9ab8fa346d,
0x33b3d8adb5b919bf6f13f0210000a5cfdaecdf9b8eee6dddc46ed866aeaf8e0672e9131776e3fdf16e70c533b204adf1c8de05aa9ac89e6d169d46a6522814bb5f0fc980c923e0dedb752f97af85b11b124d2eac707f7dfa732cb21dadafd18e8cc8cf42b0eb3998ac95f861e4c2a2ce38d5fb9b5fc7202009c2f0ac2,
0x2de46416aa6b2279056d1f2dcba8d49cb29140a091a406f9bb13842181da417c5199e6dd3b5fa49e8b426a9e2776a608307810800052e7ed557c86894265d9cecfedbb7960f24cc2710cf035488501080020a6941b18679e028f386fdf13b6f71351542116262236d7cde131ef68519256aabe43a49e8b4244a137db7,
0x8b991013a1c3c1f049da71271c7147162ec7a87107168534521eecfb5f4181f1d57dc7f31f74d9d7992731ccb1472f1b44509d48a1168e70b876077511a30dd070508651cc14528ca64ee85576be352c6500f3d3793752c42887dc772232e4d866ae964af8e0672ec98c88712eeedc7fbe2b6eb9c314ce28c8f2264e4,
0xf856170e6229b7ae0f6877fb2e370312d098675c1ed20ed3a9c64e34068bac46b4170f0cc32e197326229d075ffb9b7afd07fb8d9777565ef932574fd67d7bd55b55ea97cbd4b29a6494e47f8a89586279aea1cf9c66727854b7e257d21cd3711ae7283bb3c591345f04025c28438489e715ce8b09b13e9192e5448498,
0x1981732202743878108002220e6292e37131057ccb418d1622c439216071d834e30c9b90d309e84ec26e13909f04e8272a22f57f69c49c71c51c58bb1ea1c41c684668a43dd80edf41060861074d3080021ccfe87f50769c8091749d7ed0a3afb18e8cc56f74f33811398e658b9640a020091ce8561d13827045a39c2,
0x228438489f724c6272f62818e715ce8a7d4b9510b9917b6d8921299e226a126009d184d8463878108002220e6295b960f0237945c0420008705eafe97f73fa9fd259a1190f7605c3c3695a95936c4dbe36d8db2e64c61dbc3afa062433db6c49094cf1137bb3c591345f04025c28438489e715ce8b09b13e9192e54484,
0x2c6994d5b55e93e9992ca695dd17b24a44bf8bf3912be8ae6ba59a873771171e71eecf1644d17c100970a10e12279c573a2c26c4fa464b951212605cc8809d0e1e06eb870b2787bd8be04dbe3aafb8e163e62766675e649cc732c51cbc6f11511411422d1ce170ec13558ed1879d7f5e6a1608e7dd9e2c89a2f82012e,
0xf7678b2268be0804b850870913ee498c4e5ec830140c7382e6452e4faa895ce8a19edb62484a67889a849802746136118e1e11107314884001b79e83b4e4431d7d01a2ed3afe927b9b6ef9927dbaff54619d70019a0ed395c68097278dbf628633020b8dea95d7fee46e7d06573fbae2ddc3bab2f2264e4574fd4f2ef5,
0x38b315bdd638e5902808024722704e70bc2b0b87312aab490486741da7199c8dd01a2ec385fdcfea0ed3bf4ba03ef1c7efb3636e36d0e062755fd34fec2c82ca0ed3927398a0245d478bcb331b7ee8e7a32c3ace662b257e187930a8b38dd7faa799c089cc732c5cb205010046e91c08b47385e1585c3943192ebe473,
0xc393b58bd733332938c723d05d37cdcb7c238c7abceed8ad89e4ee58d8b589a297482321eec77eed2eecf1644d17c100970a10e23ba1e0ed1854bb466070f0555a858e705cc8809d12e4faa890930ae74584d85c1dbe88350720941482a57416832509555208723fbb32b33cfd41da718e4048ba6ff58d3b7b43cedc5e,
0x140afdf7ecc7021e8d37fac4934ddbbc6da1dcd4a1e0aea159eafa1f5bdd07523717095be0f9f90ea590a67b894bb94638780e5a05d46f99e9ce0b991013a25c9f551212615ce8b09b0a18cc082f6b41da7076c0be80d175f18e28e31eaa752cfbf6aedc51b82168de8d24d78db42c450c66041a873d3922bf4c29b8a37,
0x6220e6f6beaabe4344a137db714b9fb5d9cecd1883038781080004a92a20a41c82506a0b4152ba0ded683b4e0ec5dba0345db76fe157afc0401584a18c34a3d7eaa4182df441a83904a0a4152ba0b419284a7c538938e38c7a071a9d4b2debf69638e128633020d76fcfd043d1a639cc4dfeb13310f7cfbea9431982d2,
0x46cba5dec51c76851828f3892b1bf7c40dd0cc1850382aaa307a09416835054ac831064a12920a94d46639ad4d3de03ce37282e256f82847cfc8388ee8ea59078299ee1da30929772a5d84bfc308da6b8e741e3d98fafae0fdd7e18fdbdb5be009867b1242515ccf27d4b82e739d1226d4591612a1085004d8589818e8,
0x444d27f606f8099e7d6e337653ebf89bddba31c3c084000281c1555183d04a0b1cd6a6835054ac831064a12920bbb7aeacc9d02194ce23e860d80cfabe39b453555182a535198e6b53bb7c4deedebabe832447d06dbf5b71cd045131cae635aa9d45654c1036632a7f7408653388fa10360357a85f57d908191bc263,
0x8a47ebe0d954cbb8fc25c1e926fafd46555182c735aa9d560b5f624693e81787b75a560c0d954cbb8fc25c1ea8cad58835bd8d67f884000a5321032cf156689a10c1ec2210a009b13031d1110731497d7dddba31c3c084000aaa306a331cd6a982e4b18482e7d832db58783800d092093fe9fd1fadf5f12f131b3ca5,
0x8504800dffa05e1edd6964901bec1955460fb832694c7b7639ad54ea7cb756f3da0d180808d67fbfd7efd7cdee31908003dc1934a63dbb1cd6ae34e64a4c21ee684cfebfb111f43eac2a4c8352c61b6f31b0007d26222eab177120330d7c550b6e72a8afb87810800155460b1cd6a655f0451329e93cd02469157e15f,
0x3bbbb70ee6dc0cbb12c4314c48c5a9c3c084000386c914482a46539393a8996e5e47cb2368b1a1e02289825bb8b744dd6ee4584420136263a221037c524f6fee0c9a531edd8e6c1918b5387810800300b8dfbe216aa6092edbe500dd0cc735a98327b7545fff00b7e6bcd39bf15e1791e19160f14c5581903852d1a954,
0x385481b02c5715f4efc1437c53db298aad47ba3d31ef14d8f5c7a955a74f336b4882e9040d9a0005a7d3bf050df714e8f6a7ad3d78dd3d04d95233d99eeccf3d0b1c15db89b8eb8cb8dce99d416b6140e0d0600c9d6dc5b908caf5f8696ce619b245ebb41e64d36776d6d8dcd7026ad1a0680c0f5f20c88f11c5712ee,
0x706ccebd3878108000df64f527a09545d267a33dca9e9eb4f6a7a32faf64f079e9ad1a911599a333a634da99936b48b5b98417494e6103662bf009771f84b83c252c539ede48133ab7308002a8d45c868b4fa77e0a06b7bf3bcf4c641a84395ae49a144cb6423772de68f5450cdd90687ca47c7f794aa351721a2d00a,
0x1539ea457e01ccd199d31a6d4cc98bb8fc20ba425c1e6bec50383244668186021000551a8b90d1689054fa77e0a69465594e579415454956545554600ebdb80a2731c2b53e31c50bb5390e54579ac33b12219cfb276e3edd17bcec34ae7692f7f54f33e5b02b744e404011ba47022d1d6170e50418cc041f0a7c9b78997,
0x6a8d45c868b4b245120a8e4ea646d005139db960f1ece514082fee1806e863bf96651c76051e70dfdedc32b751a7cc0a8e4feb5d33ea5c163bbaae670ea2e8a96bd8d21126d0bb260951e93ca781c750d04e2daba114733019fe97e913ef1f58fa34bb0ee3aba33a23a3da271dd8eac7465f5e8b5b9b8158143cf4dd69,
0x1ccd199d31a6d4cc9a837cc20000a551a8b90d1694cdcc83510800329546a2d00ac2a40d8162b8afa77e0a1bec9ea4f6a7ad3de9ee548cf667a929e6dbc2519b5150b748857b55cc3d514337641a3f28bad521d39b7859ea599a333a634da99930833564670c4180f8c9bdd3bb3716e5bc41be01d7b75a8840003842994,
0xad26f3bd35f5cb974edfb70ad2adeaa7398be97d1bdbf3fc3f3f15e4790c320d483010800328d45a015c57d3bf051f08e31eb6c4d14ba411c04f90f761fb7c02fabc6a47814b4bf0b4a427e01481f87fcc4b3bee911411427578d4f4cb94027bfce0f1ece4f3ec6648bb33af59e93d38781080025c9f4b0bfa9766d69,
0x73b11a6d8cbf01c928804b8897e70a8b3bbc7095985413b5d7f138ccbadedf5bace67a4f5915cee0a8243d69a281c19204c479188301080034a32aca72bca0aa2a4ab2a2a864d2950cf8f69d21b490604e9ae6d69ccc20886f8f5450cdd90687ca47d9cc12a8ba0cb384afc025dc7e12962912e0f67b79204ceade000,
0xe012ee3f686fa868002c914482a393a9e47cb2369592019feebfb0144e63856acccb46b5c9b873c42885aa4180840013edc584eed4573b634854102547ad3450383244669465594e579415454956545575c75ded477fb767ec5f514946fc91c9a0c7ab3aadab9aafaad13722fecbccb8cbd4a076365321e4949ec62b76,
0xd14bf27fc93c9b48725c8ba8b7ccafa328d8caa643cb49983315bb26dd73ecb9da494e4644bf8a4a4f6f9c8958627e8ae6ba2012e2cd3776d0a10e23c5dc6dc75c65c45c79c51981c3c2aa40f84718f5b62b62793b96d6268a5d208de2b811bfdd260a970c4189284a7766e30df682285adcd50062a1ba6b48cb384af,
0x48aecc2d4ad724d0a265b211bb946af2946387805329546a2e434c8da6665a0a070426add21920a855054954559579565195a5395ce0b9add70dfdce8d897482320eec133b44262f62cc56f7459d0dae8c74664660200a2704e0455e1f42b0eb088606f9aacebef80b1f31272cb3ad9d4731151141169178728586fd21,
0x311a1c084b04904ab98bba260b423483954f117852d012cbb7]

def sa1 : List ℕ := [
0x12e00a0a4b21240b084020202b0683e18824060dd17067330fb1f82307800048162e00a0a4b202c21008080ac1a0f862090183745c19ccc3ec7e08c1e0f4000580a02c080ac1a0605c19ccc3ec7e08c1e0f4be1487416c000580a02c080ac1a0b85c19ccc3ec230790a3b40004816028b202c2b1143e188243741e0f52b,
0x100012004732e11528adc5a8534a40a0a4331240f0840202037044230c022090180c88e0f845000160284902c080ac3708c1e0605c19c45108fb1f85b0f400048162e1152896a14d29028290cc0f02c2100808090180f84538c00048270180a0a4432f00f02c21020af00012058060282910c0f02c21020af0600004816,
0x103400058090343a18c4233433124b20200004801394de50d6b0083a0140004801010090348f000010240d18c4233433124a40a80800012004040240d00c00010481040911000048010100903403060050bc000044810c000480101006000120040401843000120587356429b340f02c210088606000048010100610c08,
0x101003034000fc010c40412003328360d0000fc3100c341186c0980004801010030340500004120410e844000120040432931000120040400c0d0141800800048010100303405008240d00004801010030340506002160000fc010c404120030151b2303400012004040240004801024e5379435ac02014000480101009,
0x10f86205c320881d000010c44102cea1b81d3400c3c02c000010280f0602303025114771b41a000120040400c050d00231ccf13400048010280303c0506c180800233d2174cf8384ad499ed5f0a60e000048160280f02c0506c18080020e01a0dd63000120040f0141b080020906f000120040400c050d0021600004801,
0x10202e0ac5c19c111143b0f400048010100301444008242581d000120580a02c0506c180801e0202b17067008244b400048010100301434008c733c00048010280f0141b06020008cf38838000160280b06023078080ac5c19c4516d0f0ec000580a02c1808c8e078080ac5c19c1a0445b0dc00048010100f0144400824,
0x108c25000160280b06023078080ac5c19c25044000040a03c1808c251140c000160280b06023078080ac5c19c250ec00048010100301434008000fc3100c3412c21000120040400c050d002258000580a02c18080232381e0202b1706704437114000580a02c18080232381e0202b17067044450ec000580a0602008c1e,
0x10c403384c4244ad23c000fc1f0c403140c40e0000480100c050340900012004030140d2cc24000120040400012004040d00004801010340340004801010030003f00431010480280303c360d0000480101003014000fc3100c91310e1498f82b50600012058032cd35318f62a82a000120040400c050d0000040a03c18,
0x100012004030d0020003f0c45600c340d80206c000480100c3400809160000fc31158030d0360084e06c000480100c34008091600d13c000480100c3401400004941544e360000fc3100ce1310912b4f81e40004801014241401d59000048b70f8620c0220c824074db00012004030d005160000480100c340140d0003f,
0x10d0361b053500d248407000340102f000660bc430001216004008050180004801000120045800012004580e800048011603a018000480100800048010900700012004021600004801008580d00004829008580d02100012004050001200405008000480106c4e71c58000120040300012004030d0000fc1f0c40314058,
0x1158060840004803018050003f00c58140000480316034010020001200c580d00400826000150580b0107f06c6b0001200c580d00400805000270302c0f0490001200c580d004008050600004803160041100206c0523c140001200c58010440081b0148f05078000271240c0b03c0cc0004803160340100213c0004803,
0x10542f10c0004858008040bc05174184d40d040000542f09c1110c00048580082f014090001200c58010440003f00c361cc6c614b8454a214d403de1e571b85e4d24843101c00054e51b140230100001200c580d00004858008341581b0401400012160021581b014000085606c05128000480316034018000485800834,
0x159d0c02000048240141b008311bc6e02820034e209c0c0001200c0512c460d184008311bc7813400054271640c2f000054271641a0dd7e13000048240141b0086f10c00048240104401448008100001200c580001216002158060e8210001200c580100004803160040500004858008040bc3604000048031600401400,
0x104425068512616945c3d0200002820034252603d0202e16c3b000120141b0080a0800d21c27044250e01a144330dc00054270441a28400055083ac11068a10cc370001509c11068a113000048240141b0080a0800d094a70001200c0506c020c46f028180800d384c409c1123c00028160340b21c2560169068510f5b1,
0x1060200347809c11244250e01a0000a060200340b21c110941a3649836967430080001200c0506c020c40a060200347809c11244250e01a144000fc030c478245261a800028180802302c250203d2601e42c000141b028180800d02c110941a145ec0000a060200340b21c110941a144985a5170f400028180800d02c87,
0x109c100001200c0411005000150101b1402d10c000480301005264501bc000480301044014020001200c0411005008140001200c040141b008311bc6e028180800d0001200c0506c020c46f1b80a060200347809c00048030141b008311bc0a060200347809c1109400055083ac110b0590dc330001200c0506c020c40a,
0x113c6f024000480301036008060804f1bc090c4000fc03018310980003c1614514364da2602545c09030230600003c1614514364da2602545c0908c1802c000fc030d86c28c4b0c530118000fc0312c31118210000f05851450d936898094090600b020230001200c040d8020184f0504b0c4a70001209036008061bcaf,
0x1048030d8020180f080c909c00048030d80603c20500090001200c360180f0814002427000150194009c100001200c040d8020182013c6f0001200c360080603c201bc0a0e800048240d8020180f0806f02834040000540603c2002827060000180f0800a0600b00012090020180f0800a084a70001200c040d80201820,
0x106c410281809c101ac00048030d81b5004300015500691b0100001200c04110021bc000541803c1e21859068250443709c00048240d80212c461bc100001200c360081b1bc43000270302c0f0590001200c04110021bc090001200c36008460d06f024b34d42c2a8000480301044008060001200c360080603c2032400,
0x139543678ee5acde140050001200c04008000482439543378020c01d0140004803010021bc000542f0800004803010440001200c041103800012090041401b10c00048240107f140060001200c04110020003f00c3612c460d12350530561b04a1484ec3100012090041fc360081b075401040a0602704000054041fc36,
0x11403612c460d06c14c100001512c3414c100980000c500d84b48d414c1586c1285213b485d3244f82b5267b57c024070001200c6f0001200c050001200c057b00004803015640001200c050e000054271641a0dc1108c0a0602503c000480300800048030086f0001200c6f0180004803008050001200c040003f00c04,
0x10106016806000120080413c00048360104f110000180f080150281800029018200843a000120080413c58000120080413c5811000048020140004805158e40c83e0c0620891637406000120080501000048050104811041000120080501058000120140406cef00012008050102f0001200805010060001200c0005403,
0x1018210605800012008040001200804034000580a060230340b09c1a045006f967094000580a0602302c2706811401be59c25020000580a0602302c27045006f967094081141e0002906c20086645a0000580a0602302c27045006f825020451f81e0f46d59c000480201043000120d81b1b053024000480206c5800015,
0x10400210c6f0000501c0101810008431bc350000400c0501c01018020240d0001f160000480004858000121600d0001201800048061600004806160230001201000048040bc0004805000260147300012008000a44b13826000120080600012008060840004802158060845800012150146d0fc85213844170900004802,
0x1101bf074220c8c90e4130000400c0501c01018020241810c0001c0604002024430e01a0000400c0501c01018020241810c1d00088248393500007c544f1b36fcc9074390f8620c82200003014070040600809060430c0350741a0000500406040433040c0001f150fc4f0926ce877741d068170c828000040140700406,
0x10202a1181d0c8170680007c546d0fc4f1b3101bf0601d0c8c81f483410222d4c92243c04c0007c090743205c35374c81f4830c0d645904088b50683e0640044c18364083b0000580602c18080080a81e0ac521b4771148e0f400488546d0fc100183207d20d042d4890f04d04c0007c1d0d430088323d80007c544f1b3,
0x101c27018102f0020240f02c18080081181d0c80007c920a8970dc283500001416018020240f02c18080080b0287eca70001f150146d13c249b3101bf0601d0c8ab0b028188350883000122150146d13c24840060ab25c2c134130000509c06040bc0080902c18080080a8460743205c0001427018102f0020240b06020,
0x10445a00004014071fc060400946c1a0001f150144f0926cc406fc1d0c8130000301401018100080903c3a0743205c0001416018020240f02c1d0c817080760680007c54101bf074320d4dd0c0d64582204c0001003014070047f01802024180000509c102f002024460e0f105c000140709c102f0021004b118f400005,
0x1110060404e3044d230b3000040140700444018100080a0743206818000040140700444018100080a074320681805c000100501c01110060404e3044d2300d0000400c0501c011fc060080900004014071fc060400202438068000100501c011fc06040020240f0e8f40000400c0501c011fc060080907432000041fc3a,
0x10680001401018100080a0641a0800f0d046020a7000050041012402248970a834118d4000010e80f09486000160180a0682003c0b0a88e0ac521b47702000058060281a0800b1142a2382b1486d1dc08078000140104049008543f01d0c8190d0460d4220c0000100501c0111006040020281d0c81a05c000100501c01,
0x104c430000500406040020e0133c4430300000406008140e01305c510e834134000580a0940f14514365b2769db5c9174300b060000100501c011fc0604002028f400004014011fc0604002028f4104000100501c0111006040020281d0c8000100501c01018100081d0c8110dc43000040140700444018100080a07432,
0x1018101401d00004014071fc06040710680900004014011fc06040714c4400742c0000400c0501c011100600800010011fc0600854051b43f0406fe13b56d6845dd028380440f04c0001005220060080e0445d3880d0000400c0501c01110060081a0000400c0501c01110060081a04c000140700444018100080a0e01a,
0x1088620f81d308002dc240c8221883e0746f38c0001401338ee7050d0084d225812ac32380221883e074100441a0dc0911c003aca034ce839c9d2844c2f00001401339c14340225c32088620f81d040110683711c350c11a68b1b284b40000413c03014070044400004014071fc06040714c40e06409000040140700444,
0x137802134890b41d0400001407004ce3e5493b95a43402134890b4620f81d04011068370640001407004f95255a43402224100441a0dc19234a1130a7000010441a0dca1130bf4710b8ac9d000271313900001068a1241c44e0000041106837130bf4710b8ac9d34ce8000010441a0dc4c42c90274d33a0a0000b709032,
0x13a0e7274a11300001401339930083804c1a04437280d33a09d46a3d04000015930083804e3d040b600005338020e013468102d00000c0501c01104ce174f91d8ea524ee5696b7050d37802134891b82d07400004413a86e17c1d0c4090a80d0e808000a50243a1081a2180001407004413385d3e476524ee5696b7050d,
0x1054270dc4d224ab1249c26c4a2291d400720740905047000272709b4000903c2a020420ec630001544c4903c081085e000272709b4000903c2a0204218c2b0ec0044c0f020633c8000580903c2a0204218c2b0ec3d1f85b1d01e000160240f0a8081082b0ec3d1f85b1d01e0b8000104f00c0501c010000106811280d3,
0x10000413c03014071d809068170640013c03014760241a05c1900800058061d8090140b0743205c1a008200000413c0501c151d80906817064340000413c03014150400000c1509cb30453546c3713489068ab26c4a2291d4007207400054270443713489068ab26c4a2291d4007207409000b70904a228350c01d06400,
0x10241a0000413c03014071d8092ad310000413c03014071d809068370080005409068ab0dc2d134896044a0740005409208f13819903800054090682d134620f84a0640000c050fc311d85d0180000c3f0c476174ef000040540d1ac000104f00c0501c0946c8f0000413c03014071d809068170004f014150241704c02,
0x10082d1348912819000150b0a109c111309d00015284270444c2748500005539497d9f792647434882dc24378020b44d2244a09c0e259bb000150b0a109c110dc000542c2842704437130000542c28427044371309d000150b027044372746900009134190e00e0344202c0c000030143f0c476018000104f00c0501c76,
0x1014155250d64c020b44d2204a4201933c38030906ec0000c050fc150c4ce5255a435930082d3e0ad13488088620f84a0681933c3700015068a10dc4c274000541a284371309d16400014155255a435930082d1348812827064cf0e00c0ddbb0000413c03014071d809000030143f05431339497d9f792647434090b0de,
0x10402c03c2006000084010180203c2005c1d064000104f0047f12000010030d80700409068060004f01003014000104f00c0501c0000c050fc311a8060000413c03014071d8000156b028de0082d134891282c0740000c050fc150c4b3339355255a43593028020b4f82b4ab134882a8221281a00015068a12404c16400,
0x1018020240f0803a2844008c1d000160240f02c514502505c3a0e44008c3d0741317c22000160240f02c514502508c3d070bd0001f05c9e2b85f070a70001f05c9e2b85f070a80001f05c391001d04c5f0882d070280f8300d40007c0903c170c81d188220b40e0001f05c3a0e43207413278ae17c22050000840101809,
0x10280f0800b0202a0688e070a7000010303c1300007c280e497074c02b81c0f8620c89e17ce4088350c00007c3925c1d04cc02b81c0f8322785f088140001f0a039074190000103c3a0a8280e41a2844005c000040f0e82a0a0391001704c1d17c220000103c3a0a8280e4130b40e0000400c3601c01018020240008401,
0x103c201e44d0882803000084020400604c281a4902810339c572709d2f4004887d20c5f2781c2b8c032c0008415008090740603c1408018064000541f050170641c300280000413c0301c010000400c3601c01018090000400c3601c0101802000160180a03c2002c080a8280e41a284402ac8e852468b5dd0740005806,
0x11e44d0002105402024100740603c201e44d0880008415008090401d0180f08079134220a00008415008090401d0180f0802c134220a01125800054270b011125be3d4850001f074170d47d20c3004c8217c32070220a03e1000008415008090407303c51450d936898095170b01807028044bd00021054020241007406,
0x10401d0180f0802c0e422001221f4830705f278db0001f074170d43008a080001f074170d4300e4220640008402024100740603c140802c0e4220380008402024100747303c5314514364da2602545c350c02203847258180a000084020241003c5314514364da2602545c0e11c180a12d0002105402024100740603c20,
0x1050501106c004b30e08c0002105402028100180f08039074170002105402028100180f08039074170880008402028100180f080140e839074170885f0380005825124b10000413c0301c0202400010030fc21054090c4060000413c0708415008090400001021054100bc000100708415008090401d018000841500809,
0x10681c0001f20c1c17c7d300d72d4ae278c87480007cc84109735cc020c172d4ae0705f29c001c888134a80002d2204d3d0001c888224a70002d220d4224000b4882ad2d0001f410d720cc83007d2d41c0e0000b4882acbd000880501729c002201405e0a000880501789000054882dc14090170a0e00008811e200004e,
0x10701a000880a0542f40022017151ac0008805c544e80007c220b4320c062074350903e638000902d074882dc891347b0001f0901d1342d225ac0001f07435090220c0170fa080001f0d4221883e0c81d0902d0c1ef00088050172a00007c890b4010904d1ec0007c240d43037516358223901d0ca090001f05c7d20cd4,
0x104c300f81d08828760002202d3247b0001f7612d0008805c403d00007e083d00007e0a29c0022017248d40001f82cd40001f2f6090001f2a224000880a0fc4b400220173f1620001f090dd358833903e0c01308835320d72d432300621f41c84c0007c30088350909e074b51f417390c02b83e188d732104374830c916,
0x1300ae2782d0f8c80707d0d41d1885f000380241a05c0007d3a6b0002201724a0b0008805d3c7bc00220174f1d20001f088170681d0d4240c03e0dc282000022017340cf0001f070d70e4170c0e40d4241f41a464222d4830f8280dc330001f0703905c1109028068370001f05c390d42404c220c03e82c0007c390d424,
0x1084150080a0400603c20030390740008402028100180f080140303907497070c02b83e1885f0880007c140e41d25c1c39013300ae0f86217cd608832000160903d07162000210080a0580603c200e41d07019000880283a0e4ab0380005456090ca2d47d04cc835d04278c02b847070ab2240007c242d483088970c830,
0x1034080b8cc2f85c4410a43c673eced000160cc49034081b4521082e1145b0f47e330be0785c4402b18c0007c8a0b41d088620f8190001f2282d074db134000104f00c070000413c07084151400a040000104f00c07024000104f00c07024100000413c0301c020000400c3f0841502831018000104f084150080a04000,
0x11f8cc2f90a07800024011240d0383a108630a80044c010343a18c2a0ac080001f2282d07432064000102607c090049a018430340e07557001130214218cf3000090040d2902a02142094631143d0782b000a50340b18c2b30c0002401034a40a808508251143d0782b1f82e00009004331240d2902a021421080005801,
0x104c42144cd02c002940d1080b1487430c00024012c80d0e8513340b0209c275001142e000162c8cd0202e35467330be3ecf2000160040d1440b020521d07e0ad001142e35467330be0f41e001130040d0e84202c081482b0a8000102607c090049a018430340e0744218c00058010340b148741dd000ac2e114d519c3d,
0x102ccd0201e0ac450b85c19c741f852330be0f43b16c6d0000909cb203c63108cd0f09c400080a8000981f0049a018431ec5a0000400c2607c090049a018b303400098090049a018430340e04c6333442020000102607c090049a018430340e074000102607c090049a018430340e0744200026024012680610c0d0383a,
0x12680610c0f03800024272c84903c0b18c420e8cd0f09c2750002000024271240f02c631083a3349c275000202311400024271240f02c631083a3349c27500020450b800058271240b18c42335000201e0ac450b85c19cd51d07e148cc2f83d0001609c0b18ccd400080782b1142e17067354741f852330be0f43b00016,
0x107c010b4971883e070ae074d60883020cb538c000048a0b47225c620f81c300ae0cc320d41f2787d0001f0048a0b47225c620f81c300ae0cc320d49e1f41d0001f0042d25c620f81c2b8320d49e1f41d38c0007c012282d1883e0640007c012282d1440f1883e03800010030981f024012680631db82cc000981f02401,
0x11902d5000e0001f364720b419000030980205406050000107f0542f0000413c0300809004000981f44c01268060800825c620f8d00740007c2d1c813074320d5ac0002607d130049a01820020971883e3401d0600007c010b4724758f1298325c620f81c04cd0074220c0f168c32000011301a1a4000044c068bf29000,
0x107c010b472064000104f00c0202400488151c8130708a25cd03d0000981f024150180f080720b41c2681d0c8004881507097341a362c000981f024150180f080720b41c2681d0c8e30001509c0c9b8590001547027068bf28437214000541a284eb0dc4c00015019400400000c2607c150180f14514364257d1b25c872,
0x17704a04c323880e000152fc112851c09e100000413c03008010000400c7f0900a004062a81c144b3000030906b210162a81c03400010260080a004062680e0002607c0a004062694003893304430001f0047212813038220c02a0c8350e80d0f808358e418916074000042a0e80d5080818c00028a50a82c0e80d21800,
0x1098882dd220900a054060b40f0809a04c320d48207027074cb0898b38c000980a0540603c2026813070d609c800b0bf0444c0001f0c835358e4075d70002607c0a054060b40f0809a1c8320d48207027074d025c002dd22090152284a04c320d48207027074c83409762c00220b7090150b40f144d936967094722291d,
0x101c060640d024000104f00c000104f00c010000413c030080007c7d070380002607c0a054060b40f0809a1c8320d48207027074000981f028150182d03c20268720c8352081c09c1d0880009c2c2c8110544c0dc00054270b0b20444c0dc5900026220b748824028150182d03c20268130c8352081c09c1d32c2262c00,
0x100402018190501d0e421000040a401008070180e0640a230000a401008070180e0640f0288c10c0007c01008060648c10c21000040a401008070180e0641d024000a40201c060381903c0b024460d08c000040a401008070180e0640d0000407c0100806064210c0350e41d0001f004020181910c21168000102900402,
0x10040201c06038091340001029004060248c084000a40201c0604c32074c7000040040602464230430840007c02018130c81d05005000290080714c0e04c4200029008071b00e04c0d000040a401008070180e06400010290040201c060381902400010290040201c060381923000010290040201c0603819074000101f,
0x136843000a50040f094860001603c0b0940a0602a0f01a020000a4010180f0940a084da10c0c00029009150381308553000040a401008070180e02400010010080701813024640e0763c4430000201c06024640e0432bc00010010080701809190381240c000040a4010180f02408084000a40201c0604c1d31c0001029,
0x10d430088320a000010290040201c0606409074c710c000a402070190240f02c1d01451450d93689226025020110d0230001f070db17ca8000040a40100807018190241d31c4324c2a000040a40100807018190241d31c4303000010290040201c060380001029004020180e04c0f0940a08400010290040603c2502821,
0x400010290040201c06064090001f07038000a50240f02c86000040a40100807018190241d31c000a406014203042a0001f074543f096]

def sb1 : List ℕ := [
0x45e27ed4cfdf5cc74c4f0a46e66299d18df50fcdd438103baf8bd732db598e37d73ad1bf7fd967436bf5ac1157863938cb9dbe7646fa87e6ea1c081f1b62b625d58e3990ec9db8fb750fcdd43810134fae09ebfe63a62ce3a36f1cbbd8f8189a8639bb87741d81d8d8d6db567d87055d08af2ba53a576c2b884e8c70f0,
0x42919868281c109ab7486482a1541525515655e559465694e555480876c798df48dfa31d1991980802e8561d6170e50fcda0dd4a469b6151677b8f86fe0b2451c9d44cb72f23e5ef97d723695920164c1434cd4cccb4aa906a135ef382e6b7722e090f14414281c109ab7486482a1541525515655e559465694e56bb7,
0xa0b4211be6e20e071889d3a18ae113fc27a8aca2b4f96475d97983196d2559307c3868bd3bf4fa3410926dc6da17f6cecbf6c5ee594ad0100453ac2509f52e73e34aa2d8d2146682547aa16a2216e8b99ed5beb8f5450cdd90687ca47d54ac6feb745ce7322e090f6a12835ec148cc0e1e194aa351725a791f23a9f7e,
0xc308400124140e084d5ba432077482a1541525515655e559465694e54ff75fd80a2731c2b56657c067a527fad7dc6fbb67b02ec89c6248d0e04271730469072ee6917853463a334fdf42b0ea0dd4a469b6151671c6fa31c3c2aa3480280ac250c6433020210003e1ec4ec673a872a2b22a2ce3f7dfbe8d24db8d50c660,
0x53e4056054727f5ae9505733878ce8a96b24da10b09dd9f52e764e4f29ea881c6d1b1a424dec8a04a8f1ccc067fa5fa44fbc7d63e8d2ec3b8eae8ce88e8f689c745adcd51c0ac0a062a10dedd35a4659c3b1bfa06083059228e4ea265b9791f2811ff11ff7cbeb91b4ac900ea5a9aa919868e997234cd4cccb464c14,
0x12e7e17e37c503832409ab748686207701cf64d808400014e2ac914482a17e083a519565395e505515255951553fdd7f60289cc70ad52fddb8cced6c1c3d27174fe74fa74f2f49d3d1d3fed3cf7cd1e0df35e5a00f6686b0b0e0f17e4ee14799e0f1ecd17df6e8cc0e02c4977e0bb5a4e0ecd7b47b5e3bc6f8656ea39a9,
0xe06d0f7878cf0fee946cc34bd9d06a31c3c0840004c02d634fb00611afc46fe32b5abc75456e1356eff00b7e6bcd39bf15e1791e486320d509bf3fdd7f60289cfe891dfb8a62ac0c81c2968d4aa15328145a870d6d77f5613e5bae995ae53a6691c155eb99f9af8e3d51415a4cc66ec98ba1a1f2ba291f55209bf69d,
0x9080016343738996e822019547bd0b1e95c24824ffa7f47eb7d7c4bc4928ccf451e52df605cfb7f663d878cf626f86ca40861eba316a700d2f671b34c2131068a0f070347f74a83444f399300b7c0840015d5f419223e8b19c7bdac3e3c5555116292bef5092093fe9fd1fadf5f12f1267a28f294173edfd850782143,
0x4580aed39fda307a8370c9dbfebec1e461ecef5d5cfd4c83260fb1455b31f0b602dc32a32a2b652ddb2bb2e917bd1b52c6e431d4ce4802b98d1981c034bd99e6a61257d284213106b34ffe169df5ceac9bb2cc00757b95351aebbbb4cffa17ba53a5ed94c5078381a3fba541a2279cc9805be04200090eefcdc774b5f,
0x806755551ef42c7a57092093fe9fd1fadf5f12f13285c94667a28f294a877d8173edfd90558f61e33c8c70f0210006d372c45e3de74dd23928b23808d0ee15232d982c4322459b8cdd89d4a50f617ae985755d909c8aecba08806755551bee9375026e2b1aefb8ab8cc5794bd4df93694dd737f4d828ee9b991d88d69b,
0x569b1602bb4e3864edff5f60f230f677aeae7ea6419307d8b0ca8ca8ad94b76caecba45ef46d4b1b90c753392526fd2624df90ee8cc0e01a5ece36679a98495f4a1084c41acd3ff85a77d73ab26ecb3001d5ee54dba4c0a8d75ddda67fc283c1c0d1fdd2a0d113ce64c02df0210006aafc2cf6fb1314db95270dce2411,
0x5d24c279b1b30d2f6741a60444f39ad5e04200026016edf62629b72a4e1b9c4822019d5554458a4afbd424824ffa7f47eb7d7c4bc4ca1725199e8a3ca52a1df605cfb7f641563d878cf231c3c0840009d3df2e3cb74594502dda6043877aaec84d975546fba4dd409b8ac6bbee2ae3315a5375cdfd360a3ba6e647623,
0x9300b60b6f0b96e4801f8d7d291039a35cd44c02d37c318327d25d26d24d2552652679478fa54c279b41a22693e35c606f80df28cdd906811dc82154c2138420b47143955182f8a33242ba717774cf36ead4420001c24c02d82d229896dca3127388177121cda64e3c6d28070f5e4829bfc9be283c16e90988370347f,
0x2b598771fdd23ced308697b3a0d302227ff7a9be283c188ee35cd44c02df02100071a7d832447d3893848ecdf22af91f9ef96f94a1c2c0c4405f775cc87cb0f68c70f0210001300b60b487be3641dc05fef43ded646c67a28f157fd3fa3f5be897ba0dca511349fd82860b9c1be0267866ec9537e537d18e1e042000,
0x2b8ab33d49f78b78d78b395eb3d27acf14f1463878108003a263c3b8aa6109c21072aa305f146717774cf36ead43860b6ea1cd2601683d71fdd292506f6cc44d2037c0466ec8348b99a6f8d7352d4420001c24c02d0fee4f01e9204c85a915050945818881cd37df1863064fa4ba4da49a4ea4aa4ca49250916edecf,
0x1fcaff152df9462f55e84a701c376fffd77013d768907e1d4b2371df12be937aab3cadb234adc91ec5e8ca62f46dd174a4b94533dc5c1328e69b94d9757396863439a4073ccb7d9e67eecea643c9293db3b11a6d985dd1af37dcdb7376cdcb3724a2012ef9c2a2cecb98c59d3ced3c6d3e4d3dc93c25661504bf89c665d,
0x352df1170aaef939884eae9bfa857d0fa5a870bf8f4aa80280ac250c67669a50498410cc042000af2c7ef35f439516ef3f5fa8b32fe467c11d2ced214ddeef757f8751b952dd8f9f927cbd175d8ea5960af4b629c72bd56555917c3d7f1e839681aa80280ac250c66a1ecd34a0930830533780d9a9b7771ddbb770047c,
0xfa6fd4521182279f3667a33dca904dd3d78cd3d8aec5dc4bfd0aa61652a316a70f01c3453a85850c6555d9a6941262ea866082d4042000a701b39471d81479d003a477327d0991039a05a973e705c7c3d8dd8ad8dff6872a297563810b46a2c9cc926d8cde35b3a5b5d21a45be19f8cbd802bb394d120fcc6214d29,
0x993e84c8802da76c5ea7e90090312550c0015e58fdf621ca8a3628b25d58eec2733d334b314daa80280ac2b4bc2c71c250c67669a482198084001f95e546c674845f1f95e401bfc8907e371df4797aababdaa5abe134a4b94b82652a5bf01d8d94c879cec4afa465a667925f9c39a6e27a22bfe274ad21391b46dff7b,
0x54319d9a6941261043301080035dbf46821d8d50c660416855fbefd98ee8d0426ff589269bb778d50c66041a86d0a66fad892697563bb087f7dfa733d32cb34b314dd4399bfe15a5f81f3f21d4b214cf71293d840b59baafd9f68c70f01c383d80501584a18cecd34a093105a82ea86602100053928328e3b028f3a007,
0x12d5f2d462b984b89d2b684fd29e71b0272cdfecdf573a20cdf8518b9ce0e1c1ed4319d9a69412620b505d50cc0420009419471d81479d003a477327d0991039a05a9737c238c7adb15b16b1576f5392b175639a66a641fb4b27327853f5007e09c5cc13c59134b42f1a40cf9b9ba858dbe248fa623f8f4aa80280ac2,
0x7251a2f5321e5db3e5c91a6d9257ccf0a10d7c92d8175c51516715dd15c493c127644fe09ce320ad43190498c080893c52f25f04517df8af0bc8f07cfcaff37a952df9efbc752c8dc77ca6cba92be9478caaba55714cf71704cac2ee8c734dc4069c81d8d8949ed9db2e48d36c6dd16732f3338804bbe72e28a8b3811,
0x993e9751321897382d21000284e84f7af090898898aad47ba3d31ef14d8f5c7a955c98c4e10817c51940c44016a957401c52fb0ede64f3b3293dd6ba319383f3d214caf3bcfd0bdd59f84d9e5e478e54b77005c47dbd4a96fcf45d768907eab9047d4d975257d248ee23b08ee4b1daf4a4b9436bd85dd18e69b80e939,
0x27e7e2bc3e09d6008f9f95fe674e53a241f8752c8dc77dbaa3ab5aafdc58d292e514cf71704cb1e303a4e578ca1a990f24a4f6cec4069c9b6859d253cce8caa17925100977ce044357cc0c8af1859a7812730bb1396687db6918b538780e1c1ec72d034e4a0ca38ec0a3ce801e737e0200ac250c6555d9b80d2824c20,
0x98227ba2bcdd0a4c64604771384205f146b50e12818a8587f1e95500501584a18cecd34a09311064fa416a0ba87349805b0cc0420004b9a4777c1d8938e38a38c7a871071439516a722cd2c947750c6604191dde374c533bb9bea18cc0800dbfe27d188845ebf269ec740b6cb16e167d127cecccede37a4369022a727,
0x7a3bf4cd477f0aaa00a02b094319d9a692086602100037e74068bb4b36edd43198105477a78f19be5d58e24d3990fefbf650f61659e99a8ef0100561555e128633b34d2410cc0420000f5f16fbd7fc250c6604039bff9be1095cca062207340b470ad41fdc9e03d7b5a0ed383b35ed018f8e22be6fafac495cdfa8a42,
0x24c02d82d4b99bee14ec29d053c0a7fcce4d8373891f1e2a83a1331630d3d18e1e1513d123127ebfd1bee4ece26a9db277faa29dca7749d83a91a91adcc5c443a1e44d0819f170cfa9705ce7058eeeab951645d177cb7c8fcdc102df822c4c0c192ea88fa0e6d14d18b53878108000709300b60b52e70d3e85bf28411,
0xcf803a91708425731caa20851a05626060c975447d073498199eeb4848f8f1541d0998b0f89c1463d9396ae6b848b7ffd1fa189e89a891296291c7debca525187461deb944e1f1ffed318635f66e92cd43d9e76283c19e563c3fba511dd30d06981002359fe11349f1ae3037c06f94cf0cdd9616fa316a70f0210000e1,
0xbf9510428175aa5e8b1303064baa23e839a8c4181c3c0840004c02d82dd28cab29caf282a8a92aca8aa98ef0531b003ba5005256ea186b9aaa16220267e5175aa6ea1cd26016cc7707ae3fba524a0ded9889a406f808cdd9068c03b16fa5cd6a210000e126016c16d917ab9e4094fd57f1ae34c618d34f888549284881,
0x1cead9a42620d3cec507823fba508623ba613cda0d0024ddd94fff3fed298d67f844d2037c0466ec84b7c64d2998ef05a4c02d46186070f0210005e6fea15f58923e81d48d9f52e2b9add1739cc5d517459130521685c11a41cb4794f21e9200b1cb0100591614d2aa502067c22f0a7b3718b84d286716f8a0704267e5,
0x6727c65ba4c60b10ccc6448b364647cec489a6cd879e9a893a9018a85eba615d57722bb2ec84cb75546e2b571ea6fc9b4a6c14774dcc8ec462c0576307a8370c9db230f677aeae7ce483762f0b602dc32a32db2bb2e917bd1b52c6e889089f09b09ef5a12a135339219e8a303e32405e3192f63c2137a5ec2f6d3166,
0xfeadc4cdf0757f6ae9d5e3abbb57aeaf9d5edab975736ae016db7391b8f6a9eb455afdc4c96f840d996af0210000e1e8a890931d161362238e6296168381c27b71ed87b66edebb71b21b3d58d65ffa3ded6c551c52e762484a67889a8c70f0210003d4f9c1732202744b93eaa2424c2b9d161362238e629616c0770a9,
0x70b763be9ce4c7c784e9c1e10e50f61047de4ee46ee75721d90cc86ef3243121a2445bb72b7291adc7888991345f04025c2878071c52e5db5b63735c00986613216ec4b1242533c44dd6ea96fa316a70f0210000e12818a858e705cc8809d12e4faa890930ae74584d888e398a585a6fa67a33dca978cd3da9ef8f7b13,
0x30001be4aadc7b63d51ec5572fdf38cce4f0a96fc4afa4398d2d3572d272b462d4e1e042000e705cc8809d12e4faa890930ae74584d888e398a585a0e47b61ed9bb7aedfc0de06f75cc0d186fbdaba75776af5d5f3abdb572eae6d5cdcd700261984c85ab1242533c051e70dfbe2b57810800070940c542c4471cc52,
0x29313a8d57d55d55713de3daf211ee1eecfd95e6df1b1f1dd1b6e5eb9996fb90ec86643779921890d1222ddb95b948d6e3c444c89a2f82012e143c03bb6b6c6e6b80130cc2642dd8962484a67889ba5bfb1dd5c9f52e0b9ce7455164584a8421401361626063a2238e68c5a9c3c08400038452c2d4e98e0c11f793b9,
0x3d1805c2d54c37ef8e52cb7c48d2396fef68519256b50e114b0b640737d7e33f1caaef8c5579557c6cab3e3a55021be0c0752182c43084ae684289818479c79279a79679e791799792b5fb89e8b62ba8b426d6e463b353dcd324f29f6cc48d22d429616c80e0e5456515a7cb231f0b0bc8accc8a216566ae4d5cb6bc9,
0x3d9756fad5e0420001c229616c14d2836216e7803a91134212b9e12a1085004d8589818e888839956fe56fc80e8c5a9c3c08400038452c2d37c1d5fdaba7578eaeed5ebabe757b6ae5d5cdabbe4fb6cc2b7d156154157e55e56e542d54d24092edbe53b66246901b4adf462d4e1e0420001c229616c80e1f58104ef2df,
0x18ed9e2268d6fb6b723dec6fda31c3c08400004e8424c61362238e629616c14d28ab3cf01479c37ef884cfe30860f1db71c57b546d8aee240a36e8dcca0632202745448498e8b09b185b01dee26925ababe2e5da8ba23fdf16e74ce1d9e10506adfbb56f02d54c9e4907aa280513984976dda9940a76cc48d2037c0466,
0x84cfe35fec71739a496aeaf8b977a23fdf16e71ee17333b08de05aa993c1ea8a6a65028246901be0233764b5bf76be04200014b0b46e609de7eb134d9b1543e4f6f4ae93125aaa03a9213b8dcc13bd21738bbbba112653d27968bc25f1bb066b7ea162238e629616e9465594e57941545495654550dce0a6365d2a50a3,
0x124b554eb7c8c8f968c21c6c4441cf6b7c52c2d1b9e7afd66fe24afa1f5010040ea46d858b942aae26fd9a45e149a58c5c30c9a9025a36c624c06e8601503c0949e3bc03bc910601b982772818a85868381cb40f382e6452e4faa895ce8921299e226a126009d184d8463878108002220e629616d0af8514a39214c9dd,
0x8d95b86fdf190c06a58fdc48146dda8b224201263a23c7104cbadf1c375314b0b460b54b7b60e80e55054954559579565195a53943730e13db455f021000354c651cc4cb6414528c46d3194c9dd1da2a57fb6aeb974ff7c5419cce6f1202d54c9e350a9940a616aded83a039541525515655e559465694e50dcfa53bf6,
0x40f8c92dc90941397b526572de73c9f52e7461739c24ba2f8d44da8be2c89a309508428021c6c2c4c0c744441cfeb7daa5bd6fb60e80e304aaca92a8a82af29cab28cad286e629616b878604040c20004601d719bb2880d1f970a7c5d6a97adf14b0b760e80e55054954559579565195a5394373529e78420640a3ce,
0x88126ce0a3ced886fdf1481a85315328f56acfd0cc338f1c495f43e8f5c44e0120ea46a7cb233fdf17170f8de4ce12b7c2c2f2bfc9e0f9f9159991b8ef8a96fc3a964aca5c53292be90a6fb9c812ad7542ac737ced06429ec6d31b18e4fbc96fb95fb2b8e572caf395f9cbb3121eec079267a1b87304d219921469a21,
0x16559f1c36ff977b59d6b39293d88d36ccf5d3d70d9c9ebc7ad1eb87ac4025c2a2ce28e3b1858dd38f82b051e77e23c1bf7c4c990e4481a8535900524efb45a750a9948a05048d22d4f57d02f9b99beb7267a33dca904cf19a7bc18dcd73d964f1dfcb3922d4f57ce7fead359f6cc80dbf035881a29fe97818fd59d4013,
0x24e83f7062a0b88dad89c3e9ee93be8513b36b4ae6ccce2a20f9cc7cfc997b1d4b2e08538e546db948be1ec9cc91a2de0c6e2316a7a9c2e55e57e54156155157c2c57a26360a06313bf4f4135cafe47711b5f91b59c9d131f68570f92156b41ba743bd57922c907a19bf77136be9dd9b892bf19f8e5577c62abcaabe3,
0x1715107ffba6dfc4ee8c5a9ea418188d5604dc2e55e57e54156155157c2c542f9b9f44c6c140c542c180ef31c9d07ee0c541711b5b1387d3dd277a26832cde6b9d4298ca9fc42064365d2a85651c76ec526df17712154c20e5546717775ea6ab02762a17cdccc07c4ee24dc531953f8840c86c3a5c6df5f1b9cf53cc7,
0x217cdcdaac09d8abd4603b2cefc82012d986a320a6e898d80a2e270843c99cc17e5ef8f012ef9c70509558bcf0a29465f3da2993bad335325321547e73c3914a545c792a92a87779639d079267c5d17b9672b256b4529ca139a19df4ed2f68ddc5cc13c5913420657ac5a8857c6e7505c1b625892129d9b5a5730d7f3d,
0x362aa45e2012e348394c2c6ee40ace68be240caf6e7083ffd917053712051b7682a4962da8b22b4de883c90b82f701144c3c086e4b4204a8f21e03c1895cd4f49e92736fa4250065fd7859b7ea0a16060c075a9ea6ab02762bf40be6e7929e07c34f62990140ec21ee628e30bf130dd3782e6492d5b150b09094bc3f4,
0xf27717ae2e41ebe41ab8e83208f70b96f02d54d644f1a9948a051ea64efb735aa567493713d132f751684db31d9a9e463d4e172af2bf2a0ab0aa8abe162abe37382d54d9446ee2e12b7c5a1beb702378630cd93993c18dcd7103406221c4bbbb736e588625a9eab245120a9194e4e4ea265b9791f2c8da556f821f13f0,
0x2b54467b16f6f61e7b808a265f01203d2784025d2430b1baaaa2b38b95f120ae73d562a503150b0051b772202745c4d448498a49e8b09b029df928298d974a9428e3b6780a3ce1bf7c40d4bed1bb8baee6f558a8146ddc8809d17135121262927a2c26c1ba8a67ba684a4f65f20bbdf182137afc6be3cdc03a905b7c05,
0x14c9c919240a6b200a49dc7aa2b68b47c869b92e5d46a4e5542a652281412349f47ab6e6b5037c0466eca53b9beb702378630d99281a031b9ae7b2f32be8f195747d4a77f2ce49755818bd9c5d796c6e9bc03f2cc7810d3d9f130dd3789201f966909428e3b6786dbe3c086501c53b9191f384d88896df14993bbd5b73,
0x10804d3881d4ee15dcaa70de9af46984ae308fe18080d010faf0f428e366495b5cc5d796f7c7caa2aacaaedbf6dbfe5dad671fac9eb47ac949ec62b764dbae73b65c91a6d855308a38ec2012e225fc5f9cb8a2a2ce0e55460a3ce30b1bb190aa7dc274ac6138ca79c7c159c5ddd1bf7c7f1de7a6af0bc8f2fc1a8c991e4,
0x14e5805c8d346ed7b4e6460528b392c25b8b3165e99e9c2c858413d5c942bb9efe6c47fa3242ad566e61f39509c964d175ce99d53a4750ea69718cd367df0592552b57c0ea4a3d4251ae537d94a67958f572d2f617b698b367562d2cd2986b263fba5edbe61a144c4dc93d4830355813b15d29bfeffd653df526ec00c21,
0x1be533cd5604ec576e6b5037c0466eca53b8c23f840d617c2a9ddea0edf031fab715103549e15fd948b571c2c74c5d53f71bc458c6d69b4d4fa44e109c5f260ee9bea6fc9bc72613891777ae307a8370ad24a6d4abcdaf916c08bde274ec2c372adf27f2bf310519e8eb46587b0daae74451edd9221a47d19ad2d3bc27,
0x18a8eab875ca2ff85e19638b9d170cdfbbbd5c2f6d338d65bd8dc3fba50841a542bec50503b368e48134e8f42883c086e486b3fda537fc6dddfacf77585f0bd46f8327d2552478fa57ac387c820b47163b7cc90ae81e58552b251cc618d7d84a58a67958f57290f6986b263fba5a9dc20134e0b9dd2bca5262ff1ae37f6,
0x1463d4e172af2bf2a0ab0aa8abe162abe37382d54d9446ee2e12b7c5a080fc5263db49349d49a09f1e369648d75e10834a857d8a9dbf69dcd3bd611acff2a777ab6e6b54acffab8de814ebd2d4e59f5d701d4810f68d7c482b9d62a0046020340440d617aad3b9a7754efb735a8ad374c47bb14ea90b272c907b40a2a7,
0xa240eb09bec59c716793ba70bb7993cf1c1008643ae3e95320d5751d405adcc531953f8840cb00d874a407810dc93d5f49868388870125ad79dccab4aa2aa03a90bb7e9256e6d06edba2349ee55c7419058412b7c7237816aa601793b8f5452d3a8d4ca091a414b3b7c1be023376529df6e6b54acee2597ba89b663b3,
0x4133c6044033aab9e177120742667e85530b29518b53d5f85c0489eb3d57a6735c370ee3e3352a8618b8fad96433a7dd2ca595d3e8aa36e0a83ac14ec875d057d4472ec4cf7aeeaa0ea46904e2e609e2c89a1032bd62da2766d695cce2a8ce898d8701227acf55e99c155f989e2b26457e9a0c2f5240cf8b0bc2deecb,
0x1234db1b7859ccbf01c928804b8897e70a8b3bbc7095985413b5d7f138ccba183610e092518e0244f4ce3a77c1ed06034d0bcf51da12d3d38590b3fc93721b05896b5b2c8674fba594b4ba574fa203b51b546dc1507082d829d9e9dfc07deeabe751afa1f49f35164582b21704f559822791b6e530d0a212345af9b273,
0x940c542c0e5a05c0489e99c418c824c1a6bd5802f51340c2437eae38b96a5d92ee39b8dd22c88f846e16a15041bbd978ffdb8be3f3f1de5791e38cc011f3f22c2f2bfc54b7e0bef65cefa8907e1d4b22b332371df12be9478cf56755b57355f55292e514cf71452ca5c1328e69b880d3903b1b2990f24a4f6315bb676,
0x16fd00b91a68dda257d2459c9612dc598b2f4cf4e1642c39a6ebf9234db12156b308a8b399345d73a6754e91d43a0f1669b3ef82afbc075f43e9d57b7a435ef77f0d9bfeae4e776ea31f3f29715e4f579c1bb4f91d4b2a8b22cb182b782a29c72c85c113578d5bd5645f0f4c113c8db7292345af9b27304cf1918b57e1,
0x1ef05f2241f98c429c06cd4c2a6585e55e2525cab568b6a317aaf425366b0a6566657f94c879693306acf2b6c8d2b6c804b6514b29b8efa494e46e72d0c686583315bb1704cb895fd7579bee6ce9b225cedac3161c62f49e917b4fac4e889fe705975a2579fe2be587b0daae78f12b2ae886b3a76dcf23e8cd6969ca9,
0x689a06051bd71d77b51dfedd9fb17c7e7795e479004b0bcaff152df9120fc566646e3be257d23d59d56d5cd57d54a4b94a29652e0994734dc076365321e4c56ed9d88d36c65f80e494897e70a8b3bbc7095ed75fc4e332ea0c069a179eadb9fa99f4b1f741e8dd238a3b2774ef1d23833b9f8cbd802bb394ffc02c2bd,
0xe469a37691672584b71662cbd33d38590b5fc92156b30b268bae74cea9d23a874cfbe0a0c069a17b40c15f510a35eac4d39aefa68fb40b59ba594b4bae1932d062838414872429d8aaddfb7efb7e89a06051b815e4855aacd64da74cfbe0abe28dc4d39aefa77a68174b296c05acde1932c838bfee9834eba6438ec875,
0xf6f486b15ef782f9120fcc6214ffd5c9ceec2a6585e55e2525cab568b6af27abce0ddb358532b332bfca643cb4998364ad8bc94ac5d90096ca2965371df4929c8e1d006ea47ece583315bb1704cb895fd74b9bb42e74d912e76d618b0e693d527ac4e889fe705975a2e79ecf3cb0f61b4acaba21a4e9f1d391f466b805,
0xec2e03429e816277077ffc02ddbdef20366a7fea585e4a317aaf42535793d4accc959656d91256f2c6510b28b57cd5d3565b5e4a0c641263005edded2c51c51d239077f005e7c1e7ee5938b174bab1d538e66964207d2ea9771cd11c88dc2f69da5a85410600bc94dd46617b77b4b14714748e0cee7e32f600aece53,
0x2af8a356aa858c641260d35eac017a89a060df9d019f2e9641efb0207172fcc42c6b3a7666771ca45445c4504570a90da5a85410600bc03be0eabeaa2908c113c3503ce877d6aa858c641260d37005e28d7a8df0d57d5594f6ca6aab89eeb86e39f63322fd31c6fae747d38b7dfdda448aa08319802f35a0b8aabc86,
0x59f384efb9e103f2f47161bef216b79cfe9acb0bc92fbb55e159990f4fef6ff1442cb3f26e3be2daf2675b0b2eb474cb3f6f4b1699704cbf7310de74ce91d676e3d30df7a4b47e76eb71c142d2ca5b0150152b2aef0c9964310a2946838bfee9834eba6439214a68ee9d81baad78750ce3c6676b698ac95f8617a9e1df,
0x6ba6439214ec8754ceebeaa2908c113d79b2631384205f14667a44baac8efb66ef6fa316a7abf0940c542c380913d33944d030b8cbdbe6e6b8568bc361b26dcf79a3f059f6ef69631628e28e91c23be7e32f7d34015d9ca6998faa241f98c429a6eaea94972ad5a2da2ac2da990f2d2660d36eb9925391fe2e257f5d,
0x1de9a05d3ee02d66f0c9967052ffba60d3ae990e3b21d533bafaa8a423044f5e6c98c4e109267c1a12d1ed367825d547c6579b3482717304f1644d0819f3477e7b7cc342888c5a9eafc2e0244f4ce7443dbe396816838a85828183b52584b3fc838ea4b93706580373e9de9219d3ebe8e02f0c996431705b052ffba60d3,
0x6c9915fa6830bd49033e2c2f0b7bb2c1d78b7ec59c716793ba7664c08643d2a62aa9a696a6d8efe040fe4102f192ea3a9d3bc5cb78b395eb3d27a4f120ae7231eafa4c3d221c048ddbe773fc26ea299ee9a1293d8819f04025c129f6f985412183610e345bcc77d62484a0d735231c0489e99c74eff8713766bbe93e9,
0xac52e24544d2e8e7ef9b82b630b47162bace27a462d4f57e1395f154cdbcc4f159322bf4d0617a92067c585e16f76583afd8b38e2cf2774ecc9810c87a54c555340b5b9e0349fc0bd70a641aaea3a9e6b8a632a7f108190d974a3e251c76ec571df70123d5f87e830b070f4883b9cbf61c084904ccec5dad982989e2,
0xee5e47cb23689e39e29eb3d57a672bc5bc62e4820b4715ea2882a89a0600e744ea26313b16e07636349536cfb02d6e6354fa1739c570ca9fd51645d1109b43ef96f91f970b83e081fc8205e321d513be3e20a3cea70277fc77de870b1303110773463d5f87e893da63b43f04a101afe7ae2be3dec4ff56e27c18dc6cd,
0x1ee928ec477864cb218b30e61bc05405686d11b01ce0d90e4853b03676932b51b5349818e03ba6b2b7772232e4d86c0c593ecbccafa3c65ea55d19293d8c56ec9b75ce76234db65c8804b8897f17e70a8b39714c2a09daec456fe2719977526183610e122722e090f7b9240daeaaa3c0864638092c9148ca727275132,
0x1479d4efb9cf035ced259545d796c3442de552dc2aa03a93207b6cedb4e60901e9bcea054df188eb70b8040731edb8dd2067ac99c9cc301ef65516df478cb242527b3499834dbae73b04d24be2012e391fe2fce15167185412a89e22b7f138ccbab53d4247275132dcbdf2fae46d0ed0b4f0fad35ef4968e4d7735c16,
0x3855e6903f9ac081662bfce2a5f5c2c7814c9dfe49677eb37e13caf021909be2f1c0b479c107d5f849a15910f545132d97043376423140e87b2e724a81db34a77d18b57e170120d429b28f505e8f0285e552bc6a7a65cbbc1a7e169fe7149e99c0b4714a20aacd05d864da49a4e6e2dd648a24153bf3ae87e5810c840b,
0x1922aaa31c0489e99c8b92082d1c57a9ee7ae5b38a796a3ba778e02190817d0385efc2d26f3bd35f5cb974e856bf6f554ab7739fda97954fc2d0fc02a7361579a40fe6b020598aff38ac017a5f0beb85af1a91e050fab24d0afb5265b268988c3ca0766c8e0a10f7d19c28a51f78ca614ac2f17954af1a9f85a1f8054e6,
0x80fcb31e0435922890547275289a0625c73b817d03fcefecef8d429b28f51957a02dc9e0432102f7270424d0a265b2c4911bb97a27cd04cf1b426cd93ca7bb3bc92a0779df682285ace9462d5f85c048178bcaa578d4fc2d0fc02a7361579a40fe6b020598aff38a4f4ce4beb858f029149fa2045136852794f366f677,
0x1040b5b2c6c4ba2ef944155996a0bd1e050bcaa578d4f4cb977834fc2d3fce2881beb96571d4e3f1c78f2d4733e777d1f3bde7945021908168f36cef04bf0934287aa28996c866ec846281f2e724a81c109ceeb53d417a3c0a17954af1a9e9972ef068cbdf29fe169fe71451055662b4dd38752c907a19bf767766ef55,
0x18f0285e552bc6a7e1687e01539b0abcd207f358102cc57f9c56ea78c491b4cdb04e04a7d78baa8bb04ae155669236ff4448d16826a9ee846e6b92794f341dfcb3921155038b59d2084e77062e77d18b57e170122415323696ebaddd383e2f52e7728e3b028f3ab3bc12fc24d0a1ea8a265b219bb2118a07cb9c92a07,
0x8514a3851ae29ec5dd29852b2599bba930c1b08709ed90090306d8aa8cfc2e0244f1cf14f59eabd3395e2de31724105a38af5524e38e77cc56fc025b3016b73d8e805df25df0bc641a853651eafa440edfd94f6ca64f024d150455d2482d6748cb1d3503e3cfed4102d6cb1b12f8bbf2f973b9471d81479cb55c285e,
0x8a57a930c1b0871beda96a4253b36b4ae61afe7ae2a8c5abf0b8093a26360a062a1613c73c53d67aaf4ce578b78c5c904168e2bd4e5d899ef5e8969be084de01d4810b18c4e5ed4bbe9094d691afe7a539c206cc20f9cd6a881fa0a062a161a0e22373bc5c904168e2bd58eabe3e108f2f617b6178e0a16f6cb9134d9b,
0x11a8537dc654feab9dc698c42064252c524942436216fc5caa2aa03a93207bcef8103f9040bc64bab977d977ddb5b62082d1c55a9eafc3f4881e61e8503150b0d07111b9dc2bb0cc45b93f72e07091351645217b9c151e03c87a48aaa8c701227a6722e4820b4715eacf6c075274ef8423cb585e3828597214528d714a6,
0x6a161a0e0dd4537dd3401d4840cf805210c1e7cefc5a3cc94fd8b38e2cf2774ecc9810c87a54d254d02d6e635140c41261fc7a20c0178c98ea13216e40fabbe90a5a94ecdad2b986bf9eb8aad4f5744c6c140c542c341c582f84c53de3c086312e13caeffd8b38fe316793ba7664c7cfc808643d2a692a68ea59016b73,
0xb87805e320a6ea1532914463d5ebbfc90177ba8eab5df67ae9eb86ce4f5e3d68f5c3d60d9ca38ec3e20a3ce55df68a82838581888dceeb53d5f87e91039bef8c31afc67e3955df1af8d9567c74aa4942403a93207242e46dffb1ef685e2afbc83ae2672952924a12f886e9bc03f2cc6935df484a7e771e0433d4242818,
0x175573cb53d5103b41d57541261060c89be462a2ef958e887e6e0f805e326177388842ef05dfe9f84a0b9854127430c1b0cd2e0c5759c4f41c6fb640caf7c2e7296b16900b5277fb36b4ae6715463d5d131b0569ba70eba1440090ce3c5d55cf03aafdd7a4f5f15b04904e04bc567fbe2cceb9d8bb81bc06ebe5d0dc1,
0x12b332bfc2adb25c75eaca6e3be96ae333df24b8a652bcee79f61bec9674e4e9c66b805346ed22ce4b096e2cc597a67a70b2168f3f17f254b7e1f3f2c612156b3092b5c5e3ac83669ac9a2eb9d53a4750e85459c2012e01d4807c34fc167c1e2610848427cbf9dc1d78b55f42671ecc34288be87d624ec4ce27fab713,
0x12ee3f0748fee90117c2f50c04048bbb8092567fd5c6f40a75e96a703e1a42f0d67f8008c040680881073a27513c8ec62605adccca9fc426d0c0e56c0a3ce38ee37b610ddf5727d4b82e739d1545910fcf7cb7cdc170f00bc64bab0bb9c2c0c44217782eff4463d5f84877ffcedef782fa037fd4b0bcabc518bd55e4f5,
0x18ddf7012233f09e18429842620d669ffc2d3bea59800eaf72a6a35d7761d23fba4045f0bd43010122ef7d3a89ff4feb7d19e8a3251e5282e7dafb7f6c3cc78cf231c048ddd6cdc4c7eb5f6528c6f8dfd8327d25d26d24d27525526796f94cf0f1f4a1b29021ed1c70f904168e2b389e918b57e11847f5613c29842620d,
0x5308fee90117c2786b09811808080122eeb53d4c13ec45f445e845f045e9cb5734ece253f55a317cc618d5f597d7f1ae30fd63d9f0f572858d0567958f5f299e040b5b09d45416d1507de08397dd26ecc5635df715716f48135cdfd36b4dcc8ec460a3ffafb06983ab9f391ec8ad94b6863bd1b52bb2c91377c7c69c,
0x5c9b99d3bdcdeb80bd5b798d29e315852b76d4aa05118f57e1708bc4f34f14f59eabd338de2f731f5892e7b8241d48de8b22c5d84025dcf63a1d13da2729f513ca27144f10dadc8cee66fda31eafc2293845e279d16fd0a7214ee93692693a936ca3c6d2c92b77c102d6c2751505b4541f7825bbe1d2dd25982620dc0d,
0x1424c74584d8883b98a44f315df436e6920213d9f130dd3789201f9663c086501c8c8f94868c2250e36220065fc51c76cf01479ddbbf45dd6a7a852279c56fde7768a8283858188862eeb57e11489e745df47b1ed367eeb82ce399da264ce719c7c7595e77792b009d0ac338f10755fbd7194730bc66885e99b3fdf15e1,
0x225b8b3165e99e9c2c85ac9917f35fa68fd95e490ab598461e4cbe5be64d175ce99d53a4750e85459c2012e0ab4bb362706897c167c1e2610849822791b6e5529a0d4128390520c419284ac0821303af168d4b187992957ce3d9030d0a2624afa1f5b13389ae4ff56e26eaae796a7aa2f0c0e503150b0d07191013a2a2,
0xa8ec9dd3bc748e0cef8c34de2eff736f5bfd67f58767fdc6ca2f8ac6963c31d65ef8ae63d78a7aeaae9facfa8ee57c037aa6d3454d5b55ea97cbd720ef586b4eae494e46c6994cb9bb42e74de257f5d5dd17b349ea93d627d618b0fe739e7b3cf2c30b2eb452b2ae93a7c74e47d10db39eed00a68ddac8d989e2459c96,
0x2e11789e630383951594569f2c8c7c2c2f22b3322885959ab93572daf2518b57e1708bc303f382e64404e89727d5448498573a2c26c441dcc52279897797ef9c66727854b7e257d21cc6969ab969395a316afc2e1178607e705cc8809d12e4faa890930ae74584d8883b98a44f312eef8ab12b14b1f741eadd1386e91c,
0x1181e4bb839d13a89e476313d4d0ab4bb3044f0d40f35ddf57946db97ae73bbe072b6f6cfda6d096fb7ce43b21990dde64862434488b5235b9b72b73c18dcd722e5db5b6223c4b16c59091344a2f99e0804b81479c71dc508ded844bbab93ea5c1739ce8aa2c89a309508428021c6c2c4c0c74441dcd18b53d5f8452,
0x2193e92e93692693a92a93292407810dd054a68350520c419284ae49ee62488f713294dee24be2e49a8bc19ba1e9253763a964be0a6fb84025c03a90c21090290860f7168f3253afb1247d7277b13389aa76c9dfea8a7729dd27771373cd9b2e74551645844214013626063a2218bbb389e918b53d5f8452708bc4f3,
0x18c922c82c1277f02c075bbea4e4548a231ea70f0088238ea13216e40e085977c89a2f82012e142ae4fa1739ce8aa2c8921a30950842802250e361626063a220065fd9e0f8828f3a9cdddf92ee303b80a51789e7f8518b53d5335fa554b7537db022899fb078156977ee033793ca7812a3c0790f1eefa06da6c90267ddf,
0x43738933d1460ee6ef928c173ec2c7a567eafb61eca563c1d349bfb2611fdd2be533c045f09e118080bd504747b1ed367eeb82ce399da264ce719c338f11f1d6579dde4ac02742b6cdb71d7197194730bc66885e99b3fdf15e1726ee74ce60901befad3eb1c8bb222683a0b5b70aef2a98c77032ec53167e4fd6eae4,
0x207bffbbf11e5ddcbbbd46eb3414e394819f08bc297ceff62ce38b3c9dd3b32604321e9531554d3480b5b9bf90432a1a4c9751d4f520c011f4987a01ba182bbc44118298d974a9428e3b5e1051e735437ef8e04dea08fa01ba182bbc4797772ef0454a635fcf4840c841256e361d281f192f54113cef2dd044033aab9e,
0x3a4fa3d54f36ab02611045ee7c12e7b1247d03a91bd16458bb0804bb98b1adbfb1d11087be9d4627f44ee89ed1394fa89e5138a27e44edadc8cdfb14a0f7d18f53878044112b4dd3875d0a20048671e2eaae7954458e0ae837389fef8a314ce6f2c89e3522814463d4e1e011047f9b28e3b24028f392837f76f8d7f3d,
0xbe1ac35dde54c00efaffea3df23df463d4e1e0110469e795de2bb813d7dc9026add218c835240a62a65048d27d1ea822625c0be81c73bfba9141a1f28b59d247d54835799215d0503b01f192da31e369648131068fee90117c35870f7dea8234f3e34e3d5158f319bb2027afb0d113bc9026add218c835240a62a65048,
0x4b71250900ea40860f5467a82208940c542c341c07d70a31397b1257d1be2d5501d4909de08d3cca061a0e32bbdf804b66320d429b29f43a0397dd26ecc5635df715716f48123e34e5737f4dad37323b11828fb17febec1a60eae7ce47b0281d915b296d0c77a36a57656d1c9146bd5e9661696690988347f74a10811,
0x71c70941063305fd721b45baa6ea69a406e863bd25b828f386fc5ed5c9f52e0b9ce7455164535249b42d8d2170402b2794f0254790f4902623c32694813d5df22681c6fb640caf5214b58b528b9bb34269d4c6bf9eb8aa3106070f0088234f3983a140c542c341c0e5a0508ec743d4b03d577959e4603e32693054dee,
0x34f36838aaeef88b1ea4f6a4f2a4ff741eadd1386e91c51ccf9f2774ef1d2394f7f04382f5cceccaccccc98e295171e4acd8c9efcfa72dadcb2057c3f094350a062633032f7f1ef9fa7971afa768ef3e9ef86d9d172e91541063301d773eab546d7a961d5ca8c19f4bde2dfd87e9d4f336d7d3b477172e7d3d22df0ed2,
0x1391fd745872c3ad123e8869a376b2364b096e2cc597a67a70b216bf9242ad6612527b3268bae74cea9d23a8742012ef82cf8c2109075e2d57c61a144c495f43e9d55cf366dce896e35cd469aa1918e1e010b03dd504327d26322e090f4b93eaa290a8f542c2b9d1684a7a481311e1934a4ea1aee74423b1d0f54112818,
0x2aa319bb238bbba1a2277823b03ae17b211a66debf1a41ca30bd496803dc85859a5d9640cf845e1483a84a3bbff62ce38b3c9dd3b32604321e9531554dd4d34b4f7d4f4902623cfe41064d29325d4750d77581d08fd1a0a0e8f438d89818e8aaeef520c0e1e0110469e66eb3414c394819f08bc290956bb89efb49983,
0x1c88e5bb4612a1085004581ce361626063a2202f7c52d81e9e68c7a9c3c02208e556af3f16aadad79dccab4aa2aa03a93cf7d5c741b91bcea3534ab282a8234f3d81dcf7ecf7db669e0502d54d94c69aa378d47017ab56ef37b854ef58ad81ccf7c3aaedfa0ae8a7db3518e1e0110465c75c6dc667378dce01ac7aa2839,
0x18ab2af2aca32b4a72a08ee17188c17c0b5aefc5ddf93926d8c04b4628ca2dc9e0480f76f724d2df7d3ead2660d4be5e9c8feba2c3961d6891f4434d1bb591b2584b71662cbd33d38590b5fc92156b30af8c9a2eb9d33aa748ea1d0804bbe0b3e3084241d78b55f18685131257d0fa75573cd9aae4fa972e7745516f6,
0x11da2a7608bccaa0a92a8ab2af2aca32b4a72a089c0ead9e3e7e4c5a3a964b9bb3426b8ab577107ce7d18be523e24a21128bc3b13031d027b1efa5efbd5305aa5bdb045e655054954559579565195a539411044ebbd3a8117c2f54c1d822f32a82a4aa2acabcab28cad29ca8238b5e7cd9eec8bfb5df608bccaa0a92a,
0x5d55cf36695efcb8b049049fef8b73a6762e6f02d54c9e3a16a650288c7a9c3c022088bcce0716ecbb8fc303b489647817e5ec64d290252fbcbdf0608a7d156154157e55e56e5518f538780405aa9b2870381f1925b920a991af7646d3608bccaa0a92a8ab2af2aca32b4a72a08b54c651cc4cb6414528c46d3194c9dd,
0x10abca72aca32b4a08822f52314a79e10819028f386cadc37ef8c86abdfd822f32a82a4aa2acabcab28cad29ca8231175dc52381e9bb5f0752c84025cd5dcc2c6e8e8c566a19ea083aefd1be22818b79f8da858b7c30693124d0711175dc52381f608bccaa0a92a8ab2af2aca32b4a72a0895a6e9c3ae8510024338f1,
0x1c2c85bbd6695fafe52ca695f061e4c4855acc3f8a2012e151673268bae74cea9d23a874cf9c273084243c7e0b3e669f1683aabe30d0a2624afa1f4eaae79b36e71cb76bdfa4cae5bccfa973a3125d17c6d442773cfe2c89a309508428021c6c2c4c0c74445d77148e073aeed52deb7db045e6e1e18100c12ab2a4aa2a,
0x17c9031b9ae2c5992dba329c8c376e18a000d6d3159229416c490541c8bb0ee7275299973f415e98f88b8f649fa9d54eca74f23b2c93a4638634f9eb1b685d2ac87bb0c5bc43a7dfbe70d3eb3b94be5eb90e46c6994febabba2f4587f3ab477240d7a6e9595744359946ceaef293805c8d4cb22c88b392c25b8b3165e9,
0xd05b124152c3c0840014c072a243800d092093febe25e27d26e93725d5d216846089e44aa1a2e8450d4b18659c30985adcc1e7a695f6bd03150e3f65ea9c13842ac505f494471b409b628f7b581b62ab0361002f4419a8714b930b070b8f02194d4a23164ae4d86773036bef0cbb932dc819019b26dc22646d0231c5e4,
0x44613d741a9630cb3843cf4d2bed7b8fd8e0a109c21051e4a0bc4d73183ba37be238da04c2466161e0435288c71791f22c96dd194e4b92bb932dcac376e72751dc22646d3030c5648a4001416c49054a67ba869891150985adcc062a1c7ec4e1085530817ec1f0e4d737b7535fb87708991b44f59e99c11c6d026123,
0x7c084001afbc32ee064066c9b7088118e240c311b9ae2c49054cc96dd194e461bb76b698ac9141c8bb0ee72751ae777265b9576b8bc8f94dc9b2fbe5f5552b07863d754a9b04f1646d2687678bf041a63ba88c27ae8352c67b5ec35bd0a652a8d45c868b47708991b4874f8c5b0b9c8833ef63a4c2d5c2e1327614c775,
0x84638bc8f920618ac9143735c58920a9992dba329c8c376e7275299d681935c09c129ed5dd4faebb4c0706bbee24dd98ad9fa91862c9ed05dc79a6dec064d71ec133b070b8a70bd530c53c3ea8d0c5f59bd867934c19d253818362095b62a840269c5adcdf038e0a13c0fb6a76a539c715edc14148deecc60369b070b8,
0x1b81c840014cdc1a37bb305c57ba675a067c9413f9198cd12730377ebb996fa4dd27216846089e44aa1a2e8450d4b18659c30985adcc1e7a695f6bd03150edef98587810d4a23164ae4d86773034001ada621c8bb0ee6b9ddd5dae29b9365f7cbeac13c40f3fbab24034e17a7aefafbc32ee4cb72064066c9b708991b4,
0x7423044f22550d17422b6246a58c32ce144984c2d6e60f3d34afb5e818a87ef7fd08deebcd7aaf15ecbc979ef7cc2c3c35288c592b93619dcc0dafbc32ee064066c9b7088118e240c6e6b8b124153325b7186edc316b698ac914444d060cb194e4391761dce4ea35ceee4cb72aed71791f2609e2c8da4d0ecf17e0830c,
0x657b88181d0db76576462a8dd0965d4b9c389acdee298d68c392af0b8b1b4048ba662f83b7793e3d438b9579a290f761fb74183ed01cada4eb001cff6b64eb101d03688f16714672445178cdfd6fa70b83bdf5716f418a0bab3b855c726728c700d5373ae80700355910876657552a12b48cf1671467244f60326ba42,
0xfe8de8949f1d78eee8982e82879c7870509e0730e22226830658ca729b9365f7cbeaaa560f0c7aea953609e2c8da03cfeeac900cd0ecf17e082af3af1a88232750df5b4c5648a674cba69931c8bb0ee72750327d0ddae777265b90c371bdb0cda9dad76b8bc8f95c382dad05b124152c3c085311f7e1f7f89f69d8276f,
0x22fbe76a1934c9cdac64d6d4c2c1c2e3c086b698ac914a0b62482a2226830658ca721c8bb0ee72751ae777265b9576b8bc8f953058b8e4bc650dfd5d9b6847b3d4b3e3ef95c0eb227baa3ab5ab8e5d35635620607436701eecaecebcd9708e36b9f7d67b9c365af54730b0cd0ce0c99f50654fb03327d1a438606309d,
0x413091cf74c910aec2e3c282d8920a90f3ff38afc2d3bc1a7a65c8bcaa47814579d78d4414c071626624a27225c94471b4afbe1c83771bdb0b87111f5c3a4ec299f680e56de75bde5f9e0035fed562ac75880481fd67acd1212b48e714674449172e46af7b1e1294f065494e4db47d3f49ba4e423044f0d4b183cf4d,
0x7a8d73bb932dcabb5c5e47ca6e4d97df2fab04f1646d01e7f75648061e7fe715f85a77834f4cb9578d42f2a91e05081441559a99f680ee39202a06c7347214a238da04e0949dbc76c3c632a8edfb8e1db4faebb61c4a613efb175fc3456813bb21eec6e58a60edd848b19eaceab6ae6abeaaf194303b8e4d4614a238da,
0x44e10813f9182fc5d98cd12730374c2c3c08533ad033e4a09848cc60ee9925e3afbe083dbefacf73874b5f64fd260e39089c5b46089e39980cff4bf489f78fac7d1a5d8771d5d19d11d1ed138eec7563a352c6e056050f3d37dc1921f23e1384297dfd030b0b8f0d6d3159229416c49054444d060cb194e4391761dce4,
0x2b402b0a9036058ae2b5288c592b93619dcc0dafbc32ee4cb72064066c9b7088118e2f23e4818dcd7162482a664b6e8ca7230ddb9c9d418ac914609e2c8da432e0721000532886142ae3044f6c48d4b19ec0f3d3419d2506857b30b006de85af55ecbc378af25eebde04299355f1e0f3d347050bdc0a3c946487c238da,
0xadad05b1241501e7f75648058278b2369ada62b2452c3c23c0a17954af1a9f85a5301c57126eb7a0c593da0b82e70b8a1af908471b46089e04d19bd891a96319e9121e7a6fb83243e13842c6ee4dbd08deebcd7aaf15ecbc979df7fdf7ea2e8510f323996ce0aff3f1de7a6af0bc8f2b31901f7cc2c3c029546a2e434,
0xec490541c8bb0ee72751ae777265b9576b8bc8f9304f1646d01e7f75648061842000a64d768eb0424d0a265b21184f644f754756b553563575e638284f03a0b89b9365f7cbeaaa560f0c7aea9539a1d9e2fc106a1be74cba7d0dc61b81d0d99708e36a1073b5aed71791f20c9b5ceee4cb724c98e45d877393a936b193,
0x14037039377a653a8419d221ee616ecbb8fd5984b6e5320f325221eecc1c3ae8d77dc55c49bb31597aa71bd012b3f5230c593da0bb8f34d9ce05ce1709d30fdf1a963761f46ed0454782d6749664aa074360e4d732e11c6d420ff9db968e2bd8de1319da864d32736b193decb6b6171e0148ca7277089ada62b245282,
0xfdabb6fedb0d708a9c81c2dbe06f03b819c0f606b037baccb4fd5aed5da1224d0450b56f384c062a1a6ee238da441d1f09c2167efd8712e3c084000ee6bef0cbb819019b26dc08c71206188dcd7162cc96dd194e461bb7393a844d6d3159229416c490546b9ddc996e55dae2f23e53726cbef97d58278b23680f3fbab2,
0x69935ddeaaeaf6a96aede0d54750385b413f15e1791e5ae3268421faf51224d0a68265b22284613c352c616ade7098705083cf4d03150851e4b4ddc471b42708409fc8c17e2ecc66893981ba6082c2e3c029546a2d35288c71791f22c96dd194e4b92bb932dcac376e72751dc2260618ac914609e2c8da430840014c,
0x1d8920a9ada62b2452c3c0840014cb96e1306f7f038400bd1066aca75a04c370326bb42449a08a16ade68930980c542bfbfcdbd08deebcd7aaf15ecbc9787f7e7f7c9bbdc0f61e0420007735f7865dc996e40c80cd936e04638bc8f920618ac9143735c58920a9992dba329c8c376e727508991b4a66e0d1befdf05c57b,
0xd8781080005bbd32eab17712f81c37b105d2fa2dcf817d038d46410f76627085bfbe42000fa652eab17712f81c37b105d2083a07867377154c20e4d70e0a1396bc0e76b36bbd96d7e8391761dce4ea2a9583c31ebaa54e687678bf04111c6d220e0f3fbab2402c13c591b49b9365f7cbeb5dae2f23e4d73bb932dca82,
0x8228985dc48553083935ce5b60e171e042000a64d57c7bb0d47a37ba340cb3848ab698f05ace93fdfe6ee2a9841c9ae1c14272d781ced66d77b2da852329c9dc220e45d877393a8aa560f0c7aea9539a1d9e2fc104471b488383cfeeac900b04f1646d26e4d97df2fad76b8bc8f935ceee4cb72a0b62482a6b698ac914,
0x68866089e0a21bb8d4b1bb08228985dc485530839b2db0f021000272783c08ddd170108000beb85c3c32952e5d3a007f2fa3c0a208702338bd733b32b333322fd1fceaa9be7fd2ede3e9721eec3198fdf65c6da13f6f8189de0d05f578d48f029697e169484fc0290038b13312513912e4be93749c846089e1a963761,
0x1fdd59201609e2c8da4dc9b2fbe5f5aed71791f26b9ddc996e5416c49054d6d315922961e042000a62b773d59d56d503b8e5fc0a56813bb909b9629982279848b18d4b1967bd853341144c2ee24bc650c55308d461c9ae9ee9ec5ddb8f0c0c3159228ee11323690ca3ecbcaa1f805478149cd8577834fc2d2aa4042000,
0xee5416c49054d6d315922961e04200084d4cfb4a72070b6f81bc0ee06703b5da12250980c5cd0f38f0e0a1051e4aee37b6eedbb71fdb6630775ff7f00fd00ff5bbd45d1a0659c347d9156d3398fcfc7785e4782d6748d46410f7668f84e10aff7c5bbf12e3e814ca55068b402b0a77088391761dce4ea08e369107079,
0x1b02c5715a9446388b25b7465392e4aeeb0ddb9c9d4770898186280035b4c5648a505b124151ae777265b9576b8bc8f94dc9b2fbe5f5609e2c8da03cfeeac900d32ef7f4208bff7d12a868ba1145ea9c197d7a2d6e67aeeee110722ec3b9c9d411c6d220e0f3fbab2402c13c591b49b9365f7cbeb5dae2f23e4d73bb932,
0x117d2fa196d27e7e2bc8f06a3220c17014ca35168053b8441c1420a3c94471b409fc8ce606eb04f1646d2c3c08400063344d3159baa6e0771ce8414a89484d06089e22aa07fbba0cb3870676d3fe016fcd79a731f9f8af0bc8f06a32501f8d4b1a13079e9a062a1203f11c6d220e6161c4f021f40a652a8d45a01585481,
0x7af7810800299f43e8e742f0e50fcdaa9ce7825f207751191bbdd0dee318cb38464f1e95f6bdc7ef80fc4e10817e2eec3c086a5118e2f23e4592dba329c972577265b9586edce4ea3b844c0c3159229000304f1646d298f85d5ed52d50d5f0981c2dad7684894260317343c68e3d486aab488aa8d6ee3fddd31e632ce1,
0x1702883d51afd7e630f5502303651f7d7bca9f980d00cf14722ec3b9c9d4801ce2a226830658ca7255919dada62b24516b445416c4905410876522609e2c8da7a16bd57b2f0de2bc97baf7810800299235f216c4982b7bfd85dc22646d2293fa3775d648a24152329c932dcbc8f9646d16b445e85af55ecbc378af25e,
0xf865dc996e40c80cd936e1132368118e2f23e481862b2450dcd7162482a664b6e8ca7230ddb9c9d4f0210003377fa5327a7c340c6e1c86e449103f081d7a301b4a65b96f62aec951b136a3ed18e01a12d76b8bc8f9736f2d864ec89283cfeeac90099cd52cd0ecf17e082c838d1b0480df0ae7ef034830d1c037563cf5,
0x79b796936a3ee193b2672c83a41a20c6068c700e8070035595ac210ecef6125aa58d1868f546ca34253c59c519d1124455d92bb9ada62a0b62444d060ca391761dd5dae2609e2079fdd59201efaf7953f3015fafcc61eaa0601bab1e7ab8160901be15cfde06687678bf04146de85af55ecbc378af25eebc6ddedbbebe,
0x99043dd989c2102ea4a238da503f2595bb6014ca551a8345a01585481b02c5714ee7a16bd57b2f0de2bc97baf1b77b6eecddfe9afbc32ee4cb72064066c9b708991b408c71791f240c31592286e6b8b124153325b746539186edce4ea78108002994430a15718227b6246a58dd841100d51ebae9a10cb1d2dd3e64903f,
0x6006ab2210ec892d52c68c347aa36519e2ce28ce488abb2546de85af55ecbc378af25eebde08930c21000530fb3a241c9ae6811c6d11409b628b5b987bdac20cd594a0b62482a5305fb045130782ee25c7855309a070508394a522aa0288a5e6c3fddd09b7968cb3868fb865b4ff805bf35e69cc7e7e3bcaf0bc8f06a,
0x1608722ec889a0e82d6c6161e043e9316c40ca3b9e2fdd59201de54fcc07cc61eaa06ac79eae078573f781b3c5f820ea5118b25726c33b981b5f7865dc996e40c80cd936e1132368118e2f23e4818dcd7162482a664b6e8ca7230ddb9c9d418ac914800299eebeddc8a0e4370b56f3e6de5b3b2672c83a41a20c607403,
0x5cb6107db53b50c9a64e6d6326b6adf39b5cdee318c9e3d03150d878108001dc22646d301b8a57c95381bea04e7dc841b7cb273a01a64b770807a7c705085530b7b051e4a1c9ae2ae19b11c6d581f981fec4a24c2633d2243cf4d03150e81fa36f4237baf35eabc57b2f25e36ef6ddd9bbcd0d82406e01b5fafbeb079,
0xa7e603143f3187aa816a1d58f3d5c0f50f8573f781cf9b3c5fb01baf9e06c2738836b25ebea725e953c9ce807ecbc7eb841867b6b7cb72f1646d05eba6ce0cb194e4eda5b3eee4cb72e41a0683d731592296d95ebb8bc8f95a0c77393a9b124150840014c6fdf1397b43179bcccf0f545068c23e335d0c3935c238da,
0x29fab2c8f2264e48c922c8107c0b81502c0500ed1f2dcba9391522824693e80cb0f021000533047cbb506cdee3182fa4a3278f41b034907f2ddc208e90e4d71268508e36899b9cee5b083bc0fb6a76a1934c9cdac64d6d5be736ba9762a87c9bc263c19f96ae0e20fc20fec3e8e87c2ce5506573ddbee7f7565c43de5,
0x7c0840014cee9ffe9f1543e7cb5706507e238da34efd08deebcd7aaf15ecbc97b20fe195f39f3d436a1c50f887f73dd8ae5507edace47ebdbef03f40dd7d6e2dc84657afc34b6730cd922f5da0f3269b39b9ae3b6b6c81a0303d7c83b3dc2b563f31ef2fee223c4715c4bbb7776e1dcdb819562d8862988bf67ecf50f5,
0xe8682690cd1a6485aa4422840fcd99704e6e672dafd03845d8ae289a275dcb9ecd0304182c1c3888fae3c0840006b36b2eb3eb2d5bab06cc6cd3126393955dfa894811df86de86f3d8a27c82ffcac578b38cded33cb241e91d7a8b82df317ab8e8349af1cb246569e59a8737711713c9a3f98be7381a69741c2e1ecb0,
0x20b1c60fe8666100015a2158f3942b8af09fc85567f43267000446c3748265fb2a2813eb8a78b78e26df4d1f74b196a2c45a8150710e81c762f4ca1790d66e4cc3bb866fdd683f12447a45918cd27b912b89610bd8b201b6ccacc557a63792deb07c87bb3b2b8e579cafb95cb2ba4aa0a7d98e1cc1e499a98898f18eba,
0x5734b2d8cb4eef151d567af156bf97272c907b1afd1767aec3111751705b9a1bb3af36d9db8d6ceae3a0d83042e54da3b205c72d89f724fb5d88aec3c0840014c8eeeb07f59ba1ef3c99d0ccc2000c15f1a521b6d2f1a5d445e8e415e762737c69da9781cd4baa97036e54b8a97e52e7e8197a0610007e37214cc7d4a,
0x90800299f8dc85b618c754a2b2d734b2d8cb4eef151d567af156bf97272c907b1afd1767aec3111751705b9a1bb3af36d9db8d6ceae3a0d83042e54da3b205c72b89fd4ada2bd84e1af7b7d83f0cdfba5a168c4911e9ee17245918c8a926cd27b9241c4a625d9c15a61b61b6170e1e042000a67e37216d8631d528acb,
0x168867be5cf6032c4a3d9396ae79ddc2b41981c38971be30c698c543415faac2c62535ca8fac34c35c37c36c0173ed878d66d65d67d65ab7560d98d9a1af71e042000a653b68d36a8840014c9e05bb4e515bc7fa0fdec383f7291a6f89b8854341547d61a61ae1be1b600b9f6c3c6b36b2eb3eb2d5bab06cc6cd0d7b8f0,
0x8329989b7d347dd2c65a8b116a0541c43a071d8bd3285acde439330eefa0610001da5e9b57b39e3d3fbd7dea4d713584d77bd3de8d290dbcb5e5f60dbd0c90983f3d78ab843f0cdfbbf07e610000b57a2278c1c46916d00b878f9ce069a53cefbe597770dde67c0dc0b769ba2b777097b665b01f9b22728b81c22eca2,
0xf2e7b00fcd9065c47e846f90aeaf15e783f8d90d9eacd5bd65d66d64d6686b8281da506f4a8f91eb82e7d84a7eabbedfdb0f572858c507833186352f43a6d370d6dd25bd2cccd381a40dfc6b8d3cac787f748840caf94cf261842f3d3cd0d2f6741a5dd981bf518080801b29ffe7fc359fea83fb8e2587860404342000,
0x1f2d815ba8080289c13822d1d61606abaa79ed346417fe459c66e0127fe48d3b1e8e0ab5f10bb2d0b467b85c91598a1e3887fc12737128f64e5ab9a21fafe7b164039596d9ec6d31b18e4fbc96fd95c72bce57dcae595f9cbb3121eec079267873d0d219a34d109216aae6609abe84e65b6248fa15c51344eb867b325,
0x1239a6cae0b9ce0d6aac55beb3d615c51344eb8c9622e5cf620c0e1c447d714ea3a61d3b0f0214c6b4170f0cc32e197326229de43f4041ad4be70ba7878fd65cefac87e76884d82701d94f74e9aa8f9a020d682e1e19865c32e5d3bc9d7c6a7553b29d68521eeca43f4181aaea8f1b661cf3d6e3b8f81dc77fb22b7ba,
0x361aa87fc4e2d47caf8a36882b9eb7d6e5d4d99b344872472513d8283874e3a770e161e042992fd9b8cb8fc56c13812f15988e895f1271cac673a792b9758dbf0c87bb310e9f7299f006323bc59ae966a1cddc45c4f268fe62cac8f773b4426c1380eca7bea93e6d504bdb373313996cb581c074a03901880d17056cfa,
0x4d33efb7f6729c3d5ca163141e0cf2b1e0e9b4cdd25999a703687bc4c986108fee95f299e022f84f098118080801ffcff844d200d5eb71c4b021032f040361d29030d0a20f021b92a633b6076361c7debd43fe5cf60a0ee1711d30e9d87810a64acc25ed913996c07e6ca2e0701d0a156983cfeb4e5a7e1ae1a6d330d,
0x6e389e14938ea60a1f877287ffcdc25ed9146ffb73313996c8b867b46810fca268b973d80cb12984213e84e546f75e6bdb2b578af65e5954bc687e9d8f47d9221b00b91a8b392c25b8b3165e9c2c85aae6fe7f47e723d890ab59867266953959345d73a6754e91d43af82cd364902967de03abe47dc5a51a0b9f6529,
0x85f57d8e2bd8de131ef62c7a3bd79f7abd9f097d9089509b093d9081fecc44b84d2ec86f71e14938e03a1b32ea67567e500f4fdf8fdf1a8dc7c531ee173bdb28283c11234898dd0c2f9b9d14eca7cb1e8ef5e6005da3395c0e80e86c1037d9881dec9ecb80ff67765765974af7a1390dfbd784a84844c44d84b84d2e,
0x137d01a933cc357a78c4bcbdb9b75913f3923253b38bef4bec4bc84bce3bd8eee0fa1ffc6b8d7cb687e005d83042e39701744680bb467b24e95942794ec1395c0eb5e72bdc40c0e86dfb2fb37b21033d9701eecaecc44844f84b84d84f7ad0950965d4b8199f30f98c698dc4b8f0a49c76437a63a1f891a42cc957f3b,
0x1c03942ee3f091a4fa0970f82f9b9c9cce57318333e61f3caec41b09cfc0db8e7af9c06dd0be5b9752722a45048d205f57d944006a5f70630fdec0c3f0f9d8385c78524e3a9995db055d9ae4722ec889a0e82d6cf15c5bb877032ec5316479132724649164da3e5b9752722a45048d205f57d9bc263dece171e14938e,
0x25394273433a88490d2f643577796c6d8a8ce224934d0444b425ed903f367827d095d797583aef3482f44ace06cf566aceb26b3b3bc478188e1710307586d878524e3a986fbc31866c9cc940d0197776e6dc31264e48cac9b9752728a0c698d71be31be0c9f49b4934954994918d31ae37c6126e29a9d4206cc298af,
0x89c210333e61f318d31b05878524e3b40c2060e5eef4cfedf841e80c9ebe176077f7745d2d3569856eb4cda6e1c4d0818391f5c586986bd6fadcbafd3aea6cd111c9452e0ae7b2fbbf86b86d878524e3a992b313996c12f6c81f9b34938e871a66a64a64f0e45295c954951ce83c933f2d8171745ee59cac95822b45,
0x490ab59859f384e8b99345d73a6754e91d43a0f1f82cd33084259f780eaf9aae2d28db9989ccb6deee24fa11bdd792f561f91ca1cb367adecd944d13aee5cf65f771ec9ca543ab9a0adf6f0d70d129629b4cdd25999a58f7f60503b5728fee926133cf4b086366045f09e1ac260400ffe7fc22690fbbaa0ff1ae36f77,
0x118d31ac1c38971e14938ea653a8117c222690fbbef77c3c25908f976a0d9f2c3d8333e61f37c49c72b19ce9e4ae5d636fc321eecc43a7dca67c018c8ef16ae53b7e8cf46455c156be21765a168cf70b922b3165647bb9da213609c076959574434a7beaa0172353e68b392c25b8b3165e9c2c8596b5fc84bdb2707f77,
0x2e39ae76e1b8445881364240ba587fb42a0c6d41c1c0748bb5a66d3969ab4c508711dd97080e8191ca1cb36a6d7ebeb3d615c51344ebb973d97ddc7b272986d5cefb786b86d86894b1496663dfd8140ed5ca3fba4984cf3d2c6cc08be13c358400889a43eeea83fc6b8dbddfb0fc4e10850782387e8f97bb8333e61f3,
0x1a628ef86cdf0fe89a056a91b2156ebb89531ef0fe1d689a06189bb35df49f4ef4d02e9f7016b37864cb38297fdd3ae990e3b0f0fe88610eba1b3d949f1dab2c9d63a646d328e1802c38d335325327872294ae4aa4a8e741e499f96c0b8ba2f72ce564ac115a294e509cd0cea212434bddb4e5b1b62a3388927031292,
0x16aceb26b2905e897c464afa4e170c522535cb61ae1be1a0b9f6c3c61b61e14938ea66cf65204c7ab2c9d63a5b6f73a651c3005166ad011fd11d3507b986269cd7b35df49f4ef4d02e02d66f0c9962ffba75d321da061193e6c5f2c5fd834c1d5ca760baf53aff22e245ff467a3dccfaccfc8cfc0cf22ae0ab05cfb61e,
0x1c3d5cb1b39c3fb870b0f0a49c70c698d084cf5c6f8cc7930e06b34ffe169df52cc00757b9537ecfeeed073d7bbb4c3fba4045f0bfe7a5541ef94f0d611134803df3e60c0f9d30ad523642add7712a63c11ff1f7e7334a05dfe1fba6a0f7dc3f34d097b640fcd930a219e913e85cf15d7975f0483aef386e90486cf56,
0x2838ec57c610eba1030729f6ff240ba33e665e77522b3d1532fa3a4dd474027e0be536c0dd246df5c60eae53b3d17916ff467a364cf9e4e455c156614cd41d17382f856eb4cda72e11ca1cb36a6d7e838489201207f59eb0ae289a275c64bcb9ec423f1ec61a8fbc35c36c35396fb7f605cfb0281daae6283c1129629,
0x6ae53b48b7fa33d1cf2722ae0ab3081c1344b4c2b548d90ab75dc4a98f83de1d78fbf399a502ec88ff40c08261ba08896f0483aef3a25b0db8701240c1d4c3c6f7a2ba33a30624eb1d323720ab6270c01688ff401112df79c0c1c20ddab05ade6bbe92825c7f7a68148674faae9f47016b374b296705b052ffba75d3,
0x64156c4e180290f7f79f1f7e7334a05df11fe3e623f0444b78241d779c37482419ba2511c6d02764a8db15486840c1ce17024b0d70df0da6454f93721bfad8c97c8d3eb39bb560b5bcd7b69d6d39cd77d3bd340b80b59ba594b034cbfee9d74d071d8afb40c2060e53edfe4814eca46e63bd1d26ea3a012c0dd247183,
0x21634157a5a5eda66e92de966669c0da1ed8f2a0ff1ae30fee9261be533d08408be13c3584c0dfa8c040400d94fff3fe1134803de630c60667cc3e74c902f17c3ebf2e7b019625eacd5bd65d66d64d642b75a66d370e223eb812186d86b86f868a172a1a0a82e7db0f530f1bc477ccb5d19d18312758e8186b6dee7,
0x56097b7e0d92033f6bef94f0889a401a76b92be96d77b23fbb9f022f8444d2691fa86b2da91fe7cc3e60cee4ff7338962f2243e45449ef5a06619b46c0987d733d227d09ca8deebcd7b656af15ecbcb2a97a48fc48fc7b272986a3eb8e255cc71f7ac50bdf6fec0b9f612094e1efaaca860a076141b77db7b0e9c23f,
0x1931876e061a10f012a8ba43ccb66818805615206c0b150c21000478142f2a95e353d32e5de0d3fce288e7f85a4b4f8c4f44b92c8547aa2e85b3bf07aa2866ec834d3c2a9841c9ae72df09709b09ef54b9c2e3c08400014aa3516805615206c0b15c57a65cbbc1a53ad0693044d21080005bb2ee3f56612e0f19079929,
0x3fb2fb37b2c1aee37b6edc676dfdb64b7376c3894cfb41033d95d9e99e1f66b3b66f2d3569f12e36d6c1bd02e3ad5b29153141387d51ae13613cd333c9a73581b58385c533ed01c2dbe06f03b81ac0deeb9819041b9cb66d4ba79d35b5b0e25321c17abfa5fdcfea7f496684643dd8170f0da56a564db136f8db636cb9,
0x240580ceb244f6791fd878430bcaa7e169c121e2882ab3684a79a08a16b3a51d6bc6a478144042000a67da081fc0f606b03981cb4f0fb1999acc30720837396fa0fc3de28fc14741f8971b6b61e0de8171d6ad948a9935de44f754756b55356356e3c3ed7ecbecdec840d8345cbf397672eebd3972599bb61c4a67da,
0x1210001d6ad948a98a49c35d35f299577aee69936e6d35ac2e3c0840014c3eaf11c6d03604fe47e846f75e6bd578af65e4bc730256d47f0424d0a265b260846ee53483946a58c45c14cc6892a861fb682285ace90a3fe090f14415598c8352c1723f2f6fc1b240658781080032991b4a67af60743675993b61e3195aa3f,
0x1208374b4c666e5ae1c4b8050c7bbd8446c299f6be06f03b819041b8666e5b558ab17aa722239dc4b8979ffa3f5edda89d5ce4a259c820dda73e1e31953dabbab47e40580c3804ad2205cf605ad8385c7810800299f6aeebf81bc0ee07b0395c4106ec72f0e5fecb98cedd72dca3ff41f87b81d347e0a3a0fc4db5b0f0,
0xa1d78f51a997e0834cfb4ee3fb6ce8ffe8feab3d52c567beeb967eccf9cdbc09cdc7364cdc0cc80b019d64091739c03b1b7d67ac9102e325e5cf6111b0e21f8054be17d5e35104781447d71e14c56ee7ab3aadab71e15520e5cea218f726df402c3430003ea79adb68a655c9d17b7ba4eede92de671f41d7c0ee07b03,
0x13b1b9629e34d84f96c257c55513efc944f3d1bf6613dd4567b5b34cd4adda3f608d20e522e0a71f092b9a161a1d0a420f21fb53d4781268a822ae9833d6ee2d6748cb387fc02df9af34e63f3f15e1791e63ceda618641a960862fedfa8ff836480cd030b0f02100005329546a2d00ac2a40d8162b8ac8da5baeb77c53,
0x22437cc840e0d000c925a0e4538284b631d661397b192df2c140de82a5341a8250720a41883250945edf836480cb1eeacd88e36b9b026705fd08deebcd7aaf15ecbc97af53c18fe6870e0f17a54f68dd50efebe5ad3ebc56f0ebf546a8bb356e99f433719f05b4b296a2c459fcf3cf315fe0aa15e0390740e6813bb895,
0x11e51c142463f95ec0e86d112113e13deb4254259752e70b8a49c7478142f2a95e353d32e5de0d3f0b4ff38a5b59b5e090f1441559ac0494cfb5872358296907dc389719d32e9d82eceecb80ef65f67f6597533dd434d3c450aa1f22d674e3ce18641aadf2c140de82a5341a8250720a418832509418bfb7863fb1ef94,
0xd52bc6a7a65cbbc1a7e169fe715ee2dae74cba736bc121e2882ab30d68895c75d4d80e56cd13d8983d0525bc958092fc1ea8a19bb20d34f0aa61532be3cd3aaeddef72fb49afcae4e067d1f52a6dd72469b62918a8535fabb6024a268725648a265b9533ed7ecbecdeceecaecdf4d63b68ec0b479c1093428996c846,
0x684668bd4a43dd8af3234db03b7879f66e44f754756b545429ae9aa58f4771ab617024c14938ea268187254c286e513912532ae75ecd1b9813f3b46ffb2fb37b3bb2bb26b3263fad96f49102e608d20e5974da211a45c14a82aba7d162d27ce9aa5a3bd87809545d0658e908e677c5d2a9e25c524e38c323691e050bc,
0x46b444d13d8983df83d514337641a69e154c29b52e9e74d6d68292de4ac38243c510556612646d299b3dcfc7b997e65a18c18b6e7786d6d846d214a1b944e4494cab9d7b346e604fced1bfecbecdeceecaec9aceb65bd2440bb89714da99115e992274ec15e01bba6f04f427213a0986f99de5443662f57f63d438e06,
0x1f5ce99470c01459ab4cc7ee9b1183ce65048c56ed5049794f80a7b0d742d751bb8b78ca32c74b1cd1c960f3b43ce576d367e6e0f962355cc694af058d4f686eabd8c551b112113a12a12e1c4b8a49c751340c1c9d4f23e5aea953773d94949ede3ddc7bff9c57e169de0d3d32e55e350bcaa47814b24500e56cae3ae,
0x2f6260f41496f256024bf07aa2866ec834d3c2a9854c070a27224a655cebd9a37b46ffb2fb37b3bb2bb2c1a2e731fb8f7a63f70e25c592291e050bcaa578d4f4cb977834fc2d3fce2bdc5b5ce9974e6d78243c51055661ad112b8eba9b01cad9a27b1307a0a4b792b0125f83d514337641a69e154c2a60bc78aeb3d93a,
0x98d295d24e3beb0367b2c0494cf5edd664edcb1f81cada9b0d668a227b1307bf07aa2866ec834d3c2a9859d32e9f04878a20aacd41496f256024a6039d13a89e47631358eda3b02d1e70424d0a265b21187947050858fdc2e29271d1e050bcaa578d4f4cb977834fc2d3fce296d66d78243c5105566571d701cad9a2,
0x4461e528870508d8ffbe7de9ec3ac67934c19d25201207f59b641b5922991b48f0285e552bc6a7a65cbbc1a7e169fe714b6b36bc121e2882ab35809299d79eecb02190e0602d1e7d4a1571c91a6da570a8535cc676e87d51bac7ee1714938e7b2c049dea98af9d6ebb8e043217700b479fb2855c724a4f695c200cb7,
0xa144cb64230f28e0a1050ab9d7bfd97d960dbd55d5ed52d5dbc1aa58d4766e3319a2496309c3ec66619611df5ebb7e6bf31ad113d80c956db1ff12e29271d1e050bcaa578d4fc2d16d73a65d39b5e090f1441559a8292de4ac0494cfb5f03781dc0ce06b037bae6066cdcadbee2992f3ef5aba97354c658e9265b2139,
0xaa42c9cb241ed028a9e2a3aac337eee517fc2f0cb1c5ce8bc6edeae17b699c6b2dec211fdd2022f867bbbf536edff694e89a1c971d7115a8bd807436fd97d9065495d664ede3b68edfb8e1db076c9616e871fab1f974f3a7c121ef70a036bc15598c9f4a080d2f9f7e92d583940a5871049c90f021a9935da3ac1093,
0x5df47cef79d474a2810c84c55b3b8168f3bf2083d51449a14337644cb65973118a072882bfcfc32f7bcf4d5e1791e566327d00d2f98a6efdc52d3ca6345c9a954ca0529271db8343c0be929408e36a0a06c09848eb37a13267c46f75e6bd578af65e4bd4119238fe4b560891a4fa360fc9580929856847b6e9c3ad8a7,
0x11c142a80a1575d09b0cb1d3f6a58bfcddcf652527b081c5d98cd12193a0ea75b16403c8da17954af1a9f85a1f8054e6c2af3481fcd6040b315fe7152fa3c0a2021c92fcdec064ab66d56d6c0494c57ceb75dc702190c1771b8326d24d26108f1b4a046b0889a489ee9c7e0c925a0f18390372b8ea71f8e3eb971e5b3e7,
0xbd80ca92fb8cf6aee92c2dd6e3f2e9e74ec38824a0a4b792679d3268b8e0a154050abae8ebd8cb1d3fb2fb3f6ac1a58d4766e3319a2496309c3ec66619611df5ebb7e75c7e35a227b0192ad5f9f12e0bcaa578d4fc2d0fc02a7361579a40fe6b020598aff38a679cbe8f0288082dae74cba736b41496f256024a64d17,
0x1a665b7d316dbe98783f4c176fa635b7d33edbe98b83f4ca9af4c3b9fa65ecfd32707e98253f4c7c1fa6284fd30c27e99a13f4c366f4c909fa60e0fd31107e9850de99ecde98c73f4c739fa61c4fd33e27e98b13f4c789fa6024fd3059bd32127e98d83f4cd29fa6714fd31907e99d6a98033f4c3f981c2d86b1041ba22,
0xd385e8e779f783c40bf2f32a263b28ec0bdc9c1093428996c8461e51c142ff47e828a23abae0485e552bc6a7e1687e01539b0abcd207f358102cc57f9c54be8f02883b0706529413b25e6c8d9217e99e0bf4c629fa64fb7d31ca7e98a53f4cbc1fa62b37a658f74c939fa60737a629cfd300e7e981e3f4cc76fa664d7,
0x1ca1a33c85e3cd82f2d41d31cd1ccae0b1c079083ca3c09543b974f651963a4949edf6a207c8d757b54b576f06a96351da10e3dd319a24e606e8644bdc667c4c191b42f2a9f85a4e6c2af3481fcd6040b315fe71503397c7e0154e17a39c55aab444cc85ef600da2fabc6a208f029702421c90389d27b7ebb7e8f770b8,
0x1ca05159b11feae6c09848ca7b9933e237baf35eabc57b2f25e293fd081144ca7a4f341142d4c0ecf3b69a08c80697ce4b560e5048d27d1b07e4ac0487f3208377b8cf6aeee49f8d6aac5585ce73eb3d6888c979733217b82f747ddc7f61c4b81210a0a4b792679daf769d2e7e1408803f7f1a04eedb9629b09cc5d78,
0xb0f7707c29271ccbde0bb8dc19369269308478da502358444d252f7a93fce3f06492d078c1e87bfa770cd363ef969e5a0bb0ae8be3b3277f302190f4a98a817b938212685132d908ddcaf9a099e349e6822a5f0b5303b3cffc02df9af34e63f3f15e1791e5b485eb85327d00d2f98a6efdc531560640e14052d1a954,
0xb2f78c1e480cb41fdd434d3c450aa1f22d4c0ecf3b693201a5f35839412349f4b7cd83a06f41529a0d4128390520c419284aa75022f8444d244f7693f3e587bb83e14938e06492d078c1d97bd75657e01321771f960896a5dc48d2064fa4ba4da49a4ea4aa4ca4b60e3c086e82a5341a8290620c9425492d078c1cf9,
0xe86b554912171d6b588e0ee83bc237393fd1961db27fe19c4bb71b6862b056775e5b022717f3cfe7039bece2704e08b477ecd427370686b554912171d0e44c84c88e6719fcdb1d8916bf0b3a41d3d188f67385c520ece57acf4623d9c23fd409ca8e6b6c1c2e20bb8dc19369269308478da502358444d252f7193fe93f,
0x2515150b5d3055d2215334604feded57337d71ea8ab070b8c14938eca0a4e6eb2451324b7241508a6f7646d0ea7dfb528cc34d4d5474cb91a66a6665a3260a40000d9ad05de55e61970df9af8e29dc64f793fd1ca0243e06aa9271d5b1c7493ece1483bc4cd9611d08dfc33c560ad81658b965fcefb389c11385e160,
0x32e36098b8f6a266cb04cf8c88e3dee2678189000580fbe586ef332eee05bb4dd1408521c9b026e0a49c740000d9ad090f8736ab0525483b395eb3d188f67385c21affc9fbba03984e50121ec1628dff5314e340ac327799cdc4adb3727ed55967b9989cda8ca266032b27eb52d5bd5a35a42a65271872f8a128cd7f5,
0x343383267d41953ec0cc9f4690e1818c277f4413b7a2527c75e3bba243577728305d0535ec15d98609c249a144cb6423698c765aac89e66cf1939453f70b8c0c4a49c7681810f599532dcb528cc34d4d5474cb91a66a6665a3260a4000b5b83d9dce4ea4b6305b3257bcd6f54924d02bdd324b724150527375922960f8,
0x7255256cc589d13e3bd29fc4cd8c88e899e06b539b873d0dc149438879ed7d519abec3e7985295c95a72f93a4a7feb5f96c089c32ef2b2565e1845a38a77ecd40487b05d967b51ad4ca672151918e4b09dfd4d67beeba422bcae94e95d884e2a39c33ff247d5b8e365ad8b201994ea8e6185999ae1dd109216abe2619,
0x11a438606309dfd104ede8949f1d78eee8982e82f6624d0a265b211b4c63b2d5644f33678c9c855abdf10a212436d3c14938ed030d4a330d353551d32e4699a999968c98290001e278da52dce16d6b0eea7b11c2a7f133953fd19f2d816564acc382229d8292800090a21f69e2171c9521970e0bdee9edd39ba7845295,
0x457bd8385c524e3852737592289925b920a983d9dce4ea114deec8da036ebcf765810c84d4ff00778a59aee36e26e3ae22e279347f31656594fdc2e29271cc9828ffd1ef6b2d6e0f677393a92d8c16cc95ef35bd5249340af74c92dc9054149cdd648a586a9ffecd40d7b8a8e38f54730b0cd0ce0c99f50654fb03327d,
0x18001e0b9e327271943bc2519b5150b748857b55cc3d514337641a3f28ba329c4d951904adac3bd24e3b29a94661a6a6aa3a65c8d3353332d193052000853f04db9989c94471a12a80dedd0659c257e012ee3f09647851bfe8c813d4c52acf8fce320ac6248d609209c0939b895b66d4fd992bde5b182d6b66b7aa49268,
0x35044f337743c5e6632ce10f3d34afb5ec79605fd94638e5e776c56c773a362d626e91c1bce02394591dea7e12f6ce00c51bfea2ebc54c566032e233084252b2ae8788df215ba9f836c55606ec2e30524e3b6a6602939bac9144c92dc9054c1ecee727508a6f7646d3528cc34d4d5474cb91a66a6665a326105d298214,
0x1432e3e7885c73e0ac673a962c8b8fd2d3fc10e5df54661166155c6e37127a041b1f34fee36d0b04d88ee9f03bc22b9b6e311c71dfecc13dddcc7dc7254865b9a7fb361ab615a9ff990a9c61ca127f5a8ae9ba266bdaae670b8ca551a8b90d16983d9dce4ea3260a330192c54f4ce778dd6a6496e482a586d171d96ab,
0x1149cdd648a26496e482a60f677393a84537bb2369a94661a6a6aa3a65c8d3353332d19305200086524e38f1b50c7e98798d8766bdadcf49ee331c7ed3f4d3fa49c73e153a85d7b1bb13b102efe75a1409b21eec6d3fc14947cf10b8eadacf0e450eea7b5b9693eb4ffcb6056e89c0f495a0200822d1d68a53ac2a492a,
0x21a7e20ba5306e29271db539cba9b93e5b40833f5c74fc5471c7aa3985866867064cfa832a7d81993e8d21c303184efe88276f44a4f8ebc77744c17417b3600c9342af14996c9fc446d31cb65998ecb55982d6b4897c1faa4926822a34fc25ed945c28dff42b5314907ef1672bd67a4f4ccbad064b166b58385c60d030,
0x49339c1319cc80744031d747591d68758ff5315d7bb8712e198643d808cfe7b9f979f2e3dbd6fe0e8731bd907b71d71e71b070e25c520fde2ce27a311ece70b8402e483f78b389e99975a0c962caccd6b070b8f9ce0c23cc8aad2f16b735d14e632ce12bf00d2e789cfd25e525fe39ec73977539fb9ba6a4ab3a7f0c,
0x1b3ad007085cc0b8c8ef1752b68af613b8561ab61bad681c1ce80f7fb44ded454068b82b6c1c38970610003d6fac8724723fd83af0eba3af973a8863de84001375c8167e4ecc69f475d47428666100008cfe7baf971f2e3dbd6fe0e8731bd9072a2813cb8d838712e07071bdd79af15e4bc7a7f509c306c2ce1ff923bad,
0x11edeb46f904f1bdf0eb83ac7fa98a1bdc8e50e4a2ff98d69c684aa2e80da5b3579f12e292aa2d00ac2a40d8162b8ac1ecee7275087acca996e5bc9cb6d65f23e44537bb2369929e35862e9f980d78d4f4cb977834b5ee8d3948f028cc321d324b724150527375922961f59e63882a7773b00cbbedc17643d0cc0b3ea67,
0x110521d038ecb21e866803d01de2a2e7f10ad0c1b0b38e0bbad841c1cd137b51f05d1d6475a1d63fd4c575efebdd9b5366896b66b7aa492682285ace97d3f70e25c6818400183d9dce4ea114deec8da5af7469ca4781466190e9925b920a82939bac914b07adf5aa13860d859c3ff24775a499ce098cf60e1702330d9,
0x18b92699939045b920a94ea045f08e0e37baf35eabc5792f7e9fbd6e5ccc321ed7bb56f56a3e329f88a08e7057e11a63caccba7e9b75c842845c87a95da648a4b32cee2dd9b932722459055595695569b9750a9948a053fbb7eecfbb121be61f8df7307887b0b812524e3b136fa68fb40b59ba594b4ba32d4588b20e,
0x4109cefa0012e79544a8f0aca74aeb78d78b395eb3d27acf14f13ff24775bc85e905e605edb2c5900c3f3e5666b385c66eb245195416e329caf7646d3a8bdbaeb771ac3174fcc0709b3afcfde059910bb027ec38de3fcae951e1594e95db0ac0e201b59499f133a26784ce099fe33bc67d9c9230a6dc2e33db0c5a07,
0x1d65f23e44537bb23688fae3ab5ab5eb7d6e5c653f1144155999910baf1a96056bd3bd114fb2057f9e8e93751d15fb27d5d4bab05105300444b417ba25857a9456590f7c1ef0eb0bbfc950f711ee1d47d56579dde4af82742b0ce3c4c9666be3331af41af39b895e1c6af47f314ca4733f253b8a7229ef4f1490fda07,
0x1288e342551741963a5207739df83d514337641a3f28ba329c4d993f20b4e417b0444b74289a03401c1cf9ed4cf675da898171919622fde7e5d7cbcf971f2fd15cd75175e29bbb6bf07143e0b2cd19eeee36e2545027d71171e7170e260a49c7478142f2a9e9972ef069f85a7f9c50a4e6eb245087acca996e5bc9cb6,
0x391b428cfc1eb6beb24028fae3ab5ab5eb7d6e5c653f1144155999910baf1a96136920e32e23aba33a3b1d58ec1893ac751b9c18720ab6270c11329f005166ad374fde70eba144dfea00e0e7cf5a8b59499deb7d61fec1d6875e1d6475d1d6f93fd1b8eae8c18d0372758e97e591b9055b138600a2cd6f7433f2deed03,
0x4a4098f20bfb9d02be8e1f2f9313cbc17b5b6f7390f7602f002fd4cf675fbce1d74289a03deaf0eaf302e323dfec1cf9e45c5a9fea9f1952a7ac27713f143e0b359efb08af2ba54785653a5762139ff923a33f23af0eb43ae0eb4c5233f70e20a4e6eb245087acca996e5bc9cb6d65f23e4619f2b9917d754a9914dee,
0x1b0af67248dc2e07071bdd79af55e2bc9784cffc877adcb91f1948a487ed03e6f7833f66442ca38ec9bdfe2284ed05257605a737757f8af0bc8f2b36e56395f6573b8c99b9c80697cc535918ac295bb5a751a954ca45028246902f085819fcc1e21ec3897024633fbc54c54ad2139c68159e37f04f732dcfbf8f332fccb,
0x8a4e6eb24508a6f7646d1764afc025dc7e12c8f0c813d2aec951b0d6ffcc4e4a238d09545d199dbdf07b3b9c9d44c92dc9054b0c89f0af57be00c25ed9bc545c59a15ae17081aa210007a748660a7e15a90e8084000f83b1ab12b19cea58c58962f9db744e1ba47351547084b93fe3a476ccebd6574a8f0aca74aee427,
0x74cfddc4dc45c51fcc53c9cac8c6a67f267e195d967f66ed46b5242a393fad74e70e96b4baed038c9c5b407e6ccb639980cff4bf4e2d68b589f78fac7d1a5d8771d5d19d11d1ed138eec7563b783b44b5b35bc0ac0ba94f8feb4e668cce98d36a664d7014aa351721a2d340c0fbbbeedfbbfeec07b4bafb53c042000,
0xd2e7eb2fcb2f632f3d2f452f89cfe39ec73a6a4aa20ba414aa4e4d4ea2e4345a6d100b01502e07c0841866ef72a65084000cedb0361002f77c7da04d7c1c8a9ac3fd8d4667e3828471a12a8ba0cb384afc025dc7e12c8f0c813ddec55d92a36b8ca39d70baf03ded4ca38ecccedef83d9dce4ea26496e482a5809282b,
0x65666b3dcc2cb49f11986cfac9acbff59b536239439bc1da228baa4e31250934541157416b3a4659c38f3b69733f866ef7ee6f667eccedee9b75c842845c87b83d4aed3245559569559967716eda9ff76fdd9f769939120807eeadf72ea1532900486f980983c43d8712e048dbdc56b926850f545132da5f065f833f2d,
0x7fce2852737592284537bb23694d99b036c0cee05f4be8f02970a7e01417bc16cc885d78d4b07adf5a237024e6e25665aebe2db71371d71841c1ca3f98b6a2d1f19fe26744ce099de33d3666cf5beb1ef7c49e098a5313a456012e781d641d9caf59e8e6e25082f1a68173ff2468fe62dd6b6ce2fff9f5137e7b16403,
0x97954af1a9f85a1f8054e6c2af3481fcd6040b315fe7152fa3c0a5c28a4e6eb245289a1253ede5e3cb9a81e5c9cbdc3c173c7a067183755af09146d4420f7fb07374b511963a7ab356fb54c51edeb4b11aaeee5ce320ad57b1bdb08c4f7df42708af2ba53a574ffc91def770e217954fc2d27361579a40fe6b020598a,
0xc529b33606d17d5e352e163c0a05e3d90713a8c4f289c20bda67c06e86306290a762ab70df33b86ce2cfe1068030680e7307f591edeb46f6c2ee26e3ae3fc9cc5bf7cbeb4d99b036c0cc5f578d497d1e052e14fc0282f51340f67e339267913ccdc2478f40ea03781ef74eb2c658e94ca387f6a2cd5a461f6e9c3a85e,
0x15a4e6c2af3481fcd6040b315fe7142939bac91466442ec29b3363d97dee143c0ce5f1f8050368beaf1a970b1e052e02f122793b03dd328e1959f9da92c259fe41c7525c9b832c01b9f4ef4be890ce9f7864cb218e02d82b82834eba6439214eca21843ae87ef7dfec20d0060d01ce60eec33e7a62a59ffc67149cdd64,
0x8e0e37baf35e2bd9792f7ef7dfec20d00778a98ae8dc1adc1d2b684e71b027eb3f2aec94f65f7b850e2939bac91466442ec29b33606d819dc0beaf1a92fa3c0a5c29f80505e6b3f68194471a12a8ba0cb1d3bfd841e9d60d01cfdaa62e60e588d5738c82b3c1c627befa13845653a574ffc91a9d7967ee1c42f2a9f8,
0xb36a6cd13ae5ad9adea924998d110b2288a7f9390f45253b0be97c2d4c0e1fb40e95dff805bf35e69cc7e7e197be9abc2f23cb690bdb958e57d95e6f7bdc62db32ceeb853266e28e3b647be4c9c80697cc5359137bf14c558190385015b45a2faf94f725cba8d4aa65228141234817842fccfdb7bdc711c2c049307887,
0x1aa351721a6665a0fcc38389d09c954f484d14788aa816b7306f6e8a731967095f3c3f51bc020419ab2924014e9543241511b3c968dd37b920c5a071234817842d6cfcd540fbcc1e21ed5b890df39826aa07df887fb5d5bd65d64d648e50e6016511c684aa2e832c74fda90062de58d8971b3f0a1fc17367f03306d0b3f,
0x488712eeedcdb8620d94810e9e08b2452329c9c9d44cb72f23e591b42fc105bba767fabb4253cd0063f564541f72f54e562d0524b4d014e947bdac20cd4a1bc02328905416ec609c25dc7e24d0a12d8c64cb6427084230f282e55a3828414511ff5abb7060bc5aa1e908a28f41550301b4dd250bdaae670b880002994,
0x8423ca382841d0b60a288daed0becfd37b683998d2ec3b8eae8ce88e8f689c748ae05605d485adcdad399a333a634da999354082e95d0206cca731967095f804bb8fc25c3e1384205f4941b546f0d08002a8d45c868b4c8da7d3bf0521894384510c288a53044f1361abca61e649aea4a37e49e48e4d64d0617712115,
0x1265b27b511a308f5450e0a10cdd905114a1a6244d86af2923eaa7ed7cb65f5d49d4ed48d4a54d149461c9ac9a0c22ac2b42bfcabcb9ca44edcdb8620d94810a39fa0f00a652a8d45c868b4b2452329c9c9d4c8da5648053f3010f55039eae073f7812fc1061811eea45069a7a0fb8baf946020bfb226c60d9483b461,
0x1273f873ff0b2452329c9c9d4c8da5648053f3010f55039eae073f7812fc106181016962cd64a1c5bb2ee3f0c13844b6319268509c21132d902fd3dc461e50d5ecfec0fd6ae1c1420a288fba9141a6241b2905ace923eaa515be3cffc02df9af34e6fc5785e47864c73faa3516985481b02c5715f4efc1486250e10d53,
0x15039eae073f7812fc107e9df829b9d9409c214140be928c09fd836a8c08806d5da111f7c3efeea450680e7e2d6e6a8105d2ba040d994e632ce12bf009771f84b87c270840be92836a8c05539ffd3bf05218943843b77ba93a9da91a94a9a2928c393593418455856857f9579739489db9b70c41b2919cfc3a16d6bb42,
0x26cb716ee98ac9144cb72f23e5ef97d7236959201496c949ed241021700b1cb7588bc2926ce0a362da68f7b59433b77ba93a9da91a94a9a2928c393593418455856857f9579739489db9b70c41b29021db3fade882e9041d038b9f8220183a16dabad768447df0fbc31287f008b2452329c9c9d4c8da5648053f3010f5,
0xb5f7a1000551a8b90d169f4efc1486045462eaf608e606ebc4191b9f86ca4c8da07762d5bcc66ecb12434c4b5cfc36525b9f91f5532d95c689d70aa617d3bf0519947dec3c0229d55cfdafbfa77e0a546973f0b75661b293c02120a8c69d4e63d51457e0119bb22ee3f069a784b83c5fbe0f2c14dcd766b9d6dfb9e2,
0x14cb72f23e5f4efc1486650e90542a1d9947dec3c02323694430a157061d89a80dedd0659c29e7fb8354817d05941af60adcec4e108a017d05c15284604fee000694e0c17f727b6326f6d0091ccc69761dc75746744747b44e3a4554702b028b5b9ae9ad2a7319670ea457e01ccd199d31a6d4cc98bb8fc20ba425c1e,
0x1f4d29957310f2170418552a828ba4145b3acc64cf3f26c35794a40e1d0b620837224c79fea5212f5dc8aeaba615d97417012b3f523dc5891862b05f935d8f25ae4724722ed592889a0e836b6788e2b89776eeedc3b9b70328c53171f70d94810879ffb9f91cea3184001546a2d00ac2a40d8162b8ab2452329c9c9d4,
0xa65b97d3bf0521810a7dcd7bd98609c249a144cb64237728d5e5211ee124d279a08a16b73379fc3148e008972c1e046ea39ad7e6bbf7a86aa4180467f1c17b96602009c2f08a7584a1cfb50da5556f4c53418dc2696c604aa2e8f6b286b7a83004400014ca551a8b90d3332d3f0bd3ce91b7142db00d866e4e649c3c,
0xcbeba99a19d4b0480ded4c036352bf5a54f7d74520f2c10e48e45dab2511341d06d6c22b679857856856ac7fcbe635e5de5ce5fdcf176e1dcdb81946298b8fb85bab30d949be7e5e7e543c332876651f74161e011648a24152329c9c9d4c8da5648053f3010f55039eae073f7812fc107e9df82895df1e6645f3faf3f,
0x280b06a1a505c82f017c4588f0550a95d0a065f5ec15d86508c09fda0b070b8f0800121751a191438405bab3482a6b698a830c5648a564b6e8ca721c8bb0ee1c9edce4ea35ceee4cb72aed71791f2609e228c440d94991b4cccb4a750823a443f5e92685132d908c278705082855db124d86af29ec3213f6a08b81f82e,
0x391340bdad0e688852b92c841846af294182c1c2e3c3412170c080b75669054d6d3150618ac9141c8bb0ee1c9edce4ea1e4aee4cb72aed717e49c5e47ca8a7396b240247328c440d94991b48a1f528cc34d4d5474cb91a66a6665a3260a4000d0450b5b99cfb86f6a2e8547e8ebb1b8f0e0a16bcc288b592224441640b,
0x4357f7bc85bfa3f4a7265babad768489060e47d54a3a83059dd058385c78041fceedb99efc4d81da5795117abfac5d8f50e34233452716d10f761ccc69761dc75746744747b44e3bb1d58ea3b7e05605d692bf009771f96c7d5e67ab3aadab9aafaa0baf1f9260c36d0bb89020e08301f8aa612dd6b13313edda89289,
0x37a2527c75e3bba25060ba0a6bd82bb30c1384fcfefcfda08a16b7339f7d4b3346674c69b533264182c2e3c340c20000a551a8b90d16890ba8d0c080b75669054d6d3150618ac914ac96dd194e4391761dc393db9c9d46b9ddc792bb932dcabb5c5f9271791f2609e22399462206ca4c8da450f35ddeaaeaf6a96aede,
0x314482a46539393a8996e5e47cb2369f4efc14a8d0c8a1c21dd6e82309e1963a46af29be9d02f6b6c1c2e032bca88bd5fd8f50e342334521eec88df57987418df227baa3ab5aa9ab1ab95baf315192224441640b4058350d282e41780be22c471c7c16a88b4d52619a19c1933ea0ca9f60664fa34870c0c613bfa209d,
0x72fbc9f786005fc50f839890bf0081c1c6f75e6bd578af65e4bd34dcf3f72cf2772f73a5cfc2ca2fba9141a6242d67491f5520c16776a1c70508a162a98595b244488350d52ee09522882ab3193fcfc8e651982fc9aec79239239176ac9a0dad888f11c5712eeedc3b9b70c53105bab30d94961e164]

def sa2 : List ℕ := [
0x1070111ec9e36c00010290040201c06064000101f004020181c0642110c00010290040201c060640d000040a4010080701819014000a401008070181c0640a01443000160704502c3d16c2b1d01e3d0000a401008070181c0640a01443030000580a03c083c8000580a14514260251140b0f40816c2b068521b4772381e,
0x12f8523750a0ac1e0001608c0b1142e16c3d1d0520ac1e1ddd60001f070131345f0a01720c30088543f0000a4021cca2070130840a068230a08e0340b0205b0f4bd000040a4010080607013084090001f070130e4110dc28464140001f070130e4111ecd40001f070130e4110a0140c8220001f070130e4110504000122,
0x1088dd02c081145b0f43e1d0d52f8520ac1e0001f0708217c1720d3a000160281a0202e354be330fb428f200029004021ccb8641c2070130840a1345f0cc230a08e05c0d20c300880b0204516c3d0f82518c000580a0cc080b8d52f863428f20002900402641c2070130840a388232380d0c02202c081145b0f43e1d0d5,
0x12899014dc2070130840a1345f0cc49068a408c2823a0705c0d20c3002c000a4021cc53070130844d17c2805c830c02202c860782b1f8521b44200029004021ccb82899014dc2070130840a1345f0cc1a290230a08e05c0d20c3002c08000160281a0202e354be330fb3c8000a401009907081c04c21028e208c8e03430,
0x109c492900b0b842584000580a0682302c1e0202b17067330fb3b4002948e03c0b0788600029004020181c04c210284d0304303c22050080002900873649915641c04c211345f0a01702c1e088140ac450b840000290040201c731b0b82899014dc2070130840a1345f0cc49068a408c2823a0705c0d00029004021ccb8,
0x105c2d0883017c3e36c0007c1c04c330e41a0dc28464170500007c1c04c330e41a0dc28464170503e000040a401008070184d000040a4010182102841000040a401008070184d03043000040a40100806070130844d0304303c220001f070132785f4641729c0001029004020181c04c2113443068a42380f0882d0c000,
0x10080607013084430e40c00001070130cc39068370a11907c170c00007c1c04c1a4641729c0007c01070130cc39068370a11905c220c00007c01070130e4280b4bd0001f070130cc39068370a11905c220c05f0f80007c1c04c2805c5f278a80001f070130cc39068370a11905c220c03e1f4e420c350001f070130e428,
0x1034860001f070170883020c5f1f4db0001f070130e41a05ca70001f0701a05cd40001f0041c04c390441a05c280c0220001f070130e41105c280c02217c0007c1d04c3905c3008a0a0001f070130e4170a03e0c02217e240001f070130e41105c280c02217c831f40007c1c04c39044170a0300885f20c7d0500007c01,
0x10a02d0c862278ae0d430088000581c028490603708c8e02c1e108080ac5c19c5b2a00007c01074130dc280b4320c0222000001029004020181c04c210e41a000040a4010080607013084390687d00029004021b053070130840a0601a05c3c17c9e2a00001029004020181c04c210e41a1f43e0d4002940a02c1e09498,
0x10641c0680c0c4300002900402104ea3b8ce014091343a0a8190741a030310c00d0001f0044d224970641c0c0220b4000a401008e9338050243a0a9420640e00029008ce014190385100016004090e82a0341a218000a4023a4050640e03c00010290040201c060001f0041c04c390449e2b8d40001f0041c04c3904437,
0x10785b0f400294090e80b1142b1486d1dc1e16c3d0b800058090e80b1142b1486d1dc42078f000029004023a4ee338050244d0e82a224970641c0683000029004023b8ce014090e82a0641d06830034000a401008413a4ea3b90d33805174091342a224970641c0680c0002900402104e93a8ee338050244d0e82a22497,
0x100016070302c4000a401008ee338050243a0a819074300340b00029004023b8ce014090e82a0641d0c00d02c08000290040201c413e4e9525f63b95a5adc1434ce3780517476134890641a000160243a02c450ac521b47718c08079b7000010681128437130003aca1130d32f000058090e80b1142b1486d1dc635a008,
0x10040e11c000100300453348070000400c020040e11c0d0002900402104e93a8ee338050244d0e82a22413340cf038000a401008e90144d2240e03c000a401104ea0243a0a8d03c40e0740d000290040201c413e4e9525f63b95a5adc1434ce378051747613489064000a401008e93b8ce014091343a0a88925c1907030,
0x10c0350141d23c8c3880b318000040a0602008c8e0342502c2c0303b130510ac000040a0602008c8e0342502c2c0303b130510ac080001602818080232382502c3b0ac0816c1e000010340b0b00c0ec4c0b9610001602818080232382502c3b0ac080790f16c0000c4b1183400801064070346c1e08f2308b0000400c02,
0x10001b080050402e5bc5e460000580a060110202e354be3c8000040a0602008c8e0342502c080ac1e0000400c020040e01cc210800010030080103807034050748f0000400c020040e01c0d0141d23c4d0000400c020041901c0d0c0350141d23c8c3880b00001028200342502c87284a4260080000400c020041901c0d,
0x10340502c0c0000400c020040e01c0d0140b0302c0000312c4600801064070e00c0c48f0001b00801064070e00c0400012c02064070e01019000010030080103807034050740006c01028180800d014100b0110f02502c0006c01028180800d014100b0110f02502c080001b080050402e1784c000010b0110f0f512433,
0x12b41a0c41d0000312c460d00206407050052b41a0c41d1900006c020041901c0c22c1a0400001003008010380703400010030080103807034050000400c020040e01c0d0140b0001b00801028180800e0640d0143802c110942c0f1f4601690200006c02028180800e064050e00b094080783d42c00010030080103807,
0x10f16f0148b040000580a0602008c8e02c1e0202b170670443b0001602818080232380b078080ac5c19c1116c1a0000400c020040e01c0c0000306c0200441028200381901c0b07814020e60ac2e14c5c19c0c0140007c19050321881d0f82205c0000c1b0080106407050e60300522c1a0000312c460d0020640705005,
0x116c2c1783d0f16f98ea1a824b929920140000c4b118340081901c140c862014ad3751608831074640001b008010282003819078083982e0445b0b05e0f43c014380001b0080a0800e0641e0202e16c3d0143842c0000c460d0020643f0c862014ad37516088313e0170c0350740006c0102820078080b81116c2c1783d,
0x10340b108081141e0ac000580a08c0b1082e1141e0ac77758002940b0782b3f8000580a060232380b108081141e0ac5c19c3b0000400c020040e00003118340900136d25064261b00001003008010380c00003118340900136d25064260c46c0000400c020040e01c0000c1b00801028200381901c1e050083982e14c11,
0x10ec080000102818080232380d02c250ec0807800010030080101c0c0341004c05068000040a0602008c8e0340b06825020000040a0602008c8e0340b068250201e0000400c02004070300d040130141a1080007c1c04c300d4831f41a05c400dc280f8000040a0602008c8e0340b1084902045078000040a0602008c8e,
0x100c1b008160801c01c31014e13101a218912b4130c03520c7d0c8622794f0000400c0200407034310680b020000044102818080232381d034310680b020947341e0000400c02004070300d04000010030080101c0d0408f014190680006c010301008400010030080101c0c0341004c050000102818080232380d02c25,
0x10201e0ac0009016070b10000400c02004070300d0680b0000400c02004070300d0680b14c00004410801d030310680b0782b1f8521b474251cd1dc450ec0000c1b008160801c01c31014e13101a218912b4130c03520c7d0c8622799c000010300b0ec49584000040c0680b0ec493b00009c410801d0c4947343b28400,
0x11783d16c490000400c02004070300d0000312c460d00209c410801d01c140c40528437250ad0e43b000a502c1e0ac7e1486d1d16e0000209c410801d0c4a10ec1325000010030080101c0c034080001f070a1358e40c83ea24400e4300d4831f4dd04c000040a0602008c8e02c0d0dc08078000040a0602008c8e02c0d,
0x1044a114c100000400c0200407030000580a060232380b078420202b170670ec00010030080101c0c0680000c4b118340081d01c1a0c831014ad05c220640000c3f0c4912b4f81e40007c1c278ae17cc0321042d49735ca80000108c8e0302e179ea0001b004070305328410000010281808c0b0301e108080ac5c19c45,
0x11780506400010030080101c0d0c0320f805064350000400c020040703430014190d4e2000030d0020703f0443c358e40c0320f8140c405384c46ccee22c0007c1d0c0320f84a0e4190000400c02004070c0320f8140c405384c414c00010030040b0fc110343c0b02504000010030080101c080780d10800010030043f,
0x1358e40c0320f8140c405384c43e01325cd717c220000400c0200407358e40c0320f831014e1310f804c3520c7d25cd717c221340007c1c358e40c0320f83520c7d17c2227817374620001b00801028180800b044080783c0f45e0b025014132000006c02028180800b0201e0f425014132010b0000400c0200407034f3,
0x191a2d0c0130001b0080a080080b81e16c3d014132010b0001b0080102820044080b81e16c5e0b03d0f171014132f40042011240332900007c160702e178ed3d00000c4b1180201c050c4192a00001003008010fc050c41935000010030080101c052b431064300c83508800010030080101c080780d0000400c0200407,
0x1010030080101c0506800010030080101c05068100000400c020040702000010030080101c0807800010030080101c08078050000400c02004070201e014130000400c010fc110202e0780f1782c0f0050c5406f8790000400c02004070201e014300001b0080102820070110202e0785b1782c1003d0f0e45c43201614,
0x107c0107026030360201e0000400c1f0041c0980c0d8080781a0001f0700c134ab22581128130000a080080b81e068f30000312c02098e1498913103101400010030080101c00010030080101c050000400c0200407014100001b0042002c112187e148740142c0403c1dc450ec0006c010800b218050b0100f03b58400,
0x12805740c9c274e7a38000101b0540c014100000400c02004000100307c010702604436020000100307c0107026044360201e0001f0704d2ac896042c1283204c000100307c01070260d8310201e034000100300426044360400000c4b0d002098e149811014000100300801030000100307c0107026030360200001003,
0x10c4080701e04c0b0346e0c03520c7d17c0a0a0174644d058201d052114771b41a0000318024071352a8090000400c0203007014080380000c1b0081501c050c414064e00000312c340081501c050c414064e00a00006c0201c050641d67400010030080c01c050380b04c00010030080c01c05038ea050e131009000eb,
0x104c300d4831f45f035352a84d0000312c460d0020143109800010030080c0140e01c000101b1200c218b1000041fe6d0000306c02030050c4080701e04c0b035351b8aa0c03520c7d17c2805d19205e47f9fd134160000c0c41d1b85f080f00b041624270001e02ca51d052114771b51e00065030810b0430001b00805,
0x104c5f028200e4280b01e0880007c1c0501317c390a0220c80007c1c04c300d4831f45f0e42805c0007c1c04c300d4831f45f0e42805c22000600581f054310706e0500804c0a0802e0e4280680007c1c0501317c390c8970f8c02b89e0001f070130c03520c7d17c390683205c0000c1b05802030050c41c1b8e131008,
0x11945a058240708428c862040d0000306c02054050c41c050190000312c46008150c40707014064ad23c0007c14064150702805c00010030080c0140804c0000c1b058020540c0143107084020130340006c1600815030050c41c1b81402013028200e4280001f0701320c7d17c393500006c160080c014310706e05008,
0x13a80e0989a064321883e088d6391163741d0000406cb70904803819134890c8620f822358e4458dd074410000406c48030b10000400c020300e04c840000312c460d83101c000101b008150303603810000161a4b10000406c020540c038ef01c210b10642dc804c0b0000400c02030050000400c02030052040000c60,
0x104c0703c00010030080c0000406d2209048030ca07097320d7278c02b8b5410191848178ca720d7727c080001f0301c13497320d7278c02b8b5410192a0000101b1200c32861205e30201a001220301c1348960497320d7278c02b8b5410130000312c460d002054361b01c01c00010030080c038000101b2dc241200c,
0x10101b2dc2405411064260c0220f862268e21ac0001003008260fc0000c020986438526244c40c41700003008261d8f82b491310310a0000101b054110983604000010030080e01c00010030080e01c4d0001605418028232382c03c000101b008150441901c100000400c02038130000400c020381301c00010030080e,
0x10801c07426268970c8620f822320d7278c02b8b5410130000306c160081504418028200708401c0000c1b05802054110600a0801c210070a00000c1b0580204418028200700d2103f0143104c5f41cd52f82805c0007c1c04c831f45f0a09e4649735d2d0000400c02038000101b2dc240541106426298cf26a3038800,
0x105c280e40e0540b05040248130000400c0e00400010030380111c00010030380111c0d0000400c0200016044180280b21c0d144251142b1486d1dd0c0f4080001b0581f028200708703426268c835c9e300ae2d50406451094a8000160900a0801c21c0d06451094a8200986c5170f4080001b058b748824054110600a,
0x10c0070000400c010300007c170a03907001030400c00007c170a03907001030400c0350001f05c280e41c1002d0f8300d41a0001f05c280e41c0040c100140000400c010300d000a502c0a06023094860001f05c28070130040c0d43020c7d200400000400c0e0000400c0e04c00010030381303400010030380c00016,
0x10384f0300214c00010010384f0301900029004193b8f9394e950d497d95a5adc1434ce3780201400010010384f0301914c00010010381901802000040a06a1400007c01318301bc000100113c53120000100103802050060001f0040c0642805c00010030000400c010000400c011d4000100300475098000100300475,
0x106400010010384f03000010010384f03002000290040e03013008ee394ea01e15434ce3c409034000a4010380c04c413a8f10240d134000040e04c020bc41028000a401038413a8f10343a07409000290040e03013008ee394e901d438550d33870000290040c1d80d10a82334630e8000a40e04c023a4070500001001,
0x10040e034000100106c050001f0044b118340081908400010010384f000040040e13c02000290040e008130bc413b8e53a4ea01d0d33889034000a4010380204c2f104ee3a4ea01cce2240d134000a4010380204cee394e90240750d0d33870000a50040e0240d108cd18c2a0e800010010384f00806000040040e13c02,
0x10b95586c1e178000a4010740b034413a809060cd18c820a80c0001f0041c04c2d134c8224000580102c0d02418334630305e0a8002940102c0d024cd18c0c1782a0b800010010080d018000a40103406098430a8000100113c020640001001008191e006000040044f0081903400010010081903406000040040e00004,
0x131c000a4010700204c0d104ee3a90d0243a0142a340f1188320d430088e60448a020002940102c0d0243a0a9420ac63000290041c00813034413b8ea0243a014ab1342a22581030000a4010700204c0d104ee394e93a80750e15434ce02418000290041c034413a8090b44218c320d42a04408000a50040b0344218c11,
0x110953334630e80c0200007c010701325cd00b43e1884a474722284d000040040204c0d0bcee3a80750d495696b8550d7e0ce64c09000160040b034090e8630202b0b81e000290041c04c0d104ea1282d0ac110b8a60883020cb536c0007c01070130b489134000a4010700204c0d0bc413b8e53a80750d6b434ce0243a,
0x10040d000290041c06c0a060200840d0500c000160040b02818080232380d03025000040044f000040044f0080007c010700204c78394e950c0500004004021e006000040044f0080d000290041c00813034413a94325cd00842d0f8621291d60c72334632298f0e811020000a40102c0d10953a08cd18c3a030000580d,
0x10342f00004038020342f024000102d2291d7704a1c811064000100e0080d0bc0c0002903802084e504c18000040b48a60d821c9117000c064000100e0080d31c000100e0080d31c2f00004004000a41b0282008413078080b85b0f48042c0007c1c05c280e51904c9e0442217c0007c01070170a039464131000c00004,
0x131c1b2c4000100e008c70640b00029038021181901c2a000290380212c1901409000040380231c4f0000403c090a8271249c0209b40063108000a40e008133380547c51000040087831c13018000100e008c713c19000040380231c19018000a40e00819018200143a0000403c0608c0c060000100e0080d0000403802,
0x10100d0e82a5080918c3b4b4000100d0e82a5080918c3b4b408000040343a0a94218c0c178000100d0e94218de9020000100e000040380d00004038020000403802064000100f08406000040380231c000a40e0084604c072982a0001f0c035074620c83e088c6000290380212c050c03507440188320f822024000100f,
0x10ec2b0001509c11131f3470b206800054270444c5561b17800010470b48a128320d49e1f4c817c000102d0c8352787d3205f30800010020344f0a809014000100203426000040080d06407000040080d064070bc0001002034190bc05000040343a0a942024631784502000010c2670000100d0e82a50809308630ec00,
0x12284a1c8111340001002034e50a80a0842d18c8a54c4a108723343203000010470b48a128720c80c13400010020344f0a80900004034470a80918c8a770421c8cd0c835200110b090020000100d04c2a02463228423343220011308000100d0a80918c42334270446d1300800004034631086d1482e1f8cc2f81e17110,
0x11d02b1f96e0000404c2d2291d1298360911700890443213400010220c86230800054132291d60d82445c0044e0200374b400010020344f03000010470b48a128720304d000040346354c423340c0243a000040080d13c2a0000404c2d25cc02b8320e4d720c7d2d5043205f000041883e0c8c20000411c2d25cd01883e,
0x105051230000100f0f0180940a1140800004008190505112c460b00701418094980240001002030c7064142304f0000403ca32304f02805000040080c31c190508c13c09000040080c31c190508c13c0901c000100203400010020344f0000404c2d2291d1298360911700890444d0000403463108cd044090e80001052,
0x10bc00010780980001002030c70641401c00010020641418c0712c460b03c36425260da4311706000010020641401c4b1182c36425260da4301802009000040080c31c1905051000040641436ca80000403cc728c513051b13c000107831ca346c4f024000107831ca346c4f0240700004064140e417000040080c31c19,
0x1001f200328000040000400800010020bc000103a02432020221bc631082b0783b000040e809020631082b0783b29c00010020bc470000400814000040081413c00010020504f024000100f0840001002030c7000040080c31c2f000040080c31c14000040080c31c19000040080c014191bc9735c9e300ae2d5043208d,
0x10180704cbc01410024f10a0000080100c0601c130380f030000183f00c3101400008010180704c0e03c0c040000080105003380000080105003380060000254406098000080106406030210000200403064300d40601400008060145d13400008010640601c101240c0000201807190ab00058002c1002b7002b30020f,
0x10000100c1b0303601c000586b28c031ec0d000020041400c13030050000206c0563c00004170a0390d43004c400380f0f81d088000081b0148a000020041400c06000020041400c06014000080100c0601c1903000008010500301813000020041401813038e205c3a0000209c030180704c0e03cbc02c110140000827,
0x10c00502c080740000801050060300000801050060301700002004140181300002004140181305c00008010a40601c130380f03000008290180704c0e2982a000020041400c00008010500304c0000c4b118340443601c00008010500304c050000105c2803c130440e59c25144383d4490cc1802400008010500304c0c,
0x103080228f40000105c280d43004c0c074800888a0f832000350c01d0883e0c8c60000105c28464350c0130301d20022150000081b0853f2280000417464350c0130301d200220f83215000008010501303005000020041401800008010500605c00008010a40601c190441720c7d0d43001400008160a40601c1905c35,
0x104c2f00001340f10383a03442000010242a0e80d1080800001340f10383a03442030860000200414000020041404c0000801050130700000801050130740e000020041404c0e0840000801050130740e08805000020041404c0c000020041404c0c1080000801050130301d0340000801050130301d03422000010a013,
0x1c88a26480301c0000814064000081406406000020640601c2903c51450d936825431b2769db5c9170280e000020501901817000020640601ccb0580f14514364da0950c6c9da76d7245c2303800008140640605c28000020640601c0e0e8000080100002004130000204c1b0a4210b85e2010b000020041b00c000042d,
0x1018010284600c3401c000040a290a106023094985c91702c000f40a059720951708c98034180ec5b000060040a118030d007014000504f0041905c0e0a0000504f00417028110e0230d00300002000020bc000081400002050050000205003000020500301c000081408805000020502a00002050d400c000541b5e436,
0x10041912c0e00c0c0d82a000060044b00c0c024050001413c0106417000060041905c831f4350c01c00c00018010641720c7d0d4300700301400018010641720c7d0d4300700303000018010641720c7d0d4300700303005000060044600c0c304000504f0041905c0e000060041905c350c00a11803000060040309800,
0x400018010644b0380304409014000181903805174710e80005006004192ac0e00c0c00014018010640e01c0c0283e1882108c7948d414c124545285213b04000018010640e00c0c02805000060041912c03030090000748d414c124545285213b2a810000060044b00c0c0244600006]

def sb2 : List ℕ := [
0x3e53f6bb5342b9eae04ea58573f781ba91152fc1065f204a95e54fcc06b25b746539430727b7393a941862b24506a7f943d540d14e72d648071b54894622646d3001ba1962482a043260a6665a17d70b878652a5cba750438119c5eb99d9959999917e8fe7554df3fe976f1f4b90f760fdf618ced0dc6f57781896920,
0x128c44c8da6017c393db9c9d4864bea0c3159228800dd0cb12415021f0babdaa5abe13c171e02c5e56b94ebc650dafb9a8cf56755b567ba186da041d6eb589989f6ed44d02f6b4295c96420c239543fadd2ba5ed7b0ca14cdaded838400194aa351721a7335b4c4391761dd5dae2fc938bc8f95218198368beb8f0aa86a,
0x2db96218905922890548ca72727532369592014fcc043d540e7ab81cfde04bf041fa77e0a731217e01157dfcfb86b844fd29c996eaeb5da1224d0450b5b9a02fec399e15dae2f23e447d54f96dd488a97e082752c2b9fbc0ed4d0ae7ab811a9fe50f5502952bca9f980d64b6e8ca72a85e36da555521a29ce5ac900a91,
0x54e4ab5564aef8f332105fc3302fe49d7deafbf8047d3bf051217767f90b3f4a73abad7018fd5e8507dd0fbf339cff42a090fbda688335286ca241539890bf0089275f7b96c55309a039a22454842d67498297dcc8817e47d54f96fdac325f5d49d4ed48d4a54d149461c9ac903743506115615a15fe55e5ce52276e,
0x108d0308002a8d45c868b4482a7d3bf053ed6967202a06c7347254b2b90873718f74c6689e85910e333e998c2eab1562f54e44473ae399333e2505f9041bbdc67b5777898bdf2275cb94cab96fba9ca4bd4de6064106e221dcb7a6771cc99991f7c488a9c2f473a5e7febd71b6c17e7590252205dc4e64454e17a39c7f3,
0x6d082124a097754756b54543ad4d58d5809c16171e0a1cfb50a008cbef27de1806e86be6ca38ec77dd3e6054727f5ae9ce1d2d7d93071c849bdd1e39980cff4bf489f78fac7d1a5d8771d5d19d11d1ed138ed4702b0286f6e9ad2a7319670ea457e01ccd199d31a6d4cc98bb8fda1082e90970788c773f6beea360f0,
0xd60d2ebf214dafe0edf33d433c7efb22c9aaf6c7b2be5c74f9ebe9c5c7b577df636266cb04cf8ccdf44744cde370311c398ae5fa50e7c801b6e3c022bcb1fbec4395154cbb12c19f0160e68702d4eb25a2fb9e2d871398ae5fa75d4d99b3453fd19ce19fd145ca8dfbf2e544c67ed3fc9a0dccbd4a62b7637ae469b6,
0x292ae17f6842288732d5a7c96624f614d99b4382f5ccaccccc8cc98e295c959b16239f6d7d0ea09b985695a955d17cb14ed85ff85ffad6bc31c9c65cec617e80bd6c7be68cb401ed8783aeb490272de1638e12873e40110e6ccb5f5466afaeb2ba731d30a52a2e3c959b1e4eb101c064f715d24385e50882e439d54,
0x7c748ec8bfc10002e0ecd9a2f0087c118e18a0bb0b41ba948d36d913dd5150eb43e09eec16589a41ca02322f0a70585c733c0215cbf4eb99b344e7d8bd7321d4136639a56a55745f2cf3a917f343e8cc8cb0ec71cb204117ee178569146f652527b78f7d0bf039becd439f6a141cc572fd3ae5c1d9b6c2da2f00888bf,
0x7a15ab3d217cc3885f418b5075d4ac73472469b695dbaa3ab5aa2a1d6f09fc397fb2e633b76b643e09ee9160e25c7315cbf4eba9b33668b8883561e0100e744da3ba89e476b1dd45fec2d70706b88d0569aa1ac1c2e399e010ae5fa75ccd9a2adae17bcf033cf355c2bca8d58958a58c58a8e28bff756e89c3748e64e,
0x1a6ccd9beb8197c66d42c42ea519b533a634d2151e4f98151c9fd6ba533593430d2d8c09545d1ed572ca3507aa2866ec834d3c2a985541a0510035b0be2361c121e288286036994399969000101a72d178043e34bb0159dbdf1f446c4dc88eea4ea7333fb8be71786358bb9cb431a1c3a00dd18bbb3cdc22985e2d29af,
0x7e16e0bca94c8075843c656a0b55ec62db4143d76e0ed79831ebf65b4956085a36f7b24d2f7e53f933da1b8d105c82d9fa91b48dfdb6b917b965b8a16f1c72c8103694e619b93b85e15a429a0c6e136bbcfca37b29293dba2fe0200ac250e7da86aac0e1c4b8b245132dcbc8f9646d23d46a79fbc097e083cc572fd3ae,
0x86cb56f593597fe8f6f5a37b61b070e25c4001648a265b9791f246eee47f1bb63afccf0572fd3aea6ccd9a2ccd2151ee090f14414301b4d5401405612873ed424da692c2f6302551747b55cb28b46a0f5450cdd9069a785530aa8340a20866008adacf0e450effdb5b86e3946f91b6a1cfb50a09a6e25db4eb08cb9,
0x85080d39a6cd178040c1795295d23de7bb5b59e148dc3b01987b373ef1a71bb17f317f93346248a12d9f7e85fc93c928cffb5d06e657d1ffe7e26fa94c56ec9b75cda9f99f432e67b4691a6d892825291e17975ee75fbab5aa2a1d6c04f57724762fd62f0faa368905afb5f66bfeb52d876f942f142f32fc0641b137,
0x2b90d169648a24151c9d4f23e5aea953c8da6376c75d616cd87aa2866ec834d3c2a9846389f7e6242c80d396899837dec3c020e2fc62fe336a16217528cda99d31a626d349617b1812a8ba3daae5946a0f5450cdd9069a785530aa834410c9a9015c053bc5ff04878a20a180da650e665a40009f302a393fad74a66b26,
0x2b83f116220d43561cc04bf5cc3d514337641a69e154c2da1d6166389f7660df7b0e6242fc0212bbe3ce18641a82329f4efc1469ee32bf17ed17fc11a376a6a50f44a80ac85b18a233472a3c0941597d1194bec5f42fbe7d73ed9f6a15fd6a060369146e216ba6e9287524cd7b5ccd199d31a6d4cc98c20000a652a8d4,
0x789443997e03258c2492fc32c228fdfe27d7336a6d0fdec3980fddc0be5715c23dcc60ee989f8ccee7bdc51270c9237eb4e6e25f72e658dd6ccfa671f6b0710187bafcf217b03b070e25c730fe640540c820dd2b8f60a4e633b7512fd7e6b83c34c441ae2361c4e636a7fd6e89f9973f379ee333e99dcf7221f8970bf3,
0x984c35d0bb0b8e64ccf88697ea97fc127cc8487a0568f140e551053fadd060369ae97b5ec3285336b7b000652a8d45c868c982999968d3dc3c632b297f375ad0ed2de087db6ec1a17eab06b627e6581c9c1ffde4bfb0b8e61d0e0fdc467b03bbac365ab7ac9041ba570f6f5b0455b7c397fb2e7b0527319dba37e827b0,
0x2505e574fce2061032083734b7821f9cbedb67b1776c388d3dc3c632b2f3ef5ebba5bfd6d5636c1066581c9c1ffdb85d8731d2ffd2fe667c47a1f99449c32c23ebbeb4a87b6f36f0b3997e03b0c4bf05327b904459ec2887258c24cb9f9865847a66443a3f7f5d4da1fbda5fd85c732667c42c1cd0e05f4cc887421c96,
0x53e6054727f5ae9ce1b2d7aa267dc19419a1961953e8b4de3bba309dfd104ede8949f1d1a4386063a0b27d81930530d4a330d353551d32e4699a999968c9829000536f5d0c3901d03ecc49a144cb64230f28e0a11441413f7ba1de87e6030ef0be090f14414301b4ed0eb0bf008dded2c62c5477b1f93d583e42f89cc,
0x829d3df0585c780468cd826763a5789971911ce5902899f85692810d8c381f67dff24f27995f4662b764dbae492c254f3a471ef7e7e389f9e518c0075ecaec4c17fecbec9293dbf34a94d0e05881b3def54b576f06a96351d9b8c7ba4b18486584466683058712e132dcbc8f9646d09349e682285adcc4722a38e3d0,
0x1e66a519869a9aa8e997234cd4cccb464c1480009349e682285adcd743f8046d0eb0bccbfdf4597feba9b430e9054c8da12693cd0450b5b99e87e6101d03ecc49a144cb64230f28e0a11441413f7061de17c121e2882860369ba1f687585f804100e3e7ea44a37b29293d80dd0c2042ebe6dcdc02f28e3b0c765708f7,
0x54c87969330651c76fad6fd7abdb336af05327bfb972a184fccb1bae80bcff3eb2fe6a4054727f5ae9151ce1e38d96bd51169b0cd0ce0c99f50654fb03327d1a438606309dfd104ede8949f1d78eee8982e82f6624d0a265b2118794705082827ee0c3bc2f8243c51050c06d283058385c6818592289054f7cbeb59201,
0x497ba3f05f1fbf4cc80ecbfb8e64ccc8fbe217373b1ecec58a1ca8ac8a8b38fd401de34a26913089dc782820c660524e1ab61299575d6a4b503383ffb60e170afd31c1d884cdf372e5468c7a15b3b41a917a9690a811a6dbf349b454d26f227baa3ab5aa9aa58f4771aa8fe027a297e4e06e860faa35c8ba8b77cdf7a,
0x6ba73874b5c85b1bb2747812071d426f77439980cff4bf489f78fac7d1a5d8771d5d19d11d1ed138e8cb3878158143cf4d2bed7ad97e49a4f341142d6e6ba1f5284bfccd199d31a6d4cc9b68758598e27dd9837df9890bc848da2d068b9352a8540a20c16171e011a06100008cc3647b985b02c3c632b0ed83b7c4e81f,
0x21bbcce470de75dee797e09ab97e4d81b60088003eb380179a59594fffba74dcb1178f79d47251647026e3670b4b15e966b4862e6e763d9d8b14395159151671fa803bc69eab6abeace5fd30e397f5b2759bd204ee6a440ba0200982b08d20e550aa88bc2926dc62e134a1806e86be6ca38ec77de6a53e4056054727f5,
0x7355f55a263954f730a824e332efe5f820552305060b0b8800293733c0215fb8d68281d9e96433e5fd8733c0223b3895283a72f9cdfa4190a6697947a43a7ffdd20b4e490c90e2ff7776a88617ee09a3050385c780408cddc733dc356c2d5bd66d64d6401735be23d9d60e1c4b8e627c702d967c0c3428e318f3f7745,
0x1d1ca12f9d05b4f02bf71ad0503b3d2c8682bfb0e6780410270d65073118f6f394e59a54190a53ffeee90e4864876a88617ee09a81c2e3c021f18630e581c7fd8ed0afd663643dd81757e76598f1c6cf88c140ecf4b1f390c06a90f6d3c8c419c31164632d0b46a2e0b6693dc9ee172ae3a0c4a62522a49b3d59d56d5,
0x50afc0afc60a0c100010f68f8173ed87ae3992fdf67a1630a9a4dd1ab97c021f04638621e89c415b8768ba3942af3a0c11ddeb34e8243f5752e89d582882a30cecc999bf7705fbcf42000498e4e55771a21a391d48efa894811df86de86f88b8e49da7ced0a43dd8457e8303e03d13968ba39f09631621e89c645b45,
0x895f8268410270d65073118f6f394e59a54190a53ffeee90e48648740e171e009a11afdc8c70c5a1487bb02e211bbf43777ee19f5f41162493f7e171e38d9f11e7770503b3d2c7ce4301aa43db4f2369564188b231ca9245cb42d19a4f73327b673dc2e44a625702e4549367ab3aadab9aafaad1330a8255139c665d,
0x1035487b69e46d2ac8311646395248b9685a3349ee664f6ce7b85c894c4ae05c8a926cf56755b57355f55a2661504aa2738ccbba57fc57f2fdd06062746ae5a4c153b3d0b1a3e05cfb61eb8f00857ee35a0a0767a590d257fcc3d8733c0201c2a263b9aafd13189b47651dd44f23b58edc2e399e074def3a8e4a2c8e,
0x28fe628f6f394e59a56d94190a65653ffeee90e4864876aae663e97d624fbf704d72bf4010eb8a215d8d9c2d7c1de966b486b8f0084f8fcb3e061a1bcea39cfddd1437799ca2c8e6eef1b20840f41347bdaca182060c001afdc8c70c5a1487bb02e77ceaafcc9a895f656b699a9929947ec3f41fbf7d7be822fe171f3,
0x1721d90cc87a43779921890f7b1191f255d9289b2a366140c542c341c580920864fa2363a88256d75130e9b54c742342fdc3f61e3b9eca09062503c9018503150b0d0708d00a7bb633c3f42df88109bc03b0ce5069051c764a57371ae6a2818a8586838ba8abb2566580911b1d44cdaa60e9d08d5bf7e090ce3c4e6e25,
0x3e128206263301080032afde35410633075450dc9373bed00f4ae5241afe84000e19fd145c82df2f8e6330f7c9bbef76975481396f0b1c7094106330720ff05212a43cdc79929ec32841144cee06345b6e385c092000066b86e54f41323f78980bb93413d24be201d2afc053dc4a4f6c8102174d2eb1033e2e10abf279,
0x23243e35189c212f741752508b6d0b4fac4cc48c4f44944e448e5a05c2e048420003aaea823f8f4062b9f81f3f21d4b214e3943fbac490941ae6a6838a8582818321336a98fa1d3a11a7c558958a58c5887af756e89c4714774ec9de3a47155fe021000438b33332332638a572552566c41e4fee88bd1991972c8130e,
0x10a3c95aaff19a060755d58084001040654f5e3026fc0f9f90ea590a71ca1fdd62484a0d735341c542c140c19099b54c7d0e9d08d40ef8bd4fd039becfc25040420005d6f19fcfb4b8f69dd74436c2d4ad1f971cb993114ed55fc7854b7e257d21cc694b4e490cf3357e46ae466fdc58c1144c2488f7dc5e3286188477,
0x7aaff9462a984e17024210001d504327d08256d751d0194e17aac518d484a0d7351336a98e8a8586838281846a1163ded6a9ef6c7461e4767f7ef0b0bc8accc8a21652da87a7a9c36f2ccd7aa3433a5a0b774d1622de0a8380740e8953b069df9095f153d1751ad9a56e3e0b0d08228984911e8636730de79bf1e1c142,
0xc4ccdf44744ced2f0941063301080022afc949ed902064179a5d62067c321336a98fa1d3a11a845ac6fb81e0228986487c18d9cc4e10b8f02e55a38285fe828a23ab86afc133c61240000ca70bd5628c6a42506b9a899b54c74542c341c140c23508b1ef6b6e0c178b57fee42041130f37671fb14f2fa764ef1c04321,
0xa8207f1e98c824c6021000494c617a9257d2144614731a53192d392519b9d1b8df0fb735f99705bba4cb51622ccc3446d6d846c0710e81c76142f21ab51b56b54b5cb5eb5d074d30800188b96d43df237a73ca71b27c97b0e0bd5fdd9959999919941da718e295171e4aa4aa033e5cd8b131a7c6645fa638df5cec7f7,
0x26731921f09c2171e3981ba0b9568e0a1065847fd05144757684894d5f89084000755d464fa1d0194e17aac518d484a0d7351336a98e8a8586838281846a1163ded67c558958a58c5887af756e89c3748e28ee9d93bc748edabfc042000824c4b0fd333fdd0b61df1fef4b3d74d2b52be71cb9931161f116e5902f0ad2,
0x646614792d7f7d8939812b98d125509d57520c042000823f864fa1d1e80c589212835cd44cdaa63a2e36ff75feeac3c22ea160a0611a58d0dce241a8b572590b820c2a93e6c9cc133c670b81240000ca218610a3c946a58db1331bee3d5f940c542c4001d05c9656ef04a52a97be72e9f3a043213abfafee1e626f7031,
0x371dd9d394efdc58d78ca19a8f048b4fafef5b34cd39812b4ad1257343738972590830de68c90f84e108175252595bbf57f71b7fbaff72818a8581cb409d508b066b86e2c490941ae6a561f1975410c84cdabe874e89846b0108001cfbd74d2b52a5cc98da42c390d8c3a8cfbc2c2f22b332288594b6bc9fb9f1e1c142,
0x2b1242506b9a899b54c74234ac3ef36469b6b20a9005ebf235ab230bd48a230a6328fb056cdb0d7fd326a3ae9a56a564dbe36d8db2e64c4587c45b7f75fbdfd72c81088f046a23f09410311fc7a6320931808400022d98addbc84935367916c93e4bd8cee9f1227824c76c7461e4767f7ef0b0bc8accc8a2165a2acf8,
0x1469f15625629631621ebdd5ba270dd238a3ba764ef1d2391affb7a435f7561b9c4ffab939ddb952ddb92cb755e4f579c1bb7a2ebbfc4854bb2c60adf4b63e7e41878226af1ab2aac752c9f35ffb24463b8a71ca08226ca904cf183fb8bb890aa610726b91241afca062a161a0e0eabab01080020864fa1d21160cd70dc,
0x85116a187821a9632a5d8479929770a062a161c2e048b1a1e7b90fd824078318b9c909afc6b9a8a062a161a0e2000266d531d08d031a33d219e6e3243e154c21c142138420e4d7051e4a0ba92a24ec492cadd671fb14f2fa764ef1c04321c6bf561ca062a161a0e084000755d504327d0e908b484a0d7351336a98e8,
0x663449543cd7e91adc22140c0930108000f1939824c031025bd1a4f7225312df4e1a06a9758385c2d17bcd1c1421921f051e4a27085b120ba92f612595bb2120ebff7a6bf2818a8586838062461f9c85a106144af348f8fed9afc480cb96c8fb398aa6171ecad1c142f090a22d61a06a97704a9314d8385c09019443,
0x168380605a58b35a1166137f7aab226840cf8b840280ac25026d348ea7f1e883190cbaa0864266d5f43a744c23580840007fdc407e2931e8c90f84e1081716bf3ae97ab5daa6d6462aebb1c571790f22d927c97a4c0e36b785c71b7ecc2ebd8dd89d88177f3a49a872a287f7dfa8b2cb30d3202a066c360c3804ac10829,
0x230bd48a230a6328fb056cdaed7f21222d98addbc84935367916c93e4bd263bfb4f8913ad177cd1c142177120a3c9455308c676ee5687db69c2e048a13a134ba5875f6f3fdc7fbbb879bfd570774718f4d637fddbf6a717563bcb604efda5939928efa84376cdf50418cc16856343cf701203c18b00f2496bf2818a858,
0x80591614d142aa309bfb9033e13685a58b8c5c2694d6861ff706341c1d57520c042000823f864266d531f43a743d11a8458fce42d0830a2579a47c7f61d7fed7e6c3df7732b64add0bea17d82f543bfad3eb2b1a58d4c691888503150b0d0702406204b7ab6bf8681ae0952629b01203379b234db59054802f5f91ad59,
0xdc0911b1d4412b6ba8f19398219099b57d0e9d13108bf88a06212a858248007b41c2353edefd6ce666f94699271baa4b707e85b091248fd862c03a75fc7af14edd55f00dea9d54e61cacefe88d7e59dfea1ae733bc83d5ad344db0044dfe36015ff979e5b397803ca8d38938e38a38c7a071a9d4b3ac3d22f7355afe02,
0x2b84d29ad0c1a8ca9fc77ce8c840c9bafebafc9284be2001f08b3c64e48256c8d8a062a161a0e1c2e048755d483010800208fe19099b54c7d0e9d0f446b1938625d7e5ba2367d4b82e7381c124dfa57289599b066f946452718ca7aa6f7500f9002fd2cd0822067c0b4b1570cd61a8ca9fc77ce8c840cb3afc102a970,
0x25cc98c00f50418cc0420004a6e963162c8acc5fa7eebf761f636265c66c6447736a820c660210003df7dcea58c589756399168cbaad819d987f4f34ded3b91dde342fb50418cc111b3ea5c0e12245ce72fd2b944accd8337ca322938c653d53403821e3da45ee6dee80802c8b0805fa59a28554411033e13685a58b8c,
0x92be907a270734ddd3bc711a6d8083ebf150eb7227baa3ab5aa9ab1ab803e420c2352c6ec2ee30444a6dc89a1033e585c090eabab0411fc327d0e8f42f455aab445cc3d38738635212835cd44cdaa63a2a161a0e34890800382548799292818468fe64104f779efc4b85f9ae0fcc923615b5d8ccf0e45e31d74b72dc7,
0x6d240420007c558958a58c5887af756e89c3748e28ee9d93bc748e022807df5f9d57560823f864fa1d1e9cc3d38738635212835cd44cdaa63a2a161a0e0a0611ad224200007cff453efefb8b8dfcb7ebf72c81784a083198084000afda5998ed74d2b52a79d2e64c458750c660b490108001f046386282ec2c7854b7e,
0x118a8588001f15625629631621ebdd5ba270dd238a3ba764ef1d23808e01f233fc0f9f90ea590a71ca45c14892a87fafceabab0411fc327d0e8f4e61e9c39c31a90941ae6a266d531d150b0d07050308d69121000439b32b33332332638a545c792a92b362037ee5902f09410313198084000e7deba695a952e64c4587,
0xc5887af756e89c3748e28ee9d93bc748e023807a86c8cff03e7e43a96429c7291705224aa1c1bf11fea81bf0d948203c5d2a9b0121d5756021000411fc321336a98fa1d3a1e88d17f7154c272de61fbd656bc2e1a06a97704a90f32536042000e6691120c6a42506b9a899b54c74542c341c140c234b1a1e7b80901e28,
0x92c8bd732d335325328fd41da718e3c3914a545c7ce3c954954067cb9b11ce90dfa44ccbfee9198222536e44d0819f025a01ea1607520623f8f4e6691120c6a4252a160a060007060d735341c632ea8219099b57d0e9d1308d60210002bf61a663880b019b0d833cea00f801ea083198084001a8425a01ef8ab12b14b1,
0x3c4b8e6093424488b418d07056869246cbc93cf20deb3790d6574cae527fb7a100015a2f24f3e34e41bf21bc9907781da076b95d42601d9fb6413d08003cc7c80b019b0d83dcefae62708501817e058c46581cd905fac1ebf1041b8617a93e9b96ac29a90fde5e83f7a051b1ca062c1c38971cc1268489116831a0e21c,
0x1665ff748d6e30444a6db0c042000e6691120c6d42c140c6b86e2c4003831a0e1212835cd48e1ba91c4e5baf1c757bac9d04327d03d74e901fec3dd44c3a6d531d08d3e3407f0df942c37f8084001b9df5cc4e10964ce4e0bf02d77196072990bf583f7a9041b92c8d4e7d372d6c6cd467ef2f49fbf03724f2818b070,
0xb8712e398bb5d8cd27718eba4795e39732621c3a820c660210006f5f84ab57ffb350418cc04200052bf29faabbe2ac4ac52c62c5477e07cfc8752c946fc3d7bab744e1ba473a764ef1d23a4079d5756021000410c84cdabe874e89846bd877c178f3c61fdf7eb2cc8df88dfd0df9d66f4813558ab17aa712205d111ce,
0x32d26a78b06abfd150769c639b1e7ce5ec8767a0877855d6242ae52a2e3e71e4aa4aa8a7bf9680cf973634835c731bf50b03a90311fc7a7331975410c9f43a6018da8582818d70dc588007f61c18d07090941ae6a266d531d08d092a86634c078b34890b8124001695fae08b6d6fcc1939016033acdea921c2e9102e,
0xa84de9024288a5791a4b50311fea17c2c7fc6fd407d809018c11b0d837c558958a58c58d757a80f60ad2b088ab75708ff558df9576c4788c340d704a975ce036b6d086298912b2116d7eb7182185ea4894da288c2e410e73199a5957bc5c33ccd2067cf16f1bb7dac25d26faebbdd9a8b4d153c1cf259d99599999199,
0x3d854106330108000bfacb2f86f1d78cbc79e32fee7f43fbefd65909bfd091222d48d6e1129b7226840cf812ff0d9161ebdd5ba270dd239d3b2778e91ce37f31a24aa1301e6e6b8b1000fec38c6a42506b9a8a062a161a0e0eabab0410c84cdabe874e89846b982cd2242000b8120323afc79339c24824ffae3dab870,
0x63fbefd3996590ee7aff50940c542c341c5838730195500501584a04da693f8f4418c16691b81260210003054db91342067c5c3e03e09751d464266d531f43a742344fdb84d84ecea5c0a3ff770b812080fc5263dfb4ee399efc4dbed2b5f6b0df76bf4549c7c9e8f6b27e4b61b2908b829101f5e5a1ca8a3f0877459,
0xd8381d481fc7a733182cd237024baa0864266d5f43a744c23580840000c1ebfea81cf41f87bab8901603ad93acde83152205ccc29bf105a02de17c12a42dad7301b5b6ee18a624cac9deb5f92c8d4e30bd49b40f9c51ae1f076ef89c741593a3f746fd70e91adc2206cc03e70f137f50b06d1b16b1bfecbab1c5fd259,
0x198b82b22a55f85b4617a95918abaec288c29c57118cf9033ccd3c9f6b27c97be8a4c0e36e8ddf7a5be55ca7b2ae5e99572a1cabdfffc9eb785c71b7eca85836e176ec4ec40bbf9d24d4395143fbefd459ae1d967b8748d6e11036601f38798d12550d4dfb054db0100591614d142aa2067c26d5c269780f28186838,
0xe84891169b9ae246b716222000fd37ec1536e44d10079033e5838730192dbfb350418cc053d8767a68765e98761c38b1fc7a410c9f4ba8ea3a108002e049a44635212835cd44cdaa63a2a161a0e0a0611ac96c8b8290db8dbb41c235d75a44027e5e5f3cbb3116db40ca92a02ff642067b3bb27d3813fd6c6b3122a0b,
0x2b03203a064106e289cb42810bf34ce5e8617b23888e733366ff424487b116a72a46b72c389cc12446c377fd3faa25d5ce171e7dc35099a9cffa7f56bb5708ff50d0fa122445a91adc608894dad0708d58385c73348890192db757e1b71b768383aaea321336a98fa1d3a11af3ee1a84cd4e7fd3fab5dab847fa8687,
0x1afc469b6185ea4548c5144614564c659b416ffa67c250418c824c602100008b7e4315bb1e44961293e4bd0bae33bc126126feafbdafbc6fbfafbe6fbdedbbb6edc676ddcdf94f61d9e9a1d97a61d908002e049a47c67fe9fd240f70b8e66911217f717712154c20e4d7341c235cc16691210005c090dcba2f75bee703,
0x892ea8219099b57d0e9d1308d60210001b9745eeb7dce06b032083722dfb96f1399a44492da5e8e7156aad112c1796ba8dd8e68e4a96574656634a57903d3e705642d85bd56187822468b5f34135367fec5dc49a2154c2a85868381cb40f1049b54c74235a44185839797cf2e68702d16db47d3b070e25c7300a639a6e,
0x2c0bf71e2dfc2dfc66734cf558ab092ec8e22667cdfe0a739bf59bf0799b93735cfdc6cab1000f337e337f597be574fd67d41ab9956db53a961d5d8cc634c7219af9d672cafe31d74905e98767a687653d877c55d6262ae79d078f47e5c72e64c5281c386ee03c6b9a8a062a161a0e2c0ea7f1e80c96d50418c16691b8,
0xc9f7b1f7d1f7a9f7d9f7f1f7a10ec745b79b8f8971a73e3c3243e1c142138420a3c94175253183ba4b737419e1dc553084e1083935c0ba929ed5dd2585bad071b54c74235a49cdafdc9622422642a5c187827cd78cffd8bb890aa610726b9cb6a161a0e36a98e846b99a44480cdc1bff60be5f62a98465eb4f87330b,
0x931dfd9da474f0e9dd4074e68d9d88e37d6ef5b3d6f75b5d6e1c72b1ca1637be43c8bb49b5aa5ae5af5ad5ac7a7130d6b5f6fbc361dde7a68f0b0bc9331f52a5bf1599926eaea4afa4514b2a2ac2d8e69b8c56ec9b75c91a6d8928252918a9a4dc04f5751fc04fa0e9a6100015a21651b1a77e53244eba8fda33efd3ef,
0x805615543c3bf8f43aa5b541063059a46e049754130108000c84cdaa63e874e84680a639a6eafc469b6185ea4548c5144614564c659b4607980c207bdb76e33b6c35db54b7f159efbae59f32b64afb33d6c9d66f59cdbc09cdc737291a17a4ce0b93369102e70e6036dc0908400022df90c56ec7912584a4f92f42eb,
0x244c89a1033e2e1825d47519099b54c7d0e9d08d12dfcf0f503c47fa996fca062a162c018c1536ba247defb5fa2df96d03d231b0e44c89a1033e339748bc01d3eb531dbad54de41eaff1bcf2efeb4b1f14faa6ff50d6c01137fe5d50cac71eaaf806bfa235ad344d80572a38e31eb73570938a38d38838d4ea59d61e02,
0x4ea96d50418c16691b8baa09808400064266d531f43a74234648856715baf4e5d9cbf397821e607891fcbceca04f2858def90da4ead7916d6a96b96bd6a261ad6bedd877791e1617947a72a5bf159996f0c95f48a2165bc6e398d2d1569c9cb49cacf8b8efc5263dd0dcd80aaa4001584401c6a752cba69840016e246,
0x3a79e2f9c57a15366b0a6c804b658328e3b456772cfd99eb6769b0502479cdc7364cda4450300c60a9b4d8722644d0819f19cba45e00e9f5a98edd6aa6f20f57f8de7977f5a58f8a7d537fa86b60089bff2ea865638f557c035fd11ad69a26c02b951c718f5b9ab849c51c69c41c6a752ceb0f01005615543c3bf8f4,
0xf877154c2138420e4d702ea4a23fd42b7e7b17749666ecc0f361c88d071600cc89a1033e522f007672e5471c63d6e6ae1271471a71071a9d4b3ac3c0401585550f0efe3d0ea96d50418c16691b8125d504321336afa1d3a2611ac0420000298e69babf11a6d8617a91523145118515931966d181e603fe3fe0952e5bf,
0x1484a0d73501e70ba8586838281860a9b7226840cf812ff0d9161eba75d5ee89cb75e38ea12eb08dfc7a3bac9d0416691b81260210002f0e64266d531f43a74235119fd14beefefce37f2d56fd40ea40fe3d3182cd237024baa0864266d5f43a744c23580840012da8fd862c03cadf8f0ed070751336a983a742340c96d,
0x4a4ff6d02db2e000dbefa133112bfee45bab7f61cc064b68c6d42c341c140c3054db6e24622644d0819f025fe1b22c3d74ebabdd1396ebc71d425d611eb86e2c490941ae6a03ce16eeb2741059a46e048bc3bf864fa1d1e980840004cdaa63a11a979a40f11fea06a1a922f0b1a1f82d09524487992984d61cc96d18d,
0x6082cd237024c0420005e1cc84cdaa63e874e8468d6fc727495f12b8a5794aedadf25724aec95fcd4a15095b49ee6f7c8483b54af81da076b95d42601d9fb685585720987bf65adfe81860210003baf7593a093025d611bf8f40298e634b5f8b4e49185ea433dc6eb0a807a574e0d7bc57bd396defacae995da8c5ef,
0x1f1c750975846fe3d1dd64e820b348dc0930108001787321336a98fa1d3a11aea1cbc79e3e7ec067557e65d6fef557543c0c9e6ff8f642c705094e4fd6fa0a288daed5c23fd4343e8489426b0e64b68c6a42506b9a80f385d42c341c140c3054db91342067c097f86c8b0f5d3aeaf744e5baf1c750975846fe3d1dd64e,
0x2253f123f618c5cc36fc6b9a80f385bbac9cbc3cb6831a0e30411fc321336a98fa1d3a1e88d0b348908002e049b9d8f267313842e3c0b9568e0a11fa0a288eae9e1ea0788ff50d0fa122445beb7e6e6b891adc5888961cc064b68c6a42506b9a80f385d42c341c140c3054db91342067c097f86c8b0f5d3aeaf744e5ba,
0x1036c07ec0fd4360e0753f8f4e67c4503109542c10a8e5a04102a9249a0e1410630597175410c84cdabe874e89846b010800186ba80e40620345c2867d4b84722e739f59eb5fa57080d39a6c2b8a2325e5ceb9a270e27311f5c2bf6c6663b8c75d1e74b993137c4d04f4fc73e3a5540dc10bce3ca3c9f368db72ed77629,
0x6c2aa97081ae03e636b6fec1c0ea7f1e9ccf88a06212a8582151cb4082055249341c2820c60b2e2ea8219099b57d0e9d1308d60210003ba7e6e22a507b24374826bf5128c2f5223fd428d70ce07a0ac9d1fbecdb15b11b16b1bfec8a4bab1c5fd8fefbf6f7570e732cb391dc3cd16a4e3194f54c04011033e500f612e1,
0x207b4d7171f38f255255019f2e6c5b6fd42c1c388752062733182cb8baa0864266d5f43a744c60210007c4503109542c10a8e5a04102a9249a0e11a88d609a254b7cab94f655cbd32ae54395711fea1b7eca859c0fc2edd89d88177f3a49a452872a287f7dfb7b9166b87659c8ee1e68b52718ca7aa602008819f2807,
0x6eac1047f0c84cdaa63e874e87a73059a44840017024f88a06085472d0231a6342550b171be3124b03da0e11a8eaf11fea22904c8bbbdd1b3d59ab7acbacdac9ac856e4402c6b7ab4017344c92067c47c5b825d26e24aa15a938c653d52900d7df73510fe2e694259d995999991991ae6a41da718e2f643b3d043b295,
0x608fe19099b54c7d0e9d0f4e60b08400171f1140c42550b049341c10a8e5a051a7d1f0ff8db8dd379a0e11acf6fc8618e6dfa2571be3125d83832c4a703c2b48a46b5ab7ab66b6f7264e416e9a2d49c6329ea9482067c0fe2e694097f8635cd4c8b03ce161e84bbee9dd5ba273a7308f2778eedbf8dbf040aa6c1c0ea,
0x5e9ccf88a06212a858249a0e085472d03f03d410630597175410c84cdabe874e89846b010800186ba80e40620345c2867d4b84722e73840240feb3d6bf54d85714464bcb9d7344e1c4e623eb861aecc8d9eacd5bd65d66d64d66f2fe01635a00b4c947c5b96a4e3194f54a414f61d87f1734a070e35cd560e1c43aaea,
0x4e9d08d5838712e049119fd14beefefce37f2cf6fd40ea40fe3d3182cb8baa0864266d5f43a744c235808400111a969ea7b04c37482702560bd1288ff52edfb8a7ea2f6eb5537907abfc6da07e7972a34e24e38e28e31e81c48a6a75eea59a45e46b0fb9b345a938c653d530100440cf9403d85552e19dbfb0703a9fc,
0x274423b1d1d8382645d832c4b1b3d59ab7acbacdac9ac856914c02c6b5ab7ab401735b7b9327211f16e9a2d49c6329ea9482067c0fe2e694097f8635cd4c8b03ce161e84bbee9dd5ba273a7308f2778ebdbff81ef03c76fe630c621524a12f896078b399a45fc8260325d475102640da804c3d0a062a161a0e072d03f4,
0x20d435c12a42da65ab231575d8e2b8bc87913f8bde61ca2f424488b5235b8c1111e2c89a2ba974da38e82348195e842a82802b1693e52dd0fadd9a135c541b083e73983a140c341c585c09108ec74030516ada8d4da004f4e3fe3da71f8f887be3fbf3ae87e5810c86ea02d6e6298ca9fc42064361d2901e043725f4,
0xe84715c48956cb7af2116c91488171e491adc6089fc5e911e2e61e44a2e68aea5d368e3a08d20657a10aa0a00ac5a4f94b743b3426b8a882e9034ad61ac3e20d435111ce2aec9662a161a0e2c1c2e048847601828b701a36041e6e6b8b1505b12417ca52f0fd0e9d0c9234adb90be5ead747c4094e77acd9924419d25,
0x1b012211d8e8060a2d5b51ab4ac222add5dc1684a92243c99cc8fb39d94f1e1c142fdbf441e3e34e562b41c090193c3d42c140c07f62ee243243e154c2138420e68882f3c7f60e17024060f8d628fcf42909120c247ca678d4129ea161a0e0480e2c4cc4944e4494cab89b484119610c25ead77be63503cc094cb423576,
0x1c1dd16171cca6db0b68848ae3ae50c641262fcd8c0819dba48206cce3986bc9b484119610c21d0b61a81e76b82368471225e422d3c9235b84fe2f489cc3c8945cd15d4ba6d1c7411a40caf42154140158b49f296e876684d715105d20695ad883c47faa107820f3735ca0962d88be52129785aa64a62a161a0e3e874,
0x121afbabfc3f97e410b325562604131b0f4e61f0f7024e8b01c37ddafa661a6f81f2eec40bbf9db01f33766715913f2bb0e7d57bc81f3fd505882f6b467602ebb35ceb6b8b774c5e44cac87977ad7e27c97a9646a7185ea4981c6cda07cfc1d8a2913eb7b9c777c4e38fdf60368d8b58975638e661a703607bc2c43369,
0x83262a161a0e0c8fd0e96024423b1d028b56d468bc7c33e5afd9a134ea620fff60c2137445d0fcb1a57db315983a7453a886763082ec613a8ac3c78fee5d58e3ce0cbaad2fd171ed0bde25c5078ed7db582c9bf5272a2c43641f077ea5defec975bfbafd978f8e39640a446a23e11888f0472707e770bc250b4b19dbd,
0x740d8032f876838a858281850c641262fc2cc95760597024c08136ffe35c698c3189284a8861445286126c3503cc232c21183a16c715aef2684792244fe2f48b798691adc9459115d4ba6d1c759010aa0a00a11b3427ca5ac5badba1d9a135c54417481a56b020fc41e6e6b9412c5b117ca425047faaf0c20fc3bf03bf,
0x789cc2ad55a22c42ee5b0c3bc2f99ebdbacd81611140fb8ae50882eaa560f0c7aead3454e5a4d4ed8f3e72f643bc2aeb12157a41ae3a1dfffab939ddb952dd8f9f92bc9eaf383769f2f45d763a965b0bcb182b782bd2d8a71cb217044d5e356f55955645f0f430aa448d16be6c9cc133c65729b0bb893ae6885530872,
0x9a2eab156888bd53873bd7b759b02fdc6277f614439973f3258c27a664438658477d7ae5f9c30f61c4b8e67ea79c84bdca655c6a33b7a4bb99f8effeb3d61739ce5c64a8f98efea160da79fb97b9d1b16b19a1cbab1d6596fb37d1be9ccb2e77d869c0d42219b4e0ee60b2e29c2f4738ab5561ad115a57eb82231efbf3,
0xff8283e0352728c5eaa8b56795bf0ad273968621b20ffc3bb3cd8f9f935671d4b22d751b8a67b98e68e4949edbf395c207c8ef55757b54b576f210e633449cc0dd341e333e2731fc7a2863209317e6c0b302047d71ce19282e68baac55a222f54e1ce1262f7289c892995724bb99f47bf311f5c7382e192bd6fadcb817,
0x164495bcb1f042d5f3574d5aa5f731e4ce693de3c38285a77efc3d1dfa8632fc821664aa7c38e2972c0df44c6c20c00cbe1da0e2a160a063982cb81245ceb86e2c54e17a39c55aab0d688a82d89228abc9df9a0f541fd0a18c824c5f9b02cb8c081f871ad558ab444243f99041bbdc67b577789c29f1fdf4462f7897,
0x17e1fd7685bf3448eb204916a440b9235b8c1111e2c89a6b6c26882e903499df8d6aac558bd539111ce98e2211d806730be682d8b5c37162484a5e1164a0fbe1c516d07150b05031702456d323f43a74235d43e97602b3b7be3e88d89b911deaede0d5ff00b76f432c2301b353ff5f5ca317aaf42535793d618756595b,
0x370647e874e8941f7c3b41c542c140c0a2d5b51ab012470e1ebdd28ee9d93add139f8bf209e38b32553e1cdd23838a5cb03723b00b044fc32db44f560f092093fe9fd1fadf5f12f136bb576848939df8d6aac55b107a20f9e1dc389717c3b41c542c140c73049683e42e0830aa4f9b27378c240658178529818c7f2f3,
0x2647e874e8b070b812704878a06242a3d50b1a129e6838979bf0febb42df9a247590248b52205c91adc60888f1644d02efc6b5562ac5ea9c888e7333f873735ca0962d89212978459cc941e0cbe1c516503150b0d070647e874e846ac389702456da41f09a20ba40d206f9dfcc211d82f9b3bf667f0f416c49094bc22c,
0x60a55d3e893e52d62dd0a421dec3cf738253d4781203c87a48133f2e80ba5523c086e48a062a161a0e0c8fd0e9d1602449ef02190838b13312513912532ae26c119610261b1accbd5aef7ceb64eb37a02532d9229102eaecc12f3063348397c990794d09fc5eeb6882e90348f8ad61ac73aab41a86a82b4d484a5e198,
0x3adb09b00b107ffb0ad02b1b0704932d86b5ab7ab66b4a2e5ceb9a24c938c653d521fa1696e2f948983a58385c09108ec747c50912403bb6e60f56d0c1f50b05030d0708d34efc9018ef9e07961380c9ba083a16c1571c9933e204c36b4db5c14a0ed1165c9023fd4948bbfbc3183cb6a1ef30e5172e9b454142348b,
0x9c6329ea911fea0fd0b4b725df925097c403bb6e60f982818a8586838b070b812060f482f94a5e1011d08ec191fa1d3a11a56da41f09b977e3e7e43a96429bee41bcab1298942b663aa492683838d09542c41a7861b6999bbf478c9cf28e08412b6325d531f43a7411df810c84c8fd0e9d1645d06f2af204ae259a3f77,
0xe30bc8f3f007c34bf904d4264ba8ea10cda661e8830191fa1d3a0047e2cf85db45c759b6d56b11e220d434cca0888da6e85217043c08653d4790f062edb24b070b8e60913abc8a5fbbdee02b1b6424a235e65c3373429a3ba67a44eb6f6684d107ffb96c6d8a8ce22492bbf6f1af1cf14f1d9de231ad6adead9ad4c9,
0x2d07039681c0647e874b070e25c09108ab6ec74235f692fbcafbc1ede1f081d5e7de579a62c638e4637d0ae128630bc8f3f007c34c10c9751d421b20f1bbf984180047cd59d53d5323f43a74716736c546103ce234af83bddf7db16b12eac71ed6732cb21da7f7d81f343e98e8cc8ce38e59028c6d87385e1287b4ed2,
0x4a9b1caa7bc10fb5d0c1b0b60f6f55365d605b1f3f22a5bf46e3e9e3a9644afa488d01714df70e75a3d49a0de55a7ef95b78d78e78a78894c4bcbdf6708ff575dff566adeb2eb36b26b215b00b0058d6b56f56cd6a3e4c95a938c653d521fe61f8205525b88549284be201daeff99577e9094bc2023860f982818a858,
0x202dd29471d920146c54a0f7b5a2b56efca062a1611a56d75df0c5db4053dc4a4f6c8102174d2eb1033e04aff3e2dc59810c85534d2d4d32a1a4a062a1610603226f381438ea422adb04987f0c821ee6745ec7d0e9d0f4469bcb461f27779f803e1a608643ab56bcddf961795fe2b332371df2b29714cae41f275d70ab,
0x10e003016b73d5c654fed08840c9121b0e9436520427cb0987810d50b0d070644490432087b9b63e874e89837c4d04f4555954109bd7e33f1caaef8f9557c73e3a55f8b6efd9e49e7c86e43b21990f486a43779921890f7b1191f255d9289b2a328182095b1bcfe88d8ea10f733a2d08ab6ec1d3a11a264e18bb69dfcb3,
0x63b2402864da507bdad15a07ae0f3267c5544627a26224227c26c27425425c969703516b21704185527cd93982678cae0bb89728c55309a0e0c8b85c1d48460930fe19043dccf42095b1bcf63e874e8064f0f6da383dd16ada23fd5d83ec04950b050308d3fcf810c85534d2d4d41826abe3df623828593828a2204321,
0x58b2f4cf4e1642d7f24855acc3f834d64d175ce99d23a875f047cfc80f86967c0eaaf8752cbf3bb94a94b4cfd574bbb41c1913799d484740c2050e8219043dcdb1f43a744c7c4503109542c69cc6487dc784e10870508172ad0a28887001bfd1fad5c777f3c3db68e0f06140c542c234adae8b11feaec1f6024fe6ca3,
0x35731b10b4c89bce050e3a908c1261fc32087b9b63e874e87a314894fc571be3125b83de078c698d09542c341c140c3a2d5b51a37d7e33f1cf8e9565e45e71e51e49a09eef662912937d7e33f1cf8e9550870433c1e7d64d2d5660b10c634c63aee7d56ab16d4b0ead4ab9aee2c3961d6891f4544d1bb591b2584b716,
0x2afb8b4a377ba3e97d366ece4c92dc69a9007c34a521efefd2b8644de675211d0308143a086410f736c7d0e9d1312e4fae705c88d0e04268948a6f7644d0819f0257f9f16c08e0697cc0b5b9991379c0a1c75211824c3f86410f736c7d0e9d0f4572fd171ff16fe20471f3f2034be605adcc752c8ca9fc29bee21032,
0x88ff5760f98010bcf193946c412b62818a85868381cb40d8385c090de67521156d824c3f86410f733a2f63e874e87a234a45fdf4abc19f3eae05d4b0eafebb35dc5872c3ad1fc11f45447cfc8d1bb591a3a9652584b71662cbd33d38590b0a6fbafe506f2ac90ab59844a62564d175ce99d53a4750ebe0984212cfbc07,
0x8f9f927c8ea5960a8a71caf55917c3d2468b4132b9b0ba6c2ee24eb9a2154c20e4d17d1b0d070396814161ccc60b2e0490498c1ae1b8b15385e8e7156aad11505b1247dad2cec7347254b2bb0878241dbe32b31a52be278d7f54a3df84d7ad4de0f066feefd99b7bbfdc1ef03fe35c698c3184a58a48549284be2bbbf,
0x1d091223e3fb1921f09c2153dff420c66003cb08b2e209300c1beadf5973bee56a598698d688999fc3d850421ee6d8e0cb173049173b1560f6838a8582818488143bd7b759b02c22281e4f7f199c4941e7f7564ae9faab6da9c2874335f397a61df157078e15fd80db4e24e38e31ea1c41c71cc45d4e70ad250f41ff8,
0x86a8ea59065844533ddeb8949ed0c3880d0be0b42549121e4ce647d9cca7b6533eb8f0ae1c14267bfa598698d6aac558bd539111ce667f0f4145cf06d8962ac1e0ce82818a8586838416021ee6d88143b998cc007961165c092093090d79eab4bf5507b47750f41ff81f3f21d4b2dbc1aa299ee341e4a4f6185880d0b,
0x3f823e8a88f9f91a376b234752ca4b096e2cc597a67a70b21614df75fca0de5592156b30895c4ac9a2eb9d33aa748ea1d332d75b3ef82afb8b4a35a064f5e0e65cbf585d8ae28b973ae41a0610287633001e584590498ea9249a0e0ca7e2281838d09542c2d490a8e5a042b7a87871071a9d69287a0ffc0f9f95eaede,
0x6c33dc83e4ebae157095cd7bb579536393f1f840fba4f989da2b4182c209302cea9249a0e11f194fc4503170b7de103857f655c7d2eee37a23f69da4a08300b2226113489944dad61f790dfc30edd2bb22d43b82ae1ea49ff876e1db07741d9adb693a8c4fe89f9138417fe4e62dfbe9f552c3abb4cf35dc5872c3ad1,
0x200b1ad6adead9ad47c992718ca7aa4b75e0f24a12f8b9efd212807961c65e1167331efe08643a8de621ee6745a1156db8e238580926360a062a161a0e1060323f43a74235679e5f77f7e71f840f286fa8206f2d187c9d2f7e8ebfe0af7bcaf20342a6585e57f9462f566b0a6566646e3be156e25b5652e2996f33e94,
0x3e0647e830755d44c3a6d531d08d37968c3e4ed7bf4753f3bcaf200961795fe4483f159991b8efa8c6aca5c532e11519ee41f275d70ab9107abca9b1caa7b9eaceab6ae6abeac257b5d0c1b0abdffe23c1f3f22a5bf0ea5912be90a6fb873ad1a0de55a7ef95894c4bcbdf6708ff50bdff566adeb2eb36b26b215b00b,
0x1c892995713608cb08130dbbe66b32f56bb5b2759bd0f8812a440b8e74340d0d65ad55b70e1244cb6c3c16341100c1b9c4eae07688b9283516b6f7f000385c37c8c77cac0fcdc1f6df0323f43a741c234939c4085d34bac40cf8b84defd99707db6c3c0c89d575410c84cdabe874e898468c73a52b9b8d73537cdc1f6d,
0x13a743d11a31ce0a362a507bdad15b707db7c0c8fd0e9d08d3e0f6598742d82ae390261b5ae0a565c23fd4ef7e20d9e44fe2f798728b5752e9b471d1d0c215414014236684f94b58b75b743b3426b8a882e9034ad6aadaf92f94a5e1011e62c1c2e1be463be5607e6e0fb6f8191fa1d0e108be0fd8e84681c589989289,
0x17a6320864ba899b54c0b3d1771e180c8fd0e9d08d470fee9dd5ba2738ba1e94764ef1dd3a49394cabb007a4b503943d84c06914000dddd5c0ed1111fea0fbf021f61df2b03f3707db7c0c8fd0e9d0708d24e7102174d2eb1033e04aff3e2d811f537defee0fb6f8191379c0a1c752117c1f04987f0c821ee6021fb1f4,
0xb3088f32c014411fd7b759b02c3c632a1130f7202c0624aa1421f0001d6488e8705104766111e6584dd62fb0f7359bc2ee248b7a05ccc223ccb04fbf36d623c441a869984479960019c49543e1300f201ea01dbf81f3f21d641b8fbf36d623c441a86abe52835cd481be46198447983f271df3707db562c20003a9fc,
0xb42d063209750b2e3019099b54c4913a1b7c8c4ccf04766111e67a2ec3be5607e6e0fb69c711c3c0c8fd0e9d08d75d624aa117e47b8354fdc887d6c9d6488e87342067c5c25f7edf230cc223ccf458fc9c77cdc1f6d58b0f03230001d575410c84cdabe874e8984685fb261cc06ce0be23dcc92f1afbf92275ab6522,
0x25fdeb1bc768d5e1abcc4cb67e9b41990362d7748bc01d9cbb75e29c7aabe01afe88d6b4d136015dc2c35db5995ca4685d173f54dfea1ad80226ffcb23edbd02ea61eb64eb2440dac95d26705d673d54de41eaff1bcf2e5471c773570c7a271a71071471a9d4b3ac38050158555281369a4753f8f41a8ca9fc426d0c14,
0x3707db562c3c0c8fd0e9d08d608f92d86cfb7f7bb209b4d23aa08805970fe191e8351953f884da1828d0b3a1b3088f33be562c30471f938f45dc1f6df0266d53180c8fd0e9d08d33a9a8fd7f7aa8f8a8ff28fb28f9884eaf67ca7162f794ecc5e629fa8bd234306c5cac74acb174b1cb0d45d4c66c391071bb9db95b9,
0x1b83e1eda647e874385818e846b82fcf4d0ec61615f477c45c443322fd72c8157caabf33e1251807900f501ae6a0ed03f70fe07cfc87eff047c63f904325d4751336a987a20c02cb866111e67a2c7e4e3be6e0fb6ac5878191fa1d3a11a62ce4106e17e47b9ec5dd6fbfefbfad93ac911d0dbe4619844799e8b1f938ef9,
0x2112c72751dd7b4bc46d31dc1d83a519565395e50551525595155e0112c27efbc59c70b8a89f6e9b67801af9889a4e7ad067aaa9003d50e54b29caf282a4aa58410381c1c4f84d84cc6d2e06a2d5c2e2000c89289a89e89f6e8c4cc4ac4b92f1d66db55ac47888350d57ca52f0cfdfb30888b399e8b1f9ef96f9b870b0,
0x63e13ad1ad599872b3f9679ccf7587bdac20cd4e180ab20c73df4cf78cfc8c07c64d7c8597a2e759cfc0db8e7c06e7732a82de6e762f475fd45ef716e74370760dfdfc7af14edd5c919245906a6875f5bb5a752722a6522824310fd28cab29caf282a8a92aca8aa70b8f0089640002d9cd6b8e53bde77510f01ea87f0,
0x16e92de8b4b34a6f42620dc0d3cd3c25dd981bf5a0230101df5ffcff8611fd5f3113480333763a965ff7fa519565395e50551525595155e0112caece657ffd98f4f2df299e2600ccdd8ea5904c41bd05c9656eb7cc14aa2301b4df89f8ab8df7732b64adbd20497aa7250c53764da936e85f50bec17791d62e66688ceb,
0x4047a8b23808dfec8faa9c010153cb5e1b29243043da35ac41445955813a1dfe20a98cd2884aa160aa8885180da6e9a94a17b58cce98d36a6ccd5bd486e20cd4e188364603e3267766ebdc5b96f39122c9df807aa1d68345cba8d4aa15329140a090c43e590000ef74ec0a0764656d1c93847143827c3a6e7b69b86b,
0x1b0f00896203fd2620ce18e7b918cc71ba19615bb659200b8c5c8c8f9e07f2600ccdd8ea590d5e52272c0fe1c124cb675cd13f5792f68dacafc1b09ccfd626ca8c55b31904ad85d6a9807f20ce18e7b9180f8c9196e37432c2b76ca3c6d2c9005d96dee3892b9a05fd8f73ea5dc2ea175ec6ec4ec40bbf9d3748e6fe7,
0x8c04077d7ff3fe1847f308f5f311348033fdff8044b05f3c830cecdd80dd92282437ce60dc1d8320fecce21fa519565395e5055152559515561e0112c462e4647c86ca4135f070876966b486107f911ca2bec40fe0a090fb9eda651ad37a1310690f679a786bbba02ff8611fd5f326089a40199bb1d4b2007fb866710f,
0x8938a7e046ff6c1be57e0124d0a2ee3f132d909647846d318c9a523b454812e1dd7fba4c493411469b330b5b9921b8833564670c4180f2c2fbdd3bb371471db5556f64392c9dfa88780f543ed169d46a65228140896490f1dee9d8140ec8cada392708e1d373db4dc35b7496f45a59a537a131069e69e12eecc0dfad01,
0x4982269341fd98a0ff6171e0112cb07fa4c419c3646331c6e865b659200b8c5c8c8f9f07fc01122389c9457d5e0b9f6f2bf856e1b290214d1a7ffdd921ee66bea81fc1365b34480201b488e2b84e4a29fac4d9518ab6632095b0bad5260fe152419c364603e32465b8dd0cb6ca3c6d2c9005d96f0043dc702dda6023,
0x9336afa1d3a261bbbab81da22423e8521704a7a8f21e12cf49ad71243f2d023fd445026d8a2d6e61ef6b0833520cebe520a994121be7306e0ec1887f921fa519565395e5055152559515561e0112c462e4647c86ca4135f070876966b486087fbece0fe0a090fb9eda64de84c41a43dc88e79a78680bfe1847f308f5f3,
0xb3144792688e281c10988f41064d29325d475133e8d151b5141d0e1626063a1487e9465594e57941545495654555878044b0217eb9b8d735286ba94476838a858f008e090f493447140e084c47864d293a899b54c1d3a0a0614879541525515655e559465694e54b0dd66829c729033e117852b8715bcb0eabaa0864,
0x4c0dfad0118080efaffe7fc308fe611ebe622692a1fe43143fcb1f0ba400f37dca92c16ce394ef7465a99c938470e9b9eda6e1adba4b7a2d2cd29bd098834f34f09776606fd6808c04077d7ff3fe1847f308f5f31134990ffe0112c1dee9d8140ec6b5ca34b99ddaaae401e6fbf53c022586eb3414d8fb9033e2e1487f,
0xdee9dc699936663a9e6e5bd90e41066ab277e67efb45a751a9948a0502259955fc404e877288cd82aa1460369885942b987aa2866ec8347e5175aa43adfed6f106cdd648a6a519868699a8e9972d4d54cccb464c148001c34ee72753235eec8da63af08e10ed2874dcf6d370d6dd25bd1696694de84c41a79a784bbb,
0x303d50c233f593597fe91ca1cde0e51712e29b33668b5161e9bc75e3576e5db176f517a701176743fa0c001187e8db11b7d2594fee7f4bfacb28cbf643b82cb2f74e19f5f61166151cb14e8576c3bba0b3e64b90c6c27044c46df5937e9374624be2682855fbebc15d98609c249a144cb6423698c768a9321f919c3106,
0x1165c7804470e49d645415b86cc3fa7d5ac677b56582646fae3363223b9b7355666ce57acf575a707ff45f4f1f90f8ac159dd796c089c89c13822d1ca139ba1a48460a0c0c4b0708003982cb8f00804207aa1adfb8924fd0cfafa78722cc2adcb71c53a15db0e5c86361e62c859f32c46df69db721e4069c840c1800010,
0x30007305971e00840f543026846d374718c6470de75dee229c8b231884ed3349ee5bbb895703c80d3918383982cb8f00804207aa19a27c29770ba85d7b1bb102efe751ce2e87adfcfa8b23ba76c3fac3f8548cb660b10c61ffc16b5ad14d6ff620ce193b1cf7230ab6638dd0ca8cb0addb2d4ce4802b98c5d6a9c161cc,
0x66953ffeebc3fdc3f8a19f52e5fa5705ce705714409aeb8c97976cf4a877d82a7fb02e7d82c682ac7a794cf42b70d94981c3982cb8f00879ed346417fe459c66e803bc52cd77147f315a363ad9874eda033d1a2e5d50ab1ec98da72d98836a0c85243dd80f5b0faeb487681c1cd2cfe1cc8664845feeee30506070d0,
0x499643cf09e692be9515fa9e66dcb8d8a974e2e3da899b2c133e32e3363223b9b7031090a0fd9e05e58224ad958a74469cdc4a5ec8767a0877ee5d99f4ce0f5b0e3eb137b592e431b1edeb588dbef06fc78f216a73f03381bdd730318382c1c3890007305971e0100840f5434c3f802ee39874df0ba8e6a2c8ef87ff39,
0x6116614f410eca57255256cc793b143e124125fd6faf89789f5ccda9b050f847f239439ff98d68ae28b2b256f2d815f629c110e132da80ed1526bdcc1baff788510921b69c60fea641b506e193b37d7b935720a076c8c3db85b6a58dc02dc32a329cb642dde8db476caeca08fe70fe830312c1c389cc16188f71e0112c,
0xcba6d132d8ea8b11651ed0708290e461c0e3b2c8737ee1bbbf7b3ad007a03191de2a2e88adfc42b5666ce382eeb60e610744ded468eb23ad0eb1fefbcd317d7bf82dd7bb36a6cb5b35ad15838712e340c2000e63d6fad375da89a17a7e167ccfbe7a80e40698a6a2c05d173db76e33b6f02bbbea8cd5f752615a1ae11,
0x889a4b21f8058623dc333487d878044b04661b23dbd68df209e37b8ff531437bbc4fae66d4d828791ca1cffcc6b4571457d870996d40768a9121d7fbc4283058713982cb8fac943fc021f19634e24e28e31ea1c41c4dd7ba77402374591d93ac47d8c3b603fe0085c4f1480a7e97b40cb9cfdfd2eb1bfdf6badf4b296,
0xa38c7a8710713748e008dd16474a3ff23fd263319191f2943e307f5320ce193b1cf5bebdc9ab9c8c3db85b6a58dd0ca8cb0ad9cb642dde8ed95d945ce72a6724325e5c8f805e3192f632694923f92be952f43a6e7b0bdb4ca35b7496f59a537a1310690f679a786bbb3037eb40460203653ffcffb4a6308fe611ebe64c,
0x9af60aecc304e124d0a266e739fdf8ed152643f331d4c419a90675f291df9d0ad0a9940a090df398370760da3fe9465594e579415454956545558730c47f0089663a843b4a68fe9bd098834f34f0d01af9889a4d47f90ca8feccd21f61e0112c311d11fc140ed7dbfb3d2b1e33cf85d219fb95258f8cb1a71271c71,
0x3a52751336a983a741541525515655e559465694e5341c542c140c650fb0f008961bacd0530e52067c22f0a5d1fc949ed043c5971e01104987f1e9c121e90a8f542c684a79a0e0503821311e1934a4a060aa0a92a8ab2af2aca32b4a728a67c49542c03c807876e08003b07064ab468706a1a7858fcb7c818b9aabf7d7,
0x5bb13e4bd2da4ab24b09498efec2eb140e084c47864d2928182a82a4aa2acabcab28cad29cab8bf0c31fbf5d624aa15a1c1aa7ee443e0003ac911bacd0530e52067c22f0a425cfbf022c07ede0d5e859293d861620342fd1fe22896e35cd4a1b00b0c47b8baa08fe193e8f490a8f684a7998a23c93447140e084c47864,
0x7007a71071a9d48ba61e9677340c711eb64eb244c1770e69072c0401645853450aa8819f08bc2926d5c269063fb313e74290b82511e0554f51e43d24140e0e302623cfe41064d29325d475133e83934546d45074d11f40bd0e1626063a32878b0c47d28cab29caf282a8a92aca8aa4182c2e3c02259b5d9450633c8c5,
0x2032fe8adc69ee63eb827125cf03aef39ad6adead9f473712992bae051b145733019ceaf1ec9cadb2832148acefb054d2605cfb7f6e8cc7a796f970f19eae50d9481d25993084d3a386d022f86b09e118080801b070b8f008c69434b07bdac053afc39e68c617a92d007a469b6144614548c531915966d4c7f301d50f,
0x3a53cece545f7ab86dc68dbbf11e7eb1365462ad98c8256c2eb54b18f8b35bdf41ba6e7b92bd0ac026b2bcee8671e20eb20ece57acf49e960b90174918617f82e623d9ce171e0112cc68dd66829beed6d4190a613456608dbcc41f39d260a9e8c49425f100ea4014e94be521a2a0a12871b0b1303111f4cc7f0850d2c,
0x10098a5313a4560eb20ece57acf49e924744adaf817ca6cc47b39c2e3c022598d40a1cf8cb1a71271c714718f50e20e26e91c011ba2c8eb11da87b30b1ff0581a69e10503b368eb0906fa9b5292be946e842047c02372485b669ffd91ad94b30016face5b2dedfaa0e74e2ee35cf769d9195c3432da67fd2cd4180b70bd,
0x7d20503b074da62cc2d2cd3085b46134e8e1b408d6118080801df5ffcffac3c0231a50d2cf11ebb38e132d913ccd8ed15278ff770a92fb1ef6b2617c375b235b2f366a1ecc1a1fd43d3b232da67fc3d9d94b30014c1a18c5a77d6ae6f46cd30dbffbea6d4a4afa51ba108110503b368eb0e3561e010787c47961ef7e09,
0x10a6352183172cb96c55309a0394a522b9b0b59d247d548cef81455dc22591e17954af1a9e9972ef069f85a7f86414d94c6be9df829c524f790a25bf054780f21ea8285818886c7ff11c065fc3ded68ad50d60e171e0112cc683eb2aec9446ba361934a6b1fd98343fa87a761ec983ab9fa9a32bb2a18ef46d4b1b895,
0x96609883610a6186d022f86b09e13023010100222692687b3171fec1c2e3c0231a90d2c9ac18b9eee9f340112cc6beb391598b34b2b29fff76eabcc99f10b7567c7dc26adc9054966358ea1310680bb97f0db58444d24e3fcb31a0c58517138422805f4960a06d59aa301455dc71fc365204d5b8c9f44814ddf8a994,
0x85114a1849b0d5e53b8305f4951b6e506d51a3b3895c4a9cadb2832149e3fee3fecd7c8d92c25b8b3165e9c2c85afe490ab59859345d73a6754e91d43a0f1f8261084e833eb99abe075e2d28d68af73cbeb1247d6f741d413f15c4d9d7192fb377d82a7fb03605cfb150d8f4f299ee8d87905414121e1b291b7b0e96e9,
0x86126c35794838b13312513912e171b8305ed668db72836a8d71e0106eb3414e394819f08bc29095fe7c5b8b3321d41b290de621ee609aa7bc5dbcf1818583c08643ae3e95315c0112c423b18d7d0e9d07d9c394a544b9b11f5520c1613a1ef8fe1b29026adc9094bc2118d4860c5cb0a062a161a0e3e874e8da1f443,
0xfd0fba1e55d92a36427f3ae97ab5d025aed71790f240927f17beb305d5b275b986c136cca2de22a1c7c4bd538aea5d368e3ac839c10aa0a00b340b75661b2909f296846b16eb6e804d5b97376684d7152f948105d2662501a409fef0c13ffd1a108d4141d0e361626063a3687d87804486960d69ac18bc6a886142ae,
0xcd4926025a300ac9e0480f0e4d15051a04e16063a221187fd026adc17866ad2c30f90c18bb0f00896635383c1a8b53a1ee171e0101356ee090f012d180f140c48547aa1609349e68389a90151cb40c4230f0bc33569643062f1a861f2ccaef15dc09ebecc829b29f40bc335696434b31a3ece89072e8391f5520c161,
0x93571e0112c529de18801abd4840c86cadd21a89fdaa0bc216b7a60ec1c61e11a519565395e505515255951552cc6927bf7cb7cac0c57cc40ba80cbf87463ded68ad50d60e171707c0202f085cc1d838c3caa0a92a8ab2af2aca32b4a72a598d1bacd05363ee40cf812bfccc9c5a219b4818583cc56047666a6ec6227f,
0x6f55757b54b576f06a86491b24fe83038730584d5c78044b30248261bac13a8b7b13b147351647093fa47711d847780584d5c78044b216b930f242805811dc47691ddc78044b09ad458bb6de3af1abb72edf3b7a8a04313f85d5f9cf6bb2c133e32b7d1beb2cb2e77dc18d0b09ab8f008966bcf90f76582d10a0c02c,
0x1941e1ba41344a3d939506429159f46d9e854d26ae50b1cf2df2e070e60b09ab8f008961e14c2f86108112cc005ba4c0874c36e3430101ac4f1dd8afd056e1b15d7d07528d0f3165dd059f33138270444c3ec1648743506342c26ae3c02258e25f89ff9074b69fbcf4c7ef70b8e6135e0112cc096096b4143eb4dc487,
0x128d2e42f0858e8f55660842869600cbfa2b71ab41f217054790f50524b4d014e9522a0a128b0311164ffe0104d2869600cbfa2b71a5aaf241d9caf59e93d7d4f67352c6ea99c90c9fc95f4a10811ac2e1718d7309af008966a2d1c976f9dbaf1abb7a8b23b49fe98784cf8cadf46facb9df549fc831685a33dc2e48a,
0x1ddbf032e07a2e1ec9ca15b3e88e5064295729b0b9ce7d67ac2b8a2159bae688c979723e2a1df6a4dfd8174c3f41563d7ca679c38971cc2699918b4c5d878044b0f0a61022f84b30016e986d30222690065fd15b8d1ba8a6fba6883214eb68acd73426d260a9107ce649425d19a2a079496e71b0b1305f20a07688175,
0x34430f79c3ae8057651a1e62c859f32a09c3e57ef5c6eb4f268fe62a755ede6a73b79c1af9ed19cae075203abaf2eb74ce203402f45cdebc9fdc38971cc2699961e0112cfb5d59ab0f6f5b843bb9755ec6f6c2783850e313bcfe2bdc4ec12413812d89de2bb070e25c7309af008963dcf407030bba1ca03901880c2c,
0x1e36d8db472c53bcc3e29fe2b056775e5b022722704e08b47284e69214181898d0b09ab8f00896470e49d645415b86cc3fa7d5ac677b56582646fae3363223b9b70310584d5c78044b0ed356339e3d3fbd2dcf3f33ade9967ede9621a2d3e74ce91d4c37de9d2ca5b864cb218e02834eba6838872429d80bdbf5728d,
0x7987de2a18c560acee9e67cb6044e166bb8db8eb88b8a42c4e09c1168e3c9a3f98a7628346c75f22c36739a26153f921d0d4181c3982c26ae289a1e79ffa3da6ce34de8587b32c3c02259a8b7b13b147351647653feff531623b08ece320ac62779d30f609c09c0e1cc1613571e0112cf3d0e5df5466116615a544db,
0x17b13b147251751647553fba6a0f70684b74068b858798420fcf330ff05b36a6cb5b35ad17f6156cc62eb5487497db864ed9187b260fea641a195196d95d950c6d4b1baa6724727fc1cc1613570cc8c5a62ec3c02258786b08b4efa96600369a1b5ff12be942102222690065fd15b8d5b578627b4ce873c06e5e9876803,
0x78971cc26bc02259c83b04b85c7309af0089637578a1665aebcae94e95de2d3ff2470737bdd987f82d9b5365ad689c2e399e43934ccb0c6b89e0112c8143b5178e385d42e9d8dba471d17517c748eb11e93198c8c8f9ea7fc02c26ae3c0225918b4c5853ff82c80d3966d4d96b5a2e6134ccb0f008966a2d6c70ba85d,
0x640757595d7975880d174b0f5a7f8143a69ffc87facf59c3276c8c3db727ea6419ab7ab79723e865465b65765216da963702e7daa672411ae02f18c64d296a7fe25c134cc8c5a62ec3c02258786b0b34ffe2cc006d33fe0e986d1808092be942102222690065fd15b8d13f775a545db794f36de702be793c0e9f87b070,
0x41c7dd5ba270dd238023745c9de3a476d3fd88f498cc64647c9d3fe0161357118b3c3533ac241bea6d4a4afa51ba10f8046e490b6cd3ff87b3b2e46b652cc0053b232b868659200ab2d8ed153ac3d308117c298bb4d0daff844d200cbfa2b71a960d3fcd6d878044b291feda780584d5c78044b1ee7a03839561ea03,
0x19640a1d1c3ce74f2572f00b09ab8f008961a0e0d096e80d171b0f7a7f681da8f56f597593597feb36a6c00b805b44e1c4b8c6b984d0d6d878044b10e48e4a28143b907c0970b8e6135e0112c4a7fab3fd3aecc7ecebd8cfbfdc6166be10be3d835e323602e98b769e469e249c153fc139c6415c0a1cf8cb1a71271871,
0x405596c768a9d61e4afa5bd5874c2f6d338d65bd2cccd308530c368117c3584f0cf777ea6dd8c040400ffe7fda5311349c4b8268065fd15b8d33231698bb0f008967d3fcd6d878044b1ee62493f42cf99351699a9929987efdf5efa78722833fe564ade5b02270a7045a394393710a212436d34181898d0b09ab8f008,
0xd0524b4d014e9521a2a0a12870b0304cfecc8c5a62e2b5435878044b31a269ee7a03839561ea0390195d620345c6c3fc87facf5bab79723e05cfb08d71934a519fe93198c8c8f9c67f8143ae9fc8e50e46b4a2bed9d9f506e193b20e76faf230f6ab9fa99061c265b2a2e02dc32a32a717396ed95d96f46d4b1baa6724,
0x63b658417ba8698911447d548b5303b3ceda4c829b2824693e8178669d3f4b8d486962ed712348420641782b71b2b7533fd4690d1db2cf7522834c485ace923eaa7b1fda871c142b45f04a914415598c829b2824693e8178669d3f4a1b293c0231a26a4347690551a59a83cbd53835aab156d0a42e08e7444a7a8f21e,
0x1b8f00890d1db2c6b5f9aefdd54830046584584d5c78044b31afe9c2c82ca4e731478bcb3310f683bd1cc2c72658c74672c502808023748e3ccf96c0add13988a48bd0ac39c2f0ac2e1c1168e50c66c6e3c3828568be095246da8c8306342c26ae3c022591dabb5c48d21081905e10b1b2b74c101d49ccfeccff8d486,
0x700e5048d27d02f0cd2ee3f1d3f4a25c3e0d9498d546963b1fc3561cc26bc022587ebfd6ae972d4703c7b3d67f97cacfff9271790f227f17bcc328d28b221265752e9b471d640bb89042a82802846cd0365213e52d62dd6dd009ab776684d7152f948105d24a034de1fa34211a8283a1c6c2c4c0c744b3fa0c18d0b09a,
0x3abad705144742b67f41831ae60b09ab8f00890d1db2c20b8eb380c9b17c2fb9925e3e0112cc689a061f6a1ffc02df9af34e63f3f15e1786414dc531560640e14052d1a954ca091a4fa05e19a74fd286ca4099fc72f871f7afd9fd06342c26ae3c022434b176b891a4210320bc15b8d95b9d9fea34b29d4206cc298af,
0x6308e0a15a2f8254aa320c18d0b09ab8f00896476bdb7b7eb46f849395354126602009517353cf8967693f71637855e3287cda6a35d5ed52d5dbde131ee865845d87946221a52fb2363012d1a683b4611921f06ca4d6d09ab742697ca4082e92501a6f0fd072423505074d03b0b13031d11cfe270856c3ffd1fa1c142,
0x18d10d1c8efa8f875c3bdb941423668bf2e427ca5ac5badba0c998d4e1fecd09ae2a20ba4103d4b45414152df8e162606220069daff42f9257d20bc3345d4731a53a7e94365260b0c6b982c26ae3c022434769045a00f539fe58043f68445367fa439cff1f3739a0c18d0b09ab8f00896476ce27857aebfc394319b1876,
0x1259bc2812d1b9b7630c90fb6f06a8ed1844e10832c227e9d878e0a1196db0fd5d6b828a23a122447d54973fdd4d14da7a19e79222b9cbe2daeefc9aec5fab2d754c8e2b899b5a9aba7ead3454fbd7c8cb40e7db67f367a590d9e794257f057c057d6e727f17a518313e213d813e4c6f8fe61910d35b528b1c96d1c8,
0x257d95ada66a64a651fb0fd07efdf5efa08bf859eaceab6abeac7cec161836146dd9ee4620cd83fa3058c8b2319685a3fed499b7b6e92cd084cf5f2c368117c2784c0801418188e18d730584d5c78044868ed96338693dc894c4b2c3f3d27aaf4a53bc3100357a9081905e10b1b2b74c1c68584d5c78044b35d3dc37,
0x270b1303111f42f90bc3345d4bd53835aab1563a7e94e7444417131ae60b09ab80d94998b9a1eccf61f61e01121a3b658a53bc311f4ee7f3dc2e48a55ee0357aa7a210320d9eacd5bd65d66d64d65ffbb39567e23ae7fc6b982c26ae3c0203652662e43476cb2393c744e1fb3a80e957bf0c87bb02e9e1b2cb2e77d351,
0x10c95661c3f31721a591daa8dd8e68e6574841846af29c31f08cb0926025a30bb890c90f85530931506c4e1091f0721b817b59dd0f72d32e7e675d2f56bbe75aa67025425aed717937e67956c9d66f48124fe2f52205dcc360a516f12ba974da38eb20215414016684f94b42358b75b743b3426b8a882e9034b454145e1,
0x63b596649b63012d1a4f024079a2a0a0e16062202f0cd461eb4b8d0b09ab8f00890d2c529de188fa0f3f908192acc387cd0f667b0fb0c68584d5c7804662e43476cb3ed756359239439facf5801700b28880d3966d4db9723ebecd102e7d98f7f6c3c984cf564c08be13c2e1c4b8c6b984d06ca4667b0fb0f008a06c84,
0x15a352a9948a091a44161cc1613571e011f40bc334e9fa52083652662e434b02478edc683bb19bb216ade61a3f9f8308f36a1c7050ad17c12361cfe8db83982c26ae238788ff5026b43ec3c022830c5648a17954af1a9e9972ef069f85a7f86414d94fa7155dae2f23e4246902f0cd3a7e9482c683652662e434b0247,
0x6d65d67d65ab756805df663c98408be1c6b984d38587f633c7843652662e43048f1da9c3ee3c022594ea0d221ee6bc3b0bcfff40bc334e9fa520b1a1613571e0101b29331721a591c3c2478eda21851444c14befa17dacbe23059fe79fffc02df9af34e63f3f15e179418c83108ff50a6b2026b43f8a62ac0c81c280a,
0xa2ce4b096e2cc597a70b2164f9dfce46242ad66122c8c6c9a2eb9d33aa748ea1d2be349ee5a363ad9f7c1e2d28d129b0fc9ebc1cb40e5cbf585d8ae28b973ae6620e2681840a1d1c3e10b34ffe2cc006d33fea4d7cb35a1533ca5434156e93028dbd19b7b86d166047dd5ad5a0b9f6c3d593a06c840c956635a00b359,
0x1045fc2d22611388986ad84f9ffaa6238730584d5c78044b21c2becad6d335325328fd87e83f7efaf7d045fc2cf56755b55882c26ae3c3aa089629278a50cff58dbf0c87bb34fbc42e1945c16d5c7418e5923dc92cd61888bbb88b8b71ad9d1fcc54751e7fce66953ffee9da21380ec63bc7f62e3f3c5441b6017234a7b,
0x487bb02e9e1b2e77dbe7f8f9d82f2310622c8c65a168cd27b93dc2e44a62522957becede7f361e35bd5a8dbb3dbed35a0b9f6e8c16363dfda9361e6dedba4b34214c267af96b270da045f09e1302005060b0c6b982c26ae3c0203652503642064ab34e1e123e62e434b23b61c2becad6d335325328fd87e83f7efaf7d,
0xab20c7de00c7de125bde35078d666556832e83c1a86988f111f9ef96f938581888af90197f0bac568e8c0f8c90bc2163c373fcc1b83b07f9fc9ac6ae1c2c3c0aaca92a8a82af29cab28cad282258a53bc311f47e7f01abd4840c95669c3c247cc5c868edc68584d5c78044b1f129d24ed58958ce77b3a963162d0afc3,
0x12c9c0d119dcd7d6e046f0c619b27325034063735c06110e25dddb9b70c4b104d17bf0005922890548ca727275132dc87c1a791f212b7c5a646d158f1acf750d312228553085a3ccf0eea23461ba0e0a10ca39828a11cabce1e3cc948d4b1a50f618001e15845312e1f41427084303b4bc75efab005bd59fcdeac7e6f,
0x3a788a154c2168f30726b9127ffbc9112340bdad03185fdb663b39217690bf895be0f8de278b41a35028ed882a70bd56288ff5026d8af0acd65ad79dc2aacab4aae4ea5a0d5c741b78d45b9349ee44adf168f0bf7edb31d9ab1e3b6bc4b46ef58ba805cab6e8328e60a2888658443800c65baba24784d02ffa92e4d86,
0x4abce1e3cc948d4b1882ac8ce801ce2e34d5280678a210eca453b224aad2050c0d9479bdc29107aa341ae40d20c346635d81641c68e77ac519cd52aef78a9430006c4f6190905c256f8b46c9fb8df8ab8862a7814ff1dc56f1a8f14d1b1bba0ed11d5c423e110804d898e888e17f11fea04db177f4a6563c6b3dd434,
0x78e409d05cae6d98ece4802f62c45ff62650f6121000032425b27ee37e2ae218bfe3b8a0b95646727814801ce2e34d5280678ade350421d94884adf1693b224aad2050c0d9479bdc29107aa341ae40d20c346635d81641c68e77ac519cd52aef78a78a68d8647e3b2e1fbba88d186e838284328e60a157136c19813a0b,
0x1a019e2aa6e75b48c332e48c700d0947c1a0843b291095be2d27644955a40a181b28f37b85220f546835c81a41868cc6bb02c838d1cef58a339aa55def14892d93f71bf15710c54f029fe3b8ade351e29a360c67d62c2cf4dc6ee1b9c4a87b2d94cab8c162198364fdc6fc55c43153c0a7f8ee2b78d4a69e0d898dc2a,
0x18000ab556ae1e5daed8824f0298d3546f1a8199721f068256f8b456902b37b8520d7204c6bb033bd62977bc53c1b1594d7ba915eddc5a3cc1c86ee6cd93f71bf15710c5ff1dc56f1a8ab23393c0a3c5346c63ec6a58d50beae82b870508651cda2fe4da1e605620e1d0b620837448f099b164018ab233a00738b8d354,
0x10d9485c3f23680c324e532ae0f09164d9887879815883b70f6d98ece4862fe892a2ff0cd48ce59074834418c0e764421d9463806a9b9d7403801aacad69097aee45755d30aecba043b64d024ebbe75ff8df8800cfc57fb3fdf715712f54e552c68c347aa3651892a440b80950959fa91b48cf17716716246338314e710,
0x22a9842d1e60e4d722483af43e4889106a1aa05ed6b92b6cc76724b17f1e1e23fd5dc3c4adf07c6f13c2ed5a0d1a81476c413c2b3593558ed1843c245d47b974ac58e0a10ca39817e9ee145110d685fc3800c7eb57448f09b03446771b164438862b2453c8f9646d0183c3c47fabb87976bb6209e358ac417f771b1644,
0x3695558db2bb50813a0bd89943d864267878919c5aac8cedad291d48c30421d95ac9102e071047bb9a0c042000ae1e8498c26c4340d013a223247dfd29b58ac78daeca29653c8c56ec4fa6678201c2ae390e85b4ae0261b1041bae879acdcb648b7a05c210eca44ac366b00a639a6eafc469b6187933c7ba869a788a,
0x1c0add13948ac39c2f0ac2e1c1168e50c6055c732bb6243c245b10e8218a470108002a538620f7e497c52aa2abcaacabe2fee2ff6d9db1045030d0704f3cf3bd809d111923efe94cf0837e18bb6c90a062a1619db03b6b0e29721002f73b4d8f6dc5ee59a31d19919c7202008a7742b0e70bc2b09439f0a6831b842ae39,
0x1dec04e888c91f7f4a678baae4f062edb24324e1e4bb72995728136fcd08f70cbeaa9f878742d8820dd65d909449522f5d9e1eab2210eca5d604a24467062ed6838d0b488176c8e716523ddcd6dba0c08498c26c4340d013a223247dfd0cde1f5c3c8294c42000be1fac563c63b7a39b6774672c502808023748e3ccf96,
0xb78d405c256f8b42a1f2368ab23393c0a400e7171a6a88c700d0947c1a4ec892ab4814303651e6f70a78a68d8d5319473132d9050ab846061e4d9e1bba0ed11d5c42388ff564bfe110804d898e888c91f7f4a6566b1e0f0782137be2955155e5565501ff87c4bff90ef87db676c41140c542c341c1191f384d8279e79,
0x2c838d1cef58a339aa55def150c522543e46d30108001125a5fd6b010f55bceb4253f1891aff69c2ad1117a39c0039c5c69aa20482e12b7c5a1d740947c1a4ff46766f70a2ed76c41576b64d5c6fc7dc43153c0a7f8ee2b78d4a69e0d8ac017f05f4175180a6b9f297fd89943d8484001212d93571bf1f710c5ff1dc5,
0xa049d77cebff1bf10019f8aff67fbee2ae25ea9caac55817012a12ee2ce2c48c670629ce88abb4bb5db1049e0531a6a8de3507c1a095be2d337b851b158f152fe2b92070a025fc0ac41db87c84d975ebaab3003a019e2aa6e75b48c332e48c700d2ebd91f34f94e7644955a40a181b28d107aa341ae40d20c346635d81,
0x18c351741c14219473051423b2e1220d4343e0d2830c5648a564b6e8ca721c9edce4ea1e4aee4cb72fc938bc8f9514e72d648052a57953f3011a9fe50f5503b5342b9eae04ea58573f781ba91152fc10618a44a3113236806e865883652170f11fea691cbb5db1049054aedc042000563c6b1b33812d1b97562fa5fc087,
0x473051447980bde24723eaa46af29f2dc19812d1ab1632ff0cba93a9da91a94a9a2928c39359206e86a0c22ac2b42bfcabcb9ca44edcdb9621883652170f21000576976bb620ac914482a46539393a991b4ac900a7e6021eaa073d5c0e7ef025f82088ff5348ef0acd660bfe5691f553cc060b3b81d0d80acc6fb1876,
0x1d63c22678ed185207a802b107ba1261c142194730ba923942f2b53c0a378d41223e0d248895be2d29750618ac914037432c49054ac96dd194e4393db9c9d43c95dc996e5f9271791f228c44c8da514e72d648052a57953f3011a9fe50f5503b5342b9eae04ea58573f781ba91152fc105e159ac77511a30dd07050865,
0x176c41278146f1a83e0d04adf16823fd4d23808f78566b1a538ba923f968726b80986c89253df2f4cbfa91865d49d4ed48d4a54d149461c9ac903743506115615a15fe55e5ce52276e6dcb10c58084001648a24152329c9c9d4c8da5648053f3010f55039eae073f7812fc1070169e052416199725058f834dd965cac,
0xd149461c9ac903743506115615a15fe55e5ce52276e6dcb10c404b460d94958b087b5b9cbf808f11fea691cbf67ecf50f54fd59640f8e48c922c85da107c0b81502c0500ed069d49c8a914418084000ed882aed36534acd63c7ba869a788a154c2168f30726b91241d8bee3b3926cbfd2e9222441a86988f11aed2ed,
0x3695558dbf43f50813a0bd89943d8642618a45566787e50e2238843b2244676d6838e23a440ba716523ddcd0602100021262a16309b0f99e90d035a5bbd809d0503110b8bdfd29abb758ac7807321750b0e003424824bfa3f5bebe25e254e417beaeb5c65b12391f553695558dbe5b485488be864beba93a9da91a94a9,
0x271a057629e31546a3f98bf5ad1b1d66581ca56858684a072b8c6411f0001b29ad6613f8c4ab0cd3e30e42f72ffb5b1e19674cd130ffa33b580531cf3475f88d36c30f26780702d3d2df34fd34f534f8c390bc78659d3344c3fe8ce4059b29ad63db717b9668c74664671c8080229dd0ac39c2f0ac25014d06370f3e,
0xc42e2f7f4a6aed78d62b0d8f8039beceb6695a50395dbaa3aa9ab1aa633b75647d91fda7419e5fc6477ccf436d06a1ae22c46d2fd9e38e128076812d180f20c60b36302550b049a4f341c6021000146eded7c821e076d6889093184d892748fa5bbd809d0503110b8bdfd29abb4d8f0acd63d1f940f7fb2b9314c6689,
0x1626d467752753f93dc5f38bf3297ecfc88bf2336b538047bb0cf334f2739686cb6ef4686f158d7883315bb13e99a46624aa11e6e30b95292565a0d6e0ed959656bdd857f500ed28ddbdaf98c36d821e2c03b6b20c042000424c61361f33d388b118681a8880968c07b6302550b049a4f493a47d2ddec04e828186838,
0x1c13f0f8716523ddcd093184d88681aca1c447d2ddec04e82818885c5efe94d5dbac782bee8afe076d603f70e2bf926d8c04b4693c0901e92748f50b0d071a5bbd809d0503110b8bdfd29abb622563c1017838e23a44256f83e113722f0a5093184d87ccf492748fa5bbd809d0503110b8bdfd29abb558f0429e1ed937,
0xaeaf6a96aede0d592742c0556df5f061620342c58830310840008498a858c26c341c696ef60274140c442e2f7f4a6aed88b047bc1b158b3dc95fe7161b290847e96ef60274140c442e2f7f4a6aedd63c56a7102170f844deeb117852b84936c6025a349e0480f542c341c650e223e96ef60274140c442e2f7f4a6aed78,
0x8843b32129758742d809467062a440bb6464106e9c5948f7735b6e8921b292194afe423f287111d95ff047e02100021262a16309b1a5bbd809d0503110b8bdfd29abb5e3a871b16b12eac72ad2fd171ed0ed7133658267c65c66c65cb20493847784a8b68d50b483b40fdc38c28c49b63012d1b9b7b7b93c0901ebd5,
0x1325e5cd5bd5a5d29d3ed32d3f52206808c0404008c23f90108000d94d2b358f09f1c55fc0b769ba2810aaff808400005636139e53f242d52004d210001e770dde67cfdf81be0210000158d84e5bbbab81da2242388ff572bfe110804d898e8885c5efe94cacd63c4b0e0d69f70dce24a6061ea4423dc2fc3debaab365d,
0x3b0b13031d111645060210001471d8065fd9e508f563c6d7651418cf22da4ab315bb13e998983e192584b0d66d6175bc67b6a0380ec33c16f2832818a8586838016e9521299e1471da847bc20179590f1921d9872185fbf04afa1f58920ebbcce6e256d9d57f04d03f3665b09c8158d81cc47f75cd14d6de0e2b8a21ad,
0x57f679423f58f0acf97f2d007a2a4628a230a2b2632cdaeafe1b887706962fc10b46ca8980e9c49c71c51c63d038d50fa9d4c3d2cd6c9d6dcdee1d2280802031c47e26f61554074fcf917852a04dab8718694d4926d8c04b468600ac9e0480f01ba1a4877f2cf4b6d5fc05ba5dec90393e668c254210a00894d02f438,
0xeb33e382225bd3afe604321315316e05ee4e5f708f0261b376a3aa0f7ce5d3e7408643a9bc23c0986cc9055c72b581c741e0d45a852d56b76976bb6209972b0d94d6b245fc29aa9e0c2ea48eb106ca40874f341142a9842d1e60e52979b376a415018f03f3c22136262202f311fef17f3eb3f670e53bdc47fabd5fc06,
0x45d491c18df6f95a042cbf8b3991aff83635d49d4ed48d4a54d149463c91c9ac9a0c06e860800fb17c18768c222ac2b42bfcabcb9ca445dddb9b70c4b15406ca4ba0e0a1042c2be328e60d7f122cb81a869bb6c914482a46539393a8996e43e0d32369592014fcc043d540e7ab81cfde04bf04106176bb6209586c78,
0x7ed459cc2d7f97c800968d752753b52352953452518f24726b268301ba182003ec5f06115615a15fe55e5ce5222eeedcdb8625883652562c21ed6f9afe0c2fd9fb3d43d53f56590993923248b2176841f02e0540b01403b4dcba93915228ddaed88278561b08d39268505114a4cb644d846fc7f08d35fd1b043c34a7,
0x3bc39a27ea27846c2d70daba7d138af62d27ca5ba111877bb3d333fdc0f39286358bf32c9e0480f062eda08ff0f92140c542c341c4e0f2418742d80986cc9055c72b5a60642f6b81c741e0d45a852d56b2e7cd8442011e9b131d1115afeddbbfa532b0d94d6b1e1dd4468c3741c1421947305144624723eaa46af29f2d,
0x365b323f44d4494cab89b0f8940c542c6f6070d168498c26c013a22006f99efe94d4e0d66ed2f4738ab55688999b8bd62b1e0d94d1e0f0426f7c52aa2abcaacaadaff6d9db45c90450304f3cf3bd809d062b76015787c3a00df90f227d3312565b84d88f557c03477bea385c693c400df33666e2dbb77f4a67836535ac,
0x5bb4bd1ce2ad55a22666e2e75fcd41d7f78566b0d94d3dcd9c7167d385dbcf18130dafe604321d71f4a98a9acfbe6210ec817f83f6b7d67245229c5948f7731f15ad8192c81e1c9e3272223c1c345a126309b004e88801be67bfa53538359bb4bd1ce2ad55a22666e2cd8acd63c534345e4835794e96f6bf80abc3c92,
0x176d17241140c13cf3cef602744400df33666e2dbb77f4a67836535acdaecf228a0c662b7627d3316d43d24bf07f30c4adf25163e11379742b1c8b8298c1ea0a315e11ac5aae9f449f296e82fc8d5fb83bd879c900ac9e0480f062eda08ff0f92140c542c341c0e5a0592070d168498c26c013a22006f99efe94d4e0d6,
0x2ce3f62efa3e7e9d938694c1e04321315811f5366a493012d1a45b80ac9e03d24bd7fd2d3d7f111eb5992070d17bd87268c2210a009a04e3626063a0bd53835aab1568839d1100df33666e2f7f4a66ed78565346cd62cf708975fe71604e88801be66ccdc5b76efe94dac7836534783c109bdf14aa8aaf2ab2aeebfdb6,
0xab1e27b3e261ba6f12403f2cc7810ca0380b74a4647ca4346112871b110fafe032fe28e3b67814dcb7c16f223dbb5e0d9a838158d917789f91cfd67ac33dc50fe0ecda9b402e6b4016510d6f2e6adead141ffe6b5a0b3305974a74fb4cb4934fd4881a0230101002ff8611fd29addb9e488f363c2b29ad6638f83aa9c7,
0x14199256fb608c1ca92a8a82af29cab28cad2bf5fda08a168f30726b97261571ca2483b17dc2948474f02890546f1a90d035245d08911f068246937f4a6a5c04c3665d6c78566b08077edddbdb224f16c41b290213e5b7d0994a683504a0e414831064a12903431fbae13092fa4151bc6a646d048d26fe94d7cdd7276c,
0x103f70f4cf83d64dc5fb0f01144c3b4611771252ec550f9c19f96c32ce73e7a86d438a1f10fee7bb15caa0fdb2e0edf3b881bd054a68350520c419284a76d6d8893159ee15ab1f98f797f73c43b8195b17b15922890548ca72727532369592014fcc043d540e7ab81cfde04bf04121000032d83c7e2a87c8400bda4cb83,
0x1e5ae9d3bcb335ea8d0cc16d2ca5a8b116f0501c83a077768953b0d20e5c69917052151bcbf6095f153d1751c7c24ae6858686df56cd2b43c40dfc1de0dc87643321e90d486ef324312182289831b3994f6ca68f29e93c094920dfc19e47cb23699fbc097e083a06042000b621bf8bd4fd039becfc2500edc620c042000,
0x62890546f1a8e4ea646d20008681a922e84488f83412349bfa5332ea5cf0acb66b068bc906a58c02b98e6345d2a90c7eebcb741100c0e956eaec20f5450cdd906946fe0ceed6f1a90000911f0694bad8ac78d65ab7355b667e743ade3810c870dff3e7a863730e0f17998cebd79831d2a7eccf2da87b68da5e73d4e1b,
0xb50488f8344f0285781a756676bc1b3596c17eddc0f088d8b0d9483b46108479723680ceed71af449c2018a847aa2a4265ba33765ffdc347e5ff15717918bad5314da9377583adfeda233ad1ad59c8ce18835bcdee9dd9b9066b7adf7c6ec1182556549545415794e55946569401b1bfd45d0651cc06fe04c364f02964,
0x13c1f42501640b1058665caa2e8328e6285c917434b9bc6a27814682285a3cd95bcc1223e0d019ddaf058b566b2d86ca7df942183a3abb9673dd8ae5507ed889313c43b8195b17b15922890548ca727275323688301680b205c82c416199725058b0840000ceed0a8de4c47954483f447d45d0651cc50be64917434b9bc,
0x7c8f9646d0bf041d030418301680b205c82c416199725058b084000d0450b479b2b419dda55120fd11f517419473142f99245d0d2e6f1a82447c1a278142bc0d3d88f362b33b5e3596c591f685b7adcb14dd9b613e5b52ceb3d2b81d266c40d2b42c3421e06367329ed94c9e04a4826ff000602e416a0b5d9dd9701b2e,
0x268a2a243dd98e3eaef54730e44f754756b55356355866867064cfa832a7d81993e8d21c303184efe88276f44a4f8ebc777475e660ba0a16122c3c1da30ebcc3cd5e6fdb5244948bb9119726c3164e06b39cf9eec373e832b9541c26f6c443897776e6dc314c5679e2b8b770ee0656c5ec5648a24152329c9c9d44cb72,
0x12ab2a4aa2a0abca72aca32b4a537f68a822ae82d1e619473656942f99c6ff4b848c9106a1a623c45d0a7814b245120a8de351c9d41f068246937f4a6b63c2b35975586367329ed94c9e04a4926ff623c19ddb517419473142e48ba1a5cde3513c0a341142d1e6cade60911f068f0acd65b032bca88bd5fd8f50e3423,
0xd414836c67540d021be0c3176d311e8f38f24f34f2cf3cf22f32f238af643d24711fddb6cb3ae376976f830c5db4c47d45d0651cc1445293697943d24eedb63c6e763cc9489cbda50dbe771037a0a94d06a0a4188325094edadb111b17b1241532369000033bb6d901de9338620d6f2494eecdc8335bd6fbe37608c1,
0x16ca8fb511f286ce7887f73dd86e5507ed8e5731bb83da2e954f41529a0c419284a76d6d889316f2fee78ae20656c5ec5648a24152329cbc8f9646d2b24029f98090800019ddaf00358f54507344466eca9a7973040247a1093428996cacdfc715ed2f22f3cf2cf34f24f38f28f287a48e23dbc6a033bb5e1596c67540d,
0x224de88d89b51999cb20d18e01e38e590279afe9af989a9b70bc26cacb2b4faebaa169044f43f181db4e286d62c8cc7bdac07ee17eca79a08a168f37b76a2439a22e4a8424d0a265b2eec237729a41ca352c622e0a6634495421c6b57f707b47c1a646d277ac52ef78a4180840000c563c5b08d385114a49a144d899,
0x198acf3c5716ee1dc0cad8bd8ac914482a46539393a8996e5e47cb23685f82090800019ddaf01dd8cdd90b479834c48394a51543e79b3c0fcf08841ea8a24d0a19bb2265b2a69e5cc4676d8b7f979179e79679a79279c7947903c878cdfe4816fe2e7380cda36737f6f1a851050c0ed20ceed563c5b3466075e97602b,
0x16a98ca398996c8288a511a30936d79879a48f1a96307848bf706487c58bfcfdb09cbd9dc88d81ace73e7bb0dcfa0cae55063db09ba0a94d0620c94253b6b6c4438862]

def sa3 : List ℕ := [
0x10b03c125b78685e00016028081d02e354be148fb5c1100790a43ccc19c983343b000a200411084101c42c0603c2384902c2e114d52f8fb5c0774401e4290f330676dd18000060041102821040710b03c03449020740b8d52f8523ed704401e4290f3306718c00018160640e00c070440a01400018010644b0380304409,
0x1064ab0380005006004192ac0e00c0005006004192ac0e00c1000073084101c42e1790518c000580a0602302c1e0202b1706716d0f0ec000500600419038110283e18821040710b01d0600d000160282c2c400004110281808c0d095f4601692840b000060041102821040710b0180f023034257d1805a48e1240000411,
0x1030210b02a0000102c0a0302c0942a1142b1486d1dc8713051034000040b0280c0b0250a8450ac521b47721c4c1440d020000180106497070030400a03005000060041925c4b07003024000181912c1d00c070c400018010649712c1c01c09044100000609c1925c1c01c090445d1c4050b0080dc766a02a0001401801,
0x121874000a502c7e0782b1486d1dc451d3020000102c0a08c7e0782b1486d1dc451080d020001100600419070070400a2cc1101400018190745d30421000060041925c4b07003030000580b02825060230ec8e16c770f41e0000102c0c0343b0b84c3b00025c1c35c9e3007d2b9043205f8f0000180106497070101c40a,
0x10180102c101c40a044210b0231f81e0ac521b4771143c09408000a2040710842e17a9f000a502c7e0782b1486d1dc451d0df000060041c04071028110842c08cf40f08e108000581c3d0421242e178000180102c101c4110842c1f81e0ac521b4771143c10886000060040b04071044210b07e0782b1486d1dc450f049,
0x100c4b0400001819038710842a000060540e00c090000605403098000181500c0912c070006c054030244b01c100001413c0100006004130e00e00c000504f0041900006004190740b0a40d0242a00006004190740b0a40d0240c0001602c0d18d181486d0ec450b87e330be0785c4402b0004401801064af25c1c00c00,
0x101c0905c7120c7d0d430118100001c05808060230b87e148cc2f81e0ac5c19c3b354742f400018190700905c7120c7d0d430040210203c08c1e0ac5c19c3b108002964302c230b87e148cc2f81e0ac5c19c3b114421b4771d0000504f038000504f03803000060540e01c0a05c350c010000060540e00c4b000060540e,
0x1000a502c3d1142b1486d1dc1e1d1010006d02d100202b1483d0582e0607419c1e1703b028d52f8000281602c180f42b1486d0201e0b85c440670ec743550f2f8001cc15028101c40b0842c0308e0202e1711019c3b124ed00092054190701025c790a88f0a0d40001413c0a1c41603c2105c000504f00c09000060541c,
0x118c420245208c3a1d02b0b8771141e1246d0001413c090a8000541c0580d18d18108521b42e5561b1f81e3d0000504f00c000504f00c10000150700a0580f08cf40001413c0a04071084790a8001cc530540a0407103c0b0842c0a80c060450ac521b477238080000a0580b0603d1142b1486d1dc080785c440670ec74,
0x12a8100001b00c0e0042a03c07244e1310ad028180208f000030381301c380001413c00054110dca1000a502c6d1d02b078525b8000504f0240024819070160200d18ccd460420242325cd7278c01f4ae410c80e8d40001c058080346346042024230e82b350803d41e0001c0582e330be3546735080621d00001602c08,
0x1038010a8070001b00c010a807244e1310ad14c8f0001b00c0e0042a03c07244e1310f82b40a060a264991564080001b00c2a01c91384c43e0ad561284c12350526491484ec780dc001182a01d284c123505245213b0dc100001b00c0e0042a01c91384c43e0ad01455561284c123505261080001d284c123505245213b,
0x10300f0283a1243d7d1805a4080001b0387101413108000500e0042301c1003005074090001400c0e0042a000160a80f02c0a0608e0441a094080001602c0a0608e0201e0ac451b45c440671d0f01483b00001044371641a710a1000010441a42ca4000033183f1d8c40e00005003038b50c83e1883f190c40240005003,
0x11710f4403b0001602c1e238080ac420b874afc0006c030380108c0f0fc310148f02870138180001b038130142e3605e13000050030380101c10000a508c0b0602e1481e1d0459f00006c0106400050030380101c8f02400050030043f23c31014d804cd639032089163742c074530001400c0e0040723c100001600423,
0x10380108c0b0140a078080ac5b354671d05c0f50f3c0520b0d80f0490ec0006c0e09c1302c1d0c4051040a0784e48d414c158545b05213b0202b0b8741481a0001b0380108c0f0140a1c04e0e88e2510c10800058230280830c0006c0e0042303c050283a2390c108d80f02c1242e0001608c0b0281e0202b16c2e35467,
0x10782b1d06d404002940b1481e1d06d4780006c0e04c051c5180004b00c070c491311af0001b00c160042302c070c455020181f852330be0782b170673c074068d80001b00c0e004070c4551080006c0301c317c000050030380101c8f0001b0380108c0b0140a07870020940ac5b354671d05c0f50f3c0520b0d80001b,
0x108c190001b038071c4420a80005003038010001b00c13098312f400050030380104000050030380104018000160042302c082741a0dc110607e148cc2f81e0ac5c19cd51d04c42c3b0001b00c0e004c9099060001400c0e004070001400c0e00407024000580108c0b0602e148cc2f81e0ac5c19cf01d098000a502c52,
0x102c081f852330be0782b170670edec0001400c0e01c1d244ad2582202c3b0680005003038071082a0001400c0e01c100001400c0e01c100600006c030381503c070401808c090001603c1809423024980b00b0001400c0e01c100602a0001603c180942a0f00a45c0b0001b00c0e0540f01c10060420001b0381503c18,
0x102c0006c0301c318340012c0301c3122dad0004b00c070c48b6b80006c0301c317c40006c0301c31838000d00301c310148b76400050030380708c18250912b4090880b0f0d80003400c3f0c40522dbd000940b03c030d80001400c0e01c420600902c370001508c0b0b83b0b03727049030333b40006c0e0142306013,
0x10001509c490b00c40ce7274d3280e80cc9c0000f0941505823060000540f0942305818024000581503c2508c180240b0001400c0e01c2a000030fc3174c91384c4484f82b5263bc000500303807108000581503c4208c3a0288e1240b0001400c0e01c420600006c03058070c423060ad360b10001400c0e01c4206009,
0x10001400c0e0001403815098220400005015088f10001b00c15098d40001400c0e01c0006c03038151040f01c3109423485d30288e250912b5584914148d7c7b52602c0006c03038150fc310142304d2174c0a0783d244ad5f1ed4980b0202b1d05c19c3b3c0523e0d81242c1a80009c490b00c40ce7274d3280153a033,
0x1088420001400c070880c0001608c0c078520940a2617245c3a0200006c03004070d8000501c08810014000500301c2a0001400c3f0a86a01431028220001602c2a0940a0603c1f81e0ac521b4771148e020000501c0a8710140a06022030000501c0883700014070070a9244a0050400006c13200050410b0001407040,
0x10001408800050220cc00050f40ec00051980ec2e000140880c0001403800050030001400c070001400c070880006c132000102c230143c0442c1f81e0ac521b477114251c5f460169028080001b04c80014710b85e42c000041602c230782b1486d1dc45095805a40a0600006c13200010143c0442c5c5640001400c07,
0x12a86e14c00038030880c004d03600000c0c094012a8d814c0001d242a8100000e00c0c1080000c1512c460d06c14c100000e00c42054070c400039990542f0000e00c0c10801000072a93049010000030301b0980000c0c0045301caa28400880008802f000060006b0009a00014000147a8000503b148000503b1482e,
0x10000e00c0c0040a02c3b034080b81e2b4910000e00c0c0040a02c3b034080b81e2b4911e4000881d0c8303180003803030010280b0ec0d020a700016030250040a02c3b034082382c130980b80000c0c094012a8530000e03025004070140a040000380c0940101d240281003c2a0000e00c22030013400000c2500407,
0x102c5e03c2e0000e00c22030010c80b1780d00016030250040a02c5e034080000e00c22030011000b0ec00038030880c0044002c3b0b800038250040a02c3b03c2e29c00038030880c0044003c522b491360300000e00c22030010c80b0ec0d0000e00c22030010c80b0ec0d020000300101c053619d0000c0040736163,
0x100c1506c07034050000301c4b0d005384c40c5245446e2a9484ed2824400491511b8aa5213b4a13015400038030880c0240000c1b01c311b8aa2f400089cd0742f0000e00c22030010000e00c22030012a80000c0712c34014e131124544315213b4a0aa068f824523504ad0000e00c22030011000b0000e00c0c0040a,
0x1044010740a03c250c46e0600005811004070140a03c71094100000e00c220040703400038030881b01c052580000c1106c07014aa2440003803004070c4420000e00c220300000c250540712c460d06c0d8000881d1bd630000e00c250541b01c0a02c0524400038030941506c070280b014910600000c1506c0703400,
0x10880c000010880c458dd0c89e358e41f4620c000004222d4c00c89e25cd73800000c0101c220307900001030490000300407030aa000380000e0000e00c00038030040000c910341b0041101c00038030040c0000e00c220000e00c2201c00038220542f0000e00c2200400038030880101c0000ce1310910c48f0000e,
0x1004070880006c1129c0000c0101c2224430000010442c0603c1b4521dc45028080ac1e170670f61b0001603c184308600001014110b00f1c4182003c1dc454300a1244208c0000c0101c22244a802400004050881104000004220441a00001014220441012800004220444a124300000101422044100b0400000300407,
0x10ac521b4770b0806c6858b00a238f5124000541b03c71014180b0803d4490dc86000150300f1c405060450ac521b4770b0806c6858b00a124420200000c070880c014910c0000880c0c02c1000000c070881b014910c01a0000301c1b014180c01a0d4090002206c3017c0006c5f2a0000302f0000300400004d400003,
0x18380083400830007c000764006f4006bc006b8006b4009b40000c0000c1b0000301c0000c070140000c070880000c07088910000301c22244400000301c22244400240000c070881a000150882f0000301c220300000c070880c0140000c070880c014910001503c181142b1486d0288e09408000150300f1c40506045,
0x13b00041800380003b4002e400178003cc001080017c00740007a80003c000600008c00028001e00023c001c0002f4001e4003a40060400394001340050c0022400378002ac00694006800055c001e80087c0024c00800002bc0013c0021800350000bc0010c002a800040002c400ad800ac80001c0005400360007c400,
0x10000071c000d4007700029c005d8000300063000128005a8001f000954001d4004b4003d0005a00014c00324000780053c008180058400]

def sb3 : List ℕ := [
0x7a86d438a1f10fee7bb15caa0c7b613741529a0c419284a76d6d8893159ee15ab1f98f797f73c43b8195b17b15922890548ca72727532369592014fcc043d540e7ab81cfde04bf041060fcf08841ea8a24d0a19bb2265b2a69e5cc4676d0402478e2bda5e45e79e59e69e49e71e51e50f4912dfdbc6a033bb558f16c,
0x258bfcfc8f920c0c4210004b0e261ad685e6d7a336b1fd8e5d58e7eb52bd5697edee78b8f6988bc9efce1362dbccfbde78b8f685e35ad9b62373298a1836210800346646265da0adc3799433aad2fd62a5d38b8f687d39228dcaf30632da87a7a922f0375291ae73648a791f262108001dbb962ff3491fed9dcb39cf9,
0x5e650ceab4bf45c7b43b5f6d60b26fd49ca8bc45a977bfb25d6feebf71c17a9fae5902911a88f846223c11b85e17ecd42d2c6076a0c0c42100043c716fc9b9756385f2ad2fdab7f171ed0bd523c914adfd8765bf8ed7db582c9bf5272a2f116a5defec975bfbafdc71cb205223511f08c44782370bc2fd9a85a58c0ed,
0x1685b7b422e67108766a0c9afa8626bcd4731c0d7b33905cfba9958f76dba730377ebbd628f7b59d0a78140ccb9734f94d5a40a7017ab56ee88534fb23efac8d6723e65a3e0d03c0482a379a3d517419473051447083d514337641a1f2c262c5e47210003c2b3596cf7ce5d3e7408642f88f4362d63538bab1c79c197,
0x1791c2a3790f28f02551743f4328e60ea24ff57196851447083d514337641c6b570d0f97dc1ed84ce86c9141f069e47cb2368ad20520c00ce705c066d1b01e479c79279a79679e7917997943d24291f923e247908003bb4a20a181da558f1acb61ba7867d7dea5985235ce723bf544c5f02ad6fe39348f7f54acf418567,
0x5da5e0d94d5b1583f3c22107aa289342866ec8996ca9a7973119db66dfe48523f247c48f06776b78d42100014414303b4ab1e2d9445cb6a1e98a1836f4e4c1f0ce4761c36fe815274744e1f1c51c63d322d4ec7ed2cf48f67ec08e7667abe9bbb9a1ae1180802409772c2791fb2a855575894bb9ecd5c26975bfe30b1,
0x6cbaaa281275d1aeff8df89f8fb8ab8bc8ea9b502f14dd936a4d97aa72eb16cb00da233ae3e13ad1ad59ac5e8d91987bb92e180ab20c3ded6f8af716dacaccb3b995416f3720cd6f6c12ab2a4aa2a0abca72aca32b4a5b7f7429e052c914482a634d52329c9bc6a393a8199724cb721f069e47cb2368420002882860,
0x3313edda89289c89041c39a22e4b40bdad4212685132d908d1875e53c0a378d41f0688307305843db6c490542b91dce4ea7a0f77265b90dcdc5e47cbbb3c591b4fb9fdd5920136534f0acd66d17a81da2a6e8a1dc651cd19a14792d42ec4c42f61044036aec20f5450cdd9068fca2eb54d877d4a425ebb915d574c2b,
0x188cb93618b270359cf762b9541fb6221c4bbbb736e18a6278877032ec5ee06ca41921f042c631397b0f6c26e82a534128390620c94255922890548ca727275132dc87c1a791f2c8da6820e60b0840006ca6959ac78b4af2a22f57f58bb1ea1c55e74233457ec43dd88923b7683d59d56d5cd57d522830db42d1e6589,
0x112bbb45d2a978362b35976fe0679bf8c8feede62b006b0e6888f54521066ec89342b2e64cb6524119db405ec5831e15935ddeaaeaf6a96aede0d50cb6d642e124125fd1faf89539d5d6b8cb7083d514337641a6240da1838aa1f28ea0c17f676fe9bd9ccc69761dc75746744747b44e3a352c6e056050f0917a911cddc,
0x76b50849a14b3da85d558da4cb65d8650a66cbec19d21b49488be511eee606b39cf9ea1b50e287c43fb9eec372572a83f6c72b98c88314c567b856ac7e63de5fdcf15c43b8197624f029648a24152329c9c9d41f069e47cb2369592014fcc043d540e7ab81cfde04bf0414183982c210000f6f41529a0941c831064a,
0x4d20e522e0a44954391b4dad4f029513edd7257eca79a08a168f30734450849a144cb64237728d4b1a636000e63c1b159acd459d8a39a8b2381dff0108000a1b3bec9ba9ed4265235b720987bf63ba44584ef69a85a483048cc4954242000adaec2458dfd578a62f685b7ad7dcd467ab3aadab3dd0c1047fb74107725,
0x18a6f7bdbc6da5d5204e5bc2c71c2500ed418cc050d9df64dd4f6a13291adb904e000fb5a59fa0bcb1650d9df64dd4f6a133f6c8274edf9db8bd4fd72c814051582b7856144e50b4b1b548c3bfd9c9ef9a32d392433ccd5f91ab0151c9fd5a16defe69a8cf56755b57355f567ba18208f041ec9141f0688300b08776,
0x146ad28602b02a393fab42dbd766f1dfdcb205e12848cc3b40fdc38c477f7eca79a08a168f3101503639a39c39bbaceebc81edd61cd110a54212685132d977611bb94d20e51a96311705331a24aa1f700f493edfec914c8da20c0c4161080007b7a0a94d04a0e4188325094323f99ddab23de1586c7bee79a19719fcfb,
0xd922890548ca72727507c1a646d2b24029f98087aa81cf57039fbc097e08283073058420005c18f6f41529a0941c831064a12a131b29a566b1e07e684c2126850f545132d90cdd908c3ca1a1f2ab1e21c999af4eeb31e798e9c6c98726e52b92a92b363ce593bffc8fa33232c39a27ece4f7cd1a22cb4e490cf3357e,
0xe0210003e3c93f4e3a3c71d13872eac7322aad2fd662fd38b8f6a266cb04cf8cadf46fae33632239d8768d5040c4e6d9cdc042000073217092092fe8fd6fa539d5d6b8cb44d5e9f0d3121543e6a1703306db4aaac6d97de5b4845f291b39cf9ea1b50e287c43fb9eec572a83f6d3159ee15ab1f98f797f73c43b819762,
0x5ac4f1b663fd3b22dfa61e810f468a3778db450bec1869bf391e013b0f614bbfa873e377f773d9494bb9c8da20c02cf0986aede2d5ed55d5bd5210001b0f1b645e3f4ede81f8059e130d5dbc5abdaaac366d27ebbf808ddcf65252ee72368f8231c31417616ce4f7cd1969c92cdb11b994c50c193e7d91f648a791f2,
0x27ca07a482eff09a9dfc2075eac8f1ede82a534128390620c94250c8feedb24507c1a18602882b982c210001b1e0b16aca6b58b85c8d7392d39245118566d6dea47a179b587bff4c9a8ccc8bf4c7028f6fd8591dac164dfae590249cd1be12a2d439f5a5648a791f241818842000a22e5b50f4c50c1b7a7260f86f81b1,
0x17b56582646fae3363223b9b7031171bf22f0375291ae73613309f04f426e13909d04d6145e13ef40a93a3a270ea3a3dfdddfd28702a393fab42dbd74d1f6b073518797aababdaa5abb78357c268438f74120cb6d54642ee9092092fe8fd6faf89789539d818ca39b575ae32d0a288e107aa282a37919bb2f719dfc34,
0x42b3baf2d8113913827045a3943aa9cd721fa1b6f3f1b517419473051447083d514337641a3f28bad521d0a3fe0625be18241b3759228e1a77393a9b92cca996e4c3d2db597c8f9646bdd91b439ebb178f51a99215bdb04aa0a92a8ab2af2aca32b4a7290108002d8f0ac577f24eadeb8da0adc353fccba7a7d5ac67,
0x3d44cb72c8da091a4dfd298c106062108001e1596c362b366d820f082fa78c7aa2bc87bba19bb289c138220d1f95405d6a99cd0eb7fbd0d10da1ff002137860906cdd648a3869dce4ea646bdd91b4242b7b609541525515655e559465694e520210003c8f784edb643977d519845985695136f8db636d1cb14ee7bfc56,
0x4b2553f351bbea8cd5f7de678722c3e78459850ce287ca5725525473b4e5d98f2772b256f2d81450f29c1128726e2144349892682285a3cc1cd114212685132d908da631da2a6bdfde47f46c8db92e18837c57b99967766e419aded82556549545415794e5594656949efe2ce66dbf944148f860769d37fb245120a8e4,
0x312319c18a0b8e7444cc6f7f7429e05120a98d3546f1a8199721f069cd3e5356902b37b85091a4dfd29ad8ac366b1e3c478e32d5d4a68250720c419284a0c7eebf76b78d4be6eb93b62b1e1973d6373f7f4bfbed75be9652d2e9b44cb63aa2c45947b41c20a439187038ec0dddfbb82e867643afe479e2493f42cf99,
0x1bc5bc6b0d94d23671ba6f496f2418b40e6ab6c991f4d3f91e0c482a378d411feaa4db62b358f06ca6af77c053a50c9f49749b49349d495499491e043741529a0d414831064a12ad96d3fb072a4aa2a0abca72aca32b4aef7f5acb93021c1dafdf3aef9d77e20033f15fecff7dc55c5bd20497aa72ab156025425dc59c5,
0x1565b3586ca6a647d34c7dfdbc6a08ff5526832f176c566b1e0d94d0776337642d1e60d34f07294a2a87cf36060b0e28f2c5e47f700f493db00a74a3db25a3c086e82a534128390620c9425724905411feaa4d64af168a3de3586ca69aa64cb64328e6118794288a5d7926cf02dd8c0ed25dc7e05f49614783611feaa4d,
0x2beff4b848c9106a1a0215f804bb8fd3efe8a3c1978b7429e051bc6a0f83411feaa4d3c5891a4dfd299e1596cd61b29acfce875bc702190ea6878fd81253d50d174228651cc2d1e6285e56e28f0e35abc93db00a74a3db25a3c086e82a534128390620c94257249e05120a8de35192064917422447c1a52e11feaa4d78,
0x2d119d71f09d68d6ac8f7b5b2330f7725c301564180f8c9bdc5b6b2b32cee65505bcdc5bb609559525515055e539565195a56fbfba14f029648a241531a6a9194e4de351c9d40ccb9265b90f834f23e591b411feaa4d3c5891a4dfd298d94d5b358f0ac6fec133c604a4f54345d08a194730b4798a1795b24a6980bd8b,
0x320b505afcd767765971e0fa134ba48ba1405a7814205b78d41058665cb920451349e272dd68ec0bcb044a18c7eca79a08a168f3656f30488f8341660eaa9271cf06c2c5ab3596c8706f3da66a64a67efaf7d49c78722aa2d9160e2049d746bbfe37e27e3ee2ae23e25ea9c791d536a05e29bb26d49bac5bac5b2c03,
0x1922e850169e050816de35041619972682285a3cd95a23fd549bcc1223e0d0b16ac36534f1acb60727d4e0f7ec79b433d1cd107b56fd85905937ea4e545eea8eae0620b3aa36438919edfb0b3e8a9399c746d91b77e5a3d05d251e9438151c9fd5a16debb36a59f754754ae075af3881858e03bb9eca4a5dce46d18980b,
0x12bf009771fa1478f83411feaa4de63e2c1978b3c5891a4dfd299e159ac36676d35d75e60ecce41762dc21ce69c4e0d33ef8c5b69fdff2c50270bc2bf7f499808023748e796c0add1396170e08b47286302a3790f1fb02289a8f024a7a4f236c93db00a74b25a3c086e4920a980594938ec05c82d416cb97e6783e84d2e,
0x162d1da253da8cc4d4d86f0ddd81632a9f5d774392f701144db75e40ceebbbaf0e68e58e4294b16ac6598546f2fda8f29ea868ba114328e6168f35a2f2b4488350d0f83411feaa4d3c5891a4dfd29b982c7c5bc2b3586ca69bfb04cf181293d24017b17feff50d174228651cc2d1e6b45e5689106a1a623c44aa241e04,
0x141f9b81f11ea1c635bf03fc5b676f0e34cd4c83f4f0176e4e316d9dbb1277bc857e9c5ad16b721fcd469246d3dcdeeb37908dae06ea5235ce4511856dc5d3998f68fe4233eccacc93721be8a63ac26613e09e84dc27213a09b38e8db236efcb37cdcba2683108725bc3cba6d1574fa30b5c36a0a11a3bda1717593e52d,
0x11779dff5e5d0a7814b24531a6a9194e4de351c9d40ccb9265b90f834f23e5cd3e53c8da2b481423fd549bcca2681860163e2d1f328ff6d25a246937f4a63c590e4bdc78362b3594d5b125b22e0a494bb940ff096e6bc28e933014560ad6144e50c6d41e2dff37010e4bddfcbab1d7a5d5640ce41fe4b283b4e60ff50,
0x1060b08b0d9603b2b7772232e4d862c9c0decbccafa3c655d1f5292977262860d3697ae3fe6cf52b367235ce425fe193e76c6cd9fbcf779d61473bce5d397662fb1f93a0f1ecf83fd28702a393fab42dbd3519eaceab6ae6abeacf743037df80ff7eca79a08a168f37b76a2439a22e4b40b4212685132d9022898461e5,
0x8aa1f20c16110ff0dae303b4b28f920b3db00a74a407b64b47810dd054a68250720c419284ae493c0a24150332e43e0d39a7ca6ad20508ff5526f31f1778b3c5891a4dfd29803fd586ca6b58f10e4ccdbf616676b05937e98e49c0a3aa2c3d2564998080268db4529c4b350e7cf0bcdb7aababdaa5abb7bc2781886920,
0x1c59126ddfc2cf993b7a07b8970ecbdfef576f0b302f2c15a2b2b0d8dfd82678c0949ea868ba114328e6168f35a2f2b4488350d010afc025dc7e92096f6fe02f62f43fc1978b1f06823fd549a78b12349bfa53731f16f0acd61b29ae3ace0326c5f0bee6483770d426721fefe8fd6fad5d6b8cb7083d514337641a69e,
0x7575ae32dc20f5453ba27066eca2704e08b47068fcaa02eb54ce687497de86a78140ccb90f834e69f29ab481423fd549a78be660163e2c8366eb245187a5b6b2f91f2c8d7bb23684856f01f1925bb609541525515655e559465694e52415048d26fe94c8020547ab358f16c36535d43918e18a0adc362bafa5bdf403c,
0x8caa7d75d62605e58224ad958a728726a21c422cc080b16ac36528f17bbd3aad738d822f647f87f88ee6d6212127347605e58224ad958a728726a21166040955caab9b21cfbef88e4cbb12c65c67c64266cb1b29478bc4fd55afe1608bc0c427347605e5822cac53b8eb380c9b17c2fb9920ddc35c2261fefe8fd6fa,
0x29e051bc6a0f83414c23fd549a78be620c02c087c582137860ade03e324b7241508366eb2451c34ee7275372599532dc987a5b6b2f91f2c8d7bb609541525515655e559465694e5646d048d26fe94c2a3cd89da58b563c6b2d94d4382f77a7bbea8cd5f671b845985295c95495e72ecc793a11fe85c5d76a3313536c0b,
0xba1da0d3725cba8d42a45028246937f4a62c59b1594d5b1e35868383425b0287470fd9d70ffe2dcbef0b3e663c65a83a1ac7019367ab3aafab043992215860f43e23fc225081c9b43b10a21306f49892682285a3cdedda89639a39c39bbaceebc81edd6b75873445c94296817b5a8424d0a265b211b4c63b454d87f921,
0x31382728726818c8ff88510e86d26b7924be35a2a08aba1e0e2d1e619473684e56afced174b997091105902d0172441a86988f110215f804bb8fc2591e1934a523ff236e4b8620c07c64dee6659dd9b8b72deb7c2c626041b04609559525515055e539565195a5040a8fe63e2c47faa934f17903e264199c8de245913c,
0x1bac29970e12e9f71257342c3421e0ed1875e41144c3dbd054a68250720c419284a0c68b6a1620006603314a4d909310c64818f1acf11e38cb57529a0941c831064a129c7bd899c4ff56e26b93065b1585839df7e10e316da2f76fbc52951ec8b8fdc8ff0f3164d46cb04cadf66fae3363223b9b72b2568ac159dd14e,
0x7073c0e7feceaf59b67448e2b3dc2a563b8836520427ca51ff55341c20c10c648185d9c6ed2ec30aa43503cfae6084c7f940c542c032d8c7debc8d4b1bf17443e6c7c770c2a90d40f3eb9820d1fe38ddcbc591345f04085d758a062a161980cc52936424c290ec86e4347ae0cb63c6b3c47941ad4e3e7e42042e1d4b2,
0x10e85b0130d89f4cc3cdc617f519041b9d6649da27789dac4e13b24acb5b2b2cae171a4e7b5776647f220cc26c341c4340d013a30324472b5a22a89e8929957330198a526c8498722f1ac565b05fb284b87c51c1144dd054a68390620c942506345b50b00ce78e229ff65d208c87bb1dfb551fd1fe8f5dc87643521846,
0xa87e6e04081396f95f03ed98780033cbc90ba6f665c001099e18ac770dce26d8acd14e18ac77621c1da8d3532fbfad06d0d03404e87236c561b29ad63c0c7f846c1cf039ffb3abd66d9d1238acf70a958ee20d948109f29c7fe44d17c102175d60967cff63fcbf67e8f5f2336b538047bb57c034f265b77af158d63bd,
0x3323fc7fea8ff8d71a630c612962924a12f88d56e3fe18313d13512b58a655d11330198a523926c50308498a858c26c341c3e67a4340d013a1c8e064b4200078565b359ca3c9c41c6a752ce27fe38e1785694051582b7bab0a2704e50fcdd4355636a0c10e47f76656650769c6390122e9bfd62f1b6843da0ffe76ec4,
0x1ef43243efad1397b2368362818c26c4340d20c1000640f0e4f1939fc5f4152b20c94254416830c5ad1133019a11d093004e8722c93c6b15867dc93fc421d94884adf07cfc8752c8537dc05309ff59a6a3cf5e2ad4a5a67eaae5389b5f376bc9c79396dacbe43c89061d0b627d331529041bbe3b04ec92b2d5ee9ed5dd,
0x11d4b25f0533dc2042e252ee6eb3c75e7a4e43c066a8ba39858e4cf98c6d7a3388a48a88bbc361c373e83b39b8b774c5e44cac87977ae58a055f89f4cc96534b85e10c3c98928252918843b22a1d6c04f577aa4883e1c5c04011ba471e67cb6056e84adf2c2e1c1168e1f3f2501d4b2c60a65c3f7cc4954240240fdcf09,
0x3903bd61ae7ab9a7a8c39bc66d7c3eea6576dd10071619611ff5bebd7736063708854a3d27fad6f231133019a11c363e1ff8b04513741529a0e41883250948498c26c4340d013a1c8a0c0c9400004b78566b3fa771ba03fbfb25d6feebf40217b9672b256511f08c447823b08a7283177a86aac10c34904a180029bb,
0x6db5f34133c6a858a79e7954a4e629fe0c2818722f1ac565b2587d7ac507714c5e4b21e55f89f4cc30f2624a094543ad8090fb6d63573128b6dc3b9223c484988681a027474f40c3421b910cc113cf9a099e3542c3918001e3586ca69596c33efc9feff59fd71f58a6958d2c6a639431ebc53b75284b8757c037aa7553,
0xf9132b21e5deb5f89f4cc965348c3c98928252918a875b013d5d0f8716256f83e7e43a964a9ff9fdf7cd1b618061a1201206e9bbc3fc8c443830dc886a00617c44844f84f7ad09509660ddcebf5a0ce928e2bd81b4a6424c613621a06809d18192d030800320787278c9c812f3eb3c1de0df07f83021c10d0866089e,
0x548bf610a94744836520427ca47ca7ffe2fa0a94d0720c419284a2818683841800970c5ad113327b5c8b25ac0f8e36f20f42ed4e439515e6b0cec488676eeeae07688908e04e8424c6136158f0769a6bc3ec16986d986038ec471beb77ad9eb7badaeb70e32858def90da4ead7917d6ad6b96baf5ab67141dc5bba62,
0x1aa94209775bb3718b8704000cc9ed8674f4131a48192cfacf077837c1fe0c087043421d3cf3cbc5b358159e2a462952df91ad59257d2144614734dc63246dd6778fe9a7f61641650769c939cc50122ea3c5e5998dbf7473425f5596281404011ba471e67cb6056e89cf71c2f0ac2e1c1168e1921f2809cbdb18056e1,
0x5993db5552126d861a5810324061a18001e359fd3043d1b2f5faac1686f93c52951efce136c8ae8699797fef3d98ff4f83dab2c2f224b094accc8b64a2965260f86629bd67239ea48b62bafaca3f48f67ec08e7644955a600a241f929a96c2ab3128b6dc3b9223c591b9a061a19a404010e0c37221af9610ddcea2042e,
0xdc8fdb15b12eac71ccdbe8f1ea1362707103c0c9236a79e7978b6276e67f9dc8e0c372218ddceb04b664f6e7d6783bc1be0ff06043821a10e9e79e5430964db0c34906064ad9ace78e22d2d72e9047ed59617912584a566645b2514b29307c3314deb391cf5245b15d7d651e33ffd3fd9fa0107acac95a047615a294e,
0x4a2965260f86629bd67239ea48b62bafaca3b67f818684ee437221c000cc9ed50c25a0649e359bcd91b759ec8cdb5fb5eb187935c42a462f911ad593c851ae193e9990564e92584bafd96c82168dbdee5ebf5581993db68543096819272c061a18001e359253257d2187930e69b8548c5235ce51ad59146b8682b2747e,
0x49b6aa7903bd61ac9073d5cd3d461cd952e336be1f7532b1eedb74401c5865847fd6faf5dcd9d3ff9e69e5087043021fe0df077833c1e7d6a906134a4e6f9ba9fe09ba7af19093184d87ccf48681a027420c1000012e18b5a2264bc8b327b49803762edb4a062a161c8832d47bc5b159acf6acb0bc892c252b3322d9,
0x56019253257d2187930e69b8548c5235ce51ad59146b8682b2747efb14bb25d978f223e11c9c1f9dfeb3fae3ebb7dd9feea3f1c70bc2acff67eb674020f59592b408e916c2b4529ca184ba433b2975892ec8d5a79a600aece534483f3188534a6a5be22e155df273128b4ac6963531db91ebc53aaadd488f12be01bd53,
0xc28f89ce45e0cc76e84b7f6cecbf6faaad98bd4fd4ad12573437221861bcd1921f09d383047de4a062a16200006286330204098fbc21de6f611921f023ef2772f1dc6ee755b978b2268be0810ba097759993da0cb6d2818a858121c90dde5487a43321d90dc86bdb6c78d669cc768c23243e1c268bc4e0a2f2818a8,
0xe080000970c5ad113240cf22cc9ed121c90dde5487a43321d90dc86bda1a3d12b6da8586838225fc6b8dea3ed47940c39178b62b3597b5a0ed380c5cde994d1e1beed66a36fd85905937ea4e151c2c7267114917031102e51f4e24e20e3a8bc2ea17776b9599913e998a296524b094c50c196cbc080e3243eb51f451f,
0x5e2d9acdbec4cbbef7eb1a718782a4dd4f6a133f6f653dbf67093ad1cc6abeaaca7b555c4f4232c8c55a12c768c271755843f23cce7f731a790e7f823ef24fa661bb9d492c251c673fcb64f3ff2c50270bc2808023748e796c0add1396170e08b47286303a16c4106e72df09ef5f5a8da0db09b0396818681a027420,
0x198c26c68184000cc9ed355629129f88a060634c684aa162e37c6249a0e1e159acb631f7843bcdec23243e3b978eef1644d17c10071608fbcffadf43773afae1c43e79b031b86f3fc8961a3d7b5c87643321e90d486ef3243121a25f1ae37a8fb6db51fe441850308498a858c26c341c4340d013a0096b5a22664f6b91,
0x1802bb394dbcdad2c2f24dd5d7573d120fcc6214eff278566648a818d2ece6f4635aac5b371df152df9596724e6bd9af86647aa559714ca4afa4f9230dc7208d8457eb0c587d9239d68e2550b04ff242e9b84af8aa6489d598e809ea6581f6c922b83f6cc3b8889ffa9de26729529699faa8dd3784911e86231dc09d084,
0xc9102747acf0e4f1939025a911087652212b7c1f3f21d4b214df7168f39cb5a22664f6e0649a66a53f1140c394c2550b189892cd1ed070e45e3596c272f240d67ef2641de07681d8076413b7ee8e684beab4143198107bce000351f1d9ee54b778cdbd175ddb764b9daffaee244334b0719ead3cd340b1f1331f590af,
0x1d8c81e1c9e327204b35584aa16248895be0f9f90ea590a6fb8b479ce664f6e68f0274391565b358f01f1c6de41f85d42ed4e439516965165f3fcf5e2ac337ee96dacb9bbc9643cabf13e99861e4c49412e58a05010046e91cf2d815ba270543ad80970bc2b0b87045a383e78ff50b81e300adc2412b6424c20861aafc6,
0x35dd08871705ffc03817f8843b3eb348a48895be0f9f90ea590a6fb8b47fc624be2355cd1eb58e7444cc9edc393c64e409650308498c26c341c4340d013a1c8ab2d9ac78bf4f5f10bb665cdc99593bd6bf2594d230f262918a875bd5d424c1aab14894fc45030f1acb65a57eb822741f9b7e7f901503d4edca46e9bd84,
0xf4512dc8bc6b0d94d73c7114ffb2e904643dd8efdd54e734180dd66865dd7c3a6b67c4085c02d28ecc951d0bfeeb140c542c341c7e2fa0a959064a12a20b41b63c6b3e0bc8e5c1e04c3698190b83516acb809d084987ccf4648d94d3c327f86ca4660423ca0cc52ebc936424c542c6b1e08070e85b6a8f20837302cf6,
0x51c799f2d815bac4524570bc2b0b87045a39411b71883031032be293c0864245ff9f311acf1c45fbc8cdad4cf265b77a04c3627d330f36eb324acb5b2b08b6d2c4cc48c4f44d44944e44f28fe44a655c1b29198108f283314baf38a3936a858c26c4340d325f8be82a56419284a882d06e06412b6ad1eb5aab5093004,
0x1d61b29acf8e08896f4ebf9dc8e04321d4de2ffa2ffad1ec92d6aada25a126009d0e479278d65346c341d9c7ec7a764ebf9810c858bffdc1921f728e272f60d94bb940c325c9241a83f8be82a56419284a882d06525527524d26d25d27d243247810d5a3d992a3db3590e42c82c9bf527212c547ea82c72672c50280802,
0x170bc2ea9412660200ad2c25d544b326d2c5fe71f5bb8a63225bae42a6d54cd29a120c2ae399eac0986cbe152caec66cd0e05881b3dc7ba63344db7496309fdeffd3fadf5ca38854a3faef221b2919810e9e065294550f9e6c25fff8be82a5341c831064a12b09b0d070f99e90d034830324b5aab68968498027439178,
0x11c1823ef27735ad8461bb9d4e2721d90cc86a43779921890fc8a9224796dc8b6916912c9f4ccf1127689dfc7789dac4e13b04ec92b2dc8991e69d13512be14cab84085de45980cc528e385fe4d9093184d868388681a0274032db4a062a1617b5896e46eb5b1e159ac20eec8df5fa16359dc994daf1c72d823c45245,
0x2c834ace8c700ea963479cda12aef677afac8d63e406cd4ffd4b0bc9462f55e84a6af27a959992b2cadb224ade58ca216516af9aba6acb6bc950c66041d5324f17d3f7ef9fef3e1b871921f09d3831b93c70307140c4340d0a694c35aab5093004e872344b06312fbd1b29a565b13b5e3586f8327d247858ff0f1c07,
0x8810baeb79192ff49980802b08dd239c3bcb604115ba27347286310236e0649992a3ad6aad424c013a2896aa3db6b12ca062a161c8bc6b0d94d2b2d89db3bde42bf4e2d68b5b90fe6a3492369ee6f7c86b346d4fe49b90db09984f826e13909f5cfe840f61da7fe077d2ec05676f7c70b1c99d11b137223c45245339,
0x1404ffb58a0fff3bfe7e26e621ace559ec9385eb0bd7ea2bcd3d17669c61e4d2ed1d79788eb8a875b360ed7813b6b87d51ae12f17ae2e08fbcaff7b2a7c54e891c24ea47d9cc6abeaaf27b653555c4f4768c38433b9cfec6e4f1c0f61b41c4340d310534a61ac0c78bbd755da3cd4cbeeaebfad06c91adc22644d17c,
0x124a094a462a1d6c04f5743ea8dc6ae62516f4f45dc49d3455f79cfecc342883a3cee6b5b68388681a065b6b12ca062a163bd768f499b094318811b70325f5a0dbc8b325475ad55a84980274512dc8bc6b0d94d2b2d8d73177126ea547f147c55ba2fb7123580e7735adc38ae36f08dbf8cbbaa86de369fbfa97f9467,
0x6dc48da731da308c90f870da2f13b28bca062a16019a731da308c90f8705a2f13928bca062a16018d731771288a947dbad51f155e8bc196e2461c9f9aceb63addcf681c037ffaed35e1f6e6bf32e0b774996431986d98688dadb08d80e21c90a760da86cf5eb56ce283b8b774c5e44cac87977ad7e27d332594d230f26,
0xdb6940c542c197fe97fdb89186ee75525c12d6e4fb57b77b78960cdb9788496d07124b22644d17c10217332547551d6b556a12628976db50b050317dac4b3532fb06d575dd60274391d63c5346cb607f62ee243243e157e8bc4e8a2f6838065b6940c542c440f1921f7c8f89c645e0cb7123440f1921f028f89d645e0c,
0x433fd104cff0f495ae36d14a705f7d5284040127cf0975512cc9b701a481536cbfc0a2c2e5fe3773aa92e49624be25a46db95b9223c591345f04085d04b664a8ed070c92d6aada25a126009d00cb6d2818a8585edded3edbed625b91bacaa3db1e3594d1b1bfbb29177121da308abef3843671fb1e9d93808642d0700c,
0x3e92c7dde6e10c6487df62274e0f275c8e043210aff3b91bb9d490604c36525c92c497c4bdb95b92a5343816447887ba4b184e4065b6a69092093fe9fd6faf897895f3d70810ba097e45980ca52f36f2ff551eeb61361a0e1f33d21a069925ad55b44b424c013a0196da503150b0bdbbda7db7dac4b7236cd61b29a78,
0x2aea5d368e3a85ae1b08550500508d52d62d27da1af58e0c11f79ad6c6ed2ec30aa8f1a81e695fe118e2b89486ef3243121f9152448f216d22d22593e99893b44efe3bc4ed62709d827649596cc8fd13512532aef22cc0662949b2126309b0d0710d03404e8a25832db4a062a1637b4fb6fb5896e46d8f0acd61be0c9,
0x6413d441e8ed5ff3bde42bf4e2d68b5b90fe6a34efca7b9bdde4f908da9fc93721b44d0cf8e08896f4ebf9dc8e04321315d4daaff341d9c63cbfb1e9d28b93afe6043213152aff8713fb0b20b283b4e49c8091751e2f2edfbb43473425f559628124cc04011ba473cb6056e89c70bc2b0b87045a39411b718830313787,
0x134902a6b24b73b72f16cd60d7f8a0e62b257e187930a918a8d6ac8a35c34e3d7bf32ba723bded95e57bd008cae82b2775fb68d404ffb5bfe7e26c6b395679c2f585e8af34f45d9a79768ebcbc475e6c1daf0276d770978bd717047de5953e2a7448e127523ece793d683850c25a0ea992ad6de30cfc69246c85f06d6d,
0x67652eb125d91ab4f34c015d9ca68907e6310a694d4b7c45c747ba685577c9c372219884ea184634d7fba8f30d0a22a47735ad8b68ddceab267271c65eb5ddbb932ef54b29a53ce91e38e592b300dc2f08a77546d41375049980802b4b0975512cc9b70032db4a062a1617b77b4fb6fb7c8b30194a5e6c0c6a8f84d8,
0x7fd3fadf5f12f13ebbc8b30194a5e6c0c6a8f95ff15ff6dac4b06140c542c61361a0e1f33d21a0699214d2996b556d12d093004e8722f1ac565b0d94d2fc7b6e7006e760da86cc50731592bf0c3c9b5eb152316e246b567c828d70cf2ccaed95d008cae82b2749f4cdafd92584a085a34b67636f7b67e96d74860477c3,
0x203907082d82b82aa37a8d96f7721dbe3fd882225aaf9847938c342897f3b91c694c1e043213155aff7b3e53bca7314ea4b925892f89691adc860d8bd2b2c5e586a2e4478a3d78a76eb90af806f54eaa7341deb0d64839eac0986cbe7a8c39b2a5c66cd0e05881b3de6f37ef57ef3eea6563ddb6e92c612196da849049,
0x2739980cc52a12621a06809d0e4758f1bc39fc7a01bf1f0b17979215699359d33ef820eaafb42887af157899ca54a5a67eabc96be6ed7938f272db597c87913e99be3b04ec92b2dc26c1aab14894fc4503031a6342550b171be3124d070f0acb66b0ed0969e9c2c859fe49b90d82da5a5d2ba7d1219d3ead964b5fda7,
0x855c73873903dd1e75fff1ae34c618c252c5249425f11aaed7fad61ad55b44b64809d050308498a858c26c341c391566b1e2d86ca697478843b3df348a48895be3307cfc82d753b1d4b25291ba6f6977c26c341c3243596b556a126009d06abf1140c391c81e1c855c73ba3d59ac78365356c811fd135123e2532ae,
0x8c2c0c5cd773147e82a549425542c02a9b26dbc461a06988813a22266111e62126309b0445b978b2268be3f6b9178566b376b93e998accc892c252885942eb2da87af1b7dc0c411c154d936de230d034c4409d11133088f31093184d8722acd63c2e8f108767be69149112b7c1f3f2660ea5911114df7700f573faff,
0x1d91c61e4d5b3191f1f256858685f33d0154d988a89a0608300b0879e36d66111e66136388c340d2126188813a3bb3c591345f1fb5c8992de0d8acd64927591f647299570c8e92d40c1150bf7ccf4055364db788c340d3110274444cc223cc424c61361c8ab358f12531879312be90a918a398d28ac969c92cda7a3fe87,
0x106b496849862204e8722f06c56676eb094719917b1662b05631de144e051d42d241f9b81f0fb3039a85a5ed321b18703db47e7cd9e2fccdad4d96ddebbb3cdf567b46c6e796bb8b547c943305b4b296a2c458f2b39f0501c83a0713e99a628953b3f3492825b2634f227baa3ab5aa9ab1ab0135f8257c54f45d45647,
0x4db5984479984d8e230d035a4b424c3110274391063c2b2d9acced366a2cec75151bfd28782bb29ce1c7ae3c03cdecf94f0c1b178f557c03477bea3bd55d5ed52d5dbc1abe133eef42e1bfcc963968105536622c02c49ee4f7bb3c591345f1fb5fb22447d9cca7b652d0705512a8411d243cf1b6b3088f3309b1c461a,
0x5a0e24a630f26257d2152314731a51592d39259b7e87031735dc3d1e44055364db788c340d3110274444cc223cc424c613632268be3f6b91325bc2b358c45fc85b5e49e49313a93e99962649596e37fabcaa43c99cc1bfc6abeaaca7b93db2949ed55713d0d9483b461084796beb2faf5e4aa2550823a4a062a160879e,
0x35b3361b06323e3e4ad1257342c342f99e944d030c02c21e78d475b9db978adc48c64b125af6ef69f6df6c92d4965031c4bbd1e440a20aa6c9b6f118681a62204e888998447988498c26c644d17c7edd25831a0e1c8bc1b2d9ac5668cc0ebd2ec056e585ee594ac24de88d89bf08a7285a584b4092fe061f0f2818a858,
0x330c4409d0e474976c36676ab358f0997e07fc2937f83046ff9f3d43b3dc2a5fb3f336b538047bb65b77af158d6eecf3708a617eacff75da36979c6e55e796ba74f712a5aa3e416da1982da594b51622c79406f0501c83a0713e998628953b39b492825b2634fbb56aa6ac6ac04d7e095f153d1751b7cb23ec8e30f26,
0x39926eaea4afa4510b2a2b845c731a5a2ad393969395d1341d34c3cf3c6ee78b9ad7f613b0e723d4319d9a772fe5f88d23773a9f0e5992a8e3773299e88300b0d475b9db9788496bdbbda7db7db24b525940c712ef479102882a9b311644d17c7ed06341c06aede5d5bd5e85be8f21e78db5984479984d8e230d03484,
0x10c193e998983e192584b0d66d6175bc4387b58ed7132e33633dfd6feb964090769c93847346a88c447e1212d3478a8ea16907681fb87188189cdb80ed23a7874eea03a7346cec471beb77ad9eb7badaeb70e3958e50b1bdf21ab5b49a5af22fad5ad72d50b8bac5338987fd4256918ce1f033278585e4998fa952df8ac,
0x5e944d030c02c21e78186a3db891888144154d936de230d034c4409d11133088f31093184d8c89a2f8fdba4b722f19da6c566b00a639a6eafc46b9c8c3c9851185152314c645659b40c7f4c9a88bf4164dfbdfd6feebf5cb6564ac63927346a88c447823f08a7028e2a3a85a584b418189fa3c879e78daeca29653c8c5,
0x12a5bf13721a4afa5613309f04dc27213a09e84c734dcf3246b9caac819d614d570ae81527474dcff74596fffd1eaf2a90b6f37fbfd67f5c7d65512a841ad9ecdfe5634b1a98e3d78a76eaaf806f54eaa63bd61af1073d5fa8c39b2a5c66ef55757b54b576f06af84cfba9958f76dbae9bd0bfa1df47de8f325940c3e6,
0x64977da7dbbdabdacdad4c33ccd3c8d86c1e70ecb6ef71064fa66125508f3654a89de276b1324acb411985835b83b656bdd56ff48d6e6dcadc911e20a26a3830a061a0e1f33d0154d98890601610f3c6dacc223ccc26c7118681a424c3110274644d17c7edd25b91b63c2b3586c5c6f062261ff5214671d89e0d38c3,
0x995a5394d070e46c96acd65b1e242ff13394ebeb8c253c29d853b867d0a7214f829d053c0a724a12f88d56f76b7fe44d17c7ed66111e6692ca061093150b184d868387ccf4722acb63c6b3466075e38e5902f91d11624db85e128cd42d291987681fb87199f2372af2fdacf5c5dd952448bf792df0b6916892f896a4b,
0x2700aa6c9b6f118681a62204e888998447988498c26c646bdd91345f1fb5c8ec12a82a4aa2acabcab28cad29cab25992dc966c78b66b158b1a088060dce25887800ee1101eb8a655c0abd7ff7a661a997dfd683314a473cd81b136424c613621a06809d16f36f860fc6d42c746f88a06293125b04aa0a92a8ab2af2aca,
0xd9465694e5592ed8f1ac561b21c4ade58a7044c408e8df1140c52624b609541525515655e559465694e5341c391b25bdf7efa0fd87ea3f4a66a65a66d90e35f4afb2b5822da66a64a651fb0fd07efdf5efb293f85d93227baa3ab5aa9ab1ab5f9647d91c61e4c323a56be67a3104ee79b54b7823a37c450314989268,
0x4cad29cab259b6b3088f3309b1c461a069c96849862204e8722acd63c5b0d90e338d1f3d1474aaf7e190f761b7fa0c0c47befdf41fb0fd47e94cd4cb4cfc2c357235eec89a2f8fdbb7a93124d071daa5ab7aad52de5d5e8df1140c041cf5d8bc7aabe01a3bdf519f759844798e4b424c61361c8ec12a82a4aa2acabca,
0x54d975816e37964fb79ef63e9d678ade5fe371df1714cabaa15698db8d071c533b48c332663ea9babaa2a0638dab93aa7695f8e5a17175a128f8585e456664acae40957d8db3968a3bf0f235eec89a2f8fda1abb78b57b55aac043dd817108ddfa863fa17063cc976f36f860fc6d42c20085bdb04aa0a92a8ab2af2aca,
0x21abd0b831e64b41804ee79dbcdbe183f1b50b0d52de08e8df1140c1b6b3088f3309b1c461a0690930c4409d191af7644d17c7ed725b91d8255054954559579565195a539564b78362b2d9ac9b556b6932b5349b2d782ddd34588b00e81c76142f214b5e45f5ab5ae5ad1341d37e870553662230f3cf9dc679c5c696f5,
0x364afc30f2615231456433ccdc41952af75f33d011985da8e0aa6cc446dbc461a06988813a19844798e4b424c61363a37c42773cca0616f6cf4857609541525515655e559465694e50e5a05c8a008b25db1e358ac36494c61e4c4afa42a4628e6f9d8ac8c65c376ff40a93a8a3bf0c87bb02e211bbf50c7f6a96aede,
0xd92bf0c3c98548c51590cf33710654abdd7ccf40466176a382a9b3111b6f118681a62204e866111e6392d093184d8e8df109dcf328185bdb3d215d8255054954559579565195a5394396817228022c976c78d62b30affdd3316dfe139aa4aae555e3e6c23f235eec89a2f8fdb498926838b79b7c307e36a162c17293,
0x631456433ccdc41952af75f33d011985da8e0aa6cc446dbc461a06988813a19844798e4b424c61363a37c42773cf609541525515655e559465694e5140c391b25db1e358ac338e8a3ce756fc7cefc321eecf6ffc0d530f4b6d65f21e44fa6624acb63e6c23f235eec89a2f8fdb498926838b79b7c307e36a162c17293,
0x24959682330b06b7075eeda8ec23f235ee05536720db6229a3317c222fdbcc725ecf6937466aade48549213b9e7f12deb7d8107c6ec1182556549545415794e5594656941164b06a1a623c44727ccd184a8421401340bd0e361626063a1c8bc6b1596c6b4175be730cb865d13c7408b13d0042de949d92bf0c3c9854,
0x851484a44591b6451e685a9699a1f9ca6e1108009a7fec4c44277f88ff52b0d8f0cd0b5ac3e6e00ee9f934fd4bfe1847f67aaf5b3847fa99a78362b358a23fcd0d67bc334df3ef0cd19c7451e73ab7e3e77e190f7605cef9d55f990eff8effb05c7ce52764afc30f2661e8a918a5b6b28acf9033ccd3cb1064fa662a5,
0x1e5c60b2e94e9f69fa910340460202308fe94da6b58cd1b25a563c5cb62ac68f22dceffb6c6e6b891adc5b9d8962223c504b0a3fdb9090d1344a1c445915f04085d75a28cb5cd0b4cd3c547ff41529a0c942554a70b992550b0d07090948a3cd33af12d49724bbed3edded361b079c3940c341c1116e76e5e2b6cedb62,
0x37dbe4bb6db1051484a7f6c45912317b3c51b60b52d335cd177fc411efffed9effc84868a8289a250e16062228c7d77faf82042ebadcd0b4f12d5e170dacbb8f021ad8ceb17224be25a92e497b72b73b1111e2825df69f6ef6af6db6940c542c341c24253226911463d7c102175d6b6451969e05ae6b50702b1b402ca2,
0x49f4cc965348c3c9892825291ac81fde2a1d6ad5738ef63b809eae87d6b3f59895be0f9f90ea592f7fd6cb6c80ecf6a126072d03ae1b8b1792c714b903f3647b7ad1bdb0d84b84f91ef5f5a04e8b6db1051484a7f6c45918a2f12d2b2d9ac360b4cd7354d31f779b8431921f76178ef863f29bd42c04257328186838,
0x5eb46f6c2e13613debeb6b65b640767b409d050308498f23ae1b8b15b676db1051fed484a44591b64517896b58ac363354d7342d33af12d49724bdb95b922653776c1095cca061a0e37b4fb6fb7c976db620a2909488b236c8a22d4b4cd7342c5c1ab5e318bcad2754cd08de19030a0ce25dc314c5e44cac87977ad7e,
0x32d7342d334a7dc2c342a3df1478001093150b184d888b2225495105a0a95d0618a4703252d334f02d33a99d7d3aea75cad27508de1903406e419c4bb86298bc899590f2ef5afc4fa664b29a461e4c44b24a094a462a1d6ad5738ef63b809eae87d6b3f59895be0f9f90ea595f7f9f7fdf69f6ef6f92c714b903f3647b,
0x18d91ef6b1320008a585101df23fdb11647aa64a5a788a2acb60b4cd276f35a3378dc71cb205f23a22dc2f0ad241d528cdfbfcd8defffed88b222d4b4cd4386fd17b964166dfb0b2938547c994dac2c402c71cb6564ac48b88b61385e114e5006370e12ffbfed2c6d5230ce51fdb154c63d060623256db62484a44591,
0xe3c70acffb2e904643dd903fe8c700d0947c0cf334b0bcb7eb2b332c152885947070d596d792a924c4ea2dbca9c953d9573c5e596e2fe2de3768ddebaef77875da68a9b9a7334e4830e85b2757d85cb0b9529041bb69b58feab9d57baae0d5fe939d279ee9ec5dd38ad0602818c26c3e67a0e5a075c37162484a0dc9e3,
0x350b039681589212837278e3647bdac4c8002296147c8ff6c4591b49032481396f0b1c7080765a788a22d3349dbcd6fe7a12def63e1ef6585e4fed9d97ed9599956cd2b4a21650dc8874558613e1b87bcda8581b93c71b23ded626400114b0a3e47fb622c8da48192409cb7858e38403b2d3c4511699a4ed811fedde89,
0x23ded626400114b0261b052c077c8851fed88b232d0b4cd276bc6df695bbf586e443c150c20d58d4129ea16072d03116445a9699a58d0dc8863830c2a90d4d558f3229e0002818a85888b222d4b4cd68cd18e019ef684bf23a22c7c0cf334b0bcb7eb2b332c152885961ab2daf27ee63b461c21cc68e0d52c1ff2818,
0x25b2ba3bc7c72d02a4e93064dd1479cecdc73c95cb4b18b1b74a3bc730ff898fe31e37278e3647bdad819226400184d8f23ae1b8b12425229604c360a5851fed88b2203b145596c789693b45a66b9a873665666664664c714a8b8f2552566c487fdcb205e128612c2ae3995c94b41ff40c46490931c63c4c78dc9e38d9,
0x47060c6e15482ae3916d95d3134a586a38b8000a061093150b184d8f22b124252296147fb648813a222c8e36a9101dc004c360a5b259eaeb66b4b4f1145596cd63342d7346fbc32065dc310464cac871235786af313ef5afde40d7089fa4b29a461e4c797ae4f3a462a46293e99b9b300d1ad5924b09418426db1b585,
0x19ad263e48813a222c8a76cb4acb6451d6334f02d128f15bdd44e09c11ee12418742d8a94820dd3dd3d8bbb84d87ccf488b2355636da483aa5238192f0b1c7080280ac2969e05a66a9bfcce59068c700ea9634684abbd9de8f901b3532c2f2518bd57a129959992b2cadb224ad9442ca2d5f3565b5e4fdcc768c384398d,
0xdb0e733343ca1e99408b90c6fc25041820008fe92c97f5964c3f46d88dbe8d1f8307fd8474b5c87bb247ffaaaa948c98f41819201d424c613600986c14b92204e888b232d335ac7816b87fc4c78dc9e32034e79b031b842ae3995cb1bc7694b0d471623ff8e3844c8001093184d8f2314b0261b052c28ff680ee7abad,
0xf48cfc26af152314f2e6cc03688ceb46b5649f4cc0c2136d8d9b3f79d61492c255d1de3e396e341c740a93a5b32a24c630ede3af1abb72edf8572f1e78c22b8bb7a3ff8192c26c791d70dc589212914b0261b052c28ff6c459101d00a026236fbefd0fec7f49653fb9fd2feb2cc51565b1e25a1699ae6b1e39756382b,
0x3f49ce939c563f5c8fdb1dfbf2eac77ba299571ccea109c4da50847b871ce990eabf3b85e140008498d70dc589212914b0a3fdb11645966aac6dbad9ad69291c003a81928a2f12d2b2d9ac6685ae68df78630c8197776e1893272590232c6f1da35786af313ef5634ca75f8e20d7089fa4b29a57745e8c3c9bc9eb93c,
0x26c4e0d125488b45b48976c8a2c1dd47bde74232cff2e904643dd963ff5529131ff51ff41819201d424c613600986c14b92204e888b232d335ac7816bb939c49313af9395392a7b2acf29e2f2cb717f16c9f4cd8dda377aea49612ef77875da68a996cb9a7334e9d593038df6172c2fb4dadee71d63faae755eeab8357,
0x136287fccebba8f84ffe9178117fee365acbdf2ba7eb3eaadaaf54be5e912de9b1a6d6378ee6274dd58ac35c227ebd773606109b5d0fcbb91c08642e3ff2444adf07cfc8752c807fd920274140c61361a0e3c8eb86e2c56d9db6c49094ded3edbed8a58130d8296144077fb622c8db1e25a56451d60b4cd734ceba43779,
0x124a094a462a1d6ad5738ef63b809eaea12617b77b4fb6fb75c37162b6db15b6940c542c24252d9145e25ad62b39a88d9ad6adead39b897fe6b5a5d29d3ed32d24d2206808c040400bfe36535ac66a5a78e41ebd67a4f473712dd6881e3ff35a19eda27ff62f2214523fb52911645926d901d365352d335ace685a675,
0x232dcfca13fefef18aa34a7fc714b903f3662e6db1b83dbd6ec4b10ded86fb4fb77b57b6db5c26c27bd7c8ffad0674941b56cff6813a0a061093150b0d070909488331f29ba63db64076d9145e358ac36534cd7342d33a99d7d3aea75cad27508de1903406e419c4bb86298bc899590f2ef5afc4fa664b29a461e4c44b,
0x2d07050309db2d3c451e699a3673d769a55318f1e0436410c5db7a7fca062a1612129cd33a810df061864eb89d7e3ae35355648ba8f7da7dbbda38a5cc5cbb6b6dc18dcd7362588a062a161a0e121296ce69ae60985dc49a7fc8971459d7486ef3243121db19d789724b17aed06441dd90e49a31a6535f17745e912c40,
0x53d67aaf46ca69596c8a2d7304c2ee242a87cccffd98f28186838d70dcb6ceda2e762ded3edbede0cb12425228f34c1dc87bb3a6b85d3c3b1965cefb1e38155087ebdf61b9cc3c6d1e67354abbd80d518bd559656c5abfb98ed1875e6747a0c0c94a6cc542c0d69ad03b663cfb77b6fb62e5db5b6d8b831b9ae2c49094,
0x2be0bb890810b8558d1f759a0e35c371620a2909488b23145e25ae685a669ae60985dc48550f9b31e0c21377da7dbbdaba1f96043218b976d6db831b9ae398fd8962d9fff31f75b35a076a7fd21a2a0a3fb52870b03110663e5374c7b6c80eb251459ad67342d1b1e048bdd94aa631e65df20862edb24b622f771dbd57,
0x350b184d8f236d9db6c490940261b1a1c0b8b1e14409d111645e25a56451b66b05a66b9abe9a5a3fde5eed572442c78e297207e6c8f6f5a37b61709b09ef5ea3f91d8921286ca6959146d8cd6b39a969ae60985dc4855f791b9d4728186838d70dc589db6f69f6df6f92edb6c490948a3cd64b645f0f72091a2d9a026,
0x542d2c6348f0ed0e85b055c72959e830ace4106e95d422e67ce6e39b2c5e4772d4a59336fac8d74429a70dc886383b7ef7017abff57273bb1bb9d5ca96ed5e4f579c1bb021be0de8baef2c60ad861e96d52b8edeabc9d713afc75c9abc6ac6a6aacaab1e64539cffdf69f6ef6922163fc9638a5ca0c0c97a8e50308498,
0xa0c6d52381924ed16a453c453fefaabc87bb1176d1eefde28e11ee17ec89426a8586838b6db12425222c8c316e4d2922f479c79e791799795c1d54a47020e685a9699af6acb0bc892c252b3322d928a594983e198a6f59c8e7a922d8aebeb28f4b3d74d2b52a5cc988562dff88b92ea9771c72c81708e446e1785fb3,
0x1e685a783624ffb32ddff29acd3c1b319385ccb702ffa43454250e16222c8c51e685a66a5af9fff21bf644b296f3fe21528e1a3f98fbad9ad73fe04c36343817163cdcd7162f2214592f51c09d0d070909488b232d335ace685a786b98268a2b9ffeeb1ca9c139c25030cbf3d2cc78d4e423dc2412b681438990cb4aaa,
0xf3a6748ea1d4e48e75a31f3f267ccd3649f82af8752c81d5a67eaba5ddca54a42e7097c50bfe90d150842802250e1626063a2232c7ca6a58f30d08143bd47668d82d73514758f0ac7b9dfcee47731e04a51ff77ff98f4f42e706bad8b1eb14d6a91e075928143bd4794d0274140c542c341c24252232c7a58f66959ac,
0x3ac563c0b4cd4b5cd5b26f7f9a577aaa66a71f176729c06854cb0bc98c429b78a317ab358532b3325aac5bbfc2adc4b6acaa559b8efa5ab72adf245865c53295e7961ec375a3d92ce9c8fa335886c029a376b2343322ce4b096e2cc597a67a70b2164cc7d53cbf94dd5d4a96fd24490ab59851503192be9095be3268ba,
0x3cd17670c331a3503cc1a531e373a8e7dbbdb839e07384657ac714b976d6da29767b854e2b8b6258828ff680ec276b13c4ed13b24ec0fcd91edeb46ff2e940c542c341c24253c87913e998928254faebb9fa011eede2b1ae30b96565f99b5a9b2dbbd1e6db2b0261b3acc09d11017db7649df5644ce0ec0b2b1f000451,
0xc440b224c016fb6082b72dc609559525515055e539565195a552ffcb49db6c78e685a668d833fe135d7f92ffc405f6dd81f9b249df563dbd69133838dfe5d2b1fac669e05ac64e1732dc03e2ffa2ffc27607e6c8f6f5a37f976a161a0e121291017db7649df5644ce0e563e28f342d3c335acb62b39eb0d1f620a29094,
0x104cf1da309f0a63f086373a8f287b0a92e4977da7dbbdb863fc97000140c542c341c6b86e2c56d9db6c49094b71231132268be150fc26c21261f33d009d014622c88b52d334f0ac4a3cd15f75625158d0440306e712c43fae299577bf7e6c4d81b01f19349ade7a316e24be37e24868c254210a0089438d8589818e8,
0x14fef2d272b0c27c370f79a4c402ca85848ca47bb7b6d8b0108000d86c1bc4fd912ca5e70fd63edc22644d17c2a1f84d8424c3e67a013a0dcd7162484a051683888b22d63d3b50765a7856451b60b4cd734944d856b773979f4398eba88af77db82f52fc187943d8600002742126309b0f99e911645592d251781699a,
0x4dc58828a425222c89b128b35ac969e159146d9cd0b4b1a0d01c930e2fb25f9a1d0be1aeda800009d0743a126309b1116459a96907558947586ca69e05ac42ee5b0fdfd072a326fe364367ab7ac813a0e87424c6136222c8cb483aac4a2cd3c0b54ed9000afe2f53f53cf08a96fca04afa58c1cc6942a3792a33fbca7,
0x69119af8d1e736f0273684aa0b5decef5f591ac7c80d9a9ffa9617928c5eabd094d5e4f52b33256595b64495bcb19442cacd5c9ab8b57cd5d3565b5e4fdcc768c3af211ee1c6daaad257954997fdfb22594bce1fac7a91eeded9ac7db84478b2268be150f4181882c21000013a0a061093150b184d868387ccf4d8b5c,
0xb35ac4a2ac7816a4a630f26257d2152314731a51592d39259b49873f5eb8db0419e8f301d50f3ac9149102742126309b0f99e911645e25a66907558947582d439010bd4fd408bfb9fd4fe92c9ed71fd0fefbf6c2f090769ca09a3ff36755b55f5457febd5d6d56e5ff074faaceb69e485e885e7a352754cf18b617aa5,
0x7ee7f7564ae9faab6abd7a6e9ba1a38d8f0a311646288b52d334f06c4a36c567352bffabff1a3c65f830e04e8424c6136222c8cb494558f02d334199d172d0fb6d985412abfeee1132268be013a1f33d222c8cb494558f02d3359a9e1ae2f75e93d1cdc4b75accb5d6707ff6e1604e83a1d093184d888b226c41da6a5a,
0x9b1288b4cd438919edfb0b3e8a9399c77e5a3d05d95167efdc76ce96d7010046e91c799f2d81139023bc6e916f876170e08b4728250f1982a151bc8356184ad6e1ef346487c272f646d4181882c2818a8581cb40c68f563dfb22594b9b1e6e6b8b124251a0e2627113089a44ca2642000b7acd97df4faa97cbd1a6d62b,
0x4d8cd20eab29ad60b5cd40af867b8dccb418d1622c439216071d834e30c9b90d709f04e427413b09984f4270a38bd8b315b405841d34c200036251064f5caf078f6780586c4a2053afc39a6e1879311ae722a4628a230a2b2dbd48f66da7fbd3818fe91ecfd009d87811d84a1486aaecd34b191164506016108001e25a,
0x2590810b8533dce6d80c94bb9b5ff5c215108dd7fdb3b0100548b61287e6e36d549a39afffdcdbd7fb8d96b2f7cae9facfaab6abd52f97af4d8d36513489844e2274dd58ac9870d717baf49eaeb4e0ffedc2d0601610800009d0743a126309b11a3d58f7ec89652e6c79b9ae2c4909468380d1c6c785188b22f12d251,
0x80196928ab1e3453c68e173f880c231f1bfe9bfe90d150509438581888b231479a1699a9696338f6f5a2fa9df878c6546ff2ee136222c8b35ac96928ab1e05a39ee37acff9c1ffdf5ffb85e68e363c09d08498c26c4459166b5883b2d251563c0b4c59c820dcb43edb67b177409d184d87ccf496928ab1e29bb5f075,
0x845a38533dca04a5dce3025d51c2a3790c379a3243e1397b236813a0a061093150b184d8c0c4161544ab495c2834c0ef06589212983af12d1b128b34ac8a3cd676c9272995707c197e92de671f4d165bfe84987a1c09d184d896928ab1075e292feedb02742126128cb4ac782dbfc1acba53a7da65a4c0881a0230101,
0xcae4a5b84f7afad32c0e409d08498a858c26c60163f644b297c18dcd7162484a341c1544ab495c2834c0ee0ead8f7866928ab25a8a283bac36676f35e95f0d17a71b97e9dc56fd859f224ed313c99c746da3d05dbd8e4fa66251e49412eea8eac0487d843c4adf3aa1f3f2499808023748e796c0add1383a9656170e,
0x11dffd0f3cdbfeb63d093150b0fd912ca5f063735c5892128d0705512ad2570a0d303b1054bc1d969075e2289b33b79a169288417878e03cae301a52d2292204e8424c79e5b1f1054b969077582d3c4b960f1ecd47011a7dfbb3c591345f040c21e5ead740947c2c2f22b332288594b6bc9fb98ed1875e4232c35bfe503,
0x1d09b38e8db236e14728cffb5efa78ad01005ff9f89b17cf13ac24f9a8636c4152d89e7bc5b846587f34598292b8578968d89445ade1d5d4ba6d1c750b5c3610aa0a00a11aa5a4f98b4a072b92967a352742e2eb78139b4257d646b1f3fd4b0bc95e4f52b332cb19442cb4d596d793f731da30ebcce8feecf1644d17c,
0x1b8ce261ff5a4678b38a338333798d29e2663eb7f9bd4a96fc9baba9b8ef94d975257d245585b2e099585dd18e69b93697ae3fe6cf52b367235ce5b1b367ef3dde7585a72ecc5f63f2741e3d9e01652570b44d030f3d2d3c1b128814ebf0e69b861e4c46b9c8a918a288c28acb6e2e9fabfccc7b4e13e09c84ec26613,
0x2fd912ca5813a0a06309b0d070f99e839681c02c2a895692b8506981dd70dce0cb12425220a9783af12d451565b1289b39a16b3b49478ac93301005e144eb0ad250c6d08cb0fe68b3052570a6c4a24a3c5649980802b4bc289d616effa86369eff878e03c4152fcf046587f34598292b853625116b95b8a67d3adf3,
0x45a972c1e3d9a8e7dffeecf1644d17c1021739b603bdff42e2eb4251f0b0bc92865666582a510b2abcc3565b5e4aa49313a8b6f2a7b62f254eac5f65587679e2fbc5e596e2fe75fe2de18f1bb46ef5d77bbc3aed3454dcd399a74eafb0b9617da6ceabdd5706aeb438354fdcf56755b57355f576dbfa4e749ce2b5dff,
0x24d3f52e6e4ff881a0230101002ff8611fd2d7346c784a283b4d6b19a564e0f4a1bf60a8de7dc024147c0aa9ea3c0783176d9241ff9544ab49034dc2a40e4d1505103a94d0270b0311054bc1d4a39da6ce685a9dff421e256f83e7e43a96429c72dc76f55cbddaae45f0f40ffc09d08498c26c44152d9a4a2ac78b6451,
0x4b478a22d1b33b528f34f12d2b1077596ca24e427ff5b71d99607248f6ffbd0f523940c542c341c11f7333359b59759f596add583647b4d966cfe8126127d71b6083b85e68e04e8424c168f84d888ad1f075075289b159acb64517816a5a2c5849ffd6141e9b72eff9ad6982d407203abacaeb74ce2032e94e9f69969,
0xf0e08b472827cd2878c097547c150a8de41ab0c256b70f79a3243e1397b20c0c4160e5a04c06914c4e226113489944edeb365f7d3eaa5f2f469b58ad347fb9fdd592ba7eaadaaf5e9ba6e86b84648fae36c10770b02742126309b19a3bf644b297c18dcd7162484a548e503150b0d0705512a834c0ec4568f83a42050e,
0xba6bd36503289a44c227113a6ecae30186b8452969149130418059eb8db041dc2f34702742126309b187fefd912ca5f063735c5892129523940c542c341c1544aa0d303b115a3e0e9081438b47969e228a513620eab3599dbcd0b50e2467b7ec2cfa2a4e671df968f4174947b3f4b6b808023748e796c089c811df0ec2,
0x7d71b6083b85e68e04e8424c613635c373832c5523940c168f50b0d070909488ad1f075e25a4a26c41d56451e685aced9fcfe61a128b35687c2142a7c3351af665961790af00dcacccb827213a09e84ca2165851cb6bc98ac93301005f7389d610ed185435e7f37c5b8465871b6aa23ff4d1fee7f7564ae9faab6abd,
0x70950842802668f03bb0b13031d1115a39081438b47c1d4a283aacb645196b3b4d9cd3c0b5893e15feffa68ff73fbab2574fd55b55ebd36513089c44e9ba1ae113d1a93bc09cdbeb235ffaabc9ea943cb1e0aabcd3570d5aa5f731e4ce63b461d799d1fdd9e2c89a2f947fefd912ca5a01cb409544aa0d303a42050e,
0x1e0c712c509dac4f13b44ec93b2818a8586838484a790f227d3312504a9f5d74585512a834c0ec405f6dd9277d5913383e0e90f3d6a3d5bdc68ede3b61b23dbd68dfe5d19560583b61e3876f6c7c5136676962d5894758cd7342d3c4b56c50ff0a8de55e432c2218552b8ec6a6aac79914ec7ffeb8db0419544ab70b069,
0x4a00806118f4a1c6c2c4c0c7409ff9b128ab228bc734cb37ec151bc8120a3d4f51e0c5db649c7fe5512a8b01a521a2a0a0840ea50e16063cf445a885f6dd86cf5624efab1edeb4899c1d8178ed878c6551dbf71c3b60ed8dfe5ddb1f83a9473b4d9cd0b458b7866b58ac6598546f2af2fd830aa4890d40f316dca5846,
0x39edf52db47d1bf36251aa59f37d52f79bea96375fec79d8fbb1ef63c1c7938f471f8e3ed90e3e9c790ebc2f9b1e19a21d3d1f21ddd1f21d5d1f21d9d1f21d1d1f21ded1f21d6d1f21dad1f21d2d1f21dcd1f21d4d1f21d716f21dbe3f4e90890ffe80889a493ffc1dd6334f02d289fa94b9485ce12f8921a3095084,
0x32d0b8f4a2cd738f4a2fd4b9bff829f5ffaf67bc35fffbad5ff80d6f057feeeb97fe469de12ffc8a717fefa9de02ffd4a7cd4d2c647e696075e697fb5e697d23f34b691f9a5d48fcd2ca47e697f93169cffde2b90ef52f37fda966aff2d334d4b44df169a96ceb8e3eec7db01c79d8f7b1e4e3e1c7d38f471ff63db47,
0x18b1faa5ad2da9634b1d1ce97b4b959faa5b52d6963a39d2f6972afed4b5a59d2c6963a3ed2ee0fda9674b4ed1d1ecffc696da3ed2f4ffd075696313fda38d2ce96b4ba89fed1ce9634b1d1e99390ea3fff4a721d87ff3a2f33ff07ffcaac875effdf0bf52eeffc0ebfa97b7fe8b3f6c071f8e3c8756ffc52fd58d4b,
0x69bb9a597ff906790ec7ff9ba87fff8a7ab8fa2ae944d954bf7ff99ed9c7ed2ea96b4b1a58e8faffeefff6ffe4fff8fffcffe2ffe74b971e6fff645fa96affe73df58cd4bffaf5fa9ffb38f971f3a3de27ce8fd89f3a396c79d1f363ce8e229c8759ffd633b52e9ffe227fb473a58d2f6977d3ed4b3a5ad2c697b4b,
0x5553ffffdffff5abe5abfff45ee9a41df3fffbff3627ffe7ffab8f3fff66cf78dfff0dff9a5afffc48fcd2e7ffe31fd592d2511bff3bffe71ed4b171e3ffe75df7ffd6a7786fff522fd4bafff]

def selF (cs : List (List ℕ)) : ℕ → List (List ℕ) :=
  List.rec (motive := fun _ => ℕ → List (List ℕ)) (fun _ => [])
    (fun c _ ih b => Bool.rec (ih (Nat.shiftRight b 1)) (c :: ih (Nat.shiftRight b 1))
      (Nat.beq (Nat.land b 1) 1)) cs

def fu : List (List ℕ) := selF F FB

def cw : ℕ → ℕ → List ℕ → (List ℕ → List (List ℕ)) → List (List ℕ) := fun fuel =>
  Nat.rec (motive := fun _ => ℕ → List ℕ → (List ℕ → List (List ℕ)) → List (List ℕ))
    (fun _ _ _ => [])
    (fun _ ih w acc cont =>
      Bool.rec
        (Bool.rec (ih (Nat.shiftRight w 10) (lt (Nat.land w 1023) :: acc) cont)
          (acc :: ih (Nat.shiftRight w 10) [] cont) (Nat.beq (Nat.land w 1023) 0))
        (cont acc) (Nat.beq w 1))
    fuel

def decC (ws : List ℕ) : List ℕ → List (List ℕ) :=
  List.rec (motive := fun _ => List ℕ → List (List ℕ)) (fun _ => [])
    (fun w _ ih acc => cw 1024 w acc ih) ws

def mkB (cs : List (List ℕ)) : ℕ → ℕ → List (List ℕ) :=
  List.rec (motive := fun _ => ℕ → ℕ → List (List ℕ)) (fun _ _ => [])
    (fun c _ ih b i => Bool.rec (ih (Nat.shiftRight b 1) (Nat.add i 1))
      ((Nat.add i 1 :: c) :: ih (Nat.shiftRight b 1) (Nat.add i 1)) (Nat.beq (Nat.land b 1) 1)) cs

def BM1 : ℕ := 0xfbbfedef804137bb35812d4da4aea014bac847e040805a20a002088c08009b04804044be1181edde30d9ba70800fb4a5efffdcffcafc25301f7fbcf53bff7b9b4be608df9fde1020ffff869ffe0c6b87bf7f3ef12f45779a3cab43e9f9fededefffffffffffefffffffffffffff7ffffffbb7dffef7da8dff80a7e8ca9c81d57ffd0bff91b015684c0000000000000001ffffffaffeffffbff7e7e7fff7ffff7ffe800f8fffffffdf3abec01fff7dfffc300000000000000000000000000003373ff5ea6dfff9ffff8022002c2dd07ffcf8243fc27f00f5c8afff300f7f80000000000000000000000000000000003bfff39fbffb7ffbbffeeff7fffffffefeffffbffffddfffffff73fff77fffff7f6fffffff77f7fba5fff7f9f3fffff9ffffdfffdf730bf7cff9fefbf9ff9ab7f9fc2bff7c60112209f6702700cc5330e070fc307fffffffffffffffffdfdfffcffffff90ffffffee73ffbffb6fffff7fffdffffffff77fffffffffffffffcffdffeffffff9fffefb5f3fbfffff9e7f87fffffffff6a5e04109ffffff76ef775eff7f9b7e01bfcfd7db7c6c7e1ec00ffffcbf7fff5fffff7ffffdffffdffff77fffffbf20bfbfffbf16ffffa967affebfff5fffffffff5fffffdfbffbfdfffefffff9ffffffff9005fbfbffd7fffffffff3ffffebfff1f1fffff01fc0d81fffff9c1339bbfca28a07ffff9ce7

def B1 : List (List ℕ) := mkB (fu ++ decC (sa0) []) BM1 0

def BM2 : ℕ := 0xed978346123410a8151425f6000153a8600daffffffffffff881c02283c8fc8800108cc80b4428cc0006000014350c86440140404c007000105020211d80018a010080205020000430c0a6ac1803422541065121e90e0040043b34010d04000e80008200070000004a202002000c080009000040409a1181ed1630c1ba50800e94a56b6fc054420405201f7b3cf53bfd7b134b24085d9fd01020e500849be8084b87007f20b12041668a34a04368e1ee4800ffffffffffeefdbfff7f7ffbfbf1ffffffbb6dbeef7da8d69808368ca9c819130100bff912011680c00000000000000000038cb2ffeffffbff7e7e5fef7ffef7ff6800787bdefffdf3832001fff000ffc30000000000000000000000000000000004080487f78fbdd8022000c2dd07ffcf80000407f0071c8adef300e7f80000000000000000000000000000000003afde19eadfb5f9abfeaeee7fbbf2ffefebdffbfdfbd4738bd3f327ef47c79f86741e7cf4f47c7fba5fb27f9f1fffff8efff9bfedf720817cff97e7bd15e9897b91403fd7400002201206022000802008040b82077f9bdf9dfdb7fffffdedefe497dffb90b0fc30e813febfbb6feff87fff1fdfeffff27aedb105ffffffb7cfe9ffeffffff9fffabb5d319fffff9c1f87fffffff0b081e00100fff88d76af775cdf7b9b7e00bfc7d3db7c6c7c1e800fef6c3b4fbd5f3f517fffbde3ef5ffff37affbfbe20bcbfffbf0465178824afae0fff507ffbcfff0c0fff1c399045c1b619a2688fff3ffb9005dbfbffd7ffffffbff23affeb93f0e17f6ff019c0481ffbfc841331b3f8a00007eeff9ce3

def B2 : List (List ℕ) := mkB (fu ++ decC (sa0 ++ sa1) []) BM2 0

def BM3 : ℕ := 0x73101c200001400780008c80200ff0000000000000000000800000600c804900000001201a0000002000281120024080040000c00004d10420000600100000280101031000215e2540881023c0b6483000000000000001400c2000040202005aea7f3fa2cfbf081c0020248cc0000100400094020880002000004050c8640004000000070000000202010000102000000001000000030c024201001002440005101090a0000043b34000900000e80008200030000000a000002000c08000000004000001181c90430c19200800694a00309805000040420070238343af42103432408481f50002020000481a0084387007f00000000648a10a0422040000000ffefffecffaa551cfe7b79fbe930efefffbb6dbeed5d888008082484a98009030100bff810010280c00000000000000000038cb2ffe3fff8005e5e4f2f01c4c4040000606b5addac00030001400000ffc30000000000000000000000000000000000000007f0021000000000825c06fb4f80000007f0061c001eb10007f800000000000000000000000000000000032d9811c0d9a5590a3e20ec5eb2c2eb8b8b8b09cd99807388c230066705c71e04301c3870707439ba4fb07d9f1feffb0cfff19fe5d3200038fe9786bc15c0897890403fd74000000000000000000000000000000269929191fdb27ffc8dedcce484c79890902c302812da958a6bcb406fdf0f10e3fee20ae8a0053fff5412ce69ffefffffe1fff23b55111fffff9c1d8048c84f80b081a00000ffe08912022340d11a8870008684410830207c0c00062b08130d3c0b1f005ffe39626147ffc31a3f9f8e200c0fff8f0424150824212807db003b7843ff08087404010044412210824088fc28229005c932f7d72b7ffb0ff002df229370e13b0fe001804804a3fc04130183c020000726461ce3

def B3 : List (List ℕ) := mkB (fu ++ decC (sa0 ++ sa1 ++ sa2) []) BM3 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a B1 :=
  checkFirst_sound F fk 17 (dec sa0 sb0 2901 4056) B1 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg1 : ∀ a, EntriesSat a B1 → EntriesSat a B2 :=
  checkSeg_sound B1 17 (dec sa1 sb1 4056 4712) B2 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg2 : ∀ a, EntriesSat a B2 → EntriesSat a B3 :=
  checkSeg_sound B2 17 (dec sa2 sb2 4712 5331) B3 (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem seg3 : ∀ a, EntriesSat a B3 → False :=
  checkLast_sound B3 17 (dec sa3 sb3 5331 5734) (by decide +kernel)

theorem unsat : ¬ PEqualNP.Outside.L_meta_61837.LRAT.FormulaSat F := fun ⟨a, ha⟩ =>
  seg3 a (seg2 a (seg1 a (seg0 a ha)))

end PEqualNP.Outside.L_meta_61837

theorem PEqualNP.Outside.L_meta_61837 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 4293632 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hC, -, hs, hr⟩
  have hsub : ∀ x ∈ PEqualNP.Outside.L_meta_61837.rows, x ∈ PEqualNP.Outside.L_meta_61837.LRAT.Promise.repRows 5 5 := by decide
  have key := PEqualNP.Outside.L_meta_61837.LRAT.PromiseN.promiseN_lower 10 5 (PEqualNP.Outside.L_meta_61837.LRAT.Promise.gMask 5 5 4293632) PEqualNP.Outside.L_meta_61837.rows
    (by decide) PEqualNP.Outside.L_meta_61837.unsat C hC (fun r hr' => by
      obtain ⟨u, v, rfl⟩ : ∃ (u : Fin 5) (v : Fin 5), PEqualNP.Outside.L_meta_61837.LRAT.Promise.repRow 5 u v = r := by
        simpa [PEqualNP.Outside.L_meta_61837.LRAT.Promise.repRows] using hsub r hr'
      have h1 : (List.ofFn fun i : Fin 10 => (PEqualNP.Outside.L_meta_61837.LRAT.Promise.repRow 5 u v).testBit i) =
          PEqualNP.Represents.oneEach u v := PEqualNP.Outside.L_meta_61837.LRAT.Promise.repRow_eq u v
      rw [h1, PEqualNP.Outside.L_meta_61837.LRAT.Promise.gMask_row]
      exact hr u v)
  omega
