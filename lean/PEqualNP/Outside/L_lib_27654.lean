import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27654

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

def E0 : List (ℕ × ℕ) := [(0, 7), (0, 8), (0, 11), (1, 2), (1, 22), (1, 25), (1, 27), (2, 32), (2, 37), (2, 44), (3, 15), (3, 38), (3, 39), (3, 46), (4, 14), (4, 34), (4, 50), (4, 53), (5, 19), (5, 40), (5, 45), (5, 49), (6, 7), (6, 19), (6, 22), (6, 40), (7, 42), (7, 51), (8, 38), (8, 42), (8, 46), (9, 16), (9, 18), (9, 40), (9, 45), (10, 16), (10, 22), (10, 27), (10, 40), (11, 13), (11, 14), (11, 15), (11, 17), (11, 34), (11, 38), (11, 48), (11, 51), (12, 26), (12, 45), (12, 49), (12, 52), (13, 23), (13, 43), (14, 52), (15, 23), (16, 28), (16, 47), (17, 49), (17, 52), (18, 24), (18, 28), (18, 54), (19, 48), (19, 51), (20, 31), (20, 39), (20, 44), (20, 46), (21, 30), (21, 31), (21, 35), (21, 39), (22, 42), (23, 30), (23, 39), (24, 31), (24, 32), (24, 44), (25, 42), (25, 44), (25, 46), (26, 36), (26, 50), (26, 54), (27, 37), (27, 47), (28, 31), (28, 35), (29, 33), (29, 37), (29, 41), (29, 47), (30, 41), (30, 43), (32, 36), (32, 54), (33, 36), (33, 50), (33, 53), (34, 43), (35, 41), (35, 47), (36, 37), (41, 53), (43, 53), (45, 54), (48, 49), (50, 52)]

def vcl (v : Nat) : List Nat := (List.range 3).map (fun c => 6 * v + 2 * c + 2)

def ecl (e : ℕ × ℕ) : List (List Nat) :=
  (List.range 3).map (fun c => [6 * e.1 + 2 * c + 3, 6 * e.2 + 2 * c + 3])

def CF : List (List Nat) := [[6 * 11 + 2 * 0 + 2], [6 * 17 + 2 * 1 + 2]] ++ ((List.range 55).map vcl ++ E0.flatMap ecl)

def asg (col : ℕ → Fin 3) (x : Nat) : Bool := decide ((col ((x - 1) / 3)).val = (x - 1) % 3)

theorem lit_pos (col : ℕ → Fin 3) (v c : Nat) (hc : c < 3) :
    litVal (asg col) (6 * v + 2 * c + 2) = decide ((col v).val = c) := by
  have h1 : (6 * v + 2 * c + 2) / 2 = 3 * v + c + 1 := by omega
  have h2 : (6 * v + 2 * c + 2) % 2 = 0 := by omega
  have h3 : (3 * v + c + 1 - 1) / 3 = v := by omega
  have h4 : (3 * v + c + 1 - 1) % 3 = c := by omega
  unfold litVal asg
  rw [h1, h2, h3, h4]
  cases decide ((col v).val = c) <;> rfl

theorem lit_neg (col : ℕ → Fin 3) (v c : Nat) (hc : c < 3) :
    litVal (asg col) (6 * v + 2 * c + 3) = !decide ((col v).val = c) := by
  have h1 : (6 * v + 2 * c + 3) / 2 = 3 * v + c + 1 := by omega
  have h2 : (6 * v + 2 * c + 3) % 2 = 1 := by omega
  have h3 : (3 * v + c + 1 - 1) / 3 = v := by omega
  have h4 : (3 * v + c + 1 - 1) % 3 = c := by omega
  unfold litVal asg
  rw [h1, h2, h3, h4]
  cases decide ((col v).val = c) <;> rfl

theorem sat_of_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) (hA : (col 11).val = 0) (hB : (col 17).val = 1) :
    FormulaSat CF := by
  refine ⟨asg col, ?_⟩
  intro cl hcl
  rcases List.mem_append.1 hcl with hu | hcl
  · rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [lit_pos col 11 0 (by decide), hA]
      rfl
    · rcases List.mem_cons.1 hu with rfl | hu
      · refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [lit_pos col 17 1 (by decide), hB]
        rfl
      · simp at hu
  rcases List.mem_append.1 hcl with h | h
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
    refine ⟨6 * v + 2 * (col v).val + 2, List.mem_map.2 ⟨(col v).val, List.mem_range.2 (col v).isLt, rfl⟩, ?_⟩
    rw [lit_pos col v _ (col v).isLt]
    simp
  · obtain ⟨e, he, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h2
    have hc' : c < 3 := List.mem_range.1 hc
    have hne : col e.1 ≠ col e.2 := hcol e he
    by_cases ha : (col e.1).val = c
    · refine ⟨6 * e.2 + 2 * c + 3, by simp, ?_⟩
      rw [lit_neg col e.2 c hc']
      have hb : (col e.2).val ≠ c := fun hb => hne (Fin.ext (ha.trans hb.symm))
      simp [hb]
    · refine ⟨6 * e.1 + 2 * c + 3, by simp, ?_⟩
      rw [lit_neg col e.1 c hc']
      simp [ha]

def sig (p q x : Fin 3) : Fin 3 := if x = p then 0 else if x = q then 1 else 2

theorem sig_inj : ∀ p q x y : Fin 3, p ≠ q → sig p q x = sig p q y → x = y := by decide

theorem sig_p : ∀ p q : Fin 3, sig p q p = 0 := by decide

theorem sig_q : ∀ p q : Fin 3, p ≠ q → sig p q q = 1 := by decide

def c_Kw : List Nat := [
0x86006c00016128000298680a812e2585c0ad1180f07286b0f22787588a0ee4502d8b01302740000026a528110002923bc000230c8250a402018a514028291220987d84302c1041d94701a008050e702e0040205100c03c0381f03a00c5a8680100309281e0000486b10a20e0ac0002f0380386b85e0ac2cc0481302251897110,
0x80000000000000270000001370000009b0ac09e3f855880072408690da05431c600ff1ea3c48e8580ba21c730c41243f44e12a22a02c618db2060d42f8002624cc0013017243c8988125a37c9089f1b20009612b20c37841000174224700ea1b0284930e9296508719411901086e9081f048c000002160005a0ae0202143a0c2,
0x8cf1da464720fa1943b8240c10882d8170380ce0687e09a0e42904804e08e2187608409a3cc230570984d09900000050c000c61403343e06122c1e82a0780004f80000027a000228761443301f0aa2520b400109000000869400004fc860000fc0008d0be00020c8b88e2483dc589270000009e0000004ec0000027400000139,
0x8f221c46c7b04923e0643d8d10301485905a200234910f9000370258991780d06587d0ca24c3601b1161001203220a4bc8890117a1bc1803a12a23c6a8270621c44409b066164368250dc1fc298280aa1a41f8730e0128649180ea3505d8a30c629c0a8d31d0084578b72383d0529040d41705f86206e0f454850028480708ce,
0x91e000198a2000000448710f0]

noncomputable def c_K : List Nat := unpack 11 c_Kw

def c_P : List Nat := [
0x80e1280085787b12e1e4000921802b03995620c14c9f85527c4187d0901684148808d230144a600011c4205b95527a1a89680027a5509e06a25a000959532761108780026a5489d04421e00091951272110878001ce5409c04421e0006794f26e110878000ba5389b04421e0002b94d26a110878000a25309a04421e0000194b,
0x8e91e649495953000318871201e81f0410a21f81285b0212b202c3d8eb0fe1148502518000c8685b17e13c0010e0f82f04a95802219c658651f82b80703a0362ac8a8391861b80e8732ac18c5091c00847c288ad048358048d51183e00a8fb1782e0280d90863041b8bb1f6000900fc16c0f03809210a55c018bd04e2fc278aa,
0x8c507a218000c61e8288250201802b03995a00847c2891d14235804862022364360671961947e0ae01c0e80d8ad0a42ac8a8391862f80186e03a304540730f2258010952b0354168bd032200038852ae24c1e0c20003140d07113e5201114b22251c3a1141202780f11311a2845804c05413c5e83d2384b0620f60804a45c911,
0x8a2094080390392ba0b81f8fd082318790400c80447b91c0ce244000421e81881e95c12044c6f9152220882a94a0440946b94913e3d82007003a444780f30b81bc618001e80803914607256c200f30b83dc6b8380360902a83b1e808c6f9121204548b04e054134580a003c4447789f0e851811149034310000c3078248ab14b,
0x94b18a25c3c83d10c000630f4144128100940e657c3b86e03a248ab8711ca0e80d8392ba0f4ae0732b418c5091c00847c288ad048358048d51183e00a8fb1782e0280d90863041b8bb1f6000630422403d0510fc0942d8100852bc4588a09009c0a8898df09a2c011055140078128d713e1d07b04028c56c888f01e6170000f4,
0x8511b21b08f00415c0388e8a11562a43115c07806c1d960000108900f41a81c81c0ac2c20108f85123a2846b0090c40446c86c0ce32c5700e1564543701d0e2394328fc0004806a0721580ecb00401e61707b8d707006c120550763d0118df2242408a91609c0a8268b0140078888ef13e1d0a3022292068620001860f049002,
0x93203e4c45d0a003c28cb109f0e851811149034374118c400030c1e0922ac2b4120d6012354460b104c3e00a8c106e3642194b18a3ec5e0b80a02ec7d93d2a8000630e421c108900f40f8208970850e62d87e16300a2d44d0b30e03300b0e201832c198e11a03244913003e368009331a637c310001c84b8580dc146588048d7,
0x8231ac024620001aa1b46183c154038491561820dc6c84315e1ec000c61c8480970850e628c561650023743d0df0f8388060cc02c384438c90b02c0028b30724780211d162350048d70482b0ab093078308000c5034520111470e836c0a0c106e3642194b18a000630e4240214398b419427cb215e0425642591927424c9f91d,
0x8a32cc27cb20cb094508319451ea2d44712f20e5046394b18a4aca993d2a8000630e42403d00d8850e63f4b387a1c40306e0011c221c6d831160014610001660e46283623c0104a00223a2c4498131a80245e0031ae0905f8521585946f8621820dc6c84312e1e4000c61c8480970850e62d051966128470020b02c447c288dd,
0x88225c2145b0fc1445a80f93323a4c45d13e1262800f13b23227c9313d2a8000970a20965a431943090514788fa02a420aa8f90dc2d8b18fd2ce4bc8394118e000630e421c108900f40f82384101b10a1ccb40c425a2f4948b909c0a81015f12a0d8259191880009d0931862289f91d28c0889901f29245c988ba09a2c05001e,
0x8a11601301504f17a4b0621291724447492b2a6000720422403d0390b4194288250ac0425b0000c311431411946044370b114b190288b514913e1c00e86f1860e0b08ad048358048d51182c4130f802a364218fb1782e0280bb1f6000630e421c108900f40f8208970850e42d87e16b2bc084ac84b2d20006310e0844807a07c,
0x91f0722c8028b12da12cb48001c8108900f425c360390b4194288b701e13e050508ba1b40049801f1ba1e8998bb1be1f07100c19805870887192160000e425c328510b12da0046e87a1be1f07100c19805870887192160580051660e48f00423a2c46a16107230c3701d0e227ca4022296444a38741b60508a09013c0788988d,
0x8050c4044598390ca1d4338cb23c0105700e23a2c45586d1a85bc278f61be188a58c825654c000c61c8108900f425c360390b41462b0b80001862286282328c0886e16229227c588940e00748e0040de30c8f8510705846b009296320000c61c8108900f425c360390a3158350b795d0705841096c15a0906b0091aa2c48e004,
0x9471983500486e03a35c120710c02b0b814b19037c310a22dc32c251420c65147a8b511c4bc8394118e000630e40844807a01b1b01c87e9711884a44112d102128150240aa134468231be084929121203c8201151fc3dc8e03c0360ec7287003a4447786f19851811149034310000c3062368008dd0f4388060e110e0e44d8b0,
0x80018c390871201e81f04112e2802d84a0fc0e65d0af8212b212cb480018c438900f40f8208970b61283f0398a22e618ca184828a3c47d0152105547c86e16c5ac7e9710e65a06c84325e41ca08c70003187210e0844807a07c11c2080d8852e41e87100c1b8004708871b60c4580051840005983918a0688f0042900888e8b1,
0x8ad2ea1ccba0952b0000630e421c108900f40f82089714016c2f06a0fc2ee574109590965a4000c621c4807a07c1044b85b0fc0e40e45117600425c540930ee3000186e03a2fc290710c00005e0940e42b4ba863286120a28db1f4054660161960cc7c8261921609801f160588998d31445cc6e8231880006183c1240084b879,
0x8b112830c1e11c0082480111f0a252c628970f2358048722e23642c8fc2ee254ac0d505a2f40c8b70e2200038852e45046392f20e4aca980018c390870422403d03e08e10406cbc063286120a28db1f4054660161f2098648581605886e8231880006188a1960cca302226007ca58c826634c5117629227c3801d0de30c1c161,
0x92228018c680e6286120a28f11a64847d01510801c841551f21b84087116c5e40d97819e53c000c61c8438211201e81f0470821f84b8398a22f40645e15810001c4a17310a58c000c61c8438211201e81f0410fc25c1cc510b62f22f42702a258310268b02522e45001e04057c4f8740965a4a3022146588a481a1ba08c62000,
0x8e628a388698f703c2c86583303a3709801f26634c5117a0365e06794f0003187210e0844807a07c11c2087e12e0e65f0280bb2082e45e1081f43e80a9052343e48f1402ee354168bd032200038852c6000630e421c108900f40f82087e12e0e64185b17b1342d0b20cc02c2780f0cb0662845d13003e4cc2081e1643244c01d,
0x8f40f8238410fc25c5f8730d31ee3447c01e1644187d01d1b84248213003e2e8281331a62e45e0a22ec3e80a8382c24148d0f923c2b4ba9402ee254ac0d505a2f40c88000e214b58cf29e000630e421c108900f40f82080d0fc25c1c85b17d1303200b1400c63344d1430902d0b30fa02a210038f90dc204388b62f641c7c0d0,
0x826000390641441b83e4bf81a188000a40221860c4a38cc1b40043701d1ba1e8388601c403056170296320708871445b8580051be1f05a89a1980586583326007c9984103c2c86489803a488a00631a0398a18481663506c84328a3c4699211f4054420072105547c86e1021c45b17d0e65f00d97819e53c000c61c843821120,
0x98200e2040c8852ae2f0ac0710a625001093078308000c5046370bf8f802a3ecc01451c40f4430970f2000630e421c4803e0821f83200f87316c6047d105234424821400c62e8281430902e45e1451c441c7c0d01cc34c7b8cf29e0000f8b61f6600060e11a038c380da0022c8028df0f82d44d0cc02c32c251420c65048f0b1,
0x90e0844807a07c1043f04f0c803e2d8c180516221c5a89a1c0030660161c61e8658641b80046f86214407850917290088a388a1b60c46100018a0d84a00212604c5e00317e1485600e1561b46a0091ae3fc598d41b210c608371f4054420071f21b84087116c604a58c515e1ec4b8790003187210e2401f0410fc13c3200f873,
0x8001e81c8a41100480e0c28401ee4707992507806c100550763d0118df0003d012038226610ba8952b02f40c88000e214ab83d2b82b0b08631420e46191c0081b80e91f0721c44f8b200a520110b513451c4509307852c640cc02c308000a203c32c320c5046284530dc2fe354460b104c3e00a8fb30051471073304000630e4,
0x93d2a8000630e421c108900f40f8238410fc3120145888716a2687000c1980587187a196190000e41902c86e9881024b06202430a4a4411112461281514922e1345812b2a60007a04e0e40e05098701c2b4300af1961c00e8660221bc61863136000390aa0c80e4c301d0de330388e528c0881d01b2964441e8fe22824089984,
0x82a0962082688d2503108909025a2048a888048614888ef28c088a481a188000618311b40046e9882963206f862144078509870726183287523c0108e8b11561b46a0091ae3fc598d41b210c7d01510801c7c86e1021c45b1830e66080f0b203a4282c1090b64202787d27c24c9d8651923284f8a225c5f80d97825654c2b94d,
0x8e421c4803e082168360971310e6634aa8b60a0424908b925c34873106314344910cf29e000470ba288074c603c1240086100012a5606281a17a064a402210001ca387410a5904f01e1960cc508ba12e1e4a58c50003187210e2401f0410b40e62889898b1f44148d109242500318d21cc50ca00d124433ca78002884180e98a,
0x98f310370008c90b036c188b000a308000b30723140d11e0085201111d16251c660d40121b80e8d70481c4300ac2e052c640df0c4288b707331a32c1993003e000630e421c108900f40f82085a0d82644b8c71621ba08c588941880008e0041860f08f8511240086b00912a5606a82d17a0644000710a5985118b12e1e4000c6,
0x8391840005918818a08c000c61c84806c0c80e63006e9910062fc290c106e2b00708400e2ac3688105a350048d70a24780211d1282c0028b331e2f4098920042541b0c400030c451460445248b8dd14c25c3c8af0f652c6280018c3909008216836064073142640008db1a037c3e0e00183300b0e30e032c190001c83206e0b3,
0x8bd0962000387a0162141b87f08a300c90df0c42880f0a132025c3c80018c390871200f82085a0d813c320399930a42b0070be0062ac368bd0263500489200435c2889506c478020c40004744a0c30622c0028da0022ccc78dd32225c3c8af0f6000630e42402d06c0c80e63786019201235c120d51622b0ab11c00824c1e11f,
0x8391862b41206e03a3580487113e354589480444700214711447c1c8c20002c8c40c5046000630e40844807a0d81901c8a50dd32a1b46a0091546186b8510ca1d48f00423a2505800516663c1c1871ba298000e42403d05a0d8190138390a132863c590051ba08c588941880008e0041860f08f8511240086b00912a5606a82d,
0x8f40f83184708232e0a82588209a234940c42242409688122a220121850726185586d2223bc6a00928c0886b8510ca1d4a481a23c0106200023a250618311600146d00116663c6e9952963206f862144078509940e664c2787d27c24c9d8651923284f8a225c6389e95425654c000e421c108900f40f82085a0c61b04c8cb161,
0x9080382c89f09303e60c9d8651923284f8a203641c9719827a5502b94d000438211201e81f0410fc178390630b61a86640f9311b84cc6981c164288bc81f3021c8be8c913006c639402ee0007210e0844807a07c1043f05e0b618c3509719832c4cc2081e164074c61451ea3642c8bb2002d4470fc31206cbc0001c843821120,
0x83303a3707c8261921609801f160588998d30a25306794f000390480dc1f84b85199c17a4b06204e0544a45c84d160080af8a003c12cb492b2a6000630f41284b83989e14466ccc8fd2002e8280d505a2dc388bd0962000387a0162147687f1063c01d0ef1c02e47608e32e000630e421c108900f40f83b04119a2121648505b,
0x84f17a4b062129172080ae9111e00e0b08d50da2a8070ad2ea1ccce84b2d228cce12b2a6000630e40844807a090178250570dc2903f09719e0e85181109e33652c6280018c3d04a14825c2883999d20c154860532164207d08e16841c7c08d230340730b630034c7b81e1644148d01b18e500319451b650c240cc02c3e80a8cb,
0x954000390870422403d03e0c61d86808305521814c859081f42385a1052202348c0b63003e80a9071f03e4bf8d01cc514710d31ee0785901d2141608485b2104f84993b0ca3246501b20e4b8cf13d2a815ca68cf29e144a60001c8108900f41202f04a0ae1b8318a40fc33e088a591128e1d08a09013c0788988d1422c02602a,
0x8592140705901b18e07c7b9400c63487314321a3447c1061f44248605420c1c8ba8532162b00708e1682ac369052202348c0d40122d8281451ea3642c8bb2003f0cf949034374118c400030c1e0920042bc3f097150300018952b02f42587a0162448f87f1063c01d0ef08e35c5a8bf0cc2e44c882334144a60cf29e15ca693d,
0x88a1b60c46100018a0d84a0022963144b879000318490dc13c1ccd106c15c0386c17015a1803801d0de3303987928c0884b0022920684a836188000a58c81860c45116d1b4004580051be1f05a89a1980586583326007c6e988000318720422403d0490aa1643209912e34234c9901f1446749786527424c9f9080b4424988dc,
0x822292068620001860c46d0012963206f86214407850987072618399a209e1f49f0932761944f8a225c684998411ba6200f0b21922600d8c728018ca18481663509595327a550000c61c8108900f41242a8a201c0c83ecd20091aa2c46c86c2380105700e23e1d45683d0004806b0aa0ca68c0f0a122e28c3114804437800947,
0x8991202d04119711e0b02f0d50c20ac0c00802e2b48c02823628c608450fc02c468cd0f63c80a8c11d86802e94e0004587a0c61c8438900421f81f0d3063286128a08c71945b40d0b214634c0f84126468464858000318720422403d0490aa288070590b125c6941504b104134469281884484812d1024544402430a44477946,
0x8fc34c3b0d007d11e05c5691805046c6909c03826c5210008440c7188a0ce224d38870b42644492b2a64f4aa05d29c000130fe22c0247a0c61c843890042350100798fd1ee4481f02e054174208d1052480000261e8108449a7318070d21451e23e80a865346420aa8f90dc2ac138930262d8280bc0062ec670d716a2fc330b9,
0x88122a220121852223bca3022292068620001860c46d0012963206f8621440785098709e1f41c98627c24c399a21ba6209d86513e2886485825c694580051660e48f0040ca68c8e8b115609c498131a80245e0031ae2d45f86603a6304119711e0b02f0d51821143082b0fc02c0c00828a3d46c8591764005a88e0f63c80a8c1,
0x81c0c62845888713a3cc8e0041c0030810420721708f8681c61bc808f91e41005300611019c7b8ab1522a8459010ce0a4211a810e1684c88914a1e09e9540ae5346794f0a25302e94e0000987f1160123d0630e421c480d501d0de454388531540384a00215e1f84b8a80002b0490721826a41504b104134469281884484812d,
0x8d11f05147a8b511c4187d0fc02a414880f90dc424860b60a0150830b91d814c8588e168244940601aa17c93816010234668151823b01d0f11da2ec7d88400e3ec7f88316a358d18ab04e2040c8bc006304d48ef0982fc2b07c0161cc4307f1460645989317c1ec7583c0364681410a04a2b41e83b1f84647390d16c1900889a,
0x81e226234508b00980a8278bd258310948b9040574259692223c0a489f0e0074378c325654c000f40724b8390a2358674519622920686e8231880006183c1240084b8790003d0630e41604b84a07335624c9d86527e4209701f0b4424988dc0b2428998bb0382c8660161922600d8c703e3dc6583228018c690e6164014a190d,
0x89911219c220410fe2c8028b110e380060e30de298030a90a82943c0b505e480d500004c3f88b0091e83187210e0846bc138bc2b02a8070943562bc3d87235a0007a0c61c8438580ac0721f0971ae00030c450c5046518110dc2c452c640a23585244f87003a1bc618001e8318720b00724b8391ad04452c889470e84504809e,
0x8c102e49c7603a0bc3547891f0c24a02e94e0000607709136009c5e1581540384a00215e1ec4b8790e40743889f290088a388a1260f0a58c81840005101e18a08c508a61b863c648ca13e288971ae0fa23c8c028236348378c31380701c01b1362905683d0763f0800420c80441e95c20638c318bf11419c1f02e11269c4385a,
0x886154038391a915a0906b0091aa6c45787e10a0dc000661b03287d038124240970c136407c998bb262370660160382c86489803631c0f8f728018c690e6286434688f820c3e88490c0a84182990b11c2d08291011a4605b05028a3d45d9001722647e01510401c7c88c1020b46794f0a2530000ca1f4240970841aa6c404015,
0x8c136433ca7851298000330d81943e81c09217c3b84812e36807c998bb262370660160382c86489803631c0f8f728018c690e6286434688f820c3e8829102124305b0500a84185c8ec0a642c470b411a3347603a28a3d4788ed1763ec7e0151086c47c88c19e53c2894c0003287d0ee1204b86a9b31f81900883a03618c5483d,
0x87e0001981c0921822b0db1060aa4302990b2103e8470b420a440469180a25300009020c2dcda81f2662ec988dc1980580e0b21922600d8c703e3dca00631a4398a28f5286434688f81f8054830fa20a4407c86e2124305b0500a84185c8ec0a642c470b411a3347603a1e23b45d8fb10801c418b51ac0246a9b31020645e003,
0x90a0b04242d90827c24c9d86503641c971b427a5502b94d19e53c000d81943e81c09217c3b8330903722d0468cd11e3b07603a170140788ed1763ec000ee1202d8429b80a02ec800b91323f00a88200e3e44608105a350048d70482b0db08506e000330d81f40e0490b61826dc7e0640220e80d8631520f4430aa01c1c8d48af,
0x81c13a3cc81042072170808f91e4100440671ee2ac459010846bc7d8d41960c85900516221c7000c1c61bc530061b205c5a82f152150338442406a84385a132224528780000987f1160123d0630e421c6e80a8f91183f4800d40122e8280d716a2e44c88200e214dc0810322f0018c136e2dcda9071f0340730d31ee0785901d,
0x9a315a0f4320110c62848e004000248580be0cc4781c0801543b8481203786e4489b01de11c410071020b47d8d41960c86a0091640146c81716a0bc9000423a284310111ae0903283d1586d8428370002485801817c1988f0381826ecdc8913603bc260bf0ac1f00587f1460645989317c1ec7591a050428129191ce4345b09a,
0x8421c00306100023239c808a41c62546288b1340700801213a2b84b8690fe118098a521c6e80789c10e1684c88914a1e0000261fc458048f418c390df1b91f6350658321640146c81716a0bc901bc0002c05f06623c0e0400aa1dc248481bd11c3f00a8b400a3e4370b30642d8dc0ca372210038d90d83ec7f88316a2b8070d6,
0x8952b043c5709c03826c5210008440c7188a0ce224d38431563d8200f30b81bc618271ba3fc870870b42644480005a0247a09228c2803e0bc0726fcde8913603bc2607c0162ac138810321ec258bc006304dd8390b847c340f2080298030f71562a455067052108d38bf09e220338940040645988b1c62c44389307846814102,
0x83c1840006288b020048098961c86f80789c0000987f1160123d06307c1780e0901c10844047c9031e62203389c03822c8089b1ce108b09180502b4ba91b1461cc3c87e0162580107b1d6254ac10a04a21c2d0991120007f1160123d0860920f82f01c1201a8438e00a213c078971ac146320a502229227c3801d0e61e44b002,
0x8f418c1f05e1c41f0418da8d01cc2d8c00d31ee33ca78001203ec0f9c30360ec7e03d2b81900886317e0f8170001e81001c0660847081484234e198dd8880ce0645988b1c646814102084300019191ce404520bf09e2680e094004274570970d2438e00d51622c44a11c00821c2d0991124346791f0d0298030a90e42943c093,
0x80212e1a4870252163ac3d00b0fe28c0c8b32340a08c8e71340704e8f3204108808f911019c459010847086c8170ce110901c10726fc4385a132224868cf0821fc8f86814c0185487214a1e04983c28e228508a61961906e0011b60c46100018a22c080120262580789c1be060721be1fe438138dd27a5502b94d0000b48b009,
0x8051aa2c4588940ba538000b41003c00b0d623a7185109e03c4b8d60a31905281114913e1c00e86f1860007a1461400e4391c51264ec3293f2104b80f85a2124c46e0592140705901f38606c639400c650c240fa372244d80ef08e2080388105a5146d933176350048cc02c35c120c90b02b0db0b03762141b8c00062fc27894,
0x83c28e228508a61b80046d8311840006288b0200480989601e2706f8181c86f87f90e04e3740002d22c0247a0c60f872002121088474e306602235c1206507a0005a11e1003c00b06215a71c6a85f0581841588e1680600409119c234668151822e8280ec0742dc370ef08e2e44c8f802a208038fd0b2214218d80123ec6a0b2,
0x9451b64cc5d9200083300b11d1283242c13d2a815ca680023c248650be1dc24033038162724e10671960e4e28ae01c1ccab0ad38e18c5f83e05c10c8088a0ce2247c90008440c7989c03826c7381715a4601411b1463c4418c108a1f8058ab04e2040c87b0962f0e20870b4264448b50601043f91f0d0298030a90e42943c093,
0x8422022904d01c1226c04e8d20322cc8d02823223c7784c17e1583e1c81961906e0011b60c44983c1840008f86818a22c530060200486f8181521c8098961c86f8138dd1fe4380789c10e1684c88914a1e00002d22c0247a0c639424c9d86527e4209701f0b4424988dc0b24280e0b203631ca006303e70ca18481f46e46c817,
0x90a27c24c0e0b22761940d9070ae5349e954000078979cd1204447791522c5181104e0545248b84d16012cb48a003c28c6993203e000a513013c448971cc36a41c7c0b636e340730fb38634c7b8cf29e000490c10cc0e06c09003e72cde8ab04e2040c8bc006304dd8b13920e42e0f20803dc55867052108d38880ce22c71902,
0x8ca392244d80ef08e2080388105a350048d902e480020d70484744a0ac36c2c0dd8390b847c340f2080298030f71562a455067052108d38880ce0645988b1c646814102084464739011482680e08506e274570c0006438ac0bf09e1c42989400421c2d0991122943c00004c3f88b0091e82586f14a0f82f0491ce21216c84059,
0x92f0ca4c45d0dd14c4e8498a003c4fc3e8a31ec1381504b1044a06204d11a4b440912120090c29111de27c3a1460445244f87003a4547f07310c0f00d83b1f8190088b112818c5093d2a84aca98001e8378a50e20dc1981c11d39e074378cc0e6218a302207806ca48e10763d0891cc25e7340f9cb13e0506d0012620cc6e864,
0x81d318500319451e2420aa80003c5085d0b711c74c048d71fe354168fa02a200038fd2002147d8001b02087c0bb3a42c80d8c703a628a006328a3d47e01520e4b87d8bc000078a10f8172744088631521947e0aa01c0e80d8af0f60f4430000cc0e0560733a00145983216a0c0650161c8030668bb1c23406489226407c6d001,
0x8bb3a42e4e88f904c2c0029430942cc190ca02c3345d81f0823244913203e3680092f0ca4c45d0dd14c4e8498a003c4fc3e8a31ec1381504b1044a06204d11a4b440912120090c29111de27c3a1151fc5181103c0365244f83b1ca1c00e8733a02b4290830cc4f4aa12b2a60007a0de2941b8760660702d06c0bf3a82c80d8c7,
0x9d51f6350658320003d06f14a0dc060330381b0210970b33ae208940c40940a82688d25a204278f622424012185144078888ef13e1d08a8fe28c0881e01b29227c1d8e50e0074959530003d0a506e070280391d602c3345d8c91244c80f8da0024c45d0dd14c0006f12e194284ea8e01dc0e8471d31e23b4420071021c45b050,
0x8df07e52c358001e831c370180cc0e05a0d81082b8971d90a02dc388bb3a42000388316a358048d50da2a8070ad0c01c00e87310c0f00d83b1e82e4e891239807c2089f0284c80f8da00250c25131066374320df07e52c3580018e1b81c0d81082b8970f8196760238ee36020803890362204168d401235c120ac3a01c8eb0a1,
0x88914a1e04b8611be0fca586b1c6254868cf020048098ac01e2706794f27a550000261fc458048f418e1f05e1db30e280eb0001e85283703809c1c8ed0c70342c8a006303e70ca18481f46c4489b01de11c410071020b46a00903a3706b82426007c561d028a36c998bb0e475866016142754659d81f209864858160014599d7,
0x88105a350048d70482b0e80723b441c7c0d01cc13c3e8d31ee4f84981e39a4ec3292e3b22bc3f08506e300018bf3a83640b8b505e4800211d39e0e42e11f0d03c8200a600c3dc558a915419c1484234e2203381916622c7191a050408211191ce404520ed1e42680e07a0162745707f08c4381290b17c1bc3b89239c21c2d099,
0x82c0bc3543082b030020468cd02a3047603a1de11c5c89910401c428432822606c0091900586a8b11fa2386689a2380105a1c71ae090908440cc0443283d0ba538000801e0058310ad194478ee86823c71c5300616a0c054872000290400f002c188568e53b84007e0151741407d9c31f22305b9b51226c07784717226441007,
0x95511e0b02f0d50c20ac0c00811a3340a8c11d80e8779de2123c40f8e228818ca18481722f07d0151f22306a0090ba538000801243c038016078358900fc280360ef95716e74c5d9d210801c478e010611ca18481f4054000801241c01e1201f83607c01e1de77831943090514788fa02a420aa8f90dc2d8280bb19c2405a08f,
0x921088198088d70481941e8ac2ac1c80e83d2b81bc61863136000520f41bc388400921803c0380160840e4f0863286120a28f11f4054841551f21b85b050176338480b411e0b02f0d50c20ac0c00811a3340a8c11d80e8778471722644100710a10c6c1df0ba538000921e01c00b03c1ac480400fc280780670ba0a02405a0b7,
0x872160014540061660e45386823c0108e9c616a7886b824158038578cb07a244000a41bc388400921543c03801624019cf18641940586e0011922606d8d02807807000c1fa2387283019a268000de1c4200490f00e00589003c1ac2d4f11e02822607e88e1906205a0051660e48f1dd1961906e0011b6340588871c0030729dc,
0x8f91183500485d29c000780161ac3f0a00d83cc3385d0501202d05b95511e0b02f0d50c20ac0c00811a3340a8c11d80e8779e42123c40f8e228818ca18481722f07d0151b21b07c88c15c0386a1610ba538000f41543c00b0420704807e0722802b0f285016e74c5d9d211e380418470003e06c0b8284078779e4018384438e5,
0x8431b0798a08981906207e88e1b80045a0051b6340588871ae144598391c00308f0041ca1c88e8a11500183101114e1fc328c6080708339e30ba538000a41e8378710801242a87807002c1081c1203ce3385d0501202d05b95511e0b02f0d50c20ac0c00811a3340a8c11d80e8779e42123c40f8e228818ca18481722f07d015,
0x84b17876c4385a1322245287812e1846f83f1c6254080120262b00789c0000987f1160123d06387c3d21fc53006080708548540ce110901e70003d06f0e2100248550f00e0058520420707a031943090514788fa02a420aa8f90dc2d8280bb19c2405a08f0581786a8610560600408d19a054608ec0743bc238b913220803885,
0x9123984bce689f02807ce58da0023640b8b50604c4198dd0c8480020e4018328e491d128384438b03762bc3f08506e37c1f94b0d6244d80001e831c710be1dc0603311e070248609ea3d00e4f0843202228338891f2400211031e62700e09b1ce05c569180501c42991b1463c4418c108a2500107e0162ac138930262040c87b,
0x9491c20ec7a1123984bce681f3d627c0a0da0024c4198dd0c8328e48f904c2c0de8ab04e2040c8bc006304f50710a6250010970c237c1f94b0d6244d80001e831c710be1dc0603311e070248f609910401c5c05010a6e05b9b5176400838f81f8054680e61f670c698f719e53c000ee1202007c01f3d6088a38cc292384371d9,
0x8c0006474e78bd0261bc3b8923d80e42e11f0d03c8200a600c3dc558a915419c1484234e2203388b1c6408211011482680e091360274690191664681411911e3bc260bf0ac1f0f48e312a0400914b0d637c1f813158318e50271ba3fc8700f13821c2d0991122943c13d2a8000169160123d0f681d0de3303988628c0881e01b,
0x894004040090970d204c5280001c2901d040030450490bc18c43cf8022292384a58c52242403901d2223c0378c3000450381460727bca2127286494a112c1881d8921291721d4a09232a24aca98000f0084f71eb1f22304082d1a80246b824158740391da09e1f49f09303c7349d86525c7646c81716a0bc5787e10a0dc90004,
0x8560f802c3d8eb214094879f00000385203a0804300c07e2282485e0c63e26c0481c91de11c6586410401c6e0011020b46f8181a80247200c1b205c70887240010581bb23e1a0530061522a82102e23a2841f8bf0c40446b8240ca0f4561b60ce2441e01b0727bc4283728e2286d83118000c6100017e13c388531c62546288b,
0x93a1262800f13f0fa28c7b04e0541344689f0e8448481463de444780631364f4aa000148450250de1c41c0420ae0727c8008df030374320e4018328e48e110e2c0dd91f0d038c378a600c2a45504205c0fc5f8620221941e8ac36c19c4883c0360e4f794711436c188c20003141b0710a625001097150244d80c00063bc260bf,
0x8531c62544a002020048a586b1be0fc4b8610262b0631f10000385203a0804300c07e228128490bc3e61405b871176748400071062d46b0091aa1b45500e15a0f4320111b205c338441727449000423a2507c82623e1a05800514c0185a8301521c87200c2861285983203e104708d01947549901f1b4004978652622e86e8a6,
0x87928c7bc391860e21803283d000450490aa18c0e4569f4028278e60da0024bce69310663743201f396328e48913603bc2388200e204168d40123640b9200082c0dd91f0d0298030a9154108171131c24745083f17e5201106202251c660d70481941e86e03a2b0db07310c19c4883c0360e4f90af0fc2141b8c00062fc27871,
0x8d53663200b0fb1a832c190b200a2c4438e001838c378a600c2d4178a90a8480fa8e50303343e000148200550ee1204b86c0651be7d80b0c913032c191400c62c8029451ea2d44714321a3f00a90636a3e4370b6370210038b11283ec7f88316a470020d634647c3a8001002a8770900ca330901f506c3100009400430c45097,
0x8ca1f47e40901111604c4b0c4000390060c3062384438da0022c0028dd0c82cc1900001c3186f0b41c432cfc0c728018c0d0b22864340f9eb20c6d47c86e03a3705b1b826007c4200728a36c998bb1062d4661f51ac68c000801543b84812e0ca480fb86328a3d4a190d1f8054831b51f21b85b1b810801c418b51ac024a0898,
0x80616a0bc548542407dc6f9f60c80446c86c0ce32c5700e15a7d09786527424c9f87d09c0a82688d224240888f00c626c9e95400003852114094248400aa1dc240630393f407c998bb262370660160382c86489803631ca006328a3d4a190d1f80540f9eb20c6d47c86e16c6e0420071062d46b0091aa6cc000801dc240970d8,
0x9fd10e2c0de8e001847c340e30de298030a90a8480fd8e50303343e000148100490801542f8770900701986f9fc00c29c340a91544780204205c4745083f17e188088653ea000520401002a8770900cc330901fb16406c6381d1b85003193003e5146d9331763300b0c90b02c00281f38650c240b31a83e8fc8cb3f038c378a6,
0x82a1087c85600e09a2345787b13e1d0890900e4074a31ef2223c0378c30c626c000a4228128550de1c41c01c9ff0de388fc0a600c2d4178a90a84800211d128328e48b037a47cfe8df3f819c4883c0360e4fd00001c2901d040228128490801542f87709018c7f8170431540fc5f8a800c188088a70d01943a8001481003311f,
0x9eb290088988331ba1907c82628e330651c91606f43701d23e7f4398860ce2441e01b0727fc388531c62544a002020048a586b1be0fc4b8610262b0631fe0002901d040228128490801542f8070ee120800390e40182a0030e11a029c340da002478020dd14c474589210882800f0d4012198088a31ec364218d70481941e84e,
0x8f00c626c9e9540002903f1140942f0710de2940e50200e1561b45787e1a8024600031ae2d45f8660002f06c0ac10680c0587b1e41f42b0ec0742f8018f11da3041b8000fc2f077085404800489b01de1305f8560f802c558271020643d84b1787cc000a4074100860180fc4502500e124804e609f0284bce69131c23680081f,
0x800074100860180fc450250a401c814280b70e22ece908000e20d018854042b41e8ef3c8190088d902e19c221200082e4e891d1283e41311f0d02c0028a600c2d4180a90e4390061430942cc1901f082384680ca3aa4c80f8da0024bc329311743745313a1262800f09f0e84fc3e8a31ec5181104e0545247084d11a44848111,
0x8941f20985800516a0c07200c2861285983203e104708d01947549901f1b4004978652622e86e8a627424c5001e27e1f4518f609c0a82688d224240888ef13e1d0a302229227c568600e00748f9fd0e62183389107806c1ca042961ac6f83f18c0007189518a22c08012026294870252162f86183c17a04c378771248049e954,
0x8c621c3d054a0740a12c411281884b4409151100902a8213dc1fc51819166468141191ce4345b09a038274799020844047c8880ce22c6f0791b00a82e84109c0ec2b82910008c500f43da2943c09911221c2d00f13809c6e8ff21c4aca980005a45804a060a02dc388bb3a42000388540420d018ef3c83640b9200082e4e891d,
0x916010248520bc1000380ca0a0ce21c6c88b1bc0f81702a0ba104270291003d1038431542a0030a70d42248980a0200350410f0d231c30896004254278be0063041b88400e000130081242905e08001c2383e09a1048241290b236434678980380400909d13a04c5780001c2688700d41065c908541ca1c8218aa0002383e082,
0x8d910c19c1f02e11269c000261141007a042418094858eb21e1a43d00b12c0083f8a312a13c8d02817c00c8c8e721a2d8608371348244200711e380418470fa1300002622c020490a4178200070ef41602c3d8f20fe1147603a18000c7784717e1984120913639c3e88f11e0b08c0280bc3548d8b31e22103082b0ba53800026,
0x82908483071895020048098a5000098490a41780380c0ee17c43c4504023c0e87a20f1044a06204a40a4b4409151104aca98001480380c07e2181001d02541c7e05a82f194724900041be7f0581bb18e7b08e8a11562a41c89b0c4044338290848307a8570ca3f0489b0000098490a41000380c0ee17c3047108a0804781da0d,
0x80b4223603c1ee05417410055052200118a01e883c12a0e0768348f8680821fc53006152390458760180407189501625c080120262948715821a16c4a00212e2a06000317e1984100710a3b43f8831e00e8768c10280203e88f02e2b400026010248520bc1000380c0ee232840f81151fc31cf603c0360e42e0f20803dc55867,
0x89400425c540c00062fc3308200e2150109d1a41fc5191a050465080ef4160650500022c020490a41780984000e4267c48a8fe18e7b01e01b072170790401ee2ac338290848308685b1280084b8a818000c000261242905e00e0303b83f0be1143882011e0743d10902521646c878a5130070090121363a8088970000384e10c,
0x9481e885c661460441b8ed14b19013c7b0000e45207a0381468584993b0ca4fc3e92e3aa138c393d2a8000390f41bc0e0650a142a81c540061ea1385387f0002903e08211c318870414283603c1ee05417410055052200118a01e884812a0e0768348f8680821fc7189514c01808012152390458760262bc060100168448685b,
0x8100862a8068e40000202008a152860f20b93a207c2093203e3e41312f0ca2c00293a12650c250b30644fc3e8ca42a138c39311742800f0a342c0e42e0f208027c0a0f71563680084241837c0c0b506022c3b0e4018030080e30de02c350a600c2a50384142823c7008308e1f42613d2a800013008148380778d80e4318870dc,
0x8231880008786918e1843995612c0085685212a13c5f0031b210c608371763ec4200711e380418470fa13095953000098040921482f0400c21c03bd0d1d11f20985c0501600145b9d32861285983203e104651d526407c978652622e89d0931400789f87d1463d89e9540002385d0b41bc27827a190ce21c6c8892260f81700a,
0x84f0fa1588d8a321e1187603a17c00c3f2021e23b46083710801c2e94e000458490a41782007704110486c111471de52c641101202880f11311a2845804c05413d0c89f028368008df0302d4180e401838c378a600c2a50c04b1044a06212d102454440240aa084f708b1bc1e46c02a0ba0a4400231403d10b8414285240d0dd,
0x93143a4bce681f4384aca98001003b87a0e41b81c0a509e1902410f0481f47e4a10631b2164a28db1f8670a08c71980585101e0342c8658331422e80e8dc25e7340fa1c000200770e41b827864090262874bf8f83d6514710001003b8720dc1902400fa1c1aa17c160610562390a01801031c3081715a2580111805005460895,
0x89043c3244909f0283680094b0d637c1f8c60003141b0710a6250010971501fc228c00062fc330824363743d0e2018394390a800c29c3f80022c248520bc100308700ee1e81050f8d71ec100120551e6170108b907006c940c407a218968bd0e40742702a0de3302596928c088518d32923842688d0763d0118df26407c891cc,
0x86118c8806e87a1c403072872000458490bc100308700ee1e82a5108ad02c0208c0280320ac8d8a30c03543f2020be0b00a8c110801c472071d8680418660fa1585f00321e1a4608a812c0084a836188000218aa1ca1c8908540ba538001161242f0400c21dc3d0548c644023c3e00b2300a03d8f22362cc7603a0306c07891f,
0x82c23628c7603a11c8643f2021e23b45d8fb10801c271871061985001e17c00c51a1613e050608a80e61e46d00112c008a481a1ba08c4a8360ba538001161242f0400ee1e82d06f03818a8884787c0164601407b1e446c598ec074060d80f123e1fc2289043c300018c912427c0a0bf09e1c4298da0022500114b0d637c1f897,
0x8c544802c3e88f0f63c88c0281d80e88d8b31e22103f8450307b06000317e13c4a00212e1846300018a8881c85c1e41007b8ab0ce0a42120c1be0605a8301161d87200c0180408f8681c61bc0586a14c01854a2108287c77a1a1c22dc6183b01c84c0002622c020490a41782007a2230100641581715a1806a9180500546085f,
0xa260161f44787b1e4460140ec07446c598f11080008b0ee0fc0651282228e3bca58c82202405101e226234508b00980a827a1911e0b02f0d50c20ac0c00802e2b48c02802a3048d8a31d80e83f2021e23b45d8fb10801c4186617c00c4f8141822a06d00112c008a481a1ba08c4a8360ba538001161242f0400ee2281285a0de,
0x9b60e6218338911ae2d41e01b10401c1ca0410a0dc3f84518000c5f84f0e214c4a0022961ac4b86118c00062a241be0605a8300962087200c2503108f8681c61bc9688122a2205300604815454a180427b8458de0f23601505d0821381d857052200118a01e888c77a1a1c22dc6183b01c84c95953000020490a422c0985e080,
0x897150000130081242905e0d40f8038630c14500109081723a2846c0090c40446b8240ca0f4561b6072170790401ee2ac33829084830000261243506088a0804787a2270283680089e3984c4198dd0c84bce68ca39207cf58b0376244d801944a3e4460d40123640b92000844c7091d1425201106202251c6606507a1b80e8ac,
0x8bc1de0386322a0161fc5187b1d64681410a04a4647390d16c0008b07c21c26d1480424205c8e8a11b0024310111ae0903283d1586d83389107806c1c9ef22a220120550427b83c8d80541741d857052200118a01e889c8f8680821fc530061523904587601804005a1128e2284e8ae1840008715821a16c628360e214c4a002,
0x87f08c3000180c020438ac0bf09e38c4a80b12e2500101002452c358df07e25c30813158319150d505a2011307d0984aca980004c458040921482f07780e456174148800563787a2071148605400614e1a80501001a8204da290828508786912c0084a84f17c00c60a281aa0b4402260fa1304184711e3800002622c020490a4,
0x94a1c8480590dc13c3208922d02a3e4bf8fb3005147101e39a4b8e61310663280b0fd11c3344d00016c528720dc13c320890b54580109081723a2846c0090c40446b8240ca0f4561b60ce2441e01b072810258822503109688122a220120550427b83c8d80541741d857052200118a01e889c8f8680821fc5300615239045876,
0x8b30e0388061210a8394390b70e23541693d2a84aca9800102380380de2943d054a2f02a3e4bf8fb3005147101e39a4b80f9310663280b0fd11c3344d00016c3906e0c82642d51701e1422e85199c260730488ce25e7345d05003e6005c8bc1f40547e8591b00246b85123c0108e8941f20985800516a8b05b8711aa0b400081,
0x80004c020490a4102380608de2943d118169146670488ce25e7345d05003e6005c8bc1f40547e8591b00246b85123c0108e8941f20985800516a8b89991d27c24c9d9190940a8278bd258310948b9040154128d71ec1007985c07006c1e8860e4074378cc28c088a48e109a2341d8f404637c8922d1922484f8141b40046e87a,
0x83940812c4112818847c340e30de4b440915110298030240aa2a50c0213dc22c6f0791b00a82e84109c0ec2b82910008c500f446052c358df07e318000c506c250010971501fc228d505a30c1d8e116e4aca980004c020490a4178204078c14621d8452270180408f8680821fc0586a14c01854a2f1aa0b4388531280084b8a8,
0x8041ee2ac908170848306c21723e1a0458760180400586a16a0c04f8141b40046f8181c80307186f14c01854a32082850478e010611c3e84c000098040a41de380390c621c370a40f4466174158de052200452181e881c000260101f04108e18c438200a94640109081723a2846c0090c40446b8240ca0f4561b60ce2441e01b,
0x8c70c21ccab0960042b42909509e2f8018c14623845b8c30760391588f1c020c2387d0982011312b2a600013116010248520bc1de8d40b920008360e911d1283e4130b000a2cc190ca3aa4bc3293a1262800f0ba4324fc3e8a31ec4f4aa0001042388f0b41bc27827a3442a2800f0cb06428d0b0b200a0e42e0b11283c82011c,
0x85d08213814880000098040a91ea8dc6911a0502710891911e4344280022c02c0707d46c088a38ef296320880901440788988d1422c02602a09e8d0258822503109688122a220120550427b83c8d8054174148800462807a23313e0506d0011be0605a8301c80308f8681c61bc530061528c8a481a1ba08c20a1418800087869,
0x8610262b0632391ea8dc08897014040068e41008980002622c020490a41782a51d06921c6804b0020fa1584a83617c00c620001828c46183b01c8e0768c0100898218aa1ca1c890854014040068e41ea8dc0002622c020490a41782a46323934043c5287d46c0480901112e0008b0ec0843909000b1e8318072381bc2290c02a,
0x94903427c0a0da0023741180004c2d82011e1142d06f0820e43147a23d3dc0802a8791b00950702a0ba0ec2b82910008c500f444e300018bf47643467810024000130921482f06a0180fc1008f0121140391e02521e1a4858eb12c0083d00b12a13c3e8560002483f10c17e8ed178710a63845b8940040380914b0d637c1f897,
0x8da0025240d0dd0464aca980004c2d82011e1142d06f0820e43152002228e3bca58c82202405101e226234508b00005204f11409a8fc3292e3aa4e8498a003c4fc3e8a31ec4f4aa0001bc2786504f47c05c900041b07485d05023a2507c8261723b05800511c8d05983209c61c6521514007851a16072170790401ee2ac2120c,
0x80e47822c3b01315e0300811f0d038c378410fe02c350a600c2a51d07f106064420f00743bd1a8ed180354168b70e2201130001240208b0261482f1208172400106c1d223a2507c8261600145d0501660c85c8ec1948f84723409c0a826a3f096208940c425a2048a888048154109ee0f23601505d052200118a01e88f44f814,
0x81d318208cb88f0581786a8610560600401715a460141451ea2ec800b511c46c518f11063f0d30151821f80590f14a3b11c07d46c0480907b0962040c8ab04e0444b93d2a8174a700022c2485e8421c84807a00b18c0392106112c0086300012a13c62a400e6558568521061986f81816a0c05f0031c803060a311c22dc6183b,
0x80b0fa2148602521e1a43987912c008598702920684a8361c40306200021629c708b71860ec072420f612c5582727a5502e94e000458490bd084390900f4016319218001860c46281a1b4004a42161be1885101e14261c2787d0726189f0930e66889d86513e2886e98825c694648581600145983923c010329a323a7186b8b5,
0x80201c048a586b1be0fc4b8610262b06324302225c050101ea8dc908541ca1c8218aa01a3903d84b1020640002622c020490bd1529103e84e30e4f8498a003c4ec3289f1444b8d281d31828d0b08f0580e4c305e1aa1943a861056478020180104744a01715a2c0029180505147a8bb2002d44701518246c518fc34c3b0d007e,
0x82622c2485207a1002a82011e01a318072470c8328e48dc0022c0de8df3f80e42e0f20803dc558670521090600004c248520801541008f08a1b42f8770901e89190409b45243c2307e0160008b07a01a0383e2453600651289043c3bc260c912427c0a07c0163680087f08c3743d10e04a3880610d0b61c42990b14e3845b894,
0x82b1468580c008072170468cd02a304790401d80e87b8ab1de8cc2120c13e0506d0010ba538000260102902008a18c3806e1481683783910e1e00587a2483dc0802a8791b00950702a0ba0ec2b82910008c500f448c244d807f1460645991a050464478ef0982fc2b07c48a36c188c2000434678c51160400901315e22c3b000,
0x8a31e220c3f00b0fa2148602513e050878690e61e46d00112c0086f81816a0c0a481a1ba08c4a8361c80306200021629c708b71860ec072470f612c4081915609c2087f1c61bc8f8681161d8060100161a8530061529105e2410ba5389e95425654c0002622c020490a418c924670901682e90c88f058138c385e1aa2800f061,
0x8261241007111e11431c770181e8928670901682e90c88f0581786a8610560600408d19a054608ec0743bcf20d902e2e4e892000807c2091d1283e41313203e2c00292f0ca50c251310662cc1913a1263291f13f0fa1381504b1044a06204d47e4b4409151100902a8213dc1e46c02a0ba0a4400231403d12401715a4601411b,
0x8410fe02c350a600c2a5220ab04e2040c87b0962f12092b2a60000411604c2485224c3dc0802a8791b00950702a0ba0ec2b82910008c500f44941fc518191664681411911e3bc2607c48a22c3b10d0b6250010970c2000131161242903d0401c4478068c701c92c2e0f20800e0f60f715619c148424182fc2789400425c30800,
0x80125e734a40222620cc6e86403e7aca38cc1947247c8260dc074581bd0e62183389107806c1c9ff096208940c425a2048a888048154109ee0f23601505d07615c148800462807a24a1226c00ca251de1303e00b0fe1188702521629c0724b21a16c5f84f0e214c4a0022961ac6f83f12e184632491161d80601023e1a07186f,
0xa16144078a481a14261c6200009e8d06183113e0506d0011be9384184711e380000c61e83bc6c0721b84785a0b107093c3e84e30e4f8498a003c4ec3289f1444b80f933082079269430944c4198ca02c3343e0a30c43242c0f904c4f4aa0001e83bc6c0721620e06fa4e3c82e4e88001de3607c14203c934e609f02844c708da,
0x8a003c4ec3289f1444b80f9310664cc208ca02c078f20c913050c240b9178500f30fa02a3f4470b400a2c5270cd0f828c310170e63e4460d40124f4aa0001e83bc6c0f00e42c86b0381be94417043156104630f6080190088f30b818c4d83849e2c0028b505e19c221200080fc1c11d07c000528c61e83bc6c0721643708f250,
0x84e30e4c45d0a003c28d0b149034310000c306227c0a0da00237d2883930c3e4460ab0da350048d70a21943a91e4a03743d0b30e0388060e512c0480901112e0280800d41026d1490f0d21ccab0960042b42909509e2f8018f11da364218c106e3842487d0984f4aa00022c020490a501c3187a0bc1de2152907d09c61c9f093,
0x8e401838d298ad048358048d902e19c221200083842491d07c1f4260d505a200038854a42912608308e00013116010248070c61e82f07791e4a80084a95812e1e4878a50e4940090121ba1e8598700222543e84c1b205c9000423a0f80009214a038630f41783bc8f0e34a607c9984125e1940f24d27424ca184a27e1f465215,
0x87110001c42a5210611c3e84c1c21245224c0000988b008124038630f41783bd2b00e15a5d4558a90e61e43101112c0083382912a5602119921e29472896000248630f41781f0410b61a8190570fc24004d2a8110c626c328c60706d82022718000c5fa3b0fe118870252163ac3d2451161d80601021a33c0589702004809896,
0x85016e74c5c9d10003e05d08e2840792c02e0862ac208c61ec100320111e61703189b0000f87a06607295c6e01c1644c00f81b18e4bce69400c607cc01430905146d9331763e80a8cc02c3e4130c90b032cfc0b000a37c0c0b5060390060e312a040090134aa4840b8fd0b22bc360d801235c288b30721943a91e4a8354168b7,
0x8ba4b60c4610001b400462a221be9644782c0bc3543082b0300200b8ad2300a00a8c123628c7603a0fc808788ed10801c2e94e000458490c61e82f0770b4070370640f80e42085d0804b41f42718727c24c5001e2761944f8a225c07c9984103c960a184a2620cc6501619a1f05186227a550000f40703207c0721742386fa59,
0x8ca17c9752d8bb3a420d018ad2ea1cc3c896004254ac07d46c028080f904c3242c10f14a034578b000a048090dd0f42cc3801112a0008b008124038630f41783b85a0d807038d2e216144078a481a14261c6200009e8646183113e0506d0011be964478ec1701405b8711009680009218c3d05e0ee1680e06e0c81f01c88b082,
0x89527a5502e94e0004580409201c3187a0bc1dc1906b0e31b097c1d0ed1e43c44187a48a1f91d87d0ac2f92e80c0204346780b12e32cfc01002437c0c01312c390060e34b80e52b8d902e2d4178670884800200022c0204903e1c0470070c61e82f07711e4bc724581bb1226c00ca250fe11460003000458490bc1dc47833038,
0x92e03e30c1889f0284cc208da0020792c0df4b24c41988f0583280b05e1aa3244c061056500f301801050c2401715a3e80a918050054608fd11c3344d11b1463b01d0b44b81f9010f11da2ece903930c210038f91182ac3688105a350048dd0f41cc3c8830cc2f8018c1150258010952b01f51b00a0200345790f14a04809011,
0x9400c6068591430900746e0fa3f24c00f92f39a07cf58001dc3287c132288360400904c205c902551aa0b45b87110001c7e85915e1b0428431b097c4186617c00c608a812c0084a9580fa8d80501021e294068af024048088950004580409201c3187a0bc1dc1906b0e34c061c5001e09e1f451a1627c24ca481a27619462000,
0x8e401838d300d70a22cc1c8650ea4792f0000102481f0e0238038630f422c2f0772651b80705913003e06c6392f39a5003181f38650c240fa02a3f42c8d84c60006b0ca1f04c8a20ee120990168804c2350048001dc358650f8264510480d84c623c3e2452300a03d8f22362cc7603a0306c07891f000458070ee01a245310c7,
0x8d40120e52b8d70a219c1491e008108c492105e3f4470cd13405c3987d09820c2388f1c04f4aa0001240f88e0c61e83bc7810e174360720dc16a99d328ef4ac0fc1c0e10924741f0a449800013116010248070c61e82f133264122988a28db2662ec660160180407c826192160058971967e0580050200486f81816a0c009896,
0x8801543bd349860ca1d41c25923c940399a213e2889701f2661040f24d286128988331940586687c11e3800009214a3187a0aa1de2e86c0b21b83207c0df4d0068a42161880005101e1860c4509871b40042787d1be9649f0930e66889d86513e2889701f2661040f1e42620cca18481722f0650161f4054648981f2230a01e6,
0x90e0f83c00b08e1743605aa6a03c28d0b0a130e0e4c30650ea5240d11e4a03100004f4321ccd10c306227c0a0da00237d340f904c3242c0b000a2d5338dd0f42cc380e20183944b0120240444b8d90862ec7d90f08c3c44180a0202100387e0160352288f1c020c2387d0980fc1c0e10924741f00022c020490a501c3187a07a,
0x8a30c44f4aa0001240f8630f41b8390470ba1b02d0640f81be9ac0d14842c310000a203c30c188a130e3680084f0fa37d2c93e1261ccd113b0ca27c5112e03e4cc2081e4b04c4199430903280b0fa02a3244c0f9118500f30d40120e52b8d70a219c1491e008108d312105e3f4470cd1344f4aa00022c2481f11c18c3d06e0e4,
0x8664ae0e1361490343100004f4321ccd10c306227c0a0da00237d358f904c3242c0b000a2d53500022c2481f11c18c3d0550b21b83908707c1e0058470ba1b09b40f0a342c284c38001e82783904e2900e1360442406503325709e1f41c25927c24c5001e0e66889d86513e2889701f2661040f258286128988331940586687c,
0x81715a23466815182460140ec07446c518f11061f80587d46c0280810f14a3944b00d15e048090dd0f42cc3801112a174a700022c0204903e238038630f40f4200550ee1c69bc000c503430c189484d83680084f0fa37d2c93e1261ccd113b0ca27c5113d2a8000490c61e8370470ba0703e06412f4dc0b8208c60860a432186,
0x9b81aa2305b86e000200770901b03e53801a2909b0620000e6688278f61860c44f8141445b46d0011600146f87c16a268660161960cc9801f25e9b8998411922600f25828018ca184828a3c47d0152105547c86e07295c5b0500ce0a45c8990846984100724205c7e85910a10c6c26d176338480b411e0b02f0d50c20ac0c008,
0x80410401c9081710a10c6c2711229880601001625c659f80200486f81816a0c0098961c803071a6f1de9a4558271020643d84b1789981f8381c21248e83e1489300002622c0204900e18c3d13926428a36c998bb198058648581600146b8ff1663507d1f925e7340f9eb1f29c0000801dc2d0650901b09c45a88200e35804885,
0x8c511602c4b81002404c4b0e401838c380cb0642c8028b505e4800211f0a23ec7f8ad048358048d51182c41300022c020490e0238038630662283607ca743de0e0db0710a6300018940042fd1d8970d21fc2310e04a42c758bd096000490662282b0861460f69cd321451b64cc5d8cc02c3e4130c90b02c0028b307235c5a91e,
0x8c913032c199400c64c00f9451c44cc2081e3c850c240b91780006c0f81de4b8660fb4ec0c46d0011840006f86218a0685101e2908fc508b00980a82787d27c24c9d86513e2889e9540003188a04a1b84bd3a80212e2a04a85318000c381ef17a0641c1b91009c448a621de1305f8560f89143da7328e22861000018040868cf,
0x8921c0038630662281286c0f81de9e91f949034130150c400013d1f0c306227c0a0da00237d3c0cb4ee4bd3a8e512c048090dd0f42cc3801112a000070c62281286c0f81de38d3c88e1f80545a0051f69d85896d19a1f0518621969dc000d81f03bc590e425c37d3c04103c9349901f286128988330003607c0ef25c32d3b816,
0x81715a06415918050054608601aa46c518ec07417c1607e4043c47688e4b0210038bb3a420d018ad2ea254ac05d29c0008b0d81f03b88707c284078400721789ec1b8c00062f42588400e204168d401235c120bf0a42b1399471141e9228c20000300810d19e3144580b12e0400901312c390060e34f220c2387d0980008b008,
0x8d81f03b85912e1c84383e0ca1be9f8e90ba0a020d018b70e22b4ba8804f61cc3c896004254ac0bd0961e80587f4f82e4e881f0824c80f9430944c41980022c2486c0f81dc4b88707c1969f4670901682e92c08f0581786a8610560600401715a23466815182460140ec07446c518f1106174a700022c3e07714203c1fd3e008,
0xa7e1969f43ea36014040878a51ca258068af25e9d4090121ba1e859870022254001160102488e00e18c0e8331140943607c0ee1c69fd3d8bd0961cc4307a0160f00d87f4f80e44d81f1c420416862022510318d40121943a94309035c7f91e0083e80a92105e3f4471411302d0028c802c2c4b68cd0f828c3100022c4701d066,
0x80450214c4a0020e07bc4b8a80709746000317e8ec3f88323e1447803a1ac024768c01aa0b45e8191009c4a388a12298861000018040868cf18a22c058971967e0080121be0605a8300262587200c1c69fc77a7a1f29d0001160102487011c01c3181d0662281286c28047e5240d04c0543100004f47c30c1889f028368008df,
0x8b000a37c0c0b5060390060e312a0400901314a438ac0942ea2f40c8b70e22000388308e1f4260001c0038630841f82c8568721dea244993d2a80009f13a51051c9a9520004e09b2871884aca98002584a1431461ce540000ea1d0a14730cf29e000690d05083542e94e0001783028320c144a60000a81494114500652c00006,
0x9180503b01d0b913246c518f11062080387e0162040c87b0962f14507d46c0280810f14a034578120240444a8e2018394180b400a2dc370b104c0008b0081c0038420b215a1c8770f95165604a1750002b43910e0f82f1450dc0382c89801f03631c979cd28018c0f980286120a28db2662ec7d0151980587c826192160659f8,
0x8c81860c45116d1b4004580051be1f05a89a198058648981960cca006326007ca28e22661040f27c0fc02c3d84b178a283ea36014040878a51ca258068af25e9d4090121ba1e80889528e3303701d0e218000116010038631140942c8568721dc3e0a10e3518a0c2f82c0c20ac470b4030020488ce02e2b4468cd02a3045d050,
0x8081240386328e4c85146d933176245310cc02c030080c90b002c4b8cb3f02c00281002437c0c0b506004c4b0e401838d461430903e80a8f95163bd4487310c2b00703c0362ac54839136188088d70a22cc1c8650ea4780212102e3f42c8af0d8214218d8500000040921c0470070c60741988b114094a340d1480443100014b,
0x8231403d12b9111e00e0db0670884800211f0a22b4120d60123541688000e2141b8c00062f42587a48a23c7008308e1f42600004c4584903e2380386f07017c0345a0d81dea3d4684b1044a14312d102454440240aa084f70670521e46c04205c0a82e84109c0ec2b82910008c500f44e40fc1c0e10924741f0a449800013116,
0x912120518f792d102454440240aa084f70791b00a82e82910008c500f44ae4447803837619c22019108480020f00743000191f07232c190ed1802f40c8b200a201380b104c0001309207c4706f07017c2d06c0ee1203e54802a09e8d02588209a2344f874250a188909028c7bc9688122a220120550427b83c8d805417414880,
0x89b0000981f0de1683607c0bc10827833039524154108b904a35c942861ec100968bd1e61702702a07006c2596909a2341d8f404637c518d32247309901f25e7340f9eb1020b46a0091ae1447a84e23c0102002e2421102182907a2441f83823a0f8000a5294360770901f04c04f0675220a827a3e0962082688d13e1d094286,
0x8141b4004988331ba190a586b1f2a40388531be0fc8e83e07e0e04283715e1f86000317e13c4a00212e18400026124294638b41b03b8480bc196a4c1504b1041344684f4684a14311212023c7612d102454440b80a00902a8b70e2084f708000e2ece90791b020d0182a0ba47c3a8ad07a0a440023140190088f44ae44478063,
0x80e18e0346c2950aa084f70251101e46c1143de0a82e9470e80a440023140279490f44ae0e0db0670884800211f0a22b4120d6012354168804e232d4988506e300018f95202fc278710a6250010970c237c1f91d07c0fc1c00004c248528c716836077090178a50111471985247086e3b0448e612f39a07ce583952419d4889f,
0x8de2941c03212e196a580886507a18c4d8ac01c0e00d8af0f60f44307203a1bc661460445247083b1e8448e606752227c0a0da0024bce69310663743201f3d6329388ab04e2040c8bc5283e5480914c43bd4783f0704741f0df07e52c358710a62fc2789400425c308b5060390060e312a040090131583842480004c458490a5,
0x89201ca605901b18e0746e1400c64c00f9451b64cc5d8cc02c32d4b12f39a0001f0de2941c0320c82840794b82e082138218291e8100330111e61703189b1ee35c1c01b0481541e8860422e43901d250a18378cc25a2f4a302209c0a8a48e109a2341d8f404637c25969224730518d313e0509901f1b4004988331ba1900003e,
0xa400541742084e0522000002618a1c85b08223c2d06f0f553201c418471021c47726216c600481c303ca5ca18481f40547c826192160580051660e43287523c010908171fa164428431b0a545a8301c8030060100e214c7189501625c4a002020048a586b1be0fc4b8610262b06328e07e0e07084923a0f85224c0000988b008,
0x8a003c3d13713b0ca3246509f1442ece912e4ec23c7008308e28c310cd0f80001309218c3706c0f81be3ec1c0ef5369b01ca571eaa6427a3e13e0506d0011be0607200c1c61c0658321640145a82f0ce1109000423e144418b51ac0246a88c16e1b85882607e0e07084923a0f86e8232920680002614a314390d81f2a686f08a,
0x8041f40549082f1fa2385186219a1f00002622c2488e0c61b85203910e0f83607c0df16aa74f70200aa1e46c0251020a82e92c50c0a4400231404a4410f44d81281504f0fa1345813e5102800f13b0ca27c5100004c520390a20704bd4e081048154962860427b8948820f23602502a0541742787d09a2c0148800462809f288,
0x8213dc4a4410791b01281502a0ba13c3e84d1600a4400231404f9440a003c3d13593b0ca27c510bb3a44b93c08f1c020c238a30c43940c0c90b02c00280004c2481f0c61b83607c0df1642d077a9e0961e8058bc4f61fd3e01f1c4510319411303200b0cb4fa4bd4e0ef5360e4c30ab0da204168d40121943a94309035c7f91e,
0x8a01e89ac4790b0a4a08128811764102a90c258a18840fa2522088291a20e3e02502a28018c6828409e1f4268b028a388698f727ca205001e03c7349d86513e2889727d1dea78a184a194058648581600145aa9d1661c07100c1ca0606687c1461880002622c2481f0e02383186e1480e44383e0d81f037d4f88104815496286,
0x9d210611c00026124294630dc0e43607c0c81de32d520d80f07b81505d04015414880046280000260483d55186d1a8024551861ae144328750001c86c03923ea884112850c1293a92d1024544400018c3709782554265c908440860a43325710611c478e00000f86310e0f83bc1c8e41e8a806c0783dc0a82e8200aa0a440023,
0xa9f1f2a681f8381c21248e83e1ba08ca481a0e61e48786912c0084a8360000988b09214a3186287c1b0a9c4104a0544a14304d47e4b440915110091518f454a000130a52901c86c09e09ca98221200081992b91f5440e13603f0704741f00014a520390d813c1387a2a55440e13711e4a03d5518255424b93b8b306423c700bb,
0x8cb0660746e13003e4cc698a22ec4bce681f30050c240fa02a3e4130c90b02c0028b5060391500f509c1001703803610c1483d122198088631522a80703b2c02b4ba8d505a2f40c8b70e22000388308e0001f0c61281c88707c1082b87e1200c82c877aa84fa4bc328ef5484e9440ca47c4fc3e84e54c3244909f028368008df,
0x82e0860a4330110c62a45500e15a5d45eaa91ca0c05a00516e1b8588261deaa00011607c3184a07221c1f0420ae1f8480320b21f2aa94185f0581841588e1680600409119c05c5688d19a054608ba0a0460140ec0742e44c91b1463c44188200e1f8058810321ec2580022c1f0420ee16c2f55486328a36ca08c71980580d0b2,
0x88000e20c330be0062f4138aa30c000630721804383e0841f8480320fb1e84c01caac02c3244c0cb0665003193003e514711330820793e07e0161ec258bc2ea2b0070ab1524bd4e0620220e52b867052108d30e50303343e0a30c450c240fa02a0001311607c3184a1480e44383e0ae1f8480320ee1f03d06faab09c3d0d3040,
0x8011beaac5c8bc1f40540002622c0f8630941b8520390c021c1f0420ae1f8480320d61dc3e07a2ae052108b0866022354368631522a8070ad2ea2f42587a0161fd3e01f0824c80f92f53828d0b03955850c240fa02a0001311618c250a40721804383e08415c3f0900641dc3e07a13055a34c9901f1445d8979cd03e6005b871,
0x8f95543bd540d70a22cc1c8650ea4780212102e3f42c8af0d8214218d854e1f44290c04a43c348c11501cc3c8960045240d0dd0462541b0c40000fc1c11d07c000131161242946110a18cabc038810e220c330b60a02f8018bb19c2f4138904c82a8c31451b60e10b1331a63300b0a203c32c198a11744c1568c912427c0a0da,
0x9464e64b440915110091518f44ae4447803836c300018bd0960001309207c3785f10c1581986507b5600046f87c1b60506601613c078648981960cc508ba28018c9801f28a388998411463200f27c2940883f00b28e3303d84b0dc0745e1750e21805600e1562a4310110ce0a497aa10840b8122a30821387a2ae2861207d015,
0x8b80a0354168b70e22000388506e300018bd0962ece907a01620c2387d0980001309207c4706f0be2181f86c0f81deac8d8090520065128ef0981f00587b56032c190b200a2d4178670884800211f0a22b4120d6012354460b104c000131161240f88e0de0e02f88607e1b03e55882a09e8f82588209a2344f874250a1889090,
0x82622c248528c70fc3615a0cc0dc074a30220e61eca48e115c038891cc15a0f44f8140c8a586d00125e734988331ba1900f9eb1949c4558271020645e29407e0e06f83f2961ac388531280084b861000098490a518e3607c0ee1202d1598a213ca48972770706d8652b00ce1105a88e2400107e01523e144568241f62f06b009,
0x8c956c7349729603e388650162885fc648921b40046e87a1c40307283019a2685a0051620980003e1c0378a50700c82c87cab51243214b8da0021943a81f38650c240dd0f4478020fa02a3880612105e3f4470e50602d159891360065128ef5643e55883f0703842491d07c37c1f94b0d61c4298bf09e4342d89400425c30800,
0xab8360065128ef08e208038810e2240e18b63000794b8c956c50c240fa02a3e55a8b30721943a91e0084840b8fd0b2214218d85681fc2310e04a4342d8710a62500114b0d637c1f8970c23195790b14e30c1d80e5304741f0e10920fc1c0a44980008b0260102495b80c1c61e8728301b80045a0051b6248588580003806f0b2,
0x80818c2506e1481483607c83f1e8aecb78a25701ccd592f572394390a800c29c3500a0200343b08a0ce224d38431563d8200b104c2b4120d6012354460871b23cc7e80004c020630941b8520520d81f20fc900f4574388a217f03c734648ca0003707c8e425eae4b083935a1ccce80018c250a40b01a82b0510e40843d09012e,
0x86f0161a80000802039053abd0541351f84f47c27c0a0cb064368008b200a37c0c0b5060390060e116e0380901315e12c4100c0204a1430e30de02c3512d102454440a600c091518a946e044458dd0465240d00004c020628a41603d55e01001a1d80586a11419c5300611269c548540862ac902ba1ec100438d91e63f400026,
0x80b0d4298030b50602a43900004c020628a416c2085611e1e80f86f0e55802a854006084ae053abd14658897ab91620986a88c00002063010128370a40a41f22b07a1201c8afd5c1210a810c550a800c29d5e92f5723940c0a30c42c4130d5118000040c60202506e1481483e4560f41beaf80900f16e04c578e0018030080e3,
0x89416a2388e0041f80548f8511f63fc6b0090003184a0dc2903607c0a21c8108900f41583516102f168014902bf16663c72ac01922486d0011beaf81fabb1eaaf08f85115a090418b51ac0246a88c16e1b85882602222c4a8361ba08ca481a000098040c618a2906c0f95827401ca570e4900338291161d82102e0180402087f,
0x916010318520d81beb14d809043c065128ef08e208038c919427c5108105a2141b87f08a4b8ce94b18a350048c00061c8ba8d70482fc290710c00008b0bc18c2506e1481b0288720f415ab10088650ea19c6591e0082b80711d1622ac368d4584000630941b85206c0f8144390211201e8188562c3194320c792e5702c8028b1,
0x8ad0be0b08c02811c8500a8c123628c878461d80e83f2020fa15877a5117c00c6b8511660e43987b1e23b4608370800b88f00415c0384200707e2fc1c89b23a2c45586d1020b4312c31a8b0841a0315ab107aa37242150218aa15001853abd1ca0605186217a04c0888b12a0d86e8232920687cac11880006183c124adc00026,
0x8091aeb185998f2920684f8141922486d0011ba08c0002622c2f0628d81f0378900f41c8b20d809043c065128ef08e2080388506e1fc2294b18a300018722ea2fc290710c02541b0dd04627c0a0c91240008b0bc18a36c7a0e41002b5638051622505a88e2380107e01523e1447d8ff0003e0900b21aeb181581801018141817,
0xa0c1aa2c4588941161d88e0040180408f8680821fc0586a14c0185a8301521c8722c817a04c492b72920684f8141b40046e8230000988b00818a2906c0f81bc4807a2c94f807c2087e4044c80f8ef4ee50c251311743291f12f5382800f04e4d828d0b0395441cc3d88400e2b8070834062b56391e008474588ab0da204168d4,
0x8011ba08c3384423e1a0722bd02222c1c85c07e3f4790401ee2ac2120c1161d8060100161a82087f14c01854854240b280002622c020628a41b03e06f0f41aeb2c0211f0d04744a0a600c2c15e0a946e3d16480022c020628a41b03e0130de240b28e80724d80e42e04f47c3c8200ad04832c190f715619c148d60122c802842,
0x916010314520d81f03787a2cd4f807c2087e4044c80f8ef4ee50c251310664bd4e0ca47c28d0b04e4d8210038733a020d0180004c4585e1481b03e06f09e0cc3d01c080158b313e01f0821f90113203e3bd3b9430944c41988400e4bd4e0ca47c204388a342c139360b65801cce80ad04820c5a8bd0262495b94903427c0a0da,
0x807176748000d81f02e04208259c7349729603e7ac652711226c00ca251de11c4100710a0dc3f845296314600030e45d45f8520e21803283d158b304082d1a80246bacb07e3f41c85c1e41007b8ab0848305e813124adc4a8362920684f8141b40046e8230ce1105a82f0821fc458760180400586a14c01854854240b2800026,
0x87e0e45d43886018000c5620317e198412ce10a8085c9d10fe9f00f84126407c77a77286128988331948f82702a0962089428609a8fc97aa125a2048a888048a8c1d8571e8b347186f14c01854854240b284f8141b40046fac51f2b045e81312a0d86e823292068620001860f0492b70000988b00818c2906c2cf0e22d828080,
0x8941b83e47a0731c8b49360733a00e42e0f20803dc558670521090608b0ec13d1f00c02032c190410fe02c350b200a298030b50602a4390e457e2c41309f0283680080004c02063010128370a40a42403e47a0de158b44d58722ea4bd5c8ac57c3940c0b104c000040bc18c0404a0dc2902907c8f41beb400d83d10c0e4f90af,
0x8fc240240722d544a1fc22818360300018ef08e2fc3308200e204388b60a02ec6700022c2f0420b8122b50148660221090606314222c3b11c0080300811f0d01043f80b0d4298030a90e4391690722ea1941e8ac5a237d680f55782c4130111162541b0dd0465240d00004c0205e0c618a290900f95a66ac97ab9162098000c6,
0x8e10924741f0b104c3544600004c314528f91b0b5c0211d12847c340b000a298030b50602a4390e45aa2456a0b91782cc6a0fa02a3e56992102e3f42c8af0d8214218d859e2f4098111162541b0dd0465240d0c400030c1e09256e00013116010318522d633e3d51b8431542a0030a757a00013008178318080941b8520520ae,
0x8bc18c314528f95b2044338290c62a4212b8154038569750e6b486a88c14658897ab9162098000bc18c2506e1481f22b8900641c83d16c02a09620827a3e250a1826a3f1be0609688122a2207200c048a8c718701960c87a2571640141c1d016a0bc3384413e1d09000428c0888f85115a090a58c51ac0243929a2920681f838,
0xa0315ab10518621bcb204a8361ba08ca481a1660e44082d1561b46a0091ae1448f0040000988b06e1783186283e2383e06c0f42403916d1750e62185600e07806c558a907226c310110ce0a42102e0821381d8571e8b6072830168014598390ca1d48f00424205c5786c1b0b5c5882612a0d86e8232920681f83823a0f800026,
0x82d1a80246b8510ca1d48f00412a0d86e8232920680002622c1b85e0c618a0f88e0f81b03d0902dc5980e52b8671962b80700004c4585e14807c3e06c0f41002a86f09e158b6c2081e4f84c80f9430944c4198ca4fc43c2307e4041f42b03b1ca3bd288be0064bd4e07003a0e52b8f11da3043f0730f619c6588400e2b807083,
0x87f4f82e47601f0822392c93203e3bd2712f5382ece91430944c4198733a020d018ca02c2b5620cd0f828c310c90b0000131161783184a0dc2903e06c0f40cc0e0720b11beb74e692e52c07cf58ca4e22456a0ef08e2e44c88200e2141b94b18a300018722ea2fc290710c02b16d89f028368008df0302d4180e45b42ac36881,
0x949034000131160dc2f0630c507c3808e0f81b03d17002d1a8024402c71ae090562de13e0506d0011beb74580051661c07100c12a0d86e8232920680002622c2f0630c51c03e06c0f40cc2d01c0e45be3b0472191701402726c16e1c45d9d20e6740402cc10680c0002622c2f0a40f81b03d0330b40703784f0ac5bc808422ce,
0x92e10a32d7104103c9f09901f286128988331949f8878460fc80877a780004585e11c1f03601d12e0cc2c84287c1c837d709cd25ca580f9eb1949c448ad41de11c5c89910401c4082d10a0dca58c51a8024600030e45d46b82417e148388600ca0f4562de13e0506d0011be060722df07295c5a82f0ce110902dc12a0d86e823,
0xae11ca0606f2e3196b883e85617c00c6087e10801c5700e10680c569750e62181e01b1020b4558a907226c6a0090c40446b8511660e43287523a0f80002622c2f04a0dc2902947c0d80744b83311f5c88f8272a613e0506d0010000986e14814a360390ca1bcb8d3e01f0821f90113203e3bd3b9430944c41980022c2f07c0d8,
0x80004c458370bc18c314528d85d2014598701625b47100c000380970b4194288722e80282791f8da002130150df0c413c7b0dd0465240d11511012c4112850c4b44080018a09451ae73a207c208b859c4c80f8855c450c251310660008b0bc1f036097082196b980d8391360f4430620221c8ba86507a0005e09407419856ae5,
0x8cb0660746e000284078641315d62a45500e0c4044569750ce0a43999d08467c5199c0002f0630941b8520570fc2401904812e1e83917501e13e050509d51b40046f8181c8ba051ae7196b9841a0315ab945a82f2400108fae40ce0a497aa10840b8122a30821381d8571e8b804a8361ba08ca481a07e0e07084923a0f87cad9,
0x83f0702916b1490343741189506c3100006f0ee2f4098c30782495b80004c458040c65dc5d4562ec0726b03999d14634c9901f262bac64ab61be060722ea25e734000bc18c2506e1481c02b87e1201645083209003c3d1769610860a4330111aa1b4318a9154038000ae2401907a0720702b17606328a36ca08c71980580d0b2,
0x8390b83c8200f715619c148424181043f8a600c2a47208b0ec0300800b12e0400900f16e380060e30f42845300004c020370122943d0520ac1c8375778a91540383101115ab94338290840b82084e07615c7a2ed03e70c48ad40ca1d4a18481722f0598d423c0107d01524205c7e85915e1b0428431b0ba47cad923a0f870849,
0x86e024378a50d81e82907caf11ae3d8200240aa3cc2e0211720e00d92850c0f4ae0631424b45e8431540ec7a0231be4700204e0542a0031124584841784d16029c378b400a2800f04b2d2388060b331e28cb10e11a03244909f0284bd5c8da002375778b104c2dc3700004c020370121bc5287a0a41f22b08f0e45e0758399d0,
0x8541500185386f1c40305998f1c23406489213e0506d0011babbc5e8131f2bc4a586b1be0fc098ac18cbb837877124adc0002622c0206c0f4148390562f23ac2850a8733a00e42e0f20803dc558670521090608b0ec030080cb0641043f80b0d42c8028a600c2d4180a90e43917811f0a22b4120d6012354460b104c00013008,
0x8031ae0905f8520e2180562f217a04c492b70262b06f83f2961ac632ee0000988b0081b03d0520e45e8390060101500180589714e1a00801223c010078b72420bc7000c1689c47187a19619000008024360520e4100470770901babcd6614913e0e55107003a1cc3d867196478020ae01c474588ab0da204168d401235d63121,
0x9d6290b78399d013e0506d0011babd40002622c1b85e0de2943607a0f81681981c0ac5ec9c448ad41de11c5c89910401c4082d10a0dc6a00918000c6b82417e148561d00e475865864142298001160dc2f0a50d81e82d0330381babd50f0c912427c0a0da002375798915a83bc238b91322080391d1622041688506e350048c0,
0x91c1643e57c1d925e7340ca2503e7ac48ad41de11c5c89910401c4082d10a0dc3f84515e1ec6a00918000c3901d1ae0905f8520e2180562f6072170790401ee2ac33829084830458760180402087f0161a85300616a0c0548721c8bd07caf10de1dc5e813124adc098ac1be0fca586b18cbb80002622c0206c0f4148bdc8b8a0,
0x8dd0f42cc380e2018000131160dc2f06f14a1b03d01f0e02383917da9c25cb98518f629227c6501609c7683801d19a268399d0168bd81ca570cebe441a030000988b06e178378a50d81e80f8590c81f02b17d0091aa1b46bac61540389084415e32c000d81643e0560675f20108f8512420bc6b0091680146a88c162098000d8,
0xafb000458370bc1bc5286c0f407c0987011c5fcbe87caf8192ad859afc0000988b06e178378a50d81e80f87011c158bf4eb0a142a1cce80394ae19c2212000847c1c8cb064000370de2943d01f11c1582cd7e21e122b5077847172264410071020b4428371a8024600031ae0905f8520e2180562fa1f2be04f8141b400464ab6,
0x8251b8004868cf1b6340082bd1c00307186f000020370bc214378a503a228128520a71c8c017f11d07c3842483f0702917b86f0ee2f40989256e37c1f94b0d63197700004c458040d81e8bfd4b12f39a3293881f3d62456a0ef08e2e44c88200e3e44608105a2141b8d4012300018d70482fc290710c01941e8ac5fa2d4180e4,
0x94604452c359496044c41980022c020370bc21431c6c03a150450250cb148c0c0d8391e00f4431101201c80e9131c21c44f8000dc0e88a1496040a826a3f09e8f84f87428c0886f83f2961ac8a8880962089428625a204000c704a328a43010541351f84f47c27c3a1460445244f87003a1cc4303c0360e50207f08c32c3210e,
0x8ca6025181114960412c4112850c4b440915110091518a946e0ec2b8f45fe1bc3b8bd02642c5f09256e37c1f94b0d63197700004c458040d86081f8571d818000c1ca0417e1983fa7c10ab88412e61de9347c8261600145a8301c8c007186f14c0186f83f1660c8a184a03e1049901f25e1949d28827e1f42702a09a8fc4f874,
0x92d17a0ec7a0231be138151124580f44884d1602d0028660222800f04b2d23244909f0282cc1c8650ea28cb112f57236800863152479780dd5de2a8070b104c2dc3700004c020370121bc528570f41483e4720ac60aa58388600ca0f456203104b987caf823a0f81f838148c0c97865274a209f87d09c0a826a3f1660c84f874,
0x8292380102120c23e1a02087f14c018548e41161d8000262403d05206401ac1c5c92850c0802a92d17a0946b84e0543d8200231be134580f31fa449160a003c12cb483e52c3244909f02828cb112f572368008dd0c837c1f94b0d62c4130b70dc000638f41f23903207016a32d830d70481547b0400422e47985c250a181c01b,
0x9160103d05230a0b83c82003839e3dc558670521090608b0ec4700200c02047c340e30de1043f80b0d4000130080dc378a51201e829d84816196c186689a192ad85a0051661c07100c1c22dc0701202225c0501001ac1c388600ca0f4563050262b06f83f2961ac588260000980406e18e2b8900f41483e47230802218c50867,
0x8d7048154108b9250a18968bd09c0a82688d0763d0118df0965a4891cc1466704f814262bac979cd1b40040f9c31ba62048ad4192ad8708b72861205c8bc166350070121f4054088971f2c20050101ca1c8218aa01a3905400617a04c098ac10a10c5786c1fa16453b0924205c6c3042961ac6f83f18cbb837877124adc00026,
0x864164391860401ee35c7985c0481541c01b0422e41e891250a183301125a2f4318a909c0a8259691540382688d04637c5196215a1801d8e52248b05a00525eae4382b516e1b85882613e0506d0011ba62064ab6000378a50ae1e80f8700641643907cb0b0c02b17607003a1946307310c1001703c0360fc7e8390b83c8200f7,
0xaee10a10c5786c1fa164908171b0c100002622c0207a30d1ae3d8200240aa3cc2e0211720e00d92850c0f44892d17a1980884e05418c5484d11a08c6f8aa01c12cb49123982b43003b1ca28cce1315d61c14b92f39a07ce18915a850c240b91783e80a8f961627c0a0da002374c40c956c0008b0bc1bc528420ae1f83d01f0e0,
0x8f60804a1430f30b84b45e838036138150231be0f44884d160448e60660222800f04b2d227c3a06315228c699460442a80713203e5244f8ad0c00ec729315d61c14b92f39a07ce18915a850c240b91783e80a8f904c2c0028b5060391860c956c2cc1c8650ea4780211d07c3842483f070291850bd0262495b8df07e52c358c6,
0xa8827e1f42702a09a8fc5983213e1d025882194c04a3022250a18a4b0225a2048a888048a8c54a370821381d8571e8c349081715e1b06c3042961ac6f83f18cbb8858be17a04c37877124adc0002622c021878051622505a8302380107230023e1a053006000020370bc214378a51200742a08a04a1642918705504a35c108b9,
0x8151822ec8011e0083b0d00fc34c4842a0a800c29c379430944c4198e2018374c40ca02c4744a0f904c384438c90b02c0028b56200008b0a41e8108630cc1c80583e10e1b02c9889a62420bc7e88e0004587a04218c3903e10e16ac40070ad0c02ac5487052c188088650ea19c1491e0081081711d07c0fc1c0a461c4bc3293a,
0x8062405b85387f0e6740201c20cec481c9ae0002907a0421443187207c21c2d06c0ca1604b8563132b0250d58bd04e1c8b70aa01c484220af1960007a0421443187207c21c2d06c0ca1604b856067624a88399a20709b84f8a212604c9701f17800c9984117e1980f25810481c4782c0bca0c608450c20ac3f00b0300203d8f2,
0x8c707e28c310991122943c00861e0001a11604c3d0210df62c698908171fa1646c3140002907a042144318660e402c4583e10e62a7082087f07226c530060c4044548540ce1109000423a2c46a0091ae0903283d158c4c978ca1621606401623e0e465832164c445ab10000458520f4084288630cc1c80583e10e1b0c502a0a8,
0x92e3422ac13893026478020bc5905240d1210a8310000a800c30c1889f02829c378da002388060dd3104cc5d91d1283e4130e110e3242c0cc6222c0028a50f0021878b56200008b0261e81086f0c61c80583e10e1b02c98bb1521e2b84e01c13639c3e88f02e0d48c0281d0a148d9291d60d01b00d0664087f1be1ca0606687c,
0x8383840f8170410fe298030a90a819c2212063051c45093078308000c5046284530dc00236c680e001847c1c8e30e02c98b8a50f00218780022c0987a0421bc318720160f84386c319058238cb85e50620c5a8610563580481801035458815182470020ec3400007a04218c3900b07c21c3608f1206308585129c072a88399a2,
0x91b63a7141c1610003d0211461404806a0ac0e4c718d10f15c2700e09b1ce1f44781706a460140e850a46c948eb0680d8068332043f8df099112021878df62c0001a11604c3d0210c61c8c6cd312102e3f42c8d8632000130f4084378630e402c4583e10e63409c5e1581540384a00215a0f45787b12e1e4320110e4714318bf,
0x8a50f0021878df62c0001a11604c3d0210160f8438633212ac1c98e0001e810849146140300900d4158c80ab0ad07a1c8e28640220e0e106317e0f8170001e81082009228c2806006663e5583931c15a0906b0091aa2c48e0040003d02111e124518500c01b04818f0422022907f9021340701900d13a3481b9290000d04c102,
0x92a06035816a0614a1e04c88910e1680789c010c3c178ee06a0840000522c0999101917800c401dd17e148563201aa2c48e0042421103331f1e220c608450fc02c3d8eb214094508a61b8004318bf28e2286d8311260f01f02e1967e06100023e1a02087f21a33c7189518a22c530060200485a8301521c8098961c8c6c0789c,
0x8e70fa23c0b8ad2300a08db1d1461886383f19a1f0728180000d08b1021e81086f8a4130c8cf40393c22ac138810322f0ac0710a63c4418c108a2500107e01624c5f07b1d64281290d19e38c4a81002425c308131583199090f15c2700e09b1ce1f44781715a4601411b63a37d8b043202228338f5100224900280ba40c9782b,
0x87715ab107cad0124008598702920686e82312a0d87100c1880005e84b1c22dc6183b0f402c0701212e1a43f846026294873241461886383f1ca060001161e80f0210df148020081201b01f1928a30fc02c8d0280f63c88c8ad1d86800b3151461886383f19a1f0728180004587a0421be2909007c21cc905709c0384398a89b,
0xb2418e0fc728180004587a0421be29004010240210570fc0f8c9c548aa01c189618af0fc2b5620f95a0300018bd026248011490343741189506c310000970d230c1d90e04a0391b10d10a2fc2b07c64a28c310c707e3940c01112e0008b0f40781086f8a4010428059201b0c987287003a0e80d8733a00e44d86258619d7c86f,
0x8a465204c5e19f124008a481a1ba08c4a8361226c0620000322cc4b8691860ec8d02821c0940723623223c868851de1303e3271fa1645786c10a10c6c32618e0fc7281802225c001161e80f0210df1480208500b240ca05e0fa02a2e16a0f95a0240cf9490343741189506c310000bd09630c1d87a0160380907f08c04c5290e,
0x8bf0cc2493688232e23c1605e5061841581801005c5691805046c518f11063042287e0161ec790151822ec800ec3403f0d30ab0da350048d70a24780200022c3d0210c61c80f88e0b21b84803e0d821cca82a1206502a0030a70d40280800d0ec228338891f24002110b2363fc8180911226191800068458431021e80f0210df,
0x8e50301946304005c0008b0f408437c1f11c0202c86e1200f8cb1288ee4043c4768394ae1cc3d88400e19d7c8ae01c20d018ad5885240d09506c310000bd09630c1d87a0160380907f08c04c5290e6542ac3688105a350048f95f028c310c707e3940c0d70a24780200022c3d0210df07c470080b21b84803e0d865600c5e813,
0x8692920684a8361226c0870251880000c8b321629c6183b2340a00723623223c868851de1305f8560f8cb06b85123c0105186218e0fc728180004587a0421be0f88e0101643700592065a2f05c2d41f40544819f1f2b60a481a12a0d86200017a12c6183b0f402c070120fe118098a521c6987e85915e1b0428431b0cac6383f,
0xac4292068561d01880003901d1860f037877124cb84a9581461886383f1ca060001161e837c6e0661683601c0b11f01c03e10e178cbd2d8bb3a420d018ef49c2b5450730f2258010c707e3242c0952b00008b0f41be3705a0d80702c47c07c21c2f04932e01c2ac368ad588350048d90b23f0cf8af0fc300018bd02624801097,
0x8a30c431c1f8e50300008b0f41be0406e0661683601c0b11f01c03e3324fa3bd3b92f144278d107266024c098bc65e31c1f8ca02c3242c0cd0f80008b0f41be370330b41b00e0588f80e01f0873310fa138c393e5102800f13b0ca27c5112e4fa3bd270a30c43280b0c90b03343e00022c3d06f8d80702c47c07c21c24839330,
0x8711ca0e80d8f95f02c0028394ae3640b8b505e19c2212065a0280800d0ec228338dd0f42cc3801112a224688e20181001711d07c3842483f0700243c0a46523940c0c707e28c31000068458431021e80f0210df666074399d00de1dc56ac4124008a481a12a0d86200017a12c6183b0f402c0701212e1a43f84602629487331,
0x83b18400062823142298001161e8108520c62401f06c10e1bacd58f11f072304228b200a1f8058b110e1ec790e00183b0d00b5620284530e30f424c1e147114308000c50460008b0f40843189007c1b04386e8e466874056ac40e40745e8130de1dc4900212e1a4a481a12a0d887025188000858a71860ec0723621a2143e332,
0xa3e22a4582592302e2b42726c2206141caa22300a03999223c0108d8a31821148e8940fc02c580050f63c85998f1d86805ab1013e05064892292068620001860c46d0011bacd4001160483d0210de1483189007c1b0438723360161fc2287b1d63018f10a04a47c3410d19e298030100242a43901312c3919a14711424c1e00f,
0x8f4148318900080203904a0dc2902c86bb391ce4601409a03846d8e8000684588109c130ce0210ff2064047c8980382203389d13a22c3b00c02002c350091382980300e0242a43901312c3919b011116310000c3062368008dd66a26d1480022c218810241e81086f0a418c4803e0d821ccdc0f9331764c41992f4ea331888ca,
0x8ab0da204168d401235d9c86f0ee368008920042cc381490343741189506c388060c4000394390e116e30c1d8a800c038090a70d40444b80a0200343b08a0ce2247c9000843fc818091122619c0bd0961e80589d15c25c3487f08c04c5290e66e37d99800068458431020483d01e0421483189007c1b0ce95f8f858c2b412000,
0x83422c2188100d6780645e0031007745f852158c800b8ad1e220c608452300a03f00b236c743d8eb13222485025010040868cf01a8200801228e2284983c01e0ec6100018a08c508a61368a46a8b12380100003422c4087a04218c4803e10e0240288f0621943759d8e507406c3801d072a883987b23c0105700e15ab1c8e8b1,
0x85915e1b0428431b0ce806b3c1beccc0003422c218810241e80f0210c62402903e33e062368008c20003759d8c511632cfc01002418c5f80f1380f81700802047c340e30de1043f80b0d4298030b50602a43901312c390d30000684588100c1e81086f0c62402903e0fc21ccf4210ff2064047c8986702203389d13a22c3b000,
0x80a02042c8d809112244d809863a0645991a0504644790d10a3bc260bf0ac1f19f00d67837d99800068458431020483d01e04218c4805233f2ea2b15f8735a43e00a8fb1782e16a09033e5240d0dd0462541b0c4000394390c30762a00300e02429c3501112e028080091122f4258986701e80589d15c1fc2301314a4399e8fd,
0xaa50004587a0de14a1f06c0f821c278a40bc0e4d040900f07604c4b0c20003919a0c50460008b0f4084318900100f8360870dd68003856ac71561b44082d1a80246c8591f867c5787e18000c5e8131aece46d001124008598702920686e82312a0d87100c188000728721c22dc6183b1500184b86901c8d85386a02225c87025,
0x8f95f02cc1c88105a2ac368d401235c2891e0084741f00022c3d0210de18c480528100f83608734339a4b94b01f3d6329388915a83bc238b91322080388506e300018bf0a41c4300ac01c52c628af0f61c9a083f0700008b0f41bc2943207c1b03e0400aa21c2785a148178d083292e5cc4e9440834063291f13f0fa2b54504e,
0x8090ca3182002e07e0e0598391ae1448f00423a0f8001161e80f0210de18c480528100f8361a28e50e00741d01b0e61ec1ca5715c03833af90003d01e03e1643607c0aa0dc2b1a227d1de9dc97865274a206523e27e1f4272a50e668849813178d08a481a1880005a8301860c44f8141c8ca86d0011bad00328c60800b81f838,
0x9480f8210570fc1c8d1c0900f07604c4b0c2000390c40c5046000630101643206eb4639a4b94b01f3d6329388915a83bc238b91322080388506e52c628b5060300018722ea391638bf0a41c4300ac6881bc3b8da002248010dd0462541b0c40002f4258c30761e80580e02425c3487f08c04c5290e6862ac3688105a3e57c0d4,
0x84005c0fc1c09f0282541b149034310000c3062368008dd68c3255b0e10922cc1c91e0084741f00022c0907a03c0843786312014a0403e349386079768915a82e45e1430900008b0f418c480700641643704a1481082b87e0fb178d205e0b85a83e80a89033e3e56c0bd0961e80587f08c438d300022c3d0210c62401906e094,
0x80e03e7ac5586d1020b47caf81a80244a8360004587a0de07c470320b21ac36c628ee1202f0570d869407c97a752622e82592322a4585001e2661048818509c9b051a1603c9f01c9861de11c399a210401c3f00b15609c498131020643d84b178d20a18481f40547c8261600145a8301c8d1c7e85915e1b0428431b0d14328c6,
0x9b021c0943f8a30322cc858a72340a00723623223c868851de1305f8560f8d24a481a12a0d8620001860c46d0011bad1864ab61ae144598390ca3180889723c0102002e0140408e83e1c21241f8380121e05233f01acf06fb330000d08b0862040907a03c0843189034b52c3293894b18a2d4180722ea391638710c04bce68ac,
0x90f15c4601409c67046d8e89911203c4e00802038c378410fe02c350000684588100c1e81086f0c60cc29da695817a12c4a0020f402c4b8a80fe1146031f28e2284983c18400062823142298000f40843183304021c1f06eb4c00a2c4130b50603e00a8e433e3eda40fd0b2361a50af0fc215010c00062f40989200425c34891,
0x8c30623680080022c0907a0de18c1985a0d814a1906e07c1f0439a80241ac024561d01aa0b439341100d081ca5707e0e0558a90c4044001161e8378330b41b02943209e2901f07c10e178d3c0901312c03c1d8e4018308000e30f43141180018c380080dd69c0480989602222c7200c188000708d01860c46d0011bad303e88f,
0x83f0702541b0f96a25240d0c400030c1889f0283680080022c0907a0de18c1985a0d814a190380dc0f8d49528733a013d1f0ad04832c190d60122c97c0d51184741f0394ae0fc1c0001e8378330d814a278a40f96a29f477a7725e9d4259231948f88a916220614272a50e668849813178d3c1ca5707e0e04f81429206862000,
0x82e0140408e83e1c21241f8380121e05200614ed346c81716a0bc548540ce1109034b01acf06fb330000d08b0862040907a03c084319a9832164d2865271122b5077847172264410071020b4428371a8024600031ae0905f9d4158740a58c515e1ec3901d0de1dc768f217a12c490020f402c4b8690fe1188735023a0f81ca57,
0x8e221c0583d09212a1f1aa8061521c85386a1c8030050101c22dc0489c000030520e201ed51388cb064204168b2694350048d70482b0e80af0f61c80e8bd0261bc3b89200425c348913604381281916642c5391a0500391b11911e434428ef0981f1a909506c310000c3062368008dd69c1c47283a0361946301112e0e52b840,
0xab916e1b87c2c61ac0245a0051aa2c458894000090a50b21b83904f0c82403608eb5711e1f1aa89400424c5f07b1d64281281715a43c571180502719c11b63a264448080204346780b12e0400900f6a80001a1162040307a0421bc0484b0a41c4d58f08383d02ac138810322f0ac0f11063042287e0161c4298001e81086f0a4,
0x8650ea3e57c11e008475ab86f0ee2f40980022c0907a03c2942c86e0e413c320900931b0d685f8620220f9a20675f20007a03c1641b86c0f80c82a85635943c3bc238915a82080388506e300018bf0a41c43000022c3d0a50dc1c8278640bc1002e056b5850c4b45e929172138150200aa12cb484d11a08c6f8a32c44491612f,
0x8a32c4448e612f39a07ce18915a82e45e0fa02a3e5ad9310663280b0cd1342d00280022c090a50b21b83904f0c81782107e0b06b8a18968bd2522e42702a0401542596909a234118df1465888922c25eae45b86e000090a50dc1c8278640b016a3e5ad80710a0dc4189918000c5c35817e148563591561b44082d1a80246b851,
0x89217c2005e35f6ba3f42c885086361ad0bd0260008b0241e80f0a50b21b83904f0c824024daf28625a2f4948b909c0a8100550965a42688d04637c5199c22473098aeb25e7340f9c3122b50a18481722f07d0151f20985835c000090a50b21b83904f0c8178458420fc6baa18968bd2522e42702a0401542596909a234118df,
0x801150018070121ba1e85987014e1bc088951c4d580003422c4081200c1e80f0210de024258a50a46c26c00ca251208787784c0f802c3d84b178d7c3f84621c09440a2f21a16c5f84f0e214c4a0021ca1c84f8141922486d0010004587a0de12c5286e0a9184380850926c001c4283710611c600031dc884001161e82a4610e0,
0x826160014001161e80f01f0ca1682c86b0bc0dc361b21c303ca5c48ad42861205c8bc1f40547e8591b0d884283718000c5f84f0e214c001161bc5281f0641942d0640f81ac2f04ab634e22456a0ef08e2e44c88200e204168d40120008b0ca1683585e0841b0d89af1210a8249b00c912427c0a0e50e442c538e116e30c1d8da,
0x8bc6ca3e4130b000a4cc5d9451b63300b00022c3d01e0de12c5281f0642143285a0b2190359b301f262bac979cd03e70c48ad42861205c8bc1f40547e85910a10c6c3640de1dc4900212ad8c7c826160014998bb198058001161e80f06f0962940f8320ca1682c8640d6178d94290be0062b1a20c106e2ac368846c4350048f9,
0x80b0fe1183d84b21c0945e00321a16c5f84f1280086087e1261dc5700e0dcd10558a907295c310111b205c33844240b188f85115a0906b3661f209858005192ad84b8612961ac6586416a0c07200c1c61e8001161e80f06f0c707c3803210a1ba2c9b39b01209900ca251de1303e00b0fe1188702521a16c4a00212604c3d84b,
0xa251de1303e00b0fe1188702521a16c5f84f128008498130f612c5e36807295c6c8170ce1109000423e0e45936716a0c07200c1c61e84b8612961ac001161e80f06f0c707c3808e064214375b48241acd88561b610a0dc6000317e13c4a0021261dc372f5196190001161e8258a50dd1681986c038178da0f601944a3bc2607c,
0x8bc03e2104036c3600651289043c3bc2607c0162040c87b0962f1b507f08c4381290d0b62fc278710a6250010936bc2cc1c80022c0907a03c12c528850dc13c3209011f1c8dadac0b91322b00708200e2ac3688105a350048d90b23f1ae8af0fc2141b8c00062cc1c8d70a20008b0241e85286e09e19047c720be178da8f6019,
0x93203e0001214a13c4c09736f06e211b60c00060794b8bf0a41c4300ac6882ac3688105a3500480022c3d01e0de2940f8320c81643587c1421781b86c36e0b23f00a8d80123ecc00d505a2dc388806d82141b8c00060794b8bf09e1c42980022c378a503e0c83206b0f82842f04ab6d3d62456a0ef08e2e44c88200e0008b0f8,
0x8331f2098653661600145a8301c8dac6b8511660e48f00413e050648921b4004001160483d01e0de12c5281f11c0c84286e1206e26005b8711f40544036c1fa164428431b0db8378771240084ab6d0004587a03c1bc258a503e0c8320590d61f05080f8bc6e0a18968bd2522e42702a0401542596909a234118df14634c891cc,
0x86f0ee249b90ab1521880880022c3d01e0de12c5281f064214320330b41b02c87c0bc6e6128a136d194d986b8241586d86000317e13c4a00207295c001161e80f06f0962940f83210a1901985a0b21f02f049372360240f581944a3bc2607c0161fc2310e04a4342d89400424c098810321ec258bc6e0078e692e6de50c25131,
0x8d81662f1bb0241acd88561b610a0dc6000317e13c4a0020004584b0661683601c0ca178249ba84a284a5c6527103e7ac489b00328947784c0f802c3f84621c0948685b128008498131020643d84b178dcc7caf80e23941d01b07295c001161e80f06f0962940f88e064214320330b41b02c9ba04a284db8653661ae09056359,
0xa571b205c5a82f0ce110903711922486d0011bada4858a701c048328c602225c2002e0140408e83e1c21241f8380121e0523612961ac4b8610262b0633531beccc218ab07a4707b04001acf00003422c218791020483d1bb837108d88600031ae0905f852158bf037877124dd41ca571960c8001161e83784b14a07c470330b4,
0x80c2201386e8c30c40f0370df6f67809082f1fa238000920785003808002c358780b56f4040048890168444c3380000d08b1020180388609c6f20a08db1d23223c4c91b0f85608502521a16c0003422c4084a8bc21cde0f601944a3bc2607c0161fc2310e04a4342d8bf09e250010930261ec258bc6ec47c1c8e30e02c9ba039,
0x9020180385e0956f80e45900523c71c5ab7a1e220c6b8240fc02c5600e0fa23c0b8ad15609c408190f63ac8c028178de085025236348878ae138de48685b1280085787b12e1e43901d0e227ca40222964448a0902262342602a282260588580964986401613c0786687c146188508a61961900783b1260f0a388a0000d08b102,
0x83d2300a05600e236348558271020643d84b138de45e37c21a16c4a00215e1ec4b8790e40746fb7b0de30c1c01b1c61e80783b1260f0318bf14a0e00003422c4080603a2201386e8c30e00fc1e37e0541344684b24c4484809e03c454888a31904447484f17a4b143129172000108a0296df45709c6f2439bc10d0b60001a116,
0x88a0ce108170892260fc1c00a020291aa0091380004300c08038807b8004e2a8070bc6f82b41e894004190088af0f625c3c8670521c80e84205c1bc618631360fdbf0380360f47f11412044c7087113e5201114711424c1e00f0760001a1162040301d0402201386e94a186dfc418f03c64842207e0161980887d11e05c56865,
0x91b1a443c570a50f0271bc8080204346780b12e0400900f70037c1f8970c204c560c600030dbf94b6fa38c3d0cb0c8314118a114c0359e1111d213c5e92c50c4a45c80006845843102074100108dd706240898e122a3f8a402207806ca38cc07230c0003a22052837b823c6484220001c43785209202c1c0400aa1e019dc0901,
0x867192ad8a586b1be0fc449131661c05386f18c0000501010a0dc713801c22dc6183b0122706000301cdf06283617e13c06b3c0000d08b086204090200dc178255c209b0c47741c01b1585581e8860e407437b8223e7f433b811e220c6084515609c408190e214c3f00b1785604a0020fa23c0b8ad1262f83d8eb2300a085025,
0x8ca25cdbc988ba140078518621ca060001160483705e14a13c37c6cb86008475ab91f5442ccc78c91944b9b79311742800f0a30c43940c0000483703914a13c0e46f9201b0e14e692e6de07db6131066204168ca6c4350048d758c3e4bf9451ea3642c8b511c3f1ae9210a8394390a800c2941c03e05c27c0a0432023680088a,
0x86f1c4e005300601c0485487202625800086018100080a41cae24180b400a391ab8b11284700211f544000120dc0e45284f039190480590d8710030708871c61bc5800514c0185a82f152150903851b2e185998f1923289736f2622e85001e1ca06051862000458120dc1781c8a509e0722906fb876ba3f42c8850862ccc78c9,
0x8c106e2b0070846d82ac3688105a0008b0bc15c07c7c0d571a19c4590111244c2102e0140401f8380121e00008601810052b8c7104842a0d97142a0030a70de388060b331e395c48e11a0324490da00237dc380022c2181200c0803705e07229427808039148e2dae8fd0b2214218b331e0008b0241b82f0a509e1903906cb8a,
0xb5713e05064892000458120401b82905e14a1b62c8900d815c391c780c1c221c7186f1600145300616a0bc54854240b186b0091aae345998f1f2ae40f1cd1923289736f2622e85787b1400786cb860e4e2c4f87428c088a481a02222c620001ca0606383f14618852b8c000458430240181006e0bc2940e4610df71c00c5f852,
0x80b0d4295c600d6780001a11610c4082010a1c029dc907b0e4e205738f1b2e2872b9013e05064892000458120401b82905e14a07236c591207220108e89423e1a05800514c0185a8301521c8000a416448072b9011c2d1b10fc6ba32c1988506e4c1b78c00064bce68bf0a407dc68ac5f2350048663fa35d6311e0083e57c11d,
0x88a13e1d0a302229227c3801d18e1843987912c00849b9314ae3006b3c12ae100003422c218810240803705e14a0dc0e5ca39116663c908541ca1c85400614ee48708d01922486d0011bee38858be1860f052b8c01acf00003422c218810240803705e14a07224dc982521e2b8868cf138ce0083891322247200c0100407186f,
0x80212e184498be18c0008539218a22c53006020e245487214ae3006b3c0000d08b0862041004a0c21c0395cb80c1c221c7186f1600145300616a0bc54854240e545998f192328971691b2e187281814618800116048370520bc2944784f04b1bee59ab91c0082ccc7800048370a511e13c3906c0c8240e54458c4000041c58c3,
0xac60002c87c0d823c481cd18016e1c47d015100db07e85910a10c0011617807c7c0d97320185485414e1bc903951c40306cb8a1cae5c708d01922486d0011bee582502a1862284f87409a234a3022224240a4b0223e7f48a8fe0ce2441e01b072e5037b8214ae3006b3c12ae100003422c218810240741008804e1b82f0a5398,
0x8181c8e6c971690940a8268b015a5d45037d18e1ac518c80e6314a539812ae10888e909e2f4962862522e46eb8314ae3006b3c0000d08b0862040901d0400422f1ce00c1c221c7186f1600145300616a0bc54854240e688f9fd0cebe46cb991f2ae45998f1923280f1cd000458200dc1482f05612f1c8e6c0211d162350048d7,
0x9e00fa23c0b8ad2300a08d8d2138de46b82421a16c5600e1280080783b15e1ec4b8791840003901d18a0683889f2900881e8fe28e1d08a09013c0788988d1422c02602a1fa23825969168014a089825e328588581461886383f0000d08b1020184402707a1002485514a0dc37c900b2192e74000c3062314458da002041c48df,
0x89573c31c1f8e50303280b0cd0f80001a116204090060401b8290490aa2941b86f920190361cfa7d0fa23c77a4d1f22308c02803e1046a009236348878ae26407c6b824138de4978a21580380783b13c6885787b1840003901d21a16c628360e214c988332861280003422c408060dc1242a8370c61963604ab9e1061f8058f0,
0x89c6f203c1d81f0823080013203e4342d8c506c4bc51094004278d10970f21c80e8710c03bc238ac01c208038af0d8214218d873e50c251310663280b07b0962040c8930262ac138c707e3343e000068458810240181006e0a417a528370df240321d01fd0ce32c8f39515c0384f87415a180a302229227c3801d0e61e44b002,
0x8d8012271bc8d70484342d8ac01c250010af0f625c3c87203a1c44f94804451c3a09e03c354588a11604700200f7001301511f0723ec6a0e30e012cb48b273a4bc650c8740295c600d6781ec2588103224c098ab04e28c31000068458431020481008804e1b82f4a506e1be481d086e1f09f05b2a90fc02c3e88f2300a08d8d2,
0x9690fc02c978ca0fa23c0b8ad19063c658322300a059005236c74588871322247000c0100407186f0161a85300623e7f45a82f15215033844240e847281814618852b8c01acf03d84b102064498130dee080003422c218810240741008804e1b82f4a50df744aa45b86e1de11c3e88f1f0054410072300a07e85910a10c8d8d2,
0x9eb1226c00ca251de1303e00b0fe1188702521629c0701221a16c098ac128008631a212e1e43938807006c1e8911f2be0331fd23ad5c8f3951cae40001160480e8200dc1481e840092294278641201640406c3a32ac2b4ee87203a18c4d87113e0e00d9480440f47f1470e84504809e03c44c468a1160130150f11063042284b,
0x9020480e8200dc0f4200490aa2941b84f0c2190380903a56de4bce693143a07d0e0913600651287f08c4381290b14e0380910d0b604c56094004318d10970f21c80e8710c03bc238ac01c208038af0d8214218d87460444a8e2018395c800022c0901d0401b82903d0801242a8a506e13c32070120164e91b792f39a4c50e81f,
0x8e11a0324490c306227c0a0da00237dd106f704295c600d6781ec2588103224c098ab04e0001a11610c4081203a080440270dc17a529d30830fc02c781dd0fa23c0b8ad1580388c02815e1ec8d8d20e40744e3790e214c868cf0c62844a397020e248e00401ee007218f23e0e4718701960c8593a414ae3006b3c0000d08b086,
0xba71f2ae45998f1923280003a080370520aa0e44bc723a81424700206202247cfe8671220f00d83930c194d18d758c0001d0401482a8390b21f0481d39c70c626c788831580381c01b0fc02c5787b07a2183e88f02e2b43901d2300a038853236c744a39713246c7200c214e487186f14c0188f9fd16a0bc548540ce110903a5,
0x8181c8ea0971690940a8268b0140df46386b146320398c5294e9855827178e7052b8c1bae0c278bd258a18948b92223a4100550821381d8570462807a37701acf0128e80f04903b93126ca1c9c9302064bc180d61e64b04389e0ea4ac168dd04cc88178ee06a0840000522cea4060e110e38c378b000a298030b505e2a42a120,
0x87b09a3c44208f058179418610560600401706a3a1428eb0680d8068330140d41081501e459d48cb0c838c3d0a70fe000028bc1ba1046fbab08c4390a07e01620c3307d0ac1ec2688f058179418610560600401706a3a1428eb0680d8068330140d41081501e459d480000a104630a417eea8000c3062314458da002041c48df,
0x8051782d83f3ad0c650c241451e23e80a9082aa3e43700011c5007e0b77580108f83923a7185900516a2387e0151f6120a106328a3c4841551f21b85b0501763386b8b5172264480b410401c468cd1023007603a1de1303e00b10a0dc3f84518000c5fbaa2421505400614a124a08981621607000c1900587281819a1f06383f,
0x81501e459d480000a480580801ac2d1d78252162f8868cf1240080801212e184098ac18cea84a84f17c00c87846182114000051781045200e0feeb8280bb19c2e44c8901682080388d19a204600ec074215010ef0981f00587b09a3c44208f058179418610560600401706a3a1428eb0680d8068330140d41081501e459d4800,
0x89a168ebc6b8b510401c42a021021c47784c16ceb43e00b0feeb8588871c00307287215001807b540f61344782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea4658641c61e85387f0000145e0dd082030900a47600108e9c623e0e4590051e22100c00802e0d4742851d60d01b00d0660281a821,
0x91675232c320e30f4194630f509c37dd580000a2f06e841018528903b303e4c57592f39a07cc01430902dc388fa02a200038fd0b2214218001903e0990821b2ec94b81f30050c240b70e23e80a88000e3f42c885086360048d50da2a8070af0f61c80e8000c8378a503e1ac3207c06e1042b0383b1130501d60c802c3f4470cd,
0x9d007295c33af90e4a946cbb209e8f84f87428c088a489f0e0ec4568521061985f0030de1dc608451240083f00b12a16c3e8852662ec860251980587c82621629c878ae12e18464ab6160014070121380706334e1ae1445983916a0c0098961363a80889723c0107200c0140408e83e1c21241f8380121e0523b00f61344c820,
0x8a70fe000028bc1ba104060a476a740568520e47585f0030de1dc608451240083f00b12a16c3e885218094858a721e2b84b86101c0484e01c18cd38098961363a8088971c8030050101c21240487807226c520060c4044548540ce110903b30f61344c82022cea4508a61c61e8328c614e1fc7a84e0000145e0dd082030a53b4,
0x81212e184098ac0000388709418eee46b0312540b48702a0ba3f8210272584047c8292403c8200880ce3dc5588b2020bc771031840d806833014459d4835042000028861e810ddc3b601a1d8450671123440000510c2f06e84176e25c0834e014040708490121e0523b518e1aca53b40002f06e805082031db054240ec054006,
0x9011f23fc870880ce0b06b08b1bc0c49502f1dc40c6103601a0cc051167520d41080000a21815bbc50e4dc989392601d8920301ac1d49582d1ba0001707804eeeccb84377023c1605e5061841581801005c1a8e850a3ac1a03601a0cc0503504205407916752000028862403908707c1043187a3ba04a42c5f10d19e24801010,
0x8dc018290640df77e040058ea0122704d01c01c0484e8ae026294870252162f84900212a0d80888b00026006096218315df04518000c3f3ad17eea85bbac18e0fc7e88e1bc0045a0052822606d8921621604782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea4000051781046e0a4164325de842,
0x8a4184319e001d0e214c378c30e66884a0020709b84983c18400062bbe13e2889701f2661040f258176410841551f21b88688516ceb43e00b12e2a03f8452861289883318000c6501617eea86687c18e0fc3d84d1320804782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea47a84e0000145e041,
0x89e2941b8410ac16af092c0bb3a43e4460d90d8350b08ae5d81cc4303c0360e42e0f20803dc6b8246de4bce683b1e807c209124584c9170e50e44842a13106650c250ca02c3344d00011c1907a0dc0842a46409e294208560b516cf044290c77c1f0058971501fc228c0006310000bf7541ec26899040459d480000a2f02080c,
0x81f0823e80a88000e4c9d90fd0b2214218d8012354368aa01c2bc3d83d10c394390d758c4842a0001e8370548b2190278a50821583e039bc30fa138ed13e5101cce813b0ca0e44d92e03e1880893308219d7c81e4b0364218bb208210039082aa3e4370810e22d9e09430944c4198ca02c3344d00011c1907a0dc0842a4590c8,
0xa830c20ac0c00802e0d4742851d60d01b00d0660281a82102a03c8b3a90ca3187a84e1ca1c8908541500185387f0000145e0411b8108060a4164f14d612f39a28c6981f0824c9d90d87100e0c29111de518110001e8370900b2190278a50821f01c8a40247881007985c1ee35c1c01b048dbc1d8f4262bac979cd2861208922d,
0x8ba4323643604e3b42b9760390b83c8200f71ae091e214913e1c00e8737863e4130b000a2d5e10ad0a420c330be0061bc3b8c108a2480107e0162542d87d10a4301290f15c2700e09b1d40280810b14e0244e00e02452c358970c204c560c67800444a8e2018384680c306227c0a0da00237ddf8c977a1ec2689904023c1605e,
0x8f4084438590df240325e3a0310401c6c85915a77442a021f8eb0408711de1305b3ad0f802c318a10feeb8a089823801007b5419063c8f8391c61c065832164f14908541ca1c8540060f61347888411e0b02f2830c20ac0c00802e0d4742851d60d01b00d0660281a82102a03c8b3a914e1fc000051781046e042018291e31d2,
0x8a80fe1143d84d11e0b02f2830c20ac0c00802e0d4742851d60d01b00d0660281a82102a03c8b3a90000145e0f41b8438630c826050860bc831220c3307d0ac2f8018c108a1f9d68b77583f4470b400a5044c0b10b023c1605e5061841581801005c1a8e850a3ac1a03601a0cc050350420540791675231c1f8e5030000028bc,
0x87d0ac2f8018c179050c251310663280b0c978e43c5709c03826c7500a0200243c0a478c10ddc0f509c375db80d0ec228338891a22641011675231c1f8cd0f83940c00000a2185e04116437c903c903a1bc618733440e13709f1444b80f8710a64cc208940040792c09317c2ec8210a04a420aa8f90dc434428b675a1f005897,
0x8c179050c251310663280b0c90b03e57c0b000a0e52b8d902e2d417867088481e48cd0f831c1f88f058179418610560600401706a3a1428eb0680d8068330140d41081501e0fc1c11d07c43c5709c03826c7500a0200243c0a478c10ddc0f509c375db80d0ec228338891a22641011675200002886178104590df794ee841866,
0x8860c83d05290e1643784f0c61285203e082158481e7219176748272a50002387a0a51bc278a40821683e0390d879a66c979cd14634c0f841264ec86c0091aa1b45500e15e1ec000f4190278630941042b06b0f80e6f304290c77c1f0058971501fc2287b09a2641000022e030628c1796964399d0176748568521061985f003,
0x80d0ec228338891a22641011675227c0a0c3062368008df794375db80000a2185e041164319e78c01d80e8400071deaa07e85915e1b0428431b0f3439bcc1f20985800516a0c0723ba1ae1448f0041e22104782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea41f83823a0f864ab61c212400005,
0x8c956c000320f407c380590de13c528370821583585a8737a0740393cd1f2be01ca571b205c5a82f0ce110903ce15a148418660fa1585f003182f2ca481a12a0d86200011e0b02f2830c20ac0c00802e0d4742851d60d01b00d0660281a82102a03c328c607e0e08e83e21e2b84e01c1363a8050100121e0523c6086ee07a84e,
0x83601a0cc05035042054079167523255b09f028368008d70a24780200000a1907a0dc07c3808e0b21bc528370821584805abd20d82b9858d85f0000320f407c3808e0b21bc528720f97a235c1236f1ec100979cd1e61700f84107006c993b20763946c0090e0ec46a86d1f2c2c5500e15e1ec1e8861ca0c0988331940586689a,
0x94309007c208fa02a4c9d90fd0b20946b8d85f23d8200664ae3cc2e0001e80f8590c813c528410ac1f00e5e9a5803e1045d9d226407c6c86c25ea70572ec1468581c85c1e410013bbb1ee35c3c8e8048f107cbd129227c3801d0e6f40a184a2620cc650161ca0c06689a05e3b84782c0bca0c3082b0300200b8351d0a1475834,
0x899040459d480000a2185e041164f54360ae5d8361e687310c0f00d8397a65244f83b1ca1c1d88f904c2c0028b57a435c2891e00823c1605e5061841581801005c1a8e850a3ac1a03601a0cc05035042054079167520fc1c11d07c3255b0e109227c0a0da002000028641e8370528b21bc52837082158481ea36f262bac979cd,
0x8521061985f0030de1dc608451240083f00b12a16c3e885218094858a701c048a586b12e184098ac18cf3c4f8141b40046fbca0f61344782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f0ca3181f83823a0f80889721e2b84e01c1363a8050100121e0523c6086ee07a84e1baedc0687611419c448d1,
0x81421629c6183b07295c6d00101c048338441be060098962400107200c23e0e4718701960c8593d521e2b84e01c1363a8088970140408e83e1c21241f8380121e0523c601a1d821bb811419c6ebb71ea138448d10f61344c82022cea40000510c2f020bd6432138ed0bb3a43e57c0733a00e52b8d902e2d417867088481ea0ad,
0x8c6164374903d808c1f9d690e78e2ddd612105e3f4470b400a5044c0b10b03200b0cd0f823c1605e5061841581801005c1a8e850a3ac1a03601a0cc0503504205407916752000028bc1e8108590ca1bef5c010970c224c3b8c60001b80e8c50341c44f9484d81cce80ad0a42f8018c108a1f8058950b61f44284f47c4301289f,
0x8d902e19c221207b051c45093078308000c50462845306317e2941c03e05c000028bc0803d0210c6164375ec9891061983e85617c00c878461821143f3ad16eeb07e88e168014a089816221c641881c003072b9011e0b02f2830c20ac0c00802e0d4742851d60d01b00d0660281a82102a03c8b3a91c61e8000051783d0210a4,
0xbad12e2a03f84511e0b02f2830c20ac0c00802e0d4742851d60d01b00d0660281a82102a03c8b3a92620cca184a0000145e0f41483186e0e4196305ee2bd14c0180489c15239007012018f2c0888b00045c520e418204862bdb3521ccd100018c3706089e158249ed07110001c5b3ad10680c428370fe1145683d180c7c32011,
0x842148318590dc240f782310e32e1f8058830cc1f42b07b09a23c1605e5061841581801005c1a8e850a3ac1a03601a0cc0503504205407916752000028f4084318900e417ef740e86f1861c4298733440e13709400424c1e0c2000315ed81314a27c5110e7904b80f8c91304cc209400c60792c1451e22ec821082aa3e4370b6,
0x80c712044458c400030c188da00237c0c01312c39006083406384438e30de2b41e8b000a298030640223640b8b505e2a42a067088481ef0dd7b21ec26899040459d486317e2941c03e05c10ddc0417ac000028861783d0630b27be2bc093db018f2c620001860c46d0011bef5c65bdc18000c5fbdd1cae408b3a90000145e0f4,
0x8c2000314118a114c000200f40843188f0c0158375f08591b080c7e01515a774410071f21b84087116ceb4428370fe114788840300200b8351d0a147583406c0341980a06a0840a80f22cea4658321f63508f8390000145e062166305f000710a808408711de1305b3ad0f802c3f84621c094868b6134070858a713a27407012,
0x8e57c4375f090f08c1f8058ad0a41f42b0be006305f011f07232c190b27be1ec26899040459d486317e2941c03e05c10ddc0417ac000028861783d0633e316c4301289a03842c5389d13a0380900c712044458c400030c188da00237c0c01312c0004c0860802906310e1b8395f10b12380106a3202421103331f28e2284983c,
0x8f4164375f32031b205c569dc240e4072188192f90410071021c45b3ad10a0dc3f8451e22104782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea4318bf14a0e0000051780fc590dd182f94470fc7582d0029411302c42c00011c2c85b8c97c8c4c519621b205c5a82f25e32858858240f746418f,
0x8b21b82fdf43b22661047cab903c7349736f1b0e549883323e1d4650160c8f086689a2421500008e1e81081214a1643704f0c81042b0370e41522d5f381c13a2744d8b6018e008602501cee4858be21e118490020fc02c4a84f0fa1585f003182f947187a0f61344c82022cea41f02e086ee020bd612e184633e3000014430bc,
0xb890140400689d1380704d8b602233c0489c218094073b92162f83787721e118490020fc02c5685212a13c418660fa1583d84d1320804782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea45283804a35c7b0401e63f41f02e086ee04b8612961ac4f8141922486d0011be0fc0000510c1007a0c7,
0x8f11080600401706a3a1428eb0680d8068330140d41081501e459d486317e2941c03e05c10ddc0417ac04c560df07e319f180000a2185e0f4164fa80e09b1d42745700a0204381280d1c842c538091382a00300e02429c3781112a0004c0a402443071be913e1c00e9487881cde18f904c2c0028b57ce4842a0a800c29c350e5,
0x89d13a26c5b00c7004301280e77242c5f10f08c2480107e0162542787d0ac2f8018c17c038c380b27d425c308c67c618c5f83e05c10ddc07b09a26410116752105eb00000a2185e0f47d680c6c81715a770903901c803071be910401c4087121a2145b3ad0f802c428370fe1146000317efa0708d01b40046ebe60f61344c820,
0x88200e19c148c97c82043884205c2d9d683f7ca2141b87f08a300018bf09e18c4d8940040e00d8970f20f47f07203a4518107113e5201114711424c1e06f7043080014b6fa314118a114c3c44208f058179418610560600401706a3a1428eb0680d8068330140d41081501e459d49111d2000028bc0800e8108b218c375f601c,
0x83a164370900a40e436097bef13e1c00e9480441bdc100007444039146294fb81e0922ac3080007203a3140d07113e520111470e81bdc109e03c52dbe8a11601301504b2d228cb112f1942c42c1111d213c5e92c50c4a45c800074084630dc1802b0720c97da05c900041b080c8e9c623e1d45683d16a0c06b8b50c804472188,
0x8663fa0f00d91e72a0e5c40e57200002003a0482c86e1201483203914a13c361f93b22664746c3ef1f2ae49f28825c5a49d9190940a8268b0140fc0278bd258a18948b91cae4000040074084590dc104480520c80e4289f887428cfb84f01e296df4888e90000e810872144281f80091aa1b46bac6154ea07cab91cae4000040,
0x81a1880006a86d1860f05500e124558a58c515e1ec393f3192fb472b900001001d0240422c8630dc18020856120148fd4048d976435d631330823e55c81e39a000590dc104480720c81a84bdfa35b168014588261f0ec86c3f213e0506d001296320998d31be188513f11cae4000040074090108b21b8208900a41901c9f9891,
0x8830cc1f42b0be0061ec268990400008b8861781001d0240422c8630dc180fdc008df03036c188e4018308000e312a3144581002403c5390a04a4345b09a0382744e81315e031c60e10920004c0860803186e10e14afd9d90d83243e4130b51342c0b11331a637c310cc02c2880f0cb0662845d1306de4bdfa09f0e851811149,
0x87f08a23c1605e5061841581801005c1a8e850a3ac1a03601a0cc0503504205407916752000028bc0802c8630dc182480563fa7b6395c800022e2c86092018a048523f902c32c198cd0f84c00f8de0024bc510db0280006e0c826427dfc00c1c221c7186f1600145300616a0bc54854240fd472be214afd8878460fc02c56852,
0x8011b60c46100018a0d84a0020002382003a18c3704b0f81902e8380a41c8249fd8110ca1d43382923c0102102e23a0f81f838148fe4098a521c094620002162f86183c124f684fbf82661040f2582861207d0150c62a47e8591540386c20315e1f8868850f802c3d84d1f21b864be410401c4087110a0dc5d9042105545b3ad,
0x8bc164318903fd14a049fc90e04a3100010b17c30c1e0927f6395c808f058179418610560600401706a3a1428eb0680d8068330140d41081501e25c5410d10a1f00587f08a1ec26916752000028400742c8630dc1823e0640ba2401c0523fc22a1b80e8aa7501ccd112e03e27dfc1330820792c1430944c4198ca02c3343e0de,
0x8db06203c1d8c20003141b0945ca19c1481315e1081700c7183842483f070291fe0710c02b1fd0f90dc325f20bb208420aa8b675a1fc228c07ee375f60200aa08c500251d01e1dd8260ba0a44002b7780bc7703b0ae3d1f58417ac23c1605e5061841581801005c1a8e850a3ac1a03601a0cc050350420540791675200002886,
0x81716a0bc33844240ff45d90410401c64be42105547c86e1021c45b3ad12e2a0428370fe114603f71bafb04782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea420bd607615c1005504a3a03c3bb04c17414880056ef0178ee0462807a3eb000014430bc164319ff00c1ca060718951bc00408012,
0x8a57180344e89c0383255b09b16c044678e116e0244e10c04a039dc90b17c43c230920041f8058ad0a4254278830cc1f42b07b09a264100970c237c1f94b0d60008b8860800e81202116431c5fbff02404c5781112a031c60e2018291fd8e5030378008db06224c1e00f076308000c506c251728710c0384438ac4062c0028d9,
0x8eb0680d8068330140d41081501e459d48d716a208038810e22d9d687f08a2141b80000a2f0200b21821886ec0103a1c43007310c2b00703c0362ac548391360001d06e15c18e000091b2ec86bac61f20985816226634c5101e1422e89836f25efd06a86d1540385787b0e4fcc9085413e050540061b400453abd1ba62072b89,
0x880056ef0178ee0462807a3eb000014430bc165010088650ea19c1491e0081081711d07c0fc1c0a48040004c040164048860621c04820180c1c6fa472b9000026059012218380900a480405c900041b080c8f87515a0f4320110ce0a48e9c60840b85a83007ef94721881e221064be411e0b02f2830c20ac0c00802e0d474285,
0x95628e2284983c184000a5b7d18a08c508a62223a40003a042318600ac1bb0141e8ac406190088d902e19c22120806384680da00237600863800208038810e2434428b675a1f0058af0fc2141b87f08a300018bf7fe1bdc114b0d637c1f813158319ff07b09a26410116752105eb03b0ae444748200aa094740787760982e829,
0xb821580381e01b0dd000558a907226c313e015e1f86040622cea420bd607615c888e909e2f4962862522e41005504a3a03c3bb04c17414880056ef0178ee0462807a3eb1650100000510c2f0634077da320c78e57c4295fb0dd80a43c2307e0162b42907d0ac2f80187b09a2641000022e2185e040074084598c6181019f7073,
0x8e80f0eec1305d07615c148800462807a3eb082f58178ee22cea415bbc000014430bc8120704e89d1362d806380218094073b92162f8878461240083f00b12a13c3e8560f61344c82012e1840011710c100710c717f020c78e5030324650de0024b8b48db062128150c20003745304d1603141b0a06fa28c640945ca19c4894a,
0x80000a2f4630c01642987a042018376061e5072714399561e22100c00802e0d4742851d60d01b00d0660281a82102a03c8b3a912604c558270000145e8c01e8108501462405007e0ac81625c0834e014040708490121e0000c601837452c0a800189f00af0fc300018bf8101bdc114b0d631a038e30e02ca021111d20802a825,
0x916752000028aa1643d0211201581c81c0c981a2d0468cd1223387603a174140778471722644100710a10c6c1e61ae0905640b1fa2385a00516ef90a0898162160641882421507287215001852c0a28e2286100018a08c508a61e22104782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea440819,
0x81801005c1a8e850a3ac1a03601a0cc050350420540791675224c098ab04e000028bd18c300590641e81086e12015903c5a08d19a244670ec0742e92c8ef4a23c44208f058179418610560000c8b21e81c86c0381f0358640df81c2387e1e5168014a0898162160788840300200b8351d0a147583406c0341980a06a0840a80f,
0x80802e0d4742851d60d01b00d0660281a82102a03c8b3a9000014400b21ac3260825803e1045d8ce26407c480b411a3347603a1de9dc978652861289d2882622e86523e27e1f45001e09c9b051a16292068620001860c44f8141b40046fc0e1930346bac61f22306a1610726186c86c0e65585700e1e22104782c0bca0c3082b,
0x81917a318590641e83706b0c81c83606fc121682446708d19a2e92c0ec07407c208ef4f04c9fc12f1443c44208f0581794186105650c250ca02c3343e0000322c86e0c81c83607c0df13f0445a08d19a244670ec0742e8280ef08e2e44c88200e214218d83cc3f4470b400a2ddf21411302c42c0f110823c1605e50618415818,
0x8c81c90505a09119c234668ba4b03b01d01f0823bd3b9323424bc329430944e9440ca47c4fc3e84e4d85240d03930c3100007334430c1889f028368008df8243e4460d40123c44208f0581794186105624c098ab04e0000c8bd18c2c8320f4084370900d61903906c41381c0e4c307334427e088930262ac138f911835004800,
0x80510c318600b21ba3d020c160743b4668ef08e2305a08200e244670851f63c44208f058179418610560000c880177054c601c348514788fa02a420aa8f90dc2d8280bb19c2405a08d19a3b01d0ef08e2e44c88200e3f42c885086362098f110823c1605e5061841588103224c098ab04e0000c8bd18c2c8320f4084370900d6,
0x8191790240000510c318600b21bb062080c831035c120e53b82b0070a507018c5f8af1960f81706663e1060b0437703c44201801005c1a8e850a3ac1a03601a0cc05035042054079167522040c8930262ac138bc81228453147114308000c50460000288618c300590dd1e905c3b00c818228338a70fe224688bc81210ddc000,
0x80517a318600b21b83d0210641590641703f07010c148a43b819808863800390c40af0f6326080727dc1bdc10d70481941e94b6fa2b2029111d20802a8251d01e1dd8260ba1042703b0ae0a4400231403d20b947114308000c50462845302f1dc3c44201801005c1a8e850a3ac1a03601a0cc05035042054079167520adde081,
0x9484d80e4c30c400013d0c87334430c1889f028368008df0302d41800011c248550ba18c3707a0641cb0680d1484d83100004f43230c1889f028368008df4b23e4130c90b02c0028b505e0e4c312081e1ccab08f0581794186105624c098ab04e2ee0a8810320600401706a3a1428eb0680d8068330140d41081501e459d4800,
0x8bc8123760c00000a218630c01643d20e01a2909b06200009e864399a21860c44f8141b40041c89b1bf048310111b205c5a82f0ce110904141cb06864c101ae0905641911e0b02f2830c20ac4981315609c5dc151020640c00802e0d4742851d60d01b00d0660281a82102a03c8b3a90000145e8c61802c86e0f40841920d81a,
0x840048084560722402920f3ed1ca0c0568241680146b41016216000005100318600b21b80e8108c983a0185386f1521507100c24068470887192160998d31606b4511ac25eea072be221e1a44b00212a14c3801d0de30c1c1c20ce32c528380e65585700e07c0b85683d0823181d8fc0c906c21bb81320808b3a912604c55827,
0x8a600c2d4178a90a8000590a41c8486108361880004a0021860c44b8691b4004873e21be06052c1f0002604309218c370200e5840030728181c62546f0010200486d83101e0ec6100018a0d84a00212e1a4098af21cfd80638c1c21240009810c248630dc0802960f85016e1b85c8991f0e9c413f50002a85d0c61802c86e03a,
0x80000a218630c0165091bd0b400a5048f0b104c3e1fd8970f20f4430f110823c1605e506184158930262ee0a8810320600401706a3a1428eb0680d8068330140d41081501e459d480000a2f4630b21b80e8200c8148390380d60e708e0f0732ac000490aa174318600b21b80e820024042290900ac844030708871c61bc58005,
0x893026000028bd1803288f0a028c3d02112084a1405c89916e1b8413f31f0e9c39c231ae0903886015908890c211cb08052c1f1930741005504a3a03c3bb04c1742084e07615c148800462807a41c1bb060178ee13208015bbc12604c55827177054408191790240c00802e0d4742851d60d01b00d0660281a82102a03c8b3a9,
0x8bc81232c1911f0722ca1200000a218630c01bb09e0500d0ec2900308a0ce29c3f8891a21018f8a90a819c2212084a10ddc0930262f2048cb06447c1c8b284828453147114308000c50460000288618c3006e8f484cc80569dd1aa2c4318a1238010788840300200b8351d0a147583406c0341980a06a0840a80f22cea440819,
0x80802e0d4742851d60d01b00d0660281a82102a03c8b3a90000145e8c61943888f0dc1e81061407b15d000393ee0dee08311dd296df4564052223a41005504a3a03c3bb04c1741d857052200118a01e9098a388a18400062823142298178ee1e22100c00802e0d4742851d60d01b00d0660281a82102a03c8b3a9056ef040819,
0x84185010ddc0990403c44201801005c1a8e850a3ac1a03601a0cc05035042054079167522040c8930262ac138bc81232c190e30e047c1c8b28483761380000a218630c01e90a4070af1962b4ee86602218c5091c0084842a0a800c294248e00183960d0a70fe194630f110823c1605e506184158930262ac138bb82a2040c818,
0x92f1942c42c0251d0320c7878776396100260ba1042703b0ae0a4400231403d2148dd84e47c1c8cb0642ca1202f1dc264100f11080600401706a3a1428eb0680d8068330140d41081501e459d482b7782040c8930262f20480000a218630c08547081c9ad0ce32c3995615c038569dd25e328588580c62fc6418f07c0b872c20,
0x86317e0f8170418562a4390f11080600401706a3a1428eb0680d8068330140d41081501e459d48810322b0070af0fc302150ab04e2f20480000a218630dd0843961640a01a1d85200611419c5387f1123440008618c37454041856fc0398861422c01e01b0980a81c89b09e2f4311dd258a1825969158fb4948b914658810055,
0x92075e0fc5f8b511c188ee8fc02a47c1c8fb1a82ca168b110e380060e58583c4420ac01c2bc3f0ab04e35c5a8f90dc2d8280b91322080388506e302150bb82a2040c8bc8120600401706a3a1428eb0680d8068330140d41081501e459d48cb0c838c3d00000a218630dd0850b8c40c9820000028801ac374720b285a77052838,
0xc100300200b8351d0a147583406c0341980a06a0840a80f22cea4408191ca0600000517a3186b0641b837c7a0421650c1c114b6fa444748200aa094740787761ba000260ba0ec2b82910008c500620223d1dc06705210a170a114c0bc7702b7781941e8ac01c2bc3f0c08542ac138bc8120000288618c37617c2b1521502002e,
0x80f22cea40000510c31a1902e07e2fc20c280c47748f8391c61c0658321650c021bb81e22100c00802e0d4742851d60d01b00d0660281a82102a03c8b3a91ae2d44100710a0dc408190ca0f45600e15e1f8558271bc0046ec2f1b60c46100018a0d84a00212e2a06042a12604c5e409000014430c61e90c40b920828362090c9,
0x8c87f61e1dd8a583e0982e84109c0ec2b82910008c500f48623940c0a30c4378008dd85e36c188f90dc308000b60a03141b0710a62e44c8ac01c2500108200e2bc3f0971502141b8c08540bc770990403c44208f058179418610560adde0930262ac138bb82a2040c8bc8120600401706a3a1428eb0680d8068330140d410815,
0x835042054078810322ac138df07e1c42980b8664342d89400425c308930262f20481315831a19099040459d4843770000028861c43d020c3404a43c5710b14e2700e00e02426c7501112e0004c01221802e198b0140df42602a294e08278bd0dd000962860c4774948b92223a48f8391960c825969040154593e425e328128e8,
0x8383d02941c06317e0f81704186810ddc0f11080600401706a3a1428eb0680d8068330140d41081501e459d48810322ac138df07e1c42989400425c308c686424c098bc81232c320e30f4000028861ba3d21a8110c626c33b810707a0528780100400687611419c448d10ca318788840300200b8351d0a147583406c0341980a,
0x81d0dee08888e9040154128e80f0eec1305d0821381d857052200118a01e90d47187a196190178ee132080788840300200b8351d0a147583406c0341980a06a0840a80f22cea415bbc102064558270262b06f83f2961ac3885321a16c4a00212e1846343212604c5e409000014430dd86c0385787e15a774601e123e7f433b81,
0x81915609c098ac0e214c8685b1280084b86112604c5e4091c23406d0011bb0d86f83f18d0c80000510c3d21c0100121e006876148fa4450671c50d0448d10170cc8685b1280084b86112604c5e4090262b0634321320808b3a9000014430f40830dc248e0806290f19210882cc1c866022478ee86507a18e000ac01c2bc3d872,
0x86b1be0fc4b8610262b06343215609c498131020645e409056ef0178ee132080788840300200b8351d0a147583406c0341980a06a0840a80f22cea40000510d0e4ee0ac01c390060af0fc300f08383d038df48a507018c5f83e05c1061b843770264100f11080600401706a3a1428eb0680d8068330140d41081501e459d4881,
0x81c136290800421fe324818c206c0341980a06a0844c82022cea40485a10d0e4000051e83745e8c61810e8ee0e431e2941c0b28060f81712108810c148660221941e8638002b0070af0f61c80e86f704444748200aa094740787760982e84109c0ec2b82910008c500f4870384680c9124368008dd86c4342d8710a62500114b,
0x8e50e42c4438a800c381a70a58140444b8a70d40280800d13a2700e09b148400210ff19240c610990400242d0868722ee0a8810320600401706a3a1428eb0680d8068330140d41081501e459d480000a3d06e8bd18d0ec1c91e84a2ca060a114c32c32147114308000c504610c551210a82a0030a581429c3500a0200344e89c,
0x9031840d8068330140d410899040459d48090b421a1c80000a3d06ec3d0b62500110c86625c3081315831a1d8930260280800d13a2700e09b148400210ff19240c6103601a0cc05035042264101167520242d086872000028f41ba2f61e0151f63507e88e1f21b85942d168ebc5b0501ae2d45c89910401c428371810e890854,
0x8421fe324818c206c0341980a06a0844c82022cea40485a10d0e46ec3d0000147a06418c2b0590a487c740568520e47585f0030de1dc608451240083f00b12a16c3e8852190cca586b12e184098ac18d0285200607295c548aa0ce0a42102e082ed85ec3c1422983d84d07e3645386a0140400689d1380704d8a42001087f8c9,
0xa6e1be9644782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f22cea41389e10d0e46ec3d0000147a0c614a2e86c0f80701c8490c88800506d00113cf346f81816a0c00008e1e8370528821b03e0391481cb0fc070af0fc2ac138c08362f1ef1210a810c550a800c29c3500a0200344e89c03826c52100,
0x9d007295c33af91f2be06c84310801c5dc1511e0b02f2830c20ac0c00802e0d4742851d60d01b00d0660281a82102a03c8b3a904e2781f8d910d0e46ec3d23a0f8000051e8318560b214a2084044205e481630b400a35a080b10b0000028b21003e064c410820792c13203e50c2513106632971949034310000c30623680092f,
0x80000a3d0320c61642943e0941a83bc394445503f42c8af0d8214218d801235c2891e0080fc6c90f15c2700e09b148400210ff19221a1c9031840d8068330140d410899040459d480000a190630b22381f04a0d41de1c8904430820792c13203e50c251310663297192f53828d0b14913e1c00e86f0ee24a200df4b232620873,
0x8631521bc3b8aa01c248ab14b18a2bc3d8728883b81d0ed18035416880884254278830cc1f42b0be0063c44201801005c1a8e850a3ac1a01501e43c5709c03826c521000843fc6488687240c6103601a0cc05035042264101167523761e8a487c000028f40c8318560b21783022285123c9406b0091b205c904431bb0f48e83e,
0xbda0cc0445dc151b60c44983c0c62a464be41f21b8408711840005500e16ceb462bcb15e1f83f8451811144782c0bca0c3082b0300200b8351d0a147583402a03c0689d1380704d8a42001087f8c910d0e4818c206c0341980a06a0844c82022cea46ec3d0000147a06418c2b0590bc88c0606f3d41c8680908440860a433011,
0x8211320808b3a9012168434390000146e041178292244401f2be01ca571930406c86c0e61ec338cb1ae2d45700e1051085dc1515609c498131020645e44623a0f85243e0300200b8351d0a147583406c0341980a06a0840a80f22cea41f8d910d0e4000051e8190630ac16511d2c14309407c208ca7ae4c9fc0430523780089e,
0x81312c480020e40184741f0e1092292240bd85047c1c8e30e032c190b288e09c4f03f1b20444b80a0200344e89c03826c521000843fc649031840d8068330140d410899040459d48090b421a1c8dd87a1946300000a3d0208c61591245504278c2a0030a70d40280800d13a2700e09b148400210ff19240c6103601a0cc05035,
0x8b217912e080c88282040c9210a8394390431542f2240a800c0600401706a3a1428eb068054078a70d40280800d13a2700e09b148400210ff19240c6103601a0cc05035042264101167520242d0868723761e86518c35c120ac892000028f4082318590a4894068a42e3188000399d01860ec1ca5701c0486c8170ce1106f818,
0x80a06a0840a80f22cea4000051e8190630701ac2c85e9200e7131e41430944c4198ca02c3343e0de00236c188c97c8308000b675a315e587f08a3000188f058179418610560600401706a3a1428eb0680540780d13a43c5709c03826c521000843fc6488687240c6103601a0cc05035042264101167523761e80000a3d0630be,
0xa591b104872c1a15609c5dc151020644981311e0b02f2830c20ac000191e8370320c61ac2c85e8c80701c86fc4d23c3e12c1403c050c250fd0b23280b0d88243345d81f082378009327f036c0a09e3440f4430f1108326080e58342ac138dd87a2ee0a88103224c0988f058179418610560600401706a3a1428eb0680d806833,
0xa5803e1049901f286128988ba1948f85001e09c9b097a9c146858a481a1880006183113e0506d0011bf1344782c0bca0c3082b04e2786ec3d1770540c00802e0d4742851d60d01b00d0660281a82102a03c8b3a91930404081907295c1f8d910d0e4000051e8190630d61642945e8660e51384c8b80a0208038b70dc214218f8,
0x9167523761e86518c1c4300bf0a435c120ac892000028f408231859450824378008d902e36c0a120898278d10c98203960d0ab04e3761e8bb82a2040c89302623c1605e5061841581801005c1a8e850a3ac1a03601a0cc0503504205407916752000028f40c8318380d61642f439c4f00e20c4c8850862e0280d86a22dce98f8,
0x8cb0642ca280bf0a42b22487b09a0280800d13a2700e09b148400210ff19240c6103601a0cc05035042264101167520242d0868723761e80000a3d0208c68a3050908440860a43344e0e713c72c1a1930405dc1515609c498131020645e44b1491284782c0bca0c3082b0300200b8351d0a147583406c0341980a06a0840a80f,
0x8012190cca586b1be0fc4b8610262b0634510ca3183d84d11e0b02f2830c20ac0c00802e0d4742851d60d00a80f07e3640501001a2744e01c136290800421fe324818c206c0341980a06a0844c82022cea40485a10d0e46ec3d0000147a0418a50cc868850262583e00b1c80303f8451c2124600031491205ec2823e0e471870,
0x8a9154108170418a40fc6c8a70d40280800d13a2700e09b148400210ff19240c6103601a0cc05035042264101167520242d086872000028f418c2c85fc53432138ed0bb3a41cce80f95f00e52b8d902e2d417867088481ea0b35f82b4290830cc4741f0be006292240bd0261bc3b8c108a2480107e01627c0a0950b61f4428da,
0x8a42001087f8c92063084c8200121684343912604c558271770544081917912c5fc530300200b8351d0a147583406c0341980a06a0840a80f22cea4000051e8318590ac8a89406c8171dc0e8900041da3008f8750e6740404420c911c56852106198788840300200b8351d0a147583402a03c6ec3d07295c3382923a0f852006,
0xc5417912c5fc530ce0a4520061522a82102e0831481f8d914e1a80501001a2744e01c136290800421fe324818c206c0341980a06a0844c82022cea40485a10d0e4000051e8318594558803e57c0c9820364360d716a2b8070733a020a210394ae19c1491d07c290030a9154108170418a40fc6c8a70d40280800d13a2700e09b,
0x87e01627c0a0c30761f4428da0020380910c86637c0c01312c390060e30e032c190b28aa1ec2681112e3761e8394ae19c148e1092290030a9154108170418a40fc6c8a70d40280800d13a2700e09b148400210ff19240c6103601a0cc05035042264101167520242d086872000028f418d15a2707389e35c120710c01941e8ac,
0x84d11e0b02f2830c20ac0c00802e0d4742851d60d00a80f07e3645386a0140400689d1380704d8a42001087f8c92063081b00d0660281a8211320808b3a9012168434390000147a4585f03e1e68d902e2d41791d07c000470f414a3784f0820e42c8a41218ae00c5f85217a04c561d01246883926c2920686084509e8f862000,
0xba901216825882250a1896881048a8c7a45804e27843439000014970b21582f039c590ea191ea11e0084862b94913e1c00e8b35f81cce80ad0a420c330be0062f40986f0ee304228920041f80589f0282542d87d10a3680090c86652c358df07e25c3081315831a2b11d07c290030394ae2a455067052108170418a43761e87b,
0x8a31ec3640b8b505e1381509f0e84800204d11a5181111f0ea44848149604190089111e01bc618631360e0e814b18a23c1605e5061841581801005c1a8e850a3ac1a01501e0ec2b91511019c1484205c1042703f1b24741f0a400c2a51b8a70d40280800d13a2700e09b148400210ff19240c6103601a0cc0503504226410116,
0x8090b421a1c80000a318590d817437e2e04103c9609901f28612898833000238970f817432e2d84103c9609901f286128988ba1940585001e13f0447281819a1f05186211e0b02f2830c20ac000191b84b8590d81f02e8640df8b4960a184a03e1046501626407c6687c2622e86f2341767486485814007841a031f2be058005,
0x83601a0cc0503504226410116752091518f48b009c4f086872000028c61642b05e0d88ba300404411d80e86445a1de9e0728181e22100c00802e0d4742851d60d00a80f25ea846ec0a048a8c7caf823a0f8520061528dc7a45804e2785386a0140400689d1380704d8a42001087f8c92063081b00d0660281a8211320808b3a9,
0x81c136290800421fe324818c206c0341980a06a0844c82022cea40485a10d0e4000051583662f00018a06861831290b8c6d0011bf17065c5b17674841a031f2be04782c0bca0c3082b0300200b8351d0a147583402a03c8e83e0e716497aa11bb028520061528dc5386a0140400485a01a2744e01c136290800421fe324818c2,
0x83402a03c8e83e25ea846ec0a14801854a3714e1a8050100121680689d1380704d8a42001087f8c92063081b00d0660281a8211320808b3a9048a8c7a45804e27843439000014630b215917c088650ea18c5491e0082a80712102e2bc360670521081704109c0fc6c91d07c290030a946e3d22c02713c29c3500a0200344e89c,
0x8c92063081b00d0660281a8211320808b3a9048a8c1389e17e1483988607806c1c89b0c40443283d15917c338290840b82084e07e3644343907615c7a458000014630b2179180000c503430c189485c6368008730f637e2e0cb8b62b8070bb82a2ac138810322f22e8f95f03662f08f058179418610560600401706a3a1428eb,
0xc101020645e4601ae0905645f000014630b21bf1840b0cd0f832e2d8de0022ee0a8c97c83e4370db062204600b675a308000ec0741fc228c506c3bc260c0006250ba87c5143c44208f058179418610560600401706a3a1428eb0680540790f15c4bd508dd814290030a946e29c3500a0200242d00d13a2700e09b148400210ff,
0x8245463d22c02713c21a1c80000a318594620a02e44c8b70dc208038f88b6214218ca02c3622e0cd0f823c1605e5061841592f542376050a400c2a51b8a70d4028080090b40344e89c03826c521000843fc64903184264100245463d22c02713c21a1c8bb82a0600401706a3a1428eb0680d8068330140d41081501e459d48c9,
0x81e146b9c620001860c44f8141b40046fc61177054408191791803988607806c1c89b0c40443283d15917c4782c0bca0c3082b0300200b8351d0a147583402a03c1d8570ce0a42102e0821381f8d925ea846ec0a14801854a3714e1a8050100121680689d1380704d8a42001087f8c92063081b00d0660281a8211320808b3a9,
0x8001440784f8141860ec509d51b4004070121be060098961c8030718701960c85946225ea846ec0a02225c122a31c2124520061528dc7a45804e2785386a0140400689d1380704d8a42001087f8c92063081b00d0660281a8211320808b3a9012168434390000146346300e20c4c8850862e0280d85342dc370f88b6328ea8a0,
0x8950b64321994b0d625c3081315831a3184b1044a14311d07c19c1492d102454440a400c108170245462a51b84109c0ec2b8f48b029c3500a0200344e89c03826c521000843fc6483f1b209c4f0090b421a1c88f058179418610560600401706a3a1429031843ac1a03601a26410033014054079167520d41080000b191738c4,
0xc6700037c7a0420691a4a50220aa1d8920213dc1e49993850e0946b9372643d82002e1ac3cc960752560b46e8318cc0007a0278d0524034650000de3394800d194000318cca0402c6400001a32a8827e1f49d86509c0a89745b09a8fc5d9d21f2be04f8741660c841a031b3178a3022194c0456ae5292c085e8130de1dc49002,
0x83b1260f072818000318618ac14837c9012e1603d039c6d18c191838404180323508b1c6408210ff8d64046d0348d2224d38278d0000070a41be4807a10c0851b02e82b1bc0a48288a0ce0b86b0871920b4870318cc000130881ff1ac080090b402d088860ce2747988b1c60000710c11003081c6a0144598b03201a09e34037,
0x9170143fc810278d0000630bc2403d01c07c1b00ce380f3138070810421320804d8b62023688b3242191b01a4691ff1ac218aa112344540060807f45386804f1a00000e14837c900f40f84383311f8de3f0322ec07406c578cb07a244000ac2403d0390380cf1b82e0f20800e0db0f715619c148428d84342d894356300ab00f,
0x9201e80e03e0ec0331d0600808e23b01d0f11063bc3987e0160580407b09a054079168e40642f8ea50a4648a0e90bc0d0068338e03ec7f8d601209e340378ce000630ca178480970f40701f0870d41b11cc0e09d1a42644489b452468140086080001307c21c3608c1168e46c0481f9000328970d81f4060400ee8e2c10049c1,
0x81619a1f06586406f19c000c61ba2b05e0a41be4807a478038274690991124681400861e26d1480004c1f08711822d1de3a9170143fc810278d0000630bc2403d01c07c0671d9878093820007a0381783183e0262404587f47546a024e09170143fc8103201a0d42f0ee0743a1428f11083ac2f8278d00de3380018c2485e0a4,
0x8dd040154132a304628018c660003d4124790743c4418ef0e61f8058160101ec2681501e45a3b9192280d0068338ec0663a0ed18020003885086362398d51624700211f8de19e3710f0d22580109509e20c3307d0ac2f8018c13520e4e28738da09e3400f07624c1e147114308000c50464bc5109e03c28c310a114c2c42c0c8,
0x833014054079168f64047c8880ce21c6c83e05c10c148378ce000590ac0801f04110e04c22833c7c0843fc811031e60c80689c0380d48a0991124623b80861e26d148378ce0003e10e04c4008b47b0a61c0f78940040e00d8970f20f44309307851c4503b0ae454440248f2000618f50e71e9439372644e49982e1ac1e0f702d,
0x8ef0e6058040190be3a9428f11063a42f07e0160d00687b09a0cc0501501e45a3e91f3fa19e3e08b1bc0a82e8378ce000590ac148480140400f8208870268fc19c448f910e1688047b010c3c0007c21c098451168fa9c07c2f91b210c42007102300489b01d80e87787302c0200c85f1d4a14788831d21783f00b0680343d84d,
0xc79082138148801e91e090c211ca0600783b1260f06100018a08c1bc67000318590dd1582f0520df9020a08d8d22324504e01c0680344c9030664087f0422071fc06a081368a41bc670000383e10e10c4008b4800200244480b2262600e0880ce2747988b1c60004309a01840e3fa701f0e686c84310801c408c01226c07603a,
0x8f41fc3908b48344e47cfe88b20219c1484234e10468800124290130f418235044c823fa479cd0675f23e5380d908621003881180244d80ec0743bc398160100642f8ea50a3c4418e90bc1f80583401a1ec26833014054079169004045c02e77621c4f0268fc43c34896004254278830cc1f42b0be006304d48738f41e474024,
0x86d1540385787e1260f06100018a08c1bc67000318590dd1582906f0261e830642aef012168098af10c19c0646a11638c810422023681a00d0660288b48301e0eca58c50e46a48685b1280084b8a80de4547fc6b1132086a86d1540385787e1260f06100018a08c1bc670003186e8ac1480987a0c11c9210df00861e00063026,
0x91690c43c34896004254278830cc1f42b0be006306428cb0c803c1d893078308000c504637e408378ce000630b21ba2b05e0a404c3d2438b805c3588047b05a8180430f063198000260f84388b486014459a683201a0d46d10008440c718432020343b08a44e47c340410fe19c220a600c481c80a90e4392420ff8d6226410d5,
0x9a90e71e82084e0522007a4871961904983c1840006282306f19c000c6164374560bc14809a440b61340708646a13a3cc810421ff1ac448d101ac1c201fd0ca1d48f39a2420bc33af91689c47ca701b210c42007102300489b01d80e87787302c0200c85f1d4a14788832023687485e0fc02c1a00d1320803d84d0660280a80f,
0x8d61e91a04389e05a374134881961900783b1260f06100018a08c1bc67063198000c6164374560bc149224600804c2244d80ec0743bc398160105146d9331760642f8cc02c3a9428f904c3242c0f11063a42f0b000a1f80583401a3640b8b505e1ec26833014054079208fc45a4310f0d22580109509e20c3307d0ac2f8018c1,
0x80f1260f07c826160014998bb28a36c6601606f19c000b219430c560bc07c4305a0c822f229cd11f3fa484178675f22d1388f94e03642188400e204600913603b01d0ef0e6058040190be3a9428f11063a42f07e0160d00687b09a0cc0501501e45a4010f0d22580109509e20c3307d0ac2f8018c13524045c0738f41042702e,
0x8c956c37c0c0b5060434678a91c83900601069c0320511d07c3842483f0700243c0a491232c320e30f403c1d893078308000c5046000630b21ba2b05e48b8f43d12b8723520e0e48c00062fd1d87f1063c01d0ed18020138867088365d912058c47c2888316a359320913603bc398160100642f8ea50a3a42f03401a0cc05015,
0x809066408978ca1aa2307f4831906207c39a1cae40658640f612c408191b21b08f9fd082344440671163781505d052414170d605a8184385a010c3c338cb15c0385582717922c1bc67063198000c6164374560261e82908b12091820894286094a343382925a2048a8880840b81247907615c20c2b1e91a04389e04cc3c8bc8a,
0x80f07624c1e0c20003141187b0962040c867196364360ae01c2ac138bc9160c63300018c2c86e8ac04c3d05211691e118874800fc02c0000e0f4458431000f9239388913603bd5907f14606459800194248400d804c0f85a0de1f0470860be2372342607c0163ba3887f1460642f91a0503a9429192283a42f0fb1fe0d0068d6,
0x80f22d23c6586401e0ec6100018a08c408190ce32c6c86c15c0385582717922c1bc67000318590dd1580987a0a49200a08dc8d23223c5f8560f9238868cf23a2507c826020e246f8181600147242116a0bc9048c01a91c8f9fd07e3f4208d11e4100440671ee448458de054174808b8052414170d610e16816a06010c3c65864,
0x8402281288b4924e2244d80ef0e6058040190be3a9428e90bc0d0068b50600cc0501501e3900611661e384248090f032c320e30f40de338001ba2006c02614b2445b09a0384323509d1e6408210ff8d62246880d60e100fd8653ea484178cd1342d1388913603bc398160100642f8ea50a4046d0e90bc0d0068990400cc05015,
0x80a02a03c8b4920962089428625a2048a8880491e42084e07615c7a49014b24465864184000628231020643987b1b21b05700e15609c5e48b06f19c000c6164374560269262cc0c1b02340a04820023223c7784c17e1583e48e2022e0170d610e16816a06010c3c0783b1260f03d84b10206455827063198000c317a0985203a,
0x8671962b8070ab04e2040c87b0962f2458cb0c838c3d00f076308000c50460de338318cc000630b21ba2b24a80c1ca0c0708491689c45220e1226c03f8a30322cc8d02823223c868851de1303e48e0003287100e0f42006c0860741001290022d2501792074e2d1388f94e0244d80ef0e6058040190be3a9428e90bc0d006833,
0x8fd0ce0a479040084830000b2194248320be1ac0985208a1ec1008d90c1e925c5709c03843a4009b1ce1f44780001c458430982004664b0491487ec7000c2420bc7283019a2685a2711226c07787302c0200c85f1d4a147485e0680341980a02a03c8b4942022e0124790821381d85705c3587a46810e278168dd04d24c6c86c,
0x8262003b8480f41484306c49941c0923c83b0ae3d24b90d16c2680e09d1a41fc518191664681411992c104688880ce3dc8908b1bc0a82e9011700a48282e1ac2943c09911221c2d02d40c021878318cc000590ca01c248320be1ac0988b49891a204168df0303e57c0d4012392108d902e2d4179200084745091f3fa1880883f,
0x8d4904108d38411a22224d0cd1342d0028b110e3800600d60e395c812102e3624c90d10a1f00587f08a000590ca1c4038490641ac0983d1001dc2407a0a418326c211038d43fe3580001c0988010c0182224d0422071a87fc6b11269c218aa1500185386801ac1c8f39a2420bc5a2711f22304082d1a8024000b2194038320d6,
0x85e0680341980a22d2601bc670002c8650e201c248320be1ac0987a0a493c0704e8f31362d8810422192687fc6b000038130982000304449d34e222358431543f8210a800c40c798a70d02700e11e0084841789b16c474588b44e24324c8d4012000590ca01c1906b026130400770901e8290400d89380b4401fb1561b433829,
0x8161f209864ab61600146f81816a0c07200c1226c07787302c0200a80f03217c752851d21781a00d0660281bc670002c8650e21ac45c7049f052198fd84234e1046888893a3344d0b400a2c4438e0018035838e57204840b8d89382ac138810322f0018c19361ec268990404046d0913603bc39816010054078190be3a9428e9,
0x80317a12c3d49422f27c4082d1c221c6a0091600146c81716a0bc3389107806c000b21943880709217c3584303a080094800382432840211d14247cfe86202219c4883c0360e4f7915110484178248f21042703b0ae2d0028f493c2c4438a50923824f916930000590ca1c4038491460c81c05f0d604d281321451b64cc5d8cc,
0x80e10c2608004007019861ca393e459468e10920243c0a43fa478021219424745086202219c4884b1040f00d92850c0e4f792d102454441011700923c84109c0ec2b82e1ac3d23408713c0b46e82694035c120bf0a41c43006507a2b24a94711424c1e00f076308000e30f432c320c50460c63300018c2c86eca2150259ba8c0,
0x8de2332581505d2022e01490505c3584c88910e1680789c05a8180430f063198000c61640987a0ac14845a521b01207d47784c0c80443e48e0c6284558271020643d84b2380106687c17800c90c211bc0045fa3b1826d872c201b60c44983c1bb2880c8b30fe28c868b61340704e8d22340a08cc9623e7f4000c61642b052116,
0x8c194d27406b07112344328c60000987a0a413040007120083294de8ab04e2040c8913602f00189317c3bc260bf0ac2c4438c11504281287c90c3800609677c43c528e512c03457812024044458c400030e518e30de2980311f3fa4345b0a915419c1489a0380e42e04234e1046889d1a4064598f20802203391a0503dc8908b,
0x9011b4244d80ef0e60580401501e0642f8ea50a3a42f03401a0cc051169480de3380018c2c8130f4158290070c395032c331fb15c03855827102064000ac1483b8480cc2401005eca73fa478020670524744a0428d82c23690d10a4bc5107c016279ed0723521fc22893078378008db062000630dc1e82b05207a01c30c90040,
0x8001872a04c820202368489b01de1cc0b00802a03c0c85f1d4a147485e0680341980a22d2901bc67000318590261e82b05200e952e688f8751f29c0323071b210c0649d10801c449201023001447e1d80e8878461e220c3f00b1061983e85617c00c5eca718329820ca52430847281819a1f06f0011b60c46eca20f61344c820,
0x9011b43a42f03401a26410033014054079169480de338001640987a0c6158292558f32041084e01c1ff1ac4d8ea11269c050100862a8068e40000987a09820002054caa8fc20c3307d0ac2f8018bd94e3344d0b400a2c44a11c00847cfe867052108d38411a20a490121842305e588893a43c528e512c03457812024044458c4,
0x9011b40d006833014459878378ce0001300801c0325607110001c5b2c010a80841a0317a04c4900212e1a43f84607e3f4870251e4100868b61ee2ac4d01c0848306c81713a27445876240e406f818018040722bd23e1a02087f0161a8530061532a84a83602222c6200021629c6183b012270074a91de1cc0b00803217c75285,
0x87302c0200a80f03217c752851d21781a00d0660288b30f12a0d8a481a1880006183b01d2b808cad1c21246eca20121e0328751ae1448f00423a0f8524ab06f19c000c61640987a0ac24043e578af024048064ac0000980401001d2b8008df03036c188e4018308000e312a3144580018c3707001195a44c050101112744c820,
0x83401a264100330140540791661e3842483f0700243c0a4956376510378ce000630b204c3d0564b18d6224898fe084028081031e60344e9011b40d006833014459878378ce0001300813b2c17681f38650c240fa02a3f42c8d8012354368aa01c2bc3f0f95b2300018bd0262fc2b0920041f0058970d21fc2307b09a244d80ef,
0x887026258580051c90845a82f1bb288000c6164290071219645b465c5b1cb0fc97a9c11e3b051a16170b385d9d20e674042a0210680c7cad71600141ca5717a04c6c81716a0bc33844124008904af12e1a43f84621c094868b61340704ecb02920684a836188000858a71860ec074ae0232b47787302c0200c85f1d4a147485e,
0x89d9604598790b14e3845b8c30760244e00e9681941e8710c035c120ac9620de3380018c2c8130f41492d4068330140d46d1169064024e8ff8d6226598991120225600d60e395c81219641941e8ac9620de3380018c2c8130f414803a5a0a12380103101123e7f43382908469c208d10000987a06414848044cb395a040090e1,
0x8942903b8480731f03786412e96ca5ca58c503e7ac3901d1226c04082d1921601f8bf286128378771de1306f8181f2b046a0091600143101119527c490020f802c724211b205c5a82f0ce11071be903217c4b8690fe118903070262bc7528521c094060101d2178868b60163a81a00d12a0d84d01c1320803d84d06602862000,
0x80021c0947485e21629c6183b21a2d81a00d01d2b84d01c1320803d84d06602808cad13b2c08b30f1c21241f8380121e0524b51ae090388600ca0f4564b11bb2881bc67000318590261e92e0048d90b2354168fc02a200f58fb3860006b0ee1203e00fcb71b6511320cc02c4cc698cb52c288ce94b18a000630f40c81c06b03e,
0x8930780a44003b0ae1042711511012c4112850c4b4408248f20de33800164370130f525c290561201872e83489600443a3f09509e20c3307d0ac00059026050100520ac2402485fcb996c3255b0df0c4288ce92f39a07e5b8f95b21c80e8913602f40986f0ee3bc260920041f0058190be5240d09506c25c3487f08c3a9428c4,
0x89a1ac0245a0051aa230588261b21b07c3a715c0385582717800c608a80e61e44b00217f2e41bc670002c813028074100520ac240250870929767d8489b01de1cc0b00803217c320111d4a14318a11d21788e2f80680346c86c0ce32c1980a02a03c7c3a715c0388b49215609c4081917800c5fcb91826a46f0010e71e86d831,
0xc791e92e0000c6164098520ac97a00c60bcb17e1988b4861051f83e885218094858be17a04c494bb21e294068af0240484a83602222c620001872e890cb20522001d85708213897aa10491e47a4b81bb288000c6164098520ac01d2f0068330140d42f1160503a14291b1663ac2f8183602425391911e3bc2607c8fc20c5a8cd,
0xcbe1d82e16708e46821501083406138150bd0263bc2604d47e2480107c01627c0a0970d21fc230d902e3680090e04a481c80df0302d4180f904c4345b0e457a47c340b05785240d09506c2680e0a600c2641007b09a046568c4000276580a946e4598790b14e3845b8c30760244e00e9783765111511012c4112850c4b440824,
0x8af132224090120112b86000302222c5e8132023e4620001246884b87911019c6188a13e1d03901d10e364a31ef0de30c1f02e07006c2182907a244334be2432c86eca207615c2084e22a220124791163781505d0522007a4b80ca0f43886017e148564bd0003185902614803a5f8a12380103101123e7f40004014819090066,
0x84907e0e00487814930097aa10491e42084e07615c7a4b81bb288000c616409a608131240085e2e512e1a43384421c0949039021a2d8722bd12a0d84d01c14c0184c8200232b46200013b2c054a3722cc3c858a71c22dc6183b012270074bf1592f46eca207615c7a4b8000318590261493004287c900431df11779643c5280d,
0x8df0303300b0e42da32e2d88f1d82ece90b859c3242c0834062c0028d902e2d41792080618e000af0fc215010c00062b5728f95b22f40986f0ee3bc260bf0ac2480107c01628d7389506c25c3487f08c04c578c40004381280c02042c538c30764345b00b1d403a570670522680e0990401ec2681195a1081709d960459878e1,
0x82e1ac0b46e87b0960c63300004e2905600e2403305e9169861b46a009154e9c6bac61f29c06c84310801c408c01d80e8489b01de1cc0b00803217c752851e220c7485e0fc02c1a00d0f61341980a02a03c8b48021e1a44b00212a13c418660fa1581bc670002c84303a0804005200e240248390bf9840784fbf8142754998bb,
0x8a415803890094125314d809094e3bc398160100642f8ea50a3a42f03401a0cc0501501e45a618bc0062fe610cd0f8304d48de0021ce3d0db06224c1e08713c0ec2b84109c3d2341011700b86b02d1ba0de338318cc000590dc04e2905600e24030e620b30306c08d02812129c8c88f1de1303e48e10e2782084e1e91a0808b8,
0x8c3988486590dd94421c4f04109c3d2341011700b86b02d1ba09a608378ce0c63300018c2c8520ac01d318d809094e3bc398160100642f8ea50a3a42f03401a0cc0501501e45a618cd1342d0028b104c3e1d38ab04e2f0018bf984304540730f22580108713c0ec2b84109c3d2341011700b86b02d1ba0de338318cc00059027,
0x808214314081209907f433af923ce687ca700002c8200a415848077090100362639fd0cebe48f39a1f29c06c84310801c408c01226c07603a1de1cc0b00803217c75285106198788831d21785f0030fc02c1a00d182f2c3d84d0660280a80f22d2003e885218094858be17a04c494c521e294068af0240484a83602222c62000,
0x8c6164290560bc99200c5e82717e1985500e10401c5786c10a10c6c4c7102300489b01d80e8788831de1cc3f00b02c02060bcb0f61340a80f0fa2140c85f22c0a0860251d4a148d8d221e2b88c9141d21784e01c0680344c9030664087f0421363a8818e30140404521801a3905400614eaf472b9006f19c000b2080400520ac,
0xc66000318590a4159329f110f08c2641007e4044597308459c20d0188713c3bd3b8d902e2e4e881f0824c80f93117450c250ca3aa2800f09f028368008a35ce37c0c0e48424bd508248f23e4130b000a2d417920990046568e116e376510c400030c1d90b14e0244e00e98c4045c02e1ac0b46e84109c3d2340269820c633000,
0x82d1ba044458318cc000138c5214304074cb10a1f13e90c04a43c349170402580109884024c098bc9923bd3b8ca3aa2800f09f028368008f904c37c0c0b000a392108d902e2d41792099028d7389506c046568c400042c538e116e30c1d80913803a6308713c104271011700b86b02d1ba4bd508248f23d23402698237651031,
0x8a757a0244e00e9963000181111642c5f0bd0263100009234430c4509f0e81c80e9463de1bc618380360f44886697c395c80dd9440ec2b84109c4045c02e1ac0b46e9151100923c8f48d009a6086507a1c4300bf0a42b2650378ce0c63300018c2c8521209982143e4802180948bbcb21e294068af0240484389e2022e0170d6,
0xc20194754498131400785e2e5146b9c4a83613e050620001b40047c82621629c6183b1be0605800501d2c8724211b205c5a82f0ce110904cc1593284389e07615c2084e25ea84124791e91a0134c11bb288000c6164292668282363488c9141380701a00d13240c199021fc1084d8ea20638c0501022ef2c4521801a39054006,
0x80018c2c8560bc23f3480f09f028284ea8da00237c0c0e49a032d710f95f0000590dc0744b87011c0cc2885e0d80f82148b4d102c3344d0c956c2d1740df5c232d710f95f00005903a25c3808e0661442f06c07c10a458724d001a0de338000680ca678d60631980002e0593384287c4fa4301290f0d245c100ef4ee25801098,
0x818198058722e8000370970e01442d0640ca9a6118873f60fc02c4c8200f61348b4d110801c4082d0fa15841a031a80245f0031b21b06087e15c038558a90c40446b8510ca1d41d85725ea848e83e0ce0a42102e07e0e051ae71880006183b01c048098af018e304389e08213808cad1c2124524cd1bb288124791e91a0134c1,
0x92e1c02886c0f81de3926aa020fe118422ce21cfd85c8ec1320804745b22cb9877a7719534c5d9d219216041a031f2be0580051b205c5a82f2400108fcd225ea848e83e146b9c620001860ec070120262bc0638c10e2782084e0232b4708491493346eca20491e47a46804d304000c61642b05e4d403c27dfc0a13aa4cc5d8df,
0x8001860ec070120262bc0638c10e2782084e0232b4708491493346eca20491e47a46804d304000c61642b26c016192ad86689a1be9f85a2e81f2be0000b20744b87011c0cc2888b10e1b01f0770ca1c935d5b0c89a637c0c0b50603926a8cb4ee000590dc25c380510d81f03be6b016192ad86689a1be9e05a2e81969dc000b2,
0xcc11bb288000c61653695b0c89a637c0c0b50603926b8cb4fa3be6b0f95f0000590dc0744b87011c0cc2884911621c1f06c4d956c322698df0302d4180e49ae32d3e8ef9ac1f4428f95f0430128d90d843c349170402b8070960042620f8ab04e24c098bc9a80ec2b92f5424741f0670521081703f07042c5389506c28d738c4,
0x9451c44cc2081e4f850c240ef5503e80a8f95544840b8fd0b22bc360850863626c87e0161f44290c04a43c348730f245c100960042620f8930261ec258bc5ca1941e8ac9b028d7389506c3100010b14e30c1d80e02419c1481315e0465684205c031c611d07c3842483f0702926692f5420923c84109c0ec2b8f48d021c4f026,
0x9169ba8ec5f00321a2d8609b61340701c85c0ce0a44e8d20fe28c790400848308d0281ee448458de2332581505d2022e01490505d33816a061322244385a010c3c13c6801e0ec4983c0002b05e0c322c1007a4dc9063fe358e50e409e340a800c3d4270a70fe2246880018c2908b0419b6fe04f01e192260508ba28018c9801f,
0x80317e1583e00b0fe20c7803a1da300402701aa23020cde04f1a00011e1482f0070920f4260800ee1203d06c0f99bf2949085404f1a0540061ea1385387f000290070982001066f0b8201200173bb10e2781348621e1a44b00212a13c3e85617c00c609a90f23a039c7a0491e47a4dc08336c0783b1260f0000c61482b05e0c3,
0x8419bc000598a41582f0070920f4260800181dc3d2711cd03e7ac974711f337c658321f6350489b01033808f8390002cc520bc01c2483d098200060770f41b13864e80d0ec2264108a44e300018bf0ac1f00587f1063c01d0ed180354168419bc09e3400023c2905e00e1241e84c1001dc3d040ce093a0343b089904229138c0,
0x8071023007603a1e220c3f00b1061983e85617c00c609a90e71e87a4e21226c07787302c0200c85f1d4a14808da1d21781a4cf1320803d84d0660280a80f22d3744983c01e0ec658321f6350594da000318520ac17830e71c9d01a1d844c8211489c600031aa1b45f8661540384100715e1b0428431b138440ce004f1a08f839,
0xb0f013390658321c61c0594da02222c6e8230003185e0c522d3991b07c9000280810f14a0345781202421c4f1011700ba6702d1ba099878000204580400e9ca2a04b3be18000c8688517e1583e4802022e0878a501a2bc174ce02404816a061322244385a01e2700888b0002f0629160133900a8fd11c3e5380b44e236421884,
0x80b1061983e88525e3285f0032180946418f182f2c858be21e2947289601a2bc494e2024048658321f63500888b1ba08c3d84d132080808da1226c07787302c0200a80f03217c752851d21781a4cf066028000b31482b05e0c522e3d0074e7124368008c89a637c0c0b5060390060e116e03a728a35ce4bd508248f23d234026,
0x8660fa158658321f6350000b30f43b84812e17f3a5360733a00e42e0f208013d1f0f715619c1489f028109060da0021043f8df0302980308b0ec390060a9954031aa0e116e0244e00e9ce09e340cb06438c380dd0465240d0990404046d03499e0cc05000166290560bc18a45c7a4e8086360fc88400e204600ec0743c44187e,
0x91e1482f48b0401863d2758921b4004644d31be0605a8301c22dc723db01c048098af018f2c6000317f3a451ae725ea84124791e93a0489b01de1cc0b00803217c752851d21781a4cf0f61341980a02a03c8b4e61ba08c0888b18800061ce31960c8594da000318520ac1793a8218d83f2210038811803b01d0f11061f805883,
0x9009280b9dd88713c09a4904b1044a14312d102454440791d00923c83b0ae3d27580f07632c190e30e047c1c87b0962040c8001662905e8d822c10061cec48c244d80191663bc260bf0ac4681408b1bc1f24711992c0a82e9011700a48282e99c0b50309911221c2d00861e09e3407b0962040c8930262ac1380f07636c18800,
0x83b0ae0ba670f48d021c4f02d1ba09a7690f0d2258010dd0462541b0c400030e760419b632c190e30e02ca6d07b0962040c893026364360ae01c2ac138bc9d4000630a415845a7747125e3280c8b319063c8d0281cb0808c88f1de1304c88910e1683e486010c3c658321f6350594da000318400921b0458200dc21c09a768b8,
0x8278d0000650a40c8458200bc12c2487a4f19de3bc398160100642f8ea50a3a42f03499e0cc0501501e45a770d90d82b8070ab04e2040c8bc9d432c190fb1a82ca6d00018c290564f03d63e53801e39a244d812e8e2000650800303e86c0ee9de2486d00119134c6f81816a0c07200c1c22dc0749425ea8451ae72022e012479,
0x83c0363b9128393de061071151100923c83b0ae3d27890d0b62500114711424c1e00f076308000971502141b87f08a316730c000632c190fb1a82ca6d06507a1c4300bf0a42b2780419b6000630a422c2f2793751b205c5a82f072170904b30ce0a47904011019c2120c1ee448458de0541741490505d33816a0610e1680430f,
0x8fe906226598e58404840b89911221c2d0d89da021878278d02040c8dd04643c348960042541b0c400030e798419b61941e8ac9e02ca6d0930262f27900018c2908b0f49e82441e01b0cd2f81c98624205c39c7a07615c6c4ec1e93ac8f83915609c000b31481908b04017a30e799b71b205c5b8712412f8400070ce24441847,
0x89c01d250808b805ceec4389e04d3b4530061b205c5a82f152150904be0ce24497aa10f23a01e01b0491e41d8571e93d0518c8294088a38cc0726183701d21e1a43987912c008a481a1ba08c4a83602222c620001873cc5582712604c408190f612c5e4f208336c658321c61c0594da0ca0f4388601593c0000c614845a7ac6b,
0x9b01de1cc0b00803217c752851d21781a4cf0660280a80f22d3d46b8241960c8594da18000c5f8521593c0000c61482f07a4f805a350048804e23640b8b505e000650d61dc24090cf793a035838899664840b8d89c224c1e00f07609e340001662903207a1304000c0ee1783d061cf600236c490df030322698e457a3845b809,
0x84109c0ec2b8f49f04344287c0162bc3f08506e1fc228c000638c380710c02fc2907b09a0f44886602218c5091c0084867b8913603bc398160100642f8ea50a3a42f03499e0cc0501501e45a7a8d704832c1911f0722ca6d06507a2b27800018c2905e4f97963100000d60e30e7b0278d01941e87b09a264101011b44867b891,
0x8bc9f20f44886602218c5091c0084867b8913603bc398160100642f8ea50a4046d0e90bc0d2678990400cc0501501e45a7a8d70481941e8ac9e032c190e30e047c1c8b29b4000630a49f727407b5401ac1c44cb304f1a0000e21481904c1002403d27d0181bc7c87200c096208708b7250a180720e25a2048a88807006c12479,
0x8a35ce374118c400030e7e0248f23d23402661e32c190090f02d4180df030390060e10922927d8e30e02ca6d00018c45a7ea8d1260f00783b1c2124338442400108e83e23e0e4594da07615c8a8880962089428625a204124791e91a01330f0121e0524fb0003188b0c39f87d08a88807006c1247907615c7a4fa15609c49813,
0x89904004c4b0090f01046306402218c548aa01c2bc3f0c00062fc2b07c0161fc418f00743b46007b09a2f40c8804e23640b8b5060390060e109238c380ad04835a7b8913603bc398160100642f8ea50a3a42f03499e0cc0501501e45a7e8cb06419c221200084741f0a49f647c1c8b29b4000630f49fc248644d31b400497aa1,
0x87c0161fc418f00743b46007b09a2f40c8804e23640b9200084741f11f0722d4180e4018384248a49f638c380913603bc39816010054078190be3a9428e90bc0d26783301445a7e8cb0642ca6d0f49fc000630c39fe00062a401860f0399d012489c1ca5704f1a01f8381be0605b8711aa0b4418b51161d8060100170cc86885,
0x8f422c2f056506006304d48bf4760008607e1782b039092a0a1ac6350000052e8203f18d400000dfa061846350000025e810ac18d40000013a02248644d31b400497aa1146b9c6e82318800061cff0491e47a4fe1be0605a8301c8030708491493ec718701960c8594da00031a801a90e71e84983c15a0906b4f718000c5f856,
0x8278d052e820dfa0625e81013a020007a11617941d7b0f95f03640b8b505e2cd7e120008474e786f0ee24a828733a038c4a90d19e0400907f1464681411992c21c2d0390b80fc7e8f20803dc8911f3fa19c1484241822c6f02a0ba0a4828419bc4045c02e99c0b50309911203c4e0a50f0021878278d037e8194ba0804e80800,
0x8278d031a80013a020007a116a10a5c0fb6c192248a184a1020b47caf81b4004653621a802459b761bada0428371b205c5a82f23a284600032413e8310111ae0905f8520e21803283d1594187189502004833829084830458de083378808b81322240789c14a1e01c85c07e3f4790401ee4481505d052414174ce05a8180430f,
0x86711638c810421ff1ac44c821aa1b45500e15e1f86000317e13c4a00204f1a04c8202023681a4cf0660288b50812f408000f417829056092a121307724a0f9238498130f612c5e50723e7f4338290322cc2120c2340a0458de0833788cc96054174808b80524147189505d3380801205a818528781322244385a01e2700430f,
0x8a91540385787e18000c5f8560f802c3f84621c094868cf083378080120f61344c8202023680c85f1d4a147485e06933c1980a22d420378772162f84950929741009d010003d05e0a415803a858760192744520c11269c13c68132080808da06933c1980a22d420000f401c1002150a44e47c340410fe298030a99540242d086,
0x8680821fc0586a1340705300613b2c054caa0122700750b2162f83787712542413c680f61344c8202023687787302c0200c85f1d4a147485e06933c1980a02a03c8b5081bf40ca5d0418d40009d010003d05e0a41594308c93a5101290293f0fa4547f04e3b40f00d8733a00e42e03b1f83c8200640223dc5586705210a85063,
0x8aca181ec268990404046d0913603bc39816010054078190be3a9428e90bc0d26783301445a8414ba0837e81813a020007a0bc1494351a09f144138ed12e3b21cce80af0fc0e42e08f1d8300018f20802e1670bf0ac3dc558854041f0058424181fc230f95e220d0188b0ec438128d902e2d4178670880300810d16c4818491f,
0xa9404f1a0489b01de1cc0b00802a03c0c85f1d4a147485e06933c1980a22d4201f83823a0f83885312800864ab61c21245250d2974106fd0318d4004bd020003d05e0921642d2871cd03e7ac972961f22304082d07e2fc6a0090c4044654f71b205c338442413e871be921a2143e00b0fe114600031ae0905f8520e21803283d,
0x8752861288f0041940589082f19a2685a50e192ad859afc0de4545500e15e1f86000317e13c38853128008489b01de1cc0b00802a03c0c85f1d4a147485e06933c1980a22d4201f8381c21248e83e149434a5d041bf40c4bd020003d05e0ac12543d4b8650ea50c2401f96e35d6311e0083e80a8f904c4840b8fd0b22c0028d8,
0x8f9a221007b8d71e61701236f07006c4f8140763946d0010e0a5c979cd286128988331ba1900fcb719527c6bac62421101e8910cc044489b01de1cc0b00802a03c0c85f1d4a147485e06933c1980a22d4201f838192ad87c8261600145a8301c8030708492974106fd030003d0528b20c43883251096e0794b8f956a35c28865,
0x8913603bc39816010054078190be3a9428e90bc0d26783301445a8403f0704741f0c956c384248dfa060007a0a51642b8310d40c944c2e0f20800e00d8f71ae0ec728246de1c14b9430944c41992f39a52e820dfa060007a03e1901901e09e03c32e890301680147230b1620981f8381c21246fd03297410000f414a2c857064,
0x84d1de1cc0b00803217c752851d21781a4cf0660280a80f07e0e07084923a0f8868b61340704ecb00121e05250d04f1a04c82022d4206fd0329741063500027404000f41782b28a01f2662ec98aeb198058a1848197448979cd1f40540fcb71f34447e8591b00244f8141ae1446d00123c0106e87a2421101e8911c544033011,
0xcf723e0e4658321226c07787302c0200a80f03217c752851d21781a4cf0660280011723835859d1546823c7609f144138ed0b859c4b8ec8733a03e57c0834060e52b8d902e2d4178670524820184205c47c3a84118c192898d50da18c548aa01c2bc3f0c00062fc2b0854041f00587f08c438128b35f842c5f06f0ee24a8787b,
0x80a1c6fa48685b128008498131794584c82022d4204bd02027404000f414847e8b8591b00247e0151aa6cc7d848196a58a129725e7340fcb71f2ad464ab61674546b8240e21803283d1594508e83e1c21241f838149434489b01de1cc0b00802a03c0c85f1d4a147485e06933c1980a22d420a5d041bf40c000f417945802121,
0xd0815609c5f84f21a16c4a00212604c5e51618d40009d0112f408000f41494646186e03a0e0f60730f619c658ef0e6058040190be3a9428e90bc0d267833014054078710a62fc278e37d24342d89400424c098bca2c26410116a1047e8b8c6a0025e81013a020007a0a415f4602a0a800c4827d0a70d01943a9011b40d267833,
0x801168acc6ec911f29c013c681226c07787302c0200a80f03217c752851d21781a4cf0660288b5081020643885312800849813179458525192974106fd0318d4004bd020003d06c51a136188088383d819c221209f41941e8ac01c2be8c11fa2e38df48990404046d0ef0e6058040190be3a9428e90bc0d26783301405407916,
0x8000834742b8f4a360001dd1c0905094b8fa02a07cf58c956c3e55a8b30721941e91e0082b00712102e3f42c8af0d83628d11d07c3842483f0702928c8710a6250010ab04e24c098810322f28b0913603bc398160100642f8ea50a3a42f03499e0cc0501501e45a8414ba0837e81897a040007a51b43c3244909f028394180da,
0x8091122a0030987d229c378e23e40e00d83d10c1c8d48af0fc2141b8c00064342d8bf09e1c4298940041e68f841a3a3d28d813a0212e918dfa064569003ba3825e810001482f056092a482089452200012e91a8625b48400128a442041251e0004b69088804947800115a403a01251e0001e68fc791e946c00024a3c1387a51b,
0xd0309748c8ad2029741063500049478000a42903be9300802a03c0c85f22c0a0752852363488c9141d21784e01c06933c4c9030664087f0422022e04d8ea20638c173bb0140404521804c8dc068e40122705400601c0485386f0222543cd1f0834747a51b027404000a402c38e928422022e0818e305ceec4521804c8dc7f903,
0xa8304c8dc9085401a3900489c2322b42f9271500180701202d4945386f02225459832194c0477d26292c083787712549020d1d0274043cd1f1e946c8ad2007747063500049478000a41782b071d270d04791a0a600c2d4180a90e4390060e3a4a23c7008308e05c398e11a0368008dd0c83298084e0541351f89f0e8518110df,
0x89f0e850c25131066374320b3064518110ca6025258110b17c1bc3b892a480ee8e024a3c52e820dfa064569004ba4631a80041a3a000520bc1594a0218d898e2100388118020c330ec0742f8018f11063042287e0161ec2691605046c6907d10a2700e10c866264818fe0844045c09b1d440c718912500b9dd80a0202290c060,
0x8601ae0904283715e1f86000317e148565280834741dd1c09748c6fd0322b480000a41783be9481c13b2c04d8b604e2780485a2180944340821e1185f0030fc80860837108b384c8201727448b2e610680c7c8261b205c58005240e405a8301c803071d271df4980f84126407c97865274a209f87d09c0a8708d009a8fc6d001,
0x9426da3292e8940040fc5f86202219c4883c03652e820dfa060ee8e097a040005e06417c358770920704787c0c822d4ac2110117040c7182e7762290c02646e3fc818091122a0030987d229c37879a3e1068e8f4a3604e8080014843071d2a97c4840b8671223600483c036354168393e4200038e3a4a20c238170e61941e871,
0x82410a0dc5787e18000c5f8521594a077d290834741dd1c09748c6fd0322b4804bd020002905e092a5a6c00c85f12072c7528503ca5c7485e2861281a4cf19527c1980a22d4ac708871921605800518000c1f8bf0c40443389107806c7c88c1a8024a5d041bf40c1dd1c0002f03207017c358770921c40e08f0b41b02ca9604a,
0x89507c0b8712040860a41c01b0cc0441e8860c70003901d0de1dc4952d15e1f83f84518000c5f8520e21803283d1594a01dd1c29741025d2322b4806fd0308347409d011e946c3cd1f0002905e52e4ba45e8a8cb0642ca9611d1423640b8b505e1880892097c47cfe8671220f00d8393e438e9510d0b62500106507a1c4300d7,
0x916a5e03c5390a04a43c2307e0161f4260170e61ec2590d0b62500109302625e8100017a3be980b8201238173bb10e2781348621e1183f00b0f347c0007a0f80388b52f0382648189d1a43f82111a0504045c11709a0b9dd9038fe1e80582646e0347200913826c5b07d10a464568a800c038090871b243295016a4a29c37811,
0x88607806c1c9ff1c74a88685b15609c38853128008498131df4c05e52e2974106fd0312f4081dd1c22b48025d230002906c116a640a08d8b323223c0c1b00f94bc482000f612c4081915609c5f84f128008498131df4c05e52e0834748ad2007747025d2312f408000a422c03a98a851d21787585f06933c0c0080660280a80f,
0x8e1290088a38cc0dc0743988607806c1c9ff1c74a88685b15609c38853128008498131df4c05e52e1bf40ca5d0412f4081dd1c22b48025d23083474000a41b14cce692e39807cf58f94e027c0a0da0024c4198dd0c8329388913600651287f08c2d41810e04a3900610b14e3845b80ea622040c9131c2520111471981b80e873,
0xd2a21a16c388531280085582712604c5e52e12f408000a4a6a0f4324be1580389081715e1b06c5330ce2441e01b0727fc6fd0322b48025d2307747020d1d0002a8380a41c54d00a0da002278e61310663743212f39a328e481f3d63e5380b037a244d80190be3a9428e90bc0d26783301445a990810322fc2791f3fa19c48913,
0x84e0544800204d11a47c3a89f0e844848064022518f79111e018c4d83836c300018bf09e1c42989400420c2388f1c02f6980dfa0612e9191da7245690067a7625e810001de2b04953c05210a9d0000cf4ec17041a3a0fe9b8000854e81f0a4a6a0008ed390922929a8001c34e01c0a4a6a0001fd370f02929a8000134da9a0e3,
0x897a0400077d3f4ee3e57c0d90d82ba000620221943a91ea7a4bc3293a5104fc3e84e0541351f89f0e82cc19146044329809496044769c83ba3819e9d84ba464569014ba080928f0c6a000007786ea7c0bc5a2342400104184711e3802702a09a8fc4f87428c0886fd0323b4e425d2322b480a5d040003bca411ea7a8d05a82f,
0x84f1280086fd0323b4e425d230494786350022b4801dd1c0cf4ec4bd02000248560bca80120a136d1f40547cab5192ad85983923c010908171fa1646c0091aa0b48b84d10001c3d00b10a0dc3f84618000c6b8240ca0f48715817e13c388531594f04a0021261dc3753e17b4c0418470fa130a5d0407f4dc6fd031c34e08ed39,
0x94ba083be9f8dfa06000400d82242d04854204a43c2310b14e1f91280e4c4060d800c71821c4f02661e3be9f8a4a6a1068e809a6c000861161235047608e4682e1670f95f020d018d902e2d41784e0542cc19120008134468ca60247c3a89f0e844848149604190089463de4447806f18618c4d83836c2141b8c00061c4298bf,
0x82f1fa2387283025e7345a54203e7ac7ca70226384a402228e3303701d1b21b03987b15c038558271020645e5400e214c48d4321a16c4a00207f4dca5d041bf40c70d381df4fc4bd02000248565440bc0d2678e850a0cc050eb0be45aa08183603be9f800218246a19cd25c7300f9eb1f29c04f8141b4004988331ba19065271,
0xd3823b4e44bd020002484054656c3200b0b30e032d4b0e20184bce68e50603344d01f3d62d2a10f94e0246a190d0b644c7094804451c6606e03a1cc4303c0360e44d8620221941e8aca881c42989400437e818e1a7052e8203fa6e3be9f897a040ee8e067a76000490801b15154b8c956c50c240b30e0194fb8fa02a38806121,
0x81f96e3e55a8c956c2cc1c91e0084840b8fd0b2360048d505a202a30d70481941e8aca88246a190d0b61c4298940040fe9b94ba0837e818efa7e3869c11da7225e8100012551c2414252e3e80a81f3d63e55a8c956c2cc1c91e0084840b8fd0b2362a28710a6246a190d0b62500106507a2b2a203fa6e52e820dfa063be9f8e1,
0x82a09748c26d5200013aa9a3f29352c8ad2013f5440004daa41d0a354d00027ea884a19553000143aa00cc6554c0004c6a7832195530000b3a9c088a5d0429352c00146a9ac0463500049478a4d4b00032aa630222b4801dd1c0df52000149a962f84954700042ea501312551c000bda921dc495470001bea4048284a5c7d015,
0x8adab6094868b621e1184d01c0fc8084c820108b388b2e61727447caf82175284ed591df4fc5ed4925f5586554c03f560a1d5023b4e459d4e0003604155a13c219c60269600344e841a3a2929a809a6c0004ed590824caab80003f5600f931a9e4beab00026555c3293aaaa00097d565104feaa0002755543e84eaa60009fd54,
0x21d48f5600c95840056202219e9d863abe000325610084769c921abc0008f5608000ee8e06fa902beae8000c757c0b8d8ab800090d5e0d8362ae00015f57501882ab42f6a48adab60006c55c52c1c43006507a52e8203fa6e4beab0caa9837e81800]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat CF :=
  checkW_sound CF c_K 11 c_P (by decide +kernel)

theorem no_col (col : ℕ → Fin 3) (hcol : ∀ e ∈ E0, col e.1 ≠ col e.2) : False := by
  have hab : col 11 ≠ col 17 := hcol (11, 17) (by decide)
  exact unsat (sat_of_col (fun v => sig (col 11) (col 17) (col v))
    (fun e he h => hcol e he (sig_inj _ _ _ _ hab h))
    (congrArg Fin.val (sig_p _ _)) (congrArg Fin.val (sig_q _ _ hab)))

end PEqualNP.Outside.L_lib_27654

theorem PEqualNP.Outside.L_lib_27654 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 7), (0, 8), (0, 11), (1, 2), (1, 22), (1, 25), (1, 27), (2, 32), (2, 37), (2, 44), (3, 15), (3, 38), (3, 39), (3, 46), (4, 14), (4, 34), (4, 50), (4, 53), (5, 19), (5, 40), (5, 45), (5, 49), (6, 7), (6, 19), (6, 22), (6, 40), (7, 42), (7, 51), (8, 38), (8, 42), (8, 46), (9, 16), (9, 18), (9, 40), (9, 45), (10, 16), (10, 22), (10, 27), (10, 40), (11, 13), (11, 14), (11, 15), (11, 17), (11, 34), (11, 38), (11, 48), (11, 51), (12, 26), (12, 45), (12, 49), (12, 52), (13, 23), (13, 43), (14, 52), (15, 23), (16, 28), (16, 47), (17, 49), (17, 52), (18, 24), (18, 28), (18, 54), (19, 48), (19, 51), (20, 31), (20, 39), (20, 44), (20, 46), (21, 30), (21, 31), (21, 35), (21, 39), (22, 42), (23, 30), (23, 39), (24, 31), (24, 32), (24, 44), (25, 42), (25, 44), (25, 46), (26, 36), (26, 50), (26, 54), (27, 37), (27, 47), (28, 31), (28, 35), (29, 33), (29, 37), (29, 41), (29, 47), (30, 41), (30, 43), (32, 36), (32, 54), (33, 36), (33, 50), (33, 53), (34, 43), (35, 41), (35, 47), (36, 37), (41, 53), (43, 53), (45, 54), (48, 49), (50, 52)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE hcol
  subst hE
  obtain ⟨col, hcol⟩ := hcol
  exact PEqualNP.Outside.L_lib_27654.no_col col hcol
