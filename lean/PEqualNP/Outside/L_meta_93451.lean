import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93451

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def m_169 : Nat := 0x2222222200000000
def s_169 : List Nat := [0x202020200000000, 0x22002200000000, 0x222200000000]
def g_169 : Nat := 0x2022200000000
def bds_169 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_169 : KnownBin bds_169 := by intro b hb; simp [bds_169] at hb
theorem sub_169 : ∀ b ∈ bds_169, m_169 &&& b.1 = b.1 := by intro b hb; simp [bds_169] at hb
theorem gl_169 : ∀ b ∈ bds_169, canon b.1 g_169 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_169] at hb
def f_169 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_169 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_169 : dagCheckRootsF m_169 g_169 bds_169 (dagRefF 1 (dagTraceF m_169 s_169 3 f_169) l_169 0) s_169 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_169_0 : treeBlockF 0 1 (dagCheckNodeF m_169 g_169 bds_169 1 (dagTraceF m_169 s_169 3 f_169) l_169) = true := by decide +kernel
theorem nc_169 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_169 g_169 bds_169 1 (dagTraceF m_169 s_169 3 f_169) l_169) k = true := fun _ h1 h2 => treeBlockF_at nb_169_0 h1 h2
theorem lb_169 : LowerBin m_169 s_169 g_169 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_169 sub_169 gl_169 rc_169 nc_169

def m_237 : Nat := 0x3333333300000000
def s_237 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_237 : Nat := 0x1113133300000000
def bds_237 : List (Nat × List Nat × Nat × Nat) := [(m_169, s_169, 4, g_169)]
theorem kn_237 : KnownBin bds_237 := by
  intro b hb; simp only [bds_237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_169

theorem sub_237 : ∀ b ∈ bds_237, m_237 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_237 : ∀ b ∈ bds_237, canon b.1 g_237 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_237 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_237 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_237 : dagCheckRootsF m_237 g_237 bds_237 (dagRefF 0 (dagTraceF m_237 s_237 4 f_237) l_237 0) s_237 4 = true := by decide +kernel
theorem nc_237 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_237 g_237 bds_237 0 (dagTraceF m_237 s_237 4 f_237) l_237) k = true := by omega
theorem lb_237 : LowerBin m_237 s_237 g_237 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_237 sub_237 gl_237 rc_237 nc_237

def m_247 : Nat := 0xaaaaaaaa00000000
def s_247 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_247 : Nat := 0x2022200000000
def bds_247 : List (Nat × List Nat × Nat × Nat) := [(m_169, s_169, 4, g_169)]
theorem kn_247 : KnownBin bds_247 := by
  intro b hb; simp only [bds_247, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_169

theorem sub_247 : ∀ b ∈ bds_247, m_247 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_247, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_247 : ∀ b ∈ bds_247, canon b.1 g_247 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_247, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_247 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_247 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_247 : dagCheckRootsF m_247 g_247 bds_247 (dagRefF 0 (dagTraceF m_247 s_247 4 f_247) l_247 0) s_247 4 = true := by decide +kernel
theorem nc_247 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_247 g_247 bds_247 0 (dagTraceF m_247 s_247 4 f_247) l_247) k = true := by omega
theorem lb_247 : LowerBin m_247 s_247 g_247 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_247 sub_247 gl_247 rc_247 nc_247

def m_254 : Nat := 0xf0f0f0f000000000
def s_254 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_254 : Nat := 0x1050507000000000
def bds_254 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_254 : KnownBin bds_254 := by intro b hb; simp [bds_254] at hb
theorem sub_254 : ∀ b ∈ bds_254, m_254 &&& b.1 = b.1 := by intro b hb; simp [bds_254] at hb
theorem gl_254 : ∀ b ∈ bds_254, canon b.1 g_254 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_254] at hb
def f_254 : Nat → Nat × Nat := unpackForestF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x4170924, 0x1434041b, 0x41f143c, 0x213c2134, 0x2d340423, 0x42b0427, 0x382c3824, 0x4524042f, 0x4334528, 0x502c5024, 0x503c5034, 0x65400437, 0x6640654c, 0x43b664c, 0x523043f, 0x5278234, 0x8c14052b, 0x52f8c18, 0x98289824, 0xa4140533, 0xa534a418, 0x537a53c, 0xb84cb840, 0xba4cba40, 0x53f053b, 0xd4240633, 0xd524d428, 0x637d528, 0xe84ce840, 0xe94ce940, 0x63f063b]) 6 10
def l_254 : Nat → Nat → Option Nat := unpackLinksF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23413403, 0x3a03a036, 0xe03e03a2, 0x14003e13, 0x46042240, 0xa0462460, 0x4a44a04, 0x52052052, 0xa0524520, 0x5a05a05, 0x5a05a05a, 0xc15c05a1, 0x6205e25, 0x66062262, 0xe0664660, 0x6e06e06, 0x7606e46e, 0x60760760, 0x47607607, 0x7e07e076, 0xe47e07e0, 0x8608607, 0x86086086, 0x860]) (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x101b0c17, 0x28231c1f, 0x342b3027, 0x4c33402f, 0x743b6037, 0x7d23783f, 0x892b8527, 0xa133952f, 0xc93bb537, 0xd233cd3f, 0xfa3be637, 0x924fe3f, 0x14340810, 0x2134183c, 0x2d34253c, 0x38242c20, 0x45243c2c, 0x50244928, 0x5834542c, 0x65405c3c, 0x6e40694c, 0x8234724c, 0x8c148120, 0x98249018, 0xa4149c28, 0xad34a818, 0xb840b13c, 0xc240bc4c, 0xd424c64c, 0xdd24d828, 0xe840e128, 0xf140ec4c, 0xf54c]) 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_254 : dagCheckRootsF m_254 g_254 bds_254 (dagRefF 64 (dagTraceF m_254 s_254 5 f_254) l_254 0) s_254 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_254_0 : treeBlockF 0 16 (dagCheckNodeF m_254 g_254 bds_254 64 (dagTraceF m_254 s_254 5 f_254) l_254) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_254_1 : treeBlockF 16 32 (dagCheckNodeF m_254 g_254 bds_254 64 (dagTraceF m_254 s_254 5 f_254) l_254) = true := by decide +kernel
theorem nj_254_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_254 g_254 bds_254 64 (dagTraceF m_254 s_254 5 f_254) l_254) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_254_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_254_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_254_2 : treeBlockF 32 48 (dagCheckNodeF m_254 g_254 bds_254 64 (dagTraceF m_254 s_254 5 f_254) l_254) = true := by decide +kernel
theorem nj_254_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_254 g_254 bds_254 64 (dagTraceF m_254 s_254 5 f_254) l_254) k = true := block_join nj_254_1 (fun _ h1 h2 => treeBlockF_at nb_254_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_254_3 : treeBlockF 48 64 (dagCheckNodeF m_254 g_254 bds_254 64 (dagTraceF m_254 s_254 5 f_254) l_254) = true := by decide +kernel
theorem nj_254_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_254 g_254 bds_254 64 (dagTraceF m_254 s_254 5 f_254) l_254) k = true := block_join nj_254_2 (fun _ h1 h2 => treeBlockF_at nb_254_3 h1 h2)
theorem nc_254 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_254 g_254 bds_254 64 (dagTraceF m_254 s_254 5 f_254) l_254) k = true := nj_254_3
theorem lb_254 : LowerBin m_254 s_254 g_254 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_254 sub_254 gl_254 rc_254 nc_254

def m_256 : Nat := 0xff00ff0000000000
def s_256 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_256 : Nat := 0x1500570000000000
def bds_256 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_256 : KnownBin bds_256 := by intro b hb; simp [bds_256] at hb
theorem sub_256 : ∀ b ∈ bds_256, m_256 &&& b.1 = b.1 := by intro b hb; simp [bds_256] at hb
theorem gl_256 : ∀ b ∈ bds_256, canon b.1 g_256 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_256] at hb
def f_256 : Nat → Nat × Nat := unpackForestF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x4170924, 0x1434041b, 0x41f143c, 0x213c2134, 0x2d340423, 0x42b0427, 0x382c3824, 0x4524042f, 0x4334528, 0x502c5024, 0x503c5034, 0x65400437, 0x6640654c, 0x43b664c, 0x523043f, 0x5278234, 0x8c14052b, 0x52f8c18, 0x98289824, 0xa4140533, 0xa534a418, 0x537a53c, 0xb84cb840, 0xba4cba40, 0x53f053b, 0xd4240633, 0xd524d428, 0x637d528, 0xe84ce840, 0xe94ce940, 0x63f063b]) 6 10
def l_256 : Nat → Nat → Option Nat := unpackLinksF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23413403, 0x3a03a036, 0xe03e03a2, 0x14003e13, 0x46042240, 0xa0462460, 0x4a44a04, 0x52052052, 0xa0524520, 0x5a05a05, 0x5a05a05a, 0xc15c05a1, 0x6205e25, 0x66062262, 0xe0664660, 0x6e06e06, 0x7606e46e, 0x60760760, 0x47607607, 0x7e07e076, 0xe47e07e0, 0x8608607, 0x86086086, 0x860]) (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x101b0c17, 0x28231c1f, 0x342b3027, 0x4c33402f, 0x743b6037, 0x7d23783f, 0x892b8527, 0xa133952f, 0xc93bb537, 0xd233cd3f, 0xfa3be637, 0x924fe3f, 0x14340810, 0x2134183c, 0x2d34253c, 0x38242c20, 0x45243c2c, 0x50244928, 0x5834542c, 0x65405c3c, 0x6e40694c, 0x8234724c, 0x8c148120, 0x98249018, 0xa4149c28, 0xad34a818, 0xb840b13c, 0xc240bc4c, 0xd424c64c, 0xdd24d828, 0xe840e128, 0xf140ec4c, 0xf54c]) 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_256 : dagCheckRootsF m_256 g_256 bds_256 (dagRefF 64 (dagTraceF m_256 s_256 5 f_256) l_256 0) s_256 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_256_0 : treeBlockF 0 16 (dagCheckNodeF m_256 g_256 bds_256 64 (dagTraceF m_256 s_256 5 f_256) l_256) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_256_1 : treeBlockF 16 32 (dagCheckNodeF m_256 g_256 bds_256 64 (dagTraceF m_256 s_256 5 f_256) l_256) = true := by decide +kernel
theorem nj_256_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_256 g_256 bds_256 64 (dagTraceF m_256 s_256 5 f_256) l_256) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_256_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_256_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_256_2 : treeBlockF 32 48 (dagCheckNodeF m_256 g_256 bds_256 64 (dagTraceF m_256 s_256 5 f_256) l_256) = true := by decide +kernel
theorem nj_256_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_256 g_256 bds_256 64 (dagTraceF m_256 s_256 5 f_256) l_256) k = true := block_join nj_256_1 (fun _ h1 h2 => treeBlockF_at nb_256_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_256_3 : treeBlockF 48 64 (dagCheckNodeF m_256 g_256 bds_256 64 (dagTraceF m_256 s_256 5 f_256) l_256) = true := by decide +kernel
theorem nj_256_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_256 g_256 bds_256 64 (dagTraceF m_256 s_256 5 f_256) l_256) k = true := block_join nj_256_2 (fun _ h1 h2 => treeBlockF_at nb_256_3 h1 h2)
theorem nc_256 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_256 g_256 bds_256 64 (dagTraceF m_256 s_256 5 f_256) l_256) k = true := nj_256_3
theorem lb_256 : LowerBin m_256 s_256 g_256 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_256 sub_256 gl_256 rc_256 nc_256

def m_257 : Nat := 0xffff000000000000
def s_257 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_257 : Nat := 0x1557000000000000
def bds_257 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_257 : KnownBin bds_257 := by intro b hb; simp [bds_257] at hb
theorem sub_257 : ∀ b ∈ bds_257, m_257 &&& b.1 = b.1 := by intro b hb; simp [bds_257] at hb
theorem gl_257 : ∀ b ∈ bds_257, canon b.1 g_257 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_257] at hb
def f_257 : Nat → Nat × Nat := unpackForestF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x4170924, 0x1434041b, 0x41f143c, 0x213c2134, 0x2d340423, 0x42b0427, 0x382c3824, 0x4524042f, 0x4334528, 0x502c5024, 0x503c5034, 0x65400437, 0x6640654c, 0x43b664c, 0x523043f, 0x5278234, 0x8c14052b, 0x52f8c18, 0x98289824, 0xa4140533, 0xa534a418, 0x537a53c, 0xb84cb840, 0xba4cba40, 0x53f053b, 0xd4240633, 0xd524d428, 0x637d528, 0xe84ce840, 0xe94ce940, 0x63f063b]) 6 10
def l_257 : Nat → Nat → Option Nat := unpackLinksF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23413403, 0x3a03a036, 0xe03e03a2, 0x14003e13, 0x46042240, 0xa0462460, 0x4a44a04, 0x52052052, 0xa0524520, 0x5a05a05, 0x5a05a05a, 0xc15c05a1, 0x6205e25, 0x66062262, 0xe0664660, 0x6e06e06, 0x7606e46e, 0x60760760, 0x47607607, 0x7e07e076, 0xe47e07e0, 0x8608607, 0x86086086, 0x860]) (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x101b0c17, 0x28231c1f, 0x342b3027, 0x4c33402f, 0x743b6037, 0x7d23783f, 0x892b8527, 0xa133952f, 0xc93bb537, 0xd233cd3f, 0xfa3be637, 0x924fe3f, 0x14340810, 0x2134183c, 0x2d34253c, 0x38242c20, 0x45243c2c, 0x50244928, 0x5834542c, 0x65405c3c, 0x6e40694c, 0x8234724c, 0x8c148120, 0x98249018, 0xa4149c28, 0xad34a818, 0xb840b13c, 0xc240bc4c, 0xd424c64c, 0xdd24d828, 0xe840e128, 0xf140ec4c, 0xf54c]) 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_257 : dagCheckRootsF m_257 g_257 bds_257 (dagRefF 64 (dagTraceF m_257 s_257 5 f_257) l_257 0) s_257 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_257_0 : treeBlockF 0 16 (dagCheckNodeF m_257 g_257 bds_257 64 (dagTraceF m_257 s_257 5 f_257) l_257) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_257_1 : treeBlockF 16 32 (dagCheckNodeF m_257 g_257 bds_257 64 (dagTraceF m_257 s_257 5 f_257) l_257) = true := by decide +kernel
theorem nj_257_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_257 g_257 bds_257 64 (dagTraceF m_257 s_257 5 f_257) l_257) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_257_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_257_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_257_2 : treeBlockF 32 48 (dagCheckNodeF m_257 g_257 bds_257 64 (dagTraceF m_257 s_257 5 f_257) l_257) = true := by decide +kernel
theorem nj_257_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_257 g_257 bds_257 64 (dagTraceF m_257 s_257 5 f_257) l_257) k = true := block_join nj_257_1 (fun _ h1 h2 => treeBlockF_at nb_257_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_257_3 : treeBlockF 48 64 (dagCheckNodeF m_257 g_257 bds_257 64 (dagTraceF m_257 s_257 5 f_257) l_257) = true := by decide +kernel
theorem nj_257_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_257 g_257 bds_257 64 (dagTraceF m_257 s_257 5 f_257) l_257) k = true := block_join nj_257_2 (fun _ h1 h2 => treeBlockF_at nb_257_3 h1 h2)
theorem nc_257 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_257 g_257 bds_257 64 (dagTraceF m_257 s_257 5 f_257) l_257) k = true := nj_257_3
theorem lb_257 : LowerBin m_257 s_257 g_257 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_257 sub_257 gl_257 rc_257 nc_257

def m_269 : Nat := 0xffffffff00000000
def s_269 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_269 : Nat := 0x1557577700000000
def bds_269 : List (Nat × List Nat × Nat × Nat) := [(m_169, s_169, 4, g_169), (m_237, s_237, 5, g_237), (m_247, s_247, 5, g_247), (m_254, s_254, 6, g_254), (m_256, s_256, 6, g_256), (m_257, s_257, 6, g_257)]
theorem kn_269 : KnownBin bds_269 := by
  intro b hb; simp only [bds_269, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_169
  · exact lb_237
  · exact lb_247
  · exact lb_254
  · exact lb_256
  · exact lb_257

theorem sub_269 : ∀ b ∈ bds_269, m_269 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_269, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_269 : ∀ b ∈ bds_269, canon b.1 g_269 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_269, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def f_269 : Nat → Nat × Nat := unpackForestF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0001f, 0x40d801, 0x3200c12, 0x80407c02, 0xd2000811, 0x40204a01, 0x84f80426, 0x10a300, 0x42940624, 0xf0088c80, 0x22460111, 0x28114800, 0xc1f0089, 0x700184e0, 0x2a900154, 0x5000c2b0, 0x32520c2, 0x26006508, 0x194e06d, 0xd40032ac, 0xcad03c, 0x27001a4e, 0x695821, 0xb4208ca8, 0x80369c01, 0xda8006d5, 0xc01b5a09, 0x40980209, 0xad1c05, 0xa06c15a4, 0xb0541382, 0x825c0a82, 0xa82a24c1, 0xa8a08544, 0x6a151490, 0x54d582a4, 0x560a9ad0, 0x392a0154, 0x2b055168, 0x1e026008, 0xf83d4a0, 0xfd2e078, 0xbc1e046, 0x784983c, 0x1410f095, 0x43c2921e, 0x1a887897, 0xc011360f, 0x24a44907, 0xc124a109, 0x929c2624, 0x80925584, 0x495a13da, 0xe04949c2, 0x252b0a44, 0x842a1501, 0x92d38496, 0x50125ab0, 0x496b42c3, 0x1b004538, 0x2d92616c, 0x5045b254, 0x16ca48b6, 0x6ac2da35, 0xb6d685b, 0x15016e2b, 0x85b8b432, 0xc2f00455, 0x43392619, 0xe5046725, 0xd19ca48c, 0x76a233a5, 0xf0048d86, 0x793e1bc1, 0x386f47c3, 0xbd2b0de9, 0x9c37b421, 0xec0d06f6, 0x341d89a0, 0x6f6ac3b2, 0xae0f4170, 0x3d25c1e8, 0xd687a6a0, 0x91b8de, 0x2984004c, 0x48e880, 0x94e20ca1, 0x8832ac41, 0xda310656, 0x641b5e20, 0x49080247, 0xd22c9b00, 0xd0884594, 0x211a9108, 0x594e235a, 0x708b2ac4, 0x49a81249, 0x8a4595a2, 0x16d348b6, 0x4422e291, 0x984884c0, 0x2f130d10, 0x4e14422e, 0xd5002486, 0x27ca613c, 0xb801247, 0x942570a1, 0x13c00925, 0xa428852, 0xda2148d7, 0xc0124e29, 0x44a0a906, 0x82a49b15, 0x94685612, 0x515c918a, 0x4a352b92, 0xe8a946c5, 0xa5ab1528, 0x6854b5a2, 0x53158b54, 0x4f2a62d1, 0xb9088012, 0xa2172510, 0x12532e5, 0x510bd278, 0x2f4aa17a, 0x6c85e95c, 0x184570bd, 0x5e0092b, 0xc52a062, 0xaf18a94, 0x6415031, 0x8948c84a, 0xc32da818, 0x44b865b5, 0xf188974c, 0x82503112, 0x40d04b86, 0x11a8988d, 0xbc623523, 0x89178c46, 0x6c0092b9, 0xd82d86c0, 0x301b0db0, 0x6c46c362, 0x4d8024b4, 0x378a71bc, 0x2ac70234, 0x496cde, 0x25f38db6, 0xe50a801, 0x9a39ca55, 0x87405c00, 0x940e82b, 0xf3a12e1d, 0xd4880134, 0xb9da920e, 0x8260009a, 0x7cf04d87, 0xcc2a004d, 0xa8799543, 0xecd00f34, 0x533cd2c1, 0xf9088014, 0x221f2510, 0x7ca483e5, 0x15cf9688, 0x3fc36005, 0x4c07f96c, 0x1fe9b0ff, 0x45b3fdb6, 0x28be01, 0x8aa20c15, 0x88325441, 0xc9610949, 0xe00413a0, 0xd02a8604, 0x21c8e10, 0x682d4392, 0xd90d06a8, 0x34a721a4, 0xb8869564, 0x1a905154, 0x5643524a, 0xd6b486b, 0x2821b159, 0x86c5a46d, 0x550c0ac, 0x47d2823c, 0xba8f02d, 0x23c4f91e, 0x14648d2e, 0x51e2bc8f, 0x924a3c90, 0xa8f35147, 0x40f90c24, 0xe4a89725, 0xd2709514, 0xb25a5012, 0x81504a8a, 0x392a4849, 0xa92b2549, 0xb49a3504, 0x54d092a4, 0x564a9a72, 0x396a0953, 0x9ba54d69, 0x9e04c430, 0x4f53c498, 0x4fca3218, 0x4849f95e, 0x27e9393f, 0xa5a4fd2b, 0x93f69c9f, 0x9fa7ed5, 0x88614743, 0x2971490b, 0x525a029, 0x96b8a4b5, 0x221853d4, 0x7b4853da, 0x5d4f6a0a, 0x4db02185, 0xbea9b6c5, 0xac1510c2, 0x545592a2, 0x596a0ab3, 0x272acd61, 0xae036431, 0x9055c26a, 0x57124ab8, 0x6b4ae356, 0x2b91595c, 0x45a58d28, 0x90c4acae, 0x8aeacc17, 0x2b324159, 0xcd456649, 0x5431a12c, 0xc49ab612, 0x22dc1116, 0x73445b8a, 0x596c49cb, 0xccae2d89, 0xb4b9b505, 0xd91496c4, 0x445dc222, 0x77688bb9, 0x222d9179, 0x863435ed, 0x9317d8a8, 0x431a3afc, 0x4b8c005c, 0x218d2d80, 0xa4c60c92, 0x1838b8c1, 0x1a730c51, 0xc403643, 0x4d18905, 0xa62da331, 0x826ac5b4, 0xd3104d98, 0x82346209, 0x598846cc, 0x21ad310d, 0xacca1346, 0x11169888, 0x44431a7b, 0x98288cc0, 0xa9b30911, 0xce124431, 0x9519c498, 0x6712e338, 0x4b8ce464, 0x218d59a1, 0x5068c2f, 0x9a44a0d2, 0xd2e34654, 0x8d3b5069, 0x6571a76b, 0xe68caeb4, 0xd4a0d195, 0xf35a971a, 0x825068d2, 0x45a36a0d, 0x8da9346d, 0xbcd1b5e6, 0x18d5da38, 0x6c6dc362, 0xb74d8db9, 0x3636f181, 0x8635a6de, 0x939bd24a, 0x6fc9a37a, 0x6b6dea56, 0xb851b10c, 0x54431af, 0xdc44a8e2, 0xc2221914, 0x8e394471, 0xed11c748, 0x771da438, 0xd0d88645, 0x639a5b1c, 0x6b607353, 0x6dcd6d8e, 0x322fa191, 0xa8ea0544, 0xa8d51d44, 0x5875ca63, 0x106eea3, 0x1e3b449c, 0xed95c76c, 0xd01db4b8, 0x76da83b6, 0x29aedb5c, 0xbc48d5da, 0x13576926, 0xc0107ef2, 0xda03cc49, 0xf3b4479, 0xed41e769, 0xe7989abc, 0xc2acf613, 0xb3d8935e, 0x635a7b1a, 0x69ec8acf, 0x989bbd91, 0x68f313f7, 0xea8d1f50, 0x4f7d5ae3, 0xe62aef31, 0xb03f41b1, 0xfd36c7e9, 0x535e646a, 0x7f91f3fc, 0x6acff256, 0x3fcd69fe, 0x45a7fa2b, 0xde646eff, 0xc1a3cc8f, 0x90393481, 0xc93e076b, 0xc7992bbc, 0xc6c10606, 0xb418db20, 0x815d799a, 0x7a104bb0, 0x99abc211, 0xb50a4587, 0x2c4d5e66, 0x4d8591ac, 0xe66b70b3, 0x2b434d71, 0xe35d79a, 0x11de68b5, 0x87c93802, 0x6d110360, 0xc40db220, 0x3487c9f, 0x2242d912, 0x1b2448d8, 0xf1236c89, 0x41b21f28, 0x78a8ae45, 0xd4d90f95, 0x645ad822, 0xf95d8b63, 0x263148b0, 0x7cafc62d, 0x690fa3f8, 0x6a9b2350, 0x648d5b04, 0x356d91ab, 0x3643e91e, 0x1da5c8ec, 0x5b21f4af, 0x8f9b047c, 0x4bb1f46c, 0xc845161f, 0xa5f909a4, 0x61f6a30f, 0x91ac8c4d, 0x70fb5391, 0x4d521f6b, 0x700427c9, 0xd0792612, 0xa49a5524, 0x6b549352, 0x62516a12, 0x30a2c9ad, 0x8b2a25d9, 0xac5764c4, 0x3700493c, 0x592992c0, 0x1ecb2932, 0x2e14e960, 0x93a5c2ad, 0x9712b4b8, 0x6ad2e34e, 0x4b00fe5c, 0x35960a7, 0xa6426d32, 0xab4c853, 0x33425c99, 0x89266448, 0xa991ab4c, 0x48ad3235, 0xd4dc9426, 0xc1569922, 0xfa710bb2, 0xcd2e4e24, 0xbd389469, 0xe2906712, 0x519c524c, 0x5849d38b, 0x9b4f40d6, 0x3d2419e8, 0xd5a7a493, 0x9e9ad4f4, 0x4a13d456, 0x4f516a81, 0x5d9612b, 0x6842bd42, 0x124d0890, 0x542351a1, 0x40965868, 0x4a2926d1, 0xc2894604, 0x7518d128, 0x5256a292, 0x42910b94, 0x292d522d, 0x8945452a, 0x2a512950, 0x5ea55a25, 0x99489454, 0x2a4b0d0e, 0x4e24ca6e, 0x5725868f, 0xa792e53c, 0x492c34b, 0x542932a1, 0x44a862e, 0x25869d52, 0xda354c0d, 0xb53b4aa9, 0xc0daa606, 0x4a981d54, 0xc4695613, 0xb54c4daa, 0x3356a991, 0xd2a66b55, 0x9a2b5640, 0x9f5345aa, 0x6c112586, 0x44ad8a25, 0x586a75b2, 0x26574092, 0x5d254ae9, 0x192ba4b9, 0xafd2e575, 0xa52c356, 0x584572c1, 0x350b092e, 0x2c26b961, 0x42ed8217, 0x16085eb0, 0x2972c94a, 0xb04af59, 0x14bd6625, 0x859c942c, 0xb51b05a, 0x7ac16a56, 0x62f582d, 0xd92c357b, 0xaa5b2d50, 0x60b55365, 0xd58d96ac, 0x12cb0d6a, 0x6da4eb6c, 0x95add069, 0x961addb6, 0x6bf7046c, 0x5c455258, 0x453b892a, 0x2e50892c, 0x5225ca51, 0x172b44b9, 0x115ee569, 0xcbac364b, 0xb4d97596, 0x65d6d82e, 0xc45bbadb, 0x52588bf2, 0xc92a5e45, 0x9979354b, 0xe4d62f50, 0x4d0049bd, 0xf948b7c0, 0x1adf0936, 0x93fbec, 0x8f6fd06a, 0xbf9ad5fc, 0x8b57f456, 0xdfa0defe, 0x234bf41f, 0x7046b982, 0xc26dfa8d, 0xd83a3ec1, 0xed5b074a, 0x6c1dad60, 0x78b583c5, 0xfdfa8df0, 0x8034bf51, 0x73102698, 0xf527e20d, 0xd97ea57b, 0x2ad83152, 0x56c55b66, 0x190bb7eb, 0x2f632977, 0x7eb57c66, 0xd6b1d8b1, 0xc7c1adfa, 0x69b8fa35, 0x5fad6f1f, 0xc56c8dae, 0xb256bb7e, 0x4a3dfb16, 0x99405700, 0x2d83294d, 0xdca63665, 0xd4ab9405, 0xfe5ad672, 0x423fca02, 0xb3312699, 0xc5b06629, 0xd998b64c, 0x5091f316, 0x5ccdcb66, 0x284af9ba, 0xb06741b3, 0x9d46cce9, 0x117284bb, 0xcf9a4e7c, 0x6a39425f, 0xe840d728, 0x353d091a, 0x3286b794, 0x4a7e8cd5, 0xba404500, 0x9174949, 0x7d2c2ee9, 0xd09a00a3, 0x6e9c5174, 0x8045d34a, 0xd40147fa, 0x4c9eea40, 0xada9b5ad, 0xa716b538, 0x3fd481be, 0x59269a90, 0x9aeb2d73, 0xae03dd48, 0x15b5c6b5, 0xd722d6b9, 0x27fa9137, 0x6c40d352, 0x356d89ae, 0x7650bba9, 0x62f6ca57, 0x1a9357d9, 0x4d6b698b, 0x5dac1aea, 0xb69bb593, 0xe6a4d6f6, 0x9456dbda, 0x6b716bba, 0x523ea51, 0xd9ba0570, 0xead83752, 0x5ddd6366, 0x792abba0, 0x2fef2d67, 0xba157dd0, 0xd837d0d9, 0xdf6366fa, 0xabba15d, 0xf02d6781, 0x351dd0af, 0x78506bba, 0x1a9f0a4d, 0x9ba35bdd, 0x293f896a, 0xde2c2280, 0xb28bc614, 0x1f1c1378, 0x8034005a, 0x39104fc, 0x4417f24d, 0x81c8927e, 0x224bf956, 0x3de401af, 0x9847bcc1, 0x13f204d3, 0xce340e6c, 0x49f9b05f, 0xe7da0736, 0x26bcd92f, 0xf440f790, 0x234e891e, 0x3a504fc8, 0x417f4cd0, 0x1d2927e9, 0xa4bfa968, 0xde411af4, 0xc27bd603, 0xe002d1fa, 0x8047ebc2, 0x1fb009fd, 0xc0a7f605, 0xabd785de, 0x6a957b52, 0x47ebcae7, 0xb809fdc0, 0xa7f7051f, 0xd795dee0, 0x957bd0ab, 0xebd2e77a, 0x9fe0047, 0xf8051fc0, 0xa5df00a7, 0x7c50abd7, 0x5a5f8a55, 0xa00b4f00, 0x4537c908, 0x5f2926f9, 0xd09be494, 0x2f9a937c, 0x804df252, 0x3d029be]) 10 11
def l_269 : Nat → Nat → Option Nat := unpackLinksF (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330001, 0x64f029e, 0x9a0082c, 0x9a109a0, 0x9c009c0, 0x9c009c0, 0x9e009c1, 0x9e009e0, 0x9e109e0, 0xa000a00, 0xa030a00, 0xa600a60, 0xaa00a62, 0xaa20aa0, 0xae10ae0, 0xb410b02, 0xb830b61, 0xbe20be0, 0xc220c20, 0xc820c61, 0xce10cc1, 0xec30d0e, 0xf200f20, 0xf200f20, 0xf400f21, 0xf400f40, 0xf400f40, 0xf400f40, 0xf410f40, 0xf600f60, 0x10e20f6c, 0x11211120, 0x11401140, 0x11401140, 0x11401140, 0x11401140, 0x114f1140, 0x13201320, 0x13601322, 0x13821361, 0x13e113c1, 0x14601403, 0x14a01462, 0x14e114a2, 0x15411502, 0x158e1561, 0x17401740, 0x17401740, 0x17401740, 0x17401740, 0x17601741, 0x176c1760, 0x18e018e0, 0x18e018e0, 0x18e018e0, 0x18ed18e0, 0x1a801a80, 0x1a801a80, 0x1a801a80, 0x1ae01a83, 0x1ae01ae0, 0x1b601ae4, 0x1b601b60, 0x1b601b60, 0x1bc01b63, 0x1bcb1bc0, 0x1d211d20, 0x1d601d41, 0x1d811d61, 0x1e0c1da3, 0x1f831f80, 0x1fe01fe0, 0x1fe11fe0, 0x20402002, 0x20402040, 0x20422040, 0x21002084, 0x21002100, 0x21202101, 0x21a12124, 0x21c421c0, 0x22402240, 0x22e02245, 0x22e222e0, 0x232f2320, 0x25402502, 0x25802542, 0x25c02582, 0x25c025c0, 0x25e325c1, 0x26422640, 0x26822680, 0x26e526c1, 0x27a12781, 0x280727c2, 0x28e028e0, 0x28e028e0, 0x290028e1, 0x2b022910, 0x2b402b40, 0x2b802b42, 0x2b852b80, 0x2c202c20, 0x2c202c20, 0x2c602c22, 0x2c622c60, 0x2ca42ca0, 0x2d802d23, 0x2e602d87, 0x2e602e60, 0x2e602e60, 0x2f602e68, 0x2f802f61, 0x2fc42f82, 0x30643041, 0x30e030e0, 0x31a030e6, 0x31a031a0, 0x31ca31a1, 0x33023300, 0x34623349, 0x34a534a0, 0x35403540, 0x35803542, 0x35863580, 0x36613641, 0x36a03681, 0x36c836a1, 0x37c037c0, 0x380037c2, 0x38073800, 0x398038e5, 0x39813980, 0x39a039a0, 0x3d6e39be, 0x3f803f23, 0x3f803f80, 0x3f803f80, 0x3f813f80, 0x3fa03fa0, 0x3fa03fa0, 0x3fa13fa0, 0x3fc03fc0, 0x41423fcc, 0x41804180, 0x41814180, 0x41a041a0, 0x41a041a0, 0x41a041a0, 0x438041af, 0x43834380, 0x43e043e0, 0x442043e2, 0x44614422, 0x44c14482, 0x450244e1, 0x45624541, 0x45c145a1, 0x464045e3, 0x464b4640, 0x47c147a1, 0x47e147e0, 0x48204801, 0x48204820, 0x48864823, 0x49404940, 0x49404940, 0x496a4941, 0x4aa24aa0, 0x4b294ae2, 0x4c804c42, 0x4d204c85, 0x4d224d20, 0x4d604d60, 0x4f204d6e, 0x4f204f20, 0x4f204f20, 0x4f214f20, 0x4f404f40, 0x50c04f4c, 0x50c050c0, 0x50c050c0, 0x524050cc, 0x52a05243, 0x52a052a0, 0x52c252a1, 0x53005300, 0x53045300, 0x53805380, 0x53815380, 0x53a453a0, 0x54405421, 0x54c05444, 0x54c554c0, 0x55605560, 0x55a05562, 0x578255af, 0x57c257c0, 0x58005800, 0x58015800, 0x58805823, 0x58c05882, 0x590058c2, 0x59415902, 0x5a015965, 0x5a615a22, 0x5b605a87, 0x5b605b60, 0x5b615b60, 0x5b905b80, 0x5dc05d82, 0x5dc55dc0, 0x5e605e60, 0x5e605e60, 0x5e625e60, 0x5ea05ea0, 0x5ee05ea2, 0x5f205ee2, 0x5fa35f24, 0x60076000, 0x60e060e0, 0x60e060e0, 0x60e860e0, 0x61e161e0, 0x62026200, 0x62c16244, 0x636062e4, 0x63666360, 0x64416421, 0x64816461, 0x64a864a0, 0x65a065a0, 0x65a265a0, 0x65e765e0, 0x676066c5, 0x67616760, 0x67806780, 0x67e66783, 0x68c068a1, 0x68c068c0, 0x68c168c0, 0x694068e3, 0x69a06943, 0x6c4a69b5, 0x6d806d80, 0x6dc26d82, 0x6f406e0a, 0x6f406f40, 0x6f406f40, 0x6f406f40, 0x6f846f42, 0x70007000, 0x70237001, 0x71607087, 0x71617160, 0x72c0718a, 0x72c072c0, 0x72c072c0, 0x72c072c0, 0x730472c2, 0x73807380, 0x73a37381, 0x74e07407, 0x74e174e0, 0x75e07507, 0x75e075e0, 0x762075e2, 0x77207628, 0x77207720, 0x77607722, 0x78407767, 0x79337847, 0x7ca27b89, 0x7ce07ce0, 0x7dc07ce7, 0x7dc07dc0, 0x7dc17dc0, 0x7e407de3, 0x7e457e40, 0x7ee17ee0, 0x7f087f00, 0x80008000, 0x80478002, 0x81208120, 0x81208120, 0x81438121, 0x81a081a0, 0x824081a5, 0x82608241, 0x83608268, 0x83628360, 0x848083a7, 0x84818480, 0x84e084a2, 0x854584e3, 0x860085e1, 0x86028600, 0x86408640, 0x86a08643, 0x870086a3, 0x8ac3871e, 0x8b208b20, 0x8c808b2b, 0x8c808c80, 0x8c818c80, 0x8cc38ca1, 0x8ee08d2e, 0x8ee08ee0, 0x8f008ee1, 0x8f008f00, 0x8f008f00, 0x8f208f01, 0x8f2c8f20, 0x90a190a0, 0x90c090c0, 0x90c090c0, 0x90c090c0, 0x928090ce, 0x92809280, 0x92809280, 0x92819280, 0x92a092a0, 0x942092ac, 0x94209420, 0x94209420, 0x95a0942c, 0x960095a3, 0x96009600, 0x96229601, 0x96609660, 0x96649660, 0x96e096e0, 0x96e196e0, 0x97049700, 0x97a09781, 0x982097a4, 0x98259820, 0x98c098c0, 0x990098c2, 0x9ae2990f, 0x9b209b20, 0x9b219b20, 0x9ba09b43, 0x9ba29ba0, 0x9c209be2, 0x9c609c22, 0x9ca19c62, 0x9d629cc5, 0x9dc19da1, 0x9ec09de7, 0x9ec09ec0, 0x9ec19ec0, 0x9ef09ee0, 0xa180a0e5, 0xa180a180, 0xa180a180, 0xa182a180, 0xa1c0a1c0, 0xa200a1c2, 0xa240a202, 0xa280a242, 0xa303a284, 0xa367a360, 0xa440a440, 0xa440a440, 0xa448a440, 0xa541a540, 0xa562a560, 0xa621a5a4, 0xa6c0a644, 0xa6c6a6c0, 0xa7a1a781, 0xa7e1a7c1, 0xa808a800, 0xa900a900, 0xa902a900, 0xa947a940, 0xaac0aa25, 0xaac1aac0, 0xaae0aae0, 0xab43aae3, 0xaba3aba0, 0xac15ac00, 0xafe0aeaa, 0xafe0afe0, 0xafe2afe0, 0xb0a0b024, 0xb0cab0a1, 0xb200b200, 0xb200b200, 0xb200b200, 0xb202b200, 0xb2c0b244, 0xb2c1b2c0, 0xb347b2e3, 0xb420b420, 0xb447b421, 0xb520b520, 0xb522b520, 0xb568b560, 0xb660b660, 0xb662b660, 0xb6a7b6a0, 0xb787b780, 0xbac5b873, 0xbb61bb60, 0xbb88bb80, 0xbc80bc80, 0xbcc7bc82, 0xbda0bda0, 0xbda0bda0, 0xbdc3bda1, 0xbe20be20, 0xbec0be25, 0xbee0bec1, 0xbfe0bee8, 0xbfe2bfe0, 0xc100c027, 0xc101c100, 0xc160c122, 0xc1c3c163, 0xc223c220, 0xc283c280, 0xc340c2e3, 0xc3a0c343, 0xc64ac3b5, 0xc780c780, 0xc780c780, 0xc7c4c782, 0xc841c840, 0xc9a0c86a, 0xc9a0c9a0, 0xc9a2c9a0, 0xca60c9e4, 0xca87ca61, 0xcb60cb60, 0xcb62cb60, 0xcba8cba0, 0xcca0cca0, 0xcca2cca0, 0xcce7cce0, 0xcdc7cdc0, 0xd105ceb3, 0xd1a1d1a0, 0xd1c8d1c0, 0xd2c0d2c0, 0xd305d2c2, 0xd3a1d3a0, 0xd3c8d3c0, 0xd4c0d4c0, 0xd507d4c2, 0xd5e0d5e0, 0xd602d5e1, 0xd643d640, 0xd700d6a3, 0xd760d703, 0xd885d769, 0xd940d921, 0xd941d940, 0xd960d960, 0xda20d966, 0xda25da20, 0xdae0dac1, 0xdae1dae0, 0xdb00db00, 0xdbc0db06, 0xdbc5dbc0, 0xdc80dc61, 0xdc81dc80, 0xdca0dca0, 0xdd60dca6, 0xdd6cdd60, 0xdf80dee5, 0xdf80df80, 0xdf86df80, 0xe040e040, 0xe0e0e045, 0xe0e0e0e0, 0xe0e6e0e0, 0xe1a0e1a0, 0xe240e1a5, 0xe240e240, 0xe246e240, 0xe300e300, 0xe426e309, 0xe5a0e4e6, 0xe5a6e5a0, 0xe660e660, 0xe720e666, 0xe720]) (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0001f, 0xa1609c01, 0x83f7641b, 0xe1e08ef2, 0xc93c9613, 0xf7b93795, 0xe51efc27, 0x7d1ca7e4, 0x147fa623, 0x7ee691f5, 0x7b43e292, 0x2fae68fc, 0x21a7f8ed, 0x9c01036f, 0x76158290, 0x4e1209b0, 0x662ac2d1, 0x1b8dc8d8, 0x4123a1fd, 0x90889476, 0x27521914, 0x49650247, 0x950938a3, 0x2532e127, 0xcc34ac5e, 0x52d1ae95, 0xe7125b37, 0xed1ce44b, 0x73b1a79c, 0x26be77b5, 0xb9f114cf, 0x245b3fa2, 0x91058be8, 0x4c1f0060, 0xac0a04e0, 0x324a4170, 0x4e068a10, 0x1d2ac0e1, 0x2703e568, 0x11256081, 0xd3824684, 0x99ab04a, 0x641435a, 0xa0f804, 0x4a01823, 0x80926404, 0xca30144f, 0x40694a02, 0xe8f80e46, 0xa0412301, 0x74800924, 0x189000, 0x793c0452, 0x154700, 0x40aa02c9, 0x480c2500, 0x36930042, 0x140140a0, 0x1e6a0030, 0x9200e050, 0x783c020, 0x50021270, 0x402a036, 0x6811950, 0x2c13009, 0x82402812, 0x276a005, 0x41a01809, 0xc1502603, 0xc1382d06, 0x60bc2b05, 0x22541892, 0x48665043, 0xaa350d0a, 0x582547a1, 0xddad06cd, 0xb41c4560, 0x144f03a8, 0x400ad1c0, 0x304b8162, 0x13072540, 0x1f03e0f0, 0x1784008c, 0x10893082, 0x2822192a, 0x88a52444, 0x25d0992a, 0x4476a223, 0xcaa06ed6, 0x81ea5002, 0x60903f4b, 0xe1241f00, 0xc0ac1504, 0x10944a43, 0x694e12ca, 0x684e2ac2, 0x45270a05, 0x8429a561, 0xacd38556, 0x5a15dab0, 0x40482cb, 0xa098930, 0x3014014, 0x504f6a0, 0x201200e, 0x2700503c, 0x9850052, 0x15002c2a, 0xe0682a, 0xc1205813, 0x802403, 0x2090586a, 0x60481a02, 0xb06c0a02, 0xb05c1385, 0xe1260f82, 0x45d2542, 0x7ca48bc5, 0x7a302351, 0xc2d58564, 0x56189ad0, 0x658b431c, 0x130c8540, 0x1783e05c, 0x1784008c, 0x1a0930ce, 0x2823492a, 0x8d65246a, 0x25d15d2a, 0x46d6a236, 0xc1f0c4d6, 0xc1884e1b, 0x4f8420a, 0x6170a70e, 0x147c3415, 0xb0e49387, 0xa3421cd2, 0x587569c3, 0xf9ad0f2d, 0x683b0341, 0xf08d0772, 0x5c1e82e0, 0x7c4b83d9, 0x260fad40, 0x4094c200, 0x13871470, 0x10c2b064, 0x28438935, 0x10853883, 0x15a214ab, 0x85d49c43, 0xda30d295, 0x84435e21, 0x89707846, 0x41e0a60f, 0x90883e14, 0x20949101, 0xd0361c5a, 0xe88b26c0, 0x30a69064, 0xac4814e2, 0x28568912, 0x4512d1b1, 0x9669a4ab, 0x2f12f148, 0x4684426e, 0xd108e488, 0x1e11a11e, 0x6a04925c, 0x360d093, 0x441311a, 0x932884c, 0x9a213291, 0x84e14426, 0xc970330b, 0xc279aa0b, 0xf2984635, 0xe1421709, 0xf240288a, 0x70904b84, 0x909e0681, 0xb8529442, 0x4cd705f4, 0x4427ca21, 0x1c04c53b, 0x931520d8, 0x55936134, 0x8d4ad468, 0x2c51b160, 0x47a5923a, 0x118d3475, 0xb56291a7, 0x8b46b459, 0xe2d16d15, 0x8551282d, 0x84a08d49, 0x62391e15, 0xf4945724, 0xa11e8f0a, 0x61342a81, 0xd0784685, 0x4da616a8, 0xb8572342, 0x5e9109c6, 0x442e4221, 0x8c4a05d1, 0xa214c960, 0x469402ed, 0x8c08e260, 0x29d1c11e, 0x27822064, 0x17c510bd, 0x15c2fcaa, 0x6a4c860, 0x8ae182d9, 0xc0e82630, 0xc498c40b, 0x231caf09, 0x94aa6525, 0xe99a9707, 0x7a5e3392, 0x44d26a06, 0x51a91a6d, 0xbc5a3593, 0x7b174d56, 0x5035a2f1, 0xc64a0629, 0x28190540, 0x6285c325, 0x970c82b8, 0x32da80f8, 0x4a06635c, 0x1a2970d0, 0x92607813, 0xc60b827, 0xd2819257, 0x6825c32, 0x2970cc4a, 0xc24dae1a, 0x92d86c06, 0xc182940d, 0xd36c3592, 0xb0db8c06, 0x7c1b1b91, 0x746f1360, 0x28508862, 0x5537ca71, 0xe12ac6b1, 0x1a0a08d8, 0x3e25c381, 0x190936a0, 0x1ad3208a, 0x6d86b364, 0x184550e3, 0x1543942a, 0xe14a873, 0x2e1c69a, 0x7495c3a, 0xa9008747, 0xc3a92812, 0x848875a5, 0x60400d07, 0x89340942, 0xd0562982, 0xd200e48, 0x9076a442, 0xea930ee4, 0x34259280, 0x52468108, 0x320440d0, 0x29934098, 0x8d0572c8, 0x3c1300e6, 0x4d03ca64, 0x1e29b086, 0x23408c1a, 0xf30a82a, 0x11c1e855, 0x7aa5422, 0x8930f74b, 0x43d9a00f, 0xa2887c84, 0x41f6910f, 0xba503f12, 0xfd6884, 0x64a01305, 0x8049b402, 0x701309a4, 0x4c3fc360, 0x2d8319, 0x3016c931, 0x8126c405, 0x131036d8, 0x19126072, 0xb81b84c, 0xc45303a, 0x240194ae, 0xb44984a, 0x82a16e97, 0x8395441, 0x9509b48, 0xc4292c21, 0x202c84a4, 0xb2181380, 0x49254742, 0xdc6e26a9, 0xf89ea764, 0x8ea393f4, 0x9c53d482, 0x5f548aba, 0x5b49caa9, 0xa12ca959, 0xbe3435ad, 0xd2d7f68e, 0x61da7304, 0x6a6cbb4f, 0xb44d599b, 0x35a6d9ab, 0xdc16b6de, 0xa29b86d7, 0x6e645771, 0x717dd28b, 0x54340aba, 0x5a1882, 0xea220d51, 0x91360701, 0x591329c8, 0x5920a285, 0xac8ba494, 0x32d69186, 0x5a46a2b2, 0x50788e4, 0x2021c8e0, 0x8aa5c43d, 0x551b4a0, 0x10812a3c, 0xaa9002d, 0x2421741d, 0x1464889f, 0x5252bc92, 0xd24a4c90, 0x29435149, 0xc151196b, 0xc47d2800, 0x302891a5, 0x72540f80, 0xf0564342, 0x392b25c8, 0xbcab2585, 0x9c98a424, 0x66959324, 0x424d52d2, 0x3769c9b3, 0xad270d59, 0x283c4e9, 0x5012d270, 0x182a25c, 0x2898150, 0x25c53009, 0x8140280a, 0x1346a005, 0x40a01805, 0x80701403, 0xe0510f09, 0x400a01, 0x10289cb5, 0x60240501, 0x813c4f02, 0x393d4983, 0x802b2201, 0x8c381264, 0x805793f2, 0x4e505212, 0x434aca12, 0xa7288969, 0xa3356515, 0x51077298, 0x1dc9a0f6, 0x283d95c, 0x2564d013, 0x85c1c0a2, 0x13f278a4, 0xda029497, 0x8a635052, 0xe4d14d6b, 0xc0500a0e, 0xc2480e04, 0x60b84d12, 0xb404dd2, 0x214f688a, 0xd5a62a0d, 0x28a8b501, 0x5a4d0150, 0x340580a2, 0x17028971, 0x9203a190, 0x341344bc, 0xd81384c8, 0x1e5b22a6, 0x6d8a2368, 0x3005154, 0x544c09a, 0x140278ab, 0x1aa2ae95, 0x8ad35856, 0x2d407b2b, 0x60800b2b, 0x309cae03, 0x2a441591, 0x292d1c89, 0xf55d26aa, 0x7920a6e4, 0xacafa495, 0xc2d69606, 0x5a58a2b2, 0x634a0b24, 0x1f044059, 0x92046450, 0x495660bc, 0x518968e6, 0x2ba9c155, 0xad090567, 0x3515a524, 0x9616b2b5, 0x9284805, 0xaa092d5b, 0x65153126, 0xd544a6a9, 0x149cb6a4, 0xd2e49597, 0xb4525d52, 0x117a8bcb, 0xbca22dc1, 0x68b83445, 0xe6570772, 0x445d1a82, 0x78288bb8, 0xa22e8911, 0xbda445e5, 0xd71160b8, 0x5f62a2bc, 0x498b6c5c, 0x3001717e, 0xb406052e, 0x1716b8be, 0xc9222e17, 0x8c224c60, 0xb1715f6b, 0x4618a230, 0x502cbf24, 0x2b100d82, 0x51344c89, 0xd98d26ac, 0x3c9d31c4, 0x6c3a93d6, 0xdad35914, 0x56611a72, 0x936b4c93, 0x2d32b159, 0xc482865a, 0xd196e498, 0x631a5316, 0x68b7a4c, 0xee4d189, 0x1286411a, 0x170478c8, 0x1a63284d, 0x8c59345d, 0x85117b6b, 0x46602231, 0xa488cc94, 0xc2dad419, 0x7240615a, 0x216f480b, 0xc11830c9, 0x48930645, 0x3a9319c2, 0x5c6792a3, 0x686c8cfa, 0x2e341191, 0x13016685, 0x495a30bc, 0x698a9266, 0x2b83c955, 0x356575aa, 0xa5e6b0af, 0x5b16a0d7, 0xda9364d4, 0xcc9b596c, 0xb175b46b, 0x6d62f33, 0x54a0d205, 0xe348171a, 0x3a5c1eca, 0x71a86a0d, 0xb528352d, 0xa0d725c6, 0x60941a72, 0x2509c0b3, 0xa50b89a1, 0xae350541, 0xd825c6b4, 0x571a92a0, 0x5d1ae35c, 0x2d8db86c, 0x3729b1b8, 0xb58681a8, 0x1ba8c0da, 0xb3771b, 0xade9250a, 0xa4d54425, 0xe5d52126, 0x54aadf24, 0xa380959b, 0xd95c6fc9, 0x91746a03, 0xa5b224e1, 0xd8dac645, 0x42951c28, 0x547102a3, 0xc06a8e2a, 0x22384da1, 0xe414471c, 0xd11c9488, 0x72da4394, 0x480bb350, 0x2f090177, 0x3405e520, 0x11a098ba, 0x8b639a1b, 0x8b124c73, 0xad31cf4d, 0xc741b032, 0xb098e8b6, 0x62c6d311, 0xe05c4642, 0x71614988, 0xd5a02c89, 0xb8c9b4c5, 0xa8151966, 0x407552a3, 0xd66a8bd3, 0xa63b0d61, 0xed12775c, 0x935e129a, 0x76c1e3c6, 0x4b8ee15c, 0x3bcd01dd, 0x35c77da8, 0x76498f0, 0x930ec0d, 0xaf123577, 0xa495e047, 0xd7909abb, 0x902cf013, 0x3a180982, 0x59357989, 0xf5f326ef, 0xd09f9504, 0xaefc14f7, 0xfa8d5f92, 0x3d8151bb, 0x647ec3a, 0x2bc1493e, 0x7b5682d, 0xd6a136af, 0x865adc2a, 0x8b50dc56, 0x540521d, 0x83443412, 0x4d29818, 0xda026493, 0xf434479, 0xad31e969, 0x47a9a80e, 0xe0681581, 0xa0580510, 0x882643c1, 0x39ec27c8, 0xb4ab1565, 0x9af42457, 0xded59ee4, 0x567c1ad3, 0xf28b4f8c, 0x9e05a051, 0xfa8342ac, 0x8d0ab288, 0x7ddae3ec, 0x2847244, 0x3ea0d02e, 0x8147b0a2, 0x1fa0d817, 0xdb03da4d, 0xf8b647e, 0x8db0b46d, 0x60c00a3f, 0x828a1a81, 0xf3fc535e, 0x8a4e7fd1, 0x5a004acc, 0x9ad402d, 0xb501c568, 0x24092048, 0x346451e2, 0x8269038, 0xae322912, 0xb8344825, 0xd113048, 0x7fd2240e, 0xd88a024, 0x4008d20c, 0xb64835b0, 0x1936d101, 0x41241cdb, 0xc1b01645, 0x25551804, 0x5840aebe, 0x14bb01a5, 0xc42517a1, 0xa458849a, 0x983702d0, 0x589aa320, 0x6a5a13d8, 0x268f6174, 0x55861a6b, 0x1a6b9093, 0xb425192, 0x8d0260e0, 0x4f5ef26a, 0x8051a96c, 0x6bacaa3d, 0x7405a1c, 0x14547013, 0x4b729af8, 0x926c0491, 0xd0a45565, 0xa0983b02, 0xf87c93a3, 0x928f1193, 0xb9865562, 0x815d8b0a, 0xfe332bf1, 0xe923c688, 0xaed12558, 0x829763d4, 0x519112fc, 0x486a722b, 0xadc2ad66, 0x1e014925, 0xd11e048, 0x138b2084, 0x6c099a64, 0xf2d9220, 0x36c885b4, 0x3d02911, 0x80a23e0d, 0x9120340f, 0xcd82252d, 0x889db244, 0x86d85a36, 0xa07e0522, 0x506c1000, 0xb22b2b91, 0x1cae4541, 0xc116a6c3, 0x5f1b22e6, 0x26324ae4, 0x2527c908, 0xab18e51a, 0x18a458ac, 0xd062249b, 0x8c9a4c4c, 0x2c820814, 0x244090c7, 0x26c8d41a, 0x2376c11b, 0xdb4470d9, 0x91cb6c64, 0x80912304, 0xc8ec3624, 0xb0d91e25, 0xe47c5b23, 0xfb606bd2, 0x72408d91, 0x180b3609, 0x9b211451, 0x6c8fa222, 0x566bd234, 0x376831e2, 0x12486d26, 0xd7a64494, 0x984702c, 0x9189aa50, 0x46b1313d, 0xc6e8f647, 0x468861a6, 0x24a6a90c, 0x93c3118, 0xb2994593, 0xa0f25548, 0x4938aa49, 0x6a927a5, 0x24a4d625, 0xd05c1e92, 0x9a516a03, 0x412ac9c4, 0x4b2a25d9, 0xa05564f2, 0x15958aec, 0x2904a240, 0x1b8dc0d5, 0x2d83d960, 0x11e6207f, 0x79827bb4, 0xbf0f857, 0x4c653a4c, 0xa4e9c0ab, 0xa834ad3c, 0x9a1d12d0, 0x74eb47a6, 0xad3aa069, 0x3ad5a7d4, 0x6ad5cb5, 0xd5a8d5ec, 0xfb5bb69a, 0x4ee16bf6, 0xaa2bdc91, 0xbf7845bb, 0xde0f2f18, 0x4c964a60, 0x6f06d2d2, 0x2f3b6118, 0x2e14e934, 0x93a5d2ad, 0x97d2b4bc, 0x69cf3b42, 0x4c2d5a60, 0x34885ad, 0x7a0b83b, 0x81209205, 0xa378444a, 0x80952c02, 0x5970168b, 0xd07b3203, 0x74ca4d84, 0x3956998a, 0x26694833, 0xadab4d49, 0xad3635a9, 0xdf16a6d8, 0x509a12e4, 0x2f02b372, 0x168d0095, 0x27055974, 0x4fa710ba, 0x9d0a34e4, 0x4833a95e, 0xcee92676, 0x3599e1a8, 0x6734b936, 0x8128a205, 0xb2f02d1c, 0x40f67a06, 0xe9ec9b26, 0x22ad3314, 0x4cf89067, 0xf3569f52, 0x5a7f6b53, 0xa2d5011, 0x2b40a50a, 0xe6094530, 0x5597c168, 0x840ba998, 0xa34ce4fa, 0x4295e9d0, 0x92686483, 0xa21a8d0e, 0x2b3fb59, 0xd1409455, 0x3579c16, 0x5de08a9b, 0xd26bd413, 0xd47a4ea2, 0x696a904a, 0xea522952, 0xc0894c45, 0x251a5128, 0xb034a39a, 0x42910b83, 0x5422524d, 0x894b144a, 0x2ed12924, 0x5ca65225, 0x7c6b9349, 0x2e537152, 0x4e24ca2e, 0x9729e2b9, 0xa6da053e, 0x4947b5c, 0x4d4572a1, 0xb5ca8926, 0x2a38b93e, 0x12254811, 0xa2b015a7, 0xc0d13704, 0x6aa41ad4, 0xb0755503, 0xb0ea0f6a, 0x7a36ab89, 0x3a8b69b5, 0xc1ab544d, 0xad58b5aa, 0x6916ab38, 0x4aa9da35, 0x8c499543, 0x9a0ec0d2, 0x56a34ab0, 0x932ac051, 0xab41451a, 0x694723c, 0x524d32b2, 0xb5ca9c1a, 0x2a80894c, 0xca256c11, 0x15c244ad, 0x6d628b6a, 0x8a312054, 0xd4815224, 0x251c8c28, 0xb164ae81, 0x52bb4993, 0xf52e5789, 0xc943364a, 0x7e972be8, 0x2515c0ad, 0xc10a49c0, 0x2e0f2156, 0x6385db18, 0x57ac80bd, 0xb352f596, 0x6a367b50, 0xda2d4ad0, 0x35eac5ac, 0xabb8bb69, 0x82e5a717, 0x96115c1e, 0x8d42c34b, 0xb15ae58, 0xa4b964a5, 0x8584142c, 0x1850b312, 0x56ce4a16, 0xe4128b00, 0xb9620504, 0x98572c90, 0x50b392e5, 0xca0b9628, 0x36524d72, 0x6b16cb54, 0xd42d74d9, 0xb4dac57c, 0x8d96c460, 0x8b2056d9, 0x82db6c12, 0x93a06b10, 0x12752690, 0xd69a55b7, 0xa0d2de4a, 0x1e82e5b, 0x72c94935, 0x250ed927, 0x46cb4e3, 0x52bf4a97, 0x8d2a5c45, 0xd16f354b, 0xca112e06, 0x44b98a25, 0xe868973a, 0xa85d2d22, 0x4aa40a51, 0x90296481, 0xa49a052e, 0x2997586c, 0x5d85b26d, 0xa6ca0126, 0x2b369976, 0xdb65dcd8, 0x93714cbb, 0x85328169, 0xc9bcae4d, 0x24b93fa4, 0x6526d028, 0xa35cac5a, 0x52f22a95, 0x61a05e69, 0xb17a354a, 0xea132f66, 0x4d52013d, 0xfa49b7c0, 0x22a9209a, 0xa6a4dbe5, 0xd54a04a, 0x5341edf6, 0x4e2d015, 0xdfa0d54e, 0x3dc081b, 0xf0307e54, 0xc2bbf013, 0xb3192688, 0xc8df0646, 0xfa951ee1, 0x349f87a3, 0xb62895f1, 0xe357c61a, 0x6f1e6b58, 0x922b644d, 0x7d9345ac, 0xea138a90, 0x268902b3, 0x4f46b321, 0xab5fc8f5, 0x7fb5a89d, 0x16b008ad, 0x16c0a603, 0x885483c, 0x3d84d0a9, 0xb5cc111a, 0x48d08982, 0xc228c005, 0xd8384d53, 0xe93b0847, 0x6c252b55, 0xb6b58535, 0xd61915b0, 0x2924c362, 0xd2af4793, 0x449a6200, 0xb957a44c, 0x1cd13126, 0x34998925, 0x8489889, 0xb64ce493, 0x84a34c54, 0xd93166c1, 0xac5b4618, 0x2498bb6c, 0x8c205668, 0x85d89c2a, 0x66b24d8c, 0x92ee1895, 0x18dc5ec6, 0xb1631b6b, 0x51880ae3, 0x407b8f83, 0xacd8498b, 0x8a3dc811, 0x572169b5, 0x8dae636d, 0x2b8dc64c, 0xd4630, 0x262d81ee, 0xa46b369, 0xaed668f7, 0x32815c95, 0x1370108a, 0x9bc9316e, 0x49b85a45, 0xe3b156b4, 0x271980a, 0xdf907ea9, 0xc2ac5211, 0xb9405730, 0xe17f2c0b, 0xf9c09365, 0x648f9823, 0xbd809573, 0xea5dce52, 0x47404bf9, 0x11a9e82d, 0xb78f359d, 0x88173456, 0x6c8acb61, 0x2a6c194a, 0x2e6571b3, 0xfd03e318, 0x15a2a08c, 0x9c493188, 0x4bb96a55, 0xbf6d4554, 0x814cb9ac, 0xc40c833, 0x49a4e449, 0x19926ccc, 0x8d93336c, 0xcac5b466, 0x32499ab6, 0x64e84927, 0xc25ccdcb, 0xb33a0d99, 0x352e66e5, 0xd99db60b, 0x9c9733c8, 0x451b00ad, 0x5409b9f0, 0x236648f9, 0x9c256b35, 0xd2733683, 0x9d49267e, 0x2b66a64, 0xe840d46d, 0x1267ec1e, 0x74346b3c, 0x5a6e668f, 0x990c68c8, 0x3183466a, 0x555413e4, 0xa48ba404, 0x2aac09b4, 0x4a4d5612, 0x555704ba, 0x2c2eab01, 0x9a73817d, 0x9e5374d0, 0x453a00b6, 0xeb29ba71, 0x229d2054, 0x7584dd40, 0x94ec02e, 0xd481aab6, 0x7bab837, 0xeb00fd87, 0x5782827, 0x67924b1a, 0x9beb64d, 0xf5293dd8, 0x653f6127, 0x6cc0abe2, 0x86afb235, 0xded4d6b6, 0x8456db9a, 0xfb728b5b, 0x1c273100, 0x4b1a8568, 0xda4d67a2, 0x56d4c9e9, 0x546b51c3, 0x2d6ab15b, 0xae024d5a, 0x11188078, 0xd649a310, 0x6b8ffa34, 0xadc1135a, 0x83557412, 0xb5c07a76, 0x4a755c4f, 0xd98956c4, 0xad6b346a, 0xad7a2b6b, 0xb249afc5, 0xa55c4f27, 0x7144d881, 0x73084695, 0x34a26c6d, 0xaab0025a, 0xca176380, 0x559f892e, 0x662bb9a1, 0xac6cf17b, 0xb4c58d9d, 0xd56104b, 0x64c1eed6, 0x26b3f925, 0xd624f76c, 0xb55db5a6, 0x36f6b9b3, 0x812ecf19, 0xbaa83558, 0x4959507, 0xdd789ad0, 0x16bb5993, 0x2ac80977, 0xb04dd582, 0x168224ac, 0xd0a6ebe5, 0x2fb4c55a, 0xca094ef0, 0x4782c1fa, 0xa20ab1d0, 0x2eee815d, 0xbd85fde0, 0x4fe8324b, 0xcd8a3e28, 0x2af60155, 0xf005777c, 0x351e0caf, 0x7876a7c2, 0x1aded4d6, 0x8d185ce2, 0x89b3752d, 0xcdd9b047, 0x50b9bbc6, 0x34180f9a, 0x18568ec2, 0x568424ad, 0xc4aeef25, 0xb306b513, 0xcc0937a6, 0x6c68c322, 0xcb2b9be8, 0xb06709b2, 0xbfc6cdf9, 0x96cc2b9, 0xe042aace, 0x27c7885d, 0x66e51b15, 0x351b2cab, 0x3826b38b, 0xcb250a49, 0xab5025b2, 0xa0f78506, 0x5a2092c1, 0x627bc313, 0x46dad371, 0x4b54db63, 0x5f6d8c1c, 0x2c229e40, 0x2dc6945e, 0xea514f30, 0x15e30a69, 0xf508a7a0, 0xbf1c134, 0xe30273e0, 0xd790068, 0xb9093f2e, 0x26bcd134, 0xf488d3a1, 0x817ead1a, 0xf9104f72, 0x93f260b, 0x1cb12fe5, 0xad039268, 0x63e40b72, 0xb26ae382, 0xaf304f4f, 0xca3d7291, 0x9dc802fc, 0x7417f360, 0x5fcf127e, 0x38d03a02, 0x15e7da07, 0xfb06a7d0, 0x937440f4, 0x74235b98, 0x5fa347b, 0xe94139fa, 0x24fd382f, 0x7544bfa8, 0xb40e99a0, 0x5c904bd4, 0x1eb940d, 0xb73925eb, 0xa4f6e826, 0x73f80bf5, 0xb07ae602, 0xef5e1721, 0x5127ed02, 0x732427b7, 0xf0aef6e5, 0xb9b823de, 0x88977bf4, 0x47bac0bf, 0xb109fd80, 0xa7f6451f, 0x7f816ecc, 0x555cd04c, 0x408aef6a, 0x4bbdb255, 0xb9c05dd1, 0x84fee023, 0xfba28fdc, 0xaf7653, 0xbde85540, 0x8499020b, 0xdef92add, 0x302f77a5, 0x7f8011d0, 0x1147f042, 0x97c329fe, 0x142ab9e0, 0x4ae885df, 0x8c556ed2, 0x17bbcaef, 0xd204e820, 0x26c2a0f5, 0x78127874, 0x5371e27b, 0xda91ee4c, 0x2fb924d, 0xba609d05, 0x927f2422, 0x7cc28b78, 0x80b79e91, 0xaea02641, 0x45350828, 0xd75922f9, 0x702be5a4, 0x6a101150, 0x9126f342, 0x36f448b7, 0x5412f9c9, 0x9aeb0457, 0xe6497d00, 0x4dbd0a2d, 0x1e89]) 16 5 11 10 6
set_option maxHeartbeats 0 in
theorem rc_269 : dagCheckRootsF m_269 g_269 bds_269 (dagRefF 978 (dagTraceF m_269 s_269 8 f_269) l_269 0) s_269 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_269_0 : treeBlockF 0 16 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_269_1 : treeBlockF 16 32 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_269_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_269_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_2 : treeBlockF 32 48 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_1 (fun _ h1 h2 => treeBlockF_at nb_269_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_3 : treeBlockF 48 64 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_2 (fun _ h1 h2 => treeBlockF_at nb_269_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_4 : treeBlockF 64 80 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_3 (fun _ h1 h2 => treeBlockF_at nb_269_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_5 : treeBlockF 80 96 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_4 (fun _ h1 h2 => treeBlockF_at nb_269_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_6 : treeBlockF 96 112 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_5 (fun _ h1 h2 => treeBlockF_at nb_269_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_7 : treeBlockF 112 128 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_6 (fun _ h1 h2 => treeBlockF_at nb_269_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_8 : treeBlockF 128 144 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_7 (fun _ h1 h2 => treeBlockF_at nb_269_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_9 : treeBlockF 144 160 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_8 (fun _ h1 h2 => treeBlockF_at nb_269_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_10 : treeBlockF 160 176 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_9 (fun _ h1 h2 => treeBlockF_at nb_269_10 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_11 : treeBlockF 176 192 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_10 (fun _ h1 h2 => treeBlockF_at nb_269_11 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_12 : treeBlockF 192 208 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_11 (fun _ h1 h2 => treeBlockF_at nb_269_12 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_13 : treeBlockF 208 224 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_12 (fun _ h1 h2 => treeBlockF_at nb_269_13 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_14 : treeBlockF 224 240 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_13 (fun _ h1 h2 => treeBlockF_at nb_269_14 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_15 : treeBlockF 240 256 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_14 (fun _ h1 h2 => treeBlockF_at nb_269_15 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_16 : treeBlockF 256 272 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_15 (fun _ h1 h2 => treeBlockF_at nb_269_16 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_17 : treeBlockF 272 288 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_16 (fun _ h1 h2 => treeBlockF_at nb_269_17 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_18 : treeBlockF 288 304 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_17 (fun _ h1 h2 => treeBlockF_at nb_269_18 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_19 : treeBlockF 304 320 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_18 (fun _ h1 h2 => treeBlockF_at nb_269_19 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_20 : treeBlockF 320 336 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_19 (fun _ h1 h2 => treeBlockF_at nb_269_20 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_21 : treeBlockF 336 352 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_20 (fun _ h1 h2 => treeBlockF_at nb_269_21 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_22 : treeBlockF 352 368 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_21 (fun _ h1 h2 => treeBlockF_at nb_269_22 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_23 : treeBlockF 368 384 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_22 (fun _ h1 h2 => treeBlockF_at nb_269_23 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_24 : treeBlockF 384 400 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_23 (fun _ h1 h2 => treeBlockF_at nb_269_24 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_25 : treeBlockF 400 416 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_24 (fun _ h1 h2 => treeBlockF_at nb_269_25 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_26 : treeBlockF 416 432 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_25 (fun _ h1 h2 => treeBlockF_at nb_269_26 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_27 : treeBlockF 432 448 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_26 (fun _ h1 h2 => treeBlockF_at nb_269_27 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_28 : treeBlockF 448 464 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_27 (fun _ h1 h2 => treeBlockF_at nb_269_28 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_29 : treeBlockF 464 480 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_28 (fun _ h1 h2 => treeBlockF_at nb_269_29 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_30 : treeBlockF 480 496 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_30 : ∀ k, 0 ≤ k → k < 496 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_29 (fun _ h1 h2 => treeBlockF_at nb_269_30 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_31 : treeBlockF 496 512 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_31 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_30 (fun _ h1 h2 => treeBlockF_at nb_269_31 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_32 : treeBlockF 512 528 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_32 : ∀ k, 0 ≤ k → k < 528 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_31 (fun _ h1 h2 => treeBlockF_at nb_269_32 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_33 : treeBlockF 528 544 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_33 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_32 (fun _ h1 h2 => treeBlockF_at nb_269_33 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_34 : treeBlockF 544 560 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_34 : ∀ k, 0 ≤ k → k < 560 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_33 (fun _ h1 h2 => treeBlockF_at nb_269_34 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_35 : treeBlockF 560 576 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_35 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_34 (fun _ h1 h2 => treeBlockF_at nb_269_35 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_36 : treeBlockF 576 592 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_36 : ∀ k, 0 ≤ k → k < 592 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_35 (fun _ h1 h2 => treeBlockF_at nb_269_36 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_37 : treeBlockF 592 608 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_37 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_36 (fun _ h1 h2 => treeBlockF_at nb_269_37 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_38 : treeBlockF 608 624 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_38 : ∀ k, 0 ≤ k → k < 624 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_37 (fun _ h1 h2 => treeBlockF_at nb_269_38 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_39 : treeBlockF 624 640 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_39 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_38 (fun _ h1 h2 => treeBlockF_at nb_269_39 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_40 : treeBlockF 640 656 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_40 : ∀ k, 0 ≤ k → k < 656 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_39 (fun _ h1 h2 => treeBlockF_at nb_269_40 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_41 : treeBlockF 656 672 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_41 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_40 (fun _ h1 h2 => treeBlockF_at nb_269_41 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_42 : treeBlockF 672 688 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_42 : ∀ k, 0 ≤ k → k < 688 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_41 (fun _ h1 h2 => treeBlockF_at nb_269_42 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_43 : treeBlockF 688 704 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_43 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_42 (fun _ h1 h2 => treeBlockF_at nb_269_43 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_44 : treeBlockF 704 720 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_44 : ∀ k, 0 ≤ k → k < 720 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_43 (fun _ h1 h2 => treeBlockF_at nb_269_44 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_45 : treeBlockF 720 736 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_45 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_44 (fun _ h1 h2 => treeBlockF_at nb_269_45 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_46 : treeBlockF 736 752 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_46 : ∀ k, 0 ≤ k → k < 752 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_45 (fun _ h1 h2 => treeBlockF_at nb_269_46 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_47 : treeBlockF 752 768 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_47 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_46 (fun _ h1 h2 => treeBlockF_at nb_269_47 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_48 : treeBlockF 768 784 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_48 : ∀ k, 0 ≤ k → k < 784 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_47 (fun _ h1 h2 => treeBlockF_at nb_269_48 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_49 : treeBlockF 784 800 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_49 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_48 (fun _ h1 h2 => treeBlockF_at nb_269_49 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_50 : treeBlockF 800 816 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_50 : ∀ k, 0 ≤ k → k < 816 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_49 (fun _ h1 h2 => treeBlockF_at nb_269_50 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_51 : treeBlockF 816 832 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_51 : ∀ k, 0 ≤ k → k < 832 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_50 (fun _ h1 h2 => treeBlockF_at nb_269_51 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_52 : treeBlockF 832 848 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_52 : ∀ k, 0 ≤ k → k < 848 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_51 (fun _ h1 h2 => treeBlockF_at nb_269_52 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_53 : treeBlockF 848 864 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_53 : ∀ k, 0 ≤ k → k < 864 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_52 (fun _ h1 h2 => treeBlockF_at nb_269_53 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_54 : treeBlockF 864 880 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_54 : ∀ k, 0 ≤ k → k < 880 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_53 (fun _ h1 h2 => treeBlockF_at nb_269_54 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_55 : treeBlockF 880 896 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_55 : ∀ k, 0 ≤ k → k < 896 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_54 (fun _ h1 h2 => treeBlockF_at nb_269_55 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_56 : treeBlockF 896 912 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_56 : ∀ k, 0 ≤ k → k < 912 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_55 (fun _ h1 h2 => treeBlockF_at nb_269_56 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_57 : treeBlockF 912 928 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_57 : ∀ k, 0 ≤ k → k < 928 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_56 (fun _ h1 h2 => treeBlockF_at nb_269_57 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_58 : treeBlockF 928 944 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_58 : ∀ k, 0 ≤ k → k < 944 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_57 (fun _ h1 h2 => treeBlockF_at nb_269_58 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_59 : treeBlockF 944 960 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_59 : ∀ k, 0 ≤ k → k < 960 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_58 (fun _ h1 h2 => treeBlockF_at nb_269_59 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_60 : treeBlockF 960 976 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_60 : ∀ k, 0 ≤ k → k < 976 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_59 (fun _ h1 h2 => treeBlockF_at nb_269_60 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_269_61 : treeBlockF 976 978 (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) = true := by decide +kernel
theorem nj_269_61 : ∀ k, 0 ≤ k → k < 978 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := block_join nj_269_60 (fun _ h1 h2 => treeBlockF_at nb_269_61 h1 h2)
theorem nc_269 : ∀ k, 0 ≤ k → k < 978 → (dagCheckNodeF m_269 g_269 bds_269 978 (dagTraceF m_269 s_269 8 f_269) l_269) k = true := nj_269_61
theorem lb_269 : LowerBin m_269 s_269 g_269 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_269 sub_269 gl_269 rc_269 nc_269

def m_270 : Nat := 0xffffffffffffffff
def s_270 : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def g_270 : Nat := 0x1557577717775fff
def bds_270 : List (Nat × List Nat × Nat × Nat) := [(m_269, s_269, 9, g_269)]
theorem kn_270 : KnownBin bds_270 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_269

theorem sub_270 : ∀ b ∈ bds_270, m_270 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_270 : ∀ b ∈ bds_270, canon b.1 g_270 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_270 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_270 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_270 : dagCheckRootsF m_270 g_270 bds_270 (dagRefF 0 (dagTraceF m_270 s_270 9 f_270) l_270 0) s_270 9 = true := by decide +kernel
theorem nc_270 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_270 g_270 bds_270 0 (dagTraceF m_270 s_270 9 f_270) l_270) k = true := by omega
theorem lb_270 : LowerBin m_270 s_270 g_270 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_270 sub_270 gl_270 rc_270 nc_270

theorem root_lb : LowerBin fullMask rootStock (canon fullMask 16908950106932813824) 10 := by
  exact lb_270

def wg : List Gate := [⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [15, 9]⟩]
def witness : Circuit := ⟨wg, 16⟩
theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = Nat.testBit 16908950106932813824 (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by decide +kernel
theorem root_for_witness : LowerBin fullMask rootStock (canon fullMask 16908950106932813824) (11 - 1) := by
  intro vs hb hv
  have h := root_lb vs hb hv
  omega
end PEqualNP.Outside.L_meta_93451
theorem PEqualNP.Outside.L_meta_93451 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936921736 * 2 ^ 32 + 3901267968) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936921736 * 2 ^ 32 + 3901267968) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_93451.table2_from_lowerBin 16908950106932813824 11 PEqualNP.Outside.L_meta_93451.root_for_witness PEqualNP.Outside.L_meta_93451.wg 16 rfl PEqualNP.Outside.L_meta_93451.witness_mono PEqualNP.Outside.L_meta_93451.witness_eval
