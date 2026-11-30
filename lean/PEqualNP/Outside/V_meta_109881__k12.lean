import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109881__k12

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 2 ^ 128 - 1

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

theorem fullMask_eq : fullMask = 2 ^ 128 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 128) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 128) :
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
  [(List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00, 0xff00ff00, 0xff00ff00]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000, 0xffff0000, 0xffff0000]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff, 0x0, 0xffffffff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff, 0xffffffff])]

def rootStock : List Nat :=
  [(List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff]), 0xffffffffffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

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

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 128) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

set_option maxHeartbeats 0 in
theorem rawVars_ofFn (x : Fin 7 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) := by
  revert x
  decide +kernel

set_option maxHeartbeats 0 in
theorem sum_bits_7 (n : Nat) (hn : n < 128) :
    (∑ i : Fin 7, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  revert n
  decide +kernel

abbrev BoolImp (a b : Bool) : Prop := a = true → b = true

theorem related_get {a b : List Bool} (h : List.Forall₂ BoolImp a b) (i : Nat) :
    BoolImp (a.getD i false) (b.getD i false) := by
  induction h generalizing i with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

theorem related_reads {a b : List Bool} (h : List.Forall₂ BoolImp a b) (is : List Nat) :
    List.Forall₂ BoolImp (is.map fun i => a.getD i false) (is.map fun i => b.getD i false) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact .cons (related_get h i) ih

theorem related_all {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.all id) (b.all id) := by
  induction h with
  | nil => intro h; rfl
  | cons hab h ih =>
    intro hz
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hz ⊢
    exact ⟨hab hz.1, ih hz.2⟩

theorem related_any {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.any id) (b.any id) := by
  induction h with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    intro hz
    simp only [List.any_cons, id_eq, Bool.or_eq_true] at hz ⊢
    exact hz.elim (fun hx => Or.inl (hab hx)) (fun hx => Or.inr (ih hx))

theorem related_append {a b c d : List Bool}
    (h : List.Forall₂ BoolImp a b) (k : List.Forall₂ BoolImp c d) :
    List.Forall₂ BoolImp (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons hab h ih => exact .cons hab ih

def monoStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem related_step {a b : List Bool} {g : Gate}
    (hg : g.op = .and ∨ g.op = .or) (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (monoStep a g) (monoStep b g) := by
  have hr := related_reads h g.inputs
  apply related_append h
  apply List.Forall₂.cons _ List.Forall₂.nil
  rcases hg with hg | hg
  · simpa [hg, GateOp.eval] using related_all hr
  · simpa [hg, GateOp.eval] using related_any hr

theorem related_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (gs.foldl monoStep a) (gs.foldl monoStep b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (fun g hmem => hg g (List.mem_cons_of_mem _ hmem))
      (related_step (hg g List.mem_cons_self) h)

theorem necessary_not (C : Circuit) (hfan : FanInTwo C)
    (hzero : C.eval (List.ofFn (fun _ : Fin 7 => false)) = true)
    (hone : C.eval (List.ofFn (fun _ : Fin 7 => true)) = false) :
    ∃ g ∈ C.gates, g.op = GateOp.not := by
  classical
  by_contra hn
  have hm : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have hop := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with ha | ho | hnot
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hn ⟨g, hg, hnot⟩).elim
  have hi : List.Forall₂ BoolImp (List.ofFn (fun _ : Fin 7 => false))
      (List.ofFn (fun _ : Fin 7 => true)) := by decide +kernel
  have hr := related_get (related_fold C.gates hm hi) C.output
  change BoolImp (C.eval (List.ofFn (fun _ : Fin 7 => false)))
    (C.eval (List.ofFn (fun _ : Fin 7 => true))) at hr
  have ht := hr hzero
  rw [hone] at ht
  cases ht

theorem size_from_lowerBin_plain (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k) :
    ∀ s : Nat, HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      Nat.testBit target (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) s → k ≤ s := by
  intro s ⟨C, hfan, hsize, hC⟩
  have hshort : binaryCost C.gates ≤ C.gates.length := by
    unfold binaryCost
    exact List.length_filter_le ..
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 128
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin 7 → Bool := fun i => k.testBit i.val
      have hxidx : (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_7 k hk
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
  omega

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


def targetTable : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0000000, 0xff00c000, 0xfaeac0c0, 0xffffffff])
def m_229 : Nat := 0x4400440044004400
def s_229 : List Nat := [0x400040004000400, 0x440000004400, 0x44004400]
def g_229 : Nat := 0x40004004400
def bds_229 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_229 : KnownBin bds_229 := by intro b hb; simp [bds_229] at hb
theorem sub_229 : ∀ b ∈ bds_229, m_229 &&& b.1 = b.1 := by intro b hb; simp [bds_229] at hb
theorem gl_229 : ∀ b ∈ bds_229, canon b.1 g_229 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_229] at hb
set_option maxRecDepth 10000 in
def f_229 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_229 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_229 : dagCheckRootsF m_229 g_229 bds_229 (dagRefF 1 (dagTraceF m_229 s_229 3 f_229) l_229 0) s_229 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_229_0 : treeBlockF 0 1 (dagCheckNodeF m_229 g_229 bds_229 1 (dagTraceF m_229 s_229 3 f_229) l_229) = true := by decide +kernel
theorem nc_229 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_229 g_229 bds_229 1 (dagTraceF m_229 s_229 3 f_229) l_229) k = true := fun _ h1 h2 => treeBlockF_at nb_229_0 h1 h2
theorem lb_229 : LowerBin m_229 s_229 g_229 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_229 sub_229 gl_229 rc_229 nc_229

def m_232 : Nat := 0x5000500050005000
def s_232 : List Nat := [0x1000100010001000, 0x500000005000, 0x50005000]
def g_232 : Nat := 0x100010005000
def bds_232 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_232 : KnownBin bds_232 := by intro b hb; simp [bds_232] at hb
theorem sub_232 : ∀ b ∈ bds_232, m_232 &&& b.1 = b.1 := by intro b hb; simp [bds_232] at hb
theorem gl_232 : ∀ b ∈ bds_232, canon b.1 g_232 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_232] at hb
set_option maxRecDepth 10000 in
def f_232 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_232 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_232 : dagCheckRootsF m_232 g_232 bds_232 (dagRefF 1 (dagTraceF m_232 s_232 3 f_232) l_232 0) s_232 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_232_0 : treeBlockF 0 1 (dagCheckNodeF m_232 g_232 bds_232 1 (dagTraceF m_232 s_232 3 f_232) l_232) = true := by decide +kernel
theorem nc_232 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_232 g_232 bds_232 1 (dagTraceF m_232 s_232 3 f_232) l_232) k = true := fun _ h1 h2 => treeBlockF_at nb_232_0 h1 h2
theorem lb_232 : LowerBin m_232 s_232 g_232 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_232 sub_232 gl_232 rc_232 nc_232

def m_238 : Nat := 0x8800880088008800
def s_238 : List Nat := [0x800080008000800, 0x880000008800, 0x88008800]
def g_238 : Nat := 0x80008008800
def bds_238 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_238 : KnownBin bds_238 := by intro b hb; simp [bds_238] at hb
theorem sub_238 : ∀ b ∈ bds_238, m_238 &&& b.1 = b.1 := by intro b hb; simp [bds_238] at hb
theorem gl_238 : ∀ b ∈ bds_238, canon b.1 g_238 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_238] at hb
set_option maxRecDepth 10000 in
def f_238 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_238 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_238 : dagCheckRootsF m_238 g_238 bds_238 (dagRefF 1 (dagTraceF m_238 s_238 3 f_238) l_238 0) s_238 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_238_0 : treeBlockF 0 1 (dagCheckNodeF m_238 g_238 bds_238 1 (dagTraceF m_238 s_238 3 f_238) l_238) = true := by decide +kernel
theorem nc_238 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_238 g_238 bds_238 1 (dagTraceF m_238 s_238 3 f_238) l_238) k = true := fun _ h1 h2 => treeBlockF_at nb_238_0 h1 h2
theorem lb_238 : LowerBin m_238 s_238 g_238 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_238 sub_238 gl_238 rc_238 nc_238

def m_241 : Nat := 0xa000a000a000a000
def s_241 : List Nat := [0x2000200020002000, 0xa0000000a000, 0xa000a000]
def g_241 : Nat := 0x20002000a000
def bds_241 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_241 : KnownBin bds_241 := by intro b hb; simp [bds_241] at hb
theorem sub_241 : ∀ b ∈ bds_241, m_241 &&& b.1 = b.1 := by intro b hb; simp [bds_241] at hb
theorem gl_241 : ∀ b ∈ bds_241, canon b.1 g_241 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_241] at hb
set_option maxRecDepth 10000 in
def f_241 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_241 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_241 : dagCheckRootsF m_241 g_241 bds_241 (dagRefF 1 (dagTraceF m_241 s_241 3 f_241) l_241 0) s_241 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_241_0 : treeBlockF 0 1 (dagCheckNodeF m_241 g_241 bds_241 1 (dagTraceF m_241 s_241 3 f_241) l_241) = true := by decide +kernel
theorem nc_241 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_241 g_241 bds_241 1 (dagTraceF m_241 s_241 3 f_241) l_241) k = true := fun _ h1 h2 => treeBlockF_at nb_241_0 h1 h2
theorem lb_241 : LowerBin m_241 s_241 g_241 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_241 sub_241 gl_241 rc_241 nc_241

set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x0, 0x50005000])
def m_314 : Nat := packedNum_0
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10001000, 0x0, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000, 0x0, 0x5000])
def s_314 : List Nat := [packedNum_1, packedNum_2, 0x50005000]
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10005000, 0x0, 0x1000])
def g_314 : Nat := packedNum_3
def bds_314 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_314 : KnownBin bds_314 := by intro b hb; simp [bds_314] at hb
theorem sub_314 : ∀ b ∈ bds_314, m_314 &&& b.1 = b.1 := by intro b hb; simp [bds_314] at hb
theorem gl_314 : ∀ b ∈ bds_314, canon b.1 g_314 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_314] at hb
set_option maxRecDepth 10000 in
def f_314 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_314 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_314 : dagCheckRootsF m_314 g_314 bds_314 (dagRefF 1 (dagTraceF m_314 s_314 3 f_314) l_314 0) s_314 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_0 : treeBlockF 0 1 (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) = true := by decide +kernel
theorem nc_314 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) k = true := fun _ h1 h2 => treeBlockF_at nb_314_0 h1 h2
theorem lb_314 : LowerBin m_314 s_314 g_314 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_314 sub_314 gl_314 rc_314 nc_314

set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x0, 0x50500000])
def m_315 : Nat := packedNum_4
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10100000, 0x0, 0x10100000])
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500000, 0x0, 0x500000])
def s_315 : List Nat := [packedNum_5, packedNum_6, 0x50500000]
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10500000, 0x0, 0x100000])
def g_315 : Nat := packedNum_7
def bds_315 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_315 : KnownBin bds_315 := by intro b hb; simp [bds_315] at hb
theorem sub_315 : ∀ b ∈ bds_315, m_315 &&& b.1 = b.1 := by intro b hb; simp [bds_315] at hb
theorem gl_315 : ∀ b ∈ bds_315, canon b.1 g_315 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_315] at hb
set_option maxRecDepth 10000 in
def f_315 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_315 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_315 : dagCheckRootsF m_315 g_315 bds_315 (dagRefF 1 (dagTraceF m_315 s_315 3 f_315) l_315 0) s_315 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_315_0 : treeBlockF 0 1 (dagCheckNodeF m_315 g_315 bds_315 1 (dagTraceF m_315 s_315 3 f_315) l_315) = true := by decide +kernel
theorem nc_315 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_315 g_315 bds_315 1 (dagTraceF m_315 s_315 3 f_315) l_315) k = true := fun _ h1 h2 => treeBlockF_at nb_315_0 h1 h2
theorem lb_315 : LowerBin m_315 s_315 g_315 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_315 sub_315 gl_315 rc_315 nc_315

set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88008800, 0x0, 0x88008800])
def m_321 : Nat := packedNum_8
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8000800, 0x0, 0x8000800])
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8800, 0x0, 0x8800])
def s_321 : List Nat := [packedNum_9, packedNum_10, 0x88008800]
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8008800, 0x0, 0x800])
def g_321 : Nat := packedNum_11
def bds_321 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_321 : KnownBin bds_321 := by intro b hb; simp [bds_321] at hb
theorem sub_321 : ∀ b ∈ bds_321, m_321 &&& b.1 = b.1 := by intro b hb; simp [bds_321] at hb
theorem gl_321 : ∀ b ∈ bds_321, canon b.1 g_321 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_321] at hb
set_option maxRecDepth 10000 in
def f_321 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_321 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_321 : dagCheckRootsF m_321 g_321 bds_321 (dagRefF 1 (dagTraceF m_321 s_321 3 f_321) l_321 0) s_321 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_321_0 : treeBlockF 0 1 (dagCheckNodeF m_321 g_321 bds_321 1 (dagTraceF m_321 s_321 3 f_321) l_321) = true := by decide +kernel
theorem nc_321 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_321 g_321 bds_321 1 (dagTraceF m_321 s_321 3 f_321) l_321) k = true := fun _ h1 h2 => treeBlockF_at nb_321_0 h1 h2
theorem lb_321 : LowerBin m_321 s_321 g_321 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_321 sub_321 gl_321 rc_321 nc_321

set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a000, 0x0, 0xa000a000])
def m_324 : Nat := packedNum_12
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20002000, 0x0, 0x20002000])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000, 0x0, 0xa000])
def s_324 : List Nat := [packedNum_13, packedNum_14, 0xa000a000]
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000a000, 0x0, 0x2000])
def g_324 : Nat := packedNum_15
def bds_324 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_324 : KnownBin bds_324 := by intro b hb; simp [bds_324] at hb
theorem sub_324 : ∀ b ∈ bds_324, m_324 &&& b.1 = b.1 := by intro b hb; simp [bds_324] at hb
theorem gl_324 : ∀ b ∈ bds_324, canon b.1 g_324 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_324] at hb
set_option maxRecDepth 10000 in
def f_324 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_324 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_324 : dagCheckRootsF m_324 g_324 bds_324 (dagRefF 1 (dagTraceF m_324 s_324 3 f_324) l_324 0) s_324 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_324_0 : treeBlockF 0 1 (dagCheckNodeF m_324 g_324 bds_324 1 (dagTraceF m_324 s_324 3 f_324) l_324) = true := by decide +kernel
theorem nc_324 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_324 g_324 bds_324 1 (dagTraceF m_324 s_324 3 f_324) l_324) k = true := fun _ h1 h2 => treeBlockF_at nb_324_0 h1 h2
theorem lb_324 : LowerBin m_324 s_324 g_324 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_324 sub_324 gl_324 rc_324 nc_324

set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4400, 0x4400, 0x4400, 0x4400])
def m_367 : Nat := packedNum_16
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400, 0x400, 0x400, 0x400])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4400, 0x0, 0x4400])
def s_367 : List Nat := [packedNum_17, packedNum_18, 0x440000004400]
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4400, 0x400, 0x400])
def g_367 : Nat := packedNum_19
def bds_367 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_367 : KnownBin bds_367 := by intro b hb; simp [bds_367] at hb
theorem sub_367 : ∀ b ∈ bds_367, m_367 &&& b.1 = b.1 := by intro b hb; simp [bds_367] at hb
theorem gl_367 : ∀ b ∈ bds_367, canon b.1 g_367 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_367] at hb
set_option maxRecDepth 10000 in
def f_367 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_367 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_367 : dagCheckRootsF m_367 g_367 bds_367 (dagRefF 1 (dagTraceF m_367 s_367 3 f_367) l_367 0) s_367 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_367_0 : treeBlockF 0 1 (dagCheckNodeF m_367 g_367 bds_367 1 (dagTraceF m_367 s_367 3 f_367) l_367) = true := by decide +kernel
theorem nc_367 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_367 g_367 bds_367 1 (dagTraceF m_367 s_367 3 f_367) l_367) k = true := fun _ h1 h2 => treeBlockF_at nb_367_0 h1 h2
theorem lb_367 : LowerBin m_367 s_367 g_367 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_367 sub_367 gl_367 rc_367 nc_367

set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000, 0x5000, 0x5000, 0x5000])
def m_370 : Nat := packedNum_20
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000, 0x1000, 0x1000, 0x1000])
def s_370 : List Nat := [packedNum_21, packedNum_2, 0x500000005000]
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000, 0x1000, 0x1000])
def g_370 : Nat := packedNum_22
def bds_370 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_370 : KnownBin bds_370 := by intro b hb; simp [bds_370] at hb
theorem sub_370 : ∀ b ∈ bds_370, m_370 &&& b.1 = b.1 := by intro b hb; simp [bds_370] at hb
theorem gl_370 : ∀ b ∈ bds_370, canon b.1 g_370 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_370] at hb
set_option maxRecDepth 10000 in
def f_370 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_370 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_370 : dagCheckRootsF m_370 g_370 bds_370 (dagRefF 1 (dagTraceF m_370 s_370 3 f_370) l_370 0) s_370 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_370_0 : treeBlockF 0 1 (dagCheckNodeF m_370 g_370 bds_370 1 (dagTraceF m_370 s_370 3 f_370) l_370) = true := by decide +kernel
theorem nc_370 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_370 g_370 bds_370 1 (dagTraceF m_370 s_370 3 f_370) l_370) k = true := fun _ h1 h2 => treeBlockF_at nb_370_0 h1 h2
theorem lb_370 : LowerBin m_370 s_370 g_370 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_370 sub_370 gl_370 rc_370 nc_370

set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8800, 0x8800, 0x8800, 0x8800])
def m_376 : Nat := packedNum_23
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x800, 0x800, 0x800, 0x800])
def s_376 : List Nat := [packedNum_24, packedNum_10, 0x880000008800]
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8800, 0x800, 0x800])
def g_376 : Nat := packedNum_25
def bds_376 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_376 : KnownBin bds_376 := by intro b hb; simp [bds_376] at hb
theorem sub_376 : ∀ b ∈ bds_376, m_376 &&& b.1 = b.1 := by intro b hb; simp [bds_376] at hb
theorem gl_376 : ∀ b ∈ bds_376, canon b.1 g_376 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_376] at hb
set_option maxRecDepth 10000 in
def f_376 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_376 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_376 : dagCheckRootsF m_376 g_376 bds_376 (dagRefF 1 (dagTraceF m_376 s_376 3 f_376) l_376 0) s_376 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_376_0 : treeBlockF 0 1 (dagCheckNodeF m_376 g_376 bds_376 1 (dagTraceF m_376 s_376 3 f_376) l_376) = true := by decide +kernel
theorem nc_376 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_376 g_376 bds_376 1 (dagTraceF m_376 s_376 3 f_376) l_376) k = true := fun _ h1 h2 => treeBlockF_at nb_376_0 h1 h2
theorem lb_376 : LowerBin m_376 s_376 g_376 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_376 sub_376 gl_376 rc_376 nc_376

set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000, 0xa000, 0xa000, 0xa000])
def m_379 : Nat := packedNum_26
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000, 0x2000, 0x2000, 0x2000])
def s_379 : List Nat := [packedNum_27, packedNum_14, 0xa0000000a000]
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000, 0x2000, 0x2000])
def g_379 : Nat := packedNum_28
def bds_379 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_379 : KnownBin bds_379 := by intro b hb; simp [bds_379] at hb
theorem sub_379 : ∀ b ∈ bds_379, m_379 &&& b.1 = b.1 := by intro b hb; simp [bds_379] at hb
theorem gl_379 : ∀ b ∈ bds_379, canon b.1 g_379 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_379] at hb
set_option maxRecDepth 10000 in
def f_379 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_379 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_379 : dagCheckRootsF m_379 g_379 bds_379 (dagRefF 1 (dagTraceF m_379 s_379 3 f_379) l_379 0) s_379 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_379_0 : treeBlockF 0 1 (dagCheckNodeF m_379 g_379 bds_379 1 (dagTraceF m_379 s_379 3 f_379) l_379) = true := by decide +kernel
theorem nc_379 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_379 g_379 bds_379 1 (dagTraceF m_379 s_379 3 f_379) l_379) k = true := fun _ h1 h2 => treeBlockF_at nb_379_0 h1 h2
theorem lb_379 : LowerBin m_379 s_379 g_379 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_379 sub_379 gl_379 rc_379 nc_379

set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000200, 0x2000200, 0x2000200, 0x2000200])
def m_420 : Nat := packedNum_29
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200, 0x200, 0x200, 0x200])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000200, 0x0, 0x2000200])
def s_420 : List Nat := [packedNum_30, packedNum_31, 0x200020002000200]
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000200, 0x200, 0x200])
def g_420 : Nat := packedNum_32
def bds_420 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_420 : KnownBin bds_420 := by intro b hb; simp [bds_420] at hb
theorem sub_420 : ∀ b ∈ bds_420, m_420 &&& b.1 = b.1 := by intro b hb; simp [bds_420] at hb
theorem gl_420 : ∀ b ∈ bds_420, canon b.1 g_420 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_420] at hb
set_option maxRecDepth 10000 in
def f_420 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_420 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_420 : dagCheckRootsF m_420 g_420 bds_420 (dagRefF 1 (dagTraceF m_420 s_420 3 f_420) l_420 0) s_420 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_420_0 : treeBlockF 0 1 (dagCheckNodeF m_420 g_420 bds_420 1 (dagTraceF m_420 s_420 3 f_420) l_420) = true := by decide +kernel
theorem nc_420 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_420 g_420 bds_420 1 (dagTraceF m_420 s_420 3 f_420) l_420) k = true := fun _ h1 h2 => treeBlockF_at nb_420_0 h1 h2
theorem lb_420 : LowerBin m_420 s_420 g_420 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_420 sub_420 gl_420 rc_420 nc_420

set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8000800, 0x8000800, 0x8000800, 0x8000800])
def m_434 : Nat := packedNum_33
def s_434 : List Nat := [packedNum_24, packedNum_9, 0x800080008000800]
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8000800, 0x800, 0x800])
def g_434 : Nat := packedNum_34
def bds_434 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_434 : KnownBin bds_434 := by intro b hb; simp [bds_434] at hb
theorem sub_434 : ∀ b ∈ bds_434, m_434 &&& b.1 = b.1 := by intro b hb; simp [bds_434] at hb
theorem gl_434 : ∀ b ∈ bds_434, canon b.1 g_434 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_434] at hb
set_option maxRecDepth 10000 in
def f_434 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_434 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_434 : dagCheckRootsF m_434 g_434 bds_434 (dagRefF 1 (dagTraceF m_434 s_434 3 f_434) l_434 0) s_434 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_434_0 : treeBlockF 0 1 (dagCheckNodeF m_434 g_434 bds_434 1 (dagTraceF m_434 s_434 3 f_434) l_434) = true := by decide +kernel
theorem nc_434 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_434 g_434 bds_434 1 (dagTraceF m_434 s_434 3 f_434) l_434) k = true := fun _ h1 h2 => treeBlockF_at nb_434_0 h1 h2
theorem lb_434 : LowerBin m_434 s_434 g_434 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_434 sub_434 gl_434 rc_434 nc_434

set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10001000, 0x10001000, 0x10001000, 0x10001000])
def m_448 : Nat := packedNum_35
def s_448 : List Nat := [packedNum_21, packedNum_1, 0x1000100010001000]
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10001000, 0x1000, 0x1000])
def g_448 : Nat := packedNum_36
def bds_448 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_448 : KnownBin bds_448 := by intro b hb; simp [bds_448] at hb
theorem sub_448 : ∀ b ∈ bds_448, m_448 &&& b.1 = b.1 := by intro b hb; simp [bds_448] at hb
theorem gl_448 : ∀ b ∈ bds_448, canon b.1 g_448 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_448] at hb
set_option maxRecDepth 10000 in
def f_448 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_448 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_448 : dagCheckRootsF m_448 g_448 bds_448 (dagRefF 1 (dagTraceF m_448 s_448 3 f_448) l_448 0) s_448 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_448_0 : treeBlockF 0 1 (dagCheckNodeF m_448 g_448 bds_448 1 (dagTraceF m_448 s_448 3 f_448) l_448) = true := by decide +kernel
theorem nc_448 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_448 g_448 bds_448 1 (dagTraceF m_448 s_448 3 f_448) l_448) k = true := fun _ h1 h2 => treeBlockF_at nb_448_0 h1 h2
theorem lb_448 : LowerBin m_448 s_448 g_448 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_448 sub_448 gl_448 rc_448 nc_448

set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10100000, 0x10100000, 0x10100000, 0x10100000])
def m_449 : Nat := packedNum_37
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x100000, 0x100000, 0x100000, 0x100000])
def s_449 : List Nat := [packedNum_38, packedNum_5, 0x1010000010100000]
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10100000, 0x100000, 0x100000])
def g_449 : Nat := packedNum_39
def bds_449 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_449 : KnownBin bds_449 := by intro b hb; simp [bds_449] at hb
theorem sub_449 : ∀ b ∈ bds_449, m_449 &&& b.1 = b.1 := by intro b hb; simp [bds_449] at hb
theorem gl_449 : ∀ b ∈ bds_449, canon b.1 g_449 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_449] at hb
set_option maxRecDepth 10000 in
def f_449 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_449 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_449 : dagCheckRootsF m_449 g_449 bds_449 (dagRefF 1 (dagTraceF m_449 s_449 3 f_449) l_449 0) s_449 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_449_0 : treeBlockF 0 1 (dagCheckNodeF m_449 g_449 bds_449 1 (dagTraceF m_449 s_449 3 f_449) l_449) = true := by decide +kernel
theorem nc_449 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_449 g_449 bds_449 1 (dagTraceF m_449 s_449 3 f_449) l_449) k = true := fun _ h1 h2 => treeBlockF_at nb_449_0 h1 h2
theorem lb_449 : LowerBin m_449 s_449 g_449 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_449 sub_449 gl_449 rc_449 nc_449

set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20002000, 0x20002000, 0x20002000, 0x20002000])
def m_457 : Nat := packedNum_40
def s_457 : List Nat := [packedNum_27, packedNum_13, 0x2000200020002000]
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20002000, 0x2000, 0x2000])
def g_457 : Nat := packedNum_41
def bds_457 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_457 : KnownBin bds_457 := by intro b hb; simp [bds_457] at hb
theorem sub_457 : ∀ b ∈ bds_457, m_457 &&& b.1 = b.1 := by intro b hb; simp [bds_457] at hb
theorem gl_457 : ∀ b ∈ bds_457, canon b.1 g_457 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_457] at hb
set_option maxRecDepth 10000 in
def f_457 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_457 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_457 : dagCheckRootsF m_457 g_457 bds_457 (dagRefF 1 (dagTraceF m_457 s_457 3 f_457) l_457 0) s_457 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_457_0 : treeBlockF 0 1 (dagCheckNodeF m_457 g_457 bds_457 1 (dagTraceF m_457 s_457 3 f_457) l_457) = true := by decide +kernel
theorem nc_457 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_457 g_457 bds_457 1 (dagTraceF m_457 s_457 3 f_457) l_457) k = true := fun _ h1 h2 => treeBlockF_at nb_457_0 h1 h2
theorem lb_457 : LowerBin m_457 s_457 g_457 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_457 sub_457 gl_457 rc_457 nc_457

def m_523 : Nat := 0x4444444444444444
def s_523 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_523 : Nat := 0x44044404444444
def bds_523 : List (Nat × List Nat × Nat × Nat) := [(m_229, s_229, 4, g_229)]
theorem kn_523 : KnownBin bds_523 := by
  intro b hb; simp only [bds_523, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_229

theorem sub_523 : ∀ b ∈ bds_523, m_523 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_523, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_523 : ∀ b ∈ bds_523, canon b.1 g_523 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_523, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_523 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_523 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_523 : dagCheckRootsF m_523 g_523 bds_523 (dagRefF 0 (dagTraceF m_523 s_523 4 f_523) l_523 0) s_523 4 = true := by decide +kernel
theorem nc_523 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_523 g_523 bds_523 0 (dagTraceF m_523 s_523 4 f_523) l_523) k = true := by omega
theorem lb_523 : LowerBin m_523 s_523 g_523 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_523 sub_523 gl_523 rc_523 nc_523

def m_524 : Nat := 0x5050505050505050
def s_524 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_524 : Nat := 0x50105010505050
def bds_524 : List (Nat × List Nat × Nat × Nat) := [(m_232, s_232, 4, g_232)]
theorem kn_524 : KnownBin bds_524 := by
  intro b hb; simp only [bds_524, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_232

theorem sub_524 : ∀ b ∈ bds_524, m_524 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_524, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_524 : ∀ b ∈ bds_524, canon b.1 g_524 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_524, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_524 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_524 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_524 : dagCheckRootsF m_524 g_524 bds_524 (dagRefF 0 (dagTraceF m_524 s_524 4 f_524) l_524 0) s_524 4 = true := by decide +kernel
theorem nc_524 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_524 g_524 bds_524 0 (dagTraceF m_524 s_524 4 f_524) l_524) k = true := by omega
theorem lb_524 : LowerBin m_524 s_524 g_524 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_524 sub_524 gl_524 rc_524 nc_524

def m_525 : Nat := 0x5500550055005500
def s_525 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_525 : Nat := 0x150015005500
def bds_525 : List (Nat × List Nat × Nat × Nat) := [(m_229, s_229, 4, g_229)]
theorem kn_525 : KnownBin bds_525 := by
  intro b hb; simp only [bds_525, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_229

theorem sub_525 : ∀ b ∈ bds_525, m_525 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_525, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_525 : ∀ b ∈ bds_525, canon b.1 g_525 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_525, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_525 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_525 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_525 : dagCheckRootsF m_525 g_525 bds_525 (dagRefF 0 (dagTraceF m_525 s_525 4 f_525) l_525 0) s_525 4 = true := by decide +kernel
theorem nc_525 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_525 g_525 bds_525 0 (dagTraceF m_525 s_525 4 f_525) l_525) k = true := by omega
theorem lb_525 : LowerBin m_525 s_525 g_525 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_525 sub_525 gl_525 rc_525 nc_525

def m_528 : Nat := 0x8888888888888888
def s_528 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_528 : Nat := 0x88088808888888
def bds_528 : List (Nat × List Nat × Nat × Nat) := [(m_238, s_238, 4, g_238)]
theorem kn_528 : KnownBin bds_528 := by
  intro b hb; simp only [bds_528, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_238

theorem sub_528 : ∀ b ∈ bds_528, m_528 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_528, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_528 : ∀ b ∈ bds_528, canon b.1 g_528 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_528, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_528 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_528 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_528 : dagCheckRootsF m_528 g_528 bds_528 (dagRefF 0 (dagTraceF m_528 s_528 4 f_528) l_528 0) s_528 4 = true := by decide +kernel
theorem nc_528 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_528 g_528 bds_528 0 (dagTraceF m_528 s_528 4 f_528) l_528) k = true := by omega
theorem lb_528 : LowerBin m_528 s_528 g_528 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_528 sub_528 gl_528 rc_528 nc_528

set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x0, 0x50505050])
def m_570 : Nat := packedNum_42
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x0, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x0, 0x5050])
def s_570 : List Nat := [packedNum_43, packedNum_44, packedNum_45, 0x50505050]
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10505050, 0x0, 0x101010])
def g_570 : Nat := packedNum_46
def bds_570 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_570 : KnownBin bds_570 := by
  intro b hb; simp only [bds_570, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314

theorem sub_570 : ∀ b ∈ bds_570, m_570 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_570, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_570 : ∀ b ∈ bds_570, canon b.1 g_570 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_570, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_570 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_570 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_570 : dagCheckRootsF m_570 g_570 bds_570 (dagRefF 0 (dagTraceF m_570 s_570 4 f_570) l_570 0) s_570 4 = true := by decide +kernel
theorem nc_570 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_570 g_570 bds_570 0 (dagTraceF m_570 s_570 4 f_570) l_570) k = true := by omega
theorem lb_570 : LowerBin m_570 s_570 g_570 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_570 sub_570 gl_570 rc_570 nc_570

set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x0, 0x55005500])
def m_571 : Nat := packedNum_47
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x0, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x0, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x0, 0x5500])
def s_571 : List Nat := [packedNum_48, packedNum_49, packedNum_50, 0x55005500]
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15005500, 0x0, 0x5001500])
def g_571 : Nat := packedNum_51
def bds_571 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_571 : KnownBin bds_571 := by
  intro b hb; simp only [bds_571, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314

theorem sub_571 : ∀ b ∈ bds_571, m_571 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_571, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_571 : ∀ b ∈ bds_571, canon b.1 g_571 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_571, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_571 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_571 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_571 : dagCheckRootsF m_571 g_571 bds_571 (dagRefF 0 (dagTraceF m_571 s_571 4 f_571) l_571 0) s_571 4 = true := by decide +kernel
theorem nc_571 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_571 g_571 bds_571 0 (dagTraceF m_571 s_571 4 f_571) l_571) k = true := by omega
theorem lb_571 : LowerBin m_571 s_571 g_571 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_571 sub_571 gl_571 rc_571 nc_571

set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x0, 0x55550000])
def m_572 : Nat := packedNum_52
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x0, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x0, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x0, 0x550000])
def s_572 : List Nat := [packedNum_53, packedNum_54, packedNum_55, 0x55550000]
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15550000, 0x0, 0x5150000])
def g_572 : Nat := packedNum_56
def bds_572 : List (Nat × List Nat × Nat × Nat) := [(m_315, s_315, 4, g_315)]
theorem kn_572 : KnownBin bds_572 := by
  intro b hb; simp only [bds_572, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_315

theorem sub_572 : ∀ b ∈ bds_572, m_572 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_572, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_572 : ∀ b ∈ bds_572, canon b.1 g_572 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_572, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_572 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_572 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_572 : dagCheckRootsF m_572 g_572 bds_572 (dagRefF 0 (dagTraceF m_572 s_572 4 f_572) l_572 0) s_572 4 = true := by decide +kernel
theorem nc_572 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_572 g_572 bds_572 0 (dagTraceF m_572 s_572 4 f_572) l_572) k = true := by omega
theorem lb_572 : LowerBin m_572 s_572 g_572 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_572 sub_572 gl_572 rc_572 nc_572

set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x0, 0x88888888])
def m_574 : Nat := packedNum_57
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080808, 0x0, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880088, 0x0, 0x880088])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888, 0x0, 0x8888])
def s_574 : List Nat := [packedNum_58, packedNum_59, packedNum_60, 0x88888888]
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888888, 0x0, 0x808])
def g_574 : Nat := packedNum_61
def bds_574 : List (Nat × List Nat × Nat × Nat) := [(m_321, s_321, 4, g_321)]
theorem kn_574 : KnownBin bds_574 := by
  intro b hb; simp only [bds_574, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_321

theorem sub_574 : ∀ b ∈ bds_574, m_574 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_574, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_574 : ∀ b ∈ bds_574, canon b.1 g_574 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_574, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_574 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_574 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_574 : dagCheckRootsF m_574 g_574 bds_574 (dagRefF 0 (dagTraceF m_574 s_574 4 f_574) l_574 0) s_574 4 = true := by decide +kernel
theorem nc_574 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_574 g_574 bds_574 0 (dagTraceF m_574 s_574 4 f_574) l_574) k = true := by omega
theorem lb_574 : LowerBin m_574 s_574 g_574 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_574 sub_574 gl_574 rc_574 nc_574

set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0x0, 0xa0a0a0a0])
def m_575 : Nat := packedNum_62
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x0, 0x20202020])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a0, 0x0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0, 0x0, 0xa0a0])
def s_575 : List Nat := [packedNum_63, packedNum_64, packedNum_65, 0xa0a0a0a0]
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20a0a0a0, 0x0, 0x2020])
def g_575 : Nat := packedNum_66
def bds_575 : List (Nat × List Nat × Nat × Nat) := [(m_324, s_324, 4, g_324)]
theorem kn_575 : KnownBin bds_575 := by
  intro b hb; simp only [bds_575, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_324

theorem sub_575 : ∀ b ∈ bds_575, m_575 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_575, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_575 : ∀ b ∈ bds_575, canon b.1 g_575 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_575, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_575 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_575 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_575 : dagCheckRootsF m_575 g_575 bds_575 (dagRefF 0 (dagTraceF m_575 s_575 4 f_575) l_575 0) s_575 4 = true := by decide +kernel
theorem nc_575 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_575 g_575 bds_575 0 (dagTraceF m_575 s_575 4 f_575) l_575) k = true := by omega
theorem lb_575 : LowerBin m_575 s_575 g_575 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_575 sub_575 gl_575 rc_575 nc_575

set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0x0, 0xaa00aa00])
def m_576 : Nat := packedNum_67
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x0, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0x0, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0x0, 0xaa00])
def s_576 : List Nat := [packedNum_68, packedNum_69, packedNum_70, 0xaa00aa00]
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a00aa00, 0x0, 0x2a00])
def g_576 : Nat := packedNum_71
def bds_576 : List (Nat × List Nat × Nat × Nat) := [(m_321, s_321, 4, g_321)]
theorem kn_576 : KnownBin bds_576 := by
  intro b hb; simp only [bds_576, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_321

theorem sub_576 : ∀ b ∈ bds_576, m_576 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_576, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_576 : ∀ b ∈ bds_576, canon b.1 g_576 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_576, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_576 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_576 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_576 : dagCheckRootsF m_576 g_576 bds_576 (dagRefF 0 (dagTraceF m_576 s_576 4 f_576) l_576 0) s_576 4 = true := by decide +kernel
theorem nc_576 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_576 g_576 bds_576 0 (dagTraceF m_576 s_576 4 f_576) l_576) k = true := by omega
theorem lb_576 : LowerBin m_576 s_576 g_576 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_576 sub_576 gl_576 rc_576 nc_576

set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0x0, 0xcc00cc00])
def m_580 : Nat := packedNum_72
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x0, 0x44004400])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c00, 0x0, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00, 0x0, 0xcc00])
def s_580 : List Nat := [packedNum_73, packedNum_74, packedNum_75, 0xcc00cc00]
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00cc00, 0x0, 0x4000c00])
def g_580 : Nat := packedNum_76
def bds_580 : List (Nat × List Nat × Nat × Nat) := [(m_321, s_321, 4, g_321)]
theorem kn_580 : KnownBin bds_580 := by
  intro b hb; simp only [bds_580, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_321

theorem sub_580 : ∀ b ∈ bds_580, m_580 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_580, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_580 : ∀ b ∈ bds_580, canon b.1 g_580 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_580, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_580 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_580 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_580 : dagCheckRootsF m_580 g_580 bds_580 (dagRefF 0 (dagTraceF m_580 s_580 4 f_580) l_580 0) s_580 4 = true := by decide +kernel
theorem nc_580 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_580 g_580 bds_580 0 (dagTraceF m_580 s_580 4 f_580) l_580) k = true := by omega
theorem lb_580 : LowerBin m_580 s_580 g_580 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_580 sub_580 gl_580 rc_580 nc_580

set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc0000, 0x0, 0xcccc0000])
def m_581 : Nat := packedNum_77
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44440000, 0x0, 0x44440000])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0000, 0x0, 0xc0c0000])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc0000, 0x0, 0xcc0000])
def s_581 : List Nat := [packedNum_78, packedNum_79, packedNum_80, 0xcccc0000]
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xccc0000, 0x0, 0x4040000])
def g_581 : Nat := packedNum_81
def bds_581 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_581 : KnownBin bds_581 := by intro b hb; simp [bds_581] at hb
theorem sub_581 : ∀ b ∈ bds_581, m_581 &&& b.1 = b.1 := by intro b hb; simp [bds_581] at hb
theorem gl_581 : ∀ b ∈ bds_581, canon b.1 g_581 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_581] at hb
set_option maxRecDepth 10000 in
def f_581 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_581 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_581 : dagCheckRootsF m_581 g_581 bds_581 (dagRefF 1 (dagTraceF m_581 s_581 3 f_581) l_581 0) s_581 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_581_0 : treeBlockF 0 1 (dagCheckNodeF m_581 g_581 bds_581 1 (dagTraceF m_581 s_581 3 f_581) l_581) = true := by decide +kernel
theorem nc_581 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_581 g_581 bds_581 1 (dagTraceF m_581 s_581 3 f_581) l_581) k = true := fun _ h1 h2 => treeBlockF_at nb_581_0 h1 h2
theorem lb_581 : LowerBin m_581 s_581 g_581 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_581 sub_581 gl_581 rc_581 nc_581

set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0x0, 0xf000f000])
def m_583 : Nat := packedNum_82
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x0, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0x0, 0xf000])
def s_583 : List Nat := [packedNum_0, packedNum_83, packedNum_84, 0xf000f000]
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000f000, 0x0, 0x3000])
def g_583 : Nat := packedNum_85
def bds_583 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_583 : KnownBin bds_583 := by
  intro b hb; simp only [bds_583, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314

theorem sub_583 : ∀ b ∈ bds_583, m_583 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_583, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_583 : ∀ b ∈ bds_583, canon b.1 g_583 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_583, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_583 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_583 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_583 : dagCheckRootsF m_583 g_583 bds_583 (dagRefF 0 (dagTraceF m_583 s_583 3 f_583) l_583 0) s_583 3 = true := by decide +kernel
theorem nc_583 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_583 g_583 bds_583 0 (dagTraceF m_583 s_583 3 f_583) l_583) k = true := by omega
theorem lb_583 : LowerBin m_583 s_583 g_583 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_583 sub_583 gl_583 rc_583 nc_583

set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0x0, 0xf0f00000])
def m_584 : Nat := packedNum_86
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x0, 0x30300000])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00000, 0x0, 0xf00000])
def s_584 : List Nat := [packedNum_4, packedNum_87, packedNum_88, 0xf0f00000]
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30f00000, 0x0, 0x100000])
def g_584 : Nat := packedNum_89
def bds_584 : List (Nat × List Nat × Nat × Nat) := [(m_315, s_315, 4, g_315)]
theorem kn_584 : KnownBin bds_584 := by
  intro b hb; simp only [bds_584, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_315

theorem sub_584 : ∀ b ∈ bds_584, m_584 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_584, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_584 : ∀ b ∈ bds_584, canon b.1 g_584 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_584, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_584 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_584 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_584 : dagCheckRootsF m_584 g_584 bds_584 (dagRefF 0 (dagTraceF m_584 s_584 4 f_584) l_584 0) s_584 4 = true := by decide +kernel
theorem nc_584 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_584 g_584 bds_584 0 (dagTraceF m_584 s_584 4 f_584) l_584) k = true := by omega
theorem lb_584 : LowerBin m_584 s_584 g_584 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_584 sub_584 gl_584 rc_584 nc_584

set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff000000, 0x0, 0xff000000])
def m_586 : Nat := packedNum_90
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55000000, 0x0, 0x55000000])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33000000, 0x0, 0x33000000])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000000, 0x0, 0xf000000])
def s_586 : List Nat := [packedNum_91, packedNum_92, packedNum_93, 0xff000000]
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3f000000, 0x0, 0x5000000])
def g_586 : Nat := packedNum_94
def bds_586 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_586 : KnownBin bds_586 := by intro b hb; simp [bds_586] at hb
theorem sub_586 : ∀ b ∈ bds_586, m_586 &&& b.1 = b.1 := by intro b hb; simp [bds_586] at hb
theorem gl_586 : ∀ b ∈ bds_586, canon b.1 g_586 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_586] at hb
set_option maxRecDepth 10000 in
def f_586 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_586 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_586 : dagCheckRootsF m_586 g_586 bds_586 (dagRefF 1 (dagTraceF m_586 s_586 3 f_586) l_586 0) s_586 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_586_0 : treeBlockF 0 1 (dagCheckNodeF m_586 g_586 bds_586 1 (dagTraceF m_586 s_586 3 f_586) l_586) = true := by decide +kernel
theorem nc_586 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_586 g_586 bds_586 1 (dagTraceF m_586 s_586 3 f_586) l_586) k = true := fun _ h1 h2 => treeBlockF_at nb_586_0 h1 h2
theorem lb_586 : LowerBin m_586 s_586 g_586 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_586 sub_586 gl_586 rc_586 nc_586

set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff00])
def m_587 : Nat := packedNum_95
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00])
def s_587 : List Nat := [packedNum_96, packedNum_97, packedNum_98, packedNum_99]
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5003f00])
def g_587 : Nat := packedNum_100
def bds_587 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_587 : KnownBin bds_587 := by intro b hb; simp [bds_587] at hb
theorem sub_587 : ∀ b ∈ bds_587, m_587 &&& b.1 = b.1 := by intro b hb; simp [bds_587] at hb
theorem gl_587 : ∀ b ∈ bds_587, canon b.1 g_587 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_587] at hb
set_option maxRecDepth 10000 in
def f_587 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_587 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_587 : dagCheckRootsF m_587 g_587 bds_587 (dagRefF 1 (dagTraceF m_587 s_587 3 f_587) l_587 0) s_587 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_587_0 : treeBlockF 0 1 (dagCheckNodeF m_587 g_587 bds_587 1 (dagTraceF m_587 s_587 3 f_587) l_587) = true := by decide +kernel
theorem nc_587 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_587 g_587 bds_587 1 (dagTraceF m_587 s_587 3 f_587) l_587) k = true := fun _ h1 h2 => treeBlockF_at nb_587_0 h1 h2
theorem lb_587 : LowerBin m_587 s_587 g_587 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_587 sub_587 gl_587 rc_587 nc_587

set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444, 0x4444, 0x4444])
def m_605 : Nat := packedNum_101
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x404, 0x404, 0x404, 0x404])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44, 0x44, 0x44, 0x44])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x0, 0x4444])
def s_605 : List Nat := [packedNum_102, packedNum_103, packedNum_104, 0x444400004444]
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x444, 0x404])
def g_605 : Nat := packedNum_105
def bds_605 : List (Nat × List Nat × Nat × Nat) := [(m_367, s_367, 4, g_367)]
theorem kn_605 : KnownBin bds_605 := by
  intro b hb; simp only [bds_605, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_367

theorem sub_605 : ∀ b ∈ bds_605, m_605 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_605, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_605 : ∀ b ∈ bds_605, canon b.1 g_605 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_605, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_605 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_605 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_605 : dagCheckRootsF m_605 g_605 bds_605 (dagRefF 0 (dagTraceF m_605 s_605 4 f_605) l_605 0) s_605 4 = true := by decide +kernel
theorem nc_605 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_605 g_605 bds_605 0 (dagTraceF m_605 s_605 4 f_605) l_605) k = true := by omega
theorem lb_605 : LowerBin m_605 s_605 g_605 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_605 sub_605 gl_605 rc_605 nc_605

set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050, 0x5050, 0x5050])
def m_606 : Nat := packedNum_106
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010, 0x1010, 0x1010, 0x1010])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50, 0x50, 0x50, 0x50])
def s_606 : List Nat := [packedNum_107, packedNum_108, packedNum_45, 0x505000005050]
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x1050, 0x1010])
def g_606 : Nat := packedNum_109
def bds_606 : List (Nat × List Nat × Nat × Nat) := [(m_370, s_370, 4, g_370)]
theorem kn_606 : KnownBin bds_606 := by
  intro b hb; simp only [bds_606, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_370

theorem sub_606 : ∀ b ∈ bds_606, m_606 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_606, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_606 : ∀ b ∈ bds_606, canon b.1 g_606 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_606, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_606 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_606 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_606 : dagCheckRootsF m_606 g_606 bds_606 (dagRefF 0 (dagTraceF m_606 s_606 4 f_606) l_606 0) s_606 4 = true := by decide +kernel
theorem nc_606 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_606 g_606 bds_606 0 (dagTraceF m_606 s_606 4 f_606) l_606) k = true := by omega
theorem lb_606 : LowerBin m_606 s_606 g_606 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_606 sub_606 gl_606 rc_606 nc_606

set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500, 0x5500, 0x5500])
def m_607 : Nat := packedNum_110
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1100, 0x1100, 0x1100, 0x1100])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500, 0x500, 0x500, 0x500])
def s_607 : List Nat := [packedNum_111, packedNum_112, packedNum_50, 0x550000005500]
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x1500, 0x1500])
def g_607 : Nat := packedNum_113
def bds_607 : List (Nat × List Nat × Nat × Nat) := [(m_367, s_367, 4, g_367)]
theorem kn_607 : KnownBin bds_607 := by
  intro b hb; simp only [bds_607, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_367

theorem sub_607 : ∀ b ∈ bds_607, m_607 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_607, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_607 : ∀ b ∈ bds_607, canon b.1 g_607 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_607, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_607 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_607 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_607 : dagCheckRootsF m_607 g_607 bds_607 (dagRefF 0 (dagTraceF m_607 s_607 4 f_607) l_607 0) s_607 4 = true := by decide +kernel
theorem nc_607 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_607 g_607 bds_607 0 (dagTraceF m_607 s_607 4 f_607) l_607) k = true := by omega
theorem lb_607 : LowerBin m_607 s_607 g_607 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_607 sub_607 gl_607 rc_607 nc_607

set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888, 0x8888, 0x8888, 0x8888])
def m_610 : Nat := packedNum_114
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x808, 0x808, 0x808, 0x808])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88, 0x88, 0x88, 0x88])
def s_610 : List Nat := [packedNum_115, packedNum_116, packedNum_60, 0x888800008888]
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888, 0x888, 0x808])
def g_610 : Nat := packedNum_117
def bds_610 : List (Nat × List Nat × Nat × Nat) := [(m_376, s_376, 4, g_376)]
theorem kn_610 : KnownBin bds_610 := by
  intro b hb; simp only [bds_610, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_376

theorem sub_610 : ∀ b ∈ bds_610, m_610 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_610, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_610 : ∀ b ∈ bds_610, canon b.1 g_610 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_610, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_610 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_610 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_610 : dagCheckRootsF m_610 g_610 bds_610 (dagRefF 0 (dagTraceF m_610 s_610 4 f_610) l_610 0) s_610 4 = true := by decide +kernel
theorem nc_610 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_610 g_610 bds_610 0 (dagTraceF m_610 s_610 4 f_610) l_610) k = true := by omega
theorem lb_610 : LowerBin m_610 s_610 g_610 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_610 sub_610 gl_610 rc_610 nc_610

set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202, 0x2020202, 0x2020202])
def m_648 : Nat := packedNum_118
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20002, 0x20002, 0x20002, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202, 0x202, 0x202, 0x202])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x0, 0x2020202])
def s_648 : List Nat := [packedNum_119, packedNum_120, packedNum_121, 0x202020202020202]
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x20202, 0x202])
def g_648 : Nat := packedNum_122
def bds_648 : List (Nat × List Nat × Nat × Nat) := [(m_420, s_420, 4, g_420)]
theorem kn_648 : KnownBin bds_648 := by
  intro b hb; simp only [bds_648, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_420

theorem sub_648 : ∀ b ∈ bds_648, m_648 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_648, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_648 : ∀ b ∈ bds_648, canon b.1 g_648 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_648, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_648 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_648 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_648 : dagCheckRootsF m_648 g_648 bds_648 (dagRefF 0 (dagTraceF m_648 s_648 4 f_648) l_648 0) s_648 4 = true := by decide +kernel
theorem nc_648 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_648 g_648 bds_648 0 (dagTraceF m_648 s_648 4 f_648) l_648) k = true := by omega
theorem lb_648 : LowerBin m_648 s_648 g_648 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_648 sub_648 gl_648 rc_648 nc_648

set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300, 0x3000300, 0x3000300])
def m_649 : Nat := packedNum_123
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000100, 0x1000100, 0x1000100, 0x1000100])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300, 0x300, 0x300, 0x300])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x0, 0x3000300])
def s_649 : List Nat := [packedNum_124, packedNum_125, packedNum_126, 0x300030003000300]
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x300, 0x1000300])
def g_649 : Nat := packedNum_127
def bds_649 : List (Nat × List Nat × Nat × Nat) := [(m_420, s_420, 4, g_420)]
theorem kn_649 : KnownBin bds_649 := by
  intro b hb; simp only [bds_649, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_420

theorem sub_649 : ∀ b ∈ bds_649, m_649 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_649, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_649 : ∀ b ∈ bds_649, canon b.1 g_649 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_649, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_649 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_649 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_649 : dagCheckRootsF m_649 g_649 bds_649 (dagRefF 0 (dagTraceF m_649 s_649 4 f_649) l_649 0) s_649 4 = true := by decide +kernel
theorem nc_649 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_649 g_649 bds_649 0 (dagTraceF m_649 s_649 4 f_649) l_649) k = true := by omega
theorem lb_649 : LowerBin m_649 s_649 g_649 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_649 sub_649 gl_649 rc_649 nc_649

set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000, 0x3030000, 0x3030000])
def m_650 : Nat := packedNum_128
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010000, 0x1010000, 0x1010000, 0x1010000])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30000, 0x30000, 0x30000, 0x30000])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x0, 0x3030000])
def s_650 : List Nat := [packedNum_129, packedNum_130, packedNum_131, 0x303000003030000]
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x30000, 0x1010000])
def g_650 : Nat := packedNum_132
def bds_650 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_650 : KnownBin bds_650 := by intro b hb; simp [bds_650] at hb
theorem sub_650 : ∀ b ∈ bds_650, m_650 &&& b.1 = b.1 := by intro b hb; simp [bds_650] at hb
theorem gl_650 : ∀ b ∈ bds_650, canon b.1 g_650 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_650] at hb
set_option maxRecDepth 10000 in
def f_650 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_650 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_650 : dagCheckRootsF m_650 g_650 bds_650 (dagRefF 1 (dagTraceF m_650 s_650 3 f_650) l_650 0) s_650 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_650_0 : treeBlockF 0 1 (dagCheckNodeF m_650 g_650 bds_650 1 (dagTraceF m_650 s_650 3 f_650) l_650) = true := by decide +kernel
theorem nc_650 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_650 g_650 bds_650 1 (dagTraceF m_650 s_650 3 f_650) l_650) k = true := fun _ h1 h2 => treeBlockF_at nb_650_0 h1 h2
theorem lb_650 : LowerBin m_650 s_650 g_650 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_650 sub_650 gl_650 rc_650 nc_650

set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010, 0x10101010, 0x10101010])
def m_671 : Nat := packedNum_133
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x100010, 0x100010, 0x100010, 0x100010])
def s_671 : List Nat := [packedNum_134, packedNum_107, packedNum_43, 0x1010101010101010]
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x101010, 0x101010])
def g_671 : Nat := packedNum_135
def bds_671 : List (Nat × List Nat × Nat × Nat) := [(m_448, s_448, 4, g_448)]
theorem kn_671 : KnownBin bds_671 := by
  intro b hb; simp only [bds_671, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_448

theorem sub_671 : ∀ b ∈ bds_671, m_671 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_671, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_671 : ∀ b ∈ bds_671, canon b.1 g_671 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_671, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_671 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_671 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_671 : dagCheckRootsF m_671 g_671 bds_671 (dagRefF 0 (dagTraceF m_671 s_671 4 f_671) l_671 0) s_671 4 = true := by decide +kernel
theorem nc_671 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_671 g_671 bds_671 0 (dagTraceF m_671 s_671 4 f_671) l_671) k = true := by omega
theorem lb_671 : LowerBin m_671 s_671 g_671 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_671 sub_671 gl_671 rc_671 nc_671

set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x11110000, 0x11110000, 0x11110000])
def m_673 : Nat := packedNum_136
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x110000, 0x110000, 0x110000, 0x110000])
def s_673 : List Nat := [packedNum_129, packedNum_137, packedNum_53, 0x1111000011110000]
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x110000, 0x1110000])
def g_673 : Nat := packedNum_138
def bds_673 : List (Nat × List Nat × Nat × Nat) := [(m_449, s_449, 4, g_449)]
theorem kn_673 : KnownBin bds_673 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_449

theorem sub_673 : ∀ b ∈ bds_673, m_673 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_673 : ∀ b ∈ bds_673, canon b.1 g_673 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_673 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_673 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_673 : dagCheckRootsF m_673 g_673 bds_673 (dagRefF 0 (dagTraceF m_673 s_673 4 f_673) l_673 0) s_673 4 = true := by decide +kernel
theorem nc_673 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_673 g_673 bds_673 0 (dagTraceF m_673 s_673 4 f_673) l_673) k = true := by omega
theorem lb_673 : LowerBin m_673 s_673 g_673 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_673 sub_673 gl_673 rc_673 nc_673

set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x20202020, 0x20202020, 0x20202020])
def m_676 : Nat := packedNum_139
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200020, 0x200020, 0x200020, 0x200020])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020, 0x2020, 0x2020, 0x2020])
def s_676 : List Nat := [packedNum_140, packedNum_141, packedNum_63, 0x2020202020202020]
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x202020, 0x2020])
def g_676 : Nat := packedNum_142
def bds_676 : List (Nat × List Nat × Nat × Nat) := [(m_457, s_457, 4, g_457)]
theorem kn_676 : KnownBin bds_676 := by
  intro b hb; simp only [bds_676, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_457

theorem sub_676 : ∀ b ∈ bds_676, m_676 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_676, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_676 : ∀ b ∈ bds_676, canon b.1 g_676 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_676, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_676 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_676 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_676 : dagCheckRootsF m_676 g_676 bds_676 (dagRefF 0 (dagTraceF m_676 s_676 4 f_676) l_676 0) s_676 4 = true := by decide +kernel
theorem nc_676 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_676 g_676 bds_676 0 (dagTraceF m_676 s_676 4 f_676) l_676) k = true := by omega
theorem lb_676 : LowerBin m_676 s_676 g_676 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_676 sub_676 gl_676 rc_676 nc_676

set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000, 0x30003000, 0x30003000])
def m_681 : Nat := packedNum_143
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000, 0x3000, 0x3000, 0x3000])
def s_681 : List Nat := [packedNum_35, packedNum_144, packedNum_83, 0x3000300030003000]
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x3000, 0x3000])
def g_681 : Nat := packedNum_145
def bds_681 : List (Nat × List Nat × Nat × Nat) := [(m_448, s_448, 4, g_448)]
theorem kn_681 : KnownBin bds_681 := by
  intro b hb; simp only [bds_681, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_448

theorem sub_681 : ∀ b ∈ bds_681, m_681 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_681, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_681 : ∀ b ∈ bds_681, canon b.1 g_681 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_681, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_681 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_681 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_681 : dagCheckRootsF m_681 g_681 bds_681 (dagRefF 0 (dagTraceF m_681 s_681 3 f_681) l_681 0) s_681 3 = true := by decide +kernel
theorem nc_681 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_681 g_681 bds_681 0 (dagTraceF m_681 s_681 3 f_681) l_681) k = true := by omega
theorem lb_681 : LowerBin m_681 s_681 g_681 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_681 sub_681 gl_681 rc_681 nc_681

set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x30300000, 0x30300000, 0x30300000])
def m_682 : Nat := packedNum_146
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300000, 0x300000, 0x300000, 0x300000])
def s_682 : List Nat := [packedNum_37, packedNum_147, packedNum_87, 0x3030000030300000]
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x300000, 0x100000])
def g_682 : Nat := packedNum_148
def bds_682 : List (Nat × List Nat × Nat × Nat) := [(m_449, s_449, 4, g_449)]
theorem kn_682 : KnownBin bds_682 := by
  intro b hb; simp only [bds_682, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_449

theorem sub_682 : ∀ b ∈ bds_682, m_682 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_682, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_682 : ∀ b ∈ bds_682, canon b.1 g_682 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_682, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_682 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_682 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_682 : dagCheckRootsF m_682 g_682 bds_682 (dagRefF 0 (dagTraceF m_682 s_682 4 f_682) l_682 0) s_682 4 = true := by decide +kernel
theorem nc_682 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_682 g_682 bds_682 0 (dagTraceF m_682 s_682 4 f_682) l_682) k = true := by omega
theorem lb_682 : LowerBin m_682 s_682 g_682 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_682 sub_682 gl_682 rc_682 nc_682

set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000, 0x50005000, 0x50005000])
def m_695 : Nat := packedNum_149
def s_695 : List Nat := [packedNum_35, packedNum_20, packedNum_0, 0x5000500050005000]
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10005000, 0x1000, 0x1000])
def g_695 : Nat := packedNum_150
def bds_695 : List (Nat × List Nat × Nat × Nat) := [(m_232, s_232, 4, g_232), (m_314, s_314, 4, g_314), (m_370, s_370, 4, g_370), (m_448, s_448, 4, g_448)]
theorem kn_695 : KnownBin bds_695 := by
  intro b hb; simp only [bds_695, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_232
  · exact lb_314
  · exact lb_370
  · exact lb_448

theorem sub_695 : ∀ b ∈ bds_695, m_695 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_695, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_695 : ∀ b ∈ bds_695, canon b.1 g_695 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_695, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc4c0832, 0x842083e, 0x84e183c, 0x26300932, 0x2e400942, 0xa420a32, 0x3c2e0423, 0x442c3c42, 0x3d423c4e, 0x3e315340, 0x4333f42, 0x603e602e, 0x63416241, 0x74190523, 0x7c187542, 0x7642754e, 0x77428b40, 0x94190533, 0x9741953e, 0xa4290633, 0xa529])
set_option maxRecDepth 10000 in
def f_695 : Nat → Nat × Nat := unpackForestF packedNum_151 6 10
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e00b001, 0x801001e2, 0x10220404, 0x42480889, 0x4989302, 0x89d02b05, 0x13c0780e, 0x27c4f81e, 0x14821840, 0x2a1522a4, 0x662cc15c, 0xd05a0340, 0xb43516a0, 0xe17c0f81, 0xe11c1fc3, 0x8])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0x5c333823, 0x91337123, 0x832a233, 0x1442103e, 0x21321c4e, 0x32322942, 0xc4c3642, 0x2630183c, 0x25302e40, 0x8222d40, 0x40423c2e, 0x2122484e, 0x56314d42, 0x442c5b42, 0x25305340, 0x14225140, 0x4032602e, 0x2922643e, 0x6a414d32, 0x2d306f41, 0x8115140, 0x30217419, 0x79425431, 0x8642814e, 0x7c188f42, 0x8a408b40, 0x94191411, 0x68413421, 0x993e7932, 0x9f418632, 0x40218a40, 0x5831a429, 0x79216c41, 0x8d31a929, 0x9d41])
set_option maxRecDepth 10000 in
def l_695 : Nat → Nat → Option Nat := unpackLinksF packedNum_152 packedNum_153 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_695 : dagCheckRootsF m_695 g_695 bds_695 (dagRefF 43 (dagTraceF m_695 s_695 6 f_695) l_695 0) s_695 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_695_0 : treeBlockF 0 16 (dagCheckNodeF m_695 g_695 bds_695 43 (dagTraceF m_695 s_695 6 f_695) l_695) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_695_1 : treeBlockF 16 32 (dagCheckNodeF m_695 g_695 bds_695 43 (dagTraceF m_695 s_695 6 f_695) l_695) = true := by decide +kernel
theorem nj_695_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_695 g_695 bds_695 43 (dagTraceF m_695 s_695 6 f_695) l_695) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_695_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_695_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_695_2 : treeBlockF 32 43 (dagCheckNodeF m_695 g_695 bds_695 43 (dagTraceF m_695 s_695 6 f_695) l_695) = true := by decide +kernel
theorem nj_695_2 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_695 g_695 bds_695 43 (dagTraceF m_695 s_695 6 f_695) l_695) k = true := block_join nj_695_1 (fun _ h1 h2 => treeBlockF_at nb_695_2 h1 h2)
theorem nc_695 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_695 g_695 bds_695 43 (dagTraceF m_695 s_695 6 f_695) l_695) k = true := nj_695_2
theorem lb_695 : LowerBin m_695 s_695 g_695 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_695 sub_695 gl_695 rc_695 nc_695

set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88008800, 0x88008800, 0x88008800, 0x88008800])
def m_705 : Nat := packedNum_154
def s_705 : List Nat := [packedNum_33, packedNum_23, packedNum_8, 0x8800880088008800]
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8008800, 0x800, 0x800])
def g_705 : Nat := packedNum_155
def bds_705 : List (Nat × List Nat × Nat × Nat) := [(m_238, s_238, 4, g_238), (m_321, s_321, 4, g_321), (m_376, s_376, 4, g_376), (m_434, s_434, 4, g_434)]
theorem kn_705 : KnownBin bds_705 := by
  intro b hb; simp only [bds_705, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_238
  · exact lb_321
  · exact lb_376
  · exact lb_434

theorem sub_705 : ∀ b ∈ bds_705, m_705 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_705, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_705 : ∀ b ∈ bds_705, canon b.1 g_705 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_705, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_705 : Nat → Nat × Nat := unpackForestF packedNum_151 6 10
set_option maxRecDepth 10000 in
def l_705 : Nat → Nat → Option Nat := unpackLinksF packedNum_152 packedNum_153 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_705 : dagCheckRootsF m_705 g_705 bds_705 (dagRefF 43 (dagTraceF m_705 s_705 6 f_705) l_705 0) s_705 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_705_0 : treeBlockF 0 16 (dagCheckNodeF m_705 g_705 bds_705 43 (dagTraceF m_705 s_705 6 f_705) l_705) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_705_1 : treeBlockF 16 32 (dagCheckNodeF m_705 g_705 bds_705 43 (dagTraceF m_705 s_705 6 f_705) l_705) = true := by decide +kernel
theorem nj_705_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_705 g_705 bds_705 43 (dagTraceF m_705 s_705 6 f_705) l_705) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_705_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_705_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_705_2 : treeBlockF 32 43 (dagCheckNodeF m_705 g_705 bds_705 43 (dagTraceF m_705 s_705 6 f_705) l_705) = true := by decide +kernel
theorem nj_705_2 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_705 g_705 bds_705 43 (dagTraceF m_705 s_705 6 f_705) l_705) k = true := block_join nj_705_1 (fun _ h1 h2 => treeBlockF_at nb_705_2 h1 h2)
theorem nc_705 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_705 g_705 bds_705 43 (dagTraceF m_705 s_705 6 f_705) l_705) k = true := nj_705_2
theorem lb_705 : LowerBin m_705 s_705 g_705 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_705 sub_705 gl_705 rc_705 nc_705

set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a000, 0xa000a000, 0xa000a000, 0xa000a000])
def m_709 : Nat := packedNum_156
def s_709 : List Nat := [packedNum_40, packedNum_26, packedNum_12, 0xa000a000a000a000]
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000a000, 0x2000, 0x2000])
def g_709 : Nat := packedNum_157
def bds_709 : List (Nat × List Nat × Nat × Nat) := [(m_241, s_241, 4, g_241), (m_324, s_324, 4, g_324), (m_379, s_379, 4, g_379), (m_457, s_457, 4, g_457)]
theorem kn_709 : KnownBin bds_709 := by
  intro b hb; simp only [bds_709, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_241
  · exact lb_324
  · exact lb_379
  · exact lb_457

theorem sub_709 : ∀ b ∈ bds_709, m_709 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_709, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_709 : ∀ b ∈ bds_709, canon b.1 g_709 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_709, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_709 : Nat → Nat × Nat := unpackForestF packedNum_151 6 10
set_option maxRecDepth 10000 in
def l_709 : Nat → Nat → Option Nat := unpackLinksF packedNum_152 packedNum_153 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_709 : dagCheckRootsF m_709 g_709 bds_709 (dagRefF 43 (dagTraceF m_709 s_709 6 f_709) l_709 0) s_709 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_709_0 : treeBlockF 0 16 (dagCheckNodeF m_709 g_709 bds_709 43 (dagTraceF m_709 s_709 6 f_709) l_709) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_709_1 : treeBlockF 16 32 (dagCheckNodeF m_709 g_709 bds_709 43 (dagTraceF m_709 s_709 6 f_709) l_709) = true := by decide +kernel
theorem nj_709_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_709 g_709 bds_709 43 (dagTraceF m_709 s_709 6 f_709) l_709) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_709_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_709_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_709_2 : treeBlockF 32 43 (dagCheckNodeF m_709 g_709 bds_709 43 (dagTraceF m_709 s_709 6 f_709) l_709) = true := by decide +kernel
theorem nj_709_2 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_709 g_709 bds_709 43 (dagTraceF m_709 s_709 6 f_709) l_709) k = true := block_join nj_709_1 (fun _ h1 h2 => treeBlockF_at nb_709_2 h1 h2)
theorem nc_709 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_709 g_709 bds_709 43 (dagTraceF m_709 s_709 6 f_709) l_709) k = true := nj_709_2
theorem lb_709 : LowerBin m_709 s_709 g_709 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_709 sub_709 gl_709 rc_709 nc_709

def m_735 : Nat := 0x5555555555555555
def s_735 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_735 : Nat := 0x55155515555555
def bds_735 : List (Nat × List Nat × Nat × Nat) := [(m_523, s_523, 5, g_523)]
theorem kn_735 : KnownBin bds_735 := by
  intro b hb; simp only [bds_735, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_523

theorem sub_735 : ∀ b ∈ bds_735, m_735 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_735, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_735 : ∀ b ∈ bds_735, canon b.1 g_735 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_735, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_735 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_735 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_735 : dagCheckRootsF m_735 g_735 bds_735 (dagRefF 0 (dagTraceF m_735 s_735 5 f_735) l_735 0) s_735 5 = true := by decide +kernel
theorem nc_735 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_735 g_735 bds_735 0 (dagTraceF m_735 s_735 5 f_735) l_735) k = true := by omega
theorem lb_735 : LowerBin m_735 s_735 g_735 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_735 sub_735 gl_735 rc_735 nc_735

def m_736 : Nat := 0xaaaaaaaaaaaaaaaa
def s_736 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_736 : Nat := 0xaa2aaa2aaaaaaa
def bds_736 : List (Nat × List Nat × Nat × Nat) := [(m_528, s_528, 5, g_528)]
theorem kn_736 : KnownBin bds_736 := by
  intro b hb; simp only [bds_736, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_528

theorem sub_736 : ∀ b ∈ bds_736, m_736 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_736, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_736 : ∀ b ∈ bds_736, canon b.1 g_736 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_736, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_736 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_736 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_736 : dagCheckRootsF m_736 g_736 bds_736 (dagRefF 0 (dagTraceF m_736 s_736 5 f_736) l_736 0) s_736 5 = true := by decide +kernel
theorem nc_736 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_736 g_736 bds_736 0 (dagTraceF m_736 s_736 5 f_736) l_736) k = true := by omega
theorem lb_736 : LowerBin m_736 s_736 g_736 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_736 sub_736 gl_736 rc_736 nc_736

def m_737 : Nat := 0xcccccccccccccccc
def s_737 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_737 : Nat := 0xcc0ccc0ccccccc
def bds_737 : List (Nat × List Nat × Nat × Nat) := [(m_523, s_523, 5, g_523)]
theorem kn_737 : KnownBin bds_737 := by
  intro b hb; simp only [bds_737, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_523

theorem sub_737 : ∀ b ∈ bds_737, m_737 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_737, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_737 : ∀ b ∈ bds_737, canon b.1 g_737 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_737, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_737 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_737 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_737 : dagCheckRootsF m_737 g_737 bds_737 (dagRefF 0 (dagTraceF m_737 s_737 4 f_737) l_737 0) s_737 4 = true := by decide +kernel
theorem nc_737 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_737 g_737 bds_737 0 (dagTraceF m_737 s_737 4 f_737) l_737) k = true := by omega
theorem lb_737 : LowerBin m_737 s_737 g_737 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_737 sub_737 gl_737 rc_737 nc_737

def m_738 : Nat := 0xf0f0f0f0f0f0f0f0
def s_738 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_738 : Nat := 0xf030f030f0f0f0
def bds_738 : List (Nat × List Nat × Nat × Nat) := [(m_524, s_524, 5, g_524)]
theorem kn_738 : KnownBin bds_738 := by
  intro b hb; simp only [bds_738, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_524

theorem sub_738 : ∀ b ∈ bds_738, m_738 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_738, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_738 : ∀ b ∈ bds_738, canon b.1 g_738 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_738, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_738 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_738 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_738 : dagCheckRootsF m_738 g_738 bds_738 (dagRefF 0 (dagTraceF m_738 s_738 4 f_738) l_738 0) s_738 4 = true := by decide +kernel
theorem nc_738 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_738 g_738 bds_738 0 (dagTraceF m_738 s_738 4 f_738) l_738) k = true := by omega
theorem lb_738 : LowerBin m_738 s_738 g_738 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_738 sub_738 gl_738 rc_738 nc_738

def m_739 : Nat := 0xff00ff00ff00ff00
def s_739 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_739 : Nat := 0x3f003f00ff00
def bds_739 : List (Nat × List Nat × Nat × Nat) := [(m_525, s_525, 5, g_525)]
theorem kn_739 : KnownBin bds_739 := by
  intro b hb; simp only [bds_739, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_525

theorem sub_739 : ∀ b ∈ bds_739, m_739 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_739, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_739 : ∀ b ∈ bds_739, canon b.1 g_739 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_739, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_739 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_739 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_739 : dagCheckRootsF m_739 g_739 bds_739 (dagRefF 0 (dagTraceF m_739 s_739 4 f_739) l_739 0) s_739 4 = true := by decide +kernel
theorem nc_739 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_739 g_739 bds_739 0 (dagTraceF m_739 s_739 4 f_739) l_739) k = true := by omega
theorem lb_739 : LowerBin m_739 s_739 g_739 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_739 sub_739 gl_739 rc_739 nc_739

set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x0, 0x55555555])
def m_746 : Nat := packedNum_158
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x0, 0x5555])
def s_746 : List Nat := [packedNum_159, packedNum_160, packedNum_161, packedNum_162, 0x55555555]
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15555555, 0x0, 0x5151515])
def g_746 : Nat := packedNum_163
def bds_746 : List (Nat × List Nat × Nat × Nat) := [(m_570, s_570, 5, g_570)]
theorem kn_746 : KnownBin bds_746 := by
  intro b hb; simp only [bds_746, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_570

theorem sub_746 : ∀ b ∈ bds_746, m_746 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_746, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_746 : ∀ b ∈ bds_746, canon b.1 g_746 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_746, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_746 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_746 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_746 : dagCheckRootsF m_746 g_746 bds_746 (dagRefF 0 (dagTraceF m_746 s_746 5 f_746) l_746 0) s_746 5 = true := by decide +kernel
theorem nc_746 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_746 g_746 bds_746 0 (dagTraceF m_746 s_746 5 f_746) l_746) k = true := by omega
theorem lb_746 : LowerBin m_746 s_746 g_746 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_746 sub_746 gl_746 rc_746 nc_746

set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0x0, 0xaaaaaaaa])
def m_747 : Nat := packedNum_164
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0x0, 0xaaaa])
def s_747 : List Nat := [packedNum_165, packedNum_166, packedNum_167, packedNum_168, 0xaaaaaaaa]
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2aaaaaaa, 0x0, 0x2a2a])
def g_747 : Nat := packedNum_169
def bds_747 : List (Nat × List Nat × Nat × Nat) := [(m_574, s_574, 5, g_574)]
theorem kn_747 : KnownBin bds_747 := by
  intro b hb; simp only [bds_747, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_574

theorem sub_747 : ∀ b ∈ bds_747, m_747 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_747, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_747 : ∀ b ∈ bds_747, canon b.1 g_747 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_747, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_747 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_747 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_747 : dagCheckRootsF m_747 g_747 bds_747 (dagRefF 0 (dagTraceF m_747 s_747 5 f_747) l_747 0) s_747 5 = true := by decide +kernel
theorem nc_747 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_747 g_747 bds_747 0 (dagTraceF m_747 s_747 5 f_747) l_747) k = true := by omega
theorem lb_747 : LowerBin m_747 s_747 g_747 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_747 sub_747 gl_747 rc_747 nc_747

set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0x0, 0xcccccccc])
def m_748 : Nat := packedNum_170
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0x0, 0xcccc])
def s_748 : List Nat := [packedNum_171, packedNum_172, packedNum_173, packedNum_174, 0xcccccccc]
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xccccccc, 0x0, 0x4040c0c])
def g_748 : Nat := packedNum_175
def bds_748 : List (Nat × List Nat × Nat × Nat) := [(m_574, s_574, 5, g_574)]
theorem kn_748 : KnownBin bds_748 := by
  intro b hb; simp only [bds_748, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_574

theorem sub_748 : ∀ b ∈ bds_748, m_748 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_748, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_748 : ∀ b ∈ bds_748, canon b.1 g_748 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_748, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_748 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_748 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_748 : dagCheckRootsF m_748 g_748 bds_748 (dagRefF 0 (dagTraceF m_748 s_748 5 f_748) l_748 0) s_748 5 = true := by decide +kernel
theorem nc_748 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_748 g_748 bds_748 0 (dagTraceF m_748 s_748 5 f_748) l_748) k = true := by omega
theorem lb_748 : LowerBin m_748 s_748 g_748 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_748 sub_748 gl_748 rc_748 nc_748

set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0x0, 0xf0f0f0f0])
def m_749 : Nat := packedNum_176
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0x0, 0xf0f0])
def s_749 : List Nat := [packedNum_42, packedNum_177, packedNum_178, packedNum_179, 0xf0f0f0f0]
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30f0f0f0, 0x0, 0x103030])
def g_749 : Nat := packedNum_180
def bds_749 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314), (m_570, s_570, 5, g_570), (m_575, s_575, 5, g_575), (m_583, s_583, 4, g_583), (m_584, s_584, 5, g_584)]
theorem kn_749 : KnownBin bds_749 := by
  intro b hb; simp only [bds_749, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_314
  · exact lb_570
  · exact lb_575
  · exact lb_583
  · exact lb_584

theorem sub_749 : ∀ b ∈ bds_749, m_749 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_749, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_749 : ∀ b ∈ bds_749, canon b.1 g_749 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_749, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9086601f, 0x43741a20, 0xdd932a98, 0x43f21])
set_option maxRecDepth 10000 in
def f_749 : Nat → Nat × Nat := unpackForestF packedNum_181 3 10
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x870a8601, 0x489121d3, 0x24])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x710cc01f, 0x3f70ed03, 0xc3420920, 0x1a4c5530])
set_option maxRecDepth 10000 in
def l_749 : Nat → Nat → Option Nat := unpackLinksF packedNum_182 packedNum_183 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_749 : dagCheckRootsF m_749 g_749 bds_749 (dagRefF 9 (dagTraceF m_749 s_749 6 f_749) l_749 0) s_749 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_749_0 : treeBlockF 0 9 (dagCheckNodeF m_749 g_749 bds_749 9 (dagTraceF m_749 s_749 6 f_749) l_749) = true := by decide +kernel
theorem nc_749 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_749 g_749 bds_749 9 (dagTraceF m_749 s_749 6 f_749) l_749) k = true := fun _ h1 h2 => treeBlockF_at nb_749_0 h1 h2
theorem lb_749 : LowerBin m_749 s_749 g_749 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_749 sub_749 gl_749 rc_749 nc_749

set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0x0, 0xff00ff00])
def m_750 : Nat := packedNum_184
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0x0, 0xff00])
def s_750 : List Nat := [packedNum_47, packedNum_185, packedNum_186, packedNum_187, 0xff00ff00]
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3f00ff00, 0x0, 0x5003f00])
def g_750 : Nat := packedNum_188
def bds_750 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314), (m_571, s_571, 5, g_571), (m_576, s_576, 5, g_576), (m_580, s_580, 5, g_580), (m_583, s_583, 4, g_583), (m_586, s_586, 4, g_586), (m_587, s_587, 4, g_587)]
theorem kn_750 : KnownBin bds_750 := by
  intro b hb; simp only [bds_750, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_314
  · exact lb_571
  · exact lb_576
  · exact lb_580
  · exact lb_583
  · exact lb_586
  · exact lb_587

theorem sub_750 : ∀ b ∈ bds_750, m_750 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_750, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_750 : ∀ b ∈ bds_750, canon b.1 g_750 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_750, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_750 : Nat → Nat × Nat := unpackForestF 0xa4841701f 2 10
set_option maxRecDepth 10000 in
def l_750 : Nat → Nat → Option Nat := unpackLinksF 0xd59 0xa4841701f 3 1 10 2 2
set_option maxHeartbeats 0 in
theorem rc_750 : dagCheckRootsF m_750 g_750 bds_750 (dagRefF 3 (dagTraceF m_750 s_750 6 f_750) l_750 0) s_750 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_750_0 : treeBlockF 0 3 (dagCheckNodeF m_750 g_750 bds_750 3 (dagTraceF m_750 s_750 6 f_750) l_750) = true := by decide +kernel
theorem nc_750 : ∀ k, 0 ≤ k → k < 3 → (dagCheckNodeF m_750 g_750 bds_750 3 (dagTraceF m_750 s_750 6 f_750) l_750) k = true := fun _ h1 h2 => treeBlockF_at nb_750_0 h1 h2
theorem lb_750 : LowerBin m_750 s_750 g_750 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_750 sub_750 gl_750 rc_750 nc_750

set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0x0, 0xffff0000])
def m_751 : Nat := packedNum_189
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0x0, 0xff0000])
def s_751 : List Nat := [packedNum_52, packedNum_190, packedNum_191, packedNum_192, 0xffff0000]
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3fff0000, 0x0, 0x5150000])
def g_751 : Nat := packedNum_193
def bds_751 : List (Nat × List Nat × Nat × Nat) := [(m_572, s_572, 5, g_572), (m_581, s_581, 4, g_581), (m_584, s_584, 5, g_584), (m_586, s_586, 4, g_586)]
theorem kn_751 : KnownBin bds_751 := by
  intro b hb; simp only [bds_751, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_572
  · exact lb_581
  · exact lb_584
  · exact lb_586

theorem sub_751 : ∀ b ∈ bds_751, m_751 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_751, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_751 : ∀ b ∈ bds_751, canon b.1 g_751 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_751, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8105c01f, 0x5c106ca4, 0x94c10dd0, 0x605c10ed, 0x537113])
set_option maxRecDepth 10000 in
def f_751 : Nat → Nat × Nat := unpackForestF packedNum_194 4 10
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x180e4701, 0x51a12644, 0xb162c])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb105c01f, 0x3b50dcc1, 0x9379135c, 0x105c2922, 0x205c653])
set_option maxRecDepth 10000 in
def l_751 : Nat → Nat → Option Nat := unpackLinksF packedNum_195 packedNum_196 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_751 : dagCheckRootsF m_751 g_751 bds_751 (dagRefF 11 (dagTraceF m_751 s_751 6 f_751) l_751 0) s_751 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_751_0 : treeBlockF 0 11 (dagCheckNodeF m_751 g_751 bds_751 11 (dagTraceF m_751 s_751 6 f_751) l_751) = true := by decide +kernel
theorem nc_751 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_751 g_751 bds_751 11 (dagTraceF m_751 s_751 6 f_751) l_751) k = true := fun _ h1 h2 => treeBlockF_at nb_751_0 h1 h2
theorem lb_751 : LowerBin m_751 s_751 g_751 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_751 sub_751 gl_751 rc_751 nc_751

set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff])
def m_752 : Nat := packedNum_197
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff])
def s_752 : List Nat := [packedNum_198, packedNum_199, packedNum_200, packedNum_201, packedNum_202]
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5153f3f])
def g_752 : Nat := packedNum_203
def bds_752 : List (Nat × List Nat × Nat × Nat) := [(m_587, s_587, 4, g_587)]
theorem kn_752 : KnownBin bds_752 := by
  intro b hb; simp only [bds_752, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_587

theorem sub_752 : ∀ b ∈ bds_752, m_752 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_752, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_752 : ∀ b ∈ bds_752, canon b.1 g_752 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_752, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_752 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_752 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_752 : dagCheckRootsF m_752 g_752 bds_752 (dagRefF 0 (dagTraceF m_752 s_752 4 f_752) l_752 0) s_752 4 = true := by decide +kernel
theorem nc_752 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_752 g_752 bds_752 0 (dagTraceF m_752 s_752 4 f_752) l_752) k = true := by omega
theorem lb_752 : LowerBin m_752 s_752 g_752 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_752 sub_752 gl_752 rc_752 nc_752

set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555, 0x5555, 0x5555])
def m_756 : Nat := packedNum_204
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1111, 0x1111, 0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x505, 0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55, 0x55, 0x55, 0x55])
def s_756 : List Nat := [packedNum_205, packedNum_206, packedNum_207, packedNum_162, 0x555500005555]
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x1555, 0x1515])
def g_756 : Nat := packedNum_208
def bds_756 : List (Nat × List Nat × Nat × Nat) := [(m_605, s_605, 5, g_605)]
theorem kn_756 : KnownBin bds_756 := by
  intro b hb; simp only [bds_756, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_605

theorem sub_756 : ∀ b ∈ bds_756, m_756 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_756, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_756 : ∀ b ∈ bds_756, canon b.1 g_756 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_756, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_756 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_756 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_756 : dagCheckRootsF m_756 g_756 bds_756 (dagRefF 0 (dagTraceF m_756 s_756 5 f_756) l_756 0) s_756 5 = true := by decide +kernel
theorem nc_756 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_756 g_756 bds_756 0 (dagTraceF m_756 s_756 5 f_756) l_756) k = true := by omega
theorem lb_756 : LowerBin m_756 s_756 g_756 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_756 sub_756 gl_756 rc_756 nc_756

set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa, 0xaaaa, 0xaaaa])
def m_757 : Nat := packedNum_209
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222, 0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a, 0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa, 0xaa, 0xaa])
def s_757 : List Nat := [packedNum_210, packedNum_211, packedNum_212, packedNum_168, 0xaaaa0000aaaa]
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0x2aaa, 0x2a2a])
def g_757 : Nat := packedNum_213
def bds_757 : List (Nat × List Nat × Nat × Nat) := [(m_610, s_610, 5, g_610)]
theorem kn_757 : KnownBin bds_757 := by
  intro b hb; simp only [bds_757, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_610

theorem sub_757 : ∀ b ∈ bds_757, m_757 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_757, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_757 : ∀ b ∈ bds_757, canon b.1 g_757 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_757, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_757 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_757 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_757 : dagCheckRootsF m_757 g_757 bds_757 (dagRefF 0 (dagTraceF m_757 s_757 5 f_757) l_757 0) s_757 5 = true := by decide +kernel
theorem nc_757 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_757 g_757 bds_757 0 (dagTraceF m_757 s_757 5 f_757) l_757) k = true := by omega
theorem lb_757 : LowerBin m_757 s_757 g_757 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_757 sub_757 gl_757 rc_757 nc_757

set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc, 0xcccc, 0xcccc])
def m_758 : Nat := packedNum_214
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c, 0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc, 0xcc, 0xcc])
def s_758 : List Nat := [packedNum_101, packedNum_215, packedNum_216, packedNum_174, 0xcccc0000cccc]
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xccc, 0xc0c])
def g_758 : Nat := packedNum_217
def bds_758 : List (Nat × List Nat × Nat × Nat) := [(m_605, s_605, 5, g_605)]
theorem kn_758 : KnownBin bds_758 := by
  intro b hb; simp only [bds_758, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_605

theorem sub_758 : ∀ b ∈ bds_758, m_758 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_758, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_758 : ∀ b ∈ bds_758, canon b.1 g_758 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_758, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_758 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_758 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_758 : dagCheckRootsF m_758 g_758 bds_758 (dagRefF 0 (dagTraceF m_758 s_758 4 f_758) l_758 0) s_758 4 = true := by decide +kernel
theorem nc_758 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_758 g_758 bds_758 0 (dagTraceF m_758 s_758 4 f_758) l_758) k = true := by omega
theorem lb_758 : LowerBin m_758 s_758 g_758 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_758 sub_758 gl_758 rc_758 nc_758

set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0xf0f0, 0xf0f0])
def m_759 : Nat := packedNum_218
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0, 0xf0, 0xf0])
def s_759 : List Nat := [packedNum_106, packedNum_219, packedNum_220, packedNum_179, 0xf0f00000f0f0]
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0x30f0, 0x3030])
def g_759 : Nat := packedNum_221
def bds_759 : List (Nat × List Nat × Nat × Nat) := [(m_606, s_606, 5, g_606)]
theorem kn_759 : KnownBin bds_759 := by
  intro b hb; simp only [bds_759, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_606

theorem sub_759 : ∀ b ∈ bds_759, m_759 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_759, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_759 : ∀ b ∈ bds_759, canon b.1 g_759 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_759, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_759 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_759 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_759 : dagCheckRootsF m_759 g_759 bds_759 (dagRefF 0 (dagTraceF m_759 s_759 4 f_759) l_759 0) s_759 4 = true := by decide +kernel
theorem nc_759 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_759 g_759 bds_759 0 (dagTraceF m_759 s_759 4 f_759) l_759) k = true := by omega
theorem lb_759 : LowerBin m_759 s_759 g_759 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_759 sub_759 gl_759 rc_759 nc_759

set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00, 0xff00, 0xff00])
def m_760 : Nat := packedNum_222
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300, 0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00, 0xf00, 0xf00])
def s_760 : List Nat := [packedNum_110, packedNum_223, packedNum_224, packedNum_187, 0xff000000ff00]
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0x3f00, 0x3f00])
def g_760 : Nat := packedNum_225
def bds_760 : List (Nat × List Nat × Nat × Nat) := [(m_607, s_607, 5, g_607)]
theorem kn_760 : KnownBin bds_760 := by
  intro b hb; simp only [bds_760, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_607

theorem sub_760 : ∀ b ∈ bds_760, m_760 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_760, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_760 : ∀ b ∈ bds_760, canon b.1 g_760 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_760, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_760 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_760 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_760 : dagCheckRootsF m_760 g_760 bds_760 (dagRefF 0 (dagTraceF m_760 s_760 4 f_760) l_760 0) s_760 4 = true := by decide +kernel
theorem nc_760 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_760 g_760 bds_760 0 (dagTraceF m_760 s_760 4 f_760) l_760) k = true := by omega
theorem lb_760 : LowerBin m_760 s_760 g_760 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_760 sub_760 gl_760 rc_760 nc_760

set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303, 0x3030303, 0x3030303])
def m_771 : Nat := packedNum_226
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010101, 0x1010101, 0x1010101, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003, 0x30003, 0x30003, 0x30003])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x303, 0x303, 0x303, 0x303])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x0, 0x3030303])
def s_771 : List Nat := [packedNum_227, packedNum_228, packedNum_229, packedNum_230, 0x303030303030303]
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x30303, 0x1010303])
def g_771 : Nat := packedNum_231
def bds_771 : List (Nat × List Nat × Nat × Nat) := [(m_648, s_648, 5, g_648)]
theorem kn_771 : KnownBin bds_771 := by
  intro b hb; simp only [bds_771, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_648

theorem sub_771 : ∀ b ∈ bds_771, m_771 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_771, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_771 : ∀ b ∈ bds_771, canon b.1 g_771 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_771, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_771 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_771 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_771 : dagCheckRootsF m_771 g_771 bds_771 (dagRefF 0 (dagTraceF m_771 s_771 5 f_771) l_771 0) s_771 5 = true := by decide +kernel
theorem nc_771 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_771 g_771 bds_771 0 (dagTraceF m_771 s_771 5 f_771) l_771) k = true := by omega
theorem lb_771 : LowerBin m_771 s_771 g_771 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_771 sub_771 gl_771 rc_771 nc_771

set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000, 0xf0f0000, 0xf0f0000])
def m_776 : Nat := packedNum_232
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x5050000, 0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000, 0xf0000, 0xf0000])
def s_776 : List Nat := [packedNum_233, packedNum_128, packedNum_234, packedNum_191, 0xf0f00000f0f0000]
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0000, 0x5050000])
def g_776 : Nat := packedNum_235
def bds_776 : List (Nat × List Nat × Nat × Nat) := [(m_650, s_650, 4, g_650)]
theorem kn_776 : KnownBin bds_776 := by
  intro b hb; simp only [bds_776, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_650

theorem sub_776 : ∀ b ∈ bds_776, m_776 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_776, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_776 : ∀ b ∈ bds_776, canon b.1 g_776 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_776, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_776 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_776 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_776 : dagCheckRootsF m_776 g_776 bds_776 (dagRefF 0 (dagTraceF m_776 s_776 3 f_776) l_776 0) s_776 3 = true := by decide +kernel
theorem nc_776 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_776 g_776 bds_776 0 (dagTraceF m_776 s_776 3 f_776) l_776) k = true := by omega
theorem lb_776 : LowerBin m_776 s_776 g_776 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_776 sub_776 gl_776 rc_776 nc_776

set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111, 0x11111111, 0x11111111])
def m_779 : Nat := packedNum_236
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x110011, 0x110011, 0x110011, 0x110011])
def s_779 : List Nat := [packedNum_227, packedNum_237, packedNum_205, packedNum_159, 0x1111111111111111]
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x111111, 0x1111111])
def g_779 : Nat := packedNum_238
def bds_779 : List (Nat × List Nat × Nat × Nat) := [(m_671, s_671, 5, g_671)]
theorem kn_779 : KnownBin bds_779 := by
  intro b hb; simp only [bds_779, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_671

theorem sub_779 : ∀ b ∈ bds_779, m_779 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_779, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_779 : ∀ b ∈ bds_779, canon b.1 g_779 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_779, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_779 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_779 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_779 : dagCheckRootsF m_779 g_779 bds_779 (dagRefF 0 (dagTraceF m_779 s_779 5 f_779) l_779 0) s_779 5 = true := by decide +kernel
theorem nc_779 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_779 g_779 bds_779 0 (dagTraceF m_779 s_779 5 f_779) l_779) k = true := by omega
theorem lb_779 : LowerBin m_779 s_779 g_779 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_779 sub_779 gl_779 rc_779 nc_779

set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030, 0x30303030, 0x30303030])
def m_781 : Nat := packedNum_239
set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030, 0x300030, 0x300030])
def s_781 : List Nat := [packedNum_133, packedNum_240, packedNum_219, packedNum_177, 0x3030303030303030]
set_option maxRecDepth 10000 in
def packedNum_241 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x303030, 0x103030])
def g_781 : Nat := packedNum_241
def bds_781 : List (Nat × List Nat × Nat × Nat) := [(m_448, s_448, 4, g_448), (m_671, s_671, 5, g_671), (m_676, s_676, 5, g_676), (m_681, s_681, 4, g_681), (m_682, s_682, 5, g_682)]
theorem kn_781 : KnownBin bds_781 := by
  intro b hb; simp only [bds_781, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_448
  · exact lb_671
  · exact lb_676
  · exact lb_681
  · exact lb_682

theorem sub_781 : ∀ b ∈ bds_781, m_781 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_781, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_781 : ∀ b ∈ bds_781, canon b.1 g_781 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_781, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_242 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd082601f, 0x41742220, 0xdd922c70, 0x41f20])
set_option maxRecDepth 10000 in
def f_781 : Nat → Nat × Nat := unpackForestF packedNum_242 3 10
set_option maxRecDepth 10000 in
def packedNum_243 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7104c01f, 0x1f706d01, 0xc4420d20, 0x1a4858e0])
set_option maxRecDepth 10000 in
def l_781 : Nat → Nat → Option Nat := unpackLinksF packedNum_182 packedNum_243 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_781 : dagCheckRootsF m_781 g_781 bds_781 (dagRefF 9 (dagTraceF m_781 s_781 6 f_781) l_781 0) s_781 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_781_0 : treeBlockF 0 9 (dagCheckNodeF m_781 g_781 bds_781 9 (dagTraceF m_781 s_781 6 f_781) l_781) = true := by decide +kernel
theorem nc_781 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_781 g_781 bds_781 9 (dagTraceF m_781 s_781 6 f_781) l_781) k = true := fun _ h1 h2 => treeBlockF_at nb_781_0 h1 h2
theorem lb_781 : LowerBin m_781 s_781 g_781 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_781 sub_781 gl_781 rc_781 nc_781

set_option maxRecDepth 10000 in
def packedNum_244 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300, 0x33003300, 0x33003300])
def m_782 : Nat := packedNum_244
set_option maxRecDepth 10000 in
def packedNum_245 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100, 0x11001100, 0x11001100])
def s_782 : List Nat := [packedNum_245, packedNum_123, packedNum_223, packedNum_185, 0x3300330033003300]
set_option maxRecDepth 10000 in
def packedNum_246 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x3300, 0x1003300])
def g_782 : Nat := packedNum_246
def bds_782 : List (Nat × List Nat × Nat × Nat) := [(m_649, s_649, 5, g_649)]
theorem kn_782 : KnownBin bds_782 := by
  intro b hb; simp only [bds_782, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_649

theorem sub_782 : ∀ b ∈ bds_782, m_782 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_782, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_782 : ∀ b ∈ bds_782, canon b.1 g_782 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_782, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_782 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_782 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_782 : dagCheckRootsF m_782 g_782 bds_782 (dagRefF 0 (dagTraceF m_782 s_782 5 f_782) l_782 0) s_782 5 = true := by decide +kernel
theorem nc_782 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_782 g_782 bds_782 0 (dagTraceF m_782 s_782 5 f_782) l_782) k = true := by omega
theorem lb_782 : LowerBin m_782 s_782 g_782 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_782 sub_782 gl_782 rc_782 nc_782

set_option maxRecDepth 10000 in
def packedNum_247 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000, 0x33330000, 0x33330000])
def m_783 : Nat := packedNum_247
set_option maxRecDepth 10000 in
def packedNum_248 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000, 0x330000, 0x330000])
def s_783 : List Nat := [packedNum_136, packedNum_128, packedNum_248, packedNum_190, 0x3333000033330000]
set_option maxRecDepth 10000 in
def packedNum_249 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x330000, 0x1110000])
def g_783 : Nat := packedNum_249
def bds_783 : List (Nat × List Nat × Nat × Nat) := [(m_673, s_673, 5, g_673)]
theorem kn_783 : KnownBin bds_783 := by
  intro b hb; simp only [bds_783, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_673

theorem sub_783 : ∀ b ∈ bds_783, m_783 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_783, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_783 : ∀ b ∈ bds_783, canon b.1 g_783 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_783, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_783 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_783 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_783 : dagCheckRootsF m_783 g_783 bds_783 (dagRefF 0 (dagTraceF m_783 s_783 5 f_783) l_783 0) s_783 5 = true := by decide +kernel
theorem nc_783 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_783 g_783 bds_783 0 (dagTraceF m_783 s_783 5 f_783) l_783) k = true := by omega
theorem lb_783 : LowerBin m_783 s_783 g_783 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_783 sub_783 gl_783 rc_783 nc_783

set_option maxRecDepth 10000 in
def packedNum_250 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444, 0x44444444, 0x44444444])
def m_786 : Nat := packedNum_250
set_option maxRecDepth 10000 in
def packedNum_251 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404, 0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_252 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044, 0x440044, 0x440044])
def s_786 : List Nat := [packedNum_251, packedNum_252, packedNum_101, packedNum_171, 0x4444444444444444]
set_option maxRecDepth 10000 in
def packedNum_253 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444444, 0x440444, 0x4040404])
def g_786 : Nat := packedNum_253
def bds_786 : List (Nat × List Nat × Nat × Nat) := [(m_523, s_523, 5, g_523)]
theorem kn_786 : KnownBin bds_786 := by
  intro b hb; simp only [bds_786, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_523

theorem sub_786 : ∀ b ∈ bds_786, m_786 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_786, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_786 : ∀ b ∈ bds_786, canon b.1 g_786 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_786, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_786 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_786 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_786 : dagCheckRootsF m_786 g_786 bds_786 (dagRefF 0 (dagTraceF m_786 s_786 5 f_786) l_786 0) s_786 5 = true := by decide +kernel
theorem nc_786 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_786 g_786 bds_786 0 (dagTraceF m_786 s_786 5 f_786) l_786) k = true := by omega
theorem lb_786 : LowerBin m_786 s_786 g_786 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_786 sub_786 gl_786 rc_786 nc_786

set_option maxRecDepth 10000 in
def packedNum_254 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050, 0x50505050, 0x50505050])
def m_787 : Nat := packedNum_254
set_option maxRecDepth 10000 in
def packedNum_255 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050, 0x500050, 0x500050])
def s_787 : List Nat := [packedNum_133, packedNum_255, packedNum_106, packedNum_42, 0x5050505050505050]
set_option maxRecDepth 10000 in
def packedNum_256 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10505050, 0x501050, 0x101010])
def g_787 : Nat := packedNum_256
def bds_787 : List (Nat × List Nat × Nat × Nat) := [(m_695, s_695, 7, g_695)]
theorem kn_787 : KnownBin bds_787 := by
  intro b hb; simp only [bds_787, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_695

theorem sub_787 : ∀ b ∈ bds_787, m_787 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_787, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_787 : ∀ b ∈ bds_787, canon b.1 g_787 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_787, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_787 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_787 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_787 : dagCheckRootsF m_787 g_787 bds_787 (dagRefF 0 (dagTraceF m_787 s_787 7 f_787) l_787 0) s_787 7 = true := by decide +kernel
theorem nc_787 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_787 g_787 bds_787 0 (dagTraceF m_787 s_787 7 f_787) l_787) k = true := by omega
theorem lb_787 : LowerBin m_787 s_787 g_787 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_787 sub_787 gl_787 rc_787 nc_787

set_option maxRecDepth 10000 in
def packedNum_257 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500, 0x55005500, 0x55005500])
def m_788 : Nat := packedNum_257
set_option maxRecDepth 10000 in
def packedNum_258 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500, 0x5000500, 0x5000500])
def s_788 : List Nat := [packedNum_245, packedNum_258, packedNum_110, packedNum_47, 0x5500550055005500]
set_option maxRecDepth 10000 in
def packedNum_259 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15005500, 0x1500, 0x5001500])
def g_788 : Nat := packedNum_259
def bds_788 : List (Nat × List Nat × Nat × Nat) := [(m_695, s_695, 7, g_695)]
theorem kn_788 : KnownBin bds_788 := by
  intro b hb; simp only [bds_788, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_695

theorem sub_788 : ∀ b ∈ bds_788, m_788 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_788, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_788 : ∀ b ∈ bds_788, canon b.1 g_788 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_788, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_788 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_788 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_788 : dagCheckRootsF m_788 g_788 bds_788 (dagRefF 0 (dagTraceF m_788 s_788 7 f_788) l_788 0) s_788 7 = true := by decide +kernel
theorem nc_788 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_788 g_788 bds_788 0 (dagTraceF m_788 s_788 7 f_788) l_788) k = true := by omega
theorem lb_788 : LowerBin m_788 s_788 g_788 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_788 sub_788 gl_788 rc_788 nc_788

set_option maxRecDepth 10000 in
def packedNum_260 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000, 0x55550000, 0x55550000])
def m_789 : Nat := packedNum_260
set_option maxRecDepth 10000 in
def packedNum_261 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000, 0x550000, 0x550000])
def s_789 : List Nat := [packedNum_136, packedNum_233, packedNum_261, packedNum_52, 0x5555000055550000]
set_option maxRecDepth 10000 in
def packedNum_262 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15550000, 0x550000, 0x5150000])
def g_789 : Nat := packedNum_262
def bds_789 : List (Nat × List Nat × Nat × Nat) := [(m_572, s_572, 5, g_572)]
theorem kn_789 : KnownBin bds_789 := by
  intro b hb; simp only [bds_789, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_572

theorem sub_789 : ∀ b ∈ bds_789, m_789 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_789, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_789 : ∀ b ∈ bds_789, canon b.1 g_789 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_789, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_789 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_789 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_789 : dagCheckRootsF m_789 g_789 bds_789 (dagRefF 0 (dagTraceF m_789 s_789 5 f_789) l_789 0) s_789 5 = true := by decide +kernel
theorem nc_789 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_789 g_789 bds_789 0 (dagTraceF m_789 s_789 5 f_789) l_789) k = true := by omega
theorem lb_789 : LowerBin m_789 s_789 g_789 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_789 sub_789 gl_789 rc_789 nc_789

set_option maxRecDepth 10000 in
def packedNum_263 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x88888888, 0x88888888, 0x88888888])
def m_792 : Nat := packedNum_263
set_option maxRecDepth 10000 in
def packedNum_264 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080808, 0x8080808, 0x8080808, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_265 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880088, 0x880088, 0x880088, 0x880088])
def s_792 : List Nat := [packedNum_264, packedNum_265, packedNum_114, packedNum_57, 0x8888888888888888]
set_option maxRecDepth 10000 in
def packedNum_266 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888888, 0x880888, 0x808])
def g_792 : Nat := packedNum_266
def bds_792 : List (Nat × List Nat × Nat × Nat) := [(m_705, s_705, 7, g_705)]
theorem kn_792 : KnownBin bds_792 := by
  intro b hb; simp only [bds_792, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_705

theorem sub_792 : ∀ b ∈ bds_792, m_792 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_792, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_792 : ∀ b ∈ bds_792, canon b.1 g_792 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_792, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_792 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_792 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_792 : dagCheckRootsF m_792 g_792 bds_792 (dagRefF 0 (dagTraceF m_792 s_792 7 f_792) l_792 0) s_792 7 = true := by decide +kernel
theorem nc_792 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_792 g_792 bds_792 0 (dagTraceF m_792 s_792 7 f_792) l_792) k = true := by omega
theorem lb_792 : LowerBin m_792 s_792 g_792 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_792 sub_792 gl_792 rc_792 nc_792

set_option maxRecDepth 10000 in
def packedNum_267 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0a0, 0xa0a0a0a0, 0xa0a0a0a0])
def m_793 : Nat := packedNum_267
set_option maxRecDepth 10000 in
def packedNum_268 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a0, 0xa000a0, 0xa000a0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_269 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0, 0xa0a0, 0xa0a0, 0xa0a0])
def s_793 : List Nat := [packedNum_139, packedNum_268, packedNum_269, packedNum_62, 0xa0a0a0a0a0a0a0a0]
set_option maxRecDepth 10000 in
def packedNum_270 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20a0a0a0, 0xa020a0, 0x2020])
def g_793 : Nat := packedNum_270
def bds_793 : List (Nat × List Nat × Nat × Nat) := [(m_709, s_709, 7, g_709)]
theorem kn_793 : KnownBin bds_793 := by
  intro b hb; simp only [bds_793, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_709

theorem sub_793 : ∀ b ∈ bds_793, m_793 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_793, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_793 : ∀ b ∈ bds_793, canon b.1 g_793 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_793, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_793 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_793 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_793 : dagCheckRootsF m_793 g_793 bds_793 (dagRefF 0 (dagTraceF m_793 s_793 7 f_793) l_793 0) s_793 7 = true := by decide +kernel
theorem nc_793 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_793 g_793 bds_793 0 (dagTraceF m_793 s_793 7 f_793) l_793) k = true := by omega
theorem lb_793 : LowerBin m_793 s_793 g_793 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_793 sub_793 gl_793 rc_793 nc_793

set_option maxRecDepth 10000 in
def packedNum_271 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xaa00aa00, 0xaa00aa00, 0xaa00aa00])
def m_794 : Nat := packedNum_271
set_option maxRecDepth 10000 in
def packedNum_272 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x22002200, 0x22002200, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_273 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0xa000a00, 0xa000a00, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_274 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0xaa00, 0xaa00, 0xaa00])
def s_794 : List Nat := [packedNum_272, packedNum_273, packedNum_274, packedNum_67, 0xaa00aa00aa00aa00]
set_option maxRecDepth 10000 in
def packedNum_275 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a00aa00, 0x2a00, 0x2a00])
def g_794 : Nat := packedNum_275
def bds_794 : List (Nat × List Nat × Nat × Nat) := [(m_705, s_705, 7, g_705)]
theorem kn_794 : KnownBin bds_794 := by
  intro b hb; simp only [bds_794, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_705

theorem sub_794 : ∀ b ∈ bds_794, m_794 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_794, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_794 : ∀ b ∈ bds_794, canon b.1 g_794 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_794, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_794 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_794 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_794 : dagCheckRootsF m_794 g_794 bds_794 (dagRefF 0 (dagTraceF m_794 s_794 7 f_794) l_794 0) s_794 7 = true := by decide +kernel
theorem nc_794 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_794 g_794 bds_794 0 (dagTraceF m_794 s_794 7 f_794) l_794) k = true := by omega
theorem lb_794 : LowerBin m_794 s_794 g_794 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_794 sub_794 gl_794 rc_794 nc_794

set_option maxRecDepth 10000 in
def packedNum_276 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0xcc00cc00, 0xcc00cc00, 0xcc00cc00])
def m_799 : Nat := packedNum_276
set_option maxRecDepth 10000 in
def packedNum_277 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x44004400, 0x44004400, 0x44004400])
set_option maxRecDepth 10000 in
def packedNum_278 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c00, 0xc000c00, 0xc000c00, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_279 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00, 0xcc00, 0xcc00, 0xcc00])
def s_799 : List Nat := [packedNum_277, packedNum_278, packedNum_279, packedNum_72, 0xcc00cc00cc00cc00]
set_option maxRecDepth 10000 in
def packedNum_280 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00cc00, 0xc00, 0x4000c00])
def g_799 : Nat := packedNum_280
def bds_799 : List (Nat × List Nat × Nat × Nat) := [(m_705, s_705, 7, g_705)]
theorem kn_799 : KnownBin bds_799 := by
  intro b hb; simp only [bds_799, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_705

theorem sub_799 : ∀ b ∈ bds_799, m_799 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_799, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_799 : ∀ b ∈ bds_799, canon b.1 g_799 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_799, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_799 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_799 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_799 : dagCheckRootsF m_799 g_799 bds_799 (dagRefF 0 (dagTraceF m_799 s_799 7 f_799) l_799 0) s_799 7 = true := by decide +kernel
theorem nc_799 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_799 g_799 bds_799 0 (dagTraceF m_799 s_799 7 f_799) l_799) k = true := by omega
theorem lb_799 : LowerBin m_799 s_799 g_799 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_799 sub_799 gl_799 rc_799 nc_799

set_option maxRecDepth 10000 in
def packedNum_281 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc0000, 0xcccc0000, 0xcccc0000, 0xcccc0000])
def m_800 : Nat := packedNum_281
set_option maxRecDepth 10000 in
def packedNum_282 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44440000, 0x44440000, 0x44440000, 0x44440000])
set_option maxRecDepth 10000 in
def packedNum_283 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0000, 0xc0c0000, 0xc0c0000, 0xc0c0000])
set_option maxRecDepth 10000 in
def packedNum_284 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc0000, 0xcc0000, 0xcc0000, 0xcc0000])
def s_800 : List Nat := [packedNum_282, packedNum_283, packedNum_284, packedNum_77, 0xcccc0000cccc0000]
set_option maxRecDepth 10000 in
def packedNum_285 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xccc0000, 0xcc0000, 0x4040000])
def g_800 : Nat := packedNum_285
def bds_800 : List (Nat × List Nat × Nat × Nat) := [(m_581, s_581, 4, g_581)]
theorem kn_800 : KnownBin bds_800 := by
  intro b hb; simp only [bds_800, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_581

theorem sub_800 : ∀ b ∈ bds_800, m_800 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_800, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_800 : ∀ b ∈ bds_800, canon b.1 g_800 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_800, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_800 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_800 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_800 : dagCheckRootsF m_800 g_800 bds_800 (dagRefF 0 (dagTraceF m_800 s_800 4 f_800) l_800 0) s_800 4 = true := by decide +kernel
theorem nc_800 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_800 g_800 bds_800 0 (dagTraceF m_800 s_800 4 f_800) l_800) k = true := by omega
theorem lb_800 : LowerBin m_800 s_800 g_800 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_800 sub_800 gl_800 rc_800 nc_800

set_option maxRecDepth 10000 in
def packedNum_286 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000, 0xf000f000, 0xf000f000])
def m_803 : Nat := packedNum_286
set_option maxRecDepth 10000 in
def packedNum_287 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000, 0xf000, 0xf000])
def s_803 : List Nat := [packedNum_149, packedNum_143, packedNum_287, packedNum_82, 0xf000f000f000f000]
set_option maxRecDepth 10000 in
def packedNum_288 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000f000, 0x3000, 0x3000])
def g_803 : Nat := packedNum_288
def bds_803 : List (Nat × List Nat × Nat × Nat) := [(m_695, s_695, 7, g_695)]
theorem kn_803 : KnownBin bds_803 := by
  intro b hb; simp only [bds_803, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_695

theorem sub_803 : ∀ b ∈ bds_803, m_803 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_803, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_803 : ∀ b ∈ bds_803, canon b.1 g_803 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_803, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_803 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_803 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_803 : dagCheckRootsF m_803 g_803 bds_803 (dagRefF 0 (dagTraceF m_803 s_803 6 f_803) l_803 0) s_803 6 = true := by decide +kernel
theorem nc_803 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_803 g_803 bds_803 0 (dagTraceF m_803 s_803 6 f_803) l_803) k = true := by omega
theorem lb_803 : LowerBin m_803 s_803 g_803 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_803 sub_803 gl_803 rc_803 nc_803

set_option maxRecDepth 10000 in
def packedNum_289 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0xf0f00000, 0xf0f00000, 0xf0f00000])
def m_804 : Nat := packedNum_289
set_option maxRecDepth 10000 in
def packedNum_290 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x50500000, 0x50500000, 0x50500000])
set_option maxRecDepth 10000 in
def packedNum_291 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00000, 0xf00000, 0xf00000, 0xf00000])
def s_804 : List Nat := [packedNum_290, packedNum_146, packedNum_291, packedNum_86, 0xf0f00000f0f00000]
set_option maxRecDepth 10000 in
def packedNum_292 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30f00000, 0xf00000, 0x100000])
def g_804 : Nat := packedNum_292
def bds_804 : List (Nat × List Nat × Nat × Nat) := [(m_584, s_584, 5, g_584)]
theorem kn_804 : KnownBin bds_804 := by
  intro b hb; simp only [bds_804, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_584

theorem sub_804 : ∀ b ∈ bds_804, m_804 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_804, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_804 : ∀ b ∈ bds_804, canon b.1 g_804 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_804, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_804 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_804 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_804 : dagCheckRootsF m_804 g_804 bds_804 (dagRefF 0 (dagTraceF m_804 s_804 5 f_804) l_804 0) s_804 5 = true := by decide +kernel
theorem nc_804 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_804 g_804 bds_804 0 (dagTraceF m_804 s_804 5 f_804) l_804) k = true := by omega
theorem lb_804 : LowerBin m_804 s_804 g_804 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_804 sub_804 gl_804 rc_804 nc_804

set_option maxRecDepth 10000 in
def packedNum_293 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff000000, 0xff000000, 0xff000000, 0xff000000])
def m_807 : Nat := packedNum_293
set_option maxRecDepth 10000 in
def packedNum_294 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55000000, 0x55000000, 0x55000000, 0x55000000])
set_option maxRecDepth 10000 in
def packedNum_295 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33000000, 0x33000000, 0x33000000, 0x33000000])
set_option maxRecDepth 10000 in
def packedNum_296 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000000, 0xf000000, 0xf000000, 0xf000000])
def s_807 : List Nat := [packedNum_294, packedNum_295, packedNum_296, packedNum_90, 0xff000000ff000000]
def g_807 : Nat := packedNum_94
def bds_807 : List (Nat × List Nat × Nat × Nat) := [(m_586, s_586, 4, g_586)]
theorem kn_807 : KnownBin bds_807 := by
  intro b hb; simp only [bds_807, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_586

theorem sub_807 : ∀ b ∈ bds_807, m_807 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_807, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_807 : ∀ b ∈ bds_807, canon b.1 g_807 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_807, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_807 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_807 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_807 : dagCheckRootsF m_807 g_807 bds_807 (dagRefF 0 (dagTraceF m_807 s_807 4 f_807) l_807 0) s_807 4 = true := by decide +kernel
theorem nc_807 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_807 g_807 bds_807 0 (dagTraceF m_807 s_807 4 f_807) l_807) k = true := by omega
theorem lb_807 : LowerBin m_807 s_807 g_807 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_807 sub_807 gl_807 rc_807 nc_807

set_option maxRecDepth 10000 in
def packedNum_297 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff00, 0xff00ff00])
def m_809 : Nat := packedNum_297
set_option maxRecDepth 10000 in
def packedNum_298 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_299 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_300 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_301 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00, 0xff00])
def s_809 : List Nat := [packedNum_298, packedNum_299, packedNum_300, packedNum_301, packedNum_95]
def g_809 : Nat := packedNum_100
def bds_809 : List (Nat × List Nat × Nat × Nat) := [(m_587, s_587, 4, g_587)]
theorem kn_809 : KnownBin bds_809 := by
  intro b hb; simp only [bds_809, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_587

theorem sub_809 : ∀ b ∈ bds_809, m_809 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_809, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_809 : ∀ b ∈ bds_809, canon b.1 g_809 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_809, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_809 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_809 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_809 : dagCheckRootsF m_809 g_809 bds_809 (dagRefF 0 (dagTraceF m_809 s_809 4 f_809) l_809 0) s_809 4 = true := by decide +kernel
theorem nc_809 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_809 g_809 bds_809 0 (dagTraceF m_809 s_809 4 f_809) l_809) k = true := by omega
theorem lb_809 : LowerBin m_809 s_809 g_809 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_809 sub_809 gl_809 rc_809 nc_809

def m_812 : Nat := 0xffffffffffffffff
def s_812 : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def g_812 : Nat := 0xff3fff3fffffff
def bds_812 : List (Nat × List Nat × Nat × Nat) := [(m_735, s_735, 6, g_735)]
theorem kn_812 : KnownBin bds_812 := by
  intro b hb; simp only [bds_812, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_735

theorem sub_812 : ∀ b ∈ bds_812, m_812 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_812, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_812 : ∀ b ∈ bds_812, canon b.1 g_812 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_812, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_812 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_812 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_812 : dagCheckRootsF m_812 g_812 bds_812 (dagRefF 0 (dagTraceF m_812 s_812 5 f_812) l_812 0) s_812 5 = true := by decide +kernel
theorem nc_812 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_812 g_812 bds_812 0 (dagTraceF m_812 s_812 5 f_812) l_812) k = true := by omega
theorem lb_812 : LowerBin m_812 s_812 g_812 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_812 sub_812 gl_812 rc_812 nc_812

set_option maxRecDepth 10000 in
def packedNum_302 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff])
def m_813 : Nat := packedNum_302
set_option maxRecDepth 10000 in
def packedNum_303 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_304 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_305 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_306 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0x0, 0xffff])
def s_813 : List Nat := [packedNum_158, packedNum_303, packedNum_304, packedNum_305, packedNum_306, 0xffffffff]
set_option maxRecDepth 10000 in
def packedNum_307 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3fffffff, 0x0, 0x5153f3f])
def g_813 : Nat := packedNum_307
def bds_813 : List (Nat × List Nat × Nat × Nat) := [(m_574, s_574, 5, g_574), (m_746, s_746, 6, g_746), (m_747, s_747, 6, g_747), (m_748, s_748, 6, g_748), (m_749, s_749, 7, g_749), (m_750, s_750, 7, g_750), (m_751, s_751, 7, g_751), (m_752, s_752, 5, g_752)]
theorem kn_813 : KnownBin bds_813 := by
  intro b hb; simp only [bds_813, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_574
  · exact lb_746
  · exact lb_747
  · exact lb_748
  · exact lb_749
  · exact lb_750
  · exact lb_751
  · exact lb_752

theorem sub_813 : ∀ b ∈ bds_813, m_813 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_813, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_813 : ∀ b ∈ bds_813, canon b.1 g_813 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_813, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_308 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6544703f, 0xea5ce5c8, 0x45544ba5, 0x45d])
set_option maxRecDepth 10000 in
def f_813 : Nat → Nat × Nat := unpackForestF packedNum_308 2 10
set_option maxRecDepth 10000 in
def packedNum_309 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x882ac601, 0x51a1424c, 0x2c])
set_option maxRecDepth 10000 in
def packedNum_310 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb111c03f, 0x5d715584, 0x25c21960, 0x4e5c5979, 0x847315])
set_option maxRecDepth 10000 in
def l_813 : Nat → Nat → Option Nat := unpackLinksF packedNum_309 packedNum_310 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_813 : dagCheckRootsF m_813 g_813 bds_813 (dagRefF 9 (dagTraceF m_813 s_813 8 f_813) l_813 0) s_813 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_813_0 : treeBlockF 0 9 (dagCheckNodeF m_813 g_813 bds_813 9 (dagTraceF m_813 s_813 8 f_813) l_813) = true := by decide +kernel
theorem nc_813 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_813 g_813 bds_813 9 (dagTraceF m_813 s_813 8 f_813) l_813) k = true := fun _ h1 h2 => treeBlockF_at nb_813_0 h1 h2
theorem lb_813 : LowerBin m_813 s_813 g_813 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_813 sub_813 gl_813 rc_813 nc_813

set_option maxRecDepth 10000 in
def packedNum_311 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff])
def m_814 : Nat := packedNum_311
set_option maxRecDepth 10000 in
def packedNum_312 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_313 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_314 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff, 0xff, 0xff])
def s_814 : List Nat := [packedNum_204, packedNum_312, packedNum_313, packedNum_314, packedNum_306, 0xffff0000ffff]
set_option maxRecDepth 10000 in
def packedNum_315 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0x3fff, 0x3f3f])
def g_814 : Nat := packedNum_315
def bds_814 : List (Nat × List Nat × Nat × Nat) := [(m_756, s_756, 6, g_756)]
theorem kn_814 : KnownBin bds_814 := by
  intro b hb; simp only [bds_814, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_756

theorem sub_814 : ∀ b ∈ bds_814, m_814 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_814, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_814 : ∀ b ∈ bds_814, canon b.1 g_814 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_814, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_814 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_814 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_814 : dagCheckRootsF m_814 g_814 bds_814 (dagRefF 0 (dagTraceF m_814 s_814 5 f_814) l_814 0) s_814 5 = true := by decide +kernel
theorem nc_814 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_814 g_814 bds_814 0 (dagTraceF m_814 s_814 5 f_814) l_814) k = true := by omega
theorem lb_814 : LowerBin m_814 s_814 g_814 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_814 sub_814 gl_814 rc_814 nc_814

set_option maxRecDepth 10000 in
def packedNum_316 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333])
def m_817 : Nat := packedNum_316
set_option maxRecDepth 10000 in
def packedNum_317 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033, 0x330033, 0x330033])
def s_817 : List Nat := [packedNum_236, packedNum_226, packedNum_317, packedNum_312, packedNum_303, 0x3333333333333333]
set_option maxRecDepth 10000 in
def packedNum_318 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x333333, 0x1113333])
def g_817 : Nat := packedNum_318
def bds_817 : List (Nat × List Nat × Nat × Nat) := [(m_781, s_781, 7, g_781)]
theorem kn_817 : KnownBin bds_817 := by
  intro b hb; simp only [bds_817, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_781

theorem sub_817 : ∀ b ∈ bds_817, m_817 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_817, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_817 : ∀ b ∈ bds_817, canon b.1 g_817 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_817, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_817 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_817 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_817 : dagCheckRootsF m_817 g_817 bds_817 (dagRefF 0 (dagTraceF m_817 s_817 7 f_817) l_817 0) s_817 7 = true := by decide +kernel
theorem nc_817 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_817 g_817 bds_817 0 (dagTraceF m_817 s_817 7 f_817) l_817) k = true := by omega
theorem lb_817 : LowerBin m_817 s_817 g_817 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_817 sub_817 gl_817 rc_817 nc_817

set_option maxRecDepth 10000 in
def packedNum_319 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555])
def m_818 : Nat := packedNum_319
set_option maxRecDepth 10000 in
def packedNum_320 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505, 0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_321 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055, 0x550055, 0x550055])
def s_818 : List Nat := [packedNum_236, packedNum_320, packedNum_321, packedNum_204, packedNum_158, 0x5555555555555555]
set_option maxRecDepth 10000 in
def packedNum_322 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15555555, 0x551555, 0x5151515])
def g_818 : Nat := packedNum_322
def bds_818 : List (Nat × List Nat × Nat × Nat) := [(m_523, s_523, 5, g_523), (m_524, s_524, 5, g_524), (m_525, s_525, 5, g_525), (m_570, s_570, 5, g_570), (m_572, s_572, 5, g_572), (m_605, s_605, 5, g_605), (m_673, s_673, 5, g_673), (m_735, s_735, 6, g_735), (m_746, s_746, 6, g_746), (m_756, s_756, 6, g_756), (m_779, s_779, 6, g_779), (m_786, s_786, 6, g_786), (m_787, s_787, 8, g_787), (m_788, s_788, 8, g_788), (m_789, s_789, 6, g_789)]
theorem kn_818 : KnownBin bds_818 := by
  intro b hb; simp only [bds_818, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_523
  · exact lb_524
  · exact lb_525
  · exact lb_570
  · exact lb_572
  · exact lb_605
  · exact lb_673
  · exact lb_735
  · exact lb_746
  · exact lb_756
  · exact lb_779
  · exact lb_786
  · exact lb_787
  · exact lb_788
  · exact lb_789

theorem sub_818 : ∀ b ∈ bds_818, m_818 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_818, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_818 : ∀ b ∈ bds_818, canon b.1 g_818 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_818, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_323 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c003f, 0xec10370, 0x9c203c04, 0x106b041, 0x113b0e0b, 0x367049ac, 0x44161c01, 0xc1815060, 0x205c587, 0x8e08230, 0x96082482, 0xa0826020, 0x8081b209, 0x81f2e07, 0x8270208c, 0x2b364c40, 0x13a0b808, 0x3e910ea3, 0x20bd0036, 0x14d12440, 0x51202e02, 0x13143481, 0x39444e06, 0x14b4c51d, 0x594c53d3, 0x95a55931, 0x215d226, 0x9818161, 0xdb1826c6, 0x7c085b60, 0xdb159021, 0xc0190248, 0x3370511, 0x54760b1d, 0xb740ddd8, 0x740fdd03, 0x20c40927, 0xd820b588, 0xae0b6882, 0x4092f024, 0x9538e0a, 0x610255c, 0x190256e5, 0x40257e60, 0x294e745, 0x9528244, 0x1840a57a, 0x86a02ea6, 0xeb019a65, 0xa5f0296])
set_option maxRecDepth 10000 in
def f_818 : Nat → Nat × Nat := unpackForestF packedNum_323 7 11
set_option maxRecDepth 10000 in
def packedNum_324 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x27038001, 0x4014003, 0x42142042, 0x61441440, 0x4c24824, 0x50050050, 0xc05c0506, 0x5c05c05, 0x5c15c05c, 0x5e15e0, 0x36206016, 0x6a168162, 0xe16e06c1, 0x7037006, 0x80276576, 0x40840840, 0x18408408, 0x86186084, 0x900884, 0x9009009, 0x92090190, 0x85980923, 0xa60a229, 0xa60a60a6, 0xe0a64a60, 0xae0ae0a, 0xae1ae0ae, 0x1b00b00, 0x1b23b20b, 0xbc0ba1b8, 0xc00bc2, 0xc62c03c, 0xce0ca2ca, 0xce0ce0])
set_option maxRecDepth 10000 in
def packedNum_325 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c003f, 0x6c78170, 0x8cc01f2c, 0xcd027320, 0x82f380a, 0x8574614d, 0x5f6816d7, 0x76e48da8, 0x8a4ae012, 0x54e312f, 0x56e49579, 0x4e695f96, 0xe92579e9, 0xc25fae96, 0x83b040de, 0x6b0a19c1, 0xb104ec30, 0x14d9c4a6, 0xe0b0203c, 0x4a0213c0, 0xf058700e, 0x60441c1, 0x82301a15, 0x248228e0, 0x60269609, 0xe2a9a0a2, 0x2e4b8b81, 0xa0b8d931, 0x8c441233, 0x1020213c, 0x100363e9, 0x202e4491, 0x2694a151, 0x474c50d7, 0xf5452d49, 0x58565594, 0x5113818, 0x19169565, 0x81816158, 0x1926c629, 0xb15966db, 0x3970065, 0x2972510f, 0x7740ccf8, 0x7c0ede83, 0x60b1f83f, 0xc5e0547, 0x82135882, 0x6236886d, 0x50618e0a, 0x82398066, 0x225c1844, 0x49d15039, 0xa2952824, 0x61845013, 0x8aa961a, 0x46a02e16, 0x2b019160])
set_option maxRecDepth 10000 in
def l_818 : Nat → Nat → Option Nat := unpackLinksF packedNum_324 packedNum_325 12 5 11 7 6
set_option maxHeartbeats 0 in
theorem rc_818 : dagCheckRootsF m_818 g_818 bds_818 (dagRefF 89 (dagTraceF m_818 s_818 9 f_818) l_818 0) s_818 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_818_0 : treeBlockF 0 16 (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_818_1 : treeBlockF 16 32 (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) = true := by decide +kernel
theorem nj_818_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_818_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_818_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_818_2 : treeBlockF 32 48 (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) = true := by decide +kernel
theorem nj_818_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) k = true := block_join nj_818_1 (fun _ h1 h2 => treeBlockF_at nb_818_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_818_3 : treeBlockF 48 64 (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) = true := by decide +kernel
theorem nj_818_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) k = true := block_join nj_818_2 (fun _ h1 h2 => treeBlockF_at nb_818_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_818_4 : treeBlockF 64 80 (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) = true := by decide +kernel
theorem nj_818_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) k = true := block_join nj_818_3 (fun _ h1 h2 => treeBlockF_at nb_818_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_818_5 : treeBlockF 80 89 (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) = true := by decide +kernel
theorem nj_818_5 : ∀ k, 0 ≤ k → k < 89 → (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) k = true := block_join nj_818_4 (fun _ h1 h2 => treeBlockF_at nb_818_5 h1 h2)
theorem nc_818 : ∀ k, 0 ≤ k → k < 89 → (dagCheckNodeF m_818 g_818 bds_818 89 (dagTraceF m_818 s_818 9 f_818) l_818) k = true := nj_818_5
theorem lb_818 : LowerBin m_818 s_818 g_818 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_818 sub_818 gl_818 rc_818 nc_818

set_option maxRecDepth 10000 in
def packedNum_326 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa])
def m_819 : Nat := packedNum_326
set_option maxRecDepth 10000 in
def packedNum_327 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_328 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_329 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa, 0xaa00aa, 0xaa00aa])
def s_819 : List Nat := [packedNum_327, packedNum_328, packedNum_329, packedNum_209, packedNum_164, 0xaaaaaaaaaaaaaaaa]
set_option maxRecDepth 10000 in
def packedNum_330 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2aaaaaaa, 0xaa2aaa, 0x2a2a])
def g_819 : Nat := packedNum_330
def bds_819 : List (Nat × List Nat × Nat × Nat) := [(m_792, s_792, 8, g_792)]
theorem kn_819 : KnownBin bds_819 := by
  intro b hb; simp only [bds_819, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_792

theorem sub_819 : ∀ b ∈ bds_819, m_819 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_819, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_819 : ∀ b ∈ bds_819, canon b.1 g_819 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_819, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_819 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_819 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_819 : dagCheckRootsF m_819 g_819 bds_819 (dagRefF 0 (dagTraceF m_819 s_819 8 f_819) l_819 0) s_819 8 = true := by decide +kernel
theorem nc_819 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_819 g_819 bds_819 0 (dagTraceF m_819 s_819 8 f_819) l_819) k = true := by omega
theorem lb_819 : LowerBin m_819 s_819 g_819 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_819 sub_819 gl_819 rc_819 nc_819

set_option maxRecDepth 10000 in
def packedNum_331 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc])
def m_820 : Nat := packedNum_331
set_option maxRecDepth 10000 in
def packedNum_332 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c, 0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_333 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc, 0xcc00cc, 0xcc00cc])
def s_820 : List Nat := [packedNum_250, packedNum_332, packedNum_333, packedNum_214, packedNum_170, 0xcccccccccccccccc]
set_option maxRecDepth 10000 in
def packedNum_334 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xccccccc, 0xcc0ccc, 0x4040c0c])
def g_820 : Nat := packedNum_334
def bds_820 : List (Nat × List Nat × Nat × Nat) := [(m_792, s_792, 8, g_792)]
theorem kn_820 : KnownBin bds_820 := by
  intro b hb; simp only [bds_820, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_792

theorem sub_820 : ∀ b ∈ bds_820, m_820 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_820, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_820 : ∀ b ∈ bds_820, canon b.1 g_820 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_820, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_820 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_820 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_820 : dagCheckRootsF m_820 g_820 bds_820 (dagRefF 0 (dagTraceF m_820 s_820 8 f_820) l_820 0) s_820 8 = true := by decide +kernel
theorem nc_820 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_820 g_820 bds_820 0 (dagTraceF m_820 s_820 8 f_820) l_820) k = true := by omega
theorem lb_820 : LowerBin m_820 s_820 g_820 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_820 sub_820 gl_820 rc_820 nc_820

set_option maxRecDepth 10000 in
def packedNum_335 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0])
def m_821 : Nat := packedNum_335
set_option maxRecDepth 10000 in
def packedNum_336 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0, 0xf000f0, 0xf000f0])
def s_821 : List Nat := [packedNum_254, packedNum_239, packedNum_336, packedNum_218, packedNum_176, 0xf0f0f0f0f0f0f0f0]
set_option maxRecDepth 10000 in
def packedNum_337 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30f0f0f0, 0xf030f0, 0x103030])
def g_821 : Nat := packedNum_337
def bds_821 : List (Nat × List Nat × Nat × Nat) := [(m_524, s_524, 5, g_524), (m_584, s_584, 5, g_584), (m_606, s_606, 5, g_606), (m_682, s_682, 5, g_682), (m_695, s_695, 7, g_695), (m_738, s_738, 5, g_738), (m_749, s_749, 7, g_749), (m_759, s_759, 5, g_759), (m_781, s_781, 7, g_781), (m_787, s_787, 8, g_787), (m_793, s_793, 8, g_793), (m_803, s_803, 7, g_803), (m_804, s_804, 6, g_804)]
theorem kn_821 : KnownBin bds_821 := by
  intro b hb; simp only [bds_821, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_524
  · exact lb_584
  · exact lb_606
  · exact lb_682
  · exact lb_695
  · exact lb_738
  · exact lb_749
  · exact lb_759
  · exact lb_781
  · exact lb_787
  · exact lb_793
  · exact lb_803
  · exact lb_804

theorem sub_821 : ∀ b ∈ bds_821, m_821 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_821, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_821 : ∀ b ∈ bds_821, canon b.1 g_821 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_821, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_338 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4098003f, 0x76040dc0, 0x203c020, 0xc0740829, 0x1e070680, 0x1816830, 0xa088140d, 0x22030350, 0xa1a17034, 0x80440607, 0x11418220, 0xd130b80c, 0x8298305, 0x782c0b0, 0xa0b04416, 0x4178582, 0xa5d1b0a2, 0x80082f8d, 0x22763c9, 0x5b001153, 0x4c049488, 0x9192a232, 0x207c09af, 0x5f272bc0, 0xc041193b, 0xb2620209, 0xa2161522, 0x458578b4, 0x59532c4a, 0x530c40c1, 0x2318c062, 0xd49495b5, 0x5c020ac, 0xf1c15237, 0x70948e0a, 0x51370bc, 0x44f0a49e, 0x372a6785, 0xd299ba31, 0x5084090d, 0x9bb52422, 0xc9100417, 0x23010868, 0x12416240, 0x90a89211, 0x1d2402e4, 0x900bd35, 0x40374f6c, 0x8ed201da, 0x6484a290, 0x50952a12, 0x2560213d, 0x1ab94957, 0xb4064049, 0x335a288, 0x7174162e, 0x5c06eba1, 0x1db0450, 0x56b80fd7, 0x80943012, 0xc0f19409, 0x1466088c, 0x1982a340, 0x6248cc1b, 0xbb601c6, 0xdc92194, 0x28196e4b, 0x111c40f3, 0xc65036e4, 0x940fba12, 0x2d8ec4f1, 0xdb293776, 0x290d949, 0xa447b052, 0xb1f419bd, 0x7e0b8fc0, 0x4a03e837, 0x7efa0ee0, 0xa4f7d0])
set_option maxRecDepth 10000 in
def f_821 : Nat → Nat × Nat := unpackForestF packedNum_338 8 11
set_option maxRecDepth 10000 in
def packedNum_339 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xea01d001, 0x1811800, 0x21119819, 0x22220220, 0x42402402, 0x28028024, 0x90290281, 0x22d02942, 0x3402f52d, 0x51341340, 0x3903633, 0x3b039239, 0xf03c33b1, 0x4303f43, 0x44243143, 0x60460460, 0x14934634, 0x4d04d04c, 0x204d54d0, 0x35205205, 0x55755052, 0x6005c4, 0x6046006, 0x64064064, 0x55650641, 0x6a06a06, 0x6b06a16a, 0xa07556ba, 0x37b17a17, 0x7f27f07c, 0x11810810, 0x8348218, 0x87287087, 0x93890890, 0x28c48c08, 0x92092090, 0x30930921, 0xc9329309, 0xa70a1695, 0x90a90a72, 0xa92a90a, 0xb10ab6ab, 0x51b14b10, 0x1b64b60b, 0xbf0bb4ba, 0xf0bf0bf0, 0x4c20bf3b, 0xc80c62c2, 0x90c81c80, 0x2c90c90c, 0xc9])
set_option maxRecDepth 10000 in
def packedNum_340 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4098003f, 0x464c07c0, 0x95027290, 0xa0bcd815, 0x4f470868, 0xd6491ab0, 0x4286c64a, 0x27bd2436, 0x6040de11, 0x28520307, 0x17854298, 0xb1d0be34, 0x80a98f93, 0x6be44948, 0xe8203c25, 0x10078180, 0x350905a, 0x103c1e86, 0x1208a221, 0xc1a0a05d, 0x88140d01, 0x381c0b0, 0xa1102816, 0x440e0b81, 0x2c16080, 0x781a0d, 0x1a0985c1, 0x82611038, 0xb83c1605, 0x15060220, 0xc142d832, 0x4c2e0705, 0x4ba36144, 0xa45d1c, 0x3c980503, 0x86c04278, 0x805c9e0d, 0x1e0ba42d, 0x9511926, 0xd8425449, 0x9395e1c0, 0x64c4a1af, 0x52302a65, 0x8b0a91a3, 0xf4a45c57, 0xc169442, 0x858500c4, 0x7a403229, 0x484ce301, 0x13525258, 0xdc171995, 0x24676178, 0x89f9531f, 0x8294d011, 0x21446a4, 0x78e0a902, 0x3a4a4725, 0xa09e051, 0xa27a524e, 0x1e16c3e2, 0xb10812, 0x6c3a0787, 0x10c941f0, 0x50448c91, 0x17240230, 0xe9c0bd30, 0x883b5006, 0x4ec8091a, 0x1524767e, 0x241629a5, 0xa894111, 0xe0d86c4b, 0x140b0249, 0x8210b058, 0xe824968b, 0x90609a8, 0x3627b60, 0x7a9a0f0f, 0x2a1264f0, 0x24c55495, 0x49572564, 0x5680cac1, 0xb288800e, 0x1bae0335, 0xec20ed7c, 0xe82c6207, 0x141782e2, 0xf520a6c1, 0x1408ab85, 0x2eca04c, 0xdb80196d, 0xea07dcc0, 0x3722042, 0x45041d98, 0x7826ea61, 0x81e3c93b, 0xa8ce1119, 0x3506c690, 0xc4a1ac92, 0x18680280, 0x1b00e038, 0xb020d00d, 0x30118306, 0x104b150, 0x7a586e49, 0x78180eb, 0xa3126ce2, 0xc8222193, 0x2580c481, 0x1213074, 0xd805154b, 0x92c74050, 0xb1d89e38, 0x7b052ee5, 0x12222039, 0x6efa0cdf, 0xc103b800, 0xc0b20c1f, 0x407f0b8f, 0xc9409c09, 0x5007])
set_option maxRecDepth 10000 in
def l_821 : Nat → Nat → Option Nat := unpackLinksF packedNum_339 packedNum_340 12 4 11 8 5
set_option maxHeartbeats 0 in
theorem rc_821 : dagCheckRootsF m_821 g_821 bds_821 (dagRefF 133 (dagTraceF m_821 s_821 9 f_821) l_821 0) s_821 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_821_0 : treeBlockF 0 16 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_821_1 : treeBlockF 16 32 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
theorem nj_821_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_821_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_821_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_821_2 : treeBlockF 32 48 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
theorem nj_821_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := block_join nj_821_1 (fun _ h1 h2 => treeBlockF_at nb_821_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_821_3 : treeBlockF 48 64 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
theorem nj_821_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := block_join nj_821_2 (fun _ h1 h2 => treeBlockF_at nb_821_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_821_4 : treeBlockF 64 80 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
theorem nj_821_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := block_join nj_821_3 (fun _ h1 h2 => treeBlockF_at nb_821_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_821_5 : treeBlockF 80 96 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
theorem nj_821_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := block_join nj_821_4 (fun _ h1 h2 => treeBlockF_at nb_821_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_821_6 : treeBlockF 96 112 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
theorem nj_821_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := block_join nj_821_5 (fun _ h1 h2 => treeBlockF_at nb_821_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_821_7 : treeBlockF 112 128 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
theorem nj_821_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := block_join nj_821_6 (fun _ h1 h2 => treeBlockF_at nb_821_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_821_8 : treeBlockF 128 133 (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) = true := by decide +kernel
theorem nj_821_8 : ∀ k, 0 ≤ k → k < 133 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := block_join nj_821_7 (fun _ h1 h2 => treeBlockF_at nb_821_8 h1 h2)
theorem nc_821 : ∀ k, 0 ≤ k → k < 133 → (dagCheckNodeF m_821 g_821 bds_821 133 (dagTraceF m_821 s_821 9 f_821) l_821) k = true := nj_821_8
theorem lb_821 : LowerBin m_821 s_821 g_821 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_821 sub_821 gl_821 rc_821 nc_821

set_option maxRecDepth 10000 in
def packedNum_341 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00, 0xff00ff00, 0xff00ff00])
def m_822 : Nat := packedNum_341
set_option maxRecDepth 10000 in
def packedNum_342 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00, 0xf000f00, 0xf000f00])
def s_822 : List Nat := [packedNum_257, packedNum_244, packedNum_342, packedNum_222, packedNum_184, 0xff00ff00ff00ff00]
set_option maxRecDepth 10000 in
def packedNum_343 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3f00ff00, 0x3f00, 0x5003f00])
def g_822 : Nat := packedNum_343
def bds_822 : List (Nat × List Nat × Nat × Nat) := [(m_525, s_525, 5, g_525), (m_586, s_586, 4, g_586), (m_607, s_607, 5, g_607), (m_649, s_649, 5, g_649), (m_695, s_695, 7, g_695), (m_739, s_739, 5, g_739), (m_750, s_750, 7, g_750), (m_760, s_760, 5, g_760), (m_782, s_782, 6, g_782), (m_788, s_788, 8, g_788), (m_794, s_794, 8, g_794), (m_799, s_799, 8, g_799), (m_803, s_803, 7, g_803), (m_807, s_807, 5, g_807), (m_809, s_809, 5, g_809)]
theorem kn_822 : KnownBin bds_822 := by
  intro b hb; simp only [bds_822, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_525
  · exact lb_586
  · exact lb_607
  · exact lb_649
  · exact lb_695
  · exact lb_739
  · exact lb_750
  · exact lb_760
  · exact lb_782
  · exact lb_788
  · exact lb_794
  · exact lb_799
  · exact lb_803
  · exact lb_807
  · exact lb_809

theorem sub_822 : ∀ b ∈ bds_822, m_822 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_822, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_822 : ∀ b ∈ bds_822, canon b.1 g_822 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_822, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_344 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1026003f, 0x81b840c8, 0x7c24680, 0x99040fc2, 0x4a113e08, 0x90207c90, 0x6593e2c1, 0x1c0b8104, 0x802d389a, 0xc8c50242, 0x827391c9, 0xd6152620, 0x1e0415aa, 0xc5805cc0, 0xf6c13308, 0xdd252082, 0x7c0b8248, 0xf0330268, 0x495be06d, 0x120190])
set_option maxRecDepth 10000 in
def f_822 : Nat → Nat × Nat := unpackForestF packedNum_344 6 11
set_option maxRecDepth 10000 in
def packedNum_345 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9606001, 0x400f13c, 0x5004010, 0x30449104, 0x681374c1, 0x1c0701a2, 0x170dc070, 0xc203801f, 0x408c6308, 0x9da7090e, 0x2e0b82d1, 0xc02e2b8])
set_option maxRecDepth 10000 in
def packedNum_346 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1026003f, 0x4119407c, 0x56a0273, 0x91b80bd7, 0x65192b78, 0xf060dc20, 0x4303f141, 0x104f8726, 0x48251234, 0x84f8b064, 0x2e08111, 0x4b872447, 0x313c9a16, 0xb5347292, 0x4490a00, 0x15262782, 0x44182cd6, 0x905cc01e, 0xc13348c5, 0x25240126, 0x8b08f9d, 0x32f81708, 0x8c406e10, 0xd039481, 0xc806604d, 0x4c18])
set_option maxRecDepth 10000 in
def l_822 : Nat → Nat → Option Nat := unpackLinksF packedNum_345 packedNum_346 10 4 11 6 5
set_option maxHeartbeats 0 in
theorem rc_822 : dagCheckRootsF m_822 g_822 bds_822 (dagRefF 37 (dagTraceF m_822 s_822 9 f_822) l_822 0) s_822 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_822_0 : treeBlockF 0 16 (dagCheckNodeF m_822 g_822 bds_822 37 (dagTraceF m_822 s_822 9 f_822) l_822) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_822_1 : treeBlockF 16 32 (dagCheckNodeF m_822 g_822 bds_822 37 (dagTraceF m_822 s_822 9 f_822) l_822) = true := by decide +kernel
theorem nj_822_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_822 g_822 bds_822 37 (dagTraceF m_822 s_822 9 f_822) l_822) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_822_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_822_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_822_2 : treeBlockF 32 37 (dagCheckNodeF m_822 g_822 bds_822 37 (dagTraceF m_822 s_822 9 f_822) l_822) = true := by decide +kernel
theorem nj_822_2 : ∀ k, 0 ≤ k → k < 37 → (dagCheckNodeF m_822 g_822 bds_822 37 (dagTraceF m_822 s_822 9 f_822) l_822) k = true := block_join nj_822_1 (fun _ h1 h2 => treeBlockF_at nb_822_2 h1 h2)
theorem nc_822 : ∀ k, 0 ≤ k → k < 37 → (dagCheckNodeF m_822 g_822 bds_822 37 (dagTraceF m_822 s_822 9 f_822) l_822) k = true := nj_822_2
theorem lb_822 : LowerBin m_822 s_822 g_822 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_822 sub_822 gl_822 rc_822 nc_822

set_option maxRecDepth 10000 in
def packedNum_347 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000, 0xffff0000, 0xffff0000])
def m_823 : Nat := packedNum_347
set_option maxRecDepth 10000 in
def packedNum_348 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000, 0xff0000, 0xff0000])
def s_823 : List Nat := [packedNum_260, packedNum_247, packedNum_232, packedNum_348, packedNum_189, 0xffff0000ffff0000]
set_option maxRecDepth 10000 in
def packedNum_349 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3fff0000, 0xff0000, 0x5150000])
def g_823 : Nat := packedNum_349
def bds_823 : List (Nat × List Nat × Nat × Nat) := [(m_751, s_751, 7, g_751)]
theorem kn_823 : KnownBin bds_823 := by
  intro b hb; simp only [bds_823, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_751

theorem sub_823 : ∀ b ∈ bds_823, m_823 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_823, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_823 : ∀ b ∈ bds_823, canon b.1 g_823 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_823, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_823 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_823 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_823 : dagCheckRootsF m_823 g_823 bds_823 (dagRefF 0 (dagTraceF m_823 s_823 7 f_823) l_823 0) s_823 7 = true := by decide +kernel
theorem nc_823 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_823 g_823 bds_823 0 (dagTraceF m_823 s_823 7 f_823) l_823) k = true := by omega
theorem lb_823 : LowerBin m_823 s_823 g_823 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_823 sub_823 gl_823 rc_823 nc_823

set_option maxRecDepth 10000 in
def packedNum_350 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff, 0xffffffff])
def m_825 : Nat := packedNum_350
set_option maxRecDepth 10000 in
def packedNum_351 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_352 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_353 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_354 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_355 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff, 0xffff])
def s_825 : List Nat := [packedNum_351, packedNum_352, packedNum_353, packedNum_354, packedNum_355, packedNum_197]
def g_825 : Nat := packedNum_203
def bds_825 : List (Nat × List Nat × Nat × Nat) := [(m_752, s_752, 5, g_752)]
theorem kn_825 : KnownBin bds_825 := by
  intro b hb; simp only [bds_825, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_752

theorem sub_825 : ∀ b ∈ bds_825, m_825 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_825, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_825 : ∀ b ∈ bds_825, canon b.1 g_825 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_825, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_825 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_825 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_825 : dagCheckRootsF m_825 g_825 bds_825 (dagRefF 0 (dagTraceF m_825 s_825 5 f_825) l_825 0) s_825 5 = true := by decide +kernel
theorem nc_825 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_825 g_825 bds_825 0 (dagTraceF m_825 s_825 5 f_825) l_825) k = true := by omega
theorem lb_825 : LowerBin m_825 s_825 g_825 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_825 sub_825 gl_825 rc_825 nc_825

set_option maxRecDepth 10000 in
def packedNum_356 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])
def m_826 : Nat := packedNum_356
set_option maxRecDepth 10000 in
def packedNum_357 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_358 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff])
def s_826 : List Nat := [packedNum_319, packedNum_316, packedNum_357, packedNum_358, packedNum_311, packedNum_302, 0xffffffffffffffff]
set_option maxRecDepth 10000 in
def packedNum_359 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3fffffff, 0xff3fff, 0x5153f3f])
def g_826 : Nat := packedNum_359
def bds_826 : List (Nat × List Nat × Nat × Nat) := [(m_523, s_523, 5, g_523), (m_525, s_525, 5, g_525), (m_572, s_572, 5, g_572), (m_581, s_581, 4, g_581), (m_586, s_586, 4, g_586), (m_605, s_605, 5, g_605), (m_735, s_735, 6, g_735), (m_736, s_736, 6, g_736), (m_737, s_737, 5, g_737), (m_739, s_739, 5, g_739), (m_746, s_746, 6, g_746), (m_747, s_747, 6, g_747), (m_748, s_748, 6, g_748), (m_750, s_750, 7, g_750), (m_751, s_751, 7, g_751), (m_752, s_752, 5, g_752), (m_756, s_756, 6, g_756), (m_757, s_757, 6, g_757), (m_758, s_758, 5, g_758), (m_771, s_771, 6, g_771), (m_776, s_776, 4, g_776), (m_782, s_782, 6, g_782), (m_783, s_783, 6, g_783), (m_788, s_788, 8, g_788), (m_789, s_789, 6, g_789), (m_792, s_792, 8, g_792), (m_794, s_794, 8, g_794), (m_800, s_800, 5, g_800), (m_807, s_807, 5, g_807), (m_812, s_812, 6, g_812), (m_813, s_813, 9, g_813), (m_814, s_814, 6, g_814), (m_817, s_817, 8, g_817), (m_818, s_818, 10, g_818), (m_819, s_819, 9, g_819), (m_820, s_820, 9, g_820), (m_821, s_821, 10, g_821), (m_822, s_822, 10, g_822), (m_823, s_823, 8, g_823), (m_825, s_825, 6, g_825)]
theorem kn_826 : KnownBin bds_826 := by
  intro b hb; simp only [bds_826, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_523
  · exact lb_525
  · exact lb_572
  · exact lb_581
  · exact lb_586
  · exact lb_605
  · exact lb_735
  · exact lb_736
  · exact lb_737
  · exact lb_739
  · exact lb_746
  · exact lb_747
  · exact lb_748
  · exact lb_750
  · exact lb_751
  · exact lb_752
  · exact lb_756
  · exact lb_757
  · exact lb_758
  · exact lb_771
  · exact lb_776
  · exact lb_782
  · exact lb_783
  · exact lb_788
  · exact lb_789
  · exact lb_792
  · exact lb_794
  · exact lb_800
  · exact lb_807
  · exact lb_812
  · exact lb_813
  · exact lb_814
  · exact lb_817
  · exact lb_818
  · exact lb_819
  · exact lb_820
  · exact lb_821
  · exact lb_822
  · exact lb_823
  · exact lb_825

theorem sub_826 : ∀ b ∈ bds_826, m_826 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_826, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_826 : ∀ b ∈ bds_826, canon b.1 g_826 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_826, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_360 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4098007f, 0x6e040b40, 0x81036030, 0xc1d8081b, 0x8d060f40, 0x25c2030, 0x631a149c, 0xbb063840, 0x40d23419, 0x103b0207, 0x5d8441e0, 0xd020ce22, 0x8358a37, 0xfa2c118, 0x80c37502, 0x329c8653, 0x13b0226e, 0xf408b381, 0x1e8f83cd, 0x8be8116b, 0xea441d00, 0x11375220, 0x4d9c9539, 0x44270e00, 0x49c3e140, 0x26fa4e1f, 0x3a960740, 0xe585d4b0, 0x803b0103, 0x9e0c03e9, 0x53327664, 0xc09b1937, 0x274604dc, 0xa1817130, 0x72518e40, 0x17c306ce, 0xe0c1be9e, 0x10467c5, 0x9aa001e, 0xfa840f10, 0xa2074402, 0xc0a40413, 0x7d474628, 0x12498a30, 0x92f294dd, 0x98a4a744, 0x69c59d18, 0x717d4e2d, 0x4cd39382, 0xb539188c, 0x18b8a316, 0x4faac511, 0xeac07446, 0xb45e519b, 0x2e01056, 0xc17433ae, 0x5e8f8bc9, 0x53c2e87d, 0xa8ba5ad8, 0xae971632, 0xc2317017, 0x7d5c06cc, 0x5a518ae0, 0xb06ab84f, 0x3e2e1676, 0x8da9c5b4, 0xe16b6d8f, 0x1d170bea, 0x972462e4, 0x7118b927, 0x472ec095, 0x8ae26b5c])
set_option maxRecDepth 10000 in
def packedNum_361 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf4091713, 0x2c7a24a, 0xd171bebe, 0x7e2eafc5, 0x417c007c, 0x89041f40, 0x42264834, 0xc9ba0dba, 0x57824890, 0x22495808, 0x92c3151f, 0x9dc61378, 0x9129b630, 0x8143896d, 0x5264127c, 0xe010b724, 0x501b4a02, 0xdb288ee, 0xccc12301, 0x32512640, 0x2c9b067, 0x5275324e, 0x9f4c9381, 0x1ba4e074, 0xe9360de7, 0x4d83ba34, 0xadd2943a, 0x749b07f4, 0x26d32542, 0x96e9325d, 0xbc4c12b9, 0x35add2b4, 0x8136982d, 0x4f2c09dd, 0x1984cb64, 0xd0b1da16, 0x2a0248e, 0xedb819b7, 0x6e512e43, 0x1ebb067, 0x52f0165e, 0xbc28b781, 0xc1be004c, 0x99840e6e, 0x6124ec24, 0x51871634, 0x4cc76c98, 0x71e2e643, 0xb077851a, 0x3ee6046b, 0xb9cdd330, 0xd83fcc29, 0x56c0495d, 0x9d302a02, 0x4c9b6981, 0x2a02587, 0x4ec13ad7, 0xae4db60a, 0x83ddb067, 0x5f6c1fed, 0xdf0c2029, 0xc36f002e, 0xc3c45a77, 0x72017df2, 0x8067952c, 0x5be4037c, 0x7a41280a, 0x14dbd20a, 0xb0f60650, 0x3dadbbb4, 0x8015ec2d, 0x7])
set_option maxRecDepth 10000 in
def packedNum_362 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_363 : Nat := packedNum_360 + packedNum_361 * packedNum_362
set_option maxRecDepth 10000 in
def f_826 : Nat → Nat × Nat := unpackForestF packedNum_363 8 11
set_option maxRecDepth 10000 in
def packedNum_364 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0001, 0x40108423, 0x44811004, 0x45401500, 0x561150, 0x68458116, 0x17045c01, 0x17885e0, 0x23188062, 0x6821a006, 0xc6c21b00, 0x7611c0, 0xe047801e, 0x1f807a21, 0x41f807e0, 0x6021807e, 0x8c0218c8, 0x9412310, 0x80960258, 0x70096325, 0x27009c02, 0x22c009ca, 0x602d04b0, 0xb602d80b, 0xcb602d80, 0xbc02d8, 0xf80bc12f, 0x3000be12, 0x13180c03, 0x813200c6, 0xcad3280c, 0xce603904, 0x80ec1398, 0xb84ee03b, 0x3f00f063, 0x3f00fc0, 0x13f08fc, 0x2240810, 0x10614181, 0x1084420, 0xd1511244, 0x50813e24, 0x5085420, 0x60510544, 0x46151814, 0x94805201, 0x94c0520, 0x41150053, 0x56055805, 0x457015a1, 0x4059015c, 0x66359056, 0x16c05b01, 0x16c25b0, 0xc817015c, 0x5d817225, 0x45e01761, 0x41600978, 0x86261818, 0x98a16281, 0x81981631, 0x8019a366, 0x6805a006, 0x16b01a25, 0xe56b81ac, 0xb806e01a, 0x5b8a6e01, 0x95d60731, 0xa05e0475, 0x7a85ea07, 0x27b01ec0, 0x207c05ec, 0xf607c89f, 0x1f617d81, 0x1f847e0, 0x8a00180, 0x81820608, 0x28482066, 0x69858212, 0x2a18a061, 0xa3608b16, 0x963a08d8, 0x3824458e, 0x94064e19, 0x99502521, 0x60998254, 0x68099866, 0x26c19a0a, 0x66e19b8, 0xf827269c, 0xa0027e19, 0x6a08e801, 0xe0a51688, 0x9e0a7829, 0x2a64a792, 0x92ae0ab8, 0xd82b60ab, 0xad96b60a, 0x1b102c02, 0x64b182c4, 0xd00b386c, 0xad00b402, 0x2d40b40, 0x81ed46b5, 0xbb82ee0b, 0xbc82ee2])
set_option maxRecDepth 10000 in
def packedNum_365 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4098007f, 0x465e07c0, 0xa28273f0, 0x20bd6c15, 0x5b880af0, 0xe5c36c98, 0x12576c48, 0xb0e915bd, 0x7bc95f58, 0x5a6de84b, 0xd80816f, 0xa0506e08, 0x401d8783, 0xd62619c, 0x68b87d15, 0x364dc089, 0x9671c276, 0xf480b58e, 0x266ce425, 0xc1b95b7d, 0xec060b40, 0x8387a060, 0x64b42046, 0x760b31a0, 0x3a4686b, 0xa4e012e1, 0x38063840, 0x812e1029, 0x91761107, 0xe8181b0, 0x6146fa24, 0x1ca30b04, 0x6ea100dc, 0x80483518, 0x349c8653, 0x93c0a06a, 0xf079be88, 0xb06e3f1, 0xc3a91074, 0x6a48dd48, 0xca700c0, 0xa0d49539, 0x7c270e01, 0xa83e948, 0xc0e85011, 0xba968752, 0x604084b8, 0x887d3007, 0x4d808969, 0xa3626e6a, 0xe0b89b93, 0x6fa76d9c, 0xa992783d, 0x664ecd1b, 0x13c39028, 0xf0e8a319, 0x3e2f0785, 0x49aa001e, 0x78865f50, 0xa2074420, 0x20846c09, 0x7d460528, 0xd3498a40, 0x7272a44c, 0xb8aa16b3, 0xc808f554, 0xba7d4647, 0x8c565bea, 0x9492628e, 0x313a2597, 0x24294dd1, 0xea38394a, 0x9c59d243, 0x17d4f2d6, 0x31453828, 0x539188ed, 0x8a225374, 0xe8a29015, 0xac074580, 0x45e54c98, 0x224c4e8b, 0xd7017078, 0x606aca0b, 0x3eb38364, 0xe3848da0, 0x31353025, 0x59da89ea, 0xd702d6d8, 0xd518b897, 0x4d6ee8e5, 0xebca7178, 0x22085f5b, 0x7d5d0ce, 0xc588b5b0, 0x5e4e0c85, 0x53c2fc7c, 0x18c65518, 0xb302e661, 0x40d1a518, 0x2e6b06a8, 0x5b43e2e8, 0xf8f8dc9c, 0x172f03c6, 0x8c00b97c, 0x9a31720e, 0xf1d13cb, 0xd7604ac2, 0xccbeb487, 0x24af4091, 0xa3e02c7b, 0xfe5d5f8b, 0x825800f8])
set_option maxRecDepth 10000 in
def packedNum_366 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf5a81cb3, 0x87489041, 0x5ba41a44, 0x69089921, 0xc326e844, 0xa04e0c36, 0x2b6c0563, 0x62cb0c49, 0xf6d91c9b, 0x1dc547c8, 0x7184ddb8, 0xf0138d27, 0xac7c098, 0x38a256de, 0x4527c814, 0x5d24526, 0x1ca83694, 0xe04ec809, 0x81396476, 0x8cc40f90, 0x4804e860, 0x817b882b, 0x573048e0, 0xd7969ac2, 0x2066cd32, 0x44730733, 0x2a8ba4d1, 0xb06756dd, 0x1dd10379, 0x94e0fe90, 0xe02ca94c, 0x1d2782a4, 0x4a16e940, 0x7d324ea6, 0x893a0b2, 0xa51a749f, 0x4cdd2943, 0x823a84e9, 0xae8c13d0, 0xa805f4c0, 0x4bc54934, 0x5b5cdd2b, 0xa5837320, 0x4d9d01d, 0x3bad2756, 0xcc1ed89, 0x4027644f, 0x129a01f2, 0x30a0b530, 0x7129ab24, 0x58ed0b0d, 0x1ad2d36a, 0x94108c82, 0x336e054, 0xeba839b8, 0x74512603, 0x97db90fb, 0xdeec19cc, 0xcb077820, 0x836e803f, 0x597807a6, 0xdf054bd0, 0x65f6fca2, 0x6d9c0db3, 0x700264f0, 0x20737e0c, 0x265107dc, 0xb8893b0d, 0x134ebc69, 0x1a71a30e, 0x4c58d195, 0x262e63b6, 0x8a990d33, 0x2e2a5cc8, 0x9811b082, 0x145cd0fb, 0xf73ca6e1, 0xce6e9485, 0x1ae0044, 0xfb9e1273, 0x87811a70, 0xe0e4dc0e, 0x6b890cee, 0x6b03ecb0, 0x4033a605, 0x1daa037d, 0xbaa4d9e0, 0xa837d702, 0x4d9e41da, 0x67b077b4, 0x609d2b13, 0x67b2527, 0xeab035db, 0xba0ff701, 0x81f26027, 0xb77c309d, 0xe32c3c21, 0x1713822, 0x23c45a78, 0xf2017270, 0xe06f980c, 0x25e54b1c, 0xfa814f48, 0xd03e5604, 0x15ab8273, 0x3d8195f4, 0x7013ef2d, 0xa960131, 0x17f056fc, 0xf8b4f696, 0x2bdcdb8, 0x1f01df0])
set_option maxRecDepth 10000 in
def packedNum_367 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_368 : Nat := packedNum_365 + packedNum_366 * packedNum_367
set_option maxRecDepth 10000 in
def l_826 : Nat → Nat → Option Nat := unpackLinksF packedNum_364 packedNum_368 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_826 : dagCheckRootsF m_826 g_826 bds_826 (dagRefF 241 (dagTraceF m_826 s_826 11 f_826) l_826 0) s_826 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_826_0 : treeBlockF 0 16 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_826_1 : treeBlockF 16 32 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_826_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_826_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_2 : treeBlockF 32 48 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_1 (fun _ h1 h2 => treeBlockF_at nb_826_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_3 : treeBlockF 48 64 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_2 (fun _ h1 h2 => treeBlockF_at nb_826_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_4 : treeBlockF 64 80 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_3 (fun _ h1 h2 => treeBlockF_at nb_826_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_5 : treeBlockF 80 96 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_4 (fun _ h1 h2 => treeBlockF_at nb_826_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_6 : treeBlockF 96 112 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_5 (fun _ h1 h2 => treeBlockF_at nb_826_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_7 : treeBlockF 112 128 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_6 (fun _ h1 h2 => treeBlockF_at nb_826_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_8 : treeBlockF 128 144 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_7 (fun _ h1 h2 => treeBlockF_at nb_826_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_9 : treeBlockF 144 160 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_8 (fun _ h1 h2 => treeBlockF_at nb_826_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_10 : treeBlockF 160 176 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_9 (fun _ h1 h2 => treeBlockF_at nb_826_10 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_11 : treeBlockF 176 192 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_10 (fun _ h1 h2 => treeBlockF_at nb_826_11 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_12 : treeBlockF 192 208 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_11 (fun _ h1 h2 => treeBlockF_at nb_826_12 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_13 : treeBlockF 208 224 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_12 (fun _ h1 h2 => treeBlockF_at nb_826_13 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_14 : treeBlockF 224 240 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_13 (fun _ h1 h2 => treeBlockF_at nb_826_14 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_826_15 : treeBlockF 240 241 (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) = true := by decide +kernel
theorem nj_826_15 : ∀ k, 0 ≤ k → k < 241 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := block_join nj_826_14 (fun _ h1 h2 => treeBlockF_at nb_826_15 h1 h2)
theorem nc_826 : ∀ k, 0 ≤ k → k < 241 → (dagCheckNodeF m_826 g_826 bds_826 241 (dagTraceF m_826 s_826 11 f_826) l_826) k = true := nj_826_15
theorem lb_826 : LowerBin m_826 s_826 g_826 12 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_826 sub_826 gl_826 rc_826 nc_826

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 12 := by
  exact lb_826

def wg : List Gate := [⟨.and, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [13, 17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_109881__k12
theorem PEqualNP.Outside.V_meta_109881__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919365352300750830959541092352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919365352300750830959541092352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_109881__k12.witness, PEqualNP.Outside.V_meta_109881__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_109881__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_109881__k12.size_from_lowerBin_plain PEqualNP.Outside.V_meta_109881__k12.targetTable 12 PEqualNP.Outside.V_meta_109881__k12.root_lb
