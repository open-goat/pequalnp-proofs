import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112718__k11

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
      forceW a (fun aa => forceW b (fun bb =>
        Bool.rec true
          (forceW (Nat.shiftRight (Nat.add aa bb) 1) (fun m =>
            Bool.rec (Bool.rec false (next m bb) (next aa m)) (f aa) (Nat.beq aa m)))
          (Nat.blt aa bb)))) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  simp only [forceW_eq]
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


def targetTable : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xfc008000, 0xfffffcf0])
def unpackLinkReadersF (index data : Nat → Nat) (sizeBits tokBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    forceW (index parent) (fun entry =>
      let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
      let off := Nat.shiftRight entry sizeBits
      (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
        (fun _ next lo hi =>
          Bool.rec none
            (forceW (Nat.shiftRight (Nat.add lo hi) 1) (fun mid =>
              forceW (data mid) (fun code =>
                let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
                Bool.rec
                  (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
                  (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))))
            (Nat.blt lo hi)) steps) off (Nat.add off sz))

def forceCacheWords {α : Type} (ws : List Nat) (k : List Nat → α) : α :=
  (List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

def forceCacheHistory {α : Type} (hs : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → α) : α :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → α) → α) (fun k => k [])
    (fun t _ next k => forceW t.1 (fun a => forceW t.2.1 (fun b => forceW t.2.2 (fun c =>
      next (fun rest => k ((a, b, c) :: rest)))))) hs) k

def m_185 : Nat := 0xaa00aa000000000000000000
def s_185 : List Nat := [0x220022000000000000000000, 0xa000a000000000000000000, 0xaa000000000000000000]
def g_185 : Nat := 0x2002a000000000000000000
def bds_185 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_185 : KnownBin bds_185 := by intro b hb; simp [bds_185] at hb
theorem sub_185 : ∀ b ∈ bds_185, m_185 &&& b.1 = b.1 := by intro b hb; simp [bds_185] at hb
theorem gl_185 : ∀ b ∈ bds_185, canon b.1 g_185 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_185] at hb
def forestCodes_185_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_185 (j : Nat) : Nat := forceW j (fun q => forestCodes_185_leaf_0 q)
def f_185 (j : Nat) : Nat × Nat := forceW (forestCodes_185 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_185_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_185 (j : Nat) : Nat := forceW j (fun q => linkIndex_185_leaf_0 q)
def linkData_185_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_185 (j : Nat) : Nat := forceW j (fun q => linkData_185_leaf_0 q)
def l_185 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_185 linkData_185 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_185 : dagCheckRootsF m_185 g_185 bds_185 (dagRefF 1 (dagTraceF m_185 s_185 3 f_185) l_185 0) s_185 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_185_0 : treeBlockF 0 1 (dagCheckNodeF m_185 g_185 bds_185 1 (dagTraceF m_185 s_185 3 f_185) l_185) = true := by decide +kernel
theorem nc_185 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_185 g_185 bds_185 1 (dagTraceF m_185 s_185 3 f_185) l_185) k = true := (fun _ h1 h2 => treeBlockF_at nb_185_0 h1 h2)
theorem lb_185 : LowerBin m_185 s_185 g_185 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_185 sub_185 gl_185 rc_185 nc_185

def m_245 : Nat := 0x8888000088880000000000000000
def s_245 : List Nat := [0x808000008080000000000000000, 0x88000000880000000000000000, 0x88880000000000000000]
def g_245 : Nat := 0x8000008880000000000000000
def bds_245 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_245 : KnownBin bds_245 := by intro b hb; simp [bds_245] at hb
theorem sub_245 : ∀ b ∈ bds_245, m_245 &&& b.1 = b.1 := by intro b hb; simp [bds_245] at hb
theorem gl_245 : ∀ b ∈ bds_245, canon b.1 g_245 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_245] at hb
def forestCodes_245_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_245 (j : Nat) : Nat := forceW j (fun q => forestCodes_245_leaf_0 q)
def f_245 (j : Nat) : Nat × Nat := forceW (forestCodes_245 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_245_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_245 (j : Nat) : Nat := forceW j (fun q => linkIndex_245_leaf_0 q)
def linkData_245_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_245 (j : Nat) : Nat := forceW j (fun q => linkData_245_leaf_0 q)
def l_245 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_245 linkData_245 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_245 : dagCheckRootsF m_245 g_245 bds_245 (dagRefF 1 (dagTraceF m_245 s_245 3 f_245) l_245 0) s_245 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_245_0 : treeBlockF 0 1 (dagCheckNodeF m_245 g_245 bds_245 1 (dagTraceF m_245 s_245 3 f_245) l_245) = true := by decide +kernel
theorem nc_245 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_245 g_245 bds_245 1 (dagTraceF m_245 s_245 3 f_245) l_245) k = true := (fun _ h1 h2 => treeBlockF_at nb_245_0 h1 h2)
theorem lb_245 : LowerBin m_245 s_245 g_245 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_245 sub_245 gl_245 rc_245 nc_245

def m_249 : Nat := 0xaa000000aa000000000000000000
def s_249 : List Nat := [0x2200000022000000000000000000, 0xa0000000a000000000000000000, 0xaa000000000000000000]
def g_249 : Nat := 0x20000002a000000000000000000
def bds_249 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_249 : KnownBin bds_249 := by intro b hb; simp [bds_249] at hb
theorem sub_249 : ∀ b ∈ bds_249, m_249 &&& b.1 = b.1 := by intro b hb; simp [bds_249] at hb
theorem gl_249 : ∀ b ∈ bds_249, canon b.1 g_249 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_249] at hb
def forestCodes_249_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_249 (j : Nat) : Nat := forceW j (fun q => forestCodes_249_leaf_0 q)
def f_249 (j : Nat) : Nat × Nat := forceW (forestCodes_249 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_249_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_249 (j : Nat) : Nat := forceW j (fun q => linkIndex_249_leaf_0 q)
def linkData_249_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_249 (j : Nat) : Nat := forceW j (fun q => linkData_249_leaf_0 q)
def l_249 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_249 linkData_249 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_249 : dagCheckRootsF m_249 g_249 bds_249 (dagRefF 1 (dagTraceF m_249 s_249 3 f_249) l_249 0) s_249 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_249_0 : treeBlockF 0 1 (dagCheckNodeF m_249 g_249 bds_249 1 (dagTraceF m_249 s_249 3 f_249) l_249) = true := by decide +kernel
theorem nc_249 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_249 g_249 bds_249 1 (dagTraceF m_249 s_249 3 f_249) l_249) k = true := (fun _ h1 h2 => treeBlockF_at nb_249_0 h1 h2)
theorem lb_249 : LowerBin m_249 s_249 g_249 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_249 sub_249 gl_249 rc_249 nc_249

def m_311 : Nat := 0x4040404040404040000000000000000
def s_311 : List Nat := [0x40004000400040000000000000000, 0x404000004040000000000000000, 0x40404040000000000000000]
def g_311 : Nat := 0x4000404040000000000000000
def bds_311 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_311 : KnownBin bds_311 := by intro b hb; simp [bds_311] at hb
theorem sub_311 : ∀ b ∈ bds_311, m_311 &&& b.1 = b.1 := by intro b hb; simp [bds_311] at hb
theorem gl_311 : ∀ b ∈ bds_311, canon b.1 g_311 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_311] at hb
def forestCodes_311_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_311 (j : Nat) : Nat := forceW j (fun q => forestCodes_311_leaf_0 q)
def f_311 (j : Nat) : Nat × Nat := forceW (forestCodes_311 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_311_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_311 (j : Nat) : Nat := forceW j (fun q => linkIndex_311_leaf_0 q)
def linkData_311_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_311 (j : Nat) : Nat := forceW j (fun q => linkData_311_leaf_0 q)
def l_311 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_311 linkData_311 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_311 : dagCheckRootsF m_311 g_311 bds_311 (dagRefF 1 (dagTraceF m_311 s_311 3 f_311) l_311 0) s_311 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_311_0 : treeBlockF 0 1 (dagCheckNodeF m_311 g_311 bds_311 1 (dagTraceF m_311 s_311 3 f_311) l_311) = true := by decide +kernel
theorem nc_311 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_311 g_311 bds_311 1 (dagTraceF m_311 s_311 3 f_311) l_311) k = true := (fun _ h1 h2 => treeBlockF_at nb_311_0 h1 h2)
theorem lb_311 : LowerBin m_311 s_311 g_311 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_311 sub_311 gl_311 rc_311 nc_311

def m_314 : Nat := 0x5000500050005000000000000000000
def s_314 : List Nat := [0x1000100010001000000000000000000, 0x500000005000000000000000000, 0x50005000000000000000000]
def g_314 : Nat := 0x100010005000000000000000000
def bds_314 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_314 : KnownBin bds_314 := by intro b hb; simp [bds_314] at hb
theorem sub_314 : ∀ b ∈ bds_314, m_314 &&& b.1 = b.1 := by intro b hb; simp [bds_314] at hb
theorem gl_314 : ∀ b ∈ bds_314, canon b.1 g_314 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_314] at hb
def forestCodes_314_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_314 (j : Nat) : Nat := forceW j (fun q => forestCodes_314_leaf_0 q)
def f_314 (j : Nat) : Nat × Nat := forceW (forestCodes_314 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_314_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_314 (j : Nat) : Nat := forceW j (fun q => linkIndex_314_leaf_0 q)
def linkData_314_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_314 (j : Nat) : Nat := forceW j (fun q => linkData_314_leaf_0 q)
def l_314 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_314 linkData_314 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_314 : dagCheckRootsF m_314 g_314 bds_314 (dagRefF 1 (dagTraceF m_314 s_314 3 f_314) l_314 0) s_314 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_0 : treeBlockF 0 1 (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) = true := by decide +kernel
theorem nc_314 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) k = true := (fun _ h1 h2 => treeBlockF_at nb_314_0 h1 h2)
theorem lb_314 : LowerBin m_314 s_314 g_314 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_314 sub_314 gl_314 rc_314 nc_314

def m_320 : Nat := 0x8080808080808080000000000000000
def s_320 : List Nat := [0x80008000800080000000000000000, 0x808000008080000000000000000, 0x80808080000000000000000]
def g_320 : Nat := 0x8000808080000000000000000
def bds_320 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_320 : KnownBin bds_320 := by intro b hb; simp [bds_320] at hb
theorem sub_320 : ∀ b ∈ bds_320, m_320 &&& b.1 = b.1 := by intro b hb; simp [bds_320] at hb
theorem gl_320 : ∀ b ∈ bds_320, canon b.1 g_320 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_320] at hb
def forestCodes_320_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_320 (j : Nat) : Nat := forceW j (fun q => forestCodes_320_leaf_0 q)
def f_320 (j : Nat) : Nat × Nat := forceW (forestCodes_320 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_320_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_320 (j : Nat) : Nat := forceW j (fun q => linkIndex_320_leaf_0 q)
def linkData_320_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_320 (j : Nat) : Nat := forceW j (fun q => linkData_320_leaf_0 q)
def l_320 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_320 linkData_320 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_320 : dagCheckRootsF m_320 g_320 bds_320 (dagRefF 1 (dagTraceF m_320 s_320 3 f_320) l_320 0) s_320 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_320_0 : treeBlockF 0 1 (dagCheckNodeF m_320 g_320 bds_320 1 (dagTraceF m_320 s_320 3 f_320) l_320) = true := by decide +kernel
theorem nc_320 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_320 g_320 bds_320 1 (dagTraceF m_320 s_320 3 f_320) l_320) k = true := (fun _ h1 h2 => treeBlockF_at nb_320_0 h1 h2)
theorem lb_320 : LowerBin m_320 s_320 g_320 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_320 sub_320 gl_320 rc_320 nc_320

def m_323 : Nat := 0xa000a000a000a000000000000000000
def s_323 : List Nat := [0x2000200020002000000000000000000, 0xa0000000a000000000000000000, 0xa000a000000000000000000]
def g_323 : Nat := 0x20002000a000000000000000000
def bds_323 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_323 : KnownBin bds_323 := by intro b hb; simp [bds_323] at hb
theorem sub_323 : ∀ b ∈ bds_323, m_323 &&& b.1 = b.1 := by intro b hb; simp [bds_323] at hb
theorem gl_323 : ∀ b ∈ bds_323, canon b.1 g_323 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_323] at hb
def forestCodes_323_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_323 (j : Nat) : Nat := forceW j (fun q => forestCodes_323_leaf_0 q)
def f_323 (j : Nat) : Nat × Nat := forceW (forestCodes_323 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_323_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_323 (j : Nat) : Nat := forceW j (fun q => linkIndex_323_leaf_0 q)
def linkData_323_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_323 (j : Nat) : Nat := forceW j (fun q => linkData_323_leaf_0 q)
def l_323 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_323 linkData_323 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_323 : dagCheckRootsF m_323 g_323 bds_323 (dagRefF 1 (dagTraceF m_323 s_323 3 f_323) l_323 0) s_323 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_323_0 : treeBlockF 0 1 (dagCheckNodeF m_323 g_323 bds_323 1 (dagTraceF m_323 s_323 3 f_323) l_323) = true := by decide +kernel
theorem nc_323 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_323 g_323 bds_323 1 (dagTraceF m_323 s_323 3 f_323) l_323) k = true := (fun _ h1 h2 => treeBlockF_at nb_323_0 h1 h2)
theorem lb_323 : LowerBin m_323 s_323 g_323 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_323 sub_323 gl_323 rc_323 nc_323

def m_336 : Nat := 0x11001100110011000000000000000000
def s_336 : List Nat := [0x1000100010001000000000000000000, 0x1100000011000000000000000000, 0x110011000000000000000000]
def g_336 : Nat := 0x100010011000000000000000000
def bds_336 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_336 : KnownBin bds_336 := by intro b hb; simp [bds_336] at hb
theorem sub_336 : ∀ b ∈ bds_336, m_336 &&& b.1 = b.1 := by intro b hb; simp [bds_336] at hb
theorem gl_336 : ∀ b ∈ bds_336, canon b.1 g_336 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_336] at hb
def forestCodes_336_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_336 (j : Nat) : Nat := forceW j (fun q => forestCodes_336_leaf_0 q)
def f_336 (j : Nat) : Nat × Nat := forceW (forestCodes_336 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_336_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_336 (j : Nat) : Nat := forceW j (fun q => linkIndex_336_leaf_0 q)
def linkData_336_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_336 (j : Nat) : Nat := forceW j (fun q => linkData_336_leaf_0 q)
def l_336 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_336 linkData_336 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_336 : dagCheckRootsF m_336 g_336 bds_336 (dagRefF 1 (dagTraceF m_336 s_336 3 f_336) l_336 0) s_336 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_336_0 : treeBlockF 0 1 (dagCheckNodeF m_336 g_336 bds_336 1 (dagTraceF m_336 s_336 3 f_336) l_336) = true := by decide +kernel
theorem nc_336 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_336 g_336 bds_336 1 (dagTraceF m_336 s_336 3 f_336) l_336) k = true := (fun _ h1 h2 => treeBlockF_at nb_336_0 h1 h2)
theorem lb_336 : LowerBin m_336 s_336 g_336 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_336 sub_336 gl_336 rc_336 nc_336

def m_344 : Nat := 0x22002200220022000000000000000000
def s_344 : List Nat := [0x2000200020002000000000000000000, 0x2200000022000000000000000000, 0x220022000000000000000000]
def g_344 : Nat := 0x200020022000000000000000000
def bds_344 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_344 : KnownBin bds_344 := by intro b hb; simp [bds_344] at hb
theorem sub_344 : ∀ b ∈ bds_344, m_344 &&& b.1 = b.1 := by intro b hb; simp [bds_344] at hb
theorem gl_344 : ∀ b ∈ bds_344, canon b.1 g_344 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_344] at hb
def forestCodes_344_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def forestCodes_344 (j : Nat) : Nat := forceW j (fun q => forestCodes_344_leaf_0 q)
def f_344 (j : Nat) : Nat × Nat := forceW (forestCodes_344 j) (fun code => (Nat.shiftRight code 3, Nat.land code (Nat.sub (Nat.shiftLeft 1 3) 1)))
def linkIndex_344_leaf_0 (j : Nat) : Nat := unpackF 0x9 2 (Nat.sub j 0)
def linkIndex_344 (j : Nat) : Nat := forceW j (fun q => linkIndex_344_leaf_0 q)
def linkData_344_leaf_0 (j : Nat) : Nat := unpackF 0x7 4 (Nat.sub j 0)
def linkData_344 (j : Nat) : Nat := forceW j (fun q => linkData_344_leaf_0 q)
def l_344 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_344 linkData_344 1 3 2 p t))
set_option maxHeartbeats 0 in
theorem rc_344 : dagCheckRootsF m_344 g_344 bds_344 (dagRefF 1 (dagTraceF m_344 s_344 3 f_344) l_344 0) s_344 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_344_0 : treeBlockF 0 1 (dagCheckNodeF m_344 g_344 bds_344 1 (dagTraceF m_344 s_344 3 f_344) l_344) = true := by decide +kernel
theorem nc_344 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_344 g_344 bds_344 1 (dagTraceF m_344 s_344 3 f_344) l_344) k = true := (fun _ h1 h2 => treeBlockF_at nb_344_0 h1 h2)
theorem lb_344 : LowerBin m_344 s_344 g_344 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_344 sub_344 gl_344 rc_344 nc_344

def m_398 : Nat := 0xaaaaaaaa0000000000000000
def s_398 : List Nat := [0x222222220000000000000000, 0xa0a0a0a0000000000000000, 0xaa00aa0000000000000000, 0xaaaa0000000000000000]
def g_398 : Nat := 0x2aa2aaa0000000000000000
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_185, s_185, 4, g_185)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_185

theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_398 (_ : Nat) : Nat := 0
def f_398 (j : Nat) : Nat × Nat := forceW (forestCodes_398 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_398_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_398 (j : Nat) : Nat := forceW j (fun q => linkIndex_398_leaf_0 q)
def linkData_398 (_ : Nat) : Nat := 0
def l_398 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_398 linkData_398 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 0 (dagTraceF m_398 s_398 4 f_398) l_398 0) s_398 4 = true := by decide +kernel
theorem nc_398 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_398 g_398 bds_398 0 (dagTraceF m_398 s_398 4 f_398) l_398) k = true := by omega
theorem lb_398 : LowerBin m_398 s_398 g_398 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398

def m_407 : Nat := 0xff00ff000000000000000000
def s_407 : List Nat := [0x550055000000000000000000, 0x330033000000000000000000, 0xf000f000000000000000000, 0xff000000000000000000]
def g_407 : Nat := 0x3007f000000000000000000
def bds_407 : List (Nat × List Nat × Nat × Nat) := [(m_185, s_185, 4, g_185)]
theorem kn_407 : KnownBin bds_407 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_185

theorem sub_407 : ∀ b ∈ bds_407, m_407 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_407 : ∀ b ∈ bds_407, canon b.1 g_407 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_407 (_ : Nat) : Nat := 0
def f_407 (j : Nat) : Nat × Nat := forceW (forestCodes_407 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_407_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_407 (j : Nat) : Nat := forceW j (fun q => linkIndex_407_leaf_0 q)
def linkData_407 (_ : Nat) : Nat := 0
def l_407 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_407 linkData_407 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_407 : dagCheckRootsF m_407 g_407 bds_407 (dagRefF 0 (dagTraceF m_407 s_407 4 f_407) l_407 0) s_407 4 = true := by decide +kernel
theorem nc_407 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_407 g_407 bds_407 0 (dagTraceF m_407 s_407 4 f_407) l_407) k = true := by omega
theorem lb_407 : LowerBin m_407 s_407 g_407 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_407 sub_407 gl_407 rc_407 nc_407

def m_441 : Nat := 0xcccc0000cccc0000000000000000
def s_441 : List Nat := [0x4444000044440000000000000000, 0xc0c00000c0c0000000000000000, 0xcc000000cc0000000000000000, 0xcccc0000000000000000]
def g_441 : Nat := 0xc00004ccc0000000000000000
def bds_441 : List (Nat × List Nat × Nat × Nat) := [(m_245, s_245, 4, g_245)]
theorem kn_441 : KnownBin bds_441 := by
  intro b hb; simp only [bds_441, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_245

theorem sub_441 : ∀ b ∈ bds_441, m_441 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_441, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_441 : ∀ b ∈ bds_441, canon b.1 g_441 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_441, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_441 (_ : Nat) : Nat := 0
def f_441 (j : Nat) : Nat × Nat := forceW (forestCodes_441 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_441_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_441 (j : Nat) : Nat := forceW j (fun q => linkIndex_441_leaf_0 q)
def linkData_441 (_ : Nat) : Nat := 0
def l_441 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_441 linkData_441 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_441 : dagCheckRootsF m_441 g_441 bds_441 (dagRefF 0 (dagTraceF m_441 s_441 4 f_441) l_441 0) s_441 4 = true := by decide +kernel
theorem nc_441 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_441 g_441 bds_441 0 (dagTraceF m_441 s_441 4 f_441) l_441) k = true := by omega
theorem lb_441 : LowerBin m_441 s_441 g_441 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_441 sub_441 gl_441 rc_441 nc_441

def m_486 : Nat := 0x5050505050505050000000000000000
def s_486 : List Nat := [0x1010101010101010000000000000000, 0x50005000500050000000000000000, 0x505000005050000000000000000, 0x50505050000000000000000]
def g_486 : Nat := 0x105010505050000000000000000
def bds_486 : List (Nat × List Nat × Nat × Nat) := [(m_311, s_311, 4, g_311)]
theorem kn_486 : KnownBin bds_486 := by
  intro b hb; simp only [bds_486, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_311

theorem sub_486 : ∀ b ∈ bds_486, m_486 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_486, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_486 : ∀ b ∈ bds_486, canon b.1 g_486 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_486, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_486 (_ : Nat) : Nat := 0
def f_486 (j : Nat) : Nat × Nat := forceW (forestCodes_486 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_486_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_486 (j : Nat) : Nat := forceW j (fun q => linkIndex_486_leaf_0 q)
def linkData_486 (_ : Nat) : Nat := 0
def l_486 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_486 linkData_486 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_486 : dagCheckRootsF m_486 g_486 bds_486 (dagRefF 0 (dagTraceF m_486 s_486 4 f_486) l_486 0) s_486 4 = true := by decide +kernel
theorem nc_486 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_486 g_486 bds_486 0 (dagTraceF m_486 s_486 4 f_486) l_486) k = true := by omega
theorem lb_486 : LowerBin m_486 s_486 g_486 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_486 sub_486 gl_486 rc_486 nc_486

def m_495 : Nat := 0xc0c0c0c0c0c0c0c0000000000000000
def s_495 : List Nat := [0x4040404040404040000000000000000, 0xc000c000c000c0000000000000000, 0xc0c00000c0c0000000000000000, 0xc0c0c0c0000000000000000]
def g_495 : Nat := 0xc000c0c0c0000000000000000
def bds_495 : List (Nat × List Nat × Nat × Nat) := [(m_311, s_311, 4, g_311)]
theorem kn_495 : KnownBin bds_495 := by
  intro b hb; simp only [bds_495, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_311

theorem sub_495 : ∀ b ∈ bds_495, m_495 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_495, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_495 : ∀ b ∈ bds_495, canon b.1 g_495 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_495, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_495 (_ : Nat) : Nat := 0
def f_495 (j : Nat) : Nat × Nat := forceW (forestCodes_495 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_495_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_495 (j : Nat) : Nat := forceW j (fun q => linkIndex_495_leaf_0 q)
def linkData_495 (_ : Nat) : Nat := 0
def l_495 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_495 linkData_495 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_495 : dagCheckRootsF m_495 g_495 bds_495 (dagRefF 0 (dagTraceF m_495 s_495 3 f_495) l_495 0) s_495 3 = true := by decide +kernel
theorem nc_495 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_495 g_495 bds_495 0 (dagTraceF m_495 s_495 3 f_495) l_495) k = true := by omega
theorem lb_495 : LowerBin m_495 s_495 g_495 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_495 sub_495 gl_495 rc_495 nc_495

def m_505 : Nat := 0x11111111111111110000000000000000
def s_505 : List Nat := [0x1010101010101010000000000000000, 0x110011001100110000000000000000, 0x1111000011110000000000000000, 0x111111110000000000000000]
def g_505 : Nat := 0x101011111110000000000000000
def bds_505 : List (Nat × List Nat × Nat × Nat) := [(m_336, s_336, 4, g_336)]
theorem kn_505 : KnownBin bds_505 := by
  intro b hb; simp only [bds_505, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_336

theorem sub_505 : ∀ b ∈ bds_505, m_505 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_505, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_505 : ∀ b ∈ bds_505, canon b.1 g_505 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_505, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_505 (_ : Nat) : Nat := 0
def f_505 (j : Nat) : Nat × Nat := forceW (forestCodes_505 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_505_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_505 (j : Nat) : Nat := forceW j (fun q => linkIndex_505_leaf_0 q)
def linkData_505 (_ : Nat) : Nat := 0
def l_505 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_505 linkData_505 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_505 : dagCheckRootsF m_505 g_505 bds_505 (dagRefF 0 (dagTraceF m_505 s_505 4 f_505) l_505 0) s_505 4 = true := by decide +kernel
theorem nc_505 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_505 g_505 bds_505 0 (dagTraceF m_505 s_505 4 f_505) l_505) k = true := by omega
theorem lb_505 : LowerBin m_505 s_505 g_505 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_505 sub_505 gl_505 rc_505 nc_505

def m_523 : Nat := 0x44444444444444440000000000000000
def s_523 : List Nat := [0x4040404040404040000000000000000, 0x440044004400440000000000000000, 0x4444000044440000000000000000, 0x444444440000000000000000]
def g_523 : Nat := 0x4004444440000000000000000
def bds_523 : List (Nat × List Nat × Nat × Nat) := [(m_311, s_311, 4, g_311)]
theorem kn_523 : KnownBin bds_523 := by
  intro b hb; simp only [bds_523, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_311

theorem sub_523 : ∀ b ∈ bds_523, m_523 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_523, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_523 : ∀ b ∈ bds_523, canon b.1 g_523 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_523, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_523 (_ : Nat) : Nat := 0
def f_523 (j : Nat) : Nat × Nat := forceW (forestCodes_523 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_523_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_523 (j : Nat) : Nat := forceW j (fun q => linkIndex_523_leaf_0 q)
def linkData_523 (_ : Nat) : Nat := 0
def l_523 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_523 linkData_523 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_523 : dagCheckRootsF m_523 g_523 bds_523 (dagRefF 0 (dagTraceF m_523 s_523 4 f_523) l_523 0) s_523 4 = true := by decide +kernel
theorem nc_523 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_523 g_523 bds_523 0 (dagTraceF m_523 s_523 4 f_523) l_523) k = true := by omega
theorem lb_523 : LowerBin m_523 s_523 g_523 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_523 sub_523 gl_523 rc_523 nc_523

def m_529 : Nat := 0x55005500550055000000000000000000
def s_529 : List Nat := [0x11001100110011000000000000000000, 0x5000500050005000000000000000000, 0x5500000055000000000000000000, 0x550055000000000000000000]
def g_529 : Nat := 0x100010055000000000000000000
def bds_529 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_529 : KnownBin bds_529 := by
  intro b hb; simp only [bds_529, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314

theorem sub_529 : ∀ b ∈ bds_529, m_529 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_529, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_529 : ∀ b ∈ bds_529, canon b.1 g_529 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_529, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_529 (_ : Nat) : Nat := 0
def f_529 (j : Nat) : Nat × Nat := forceW (forestCodes_529 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_529_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_529 (j : Nat) : Nat := forceW j (fun q => linkIndex_529_leaf_0 q)
def linkData_529 (_ : Nat) : Nat := 0
def l_529 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_529 linkData_529 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_529 : dagCheckRootsF m_529 g_529 bds_529 (dagRefF 0 (dagTraceF m_529 s_529 4 f_529) l_529 0) s_529 4 = true := by decide +kernel
theorem nc_529 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_529 g_529 bds_529 0 (dagTraceF m_529 s_529 4 f_529) l_529) k = true := by omega
theorem lb_529 : LowerBin m_529 s_529 g_529 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_529 sub_529 gl_529 rc_529 nc_529

def m_536 : Nat := 0x88888888888888880000000000000000
def s_536 : List Nat := [0x8080808080808080000000000000000, 0x880088008800880000000000000000, 0x8888000088880000000000000000, 0x888888880000000000000000]
def g_536 : Nat := 0x8008808880000000000000000
def bds_536 : List (Nat × List Nat × Nat × Nat) := [(m_245, s_245, 4, g_245)]
theorem kn_536 : KnownBin bds_536 := by
  intro b hb; simp only [bds_536, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_245

theorem sub_536 : ∀ b ∈ bds_536, m_536 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_536, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_536 : ∀ b ∈ bds_536, canon b.1 g_536 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_536, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_536 (_ : Nat) : Nat := 0
def f_536 (j : Nat) : Nat × Nat := forceW (forestCodes_536 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_536_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_536 (j : Nat) : Nat := forceW j (fun q => linkIndex_536_leaf_0 q)
def linkData_536 (_ : Nat) : Nat := 0
def l_536 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_536 linkData_536 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_536 : dagCheckRootsF m_536 g_536 bds_536 (dagRefF 0 (dagTraceF m_536 s_536 4 f_536) l_536 0) s_536 4 = true := by decide +kernel
theorem nc_536 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_536 g_536 bds_536 0 (dagTraceF m_536 s_536 4 f_536) l_536) k = true := by omega
theorem lb_536 : LowerBin m_536 s_536 g_536 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_536 sub_536 gl_536 rc_536 nc_536

def m_542 : Nat := 0xaa00aa00aa00aa000000000000000000
def s_542 : List Nat := [0x22002200220022000000000000000000, 0xa000a000a000a000000000000000000, 0xaa000000aa000000000000000000, 0xaa00aa000000000000000000]
def g_542 : Nat := 0x20002002a000000000000000000
def bds_542 : List (Nat × List Nat × Nat × Nat) := [(m_185, s_185, 4, g_185), (m_249, s_249, 4, g_249), (m_323, s_323, 4, g_323), (m_344, s_344, 4, g_344)]
theorem kn_542 : KnownBin bds_542 := by
  intro b hb; simp only [bds_542, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_185
  · exact lb_249
  · exact lb_323
  · exact lb_344

theorem sub_542 : ∀ b ∈ bds_542, m_542 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_542, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_542 : ∀ b ∈ bds_542, canon b.1 g_542 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_542, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_542_leaf_0 (j : Nat) : Nat := unpackF 0x3c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 16 (Nat.sub j 0)
def forestCodes_542_leaf_1 (j : Nat) : Nat := unpackF 0x7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c42 16 (Nat.sub j 16)
def forestCodes_542_leaf_2 (j : Nat) : Nat := unpackF 0xa529a42906339741953e9419053377428b407642754e 16 (Nat.sub j 32)
def forestCodes_542_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_542_leaf_2 j) (forestCodes_542_leaf_1 j) (Nat.blt j 32)
def forestCodes_542_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_542_node_0 j) (forestCodes_542_leaf_0 j) (Nat.blt j 16)
def forestCodes_542 (j : Nat) : Nat := forceW j (fun q => forestCodes_542_node_1 q)
def f_542 (j : Nat) : Nat × Nat := forceW (forestCodes_542 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_542_leaf_0 (j : Nat) : Nat := unpackF 0x2b05049893024248088910220404801001e21e00b001 11 (Nat.sub j 0)
def linkIndex_542_leaf_1 (j : Nat) : Nat := unpackF 0x662cc15c2a1522a41482184027c4f81e13c0780e89d0 11 (Nat.sub j 16)
def linkIndex_542_leaf_2 (j : Nat) : Nat := unpackF 0x8e11c1fc3e17c0f81b43516a0d05a0340 11 (Nat.sub j 32)
def linkIndex_542_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_542_leaf_2 j) (linkIndex_542_leaf_1 j) (Nat.blt j 32)
def linkIndex_542_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_542_node_0 j) (linkIndex_542_leaf_0 j) (Nat.blt j 16)
def linkIndex_542 (j : Nat) : Nat := forceW j (fun q => linkIndex_542_node_1 q)
def linkData_542_leaf_0 (j : Nat) : Nat := unpackF 0xc4c36423232294221321c4e1442103e0832a233913371235c3338230413000f 16 (Nat.sub j 0)
def linkData_542_leaf_1 (j : Nat) : Nat := unpackF 0x25305340442c5b4256314d422122484e40423c2e08222d4025302e402630183c 16 (Nat.sub j 16)
def linkData_542_leaf_2 (j : Nat) : Nat := unpackF 0x7942543130217419081151402d306f416a414d322922643e4032602e14225140 16 (Nat.sub j 32)
def linkData_542_leaf_3 (j : Nat) : Nat := unpackF 0x40218a409f418632993e793268413421941914118a408b407c188f428642814e 16 (Nat.sub j 48)
def linkData_542_leaf_4 (j : Nat) : Nat := unpackF 0x9d418d31a92979216c415831a429 16 (Nat.sub j 64)
def linkData_542_node_0 (j : Nat) : Nat := Bool.rec (linkData_542_leaf_1 j) (linkData_542_leaf_0 j) (Nat.blt j 16)
def linkData_542_node_1 (j : Nat) : Nat := Bool.rec (linkData_542_leaf_4 j) (linkData_542_leaf_3 j) (Nat.blt j 64)
def linkData_542_node_2 (j : Nat) : Nat := Bool.rec (linkData_542_node_1 j) (linkData_542_leaf_2 j) (Nat.blt j 48)
def linkData_542_node_3 (j : Nat) : Nat := Bool.rec (linkData_542_node_2 j) (linkData_542_node_0 j) (Nat.blt j 32)
def linkData_542 (j : Nat) : Nat := forceW j (fun q => linkData_542_node_3 q)
def l_542 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_542 linkData_542 4 10 5 p t))
set_option maxHeartbeats 0 in
theorem rc_542 : dagCheckRootsF m_542 g_542 bds_542 (dagRefF 43 (dagTraceF m_542 s_542 6 f_542) l_542 0) s_542 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_542_0 : treeBlockF 0 16 (dagCheckNodeF m_542 g_542 bds_542 43 (dagTraceF m_542 s_542 6 f_542) l_542) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_542_1 : treeBlockF 16 32 (dagCheckNodeF m_542 g_542 bds_542 43 (dagTraceF m_542 s_542 6 f_542) l_542) = true := by decide +kernel
theorem nj_542_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_542 g_542 bds_542 43 (dagTraceF m_542 s_542 6 f_542) l_542) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_542_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_542_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_542_2 : treeBlockF 32 43 (dagCheckNodeF m_542 g_542 bds_542 43 (dagTraceF m_542 s_542 6 f_542) l_542) = true := by decide +kernel
theorem nj_542_2 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_542 g_542 bds_542 43 (dagTraceF m_542 s_542 6 f_542) l_542) k = true := block_join nj_542_1 (fun _ h1 h2 => treeBlockF_at nb_542_2 h1 h2)
theorem nc_542 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_542 g_542 bds_542 43 (dagTraceF m_542 s_542 6 f_542) l_542) k = true := nj_542_2
theorem lb_542 : LowerBin m_542 s_542 g_542 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_542 sub_542 gl_542 rc_542 nc_542

def m_604 : Nat := 0x55555555555555550000000000000000
def s_604 : List Nat := [0x11111111111111110000000000000000, 0x5050505050505050000000000000000, 0x550055005500550000000000000000, 0x5555000055550000000000000000, 0x555555550000000000000000]
def g_604 : Nat := 0x105015555550000000000000000
def bds_604 : List (Nat × List Nat × Nat × Nat) := [(m_486, s_486, 5, g_486), (m_505, s_505, 5, g_505), (m_523, s_523, 5, g_523), (m_529, s_529, 5, g_529)]
theorem kn_604 : KnownBin bds_604 := by
  intro b hb; simp only [bds_604, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_486
  · exact lb_505
  · exact lb_523
  · exact lb_529

theorem sub_604 : ∀ b ∈ bds_604, m_604 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_604, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_604 : ∀ b ∈ bds_604, canon b.1 g_604 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_604, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_604_leaf_0 (j : Nat) : Nat := unpackF 0x41f20dd902c7041742620d082601f 13 (Nat.sub j 0)
def forestCodes_604 (j : Nat) : Nat := forceW j (fun q => forestCodes_604_leaf_0 q)
def f_604 (j : Nat) : Nat × Nat := forceW (forestCodes_604 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_604_leaf_0 (j : Nat) : Nat := unpackF 0x24489121d3870a8601 7 (Nat.sub j 0)
def linkIndex_604 (j : Nat) : Nat := forceW j (fun q => linkIndex_604_leaf_0 q)
def linkData_604_leaf_0 (j : Nat) : Nat := unpackF 0x1a4058e0c4c20d201f706d017104c01f 14 (Nat.sub j 0)
def linkData_604 (j : Nat) : Nat := forceW j (fun q => linkData_604_leaf_0 q)
def l_604 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_604 linkData_604 3 10 4 p t))
set_option maxHeartbeats 0 in
theorem rc_604 : dagCheckRootsF m_604 g_604 bds_604 (dagRefF 9 (dagTraceF m_604 s_604 6 f_604) l_604 0) s_604 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_604_0 : treeBlockF 0 9 (dagCheckNodeF m_604 g_604 bds_604 9 (dagTraceF m_604 s_604 6 f_604) l_604) = true := by decide +kernel
theorem nc_604 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_604 g_604 bds_604 9 (dagTraceF m_604 s_604 6 f_604) l_604) k = true := (fun _ h1 h2 => treeBlockF_at nb_604_0 h1 h2)
theorem lb_604 : LowerBin m_604 s_604 g_604 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_604 sub_604 gl_604 rc_604 nc_604

def m_610 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000
def s_610 : List Nat := [0x22222222222222220000000000000000, 0xa0a0a0a0a0a0a0a0000000000000000, 0xaa00aa00aa00aa0000000000000000, 0xaaaa0000aaaa0000000000000000, 0xaaaaaaaa0000000000000000]
def g_610 : Nat := 0x20a02aa2aaa0000000000000000
def bds_610 : List (Nat × List Nat × Nat × Nat) := [(m_542, s_542, 7, g_542)]
theorem kn_610 : KnownBin bds_610 := by
  intro b hb; simp only [bds_610, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_542

theorem sub_610 : ∀ b ∈ bds_610, m_610 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_610, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_610 : ∀ b ∈ bds_610, canon b.1 g_610 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_610, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_610 (_ : Nat) : Nat := 0
def f_610 (j : Nat) : Nat × Nat := forceW (forestCodes_610 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_610_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_610 (j : Nat) : Nat := forceW j (fun q => linkIndex_610_leaf_0 q)
def linkData_610 (_ : Nat) : Nat := 0
def l_610 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_610 linkData_610 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_610 : dagCheckRootsF m_610 g_610 bds_610 (dagRefF 0 (dagTraceF m_610 s_610 7 f_610) l_610 0) s_610 7 = true := by decide +kernel
theorem nc_610 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_610 g_610 bds_610 0 (dagTraceF m_610 s_610 7 f_610) l_610) k = true := by omega
theorem lb_610 : LowerBin m_610 s_610 g_610 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_610 sub_610 gl_610 rc_610 nc_610

def m_615 : Nat := 0xcccccccccccccccc0000000000000000
def s_615 : List Nat := [0x44444444444444440000000000000000, 0xc0c0c0c0c0c0c0c0000000000000000, 0xcc00cc00cc00cc0000000000000000, 0xcccc0000cccc0000000000000000, 0xcccccccc0000000000000000]
def g_615 : Nat := 0xc00cc4ccc0000000000000000
def bds_615 : List (Nat × List Nat × Nat × Nat) := [(m_441, s_441, 5, g_441), (m_523, s_523, 5, g_523), (m_536, s_536, 5, g_536), (m_495, s_495, 4, g_495), (m_311, s_311, 4, g_311)]
theorem kn_615 : KnownBin bds_615 := by
  intro b hb; simp only [bds_615, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_441
  · exact lb_523
  · exact lb_536
  · exact lb_495
  · exact lb_311

theorem sub_615 : ∀ b ∈ bds_615, m_615 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_615, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_615 : ∀ b ∈ bds_615, canon b.1 g_615 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_615, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def forestCodes_615_leaf_0 (j : Nat) : Nat := unpackF 0x42f215dd02a6042742620b084601f 13 (Nat.sub j 0)
def forestCodes_615 (j : Nat) : Nat := forceW j (fun q => forestCodes_615_leaf_0 q)
def f_615 (j : Nat) : Nat × Nat := forceW (forestCodes_615 j) (fun code => (Nat.shiftRight code 10, Nat.land code (Nat.sub (Nat.shiftLeft 1 10) 1)))
def linkIndex_615_leaf_0 (j : Nat) : Nat := unpackF 0x24489121d3870a8601 7 (Nat.sub j 0)
def linkIndex_615 (j : Nat) : Nat := forceW j (fun q => linkIndex_615_leaf_0 q)
def linkData_615_leaf_0 (j : Nat) : Nat := unpackF 0x1b4054c0c4c20b202f70ad027108c01f 14 (Nat.sub j 0)
def linkData_615 (j : Nat) : Nat := forceW j (fun q => linkData_615_leaf_0 q)
def l_615 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_615 linkData_615 3 10 4 p t))
set_option maxHeartbeats 0 in
theorem rc_615 : dagCheckRootsF m_615 g_615 bds_615 (dagRefF 9 (dagTraceF m_615 s_615 6 f_615) l_615 0) s_615 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_615_0 : treeBlockF 0 9 (dagCheckNodeF m_615 g_615 bds_615 9 (dagTraceF m_615 s_615 6 f_615) l_615) = true := by decide +kernel
theorem nc_615 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_615 g_615 bds_615 9 (dagTraceF m_615 s_615 6 f_615) l_615) k = true := (fun _ h1 h2 => treeBlockF_at nb_615_0 h1 h2)
theorem lb_615 : LowerBin m_615 s_615 g_615 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_615 sub_615 gl_615 rc_615 nc_615

def m_621 : Nat := 0xff00ff00ff00ff000000000000000000
def s_621 : List Nat := [0x55005500550055000000000000000000, 0x33003300330033000000000000000000, 0xf000f000f000f000000000000000000, 0xff000000ff000000000000000000, 0xff00ff000000000000000000]
def g_621 : Nat := 0x30003007f000000000000000000
def bds_621 : List (Nat × List Nat × Nat × Nat) := [(m_542, s_542, 7, g_542)]
theorem kn_621 : KnownBin bds_621 := by
  intro b hb; simp only [bds_621, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_542

theorem sub_621 : ∀ b ∈ bds_621, m_621 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_621, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_621 : ∀ b ∈ bds_621, canon b.1 g_621 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_621, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_621 (_ : Nat) : Nat := 0
def f_621 (j : Nat) : Nat × Nat := forceW (forestCodes_621 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_621_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_621 (j : Nat) : Nat := forceW j (fun q => linkIndex_621_leaf_0 q)
def linkData_621 (_ : Nat) : Nat := 0
def l_621 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_621 linkData_621 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_621 : dagCheckRootsF m_621 g_621 bds_621 (dagRefF 0 (dagTraceF m_621 s_621 7 f_621) l_621 0) s_621 7 = true := by decide +kernel
theorem nc_621 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_621 g_621 bds_621 0 (dagTraceF m_621 s_621 7 f_621) l_621) k = true := by omega
theorem lb_621 : LowerBin m_621 s_621 g_621 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_621 sub_621 gl_621 rc_621 nc_621

def m_636 : Nat := 0xffffffffffffffff0000000000000000
def s_636 : List Nat := [0x55555555555555550000000000000000, 0x33333333333333330000000000000000, 0xf0f0f0f0f0f0f0f0000000000000000, 0xff00ff00ff00ff0000000000000000, 0xffff0000ffff0000000000000000, 0xffffffff0000000000000000]
def g_636 : Nat := 0x30f03ff7fff0000000000000000
def bds_636 : List (Nat × List Nat × Nat × Nat) := [(m_610, s_610, 8, g_610), (m_621, s_621, 8, g_621), (m_604, s_604, 7, g_604), (m_615, s_615, 7, g_615), (m_398, s_398, 5, g_398), (m_407, s_407, 5, g_407), (m_505, s_505, 5, g_505), (m_245, s_245, 4, g_245), (m_311, s_311, 4, g_311), (m_320, s_320, 4, g_320)]
theorem kn_636 : KnownBin bds_636 := by
  intro b hb; simp only [bds_636, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_610
  · exact lb_621
  · exact lb_604
  · exact lb_615
  · exact lb_398
  · exact lb_407
  · exact lb_505
  · exact lb_245
  · exact lb_311
  · exact lb_320

theorem sub_636 : ∀ b ∈ bds_636, m_636 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_636, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_636 : ∀ b ∈ bds_636, canon b.1 g_636 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_636, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130003f, 0xd0104200, 0x20340181, 0x1e020540, 0x182d018, 0x5404034, 0x40182e04, 0x60590183, 0x45061590, 0x624d062])
def forestCodes_636_leaf_0 (j : Nat) : Nat := unpackF packedNum_0 20 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x35506255, 0x50645506, 0xa04c0183, 0x5c0a0540, 0xa0640a0, 0x8540184d, 0xe0c8640c, 0xe4640184, 0x5d018550, 0x1865018])
def forestCodes_636_leaf_1 (j : Nat) : Nat := unpackF packedNum_1 20 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa6901969, 0xc01c6501, 0x1d651186, 0x2c010430, 0x1303c130, 0x84413044, 0x41486814, 0x30641584, 0x54168441, 0x1784c131])
def forestCodes_636_leaf_2 (j : Nat) : Nat := unpackF packedNum_2 20 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x95413178, 0x71904c18, 0xa2400104, 0x601a4741, 0x1b8341b0, 0x2601b854, 0xb1a5681b, 0xe01c0104, 0x2c1e8341, 0x1e03c1e0])
def forestCodes_636_leaf_3 (j : Nat) : Nat := unpackF packedNum_3 20 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4e1e15c, 0x92104101, 0x10692104, 0x49211412, 0x21169211, 0x45621365, 0x42145a21, 0x146425d6, 0x51268512, 0x26b5d269])
def forestCodes_636_leaf_4 (j : Nat) : Nat := unpackF packedNum_4 20 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc5d28454, 0xc2146526, 0x156529b6, 0x780104f2, 0x2b2502b0, 0x8602b574, 0x42d0342c, 0xca602d05, 0x74010572, 0x105b2f5])
def forestCodes_636_leaf_5 (j : Nat) : Nat := unpackF packedNum_5 20 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x693003c, 0x3105601, 0x1d6831a4, 0x52310663, 0x3135e313, 0x14334044, 0xb3535001, 0x63500114, 0x690115b3, 0x37b52011])
def forestCodes_636_leaf_6 (j : Nat) : Nat := unpackF packedNum_6 20 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24237b5e, 0x43912601, 0x912a3996, 0x65392653, 0x39565394, 0xb7801243, 0xc0124b3c, 0x124e3da3, 0x653e8350, 0x3fb6c3ec])
def forestCodes_636_leaf_7 (j : Nat) : Nat := unpackF packedNum_7 20 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x45701269, 0x44106001, 0x106c4183, 0x5b412604, 0x43e74014, 0x86001465, 0xe4501d44, 0x502d4501, 0x2e468344, 0x45034450])
def forestCodes_636_leaf_8 (j : Nat) : Nat := unpackF packedNum_8 20 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24d48245, 0x44503548, 0x985c4985, 0x5d450554, 0x44861450, 0x3c4c02c, 0x44c0444c, 0x49614c06, 0x2644a604, 0x4f12a4f1])
def forestCodes_636_leaf_9 (j : Nat) : Nat := unpackF packedNum_9 20 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd6d44a61, 0x70156544, 0x22380081, 0x4052b555, 0x53955522, 0x96552242, 0x554c6454, 0x224854c6, 0x65522585, 0x57a60524])
def forestCodes_636_leaf_10 (j : Nat) : Nat := unpackF packedNum_10 20 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81e0081b, 0x55906958, 0xa0605946, 0x605a8345, 0x5884e5a2, 0x495c041, 0x55c0695c, 0xc4655c36, 0x3c589435, 0x5f3505f0])
def forestCodes_636_leaf_11 (j : Nat) : Nat := unpackF packedNum_11 20 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x83c5894b, 0x960b5060, 0x23525896, 0x2658a426, 0x63265630, 0xc6563465, 0x16506c58, 0x603c6516, 0x26652606, 0x81f670])
def forestCodes_636_leaf_12 (j : Nat) : Nat := unpackF packedNum_12 20 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9416814e, 0x96894968, 0x8b656896, 0x6568c656, 0x6824368d, 0x24b6c018, 0x96d01868, 0x84576826, 0x5b6e96c6, 0x6fe74684])
def forestCodes_636_leaf_13 (j : Nat) : Nat := unpackF packedNum_13 20 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x96c68465, 0x870a6170, 0xd6d7181, 0x33685657, 0x73823008, 0x447402c, 0x47502474, 0x40647506, 0x34768247, 0x7782c741])
def forestCodes_636_leaf_14 (j : Nat) : Nat := unpackF packedNum_14 20 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84c74174, 0x47382778, 0xa1607987, 0x6879a507, 0x7382b79b, 0x13c7c02c, 0xc7c1747c, 0x382e7d86, 0x697e8697, 0x7f93c7e9])
def forestCodes_636_leaf_15 (j : Nat) : Nat := unpackF packedNum_15 20 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa4e7ea42, 0x7ea567e, 0xea5a81b5, 0x657ea697, 0x83a607ec, 0x82f7ed65, 0x8507473, 0x38578535, 0x5c7385b7, 0x73865870])
def forestCodes_636_leaf_16 (j : Nat) : Nat := unpackF packedNum_16 20 (Nat.sub j 256)
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x26188241, 0x97395b88, 0xa3517396, 0x2673a418, 0x8b12a8b1, 0x3698b265, 0x38b5658b, 0xe57473a4, 0x2573a498, 0x8f23e8f0])
def forestCodes_636_leaf_17 (j : Nat) : Nat := unpackF packedNum_17 20 (Nat.sub j 272)
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa5773a4f, 0x49106073, 0x106c9183, 0x5b914609, 0x73a6973a, 0x12994025, 0x173c6594, 0x3d6595a6, 0x40008377, 0x97141971])
def forestCodes_636_leaf_18 (j : Nat) : Nat := unpackF packedNum_18 20 (Nat.sub j 288)
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24c9714c, 0xb9745897, 0xa01e0083, 0x419a02e9, 0x9b8269a2, 0x9390083f, 0x29d1699c, 0xd24e9d24, 0x659d2699, 0x9f9609d4])
def forestCodes_636_leaf_19 (j : Nat) : Nat := unpackF packedNum_19 20 (Nat.sub j 304)
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa60a0134, 0x39d5659f, 0x20189c94, 0x389c94fa, 0xa3574a30, 0xb6c9c957, 0xba4c60a4, 0xc9699c95, 0x619cc659, 0xa736ca71])
def forestCodes_636_leaf_20 (j : Nat) : Nat := unpackF packedNum_20 20 (Nat.sub j 320)
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd65a8159, 0x3008479c, 0xa018a993, 0x34aa160a, 0xaa16cab1, 0x460aa260, 0xea9951aa, 0x9b51ad94, 0x4bae939a, 0xaf82e008])
def forestCodes_636_leaf_21 (j : Nat) : Nat := unpackF packedNum_21 20 (Nat.sub j 336)
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x14eb0142, 0x9af84eb0, 0x1941b193, 0x24afa43b, 0xb3128b30, 0x82e00859, 0x6b5243b4, 0x6141b484, 0x56b6458b, 0xb4a43b48])
def forestCodes_636_leaf_22 (j : Nat) : Nat := unpackF packedNum_22 20 (Nat.sub j 352)
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x129b8026, 0x9b4a4fb8, 0x933b994, 0x44ba8130, 0xbb814bb0, 0x64bb964, 0x4bd014bb, 0xe01cbb12, 0x4cbb274b, 0xba817bf0])
def forestCodes_636_leaf_23 (j : Nat) : Nat := unpackF packedNum_23 20 (Nat.sub j 368)
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x860c0174, 0x8c0938c0, 0x268c024, 0x69ba819c, 0xc382cc30, 0x465c3269, 0x5c5160c3, 0xa81bc356, 0x74c692cb, 0xba81fc6a])
def forestCodes_636_leaf_24 (j : Nat) : Nat := unpackF packedNum_24 20 (Nat.sub j 384)
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x96cc8274, 0xbba957c8, 0xa965ba95, 0x69ca861b, 0xbac65baa, 0xd65cc061, 0x100937ba, 0xdc58cd84, 0x190093bc, 0xcf12ecf0])
def forestCodes_636_leaf_25 (j : Nat) : Nat := unpackF packedNum_25 20 (Nat.sub j 400)
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8390093f, 0x5d1069d0, 0x2060d146, 0x65d2160d, 0xd3861d0c, 0x859d3b6c, 0x100947d4, 0x604ed585, 0x33d5b50d, 0xd7834d70])
def forestCodes_636_leaf_26 (j : Nat) : Nat := unpackF packedNum_26 20 (Nat.sub j 416)
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa4cd7037, 0xfd703bd8, 0x5b51d703, 0x5cda839d, 0x94bd5b, 0x81900959, 0x1dc946dc, 0xdc58dd84, 0x47dc956d, 0xdf85100b])
def forestCodes_636_leaf_27 (j : Nat) : Nat := unpackF packedNum_27 20 (Nat.sub j 432)
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x951e002e, 0xbe1019df, 0x256400b4, 0x5100b55e, 0xe3823e30, 0x44e402c, 0xbe3827e4, 0x602ce382, 0x2fe382ee, 0xe3151e38])
def forestCodes_636_leaf_28 (j : Nat) : Nat := unpackF packedNum_28 20 (Nat.sub j 448)
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x83ce8013, 0x7e8844e8, 0xa248e801, 0x1be8019e, 0xe801fe80, 0x45dec13c, 0x100c55e3, 0xd951ed85, 0x5dee819e, 0xef859edb])
def forestCodes_636_leaf_29 (j : Nat) : Nat := unpackF packedNum_29 20 (Nat.sub j 464)
def forestCodes_636_node_0 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_2 j) (forestCodes_636_leaf_1 j) (Nat.blt j 32)
def forestCodes_636_node_1 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_0 j) (forestCodes_636_leaf_0 j) (Nat.blt j 16)
def forestCodes_636_node_2 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_4 j) (forestCodes_636_leaf_3 j) (Nat.blt j 64)
def forestCodes_636_node_3 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_6 j) (forestCodes_636_leaf_5 j) (Nat.blt j 96)
def forestCodes_636_node_4 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_3 j) (forestCodes_636_node_2 j) (Nat.blt j 80)
def forestCodes_636_node_5 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_4 j) (forestCodes_636_node_1 j) (Nat.blt j 48)
def forestCodes_636_node_6 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_8 j) (forestCodes_636_leaf_7 j) (Nat.blt j 128)
def forestCodes_636_node_7 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_10 j) (forestCodes_636_leaf_9 j) (Nat.blt j 160)
def forestCodes_636_node_8 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_7 j) (forestCodes_636_node_6 j) (Nat.blt j 144)
def forestCodes_636_node_9 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_12 j) (forestCodes_636_leaf_11 j) (Nat.blt j 192)
def forestCodes_636_node_10 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_14 j) (forestCodes_636_leaf_13 j) (Nat.blt j 224)
def forestCodes_636_node_11 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_10 j) (forestCodes_636_node_9 j) (Nat.blt j 208)
def forestCodes_636_node_12 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_11 j) (forestCodes_636_node_8 j) (Nat.blt j 176)
def forestCodes_636_node_13 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_12 j) (forestCodes_636_node_5 j) (Nat.blt j 112)
def forestCodes_636_node_14 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_17 j) (forestCodes_636_leaf_16 j) (Nat.blt j 272)
def forestCodes_636_node_15 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_14 j) (forestCodes_636_leaf_15 j) (Nat.blt j 256)
def forestCodes_636_node_16 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_19 j) (forestCodes_636_leaf_18 j) (Nat.blt j 304)
def forestCodes_636_node_17 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_21 j) (forestCodes_636_leaf_20 j) (Nat.blt j 336)
def forestCodes_636_node_18 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_17 j) (forestCodes_636_node_16 j) (Nat.blt j 320)
def forestCodes_636_node_19 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_18 j) (forestCodes_636_node_15 j) (Nat.blt j 288)
def forestCodes_636_node_20 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_23 j) (forestCodes_636_leaf_22 j) (Nat.blt j 368)
def forestCodes_636_node_21 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_25 j) (forestCodes_636_leaf_24 j) (Nat.blt j 400)
def forestCodes_636_node_22 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_21 j) (forestCodes_636_node_20 j) (Nat.blt j 384)
def forestCodes_636_node_23 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_27 j) (forestCodes_636_leaf_26 j) (Nat.blt j 432)
def forestCodes_636_node_24 (j : Nat) : Nat := Bool.rec (forestCodes_636_leaf_29 j) (forestCodes_636_leaf_28 j) (Nat.blt j 464)
def forestCodes_636_node_25 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_24 j) (forestCodes_636_node_23 j) (Nat.blt j 448)
def forestCodes_636_node_26 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_25 j) (forestCodes_636_node_22 j) (Nat.blt j 416)
def forestCodes_636_node_27 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_26 j) (forestCodes_636_node_19 j) (Nat.blt j 352)
def forestCodes_636_node_28 (j : Nat) : Nat := Bool.rec (forestCodes_636_node_27 j) (forestCodes_636_node_13 j) (Nat.blt j 240)
def forestCodes_636 (j : Nat) : Nat := forceW j (fun q => forestCodes_636_node_28 q)
def f_636 (j : Nat) : Nat × Nat := forceW (forestCodes_636 j) (fun code => (Nat.shiftRight code 11, Nat.land code (Nat.sub (Nat.shiftLeft 1 11) 1)))
def linkIndex_636_leaf_0 (j : Nat) : Nat := unpackF 0x11c0238047008071000200040007c20f801f003e007820b5e0bd801b0001 15 (Nat.sub j 0)
def linkIndex_636_leaf_1 (j : Nat) : Nat := unpackF 0x154228905100a01140028004d189a0134026804d008e611c0238047008e0 15 (Nat.sub j 16)
def linkIndex_636_leaf_2 (j : Nat) : Nat := unpackF 0x1ac635806910d201a0234006518ca019402f1c5d08ba016862c845808ac2 15 (Nat.sub j 32)
def linkIndex_636_leaf_3 (j : Nat) : Nat := unpackF 0x208041008108fa41f403e807d00fa01e863b8c7700e451c8038086e10dc0 15 (Nat.sub j 48)
def linkIndex_636_leaf_4 (j : Nat) : Nat := unpackF 0x25804b009221240244248809101220244048809101220244041b88209040 15 (Nat.sub j 64)
def linkIndex_636_leaf_5 (j : Nat) : Nat := unpackF 0x28c05104a201440288050089e113c027804c94980930025c24b8097012c1 15 (Nat.sub j 80)
def linkIndex_636_leaf_6 (j : Nat) : Nat := unpackF 0x2e085b84b7016642cc05790af015c12b425680ad015a02a865218a401461 15 (Nat.sub j 96)
def linkIndex_636_leaf_7 (j : Nat) : Nat := unpackF 0x35826b00d129a2033486680c92192032406404c80190031c25e2cbc01780 15 (Nat.sub j 112)
def linkIndex_636_leaf_8 (j : Nat) : Nat := unpackF 0x3e407c80f809f003e0077a4e269c2137c46f80df01be037826d10d719ae0 15 (Nat.sub j 128)
def linkIndex_636_leaf_9 (j : Nat) : Nat := unpackF 0x448087110c1214242048401080204640427f88ff01fe03ec87d80fb01f22 15 (Nat.sub j 144)
def linkIndex_636_leaf_10 (j : Nat) : Nat := unpackF 0x4948928125024a049409281221a44048429081200a346454a8a051212240 15 (Nat.sub j 160)
def linkIndex_636_leaf_11 (j : Nat) : Nat := unpackF 0x5100a01140028005000a00140027274e409c81380a6a34d409815293a520 15 (Nat.sub j 176)
def linkIndex_636_leaf_12 (j : Nat) : Nat := unpackF 0x5700ad095a02b0255c2a8995102a205440a51d4a029025200a4014422880 15 (Nat.sub j 192)
def linkIndex_636_leaf_13 (j : Nat) : Nat := unpackF 0x5d82bb01750ae815d00b88d7102da45b40b6816d02da05b40b6816542b89 15 (Nat.sub j 208)
def linkIndex_636_leaf_14 (j : Nat) : Nat := unpackF 0x6906d201a2134406880cf8d9f0330760acc00980030005f46be05772aee0 15 (Nat.sub j 224)
def linkIndex_636_leaf_15 (j : Nat) : Nat := unpackF 0x70c2e181b66b6c06d42da05b4035e56bc0d781af035c16a4ad481a7134e0 15 (Nat.sub j 240)
def linkIndex_636_leaf_16 (j : Nat) : Nat := unpackF 0x7300e585cb039607282e311c6038c07142e281c5038a07102e201c403880 15 (Nat.sub j 256)
def linkIndex_636_leaf_17 (j : Nat) : Nat := unpackF 0x7a40f389e703c6478c0f181e303c6078c0ec2dd803aa37502e909d203986 15 (Nat.sub j 272)
def linkIndex_636_leaf_18 (j : Nat) : Nat := unpackF 0x81810095fe1bfa17e48fc81f903e857cc2f905f203e407c42f691e923d20 15 (Nat.sub j 288)
def linkIndex_636_leaf_19 (j : Nat) : Nat := unpackF 0x89c7138227044e089c10fa2164c2c0848907120b1c0c58181030206040c0 15 (Nat.sub j 304)
def linkIndex_636_leaf_20 (j : Nat) : Nat := unpackF 0x8ec51b92360c6c08d811b0234146618cc117922f045648ac115822b04541 15 (Nat.sub j 320)
def linkIndex_636_leaf_21 (j : Nat) : Nat := unpackF 0x93cb27824c1c98092472482490492092412406480486590071f863f047a2 15 (Nat.sub j 336)
def linkIndex_636_leaf_22 (j : Nat) : Nat := unpackF 0x9a8135026a04d029a0133865f44be097c12d925b04b6095c92b825704a83 15 (Nat.sub j 352)
def linkIndex_636_leaf_23 (j : Nat) : Nat := unpackF 0xa6c14c8a99052c3a5814a0a9405280a447451e73bce609c4538827104d47 15 (Nat.sub j 368)
def linkIndex_636_leaf_24 (j : Nat) : Nat := unpackF 0xaec35d06b52d6a0ad415a06b405680acc35336a6054a1a9415282a21d367 15 (Nat.sub j 384)
def linkIndex_636_leaf_25 (j : Nat) : Nat := unpackF 0xb8896e96dd05ba0b6c56b92d60da06b309650ac245840b0816102c10d785 15 (Nat.sub j 400)
def linkIndex_636_leaf_26 (j : Nat) : Nat := unpackF 0xc44586930d06162c14d8283021e002becb7d82fb05f03be01789eea3dcc4 15 (Nat.sub j 416)
def linkIndex_636_leaf_27 (j : Nat) : Nat := unpackF 0xc949928325064a0c8c591071a46302c6018c031426280c5018a03130e260 15 (Nat.sub j 432)
def linkIndex_636_leaf_28 (j : Nat) : Nat := unpackF 0xd503a81350069c2d343a6074c06904cf9599af31165c3cb81958f2b06522 15 (Nat.sub j 448)
def linkIndex_636_leaf_29 (j : Nat) : Nat := unpackF 0xdf03be037b0ef60dc93b80b7006dc2db05b4136806ca3d941b2836126aac 15 (Nat.sub j 464)
def linkIndex_636_leaf_30 (j : Nat) : Nat := unpackF 0x6fa0 15 (Nat.sub j 480)
def linkIndex_636_node_0 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_2 j) (linkIndex_636_leaf_1 j) (Nat.blt j 32)
def linkIndex_636_node_1 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_0 j) (linkIndex_636_leaf_0 j) (Nat.blt j 16)
def linkIndex_636_node_2 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_4 j) (linkIndex_636_leaf_3 j) (Nat.blt j 64)
def linkIndex_636_node_3 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_6 j) (linkIndex_636_leaf_5 j) (Nat.blt j 96)
def linkIndex_636_node_4 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_3 j) (linkIndex_636_node_2 j) (Nat.blt j 80)
def linkIndex_636_node_5 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_4 j) (linkIndex_636_node_1 j) (Nat.blt j 48)
def linkIndex_636_node_6 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_8 j) (linkIndex_636_leaf_7 j) (Nat.blt j 128)
def linkIndex_636_node_7 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_10 j) (linkIndex_636_leaf_9 j) (Nat.blt j 160)
def linkIndex_636_node_8 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_7 j) (linkIndex_636_node_6 j) (Nat.blt j 144)
def linkIndex_636_node_9 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_12 j) (linkIndex_636_leaf_11 j) (Nat.blt j 192)
def linkIndex_636_node_10 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_14 j) (linkIndex_636_leaf_13 j) (Nat.blt j 224)
def linkIndex_636_node_11 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_10 j) (linkIndex_636_node_9 j) (Nat.blt j 208)
def linkIndex_636_node_12 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_11 j) (linkIndex_636_node_8 j) (Nat.blt j 176)
def linkIndex_636_node_13 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_12 j) (linkIndex_636_node_5 j) (Nat.blt j 112)
def linkIndex_636_node_14 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_16 j) (linkIndex_636_leaf_15 j) (Nat.blt j 256)
def linkIndex_636_node_15 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_18 j) (linkIndex_636_leaf_17 j) (Nat.blt j 288)
def linkIndex_636_node_16 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_15 j) (linkIndex_636_node_14 j) (Nat.blt j 272)
def linkIndex_636_node_17 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_20 j) (linkIndex_636_leaf_19 j) (Nat.blt j 320)
def linkIndex_636_node_18 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_22 j) (linkIndex_636_leaf_21 j) (Nat.blt j 352)
def linkIndex_636_node_19 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_18 j) (linkIndex_636_node_17 j) (Nat.blt j 336)
def linkIndex_636_node_20 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_19 j) (linkIndex_636_node_16 j) (Nat.blt j 304)
def linkIndex_636_node_21 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_24 j) (linkIndex_636_leaf_23 j) (Nat.blt j 384)
def linkIndex_636_node_22 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_26 j) (linkIndex_636_leaf_25 j) (Nat.blt j 416)
def linkIndex_636_node_23 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_22 j) (linkIndex_636_node_21 j) (Nat.blt j 400)
def linkIndex_636_node_24 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_28 j) (linkIndex_636_leaf_27 j) (Nat.blt j 448)
def linkIndex_636_node_25 (j : Nat) : Nat := Bool.rec (linkIndex_636_leaf_30 j) (linkIndex_636_leaf_29 j) (Nat.blt j 480)
def linkIndex_636_node_26 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_25 j) (linkIndex_636_node_24 j) (Nat.blt j 464)
def linkIndex_636_node_27 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_26 j) (linkIndex_636_node_23 j) (Nat.blt j 432)
def linkIndex_636_node_28 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_27 j) (linkIndex_636_node_20 j) (Nat.blt j 368)
def linkIndex_636_node_29 (j : Nat) : Nat := Bool.rec (linkIndex_636_node_28 j) (linkIndex_636_node_13 j) (Nat.blt j 240)
def linkIndex_636 (j : Nat) : Nat := forceW j (fun q => linkIndex_636_node_29 q)
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130003f, 0xb5181700, 0x781f5801, 0x37730336, 0x9983b968, 0x479c03f, 0x9af04ba9, 0xa133b405, 0x3bcd137b, 0xd013fce9])
def linkData_636_leaf_0 (j : Nat) : Nat := unpackF packedNum_30 20 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x94bd5147, 0x7dc159db, 0x1b4bdf34, 0x55e2b55e, 0x1042ed4, 0x84712843, 0xe1d84b19, 0xa84f2084, 0x5b2e8572, 0x308692f8])
def linkData_636_leaf_1 (j : Nat) : Nat := unpackF packedNum_31 20 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x94b34943, 0x93695b35, 0x8a423716, 0x4b3c2433, 0x3e24e3d2, 0xc5740269, 0x54345b40, 0x15654446, 0x1e0181d5, 0x382d030])
def linkData_636_leaf_2 (j : Nat) : Nat := unpackF packedNum_32 20 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8340502e, 0xd0983505, 0xd84e0c04, 0x5d0e8550, 0xf8650f0, 0xa6910169, 0x51146510, 0x20341256, 0x34028540, 0x4854040])
def linkData_636_leaf_3 (j : Nat) : Nat := unpackF packedNum_33 20 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x95906059, 0xd0724506, 0x825507a4, 0x5508b550, 0x201c094, 0x4c0402c, 0xc0a8540a, 0xb8640b05, 0x540a0340, 0xd0640c8])
def linkData_636_leaf_4 (j : Nat) : Nat := unpackF packedNum_34 20 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81c0e464, 0x40482c02, 0xc84c0a83, 0x340b0340, 0xd04c0b8, 0x84406044, 0xc0883406, 0x186c0e04, 0x2c090341, 0x1383c130])
def linkData_636_leaf_5 (j : Nat) : Nat := unpackF packedNum_35 20 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6414044, 0xc1715416, 0x81780c15, 0x4c148441, 0x150680a0, 0x84415844, 0x40c84c16, 0x784c1483, 0x44168541, 0x18954150])
def linkData_636_leaf_6 (j : Nat) : Nat := unpackF packedNum_36 20 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c15834, 0xc1704019, 0xa2400d85, 0x681ac741, 0xe04c1d5, 0xa601b060, 0xc1b8341c, 0xc0541904, 0x2c1e01c1, 0x1f83c1f0])
def linkData_636_leaf_7 (j : Nat) : Nat := unpackF packedNum_37 20 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8342015c, 0x1178441e, 0x18492104, 0x41220692, 0x23149229, 0x34d23969, 0x51e34e0c, 0x4c562436, 0x642545a2, 0x29465264])
def linkData_636_leaf_8 (j : Nat) : Nat := unpackF packedNum_38 20 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd642a565, 0x12685125, 0x7b5d2715, 0x5428c5d2, 0x29b6c284, 0x5025c58, 0x8200580c, 0xba502b07, 0x602c5742, 0x2e2602c8])
def linkData_636_leaf_9 (j : Nat) : Nat := unpackF packedNum_39 20 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8542d034, 0xc2f5742d, 0x10563003, 0x52328663, 0x2b15e181, 0xb5e33352, 0x1884033, 0x256831a4, 0x44318543, 0x1e010340])
def linkData_636_leaf_10 (j : Nat) : Nat := unpackF packedNum_40 20 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x93c2105c, 0x83535013, 0x185c1e01, 0x501f93c2, 0x3013c363, 0x5e10052, 0xe37b5222, 0xa0453835, 0x692b84d1, 0x39126330])
def linkData_636_leaf_11 (j : Nat) : Nat := unpackF packedNum_41 20 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1413a12a, 0x93614935, 0xaa653796, 0x653b4653, 0x399643bd, 0x2039924, 0x82285c1e, 0xcb781312, 0x5c1e0283, 0x1f128230])
def linkData_636_leaf_12 (j : Nat) : Nat := unpackF packedNum_42 20 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8353da3c, 0x9338693e, 0xdb4e3816, 0x6c3f4653, 0x108523fb, 0xb522385e, 0x2484c3c, 0x206c4106, 0x3442a604, 0x2505c418])
def linkData_636_leaf_13 (j : Nat) : Nat := unpackF packedNum_43 20 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x85c43e74, 0x51104225, 0x604c1a84, 0x4e2c04d2, 0x44860290, 0x1614b861, 0xe3b2424e, 0xea603f24, 0x6d502614, 0x4501d50d])
def linkData_636_leaf_14 (j : Nat) : Nat := unpackF packedNum_44 20 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2d4581e, 0x44702e46, 0x90354783, 0x552c84d4, 0x4b05d4a8, 0x24546834, 0xc48a4d48, 0xd04c4682, 0x5c498542, 0x498344a0])
def linkData_636_leaf_15 (j : Nat) : Nat := unpackF packedNum_45 20 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x342d84c, 0xc4c02c4a, 0xd0444c83, 0x544d8644, 0x2c95c1b1, 0x4c1b844, 0xc1c0442d, 0x685c2d84, 0x454c93c2, 0x2e04d1c8])
def linkData_636_leaf_16 (j : Nat) : Nat := unpackF packedNum_46 20 (Nat.sub j 256)
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x92a4f126, 0x82705c4f, 0x884c4c12, 0x4e120422, 0x2f0552a0, 0xc593ba42, 0x5223843, 0x42425324, 0x58562485, 0x5746556a])
def linkData_636_leaf_17 (j : Nat) : Nat := unpackF packedNum_47 20 (Nat.sub j 272)
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x95552b55, 0x45496553, 0x5c655546, 0x4052a385, 0x55a42552, 0x81e57a60, 0x35b84e58, 0x14b5e94, 0x42619696, 0x64c6562a])
def linkData_636_leaf_18 (j : Nat) : Nat := unpackF packedNum_48 20 (Nat.sub j 288)
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84e1e042, 0x2590690d, 0x9c653da4, 0x600e04c5, 0x5b2605a0, 0x315a834, 0x1030391e, 0xc8495c04, 0x655d0695, 0x5e4655db])
def linkData_636_leaf_19 (j : Nat) : Nat := unpackF packedNum_49 20 (Nat.sub j 304)
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3c1e018, 0x5c15c5f, 0x30145fb5, 0x5c6083c0, 0x613505c9, 0x3525d15e, 0x63d81e62, 0xf9416302, 0x69611495, 0x63a65621])
def linkData_636_leaf_20 (j : Nat) : Nat := unpackF packedNum_50 20 (Nat.sub j 320)
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81e64465, 0xc5e04e59, 0x59616506, 0x60642426, 0x5a05166a, 0x3c5a018, 0x65b01e66, 0x892e6702, 0x436814e5, 0x6ca4b6ba])
def linkData_636_leaf_21 (j : Nat) : Nat := unpackF packedNum_51 20 (Nat.sub j 336)
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4576da69, 0x56f45b6e, 0x2d657046, 0x391e1317, 0x68941051, 0x96969149, 0x56a36569, 0xb5656ac6, 0x286c0186, 0x3da3c1e1])
def linkData_636_leaf_22 (j : Nat) : Nat := unpackF packedNum_52 20 (Nat.sub j 352)
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1868a5c, 0xc051246d, 0x9a5e6925, 0x746e96c6, 0x5992e6fe, 0x96c6a94e, 0xd7126170, 0xa1517256, 0x28718185, 0x5b23c5a1])
def linkData_636_leaf_23 (j : Nat) : Nat := unpackF packedNum_53 20 (Nat.sub j 368)
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc596b14e, 0x3010226f, 0x90277382, 0x2e7b82b7, 0x8482f7e0, 0x85b86057, 0x38786586, 0xe92b3492, 0x698915b5, 0x8aa41899])
def linkData_636_leaf_24 (j : Nat) : Nat := unpackF packedNum_54 20 (Nat.sub j 384)
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa498da43, 0x79024f8e, 0x325b90a5, 0x6593a699, 0x96565954, 0x8447402c, 0x42105c74, 0x71347606, 0x740393c7, 0x75024781])
def linkData_636_leaf_25 (j : Nat) : Nat := unpackF packedNum_55 20 (Nat.sub j 400)
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8640402c, 0xc7682475, 0x782c0482, 0x54750347, 0x75834768, 0x207884c, 0x40503c77, 0xaa507987, 0x607b3687, 0x1e01c7a1])
def linkData_636_leaf_26 (j : Nat) : Nat := unpackF packedNum_56 20 (Nat.sub j 416)
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5c7c02c, 0x47c93c5c, 0x78247d17, 0x217d86c7, 0x5f029138, 0x92d7e869, 0x91e12e03, 0x2427f16, 0x5680a4e8, 0x8225a812])
def linkData_636_leaf_27 (j : Nat) : Nat := unpackF packedNum_57 20 (Nat.sub j 432)
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x46582a69, 0xc8456583, 0x1b507f93, 0x3083a608, 0x7c838038, 0xb5085074, 0xc7fa6085, 0x80228705, 0x2a798267, 0x8502e7d0])
def linkData_636_leaf_28 (j : Nat) : Nat := unpackF packedNum_58 20 (Nat.sub j 448)
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa6188241, 0xc7a03488, 0x715c7f83, 0x3e100328, 0x8a3517e8, 0x83d7a835, 0x68806585, 0xb92a8b12, 0x39351318, 0x8a1695f9])
def linkData_636_leaf_29 (j : Nat) : Nat := unpackF packedNum_59 20 (Nat.sub j 464)
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb698c265, 0x8d5658c, 0x3c1e02, 0x74741288, 0x8f0258e5, 0x82c8fa3e, 0x81e04880, 0xfc5c7c14, 0x608102c8, 0x9206c910])
def linkData_636_leaf_30 (j : Nat) : Nat := unpackF packedNum_60 20 (Nat.sub j 480)
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x83492c60, 0xc8182c91, 0x40258203, 0x3e108329, 0x94929828, 0x228cb51, 0x18302e11, 0x5a618e24, 0x228383c9, 0x8402e120])
def linkData_636_leaf_31 (j : Nat) : Nat := unpackF packedNum_61 20 (Nat.sub j 496)
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1408d241, 0xc9794197, 0x8a4c9814, 0x1e994589, 0x9a82e9a0, 0x12b35923, 0x29b24160, 0x502e1e02, 0x118fa410, 0x30191e0])
def linkData_636_leaf_32 (j : Nat) : Nat := unpackF packedNum_62 20 (Nat.sub j 512)
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8291f821, 0x68f81e60, 0x61319b82, 0x39611393, 0xa19439c9, 0x157a294f, 0x9a595ba4, 0xa34ea616, 0x65a6c659, 0x1e142a8d])
def linkData_636_leaf_33 (j : Nat) : Nat := unpackF packedNum_63 20 (Nat.sub j 528)
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1690d94e, 0xe9da429d, 0xea699e24, 0x659f4659, 0xe14ca15, 0xa609f960, 0x8a0134a0, 0xe148a201, 0x5c9da481, 0xa30388fc])
def linkData_636_leaf_34 (j : Nat) : Nat := unpackF packedNum_64 20 (Nat.sub j 544)
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb449e148, 0x4a3d740d, 0x4b6c0e34, 0x49a5460a, 0x9f1399ea, 0x161a394d, 0x8a7b6ca7, 0xa489f94, 0x599f951a, 0xa1139a81])
def linkData_636_leaf_35 (j : Nat) : Nat := unpackF packedNum_65 20 (Nat.sub j 560)
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x151a9933, 0x8ae351ad, 0xa960aa01, 0x60ab96ca, 0xacc60ac2, 0x942ab134, 0x2ad94eaa, 0xa931ac24, 0x41ae939a, 0xaf82eac9])
def linkData_636_leaf_36 (j : Nat) : Nat := unpackF packedNum_66 20 (Nat.sub j 576)
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x923b104e, 0x38914336, 0x21b2a4, 0x4eb01423, 0x87041b09, 0x939b0131, 0x4b2141b1, 0x2cb302, 0x28b205cb, 0xb482eb39])
def linkData_636_leaf_37 (j : Nat) : Nat := unpackF packedNum_67 20 (Nat.sub j 592)
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x56b5846, 0xb37123b7, 0x99436192, 0x4fb7a438, 0xb5243b92, 0xc58b6141, 0xeb8026b6, 0x121b503, 0x31b89291, 0x62139379])
def linkData_636_leaf_38 (j : Nat) : Nat := unpackF packedNum_68 20 (Nat.sub j 608)
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1218a151, 0x1b994938, 0xa8130101, 0x19bf817b, 0xc601bc28, 0x821c781f, 0x93c02338, 0xb82f6282, 0x438a8416, 0x9b0498d8])
def linkData_636_leaf_39 (j : Nat) : Nat := unpackF packedNum_69 20 (Nat.sub j 624)
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x857a184f, 0x9b285ba9, 0x9157b786, 0x65c995bc, 0xcb269ca1, 0xd65cbc65, 0x48003ccc, 0x285cbb04, 0x24bc8642, 0x1928bd9])
def linkData_636_leaf_40 (j : Nat) : Nat := unpackF packedNum_70 20 (Nat.sub j 640)
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x814bea74, 0x402018bb, 0xd014bc16, 0x1c02818b, 0xbb834be0, 0x34bd054, 0xbf04cbc, 0x9030bd81, 0x2c8b0503, 0xc0174031])
def linkData_636_leaf_41 (j : Nat) : Nat := unpackF packedNum_71 20 (Nat.sub j 656)
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x268c1a48, 0x39820c2, 0x1138c086, 0x1dc1264c, 0x1e01e018, 0x122c3069, 0x26c12e13, 0x214e7414, 0x5aaa156a, 0xb8969b39])
def linkData_636_leaf_42 (j : Nat) : Nat := unpackF packedNum_72 20 (Nat.sub j 672)
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc65c4269, 0xcc5d65c4, 0x5160c382, 0x2c01920c, 0x3a130c69, 0x2748b950, 0xbe014c7, 0x6828c396, 0x3c1e12cc, 0x6895c9d9])
def linkData_636_leaf_43 (j : Nat) : Nat := unpackF packedNum_73 20 (Nat.sub j 688)
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x96cc8274, 0x5be811c8, 0x7019c001, 0x21c801dc, 0x638293a8, 0x8618c041, 0x8c0924ca, 0x811c392, 0x31c40191, 0x8c8513c8])
def linkData_636_leaf_44 (j : Nat) : Nat := unpackF packedNum_74 20 (Nat.sub j 704)
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81911011, 0x93b021c4, 0xe0416402, 0x28cc0618, 0x12011c51, 0x821c5819, 0x18d0413b, 0xe458cd84, 0x23cf019c, 0x6c82f3d0])
def linkData_636_leaf_45 (j : Nat) : Nat := unpackF packedNum_75 20 (Nat.sub j 720)
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x92e8e841, 0xe1e022cf, 0xf1220502, 0x116d12e1, 0x30191e0, 0x8413d821, 0x93e0118f, 0x43d083, 0x69a284f9, 0xcfb4eb90])
def linkData_636_leaf_46 (j : Nat) : Nat := unpackF packedNum_76 20 (Nat.sub j 736)
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x42d3465, 0x90d84e1e, 0xc142d106, 0x69a314e7, 0xd1c65b99, 0x600e04c, 0x1d2960d2, 0x18393f01, 0x61a384dd, 0xd436cd38])
def linkData_636_leaf_47 (j : Nat) : Nat := unpackF packedNum_77 20 (Nat.sub j 752)
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x948d2048, 0x13f811d2, 0x4859d205, 0x3f90833d, 0xd5851a40, 0x351d6b50, 0x2db35cda, 0x604e9104, 0x37d7033d, 0xd903bd80])
def linkData_636_leaf_48 (j : Nat) : Nat := unpackF packedNum_78 20 (Nat.sub j 768)
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82cd983f, 0xcd783481, 0x1031d8a4, 0x41da8399, 0xa504d928, 0x84f93043, 0x3dc819a5, 0xd82f4002, 0x4f938436, 0xdd146a60])
def linkData_636_leaf_49 (j : Nat) : Nat := unpackF packedNum_79 20 (Nat.sub j 784)
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x243de956, 0x194943cb, 0xe458dd84, 0x1f40813d, 0xdf8516e0, 0x22e0951, 0x1e002e41, 0x10194101, 0x1342821e, 0x6f01f430])
def linkData_636_leaf_50 (j : Nat) : Nat := unpackF packedNum_80 20 (Nat.sub j 800)
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x813e2564, 0x36f81f43, 0x70174401, 0x1f6481b5, 0x95033700, 0x51a683f, 0xfcb933e3, 0x7951d313, 0x22ecc5de, 0xe3823448])
def linkData_636_leaf_51 (j : Nat) : Nat := unpackF packedNum_81 20 (Nat.sub j 816)
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82be5027, 0xfe682ee5, 0xe123e702, 0x436592b4, 0xd3a4fcc2, 0x844e402c, 0xc2685ce4, 0x682c4613, 0x1c4703c4, 0xe602c5a0])
def linkData_636_leaf_52 (j : Nat) : Nat := unpackF packedNum_82 20 (Nat.sub j 832)
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x294c821, 0xe4612d66, 0x60305a12, 0x13448114, 0xe9817e80, 0x1bea819, 0x1eb81feb, 0x234e82, 0x2f668295, 0x95843710])
def linkData_636_leaf_53 (j : Nat) : Nat := unpackF packedNum_83 20 (Nat.sub j 848)
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x83ca704f, 0xce9044e8, 0x51282705, 0x2c4f0304, 0xea248459, 0x1e4501d, 0xe4c1225a, 0x51207192, 0x2c4f9304, 0xec13c5a1])
def linkData_636_leaf_54 (j : Nat) : Nat := unpackF packedNum_84 20 (Nat.sub j 864)
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f50813, 0xf5101372, 0x60337281, 0x51a883f9, 0xcc933ed8, 0x349ee151, 0x9ef35de2, 0xf859ee81, 0xe])
def linkData_636_leaf_55 (j : Nat) : Nat := unpackF packedNum_85 20 (Nat.sub j 880)
def linkData_636_node_0 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_2 j) (linkData_636_leaf_1 j) (Nat.blt j 32)
def linkData_636_node_1 (j : Nat) : Nat := Bool.rec (linkData_636_node_0 j) (linkData_636_leaf_0 j) (Nat.blt j 16)
def linkData_636_node_2 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_4 j) (linkData_636_leaf_3 j) (Nat.blt j 64)
def linkData_636_node_3 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_6 j) (linkData_636_leaf_5 j) (Nat.blt j 96)
def linkData_636_node_4 (j : Nat) : Nat := Bool.rec (linkData_636_node_3 j) (linkData_636_node_2 j) (Nat.blt j 80)
def linkData_636_node_5 (j : Nat) : Nat := Bool.rec (linkData_636_node_4 j) (linkData_636_node_1 j) (Nat.blt j 48)
def linkData_636_node_6 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_9 j) (linkData_636_leaf_8 j) (Nat.blt j 144)
def linkData_636_node_7 (j : Nat) : Nat := Bool.rec (linkData_636_node_6 j) (linkData_636_leaf_7 j) (Nat.blt j 128)
def linkData_636_node_8 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_11 j) (linkData_636_leaf_10 j) (Nat.blt j 176)
def linkData_636_node_9 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_13 j) (linkData_636_leaf_12 j) (Nat.blt j 208)
def linkData_636_node_10 (j : Nat) : Nat := Bool.rec (linkData_636_node_9 j) (linkData_636_node_8 j) (Nat.blt j 192)
def linkData_636_node_11 (j : Nat) : Nat := Bool.rec (linkData_636_node_10 j) (linkData_636_node_7 j) (Nat.blt j 160)
def linkData_636_node_12 (j : Nat) : Nat := Bool.rec (linkData_636_node_11 j) (linkData_636_node_5 j) (Nat.blt j 112)
def linkData_636_node_13 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_16 j) (linkData_636_leaf_15 j) (Nat.blt j 256)
def linkData_636_node_14 (j : Nat) : Nat := Bool.rec (linkData_636_node_13 j) (linkData_636_leaf_14 j) (Nat.blt j 240)
def linkData_636_node_15 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_18 j) (linkData_636_leaf_17 j) (Nat.blt j 288)
def linkData_636_node_16 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_20 j) (linkData_636_leaf_19 j) (Nat.blt j 320)
def linkData_636_node_17 (j : Nat) : Nat := Bool.rec (linkData_636_node_16 j) (linkData_636_node_15 j) (Nat.blt j 304)
def linkData_636_node_18 (j : Nat) : Nat := Bool.rec (linkData_636_node_17 j) (linkData_636_node_14 j) (Nat.blt j 272)
def linkData_636_node_19 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_23 j) (linkData_636_leaf_22 j) (Nat.blt j 368)
def linkData_636_node_20 (j : Nat) : Nat := Bool.rec (linkData_636_node_19 j) (linkData_636_leaf_21 j) (Nat.blt j 352)
def linkData_636_node_21 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_25 j) (linkData_636_leaf_24 j) (Nat.blt j 400)
def linkData_636_node_22 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_27 j) (linkData_636_leaf_26 j) (Nat.blt j 432)
def linkData_636_node_23 (j : Nat) : Nat := Bool.rec (linkData_636_node_22 j) (linkData_636_node_21 j) (Nat.blt j 416)
def linkData_636_node_24 (j : Nat) : Nat := Bool.rec (linkData_636_node_23 j) (linkData_636_node_20 j) (Nat.blt j 384)
def linkData_636_node_25 (j : Nat) : Nat := Bool.rec (linkData_636_node_24 j) (linkData_636_node_18 j) (Nat.blt j 336)
def linkData_636_node_26 (j : Nat) : Nat := Bool.rec (linkData_636_node_25 j) (linkData_636_node_12 j) (Nat.blt j 224)
def linkData_636_node_27 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_30 j) (linkData_636_leaf_29 j) (Nat.blt j 480)
def linkData_636_node_28 (j : Nat) : Nat := Bool.rec (linkData_636_node_27 j) (linkData_636_leaf_28 j) (Nat.blt j 464)
def linkData_636_node_29 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_32 j) (linkData_636_leaf_31 j) (Nat.blt j 512)
def linkData_636_node_30 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_34 j) (linkData_636_leaf_33 j) (Nat.blt j 544)
def linkData_636_node_31 (j : Nat) : Nat := Bool.rec (linkData_636_node_30 j) (linkData_636_node_29 j) (Nat.blt j 528)
def linkData_636_node_32 (j : Nat) : Nat := Bool.rec (linkData_636_node_31 j) (linkData_636_node_28 j) (Nat.blt j 496)
def linkData_636_node_33 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_37 j) (linkData_636_leaf_36 j) (Nat.blt j 592)
def linkData_636_node_34 (j : Nat) : Nat := Bool.rec (linkData_636_node_33 j) (linkData_636_leaf_35 j) (Nat.blt j 576)
def linkData_636_node_35 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_39 j) (linkData_636_leaf_38 j) (Nat.blt j 624)
def linkData_636_node_36 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_41 j) (linkData_636_leaf_40 j) (Nat.blt j 656)
def linkData_636_node_37 (j : Nat) : Nat := Bool.rec (linkData_636_node_36 j) (linkData_636_node_35 j) (Nat.blt j 640)
def linkData_636_node_38 (j : Nat) : Nat := Bool.rec (linkData_636_node_37 j) (linkData_636_node_34 j) (Nat.blt j 608)
def linkData_636_node_39 (j : Nat) : Nat := Bool.rec (linkData_636_node_38 j) (linkData_636_node_32 j) (Nat.blt j 560)
def linkData_636_node_40 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_44 j) (linkData_636_leaf_43 j) (Nat.blt j 704)
def linkData_636_node_41 (j : Nat) : Nat := Bool.rec (linkData_636_node_40 j) (linkData_636_leaf_42 j) (Nat.blt j 688)
def linkData_636_node_42 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_46 j) (linkData_636_leaf_45 j) (Nat.blt j 736)
def linkData_636_node_43 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_48 j) (linkData_636_leaf_47 j) (Nat.blt j 768)
def linkData_636_node_44 (j : Nat) : Nat := Bool.rec (linkData_636_node_43 j) (linkData_636_node_42 j) (Nat.blt j 752)
def linkData_636_node_45 (j : Nat) : Nat := Bool.rec (linkData_636_node_44 j) (linkData_636_node_41 j) (Nat.blt j 720)
def linkData_636_node_46 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_51 j) (linkData_636_leaf_50 j) (Nat.blt j 816)
def linkData_636_node_47 (j : Nat) : Nat := Bool.rec (linkData_636_node_46 j) (linkData_636_leaf_49 j) (Nat.blt j 800)
def linkData_636_node_48 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_53 j) (linkData_636_leaf_52 j) (Nat.blt j 848)
def linkData_636_node_49 (j : Nat) : Nat := Bool.rec (linkData_636_leaf_55 j) (linkData_636_leaf_54 j) (Nat.blt j 880)
def linkData_636_node_50 (j : Nat) : Nat := Bool.rec (linkData_636_node_49 j) (linkData_636_node_48 j) (Nat.blt j 864)
def linkData_636_node_51 (j : Nat) : Nat := Bool.rec (linkData_636_node_50 j) (linkData_636_node_47 j) (Nat.blt j 832)
def linkData_636_node_52 (j : Nat) : Nat := Bool.rec (linkData_636_node_51 j) (linkData_636_node_45 j) (Nat.blt j 784)
def linkData_636_node_53 (j : Nat) : Nat := Bool.rec (linkData_636_node_52 j) (linkData_636_node_39 j) (Nat.blt j 672)
def linkData_636_node_54 (j : Nat) : Nat := Bool.rec (linkData_636_node_53 j) (linkData_636_node_26 j) (Nat.blt j 448)
def linkData_636 (j : Nat) : Nat := forceW j (fun q => linkData_636_node_54 q)
def l_636 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_636 linkData_636 5 11 6 p t))
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f, 0x0, 0x0, 0x80000000, 0x1f9f, 0x0, 0x0, 0xc0000000, 0x17d7, 0x0, 0x0, 0x40000000, 0x1555, 0x0, 0x0, 0xc0000000, 0xccc, 0x0, 0x0, 0x80000000, 0x787, 0x0, 0x0, 0xfc000000, 0x3ff, 0x0, 0x0, 0x1e000000, 0x6061e, 0x0, 0x0, 0xc000000, 0xc0c0c, 0x0, 0x0, 0x0, 0x78780, 0x0, 0x0, 0xc3c00000, 0x3c3c3, 0x0, 0x0, 0xf5e00000, 0x1e1f5, 0x0, 0x0, 0xfff00000, 0xf0ff, 0x0, 0x0, 0xfff80000, 0x1999f, 0x0, 0x0, 0xfcfc0000, 0xfcfc, 0x0, 0x0, 0xbebe0000, 0xa0a0])
def cacheDict_636_leaf_0 (j : Nat) : Nat := unpackF packedNum_86 127 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555f5f, 0x0, 0x0, 0x0, 0x2faf8000, 0x0, 0x0, 0xc0000000, 0x17d7d7d7, 0x0, 0x0, 0xe0000000, 0xeeeeeee, 0x0, 0x0, 0xf0000000, 0x8f8f8f8, 0x0, 0x0, 0x50000000, 0x5050555, 0x0, 0x0, 0xfc000000, 0x28283ff, 0x0, 0x0, 0x40000000, 0x1555541, 0x0, 0x0, 0xaa000000, 0xaaaaaa, 0x0, 0x0, 0x50000000, 0x57d7d0, 0x0, 0x0, 0x33000000, 0x333333, 0x0, 0x0, 0x1e000000, 0x1e1e1e, 0x0, 0x0, 0xfff00000, 0xf0f0f, 0x0, 0x0, 0x87800000, 0x7e7e7, 0x0, 0x0, 0x0, 0x3fffc, 0x0, 0x0, 0x1e1e0000, 0x1fffe])
def cacheDict_636_leaf_1 (j : Nat) : Nat := unpackF packedNum_87 127 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff5555, 0x0, 0x0, 0x0, 0x7fffc444, 0x0, 0x0, 0x0, 0x3fffe828, 0x0, 0x0, 0x0, 0x1ffff818, 0x0, 0x0, 0x0, 0xfffff0f, 0x0, 0x0, 0xf8000000, 0x7ffffff, 0x0, 0x0, 0x3c000000, 0xc00003c, 0xc, 0x0, 0x18000000, 0x18000018, 0x18, 0x0, 0xcc000000, 0xccccccc, 0xc, 0x0, 0x80000000, 0x807f807f, 0x7, 0x0, 0x0, 0xc3c00000, 0x3, 0x0, 0x60600000, 0xe1e00000, 0x1, 0x0, 0xf0f00000, 0xf0f00000, 0x0, 0x0, 0x7d780000, 0x78780005, 0x0, 0x0, 0xfffc0000, 0x3c3c0003, 0x0, 0x0, 0x1e1e0000, 0x1e1e1e1e])
def cacheDict_636_leaf_2 (j : Nat) : Nat := unpackF packedNum_88 127 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaaafaf, 0xf0f, 0x0, 0x80000000, 0xe66667e7, 0x787, 0x0, 0xc0000000, 0xfc3c3fff, 0x3c3, 0x0, 0xe0000000, 0xffffe1e1, 0x1e1, 0x0, 0x0, 0xffffff0f, 0xf0, 0x0, 0xf8000000, 0x7fffffff, 0x78, 0x0, 0xfc000000, 0xcc0003ff, 0xcc, 0x0, 0x7e000000, 0x7e00007e, 0x7e, 0x0, 0x5f000000, 0x5000005f, 0x50, 0x0, 0xaf800000, 0xaa80002f, 0x2a, 0x0, 0xc0000000, 0xc03fc03f, 0x17, 0x0, 0x0, 0xebe00000, 0xb, 0x0, 0xf5f00000, 0xf5f00005, 0x5, 0x0, 0xfaf80000, 0xfafafafa, 0x2, 0x0, 0x7d7c0000, 0x7d7ffffd, 0x1, 0x0, 0xfffe0000, 0xbebfffff])
def cacheDict_636_leaf_3 (j : Nat) : Nat := unpackF packedNum_89 127 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x7777, 0x7777, 0x0, 0x0, 0x5555, 0x5050, 0x0, 0xc0000000, 0x3fff, 0x2828, 0x0, 0x0, 0x40001414, 0x1555, 0x0, 0xa0000000, 0xa0000aaa, 0xaaa, 0x0, 0x78000000, 0x50787d7d, 0x555, 0x0, 0x80000000, 0xbc000282, 0x2be, 0x0, 0x98000000, 0x98000199, 0x199, 0x0, 0xcc000000, 0xcc0c0ccc, 0xcc, 0x0, 0x66000000, 0x66666666, 0x66, 0x0, 0x3c000000, 0x3c00003c, 0x3c, 0x0, 0x9f800000, 0x1e00001f, 0x1e, 0x0, 0xfff00000, 0xf00000f, 0xf, 0x0, 0xfff80000, 0x8780787f, 0x7, 0x0, 0xc3c00000, 0xc3c3c3c3, 0x3, 0x0, 0xe1e00000, 0xf9f80001, 0x1])
def cacheDict_636_leaf_4 (j : Nat) : Nat := unpackF packedNum_90 127 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff00, 0xff00, 0x0, 0x0, 0x80000000, 0x7fff, 0x0, 0xc0000000, 0xc00003c3, 0x3fff, 0x0, 0x60000000, 0xe0000666, 0x1fff, 0x0, 0x50000000, 0xf0000555, 0xfff, 0x0, 0x0, 0xf8000505, 0x7ff, 0x0, 0x0, 0xfc000303, 0x3ff, 0x0, 0xe0000000, 0xfe0001e1, 0x1ff, 0x0, 0xff000000, 0xff0000ff, 0xff, 0x0, 0x78000000, 0xff8787f8, 0x7f, 0x0, 0xffc00000, 0xffc3c3ff, 0x3f, 0x0, 0xffe00000, 0xffebebff, 0x1f, 0x0, 0xfff00000, 0xffffffff, 0xf, 0x0, 0x7f80000, 0x7f807f8, 0x7f8, 0x0, 0x3ffc0000, 0x3fc03fc, 0x3fc, 0x0, 0x7ffe0000, 0x1fe01fe, 0x1fe])
def cacheDict_636_leaf_5 (j : Nat) : Nat := unpackF packedNum_91 127 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff5fff, 0xff00ff, 0x0, 0x80000000, 0x81ff87ff, 0x7f807f, 0x0, 0xc0000000, 0xc03fc3ff, 0x3fc0ff, 0x0, 0xe0000000, 0xe01febff, 0x1fea1f, 0x0, 0x0, 0xff00ff0, 0x3000f0, 0x0, 0x78000000, 0x18787878, 0x181818, 0x0, 0x0, 0x3c000000, 0xc0c3c, 0x0, 0x1e000000, 0x1e06061e, 0x6061e, 0x0, 0xff000000, 0xfffffff, 0x3030f, 0x0, 0x6000000, 0x6060606, 0x60606, 0x0, 0x23000000, 0x3030323, 0x30303, 0x0, 0x99800000, 0x81818199, 0x18181, 0x0, 0xc8c00000, 0xc0c8c8c8, 0xc0c0, 0x0, 0x66600000, 0x60666666, 0x6060, 0x0, 0x32300000, 0x32303032, 0x3032, 0x0, 0x99980000, 0x99981819, 0x1819])
def cacheDict_636_leaf_6 (j : Nat) : Nat := unpackF packedNum_92 127 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff00, 0xf000f00, 0x0, 0x0, 0x7878000, 0x7878000, 0x0, 0x0, 0x3c3c303, 0x3c3c000, 0x0, 0xe0000000, 0x1e1e1e1, 0x1e1e000, 0x0, 0xa0000000, 0xf0faaa, 0xf0f000, 0x0, 0xf8000000, 0x787fff, 0x787800, 0x0, 0x0, 0x3fffc00, 0x3c3c00, 0x0, 0x0, 0x181e1e00, 0x1e1e18, 0x0, 0x0, 0xf000000, 0xf0f0f, 0x0, 0x87800000, 0x87800007, 0x78787, 0x0, 0xc0c00000, 0xc3c0c0c0, 0x3c3c3, 0x0, 0x0, 0xe1e18180, 0x1e1e1, 0x0, 0x0, 0xf0f0f0f0, 0xf0f0, 0x0, 0x78780000, 0x78787878, 0x7878, 0x0, 0x82800000, 0x3c3c3c3e, 0x3c3c, 0x0, 0x5f5e0000, 0x1e1e1e1f, 0x1e1e])
def cacheDict_636_leaf_7 (j : Nat) : Nat := unpackF packedNum_93 127 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0ff0f0, 0xf0f0f0f, 0x0, 0x80000000, 0x8787ffff, 0x7878787, 0x0, 0xc0000000, 0xebebebeb, 0x3c3c3c3, 0x0, 0xe0000000, 0xffffffff, 0x1e1e1e1, 0x0, 0xf0000000, 0xf0f0fafa, 0xf0fafa, 0x0, 0xf8000000, 0xf8787fff, 0x787fff, 0x0, 0xc0000000, 0xc0c0c3c3, 0xc0c3c3, 0x0, 0xfe000000, 0xe06667ff, 0x6061e1, 0x0, 0x0, 0x330020, 0x330033, 0x0, 0x0, 0x80198018, 0x198019, 0x0, 0x3c000000, 0xc3ffffc, 0xccccc, 0x0, 0x4000000, 0x66666664, 0x66666, 0x0, 0x3000000, 0x33333333, 0x33333, 0x0, 0x99980000, 0x99999999, 0x19999, 0x0, 0xfcfc0000, 0xcccccccc, 0xcccc, 0x0, 0xfefe0000, 0x66666666, 0x6666])
def cacheDict_636_leaf_8 (j : Nat) : Nat := unpackF packedNum_94 127 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3333bbbb, 0x33333333, 0x0, 0x80000000, 0x9999ffff, 0x19999999, 0x0, 0xc0000000, 0xcfcfcfcf, 0xccccccc, 0x0, 0x60000000, 0x77777777, 0x6666666, 0x0, 0xf0000000, 0x3fffffff, 0x3333333, 0x0, 0xf8000000, 0xf99999f9, 0x19999f9, 0x0, 0xec000000, 0xecccceee, 0xccceee, 0x0, 0xe0000000, 0xfe6061e1, 0x6667ff, 0x0, 0xff000000, 0xff3333ff, 0x3333ff, 0x0, 0xff800000, 0xff99ff9f, 0x19ff99, 0x0, 0xffc00000, 0xffccffdf, 0xcffcc, 0x0, 0xe7e00000, 0x7e7e7, 0x7e7e0, 0x0, 0x0, 0xf3f3f3f0, 0x3f3f3, 0x0, 0xf9f80000, 0xf9f9f9f9, 0x1f9f9, 0x0, 0x31300000, 0x31313131, 0x13131, 0x0, 0xbebe0000, 0xa0a0a0a0, 0xa0a0])
def cacheDict_636_leaf_9 (j : Nat) : Nat := unpackF packedNum_95 127 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5f5f5f5f, 0x50505050, 0x0, 0x80000000, 0xa8282faf, 0x28282faf, 0x0, 0xc0000000, 0x155557d7, 0x15555414, 0x0, 0xe0000000, 0xaa0a0beb, 0xaaaaaaa, 0x0, 0x50000000, 0x55555555, 0x5555555, 0x0, 0xf8000000, 0xaaaaaafa, 0x2aaaaaa, 0x0, 0x7c000000, 0x557d7d7d, 0x1555555, 0x0, 0xbe000000, 0xbeaaaabe, 0xaaaabe, 0x0, 0x5f000000, 0x5f5f5f5f, 0x55555f, 0x0, 0xff800000, 0xffaaffaf, 0x2affaa, 0x0, 0xd7c00000, 0x17d7d7, 0x17d7c0, 0x0, 0xebe00000, 0xaaabebeb, 0xbebea, 0x0, 0xf5f00000, 0xf5f00005, 0x5f5f5, 0x0, 0xfaf80000, 0xfafaaaaa, 0x2fafa, 0x0, 0x41400000, 0x7d7d7d7d, 0x17d7d, 0x0, 0xaaaa0000, 0xbebebebe, 0xbebe])
def cacheDict_636_leaf_10 (j : Nat) : Nat := unpackF packedNum_96 127 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5f5f5f5f, 0x5f5f5f5f, 0x0, 0x0, 0x38383838, 0x38383838, 0x0, 0xc0000000, 0xdcdcdfdf, 0x1cdcdcdc, 0x0, 0xe0000000, 0xeeeeeeee, 0xeeeeeee])
def cacheDict_636_leaf_11 (j : Nat) : Nat := unpackF packedNum_97 127 (Nat.sub j 176)
def cacheDict_636_node_0 (j : Nat) : Nat := Bool.rec (cacheDict_636_leaf_2 j) (cacheDict_636_leaf_1 j) (Nat.blt j 32)
def cacheDict_636_node_1 (j : Nat) : Nat := Bool.rec (cacheDict_636_node_0 j) (cacheDict_636_leaf_0 j) (Nat.blt j 16)
def cacheDict_636_node_2 (j : Nat) : Nat := Bool.rec (cacheDict_636_leaf_5 j) (cacheDict_636_leaf_4 j) (Nat.blt j 80)
def cacheDict_636_node_3 (j : Nat) : Nat := Bool.rec (cacheDict_636_node_2 j) (cacheDict_636_leaf_3 j) (Nat.blt j 64)
def cacheDict_636_node_4 (j : Nat) : Nat := Bool.rec (cacheDict_636_node_3 j) (cacheDict_636_node_1 j) (Nat.blt j 48)
def cacheDict_636_node_5 (j : Nat) : Nat := Bool.rec (cacheDict_636_leaf_8 j) (cacheDict_636_leaf_7 j) (Nat.blt j 128)
def cacheDict_636_node_6 (j : Nat) : Nat := Bool.rec (cacheDict_636_node_5 j) (cacheDict_636_leaf_6 j) (Nat.blt j 112)
def cacheDict_636_node_7 (j : Nat) : Nat := Bool.rec (cacheDict_636_leaf_11 j) (cacheDict_636_leaf_10 j) (Nat.blt j 176)
def cacheDict_636_node_8 (j : Nat) : Nat := Bool.rec (cacheDict_636_node_7 j) (cacheDict_636_leaf_9 j) (Nat.blt j 160)
def cacheDict_636_node_9 (j : Nat) : Nat := Bool.rec (cacheDict_636_node_8 j) (cacheDict_636_node_6 j) (Nat.blt j 144)
def cacheDict_636_node_10 (j : Nat) : Nat := Bool.rec (cacheDict_636_node_9 j) (cacheDict_636_node_4 j) (Nat.blt j 96)
def cacheDict_636 (j : Nat) : Nat := forceW j (fun q => cacheDict_636_node_10 q)
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd5825069, 0xa48d7d5, 0x0, 0x0, 0x0, 0x830bc000, 0xbeaeac12, 0x12835246, 0x2c, 0x0, 0x9dc00000, 0x75609400, 0x29235f5, 0x9419f418, 0x160, 0x0, 0x48006ec, 0x91afabab, 0x4a00494, 0xa0cfa0c0, 0xb04, 0x24465000, 0x8d7d5e58, 0x5d005ea4, 0x250024, 0x25067d06, 0x32800058, 0xeaeac122, 0x4752473, 0x28012468, 0x33e83001, 0x2c128, 0x9490dd8, 0x235f5756, 0x9400929, 0x419f4180, 0x1609, 0x6ec000, 0xfabaae4a, 0xaf491a, 0xfa0c00b0, 0xb04a0c, 0x65000000, 0xd5e57254, 0x5ea48d7, 0x800575d0, 0x67d06005, 0x58250, 0xab92a328, 0x52473eae, 0x2bc68047, 0x83002c00, 0x2c12833e, 0x94dd8000, 0xf575615c, 0x15e9235, 0xf4180160, 0x1609419, 0xcc000000, 0xabcb04a6, 0xbd491af, 0xa0c00ba0, 0xb04a0cf, 0x0, 0x25184650, 0x8d7d5e58, 0x5ea42518, 0x6005d00, 0x5825067d, 0x2a328000, 0xeaf2c221, 0x22c2246b, 0x2e802f5, 0x2833e830, 0x940002c1, 0x57960951, 0xa669265f, 0x4017a357, 0x9f418017, 0x160941, 0xb04a8ca0, 0x4912fabc, 0xbd1abd13, 0xc00ba00, 0xb04a0cfa])
def cacheRows_636_leaf_0 (j : Nat) : Nat := unpackF packedNum_98 171 (Nat.sub j 0)
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe5825465, 0x9a98d7d5, 0x5ea45ea, 0xd06005d0, 0x5825067, 0x12a32800, 0x46beaf2c, 0x523ed858, 0x2e802f, 0x12833e83, 0x1940002c, 0xf5796095, 0x36cece35, 0x74017a92, 0x19f41801, 0x16094, 0x4a006ec, 0x91afabcb, 0xba00bd4, 0xa0cfa0c0, 0xb04, 0x25465000, 0x8d7c5e58, 0x7d007ca4, 0x5d005e, 0x25067d06, 0x32800058, 0xeaf2c12a, 0x4752473, 0xe802f468, 0x33e83002, 0x2c128, 0x96095194, 0x29231f57, 0x17a34023, 0x41801740, 0x1609419f, 0x4a8ca000, 0x1afabcb0, 0x48014b4b, 0xba00bd, 0x4a0cfa0c, 0x760000b0, 0xd5825003, 0xca48d7c5, 0x6007d007, 0x825067d0, 0x5, 0xac12a328, 0x52473e2e, 0x3e468047, 0x83003e80, 0x2c12833e, 0x95194000, 0x35f17560, 0x90029696, 0x1f401f2, 0x9419f418, 0xec000160, 0x8bab04a6, 0x9491afaf, 0xc00fa00f, 0x4a0cfa0, 0xb, 0x58254650, 0xb08d7c5d, 0x7ca47db0, 0x6007d00, 0x5825067d, 0x1bb0000, 0xeaeac128, 0x4752473, 0xe8300468, 0x2c12833, 0xd8000000, 0x5609400d, 0x29231f57, 0x80234023, 0x9419f41, 0x16, 0x4a006ec0, 0x1afabab0, 0x48014b4b, 0xcfa0c01, 0xb04a])
def cacheRows_636_leaf_1 (j : Nat) : Nat := unpackF packedNum_99 171 (Nat.sub j 16)
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x51800376, 0xd7d5d582, 0xa425188, 0x5067d060, 0x582, 0x801bb000, 0xaeac2212, 0x2c2246be, 0x3e830052, 0x2c1283, 0xdd800000, 0x75609400, 0xc2c235f5, 0x180291f6, 0x609419f4, 0x1, 0xab04a8ca, 0xd5d1afab, 0xb6160015, 0xa0c0148f, 0xb04a0cf, 0x376000, 0x7d5d5825, 0x8db3b38d, 0x7d0600a4, 0x582506, 0x43800000, 0xc1283001, 0x246beaea, 0x33e83005, 0x2c128, 0x0, 0x9018dd8, 0x235f5756, 0x9400929, 0x419f4180, 0x1609, 0xc6ec000, 0xfabaae4a, 0xaf491a, 0xfa0c00b0, 0xb04a0c, 0x76000000, 0xe5825063, 0xea48d7d5, 0x6005d005, 0x825067d0, 0x5, 0x2c12a328, 0xd246c0af, 0x2f3e8340, 0x83002e80, 0x2c12833e, 0xd194000, 0xf5796094, 0x90180e35, 0x174017a, 0x9419f418, 0xa8000160, 0xebcb04aa, 0xa06ff1af, 0xd480c06f, 0xc00ba00b, 0x4a0cfa0, 0x2506376b, 0x8e7d5d58, 0x8d008ea4, 0x67d0600, 0x5825, 0x2a328000, 0x740aeac1, 0xe8340d24, 0x4680473, 0x2833e830, 0xd80002c1, 0x5609400d, 0x69236057, 0x801f41a0, 0x9419f41, 0x16, 0xb04a8ca0, 0x491b00ba, 0x3020101, 0xc00fa0d, 0xb04a0cfa])
def cacheRows_636_leaf_2 (j : Nat) : Nat := unpackF packedNum_100 171 (Nat.sub j 32)
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50300376, 0xd7d5d582, 0xa406038, 0x5067d060, 0x582, 0x80232800, 0xbfaeac12, 0xbe81bfc6, 0x520301, 0x12833e83, 0x5500002c, 0xf9756095, 0xfc01fa35, 0xdf40dfd, 0x18029018, 0x609419f4, 0x4a0c50f, 0xb02fabab, 0xa0d03491, 0xb04a0cf, 0x0, 0x6376000, 0x815d2c25, 0x582ca48d, 0x7d06817d, 0x582506, 0xbb000000, 0xeac12831, 0x85846c0a, 0x340d23ed, 0xc12833e8, 0x2, 0x9409194, 0xa3605756, 0x6c2c0180, 0x41a0691f, 0x1609419f, 0x4aaa8000, 0x1b02c0b0, 0x4ba04c1, 0xfb61600c, 0xfa0d0348, 0x54b04a0c, 0x15d58255, 0xd028f8f8, 0xb006028, 0x681a47db, 0x825067d0, 0x1283232d, 0x46c0ae9e, 0xd8582c1e, 0x8340d23e, 0x2c12833e, 0x18dd8000, 0xad756094, 0x5ae91f5, 0xf41a0636, 0x1609419, 0xe000000, 0x4a0c0a5, 0x91afabab, 0xcfa0c0b4, 0xb04a0, 0x0, 0x25003760, 0x8d7d5d58, 0x60500a4, 0x67d0605, 0x5825, 0x2a328000, 0x6beaf2c1, 0xe802f524, 0x28302802, 0x2833e830, 0xd80002c1, 0x5607c18d, 0xe9235f57, 0x81494147, 0x9419f41, 0x16, 0x4a0c6ec0, 0x1afabaa4, 0xb00aa549, 0xcfa0c0a, 0xb04a])
def cacheRows_636_leaf_3 (j : Nat) : Nat := unpackF packedNum_101 171 (Nat.sub j 48)
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82505376, 0x48d7c5d5, 0x57d067ca, 0x5067d060, 0x582, 0x1293b800, 0xbebe2eac, 0x833e5246, 0x2c12833e, 0x0, 0xdd800000, 0x75609428, 0x2a9235f1, 0x19f1f494, 0x609419f4, 0x1, 0x4a366ec, 0x91af8bab, 0x8fa4a374, 0xa0cfa0cf, 0xb04, 0x18376000, 0x7c5d5825, 0x25188d7d, 0x7d067ca4, 0x582506, 0xbb000000, 0xeac16129, 0x65246be2, 0x33e3eac1, 0xc12833e8, 0x2, 0x12894dd8, 0x235f1756, 0x1f5612a9, 0x419f419f, 0x1609, 0x4a6ec000, 0xf8bab088, 0xb0891afa, 0xfa0cf948, 0xb04a0c, 0x76000000, 0xc5d58253, 0xfaf8d7d7, 0x67ca47ca, 0x825067d0, 0x5, 0xac129bb0, 0x4ec6be2e, 0x46beced2, 0x833e833e, 0x2c12, 0x94dd8000, 0xf1a57560, 0xf5a69235, 0xf419f235, 0x1609419, 0xca000000, 0x2bab04a8, 0xb6766f8d, 0xafad3491, 0xcfa0cf91, 0xb04a0, 0x58253660, 0xb08d7c5d, 0x7ca47db0, 0x25067d06, 0x58, 0x92328000, 0xe2eac128, 0x8128946b, 0xe523ed85, 0x2833e833, 0x940002c1, 0x560f0951, 0xf235f17, 0x1f6c2c16, 0x9f419f29, 0x160941, 0xb04a8ca0, 0x3f1af8ba, 0x6160f93f, 0xcf948fb, 0xb04a0cfa])
def cacheRows_636_leaf_4 (j : Nat) : Nat := unpackF packedNum_102 171 (Nat.sub j 64)
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd5825554, 0xdb2b27c5, 0x7c9f9f8, 0xca47db0b, 0x5067d067, 0x12a32d82, 0x46be2eac, 0x5846cf4f, 0x3e523ed8, 0x12833e83, 0xdd80002c, 0xf1756094, 0xc2c235f5, 0x19f291f6, 0x609419f4, 0x1, 0xab04a8ca, 0xf3f1afab, 0xb6160f93, 0xa0cf948f, 0xb04a0cf, 0x25376000, 0x7d7c5d58, 0x8db3b38d, 0x7d067ca4, 0x582506, 0x43800000, 0xeac12831, 0x246bebe2, 0x33e833e5, 0x2c128, 0x0, 0x940cdd8, 0x5f5f1756, 0x290180e3, 0x419f419f, 0x1609, 0xc6ec000, 0xf8ba584a, 0xb059491a, 0xfa0cf8fa, 0xb04a0c, 0x76000000, 0xd5825063, 0xb08d7c5, 0x67ca47db, 0x825067d0, 0x5, 0x12812328, 0x46be2eac, 0xd8580301, 0x833e523e, 0x2c12833e, 0x95550000, 0x35f18160, 0x9740982, 0xf6c2c018, 0xf419f291, 0xa9609419, 0x8bab04aa, 0xa051f1ef, 0x1600c051, 0xcf948fb6, 0x4a0cfa0, 0x2506465b, 0x8d7c5d3c, 0xb0b0583c, 0x67ca47d, 0x5825067d, 0x31438000, 0xeaeac128, 0x8d248c6b, 0x28346834, 0x2c1, 0xd8000000, 0x5609418d, 0xece45f57, 0xa469236c, 0x941a341, 0x16, 0xc0850e0, 0xfabab04a, 0xc09491a, 0xb04a0d1a])
def cacheRows_636_leaf_5 (j : Nat) : Nat := unpackF packedNum_103 171 (Nat.sub j 80)
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x32506376, 0x48d7d5d5, 0x4580453a, 0x5068d060, 0x582, 0x193b800, 0xaeac1283, 0x301c6be, 0x2c128352, 0x0, 0xdd800000, 0x75609418, 0xfe35fdf5, 0x180df40d, 0x60941a90, 0x1, 0x84a0c8ca, 0x91afeba5, 0x6fefab05, 0x80c06fa0, 0xb04a0d4, 0x6465000, 0x6a5d5825, 0x8d7f6a7d, 0x37d037f, 0x2506a406, 0xbb000058, 0xeac12831, 0x84846bea, 0x301c681c, 0xc1283520, 0x2, 0x4180cdd8, 0x5f574b09, 0xdf560b23, 0x41a90180, 0x1609, 0x66ec000, 0xe2ba4a0c, 0xb0e31afa, 0x480c06fa, 0xb04a0d, 0x65000000, 0x45d25064, 0x3748d7d7, 0xd5871710, 0x6a406037, 0x58250, 0x85031438, 0xbeaeac12, 0x92855246, 0x2c12833e, 0x0, 0x18dd8000, 0x74b09428, 0x60b29235, 0xf49429f5, 0x1609419, 0xe000000, 0x4a360c5, 0x91afabab, 0xcfa4a374, 0xb04a0, 0x0, 0x1b063760, 0x8d5d2c25, 0x7d582ca4, 0x67d251b, 0x5825, 0x31438000, 0xeac128d0, 0xd5246bea, 0x28346928, 0x2c1, 0xdc000000, 0x9460189, 0x235f5756, 0x41a90946, 0x1609, 0x0, 0x300c6ec0, 0xfaba584a, 0xfab0591a, 0xd484a30, 0xb04a])
def cacheRows_636_leaf_6 (j : Nat) : Nat := unpackF packedNum_104 171 (Nat.sub j 96)
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x51806376, 0xd7d715d2, 0x87d58718, 0x506a4251, 0x582, 0x8313b800, 0xbeae9612, 0xac165246, 0x2c12833e, 0x0, 0xdd800000, 0x74d4b018, 0xd69235f5, 0x60b0b094, 0x609419f5, 0x1, 0xa6a0c8ca, 0xf4f1afab, 0xa6b48594, 0xab058584, 0xb04a0cf, 0x6376000, 0x7d5d2c24, 0x2524a48d, 0x7d582c2c, 0x582506, 0xbb000000, 0xe9612831, 0x3d3c6bea, 0xc1652165, 0xc12833ea, 0x2, 0x9418dd8, 0x235f574b, 0x291f6c2c, 0x419f560b, 0x1609, 0xc6ec000, 0xfaba584a, 0x1b67671a, 0xfab05949, 0xb04a0c, 0x87000000, 0x82c25062, 0x48d7d5d5, 0x67d582ca, 0x58250, 0x0, 0x12831bb0, 0xbeaea216, 0x522c2246, 0x833eac16, 0x2c12, 0x18a1c000, 0x75612894, 0x2a9235f5, 0x9419f561, 0x160, 0xec000000, 0xa584a0c6, 0x9491afab, 0x94b0945, 0x4a0cfab, 0xb, 0x25062770, 0x8d7d715d, 0x7d5871a4, 0x582506, 0x0, 0x31bb0000, 0xebaae928, 0x33ad246b, 0xeac38b88, 0x2c12833, 0xd8000000, 0x5749418d, 0x2c235f5c, 0x1c691f6c, 0x9419f56, 0x16, 0x4a0c8ca0, 0x431afaba, 0x6160e343, 0xb0e348fb, 0xb04a0cfa])
def cacheRows_636_leaf_7 (j : Nat) : Nat := unpackF packedNum_105 171 (Nat.sub j 112)
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x42506277, 0xd7d5d584, 0x6a458448, 0x58250, 0x0, 0x83143800, 0xbeaeac12, 0xced24ec6, 0x128346be, 0x2c, 0xdd800000, 0x75609404, 0x69235f5, 0xf6767418, 0x60941a35, 0x1, 0xeb04a8ca, 0xf491afab, 0xc02ba02b, 0xafb3b3a0, 0xb04a0d1, 0x25376000, 0x8d7d5d58, 0x69ca49c, 0x8d7d9d9d, 0x582506, 0xbb000000, 0xe9b92831, 0xbd246bea, 0xececeac1, 0xc128346b, 0x2, 0x9418a1c, 0x5f5a5756, 0x5f5a6923, 0x160941a3, 0x0, 0xc6ec000, 0xd2bab04a, 0x1b6766fa, 0x1afad349, 0xb04a0d, 0x77000000, 0xd5825062, 0xb08d7d5, 0x506a47db, 0x582, 0x0, 0x12811b30, 0x46beaeac, 0xd8580301, 0x1283523e, 0x2c, 0x9194000, 0xf5756088, 0x94088a35, 0xc2c01808, 0x941a91f6, 0xca000160, 0xab04a448, 0x4451afab, 0xc044a0, 0xd48fb616, 0xb04a0, 0x25024650, 0x8d7d5d55, 0x2580255, 0x7db0b006, 0x582506a4, 0x2aaa0000, 0x6beb02a9, 0xaae81304, 0x3012c012, 0x23ed8580, 0x96c12835, 0x56154951, 0x95635f57, 0x1809600, 0xa91f6c2c, 0x160941, 0xb04a8aa0, 0xc11afac0, 0xc04ba04, 0x48fb6160, 0xb04a0d])
def cacheRows_636_leaf_8 (j : Nat) : Nat := unpackF packedNum_106 171 (Nat.sub j 128)
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5825554, 0x9a9a7d6, 0xd02608d6, 0xb006025, 0x506a47db, 0x12aaa582, 0x443eb02c, 0x3046b044, 0x3012e81, 0x523ed858, 0x196c1283, 0x81609409, 0x98235f5, 0xc0180974, 0x1a91f6c2, 0x16094, 0xb04aaa8, 0x51f1efac, 0xa04c11a0, 0x1600c04b, 0xa0d48fb6, 0x25554b04, 0x8b7d6058, 0x608d028b, 0x6025d02, 0xa47db0b0, 0x32d82506, 0xeac12812, 0x147c7bea, 0x80301468, 0x3523ed85, 0x2c128, 0x9409194, 0xe2df5756, 0x80a340a2, 0x1f6c2c01, 0x160941a9, 0x46ec000, 0xbab04a0c, 0xc051afa, 0x48fb6160, 0xb04a0d, 0x65000000, 0xd5822064, 0x2228d7d5, 0x602250, 0x6a47db0b, 0x58250, 0x92832328, 0xc6beaeaa, 0x12c012a, 0x3ed85803, 0x2c128352, 0x19194000, 0xf5816094, 0x74098235, 0xc2c01809, 0x941a91f6, 0xca000160, 0xab04a0c8, 0x51f1efab, 0xc051a0, 0xd48fb616, 0xb04a0, 0x12063760, 0x7d5d5825, 0xb025128d, 0x6a47db0, 0x5825, 0x31b30000, 0xeae9e128, 0x82c1e46b, 0x3523ed85, 0x2c128, 0x94000000, 0x4fcf0191, 0x4fe35f57, 0x160f0f09, 0xa91f6c2c, 0x160941, 0x440c8ca0, 0x1afaba78, 0x78784a45, 0xfb6160b0, 0xb04a0d48])
def cacheRows_636_leaf_9 (j : Nat) : Nat := unpackF packedNum_107 171 (Nat.sub j 144)
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc2506376, 0xd7d5d583, 0xb0583c8, 0x506a47db, 0x582, 0x831bb000, 0xbeaeac12, 0x46cf4f46, 0x523ed858, 0x2c1283, 0x9dc00000, 0x75609418, 0xcece35f5, 0x941a9236, 0x160, 0x0, 0x8b04a2f0, 0x91afabab, 0xb04ab94, 0x0, 0x0, 0x25267000, 0x8d7d5850, 0x5d5c50a4, 0x58255c, 0x0, 0xb3000000, 0xeac28129, 0xed85846b, 0xeae28523, 0x2c12ae2, 0x0, 0xbc9499c, 0xe9235756, 0x571f570b, 0x1609, 0x0, 0x4a6cc000, 0x1abab05e, 0x485f5151, 0xb8fab85f, 0xb04a, 0x77000000, 0xd582f252, 0xfa48d7d5, 0x55c7d5c2, 0x582, 0x0, 0x17929bb0, 0x46beaeac, 0xd217d454, 0xae3eae17, 0x2c12, 0x94d98000, 0x357560bc, 0x91f6c2c2, 0x71f570be, 0x16095, 0xec000000, 0xab05e4a6, 0x1611afab, 0x85f48fb6, 0x4ab8fab, 0xb, 0x4e252670, 0xa48d5d58, 0x5c7d5c4e, 0x5825, 0x0, 0x29338000, 0xeaeac249, 0x6ae24d23, 0x2c12ae4, 0x0, 0xdc000000, 0x57160949, 0x2c235f57, 0x57291f6c, 0x1609, 0x0, 0x7a4a6cc0, 0x1afabab0, 0x6160b87b, 0x4ab948fb, 0xb0])
def cacheRows_636_leaf_10 (j : Nat) : Nat := unpackF packedNum_108 171 (Nat.sub j 160)
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8251e178, 0x48d7d5d5, 0x58251ea, 0x0, 0x0, 0x8313b800, 0xbeaeac12, 0x8f035246, 0x2c128f12, 0x0, 0xdd800000, 0x6094180c, 0xe35f575, 0x781a9018, 0x60947894, 0x1, 0x4a0c6ec, 0x11afabab, 0xd48fb616, 0xa3c4a3c0, 0xb04, 0x2465000, 0x7d5d5825, 0xb006028d, 0x6a47db0, 0x251e251e, 0xaa000058, 0xeb02c12a, 0xe813046b, 0x85803012, 0xf03523ed, 0xc128f128, 0x9419196, 0x235f574f, 0x6c2c160f, 0x4781a91f, 0x16094789, 0x4a4ee000, 0xfaf2bab0, 0x3cf3491a, 0xb04a3cfa, 0x0, 0x76000000, 0xd58250a3, 0xaa48d795, 0xe797d250, 0x8251e7d1, 0x5, 0x128d9bb0, 0x46bcaeac, 0xbe928dd2, 0x8f3e8f3c, 0x2c12, 0x60dd8000, 0xe5756094, 0x946235f5, 0xf479e690, 0x1609479, 0xec000000, 0x2bab04a6, 0xb5b1afaf, 0xcf348f35, 0x4a3cfa3, 0xb, 0x58253760, 0x8d7d795d, 0xa47db0b0, 0x1e7d1e79, 0x5825, 0x51438000, 0xeac128f0, 0x55246bea, 0x28f3e928, 0x2c1, 0xd8000000, 0x55c9478d, 0xe9235f57, 0x42960295, 0x9479f49, 0x16, 0x3c146ec0, 0x1aba584a, 0xfab05949, 0x3cfa4a14, 0xb04a])
def cacheRows_636_leaf_11 (j : Nat) : Nat := unpackF packedNum_109 171 (Nat.sub j 176)
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x51e1b287, 0xd7d5d582, 0xd251ba48, 0x58251e7, 0x0, 0x8f1bb000, 0xbeaea912, 0xda95246, 0x3e928dac, 0x2c128f, 0xdd800000, 0xb094786c, 0xb2923574, 0x946df560, 0x609479f4, 0x1, 0xa3c304ee, 0xafabab04, 0xd484a311, 0xb04a3, 0x0, 0x18376000, 0x5d2c251e, 0x582c8d7d, 0xa425187d, 0x58251e, 0x3b800000, 0xe96128f1, 0x65246bea, 0x28f3eac1, 0x2c1, 0x0, 0xcb094dd8, 0x235f574c, 0xb078ce9, 0x479f560b, 0x1609, 0x3c6ec000, 0xfaba584a, 0x594f4f1a, 0xfab05948, 0xb04a3c, 0x76000000, 0xd2c251e3, 0xb08d7d5, 0x82ca47db, 0x8251e7d5, 0x5, 0x128f13b8, 0x46beaeac, 0x523ed858, 0x2c128f, 0x0, 0x94d98000, 0x35f57560, 0xc07ab2b2, 0x7a91f6c2, 0x16094, 0xec000000, 0x4a3c246, 0x51afabab, 0xb61604a2, 0x4a3d48f, 0xb, 0x251e4650, 0x8d7d5d55, 0x12581255, 0x7db0b025, 0x58251ea4, 0xf1b30000, 0xeae9e128, 0x82c1e46b, 0xf523ed85, 0x2c128, 0x94000000, 0x4f8f0951, 0x8fa35f57, 0x160f0f07, 0xa91f6c2c, 0x160947, 0xa24a2f00, 0x1afabab0, 0xb04aa349])
def cacheRows_636_leaf_12 (j : Nat) : Nat := unpackF packedNum_110 171 (Nat.sub j 192)
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd5825277, 0x48d7d735, 0x17d5173a, 0x58255, 0x0, 0x129bb000, 0xb9aeac16, 0xac165246, 0xbea8b9be, 0x2c12a8, 0xdd800000, 0x75612894, 0x2a9235cd, 0x45cdf561, 0x609545f5, 0x1, 0x884a6ec, 0xafae6bab, 0x748b0891, 0xaa2faa2e, 0xb04, 0x25376000, 0x7d735d58, 0x73abab8d, 0x7d5173a4, 0x582551, 0xbb000000, 0x9aeac129, 0x85846beb, 0x8b9d23ed, 0xc12a8bea, 0x2, 0x56094dd8, 0xe35f5cd7, 0xe9236cec, 0x545f545c, 0x1609, 0x4a50e000, 0xbab0a258, 0x59491afa, 0x4aa2fab0, 0xb0, 0x76000000, 0xd5851243, 0x4a48d7d5, 0x82c2c252, 0x825517d5, 0x5, 0xa5129438, 0xbeaeac28, 0xac255246, 0x2c12a8be, 0x0, 0x7cdd8000, 0xf5756144, 0x947e9235, 0xf5612928, 0x1609545, 0xee000000, 0xa2884a4, 0x91afabab, 0xaa348b08, 0xb04, 0x0, 0x51252870, 0x8d7d5d58, 0x7d9da49d, 0x5825518d, 0x0, 0x29bb0000, 0x6beaeac1, 0x8cdd24dc, 0x6bececea, 0x2c12a8c, 0x1c000000, 0x5614494a, 0x235f5a57, 0x635f5a69, 0x160954, 0x0, 0xa24a6ec0, 0xfad2bab0, 0x491b6766, 0xa31afad3, 0xb04a])
def cacheRows_636_leaf_13 (j : Nat) : Nat := unpackF packedNum_111 171 (Nat.sub j 208)
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x85125277, 0x8d7d5d5, 0x1a47db0b, 0x58255, 0x0, 0x129b3000, 0x46beaeac, 0x5828d555, 0xa8d23ed8, 0x2c12, 0xdd800000, 0x6144f094, 0xf235f575, 0xf6c2c160, 0x60954691, 0x1, 0xa2448ca, 0x51afabab, 0x78784a4, 0x8fb6160b, 0xb04aa34, 0x25376000, 0x7d5d5851, 0x8d9e9e8d, 0xa47db0b0, 0x582551, 0x3b800000, 0xeac28929, 0x9d9c6bea, 0x2a8d246d, 0x2c1, 0x0, 0x94285e0, 0x235f5756, 0x1f4942a9, 0x0, 0x0, 0x50e000, 0xbab04a14, 0x1491afa, 0x4a14b014, 0xfa, 0x76000000, 0xd58240a3, 0x4a48d7d5, 0xa0025002, 0xd250a580, 0x7, 0x12851bb0, 0x46beaf2c, 0x2e802f52, 0x852c0500, 0x3e92, 0x95194000, 0x35f57968, 0x60296a92, 0x1740179, 0x94296028, 0xca0001f4, 0xabcb04a8, 0x54d4d1af, 0xa00bd481, 0x4b01400b, 0xfa4a1, 0x250a3760, 0x8e7d5d58, 0x8d008ea4, 0xa580a00, 0x7d25, 0x2a328000, 0x73eaead1, 0xc052d524, 0x4680472, 0x2852c050, 0xd80003e9, 0x5689400d, 0xa9235f57, 0x80160296, 0x49429602, 0x1f, 0xb24a8ca0, 0x491afaba, 0xb4b400b3, 0x1400b014, 0xfa4a14b0])
def cacheRows_636_leaf_14 (j : Nat) : Nat := unpackF packedNum_112 171 (Nat.sub j 224)
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82500376, 0x68d7d5d5, 0xa40aa6a, 0x50a580a0, 0x7d2, 0x12a32800, 0x46be2eac, 0x3e803e53, 0x520553, 0x92852c05, 0xa1c0003e, 0x69609428, 0x9235f575, 0x2960296a, 0x1f494, 0x0, 0x4b04a6ec, 0xd1afabab, 0x548154d4, 0xa14b014b, 0xfa4, 0x25465000, 0x7d5d5a39, 0xa658398d, 0x5aa40aa6, 0x250a580a, 0xbb00007d, 0xd1612851, 0x65246aea, 0x52d3eac1, 0xe92852c0, 0x3, 0x9428dd8, 0x1f575612, 0xa3569229, 0x42960296, 0x1f49, 0x1250e000, 0xbab04a14, 0x13491afa, 0x4a14b014, 0xfa, 0x76000000, 0xd581c0a3, 0xca48d7d5, 0xa0925091, 0xd250a580, 0x7, 0x92849bb0, 0x46beaeab, 0xac052bd2, 0x852c0504, 0x3e92, 0x24dd8000, 0xf5756094, 0x2a9a9a35, 0x60282690, 0x1f49429, 0xca000000, 0xabab04a8, 0x347471af, 0x8154d4c1, 0x4b014134, 0xfa4a1, 0x57252770, 0x8d7d5d58, 0x580a57a4, 0x7d250a, 0x0, 0xc1bb0000, 0xeac2b928, 0x28c46bea, 0xc052bd21, 0x3e92852, 0xd8000000, 0x15d0c94d, 0xe35f5756, 0x95e915d0, 0x49429602, 0x1f, 0x724a8ca0, 0x1afabaae, 0x86b08673, 0x14af48ae, 0xfa4a14b0])
def cacheRows_636_leaf_15 (j : Nat) : Nat := unpackF packedNum_113 171 (Nat.sub j 240)
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x72c25376, 0x48d7d5d5, 0x77d582ca, 0x50a580a5, 0x7d2, 0x929bb000, 0xbeb8aeab, 0xac38d246, 0x2c052bbe, 0x3e9285, 0xdd800000, 0xf5755c94, 0x62926235, 0x295e3562, 0xf4942960, 0x1, 0xaae4a8ca, 0xf491aceb, 0x13130fac, 0x14af1ab, 0xfa4a14b, 0x25376000, 0x7d5d5747, 0x5847a48d, 0x580a578d, 0x7d250a, 0xbb000000, 0xc2ba2129, 0x246beaea, 0x52bd22c2, 0xe92852c0, 0x3, 0x15c94dd8, 0x235f5756, 0xe91f6c2c, 0x42960295, 0x1f49, 0x4a8ca000, 0xfabaae78, 0x60b0791a, 0xaf48fb61, 0x4a14b014, 0x760000fa, 0xd5857253, 0x3b38d7d5, 0xa57a48db, 0xd250a580, 0x7, 0x92851438, 0xbeaeac2b, 0x52bd246, 0x3e92852c, 0x0, 0x94dd8000, 0xf575615c, 0x2a9a9a35, 0x60295e90, 0x1f49429, 0xec000000, 0xe584a146, 0x9491abaa, 0x4aefab05, 0xa4a14b01, 0xf, 0x250a2870, 0x8d7d5d58, 0xa92a492, 0x7d250a8d, 0x0, 0x41438000, 0xeac12850, 0x45246bea, 0x28546850, 0x3e9, 0xd8000000, 0x5609428d, 0xa9235e97, 0x821f421e, 0x4942a342, 0x1f, 0x4a144ee0, 0x1afabab0, 0x48154d4d, 0xfa4a15])
def cacheRows_636_leaf_16 (j : Nat) : Nat := unpackF packedNum_114 171 (Nat.sub j 256)
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc250a376, 0x68d5d582, 0x67d582ca, 0x50aa40aa, 0x7d2, 0x851bb000, 0xaeac1c92, 0x2c1cc6be, 0x52055353, 0x3e9285, 0xa1c00000, 0x60946828, 0x9235f575, 0x2a34946a, 0x1f494, 0x0, 0xa30144ee, 0xafabab04, 0x5484a311, 0xfa4a1, 0x0, 0xa376000, 0x582c2518, 0x582c8d5d, 0xa425187d, 0x7d250a, 0x3b800000, 0xc1612851, 0x65246aea, 0x2853eac1, 0x3e9, 0x0, 0x4b028dd8, 0x2357560d, 0xb094d69, 0x429f560b, 0x1f49, 0x146ec000, 0xbab05848, 0x4a49491a, 0xfab05858, 0xfa4a14, 0x76000000, 0x82c250a3, 0x7a78d5d5, 0x82ca42ca, 0xd250a7d5, 0x7, 0x12851bb0, 0xaeac2216, 0x522c2246, 0x853eac16, 0x3e92, 0x28dd8000, 0x7560b094, 0x36cece35, 0xf560b292, 0x1f49429, 0xe000000, 0x584a145, 0x91afabab, 0x4fab0594, 0xfa4a1, 0x0, 0x250a3760, 0x8d5d582c, 0xa47db0b0, 0xa7d582c, 0x7d25, 0x513b8000, 0xeac25128, 0xc255246a, 0xe92853ea, 0x3, 0xd8000000, 0x1349428d, 0x69235756, 0x12928293, 0x49429f56, 0x1f, 0x4a146ec0, 0x1abab058, 0xb0945949, 0x14fab094, 0xfa4a])
def cacheRows_636_leaf_17 (j : Nat) : Nat := unpackF packedNum_115 171 (Nat.sub j 272)
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8250a287, 0xd7d715d5, 0xd5871a48, 0x7d250a7, 0x0, 0x85143800, 0xbeaeac12, 0x4c524c46, 0x928546ac, 0x3e, 0xdd800000, 0x7560941c, 0x1e9235f5, 0x62626028, 0xf4942a35, 0x1, 0x2b04a8ca, 0x3491afac, 0x40eba0ec, 0xab131301, 0xfa4a151, 0x25376000, 0x8d7d5d58, 0xa97a497, 0x8d589898, 0x7d250a, 0xbb000000, 0xeac12851, 0x3d246b3a, 0xc4c4c3eb, 0xe928546a, 0x3, 0xc9428a1c, 0x5f575611, 0x5611e923, 0x1f4942a3, 0x0, 0x144ee000, 0xbab0884a, 0xb0891afa, 0xfa4a1548, 0x0, 0x76000000, 0x845250a3, 0x58d7d5d5, 0x844440a4, 0xd250aa45, 0x7, 0x90051bb0, 0xbeaeac12, 0x22129046, 0x85522c22, 0x3e92, 0x289dc000, 0xf5756094, 0xf6c2c235, 0xf4942a91, 0x1, 0xec000000, 0x784a146, 0x91afabab, 0xb6160b07, 0xa4a1548f, 0xf, 0x250a2770, 0x8d7d5d58, 0xa48db3b3, 0x7d250a, 0x0, 0x28bc0000, 0x1beaeac1, 0x2c1d246c, 0x3e9, 0x0, 0x9c000000, 0x574b8949, 0xba9235f, 0x4960e0d6, 0x1f, 0x0, 0x5c4a4ee0, 0x1afabab0, 0x6b05d49, 0xfa4b07])
def cacheRows_636_leaf_18 (j : Nat) : Nat := unpackF packedNum_116 171 (Nat.sub j 288)
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x65d25267, 0x6a48d7d7, 0x58383587, 0x7d2, 0x0, 0x12933800, 0x46beb82c, 0xc1aeb852, 0x3e92c1, 0x0, 0x99c00000, 0xb5756094, 0xdb691f5, 0xf4960e36, 0x1, 0x0, 0x4a362f0, 0x91afabab, 0xfa4a374, 0x0, 0x0, 0xa277000, 0x7d5d5825, 0x1b0aa48d, 0x7d251b25, 0x0, 0x3b800000, 0xeac29129, 0x95246bea, 0x28dac0da, 0x3e9, 0x0, 0x946c9dc, 0x2357560b, 0xdf560b29, 0x1f4946, 0x0, 0x4a6ec000, 0xbab06458, 0x3665491a, 0xfab05858, 0xfa4a36, 0x78000000, 0x85d58251, 0x8a48d7d7, 0x7d257, 0x0, 0x0, 0x261293b8, 0x46beaeac, 0x3c2c2652, 0x3e92bc, 0x0, 0x94dd8000, 0x75613104, 0x310635f5, 0xe1613291, 0x1f495e1, 0xec000000, 0xa98584a6, 0x9491afab, 0x98fab05, 0xa4af0f0b, 0xf, 0x4c253760, 0x8d7d715d, 0x7d5871a4, 0x7878584c, 0x7d25, 0x29bb0000, 0xeac26221, 0xc2246bea, 0xc2c26522, 0x3e92bc3, 0xd8000000, 0x5613094d, 0x2c235f57, 0x13291f6c, 0x495e1e16, 0x1f, 0x704a8ca0, 0x1afabab0, 0x61609871, 0xb09948fb, 0xfa4af0f0])
def cacheRows_636_leaf_19 (j : Nat) : Nat := unpackF packedNum_117 171 (Nat.sub j 304)
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x35825554, 0x8638d7d6, 0x4c385d3, 0xca47db0b, 0x57878584, 0x12a32fd2, 0xbeaea61e, 0x582c1e46, 0x26523ed8, 0x92bc3c2c, 0xdd80003e, 0x75613094, 0xcece35f5, 0x61329236, 0xf495e1e1, 0x1, 0x584a50e, 0xafaf0bab, 0xab059491, 0xfa4af0f, 0x0, 0x24376000, 0x7d785d58, 0x2524a48d, 0x7d582c2c, 0x7d2578, 0x43800000, 0x8aeac129, 0x246bebc3, 0xc3eac38d, 0x3e92b, 0x0, 0x56070dd8, 0x235f5e17, 0x5c494729, 0x5e1f561c, 0x1f49, 0x4a6ec000, 0xf0e2bab0, 0xfb61611a, 0xfab0e348, 0xfa4af0, 0x87000000, 0x85d58252, 0x4988d7d7, 0x88d5898a, 0x7d257, 0x0, 0xac129bb0, 0x46c3beae, 0x4c3c43d2, 0xbc46ac4c, 0x3e92, 0x94dd8000, 0xe19d7560, 0xf59e9235, 0x35626261, 0x1f495e2, 0xe000000, 0xab08e4a5, 0x91afaf0b, 0x11ab08f4, 0xfa4af, 0x0, 0x44252770, 0x7d785d58, 0xa458448d, 0x7d2578, 0x0, 0x293b8000, 0xebc2eac1, 0xed85846b, 0xe92bc523, 0x3, 0xd8000000, 0x560f094d, 0x235f5e17, 0x6c2c160f, 0x495e291f, 0x1f, 0xb04a6cc0, 0x411afaba, 0x6160f141, 0x4af148fb, 0xfa])
def cacheRows_636_leaf_20 (j : Nat) : Nat := unpackF packedNum_118 171 (Nat.sub j 320)
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84625465, 0x68d7d5d5, 0x8a0a0584, 0x47db0b07, 0x7d2578a, 0x1293b800, 0xbebc2eac, 0x46d9d9c6, 0x3e92bc52, 0x0, 0x5e000000, 0xf5756094, 0x52925235, 0x23496, 0x0, 0x0, 0x584a50e, 0x91afabab, 0xab059492, 0x11a4b28f, 0x0, 0x24376000, 0x8d7d5d58, 0x2524a494, 0x7d582c2c, 0x8d2594, 0xbb000000, 0xeac13129, 0x35246bea, 0xc164a161, 0x692ca3ea, 0x4, 0x96095194, 0xa9235f58, 0x9974998, 0x560b250b, 0x2349651f, 0x4a6ec000, 0x14fabab0, 0x5915491b, 0xfab05928, 0x11a4b28, 0x76000000, 0xd362c253, 0x6a48d7d5, 0x82c94583, 0xd25947d5, 0x8, 0x16129bb0, 0x46b2aeac, 0x4a3eb2d2, 0xca3eac16, 0x4692, 0x949dc000, 0xf57560d8, 0x60da9235, 0x34965251, 0x2, 0xec000000, 0xebab04a6, 0xf491afae, 0x6cfa6ce, 0xa4b2928b, 0x11, 0x58252770, 0x8d7d655d, 0x947d65a4, 0x8d2594, 0x0, 0x29bb0000, 0xeaeac279, 0xc27d246b, 0xa3eb2b2a, 0x4692ca4, 0xe0000000, 0x56094685, 0xa9235f57, 0x234946, 0x0, 0x0, 0xa64a4ee0, 0x1afabab0, 0xb034a749, 0x11a4a34])
def cacheRows_636_leaf_21 (j : Nat) : Nat := unpackF packedNum_119 171 (Nat.sub j 336)
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82b25376, 0x48d7d5d5, 0x37d532ba, 0x51a581a5, 0x8d2, 0x129bb000, 0xbeb92eac, 0xa9b95246, 0x2c0d29be, 0x46928d, 0x9dc00000, 0xe9756094, 0xea9235f5, 0x9469f469, 0x234, 0x0, 0x964a6ec, 0x91afabab, 0x4f4b0974, 0xa34fa34f, 0x11a4, 0x25376000, 0x7a5d582c, 0x582ca48d, 0x7d1a7a7d, 0x8d251a, 0x43800000, 0xc16128d1, 0x246beaea, 0xd3eac165, 0x46928, 0x0, 0xc494dd8, 0x235f5756, 0xb068c69, 0x469f560b, 0x2349, 0x346ec000, 0xfabab048, 0x4a49491a, 0xfab05858, 0x11a4a34, 0x68000000, 0xd5825181, 0x5188d7d5, 0xa42, 0x0, 0x0, 0x2a129338, 0x46beaeac, 0x8c2c0c2a, 0x5212, 0x0, 0x94dd8000, 0x756150b0, 0x60b235f5, 0x606151f5, 0x2909461, 0xce000000, 0xabab04a4, 0x1051b04f, 0x84a30fa3, 0x14, 0x0, 0x2d253660, 0x8d7d5d58, 0x8282582d, 0x25187d18, 0xa4, 0x29ab0000, 0xeb62eac1, 0x146c1363, 0x28c3e8c4, 0x521, 0x9c000000, 0x57560949, 0x24e4e35f, 0x9462346, 0x29, 0x0, 0x4a304ee0, 0xfabab058, 0xfab0591a, 0x1484a30])
def cacheRows_636_leaf_22 (j : Nat) : Nat := unpackF packedNum_120 171 (Nat.sub j 352)
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2c25376, 0xd7d5d583, 0xc2c18308, 0x5187d582, 0xa42, 0xc1bb000, 0xaeac1292, 0x129246be, 0x3eac1616, 0x52128c, 0x9dc00000, 0x75609460, 0xc635f5c5, 0x9461f561, 0x290, 0x0, 0xa38306ec, 0xafabab04, 0x2e24a391, 0xa30fab0e, 0x1484, 0x25178000, 0x7d5d582c, 0x582ca48d, 0x7d, 0x0, 0x43800000, 0xc1612801, 0x246beaea, 0x61612805, 0x3eac1, 0x0, 0xb094dd8, 0x235f5796, 0x174017a9, 0xb0b0940, 0x1f56, 0x6a8ca000, 0x1afabcb0, 0x584a6b49, 0xba00bc, 0xb058584a, 0x650000fa, 0xd5e58254, 0xca7a78d7, 0xd005ea42, 0xc2c25005, 0x7d582, 0x16129bb0, 0x473eaeac, 0x46804752, 0x16161280, 0x3eac, 0xd5194000, 0x39f57560, 0xb094d692, 0x2340238, 0x60b0b094, 0xec0001f5, 0xab06a006, 0xb491afab, 0xa00584a6, 0xab058584, 0xf, 0x58344650, 0xa48d7d5d, 0x35350034, 0x25002c25, 0x7d582c2c, 0x1bb0000, 0xeaeac128, 0x653d3c6b, 0x61280521, 0x3eac161, 0x94000000, 0x17560951, 0x1f29e35f, 0xb29df40, 0xb094029, 0x1f560b, 0x584a50e0, 0xfabab06a, 0x4a6b491a, 0xfab05858])
def cacheRows_636_leaf_23 (j : Nat) : Nat := unpackF packedNum_121 171 (Nat.sub j 368)
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x83525376, 0x78d7d5d5, 0x5a42ca7a, 0x82c2c253, 0x7d5, 0x88232800, 0xbeaeac1a, 0xd3928846, 0x9ad21653, 0xac161612, 0x1940003e, 0xf560a495, 0xd4a69e35, 0x90b29d74, 0xb0b094d6, 0x1f560, 0x8524a6ec, 0x91afab05, 0xaba6a534, 0x58584a6, 0xfab, 0x25376000, 0x5d582c28, 0x3528a47d, 0x2c25358d, 0x7d582c, 0x3b800000, 0xeac12921, 0x25246bea, 0xc1616129, 0x3ea, 0x0, 0x4905cdd8, 0x5f575609, 0x290905e3, 0xb0b0949, 0x1f56, 0x208ca000, 0xfabab048, 0x4a2e211a, 0x4948482e, 0xb058584a, 0x760000fa, 0x84425243, 0x48d7d5d5, 0x524a4584, 0xd582c2c2, 0x7, 0x12921bb0, 0x46beaeac, 0x523ed858, 0x16161292, 0x3eac, 0x49194000, 0xf5756090, 0xc0944a35, 0x9291f6c2, 0x60b0b094, 0xec0001f5, 0xab04a486, 0x7671afab, 0xa49491b6, 0xab058584, 0xf, 0x25242870, 0x7d5d582c, 0x2524a48d, 0x7d582c2c, 0x0, 0x21bb0000, 0xeaeac151, 0x2955246b, 0x61292161, 0x3eac161, 0xd8000000, 0x5609490d, 0xe9e35f57, 0x49290b29, 0x560b0b09, 0x1f, 0x544a50e0, 0xfabab058, 0x4a55491a, 0xfab05858])
def cacheRows_636_leaf_24 (j : Nat) : Nat := unpackF packedNum_122 171 (Nat.sub j 384)
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82a25376, 0x78d7d5d5, 0xaa42ca7a, 0x82c2c252, 0x7d5, 0x12a32800, 0x46beaeac, 0xd3955151, 0x95521653, 0xac161612, 0xa1c0003e, 0x7560b094, 0x925635f5, 0xb234b256, 0x1f560, 0x0, 0x84e4a50e, 0xafabab05, 0xa584f491, 0xfab0591, 0x0, 0x25277000, 0x7d5d582c, 0x2ca7a78d, 0x7d582ca4, 0x0, 0xbb000000, 0xc1612881, 0x846beaea, 0x653d3928, 0xeac16521, 0x3, 0xb0949dc, 0x5f575611, 0x29161123, 0x1f560b, 0x0, 0x4a4ee000, 0xfabab058, 0xfb61611a, 0xfab05948, 0x0, 0x76000000, 0x82c25123, 0x28d7d5d5, 0xdb0b0251, 0xd582ca47, 0x7, 0x161293b8, 0xc6beaeac, 0x5246d9d9, 0x3eac16, 0x0, 0x945e0000, 0x15f57560, 0x62169236, 0x1f5, 0x0, 0xee000000, 0xab04a184, 0x9491afab, 0x10b0a4a1, 0xfab, 0x0, 0x58252670, 0xa47d6f5d, 0x858d856f, 0x7d58, 0x0, 0x28bc0000, 0xeaeac251, 0xc255246b, 0x3ea, 0x0, 0xdc000000, 0x560947c9, 0xe9235f57, 0x12928947, 0x1f56, 0x0, 0x584a4ee0, 0x1afabab0, 0xb0945949, 0xfab094])
def cacheRows_636_leaf_25 (j : Nat) : Nat := unpackF packedNum_123 171 (Nat.sub j 400)
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd5825178, 0x48d7d715, 0x7d5871a, 0x0, 0x0, 0x8e13b800, 0xbeaeac12, 0x928e5246, 0x3eac38b8, 0x0, 0xdd800000, 0x60947054, 0x5635f575, 0x94729070, 0xf561c5c4, 0x1, 0x4a386ec, 0x11afabab, 0x948fb616, 0xe2e24a3, 0xfab, 0xf465000, 0x7d5d5825, 0xb01c0f8d, 0x1ca47db0, 0x58717125, 0x3280007d, 0xeac0e092, 0x28946bea, 0x23ed8581, 0x8b8928e5, 0x3eac3, 0x560949dc, 0x235f5c57, 0x691f6c2c, 0x1f561c, 0x0, 0x246ec000, 0xe2bab04a, 0x4a251afa, 0x48fb6160, 0xfab0e3, 0x66000000, 0xd5d58253, 0x1a1a18d7, 0x47db0b07, 0x7d5871a, 0x0, 0x128ca328, 0xc6beaeac, 0xd0d0928c, 0x3ed85838, 0x3eac38d2, 0x945e0000, 0x35f57560, 0x62629262, 0x235, 0x0, 0xee000000, 0xab04a1a4, 0xb491afab, 0x131304a1, 0x11ab, 0x0, 0x58253760, 0x8d7d7b5d, 0x7d0d7ba4, 0x9898250d, 0x8d58, 0x29338000, 0x6b3aeac1, 0xc3eb3d24, 0x46ac4c4, 0x0, 0xd8000000, 0x560941cd, 0xe92359d7, 0x59d9c941, 0x5626261f, 0x23, 0xb04a8ca0, 0x491acec2, 0xeba0ec3, 0xfacece4a, 0x1ab13130, 0x1])
def cacheRows_636_leaf_26 (j : Nat) : Nat := unpackF packedNum_124 171 (Nat.sub j 416)
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd5825376, 0x48d68675, 0x7672568a, 0x898987d6, 0x8d5, 0x12a32800, 0x46b3b22c, 0x342eb252, 0xb3b392b4, 0xac4c4c3e, 0xdd800046, 0x75609474, 0x7692359d, 0xf59d9c94, 0x35626261, 0x2, 0xab04a6ec, 0x91aceccb, 0xece4acd4, 0x13130fac, 0x11ab, 0x25277000, 0x7d675d58, 0x7d67a48d, 0x8d589898, 0x0, 0xbb000000, 0xeac128e9, 0xed246bea, 0xeb3b3928, 0x6ac4c4c3, 0x4, 0x5609499c, 0xa9236197, 0x26261f61, 0x2356, 0x0, 0x4a2f0000, 0xfabab08e, 0xb08f491a, 0x11a, 0x0, 0x68000000, 0xd5844251, 0x8448d7d5, 0xa45, 0x0, 0x0, 0x12901338, 0x46beaeac, 0x22221290, 0x522c, 0x0, 0x9499c000, 0x11f57560, 0xf5121236, 0x2916111, 0x0, 0xcc000000, 0xab04a166, 0xa171afab, 0xa8909084, 0x148b088f, 0x0, 0x58253560, 0x6e7d6e5d, 0x44848d84, 0xa458447d, 0x0, 0x29338000, 0x6beaeac1, 0x6a24b4b4, 0x522c224, 0x0, 0xe0000000, 0x57560945, 0x6927635f, 0x235f67, 0x0, 0x0, 0x4a1c4ee0, 0x1afabab0, 0x3a4a1d49, 0x11afb3b])
def cacheRows_636_leaf_27 (j : Nat) : Nat := unpackF packedNum_125 171 (Nat.sub j 432)
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x85625376, 0x48d7d5d5, 0xe580e56a, 0xd9d9d250, 0x8d7, 0x9293b800, 0xbeaeac1b, 0xac1bd246, 0x46becece, 0x0, 0xdd800000, 0x7560948c, 0x8e9235f5, 0x60dcdc94, 0x35f67675, 0x2, 0xab04a2f0, 0x91afad2b, 0x11afad34, 0x0, 0x0, 0x25267000, 0x7d695d58, 0xa48db3b3, 0x8d7d69, 0x0, 0xb4000000, 0xeaeac128, 0xed85846b, 0x523, 0x0, 0x0, 0x944899c, 0xa35f5756, 0x6c2c0944, 0x291f, 0x0, 0x46ec000, 0xbab04a24, 0x24051afa, 0x604a24b0, 0x148fb61, 0x65000000, 0xd5822124, 0x2228d7d5, 0x81202250, 0xb025125, 0xa47db, 0x12892328, 0x46beb02c, 0x12e8130, 0x12892c09, 0x523ed858, 0x48dd8000, 0x756d6094, 0x496e35f5, 0xc0944960, 0x291f6c2, 0xec000000, 0x4a24226, 0x31afabab, 0xa24b0242, 0x8fb61604, 0x14, 0x16124650, 0x8d7d5d58, 0x11251116, 0x25125812, 0xa47db0b0, 0x29b30000, 0xeaeac2a9, 0xc092ac6b, 0x85812892, 0x523ed, 0xd8000000, 0x1549448d, 0x635f5756, 0x44960495, 0x1f6c2c09, 0x29, 0x784a4ce0, 0x1afabab0, 0x6160b079, 0x148fb])
def cacheRows_636_leaf_28 (j : Nat) : Nat := unpackF packedNum_126 171 (Nat.sub j 448)
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc2502376, 0xd7d5d583, 0xc3c25028, 0xdb0b0583, 0xa47, 0x12a32800, 0xbeaeaa9e, 0x2c012ac6, 0x1e1e1281, 0x3ed8582c, 0x19400052, 0x8160f095, 0x98235f5, 0xf0940974, 0xc2c160f0, 0x291f6, 0xe784a6ec, 0xafabab07, 0x8784a7f1, 0xb6160b07, 0x148f, 0x25465000, 0x7d583c3a, 0x5d3f3a8d, 0x3c3c253f, 0x7db0b058, 0xb30000a4, 0xeac12911, 0x29146bea, 0x82c1e1e1, 0x523ed85, 0x0, 0x9488dd8, 0x5f57560f, 0xf0948a3, 0x6c2c160f, 0x291f, 0x4a6ec000, 0xbab07876, 0x4a771afa, 0x60b07878, 0x148fb61, 0x65000000, 0xd423c254, 0xb428d7d5, 0xc253b583, 0xb0583c3, 0xa47db, 0xac129338, 0x4f46beae, 0xd85846cf, 0x523e, 0x0, 0x945a0000, 0x35f57560, 0x9236cece, 0x2, 0x0, 0xce000000, 0xab04a264, 0xa271afab, 0x91b67664, 0x14, 0x0, 0x40252670, 0x8d7d5d58, 0xb3b35840, 0xa48d, 0x0, 0x9b30000, 0xeaeac129, 0x1290c6b, 0x9d9ac202, 0x5246d, 0x9c000000, 0x57560949, 0x6c6c635f, 0x236cecdf, 0x29, 0x0, 0x4a286cc0, 0x1afabab0, 0x63624a29, 0x1b6766fb, 0x149])
def cacheRows_636_leaf_29 (j : Nat) : Nat := unpackF packedNum_127 171 (Nat.sub j 464)
def cacheRows_636_node_0 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_2 j) (cacheRows_636_leaf_1 j) (Nat.blt j 32)
def cacheRows_636_node_1 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_0 j) (cacheRows_636_leaf_0 j) (Nat.blt j 16)
def cacheRows_636_node_2 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_4 j) (cacheRows_636_leaf_3 j) (Nat.blt j 64)
def cacheRows_636_node_3 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_6 j) (cacheRows_636_leaf_5 j) (Nat.blt j 96)
def cacheRows_636_node_4 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_3 j) (cacheRows_636_node_2 j) (Nat.blt j 80)
def cacheRows_636_node_5 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_4 j) (cacheRows_636_node_1 j) (Nat.blt j 48)
def cacheRows_636_node_6 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_8 j) (cacheRows_636_leaf_7 j) (Nat.blt j 128)
def cacheRows_636_node_7 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_10 j) (cacheRows_636_leaf_9 j) (Nat.blt j 160)
def cacheRows_636_node_8 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_7 j) (cacheRows_636_node_6 j) (Nat.blt j 144)
def cacheRows_636_node_9 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_12 j) (cacheRows_636_leaf_11 j) (Nat.blt j 192)
def cacheRows_636_node_10 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_14 j) (cacheRows_636_leaf_13 j) (Nat.blt j 224)
def cacheRows_636_node_11 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_10 j) (cacheRows_636_node_9 j) (Nat.blt j 208)
def cacheRows_636_node_12 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_11 j) (cacheRows_636_node_8 j) (Nat.blt j 176)
def cacheRows_636_node_13 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_12 j) (cacheRows_636_node_5 j) (Nat.blt j 112)
def cacheRows_636_node_14 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_17 j) (cacheRows_636_leaf_16 j) (Nat.blt j 272)
def cacheRows_636_node_15 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_14 j) (cacheRows_636_leaf_15 j) (Nat.blt j 256)
def cacheRows_636_node_16 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_19 j) (cacheRows_636_leaf_18 j) (Nat.blt j 304)
def cacheRows_636_node_17 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_21 j) (cacheRows_636_leaf_20 j) (Nat.blt j 336)
def cacheRows_636_node_18 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_17 j) (cacheRows_636_node_16 j) (Nat.blt j 320)
def cacheRows_636_node_19 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_18 j) (cacheRows_636_node_15 j) (Nat.blt j 288)
def cacheRows_636_node_20 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_23 j) (cacheRows_636_leaf_22 j) (Nat.blt j 368)
def cacheRows_636_node_21 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_25 j) (cacheRows_636_leaf_24 j) (Nat.blt j 400)
def cacheRows_636_node_22 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_21 j) (cacheRows_636_node_20 j) (Nat.blt j 384)
def cacheRows_636_node_23 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_27 j) (cacheRows_636_leaf_26 j) (Nat.blt j 432)
def cacheRows_636_node_24 (j : Nat) : Nat := Bool.rec (cacheRows_636_leaf_29 j) (cacheRows_636_leaf_28 j) (Nat.blt j 464)
def cacheRows_636_node_25 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_24 j) (cacheRows_636_node_23 j) (Nat.blt j 448)
def cacheRows_636_node_26 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_25 j) (cacheRows_636_node_22 j) (Nat.blt j 416)
def cacheRows_636_node_27 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_26 j) (cacheRows_636_node_19 j) (Nat.blt j 352)
def cacheRows_636_node_28 (j : Nat) : Nat := Bool.rec (cacheRows_636_node_27 j) (cacheRows_636_node_13 j) (Nat.blt j 240)
def cacheRows_636 (j : Nat) : Nat := forceW j (fun q => cacheRows_636_node_28 q)
def cacheWord_636 (code j : Nat) : Nat := cacheDict_636 (unpackF code 8 j)
def cacheState_636 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW (cacheRows_636 j) (fun row =>
    forceW (Nat.land row 15) (fun fuel =>
      forceW (Nat.land (Nat.shiftRight row 4) 15) (fun nw =>
        forceW (Nat.land (Nat.shiftRight row 8) 15) (fun nh =>
          forceW (Nat.shiftRight row 12) (fun code =>
            forceCacheWords ((List.range nw).map (cacheWord_636 code)) (fun ws =>
              forceCacheHistory ((List.range nh).map (fun h =>
                (cacheWord_636 code (nw + 3*h), cacheWord_636 code (nw + 3*h+1), cacheWord_636 code (nw + 3*h+2))))
                (fun hist => some (fuel, ws, hist))))))))
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_0 : treeBlockF 0 16 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_1 : treeBlockF 16 32 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_1 : ∀ k, 0 ≤ k → k < 32 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_0 h1 h2) (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_1 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_2 : treeBlockF 32 48 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_2 : ∀ k, 0 ≤ k → k < 48 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_1 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_2 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_3 : treeBlockF 48 64 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_3 : ∀ k, 0 ≤ k → k < 64 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_2 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_3 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_4 : treeBlockF 64 80 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_4 : ∀ k, 0 ≤ k → k < 80 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_3 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_4 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_5 : treeBlockF 80 96 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_5 : ∀ k, 0 ≤ k → k < 96 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_4 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_5 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_6 : treeBlockF 96 112 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_6 : ∀ k, 0 ≤ k → k < 112 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_5 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_6 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_7 : treeBlockF 112 128 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_7 : ∀ k, 0 ≤ k → k < 128 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_6 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_7 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_8 : treeBlockF 128 144 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_8 : ∀ k, 0 ≤ k → k < 144 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_7 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_8 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_9 : treeBlockF 144 160 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_9 : ∀ k, 0 ≤ k → k < 160 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_8 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_9 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_10 : treeBlockF 160 176 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_10 : ∀ k, 0 ≤ k → k < 176 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_9 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_10 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_11 : treeBlockF 176 192 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_11 : ∀ k, 0 ≤ k → k < 192 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_10 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_11 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_12 : treeBlockF 192 208 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_12 : ∀ k, 0 ≤ k → k < 208 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_11 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_12 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_13 : treeBlockF 208 224 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_13 : ∀ k, 0 ≤ k → k < 224 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_12 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_13 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_14 : treeBlockF 224 240 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_14 : ∀ k, 0 ≤ k → k < 240 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_13 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_14 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_15 : treeBlockF 240 256 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_15 : ∀ k, 0 ≤ k → k < 256 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_14 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_15 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_16 : treeBlockF 256 272 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_16 : ∀ k, 0 ≤ k → k < 272 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_15 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_16 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_17 : treeBlockF 272 288 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_17 : ∀ k, 0 ≤ k → k < 288 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_16 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_17 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_18 : treeBlockF 288 304 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_18 : ∀ k, 0 ≤ k → k < 304 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_17 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_18 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_19 : treeBlockF 304 320 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_19 : ∀ k, 0 ≤ k → k < 320 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_18 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_19 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_20 : treeBlockF 320 336 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_20 : ∀ k, 0 ≤ k → k < 336 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_19 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_20 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_21 : treeBlockF 336 352 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_21 : ∀ k, 0 ≤ k → k < 352 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_20 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_21 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_22 : treeBlockF 352 368 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_22 : ∀ k, 0 ≤ k → k < 368 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_21 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_22 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_23 : treeBlockF 368 384 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_23 : ∀ k, 0 ≤ k → k < 384 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_22 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_23 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_24 : treeBlockF 384 400 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_24 : ∀ k, 0 ≤ k → k < 400 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_23 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_24 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_25 : treeBlockF 400 416 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_25 : ∀ k, 0 ≤ k → k < 416 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_24 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_25 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_26 : treeBlockF 416 432 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_26 : ∀ k, 0 ≤ k → k < 432 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_25 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_26 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_27 : treeBlockF 432 448 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_27 : ∀ k, 0 ≤ k → k < 448 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_26 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_27 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_28 : treeBlockF 448 464 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_28 : ∀ k, 0 ≤ k → k < 464 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_27 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_28 h1 h2)
set_option maxHeartbeats 0 in
theorem cacheEqBlock_636_29 : treeBlockF 464 480 (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) = true := by decide +kernel
theorem cacheEqJoin_636_29 : ∀ k, 0 ≤ k → k < 480 → (fun j => decide (cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j)) k = true := block_join cacheEqJoin_636_28 (fun _ h1 h2 => treeBlockF_at cacheEqBlock_636_29 h1 h2)
theorem cacheState_eq_636 (j : Nat) (hj : j < 480) : cacheState_636 j = (dagTraceF m_636 s_636 9 f_636) j := by
  exact of_decide_eq_true (cacheEqJoin_636_29 j (Nat.zero_le j) hj)
def cachedTrace_636 (j : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  forceW j (fun q => if q < 480 then cacheState_636 q else (dagTraceF m_636 s_636 9 f_636) q)
theorem cachedTrace_eq_636 : cachedTrace_636 = (dagTraceF m_636 s_636 9 f_636) := by
  funext j
  unfold cachedTrace_636
  rw [forceW_eq]
  split
  · exact cacheState_eq_636 j (by assumption)
  · rfl
set_option maxHeartbeats 0 in
theorem rc_636 : dagCheckRootsF m_636 g_636 bds_636 (dagRefF 480 cachedTrace_636 l_636 0) s_636 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_0 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_1 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_2 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_3 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_4 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_5 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_6 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_7 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_8 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_9 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_10 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_11 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_12 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_13 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_14 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_15 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 15 = true := by decide +kernel
theorem nb_636_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_0
  · exact nd_636_1
  · exact nd_636_2
  · exact nd_636_3
  · exact nd_636_4
  · exact nd_636_5
  · exact nd_636_6
  · exact nd_636_7
  · exact nd_636_8
  · exact nd_636_9
  · exact nd_636_10
  · exact nd_636_11
  · exact nd_636_12
  · exact nd_636_13
  · exact nd_636_14
  · exact nd_636_15

set_option maxHeartbeats 0 in
theorem nd_636_16 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_17 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_18 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_19 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_20 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_21 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_22 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_23 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_24 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_25 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_26 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_27 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_28 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_29 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_30 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_31 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 31 = true := by decide +kernel
theorem nb_636_1 : ∀ k, 16 ≤ k → k < 32 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_16
  · exact nd_636_17
  · exact nd_636_18
  · exact nd_636_19
  · exact nd_636_20
  · exact nd_636_21
  · exact nd_636_22
  · exact nd_636_23
  · exact nd_636_24
  · exact nd_636_25
  · exact nd_636_26
  · exact nd_636_27
  · exact nd_636_28
  · exact nd_636_29
  · exact nd_636_30
  · exact nd_636_31

theorem nj_636_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nb_636_0 nb_636_1
set_option maxHeartbeats 0 in
theorem nd_636_32 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_33 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_34 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_35 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_36 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_37 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_38 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_39 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_40 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_41 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_42 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_43 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_44 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_45 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_46 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_47 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 47 = true := by decide +kernel
theorem nb_636_2 : ∀ k, 32 ≤ k → k < 48 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_32
  · exact nd_636_33
  · exact nd_636_34
  · exact nd_636_35
  · exact nd_636_36
  · exact nd_636_37
  · exact nd_636_38
  · exact nd_636_39
  · exact nd_636_40
  · exact nd_636_41
  · exact nd_636_42
  · exact nd_636_43
  · exact nd_636_44
  · exact nd_636_45
  · exact nd_636_46
  · exact nd_636_47

theorem nj_636_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_1 nb_636_2
set_option maxHeartbeats 0 in
theorem nd_636_48 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_49 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_50 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_51 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 51 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_52 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 52 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_53 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 53 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_54 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 54 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_55 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 55 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_56 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 56 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_57 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 57 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_58 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 58 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_59 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 59 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_60 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 60 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_61 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 61 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_62 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 62 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_63 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 63 = true := by decide +kernel
theorem nb_636_3 : ∀ k, 48 ≤ k → k < 64 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_48
  · exact nd_636_49
  · exact nd_636_50
  · exact nd_636_51
  · exact nd_636_52
  · exact nd_636_53
  · exact nd_636_54
  · exact nd_636_55
  · exact nd_636_56
  · exact nd_636_57
  · exact nd_636_58
  · exact nd_636_59
  · exact nd_636_60
  · exact nd_636_61
  · exact nd_636_62
  · exact nd_636_63

theorem nj_636_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_2 nb_636_3
set_option maxHeartbeats 0 in
theorem nd_636_64 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 64 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_65 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 65 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_66 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 66 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_67 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 67 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_68 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 68 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_69 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 69 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_70 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 70 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_71 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 71 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_72 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 72 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_73 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 73 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_74 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 74 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_75 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 75 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_76 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 76 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_77 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 77 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_78 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 78 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_79 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 79 = true := by decide +kernel
theorem nb_636_4 : ∀ k, 64 ≤ k → k < 80 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_64
  · exact nd_636_65
  · exact nd_636_66
  · exact nd_636_67
  · exact nd_636_68
  · exact nd_636_69
  · exact nd_636_70
  · exact nd_636_71
  · exact nd_636_72
  · exact nd_636_73
  · exact nd_636_74
  · exact nd_636_75
  · exact nd_636_76
  · exact nd_636_77
  · exact nd_636_78
  · exact nd_636_79

theorem nj_636_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_3 nb_636_4
set_option maxHeartbeats 0 in
theorem nd_636_80 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 80 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_81 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 81 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_82 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 82 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_83 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 83 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_84 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 84 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_85 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 85 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_86 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 86 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_87 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 87 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_88 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 88 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_89 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 89 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_90 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 90 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_91 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 91 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_92 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 92 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_93 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 93 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_94 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 94 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_95 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 95 = true := by decide +kernel
theorem nb_636_5 : ∀ k, 80 ≤ k → k < 96 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_80
  · exact nd_636_81
  · exact nd_636_82
  · exact nd_636_83
  · exact nd_636_84
  · exact nd_636_85
  · exact nd_636_86
  · exact nd_636_87
  · exact nd_636_88
  · exact nd_636_89
  · exact nd_636_90
  · exact nd_636_91
  · exact nd_636_92
  · exact nd_636_93
  · exact nd_636_94
  · exact nd_636_95

theorem nj_636_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_4 nb_636_5
set_option maxHeartbeats 0 in
theorem nd_636_96 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 96 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_97 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 97 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_98 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 98 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_99 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 99 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_100 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 100 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_101 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 101 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_102 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 102 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_103 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 103 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_104 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 104 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_105 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 105 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_106 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 106 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_107 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 107 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_108 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 108 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_109 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 109 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_110 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 110 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_111 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 111 = true := by decide +kernel
theorem nb_636_6 : ∀ k, 96 ≤ k → k < 112 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_96
  · exact nd_636_97
  · exact nd_636_98
  · exact nd_636_99
  · exact nd_636_100
  · exact nd_636_101
  · exact nd_636_102
  · exact nd_636_103
  · exact nd_636_104
  · exact nd_636_105
  · exact nd_636_106
  · exact nd_636_107
  · exact nd_636_108
  · exact nd_636_109
  · exact nd_636_110
  · exact nd_636_111

theorem nj_636_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_5 nb_636_6
set_option maxHeartbeats 0 in
theorem nd_636_112 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 112 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_113 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 113 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_114 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 114 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_115 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 115 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_116 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 116 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_117 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 117 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_118 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 118 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_119 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 119 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_120 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 120 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_121 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 121 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_122 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 122 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_123 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 123 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_124 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 124 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_125 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 125 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_126 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 126 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_127 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 127 = true := by decide +kernel
theorem nb_636_7 : ∀ k, 112 ≤ k → k < 128 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_112
  · exact nd_636_113
  · exact nd_636_114
  · exact nd_636_115
  · exact nd_636_116
  · exact nd_636_117
  · exact nd_636_118
  · exact nd_636_119
  · exact nd_636_120
  · exact nd_636_121
  · exact nd_636_122
  · exact nd_636_123
  · exact nd_636_124
  · exact nd_636_125
  · exact nd_636_126
  · exact nd_636_127

theorem nj_636_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_6 nb_636_7
set_option maxHeartbeats 0 in
theorem nd_636_128 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 128 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_129 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 129 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_130 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 130 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_131 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 131 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_132 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 132 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_133 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 133 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_134 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 134 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_135 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 135 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_136 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 136 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_137 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 137 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_138 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 138 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_139 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 139 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_140 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 140 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_141 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 141 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_142 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 142 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_143 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 143 = true := by decide +kernel
theorem nb_636_8 : ∀ k, 128 ≤ k → k < 144 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_128
  · exact nd_636_129
  · exact nd_636_130
  · exact nd_636_131
  · exact nd_636_132
  · exact nd_636_133
  · exact nd_636_134
  · exact nd_636_135
  · exact nd_636_136
  · exact nd_636_137
  · exact nd_636_138
  · exact nd_636_139
  · exact nd_636_140
  · exact nd_636_141
  · exact nd_636_142
  · exact nd_636_143

theorem nj_636_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_7 nb_636_8
set_option maxHeartbeats 0 in
theorem nd_636_144 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 144 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_145 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 145 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_146 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 146 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_147 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 147 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_148 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 148 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_149 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 149 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_150 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_151 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 151 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_152 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 152 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_153 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 153 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_154 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 154 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_155 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 155 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_156 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 156 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_157 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 157 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_158 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 158 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_159 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 159 = true := by decide +kernel
theorem nb_636_9 : ∀ k, 144 ≤ k → k < 160 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_144
  · exact nd_636_145
  · exact nd_636_146
  · exact nd_636_147
  · exact nd_636_148
  · exact nd_636_149
  · exact nd_636_150
  · exact nd_636_151
  · exact nd_636_152
  · exact nd_636_153
  · exact nd_636_154
  · exact nd_636_155
  · exact nd_636_156
  · exact nd_636_157
  · exact nd_636_158
  · exact nd_636_159

theorem nj_636_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_8 nb_636_9
set_option maxHeartbeats 0 in
theorem nd_636_160 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 160 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_161 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 161 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_162 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 162 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_163 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 163 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_164 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 164 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_165 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 165 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_166 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 166 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_167 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 167 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_168 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 168 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_169 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 169 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_170 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 170 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_171 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 171 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_172 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 172 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_173 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 173 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_174 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 174 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_175 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 175 = true := by decide +kernel
theorem nb_636_10 : ∀ k, 160 ≤ k → k < 176 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_160
  · exact nd_636_161
  · exact nd_636_162
  · exact nd_636_163
  · exact nd_636_164
  · exact nd_636_165
  · exact nd_636_166
  · exact nd_636_167
  · exact nd_636_168
  · exact nd_636_169
  · exact nd_636_170
  · exact nd_636_171
  · exact nd_636_172
  · exact nd_636_173
  · exact nd_636_174
  · exact nd_636_175

theorem nj_636_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_9 nb_636_10
set_option maxHeartbeats 0 in
theorem nd_636_176 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 176 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_177 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 177 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_178 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 178 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_179 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 179 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_180 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 180 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_181 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 181 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_182 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 182 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_183 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 183 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_184 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 184 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_185 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 185 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_186 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 186 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_187 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 187 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_188 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 188 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_189 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 189 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_190 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 190 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_191 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 191 = true := by decide +kernel
theorem nb_636_11 : ∀ k, 176 ≤ k → k < 192 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_176
  · exact nd_636_177
  · exact nd_636_178
  · exact nd_636_179
  · exact nd_636_180
  · exact nd_636_181
  · exact nd_636_182
  · exact nd_636_183
  · exact nd_636_184
  · exact nd_636_185
  · exact nd_636_186
  · exact nd_636_187
  · exact nd_636_188
  · exact nd_636_189
  · exact nd_636_190
  · exact nd_636_191

theorem nj_636_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_10 nb_636_11
set_option maxHeartbeats 0 in
theorem nd_636_192 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 192 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_193 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 193 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_194 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 194 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_195 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 195 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_196 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 196 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_197 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 197 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_198 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 198 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_199 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 199 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_200 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 200 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_201 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 201 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_202 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 202 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_203 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 203 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_204 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 204 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_205 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 205 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_206 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 206 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_207 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 207 = true := by decide +kernel
theorem nb_636_12 : ∀ k, 192 ≤ k → k < 208 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_192
  · exact nd_636_193
  · exact nd_636_194
  · exact nd_636_195
  · exact nd_636_196
  · exact nd_636_197
  · exact nd_636_198
  · exact nd_636_199
  · exact nd_636_200
  · exact nd_636_201
  · exact nd_636_202
  · exact nd_636_203
  · exact nd_636_204
  · exact nd_636_205
  · exact nd_636_206
  · exact nd_636_207

theorem nj_636_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_11 nb_636_12
set_option maxHeartbeats 0 in
theorem nd_636_208 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 208 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_209 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 209 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_210 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 210 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_211 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 211 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_212 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 212 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_213 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 213 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_214 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 214 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_215 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 215 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_216 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 216 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_217 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 217 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_218 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 218 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_219 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 219 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_220 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 220 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_221 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 221 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_222 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 222 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_223 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 223 = true := by decide +kernel
theorem nb_636_13 : ∀ k, 208 ≤ k → k < 224 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_208
  · exact nd_636_209
  · exact nd_636_210
  · exact nd_636_211
  · exact nd_636_212
  · exact nd_636_213
  · exact nd_636_214
  · exact nd_636_215
  · exact nd_636_216
  · exact nd_636_217
  · exact nd_636_218
  · exact nd_636_219
  · exact nd_636_220
  · exact nd_636_221
  · exact nd_636_222
  · exact nd_636_223

theorem nj_636_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_12 nb_636_13
set_option maxHeartbeats 0 in
theorem nd_636_224 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 224 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_225 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 225 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_226 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 226 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_227 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 227 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_228 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 228 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_229 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 229 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_230 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 230 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_231 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 231 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_232 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 232 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_233 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 233 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_234 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 234 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_235 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 235 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_236 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 236 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_237 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 237 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_238 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 238 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_239 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 239 = true := by decide +kernel
theorem nb_636_14 : ∀ k, 224 ≤ k → k < 240 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_224
  · exact nd_636_225
  · exact nd_636_226
  · exact nd_636_227
  · exact nd_636_228
  · exact nd_636_229
  · exact nd_636_230
  · exact nd_636_231
  · exact nd_636_232
  · exact nd_636_233
  · exact nd_636_234
  · exact nd_636_235
  · exact nd_636_236
  · exact nd_636_237
  · exact nd_636_238
  · exact nd_636_239

theorem nj_636_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_13 nb_636_14
set_option maxHeartbeats 0 in
theorem nd_636_240 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 240 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_241 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 241 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_242 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 242 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_243 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 243 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_244 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 244 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_245 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 245 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_246 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 246 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_247 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 247 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_248 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 248 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_249 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 249 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_250 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 250 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_251 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 251 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_252 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 252 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_253 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 253 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_254 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 254 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_255 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 255 = true := by decide +kernel
theorem nb_636_15 : ∀ k, 240 ≤ k → k < 256 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_240
  · exact nd_636_241
  · exact nd_636_242
  · exact nd_636_243
  · exact nd_636_244
  · exact nd_636_245
  · exact nd_636_246
  · exact nd_636_247
  · exact nd_636_248
  · exact nd_636_249
  · exact nd_636_250
  · exact nd_636_251
  · exact nd_636_252
  · exact nd_636_253
  · exact nd_636_254
  · exact nd_636_255

theorem nj_636_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_14 nb_636_15
set_option maxHeartbeats 0 in
theorem nd_636_256 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 256 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_257 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 257 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_258 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 258 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_259 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 259 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_260 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 260 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_261 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 261 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_262 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 262 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_263 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 263 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_264 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 264 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_265 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 265 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_266 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 266 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_267 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 267 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_268 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 268 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_269 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 269 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_270 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 270 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_271 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 271 = true := by decide +kernel
theorem nb_636_16 : ∀ k, 256 ≤ k → k < 272 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_256
  · exact nd_636_257
  · exact nd_636_258
  · exact nd_636_259
  · exact nd_636_260
  · exact nd_636_261
  · exact nd_636_262
  · exact nd_636_263
  · exact nd_636_264
  · exact nd_636_265
  · exact nd_636_266
  · exact nd_636_267
  · exact nd_636_268
  · exact nd_636_269
  · exact nd_636_270
  · exact nd_636_271

theorem nj_636_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_15 nb_636_16
set_option maxHeartbeats 0 in
theorem nd_636_272 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 272 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_273 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 273 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_274 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 274 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_275 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 275 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_276 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 276 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_277 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 277 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_278 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 278 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_279 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 279 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_280 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 280 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_281 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 281 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_282 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 282 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_283 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 283 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_284 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 284 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_285 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 285 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_286 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 286 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_287 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 287 = true := by decide +kernel
theorem nb_636_17 : ∀ k, 272 ≤ k → k < 288 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_272
  · exact nd_636_273
  · exact nd_636_274
  · exact nd_636_275
  · exact nd_636_276
  · exact nd_636_277
  · exact nd_636_278
  · exact nd_636_279
  · exact nd_636_280
  · exact nd_636_281
  · exact nd_636_282
  · exact nd_636_283
  · exact nd_636_284
  · exact nd_636_285
  · exact nd_636_286
  · exact nd_636_287

theorem nj_636_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_16 nb_636_17
set_option maxHeartbeats 0 in
theorem nd_636_288 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 288 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_289 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 289 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_290 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 290 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_291 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 291 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_292 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 292 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_293 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 293 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_294 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 294 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_295 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 295 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_296 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 296 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_297 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 297 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_298 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 298 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_299 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 299 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_300 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 300 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_301 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 301 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_302 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 302 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_303 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 303 = true := by decide +kernel
theorem nb_636_18 : ∀ k, 288 ≤ k → k < 304 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_288
  · exact nd_636_289
  · exact nd_636_290
  · exact nd_636_291
  · exact nd_636_292
  · exact nd_636_293
  · exact nd_636_294
  · exact nd_636_295
  · exact nd_636_296
  · exact nd_636_297
  · exact nd_636_298
  · exact nd_636_299
  · exact nd_636_300
  · exact nd_636_301
  · exact nd_636_302
  · exact nd_636_303

theorem nj_636_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_17 nb_636_18
set_option maxHeartbeats 0 in
theorem nd_636_304 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 304 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_305 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 305 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_306 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 306 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_307 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 307 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_308 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 308 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_309 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 309 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_310 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 310 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_311 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 311 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_312 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 312 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_313 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 313 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_314 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 314 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_315 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 315 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_316 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 316 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_317 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 317 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_318 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 318 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_319 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 319 = true := by decide +kernel
theorem nb_636_19 : ∀ k, 304 ≤ k → k < 320 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_304
  · exact nd_636_305
  · exact nd_636_306
  · exact nd_636_307
  · exact nd_636_308
  · exact nd_636_309
  · exact nd_636_310
  · exact nd_636_311
  · exact nd_636_312
  · exact nd_636_313
  · exact nd_636_314
  · exact nd_636_315
  · exact nd_636_316
  · exact nd_636_317
  · exact nd_636_318
  · exact nd_636_319

theorem nj_636_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_18 nb_636_19
set_option maxHeartbeats 0 in
theorem nd_636_320 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 320 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_321 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 321 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_322 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 322 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_323 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 323 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_324 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 324 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_325 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 325 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_326 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 326 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_327 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 327 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_328 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 328 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_329 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 329 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_330 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 330 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_331 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 331 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_332 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 332 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_333 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 333 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_334 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 334 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_335 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 335 = true := by decide +kernel
theorem nb_636_20 : ∀ k, 320 ≤ k → k < 336 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_320
  · exact nd_636_321
  · exact nd_636_322
  · exact nd_636_323
  · exact nd_636_324
  · exact nd_636_325
  · exact nd_636_326
  · exact nd_636_327
  · exact nd_636_328
  · exact nd_636_329
  · exact nd_636_330
  · exact nd_636_331
  · exact nd_636_332
  · exact nd_636_333
  · exact nd_636_334
  · exact nd_636_335

theorem nj_636_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_19 nb_636_20
set_option maxHeartbeats 0 in
theorem nd_636_336 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 336 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_337 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 337 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_338 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 338 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_339 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 339 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_340 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 340 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_341 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 341 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_342 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 342 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_343 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 343 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_344 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 344 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_345 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 345 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_346 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 346 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_347 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 347 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_348 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 348 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_349 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 349 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_350 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 350 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_351 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 351 = true := by decide +kernel
theorem nb_636_21 : ∀ k, 336 ≤ k → k < 352 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_336
  · exact nd_636_337
  · exact nd_636_338
  · exact nd_636_339
  · exact nd_636_340
  · exact nd_636_341
  · exact nd_636_342
  · exact nd_636_343
  · exact nd_636_344
  · exact nd_636_345
  · exact nd_636_346
  · exact nd_636_347
  · exact nd_636_348
  · exact nd_636_349
  · exact nd_636_350
  · exact nd_636_351

theorem nj_636_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_20 nb_636_21
set_option maxHeartbeats 0 in
theorem nd_636_352 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 352 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_353 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 353 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_354 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 354 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_355 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 355 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_356 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 356 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_357 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 357 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_358 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 358 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_359 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 359 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_360 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 360 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_361 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 361 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_362 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 362 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_363 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 363 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_364 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 364 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_365 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 365 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_366 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 366 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_367 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 367 = true := by decide +kernel
theorem nb_636_22 : ∀ k, 352 ≤ k → k < 368 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_352
  · exact nd_636_353
  · exact nd_636_354
  · exact nd_636_355
  · exact nd_636_356
  · exact nd_636_357
  · exact nd_636_358
  · exact nd_636_359
  · exact nd_636_360
  · exact nd_636_361
  · exact nd_636_362
  · exact nd_636_363
  · exact nd_636_364
  · exact nd_636_365
  · exact nd_636_366
  · exact nd_636_367

theorem nj_636_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_21 nb_636_22
set_option maxHeartbeats 0 in
theorem nd_636_368 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 368 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_369 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 369 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_370 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 370 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_371 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 371 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_372 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 372 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_373 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 373 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_374 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 374 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_375 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 375 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_376 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 376 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_377 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 377 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_378 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 378 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_379 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 379 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_380 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 380 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_381 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 381 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_382 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 382 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_383 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 383 = true := by decide +kernel
theorem nb_636_23 : ∀ k, 368 ≤ k → k < 384 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_368
  · exact nd_636_369
  · exact nd_636_370
  · exact nd_636_371
  · exact nd_636_372
  · exact nd_636_373
  · exact nd_636_374
  · exact nd_636_375
  · exact nd_636_376
  · exact nd_636_377
  · exact nd_636_378
  · exact nd_636_379
  · exact nd_636_380
  · exact nd_636_381
  · exact nd_636_382
  · exact nd_636_383

theorem nj_636_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_22 nb_636_23
set_option maxHeartbeats 0 in
theorem nd_636_384 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 384 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_385 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 385 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_386 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 386 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_387 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 387 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_388 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 388 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_389 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 389 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_390 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 390 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_391 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 391 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_392 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 392 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_393 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 393 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_394 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 394 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_395 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 395 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_396 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 396 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_397 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 397 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_398 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 398 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_399 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 399 = true := by decide +kernel
theorem nb_636_24 : ∀ k, 384 ≤ k → k < 400 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_384
  · exact nd_636_385
  · exact nd_636_386
  · exact nd_636_387
  · exact nd_636_388
  · exact nd_636_389
  · exact nd_636_390
  · exact nd_636_391
  · exact nd_636_392
  · exact nd_636_393
  · exact nd_636_394
  · exact nd_636_395
  · exact nd_636_396
  · exact nd_636_397
  · exact nd_636_398
  · exact nd_636_399

theorem nj_636_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_23 nb_636_24
set_option maxHeartbeats 0 in
theorem nd_636_400 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 400 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_401 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 401 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_402 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 402 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_403 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 403 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_404 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 404 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_405 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 405 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_406 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 406 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_407 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 407 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_408 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 408 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_409 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 409 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_410 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 410 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_411 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 411 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_412 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 412 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_413 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 413 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_414 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 414 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_415 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 415 = true := by decide +kernel
theorem nb_636_25 : ∀ k, 400 ≤ k → k < 416 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_400
  · exact nd_636_401
  · exact nd_636_402
  · exact nd_636_403
  · exact nd_636_404
  · exact nd_636_405
  · exact nd_636_406
  · exact nd_636_407
  · exact nd_636_408
  · exact nd_636_409
  · exact nd_636_410
  · exact nd_636_411
  · exact nd_636_412
  · exact nd_636_413
  · exact nd_636_414
  · exact nd_636_415

theorem nj_636_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_24 nb_636_25
set_option maxHeartbeats 0 in
theorem nd_636_416 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 416 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_417 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 417 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_418 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 418 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_419 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 419 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_420 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 420 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_421 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 421 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_422 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 422 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_423 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 423 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_424 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 424 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_425 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 425 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_426 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 426 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_427 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 427 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_428 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 428 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_429 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 429 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_430 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 430 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_431 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 431 = true := by decide +kernel
theorem nb_636_26 : ∀ k, 416 ≤ k → k < 432 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_416
  · exact nd_636_417
  · exact nd_636_418
  · exact nd_636_419
  · exact nd_636_420
  · exact nd_636_421
  · exact nd_636_422
  · exact nd_636_423
  · exact nd_636_424
  · exact nd_636_425
  · exact nd_636_426
  · exact nd_636_427
  · exact nd_636_428
  · exact nd_636_429
  · exact nd_636_430
  · exact nd_636_431

theorem nj_636_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_25 nb_636_26
set_option maxHeartbeats 0 in
theorem nd_636_432 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 432 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_433 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 433 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_434 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 434 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_435 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 435 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_436 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 436 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_437 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 437 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_438 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 438 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_439 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 439 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_440 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 440 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_441 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 441 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_442 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 442 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_443 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 443 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_444 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 444 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_445 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 445 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_446 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 446 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_447 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 447 = true := by decide +kernel
theorem nb_636_27 : ∀ k, 432 ≤ k → k < 448 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_432
  · exact nd_636_433
  · exact nd_636_434
  · exact nd_636_435
  · exact nd_636_436
  · exact nd_636_437
  · exact nd_636_438
  · exact nd_636_439
  · exact nd_636_440
  · exact nd_636_441
  · exact nd_636_442
  · exact nd_636_443
  · exact nd_636_444
  · exact nd_636_445
  · exact nd_636_446
  · exact nd_636_447

theorem nj_636_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_26 nb_636_27
set_option maxHeartbeats 0 in
theorem nd_636_448 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 448 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_449 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 449 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_450 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 450 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_451 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 451 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_452 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 452 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_453 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 453 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_454 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 454 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_455 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 455 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_456 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 456 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_457 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 457 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_458 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 458 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_459 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 459 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_460 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 460 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_461 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 461 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_462 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 462 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_463 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 463 = true := by decide +kernel
theorem nb_636_28 : ∀ k, 448 ≤ k → k < 464 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_448
  · exact nd_636_449
  · exact nd_636_450
  · exact nd_636_451
  · exact nd_636_452
  · exact nd_636_453
  · exact nd_636_454
  · exact nd_636_455
  · exact nd_636_456
  · exact nd_636_457
  · exact nd_636_458
  · exact nd_636_459
  · exact nd_636_460
  · exact nd_636_461
  · exact nd_636_462
  · exact nd_636_463

theorem nj_636_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_27 nb_636_28
set_option maxHeartbeats 0 in
theorem nd_636_464 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 464 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_465 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 465 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_466 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 466 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_467 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 467 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_468 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 468 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_469 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 469 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_470 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 470 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_471 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 471 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_472 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 472 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_473 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 473 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_474 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 474 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_475 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 475 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_476 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 476 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_477 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 477 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_478 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 478 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nd_636_479 : (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) 479 = true := by decide +kernel
theorem nb_636_29 : ∀ k, 464 ≤ k → k < 480 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := by
  intro k hlo hhi
  interval_cases k
  · exact nd_636_464
  · exact nd_636_465
  · exact nd_636_466
  · exact nd_636_467
  · exact nd_636_468
  · exact nd_636_469
  · exact nd_636_470
  · exact nd_636_471
  · exact nd_636_472
  · exact nd_636_473
  · exact nd_636_474
  · exact nd_636_475
  · exact nd_636_476
  · exact nd_636_477
  · exact nd_636_478
  · exact nd_636_479

theorem nj_636_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := block_join nj_636_28 nb_636_29
theorem nc_636 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_636 g_636 bds_636 480 cachedTrace_636 l_636) k = true := nj_636_29
theorem lb_636 : LowerBin m_636 s_636 g_636 10 :=
  lowerDagF (forest := f_636) (links := l_636) (count := 480) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_636 sub_636 gl_636
    (by simpa only [cachedTrace_eq_636] using rc_636)
    (by simpa only [cachedTrace_eq_636] using nc_636)

def m_637 : Nat := 0xffffffffffffffffffffffffffffffff
def s_637 : List Nat := [0x55555555555555555555555555555555, 0x33333333333333333333333333333333, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f, 0xff00ff00ff00ff00ff00ff00ff00ff, 0xffff0000ffff0000ffff0000ffff, 0xffffffff00000000ffffffff, 0xffffffffffffffff]
def g_637 : Nat := 0x30f03ff7fffffffffffffffffff
def bds_637 : List (Nat × List Nat × Nat × Nat) := [(m_636, s_636, 10, g_636)]
theorem kn_637 : KnownBin bds_637 := by
  intro b hb; simp only [bds_637, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_636

theorem sub_637 : ∀ b ∈ bds_637, m_637 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_637, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_637 : ∀ b ∈ bds_637, canon b.1 g_637 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_637, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def forestCodes_637 (_ : Nat) : Nat := 0
def f_637 (j : Nat) : Nat × Nat := forceW (forestCodes_637 j) (fun code => (Nat.shiftRight code 1, Nat.land code (Nat.sub (Nat.shiftLeft 1 1) 1)))
def linkIndex_637_leaf_0 (j : Nat) : Nat := unpackF 0x0 1 (Nat.sub j 0)
def linkIndex_637 (j : Nat) : Nat := forceW j (fun q => linkIndex_637_leaf_0 q)
def linkData_637 (_ : Nat) : Nat := 0
def l_637 (pa tok : Nat) : Option Nat := forceW pa (fun p => forceW tok (fun t => unpackLinkReadersF linkIndex_637 linkData_637 1 1 1 p t))
set_option maxHeartbeats 0 in
theorem rc_637 : dagCheckRootsF m_637 g_637 bds_637 (dagRefF 0 (dagTraceF m_637 s_637 10 f_637) l_637 0) s_637 10 = true := by decide +kernel
theorem nc_637 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_637 g_637 bds_637 0 (dagTraceF m_637 s_637 10 f_637) l_637) k = true := by omega
theorem lb_637 : LowerBin m_637 s_637 g_637 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_637 sub_637 gl_637 rc_637 nc_637

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_637

def wg : List Gate := [⟨.or, [2, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [6, 16]⟩]
def witness : Circuit := ⟨wg, 17⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_112718__k11
theorem PEqualNP.Outside.V_meta_112718__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304884049879218022698726543327232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_112718__k11.witness, PEqualNP.Outside.V_meta_112718__k11.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_112718__k11.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_112718__k11.size_from_lowerBin_plain PEqualNP.Outside.V_meta_112718__k11.targetTable 11 PEqualNP.Outside.V_meta_112718__k11.root_lb
