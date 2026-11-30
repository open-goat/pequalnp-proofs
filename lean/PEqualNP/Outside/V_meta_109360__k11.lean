import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109360__k11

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


def targetTable : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0000000, 0xcc000000, 0xfcccf080])
set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40004000, 0x40004000, 0x40004000, 0x40004000])
def m_361 : Nat := packedNum_0
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4000, 0x4000, 0x4000, 0x4000])
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40004000, 0x0, 0x40004000])
def s_361 : List Nat := [packedNum_1, packedNum_2, 0x4000400040004000]
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40004000, 0x4000, 0x4000])
def g_361 : Nat := packedNum_3
def bds_361 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_361 : KnownBin bds_361 := by intro b hb; simp [bds_361] at hb
theorem sub_361 : ∀ b ∈ bds_361, m_361 &&& b.1 = b.1 := by intro b hb; simp [bds_361] at hb
theorem gl_361 : ∀ b ∈ bds_361, canon b.1 g_361 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_361] at hb
set_option maxRecDepth 10000 in
def f_361 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_361 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_361 : dagCheckRootsF m_361 g_361 bds_361 (dagRefF 1 (dagTraceF m_361 s_361 3 f_361) l_361 0) s_361 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_361_0 : treeBlockF 0 1 (dagCheckNodeF m_361 g_361 bds_361 1 (dagTraceF m_361 s_361 3 f_361) l_361) = true := by decide +kernel
theorem nc_361 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_361 g_361 bds_361 1 (dagTraceF m_361 s_361 3 f_361) l_361) k = true := fun _ h1 h2 => treeBlockF_at nb_361_0 h1 h2
theorem lb_361 : LowerBin m_361 s_361 g_361 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_361 sub_361 gl_361 rc_361 nc_361

set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40400000, 0x40400000, 0x40400000, 0x40400000])
def m_362 : Nat := packedNum_4
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400000, 0x400000, 0x400000, 0x400000])
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40400000, 0x0, 0x40400000])
def s_362 : List Nat := [packedNum_5, packedNum_6, 0x4040000040400000]
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40400000, 0x400000, 0x400000])
def g_362 : Nat := packedNum_7
def bds_362 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_362 : KnownBin bds_362 := by intro b hb; simp [bds_362] at hb
theorem sub_362 : ∀ b ∈ bds_362, m_362 &&& b.1 = b.1 := by intro b hb; simp [bds_362] at hb
theorem gl_362 : ∀ b ∈ bds_362, canon b.1 g_362 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_362] at hb
set_option maxRecDepth 10000 in
def f_362 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_362 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_362 : dagCheckRootsF m_362 g_362 bds_362 (dagRefF 1 (dagTraceF m_362 s_362 3 f_362) l_362 0) s_362 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_362_0 : treeBlockF 0 1 (dagCheckNodeF m_362 g_362 bds_362 1 (dagTraceF m_362 s_362 3 f_362) l_362) = true := by decide +kernel
theorem nc_362 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_362 g_362 bds_362 1 (dagTraceF m_362 s_362 3 f_362) l_362) k = true := fun _ h1 h2 => treeBlockF_at nb_362_0 h1 h2
theorem lb_362 : LowerBin m_362 s_362 g_362 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_362 sub_362 gl_362 rc_362 nc_362

set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x40404040, 0x0, 0x40404040])
def m_363 : Nat := packedNum_8
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x400040, 0x0, 0x400040])
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040, 0x0, 0x4040])
def s_363 : List Nat := [packedNum_9, packedNum_10, 0x4040404000000000]
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x404040, 0x0, 0x40])
def g_363 : Nat := packedNum_11
def bds_363 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_363 : KnownBin bds_363 := by intro b hb; simp [bds_363] at hb
theorem sub_363 : ∀ b ∈ bds_363, m_363 &&& b.1 = b.1 := by intro b hb; simp [bds_363] at hb
theorem gl_363 : ∀ b ∈ bds_363, canon b.1 g_363 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_363] at hb
set_option maxRecDepth 10000 in
def f_363 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_363 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_363 : dagCheckRootsF m_363 g_363 bds_363 (dagRefF 1 (dagTraceF m_363 s_363 3 f_363) l_363 0) s_363 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_363_0 : treeBlockF 0 1 (dagCheckNodeF m_363 g_363 bds_363 1 (dagTraceF m_363 s_363 3 f_363) l_363) = true := by decide +kernel
theorem nc_363 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_363 g_363 bds_363 1 (dagTraceF m_363 s_363 3 f_363) l_363) k = true := fun _ h1 h2 => treeBlockF_at nb_363_0 h1 h2
theorem lb_363 : LowerBin m_363 s_363 g_363 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_363 sub_363 gl_363 rc_363 nc_363

set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x40404040, 0x40404040])
def m_364 : Nat := packedNum_12
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x400040, 0x400040])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x4040, 0x4040])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x40404040])
def s_364 : List Nat := [packedNum_13, packedNum_14, packedNum_15]
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x404040, 0x40])
def g_364 : Nat := packedNum_16
def bds_364 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_364 : KnownBin bds_364 := by intro b hb; simp [bds_364] at hb
theorem sub_364 : ∀ b ∈ bds_364, m_364 &&& b.1 = b.1 := by intro b hb; simp [bds_364] at hb
theorem gl_364 : ∀ b ∈ bds_364, canon b.1 g_364 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_364] at hb
set_option maxRecDepth 10000 in
def f_364 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_364 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_364 : dagCheckRootsF m_364 g_364 bds_364 (dagRefF 1 (dagTraceF m_364 s_364 3 f_364) l_364 0) s_364 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_364_0 : treeBlockF 0 1 (dagCheckNodeF m_364 g_364 bds_364 1 (dagTraceF m_364 s_364 3 f_364) l_364) = true := by decide +kernel
theorem nc_364 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_364 g_364 bds_364 1 (dagTraceF m_364 s_364 3 f_364) l_364) k = true := fun _ h1 h2 => treeBlockF_at nb_364_0 h1 h2
theorem lb_364 : LowerBin m_364 s_364 g_364 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_364 sub_364 gl_364 rc_364 nc_364

set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44004400, 0x0, 0x44004400])
def m_366 : Nat := packedNum_17
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4000400, 0x0, 0x4000400])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4400, 0x0, 0x4400])
def s_366 : List Nat := [packedNum_18, packedNum_19, 0x4400440000000000]
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4004400, 0x0, 0x400])
def g_366 : Nat := packedNum_20
def bds_366 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_366 : KnownBin bds_366 := by intro b hb; simp [bds_366] at hb
theorem sub_366 : ∀ b ∈ bds_366, m_366 &&& b.1 = b.1 := by intro b hb; simp [bds_366] at hb
theorem gl_366 : ∀ b ∈ bds_366, canon b.1 g_366 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_366] at hb
set_option maxRecDepth 10000 in
def f_366 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_366 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_366 : dagCheckRootsF m_366 g_366 bds_366 (dagRefF 1 (dagTraceF m_366 s_366 3 f_366) l_366 0) s_366 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_366_0 : treeBlockF 0 1 (dagCheckNodeF m_366 g_366 bds_366 1 (dagTraceF m_366 s_366 3 f_366) l_366) = true := by decide +kernel
theorem nc_366 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_366 g_366 bds_366 1 (dagTraceF m_366 s_366 3 f_366) l_366) k = true := fun _ h1 h2 => treeBlockF_at nb_366_0 h1 h2
theorem lb_366 : LowerBin m_366 s_366 g_366 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_366 sub_366 gl_366 rc_366 nc_366

set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50500000, 0x50500000])
def m_375 : Nat := packedNum_21
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10100000, 0x10100000])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x500000, 0x500000])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50500000])
def s_375 : List Nat := [packedNum_22, packedNum_23, packedNum_24]
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10500000, 0x100000])
def g_375 : Nat := packedNum_25
def bds_375 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_375 : KnownBin bds_375 := by intro b hb; simp [bds_375] at hb
theorem sub_375 : ∀ b ∈ bds_375, m_375 &&& b.1 = b.1 := by intro b hb; simp [bds_375] at hb
theorem gl_375 : ∀ b ∈ bds_375, canon b.1 g_375 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_375] at hb
set_option maxRecDepth 10000 in
def f_375 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_375 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_375 : dagCheckRootsF m_375 g_375 bds_375 (dagRefF 1 (dagTraceF m_375 s_375 3 f_375) l_375 0) s_375 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_375_0 : treeBlockF 0 1 (dagCheckNodeF m_375 g_375 bds_375 1 (dagTraceF m_375 s_375 3 f_375) l_375) = true := by decide +kernel
theorem nc_375 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_375 g_375 bds_375 1 (dagTraceF m_375 s_375 3 f_375) l_375) k = true := fun _ h1 h2 => treeBlockF_at nb_375_0 h1 h2
theorem lb_375 : LowerBin m_375 s_375 g_375 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_375 sub_375 gl_375 rc_375 nc_375

set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80008000, 0x80008000, 0x80008000, 0x80008000])
def m_381 : Nat := packedNum_26
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8000, 0x8000, 0x8000, 0x8000])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80008000, 0x0, 0x80008000])
def s_381 : List Nat := [packedNum_27, packedNum_28, 0x8000800080008000]
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80008000, 0x8000, 0x8000])
def g_381 : Nat := packedNum_29
def bds_381 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_381 : KnownBin bds_381 := by intro b hb; simp [bds_381] at hb
theorem sub_381 : ∀ b ∈ bds_381, m_381 &&& b.1 = b.1 := by intro b hb; simp [bds_381] at hb
theorem gl_381 : ∀ b ∈ bds_381, canon b.1 g_381 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_381] at hb
set_option maxRecDepth 10000 in
def f_381 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_381 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_381 : dagCheckRootsF m_381 g_381 bds_381 (dagRefF 1 (dagTraceF m_381 s_381 3 f_381) l_381 0) s_381 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_381_0 : treeBlockF 0 1 (dagCheckNodeF m_381 g_381 bds_381 1 (dagTraceF m_381 s_381 3 f_381) l_381) = true := by decide +kernel
theorem nc_381 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_381 g_381 bds_381 1 (dagTraceF m_381 s_381 3 f_381) l_381) k = true := fun _ h1 h2 => treeBlockF_at nb_381_0 h1 h2
theorem lb_381 : LowerBin m_381 s_381 g_381 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_381 sub_381 gl_381 rc_381 nc_381

set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80800000, 0x80800000, 0x80800000, 0x80800000])
def m_382 : Nat := packedNum_30
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x800000, 0x800000, 0x800000, 0x800000])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80800000, 0x0, 0x80800000])
def s_382 : List Nat := [packedNum_31, packedNum_32, 0x8080000080800000]
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80800000, 0x800000, 0x800000])
def g_382 : Nat := packedNum_33
def bds_382 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_382 : KnownBin bds_382 := by intro b hb; simp [bds_382] at hb
theorem sub_382 : ∀ b ∈ bds_382, m_382 &&& b.1 = b.1 := by intro b hb; simp [bds_382] at hb
theorem gl_382 : ∀ b ∈ bds_382, canon b.1 g_382 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_382] at hb
set_option maxRecDepth 10000 in
def f_382 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_382 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_382 : dagCheckRootsF m_382 g_382 bds_382 (dagRefF 1 (dagTraceF m_382 s_382 3 f_382) l_382 0) s_382 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_382_0 : treeBlockF 0 1 (dagCheckNodeF m_382 g_382 bds_382 1 (dagTraceF m_382 s_382 3 f_382) l_382) = true := by decide +kernel
theorem nc_382 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_382 g_382 bds_382 1 (dagTraceF m_382 s_382 3 f_382) l_382) k = true := fun _ h1 h2 => treeBlockF_at nb_382_0 h1 h2
theorem lb_382 : LowerBin m_382 s_382 g_382 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_382 sub_382 gl_382 rc_382 nc_382

set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x88008800, 0x0, 0x88008800])
def m_386 : Nat := packedNum_34
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x8000800, 0x0, 0x8000800])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x8800, 0x0, 0x8800])
def s_386 : List Nat := [packedNum_35, packedNum_36, 0x8800880000000000]
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x8008800, 0x0, 0x800])
def g_386 : Nat := packedNum_37
def bds_386 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_386 : KnownBin bds_386 := by intro b hb; simp [bds_386] at hb
theorem sub_386 : ∀ b ∈ bds_386, m_386 &&& b.1 = b.1 := by intro b hb; simp [bds_386] at hb
theorem gl_386 : ∀ b ∈ bds_386, canon b.1 g_386 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_386] at hb
set_option maxRecDepth 10000 in
def f_386 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_386 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_386 : dagCheckRootsF m_386 g_386 bds_386 (dagRefF 1 (dagTraceF m_386 s_386 3 f_386) l_386 0) s_386 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_0 : treeBlockF 0 1 (dagCheckNodeF m_386 g_386 bds_386 1 (dagTraceF m_386 s_386 3 f_386) l_386) = true := by decide +kernel
theorem nc_386 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_386 g_386 bds_386 1 (dagTraceF m_386 s_386 3 f_386) l_386) k = true := fun _ h1 h2 => treeBlockF_at nb_386_0 h1 h2
theorem lb_386 : LowerBin m_386 s_386 g_386 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_386 sub_386 gl_386 rc_386 nc_386

set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a00000, 0xa0a00000])
def m_395 : Nat := packedNum_38
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x20200000, 0x20200000])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa00000, 0xa00000])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a00000])
def s_395 : List Nat := [packedNum_39, packedNum_40, packedNum_41]
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x20a00000, 0x200000])
def g_395 : Nat := packedNum_42
def bds_395 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_395 : KnownBin bds_395 := by intro b hb; simp [bds_395] at hb
theorem sub_395 : ∀ b ∈ bds_395, m_395 &&& b.1 = b.1 := by intro b hb; simp [bds_395] at hb
theorem gl_395 : ∀ b ∈ bds_395, canon b.1 g_395 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_395] at hb
set_option maxRecDepth 10000 in
def f_395 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_395 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_395 : dagCheckRootsF m_395 g_395 bds_395 (dagRefF 1 (dagTraceF m_395 s_395 3 f_395) l_395 0) s_395 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_0 : treeBlockF 0 1 (dagCheckNodeF m_395 g_395 bds_395 1 (dagTraceF m_395 s_395 3 f_395) l_395) = true := by decide +kernel
theorem nc_395 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_395 g_395 bds_395 1 (dagTraceF m_395 s_395 3 f_395) l_395) k = true := fun _ h1 h2 => treeBlockF_at nb_395_0 h1 h2
theorem lb_395 : LowerBin m_395 s_395 g_395 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_395 sub_395 gl_395 rc_395 nc_395

set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x40404040, 0x40404040, 0x40404040])
def m_561 : Nat := packedNum_43
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400040, 0x400040, 0x400040, 0x400040])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040, 0x4040, 0x4040, 0x4040])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x0, 0x40404040])
def s_561 : List Nat := [packedNum_44, packedNum_45, packedNum_46, 0x4040404040404040]
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x404040, 0x404040, 0x40])
def g_561 : Nat := packedNum_47
def bds_561 : List (Nat × List Nat × Nat × Nat) := [(m_361, s_361, 4, g_361), (m_362, s_362, 4, g_362), (m_363, s_363, 4, g_363), (m_364, s_364, 4, g_364)]
theorem kn_561 : KnownBin bds_561 := by
  intro b hb; simp only [bds_561, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_361
  · exact lb_362
  · exact lb_363
  · exact lb_364

theorem sub_561 : ∀ b ∈ bds_561, m_561 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_561, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_561 : ∀ b ∈ bds_561, canon b.1 g_561 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_561, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x417000f, 0xc240836, 0x14340846, 0x9460936, 0x27480a36, 0xa460a3a, 0xa4a324c, 0x3c460427, 0x3d254134, 0x3e463d3d, 0x554c3f46, 0x4373f4a, 0x614d6135, 0x624d6235, 0x743d0527, 0x7d347546, 0x77467646, 0x774a884c, 0x944d0537, 0x964d9635, 0xa44d0637, 0xa54d])
set_option maxRecDepth 10000 in
def f_561 : Nat → Nat × Nat := unpackForestF packedNum_48 6 10
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e00b001, 0x809001e2, 0x21222440, 0x80500989, 0x40a81412, 0x1d12b05, 0x13e0784f, 0x841009f, 0x148a1842, 0x2b0542a8, 0x662cc15c, 0xd45a0b40, 0xb43606c0, 0xf07c2f81, 0xe11c1fc3, 0x8])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x417000f, 0x5c373827, 0x91377127, 0x836a237, 0x19361046, 0x22361d46, 0x2e462a3a, 0xc24364a, 0xc241434, 0x27481434, 0x816324c, 0x45253c46, 0x493d2135, 0x53464e46, 0x41345b4a, 0x40340c14, 0x1016554c, 0x61353c26, 0x654d2d45, 0x52456a35, 0x14146e4d, 0x18154024, 0x20354425, 0x7946743d, 0x87468246, 0x7d348f4a, 0x884c7d34, 0x60351c15, 0x944d2c45, 0x9a357926, 0x9e4d8645, 0x4c257d24, 0x50456835, 0x8125a44d, 0x85459935, 0xa94d])
set_option maxRecDepth 10000 in
def l_561 : Nat → Nat → Option Nat := unpackLinksF packedNum_49 packedNum_50 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_561 : dagCheckRootsF m_561 g_561 bds_561 (dagRefF 43 (dagTraceF m_561 s_561 6 f_561) l_561 0) s_561 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_561_0 : treeBlockF 0 16 (dagCheckNodeF m_561 g_561 bds_561 43 (dagTraceF m_561 s_561 6 f_561) l_561) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_561_1 : treeBlockF 16 32 (dagCheckNodeF m_561 g_561 bds_561 43 (dagTraceF m_561 s_561 6 f_561) l_561) = true := by decide +kernel
theorem nj_561_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_561 g_561 bds_561 43 (dagTraceF m_561 s_561 6 f_561) l_561) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_561_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_561_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_561_2 : treeBlockF 32 43 (dagCheckNodeF m_561 g_561 bds_561 43 (dagTraceF m_561 s_561 6 f_561) l_561) = true := by decide +kernel
theorem nj_561_2 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_561 g_561 bds_561 43 (dagTraceF m_561 s_561 6 f_561) l_561) k = true := block_join nj_561_1 (fun _ h1 h2 => treeBlockF_at nb_561_2 h1 h2)
theorem nc_561 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_561 g_561 bds_561 43 (dagTraceF m_561 s_561 6 f_561) l_561) k = true := nj_561_2
theorem lb_561 : LowerBin m_561 s_561 g_561 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_561 sub_561 gl_561 rc_561 nc_561

set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x44004400, 0x44004400, 0x44004400])
def m_562 : Nat := packedNum_51
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4000400, 0x4000400, 0x4000400, 0x4000400])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4400, 0x4400, 0x4400, 0x4400])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x0, 0x44004400])
def s_562 : List Nat := [packedNum_52, packedNum_53, packedNum_54, 0x4400440044004400]
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x4004400, 0x4400, 0x400])
def g_562 : Nat := packedNum_55
def bds_562 : List (Nat × List Nat × Nat × Nat) := [(m_361, s_361, 4, g_361)]
theorem kn_562 : KnownBin bds_562 := by
  intro b hb; simp only [bds_562, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_361

theorem sub_562 : ∀ b ∈ bds_562, m_562 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_562, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_562 : ∀ b ∈ bds_562, canon b.1 g_562 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_562, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_562 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_562 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_562 : dagCheckRootsF m_562 g_562 bds_562 (dagRefF 0 (dagTraceF m_562 s_562 4 f_562) l_562 0) s_562 4 = true := by decide +kernel
theorem nc_562 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_562 g_562 bds_562 0 (dagTraceF m_562 s_562 4 f_562) l_562) k = true := by omega
theorem lb_562 : LowerBin m_562 s_562 g_562 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_562 sub_562 gl_562 rc_562 nc_562

set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44440000, 0x44440000, 0x44440000, 0x44440000])
def m_563 : Nat := packedNum_56
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040000, 0x4040000, 0x4040000, 0x4040000])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440000, 0x440000, 0x440000, 0x440000])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44440000, 0x0, 0x44440000])
def s_563 : List Nat := [packedNum_57, packedNum_58, packedNum_59, 0x4444000044440000]
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44440000, 0x4440000, 0x440000])
def g_563 : Nat := packedNum_60
def bds_563 : List (Nat × List Nat × Nat × Nat) := [(m_362, s_362, 4, g_362)]
theorem kn_563 : KnownBin bds_563 := by
  intro b hb; simp only [bds_563, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_362

theorem sub_563 : ∀ b ∈ bds_563, m_563 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_563, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_563 : ∀ b ∈ bds_563, canon b.1 g_563 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_563, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_563 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_563 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_563 : dagCheckRootsF m_563 g_563 bds_563 (dagRefF 0 (dagTraceF m_563 s_563 4 f_563) l_563 0) s_563 4 = true := by decide +kernel
theorem nc_563 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_563 g_563 bds_563 0 (dagTraceF m_563 s_563 4 f_563) l_563) k = true := by omega
theorem lb_563 : LowerBin m_563 s_563 g_563 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_563 sub_563 gl_563 rc_563 nc_563

set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444, 0x0, 0x44444444])
def m_564 : Nat := packedNum_61
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040404, 0x0, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x440044, 0x0, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4444, 0x0, 0x4444])
def s_564 : List Nat := [packedNum_62, packedNum_63, packedNum_64, 0x4444444400000000]
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4444444, 0x0, 0x444])
def g_564 : Nat := packedNum_65
def bds_564 : List (Nat × List Nat × Nat × Nat) := [(m_363, s_363, 4, g_363)]
theorem kn_564 : KnownBin bds_564 := by
  intro b hb; simp only [bds_564, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_363

theorem sub_564 : ∀ b ∈ bds_564, m_564 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_564, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_564 : ∀ b ∈ bds_564, canon b.1 g_564 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_564, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_564 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_564 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_564 : dagCheckRootsF m_564 g_564 bds_564 (dagRefF 0 (dagTraceF m_564 s_564 4 f_564) l_564 0) s_564 4 = true := by decide +kernel
theorem nc_564 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_564 g_564 bds_564 0 (dagTraceF m_564 s_564 4 f_564) l_564) k = true := by omega
theorem lb_564 : LowerBin m_564 s_564 g_564 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_564 sub_564 gl_564 rc_564 nc_564

set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x44444444, 0x44444444])
def m_565 : Nat := packedNum_66
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x44444444])
def s_565 : List Nat := [packedNum_67, packedNum_68, packedNum_69, packedNum_70]
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x444444, 0x444])
def g_565 : Nat := packedNum_71
def bds_565 : List (Nat × List Nat × Nat × Nat) := [(m_364, s_364, 4, g_364)]
theorem kn_565 : KnownBin bds_565 := by
  intro b hb; simp only [bds_565, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_364

theorem sub_565 : ∀ b ∈ bds_565, m_565 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_565, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_565 : ∀ b ∈ bds_565, canon b.1 g_565 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_565, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_565 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_565 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_565 : dagCheckRootsF m_565 g_565 bds_565 (dagRefF 0 (dagTraceF m_565 s_565 4 f_565) l_565 0) s_565 4 = true := by decide +kernel
theorem nc_565 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_565 g_565 bds_565 0 (dagTraceF m_565 s_565 4 f_565) l_565) k = true := by omega
theorem lb_565 : LowerBin m_565 s_565 g_565 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_565 sub_565 gl_565 rc_565 nc_565

set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000, 0x50005000, 0x50005000])
def m_566 : Nat := packedNum_72
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10001000, 0x10001000, 0x10001000, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000, 0x5000, 0x5000, 0x5000])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x0, 0x50005000])
def s_566 : List Nat := [packedNum_73, packedNum_74, packedNum_75, 0x5000500050005000]
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x5000, 0x10005000])
def g_566 : Nat := packedNum_76
def bds_566 : List (Nat × List Nat × Nat × Nat) := [(m_361, s_361, 4, g_361)]
theorem kn_566 : KnownBin bds_566 := by
  intro b hb; simp only [bds_566, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_361

theorem sub_566 : ∀ b ∈ bds_566, m_566 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_566, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_566 : ∀ b ∈ bds_566, canon b.1 g_566 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_566, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_566 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_566 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_566 : dagCheckRootsF m_566 g_566 bds_566 (dagRefF 0 (dagTraceF m_566 s_566 4 f_566) l_566 0) s_566 4 = true := by decide +kernel
theorem nc_566 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_566 g_566 bds_566 0 (dagTraceF m_566 s_566 4 f_566) l_566) k = true := by omega
theorem lb_566 : LowerBin m_566 s_566 g_566 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_566 sub_566 gl_566 rc_566 nc_566

set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x50500000, 0x50500000, 0x50500000])
def m_567 : Nat := packedNum_77
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10100000, 0x10100000, 0x10100000, 0x10100000])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500000, 0x500000, 0x500000, 0x500000])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x0, 0x50500000])
def s_567 : List Nat := [packedNum_78, packedNum_79, packedNum_80, 0x5050000050500000]
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x500000, 0x10500000, 0x100000])
def g_567 : Nat := packedNum_81
def bds_567 : List (Nat × List Nat × Nat × Nat) := [(m_362, s_362, 4, g_362)]
theorem kn_567 : KnownBin bds_567 := by
  intro b hb; simp only [bds_567, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_362

theorem sub_567 : ∀ b ∈ bds_567, m_567 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_567, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_567 : ∀ b ∈ bds_567, canon b.1 g_567 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_567, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_567 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_567 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_567 : dagCheckRootsF m_567 g_567 bds_567 (dagRefF 0 (dagTraceF m_567 s_567 4 f_567) l_567 0) s_567 4 = true := by decide +kernel
theorem nc_567 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_567 g_567 bds_567 0 (dagTraceF m_567 s_567 4 f_567) l_567) k = true := by omega
theorem lb_567 : LowerBin m_567 s_567 g_567 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_567 sub_567 gl_567 rc_567 nc_567

set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50505050, 0x0, 0x50505050])
def m_568 : Nat := packedNum_82
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10101010, 0x0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x500050, 0x0, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050, 0x0, 0x5050])
def s_568 : List Nat := [packedNum_83, packedNum_84, packedNum_85, 0x5050505000000000]
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x505050, 0x0, 0x100050])
def g_568 : Nat := packedNum_86
def bds_568 : List (Nat × List Nat × Nat × Nat) := [(m_363, s_363, 4, g_363)]
theorem kn_568 : KnownBin bds_568 := by
  intro b hb; simp only [bds_568, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_363

theorem sub_568 : ∀ b ∈ bds_568, m_568 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_568, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_568 : ∀ b ∈ bds_568, canon b.1 g_568 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_568, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_568 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_568 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_568 : dagCheckRootsF m_568 g_568 bds_568 (dagRefF 0 (dagTraceF m_568 s_568 4 f_568) l_568 0) s_568 4 = true := by decide +kernel
theorem nc_568 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_568 g_568 bds_568 0 (dagTraceF m_568 s_568 4 f_568) l_568) k = true := by omega
theorem lb_568 : LowerBin m_568 s_568 g_568 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_568 sub_568 gl_568 rc_568 nc_568

set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50505050, 0x50505050])
def m_569 : Nat := packedNum_87
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50505050])
def s_569 : List Nat := [packedNum_88, packedNum_89, packedNum_90, packedNum_91]
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10505050, 0x100050])
def g_569 : Nat := packedNum_92
def bds_569 : List (Nat × List Nat × Nat × Nat) := [(m_364, s_364, 4, g_364)]
theorem kn_569 : KnownBin bds_569 := by
  intro b hb; simp only [bds_569, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_364

theorem sub_569 : ∀ b ∈ bds_569, m_569 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_569, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_569 : ∀ b ∈ bds_569, canon b.1 g_569 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_569, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_569 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_569 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_569 : dagCheckRootsF m_569 g_569 bds_569 (dagRefF 0 (dagTraceF m_569 s_569 4 f_569) l_569 0) s_569 4 = true := by decide +kernel
theorem nc_569 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_569 g_569 bds_569 0 (dagTraceF m_569 s_569 4 f_569) l_569) k = true := by omega
theorem lb_569 : LowerBin m_569 s_569 g_569 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_569 sub_569 gl_569 rc_569 nc_569

set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500, 0x0, 0x55005500])
def m_571 : Nat := packedNum_93
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11001100, 0x0, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5000500, 0x0, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5500, 0x0, 0x5500])
def s_571 : List Nat := [packedNum_94, packedNum_95, packedNum_96, 0x5500550000000000]
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5005500, 0x0, 0x1000500])
def g_571 : Nat := packedNum_97
def bds_571 : List (Nat × List Nat × Nat × Nat) := [(m_366, s_366, 4, g_366)]
theorem kn_571 : KnownBin bds_571 := by
  intro b hb; simp only [bds_571, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_366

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
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55550000, 0x55550000])
def m_574 : Nat := packedNum_98
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55550000])
def s_574 : List Nat := [packedNum_99, packedNum_100, packedNum_101, packedNum_102]
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11550000, 0x1110000])
def g_574 : Nat := packedNum_103
def bds_574 : List (Nat × List Nat × Nat × Nat) := [(m_375, s_375, 4, g_375)]
theorem kn_574 : KnownBin bds_574 := by
  intro b hb; simp only [bds_574, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_375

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
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80808080, 0x80808080, 0x80808080, 0x80808080])
def m_576 : Nat := packedNum_104
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x800080, 0x800080, 0x800080, 0x800080])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080, 0x8080, 0x8080, 0x8080])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80808080, 0x0, 0x80808080])
def s_576 : List Nat := [packedNum_105, packedNum_106, packedNum_107, 0x8080808080808080]
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80808080, 0x808080, 0x808080])
def g_576 : Nat := packedNum_108
def bds_576 : List (Nat × List Nat × Nat × Nat) := [(m_381, s_381, 4, g_381)]
theorem kn_576 : KnownBin bds_576 := by
  intro b hb; simp only [bds_576, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_381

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
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88008800, 0x88008800, 0x88008800, 0x88008800])
def m_577 : Nat := packedNum_109
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8000800, 0x8000800, 0x8000800, 0x8000800])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8800, 0x8800, 0x8800, 0x8800])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88008800, 0x0, 0x88008800])
def s_577 : List Nat := [packedNum_110, packedNum_111, packedNum_112, 0x8800880088008800]
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88008800, 0x8008800, 0x8800, 0x800])
def g_577 : Nat := packedNum_113
def bds_577 : List (Nat × List Nat × Nat × Nat) := [(m_381, s_381, 4, g_381)]
theorem kn_577 : KnownBin bds_577 := by
  intro b hb; simp only [bds_577, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_381

theorem sub_577 : ∀ b ∈ bds_577, m_577 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_577, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_577 : ∀ b ∈ bds_577, canon b.1 g_577 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_577, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_577 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_577 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_577 : dagCheckRootsF m_577 g_577 bds_577 (dagRefF 0 (dagTraceF m_577 s_577 4 f_577) l_577 0) s_577 4 = true := by decide +kernel
theorem nc_577 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_577 g_577 bds_577 0 (dagTraceF m_577 s_577 4 f_577) l_577) k = true := by omega
theorem lb_577 : LowerBin m_577 s_577 g_577 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_577 sub_577 gl_577 rc_577 nc_577

set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88880000, 0x88880000, 0x88880000, 0x88880000])
def m_578 : Nat := packedNum_114
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080000, 0x8080000, 0x8080000, 0x8080000])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880000, 0x880000, 0x880000, 0x880000])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88880000, 0x0, 0x88880000])
def s_578 : List Nat := [packedNum_115, packedNum_116, packedNum_117, 0x8888000088880000]
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88880000, 0x8880000, 0x880000])
def g_578 : Nat := packedNum_118
def bds_578 : List (Nat × List Nat × Nat × Nat) := [(m_382, s_382, 4, g_382)]
theorem kn_578 : KnownBin bds_578 := by
  intro b hb; simp only [bds_578, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_382

theorem sub_578 : ∀ b ∈ bds_578, m_578 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_578, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_578 : ∀ b ∈ bds_578, canon b.1 g_578 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_578, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_578 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_578 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_578 : dagCheckRootsF m_578 g_578 bds_578 (dagRefF 0 (dagTraceF m_578 s_578 4 f_578) l_578 0) s_578 4 = true := by decide +kernel
theorem nc_578 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_578 g_578 bds_578 0 (dagTraceF m_578 s_578 4 f_578) l_578) k = true := by omega
theorem lb_578 : LowerBin m_578 s_578 g_578 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_578 sub_578 gl_578 rc_578 nc_578

set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x88888888, 0x0, 0x88888888])
def m_579 : Nat := packedNum_119
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x8080808, 0x0, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x880088, 0x0, 0x880088])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x8888, 0x0, 0x8888])
def s_579 : List Nat := [packedNum_120, packedNum_121, packedNum_122, 0x8888888800000000]
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x8888888, 0x0, 0x808])
def g_579 : Nat := packedNum_123
def bds_579 : List (Nat × List Nat × Nat × Nat) := [(m_386, s_386, 4, g_386)]
theorem kn_579 : KnownBin bds_579 := by
  intro b hb; simp only [bds_579, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_386

theorem sub_579 : ∀ b ∈ bds_579, m_579 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_579, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_579 : ∀ b ∈ bds_579, canon b.1 g_579 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_579, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_579 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_579 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_579 : dagCheckRootsF m_579 g_579 bds_579 (dagRefF 0 (dagTraceF m_579 s_579 4 f_579) l_579 0) s_579 4 = true := by decide +kernel
theorem nc_579 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_579 g_579 bds_579 0 (dagTraceF m_579 s_579 4 f_579) l_579) k = true := by omega
theorem lb_579 : LowerBin m_579 s_579 g_579 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_579 sub_579 gl_579 rc_579 nc_579

set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x88888888, 0x88888888])
def m_580 : Nat := packedNum_124
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x8080808, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x880088, 0x880088])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x8888, 0x8888])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x88888888])
def s_580 : List Nat := [packedNum_125, packedNum_126, packedNum_127, packedNum_128]
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x888888, 0x808])
def g_580 : Nat := packedNum_129
def bds_580 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_580 : KnownBin bds_580 := by intro b hb; simp [bds_580] at hb
theorem sub_580 : ∀ b ∈ bds_580, m_580 &&& b.1 = b.1 := by intro b hb; simp [bds_580] at hb
theorem gl_580 : ∀ b ∈ bds_580, canon b.1 g_580 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_580] at hb
set_option maxRecDepth 10000 in
def f_580 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_580 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_580 : dagCheckRootsF m_580 g_580 bds_580 (dagRefF 1 (dagTraceF m_580 s_580 3 f_580) l_580 0) s_580 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_580_0 : treeBlockF 0 1 (dagCheckNodeF m_580 g_580 bds_580 1 (dagTraceF m_580 s_580 3 f_580) l_580) = true := by decide +kernel
theorem nc_580 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_580 g_580 bds_580 1 (dagTraceF m_580 s_580 3 f_580) l_580) k = true := fun _ h1 h2 => treeBlockF_at nb_580_0 h1 h2
theorem lb_580 : LowerBin m_580 s_580 g_580 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_580 sub_580 gl_580 rc_580 nc_580

set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a000, 0xa000a000, 0xa000a000, 0xa000a000])
def m_581 : Nat := packedNum_130
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20002000, 0x20002000, 0x20002000, 0x20002000])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000, 0xa000, 0xa000, 0xa000])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a000, 0x0, 0xa000a000])
def s_581 : List Nat := [packedNum_131, packedNum_132, packedNum_133, 0xa000a000a000a000]
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a000, 0xa000, 0x2000a000])
def g_581 : Nat := packedNum_134
def bds_581 : List (Nat × List Nat × Nat × Nat) := [(m_381, s_381, 4, g_381)]
theorem kn_581 : KnownBin bds_581 := by
  intro b hb; simp only [bds_581, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_381

theorem sub_581 : ∀ b ∈ bds_581, m_581 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_581, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_581 : ∀ b ∈ bds_581, canon b.1 g_581 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_581, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_581 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_581 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_581 : dagCheckRootsF m_581 g_581 bds_581 (dagRefF 0 (dagTraceF m_581 s_581 4 f_581) l_581 0) s_581 4 = true := by decide +kernel
theorem nc_581 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_581 g_581 bds_581 0 (dagTraceF m_581 s_581 4 f_581) l_581) k = true := by omega
theorem lb_581 : LowerBin m_581 s_581 g_581 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_581 sub_581 gl_581 rc_581 nc_581

set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a00000, 0xa0a00000, 0xa0a00000, 0xa0a00000])
def m_582 : Nat := packedNum_135
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20200000, 0x20200000, 0x20200000, 0x20200000])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa00000, 0xa00000, 0xa00000, 0xa00000])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a00000, 0x0, 0xa0a00000])
def s_582 : List Nat := [packedNum_136, packedNum_137, packedNum_138, 0xa0a00000a0a00000]
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a00000, 0xa00000, 0x20a00000, 0x200000])
def g_582 : Nat := packedNum_139
def bds_582 : List (Nat × List Nat × Nat × Nat) := [(m_382, s_382, 4, g_382)]
theorem kn_582 : KnownBin bds_582 := by
  intro b hb; simp only [bds_582, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_382

theorem sub_582 : ∀ b ∈ bds_582, m_582 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_582, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_582 : ∀ b ∈ bds_582, canon b.1 g_582 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_582, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_582 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_582 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_582 : dagCheckRootsF m_582 g_582 bds_582 (dagRefF 0 (dagTraceF m_582 s_582 4 f_582) l_582 0) s_582 4 = true := by decide +kernel
theorem nc_582 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_582 g_582 bds_582 0 (dagTraceF m_582 s_582 4 f_582) l_582) k = true := by omega
theorem lb_582 : LowerBin m_582 s_582 g_582 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_582 sub_582 gl_582 rc_582 nc_582

set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a0, 0x0, 0xa0a0a0a0])
def m_583 : Nat := packedNum_140
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x20202020, 0x0, 0x20202020])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa000a0, 0x0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0, 0x0, 0xa0a0])
def s_583 : List Nat := [packedNum_141, packedNum_142, packedNum_143, 0xa0a0a0a000000000]
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0, 0x0, 0x200020])
def g_583 : Nat := packedNum_144
def bds_583 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_583 : KnownBin bds_583 := by intro b hb; simp [bds_583] at hb
theorem sub_583 : ∀ b ∈ bds_583, m_583 &&& b.1 = b.1 := by intro b hb; simp [bds_583] at hb
theorem gl_583 : ∀ b ∈ bds_583, canon b.1 g_583 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_583] at hb
set_option maxRecDepth 10000 in
def f_583 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_583 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_583 : dagCheckRootsF m_583 g_583 bds_583 (dagRefF 1 (dagTraceF m_583 s_583 3 f_583) l_583 0) s_583 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_583_0 : treeBlockF 0 1 (dagCheckNodeF m_583 g_583 bds_583 1 (dagTraceF m_583 s_583 3 f_583) l_583) = true := by decide +kernel
theorem nc_583 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_583 g_583 bds_583 1 (dagTraceF m_583 s_583 3 f_583) l_583) k = true := fun _ h1 h2 => treeBlockF_at nb_583_0 h1 h2
theorem lb_583 : LowerBin m_583 s_583 g_583 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_583 sub_583 gl_583 rc_583 nc_583

set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0a0a0, 0xa0a0a0a0])
def m_584 : Nat := packedNum_145
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x20202020, 0x20202020])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa000a0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0, 0xa0a0])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0a0a0])
def s_584 : List Nat := [packedNum_146, packedNum_147, packedNum_148, packedNum_149]
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x20a0a0a0, 0x200020])
def g_584 : Nat := packedNum_150
def bds_584 : List (Nat × List Nat × Nat × Nat) := [(m_395, s_395, 4, g_395)]
theorem kn_584 : KnownBin bds_584 := by
  intro b hb; simp only [bds_584, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_395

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
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00aa00, 0x0, 0xaa00aa00])
def m_586 : Nat := packedNum_151
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22002200, 0x0, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa000a00, 0x0, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00, 0x0, 0xaa00])
def s_586 : List Nat := [packedNum_152, packedNum_153, packedNum_154, 0xaa00aa0000000000]
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa00aa00, 0x0, 0x2000a00])
def g_586 : Nat := packedNum_155
def bds_586 : List (Nat × List Nat × Nat × Nat) := [(m_386, s_386, 4, g_386)]
theorem kn_586 : KnownBin bds_586 := by
  intro b hb; simp only [bds_586, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_386

theorem sub_586 : ∀ b ∈ bds_586, m_586 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_586, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_586 : ∀ b ∈ bds_586, canon b.1 g_586 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_586, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_586 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_586 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_586 : dagCheckRootsF m_586 g_586 bds_586 (dagRefF 0 (dagTraceF m_586 s_586 4 f_586) l_586 0) s_586 4 = true := by decide +kernel
theorem nc_586 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_586 g_586 bds_586 0 (dagTraceF m_586 s_586 4 f_586) l_586) k = true := by omega
theorem lb_586 : LowerBin m_586 s_586 g_586 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_586 sub_586 gl_586 rc_586 nc_586

set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaa0000, 0xaaaa0000])
def m_589 : Nat := packedNum_156
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x22220000, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0000, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa0000, 0xaa0000])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaa0000])
def s_589 : List Nat := [packedNum_157, packedNum_158, packedNum_159, packedNum_160]
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x22aa0000, 0x2220000])
def g_589 : Nat := packedNum_161
def bds_589 : List (Nat × List Nat × Nat × Nat) := [(m_395, s_395, 4, g_395)]
theorem kn_589 : KnownBin bds_589 := by
  intro b hb; simp only [bds_589, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_395

theorem sub_589 : ∀ b ∈ bds_589, m_589 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_589, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_589 : ∀ b ∈ bds_589, canon b.1 g_589 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_589, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_589 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_589 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_589 : dagCheckRootsF m_589 g_589 bds_589 (dagRefF 0 (dagTraceF m_589 s_589 4 f_589) l_589 0) s_589 4 = true := by decide +kernel
theorem nc_589 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_589 g_589 bds_589 0 (dagTraceF m_589 s_589 4 f_589) l_589) k = true := by omega
theorem lb_589 : LowerBin m_589 s_589 g_589 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_589 sub_589 gl_589 rc_589 nc_589

set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xaaaaaaaa])
def m_590 : Nat := packedNum_162
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xaaaa])
def s_590 : List Nat := [packedNum_163, packedNum_164, packedNum_165, packedNum_166]
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x2220a2a])
def g_590 : Nat := packedNum_167
def bds_590 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_590 : KnownBin bds_590 := by intro b hb; simp [bds_590] at hb
theorem sub_590 : ∀ b ∈ bds_590, m_590 &&& b.1 = b.1 := by intro b hb; simp [bds_590] at hb
theorem gl_590 : ∀ b ∈ bds_590, canon b.1 g_590 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_590] at hb
set_option maxRecDepth 10000 in
def f_590 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_590 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_590 : dagCheckRootsF m_590 g_590 bds_590 (dagRefF 1 (dagTraceF m_590 s_590 3 f_590) l_590 0) s_590 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_590_0 : treeBlockF 0 1 (dagCheckNodeF m_590 g_590 bds_590 1 (dagTraceF m_590 s_590 3 f_590) l_590) = true := by decide +kernel
theorem nc_590 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_590 g_590 bds_590 1 (dagTraceF m_590 s_590 3 f_590) l_590) k = true := fun _ h1 h2 => treeBlockF_at nb_590_0 h1 h2
theorem lb_590 : LowerBin m_590 s_590 g_590 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_590 sub_590 gl_590 rc_590 nc_590

set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c0, 0x0, 0xc0c0c0c0])
def m_593 : Nat := packedNum_168
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc000c0, 0x0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0, 0x0, 0xc0c0])
def s_593 : List Nat := [packedNum_8, packedNum_169, packedNum_170, 0xc0c0c0c000000000]
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0, 0x0, 0x40])
def g_593 : Nat := packedNum_171
def bds_593 : List (Nat × List Nat × Nat × Nat) := [(m_363, s_363, 4, g_363)]
theorem kn_593 : KnownBin bds_593 := by
  intro b hb; simp only [bds_593, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_363

theorem sub_593 : ∀ b ∈ bds_593, m_593 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_593, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_593 : ∀ b ∈ bds_593, canon b.1 g_593 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_593, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_593 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_593 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_593 : dagCheckRootsF m_593 g_593 bds_593 (dagRefF 0 (dagTraceF m_593 s_593 4 f_593) l_593 0) s_593 4 = true := by decide +kernel
theorem nc_593 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_593 g_593 bds_593 0 (dagTraceF m_593 s_593 4 f_593) l_593) k = true := by omega
theorem lb_593 : LowerBin m_593 s_593 g_593 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_593 sub_593 gl_593 rc_593 nc_593

set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xc0c0c0c0, 0xc0c0c0c0])
def m_594 : Nat := packedNum_172
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xc000c0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xc0c0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xc0c0c0c0])
def s_594 : List Nat := [packedNum_12, packedNum_173, packedNum_174, packedNum_175]
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xc0c0c0, 0x40])
def g_594 : Nat := packedNum_176
def bds_594 : List (Nat × List Nat × Nat × Nat) := [(m_364, s_364, 4, g_364)]
theorem kn_594 : KnownBin bds_594 := by
  intro b hb; simp only [bds_594, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_364

theorem sub_594 : ∀ b ∈ bds_594, m_594 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_594, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_594 : ∀ b ∈ bds_594, canon b.1 g_594 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_594, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_594 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_594 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_594 : dagCheckRootsF m_594 g_594 bds_594 (dagRefF 0 (dagTraceF m_594 s_594 4 f_594) l_594 0) s_594 4 = true := by decide +kernel
theorem nc_594 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_594 g_594 bds_594 0 (dagTraceF m_594 s_594 4 f_594) l_594) k = true := by omega
theorem lb_594 : LowerBin m_594 s_594 g_594 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_594 sub_594 gl_594 rc_594 nc_594

set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc00, 0x0, 0xcc00cc00])
def m_596 : Nat := packedNum_177
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc000c00, 0x0, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00, 0x0, 0xcc00])
def s_596 : List Nat := [packedNum_17, packedNum_178, packedNum_179, 0xcc00cc0000000000]
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc00cc00, 0x0, 0xc00])
def g_596 : Nat := packedNum_180
def bds_596 : List (Nat × List Nat × Nat × Nat) := [(m_366, s_366, 4, g_366)]
theorem kn_596 : KnownBin bds_596 := by
  intro b hb; simp only [bds_596, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_366

theorem sub_596 : ∀ b ∈ bds_596, m_596 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_596, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_596 : ∀ b ∈ bds_596, canon b.1 g_596 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_596, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_596 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_596 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_596 : dagCheckRootsF m_596 g_596 bds_596 (dagRefF 0 (dagTraceF m_596 s_596 3 f_596) l_596 0) s_596 3 = true := by decide +kernel
theorem nc_596 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_596 g_596 bds_596 0 (dagTraceF m_596 s_596 3 f_596) l_596) k = true := by omega
theorem lb_596 : LowerBin m_596 s_596 g_596 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_596 sub_596 gl_596 rc_596 nc_596

set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f00000, 0xf0f00000])
def m_605 : Nat := packedNum_181
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30300000, 0x30300000])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf00000, 0xf00000])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f00000])
def s_605 : List Nat := [packedNum_21, packedNum_182, packedNum_183, packedNum_184]
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30f00000, 0x300000])
def g_605 : Nat := packedNum_185
def bds_605 : List (Nat × List Nat × Nat × Nat) := [(m_375, s_375, 4, g_375)]
theorem kn_605 : KnownBin bds_605 := by
  intro b hb; simp only [bds_605, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_375

theorem sub_605 : ∀ b ∈ bds_605, m_605 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_605, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_605 : ∀ b ∈ bds_605, canon b.1 g_605 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_605, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_605 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_605 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_605 : dagCheckRootsF m_605 g_605 bds_605 (dagRefF 0 (dagTraceF m_605 s_605 3 f_605) l_605 0) s_605 3 = true := by decide +kernel
theorem nc_605 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_605 g_605 bds_605 0 (dagTraceF m_605 s_605 3 f_605) l_605) k = true := by omega
theorem lb_605 : LowerBin m_605 s_605 g_605 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_605 sub_605 gl_605 rc_605 nc_605

set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444, 0x44444444, 0x44444444])
def m_658 : Nat := packedNum_186
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404, 0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044, 0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444, 0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x0, 0x44444444])
def s_658 : List Nat := [packedNum_187, packedNum_188, packedNum_189, packedNum_190, 0x4444444444444444]
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x4444444, 0x444444, 0x444])
def g_658 : Nat := packedNum_191
def bds_658 : List (Nat × List Nat × Nat × Nat) := [(m_561, s_561, 7, g_561)]
theorem kn_658 : KnownBin bds_658 := by
  intro b hb; simp only [bds_658, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_561

theorem sub_658 : ∀ b ∈ bds_658, m_658 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_658, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_658 : ∀ b ∈ bds_658, canon b.1 g_658 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_658, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_658 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_658 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_658 : dagCheckRootsF m_658 g_658 bds_658 (dagRefF 0 (dagTraceF m_658 s_658 7 f_658) l_658 0) s_658 7 = true := by decide +kernel
theorem nc_658 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_658 g_658 bds_658 0 (dagTraceF m_658 s_658 7 f_658) l_658) k = true := by omega
theorem lb_658 : LowerBin m_658 s_658 g_658 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_658 sub_658 gl_658 rc_658 nc_658

set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050, 0x50505050, 0x50505050])
def m_659 : Nat := packedNum_192
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050, 0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x0, 0x50505050])
def s_659 : List Nat := [packedNum_193, packedNum_194, packedNum_195, packedNum_196, 0x5050505050505050]
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x505050, 0x10505050, 0x100050])
def g_659 : Nat := packedNum_197
def bds_659 : List (Nat × List Nat × Nat × Nat) := [(m_561, s_561, 7, g_561)]
theorem kn_659 : KnownBin bds_659 := by
  intro b hb; simp only [bds_659, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_561

theorem sub_659 : ∀ b ∈ bds_659, m_659 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_659, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_659 : ∀ b ∈ bds_659, canon b.1 g_659 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_659, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_659 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_659 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_659 : dagCheckRootsF m_659 g_659 bds_659 (dagRefF 0 (dagTraceF m_659 s_659 7 f_659) l_659 0) s_659 7 = true := by decide +kernel
theorem nc_659 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_659 g_659 bds_659 0 (dagTraceF m_659 s_659 7 f_659) l_659) k = true := by omega
theorem lb_659 : LowerBin m_659 s_659 g_659 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_659 sub_659 gl_659 rc_659 nc_659

set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500, 0x55005500, 0x55005500])
def m_660 : Nat := packedNum_198
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100, 0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500, 0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500, 0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x0, 0x55005500])
def s_660 : List Nat := [packedNum_199, packedNum_200, packedNum_201, packedNum_202, 0x5500550055005500]
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x5005500, 0x11005500, 0x1000500])
def g_660 : Nat := packedNum_203
def bds_660 : List (Nat × List Nat × Nat × Nat) := [(m_562, s_562, 5, g_562)]
theorem kn_660 : KnownBin bds_660 := by
  intro b hb; simp only [bds_660, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_562

theorem sub_660 : ∀ b ∈ bds_660, m_660 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_660, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_660 : ∀ b ∈ bds_660, canon b.1 g_660 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_660, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_660 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_660 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_660 : dagCheckRootsF m_660 g_660 bds_660 (dagRefF 0 (dagTraceF m_660 s_660 5 f_660) l_660 0) s_660 5 = true := by decide +kernel
theorem nc_660 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_660 g_660 bds_660 0 (dagTraceF m_660 s_660 5 f_660) l_660) k = true := by omega
theorem lb_660 : LowerBin m_660 s_660 g_660 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_660 sub_660 gl_660 rc_660 nc_660

set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000, 0x55550000, 0x55550000])
def m_661 : Nat := packedNum_204
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x11110000, 0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x5050000, 0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000, 0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x0, 0x55550000])
def s_661 : List Nat := [packedNum_205, packedNum_206, packedNum_207, packedNum_208, 0x5555000055550000]
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x5550000, 0x11550000, 0x1110000])
def g_661 : Nat := packedNum_209
def bds_661 : List (Nat × List Nat × Nat × Nat) := [(m_563, s_563, 5, g_563)]
theorem kn_661 : KnownBin bds_661 := by
  intro b hb; simp only [bds_661, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_563

theorem sub_661 : ∀ b ∈ bds_661, m_661 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_661, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_661 : ∀ b ∈ bds_661, canon b.1 g_661 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_661, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_661 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_661 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_661 : dagCheckRootsF m_661 g_661 bds_661 (dagRefF 0 (dagTraceF m_661 s_661 5 f_661) l_661 0) s_661 5 = true := by decide +kernel
theorem nc_661 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_661 g_661 bds_661 0 (dagTraceF m_661 s_661 5 f_661) l_661) k = true := by omega
theorem lb_661 : LowerBin m_661 s_661 g_661 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_661 sub_661 gl_661 rc_661 nc_661

set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x88888888, 0x88888888, 0x88888888])
def m_664 : Nat := packedNum_210
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080808, 0x8080808, 0x8080808, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880088, 0x880088, 0x880088, 0x880088])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888, 0x8888, 0x8888, 0x8888])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x0, 0x88888888])
def s_664 : List Nat := [packedNum_211, packedNum_212, packedNum_213, packedNum_214, 0x8888888888888888]
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x8888888, 0x888888, 0x808])
def g_664 : Nat := packedNum_215
def bds_664 : List (Nat × List Nat × Nat × Nat) := [(m_576, s_576, 5, g_576), (m_577, s_577, 5, g_577), (m_578, s_578, 5, g_578), (m_579, s_579, 5, g_579)]
theorem kn_664 : KnownBin bds_664 := by
  intro b hb; simp only [bds_664, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_576
  · exact lb_577
  · exact lb_578
  · exact lb_579

theorem sub_664 : ∀ b ∈ bds_664, m_664 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_664, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_664 : ∀ b ∈ bds_664, canon b.1 g_664 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_664, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_664 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_664 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_664 : dagCheckRootsF m_664 g_664 bds_664 (dagRefF 1 (dagTraceF m_664 s_664 6 f_664) l_664 0) s_664 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_664_0 : treeBlockF 0 1 (dagCheckNodeF m_664 g_664 bds_664 1 (dagTraceF m_664 s_664 6 f_664) l_664) = true := by decide +kernel
theorem nc_664 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_664 g_664 bds_664 1 (dagTraceF m_664 s_664 6 f_664) l_664) k = true := fun _ h1 h2 => treeBlockF_at nb_664_0 h1 h2
theorem lb_664 : LowerBin m_664 s_664 g_664 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_664 sub_664 gl_664 rc_664 nc_664

set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0a0, 0xa0a0a0a0, 0xa0a0a0a0])
def m_665 : Nat := packedNum_216
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x20202020, 0x20202020, 0x20202020])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a0, 0xa000a0, 0xa000a0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0, 0xa0a0, 0xa0a0, 0xa0a0])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0x0, 0xa0a0a0a0])
def s_665 : List Nat := [packedNum_217, packedNum_218, packedNum_219, packedNum_220, 0xa0a0a0a0a0a0a0a0]
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0, 0x20a0a0a0, 0x200020])
def g_665 : Nat := packedNum_221
def bds_665 : List (Nat × List Nat × Nat × Nat) := [(m_576, s_576, 5, g_576), (m_581, s_581, 5, g_581), (m_582, s_582, 5, g_582), (m_584, s_584, 5, g_584)]
theorem kn_665 : KnownBin bds_665 := by
  intro b hb; simp only [bds_665, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_576
  · exact lb_581
  · exact lb_582
  · exact lb_584

theorem sub_665 : ∀ b ∈ bds_665, m_665 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_665, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_665 : ∀ b ∈ bds_665, canon b.1 g_665 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_665, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_665 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_665 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_665 : dagCheckRootsF m_665 g_665 bds_665 (dagRefF 1 (dagTraceF m_665 s_665 6 f_665) l_665 0) s_665 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_665_0 : treeBlockF 0 1 (dagCheckNodeF m_665 g_665 bds_665 1 (dagTraceF m_665 s_665 6 f_665) l_665) = true := by decide +kernel
theorem nc_665 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_665 g_665 bds_665 1 (dagTraceF m_665 s_665 6 f_665) l_665) k = true := fun _ h1 h2 => treeBlockF_at nb_665_0 h1 h2
theorem lb_665 : LowerBin m_665 s_665 g_665 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_665 sub_665 gl_665 rc_665 nc_665

set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xaa00aa00, 0xaa00aa00, 0xaa00aa00])
def m_666 : Nat := packedNum_222
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x22002200, 0x22002200, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0xa000a00, 0xa000a00, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0xaa00, 0xaa00, 0xaa00])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0x0, 0xaa00aa00])
def s_666 : List Nat := [packedNum_223, packedNum_224, packedNum_225, packedNum_226, 0xaa00aa00aa00aa00]
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xa00aa00, 0x2200aa00, 0x2000a00])
def g_666 : Nat := packedNum_227
def bds_666 : List (Nat × List Nat × Nat × Nat) := [(m_577, s_577, 5, g_577)]
theorem kn_666 : KnownBin bds_666 := by
  intro b hb; simp only [bds_666, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_577

theorem sub_666 : ∀ b ∈ bds_666, m_666 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_666, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_666 : ∀ b ∈ bds_666, canon b.1 g_666 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_666, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_666 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_666 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_666 : dagCheckRootsF m_666 g_666 bds_666 (dagRefF 0 (dagTraceF m_666 s_666 5 f_666) l_666 0) s_666 5 = true := by decide +kernel
theorem nc_666 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_666 g_666 bds_666 0 (dagTraceF m_666 s_666 5 f_666) l_666) k = true := by omega
theorem lb_666 : LowerBin m_666 s_666 g_666 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_666 sub_666 gl_666 rc_666 nc_666

set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa0000, 0xaaaa0000, 0xaaaa0000, 0xaaaa0000])
def m_667 : Nat := packedNum_228
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22220000, 0x22220000, 0x22220000, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0000, 0xa0a0000, 0xa0a0000, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa0000, 0xaa0000, 0xaa0000, 0xaa0000])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa0000, 0x0, 0xaaaa0000])
def s_667 : List Nat := [packedNum_229, packedNum_230, packedNum_231, packedNum_232, 0xaaaa0000aaaa0000]
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa0000, 0xaaa0000, 0x22aa0000, 0x2220000])
def g_667 : Nat := packedNum_233
def bds_667 : List (Nat × List Nat × Nat × Nat) := [(m_578, s_578, 5, g_578)]
theorem kn_667 : KnownBin bds_667 := by
  intro b hb; simp only [bds_667, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_578

theorem sub_667 : ∀ b ∈ bds_667, m_667 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_667, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_667 : ∀ b ∈ bds_667, canon b.1 g_667 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_667, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_667 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_667 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_667 : dagCheckRootsF m_667 g_667 bds_667 (dagRefF 0 (dagTraceF m_667 s_667 5 f_667) l_667 0) s_667 5 = true := by decide +kernel
theorem nc_667 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_667 g_667 bds_667 0 (dagTraceF m_667 s_667 5 f_667) l_667) k = true := by omega
theorem lb_667 : LowerBin m_667 s_667 g_667 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_667 sub_667 gl_667 rc_667 nc_667

set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaaaaaa, 0x0, 0xaaaaaaaa])
def m_668 : Nat := packedNum_234
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22222222, 0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a, 0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00aa, 0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa, 0x0, 0xaaaa])
def s_668 : List Nat := [packedNum_235, packedNum_236, packedNum_237, packedNum_238, 0xaaaaaaaa00000000]
set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaaaaa, 0x0, 0x2220a2a])
def g_668 : Nat := packedNum_239
def bds_668 : List (Nat × List Nat × Nat × Nat) := [(m_579, s_579, 5, g_579)]
theorem kn_668 : KnownBin bds_668 := by
  intro b hb; simp only [bds_668, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_579

theorem sub_668 : ∀ b ∈ bds_668, m_668 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_668, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_668 : ∀ b ∈ bds_668, canon b.1 g_668 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_668, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_668 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_668 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_668 : dagCheckRootsF m_668 g_668 bds_668 (dagRefF 0 (dagTraceF m_668 s_668 5 f_668) l_668 0) s_668 5 = true := by decide +kernel
theorem nc_668 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_668 g_668 bds_668 0 (dagTraceF m_668 s_668 5 f_668) l_668) k = true := by omega
theorem lb_668 : LowerBin m_668 s_668 g_668 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_668 sub_668 gl_668 rc_668 nc_668

set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaaaaaa, 0xaaaaaaaa])
def m_669 : Nat := packedNum_240
set_option maxRecDepth 10000 in
def packedNum_241 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_242 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_243 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_244 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_245 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaaaaaa])
def s_669 : List Nat := [packedNum_241, packedNum_242, packedNum_243, packedNum_244, packedNum_245]
set_option maxRecDepth 10000 in
def packedNum_246 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x22aaaaaa, 0x2220a2a])
def g_669 : Nat := packedNum_246
def bds_669 : List (Nat × List Nat × Nat × Nat) := [(m_584, s_584, 5, g_584)]
theorem kn_669 : KnownBin bds_669 := by
  intro b hb; simp only [bds_669, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_584

theorem sub_669 : ∀ b ∈ bds_669, m_669 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_669, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_669 : ∀ b ∈ bds_669, canon b.1 g_669 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_669, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_669 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_669 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_669 : dagCheckRootsF m_669 g_669 bds_669 (dagRefF 0 (dagTraceF m_669 s_669 5 f_669) l_669 0) s_669 5 = true := by decide +kernel
theorem nc_669 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_669 g_669 bds_669 0 (dagTraceF m_669 s_669 5 f_669) l_669) k = true := by omega
theorem lb_669 : LowerBin m_669 s_669 g_669 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_669 sub_669 gl_669 rc_669 nc_669

set_option maxRecDepth 10000 in
def packedNum_247 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0c0, 0xc0c0c0c0, 0xc0c0c0c0])
def m_670 : Nat := packedNum_247
set_option maxRecDepth 10000 in
def packedNum_248 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c0, 0xc000c0, 0xc000c0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_249 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0xc0c0, 0xc0c0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_250 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0x0, 0xc0c0c0c0])
def s_670 : List Nat := [packedNum_43, packedNum_248, packedNum_249, packedNum_250, 0xc0c0c0c0c0c0c0c0]
set_option maxRecDepth 10000 in
def packedNum_251 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0, 0xc0c0c0, 0x40])
def g_670 : Nat := packedNum_251
def bds_670 : List (Nat × List Nat × Nat × Nat) := [(m_561, s_561, 7, g_561)]
theorem kn_670 : KnownBin bds_670 := by
  intro b hb; simp only [bds_670, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_561

theorem sub_670 : ∀ b ∈ bds_670, m_670 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_670, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_670 : ∀ b ∈ bds_670, canon b.1 g_670 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_670, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_670 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_670 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_670 : dagCheckRootsF m_670 g_670 bds_670 (dagRefF 0 (dagTraceF m_670 s_670 7 f_670) l_670 0) s_670 7 = true := by decide +kernel
theorem nc_670 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_670 g_670 bds_670 0 (dagTraceF m_670 s_670 7 f_670) l_670) k = true := by omega
theorem lb_670 : LowerBin m_670 s_670 g_670 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_670 sub_670 gl_670 rc_670 nc_670

set_option maxRecDepth 10000 in
def packedNum_252 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0xcc00cc00, 0xcc00cc00, 0xcc00cc00])
def m_671 : Nat := packedNum_252
set_option maxRecDepth 10000 in
def packedNum_253 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c00, 0xc000c00, 0xc000c00, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_254 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00, 0xcc00, 0xcc00, 0xcc00])
set_option maxRecDepth 10000 in
def packedNum_255 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0x0, 0xcc00cc00])
def s_671 : List Nat := [packedNum_51, packedNum_253, packedNum_254, packedNum_255, 0xcc00cc00cc00cc00]
set_option maxRecDepth 10000 in
def packedNum_256 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0xc00cc00, 0xcc00, 0xc00])
def g_671 : Nat := packedNum_256
def bds_671 : List (Nat × List Nat × Nat × Nat) := [(m_562, s_562, 5, g_562)]
theorem kn_671 : KnownBin bds_671 := by
  intro b hb; simp only [bds_671, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_562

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
def packedNum_257 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc0000, 0xcccc0000, 0xcccc0000, 0xcccc0000])
def m_672 : Nat := packedNum_257
set_option maxRecDepth 10000 in
def packedNum_258 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0000, 0xc0c0000, 0xc0c0000, 0xc0c0000])
set_option maxRecDepth 10000 in
def packedNum_259 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc0000, 0xcc0000, 0xcc0000, 0xcc0000])
set_option maxRecDepth 10000 in
def packedNum_260 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc0000, 0x0, 0xcccc0000])
def s_672 : List Nat := [packedNum_56, packedNum_258, packedNum_259, packedNum_260, 0xcccc0000cccc0000]
set_option maxRecDepth 10000 in
def packedNum_261 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc0000, 0xccc0000, 0xcc0000])
def g_672 : Nat := packedNum_261
def bds_672 : List (Nat × List Nat × Nat × Nat) := [(m_563, s_563, 5, g_563)]
theorem kn_672 : KnownBin bds_672 := by
  intro b hb; simp only [bds_672, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_563

theorem sub_672 : ∀ b ∈ bds_672, m_672 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_672, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_672 : ∀ b ∈ bds_672, canon b.1 g_672 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_672, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_672 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_672 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_672 : dagCheckRootsF m_672 g_672 bds_672 (dagRefF 0 (dagTraceF m_672 s_672 4 f_672) l_672 0) s_672 4 = true := by decide +kernel
theorem nc_672 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_672 g_672 bds_672 0 (dagTraceF m_672 s_672 4 f_672) l_672) k = true := by omega
theorem lb_672 : LowerBin m_672 s_672 g_672 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_672 sub_672 gl_672 rc_672 nc_672

set_option maxRecDepth 10000 in
def packedNum_262 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc, 0x0, 0xcccccccc])
def m_673 : Nat := packedNum_262
set_option maxRecDepth 10000 in
def packedNum_263 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c, 0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_264 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc, 0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_265 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc, 0x0, 0xcccc])
def s_673 : List Nat := [packedNum_61, packedNum_263, packedNum_264, packedNum_265, 0xcccccccc00000000]
set_option maxRecDepth 10000 in
def packedNum_266 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xccccccc, 0x0, 0xc4c])
def g_673 : Nat := packedNum_266
def bds_673 : List (Nat × List Nat × Nat × Nat) := [(m_366, s_366, 4, g_366), (m_564, s_564, 5, g_564), (m_579, s_579, 5, g_579), (m_593, s_593, 5, g_593), (m_596, s_596, 4, g_596)]
theorem kn_673 : KnownBin bds_673 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_366
  · exact lb_564
  · exact lb_579
  · exact lb_593
  · exact lb_596

theorem sub_673 : ∀ b ∈ bds_673, m_673 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_673 : ∀ b ∈ bds_673, canon b.1 g_673 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_267 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd082601f, 0x41742220, 0xdd922c70, 0x41f20])
set_option maxRecDepth 10000 in
def f_673 : Nat → Nat × Nat := unpackForestF packedNum_267 3 10
set_option maxRecDepth 10000 in
def packedNum_268 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x870a8601, 0x489121d3, 0x24])
set_option maxRecDepth 10000 in
def packedNum_269 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7104c01f, 0x1f706d01, 0xc4420d20, 0x1a4858e0])
set_option maxRecDepth 10000 in
def l_673 : Nat → Nat → Option Nat := unpackLinksF packedNum_268 packedNum_269 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_673 : dagCheckRootsF m_673 g_673 bds_673 (dagRefF 9 (dagTraceF m_673 s_673 6 f_673) l_673 0) s_673 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_673_0 : treeBlockF 0 9 (dagCheckNodeF m_673 g_673 bds_673 9 (dagTraceF m_673 s_673 6 f_673) l_673) = true := by decide +kernel
theorem nc_673 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_673 g_673 bds_673 9 (dagTraceF m_673 s_673 6 f_673) l_673) k = true := fun _ h1 h2 => treeBlockF_at nb_673_0 h1 h2
theorem lb_673 : LowerBin m_673 s_673 g_673 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_673 sub_673 gl_673 rc_673 nc_673

set_option maxRecDepth 10000 in
def packedNum_270 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcccccccc, 0xcccccccc])
def m_674 : Nat := packedNum_270
set_option maxRecDepth 10000 in
def packedNum_271 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_272 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_273 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_274 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcccccccc])
def s_674 : List Nat := [packedNum_66, packedNum_271, packedNum_272, packedNum_273, packedNum_274]
set_option maxRecDepth 10000 in
def packedNum_275 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcccccc, 0xc4c])
def g_674 : Nat := packedNum_275
def bds_674 : List (Nat × List Nat × Nat × Nat) := [(m_565, s_565, 5, g_565)]
theorem kn_674 : KnownBin bds_674 := by
  intro b hb; simp only [bds_674, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_565

theorem sub_674 : ∀ b ∈ bds_674, m_674 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_674, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_674 : ∀ b ∈ bds_674, canon b.1 g_674 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_674, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_674 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_674 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_674 : dagCheckRootsF m_674 g_674 bds_674 (dagRefF 0 (dagTraceF m_674 s_674 5 f_674) l_674 0) s_674 5 = true := by decide +kernel
theorem nc_674 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_674 g_674 bds_674 0 (dagTraceF m_674 s_674 5 f_674) l_674) k = true := by omega
theorem lb_674 : LowerBin m_674 s_674 g_674 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_674 sub_674 gl_674 rc_674 nc_674

set_option maxRecDepth 10000 in
def packedNum_276 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000, 0xf000f000, 0xf000f000])
def m_675 : Nat := packedNum_276
set_option maxRecDepth 10000 in
def packedNum_277 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000, 0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_278 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000, 0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_279 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0x0, 0xf000f000])
def s_675 : List Nat := [packedNum_72, packedNum_277, packedNum_278, packedNum_279, 0xf000f000f000f000]
set_option maxRecDepth 10000 in
def packedNum_280 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000, 0x3000f000])
def g_675 : Nat := packedNum_280
def bds_675 : List (Nat × List Nat × Nat × Nat) := [(m_566, s_566, 5, g_566)]
theorem kn_675 : KnownBin bds_675 := by
  intro b hb; simp only [bds_675, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_566

theorem sub_675 : ∀ b ∈ bds_675, m_675 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_675, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_675 : ∀ b ∈ bds_675, canon b.1 g_675 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_675, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_675 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_675 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_675 : dagCheckRootsF m_675 g_675 bds_675 (dagRefF 0 (dagTraceF m_675 s_675 4 f_675) l_675 0) s_675 4 = true := by decide +kernel
theorem nc_675 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_675 g_675 bds_675 0 (dagTraceF m_675 s_675 4 f_675) l_675) k = true := by omega
theorem lb_675 : LowerBin m_675 s_675 g_675 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_675 sub_675 gl_675 rc_675 nc_675

set_option maxRecDepth 10000 in
def packedNum_281 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0xf0f00000, 0xf0f00000, 0xf0f00000])
def m_676 : Nat := packedNum_281
set_option maxRecDepth 10000 in
def packedNum_282 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x30300000, 0x30300000, 0x30300000])
set_option maxRecDepth 10000 in
def packedNum_283 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00000, 0xf00000, 0xf00000, 0xf00000])
set_option maxRecDepth 10000 in
def packedNum_284 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0x0, 0xf0f00000])
def s_676 : List Nat := [packedNum_77, packedNum_282, packedNum_283, packedNum_284, 0xf0f00000f0f00000]
set_option maxRecDepth 10000 in
def packedNum_285 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0xf00000, 0x30f00000, 0x300000])
def g_676 : Nat := packedNum_285
def bds_676 : List (Nat × List Nat × Nat × Nat) := [(m_567, s_567, 5, g_567)]
theorem kn_676 : KnownBin bds_676 := by
  intro b hb; simp only [bds_676, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_567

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
def packedNum_286 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f0, 0x0, 0xf0f0f0f0])
def m_677 : Nat := packedNum_286
set_option maxRecDepth 10000 in
def packedNum_287 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_288 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f0, 0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_289 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0, 0x0, 0xf0f0])
def s_677 : List Nat := [packedNum_82, packedNum_287, packedNum_288, packedNum_289, 0xf0f0f0f000000000]
set_option maxRecDepth 10000 in
def packedNum_290 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0, 0x0, 0x300070])
def g_677 : Nat := packedNum_290
def bds_677 : List (Nat × List Nat × Nat × Nat) := [(m_568, s_568, 5, g_568)]
theorem kn_677 : KnownBin bds_677 := by
  intro b hb; simp only [bds_677, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_568

theorem sub_677 : ∀ b ∈ bds_677, m_677 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_677, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_677 : ∀ b ∈ bds_677, canon b.1 g_677 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_677, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_677 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_677 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_677 : dagCheckRootsF m_677 g_677 bds_677 (dagRefF 0 (dagTraceF m_677 s_677 5 f_677) l_677 0) s_677 5 = true := by decide +kernel
theorem nc_677 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_677 g_677 bds_677 0 (dagTraceF m_677 s_677 5 f_677) l_677) k = true := by omega
theorem lb_677 : LowerBin m_677 s_677 g_677 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_677 sub_677 gl_677 rc_677 nc_677

set_option maxRecDepth 10000 in
def packedNum_291 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0, 0xf0f0f0f0])
def m_678 : Nat := packedNum_291
set_option maxRecDepth 10000 in
def packedNum_292 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_293 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_294 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_295 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0])
def s_678 : List Nat := [packedNum_87, packedNum_292, packedNum_293, packedNum_294, packedNum_295]
set_option maxRecDepth 10000 in
def packedNum_296 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30f0f0f0, 0x300070])
def g_678 : Nat := packedNum_296
def bds_678 : List (Nat × List Nat × Nat × Nat) := [(m_375, s_375, 4, g_375), (m_569, s_569, 5, g_569), (m_584, s_584, 5, g_584), (m_594, s_594, 5, g_594), (m_605, s_605, 4, g_605)]
theorem kn_678 : KnownBin bds_678 := by
  intro b hb; simp only [bds_678, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_375
  · exact lb_569
  · exact lb_584
  · exact lb_594
  · exact lb_605

theorem sub_678 : ∀ b ∈ bds_678, m_678 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_678, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_678 : ∀ b ∈ bds_678, canon b.1 g_678 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_678, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_297 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9084601f, 0x42742220, 0x5dd22a78, 0x42f21])
set_option maxRecDepth 10000 in
def f_678 : Nat → Nat × Nat := unpackForestF packedNum_297 3 10
set_option maxRecDepth 10000 in
def packedNum_298 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7108c01f, 0x2f70ad02, 0xc4420920, 0x1b4854f0])
set_option maxRecDepth 10000 in
def l_678 : Nat → Nat → Option Nat := unpackLinksF packedNum_268 packedNum_298 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_678 : dagCheckRootsF m_678 g_678 bds_678 (dagRefF 9 (dagTraceF m_678 s_678 6 f_678) l_678 0) s_678 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_678_0 : treeBlockF 0 9 (dagCheckNodeF m_678 g_678 bds_678 9 (dagTraceF m_678 s_678 6 f_678) l_678) = true := by decide +kernel
theorem nc_678 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_678 g_678 bds_678 9 (dagTraceF m_678 s_678 6 f_678) l_678) k = true := fun _ h1 h2 => treeBlockF_at nb_678_0 h1 h2
theorem lb_678 : LowerBin m_678 s_678 g_678 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_678 sub_678 gl_678 rc_678 nc_678

set_option maxRecDepth 10000 in
def packedNum_299 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00, 0x0, 0xff00ff00])
def m_680 : Nat := packedNum_299
set_option maxRecDepth 10000 in
def packedNum_300 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_301 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00, 0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_302 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00, 0x0, 0xff00])
def s_680 : List Nat := [packedNum_93, packedNum_300, packedNum_301, packedNum_302, 0xff00ff0000000000]
set_option maxRecDepth 10000 in
def packedNum_303 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf00ff00, 0x0, 0x3000f00])
def g_680 : Nat := packedNum_303
def bds_680 : List (Nat × List Nat × Nat × Nat) := [(m_571, s_571, 5, g_571)]
theorem kn_680 : KnownBin bds_680 := by
  intro b hb; simp only [bds_680, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_571

theorem sub_680 : ∀ b ∈ bds_680, m_680 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_680, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_680 : ∀ b ∈ bds_680, canon b.1 g_680 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_680, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_680 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_680 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_680 : dagCheckRootsF m_680 g_680 bds_680 (dagRefF 0 (dagTraceF m_680 s_680 4 f_680) l_680 0) s_680 4 = true := by decide +kernel
theorem nc_680 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_680 g_680 bds_680 0 (dagTraceF m_680 s_680 4 f_680) l_680) k = true := by omega
theorem lb_680 : LowerBin m_680 s_680 g_680 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_680 sub_680 gl_680 rc_680 nc_680

set_option maxRecDepth 10000 in
def packedNum_304 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff0000, 0xffff0000])
def m_683 : Nat := packedNum_304
set_option maxRecDepth 10000 in
def packedNum_305 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_306 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_307 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_308 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff0000])
def s_683 : List Nat := [packedNum_98, packedNum_305, packedNum_306, packedNum_307, packedNum_308]
set_option maxRecDepth 10000 in
def packedNum_309 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33ff0000, 0x3330000])
def g_683 : Nat := packedNum_309
def bds_683 : List (Nat × List Nat × Nat × Nat) := [(m_574, s_574, 5, g_574)]
theorem kn_683 : KnownBin bds_683 := by
  intro b hb; simp only [bds_683, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_574

theorem sub_683 : ∀ b ∈ bds_683, m_683 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_683, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_683 : ∀ b ∈ bds_683, canon b.1 g_683 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_683, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_683 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_683 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_683 : dagCheckRootsF m_683 g_683 bds_683 (dagRefF 0 (dagTraceF m_683 s_683 4 f_683) l_683 0) s_683 4 = true := by decide +kernel
theorem nc_683 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_683 g_683 bds_683 0 (dagTraceF m_683 s_683 4 f_683) l_683) k = true := by omega
theorem lb_683 : LowerBin m_683 s_683 g_683 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_683 sub_683 gl_683 rc_683 nc_683

set_option maxRecDepth 10000 in
def packedNum_310 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xffffffff])
def m_684 : Nat := packedNum_310
set_option maxRecDepth 10000 in
def packedNum_311 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_312 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_313 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_314 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_315 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xffff])
def s_684 : List Nat := [packedNum_311, packedNum_312, packedNum_313, packedNum_314, packedNum_315]
set_option maxRecDepth 10000 in
def packedNum_316 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3330f7f])
def g_684 : Nat := packedNum_316
def bds_684 : List (Nat × List Nat × Nat × Nat) := [(m_590, s_590, 4, g_590)]
theorem kn_684 : KnownBin bds_684 := by
  intro b hb; simp only [bds_684, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_590

theorem sub_684 : ∀ b ∈ bds_684, m_684 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_684, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_684 : ∀ b ∈ bds_684, canon b.1 g_684 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_684, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_684 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_684 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_684 : dagCheckRootsF m_684 g_684 bds_684 (dagRefF 0 (dagTraceF m_684 s_684 4 f_684) l_684 0) s_684 4 = true := by decide +kernel
theorem nc_684 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_684 g_684 bds_684 0 (dagTraceF m_684 s_684 4 f_684) l_684) k = true := by omega
theorem lb_684 : LowerBin m_684 s_684 g_684 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_684 sub_684 gl_684 rc_684 nc_684

set_option maxRecDepth 10000 in
def packedNum_317 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555])
def m_691 : Nat := packedNum_317
set_option maxRecDepth 10000 in
def packedNum_318 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_319 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505, 0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_320 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055, 0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_321 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_322 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x0, 0x55555555])
def s_691 : List Nat := [packedNum_318, packedNum_319, packedNum_320, packedNum_321, packedNum_322, 0x5555555555555555]
set_option maxRecDepth 10000 in
def packedNum_323 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x5555555, 0x11555555, 0x1110555])
def g_691 : Nat := packedNum_323
def bds_691 : List (Nat × List Nat × Nat × Nat) := [(m_658, s_658, 8, g_658)]
theorem kn_691 : KnownBin bds_691 := by
  intro b hb; simp only [bds_691, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_658

theorem sub_691 : ∀ b ∈ bds_691, m_691 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_691, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_691 : ∀ b ∈ bds_691, canon b.1 g_691 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_691, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_691 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_691 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_691 : dagCheckRootsF m_691 g_691 bds_691 (dagRefF 0 (dagTraceF m_691 s_691 8 f_691) l_691 0) s_691 8 = true := by decide +kernel
theorem nc_691 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_691 g_691 bds_691 0 (dagTraceF m_691 s_691 8 f_691) l_691) k = true := by omega
theorem lb_691 : LowerBin m_691 s_691 g_691 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_691 sub_691 gl_691 rc_691 nc_691

set_option maxRecDepth 10000 in
def packedNum_324 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa])
def m_692 : Nat := packedNum_324
set_option maxRecDepth 10000 in
def packedNum_325 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_326 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_327 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa, 0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_328 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa, 0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_329 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0x0, 0xaaaaaaaa])
def s_692 : List Nat := [packedNum_325, packedNum_326, packedNum_327, packedNum_328, packedNum_329, 0xaaaaaaaaaaaaaaaa]
set_option maxRecDepth 10000 in
def packedNum_330 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaa, 0x22aaaaaa, 0x2220a2a])
def g_692 : Nat := packedNum_330
def bds_692 : List (Nat × List Nat × Nat × Nat) := [(m_577, s_577, 5, g_577), (m_579, s_579, 5, g_579), (m_580, s_580, 4, g_580), (m_582, s_582, 5, g_582), (m_583, s_583, 4, g_583), (m_584, s_584, 5, g_584), (m_586, s_586, 5, g_586), (m_589, s_589, 5, g_589), (m_664, s_664, 7, g_664), (m_665, s_665, 7, g_665), (m_666, s_666, 6, g_666), (m_667, s_667, 6, g_667), (m_668, s_668, 6, g_668), (m_669, s_669, 6, g_669)]
theorem kn_692 : KnownBin bds_692 := by
  intro b hb; simp only [bds_692, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_577
  · exact lb_579
  · exact lb_580
  · exact lb_582
  · exact lb_583
  · exact lb_584
  · exact lb_586
  · exact lb_589
  · exact lb_664
  · exact lb_665
  · exact lb_666
  · exact lb_667
  · exact lb_668
  · exact lb_669

theorem sub_692 : ∀ b ∈ bds_692, m_692 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_692, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_692 : ∀ b ∈ bds_692, canon b.1 g_692 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_692, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_331 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20b803f, 0x41888219, 0x9021b895, 0x4508aa61, 0x55922321, 0x36c42ae9, 0x149d1abb, 0x85457aa8, 0xf2972223, 0x6378c8])
set_option maxRecDepth 10000 in
def f_692 : Nat → Nat × Nat := unpackForestF packedNum_331 5 10
set_option maxRecDepth 10000 in
def packedNum_332 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x493a0e01, 0x60595150, 0xa0a08b65, 0xb1b0b0a2, 0xf0e2bdb8, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_333 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc20b803f, 0x738aa50d, 0xde0a2b92, 0x5410c948, 0x15062211, 0x81630c83, 0x8514c1b0, 0x37575aae, 0xc911860a, 0x6294452a, 0x2af5519b, 0x2ac44720, 0xc8ef4990, 0x52e24649, 0x2])
set_option maxRecDepth 10000 in
def l_692 : Nat → Nat → Option Nat := unpackLinksF packedNum_332 packedNum_333 8 3 10 5 4
set_option maxHeartbeats 0 in
theorem rc_692 : dagCheckRootsF m_692 g_692 bds_692 (dagRefF 21 (dagTraceF m_692 s_692 8 f_692) l_692 0) s_692 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_692_0 : treeBlockF 0 16 (dagCheckNodeF m_692 g_692 bds_692 21 (dagTraceF m_692 s_692 8 f_692) l_692) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_692_1 : treeBlockF 16 21 (dagCheckNodeF m_692 g_692 bds_692 21 (dagTraceF m_692 s_692 8 f_692) l_692) = true := by decide +kernel
theorem nj_692_1 : ∀ k, 0 ≤ k → k < 21 → (dagCheckNodeF m_692 g_692 bds_692 21 (dagTraceF m_692 s_692 8 f_692) l_692) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_692_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_692_1 h1 h2)
theorem nc_692 : ∀ k, 0 ≤ k → k < 21 → (dagCheckNodeF m_692 g_692 bds_692 21 (dagTraceF m_692 s_692 8 f_692) l_692) k = true := nj_692_1
theorem lb_692 : LowerBin m_692 s_692 g_692 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_692 sub_692 gl_692 rc_692 nc_692

set_option maxRecDepth 10000 in
def packedNum_334 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc])
def m_693 : Nat := packedNum_334
set_option maxRecDepth 10000 in
def packedNum_335 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c, 0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_336 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc, 0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_337 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc, 0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_338 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0x0, 0xcccccccc])
def s_693 : List Nat := [packedNum_186, packedNum_335, packedNum_336, packedNum_337, packedNum_338, 0xcccccccccccccccc]
set_option maxRecDepth 10000 in
def packedNum_339 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xccccccc, 0xcccccc, 0xc4c])
def g_693 : Nat := packedNum_339
def bds_693 : List (Nat × List Nat × Nat × Nat) := [(m_658, s_658, 8, g_658)]
theorem kn_693 : KnownBin bds_693 := by
  intro b hb; simp only [bds_693, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_658

theorem sub_693 : ∀ b ∈ bds_693, m_693 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_693, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_693 : ∀ b ∈ bds_693, canon b.1 g_693 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_693, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_693 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_693 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_693 : dagCheckRootsF m_693 g_693 bds_693 (dagRefF 0 (dagTraceF m_693 s_693 8 f_693) l_693 0) s_693 8 = true := by decide +kernel
theorem nc_693 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_693 g_693 bds_693 0 (dagTraceF m_693 s_693 8 f_693) l_693) k = true := by omega
theorem lb_693 : LowerBin m_693 s_693 g_693 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_693 sub_693 gl_693 rc_693 nc_693

set_option maxRecDepth 10000 in
def packedNum_340 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0])
def m_694 : Nat := packedNum_340
set_option maxRecDepth 10000 in
def packedNum_341 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_342 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_343 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_344 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0x0, 0xf0f0f0f0])
def s_694 : List Nat := [packedNum_192, packedNum_341, packedNum_342, packedNum_343, packedNum_344, 0xf0f0f0f0f0f0f0f0]
set_option maxRecDepth 10000 in
def packedNum_345 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0, 0x30f0f0f0, 0x300070])
def g_694 : Nat := packedNum_345
def bds_694 : List (Nat × List Nat × Nat × Nat) := [(m_659, s_659, 8, g_659)]
theorem kn_694 : KnownBin bds_694 := by
  intro b hb; simp only [bds_694, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_659

theorem sub_694 : ∀ b ∈ bds_694, m_694 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_694, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_694 : ∀ b ∈ bds_694, canon b.1 g_694 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_694, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_694 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_694 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_694 : dagCheckRootsF m_694 g_694 bds_694 (dagRefF 0 (dagTraceF m_694 s_694 8 f_694) l_694 0) s_694 8 = true := by decide +kernel
theorem nc_694 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_694 g_694 bds_694 0 (dagTraceF m_694 s_694 8 f_694) l_694) k = true := by omega
theorem lb_694 : LowerBin m_694 s_694 g_694 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_694 sub_694 gl_694 rc_694 nc_694

set_option maxRecDepth 10000 in
def packedNum_346 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00, 0xff00ff00, 0xff00ff00])
def m_695 : Nat := packedNum_346
set_option maxRecDepth 10000 in
def packedNum_347 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300, 0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_348 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00, 0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_349 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00, 0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_350 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0x0, 0xff00ff00])
def s_695 : List Nat := [packedNum_198, packedNum_347, packedNum_348, packedNum_349, packedNum_350, 0xff00ff00ff00ff00]
set_option maxRecDepth 10000 in
def packedNum_351 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xf00ff00, 0x3300ff00, 0x3000f00])
def g_695 : Nat := packedNum_351
def bds_695 : List (Nat × List Nat × Nat × Nat) := [(m_660, s_660, 6, g_660)]
theorem kn_695 : KnownBin bds_695 := by
  intro b hb; simp only [bds_695, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_660

theorem sub_695 : ∀ b ∈ bds_695, m_695 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_695, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_695 : ∀ b ∈ bds_695, canon b.1 g_695 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_695, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_695 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_695 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_695 : dagCheckRootsF m_695 g_695 bds_695 (dagRefF 0 (dagTraceF m_695 s_695 5 f_695) l_695 0) s_695 5 = true := by decide +kernel
theorem nc_695 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_695 g_695 bds_695 0 (dagTraceF m_695 s_695 5 f_695) l_695) k = true := by omega
theorem lb_695 : LowerBin m_695 s_695 g_695 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_695 sub_695 gl_695 rc_695 nc_695

set_option maxRecDepth 10000 in
def packedNum_352 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000, 0xffff0000, 0xffff0000])
def m_696 : Nat := packedNum_352
set_option maxRecDepth 10000 in
def packedNum_353 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000, 0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_354 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000, 0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_355 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000, 0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_356 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0x0, 0xffff0000])
def s_696 : List Nat := [packedNum_204, packedNum_353, packedNum_354, packedNum_355, packedNum_356, 0xffff0000ffff0000]
set_option maxRecDepth 10000 in
def packedNum_357 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xfff0000, 0x33ff0000, 0x3330000])
def g_696 : Nat := packedNum_357
def bds_696 : List (Nat × List Nat × Nat × Nat) := [(m_661, s_661, 6, g_661)]
theorem kn_696 : KnownBin bds_696 := by
  intro b hb; simp only [bds_696, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_661

theorem sub_696 : ∀ b ∈ bds_696, m_696 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_696, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_696 : ∀ b ∈ bds_696, canon b.1 g_696 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_696, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_696 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_696 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_696 : dagCheckRootsF m_696 g_696 bds_696 (dagRefF 0 (dagTraceF m_696 s_696 5 f_696) l_696 0) s_696 5 = true := by decide +kernel
theorem nc_696 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_696 g_696 bds_696 0 (dagTraceF m_696 s_696 5 f_696) l_696) k = true := by omega
theorem lb_696 : LowerBin m_696 s_696 g_696 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_696 sub_696 gl_696 rc_696 nc_696

set_option maxRecDepth 10000 in
def packedNum_358 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff, 0x0, 0xffffffff])
def m_697 : Nat := packedNum_358
set_option maxRecDepth 10000 in
def packedNum_359 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_360 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_361 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_362 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_363 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff, 0x0, 0xffff])
def s_697 : List Nat := [packedNum_359, packedNum_360, packedNum_361, packedNum_362, packedNum_363, 0xffffffff00000000]
set_option maxRecDepth 10000 in
def packedNum_364 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xfffffff, 0x0, 0x3330f7f])
def g_697 : Nat := packedNum_364
def bds_697 : List (Nat × List Nat × Nat × Nat) := [(m_673, s_673, 7, g_673)]
theorem kn_697 : KnownBin bds_697 := by
  intro b hb; simp only [bds_697, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_673

theorem sub_697 : ∀ b ∈ bds_697, m_697 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_697, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_697 : ∀ b ∈ bds_697, canon b.1 g_697 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_697, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_697 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_697 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_697 : dagCheckRootsF m_697 g_697 bds_697 (dagRefF 0 (dagTraceF m_697 s_697 7 f_697) l_697 0) s_697 7 = true := by decide +kernel
theorem nc_697 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_697 g_697 bds_697 0 (dagTraceF m_697 s_697 7 f_697) l_697) k = true := by omega
theorem lb_697 : LowerBin m_697 s_697 g_697 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_697 sub_697 gl_697 rc_697 nc_697

set_option maxRecDepth 10000 in
def packedNum_365 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff, 0xffffffff])
def m_698 : Nat := packedNum_365
set_option maxRecDepth 10000 in
def packedNum_366 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_367 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_368 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_369 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_370 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_371 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff])
def s_698 : List Nat := [packedNum_366, packedNum_367, packedNum_368, packedNum_369, packedNum_370, packedNum_371]
set_option maxRecDepth 10000 in
def packedNum_372 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33ffffff, 0x3330f7f])
def g_698 : Nat := packedNum_372
def bds_698 : List (Nat × List Nat × Nat × Nat) := [(m_678, s_678, 7, g_678)]
theorem kn_698 : KnownBin bds_698 := by
  intro b hb; simp only [bds_698, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_678

theorem sub_698 : ∀ b ∈ bds_698, m_698 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_698, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_698 : ∀ b ∈ bds_698, canon b.1 g_698 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_698, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_698 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_698 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_698 : dagCheckRootsF m_698 g_698 bds_698 (dagRefF 0 (dagTraceF m_698 s_698 7 f_698) l_698 0) s_698 7 = true := by decide +kernel
theorem nc_698 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_698 g_698 bds_698 0 (dagTraceF m_698 s_698 7 f_698) l_698) k = true := by omega
theorem lb_698 : LowerBin m_698 s_698 g_698 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_698 sub_698 gl_698 rc_698 nc_698

set_option maxRecDepth 10000 in
def packedNum_373 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])
def m_699 : Nat := packedNum_373
set_option maxRecDepth 10000 in
def packedNum_374 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_375 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_376 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_377 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_378 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff])
def s_699 : List Nat := [packedNum_317, packedNum_374, packedNum_375, packedNum_376, packedNum_377, packedNum_378, 0xffffffffffffffff]
set_option maxRecDepth 10000 in
def packedNum_379 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xfffffff, 0x33ffffff, 0x3330f7f])
def g_699 : Nat := packedNum_379
def bds_699 : List (Nat × List Nat × Nat × Nat) := [(m_562, s_562, 5, g_562), (m_563, s_563, 5, g_563), (m_566, s_566, 5, g_566), (m_567, s_567, 5, g_567), (m_571, s_571, 5, g_571), (m_574, s_574, 5, g_574), (m_593, s_593, 5, g_593), (m_594, s_594, 5, g_594), (m_596, s_596, 4, g_596), (m_605, s_605, 4, g_605), (m_660, s_660, 6, g_660), (m_661, s_661, 6, g_661), (m_670, s_670, 8, g_670), (m_671, s_671, 5, g_671), (m_672, s_672, 5, g_672), (m_673, s_673, 7, g_673), (m_674, s_674, 6, g_674), (m_675, s_675, 5, g_675), (m_676, s_676, 5, g_676), (m_677, s_677, 6, g_677), (m_678, s_678, 7, g_678), (m_680, s_680, 5, g_680), (m_683, s_683, 5, g_683), (m_684, s_684, 5, g_684), (m_691, s_691, 9, g_691), (m_692, s_692, 9, g_692), (m_693, s_693, 9, g_693), (m_694, s_694, 9, g_694), (m_695, s_695, 6, g_695), (m_696, s_696, 6, g_696), (m_697, s_697, 8, g_697), (m_698, s_698, 8, g_698)]
theorem kn_699 : KnownBin bds_699 := by
  intro b hb; simp only [bds_699, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_562
  · exact lb_563
  · exact lb_566
  · exact lb_567
  · exact lb_571
  · exact lb_574
  · exact lb_593
  · exact lb_594
  · exact lb_596
  · exact lb_605
  · exact lb_660
  · exact lb_661
  · exact lb_670
  · exact lb_671
  · exact lb_672
  · exact lb_673
  · exact lb_674
  · exact lb_675
  · exact lb_676
  · exact lb_677
  · exact lb_678
  · exact lb_680
  · exact lb_683
  · exact lb_684
  · exact lb_691
  · exact lb_692
  · exact lb_693
  · exact lb_694
  · exact lb_695
  · exact lb_696
  · exact lb_697
  · exact lb_698

theorem sub_699 : ∀ b ∈ bds_699, m_699 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_699, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_699 : ∀ b ∈ bds_699, canon b.1 g_699 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_699, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_380 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0007f, 0x40d801, 0x13600c12, 0x80446c02, 0xc230088e, 0x80413400, 0x61500846, 0x602c9b00, 0xb46c0594, 0x30069180, 0x104600da, 0xd01104c0, 0x491a0244, 0x5a088340, 0x22138152, 0x250442a0, 0x1827a0c1, 0x1a830918, 0x8a4d045, 0x98020c8, 0x7c9b03c, 0x46c0f956, 0x3e8e81f, 0x1250781b, 0x244ac12, 0xc0b83c11, 0xe1382709, 0x40f02724, 0x709c9b85, 0xd6b81394, 0xc04e8dc2, 0x3a470be2, 0xd81e24e1, 0xcc1f03c4, 0x6e199250, 0x6c1301e2, 0x370789d0, 0x392980f2, 0x3603c95c, 0x1dc6c0ec, 0x1b01e6ae, 0x89b07c, 0x48c2003e, 0x80d1840, 0x146101a5, 0x4546a01, 0xc9300455, 0xc2402e11, 0xe49c4826, 0xa12c1e08, 0x726e2392, 0x608e8dc4, 0x3a4713ca, 0x1c510b82, 0x4c2e08ed, 0x6c29d681, 0xac0f8024, 0x46159230, 0x566942b3, 0x260048dc, 0x123a16c, 0x9185d28c, 0x17ca7004, 0x49a2fa35, 0x491c5f, 0x24a18cae, 0xc6526c01, 0xd2e004d1, 0xa0082719, 0x40f86924, 0x41ac2a0d, 0xd08c3515, 0x30da4d86, 0x53461a92, 0x1c6a6943, 0xcd220d25, 0x9e39b441, 0xec590692, 0x441dc9a0, 0x774683b9, 0x220ee910, 0x3b2541d9, 0xd5076688, 0x1a4aa8ec, 0x28840056, 0x10091881, 0x25620ca6, 0x8068c40, 0x1ab10c53, 0xc34a4620, 0x25348909, 0xe1a5a311, 0xc29a4604])
set_option maxRecDepth 10000 in
def packedNum_381 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x79189388, 0x80640041, 0x109102a4, 0x4c131241, 0x6c491362, 0x248e8924, 0x44244129, 0x9904c4c0, 0x1b1304d8, 0x4c23a261, 0x4d09106e, 0x2791a13c, 0xa84883f, 0x144090a1, 0x1242881a, 0xa226851, 0x4a21424d, 0x850a3428, 0x2114a148, 0xc2ac2b12, 0xb26c5615, 0x315c0f0a, 0x5a362aca, 0x18b10785, 0x442b9569, 0x6c5a26c2, 0x6c0f4912, 0x3d2451b1, 0xb827c5c0, 0x36122d5c, 0x48b5b2ed, 0x8d0bd268, 0x2409297a, 0x26c60154, 0x180918c1, 0x34a301a3, 0x9026a60, 0xc9b18c55, 0xc6324631, 0xcd28c668, 0x4240a398, 0xc6886624, 0x212053cc, 0x813433cb, 0xd0d02886, 0x41221a08, 0xa867a443, 0x9ed10cf4, 0x5533daa1, 0xd948c481, 0x2b1b4530, 0x6cb46365, 0xd58dd298, 0x241231b2, 0x68c7014d, 0x1c453490, 0x83738927, 0xce50c800, 0xc2a1cc05, 0x7402439, 0xe4d0e826, 0x39d1a1c, 0x749073a4, 0x71cc094e, 0x78563bc1, 0x10e605a7, 0xcc0a9e41, 0x6e791253, 0xcc0f4e60, 0x253dc221, 0xf726a7c0, 0x2a1cc0fc, 0x730453ec, 0x494fd0ac, 0x3fc1e1fa, 0x68c7ea46, 0x204130fd, 0x243f5a5, 0xe60ae82, 0x892a0c9b, 0xc8403d39, 0x5590825, 0xd39893a1, 0xd4887312, 0xf9cc4dd0, 0x31573989, 0xb1114d87, 0x9493a231, 0x688a1643, 0x2a901152, 0x44455262, 0x146888a2, 0xac228d41])
set_option maxRecDepth 10000 in
def packedNum_382 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_383 : Nat := packedNum_380 + packedNum_381 * packedNum_382
set_option maxRecDepth 10000 in
def packedNum_384 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a35c451, 0x4f8e526a, 0x4791ea3c, 0x2a87293d, 0xa4449521, 0xa354889e, 0xd2149a90, 0x4a69ca51, 0xa9415439, 0x24d52924, 0x54a11aa5, 0x529e9424, 0xaa5c590e, 0x8235394a, 0x35312989, 0xc1ab2609, 0xb8984564, 0x6a971352, 0x5a4d6b42, 0x39268984, 0x271ca8d5, 0x9d94d4ec, 0x8dd3b47c, 0x4fc2e1ca, 0x47a9fa4c, 0xa84d50e5, 0xa4d39523, 0xd4526a72, 0x41f9ca93, 0xaa423500, 0x21554848, 0xc52c9380, 0xd088a603, 0xb29c0994, 0x6a365349, 0x514c07ca, 0x30aa2a41, 0x6caa0465, 0xac0f1542, 0x56550ab2, 0x590b8aa2, 0xa2a8969, 0xa624656c, 0x9995d098, 0x531a3298, 0x694b004c, 0x298d994c, 0xb6c58c36, 0x9638d8b1, 0xc12298da, 0xca593759, 0x4951692c, 0xc5a51aad, 0x96ccb604, 0xfad31996, 0x803452c9, 0x9571088b, 0xc49aae40, 0x8cb81545, 0xec931750, 0x3c5d492a, 0x7526abc0, 0x2b2f40f1, 0xbab565d5, 0x1317046a, 0x5c122afc, 0x6ccc004c, 0xae119970, 0x4652ca2, 0x58526ac2, 0x526b0a8d, 0xac215661, 0x25758928, 0x762522b1, 0xd098c223, 0x3b1a5318, 0x805c6112, 0xb1844aec, 0x11a3b251, 0xaeca5686, 0x2c5b1846, 0x576122bb, 0x994aaa59, 0xaab329b5, 0xccb6d665, 0x1314b46e, 0x67c1ab3c, 0x29acf04e, 0x33c9999e, 0x6c67a33, 0x1a42d8d2, 0xa353491b, 0xed403467])
set_option maxRecDepth 10000 in
def packedNum_385 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40d14b47, 0x66a9aa35, 0xb4aed536, 0xcb5c5b54, 0x736d6b9a, 0x15ae8d8d, 0xba373645, 0xdaa5b576, 0x6a9b5b52, 0x3452dadb, 0xb846adc0, 0x1b80249d, 0xde1646ec, 0x551bb07a, 0x6fc9b37c, 0x68cdf246, 0x3760fdbe, 0x95470cb2, 0x1c508edd, 0x49b38c57, 0x2e403d71, 0x919c825, 0xa7149bb9, 0xd2a8e293, 0xdb8a8ddc, 0x2b477151, 0xa1d12b8e, 0xed233a35, 0x9cea04d6, 0xa88e5d42, 0x5c6ed23b, 0xd8690ec1, 0x32376929, 0xddb4676d, 0x539dd09a, 0x775a73ba, 0x694ddb47, 0xbc4095bb, 0x92f6eda5, 0x9e548c00, 0x49bbcad1, 0xaf423500, 0x2539e909, 0x50049fbd, 0xd2a8f603, 0xabdc4b5e, 0x6a3d7b89, 0x51ed48af, 0xcc23bd85, 0x4afa35c7, 0xec0f5f32, 0x3d7cc9ab, 0xf847cfc0, 0xae3e651d, 0xf994b7ed, 0x511fd268, 0x7b11abfa, 0x48b0004d, 0x404135ec, 0x945809a7, 0x60508e00, 0x92ec0c91, 0xb0334581, 0xa8de066b, 0xc82c26c0, 0xd06b0594, 0xb41653a0, 0x5c5682da, 0x72110b90, 0x46b44225, 0x6905c5a8, 0xa8ee152, 0x5685c924, 0x174c90ba, 0x2ec0a91e, 0xdb5d86c, 0x49205497, 0x8792343c, 0x68f0f455, 0xc4417605, 0x5688892e, 0x62508b11, 0x519c455a, 0xe00a3700, 0x21362908, 0xf8aca2c5, 0x928f1484, 0x2c525362, 0x494f8bc2, 0x94014771, 0xc9234644, 0x7f192648, 0x6c0d4014, 0x8d9aa4])
set_option maxRecDepth 10000 in
def packedNum_386 : Nat := packedNum_384 + packedNum_385 * packedNum_382
set_option maxRecDepth 10000 in
def packedNum_387 : Nat := 0x0 + packedNum_382 * packedNum_382
set_option maxRecDepth 10000 in
def packedNum_388 : Nat := packedNum_383 + packedNum_386 * packedNum_387
set_option maxRecDepth 10000 in
def f_699 : Nat → Nat × Nat := unpackForestF packedNum_388 10 11
set_option maxRecDepth 10000 in
def packedNum_389 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2f0001, 0x3a5020d, 0x4a00443, 0x4a004a0, 0x50004a3, 0x5030500, 0x5600560, 0x5630560, 0x62705c3, 0x7600703, 0x7630760, 0x7c007c0, 0x84007c4, 0x8400840, 0x8a20843, 0xa2408ea, 0xaa00aa0, 0xaa00aa0, 0xb000aa3, 0xb070b00, 0xbe00be0, 0xc000be1, 0xc010c00, 0xc210c20, 0xc400c40, 0xc620c41, 0xca00ca0, 0xce00ca2, 0xce60ce0, 0xdc40da1, 0xe610e41, 0xee00e83, 0xfc00ee7, 0x10230fc3, 0x10c51082, 0x11ca1163, 0x13401302, 0x13421340, 0x13801380, 0x13a61381, 0x14831461, 0x14e414e0, 0x15811561, 0x164115a5, 0x16801661, 0x16831680, 0x170216e1, 0x17451740, 0x180117e1, 0x18231820, 0x18a21881, 0x18ec18e0, 0x1aa81a62, 0x1c611ba6, 0x1c831c80, 0x1ce01ce0, 0x1d211ce2, 0x1d651d41, 0x1e211e01, 0x1ee41e45, 0x1f601f60, 0x1f601f60, 0x1f811f61, 0x1fc11fa1, 0x21021fe9, 0x21442140, 0x21c221c0, 0x22802204, 0x22882280, 0x23812380, 0x24c023a9])
set_option maxRecDepth 10000 in
def packedNum_390 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24e024c1, 0x25ea24e8, 0x27a12724, 0x27c127c0, 0x27e027e0, 0x286127e4, 0x28812880, 0x28a028a0, 0x292028a4, 0x29252920, 0x2a4029c4, 0x2a402a40, 0x2a412a40, 0x2a812a61, 0x2ac82aa1, 0x2be02bc1, 0x2c402be3, 0x2c432c40, 0x2ca02ca0, 0x2ce12ca2, 0x2dc12d06, 0x2ec12de7, 0x2ee12ee0, 0x2f022f00, 0x2f402f40, 0x2fe22f45, 0x30423021, 0x30a13081, 0x316230c5, 0x31c231a1, 0x32213201, 0x32e13245, 0x33263301, 0x348133e5, 0x34c134a1, 0x350234e1, 0x35823542, 0x360835c2, 0x37813704, 0x37c437a1, 0x38613841, 0x39623887, 0x3aa239a8, 0x3b113ae1, 0x3f053d2f, 0x3fe03fa2, 0x3fe13fe0, 0x40014000, 0x40234020, 0x40804080, 0x40c14082, 0x40e140e0, 0x41234101, 0x41a04181, 0x41c341a1, 0x42294220, 0x43434340, 0x43a043a0, 0x43c043a1, 0x43e043c1, 0x444043e3, 0x45414448, 0x45604560, 0x45614560, 0x45804580, 0x45a34581, 0x46004600, 0x4745460a, 0x480147e1, 0x48234820, 0x48c24882])
set_option maxRecDepth 10000 in
def packedNum_391 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_392 : Nat := packedNum_389 + packedNum_390 * packedNum_391
set_option maxRecDepth 10000 in
def packedNum_393 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x49214901, 0x4a014946, 0x4a454a21, 0x4b614ae4, 0x4b824b80, 0x4be24bc1, 0x4ce44c26, 0x4d614d60, 0x4da24d81, 0x4e814de5, 0x50254eac, 0x50e350c1, 0x51845142, 0x52205201, 0x52225220, 0x528a5261, 0x53c253c0, 0x54235401, 0x54805480, 0x54c15482, 0x554854e3, 0x56435640, 0x56e056a2, 0x56ed56e0, 0x5a04588c, 0x5aa05a81, 0x5ac05aa1, 0x5ae05ac1, 0x5c005ae9, 0x5c605c03, 0x5c615c60, 0x5c815c80, 0x5ca55ca0, 0x5d625d41, 0x5e205da4, 0x5e845e23, 0x5f205f01, 0x5f225f20, 0x5f895f61, 0x60e060a2, 0x616060e4, 0x61a06162, 0x62a261a8, 0x630062e1, 0x63286301, 0x64406421, 0x64a06443, 0x650064a3, 0x65006500, 0x65816504, 0x662165a4, 0x66616641, 0x6826668d, 0x68e068e0, 0x690668e1, 0x69c169c0, 0x69e769e0, 0x6b236ac3, 0x6c006b84, 0x6ca16c05, 0x6d616cc5, 0x6e006d84, 0x6e0a6e00, 0x6f626f41, 0x6fe16fa2, 0x71e6700f, 0x72a072a0, 0x732172a4, 0x73a07343, 0x73a073a0, 0x73c073a1])
set_option maxRecDepth 10000 in
def packedNum_394 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x744073c4, 0x74607441, 0x7602746d, 0x76417640, 0x76e07664, 0x76ea76e0, 0x78617822, 0x79007884, 0x79517902, 0x7ba17b62, 0x7c837bc6, 0x7d027ce1, 0x7d657d41, 0x7e6f7e03, 0x80a08043, 0x81a180a8, 0x81c081c0, 0x81c181c0, 0x81e081e0, 0x820381e1, 0x82608260, 0x83a2826a, 0x83e183e0, 0x84608403, 0x84628460, 0x84c984a1, 0x860085e1, 0x86038600, 0x87608668, 0x87c28763, 0x88008800, 0x89088808, 0x8a208a01, 0x8b258a28, 0x8c408bc4, 0x8c618c41, 0x8cca8c82, 0x8e418e02, 0x8f218e66, 0x90218f47, 0x90419040, 0x90629060, 0x90a090a0, 0x918290a7, 0x92c291c8, 0x932d9301, 0x960294ca, 0x96619641, 0x96cf9682, 0x992698a4, 0x99e099e0, 0x9a0399e1, 0x9a609a60, 0x9a619a60, 0x9a849a80, 0x9b009b00, 0x9b2a9b01, 0x9ca19c62, 0x9d409cc4, 0x9d809d42, 0x9f229d8d, 0x9f849f61, 0xa000a000, 0xa015a000, 0xa2e9a2a2, 0xa424a401, 0xa4e9a4a2, 0xa624a601, 0xa741a6a5, 0xa762a760, 0xa841a7a5, 0xa862])
set_option maxRecDepth 10000 in
def packedNum_395 : Nat := packedNum_393 + packedNum_394 * packedNum_391
set_option maxRecDepth 10000 in
def packedNum_396 : Nat := 0x0 + packedNum_391 * packedNum_391
set_option maxRecDepth 10000 in
def packedNum_397 : Nat := packedNum_392 + packedNum_395 * packedNum_396
set_option maxRecDepth 10000 in
def packedNum_398 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0007f, 0x8d009c01, 0x3723c17, 0x54707e72, 0x893a9415, 0xef212f6e, 0x64fde726, 0x3810a2bd, 0x846f13a3, 0xfc628ee2, 0x10368d51, 0x901008c0, 0xfc9b03a1, 0xa8221460, 0xaa8d8462, 0x3a1691b8, 0x5e48c2e2, 0x250c491c, 0x33347191, 0x11803048, 0x282a00e, 0x68c07246, 0x84d80f, 0x23a0151b, 0x826803, 0x51a00a51, 0xc0593602, 0xa8d80c28, 0x40201a01, 0xb0a80284, 0xa0080900, 0x68540241, 0xd01104c0, 0x58270280, 0x6a0b8540, 0x1e9141b4, 0x34071268, 0x4288091, 0x928268d0, 0xa92d024, 0x4941326a, 0x349a830, 0x48c0c93d, 0x240901a, 0x5404c22, 0x150880c, 0x81303215, 0x81183607, 0x249c2608, 0x70c89b06, 0x72741a93, 0xb8708dc3, 0xeb570e92, 0x581f26c1, 0x851b0405, 0x4a1123a0, 0x424d4242, 0x170952b0, 0x2804e138, 0x9b85249c, 0x161470ac, 0x91c2e46e, 0xa81e060, 0x8b016b5c, 0x4e1502f, 0x1250cc1f, 0x360981a, 0xc1205015, 0x81203407, 0x21502108, 0xc0d09a05, 0xa0881c94, 0x20400902, 0xd86c0b02, 0x703c8d81, 0xb42605ad, 0x88128340, 0x7c1b0300, 0x3e00c120, 0x1108c200, 0x2303c190, 0x21346105, 0xd043694, 0x1022024, 0x480f864, 0x260d005, 0x3408432, 0x8220c803, 0x1a00e09, 0xa1186405, 0x49144546, 0x40201208, 0x40c80484, 0xb0140982, 0x305405c1, 0x9c4724c1, 0x30950944, 0x6e269371, 0xa091c4e4, 0x2e149a38, 0x4926c240, 0x320960f0, 0x1406409c, 0xd00b048, 0x3422030, 0x24814864, 0x9e53049, 0x240a82a, 0x510b806, 0x81a05619])
set_option maxRecDepth 10000 in
def packedNum_399 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82985c06, 0x95a02e0c, 0xc0be2c0a, 0x607c1784, 0x308e5505, 0xc34615d2, 0x50596942, 0x24aa0901, 0xe82d84c1, 0x94590310, 0x4612c2a0, 0x4c4a82e9, 0xa7064190, 0x3023517c, 0x9345848a, 0xcc320c2, 0xe81a064, 0xc657035, 0x64134b2, 0x8370c81b, 0x81a0ca4d, 0x80d84403, 0x1d00f0a, 0x41049a07, 0x22a82294, 0xa09c5904, 0x24415d1, 0x70584a83, 0xe4320ce9, 0x2c279540, 0xd2494020, 0x471549a8, 0x7529e391, 0x230fe554, 0x45b46221, 0xf803028, 0x1b0aa0d4, 0x68c37a46, 0xe2d2870, 0x82e1ac2a, 0x86d08c35, 0xa0dc4d, 0x83715401, 0xc0500502, 0x401c0a00, 0x4a839a4, 0xa0e8d107, 0x4014161a, 0x90090280, 0xed220ec5, 0x883e2541, 0xfcd507d6, 0x441dc9a0, 0x794683c1, 0xaa0f4910, 0x3c1541dc, 0x550792a8, 0x280a0f4, 0x24840056, 0x8e4d06c, 0x2461d8a7, 0x8844ac41, 0xdab10ad1, 0x83681421, 0x60508128, 0xc1249201, 0x32983c13, 0x20180508, 0x68142042, 0xf06e2480, 0x18a60f44, 0x9c070162, 0xae494890, 0x3d1cc9a8, 0x7028a3e1, 0xaa914534, 0x41954208, 0x1380f02c, 0x1bc92918, 0x27a3a135, 0x8b05147e, 0x955234a6, 0x8e49c42, 0x3210c55, 0xa5f92524, 0x651cc526, 0x5338a799, 0xf48c6c15, 0xa9c2d18d, 0xb8252440, 0xfc9d06e4, 0xa8229400, 0x6c598572, 0x6e8d8b52, 0x5b2e9ab9, 0x920885e3, 0x1b1284d8, 0x4b23a255, 0x1109304c, 0x26022126, 0x46c4d136, 0x1388e89b, 0x84426413, 0x9e2684c, 0xd1a12a51, 0x84da4427, 0xc4d0a10a, 0x429ca214, 0x94885423, 0xa144090a, 0x212428c1])
set_option maxRecDepth 10000 in
def packedNum_400 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_401 : Nat := packedNum_398 + packedNum_399 * packedNum_400
set_option maxRecDepth 10000 in
def packedNum_402 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10a52685, 0x8c221441, 0x88520442, 0x24050a50, 0x3e260121, 0xab0ac508, 0xa315a4d8, 0x582362bc, 0x570b248c, 0x2640a158, 0x785182c, 0x126050ae, 0x83c29416, 0xab08858, 0x1a1689b, 0xa4d0152b, 0xe0b49e04, 0xd2541a94, 0xd08a5b03, 0xa95c110a, 0xf8252500, 0xd4a905a4, 0xe01e9360, 0x7c580452, 0x62110b92, 0x342ed361, 0xbe4685e9, 0xaa122190, 0x61246300, 0xd28c368c, 0x2482a188, 0xa860936, 0x12819093, 0x864304aa, 0x960c84a, 0x8aa12e19, 0xc6424631, 0x4d28c968, 0x62602a19, 0x90a86393, 0xa1341909, 0xd86431ca, 0xd09c0c84, 0x312213a1, 0x8861a543, 0x92d50cd6, 0x64278321, 0xa00e84f8, 0x2219e590, 0x6aa54351, 0xd50d6688, 0x284321ae, 0x28868134, 0x1a48d0d1, 0x5434d22, 0xa30a851, 0x42a14815, 0x85306429, 0xe190d02a, 0x4344aa14, 0x22a85406, 0xa152190d, 0x506434ca, 0xd0c02485, 0x3ca718c4, 0xac6ca463, 0xb8d18db4, 0x64379ab1, 0xc7248568, 0xa61a24f0, 0x57054368, 0x190af0c8, 0x30492160, 0x2986993c, 0x162150dd, 0x8642c832, 0x4c824a5a, 0x49e9984d, 0xa6194535, 0x2554e029, 0x42d8321b, 0x70c86d15, 0xa984494b, 0xb93d3349, 0x34c928a6, 0x70aa9c45, 0xc871a4e3, 0xba550b80, 0x162e4321, 0xe50c8080, 0x9aa2649c, 0x9013d474, 0x51c5e28a, 0x49ca6a4c, 0x2aa9694f, 0xa748d52f, 0xa3d4f91b, 0xc8b48aa0, 0x126a8691, 0xea324f51, 0xc094e602, 0x53c4169d, 0x506e1903, 0xf9ec0f4f, 0xe0453e81, 0x95050ae7, 0x2c93a0e4, 0x6e8612d4, 0x1e4fd0e2, 0x54440aba, 0xea268738])
set_option maxRecDepth 10000 in
def packedNum_403 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x201d68d0, 0x76a483b1, 0x4c0e8048, 0x3a0221d2, 0x5c74844, 0x9e0158ef, 0x443ac9a, 0x4f424a79, 0xc221e605, 0xc1983c3c, 0xe1103304, 0x53e49a9e, 0x80887c02, 0x21de0d0f, 0xd8540cc2, 0xb0e702c7, 0xdc1e1e40, 0xac7d83e3, 0xfc494fd0, 0x46401231, 0x369480b, 0x161d0051, 0x7f83c3e0, 0x9102098, 0x3c012208, 0x4d87e844, 0x9d405506, 0x82d0d012, 0x4eb06a7c, 0x822a100f, 0xc8492e3f, 0xe1110a2a, 0x4435221f, 0xa2488493, 0x62229b10, 0x881444a3, 0x90e60e80, 0x61222285, 0x8837a544, 0x34d41196, 0x58161aa2, 0x1c6b88db, 0x9a1ce191, 0x37144454, 0x93116480, 0x3a02a22e, 0x2874854, 0x1d419012, 0x814454aa, 0xeb0c809, 0x8aa1d819, 0x87686445, 0x8051172a, 0xe3b83202, 0x446a8f13, 0x2a3e8f47, 0x78644652, 0x90150287, 0x84aa1e21, 0x8a922354, 0x4a9347e4, 0x253c82a2, 0x7a26a911, 0x2a2464f4, 0x7a0643cc, 0x551222a8, 0x3d43a246, 0xc82f94c, 0xbe4d8f6, 0xa354a0aa, 0x51c47a95, 0xc2a25891, 0xa949253d, 0x44d51725, 0x43e02a25, 0x90c89495, 0xa254550f, 0xd0740580, 0x511e2887, 0xb8b20be5, 0x287d8644, 0xf8190170, 0x3c450931, 0x28298909, 0x1aa5c539, 0x42a454c1, 0xd593249a, 0x4d22b266, 0x289c45a, 0x1fc19018, 0x13c45492, 0x13129895, 0x40a1fe15, 0x88b93c06, 0x40512329, 0x44003203, 0x52b88086, 0x426c9713, 0x10544deb, 0xd1030c88, 0x102a2724, 0x9c0d8164, 0xe1913b0, 0x3546092a, 0x2c27a301, 0xa6a32515, 0x981554f0, 0x1913d47c, 0x4c4aa210, 0xb884864, 0x2161d13f])
set_option maxRecDepth 10000 in
def packedNum_404 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1])
set_option maxRecDepth 10000 in
def packedNum_405 : Nat := packedNum_402 + packedNum_403 * packedNum_404
set_option maxRecDepth 10000 in
def packedNum_406 : Nat := 0x0 + packedNum_400 * packedNum_404
set_option maxRecDepth 10000 in
def packedNum_407 : Nat := packedNum_401 + packedNum_405 * packedNum_406
set_option maxRecDepth 10000 in
def packedNum_408 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6450126, 0x1426a886, 0xc2e21a15, 0x8870744f, 0x80588e49, 0xd5149a83, 0xf28a8e13, 0xaa4a5351, 0x72364c8a, 0xd14048c4, 0xf52221e1, 0x6a472544, 0x92915484, 0x2e0740b2, 0xe506c480, 0x9ba9649c, 0xb793f5a0, 0x55d8328a, 0x6751bb30, 0x4aed4a3f, 0xb68d5dad, 0x146ddad, 0x970580f, 0x41f2980f, 0x87304654, 0x8919532a, 0x6579332b, 0x1694afb4, 0x52c4d996, 0x6844599b, 0xd94f26ca, 0xb51d2a08, 0x88a70263, 0xa41514e0, 0x2c2600e2, 0x5205ca68, 0x231ce0d9, 0xaa936550, 0x959572ac, 0x5692d2b0, 0x48a701c, 0x2ac0f0e8, 0x8145642e, 0x1f028ad, 0x81a29e0b, 0x8ae84c3a, 0xc111552a, 0x40800a2a, 0x1028ab94, 0xa1360b02, 0x4c3ac1, 0xb022028b, 0x701e1da0, 0x88b186c2, 0xc8db1582, 0x34596362, 0x67048ac8, 0x222b4551, 0x1181456c, 0xd09d05c, 0xc8221dc, 0x46ab4966, 0x2be9156b, 0x4665b5b3, 0xf0048b7, 0xa2d495, 0x84f82c09, 0x81303406, 0x40940a2d, 0x5cb515, 0x22e00d0a, 0xa1543c42, 0x157d46ab, 0x5b32fe9, 0x88c14666, 0xe64d5710, 0x445c812a, 0xa103cb90, 0x1a2e2090, 0xba8463c8, 0x4d57724a, 0x5ed2b2f2, 0x498be356, 0x14807176, 0x3c3cc12, 0xa5038bc, 0x81e2e409, 0x85402c5e, 0xc130f406, 0x45dcaa2f, 0x9058bc04, 0x62e60d0a, 0xc9546002, 0x117a088b, 0xf0a22f65, 0x5c130145, 0xf80d8aa0, 0x26610231, 0x7427ca99, 0x1bb10559, 0xc7a47631, 0xd1d914ae, 0x655abb26, 0x2ccbc57, 0xaea0b954, 0x2356149a, 0x50148ac3, 0x81630e93, 0xc5581e5d, 0x2514fd04])
set_option maxRecDepth 10000 in
def packedNum_409 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd560aab1, 0xb48ac515, 0xa1580718, 0x802c0a40, 0x30fe0685, 0x549231a1, 0x98bc93c5, 0xac0518e2, 0x3c5e8162, 0xb1038150, 0x1e1fe090, 0x158140a8, 0x110b2058, 0x6402e30a, 0x24816014, 0x31255157, 0x46c560b2, 0x2d028c9, 0x1a05c05, 0x8c304440, 0x95a1010a, 0x40bc0a32, 0xc2781801, 0x63165517, 0x982e658b, 0xd90506c5, 0x20a22d24, 0xcacca556, 0x349b5624, 0x6566daab, 0x9c6dab73, 0x16312511, 0xc51442d0, 0x5116a268, 0x4181a316, 0x581c016, 0x20e0d0b7, 0x4c42c1b, 0x5a009ccf, 0xc9aab849, 0xabf93d5a, 0x25355f28, 0x6630aab4, 0x38ccd126, 0xab4f1a9a, 0x60255740, 0xd58005ab, 0xe41eb3e0, 0x58c68450, 0x100d0b80, 0x540e4262, 0xa048c71, 0xb63481b1, 0xd346c694, 0xd1a8068, 0x43022354, 0x6ccd5b54, 0x21a0d1ac, 0x360e80b, 0x55e24a88, 0x4aab2251, 0xab116566, 0x48d9ae2d, 0x56bdacb4, 0x6dad1b6, 0x73631b1b, 0xd8146ce3, 0xd1928d81, 0xf00b2220, 0x8a890360, 0x24535b22, 0x2e0f40b3, 0x6d26a5d0, 0xa2b044f5, 0xcd955654, 0x5b56e2ca, 0x68d32b6a, 0x28db26d, 0x32c5103e, 0x2e2ec16, 0x5b80685e, 0xd32b728d, 0x85f02c6b, 0xe054bd07, 0xd1a41287, 0x506a6282, 0xeb760dc5, 0x103f6f41, 0x951308ee, 0x10aa2961, 0x8ee9a467, 0xb4929d74, 0x47771a33, 0xe1694f03, 0x1e3c6d2d, 0xde164158, 0xd848058, 0x530320ac, 0x48cdf154, 0x382d19c0, 0x2646da5, 0x94d0a824, 0x82a37e4d, 0x8a786453, 0x191bf2a, 0x41000a2a, 0x60883502, 0x22a21d05, 0x581470cb, 0x90480683, 0xb00aaa41])
set_option maxRecDepth 10000 in
def packedNum_410 : Nat := packedNum_408 + packedNum_409 * packedNum_400
set_option maxRecDepth 10000 in
def packedNum_411 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4a6301d1, 0x7809c470, 0x2f6f816b, 0x1406ee18, 0x2ab8a11d, 0xe393654c, 0x4e9cb26e, 0x7391bb98, 0x68ee7a3b, 0xda051d0, 0x15c55032, 0x44902ae3, 0x412b7e07, 0xa3703545, 0xa155c807, 0x672494aa, 0x60a8e524, 0x239a5515, 0x51347252, 0xa1d12b8e, 0x40aba55, 0x5a2b8251, 0x300d5c00, 0x4d1bc22a, 0x5c0caea0, 0xaa3aa539, 0xeb23971c, 0x5515d0c8, 0x724aa390, 0x2c8ec15c, 0x3b2d21cb, 0xa64730aa, 0x5cd288ed, 0x1288405, 0xa6482d1c, 0x1151906, 0x5774268b, 0xe29caf86, 0x23bed39d, 0xc15c5803, 0x21ce2c8e, 0xc0abbed, 0x5af10251, 0xe20d51b0, 0x653281e8, 0xdf48ab08, 0xb23b2d15, 0xeb35473c, 0x919df8a8, 0x799a33ca, 0x4e22015, 0x9960bc72, 0x454741a, 0x5680ca2f, 0x122bd08d, 0xa2281577, 0xa0b47304, 0x51801a99, 0x909a3a04, 0x72d6195e, 0x60647a8a, 0xbc7504eb, 0xb01a99c0, 0xca900457, 0xe45516f0, 0x457fd1ab, 0x700c900a, 0x1abda551, 0xf823d1f5, 0x151f148a, 0x1e492ae2, 0x26af712d, 0x2e4151ef, 0x8647b8aa, 0xdef2a8b9, 0xc0f8ec05, 0xaf682533, 0x611d2106, 0x55d02abe, 0x726afa92, 0x5bf451df, 0xa8647f0a, 0x51f46b8b, 0xdc0aaec1, 0x4a6901d1, 0xf20d5220, 0x557d81e8, 0x780a8bb8, 0xe8f0055, 0xf782534c, 0xf47a06a, 0x5e42abf0, 0xa8fca3e, 0x3f6d717a, 0x1447f49a, 0x47b04aff, 0x1a9ac0b, 0xa3e84549, 0xa1960009, 0x47d4aa2f, 0x62a8bf06, 0x68f8095f, 0x883535c1, 0x347e08af, 0xfc32c041, 0x9cfb9545, 0x192036, 0x547e0aa3, 0x4602afc9, 0x178fe09c, 0x97837360])
set_option maxRecDepth 10000 in
def packedNum_412 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1560508e, 0x71093306, 0x46ef913e, 0xc2c8ee0a, 0xa4b86923, 0xa2168f0e, 0x3210009, 0xce292661, 0xc915f327, 0xd21d2ac0, 0x868b03a5, 0xea68d560, 0x824825a, 0x91850c84, 0x183238c4, 0x78c38646, 0x9c055f42, 0x2d208128, 0x3006a6e0, 0x2690a115, 0xc606582c, 0x499c7248, 0x7dc9e396, 0x29d0614c, 0x41ed5a0e, 0x45a8422b, 0x18d0c90a, 0x9e39049, 0xa2794c7e, 0xa0748302, 0x54c4129b, 0xf07b0683, 0x231c1544, 0x885c7289, 0xa2122b90, 0x549a4275, 0x690b9248, 0x30959cc2, 0x24865324, 0x5002ae69, 0x16908094, 0x3045378, 0x174870ab, 0x63c32c36, 0x6aafd13e, 0x438d7610, 0x641440a, 0x1fb278c8, 0xa743c49, 0xb0fa467f, 0xc4f2208a, 0x57f4a63f, 0x306a2901, 0xac101153, 0x105d4d02, 0x99930cb1, 0x3d1aba04, 0xab102498, 0x46976104, 0x69892b44, 0x53029135, 0x923295a0, 0x2a015744, 0x1362508a, 0x74893328, 0x4a33017, 0x9c20b488, 0x374e81a, 0x54907a9f, 0x42391611, 0xf1504d8a, 0xa1962c09, 0x774c92b3, 0x625aeb92, 0xebd04d5e, 0xe1458049, 0x362d28ee, 0xc0a7c5c5, 0x99051558, 0x809708c0, 0x464fc1b2, 0x9e0c8460, 0x9aba8495, 0x113d7a4, 0x5362b28b, 0x82caa8ce, 0x48cf864, 0x2760d089, 0x742302a, 0x1de298d0, 0x812bb2d7, 0xa7102d22, 0xe1153c06, 0x519c26c5, 0x824cd086, 0xa3bc519d, 0x6954830a, 0xd1d52490, 0x78aa3d44, 0x4b071647, 0xb44d6322, 0x46858aab, 0x344c919a, 0x92c2e552, 0xc94576c, 0x1163606b, 0x6a432a82, 0x6a919a35, 0xb5419237, 0x8555081a, 0xd5])
set_option maxRecDepth 10000 in
def packedNum_413 : Nat := packedNum_411 + packedNum_412 * packedNum_404
set_option maxRecDepth 10000 in
def packedNum_414 : Nat := packedNum_410 + packedNum_413 * packedNum_406
set_option maxRecDepth 10000 in
def packedNum_415 : Nat := 0x0 + packedNum_404 * packedNum_404
set_option maxRecDepth 10000 in
def packedNum_416 : Nat := 0x0 + packedNum_406 * packedNum_415
set_option maxRecDepth 10000 in
def packedNum_417 : Nat := packedNum_407 + packedNum_414 * packedNum_416
set_option maxRecDepth 10000 in
def l_699 : Nat → Nat → Option Nat := unpackLinksF packedNum_397 packedNum_417 16 5 11 10 6
set_option maxHeartbeats 0 in
theorem rc_699 : dagCheckRootsF m_699 g_699 bds_699 (dagRefF 568 (dagTraceF m_699 s_699 10 f_699) l_699 0) s_699 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_699_0 : treeBlockF 0 16 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_699_1 : treeBlockF 16 32 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_699_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_699_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_2 : treeBlockF 32 48 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_1 (fun _ h1 h2 => treeBlockF_at nb_699_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_3 : treeBlockF 48 64 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_2 (fun _ h1 h2 => treeBlockF_at nb_699_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_4 : treeBlockF 64 80 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_3 (fun _ h1 h2 => treeBlockF_at nb_699_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_5 : treeBlockF 80 96 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_4 (fun _ h1 h2 => treeBlockF_at nb_699_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_6 : treeBlockF 96 112 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_5 (fun _ h1 h2 => treeBlockF_at nb_699_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_7 : treeBlockF 112 128 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_6 (fun _ h1 h2 => treeBlockF_at nb_699_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_8 : treeBlockF 128 144 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_7 (fun _ h1 h2 => treeBlockF_at nb_699_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_9 : treeBlockF 144 160 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_8 (fun _ h1 h2 => treeBlockF_at nb_699_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_10 : treeBlockF 160 176 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_9 (fun _ h1 h2 => treeBlockF_at nb_699_10 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_11 : treeBlockF 176 192 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_10 (fun _ h1 h2 => treeBlockF_at nb_699_11 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_12 : treeBlockF 192 208 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_11 (fun _ h1 h2 => treeBlockF_at nb_699_12 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_13 : treeBlockF 208 224 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_12 (fun _ h1 h2 => treeBlockF_at nb_699_13 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_14 : treeBlockF 224 240 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_13 (fun _ h1 h2 => treeBlockF_at nb_699_14 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_15 : treeBlockF 240 256 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_14 (fun _ h1 h2 => treeBlockF_at nb_699_15 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_16 : treeBlockF 256 272 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_15 (fun _ h1 h2 => treeBlockF_at nb_699_16 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_17 : treeBlockF 272 288 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_16 (fun _ h1 h2 => treeBlockF_at nb_699_17 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_18 : treeBlockF 288 304 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_17 (fun _ h1 h2 => treeBlockF_at nb_699_18 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_19 : treeBlockF 304 320 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_18 (fun _ h1 h2 => treeBlockF_at nb_699_19 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_20 : treeBlockF 320 336 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_19 (fun _ h1 h2 => treeBlockF_at nb_699_20 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_21 : treeBlockF 336 352 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_20 (fun _ h1 h2 => treeBlockF_at nb_699_21 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_22 : treeBlockF 352 368 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_21 (fun _ h1 h2 => treeBlockF_at nb_699_22 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_23 : treeBlockF 368 384 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_22 (fun _ h1 h2 => treeBlockF_at nb_699_23 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_24 : treeBlockF 384 400 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_23 (fun _ h1 h2 => treeBlockF_at nb_699_24 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_25 : treeBlockF 400 416 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_24 (fun _ h1 h2 => treeBlockF_at nb_699_25 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_26 : treeBlockF 416 432 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_25 (fun _ h1 h2 => treeBlockF_at nb_699_26 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_27 : treeBlockF 432 448 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_26 (fun _ h1 h2 => treeBlockF_at nb_699_27 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_28 : treeBlockF 448 464 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_27 (fun _ h1 h2 => treeBlockF_at nb_699_28 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_29 : treeBlockF 464 480 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_28 (fun _ h1 h2 => treeBlockF_at nb_699_29 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_30 : treeBlockF 480 496 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_30 : ∀ k, 0 ≤ k → k < 496 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_29 (fun _ h1 h2 => treeBlockF_at nb_699_30 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_31 : treeBlockF 496 512 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_31 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_30 (fun _ h1 h2 => treeBlockF_at nb_699_31 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_32 : treeBlockF 512 528 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_32 : ∀ k, 0 ≤ k → k < 528 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_31 (fun _ h1 h2 => treeBlockF_at nb_699_32 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_33 : treeBlockF 528 544 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_33 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_32 (fun _ h1 h2 => treeBlockF_at nb_699_33 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_34 : treeBlockF 544 560 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_34 : ∀ k, 0 ≤ k → k < 560 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_33 (fun _ h1 h2 => treeBlockF_at nb_699_34 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_699_35 : treeBlockF 560 568 (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) = true := by decide +kernel
theorem nj_699_35 : ∀ k, 0 ≤ k → k < 568 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := block_join nj_699_34 (fun _ h1 h2 => treeBlockF_at nb_699_35 h1 h2)
theorem nc_699 : ∀ k, 0 ≤ k → k < 568 → (dagCheckNodeF m_699 g_699 bds_699 568 (dagTraceF m_699 s_699 10 f_699) l_699) k = true := nj_699_35
theorem lb_699 : LowerBin m_699 s_699 g_699 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_699 sub_699 gl_699 rc_699 nc_699

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_699

def wg : List Gate := [⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [13, 16]⟩]
def witness : Circuit := ⟨wg, 17⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_109360__k11
theorem PEqualNP.Outside.V_meta_109360__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336029561479584525055564776344700059648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (336029561479584525055564776344700059648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_109360__k11.witness, PEqualNP.Outside.V_meta_109360__k11.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_109360__k11.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_109360__k11.size_from_lowerBin_plain PEqualNP.Outside.V_meta_109360__k11.targetTable 11 PEqualNP.Outside.V_meta_109360__k11.root_lb
