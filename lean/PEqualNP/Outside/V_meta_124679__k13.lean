import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124679__k13

/- The live-input restriction proof is adapted from rburgt's PR 137797 and the packed search from bose317's V_meta_124620__k12 under Apache 2.0. The submatrix choices, numerical checks, and circuit below are for this table. -/

theorem engine_credit_bose317_V_meta_124620_k12_Apache2 : True := trivial

def bigNat_0 : Nat := 0x7fffffffffffffff
def bigNat_1 : Nat := 0x8000000000000000
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (0x3fffffffffffffff) 64) 0xffffffffffffffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (0x3fffffffffffffff) 64) 0x8000000000000000
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (0x8210449190) 64) 0x780
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (0x3e04202100104000) 64) 0x7e00000000000000
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f
def bigNat_14 : Nat := Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000
def bigNat_15 : Nat := Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 63
def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1
def M2 : ℕ := bigNat_2
def NGOAL : ℕ := bigNat_3
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def rows2P : List (Fin 6 × Fin 6) := [(0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (1,0), (1,0), (1,0), (1,0), (2,0), (2,0), (2,2), (2,2), (2,2), (2,3), (2,3), (2,3), (2,4), (2,4), (2,4), (2,5), (2,5), (2,5), (3,0), (3,0), (3,0), (3,0), (3,3), (3,3), (3,3), (3,3), (3,3), (3,5), (3,5), (3,5), (3,5), (3,5), (4,1), (4,1), (4,1), (4,1), (4,1), (4,1), (4,1), (4,1), (4,2), (4,2), (4,2), (4,2), (4,2), (4,4), (4,4), (4,4), (4,4), (4,4), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (0,0), (0,1), (0,2), (0,4), (0,5), (1,3), (4,3), (0,0), (1,1), (1,2), (4,0), (2,1), (4,0), (1,2), (3,2), (5,2), (1,3), (2,1), (4,3), (1,4), (2,1), (5,4), (0,5), (1,5), (2,1), (0,0), (3,2), (3,4), (4,0), (1,3), (3,2), (3,4), (4,3), (5,3), (1,5), (3,1), (3,2), (3,4), (5,5), (0,1), (1,1), (2,1), (3,1), (4,0), (4,3), (4,5), (5,1), (0,2), (4,0), (4,3), (4,5), (5,2), (0,4), (3,4), (4,0), (4,3), (4,5), (4,0), (5,1), (5,2), (5,3), (5,4), (5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X2P : List (List Bool) := rows2P.map oneRow

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

def INP2P : List ℕ := [bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10, bigNat_11, bigNat_12, bigNat_13, bigNat_14, bigNat_15]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (12 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (12 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 12 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP2P_cov : (List.range 12).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hGOAL_eq : enc (rows2P.map (fun p => (1453838408 : ℕ).testBit (6 * p.1.val + p.2.val))) = M60 := by decide +kernel

abbrev Dead (x : ℕ) := x = 0 ∨ x = M2

def charge (x : ℕ) : ℕ := if Dead x then 1 else 0

def lost (f : ℕ → ℕ) (s : Finset ℕ) : ℕ := (s.filter (fun a => Dead (f a))).card

def pool (f : ℕ → ℕ) (s : Finset ℕ) : Finset ℕ := (s.image f).filter (fun a => ¬ Dead a)

theorem lost_le (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) :
    lost f (insert a s) ≤ lost f s + charge (f a) := by
  by_cases h : Dead (f a)
  · simpa [lost, charge, Finset.filter_insert, h] using
      Finset.card_insert_le a (s.filter (fun i => Dead (f i)))
  · simp [lost, charge, Finset.filter_insert, h]

theorem lost_eq (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    lost f (insert a s) = lost f s + charge (f a) := by
  have hn : a ∉ s.filter (fun i => Dead (f i)) := fun h => ha (Finset.mem_filter.mp h).1
  by_cases h : Dead (f a) <;> simp [lost, charge, Finset.filter_insert, h, hn]

theorem pool_mem {f : ℕ → ℕ} {a : ℕ} {s : Finset ℕ} (ha : a ∈ s) (hd : ¬ Dead (f a)) :
    f a ∈ pool f s := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f ha, hd⟩

theorem pool_sub {f : ℕ → ℕ} {r : Finset ℕ} {v : ℕ} {av : Finset ℕ}
    (hr : pool f r ⊆ av) (hv : Dead (f v) ∨ f v ∈ av) : pool f (insert v r) ⊆ av := by
  intro x hx
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hv.resolve_left hd
  · exact hr (pool_mem ha hd)

theorem pool_mono {f : ℕ → ℕ} {r s : Finset ℕ} (h : r ⊆ s) : pool f r ⊆ pool f s :=
  Finset.filter_subset_filter _ (Finset.image_subset_image h)

theorem build_sub {k : ℕ} {r s : Finset ℕ} (h : r ⊆ s)
    (hb : build bopP uopP M60 k r) : build bopP uopP M60 k s := by
  induction k generalizing r s with
  | zero => exact h hb
  | succ k ih =>
    rcases hb with skip | ⟨a, ha, b, hb, hne, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih h skip)
    · exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hne, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)
    · exact Or.inr (Or.inr ⟨a, h ha, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)

structure Restriction (f : ℕ → ℕ) : Prop where
  goal : f M60 = M60
  maskAnd : ∀ a, f a &&& M2 = f a
  maskOr : ∀ a, f a ||| M2 = M2
  mapAnd : ∀ a b, f (a &&& b) = f a &&& f b
  mapOr : ∀ a b, f (a ||| b) = f a ||| f b
  mapNot : ∀ a, f (M2 ^^^ a) = M2 ^^^ f a

theorem bin_restrict {f : ℕ → ℕ} (hf : Restriction f) {a b z : ℕ} (hz : z ∈ bopP a b) :
    ((Dead (f z) ∨ f z = f a ∨ f z = f b) ∧ charge (f a) + charge (f b) ≤ charge (f z) + 1) ∨
    (¬ Dead (f a) ∧ ¬ Dead (f b) ∧ f a ≠ f b ∧ f z ∈ bopP (f a) (f b)) := by
  have hop : f z = f a &&& f b ∨ f z = f a ||| f b := by
    have h := (Finset.mem_filter.mp hz).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inl (hf.mapAnd a b)
    · exact Or.inr (hf.mapOr a b)
  have sa (ha : Dead (f a)) : Dead (f z) ∨ f z = f b := by
    rcases ha with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, Nat.and_comm M2, Nat.or_comm M2, hf.maskAnd, hf.maskOr]
  have sb (hb : Dead (f b)) : Dead (f z) ∨ f z = f a := by
    rcases hb with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, hf.maskAnd, hf.maskOr]
  by_cases ha : Dead (f a)
  · rcases sa ha with hd | he
    · exact Or.inl ⟨Or.inl hd, by by_cases hb : Dead (f b) <;> simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inr he), by simp [he, charge, ha, Nat.add_comm]⟩
  by_cases hb : Dead (f b)
  · rcases sb hb with hd | he
    · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inl he), by simp [he, charge, ha, hb]⟩
  by_cases hd : Dead (f z)
  · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb]⟩
  by_cases he : f a = f b
  · have hz' : f z = f b := by simpa [he] using hop
    exact Or.inl ⟨Or.inr (Or.inr hz'), by simp [charge, ha, hb]⟩
  · exact Or.inr ⟨ha, hb, he, Finset.mem_filter.mpr ⟨by simpa using hop, not_or.mp hd⟩⟩

theorem restrict_live {f : ℕ → ℕ} (hf : Restriction f) {k : ℕ} {s : Finset ℕ}
    (h : live bopP uopP M60 k s) :
    ∃ j, j + lost f s ≤ k ∧ build bopP uopP M60 j (pool f s) := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at h
    subst s
    have hd : ¬ Dead M60 := not_or.mpr hM60_proper
    refine ⟨0, by simp [lost, hf.goal, hM60_proper.1, hM60_proper.2], ?_⟩
    change M60 ∈ pool f {M60}
    have hd' : ¬ Dead (f M60) := by rw [hf.goal]; exact hd
    simpa only [hf.goal] using pool_mem (Finset.mem_singleton_self M60) hd'
  | succ k ih =>
    rcases h with h | ⟨a, _, b, _, _, z, hz, fresh, r, rfl, tail⟩ |
      ⟨a, _, z, hz, fresh, r, rfl, tail⟩
    · obtain ⟨j, hj, hb⟩ := ih h
      exact ⟨j, by omega, hb⟩
    · obtain ⟨j, hj, ht⟩ := ih tail
      let s := insert a (insert b r)
      have ha : a ∈ s := by simp [s]
      have hb : b ∈ s := by simp [s]
      have hr : r ⊆ s := fun w hw => by simp [s, hw]
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a (insert b r)
      have hcb := lost_le f b r
      rcases bin_restrict hf hz with ⟨simple, hc⟩ | ⟨da, db, ne, hz'⟩
      · have hv : Dead (f z) ∨ f z ∈ pool f s := by
          by_cases d : Dead (f z)
          · exact Or.inl d
          · rcases simple.resolve_left d with e | e
            · exact Or.inr (e ▸ pool_mem ha (e ▸ d))
            · exact Or.inr (e ▸ pool_mem hb (e ▸ d))
        exact ⟨j, by omega, build_sub (pool_sub hr' hv) ht⟩
      · have hv : pool f (insert z r) ⊆ insert (f z) (pool f s) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inl ⟨f a, pool_mem ha da, f b, pool_mem hb db, ne,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, db, ite_false, Nat.add_zero] at hca hcb
        omega
    · obtain ⟨j, hj, ht⟩ := ih tail
      have hr : r ⊆ insert a r := Finset.subset_insert _ _
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a r
      have hn : f z = M2 ^^^ f a := by
        have hmem : z ∈ ({M2 ^^^ a} : Finset ℕ).filter (fun x => x ≠ 0 ∧ x ≠ M2) := hz
        have he : z = M2 ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).1
        rw [he, hf.mapNot]
      by_cases dz : Dead (f z)
      · exact ⟨j, by by_cases da : Dead (f a) <;> simp [charge, da] at hca <;> omega,
          build_sub (pool_sub hr' (Or.inl dz)) ht⟩
      · have da : ¬ Dead (f a) := by
          rintro (e | e) <;> apply dz <;> simp [Dead, hn, e]
        have hz' : f z ∈ uopP (f a) := by
          simp only [uopP, NT, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨hn, not_or.mp dz⟩
        have hv : pool f (insert z r) ⊆ insert (f z) (pool f (insert a r)) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inr ⟨f a, pool_mem (Finset.mem_insert_self _ _) da,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, ite_false, Nat.add_zero] at hca
        omega

def project (keep p q x : ℕ) : ℕ :=
  ((x &&& keep) &&& M2) ||| ((M2 ^^^ keep) &&&
    ((if x.testBit p then M60 else 0) ||| (if x.testBit q then NGOAL else 0)))

def pick (keep p q i : ℕ) := if keep.testBit i then i else if i < P then p else q

theorem project_bit (keep p q x i : ℕ) : (project keep p q x).testBit i =
    (decide (i < 2 * P) && x.testBit (pick keep p q i)) := by
  unfold project pick
  rw [← hNGOAL_def]
  by_cases hi : i < P <;> by_cases hj : i < 2 * P <;>
    cases h₀ : keep.testBit i <;> cases h₁ : x.testBit p <;> cases h₂ : x.testBit q <;>
    simp [hi, hj, h₀, h₁, h₂, testBit_M2, testBit_M60] <;> omega

theorem project_hom {keep p q : ℕ} (hp : p < P) (hq : P ≤ q) (hq' : q < 2 * P) :
    Restriction (project keep p q) := by
  have hi {x i : ℕ} (h : 2 * P ≤ i) : (project keep p q x).testBit i = false := by
    simp [project_bit, Nat.not_lt_of_ge h]
  refine ⟨?_, fun _ => land_M2 (fun _ => hi), fun _ => lor_M2 (fun _ => hi), ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [project_bit, testBit_M60, testBit_M60]
    by_cases h : i < P <;> cases e : keep.testBit i <;> simp [pick, h, e, hp, Nat.not_lt_of_ge hq] <;> omega
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_land]
    cases decide (i < 2 * P) <;> simp
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_lor]
    cases decide (i < 2 * P) <;> simp
  · intro a; apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 2 * P
    · have h' : pick keep p q i < 2 * P := by unfold pick; split_ifs <;> omega
      simp [project_bit, testBit_M2, h, h']
    · simp [project_bit, testBit_M2, h]

def viable (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (k + 1) &&
    (if Nat.beq ws.length (k + 1) then Nat.beq (ncuts false ws) M60 else
     if Nat.beq ws.length k then disjPair ws else Nat.beq (ncuts true ws) M60)

theorem live_viable {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) : viable k ws = true := by
  have hc := live_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  refine Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hc, ?_⟩
  split_ifs with h1 h2
  · exact Nat.beq_eq.mpr (ncuts0_of_live hn h (Or.inr (Nat.beq_eq.mp h1)))
  · exact disjPair_of_live hn h (Nat.beq_eq.mp h2)
  · exact Nat.beq_eq.mpr (ncuts1_of_live h)

def excludes (k : ℕ) (av : List ℕ) : Bool :=
  av.sublists.all (fun l => !viable k l || !nopt k l)

theorem excludes_sound {k : ℕ} {av : List ℕ} (hn : av.Nodup) (he : excludes k av = true)
    (hb : build bopP uopP M60 k av.toFinset) : False := by
  obtain ⟨S, hS, h⟩ := compress hb
  let l := av.filter (fun x => decide (x ∈ S))
  have hl : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have h' : live bopP uopP M60 k l.toFinset := hl ▸ h
  have nd : l.Nodup := hn.filter _
  have chk := List.all_eq_true.mp he l (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable nd h', nopt_complete k l nd h'] at chk

def survivors (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.map f).filter (fun x => decide (¬ Dead x))

theorem survivors_pool (f : ℕ → ℕ) (l : List ℕ) :
    (survivors f l).toFinset = pool f l.toFinset := by
  ext x; simp [survivors, pool]

def checkPlan (l : List ℕ) (keep p q : ℕ) : Bool :=
  let f := project keep p q
  let xs := survivors f l
  decide (p < P ∧ P ≤ q ∧ q < 2 * P) && decide xs.Nodup &&
    excludes (12 - lost f l.toFinset) xs

theorem checkPlan_sound {l : List ℕ} {keep p q : ℕ} (h : checkPlan l keep p q = true)
    (bad : live bopP uopP M60 12 l.toFinset) : False := by
  simp only [checkPlan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, hb⟩ := restrict_live (project_hom (keep := keep) h.1.1.1 h.1.1.2.1 h.1.1.2.2) bad
  apply excludes_sound h.1.2 h.2
  rw [survivors_pool]
  exact build_mono hb (by omega)

def maskOf : ℕ → List ℕ → ℕ
  | _, [] => 0
  | s, x :: xs => (if s.testBit 0 then x else 0) ||| maskOf (s >>> 1) xs


theorem excludes_filter {k : ℕ} {av : List ℕ}
    (h : (av.sublists.filter (viable k)).all (fun l => !nopt k l) = true) :
    excludes k av = true := by
  unfold excludes
  apply List.all_eq_true.mpr
  intro l mem
  by_cases hv : viable k l = true
  · have h' := List.all_eq_true.mp h l (List.mem_filter.mpr ⟨mem,hv⟩)
    simp only [hv, Bool.not_true, Bool.false_or, h']
  · have h' : viable k l = false := by cases e : viable k l <;> simp_all
    simp [h']

def repack (rows : List ℕ) (x : ℕ) : ℕ :=
  enc (rows.map (fun j => x.testBit j))

theorem bit_repack (rows : List ℕ) (x i : ℕ) : (repack rows x).testBit i =
    ((rows[i]?).map (fun j => x.testBit j)).getD false := by
  simp [repack, testBit_enc, List.getD_eq_getElem?_getD]

theorem repack_hom {rows : List ℕ} (hl : rows.length ≤ 2 * P)
    (hm : repack rows M2 = M2) (hg : repack rows M60 = M60) : Restriction (repack rows) := by
  have bound {a i : ℕ} (hh : 2 * P ≤ i) : (repack rows a).testBit i = false := by
    rw [bit_repack, List.getElem?_eq_none (by omega : rows.length ≤ i)]
    rfl
  refine ⟨hg, fun _ => land_M2 (fun _ => bound), fun _ => lor_M2 (fun _ => bound), ?_, ?_, ?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_repack, Nat.testBit_land]
    cases e : rows[i]? <;> simp
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_repack, Nat.testBit_lor]
    cases e : rows[i]? <;> simp
  · intro a
    conv_rhs => lhs; rw [← hm]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [bit_repack, Nat.testBit_xor]
    cases e : rows[i]? <;> simp

theorem map_build {k : ℕ} {l : List ℕ} {f : ℕ → ℕ} (hf : Restriction f)
    (h : build bopP uopP M60 k l.toFinset) : build bopP uopP M60 k (survivors f l).toFinset := by
  obtain ⟨s,hs,liveS⟩ := compress h
  obtain ⟨j,hj,b⟩ := restrict_live hf liveS
  rw [survivors_pool]
  exact build_mono (build_sub (pool_mono hs) b) (by omega)

structure Bank where
  keep : ℕ
  pos : ℕ
  neg : ℕ
  cost : ℕ
  av : List ℕ
def Bank.valid (b : Bank) : Prop :=
  b.pos < P ∧ P ≤ b.neg ∧ b.neg < 2*P ∧ b.av.Nodup ∧ (build bopP uopP M60 b.cost b.av.toFinset → False)
def Bank.fits (b : Bank) (k : ℕ) (l : List ℕ) : Bool :=
  let f := project b.keep b.pos b.neg
  (survivors f l).all (fun x => b.av.contains x) && Nat.ble k (b.cost + lost f l.toFinset)
theorem Bank.refute (b : Bank) (hb : b.valid) {k : ℕ} {l : List ℕ}
    (h : b.fits k l = true) (bad : live bopP uopP M60 k l.toFinset) : False := by
  obtain ⟨hp,hq,hr,nd,ex⟩ := hb
  obtain ⟨inc,le⟩ := Bool.and_eq_true_iff.mp h
  have sub : (survivors (project b.keep b.pos b.neg) l).toFinset ⊆ b.av.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp
      (List.all_eq_true.mp inc v (List.mem_toFinset.mp hv)))
  rw [survivors_pool] at sub
  obtain ⟨j,hj,hc⟩ := restrict_live (project_hom (keep := b.keep) hp hq hr) bad
  have hx := Nat.ble_eq.mp le
  exact ex (build_mono (build_sub sub hc) (by omega))
theorem bankAny {bs : List Bank} {k : ℕ} {l : List ℕ}
    (valid : ∀ b ∈ bs, b.valid) (h : bs.any (fun b => b.fits k l) = true)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  obtain ⟨b,hb,works⟩ := List.any_eq_true.mp h
  exact b.refute (valid b hb) works bad
def v0 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1120840008140a00) 64) 0x7ff0000000000780),7,82,3,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0fffffffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded0 : excludes 3 v0.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid0 : v0.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded0 bad
def v1 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x35b6943a6e547b00) 64) 0x7fff807c1e000780),7,72,6,[(Nat.lor (Nat.shiftLeft (0x10001866002000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e007f83ffffffff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x2082102200400000) 64) 0x7c00000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded1 : excludes 6 v1.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid1 : v1.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded1 bad
def v2 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x800000111008050) 64) 0xfe000000000007ff),0,63,3,[(Nat.lor (Nat.shiftLeft (0x800000110008010) 64) 0x1fffffffffff87f), (Nat.lor (Nat.shiftLeft (0x37fffffeefff7fef) 64) 0x81fffffffffff87f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded2 : excludes 3 v2.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid2 : v2.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded2 bad
def v3 : Bank := ⟨(0),13,74,10,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded3 : excludes 10 v3.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid3 : v3.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded3 bad
def v4 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x800000111008050) 64) 0xfe000000000007ff),0,63,3,[(Nat.lor (Nat.shiftLeft (0x37fffffeefff7fef) 64) 0x81fffffffffff87f), (Nat.lor (Nat.shiftLeft (0x37fffffeefff7fef) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded4 : excludes 3 v4.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid4 : v4.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded4 bad
def v5 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x320a48008000a80) 64) 0x7e007f8000000780),7,71,3,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7fff807fffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded5 : excludes 3 v5.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid5 : v5.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded5 bad
def v6 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x320a48008000a80) 64) 0x7e007f8000000780),7,71,3,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x3edf7bfff7fff5ff) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded6 : excludes 3 v6.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid6 : v6.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded6 bad
def v7 : Bank := ⟨(0),57,63,12,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded7 : excludes 12 v7.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid7 : v7.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded7 bad
def v8 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b69adc1999f8ef5) 64) 0xfff07f80003f1fff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0xf807fffc7e07f), (Nat.lor (Nat.shiftLeft (0x1008000000140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x25b6d63e6f607b4a) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x269e73fe67e975cf) 64) 0x800fffffffc0e07f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded8 : excludes 7 v8.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid8 : v8.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded8 bad
def v9 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x381800335574805c) 64) 0xfe00007ffe0007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x7e7ffccab8b7fe3) 64) 0xfe0000001e000780), (Nat.lor (Nat.shiftLeft (0x7efffccabab7fef) 64) 0x81ffff8001fff87f), (Nat.lor (Nat.shiftLeft (0x800000110008010) 64) 0x1ffff83e1fff87f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x2000002200600008) 64) 0x7c00000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded9 : excludes 6 v9.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid9 : v9.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded9 bad
def v10 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x800010110898410) 64) 0x7007f),0,68,3,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x70000), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7ffffffffff8ffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded10 : excludes 3 v10.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid10 : v10.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded10 bad
def v11 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe007f8000000780),7,63,3,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x3edf7bfff7fff5ff) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded11 : excludes 3 v11.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid11 : v11.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded11 bad
def v12 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x524840008005b00) 64) 0x7e0f800000000780),7,72,3,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x3edf7bfff7fff5ff) 64) 0x800f800000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded12 : excludes 3 v12.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid12 : v12.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded12 bad
def v13 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1724a580089d5f80) 64) 0x7e007f800038ff80),7,71,5,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x38f800), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7fff807fffc71fff), (Nat.lor (Nat.shiftLeft (0x2adb7bfff7eba4ff) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded13 : excludes 5 v13.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid13 : v13.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded13 bad
def v14 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1a2978e2ac93f80) 64) 0xffffc1fc0ff80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x822003100) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c0f800), (Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x82100200400000) 64) 0x7c01c00000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7ff00003fe3f1fff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x3e5d6bf5d5bfc4ff) 64) 0x80007f8000000000)]⟩
def map14 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 77, 73, 108]
def repacked14 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x404040404040404) 64) 0xffffff00), (Nat.lor (Nat.shiftLeft (0x48c8c8c8c8c8c8c) 64) 0x80ff000000000000), (Nat.lor (Nat.shiftLeft (0x818181818181818) 64) 0xffff00000000), (Nat.lor (Nat.shiftLeft (0x911111111111111) 64) 0x7f00000000ff0000), (Nat.lor (Nat.shiftLeft (0x1020202020202020) 64) 0xff0000ffff), (Nat.lor (Nat.shiftLeft (0x2242424242424242) 64) 0xff00ff000000), (Nat.lor (Nat.shiftLeft (0x3060606060606060) 64) 0x7fff000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map14_hom : Restriction (repack map14) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map14_inc : (survivors (repack map14) v14.av).toFinset ⊆ repacked14.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded14 : excludes 8 repacked14 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid14 : v14.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded14 (build_sub map14_inc (map_build map14_hom bad))
def v15 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x23a2b5a208c90e80) 64) 0x7e007f8000001f80),7,71,4,[(Nat.lor (Nat.shiftLeft (0x120850008890e00) 64) 0x7fff807fffffffff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x1e5d6bddf7bff5ff) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded15 : excludes 4 v15.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid15 : v15.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded15 bad
def v16 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1a0821c1119d84d5) 64) 0xfe000000003f1fff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x800000110008010) 64) 0x1ffffffffc7e07f), (Nat.lor (Nat.shiftLeft (0x1008000000140004) 64) 0x380000), (Nat.lor (Nat.shiftLeft (0x25f7de3eef627b6a) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x25ffde7eef627b6f) 64) 0x81ffffffffc0e07f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded16 : excludes 6 v16.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid16 : v16.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded16 bad
def v17 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2c04402b3360f15a) 64) 0xfe00007ffe0007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x800000110008010) 64) 0x1ffff83e1fff87f), (Nat.lor (Nat.shiftLeft (0x13fbbfd4cd9f0ee5) 64) 0xfe0000001e000780), (Nat.lor (Nat.shiftLeft (0x13fbffd4cdbf0eef) 64) 0x81ffff8001fff87f), (Nat.lor (Nat.shiftLeft (0x2000002200600008) 64) 0x7c00000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded17 : excludes 6 v17.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid17 : v17.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded17 bad
def v18 : Bank := ⟨(0),11,63,10,[]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded18 : excludes 10 v18.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid18 : v18.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded18 bad
def v19 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x320a58008890e80) 64) 0x7e007f8000001f80),7,71,5,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1800), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7fff807fffffffff), (Nat.lor (Nat.shiftLeft (0x120850008890e00) 64) 0x7f8000001800), (Nat.lor (Nat.shiftLeft (0x3edf7bfff7fff5ff) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded19 : excludes 5 v19.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid19 : v19.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded19 bad
def v20 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2a0021e311e984d9) 64) 0xfe00000001c71fff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x20021c000890481) 64) 0x1c71800), (Nat.lor (Nat.shiftLeft (0x800000110008010) 64) 0x1fffffffe3fe07f), (Nat.lor (Nat.shiftLeft (0x15ffde1cef167b66) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x15ffde5cef367b6f) 64) 0x81fffffffe38e07f), (Nat.lor (Nat.shiftLeft (0x2000002200600008) 64) 0x1c00000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded20 : excludes 6 v20.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid20 : v20.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded20 bad
def v21 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x524840008005b00) 64) 0x7e0f800000000780),7,72,3,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7ff07fffffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded21 : excludes 3 v21.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid21 : v21.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded21 bad
def v22 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd65cc09bb02fb72) 64) 0xfe0f8003fe0007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f07fffe1fff87f), (Nat.lor (Nat.shiftLeft (0x329a73f645fd04cf) 64) 0x81f07ffc01fff87f), (Nat.lor (Nat.shiftLeft (0x33bab7fe6ffd2ecd) 64) 0xfe000003fe000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded22 : excludes 6 v22.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid22 : v22.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded22 bad
def v23 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd65cc019902db72) 64) 0xfe0f8000000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x404400000005102) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0x33bab7fe6ffd2ecd) 64) 0xfe00000000000780), (Nat.lor (Nat.shiftLeft (0x33fbfffeefff2eef) 64) 0x81fffffffffff87f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded23 : excludes 6 v23.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid23 : v23.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded23 bad
def v24 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1d6dcc019916db76) 64) 0xffff8000000007ff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7ffffffff87f), (Nat.lor (Nat.shiftLeft (0x229a73fe67e924cf) 64) 0x80007ffffffff87f), (Nat.lor (Nat.shiftLeft (0x23b2b7fe6fe92ec9) 64) 0xfe00000000000780), (Nat.lor (Nat.shiftLeft (0x3e9e73ff77fdf5df) 64) 0xfe007fffffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded24 : excludes 7 v24.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid24 : v24.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded24 bad
def v25 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1698dc0998f8ef5) 64) 0x81f07f80003f1fff),16,64,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7e0f807ffffff800), (Nat.lor (Nat.shiftLeft (0x8000000040004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e0f807fffc7e07f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0x8000000000001f80), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3e9673ff66f9758b) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x3e9e727f6770714f) 64) 0x800000000000007f)]⟩
def map25 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69]
def repacked25 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe070381c0e0703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x482412090482412) 64) 0x7fc01ff000000000), (Nat.lor (Nat.shiftLeft (0x804020100804020) 64) 0x1ffffffc0000), (Nat.lor (Nat.shiftLeft (0x944a25128944a25) 64) 0x3fe00000000000), (Nat.lor (Nat.shiftLeft (0x1028140a05028140) 64) 0x8000000007fffe00), (Nat.lor (Nat.shiftLeft (0x2211088442211088) 64) 0xff80001ff), (Nat.lor (Nat.shiftLeft (0x30180c06030180c0) 64) 0x7fffe00000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map25_hom : Restriction (repack map25) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map25_inc : (survivors (repack map25) v25.av).toFinset ⊆ repacked25.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded25 : excludes 8 repacked25 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid25 : v25.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded25 (build_sub map25_inc (map_build map25_hom bad))
def v26 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1d6dcc019916db76) 64) 0xffff8000000007ff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7ffffffff87f), (Nat.lor (Nat.shiftLeft (0x1c4d48019016d136) 64) 0x1fffffffffff87f), (Nat.lor (Nat.shiftLeft (0x229a73fe67e924cf) 64) 0x80007ffffffff87f), (Nat.lor (Nat.shiftLeft (0x23b2b7fe6fe92ec9) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded26 : excludes 7 v26.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid26 : v26.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded26 bad
def v27 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2a0022e7116080d9) 64) 0xfe00007ffe0007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x20022c400000081) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x800000110008010) 64) 0x1ffff83e1fff87f), (Nat.lor (Nat.shiftLeft (0x15ffdd18ef9f7f66) 64) 0xfe0000001e000780), (Nat.lor (Nat.shiftLeft (0x15ffdd58efbf7f6f) 64) 0x81ffff8001fff87f), (Nat.lor (Nat.shiftLeft (0x2000002200600008) 64) 0x7c00000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded27 : excludes 6 v27.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid27 : v27.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded27 bad
def v28 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd65cc019902db72) 64) 0xfe0f8000000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x565cc0088025b22) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0x329a73fe67fd24cf) 64) 0x81f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0x33bab7fe6ffd2ecd) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded28 : excludes 6 v28.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid28 : v28.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded28 bad
def v29 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2de7dc239962db7a) 64) 0xfe0f8000000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x404400000005102) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0x121863dc67bd24cf) 64) 0x81f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0x1338a7dc6f9d2ec5) 64) 0xfe00000000000780), (Nat.lor (Nat.shiftLeft (0x21e39c2288620a28) 64) 0xf800000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded29 : excludes 6 v29.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid29 : v29.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded29 bad
def v30 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd65cc019902db72) 64) 0xfe0f80000007ffff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x404400000005102) 64) 0xf80000007f800), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f07fffffff007f), (Nat.lor (Nat.shiftLeft (0x329a73fe67fd24cf) 64) 0x81f07ffffff8007f), (Nat.lor (Nat.shiftLeft (0x33bab7fe6ffd2ecd) 64) 0xfe0000000007ff80)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded30 : excludes 6 v30.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid30 : v30.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded30 bad
def v31 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65ad01888b4e20) 64) 0x7e0fff800007f800),11,74,6,[(Nat.lor (Nat.shiftLeft (0x404000000004000) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x9618c0188020a20) 64) 0xfff8000070000), (Nat.lor (Nat.shiftLeft (0x309a53fe77fdb5df) 64) 0x81f0007fffffffff), (Nat.lor (Nat.shiftLeft (0x31bad7fe7ffdbfdf) 64) 0xfff0007fffffffff), (Nat.lor (Nat.shiftLeft (0x329a73fe77fdb5df) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded31 : excludes 6 v31.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid31 : v31.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded31 bad
def v32 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3cdf583bf776f17e) 64) 0xffff807ffe0007ff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10001866002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0xc3180080020020) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x320a7c409890ec1) 64) 0xfe0000001e000780), (Nat.lor (Nat.shiftLeft (0x328e7c409a90ecf) 64) 0x80007f8001fff87f), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7f83e1fff87f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c00000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded32 : excludes 8 v32.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid32 : v32.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded32 bad
def v33 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x29e39c2399628a78) 64) 0xfe000000000007ff),0,63,5,[(Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x0), (Nat.lor (Nat.shiftLeft (0x9e39c0198028a30) 64) 0x1fffffffffff87f), (Nat.lor (Nat.shiftLeft (0x173ce7dc6f9d7fc7) 64) 0xfe00000000000780), (Nat.lor (Nat.shiftLeft (0x369e73fe67fd75cf) 64) 0x81fffffffffff87f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded33 : excludes 5 v33.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid33 : v33.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded33 bad
def v34 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd65cc019902db72) 64) 0xfe0f8000000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x404400000005102) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0x329a73fe67fd24cf) 64) 0x81f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0x33bab7fe6ffd2ecd) 64) 0xfe00000000000780), (Nat.lor (Nat.shiftLeft (0x3e9e73ff77fdf5df) 64) 0xfff07fffffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded34 : excludes 6 v34.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid34 : v34.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded34 bad
def v35 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1718c18fe06bb30) 64) 0x1ff8003fe000780),7,72,7,[(Nat.lor (Nat.shiftLeft (0x10001866002000) 64) 0x3fe000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e007ffc1fffffff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x3fbef7ff6ffd7fcf) 64) 0xfffffffc1fffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded35 : excludes 7 v35.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid35 : v35.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded35 bad
def v36 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1328a54009990e45) 64) 0xfff07f8000381800),11,63,6,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x1008000000100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2df7debfff66fbfa) 64) 0xfe0f807fffc7ffff), (Nat.lor (Nat.shiftLeft (0x2edf7bfff7eff5ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x2edf7bfff7eff5ff) 64) 0x800fffffffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded36 : excludes 6 v36.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid36 : v36.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded36 bad
def v37 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2be3bce399628af9) 64) 0xfe007f80000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x20020c000000081) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x153cc71c6f9d7f46) 64) 0xfe00000000000780), (Nat.lor (Nat.shiftLeft (0x349e537e67fd754f) 64) 0x81ff807ffffff87f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded37 : excludes 6 v37.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid37 : v37.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded37 bad
def v38 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1a4929c1909f84b5) 64) 0x1f07f80003f007f),0,64,6,[(Nat.lor (Nat.shiftLeft (0x41080080020020) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x410900808b0420) 64) 0x1f07f80003f0000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7e0f807fffc7ffff), (Nat.lor (Nat.shiftLeft (0x1008000000140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x27bef7fe6fe97fcf) 64) 0xfe0fffffffc0ffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded38 : excludes 6 v38.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid38 : v38.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded38 bad
def v39 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x92131444890400) 64) 0x1f07ffc01f80000),19,74,6,[(Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0x7fff8003fe3fffff), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c00000000), (Nat.lor (Nat.shiftLeft (0x82100000000000) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3f6dedebbbffffff) 64) 0xfe0f8003ffffffff), (Nat.lor (Nat.shiftLeft (0x3f6defefbbffffff) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded39 : excludes 6 v39.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid39 : v39.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded39 bad
def v40 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xb61adc1998b8ef1) 64) 0xfe007f8000071fff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x20021c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x8410901908b8430) 64) 0x1ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x349e527e6774714f) 64) 0x81ff807ffff8e07f), (Nat.lor (Nat.shiftLeft (0x35bed73e6ffd7f4e) 64) 0xfe00000000071f80)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded40 : excludes 6 v40.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid40 : v40.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded40 bad
def v41 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1a0821c1119d84d5) 64) 0xfe000000003f1fff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x20021c000890481) 64) 0x0), (Nat.lor (Nat.shiftLeft (0x800000110008010) 64) 0x1ffffffffc7e07f), (Nat.lor (Nat.shiftLeft (0x25f7de3eef627b6a) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x35ffde7eef767b6f) 64) 0x81fffffffff8e07f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded41 : excludes 6 v41.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid41 : v41.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded41 bad
def v42 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x179cc18ff06bb76) 64) 0x81ff8003fe0007ff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10001866002000) 64) 0x3fe000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e007fffe1fff87f), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x3e8e73e701f944cf) 64) 0xfe007ffc01fff87f), (Nat.lor (Nat.shiftLeft (0x3fa6b7e709f94ec9) 64) 0x800000001e000780), (Nat.lor (Nat.shiftLeft (0x3faef7e709f94ecf) 64) 0xfe007ffc1fffffff)]⟩
def map42 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 65, 66, 72, 68, 82, 77, 90, 73, 69, 63, 65, 66, 72, 68, 82, 77, 90, 73, 69, 63, 65, 66, 72, 68, 82, 77, 90, 73, 69, 63, 65, 66, 72, 68, 82, 77, 90, 73, 69, 63, 65, 66, 72, 68, 82, 77, 90, 73, 69, 63, 65, 66, 72, 68, 82, 77, 90, 73, 69, 69, 69, 69]
def repacked42 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x180601806018060) 64) 0xfffff00000), (Nat.lor (Nat.shiftLeft (0x20280a0280a0280) 64) 0x800000003ffffc00), (Nat.lor (Nat.shiftLeft (0x20e83a0e83a0e83) 64) 0x800000003fffffff), (Nat.lor (Nat.shiftLeft (0x3c21084210842108) 64) 0xffc00003ff), (Nat.lor (Nat.shiftLeft (0x3e01806018060180) 64) 0x7fffff0000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map42_hom : Restriction (repack map42) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map42_inc : (survivors (repack map42) v42.av).toFinset ⊆ repacked42.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded42 : excludes 8 repacked42 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid42 : v42.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded42 (build_sub map42_inc (map_build map42_hom bad))
def v43 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xb61acc199028af1) 64) 0xfe007f80000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x361acc088020aa1) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x349e537e67fd754f) 64) 0x81ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x35bed73e6ffd7f4e) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded43 : excludes 6 v43.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid43 : v43.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded43 bad
def v44 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x179cc18ff06bb76) 64) 0x81ff8003fe0007ff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e007fffe1fff87f), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x1718c18ee022a20) 64) 0x1ff8003fe000000), (Nat.lor (Nat.shiftLeft (0x3e8e73e701f944cf) 64) 0xfe007ffc01fff87f), (Nat.lor (Nat.shiftLeft (0x3fa6b7e709f94ec9) 64) 0x800000001e000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded44 : excludes 8 v44.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid44 : v44.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded44 bad
def v45 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65ad01888b4e20) 64) 0x7e0fff800007f800),11,74,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7ffffffffff81fff), (Nat.lor (Nat.shiftLeft (0x404000000004000) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x9618c0188020a20) 64) 0xfff8000070000), (Nat.lor (Nat.shiftLeft (0x309a53fe77fdb5df) 64) 0x81f0007fffffffff), (Nat.lor (Nat.shiftLeft (0x329a73fe77fdb5df) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded45 : excludes 6 v45.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid45 : v45.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded45 bad
def v46 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x12885c0098d0ec5) 64) 0x81f07f8000381f80),7,63,6,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x381800), (Nat.lor (Nat.shiftLeft (0x1c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3edf7bfff7fff5ff) 64) 0x81f07f8000380000), (Nat.lor (Nat.shiftLeft (0x3ff7fe3fff72fb7a) 64) 0xfe0f807fffc7ffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded46 : excludes 6 v46.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid46 : v46.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded46 bad
def v47 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xb61acc199028af1) 64) 0xfe007f80000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x20020c000000081) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0xa4128c1900280b1) 64) 0x1fffffffffff87f), (Nat.lor (Nat.shiftLeft (0x349e537e67fd754f) 64) 0x81ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x35bed73e6ffd7f4e) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded47 : excludes 6 v47.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid47 : v47.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded47 bad
def v48 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1d6dcc019916db76) 64) 0xffff8000000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x140c400000145106) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x1c4d48019016d136) 64) 0x1fffffffffff87f), (Nat.lor (Nat.shiftLeft (0x229a73fe67e924cf) 64) 0x80007ffffffff87f), (Nat.lor (Nat.shiftLeft (0x23b2b7fe6fe92ec9) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded48 : excludes 6 v48.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid48 : v48.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded48 bad
def v49 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65af0daa8b6e20) 64) 0x7e0fff83fe07f800),11,74,7,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x404000822006000) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x3e0070000), (Nat.lor (Nat.shiftLeft (0x309a53fe77fdb5df) 64) 0x81f0007fffffffff), (Nat.lor (Nat.shiftLeft (0x31bad5f25dfd9fdf) 64) 0xfff0007c1fffffff), (Nat.lor (Nat.shiftLeft (0x329a73f655fd95df) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded49 : excludes 7 v49.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid49 : v49.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded49 bad
def v50 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x12885c0098d0ec5) 64) 0x81f07f8000381f80),7,63,6,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x381800), (Nat.lor (Nat.shiftLeft (0x1c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3edf7a7ff776f17f) 64) 0x81f0000000380000), (Nat.lor (Nat.shiftLeft (0x3ff7ff3ffffbff7a) 64) 0xfe0f807fffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded50 : excludes 6 v50.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid50 : v50.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded50 bad
def v51 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65af0daa8b6e20) 64) 0x7e0fff83fe07f800),11,74,7,[(Nat.lor (Nat.shiftLeft (0x120860c2a002a00) 64) 0x7ff0007ffff81fff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x404000822006000) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x9618c0188020a20) 64) 0xfff83e0070000), (Nat.lor (Nat.shiftLeft (0x309a51f255fd95df) 64) 0x81f0007c01ffffff), (Nat.lor (Nat.shiftLeft (0x329a73f655fd95df) 64) 0x80007f8000000000)]⟩
def map51 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96]
def repacked51 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40808080808080) 64) 0x8000000000ffffff), (Nat.lor (Nat.shiftLeft (0x383070707070707) 64) 0x7f8000ffff0000ff), (Nat.lor (Nat.shiftLeft (0x6060c0c0c0c0c0c) 64) 0x7fff0000000000), (Nat.lor (Nat.shiftLeft (0x8c8919191919191) 64) 0x8000ff0000000000), (Nat.lor (Nat.shiftLeft (0x1111222222222222) 64) 0x7f00000000ff00), (Nat.lor (Nat.shiftLeft (0x26264c4c4c4c4c4c) 64) 0x7fffff00ff0000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map51_hom : Restriction (repack map51) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map51_inc : (survivors (repack map51) v51.av).toFinset ⊆ repacked51.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded51 : excludes 7 repacked51 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid51 : v51.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded51 (build_sub map51_inc (map_build map51_hom bad))
def v52 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1d7dcc19ef126a66) 64) 0xffff8003fe00007f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x7fffe1ffffff), (Nat.lor (Nat.shiftLeft (0x228a73e611ed95df) 64) 0x80007ffc01ffffff), (Nat.lor (Nat.shiftLeft (0x23a2b7e619ed9fd9) 64) 0xfe0000001e000000), (Nat.lor (Nat.shiftLeft (0x23b2b7fe7fedbfd9) 64) 0xfe000003fe000000)]⟩
def map52 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 65, 66, 77, 90, 73, 69, 78, 96, 84, 63, 65, 66, 77, 90, 73, 69, 78, 96, 84, 63, 65, 66, 77, 90, 73, 69, 78, 96, 84, 63, 65, 66, 77, 90, 73, 69, 78, 96, 84, 63, 65, 66, 77, 90, 73, 69, 78, 96, 84, 63, 65, 66, 77, 90, 73, 69, 78, 96, 84, 84, 84, 84]
def repacked52 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x42108421084210) 64) 0xfffc0000000ffc00), (Nat.lor (Nat.shiftLeft (0x721c8721c8721c) 64) 0xfffc00003ffffc00), (Nat.lor (Nat.shiftLeft (0xc0300c0300c030) 64) 0x3ffffc0000000), (Nat.lor (Nat.shiftLeft (0x280a0280a0280a0) 64) 0x3ff003ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map52_hom : Restriction (repack map52) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map52_inc : (survivors (repack map52) v52.av).toFinset ⊆ repacked52.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded52 : excludes 8 repacked52 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid52 : v52.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded52 (build_sub map52_inc (map_build map52_hom bad))
def v53 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd65cc019902db72) 64) 0xfe0f8000000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x404400000005102) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0xd658c019802db30) 64) 0x7e0f800000000780), (Nat.lor (Nat.shiftLeft (0x33bab7fe6ffd2ecd) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded53 : excludes 6 v53.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid53 : v53.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded53 bad
def v54 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33b2b7b64cdd0e80) 64) 0x7ff07ffc1ff81f80),7,71,7,[(Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x120850008890e00) 64) 0x7e0f8003ffffffff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0xe4d6bcdb3abf5ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x1010001044140000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082112200c90400) 64) 0x7c01f81800)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded54 : excludes 7 v54.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid54 : v54.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded54 bad
def v55 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x19698c0199168a74) 64) 0xfff00000003f1fff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0xfffffffc7e07f), (Nat.lor (Nat.shiftLeft (0x1008000000140004) 64) 0x1f00000003f1800), (Nat.lor (Nat.shiftLeft (0x269e73fe67e975cf) 64) 0x800fffffffc0e07f), (Nat.lor (Nat.shiftLeft (0x27b6f7fe6fe97fcb) 64) 0xfe000000003f1f80)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded55 : excludes 6 v55.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid55 : v55.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded55 bad
def v56 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33b2b7b64cdd0e80) 64) 0x7ff07ffc1ff81f80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1f81800), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f8003fe07ffff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0xe4d6bcdb3abf5ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x1010001044140000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2ecf7befb3ebf5ff) 64) 0x80007ffc01c00000)]⟩
def map56 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 71, 82, 86, 90, 73, 108, 109, 84, 101, 82, 86, 74, 73, 84, 101, 82, 86, 74, 90, 84, 101, 71, 82, 86, 74, 98, 108, 109, 84, 101, 82, 86, 98, 90, 73, 84, 101, 71, 82, 86, 74, 98, 90, 108, 109, 101, 71, 86, 74, 98, 108, 109, 101, 82, 90, 73, 108, 84, 82, 86, 73, 84, 101]
def repacked56 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x808000810400) 64) 0x3ffffe00), (Nat.lor (Nat.shiftLeft (0x5a99085910420) 64) 0x801fc00000000000), (Nat.lor (Nat.shiftLeft (0x21030181020004) 64) 0x3fffc0000000), (Nat.lor (Nat.shiftLeft (0x840000200000808) 64) 0x7c00001fc0007fff), (Nat.lor (Nat.shiftLeft (0x8c2040202000818) 64) 0x3ffc00000000000), (Nat.lor (Nat.shiftLeft (0x1330022528265145) 64) 0x3e00000001f8000), (Nat.lor (Nat.shiftLeft (0x248ffdd8d7d9a6b2) 64) 0x801fffe03fe00000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map56_hom : Restriction (repack map56) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map56_inc : (survivors (repack map56) v56.av).toFinset ⊆ repacked56.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded56 : excludes 8 repacked56 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid56 : v56.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded56 (build_sub map56_inc (map_build map56_hom bad))
def v57 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65ad01888b4e20) 64) 0x7e0fff800007f800),11,74,7,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7ff0007ffff81fff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x404000000004000) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x70000), (Nat.lor (Nat.shiftLeft (0x309a53fe77fdb5df) 64) 0x81f0007fffffffff), (Nat.lor (Nat.shiftLeft (0x329a73fe77fdb5df) 64) 0x81f07fffffffffff)]⟩
def map57 : List ℕ := [11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 74, 73, 69, 109, 78, 96, 74, 73, 69, 109, 78, 96, 74, 73, 69, 109, 78, 96, 74, 73, 69, 109, 78, 96, 74, 73, 69, 109, 78, 96, 74, 73, 69, 109, 78, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96]
def repacked57 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x20820820) 64) 0x800000000003ffff), (Nat.lor (Nat.shiftLeft (0x41041041) 64) 0x7fffffffc000003f), (Nat.lor (Nat.shiftLeft (0xc30c30c3) 64) 0x3ffc0000), (Nat.lor (Nat.shiftLeft (0x124924924) 64) 0x8000000000ffffff), (Nat.lor (Nat.shiftLeft (0x208208208) 64) 0x3f000fc0), (Nat.lor (Nat.shiftLeft (0x3ffffffc92492492) 64) 0x3f000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map57_hom : Restriction (repack map57) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map57_inc : (survivors (repack map57) v57.av).toFinset ⊆ repacked57.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded57 : excludes 7 repacked57 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid57 : v57.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded57 (build_sub map57_inc (map_build map57_hom bad))
def v58 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x19798c11dd168a74) 64) 0xfff00003fe0007ff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x1718c10cc020a20) 64) 0x1f00003fe000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0xfffffe1fff87f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x268e73ee23e975cf) 64) 0x800ffffc01fff87f), (Nat.lor (Nat.shiftLeft (0x27a6f7ee2be97fcb) 64) 0xfe0000001e000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded58 : excludes 7 v58.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid58 : v58.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded58 bad
def v59 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xb61acc199028af1) 64) 0xfe007f80000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x349e537e67fd754f) 64) 0x81ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x35bed73e6ffd7f4e) 64) 0xfe00000000000780), (Nat.lor (Nat.shiftLeft (0x3dffdf3fffffff7e) 64) 0xffff807fffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded59 : excludes 6 v59.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid59 : v59.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded59 bad
def v60 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1d6dcc019916db76) 64) 0xffff8000000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7ffffffff87f), (Nat.lor (Nat.shiftLeft (0x229a73fe67e924cf) 64) 0x80007ffffffff87f), (Nat.lor (Nat.shiftLeft (0x23b2b7fe6fe92ec9) 64) 0xfe00000000000780), (Nat.lor (Nat.shiftLeft (0x2bf3bfffffebaef9) 64) 0xfe007fffffffffff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded60 : excludes 6 v60.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid60 : v60.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded60 bad
def v61 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x19698c0199168a74) 64) 0xfff00000000007ff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0xffffffffff87f), (Nat.lor (Nat.shiftLeft (0x11698c0088160a24) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x269e73fe67e975cf) 64) 0x800ffffffffff87f), (Nat.lor (Nat.shiftLeft (0x27b6f7fe6fe97fcb) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded61 : excludes 6 v61.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid61 : v61.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded61 bad
def v62 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2de7dc2bbb62fb7a) 64) 0xfe0f807ffe0007ff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x822002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x9e39c0198028a30) 64) 0x1ffff83e1fff87f), (Nat.lor (Nat.shiftLeft (0x121863d445bd04cf) 64) 0x81f07f8001fff87f), (Nat.lor (Nat.shiftLeft (0x1338a7d44d9d0ec5) 64) 0xfe0000001e000780), (Nat.lor (Nat.shiftLeft (0x21e39c2288620a28) 64) 0xf807c00000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded62 : excludes 7 v62.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid62 : v62.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded62 bad
def v63 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x39fb9c31cd320a6c) 64) 0xfff0007ffe00007f),29,63,9,[(Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0xfffffffffff80), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x60c63ce33edf5df) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x724e7ce3bcdffd3) 64) 0xfe0000001e000000), (Nat.lor (Nat.shiftLeft (0x7e7ffcebbcffff3) 64) 0xfff000001e000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0xfff83e1ffffff), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c00000000)]⟩
def map63 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 101, 101, 101]
def repacked63 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x10040100401004) 64) 0xfffffffc00), (Nat.lor (Nat.shiftLeft (0x22088220882208) 64) 0xfffc0000000ffc00), (Nat.lor (Nat.shiftLeft (0xe0380e0380e038) 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft (0xe2388e2388e238) 64) 0xffffff00000ffc00), (Nat.lor (Nat.shiftLeft (0x140501405014050) 64) 0x3ff003ff), (Nat.lor (Nat.shiftLeft (0x3c89224892248922) 64) 0xffc0000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map63_hom : Restriction (repack map63) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map63_inc : (survivors (repack map63) v63.av).toFinset ⊆ repacked63.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded63 : excludes 9 repacked63 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid63 : v63.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded63 (build_sub map63_inc (map_build map63_hom bad))
def v64 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1724a580089d5f80) 64) 0x7fffff800038ff80),7,71,6,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e00007fffc71fff), (Nat.lor (Nat.shiftLeft (0x120850008890e00) 64) 0x7e00007fffffffff), (Nat.lor (Nat.shiftLeft (0x2bfbffffffebaeff) 64) 0xfe007fffffc71fff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded64 : excludes 6 v64.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid64 : v64.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded64 bad
def v65 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1724a580089d5f80) 64) 0x7fffff800038ff80),7,71,6,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e00007fffc71fff), (Nat.lor (Nat.shiftLeft (0x120850008890e00) 64) 0x1ffff800038f800), (Nat.lor (Nat.shiftLeft (0x2adb7bfff7eba4ff) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded65 : excludes 6 v65.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid65 : v65.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded65 bad
def v66 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1328a54009990e45) 64) 0xfff07f8000381800),11,63,6,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x200214000890401) 64) 0xfffffffffffff), (Nat.lor (Nat.shiftLeft (0x1008000000100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2df7debfff66fbfa) 64) 0xfe0f807fffc7ffff), (Nat.lor (Nat.shiftLeft (0x2edf7bfff7eff5ff) 64) 0x80007f8000000000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded66 : excludes 6 v66.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid66 : v66.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded66 bad
def v67 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b61ad81989f8eb0) 64) 0x7ff07f80003f1f80),7,71,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x70000), (Nat.lor (Nat.shiftLeft (0x1000000000140000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x269e73fe67e975cf) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x3edf7bfff7fff5ff) 64) 0x81f07f80003f0000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded67 : excludes 7 v67.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid67 : v67.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded67 bad
def v68 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xb61adc1998b8ef1) 64) 0xfe007f8000071fff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x20021c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1ff807fffffe07f), (Nat.lor (Nat.shiftLeft (0x349e527e6774714f) 64) 0x81ff807ffff8e07f), (Nat.lor (Nat.shiftLeft (0x35bed73e6ffd7f4e) 64) 0xfe00000000071f80)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded68 : excludes 6 v68.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid68 : v68.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded68 bad
def v69 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b61ad81989f8eb0) 64) 0x7ff07f80003f1f80),7,71,7,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f807fffc0ffff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x70000), (Nat.lor (Nat.shiftLeft (0x1000000000140000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x269e73fe67e975cf) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x3ffffeffff76fbff) 64) 0xffffffffffc0e7ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded69 : excludes 7 v69.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid69 : v69.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded69 bad
def v70 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xe0461c11189d5d3) 64) 0xfe0000000007ffff),0,63,6,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7f800), (Nat.lor (Nat.shiftLeft (0x20021c000890481) 64) 0x0), (Nat.lor (Nat.shiftLeft (0x800000110008010) 64) 0x1ffffffffff007f), (Nat.lor (Nat.shiftLeft (0x31fb9e3eef762a6c) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x35ffde7eef767b6f) 64) 0x81fffffffff8e07f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded70 : excludes 6 v70.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid70 : v70.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded70 bad
def v71 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b71af15cc9b0e20) 64) 0x7ff07f83fe3f1800),11,74,8,[(Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f807c1fc0ffff), (Nat.lor (Nat.shiftLeft (0x13086144c000a00) 64) 0x7e0f807fffc0ffff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x3e0070000), (Nat.lor (Nat.shiftLeft (0x1010001044100000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x248e51ea33edf5df) 64) 0x800f807c01ffffff), (Nat.lor (Nat.shiftLeft (0x268e73ee33edf5df) 64) 0x80007f8000000000)]⟩
def map71 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 74, 98, 90, 73, 69, 109, 96, 84, 74, 98, 90, 73, 69, 109, 96, 84, 74, 98, 90, 69, 109, 96, 84, 74, 98, 90, 73, 69, 109, 96, 84, 74, 98, 90, 73, 69, 109, 96, 84, 74, 98, 90, 73, 69, 109, 96, 84, 74, 98, 90, 73, 69, 109, 96, 84, 74, 98, 90, 73, 69, 109, 96, 84]
def repacked71 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40404040408080) 64) 0x80000000007fffff), (Nat.lor (Nat.shiftLeft (0x202020202000404) 64) 0x7f8000007f8000ff), (Nat.lor (Nat.shiftLeft (0x383838383830707) 64) 0x7f80007fff8000ff), (Nat.lor (Nat.shiftLeft (0x606060606040c0c) 64) 0x7fff8000000000), (Nat.lor (Nat.shiftLeft (0x8c8c8c8c8c99191) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x1414141414142828) 64) 0x7f8000ff00), (Nat.lor (Nat.shiftLeft (0x2121212121224242) 64) 0x7f8000007f0000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map71_hom : Restriction (repack map71) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map71_inc : (survivors (repack map71) v71.av).toFinset ⊆ repacked71.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded71 : excludes 8 repacked71 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid71 : v71.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded71 (build_sub map71_inc (map_build map71_hom bad))
def v72 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x39fb9c31cd320a6c) 64) 0xfff0007fffff187f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x60c63ce33edf5df) 64) 0x800fff800000e7ff), (Nat.lor (Nat.shiftLeft (0x724e7ce3bcdffd3) 64) 0xfe0000001fff1800), (Nat.lor (Nat.shiftLeft (0x9e39c0188020a20) 64) 0x1ffff83e007e7ff), (Nat.lor (Nat.shiftLeft (0x1018001044100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c01c00000)]⟩
def map72 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 34, 34, 34, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 63, 66, 67, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 96, 84, 101, 63, 73, 69, 108, 96, 84, 101, 63, 66, 90, 73, 96, 84, 101, 63, 67, 73, 108, 96, 84, 101, 63, 90, 73, 96, 84, 101, 90, 73, 69, 108, 96, 67, 90, 101, 73, 69, 108, 96, 84, 63, 73, 96, 84, 101]
def repacked72 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x4108004000800) 64) 0x1fff8000000000), (Nat.lor (Nat.shiftLeft (0x202004183020703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x470e106081c301c) 64) 0x3e0000000000000), (Nat.lor (Nat.shiftLeft (0x610214289061104) 64) 0xfc001ffffffffe00), (Nat.lor (Nat.shiftLeft (0xcf1e30e183c703c) 64) 0x3e3e00001fc01ff), (Nat.lor (Nat.shiftLeft (0x1104149026408a41) 64) 0x3e00000fe000000), (Nat.lor (Nat.shiftLeft (0x204a882540910492) 64) 0x1c007f00000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map72_hom : Restriction (repack map72) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map72_inc : (survivors (repack map72) v72.av).toFinset ⊆ repacked72.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded72 : excludes 8 repacked72 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid72 : v72.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded72 (build_sub map72_inc (map_build map72_hom bad))
def v73 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x39fb9c31cd320a6c) 64) 0xfff0007ffe00007f),57,101,9,[(Nat.lor (Nat.shiftLeft (0x800000120004c) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x1800104520004c) 64) 0x8000007ffe00007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0fff801fffff80), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x3e000007f), (Nat.lor (Nat.shiftLeft (0x268673ee32edf59b) 64) 0x7c00000000)]⟩
def map73 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 101, 101, 101]
def repacked73 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x1e0781e0781e07) 64) 0x800000ffffffffff), (Nat.lor (Nat.shiftLeft (0x22088220882208) 64) 0xfffc0000000ffc00), (Nat.lor (Nat.shiftLeft (0xe0380e0380e038) 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft (0x140501405014050) 64) 0x3ff003ff), (Nat.lor (Nat.shiftLeft (0x3c89224892248922) 64) 0xffc0000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map73_hom : Restriction (repack map73) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map73_inc : (survivors (repack map73) v73.av).toFinset ⊆ repacked73.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded73 : excludes 9 repacked73 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid73 : v73.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded73 (build_sub map73_inc (map_build map73_hom bad))
def v74 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1e3dc0abb62bb7a) 64) 0x800f807ffe0007ff),25,72,9,[(Nat.lor (Nat.shiftLeft (0x822002000) 64) 0x7ff07ffffffff800), (Nat.lor (Nat.shiftLeft (0x40000120004a) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x3e000007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfff07f801fffff80), (Nat.lor (Nat.shiftLeft (0x1a2940209600a48) 64) 0xfff07ffc1fffff80), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0xf800000000000)]⟩
def map74 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 108, 108, 108]
def repacked74 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x80200802008020) 64) 0x3fffffff00000), (Nat.lor (Nat.shiftLeft (0x102409024090240) 64) 0x800000003ffffc00), (Nat.lor (Nat.shiftLeft (0x220882208822088) 64) 0xffc00003ff), (Nat.lor (Nat.shiftLeft (0x3d4b52d4b52d4b52) 64) 0x8003ff003ffffc00), (Nat.lor (Nat.shiftLeft (0x3f01c0701c0701c0) 64) 0x7ffc000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map74_hom : Restriction (repack map74) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map74_inc : (survivors (repack map74) v74.av).toFinset ⊆ repacked74.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded74 : excludes 9 repacked74 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid74 : v74.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded74 (build_sub map74_inc (map_build map74_hom bad))
def v75 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x39fb9c33dd768a7c) 64) 0xfff0007ffe0007ff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x60c63cc23a975cf) 64) 0x800fff8001fff87f), (Nat.lor (Nat.shiftLeft (0x724e7cc2b897fc3) 64) 0xfe0000001e000780), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0xfff83e1fff87f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0007ffe000000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c00000000)]⟩
def map75 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 66, 67, 68, 82, 86, 90, 69, 96, 84, 101, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 96, 84, 101, 63, 66, 68, 82, 86, 90, 73, 84, 66, 68, 82, 90, 69, 96, 84, 66, 67, 82, 86, 90, 108, 84, 101, 66, 82, 90, 73, 69, 108, 84, 63, 68, 82, 86, 90, 73, 96, 84, 101]
def repacked75 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x2040c081801c03) 64) 0x80000000000007ff), (Nat.lor (Nat.shiftLeft (0x40e0808200e0040) 64) 0x3f800000000000), (Nat.lor (Nat.shiftLeft (0x422000020820400) 64) 0xffc00000fffff800), (Nat.lor (Nat.shiftLeft (0x8440019021420c4) 64) 0x7f000007ff), (Nat.lor (Nat.shiftLeft (0x1291d566d5214929) 64) 0x3fffffff000000), (Nat.lor (Nat.shiftLeft (0x21082a8008489212) 64) 0x7f8000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map75_hom : Restriction (repack map75) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map75_inc : (survivors (repack map75) v75.av).toFinset ⊆ repacked75.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded75 : excludes 8 repacked75 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid75 : v75.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded75 (build_sub map75_inc (map_build map75_hom bad))
def v76 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2de7dc29ab226a6a) 64) 0xfe0f807ffe00007f),29,73,9,[(Nat.lor (Nat.shiftLeft (0x822002000) 64) 0x1f07fffffffff80), (Nat.lor (Nat.shiftLeft (0x40000120004a) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x1f07f83e1ffffff), (Nat.lor (Nat.shiftLeft (0x1338a7d65ddd9fd5) 64) 0xfe0000001e000000), (Nat.lor (Nat.shiftLeft (0x13fbbfd6dcdf9fb5) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x1bfbbfd7dcdf9fb5) 64) 0x1ffff83e1ffffff), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c00000000)]⟩
def map76 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 101, 101, 101]
def repacked76 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x10040100401004) 64) 0xfffffffc00), (Nat.lor (Nat.shiftLeft (0x22088220882208) 64) 0xfffc0000000ffc00), (Nat.lor (Nat.shiftLeft (0xe0380e0380e038) 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft (0x240902409024090) 64) 0x3ff003ff), (Nat.lor (Nat.shiftLeft (0x2e0b82e0b82e0b8) 64) 0x3ff003ff003ff), (Nat.lor (Nat.shiftLeft (0x3c89224892248922) 64) 0xffc0000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map76_hom : Restriction (repack map76) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map76_inc : (survivors (repack map76) v76.av).toFinset ⊆ repacked76.toFinset := by decide +kernel
def availRoots76 := repacked76.sublists.filter (viable 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank76root0 : ((availRoots76.drop 0).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
def xxg76i1 := expand 8 ((availRoots76.drop 1).take 1)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg76i1c0 : ((xxg76i1.drop 0).take 10).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg76i1c1 : ((xxg76i1.drop 10).take 8).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg76i1c2 : ((xxg76i1.drop 18).take 10).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg76i1c3 : ((xxg76i1.drop 28).take 7).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg76i1c4 : ((xxg76i1.drop 35).take 8).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg76i1c5 : ((xxg76i1.drop 43).take 13).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg76i1tail : (xxg76i1.drop 56).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg76i1all : xxg76i1.all (fun l => !nopt 8 l) = true := (all_next xxg76i1 (fun l => !nopt 8 l) 0 10 xxg76i1c0 (all_next xxg76i1 (fun l => !nopt 8 l) 10 8 xxg76i1c1 (all_next xxg76i1 (fun l => !nopt 8 l) 18 10 xxg76i1c2 (all_next xxg76i1 (fun l => !nopt 8 l) 28 7 xxg76i1c3 (all_next xxg76i1 (fun l => !nopt 8 l) 35 8 xxg76i1c4 (all_next xxg76i1 (fun l => !nopt 8 l) 43 13 xxg76i1c5 xxg76i1tail))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank76root1 : ((availRoots76.drop 1).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 _ (by decide +kernel) xxg76i1all
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank76root2 : ((availRoots76.drop 2).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank76end : (availRoots76.drop 3).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded76 : excludes 9 repacked76=true := excludes_filter (all_next availRoots76 (fun l => !nopt 9 l) 0 1 bank76root0 (all_next availRoots76 (fun l => !nopt 9 l) 1 1 bank76root1 (all_next availRoots76 (fun l => !nopt 9 l) 2 1 bank76root2 bank76end)))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid76 : v76.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded76 (build_sub map76_inc (map_build map76_hom bad))
def v77 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x724e5c009895fc3) 64) 0xfe0fff800000ff80),7,63,6,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0xf800), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x20021c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x39fb9f3fffffae7c) 64) 0xfff0007fffffffff), (Nat.lor (Nat.shiftLeft (0x3cdf5a7ff776f17f) 64) 0x800f80000000e000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded77 : excludes 6 v77.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid77 : v77.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded77 bad
def v78 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b69adc1999f8ef5) 64) 0xfff07f80003f1fff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0xf807fffc7e07f), (Nat.lor (Nat.shiftLeft (0x120821c0009d0485) 64) 0x1f07f8000380000), (Nat.lor (Nat.shiftLeft (0x25b6d63e6f607b4a) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x269e73fe67e975cf) 64) 0x800fffffffc0e07f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded78 : excludes 7 v78.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid78 : v78.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded78 bad
def v79 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b69ad41899b0e65) 64) 0xfff07f80003f187f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x200214000890401) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0xf807fffc7e7ff), (Nat.lor (Nat.shiftLeft (0x1008000000100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x249e52fe7764f1df) 64) 0x800f807fffc0e7ff), (Nat.lor (Nat.shiftLeft (0x25f7debeff66fbfa) 64) 0xfff07f8000001800)]⟩
def map79 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84]
def repacked79 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe070381c0e0703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x100804020100804) 64) 0xffffffe00), (Nat.lor (Nat.shiftLeft (0x6030180c0603018) 64) 0x3ffff000000000), (Nat.lor (Nat.shiftLeft (0x6231188c4623118) 64) 0xfffffff00003fe00), (Nat.lor (Nat.shiftLeft (0x944a25128944a25) 64) 0x1ff000000000), (Nat.lor (Nat.shiftLeft (0x140a05028140a050) 64) 0x7fc01ff), (Nat.lor (Nat.shiftLeft (0x2090482412090482) 64) 0x3fe00ff8000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map79_hom : Restriction (repack map79) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map79_inc : (survivors (repack map79) v79.av).toFinset ⊆ repacked79.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded79 : excludes 8 repacked79 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid79 : v79.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded79 (build_sub map79_inc (map_build map79_hom bad))
def v80 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x27a6b72c2a896e00) 64) 0x7e0ffffc1fc0f800),11,74,8,[(Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7ff00003fe3f1fff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x404000822006000) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x185949d3d5ff95ff) 64) 0x81f00003e1ffffff), (Nat.lor (Nat.shiftLeft (0x1a596bd7d5ff95ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x38db59f3d5ff95ff) 64) 0x81f0007fe1ffffff)]⟩
def map80 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 74, 98, 77, 73, 108, 109, 78, 101, 74, 98, 77, 73, 108, 109, 78, 101, 74, 98, 77, 73, 108, 109, 78, 101, 74, 98, 77, 73, 108, 109, 78, 101, 74, 98, 77, 73, 108, 109, 78, 101, 74, 98, 77, 73, 108, 109, 78, 101, 98, 77, 73, 108, 109, 78, 101, 74, 98, 77, 73, 108, 109, 78, 101]
def repacked80 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40008080808080) 64) 0x8000000000ffffff), (Nat.lor (Nat.shiftLeft (0x181830303030303) 64) 0xffff000000), (Nat.lor (Nat.shiftLeft (0x202040404040404) 64) 0x7f800000ff0000ff), (Nat.lor (Nat.shiftLeft (0x6060c0c0c0c0c0c) 64) 0x7fff0000000000), (Nat.lor (Nat.shiftLeft (0x8c8919191919191) 64) 0x8000ff0000000000), (Nat.lor (Nat.shiftLeft (0x1111222222222222) 64) 0x7f00000000ff00), (Nat.lor (Nat.shiftLeft (0x246448c8c8c8c8c8) 64) 0x800000ff00ffffff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map80_hom : Restriction (repack map80) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map80_inc : (survivors (repack map80) v80.av).toFinset ⊆ repacked80.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded80 : excludes 8 repacked80 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid80 : v80.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded80 (build_sub map80_inc (map_build map80_hom bad))
def v81 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1e3dc0abb62bb7a) 64) 0x800f807ffe0007ff),0,63,9,[(Nat.lor (Nat.shiftLeft (0x822002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7ff07f83e1fff87f), (Nat.lor (Nat.shiftLeft (0x82100200600008) 64) 0x7c00000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x1e39c0aba42bb30) 64) 0xf807ffe000780), (Nat.lor (Nat.shiftLeft (0x3f3ca7f54d9d4ec5) 64) 0x800000001e000780)]⟩
def map81 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 108, 108, 108]
def repacked81 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x80200802008020) 64) 0x3fffffff00000), (Nat.lor (Nat.shiftLeft (0x102409024090240) 64) 0x800000003ffffc00), (Nat.lor (Nat.shiftLeft (0x220882208822088) 64) 0xffc00003ff), (Nat.lor (Nat.shiftLeft (0x3c49124491244912) 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft (0x3f01c0701c0701c0) 64) 0x7ffc000000000000), (Nat.lor (Nat.shiftLeft (0x3ff1fc7f1fc7f1fc) 64) 0x7ffffffffffffc00)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map81_hom : Restriction (repack map81) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map81_inc : (survivors (repack map81) v81.av).toFinset ⊆ repacked81.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded81 : excludes 9 repacked81 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid81 : v81.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded81 (build_sub map81_inc (map_build map81_hom bad))
def v82 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xb61adc1998b8ef1) 64) 0xfe007f8000071fff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x71800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x20021c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x8410901908b8430) 64) 0x1ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x349e527e6774714f) 64) 0x81ff807ffff8e07f), (Nat.lor (Nat.shiftLeft (0x35bed63e6f747b4e) 64) 0xfe00000000001f80)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded82 : excludes 7 v82.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid82 : v82.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded82 bad
def v83 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1fb9c12dd668a7c) 64) 0x81f0007ffe0007ff),25,63,9,[(Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0x7e0ffffffffff800), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x3e000007f), (Nat.lor (Nat.shiftLeft (0x82100200600008) 64) 0x7c00000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x3e0c63ed23b975cf) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x3f24e7ed2b997fc3) 64) 0xfe0fff801fffff80), (Nat.lor (Nat.shiftLeft (0x3fefffedabbb7fef) 64) 0x81f000000000007f)]⟩
def map83 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 108, 108, 108]
def repacked83 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x80200802008020) 64) 0x3fffffff00000), (Nat.lor (Nat.shiftLeft (0x102409024090240) 64) 0x800000003ffffc00), (Nat.lor (Nat.shiftLeft (0x210842108421084) 64) 0xffc00003ff), (Nat.lor (Nat.shiftLeft (0x3c49124491244912) 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft (0x3f01c0701c0701c0) 64) 0x7ffc000000000000), (Nat.lor (Nat.shiftLeft (0x3f0fc3f0fc3f0fc3) 64) 0xfffc0000000003ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map83_hom : Restriction (repack map83) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map83_inc : (survivors (repack map83) v83.av).toFinset ⊆ repacked83.toFinset := by decide +kernel
def availRoots83 := repacked83.sublists.filter (viable 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank83root0 : ((availRoots83.drop 0).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank83root1 : ((availRoots83.drop 1).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank83root2 : ((availRoots83.drop 2).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank83root3 : ((availRoots83.drop 3).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank83end : (availRoots83.drop 4).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded83 : excludes 9 repacked83=true := excludes_filter (all_next availRoots83 (fun l => !nopt 9 l) 0 1 bank83root0 (all_next availRoots83 (fun l => !nopt 9 l) 1 1 bank83root1 (all_next availRoots83 (fun l => !nopt 9 l) 2 1 bank83root2 (all_next availRoots83 (fun l => !nopt 9 l) 3 1 bank83root3 bank83end))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid83 : v83.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded83 (build_sub map83_inc (map_build map83_hom bad))
def v84 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xb61adc1998b8ef1) 64) 0xfe007f8000071fff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x1618d00888b0e20) 64) 0x7f8000071800), (Nat.lor (Nat.shiftLeft (0x20021c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1ff807fffffe07f), (Nat.lor (Nat.shiftLeft (0x349e527e6774714f) 64) 0x81ff807ffff8e07f), (Nat.lor (Nat.shiftLeft (0x35bed63e6f747b4e) 64) 0xfe00000000001f80)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded84 : excludes 7 v84.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid84 : v84.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded84 bad
def v85 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33a2b5a208dd0e80) 64) 0x7ff07f8001f81f80),7,71,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1f81800), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f807ffe07ffff), (Nat.lor (Nat.shiftLeft (0xe5d6bddf7abf5ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x1000000000140000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x21a2942208400a00) 64) 0x1f07f8001c00000)]⟩
def map85 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 22, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 71, 82, 86, 74, 73, 108, 109, 84, 101, 71, 82, 86, 74, 73, 108, 109, 84, 101, 71, 82, 86, 74, 73, 108, 109, 84, 101, 71, 82, 86, 74, 73, 108, 109, 84, 101, 71, 82, 86, 74, 73, 108, 109, 84, 101, 71, 82, 86, 74, 73, 108, 109, 84, 101, 71, 82, 86, 74, 73, 108, 109, 84, 101]
def repacked85 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x100804020100804) 64) 0xffffffe00), (Nat.lor (Nat.shiftLeft (0x201008040201008) 64) 0x7fc000000003ffff), (Nat.lor (Nat.shiftLeft (0x924924924924924) 64) 0x80001ff000000000), (Nat.lor (Nat.shiftLeft (0x1048241209048241) 64) 0x3fe00007fc0000), (Nat.lor (Nat.shiftLeft (0x269349a4d269349a) 64) 0x3ffffff8000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map85_hom : Restriction (repack map85) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map85_inc : (survivors (repack map85) v85.av).toFinset ⊆ repacked85.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded85 : excludes 7 repacked85 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid85 : v85.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded85 (build_sub map85_inc (map_build map85_hom bad))
def v86 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33bab7744db90e4d) 64) 0xfff07ffc1ff81800),11,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0xf8003e1ffffff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0xd65cc8bbb46fbf2) 64) 0xfe0f8003fe07ffff), (Nat.lor (Nat.shiftLeft (0xe4d6bcfb3eff5ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0xe5d6bdff7eff5ff) 64) 0x80007ffc1e000000), (Nat.lor (Nat.shiftLeft (0x1018001044100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c01c00000)]⟩
def map86 : List ℕ := [11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 74, 73, 84, 101, 66, 74, 90, 84, 101, 67, 74, 108, 84, 101, 63, 64, 66, 67, 74, 98, 90, 73, 109, 84, 101, 63, 64, 66, 67, 74, 98, 90, 108, 109, 84, 101, 63, 64, 66, 67, 74, 98, 90, 73, 108, 109, 66, 90, 73, 108, 84, 101, 63, 64, 98, 90, 73, 108, 109, 84, 101]
def repacked86 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x20040080842) 64) 0xffff), (Nat.lor (Nat.shiftLeft (0x222102004408004) 64) 0xffc0000007ff003f), (Nat.lor (Nat.shiftLeft (0x606300200401004) 64) 0x3fffc000000000), (Nat.lor (Nat.shiftLeft (0x8e0c7e4fc9f8c63) 64) 0x8000ffc000000000), (Nat.lor (Nat.shiftLeft (0x9e1cfe5fcbf8ce3) 64) 0x8000ffffffff0000), (Nat.lor (Nat.shiftLeft (0x11098889112221a8) 64) 0x3f0000000007c0), (Nat.lor (Nat.shiftLeft (0x2414211222045610) 64) 0x3ff800f800)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map86_hom : Restriction (repack map86) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map86_inc : (survivors (repack map86) v86.av).toFinset ⊆ repacked86.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded86 : excludes 8 repacked86 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid86 : v86.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded86 (build_sub map86_inc (map_build map86_hom bad))
def v87 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1f6dedc1999fdff7) 64) 0xffffff80003fffff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3ff800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7fffc7007f), (Nat.lor (Nat.shiftLeft (0x140c400000145106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x21b2963e6f602a48) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x369e73fe67fd75cf) 64) 0x81fffffffff8e07f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded87 : excludes 7 v87.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid87 : v87.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded87 bad
def v88 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1a2978e2ac93f80) 64) 0xffffc1fc0ff80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c0f800), (Nat.lor (Nat.shiftLeft (0x10822893500) 64) 0xf800001c0f800), (Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x82100200400000) 64) 0x7c01c00000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7ff00003fe3f1fff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x3e5d6bf5d5bfc4ff) 64) 0x80007f8000000000)]⟩
def map88 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108]
def repacked88 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x202000404040404) 64) 0xffffff00), (Nat.lor (Nat.shiftLeft (0x646448c8c8c8c8c) 64) 0x807f800000000000), (Nat.lor (Nat.shiftLeft (0xa8a891515151515) 64) 0x7f800000ffffff00), (Nat.lor (Nat.shiftLeft (0xc0c0c1818181818) 64) 0x7fff00000000), (Nat.lor (Nat.shiftLeft (0x1010102020202020) 64) 0xff0000ffff), (Nat.lor (Nat.shiftLeft (0x2121224242424242) 64) 0x7f00ff000000), (Nat.lor (Nat.shiftLeft (0x3030306060606060) 64) 0x7fff800000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map88_hom : Restriction (repack map88) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map88_inc : (survivors (repack map88) v88.av).toFinset ⊆ repacked88.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded88 : excludes 8 repacked88 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid88 : v88.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded88 (build_sub map88_inc (map_build map88_hom bad))
def v89 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2ec77b6da2ab642b) 64) 0xfffffe1c7e07f),0,64,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c7e000), (Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x7fe0000000), (Nat.lor (Nat.shiftLeft (0xc3180080020020) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x404400822006002) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x7ff00003fe3f1fff), (Nat.lor (Nat.shiftLeft (0x1338e7d65dfd9fdf) 64) 0xfff07f801e381fff), (Nat.lor (Nat.shiftLeft (0x13fbffd6ddff9fff) 64) 0xffffff801e381fff), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c01c00000)]⟩
def map89 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 22, 22, 22, 22, 22, 22, 22, 22, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 64, 65, 67, 74, 98, 69, 109, 78, 96, 64, 65, 74, 77, 109, 78, 96, 101, 74, 69, 109, 78, 96, 101, 64, 67, 74, 108, 109, 78, 96, 101, 98, 77, 69, 109, 78, 96, 101, 67, 98, 77, 108, 109, 78, 96, 101, 64, 65, 67, 74, 98, 69, 108, 109, 78, 64, 65, 77, 69, 108, 109, 78, 96]
def repacked89 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x1000001010404) 64) 0x7ffffe00), (Nat.lor (Nat.shiftLeft (0x10200c0c0000808) 64) 0x3fff80000000), (Nat.lor (Nat.shiftLeft (0x408913022a08002) 64) 0x3fc07f800000), (Nat.lor (Nat.shiftLeft (0x60c010102020010) 64) 0x7fffc00000000000), (Nat.lor (Nat.shiftLeft (0x8d3e26245c5172f) 64) 0x807fc000000001ff), (Nat.lor (Nat.shiftLeft (0xedfe36347c7173f) 64) 0xffffc000000001ff), (Nat.lor (Nat.shiftLeft (0x11a0448488082a41) 64) 0x7f8000000001fe00), (Nat.lor (Nat.shiftLeft (0x2204080910124090) 64) 0x3f807e01ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map89_hom : Restriction (repack map89) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map89_inc : (survivors (repack map89) v89.av).toFinset ⊆ repacked89.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded89 : excludes 8 repacked89 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid89 : v89.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded89 (build_sub map89_inc (map_build map89_hom bad))
def v90 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1328a54009990e45) 64) 0xfff07f8000381800),11,63,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0xf807fffffffff), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x200214000890401) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x1008000000100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2cdf5bfff7eff5ff) 64) 0x800f807fffffffff), (Nat.lor (Nat.shiftLeft (0x2df7debfff66fbfa) 64) 0xfe0f807fffc7ffff)]⟩
def map90 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 66, 74, 73, 109, 84, 63, 64, 66, 74, 73, 109, 84, 63, 64, 66, 74, 73, 109, 84, 63, 64, 66, 74, 73, 109, 84, 63, 64, 66, 74, 73, 109, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84]
def repacked90 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40810204) 64) 0x3fff), (Nat.lor (Nat.shiftLeft (0x78f1e3c7) 64) 0x8000000000003fff), (Nat.lor (Nat.shiftLeft (0x81020408) 64) 0xfffc000), (Nat.lor (Nat.shiftLeft (0x89122448) 64) 0xfffffffff000007f), (Nat.lor (Nat.shiftLeft (0x152a54a95) 64) 0x1fc000), (Nat.lor (Nat.shiftLeft (0x3ffffffe24489122) 64) 0xfe03f80)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map90_hom : Restriction (repack map90) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map90_inc : (survivors (repack map90) v90.av).toFinset ⊆ repacked90.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded90 : excludes 7 repacked90 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid90 : v90.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded90 (build_sub map90_inc (map_build map90_hom bad))
def v91 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x39fb9c31cd320a6c) 64) 0xfff0007ffe00007f),34,69,9,[(Nat.lor (Nat.shiftLeft (0x800000120004c) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0xfffffffffff80), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e000000), (Nat.lor (Nat.shiftLeft (0x7e7ffcebacfffb3) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0xe456bcfb2cff5b3) 64) 0x3e000007f), (Nat.lor (Nat.shiftLeft (0x208a10200120004c) 64) 0x800ffffc01ffffff)]⟩
def map91 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 63, 66, 67, 90, 73, 69, 108, 96, 84, 101, 101, 101, 101]
def repacked91 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x10040100401004) 64) 0xfffffffc00), (Nat.lor (Nat.shiftLeft (0x22088220882208) 64) 0xfffc0000000ffc00), (Nat.lor (Nat.shiftLeft (0xe0380e0380e038) 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft (0x140501405014050) 64) 0x3ff003ff), (Nat.lor (Nat.shiftLeft (0x3c8f23c8f23c8f23) 64) 0x800000ffc00003ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map91_hom : Restriction (repack map91) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map91_inc : (survivors (repack map91) v91.av).toFinset ⊆ repacked91.toFinset := by decide +kernel
def availRoots91 := repacked91.sublists.filter (viable 9)
def xxg91i0 := expand 8 ((availRoots91.drop 0).take 1)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c0 : ((xxg91i0.drop 0).take 5).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c1 : ((xxg91i0.drop 5).take 5).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c2 : ((xxg91i0.drop 10).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c3 : ((xxg91i0.drop 13).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c4 : ((xxg91i0.drop 16).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c5 : ((xxg91i0.drop 20).take 5).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c6 : ((xxg91i0.drop 25).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c7 : ((xxg91i0.drop 29).take 5).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0c8 : ((xxg91i0.drop 34).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0tail : (xxg91i0.drop 36).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg91i0all : xxg91i0.all (fun l => !nopt 8 l) = true := (all_next xxg91i0 (fun l => !nopt 8 l) 0 5 xxg91i0c0 (all_next xxg91i0 (fun l => !nopt 8 l) 5 5 xxg91i0c1 (all_next xxg91i0 (fun l => !nopt 8 l) 10 3 xxg91i0c2 (all_next xxg91i0 (fun l => !nopt 8 l) 13 3 xxg91i0c3 (all_next xxg91i0 (fun l => !nopt 8 l) 16 4 xxg91i0c4 (all_next xxg91i0 (fun l => !nopt 8 l) 20 5 xxg91i0c5 (all_next xxg91i0 (fun l => !nopt 8 l) 25 4 xxg91i0c6 (all_next xxg91i0 (fun l => !nopt 8 l) 29 5 xxg91i0c7 (all_next xxg91i0 (fun l => !nopt 8 l) 34 2 xxg91i0c8 xxg91i0tail)))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank91root0 : ((availRoots91.drop 0).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 _ (by decide +kernel) xxg91i0all
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank91root1 : ((availRoots91.drop 1).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank91end : (availRoots91.drop 2).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded91 : excludes 9 repacked91=true := excludes_filter (all_next availRoots91 (fun l => !nopt 9 l) 0 1 bank91root0 (all_next availRoots91 (fun l => !nopt 9 l) 1 1 bank91root1 bank91end))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid91 : v91.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded91 (build_sub map91_inc (map_build map91_hom bad))
def v92 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xe452b8db28bf5b0) 64) 0xfff83e007e000),13,71,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7ff0007c1fffffff), (Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x3e0000000), (Nat.lor (Nat.shiftLeft (0x41080080020020) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e0070000), (Nat.lor (Nat.shiftLeft (0x3bfbfff7ddff8eff) 64) 0x80007f83e0070000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded92 : excludes 7 v92.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid92 : v92.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded92 bad
def v93 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2de7dc29ab226a6a) 64) 0xfe0f807fffc7f87f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x822002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x404400822006002) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x1f07f83e03f07ff), (Nat.lor (Nat.shiftLeft (0x121863d655fd95df) 64) 0x81f07f80003807ff), (Nat.lor (Nat.shiftLeft (0x1338a7d65ddd9fd5) 64) 0xfe0000001fc7f800), (Nat.lor (Nat.shiftLeft (0x21e39c2088220a28) 64) 0xf807c01c00000)]⟩
def map93 : List ℕ := [0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 65, 67, 69, 96, 101, 63, 65, 67, 73, 108, 78, 96, 101, 63, 65, 77, 73, 78, 96, 101, 63, 73, 69, 96, 101, 63, 67, 73, 108, 78, 101, 63, 77, 73, 78, 101, 77, 69, 78, 96, 67, 77, 69, 108, 78, 96, 101, 65, 73, 69, 108, 78, 101, 63, 65, 67, 77, 73, 108, 78, 96, 101]
def repacked93 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe08100861060e3) 64) 0x800000000000003f), (Nat.lor (Nat.shiftLeft (0x100021100008000) 64) 0xffff00000000), (Nat.lor (Nat.shiftLeft (0x22100028a312120) 64) 0xffc0001fffffffc0), (Nat.lor (Nat.shiftLeft (0x6070c2218610304) 64) 0x3f000000000000), (Nat.lor (Nat.shiftLeft (0x94892552002c441) 64) 0x3f0000001fc000), (Nat.lor (Nat.shiftLeft (0x100224a000c4080c) 64) 0x1e003e0003f), (Nat.lor (Nat.shiftLeft (0x26974d2a5d691396) 64) 0x3ffe00fc000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map93_hom : Restriction (repack map93) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map93_inc : (survivors (repack map93) v93.av).toFinset ⊆ repacked93.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded93 : excludes 8 repacked93 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid93 : v93.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded93 (build_sub map93_inc (map_build map93_hom bad))
def v94 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1a2978e2ac93f80) 64) 0xffffc1fc0ff80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x822003100) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c0f800), (Nat.lor (Nat.shiftLeft (0x30c22892400) 64) 0x7c1fc0f800), (Nat.lor (Nat.shiftLeft (0x82100200400000) 64) 0x7c01c00000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7ff00003fe3f1fff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x3e5d6bf5d5bfc4ff) 64) 0x80007f8000000000)]⟩
def map94 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 74, 98, 77, 73, 108, 71, 72, 86, 98, 77, 73, 108]
def repacked94 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x4040404040404) 64) 0xffffff00), (Nat.lor (Nat.shiftLeft (0x48c8c8c8c8c8c8c) 64) 0x80ff000000000000), (Nat.lor (Nat.shiftLeft (0x911111111111111) 64) 0x7f00000000ff0000), (Nat.lor (Nat.shiftLeft (0xc1c1c1c1c1c1c1c) 64) 0xffffffffff00), (Nat.lor (Nat.shiftLeft (0x1020202020202020) 64) 0xff0000ffff), (Nat.lor (Nat.shiftLeft (0x2242424242424242) 64) 0xff00ff000000), (Nat.lor (Nat.shiftLeft (0x3060606060606060) 64) 0x7fff000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map94_hom : Restriction (repack map94) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map94_inc : (survivors (repack map94) v94.av).toFinset ⊆ repacked94.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded94 : excludes 8 repacked94 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid94 : v94.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded94 (build_sub map94_inc (map_build map94_hom bad))
def v95 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2de7dc29ab226a6a) 64) 0xfe0f807ffe00007f),57,101,9,[(Nat.lor (Nat.shiftLeft (0x822002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x40000120004a) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfff07f801fffff80), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x3e000007f), (Nat.lor (Nat.shiftLeft (0x3adb3bf7d4ff95bd) 64) 0x7fe000007f)]⟩
def map95 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 63, 65, 67, 77, 73, 69, 108, 78, 96, 101, 101, 101, 101]
def repacked95 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x10040100401004) 64) 0xfffffffc00), (Nat.lor (Nat.shiftLeft (0x22088220882208) 64) 0xfffc0000000ffc00), (Nat.lor (Nat.shiftLeft (0xe0380e0380e038) 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft (0x240902409024090) 64) 0x3ff003ff), (Nat.lor (Nat.shiftLeft (0x3ec9b26c9b26c9b2) 64) 0xfffff003ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map95_hom : Restriction (repack map95) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map95_inc : (survivors (repack map95) v95.av).toFinset ⊆ repacked95.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded95 : excludes 9 repacked95 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid95 : v95.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded95 (build_sub map95_inc (map_build map95_hom bad))
def v96 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33bab7744db90e4d) 64) 0xfff07ffc1ff81800),11,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0xf8003e1ffffff), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0xd65cc8bbb46fbf2) 64) 0xfe0f8003fe07ffff), (Nat.lor (Nat.shiftLeft (0xe4d6bcfb3eff5ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x1018001044100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x21a2942008200a08) 64) 0x1f07ffc01c00000)]⟩
def map96 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 63, 64, 74, 73, 109, 84, 101, 64, 66, 74, 90, 109, 84, 101, 64, 67, 74, 73, 108, 109, 84, 101, 63, 64, 98, 90, 73, 109, 84, 101, 64, 67, 98, 90, 73, 108, 109, 84, 101, 63, 64, 66, 67, 74, 98, 73, 108, 109, 101, 66, 67, 90, 73, 108, 84, 101, 63, 64, 66, 73, 109, 84, 101]
def repacked96 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40000008102) 64) 0x3fffff), (Nat.lor (Nat.shiftLeft (0x4080181800200) 64) 0x7fffc00000), (Nat.lor (Nat.shiftLeft (0x418300602030004) 64) 0xffff8000000000), (Nat.lor (Nat.shiftLeft (0x488104202210004) 64) 0xff0000003fc0007f), (Nat.lor (Nat.shiftLeft (0xb834fc8e4e4e5cb) 64) 0x8001ff8000000000), (Nat.lor (Nat.shiftLeft (0x1225011109080a90) 64) 0xfe000000003f80), (Nat.lor (Nat.shiftLeft (0x245ab22652135024) 64) 0xffffffc03fc000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map96_hom : Restriction (repack map96) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map96_inc : (survivors (repack map96) v96.av).toFinset ⊆ repacked96.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded96 : excludes 8 repacked96 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid96 : v96.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded96 (build_sub map96_inc (map_build map96_hom bad))
def v97 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1f65ad81989fdfb0) 64) 0x7fffff80003fff80),7,71,7,[(Nat.lor (Nat.shiftLeft (0x120850008890e00) 64) 0x7e00007fffffffff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x70000), (Nat.lor (Nat.shiftLeft (0x2adb7bfff7eba4ff) 64) 0x80007f8000070000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded97 : excludes 7 v97.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid97 : v97.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded97 bad
def v98 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1fb9c12dd668a7c) 64) 0x81f0007ffe0007ff),52,108,9,[(Nat.lor (Nat.shiftLeft (0x800000120004c) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x3e000007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0x800000001e000780), (Nat.lor (Nat.shiftLeft (0x1618c0099028a70) 64) 0x80000003fe0007ff), (Nat.lor (Nat.shiftLeft (0x3e8673ef22f9758b) 64) 0x7c00000000), (Nat.lor (Nat.shiftLeft (0x3fe7ffedaa9b7fa3) 64) 0x7fffff8001fff800)]⟩
def map98 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 108, 108, 108]
def repacked98 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe0380e0380e03) 64) 0x80000000000003ff), (Nat.lor (Nat.shiftLeft (0x80200802008020) 64) 0x3fffffff00000), (Nat.lor (Nat.shiftLeft (0x102409024090240) 64) 0x800000003ffffc00), (Nat.lor (Nat.shiftLeft (0x210842108421084) 64) 0xffc00003ff), (Nat.lor (Nat.shiftLeft (0x312c4b12c4b12c4) 64) 0x800000ffffffffff), (Nat.lor (Nat.shiftLeft (0x3c49124491244912) 64) 0x3ff0000000000), (Nat.lor (Nat.shiftLeft (0x3f01c0701c0701c0) 64) 0x7ffc000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map98_hom : Restriction (repack map98) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map98_inc : (survivors (repack map98) v98.av).toFinset ⊆ repacked98.toFinset := by decide +kernel
def availRoots98 := repacked98.sublists.filter (viable 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank98root0 : ((availRoots98.drop 0).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank98root1 : ((availRoots98.drop 1).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank98root2 : ((availRoots98.drop 2).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank98root3 : ((availRoots98.drop 3).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank98end : (availRoots98.drop 4).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded98 : excludes 9 repacked98=true := excludes_filter (all_next availRoots98 (fun l => !nopt 9 l) 0 1 bank98root0 (all_next availRoots98 (fun l => !nopt 9 l) 1 1 bank98root1 (all_next availRoots98 (fun l => !nopt 9 l) 2 1 bank98root2 (all_next availRoots98 (fun l => !nopt 9 l) 3 1 bank98root3 bank98end))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid98 : v98.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded98 (build_sub map98_inc (map_build map98_hom bad))
def v99 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2de7dc2bbb62fb7a) 64) 0xfe0f807ffe0007ff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf807ffe000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f07f83e1fff87f), (Nat.lor (Nat.shiftLeft (0x121863d445bd04cf) 64) 0x81f07f8001fff87f), (Nat.lor (Nat.shiftLeft (0x1338a7d44d9d0ec5) 64) 0xfe0000001e000780), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c00000000)]⟩
def map99 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 65, 67, 72, 68, 86, 77, 69, 78, 96, 101, 63, 65, 67, 72, 68, 86, 77, 73, 69, 108, 78, 96, 101, 63, 65, 72, 68, 86, 77, 73, 78, 65, 72, 68, 77, 69, 78, 96, 65, 67, 72, 86, 77, 108, 78, 101, 65, 72, 77, 73, 69, 108, 78, 63, 72, 68, 86, 77, 73, 78, 96, 101]
def repacked99 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x2040c081801c03) 64) 0x80000000000007ff), (Nat.lor (Nat.shiftLeft (0x40e0808200e0040) 64) 0x3f800000000000), (Nat.lor (Nat.shiftLeft (0x422000020820400) 64) 0xffc00000fffff800), (Nat.lor (Nat.shiftLeft (0xa51d555d31128a5) 64) 0x3fffffff000000), (Nat.lor (Nat.shiftLeft (0x1084002a04244148) 64) 0x7f000007ff), (Nat.lor (Nat.shiftLeft (0x21082a8008489212) 64) 0x7f8000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map99_hom : Restriction (repack map99) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map99_inc : (survivors (repack map99) v99.av).toFinset ⊆ repacked99.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded99 : excludes 8 repacked99 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid99 : v99.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded99 (build_sub map99_inc (map_build map99_hom bad))
def v100 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xd65cc019902db72) 64) 0xfe0f8000000007ff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x404400000005102) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x329a73fe67fd24cf) 64) 0x81f07ffffffff87f), (Nat.lor (Nat.shiftLeft (0x33bab7fe6ffd2ecd) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded100 : excludes 7 v100.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid100 : v100.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded100 bad
def v101 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xb61acc199028af1) 64) 0xfe007f80000007ff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x349e537e67fd754f) 64) 0x81ff807ffffff87f), (Nat.lor (Nat.shiftLeft (0x35bed73e6ffd7f4e) 64) 0xfe00000000000780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded101 : excludes 7 v101.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid101 : v101.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded101 bad
def v102 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b297964ccd0e80) 64) 0x1f07ffc1ff81f80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1f81800), (Nat.lor (Nat.shiftLeft (0x10001044040000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x92101244440000) 64) 0x1f0007c01f80000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f8003fe07ffff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3e4d6bedb3bbf5ff) 64) 0x80007f8000000000)]⟩
def map102 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 90, 73, 108]
def repacked102 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x404040404040404) 64) 0xffffff00), (Nat.lor (Nat.shiftLeft (0x48c8c8c8c8c8c8c) 64) 0x80ff000000000000), (Nat.lor (Nat.shiftLeft (0x818181818181818) 64) 0xffff00000000), (Nat.lor (Nat.shiftLeft (0x911111111111111) 64) 0x7f00000000ff0000), (Nat.lor (Nat.shiftLeft (0x1020202020202020) 64) 0xff0000ffff), (Nat.lor (Nat.shiftLeft (0x2b53535353535353) 64) 0x7f00ff00ffff0000), (Nat.lor (Nat.shiftLeft (0x3060606060606060) 64) 0x7fff000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map102_hom : Restriction (repack map102) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map102_inc : (survivors (repack map102) v102.av).toFinset ⊆ repacked102.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded102 : excludes 8 repacked102 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid102 : v102.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded102 (build_sub map102_inc (map_build map102_hom bad))
def v103 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x724e54009894e43) 64) 0xfe0fff800000f800),11,63,6,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1f0007fffffffff), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x200214000890401) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x39fb9ebfff76bbfc) 64) 0xfff0007fffff1fff), (Nat.lor (Nat.shiftLeft (0x3edf7bfff7fff5ff) 64) 0x800fff800000e000)]⟩
def map103 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 65, 74, 73, 109, 78, 63, 64, 65, 74, 73, 109, 78, 63, 64, 65, 74, 73, 109, 78, 63, 64, 65, 74, 73, 109, 78, 63, 64, 65, 74, 73, 109, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78]
def repacked103 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40810204) 64) 0x3fff), (Nat.lor (Nat.shiftLeft (0x81020408) 64) 0xfffc000), (Nat.lor (Nat.shiftLeft (0x89122448) 64) 0xfffffffff000007f), (Nat.lor (Nat.shiftLeft (0x152a54a95) 64) 0x1fc000), (Nat.lor (Nat.shiftLeft (0x3fffffff7efdfbf7) 64) 0x800000000fffff80)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map103_hom : Restriction (repack map103) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map103_inc : (survivors (repack map103) v103.av).toFinset ⊆ repacked103.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded103 : excludes 6 repacked103 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid103 : v103.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded103 (build_sub map103_inc (map_build map103_hom bad))
def v104 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc35bceb2ebb5bb) 64) 0xfffffe1c7e07f),0,64,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c7e000), (Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x7fe0000000), (Nat.lor (Nat.shiftLeft (0x400822003102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x82100200600008) 64) 0x7c01c00000), (Nat.lor (Nat.shiftLeft (0xc3180090028030) 64) 0x7fffff83fe3f1fff), (Nat.lor (Nat.shiftLeft (0x3f3ce7f54dbd4ecf) 64) 0xfff07f801e381fff), (Nat.lor (Nat.shiftLeft (0x3ffffff5cdbf4eef) 64) 0xffffff801e381fff)]⟩
def map104 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 22, 22, 22, 22, 22, 22, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 64, 65, 67, 71, 72, 68, 86, 74, 98, 69, 108, 64, 65, 71, 72, 68, 86, 74, 77, 69, 72, 68, 86, 74, 69, 108, 67, 72, 68, 86, 74, 108, 72, 68, 86, 98, 77, 69, 108, 67, 72, 68, 86, 98, 77, 108, 64, 65, 67, 71, 68, 74, 98, 69, 108, 64, 65, 71, 72, 68, 77, 69, 108]
def repacked104 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x4000020410040) 64) 0xfffff800), (Nat.lor (Nat.shiftLeft (0x1cde44422411cc7) 64) 0x807fc000000007ff), (Nat.lor (Nat.shiftLeft (0x8080c0c00020080) 64) 0x3fff00000000), (Nat.lor (Nat.shiftLeft (0xa804888840a2809) 64) 0x7f800000000ff800), (Nat.lor (Nat.shiftLeft (0x2020926253208222) 64) 0x3f80fc000000), (Nat.lor (Nat.shiftLeft (0x31fdf47463c51fc7) 64) 0xffffc000000007ff), (Nat.lor (Nat.shiftLeft (0x3432113149944310) 64) 0x7fffc07f03f007ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map104_hom : Restriction (repack map104) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map104_inc : (survivors (repack map104) v104.av).toFinset ⊆ repacked104.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded104 : excludes 7 repacked104 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid104 : v104.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded104 (build_sub map104_inc (map_build map104_hom bad))
def v105 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1f6dedc1999fdff7) 64) 0xffffff80003fffff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x361adc0888b0ea1) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x361adc0888b0ea1) 64) 0x1ffff80003ff800), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7fffc7007f), (Nat.lor (Nat.shiftLeft (0x209a527e6760204f) 64) 0x8000007fffc0007f), (Nat.lor (Nat.shiftLeft (0x21b2963e6f602a48) 64) 0xfe00000000001f80)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded105 : excludes 8 v105.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid105 : v105.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded105 bad
def v106 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65ed41898b4e63) 64) 0xfe0fff800007f87f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7f800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x200214000890401) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x404400000004002) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x1f0007fffff07ff), (Nat.lor (Nat.shiftLeft (0x31ba96be7f74bbdc) 64) 0xfe00000000001800), (Nat.lor (Nat.shiftLeft (0x349e52fe7774f1df) 64) 0x81ff807ffff8e7ff)]⟩
def map106 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 16, 39, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96]
def repacked106 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x100804020100804) 64) 0xffffffe00), (Nat.lor (Nat.shiftLeft (0x221108844221108) 64) 0xffc000000003fe00), (Nat.lor (Nat.shiftLeft (0x6030180c0603018) 64) 0x3ffff000000000), (Nat.lor (Nat.shiftLeft (0x944a25128944a25) 64) 0x1ff000000000), (Nat.lor (Nat.shiftLeft (0x1088442211088442) 64) 0x3fe00007fc0000), (Nat.lor (Nat.shiftLeft (0x10e8743a1d0e8743) 64) 0x803fe00007fc01ff), (Nat.lor (Nat.shiftLeft (0x2412090482412090) 64) 0xff80001ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map106_hom : Restriction (repack map106) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map106_inc : (survivors (repack map106) v106.av).toFinset ⊆ repacked106.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded106 : excludes 8 repacked106 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid106 : v106.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded106 (build_sub map106_inc (map_build map106_hom bad))
def v107 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x161cfccbb8bbff3) 64) 0x800fff83fe07ffff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7f800), (Nat.lor (Nat.shiftLeft (0x3cc22892481) 64) 0x7f83fe000000), (Nat.lor (Nat.shiftLeft (0x400822003102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7ff0007fe1ff007f), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x3e9e73f745fd44cf) 64) 0xfff07ffc01f8007f), (Nat.lor (Nat.shiftLeft (0x3fbeb4334d744a4c) 64) 0x800000001e001f80)]⟩
def map107 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 16, 16, 16, 16, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 63, 64, 65, 71, 72, 68, 74, 98, 69, 63, 64, 65, 71, 72, 68, 98, 77, 73, 69, 63, 72, 68, 74, 73, 65, 72, 68, 74, 77, 72, 68, 74, 69, 63, 64, 71, 72, 68, 74, 98, 77, 73, 64, 71, 72, 68, 74, 98, 77, 69, 63, 64, 65, 71, 74, 98, 77, 73, 65, 72, 77, 73, 69]
def repacked107 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x20202044200020) 64) 0x1fff80000), (Nat.lor (Nat.shiftLeft (0x27e666744a44f67) 64) 0x83fc0000000001ff), (Nat.lor (Nat.shiftLeft (0x8f4e6e64c20ca65) 64) 0x3fffffe00000000), (Nat.lor (Nat.shiftLeft (0xe8888881988940a) 64) 0x7c0000001f000000), (Nat.lor (Nat.shiftLeft (0x1102010100450100) 64) 0x800003fe00fffe00), (Nat.lor (Nat.shiftLeft (0x20011010a2122090) 64) 0x3fc01e00001ff), (Nat.lor (Nat.shiftLeft (0x3101010080430080) 64) 0x7ffc000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map107_hom : Restriction (repack map107) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map107_inc : (survivors (repack map107) v107.av).toFinset ⊆ repacked107.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded107 : excludes 8 repacked107 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid107 : v107.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded107 (build_sub map107_inc (map_build map107_hom bad))
def v108 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b69ad41899b0e65) 64) 0xfff07f80003f187f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0xf807fffc7e7ff), (Nat.lor (Nat.shiftLeft (0x1008000000100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x1208214000990405) 64) 0x1f07f8000380000), (Nat.lor (Nat.shiftLeft (0x249e52fe7764f1df) 64) 0x800f807fffc0e7ff), (Nat.lor (Nat.shiftLeft (0x25b6d6be7f64fbda) 64) 0xfe00000000001800)]⟩
def map108 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84]
def repacked108 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe070381c0e0703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x100804020100804) 64) 0xffffffe00), (Nat.lor (Nat.shiftLeft (0x221108844221108) 64) 0xffc000000003fe00), (Nat.lor (Nat.shiftLeft (0x6030180c0603018) 64) 0x3ffff000000000), (Nat.lor (Nat.shiftLeft (0x140a05028140a050) 64) 0x7fc01ff), (Nat.lor (Nat.shiftLeft (0x2090482412090482) 64) 0x3fe00ff8000000), (Nat.lor (Nat.shiftLeft (0x29d4ea753a9d4ea7) 64) 0x3ffffff8000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map108_hom : Restriction (repack map108) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map108_inc : (survivors (repack map108) v108.av).toFinset ⊆ repacked108.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded108 : excludes 8 repacked108 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid108 : v108.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded108 (build_sub map108_inc (map_build map108_hom bad))
def v109 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2fe7ff6dabab6e6b) 64) 0xfe0fffffffc7f87f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c7f800), (Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x9e39c0188020a20) 64) 0x1ffff83e03f07ff), (Nat.lor (Nat.shiftLeft (0x113884925d549bd4) 64) 0xfe0000001e001800), (Nat.lor (Nat.shiftLeft (0x121863d655fd95df) 64) 0x81f07f80003807ff), (Nat.lor (Nat.shiftLeft (0x161c63de77fdf5df) 64) 0x81ffff800038e7ff), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c01c00000)]⟩
def map109 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 22, 22, 22, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 63, 64, 65, 67, 74, 98, 69, 109, 78, 96, 63, 74, 73, 78, 96, 64, 65, 67, 74, 98, 77, 109, 78, 101, 74, 73, 69, 96, 108, 96, 101, 63, 98, 77, 73, 98, 77, 73, 69, 96, 101, 67, 77, 78, 101, 64, 65, 74, 98, 69, 109, 65, 73, 69, 108, 78, 96, 63, 73, 69, 78, 96, 101]
def repacked109 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x400000820408) 64) 0x7ffffc00), (Nat.lor (Nat.shiftLeft (0x820d800c0010) 64) 0x1fff80000000), (Nat.lor (Nat.shiftLeft (0x106f104c097c65f) 64) 0x8007e000000003ff), (Nat.lor (Nat.shiftLeft (0x308001241000a00) 64) 0xfe00000780007c00), (Nat.lor (Nat.shiftLeft (0x63900320b000820) 64) 0x1ffe00000000000), (Nat.lor (Nat.shiftLeft (0x946f70dc0bfd6df) 64) 0x81ffe00000ff83ff), (Nat.lor (Nat.shiftLeft (0x16b900721f002920) 64) 0x1ffe1f80f0003ff), (Nat.lor (Nat.shiftLeft (0x2020098028410004) 64) 0x1e0070000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map109_hom : Restriction (repack map109) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map109_inc : (survivors (repack map109) v109.av).toFinset ⊆ repacked109.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded109 : excludes 8 repacked109 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid109 : v109.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded109 (build_sub map109_inc (map_build map109_hom bad))
def v110 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1f6dedc1999fdff7) 64) 0xffffff80003fffff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x1618d00888b0e20) 64) 0x1ffff80003ff800), (Nat.lor (Nat.shiftLeft (0x361adc0888b0ea1) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7fffc7007f), (Nat.lor (Nat.shiftLeft (0x209a527e6760204f) 64) 0x8000007fffc0007f), (Nat.lor (Nat.shiftLeft (0x21b2963e6f602a48) 64) 0xfe00000000001f80)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded110 : excludes 8 v110.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid110 : v110.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded110 bad
def v111 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65edc1998bdff3) 64) 0xfe0fff800007ffff),0,63,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7f800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x60461c000895583) 64) 0xfff800000e000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x1f0007fffff007f), (Nat.lor (Nat.shiftLeft (0x31ba963e6f742a4c) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x329a73fe67fd24cf) 64) 0x81f07ffffff8007f)]⟩
def map111 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 63, 64, 65, 71, 72, 68, 74, 69, 109, 78, 96, 63, 64, 65, 71, 72, 68, 73, 69, 109, 78, 96, 63, 72, 68, 74, 73, 78, 96, 64, 65, 71, 72, 68, 74, 109, 78, 96, 72, 68, 69, 96, 64, 65, 71, 72, 74, 109, 78, 64, 65, 71, 72, 73, 69, 109, 78, 63, 72, 68, 73, 78, 96]
def repacked111 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x200201000020) 64) 0x3ffffc00000), (Nat.lor (Nat.shiftLeft (0x1476e0671243ca7) 64) 0x8001fc00000007ff), (Nat.lor (Nat.shiftLeft (0x830008002030040) 64) 0x1fffc0000000000), (Nat.lor (Nat.shiftLeft (0x910000002210400) 64) 0xfe0000001ffff800), (Nat.lor (Nat.shiftLeft (0x12cffe2ef54c79af) 64) 0x1fffc3fe0000000), (Nat.lor (Nat.shiftLeft (0x242001d108928250) 64) 0x3c0000007ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map111_hom : Restriction (repack map111) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map111_inc : (survivors (repack map111) v111.av).toFinset ⊆ repacked111.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded111 : excludes 7 repacked111 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid111 : v111.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded111 (build_sub map111_inc (map_build map111_hom bad))
def v112 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x161cdc0998b9ff3) 64) 0x800fff800007ffff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7f800), (Nat.lor (Nat.shiftLeft (0x1c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x41c000891583) 64) 0xfff800000e000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7ff0007fffff007f), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x3e9e727f6774604f) 64) 0xfff0007ffff8007f), (Nat.lor (Nat.shiftLeft (0x3fbeb63f6f746a4c) 64) 0x8000000000001f80)]⟩
def map112 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 16, 39, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 47, 63, 64, 65, 71, 72, 68, 74, 73, 69, 63, 64, 65, 71, 72, 68, 74, 73, 69, 63, 64, 65, 71, 72, 68, 74, 73, 69, 63, 64, 65, 71, 72, 68, 74, 73, 69, 63, 64, 65, 71, 72, 68, 74, 73, 69, 63, 64, 65, 71, 72, 68, 74, 73, 69, 63, 64, 65, 71, 72, 68, 74, 73, 69]
def repacked112 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe070381c0e0703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x804020100804020) 64) 0x1ffffffc0000), (Nat.lor (Nat.shiftLeft (0x944a25128944a25) 64) 0x3fe00000000000), (Nat.lor (Nat.shiftLeft (0xbc5e2f178bc5e2f) 64) 0x7fffe00ff8000000), (Nat.lor (Nat.shiftLeft (0x1028140a05028140) 64) 0x8000000007fffe00), (Nat.lor (Nat.shiftLeft (0x2412090482412090) 64) 0x1ff0000001ff), (Nat.lor (Nat.shiftLeft (0x30180c06030180c0) 64) 0x7fffe00000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map112_hom : Restriction (repack map112) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map112_inc : (survivors (repack map112) v112.av).toFinset ⊆ repacked112.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded112 : excludes 8 repacked112 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid112 : v112.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded112 (build_sub map112_inc (map_build map112_hom bad))
def v113 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33b2b7344c990e00) 64) 0x7ff07ffc1ff81800),11,74,8,[(Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f8003fe07ffff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0xc4d49cbb3eff5ff) 64) 0x800f8003e1ffffff), (Nat.lor (Nat.shiftLeft (0xe4d6bcfb3eff5ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x1c5d49dbf7fff5ff) 64) 0x81ff8003e1ffffff), (Nat.lor (Nat.shiftLeft (0x2082102000000000) 64) 0x7c01c00000)]⟩
def map113 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 74, 98, 90, 73, 108, 109, 84, 101, 74, 98, 90, 73, 108, 109, 84, 101, 74, 98, 90, 73, 108, 109, 84, 101, 74, 98, 90, 73, 108, 109, 84, 101, 98, 90, 73, 108, 109, 84, 101, 74, 98, 90, 73, 108, 109, 84, 101, 74, 98, 90, 73, 108, 109, 84, 101, 74, 98, 90, 73, 108, 109, 84, 101]
def repacked113 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40404000808080) 64) 0x8000000000ffffff), (Nat.lor (Nat.shiftLeft (0x181818183030303) 64) 0x7fff000000), (Nat.lor (Nat.shiftLeft (0x202020204040404) 64) 0x7f800000ff0000ff), (Nat.lor (Nat.shiftLeft (0x60606060c0c0c0c) 64) 0x7fff8000000000), (Nat.lor (Nat.shiftLeft (0x8c8c8c891919191) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x1151515122a2a2a2) 64) 0x807f800000ffffff), (Nat.lor (Nat.shiftLeft (0x2424242448484848) 64) 0x7f00ff0000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map113_hom : Restriction (repack map113) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map113_inc : (survivors (repack map113) v113.av).toFinset ⊆ repacked113.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded113 : excludes 8 repacked113 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid113 : v113.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded113 (build_sub map113_inc (map_build map113_hom bad))
def v114 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b69ad41899b0e65) 64) 0xfff07f80003f187f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x200214000890401) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x200214000890401) 64) 0x7f80003f1800), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0xf807fffc7e7ff), (Nat.lor (Nat.shiftLeft (0x1008000000100004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x249e52fe7764f1df) 64) 0x800f807fffc0e7ff), (Nat.lor (Nat.shiftLeft (0x25b6d6be7f64fbda) 64) 0xfe00000000001800)]⟩
def map114 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84, 63, 64, 66, 74, 73, 69, 109, 96, 84]
def repacked114 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe070381c0e0703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x221108844221108) 64) 0xffc000000003fe00), (Nat.lor (Nat.shiftLeft (0x6030180c0603018) 64) 0x3ffff000000000), (Nat.lor (Nat.shiftLeft (0x944a25128944a25) 64) 0x1ff000000000), (Nat.lor (Nat.shiftLeft (0x944a25128944a25) 64) 0x1ffffffffe00), (Nat.lor (Nat.shiftLeft (0x140a05028140a050) 64) 0x7fc01ff), (Nat.lor (Nat.shiftLeft (0x2090482412090482) 64) 0x3fe00ff8000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map114_hom : Restriction (repack map114) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map114_inc : (survivors (repack map114) v114.av).toFinset ⊆ repacked114.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded114 : excludes 8 repacked114 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid114 : v114.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded114 (build_sub map114_inc (map_build map114_hom bad))
def v115 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2de7dc29ab226a6a) 64) 0xfe0f807fffc7f87f),34,101,9,[(Nat.lor (Nat.shiftLeft (0x822002000) 64) 0x1f07ffffe380780), (Nat.lor (Nat.shiftLeft (0x40000120004a) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001800), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001fc7f800), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0xf800000000000), (Nat.lor (Nat.shiftLeft (0x404400822006002) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x329a33f654fd959d) 64) 0x1f07ffc01f80780)]⟩
def map115 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 47, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 63, 65, 67, 77, 69, 108, 78, 96, 101, 63, 65, 67, 73, 78, 96, 101, 63, 65, 77, 73, 78, 96, 101, 63, 73, 69, 78, 96, 101, 63, 67, 73, 108, 78, 96, 101, 63, 77, 73, 77, 69, 78, 96, 101, 67, 77, 108, 78, 96, 101, 65, 77, 73, 69, 108, 78, 96, 101, 63, 73, 78, 96, 101]
def repacked115 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x4105000020004) 64) 0x3fff000000000), (Nat.lor (Nat.shiftLeft (0x202080830418703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x43820a0c1840818) 64) 0x3fc000000000000), (Nat.lor (Nat.shiftLeft (0x608002850c48900) 64) 0xfc0000700000fe00), (Nat.lor (Nat.shiftLeft (0x608002850c48900) 64) 0xfc00007ffffffe00), (Nat.lor (Nat.shiftLeft (0x8465151020b1225) 64) 0x3fc0000007f0000), (Nat.lor (Nat.shiftLeft (0x1090828205102048) 64) 0xf801f8001ff), (Nat.lor (Nat.shiftLeft (0x21212c04a8204492) 64) 0x3f00fe0000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map115_hom : Restriction (repack map115) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map115_inc : (survivors (repack map115) v115.av).toFinset ⊆ repacked115.toFinset := by decide +kernel
def availRoots115 := repacked115.sublists.filter (viable 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115root0 : ((availRoots115.drop 0).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115root1 : ((availRoots115.drop 1).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115root2 : ((availRoots115.drop 2).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115root3 : ((availRoots115.drop 3).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115root4 : ((availRoots115.drop 4).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115root5 : ((availRoots115.drop 5).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115root6 : ((availRoots115.drop 6).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115root7 : ((availRoots115.drop 7).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank115end : (availRoots115.drop 8).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded115 : excludes 9 repacked115=true := excludes_filter (all_next availRoots115 (fun l => !nopt 9 l) 0 1 bank115root0 (all_next availRoots115 (fun l => !nopt 9 l) 1 1 bank115root1 (all_next availRoots115 (fun l => !nopt 9 l) 2 1 bank115root2 (all_next availRoots115 (fun l => !nopt 9 l) 3 1 bank115root3 (all_next availRoots115 (fun l => !nopt 9 l) 4 1 bank115root4 (all_next availRoots115 (fun l => !nopt 9 l) 5 1 bank115root5 (all_next availRoots115 (fun l => !nopt 9 l) 6 1 bank115root6 (all_next availRoots115 (fun l => !nopt 9 l) 7 1 bank115root7 bank115end))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid115 : v115.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded115 (build_sub map115_inc (map_build map115_hom bad))
def v116 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b297964ccd0e80) 64) 0x1f07ffc1ff81f80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1f81800), (Nat.lor (Nat.shiftLeft (0x10001044040000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f8003fe07ffff), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x1a2940208400a00) 64) 0x7e0f807fffc7ffff), (Nat.lor (Nat.shiftLeft (0x3e4d6bedb3bbf5ff) 64) 0x80007f8000000000)]⟩
def map116 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108, 71, 82, 86, 74, 98, 90, 73, 108]
def repacked116 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x202020202020404) 64) 0x7fffff00), (Nat.lor (Nat.shiftLeft (0x646464646464c8c) 64) 0x807f800000000000), (Nat.lor (Nat.shiftLeft (0x888888888888111) 64) 0x7f800000007f8000), (Nat.lor (Nat.shiftLeft (0xc0c0c0c0c0c0818) 64) 0x7fff80000000), (Nat.lor (Nat.shiftLeft (0x1010101010101020) 64) 0x7f80007fff), (Nat.lor (Nat.shiftLeft (0x3030303030303060) 64) 0x7fff800000000000), (Nat.lor (Nat.shiftLeft (0x3131313131313262) 64) 0x7fffff807fff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map116_hom : Restriction (repack map116) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map116_inc : (survivors (repack map116) v116.av).toFinset ⊆ repacked116.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded116 : excludes 8 repacked116 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid116 : v116.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded116 (build_sub map116_inc (map_build map116_hom bad))
def v117 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1f6dedc1999fdff7) 64) 0xffffff80003fffff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x1618d00888b0e20) 64) 0x1ffff80003ff800), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x7fffc7007f), (Nat.lor (Nat.shiftLeft (0x21b2963e6f602a48) 64) 0xfe00000000001f80), (Nat.lor (Nat.shiftLeft (0x229a73fe67e924cf) 64) 0x80007fffffc0007f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded117 : excludes 8 v117.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid117 : v117.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded117 bad
def v118 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1798c10dd068a74) 64) 0x81f00003fe3f1fff),29,82,9,[(Nat.lor (Nat.shiftLeft (0x8000001000044) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x8000001000044) 64) 0x80000000003f187f), (Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0x7e0fffffffc0e000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e0fffffe1c7e07f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0x800000001e001f80), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f0000000000000)]⟩
def map118 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 66, 68, 82, 90, 73, 69, 63, 66, 68, 82, 90, 73, 69, 63, 66, 68, 82, 90, 73, 69, 63, 66, 68, 82, 90, 73, 69, 63, 66, 68, 82, 90, 73, 69, 63, 66, 68, 82, 90, 73, 69, 63, 66, 68, 82, 90, 73, 69, 63, 66, 68, 82, 90, 73, 69, 69, 69, 69, 69, 69, 69, 69]
def repacked118 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x3060c183060c1) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x3060c183060c1) 64) 0x80000007ffffc07f), (Nat.lor (Nat.shiftLeft (0x10204081020408) 64) 0x1fff800000000), (Nat.lor (Nat.shiftLeft (0x2142850a142850) 64) 0x800003f8001fff80), (Nat.lor (Nat.shiftLeft (0x3fc4891224489122) 64) 0x1fc000fe0007f), (Nat.lor (Nat.shiftLeft (0x3fe0c183060c1830) 64) 0x7ffe000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map118_hom : Restriction (repack map118) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map118_inc : (survivors (repack map118) v118.av).toFinset ⊆ repacked118.toFinset := by decide +kernel
def availRoots118 := repacked118.sublists.filter (viable 9)
def xxg118i0 := expand 8 ((availRoots118.drop 0).take 1)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0c0 : ((xxg118i0.drop 0).take 8).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0c1 : ((xxg118i0.drop 8).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0c2 : ((xxg118i0.drop 12).take 6).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0c3 : ((xxg118i0.drop 18).take 6).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0c4 : ((xxg118i0.drop 24).take 10).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0c5 : ((xxg118i0.drop 34).take 8).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0c6 : ((xxg118i0.drop 42).take 10).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0c7 : ((xxg118i0.drop 52).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0tail : (xxg118i0.drop 56).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg118i0all : xxg118i0.all (fun l => !nopt 8 l) = true := (all_next xxg118i0 (fun l => !nopt 8 l) 0 8 xxg118i0c0 (all_next xxg118i0 (fun l => !nopt 8 l) 8 4 xxg118i0c1 (all_next xxg118i0 (fun l => !nopt 8 l) 12 6 xxg118i0c2 (all_next xxg118i0 (fun l => !nopt 8 l) 18 6 xxg118i0c3 (all_next xxg118i0 (fun l => !nopt 8 l) 24 10 xxg118i0c4 (all_next xxg118i0 (fun l => !nopt 8 l) 34 8 xxg118i0c5 (all_next xxg118i0 (fun l => !nopt 8 l) 42 10 xxg118i0c6 (all_next xxg118i0 (fun l => !nopt 8 l) 52 4 xxg118i0c7 xxg118i0tail))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank118root0 : ((availRoots118.drop 0).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 _ (by decide +kernel) xxg118i0all
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank118end : (availRoots118.drop 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded118 : excludes 9 repacked118=true := excludes_filter (all_next availRoots118 (fun l => !nopt 9 l) 0 1 bank118root0 bank118end)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid118 : v118.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded118 (build_sub map118_inc (map_build map118_hom bad))
def v119 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x9a135444a9040d) 64) 0x1f07ffc01f80000),19,64,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7e0f8003ffffffff), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c00000000), (Nat.lor (Nat.shiftLeft (0x18001044000004) 64) 0x7fff8003fe3fffff), (Nat.lor (Nat.shiftLeft (0x82100000000000) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3f65efefbbdffff3) 64) 0x80007f8000000000)]⟩
def map119 : List ℕ := [19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 64, 66, 67, 74, 98, 90, 108, 64, 66, 67, 74, 98, 90, 108, 64, 66, 67, 74, 98, 90, 108, 64, 66, 67, 74, 98, 90, 108, 64, 66, 67, 74, 98, 90, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108, 108]
def repacked119 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40810204) 64) 0x3fff), (Nat.lor (Nat.shiftLeft (0xc993264c) 64) 0x800000000fe00000), (Nat.lor (Nat.shiftLeft (0x112244891) 64) 0x7ffffffff000007f), (Nat.lor (Nat.shiftLeft (0x183060c18) 64) 0x1fc000), (Nat.lor (Nat.shiftLeft (0x3ffffffe04081020) 64) 0x7fffffffffe00000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map119_hom : Restriction (repack map119) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map119_inc : (survivors (repack map119) v119.av).toFinset ⊆ repacked119.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded119 : excludes 7 repacked119 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid119 : v119.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded119 (build_sub map119_inc (map_build map119_hom bad))
def v120 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1fb9c12dd668a7c) 64) 0x81f0007ffe0007ff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x18001044040004) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e0fff83e1fff87f), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x3e8e73ef23f975cf) 64) 0xfe0ffffc01fff87f), (Nat.lor (Nat.shiftLeft (0x3f24e7ed2b997fc3) 64) 0x800000001e000780)]⟩
def map120 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 63, 66, 67, 68, 82, 86, 90, 73, 69, 108, 108, 108, 108]
def repacked120 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x80200802008020) 64) 0x3fffffff00000), (Nat.lor (Nat.shiftLeft (0xa4290a4290a429) 64) 0x7ffc000000000000), (Nat.lor (Nat.shiftLeft (0x102409024090240) 64) 0x800000003ffffc00), (Nat.lor (Nat.shiftLeft (0x210842108421084) 64) 0xffc00003ff), (Nat.lor (Nat.shiftLeft (0x3c4f13c4f13c4f13) 64) 0x8003ff00000003ff), (Nat.lor (Nat.shiftLeft (0x3f01c0701c0701c0) 64) 0x7ffc000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map120_hom : Restriction (repack map120) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map120_inc : (survivors (repack map120) v120.av).toFinset ⊆ repacked120.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded120 : excludes 8 repacked120 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid120 : v120.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded120 (build_sub map120_inc (map_build map120_hom bad))
def v121 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b61ad81989f8eb0) 64) 0x7ff07f80003f1f80),7,71,7,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f807fffc0ffff), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x70000), (Nat.lor (Nat.shiftLeft (0x9618c0198028a30) 64) 0x1f07f8000070000), (Nat.lor (Nat.shiftLeft (0x1000000000140000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x269e73fe67e975cf) 64) 0x80007f8000000000)]⟩
def map121 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84]
def repacked121 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x100804020100804) 64) 0xffffffe00), (Nat.lor (Nat.shiftLeft (0x201008040201008) 64) 0x7fc000000003ffff), (Nat.lor (Nat.shiftLeft (0x924924924924924) 64) 0x80001ff000000000), (Nat.lor (Nat.shiftLeft (0x144a25128944a251) 64) 0x7fc0000), (Nat.lor (Nat.shiftLeft (0x164b2592c964b259) 64) 0x3ffff007fc0000), (Nat.lor (Nat.shiftLeft (0x2090482412090482) 64) 0x3fe00ff8000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map121_hom : Restriction (repack map121) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map121_inc : (survivors (repack map121) v121.av).toFinset ⊆ repacked121.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded121 : excludes 7 repacked121 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid121 : v121.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded121 (build_sub map121_inc (map_build map121_hom bad))
def v122 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3bfbbf75cdbb0e6d) 64) 0xfff07fffffff187f),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1ff1800), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x524c48a3b44fbd2) 64) 0xfe0000001e001800), (Nat.lor (Nat.shiftLeft (0x60c63ce33edf5df) 64) 0x800fff800000e7ff), (Nat.lor (Nat.shiftLeft (0x9e39c0188020a20) 64) 0x1ffff83e007e7ff), (Nat.lor (Nat.shiftLeft (0x161c63de77fdf5df) 64) 0x81ffff800038e7ff), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c01c00000)]⟩
def map122 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 63, 64, 66, 67, 74, 98, 109, 96, 84, 63, 73, 84, 101, 74, 73, 69, 96, 63, 64, 66, 74, 90, 109, 96, 84, 67, 108, 96, 84, 101, 98, 90, 73, 96, 98, 90, 73, 69, 108, 96, 90, 108, 84, 101, 63, 64, 66, 67, 74, 69, 108, 109, 73, 69, 108, 96, 84, 63, 90, 73, 96, 84, 101]
def repacked122 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x800000081008) 64) 0x3ffffe00), (Nat.lor (Nat.shiftLeft (0x104f802212f113f) 64) 0x800ff000000001ff), (Nat.lor (Nat.shiftLeft (0x200008660100010) 64) 0xfffc0000000), (Nat.lor (Nat.shiftLeft (0x43b013882006200) 64) 0x1fff00000000000), (Nat.lor (Nat.shiftLeft (0x508080880012300) 64) 0xfe000003c0001e00), (Nat.lor (Nat.shiftLeft (0xc7b01798640e240) 64) 0x1fff0fc0001e1ff), (Nat.lor (Nat.shiftLeft (0x1384fa8669bf15bf) 64) 0x81fff00001fe01ff), (Nat.lor (Nat.shiftLeft (0x2022452013000804) 64) 0xf003e000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map122_hom : Restriction (repack map122) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map122_inc : (survivors (repack map122) v122.av).toFinset ⊆ repacked122.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded122 : excludes 8 repacked122 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid122 : v122.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded122 (build_sub map122_inc (map_build map122_hom bad))
def v123 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1718f94dc8f8eb0) 64) 0x1f07f83fe3f1f80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x3e0070000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f807c1fc0ffff), (Nat.lor (Nat.shiftLeft (0x120850008890e00) 64) 0x7e0f807c1fffffff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3e9e73ff67f975cf) 64) 0x80007f83fe000000)]⟩
def map123 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 71, 68, 82, 74, 98, 90, 73, 69, 71, 68, 82, 74, 98, 90, 73, 69, 71, 68, 82, 74, 98, 90, 73, 69, 71, 68, 82, 74, 98, 90, 73, 69, 71, 68, 82, 74, 98, 90, 73, 69, 71, 68, 82, 74, 98, 90, 69, 71, 68, 82, 74, 98, 90, 73, 69, 71, 68, 82, 74, 98, 90, 73, 69]
def repacked123 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe4e5c9c9c9c9c9c) 64) 0x807fffff00000000), (Nat.lor (Nat.shiftLeft (0x1010002020202020) 64) 0xff0000ffff), (Nat.lor (Nat.shiftLeft (0x1212042424242424) 64) 0xffffffffff), (Nat.lor (Nat.shiftLeft (0x20a0a14141414141) 64) 0x7f0000ff0000), (Nat.lor (Nat.shiftLeft (0x3030206060606060) 64) 0x7fff800000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map123_hom : Restriction (repack map123) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map123_inc : (survivors (repack map123) v123.av).toFinset ⊆ repacked123.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded123 : excludes 8 repacked123 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid123 : v123.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded123 (build_sub map123_inc (map_build map123_hom bad))
def v124 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xc35bceb2ebb5bb) 64) 0xfffffe1c7e07f),0,64,9,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c7e000), (Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x7fe0000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7ff00003fe3f1fff), (Nat.lor (Nat.shiftLeft (0x82100200600008) 64) 0x7c01c00000), (Nat.lor (Nat.shiftLeft (0xc3180080020020) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x3f3ce4714d344a4f) 64) 0xfff000001e381fff), (Nat.lor (Nat.shiftLeft (0x3fffbff5cd9f4ee5) 64) 0x800fff8000000000)]⟩
def map124 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 22, 22, 22, 22, 22, 22, 22, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 64, 65, 67, 72, 68, 77, 69, 65, 67, 71, 72, 68, 86, 74, 77, 65, 72, 68, 86, 74, 77, 69, 65, 67, 71, 72, 68, 86, 74, 65, 71, 72, 68, 98, 77, 67, 71, 72, 68, 86, 98, 77, 108, 64, 71, 72, 68, 74, 98, 77, 69, 108, 64, 65, 71, 72, 68, 86, 74, 98, 77, 69, 108]
def repacked124 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x180404106040c3) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x200400008041000) 64) 0x1fffff80), (Nat.lor (Nat.shiftLeft (0xc01818300082010) 64) 0x7ffe0000000), (Nat.lor (Nat.shiftLeft (0x1082202082110428) 64) 0x7e03f807f), (Nat.lor (Nat.shiftLeft (0x2104024404420882) 64) 0x7f81fc00000), (Nat.lor (Nat.shiftLeft (0x3006020000100020) 64) 0x7ffff80000000000), (Nat.lor (Nat.shiftLeft (0x362ece8928941120) 64) 0xfffff80000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map124_hom : Restriction (repack map124) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map124_inc : (survivors (repack map124) v124.av).toFinset ⊆ repacked124.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded124 : excludes 9 repacked124 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid124 : v124.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded124 (build_sub map124_inc (map_build map124_hom bad))
def v125 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1a2d7ce2be93fcb) 64) 0x800ffffc1fc0ff80),7,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c0f800), (Nat.lor (Nat.shiftLeft (0x400822003102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x420c22003102) 64) 0xf807c1e00e000), (Nat.lor (Nat.shiftLeft (0x82100200600008) 64) 0x7c01c00000), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x3e5d6bf5d5bfc4ff) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x3f7dac31dd16ca74) 64) 0xfff00003fe3f1fff)]⟩
def map125 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 63, 64, 65, 67, 71, 72, 86, 74, 98, 77, 73, 108, 63, 64, 71, 86, 74, 73, 65, 72, 74, 98, 77, 64, 67, 71, 86, 74, 108, 63, 64, 65, 71, 72, 86, 98, 77, 73, 64, 65, 67, 71, 72, 86, 98, 77, 108, 63, 64, 65, 67, 71, 86, 74, 98, 73, 108, 65, 72, 98, 77, 73, 108]
def repacked125 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000004088040) 64) 0x1ffff000), (Nat.lor (Nat.shiftLeft (0x537c9e4f5dab8cf) 64) 0x81ff800000000000), (Nat.lor (Nat.shiftLeft (0xb01124940260112) 64) 0x7e000000007c0000), (Nat.lor (Nat.shiftLeft (0xf211a4d40360192) 64) 0x7e007fffe07c0000), (Nat.lor (Nat.shiftLeft (0x1040401010010a00) 64) 0x8000003fe003ffff), (Nat.lor (Nat.shiftLeft (0x208a24820a804424) 64) 0x7fc01f800000), (Nat.lor (Nat.shiftLeft (0x30c0201008010600) 64) 0x7fff800000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map125_hom : Restriction (repack map125) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map125_inc : (survivors (repack map125) v125.av).toFinset ⊆ repacked125.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded125 : excludes 8 repacked125 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid125 : v125.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded125 (build_sub map125_inc (map_build map125_hom bad))
def v126 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1698dc0998f8ef5) 64) 0x81f07f80003f1fff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x1c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x801c0008d0485) 64) 0x1f07f8000380000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e0f807fffc7e07f), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3e9e727f6770714f) 64) 0xfe0f807fffc0e07f), (Nat.lor (Nat.shiftLeft (0x3fb6f63f6f707b4a) 64) 0x8000000000001f80)]⟩
def map126 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69]
def repacked126 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe070381c0e0703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x804020100804020) 64) 0x1ffffffc0000), (Nat.lor (Nat.shiftLeft (0x944a25128944a25) 64) 0x3fe00000000000), (Nat.lor (Nat.shiftLeft (0xdc6e371b8dc6e37) 64) 0x7ffffff000000000), (Nat.lor (Nat.shiftLeft (0x1028140a05028140) 64) 0x8000000007fffe00), (Nat.lor (Nat.shiftLeft (0x2211088442211088) 64) 0xff80001ff), (Nat.lor (Nat.shiftLeft (0x30180c06030180c0) 64) 0x7fffe00000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map126_hom : Restriction (repack map126) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map126_inc : (survivors (repack map126) v126.av).toFinset ⊆ repacked126.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded126 : excludes 8 repacked126 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid126 : v126.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded126 (build_sub map126_inc (map_build map126_hom bad))
def v127 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x2fe7ff6dabab6e6b) 64) 0xfe0fffffffc7f87f),0,63,9,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1c7f800), (Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x1f00003e03f07ff), (Nat.lor (Nat.shiftLeft (0x113884925d549bd4) 64) 0xfe0000001e001800), (Nat.lor (Nat.shiftLeft (0x121863d655fd95df) 64) 0x81f07f80003807ff), (Nat.lor (Nat.shiftLeft (0x161c63de77fdf5df) 64) 0x81ffff800038e7ff), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c01c00000)]⟩
def map127 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 22, 22, 22, 25, 25, 25, 25, 29, 29, 29, 29, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 63, 64, 65, 67, 74, 98, 69, 109, 78, 96, 74, 73, 96, 64, 65, 67, 74, 98, 77, 109, 78, 101, 74, 69, 96, 108, 96, 101, 63, 98, 77, 73, 98, 77, 69, 96, 67, 77, 108, 78, 101, 63, 64, 65, 67, 74, 98, 109, 78, 64, 65, 77, 73, 69, 108, 109, 78, 63, 73, 69, 78, 96, 101]
def repacked127 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x100000208208) 64) 0xffffc00), (Nat.lor (Nat.shiftLeft (0x42011b0030010) 64) 0x1fff0000000), (Nat.lor (Nat.shiftLeft (0x1437f089825f25f) 64) 0x8001fe00000003ff), (Nat.lor (Nat.shiftLeft (0x308010048000400) 64) 0xfe000000f0001c00), (Nat.lor (Nat.shiftLeft (0x638002241400420) 64) 0x1fffe0000000000), (Nat.lor (Nat.shiftLeft (0x9c7ff59b82ff2df) 64) 0x81fffe00003fe3ff), (Nat.lor (Nat.shiftLeft (0x1410000602c00920) 64) 0xf01c003ff), (Nat.lor (Nat.shiftLeft (0x202008a805104004) 64) 0x1f00e000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map127_hom : Restriction (repack map127) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map127_inc : (survivors (repack map127) v127.av).toFinset ⊆ repacked127.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded127 : excludes 9 repacked127 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid127 : v127.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded127 (build_sub map127_inc (map_build map127_hom bad))
def v128 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b61ad81989f8eb0) 64) 0x7ff07f80003f1f80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0f807fffc0ffff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x70000), (Nat.lor (Nat.shiftLeft (0x2edf7bfff7ebf5ff) 64) 0x80007f8000070000)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded128 : excludes 8 v128.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid128 : v128.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded128 bad
def v129 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xdb1bd6d4ef84bd) 64) 0x1f07fffe1ff007f),0,64,9,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1ff0000), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7fe0000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e0f8003fe07ffff), (Nat.lor (Nat.shiftLeft (0x82100200600008) 64) 0x7c01c00000), (Nat.lor (Nat.shiftLeft (0xc3180080020020) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3f2ce4692b307b4f) 64) 0xfe0f80001e00ffff), (Nat.lor (Nat.shiftLeft (0x3f2ce7ed2bb97fcf) 64) 0xfe0fff801e00ffff)]⟩
def map129 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 29, 29, 29, 29, 29, 29, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 64, 66, 67, 71, 68, 74, 98, 69, 68, 82, 86, 74, 90, 69, 64, 66, 71, 68, 82, 86, 74, 90, 69, 67, 71, 82, 86, 74, 108, 71, 68, 82, 98, 90, 69, 67, 71, 82, 86, 98, 90, 108, 64, 66, 67, 71, 68, 82, 74, 98, 90, 69, 108, 66, 71, 68, 82, 86, 74, 98, 90, 69, 108]
def repacked129 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x100e0400406003) 64) 0x80000000000000ff), (Nat.lor (Nat.shiftLeft (0x200800004080410) 64) 0x1fffff00), (Nat.lor (Nat.shiftLeft (0x6319e4c94c8e437) 64) 0x801ffc00000000ff), (Nat.lor (Nat.shiftLeft (0xc0300c180100820) 64) 0x3ffe0000000), (Nat.lor (Nat.shiftLeft (0x10442002202110c8) 64) 0x7e0003fff), (Nat.lor (Nat.shiftLeft (0x210809240a440202) 64) 0x3f81f800000), (Nat.lor (Nat.shiftLeft (0x300c010208201040) 64) 0x7ffffc0000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map129_hom : Restriction (repack map129) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map129_inc : (survivors (repack map129) v129.av).toFinset ⊆ repacked129.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded129 : excludes 9 repacked129 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid129 : v129.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded129 (build_sub map129_inc (map_build map129_hom bad))
def v130 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b61ad81989f8eb0) 64) 0x7ff07f80003f1f80),7,71,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x70000), (Nat.lor (Nat.shiftLeft (0x1000000000140000) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x269e73fe67e975cf) 64) 0x80007f8000000000)]⟩
def map130 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84, 71, 68, 82, 74, 73, 69, 109, 96, 84]
def repacked130 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x100804020100804) 64) 0xffffffe00), (Nat.lor (Nat.shiftLeft (0x6030180c0603018) 64) 0x3ffff000000000), (Nat.lor (Nat.shiftLeft (0x924924924924924) 64) 0x80001ff000000000), (Nat.lor (Nat.shiftLeft (0x144a25128944a251) 64) 0x7fc0000), (Nat.lor (Nat.shiftLeft (0x2090482412090482) 64) 0x3fe00ff8000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map130_hom : Restriction (repack map130) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map130_inc : (survivors (repack map130) v130.av).toFinset ⊆ repacked130.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded130 : excludes 8 repacked130 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid130 : v130.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded130 (build_sub map130_inc (map_build map130_hom bad))
def v131 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1718c18fe06bb30) 64) 0x1ff8003fe3fff80),7,72,8,[(Nat.lor (Nat.shiftLeft (0x10001866002000) 64) 0x3fe000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x3e0070000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e007ffc1fc01fff), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1ff800000000000), (Nat.lor (Nat.shiftLeft (0x3e8e73e711fdd5df) 64) 0xfe007ffc01c007ff)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded131 : excludes 8 v131.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid131 : v131.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded131 bad
def v132 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1698dc0998f8ef5) 64) 0x81f07f80003f1fff),0,63,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x3f1800), (Nat.lor (Nat.shiftLeft (0x1c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e0f807fffc7e07f), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x3e9e727f6774714f) 64) 0xffff807ffff8e07f), (Nat.lor (Nat.shiftLeft (0x3fb6f63f6f707b4a) 64) 0x8000000000001f80)]⟩
def map132 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 19, 19, 19, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69, 63, 64, 66, 71, 68, 82, 74, 73, 69]
def repacked132 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x4e271389c4e2713) 64) 0xffc01ff0000001ff), (Nat.lor (Nat.shiftLeft (0x804020100804020) 64) 0x1ffffffc0000), (Nat.lor (Nat.shiftLeft (0x944a25128944a25) 64) 0x3fe00000000000), (Nat.lor (Nat.shiftLeft (0x1028140a05028140) 64) 0x8000000007fffe00), (Nat.lor (Nat.shiftLeft (0x2211088442211088) 64) 0xff80001ff), (Nat.lor (Nat.shiftLeft (0x30180c06030180c0) 64) 0x7fffe00000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map132_hom : Restriction (repack map132) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map132_inc : (survivors (repack map132) v132.av).toFinset ⊆ repacked132.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded132 : excludes 8 repacked132 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid132 : v132.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded132 (build_sub map132_inc (map_build map132_hom bad))
def v133 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1b79af55cd9b0e65) 64) 0xfff07f83fe3f187f),19,109,9,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0xf807c01ffff80), (Nat.lor (Nat.shiftLeft (0x8004001000045) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044100004) 64) 0x1ff807c01f8e780), (Nat.lor (Nat.shiftLeft (0x268673ee32edf59b) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x269673fe76edf59b) 64) 0x7f83fe000000)]⟩
def map133 : List ℕ := [0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 16, 16, 16, 16, 16, 16, 19, 19, 19, 19, 19, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 66, 69, 96, 84, 63, 74, 73, 96, 84, 74, 90, 73, 69, 96, 84, 66, 74, 90, 96, 84, 63, 64, 74, 98, 90, 73, 109, 96, 84, 64, 74, 98, 90, 69, 109, 96, 84, 64, 74, 98, 90, 73, 69, 109, 84, 63, 66, 90, 73, 69, 96, 84, 63, 66, 98, 90, 73, 69, 109, 96, 84]
def repacked133 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x8080820440) 64) 0x3fffc0), (Nat.lor (Nat.shiftLeft (0x60c04040610023) 64) 0x800000000000003f), (Nat.lor (Nat.shiftLeft (0x2224400042010a0) 64) 0xffc000007fc007c0), (Nat.lor (Nat.shiftLeft (0x6060c0404003084) 64) 0x3fff8000000000), (Nat.lor (Nat.shiftLeft (0x88011c9c9c20441) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x98113cbcbc60c41) 64) 0x7fffffc00000), (Nat.lor (Nat.shiftLeft (0x140c08141008610c) 64) 0x7f8001f83f), (Nat.lor (Nat.shiftLeft (0x2151a22222158a12) 64) 0x3f8000003e0000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map133_hom : Restriction (repack map133) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map133_inc : (survivors (repack map133) v133.av).toFinset ⊆ repacked133.toFinset := by decide +kernel
def availRoots133 := repacked133.sublists.filter (viable 9)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma root133part0 : ((availRoots133.drop 0).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma root133part1 : ((availRoots133.drop 1).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma root133part2 : ((availRoots133.drop 2).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma root133part3 : ((availRoots133.drop 3).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma root133part4 : ((availRoots133.drop 4).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma root133part5 : ((availRoots133.drop 5).take 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma root133end : (availRoots133.drop 6).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded133 : excludes 9 repacked133 = true := excludes_filter (all_next availRoots133 (fun l => !nopt 9 l) 0 1 root133part0 (all_next availRoots133 (fun l => !nopt 9 l) 1 1 root133part1 (all_next availRoots133 (fun l => !nopt 9 l) 2 1 root133part2 (all_next availRoots133 (fun l => !nopt 9 l) 3 1 root133part3 (all_next availRoots133 (fun l => !nopt 9 l) 4 1 root133part4 (all_next availRoots133 (fun l => !nopt 9 l) 5 1 root133part5 root133end))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid133 : v133.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded133 (build_sub map133_inc (map_build map133_hom bad))
def v134 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65ed41898b4e63) 64) 0xfe0fff800007f87f),11,78,9,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1f0007fffffff80), (Nat.lor (Nat.shiftLeft (0x404001000043) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfff0007ffff81f80), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x320a54009890e41) 64) 0xfff07ffffff81f80), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x7007f)]⟩
def map134 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 16, 39, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 57, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96, 63, 64, 65, 74, 73, 69, 109, 78, 96]
def repacked134 : List ℕ := [(Nat.lor (Nat.shiftLeft (0xe070381c0e0703) 64) 0x80000000000001ff), (Nat.lor (Nat.shiftLeft (0x100804020100804) 64) 0xffffffe00), (Nat.lor (Nat.shiftLeft (0x221108844221108) 64) 0xffc000000003fe00), (Nat.lor (Nat.shiftLeft (0x6030180c0603018) 64) 0x3ffff000000000), (Nat.lor (Nat.shiftLeft (0xb65b2d96cb65b2d) 64) 0xffc01ff00003fe00), (Nat.lor (Nat.shiftLeft (0x2412090482412090) 64) 0xff80001ff)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map134_hom : Restriction (repack map134) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map134_inc : (survivors (repack map134) v134.av).toFinset ⊆ repacked134.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded134 : excludes 9 repacked134 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid134 : v134.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded134 (build_sub map134_inc (map_build map134_hom bad))
def v135 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x161cdc0998b9ff3) 64) 0x800fff800007ffff),13,65,9,[(Nat.lor (Nat.shiftLeft (0x1c000890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0x8000000000001f80), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x1618d00888b0e20) 64) 0x7ffffffffffff800), (Nat.lor (Nat.shiftLeft (0x3e9e727f6774604f) 64) 0x800000000000007f)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded135 : excludes 9 v135.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid135 : v135.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded135 bad
def v136 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x3bfbbf75cdbb0e6d) 64) 0xfff07fffffff187f),0,63,9,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1ff1800), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1f07f8000000000), (Nat.lor (Nat.shiftLeft (0x524c48a3b44fbd2) 64) 0xfe0000001e001800), (Nat.lor (Nat.shiftLeft (0x60c63ce33edf5df) 64) 0x800fff800000e7ff), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0xf8003e007e7ff), (Nat.lor (Nat.shiftLeft (0x161c63de77fdf5df) 64) 0x81ffff800038e7ff), (Nat.lor (Nat.shiftLeft (0x2082102000200008) 64) 0x7c01c00000)]⟩
def map136 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 16, 16, 16, 19, 19, 19, 19, 19, 19, 22, 22, 22, 25, 25, 25, 25, 29, 29, 29, 29, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 63, 64, 66, 67, 74, 98, 69, 109, 96, 84, 63, 74, 73, 96, 84, 69, 96, 101, 64, 66, 74, 90, 109, 84, 108, 84, 101, 63, 98, 90, 73, 98, 90, 69, 96, 67, 90, 108, 96, 101, 63, 64, 66, 67, 74, 98, 109, 84, 64, 66, 90, 73, 69, 108, 109, 96, 84, 63, 73, 69, 96, 84, 101]
def repacked136 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x80000080408) 64) 0x7fffc00), (Nat.lor (Nat.shiftLeft (0x21008d8100010) 64) 0xfff8000000), (Nat.lor (Nat.shiftLeft (0x121bf844c2e065f) 64) 0x8000ff00000003ff), (Nat.lor (Nat.shiftLeft (0x304008024000a00) 64) 0xfe00000078007c00), (Nat.lor (Nat.shiftLeft (0x61c001120804820) 64) 0x1ffff0000000000), (Nat.lor (Nat.shiftLeft (0xc4800230000d0a0) 64) 0x7800383ff), (Nat.lor (Nat.shiftLeft (0x11a3ff8cdd7e275f) 64) 0x81ffff0000fc03ff), (Nat.lor (Nat.shiftLeft (0x2010045402810004) 64) 0xf807000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map136_hom : Restriction (repack map136) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map136_inc : (survivors (repack map136) v136.av).toFinset ⊆ repacked136.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded136 : excludes 9 repacked136 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid136 : v136.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded136 (build_sub map136_inc (map_build map136_hom bad))
def v137 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1798c10dd068a74) 64) 0x81f00003fe0007ff),29,82,8,[(Nat.lor (Nat.shiftLeft (0x8000001000044) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10001044000000) 64) 0x7e0ffffffffff800), (Nat.lor (Nat.shiftLeft (0x41080090028030) 64) 0x7e0fffffe1fff87f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0x800000001e000780), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1f0000000000000), (Nat.lor (Nat.shiftLeft (0x3e8673ef32fdf59b) 64) 0x780)]⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded137 : excludes 8 v137.av = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid137 : v137.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded137 bad
def v138 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x161cf4cab8b2e63) 64) 0x800fff83fe07f87f),13,98,8,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7ff0007c01ffff80), (Nat.lor (Nat.shiftLeft (0x400822002002) 64) 0x7fff807c01f8e780), (Nat.lor (Nat.shiftLeft (0x41080080020020) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0x800000001e001800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0xfff8000000000), (Nat.lor (Nat.shiftLeft (0x3e9e32bf7674f19c) 64) 0x3fe000000), (Nat.lor (Nat.shiftLeft (0x3e9e33f754fdd59d) 64) 0x7f8000000000)]⟩
def map138 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 63, 64, 65, 74, 98, 77, 73, 69, 63, 64, 65, 74, 98, 77, 73, 69, 63, 64, 65, 74, 98, 77, 73, 69, 63, 64, 65, 74, 98, 77, 73, 69, 63, 64, 65, 74, 98, 77, 73, 69, 63, 64, 65, 74, 98, 77, 73, 69, 63, 64, 65, 74, 98, 77, 73, 69, 63, 64, 65, 74, 77, 73, 69]
def repacked138 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x404040404040404) 64) 0xffffff00), (Nat.lor (Nat.shiftLeft (0x50d0d0d0d0d0d0d) 64) 0xff000000000000), (Nat.lor (Nat.shiftLeft (0x818181818181818) 64) 0xffff00000000), (Nat.lor (Nat.shiftLeft (0xa12121212121212) 64) 0x7f00000000ff0000), (Nat.lor (Nat.shiftLeft (0x10a0a0a0a0a0a0a0) 64) 0x800000ff0000ff00), (Nat.lor (Nat.shiftLeft (0x2040404040404040) 64) 0xff00ff0000ff), (Nat.lor (Nat.shiftLeft (0x3060606060606060) 64) 0x7fff000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map138_hom : Restriction (repack map138) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map138_inc : (survivors (repack map138) v138.av).toFinset ⊆ repacked138.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded138 : excludes 8 repacked138 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid138 : v138.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded138 (build_sub map138_inc (map_build map138_hom bad))
def v139 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x33b2b7b64cdd0e80) 64) 0x7ff07ffc1ff81f80),39,84,9,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1f81800), (Nat.lor (Nat.shiftLeft (0x10021444000000) 64) 0x7c1e000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0000001e001f80), (Nat.lor (Nat.shiftLeft (0x1a2940008000a00) 64) 0x1ffff83e007e07f), (Nat.lor (Nat.shiftLeft (0x200238400890480) 64) 0xfff83e007e07f), (Nat.lor (Nat.shiftLeft (0x1c5d4859f736f17f) 64) 0x81f0000000380000)]⟩
def map139 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 19, 19, 19, 19, 19, 19, 22, 22, 22, 22, 22, 22, 22, 22, 25, 25, 25, 25, 25, 34, 34, 34, 34, 34, 34, 34, 34, 34, 39, 39, 39, 39, 39, 39, 39, 39, 52, 52, 52, 52, 52, 52, 52, 57, 57, 57, 57, 57, 57, 57, 57, 71, 82, 86, 73, 108, 109, 84, 101, 86, 74, 73, 101, 82, 86, 74, 90, 84, 101, 71, 82, 86, 74, 108, 109, 84, 101, 86, 98, 90, 73, 101, 71, 82, 86, 98, 90, 108, 109, 84, 101, 71, 86, 74, 98, 73, 108, 109, 101, 82, 86, 90, 73, 108, 84, 101, 71, 82, 86, 73, 108, 109, 84, 101]
def repacked139 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x20000102100) 64) 0x3ffff00), (Nat.lor (Nat.shiftLeft (0x204060c004000) 64) 0xfffc000000), (Nat.lor (Nat.shiftLeft (0x204080010000204) 64) 0x7f8000007c000fff), (Nat.lor (Nat.shiftLeft (0x60c18081020020c) 64) 0x7fff0000000000), (Nat.lor (Nat.shiftLeft (0x840269244522110) 64) 0x8000ff0000000000), (Nat.lor (Nat.shiftLeft (0x109280248884c821) 64) 0x7f00000003f000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map139_hom : Restriction (repack map139) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map139_inc : (survivors (repack map139) v139.av).toFinset ⊆ repacked139.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded139 : excludes 9 repacked139 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid139 : v139.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded139 (build_sub map139_inc (map_build map139_hom bad))
def v140 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0xf65af0daa8b6e20) 64) 0x7e0fff83fe07f800),47,74,8,[(Nat.lor (Nat.shiftLeft (0x20c22002000) 64) 0x3fe000000), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7e0000001e001800), (Nat.lor (Nat.shiftLeft (0x1618c0088020a20) 64) 0x1fffffc01f807ff), (Nat.lor (Nat.shiftLeft (0x404000822006000) 64) 0x1ff807c01f8e7ff), (Nat.lor (Nat.shiftLeft (0x841080180020020) 64) 0x3e0070000), (Nat.lor (Nat.shiftLeft (0xe04200100004000) 64) 0x7e00000000000000), (Nat.lor (Nat.shiftLeft (0x309a51f255fd95df) 64) 0x800000000007f800), (Nat.lor (Nat.shiftLeft (0x329a73f655fd95df) 64) 0x80007f8000000000)]⟩
def map140 : List ℕ := [11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 57, 57, 57, 57, 57, 57, 57, 57, 74, 98, 77, 73, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96, 74, 98, 77, 73, 69, 109, 78, 96]
def repacked140 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x40404040404040) 64) 0x80000000007fffff), (Nat.lor (Nat.shiftLeft (0x181818181818183) 64) 0x7fff800000), (Nat.lor (Nat.shiftLeft (0x202020202020204) 64) 0x7f8000007f80007f), (Nat.lor (Nat.shiftLeft (0x606060606060604) 64) 0x7fff8000000000), (Nat.lor (Nat.shiftLeft (0x8c8c8c8c8c8c8c9) 64) 0x80007f8000000000), (Nat.lor (Nat.shiftLeft (0x1111111111111112) 64) 0x7f800000007f80), (Nat.lor (Nat.shiftLeft (0x2424242424242420) 64) 0x7f807f8000), (Nat.lor (Nat.shiftLeft (0x3838383838383838) 64) 0x7f80000000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map140_hom : Restriction (repack map140) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map140_inc : (survivors (repack map140) v140.av).toFinset ⊆ repacked140.toFinset := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded140 : excludes 8 repacked140 = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid140 : v140.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded140 (build_sub map140_inc (map_build map140_hom bad))
def v141 : Bank := ⟨(Nat.lor (Nat.shiftLeft (0x1618f8cba8bbfb0) 64) 0xfff83fe07ff80),25,69,9,[(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x7f800), (Nat.lor (Nat.shiftLeft (0x38c22892480) 64) 0x7ff07ffffff8007f), (Nat.lor (Nat.shiftLeft (0x120840008000a00) 64) 0x7ff0007c1ff81fff), (Nat.lor (Nat.shiftLeft (0x3edf7873d576c07f) 64) 0x80000003e0070000), (Nat.lor (Nat.shiftLeft (0x3ffffc73cd764a6f) 64) 0x800fff8000000000)]⟩
def map141 : List ℕ := [7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 16, 16, 16, 16, 16, 16, 16, 16, 25, 25, 25, 25, 25, 25, 25, 25, 29, 29, 29, 29, 29, 29, 29, 29, 39, 39, 39, 39, 39, 39, 39, 39, 47, 47, 47, 47, 47, 47, 47, 47, 71, 72, 68, 74, 98, 77, 73, 69, 71, 72, 68, 74, 98, 77, 73, 71, 72, 68, 74, 98, 77, 73, 69, 71, 72, 68, 74, 98, 77, 73, 69, 71, 72, 68, 74, 98, 77, 73, 69, 71, 72, 68, 74, 98, 77, 73, 69, 71, 72, 68, 74, 98, 77, 73, 69, 71, 72, 68, 74, 98, 77, 73, 69]
def repacked141 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x202020202020404) 64) 0x7fffff00), (Nat.lor (Nat.shiftLeft (0xe4e4e4e4e4e5c9c) 64) 0x807fffff80000000), (Nat.lor (Nat.shiftLeft (0x1010101010102020) 64) 0x7f80007fff), (Nat.lor (Nat.shiftLeft (0x2121212121210242) 64) 0x7f807f800000), (Nat.lor (Nat.shiftLeft (0x3030303030302060) 64) 0x7fff800000000000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map141_hom : Restriction (repack map141) := repack_hom (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma map141_inc : (survivors (repack map141) v141.av).toFinset ⊆ repacked141.toFinset := by decide +kernel
def availRoots141 := repacked141.sublists.filter (viable 9)
def xxg141i0 := expand 8 ((availRoots141.drop 0).take 1)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c0 : ((xxg141i0.drop 0).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c1 : ((xxg141i0.drop 4).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c2 : ((xxg141i0.drop 6).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c3 : ((xxg141i0.drop 9).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c4 : ((xxg141i0.drop 12).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c5 : ((xxg141i0.drop 15).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c6 : ((xxg141i0.drop 19).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c7 : ((xxg141i0.drop 21).take 1).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c8 : ((xxg141i0.drop 22).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c9 : ((xxg141i0.drop 24).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c10 : ((xxg141i0.drop 27).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c11 : ((xxg141i0.drop 30).take 3).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c12 : ((xxg141i0.drop 33).take 4).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0c13 : ((xxg141i0.drop 37).take 2).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0tail : (xxg141i0.drop 39).all (fun l => !nopt 8 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma xxg141i0all : xxg141i0.all (fun l => !nopt 8 l) = true := (all_next xxg141i0 (fun l => !nopt 8 l) 0 4 xxg141i0c0 (all_next xxg141i0 (fun l => !nopt 8 l) 4 2 xxg141i0c1 (all_next xxg141i0 (fun l => !nopt 8 l) 6 3 xxg141i0c2 (all_next xxg141i0 (fun l => !nopt 8 l) 9 3 xxg141i0c3 (all_next xxg141i0 (fun l => !nopt 8 l) 12 3 xxg141i0c4 (all_next xxg141i0 (fun l => !nopt 8 l) 15 4 xxg141i0c5 (all_next xxg141i0 (fun l => !nopt 8 l) 19 2 xxg141i0c6 (all_next xxg141i0 (fun l => !nopt 8 l) 21 1 xxg141i0c7 (all_next xxg141i0 (fun l => !nopt 8 l) 22 2 xxg141i0c8 (all_next xxg141i0 (fun l => !nopt 8 l) 24 3 xxg141i0c9 (all_next xxg141i0 (fun l => !nopt 8 l) 27 3 xxg141i0c10 (all_next xxg141i0 (fun l => !nopt 8 l) 30 3 xxg141i0c11 (all_next xxg141i0 (fun l => !nopt 8 l) 33 4 xxg141i0c12 (all_next xxg141i0 (fun l => !nopt 8 l) 37 2 xxg141i0c13 xxg141i0tail))))))))))))))
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank141root0 : ((availRoots141.drop 0).take 1).all (fun l => !nopt 9 l) = true := expand_refute 7 _ (by decide +kernel) xxg141i0all
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bank141end : (availRoots141.drop 1).all (fun l => !nopt 9 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma excluded141 : excludes 9 repacked141=true := excludes_filter (all_next availRoots141 (fun l => !nopt 9 l) 0 1 bank141root0 bank141end)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma valid141 : v141.valid := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro bad
  exact excludes_sound (by decide +kernel) excluded141 (build_sub map141_inc (map_build map141_hom bad))
def banks : List Bank := [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139, v140, v141]
theorem certificates : ∀ b ∈ banks, b.valid := by
  intro b hb
  simp only [banks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
  · exact valid10
  · exact valid11
  · exact valid12
  · exact valid13
  · exact valid14
  · exact valid15
  · exact valid16
  · exact valid17
  · exact valid18
  · exact valid19
  · exact valid20
  · exact valid21
  · exact valid22
  · exact valid23
  · exact valid24
  · exact valid25
  · exact valid26
  · exact valid27
  · exact valid28
  · exact valid29
  · exact valid30
  · exact valid31
  · exact valid32
  · exact valid33
  · exact valid34
  · exact valid35
  · exact valid36
  · exact valid37
  · exact valid38
  · exact valid39
  · exact valid40
  · exact valid41
  · exact valid42
  · exact valid43
  · exact valid44
  · exact valid45
  · exact valid46
  · exact valid47
  · exact valid48
  · exact valid49
  · exact valid50
  · exact valid51
  · exact valid52
  · exact valid53
  · exact valid54
  · exact valid55
  · exact valid56
  · exact valid57
  · exact valid58
  · exact valid59
  · exact valid60
  · exact valid61
  · exact valid62
  · exact valid63
  · exact valid64
  · exact valid65
  · exact valid66
  · exact valid67
  · exact valid68
  · exact valid69
  · exact valid70
  · exact valid71
  · exact valid72
  · exact valid73
  · exact valid74
  · exact valid75
  · exact valid76
  · exact valid77
  · exact valid78
  · exact valid79
  · exact valid80
  · exact valid81
  · exact valid82
  · exact valid83
  · exact valid84
  · exact valid85
  · exact valid86
  · exact valid87
  · exact valid88
  · exact valid89
  · exact valid90
  · exact valid91
  · exact valid92
  · exact valid93
  · exact valid94
  · exact valid95
  · exact valid96
  · exact valid97
  · exact valid98
  · exact valid99
  · exact valid100
  · exact valid101
  · exact valid102
  · exact valid103
  · exact valid104
  · exact valid105
  · exact valid106
  · exact valid107
  · exact valid108
  · exact valid109
  · exact valid110
  · exact valid111
  · exact valid112
  · exact valid113
  · exact valid114
  · exact valid115
  · exact valid116
  · exact valid117
  · exact valid118
  · exact valid119
  · exact valid120
  · exact valid121
  · exact valid122
  · exact valid123
  · exact valid124
  · exact valid125
  · exact valid126
  · exact valid127
  · exact valid128
  · exact valid129
  · exact valid130
  · exact valid131
  · exact valid132
  · exact valid133
  · exact valid134
  · exact valid135
  · exact valid136
  · exact valid137
  · exact valid138
  · exact valid139
  · exact valid140
  · exact valid141
def routeKey (k : Nat) (l : List Nat) : Nat := l.foldl (fun t w => let z := w % 1000000007; (t + z*z*z) % 1000000007) ((k*24107) % 1000000007)
def bucket0 : List (Nat × Nat) := [(47050944, 140), (64494464, 32), (95357760, 128), (104010304, 42), (154315840, 25), (176176064, 8), (185036608, 98), (202873280, 8), (228529152, 24), (255878784, 140), (280081984, 23), (307206592, 137), (362221248, 52), (471530496, 25), (474283008, 14), (530030976, 83), (545080512, 14), (551025792, 24), (572093696, 76), (593164224, 24), (658437376, 0), (676405568, 0), (683485440, 39), (721975744, 14), (738442944, 57), (812491904, 57), (844425856, 1), (892313280, 39), (908438272, 0), (908493568, 1)]
def bucket1 : List (Nat × Nat) := [(24064897, 24), (60971969, 14), (69594433, 54), (116793345, 0), (156066817, 24), (160280769, 24), (202538113, 14), (203233921, 141), (214569729, 24), (249357825, 1), (253866561, 115), (325279105, 71), (338391745, 9), (406678913, 14), (447539073, 90), (469266689, 1), (475993281, 25), (571442561, 14), (603257665, 1), (614583809, 1), (629591489, 72), (631235201, 2), (641715393, 24), (653270145, 44), (697488065, 1), (769266433, 24), (805210049, 140), (884371201, 1), (989455297, 0)]
def bucket2 : List (Nat × Nat) := [(24978690, 119), (60369858, 24), (106385090, 24), (127726530, 95), (181802050, 25), (208670146, 1), (232390466, 8), (267263234, 41), (317918338, 36), (371244418, 0), (422973698, 1), (426490434, 24), (426518082, 30), (436901186, 25), (462117506, 14), (468047618, 35), (542068482, 14), (601294914, 25), (654968322, 25), (722459970, 24), (783251138, 0), (868824962, 14), (969839554, 1), (999484098, 74)]
def bucket3 : List (Nat × Nat) := [(143915523, 8), (198663619, 24), (239979203, 1), (257947395, 24), (260142723, 24), (268415491, 1), (285964035, 71), (339855939, 98), (429417539, 83), (437917379, 83), (505896579, 14), (512819971, 25), (636029827, 98), (714350979, 22), (725449283, 1), (765894979, 14), (773339203, 61), (940107139, 1)]
def bucket4 : List (Nat × Nat) := [(24679748, 1), (72361476, 75), (157244228, 91), (180502724, 11), (226781252, 34), (227948164, 106), (246703620, 24), (314791300, 19), (425116228, 0), (500880260, 1), (554903172, 17), (570997124, 24), (595685700, 34), (646197380, 1), (821393604, 137), (894387332, 7), (987802052, 6)]
def bucket5 : List (Nat × Nat) := [(22106053, 87), (58407621, 1), (66250565, 140), (75527941, 25), (109213957, 0), (113417669, 3), (116556549, 76), (197905349, 27), (204445637, 24), (244604037, 70), (306648773, 140), (322245509, 3), (334376837, 24), (344623877, 16), (418756741, 113), (475901637, 33), (502844037, 8), (510791685, 39), (520308421, 21), (565131077, 1), (570885957, 0), (594736581, 24), (594894853, 8), (695641797, 10), (722256709, 22), (754073541, 24), (773955589, 96), (836925189, 0), (876925253, 1), (990530501, 24)]
def bucket6 : List (Nat × Nat) := [(50714118, 14), (79607302, 6), (88259974, 24), (248069894, 31), (274720454, 0), (317577606, 71), (416492486, 0), (436809542, 62), (459678470, 24), (480576390, 24), (618526918, 24), (723507974, 0), (772202822, 63), (782401158, 121), (848051910, 25), (891105222, 0), (923730374, 83)]
def bucket7 : List (Nat × Nat) := [(94250631, 25), (158590279, 133), (278317191, 24), (333002631, 24), (399865223, 2), (419919303, 0), (566683719, 103), (586977223, 107), (608626503, 58), (609936711, 52), (752099911, 63), (779193671, 56), (807081927, 8), (811479111, 24), (869563271, 20), (950040647, 24), (978755335, 80)]
def bucket8 : List (Nat × Nat) := [(96013704, 8), (152427784, 24), (302191560, 68), (324895496, 63), (365990408, 24), (397494472, 121), (399661960, 1), (415299272, 14), (419213704, 38), (454069256, 24), (545814408, 49), (602369544, 1), (729690824, 1), (744811592, 24), (769989832, 24), (770250376, 30), (825881416, 121), (898353800, 0), (914718856, 49), (929252488, 1), (998621384, 76)]
def bucket9 : List (Nat × Nat) := [(45500425, 26), (85122057, 52), (194431305, 8), (200068745, 24), (227680777, 24), (246121097, 25), (267981321, 8), (315431817, 1), (346189513, 98), (369710857, 65), (371887241, 23), (388544201, 138), (491292041, 24), (563335753, 25), (591386185, 4), (631339081, 0), (631394377, 1), (777498569, 1), (779475465, 24), (801668745, 24), (812897609, 8), (828380937, 25), (830248201, 57), (960754057, 3), (984860169, 73)]
def bucket10 : List (Nat × Nat) := [(55196490, 0), (61292554, 9), (115077706, 1), (161399690, 54), (257318218, 3), (294343370, 14), (322384394, 83), (345671818, 115), (376170954, 44), (385517642, 24), (417084362, 71), (522365194, 37), (539344330, 90), (568788682, 23), (723040458, 2), (727477578, 134), (735221898, 2), (766461898, 44), (824295434, 25), (836196682, 1), (897015306, 140), (921860298, 24)]
def bucket11 : List (Nat × Nat) := [(5728331, 14), (21873611, 28), (64830667, 86), (80076875, 1), (104822859, 24), (149391243, 24), (149418891, 30), (159801995, 8), (163986635, 44), (173561611, 24), (183911371, 76), (250769099, 83), (264969291, 14), (287267403, 127), (296168971, 1), (324195723, 8), (326353419, 24), (377869131, 8), (395611083, 1), (400480139, 21), (418331915, 14), (431275531, 1), (479895627, 1), (485682827, 24), (489841483, 1), (517146955, 29), (528706443, 25), (539682187, 24), (553922763, 14), (637577227, 91), (722384907, 74), (922474123, 0), (945886859, 19), (952070667, 122), (960630219, 14)]
def bucket12 : List (Nat × Nat) := [(8864844, 71), (15742860, 63), (27245132, 26), (235720780, 8), (260401036, 35), (274692876, 24), (358930636, 98), (377769292, 71), (377803084, 98), (381755148, 14), (401080908, 1), (435932748, 25), (465080396, 26), (496240012, 61), (835129740, 112), (857700236, 14), (866390540, 14), (874357196, 140), (875267980, 73), (911127372, 1), (941816012, 41), (988872204, 3)]
def bucket13 : List (Nat × Nat) := [(32332621, 1), (37692109, 19), (50300813, 24), (230270797, 83), (277803981, 17), (318586509, 34), (417131213, 24), (528480589, 80), (777667661, 13), (795297549, 42), (876323853, 98), (905397005, 59), (953473869, 24)]
def bucket14 : List (Nat × Nat) := [(18397582, 0), (130014030, 14), (141657550, 113), (171599374, 1), (201082574, 25), (216761230, 24), (243209230, 8), (269083662, 24), (288031886, 1), (289710606, 27), (327782542, 1), (363350542, 24), (411959310, 24), (436429134, 16), (454910926, 3), (599826062, 1), (606221582, 81), (678322830, 1), (705151182, 0), (725346190, 8), (738786062, 91), (865760846, 96), (902500942, 132), (990117006, 1)]
def bucket15 : List (Nat × Nat) := [(40478415, 71), (58858703, 26), (142519375, 14), (159710351, 62), (182579279, 24), (201451727, 24), (203477199, 24), (387089999, 24), (409382863, 71), (476660559, 9), (528614799, 62), (570952719, 8), (593768143, 24), (614006031, 0), (690755791, 1), (819013775, 95), (855615503, 17), (909019855, 24), (939857167, 25), (956599951, 93)]
def bucket16 : List (Nat × Nat) := [(36979856, 1), (136118224, 24), (157660624, 76), (200532048, 0), (250395536, 133), (261884368, 83), (277740752, 14), (278434704, 27), (285184976, 61), (331527312, 58), (398058832, 101), (403744528, 24), (534379920, 8), (535714000, 60), (548684560, 0), (682833936, 5), (700431760, 58), (716083792, 83), (819972944, 76), (877216656, 8), (924670864, 24), (951429968, 24), (993390608, 24), (998034320, 24)]
def bucket17 : List (Nat × Nat) := [(21723665, 0), (48405201, 93), (120395281, 121), (176970065, 24), (473157649, 7), (489299729, 121), (623020305, 24), (637619665, 49), (766925201, 24), (792495249, 54), (856847889, 32), (917284881, 115), (940723921, 3)]
def bucket18 : List (Nat × Nat) := [(22637458, 39), (106582354, 24), (215757394, 14), (264922002, 140), (286236562, 8), (314286994, 4), (418703570, 24), (420632466, 0), (500399378, 1), (502376274, 24), (507511186, 79), (551281746, 8), (629724242, 24), (683191442, 4), (694755794, 0), (783270674, 24), (829285906, 24), (860478162, 83), (890690322, 1), (892102930, 32), (904059090, 21), (904702866, 8), (952634194, 24)]
def bucket19 : List (Nat × Nat) := [(902931, 97), (9090131, 115), (20034195, 24), (45285203, 83), (108418451, 24), (138542931, 98), (167731795, 24), (267766419, 52), (299899283, 24), (382872851, 77), (435358099, 24), (435576147, 83), (456570963, 24), (458122707, 2), (547196243, 8), (559097491, 1), (614170451, 37), (630401555, 105), (660593939, 23), (747697363, 83), (777213587, 73), (813983443, 0), (827027155, 2), (995541971, 15)]
def bucket20 : List (Nat × Nat) := [(22338516, 0), (61611988, 24), (108779092, 123), (118511892, 1), (120114900, 24), (123380948, 8), (141232724, 14), (154902996, 1), (156635924, 86), (172117588, 8), (174911956, 24), (210050196, 121), (212742292, 1), (225606932, 14), (251607252, 8), (263945684, 63), (348467028, 24), (353084244, 18), (396900436, 7), (508802836, 1), (558815316, 44), (575078356, 29), (625821268, 137), (645374932, 0), (688612692, 25), (780590676, 2), (816807188, 42), (819052372, 137), (834649108, 131), (835792276, 5), (892046100, 140), (948898452, 115)]
def bucket21 : List (Nat × Nat) := [(2174293, 1), (85654741, 1), (87347221, 15), (100670101, 71), (114215317, 1), (118706837, 24), (158833557, 8), (169658645, 24), (202104405, 24), (242262805, 14), (272249045, 1), (332035605, 24), (373592789, 35), (378486485, 24), (473560405, 14), (527738005, 25), (558030549, 111), (589291349, 14), (771614357, 140), (781308437, 1), (813522517, 4), (877710805, 24), (984247765, 24), (988189269, 1)]
def bucket22 : List (Nat × Nat) := [(32516502, 92), (40703702, 115), (145524374, 1), (163492566, 24), (170156502, 98), (212474198, 14), (257433814, 26), (299379990, 52), (331512854, 24), (500568470, 13), (531098198, 1), (541574998, 98), (558348886, 17), (730378646, 16), (811160790, 24), (997202262, 59)]
def bucket23 : List (Nat × Nat) := [(86251351, 8), (93225559, 24), (123713623, 36), (140392663, 123), (151728471, 24), (163422423, 13), (330661399, 0), (428514007, 7), (476542295, 24), (549564055, 140), (590428887, 44), (716442903, 129), (732299287, 14), (758391895, 140), (762220823, 25), (771885015, 140), (817151447, 8), (848420759, 42), (927702871, 126), (985482519, 14)]
def bucket24 : List (Nat × Nat) := [(109990808, 24), (132283672, 71), (199561368, 9), (204312728, 24), (251515608, 62), (324301912, 55), (363649176, 24), (398575000, 81), (470676248, 1), (519033816, 99), (531139480, 91), (599939416, 1), (662757976, 8), (742470360, 0), (767648600, 24), (782470424, 1), (815834520, 89), (904673752, 42)]
def bucket25 : List (Nat × Nat) := [(8085785, 61), (82780825, 52), (93899289, 2), (186342937, 25), (212536281, 42), (247061209, 9), (258614809, 60), (289047385, 26), (313090585, 0), (369546009, 14), (386121561, 24), (386202969, 140), (423332569, 58), (453127513, 137), (483109209, 1), (540527449, 74), (573188569, 98), (629053145, 0), (701373273, 24), (716291417, 24), (732569945, 14), (774639193, 5), (868767129, 57), (944781209, 24), (958412825, 3), (969021913, 8)]
def bucket26 : List (Nat × Nat) := [(130268314, 47), (212200538, 121), (373829722, 44), (542385946, 24), (566447450, 140), (579748698, 32), (581177626, 140), (600888858, 24), (640185690, 115), (713454490, 32), (717024282, 24), (777372890, 9), (790005466, 140), (790387738, 24), (821482842, 14), (855585818, 24), (884300506, 54), (919519066, 24), (970039642, 32), (985338202, 44), (992422170, 24)]
def bucket27 : List (Nat × Nat) := [(57972955, 24), (74063195, 25), (147050011, 0), (206785435, 109), (307562651, 14), (324012187, 24), (406092251, 4), (417656603, 0), (502289819, 1), (599316443, 79), (607672283, 24), (626959899, 21), (635235995, 1), (675535003, 24), (720043675, 74), (728629147, 8), (744774427, 28), (801359643, 12), (814083995, 1), (904166555, 76)]
def bucket28 : List (Nat × Nat) := [(25418716, 24), (105613916, 24), (220976988, 1), (222515804, 24), (260763932, 3), (356589404, 98), (376870300, 140), (398739676, 0), (406851996, 6), (417735132, 24), (500114396, 73), (536884252, 0), (549927964, 2), (625116060, 25), (651817500, 14), (683043740, 1), (718442780, 15), (871402524, 37), (890405340, 73), (892215708, 14), (897176284, 24), (939474780, 140), (965915036, 24), (976264796, 76), (983301852, 35)]
def bucket29 : List (Nat × Nat) := [(92252701, 24), (97023709, 52), (114047517, 139), (227929565, 83), (263922845, 8), (281716125, 44), (297979165, 29), (411513501, 8), (444889501, 18), (503491485, 2), (666883613, 29), (671799261, 89), (741741853, 1), (748637853, 24), (755233437, 1), (773201629, 24), (792956317, 1), (808096285, 63), (819598557, 26), (872395933, 2), (873982621, 1), (887199389, 24), (927597533, 5), (951132637, 24), (967314525, 137)]
def bucket30 : List (Nat × Nat) := [(54936414, 24), (56299102, 63), (69531806, 44), (89456542, 76), (140820446, 24), (159669086, 69), (166345438, 2), (214419998, 24), (221448862, 3), (231898590, 24), (250638814, 8), (285690654, 0), (301156254, 1), (306025310, 21), (353931358, 14), (385440798, 1), (416339486, 24), (452569694, 3), (486495838, 120), (597484830, 0), (603880350, 1), (609160606, 42), (636043486, 20), (736444830, 91), (852914846, 14), (860574814, 42), (863419614, 140), (900159710, 14), (905327774, 4), (981167262, 81)]
def bucket31 : List (Nat × Nat) := [(165946207, 35), (170839903, 24), (180238047, 24), (201135967, 24), (204822239, 14), (304279455, 14), (408483871, 140), (468040479, 1), (695757151, 76), (714657311, 1), (780813151, 73), (816672543, 1), (822183903, 16), (851130207, 48), (875790687, 29), (910462431, 63), (928789855, 24), (963952799, 1), (997528607, 24)]
def bucket32 : List (Nat × Nat) := [(22172704, 57), (123866272, 24), (131976928, 84), (215518880, 36), (259543136, 83), (295459680, 24), (485121632, 8), (497742304, 25), (526213600, 83), (532038688, 0), (556245216, 25), (650603680, 78), (664636320, 64), (708383328, 14), (773355424, 1), (824104544, 14), (826942944, 98), (839709856, 63), (851212128, 26), (854026080, 25), (863690272, 140), (891057312, 138), (949088736, 24), (953002848, 3), (975390560, 82), (993805152, 24)]
def bucket33 : List (Nat × Nat) := [(47202721, 55), (122306401, 24), (147975585, 121), (174628833, 24), (183564577, 51), (193577057, 1), (241934625, 99), (268895713, 24), (332769825, 1), (396767457, 24), (470816417, 63), (480106273, 9), (505371233, 1), (511766753, 81), (640774177, 42), (644331233, 91), (663495521, 14), (892188385, 42), (907639777, 89), (912203233, 24), (989677665, 14)]
def bucket34 : List (Nat × Nat) := [(67195810, 82), (109022370, 24), (125548706, 41), (177872162, 5), (185704546, 2), (197559778, 35), (201589282, 104), (206010018, 1), (333886434, 46), (392292834, 1), (398214370, 95), (424274082, 24), (498058146, 0), (500035042, 1), (513830050, 4), (596300962, 1), (603832034, 140), (627383010, 0), (667682018, 8), (780929442, 24), (804461858, 102), (824375202, 14), (826944674, 0), (858136930, 1), (874616482, 14), (931621154, 14), (938658210, 14), (960572386, 57), (995566370, 1)]
def bucket35 : List (Nat × Nat) := [(4889699, 42), (42943971, 1), (106077219, 0), (222073571, 47), (332880867, 74), (345753123, 12), (418581027, 28), (429023843, 24), (439925091, 24), (440791203, 75), (454229731, 0), (513288547, 8), (556756259, 0), (658252707, 140), (715322979, 24), (725518115, 76), (731990947, 115), (742935011, 24), (761807459, 1), (774954915, 67), (861443747, 98), (898935779, 24), (903579491, 24), (922670883, 138)]
def bucket36 : List (Nat × Nat) := [(23426404, 14), (30463460, 14), (96176804, 25), (116170660, 0), (165868452, 25), (192238180, 1), (210401060, 0), (300509284, 24), (394559204, 79), (404619300, 25), (477613028, 100), (503138660, 24), (564516964, 14), (762393060, 32), (815931172, 6), (932951012, 121), (936523620, 53)]
def bucket37 : List (Nat × Nat) := [(56190821, 27), (116365605, 24), (126196261, 25), (129752805, 6), (141804389, 88), (348016869, 8), (386318565, 70), (405944549, 1), (498657253, 6), (535269413, 24), (620077093, 24), (688815845, 24), (699165605, 76), (716921317, 25), (766023333, 83), (778967205, 0), (810248037, 15), (995149861, 1)]
def bucket38 : List (Nat × Nat) := [(2948390, 1), (3778214, 14), (28328870, 53), (36503270, 42), (54470118, 136), (192311846, 14), (250816038, 8), (389784422, 29), (481569958, 23), (530997094, 63), (532587430, 26), (542499366, 26), (595296742, 2), (682758758, 73), (763604518, 89), (794527718, 1), (808819558, 0), (856797862, 110), (893057318, 98), (924115686, 85), (930549350, 24), (962012070, 24), (980334630, 26)]
def bucket39 : List (Nat × Nat) := [(24057063, 1), (28926119, 21), (80457127, 24), (83910119, 0), (211873767, 73), (251474343, 69), (254012199, 24), (258150695, 2), (316877543, 24), (332061415, 42), (347003495, 106), (352123815, 114), (385330023, 9), (426172775, 140), (445736615, 14), (542283495, 1), (578301095, 120), (714101671, 129), (727848743, 20), (779701415, 63), (794006631, 32), (886323239, 13), (937877799, 1), (955845991, 24)]
def bucket40 : List (Nat × Nat) := [(24252008, 24), (107649576, 24), (177794216, 1), (208692904, 24), (347565160, 83), (392965032, 24), (396233768, 1), (528798248, 91), (539209000, 85), (567163880, 118), (574031016, 48), (636478248, 24), (686853608, 1), (719067688, 4), (783255976, 24), (902332520, 1), (927213544, 24), (967595944, 29), (980041896, 79)]
def bucket41 : List (Nat × Nat) := [(49390313, 0), (75701673, 98), (113977961, 57), (184867945, 109), (192635689, 24), (223782185, 84), (288237225, 116), (436643369, 1), (488110569, 76), (543979753, 3), (574112937, 26), (576926889, 8), (589547561, 25), (608204393, 14), (648050473, 25), (698291369, 10), (713950185, 24), (714372329, 73), (716705961, 24), (761779881, 24), (816800105, 2), (909243753, 8), (969962025, 9)]
def bucket42 : List (Nat × Nat) := [(71847146, 79), (112070698, 24), (239780842, 121), (275369834, 51), (363674986, 42), (433346410, 25), (577407466, 32), (619296362, 98), (712578474, 14), (755300778, 14), (969491370, 1), (987459562, 24)]
def bucket43 : List (Nat × Nat) := [(55865579, 24), (115193643, 1), (178725419, 14), (209407787, 1), (269677419, 5), (293394539, 104), (304120171, 81), (375432427, 14), (436684651, 91), (475276267, 24), (505484587, 1), (527362667, 102), (597517291, 14), (605635307, 4), (654521963, 14), (673193771, 24), (695637291, 140), (701763371, 1), (704556651, 24), (756170667, 24), (814869547, 24)]
def bucket44 : List (Nat × Nat) := [(18185196, 83), (55781676, 74), (68653932, 12), (107315244, 98), (122623468, 0), (141481836, 28), (163692012, 75), (176324588, 140), (190567788, 95), (218635756, 0), (324490220, 24), (330180972, 0), (388654380, 1), (497773164, 1), (497855724, 67), (606918444, 24), (621836588, 24), (760725740, 24), (800101484, 41), (850326380, 24), (866760172, 67), (917368428, 94), (980960620, 1)]
def bucket45 : List (Nat × Nat) := [(167230125, 86), (187982061, 25), (219386285, 43), (272233901, 56), (279374893, 44), (447931117, 24), (485293869, 32), (506434029, 24), (554160877, 1), (650909933, 98), (656322221, 14), (687619053, 24), (695932909, 24), (729762605, 63), (752892205, 0), (770860397, 0), (787160429, 112), (815153517, 24), (890883373, 44), (897967341, 24), (907736429, 6), (950830381, 83), (964973293, 137), (975140333, 25)]
def bucket46 : List (Nat × Nat) := [(9173678, 94), (38136622, 3), (52595182, 0), (147996078, 27), (164049262, 80), (218001518, 25), (221558062, 6), (229557358, 24), (254735598, 24), (309544878, 24), (335733742, 81), (439822126, 8), (468298222, 91), (484154606, 14), (508810670, 24), (513217454, 24), (563721518, 1), (709038638, 1), (779199918, 63), (858233582, 1), (863721262, 24), (882569902, 69), (889246254, 2), (889377134, 52), (957624046, 25), (978826030, 1)]
def bucket47 : List (Nat × Nat) := [(128060975, 24), (342621295, 8), (405659567, 73), (420267951, 1), (465699247, 0), (517428527, 1), (520972911, 88), (573375215, 23), (601052975, 63), (638532015, 24), (684912879, 24), (809208559, 61), (814885423, 72), (816914799, 24), (881809967, 76), (881939951, 24), (888847023, 35), (893740719, 24), (907719471, 1), (927723055, 14)]
def bucket48 : List (Nat × Nat) := [(75024624, 66), (108230832, 9), (263817520, 50), (293118448, 24), (324940848, 26), (406606064, 24), (443929072, 114), (479544688, 24), (523872368, 83), (532372208, 83), (538047600, 24), (574434928, 7), (649151280, 135), (660778608, 1), (678746800, 24), (727546480, 24), (814833136, 7), (846767088, 24), (888716080, 140), (929580912, 24), (971769904, 25)]
def bucket49 : List (Nat × Nat) := [(46365617, 24), (119134577, 1), (119965169, 24), (136095793, 58), (191235825, 0), (207130673, 74), (222491697, 1), (251699057, 91), (262109809, 85), (298154929, 4), (334636913, 1), (341158449, 24), (503030001, 0), (509425521, 1), (631014257, 85), (641990001, 91), (699829297, 24), (702942705, 11), (807551281, 23), (810872945, 4), (858185841, 25), (870876401, 121), (886712433, 81), (889847153, 1), (906465393, 51), (920990705, 52), (991796529, 24)]
def bucket50 : List (Nat × Nat) := [(11138034, 89), (60350322, 0), (106681138, 24), (123207474, 14), (145924146, 14), (159674546, 24), (203668786, 0), (211011378, 76), (359517298, 118), (365796658, 45), (373585650, 1), (380042482, 116), (421932850, 24), (428831666, 24), (601302322, 76), (665340786, 0), (686042354, 9), (689191410, 24), (790096626, 10), (908605362, 2), (913423538, 76), (972180786, 42)]
def bucket51 : List (Nat × Nat) := [(109920883, 61), (156247219, 8), (194459635, 27), (201004851, 24), (270756723, 118), (280043315, 42), (342197171, 98), (356554419, 26), (361069619, 98), (431758771, 83), (437583859, 0), (438219635, 24), (510947315, 0), (554133299, 24), (712981747, 24), (727098547, 140), (727790515, 42), (740593779, 1), (756757299, 26), (859102515, 1), (880935731, 40), (907550643, 22), (920329651, 140), (935926387, 140), (967496755, 140), (985560051, 0)]
def bucket52 : List (Nat × Nat) := [(77979188, 24), (84571828, 1), (98333236, 14), (264901236, 6), (351764724, 25), (427457460, 8), (433363828, 31), (466580980, 108), (546319348, 42), (613924532, 5), (746327220, 14), (817748404, 24), (819077620, 8)]
def bucket53 : List (Nat × Nat) := [(53081781, 0), (68591797, 138), (83417333, 5), (111555189, 1), (198728245, 14), (267629685, 24), (297838005, 1), (303759541, 95), (308990005, 138), (383977333, 140), (403603317, 0), (494116789, 1), (532928181, 0), (548524085, 24), (573227189, 24), (589660981, 67), (617735861, 24), (629899829, 14), (640269237, 94), (686474613, 24), (696824373, 1), (763682101, 1), (772271157, 133), (839266421, 24), (849097077, 8), (864705205, 88), (984591605, 1), (992808629, 0)]
def bucket54 : List (Nat × Nat) := [(19125686, 24), (238426038, 74), (259035382, 86), (277061686, 1), (311191542, 43), (334569014, 24), (336237494, 24), (354188726, 140), (364039158, 56), (416634358, 17), (418833718, 24), (436175734, 24), (510061238, 78), (528655862, 63), (540158134, 26), (569867830, 52), (604507638, 84), (620868150, 24), (698041142, 8), (725849206, 1), (726524598, 12), (788370870, 26), (872093174, 16), (890716086, 1), (896123574, 24), (915212662, 14), (977993398, 26)]
def bucket55 : List (Nat × Nat) := [(21715831, 0), (123349623, 20), (209532535, 1), (255854519, 80), (305136951, 13), (329720183, 1), (344662263, 14), (408683831, 24), (422260535, 1), (453275255, 14), (479972471, 24), (575959863, 14), (577932919, 42), (612277943, 52), (630170487, 14), (680524855, 8), (860916727, 44), (974375159, 69), (981051511, 2)]
def bucket56 : List (Nat × Nat) := [(21910776, 24), (47089016, 24), (47349560, 30), (243873720, 88), (268016440, 24), (301164088, 24), (314031672, 24), (314873656, 14), (327236728, 7), (329451576, 1), (338071160, 14), (345223928, 83), (384188024, 25), (390623800, 1), (479637304, 14), (532109368, 61), (537786232, 72), (554404792, 140), (604710776, 76), (634137016, 24), (684512376, 0), (732032056, 91), (794803000, 140), (900695032, 1), (906690680, 72), (908334392, 2), (924872312, 1), (931593720, 24), (961844280, 63), (986360760, 4)]
def bucket57 : List (Nat × Nat) := [(43843257, 1), (47841657, 26), (89996793, 25), (166829881, 66), (220665273, 108), (226113081, 36), (270039609, 74), (367851065, 24), (372052089, 117), (388775737, 9), (509489657, 25), (521049593, 106), (571771705, 26), (588601209, 46), (700072889, 1), (714364729, 0), (772291129, 0), (843676409, 98)]
def bucket58 : List (Nat × Nat) := [(139642, 2), (57537722, 1), (78166010, 4), (117418938, 73), (198959482, 24), (222422714, 24), (227901050, 58), (324725626, 83), (353915066, 85), (361333754, 1), (389960186, 4), (421014714, 25), (527091642, 1), (581086650, 8), (622545722, 22), (794747962, 11), (899356538, 23), (938370298, 50), (962681658, 121), (966804730, 56), (998270650, 51)]
def bucket59 : List (Nat × Nat) := [(53524347, 24), (82418107, 118), (88697467, 11), (102943291, 89), (112852411, 0), (222986043, 19), (237729403, 14), (253110331, 83), (266054203, 1), (298510203, 24), (301778939, 1), (349460667, 75), (434343419, 91), (457601915, 45), (479900347, 137), (492182715, 24), (503880443, 34), (542023419, 24), (688728187, 137), (772777659, 1), (901626235, 14), (980126139, 130), (993457851, 63)]
def bucket60 : List (Nat × Nat) := [(53440444, 74), (58609980, 56), (119049404, 3), (277034108, 24), (286264892, 27), (295906556, 24), (384096380, 33), (393655740, 76), (481544828, 24), (603836540, 10), (619495356, 24), (630451452, 22), (667325052, 24), (688222972, 24), (708460860, 0), (731686460, 1), (779943228, 25), (797760252, 14), (845524284, 0), (871994044, 25), (913468604, 95), (972740988, 40), (999355900, 22)]
def bucket61 : List (Nat × Nat) := [(72396733, 42), (131434685, 1), (153423037, 98), (156264637, 31), (201188669, 124), (230573053, 24), (254036285, 24), (309184893, 127), (356706493, 6), (482952637, 32), (525169085, 31), (530821821, 7), (550540221, 42), (705729789, 5), (810538621, 83), (812812285, 1), (910882877, 8), (948489149, 1), (995134717, 56)]
def bucket62 : List (Nat × Nat) := [(2445374, 25), (20738814, 1), (31097662, 74), (119547198, 125), (175222590, 5), (271424894, 24), (275133886, 106), (290533502, 14), (308059966, 2), (330123774, 24), (333392510, 1), (465956990, 91), (495171966, 107), (607308542, 1), (610101822, 24), (661715838, 24), (687388414, 56), (707492414, 1), (717475134, 24), (721705086, 14), (732074494, 94), (776858686, 63), (777758014, 20), (850603390, 3), (861380030, 24), (864076414, 133), (886950078, 80), (940902334, 8)]
def bucket63 : List (Nat × Nat) := [(86939967, 56), (96112959, 95), (139535167, 17), (201037183, 24), (230035391, 24), (327408447, 38), (373112895, 25), (403318335, 1), (425269311, 76), (445993983, 140), (449425407, 8), (503897087, 63), (515087295, 0), (555582591, 42), (682571647, 1), (696312895, 84), (734076159, 121), (822913599, 49), (886505791, 1), (891399487, 24), (963898431, 16), (985145151, 1), (987122047, 24)]
set_option maxRecDepth 100000 in
def routing : Array (List (Nat × Nat)) := #[bucket0, bucket1, bucket2, bucket3, bucket4, bucket5, bucket6, bucket7, bucket8, bucket9, bucket10, bucket11, bucket12, bucket13, bucket14, bucket15, bucket16, bucket17, bucket18, bucket19, bucket20, bucket21, bucket22, bucket23, bucket24, bucket25, bucket26, bucket27, bucket28, bucket29, bucket30, bucket31, bucket32, bucket33, bucket34, bucket35, bucket36, bucket37, bucket38, bucket39, bucket40, bucket41, bucket42, bucket43, bucket44, bucket45, bucket46, bucket47, bucket48, bucket49, bucket50, bucket51, bucket52, bucket53, bucket54, bucket55, bucket56, bucket57, bucket58, bucket59, bucket60, bucket61, bucket62, bucket63]
def chosenId (k : Nat) (l : List Nat) : Nat :=
  let h := routeKey k l
  (List.lookup h (routing.getD (h % 64) [])).getD 0
def covered (k : Nat) (l : List Nat) : Bool :=
  match banks[chosenId k l]? with
  | none => false
  | some b => b.fits k l
theorem covered_sound {k : Nat} {l : List Nat} (hx : covered k l = true)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  unfold covered at hx
  cases he : banks[chosenId k l]? with
  | none => simp [he] at hx
  | some b =>
    simp [he] at hx
    exact b.refute (certificates b (List.mem_of_getElem? he)) hx bad
def exception0 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x9e39c0198028a30) 64) 0x1ffff83e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception1 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception2 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x21e39c2288620a28) 64) 0x1fffffc01c00000)]
def exception3 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x9e39c0198028a30) 64) 0x1ffff83e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception4 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception5 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x141c421c66147106) 64) 0x1ff807ffe38e000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception6 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception7 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x3e3bfc4888b0ea1) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception8 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception9 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x9e39c0198028a30) 64) 0x1ffff83e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception10 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception11 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception12 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception13 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x21e39c2288620a28) 64) 0x1fffffc01c00000)]
def exception14 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x9e39c0198028a30) 64) 0x1ffff83e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception15 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x141c401866147106) 64) 0x1ff80000038e000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception16 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception17 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x3e3bfc4888b0ea1) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception18 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception19 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception20 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120850009890e40) 64) 0xfe0000001fffff80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception21 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception22 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception23 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20863c401a904cf) 64) 0x80007f800000007f), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception24 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x404400822007102) 64) 0xf80000000e000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x1018001044140004) 64) 0x1f0000000380000), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
def exception25 : List ℕ := [(Nat.lor (Nat.shiftLeft (0x840400120004f) 64) 0x800000000000007f), (Nat.lor (Nat.shiftLeft (0x10000890400) 64) 0x1fff800), (Nat.lor (Nat.shiftLeft (0x10021c66002000) 64) 0x7ffe000000), (Nat.lor (Nat.shiftLeft (0x1e39c0088020a20) 64) 0x1ffff8000000000), (Nat.lor (Nat.shiftLeft (0x120840009000a40) 64) 0xfe0000001e001f80), (Nat.lor (Nat.shiftLeft (0x20023c400890481) 64) 0x7f8000000000), (Nat.lor (Nat.shiftLeft (0x841080190028030) 64) 0x3e007007f), (Nat.lor (Nat.shiftLeft (0x2082102200600008) 64) 0x7c01c00000)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids0 : (kidsL 8 exception0).all (fun l => (covered 8 l)) = true := by decide +kernel
lemma impossible0 (bad : live bopP uopP M60 9 exception0.toFinset) : False := by
  have hn : exception0.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids0 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids1 : (kidsL 8 exception1).all (fun l => (covered 8 l)) = true := by decide +kernel
lemma impossible1 (bad : live bopP uopP M60 9 exception1.toFinset) : False := by
  have hn : exception1.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids1 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids2 : (kidsL 9 exception2).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible2 (bad : live bopP uopP M60 10 exception2.toFinset) : False := by
  have hn : exception2.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids2 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids3 : (kidsL 9 exception3).all (fun l => ((covered 9 l) || (l.toFinset == exception0.toFinset))) = true := by decide +kernel
lemma impossible3 (bad : live bopP uopP M60 10 exception3.toFinset) : False := by
  have hn : exception3.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids3 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible0 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids4 : (kidsL 9 exception4).all (fun l => ((covered 9 l) || (l.toFinset == exception1.toFinset))) = true := by decide +kernel
lemma impossible4 (bad : live bopP uopP M60 10 exception4.toFinset) : False := by
  have hn : exception4.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids4 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible1 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids5 : (kidsL 9 exception5).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible5 (bad : live bopP uopP M60 10 exception5.toFinset) : False := by
  have hn : exception5.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids5 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids6 : (kidsL 9 exception6).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible6 (bad : live bopP uopP M60 10 exception6.toFinset) : False := by
  have hn : exception6.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids6 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids7 : (kidsL 9 exception7).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible7 (bad : live bopP uopP M60 10 exception7.toFinset) : False := by
  have hn : exception7.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids7 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids8 : (kidsL 9 exception8).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible8 (bad : live bopP uopP M60 10 exception8.toFinset) : False := by
  have hn : exception8.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids8 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids9 : (kidsL 9 exception9).all (fun l => ((covered 9 l) || (l.toFinset == exception0.toFinset))) = true := by decide +kernel
lemma impossible9 (bad : live bopP uopP M60 10 exception9.toFinset) : False := by
  have hn : exception9.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids9 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible0 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids10 : (kidsL 9 exception10).all (fun l => ((covered 9 l) || ((l.toFinset == exception0.toFinset) || (l.toFinset == exception1.toFinset)))) = true := by decide +kernel
lemma impossible10 (bad : live bopP uopP M60 10 exception10.toFinset) : False := by
  have hn : exception10.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids10 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible0 livec
  · rw [h] at livec
    exact impossible1 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids11 : (kidsL 9 exception11).all (fun l => ((covered 9 l) || (l.toFinset == exception1.toFinset))) = true := by decide +kernel
lemma impossible11 (bad : live bopP uopP M60 10 exception11.toFinset) : False := by
  have hn : exception11.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids11 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible1 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids12 : (kidsL 9 exception12).all (fun l => (covered 9 l)) = true := by decide +kernel
lemma impossible12 (bad : live bopP uopP M60 10 exception12.toFinset) : False := by
  have hn : exception12.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids12 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids13 : (kidsL 10 exception13).all (fun l => ((covered 10 l) || (l.toFinset == exception2.toFinset))) = true := by decide +kernel
lemma impossible13 (bad : live bopP uopP M60 11 exception13.toFinset) : False := by
  have hn : exception13.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids13 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible2 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids14 : (kidsL 10 exception14).all (fun l => ((covered 10 l) || ((l.toFinset == exception3.toFinset) || (l.toFinset == exception9.toFinset)))) = true := by decide +kernel
lemma impossible14 (bad : live bopP uopP M60 11 exception14.toFinset) : False := by
  have hn : exception14.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids14 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible3 livec
  · rw [h] at livec
    exact impossible9 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids15 : (kidsL 10 exception15).all (fun l => ((covered 10 l) || ((l.toFinset == exception2.toFinset) || ((l.toFinset == exception3.toFinset) || ((l.toFinset == exception4.toFinset) || ((l.toFinset == exception5.toFinset) || ((l.toFinset == exception8.toFinset) || (l.toFinset == exception10.toFinset)))))))) = true := by decide +kernel
lemma impossible15 (bad : live bopP uopP M60 11 exception15.toFinset) : False := by
  have hn : exception15.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids15 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible2 livec
  · rw [h] at livec
    exact impossible3 livec
  · rw [h] at livec
    exact impossible4 livec
  · rw [h] at livec
    exact impossible5 livec
  · rw [h] at livec
    exact impossible8 livec
  · rw [h] at livec
    exact impossible10 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids16 : (kidsL 10 exception16).all (fun l => ((covered 10 l) || (l.toFinset == exception6.toFinset))) = true := by decide +kernel
lemma impossible16 (bad : live bopP uopP M60 11 exception16.toFinset) : False := by
  have hn : exception16.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids16 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible6 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids17 : (kidsL 10 exception17).all (fun l => ((covered 10 l) || (l.toFinset == exception7.toFinset))) = true := by decide +kernel
lemma impossible17 (bad : live bopP uopP M60 11 exception17.toFinset) : False := by
  have hn : exception17.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids17 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible7 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids18 : (kidsL 10 exception18).all (fun l => ((covered 10 l) || ((l.toFinset == exception4.toFinset) || (l.toFinset == exception11.toFinset)))) = true := by decide +kernel
lemma impossible18 (bad : live bopP uopP M60 11 exception18.toFinset) : False := by
  have hn : exception18.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids18 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible4 livec
  · rw [h] at livec
    exact impossible11 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids19 : (kidsL 10 exception19).all (fun l => (covered 10 l)) = true := by decide +kernel
lemma impossible19 (bad : live bopP uopP M60 11 exception19.toFinset) : False := by
  have hn : exception19.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids19 c hc
  exact covered_sound h livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids20 : (kidsL 10 exception20).all (fun l => ((covered 10 l) || ((l.toFinset == exception6.toFinset) || ((l.toFinset == exception7.toFinset) || (l.toFinset == exception12.toFinset))))) = true := by decide +kernel
lemma impossible20 (bad : live bopP uopP M60 11 exception20.toFinset) : False := by
  have hn : exception20.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids20 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible6 livec
  · rw [h] at livec
    exact impossible7 livec
  · rw [h] at livec
    exact impossible12 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids21 : (kidsL 10 exception21).all (fun l => ((covered 10 l) || (l.toFinset == exception8.toFinset))) = true := by decide +kernel
lemma impossible21 (bad : live bopP uopP M60 11 exception21.toFinset) : False := by
  have hn : exception21.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids21 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible8 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids22 : (kidsL 10 exception22).all (fun l => ((covered 10 l) || ((l.toFinset == exception9.toFinset) || ((l.toFinset == exception10.toFinset) || (l.toFinset == exception11.toFinset))))) = true := by decide +kernel
lemma impossible22 (bad : live bopP uopP M60 11 exception22.toFinset) : False := by
  have hn : exception22.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids22 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible9 livec
  · rw [h] at livec
    exact impossible10 livec
  · rw [h] at livec
    exact impossible11 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids23 : (kidsL 10 exception23).all (fun l => ((covered 10 l) || (l.toFinset == exception12.toFinset))) = true := by decide +kernel
lemma impossible23 (bad : live bopP uopP M60 11 exception23.toFinset) : False := by
  have hn : exception23.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids23 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible12 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids24 : (kidsL 11 exception24).all (fun l => ((covered 11 l) || ((l.toFinset == exception13.toFinset) || ((l.toFinset == exception14.toFinset) || ((l.toFinset == exception15.toFinset) || ((l.toFinset == exception18.toFinset) || ((l.toFinset == exception21.toFinset) || (l.toFinset == exception22.toFinset)))))))) = true := by decide +kernel
lemma impossible24 (bad : live bopP uopP M60 12 exception24.toFinset) : False := by
  have hn : exception24.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids24 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h | h | h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible13 livec
  · rw [h] at livec
    exact impossible14 livec
  · rw [h] at livec
    exact impossible15 livec
  · rw [h] at livec
    exact impossible18 livec
  · rw [h] at livec
    exact impossible21 livec
  · rw [h] at livec
    exact impossible22 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma kids25 : (kidsL 11 exception25).all (fun l => ((covered 11 l) || ((l.toFinset == exception16.toFinset) || ((l.toFinset == exception17.toFinset) || ((l.toFinset == exception19.toFinset) || ((l.toFinset == exception20.toFinset) || (l.toFinset == exception23.toFinset))))))) = true := by decide +kernel
lemma impossible25 (bad : live bopP uopP M60 12 exception25.toFinset) : False := by
  have hn : exception25.Nodup := by decide +kernel
  obtain ⟨c,hc,_,livec⟩ := step_kidsL hn bad (by decide +kernel)
  have h := List.all_eq_true.mp kids25 c hc
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h | h | h | h
  · exact covered_sound h livec
  · rw [h] at livec
    exact impossible16 livec
  · rw [h] at livec
    exact impossible17 livec
  · rw [h] at livec
    exact impossible19 livec
  · rw [h] at livec
    exact impossible20 livec
  · rw [h] at livec
    exact impossible23 livec
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bankCover : ROOTS.all (fun l => ((covered 12 l) || ((l.toFinset == exception24.toFinset) || (l.toFinset == exception25.toFinset)))) = true := by decide +kernel
theorem roots_no_live (l : List ℕ) (hl : l ∈ ROOTS) (_ : l.Nodup) (bad : live bopP uopP M60 12 l.toFinset) : False := by
  have h := List.all_eq_true.mp bankCover l hl
  simp only [Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h | h | h
  · exact covered_sound h bad
  · rw [h] at bad
    exact impossible24 bad
  · rw [h] at bad
    exact impossible25 bad
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 12)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 6 => (1453838408 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF 12 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 12 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 12 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (12 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP

end PEqualNP.Outside.V_meta_124679__k13
namespace PEqualNP.Outside.V_meta_124679__k13.Finish
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Represents
theorem lower (D : Circuit) (hf : FanInTwo D) (hrep : Represents (fun (i j : Fin 6) => Nat.testBit 1453838408 (6*i.val+j.val)) D) : 13 ≤ D.size := by
  by_contra h
  have hs : D.size ≤ 12 := by omega
  exact refute_core D (fun g hg => ⟨(hf g hg).1, (hf g hg).2, by simp [NT]⟩) hs hrep
end PEqualNP.Outside.V_meta_124679__k13.Finish
namespace PEqualNP.Outside.V_meta_124679__k13
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [18, 9]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [19, 14]⟩, ⟨.not, [20]⟩, ⟨.and, [22, 17]⟩, ⟨.or, [21, 23]⟩], 24⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124679__k13

open PEqualNP.Outside.V_meta_124679__k13 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124679__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1453838408 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1453838408 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb _ _ hr => Finish.lower C hb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
