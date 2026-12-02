import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123937__k12

theorem engine_credit_bose317_V_meta_124620_k12_Apache2 : True := trivial

def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000000 64) 0x0) 64) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffff 64) 0xffffffffffffffff) 64) 0xfffffffff0000000) 64) 0x0) 64) 0x0)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100100100100 64) 0x1001001001001001) 64) 0x10010010000000) 64) 0x0) 64) 0xffffffffffff)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe00e00e00e00 64) 0xe00e00e00e00e00e) 64) 0xe00e00e0000000) 64) 0xff) 64) 0xffff000000000000)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7007007007007 64) 0x70070070070070) 64) 0x700700700000000) 64) 0xffffff00) 64) 0x0)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18018018018018 64) 0x180180180180180) 64) 0x180180180000000f) 64) 0xffffffff00000000) 64) 0x0)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe00e00e00e00e0 64) 0xe00e00e00e00e00) 64) 0xe00e00e00ffffff0) 64) 0x0) 64) 0x0)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21021021021021 64) 0x210210210210210) 64) 0x2102102100000000) 64) 0xfff00000000) 64) 0xfff000000000fff)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40240240240240 64) 0x2402402402402402) 64) 0x4024024020000000) 64) 0xfff000000fff00) 64) 0xfff000)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa40a40a40a40a 64) 0x40a40a40a40a40a4) 64) 0xa40a40a4000fff0) 64) 0x0) 64) 0xfff000000)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x94894894894894 64) 0x8948948948948948) 64) 0x9489489480000000) 64) 0x0) 64) 0xfff000000000)
def bigNat_13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100100100100 64) 0x1001001001001001) 64) 0x1001001fff000f) 64) 0xff000000fff000ff) 64) 0xf000000000000000)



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

def P : ℕ := 156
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,4), (1,4), (1,4), (1,4), (1,4), (1,4), (1,4), (1,4), (1,4), (1,4), (1,4), (1,4), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3), (0,4), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3), (3,2), (3,3), (4,0), (4,1), (4,3)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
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

def INP2P : List ℕ := [bigNat_4,bigNat_13,bigNat_5,bigNat_6,bigNat_11,bigNat_7,bigNat_9,bigNat_10,bigNat_12,bigNat_8]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (11 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (11 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 11 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hGOAL_eq : enc (rows2P.map (fun p => (21613103 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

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
    excludes (10 - lost f l.toFinset) xs

theorem checkPlan_sound {l : List ℕ} {keep p q : ℕ} (h : checkPlan l keep p q = true)
    (bad : live bopP uopP M60 10 l.toFinset) : False := by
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

structure Bank where
  keep : ℕ
  pos : ℕ
  neg : ℕ
  cost : ℕ
  av : List ℕ
def Bank.valid (b : Bank) : Prop :=
  b.pos < P ∧ P ≤ b.neg ∧ b.neg < 2*P ∧ b.av.Nodup ∧ excludes b.cost b.av = true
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
  exact excludes_sound nd ex (build_mono (build_sub sub hc) (by omega))
theorem bankAny {bs : List Bank} {k : ℕ} {l : List ℕ}
    (valid : ∀ b ∈ bs, b.valid) (h : bs.any (fun b => b.fits k l) = true)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  obtain ⟨b,hb,works⟩ := List.any_eq_true.mp h
  exact b.refute (valid b hb) works bad

def closeNode (bankList : List Bank) (k : ℕ) (w : List ℕ) (choice : ℕ) : Bool :=
  match bankList[choice]? with
  | some b => b.fits k w
  | none => false

theorem closeNode_sound {bs : List Bank} {k : ℕ} {ws : List ℕ} {choice : ℕ}
    (valid : ∀ b ∈ bs, b.valid) (h : closeNode bs k ws choice = true)
    (bad : live bopP uopP M60 k ws.toFinset) : False := by
  unfold closeNode at h
  split at h
  next b e => exact b.refute (valid _ (List.mem_of_getElem? e)) h bad
  next => contradiction

theorem kids_refute {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (ng : ws ≠ [M60])
    (all : ∀ w ∈ kidsL (k + 1) ws, w.Nodup → ¬ live bopP uopP M60 (k + 1) w.toFinset) :
    ¬ live bopP uopP M60 (k + 2) ws.toFinset := by
  intro h
  obtain ⟨w,hw,nd,bad⟩ := step_kidsL hn h ng
  exact all w hw nd bad
def accepts (b : Bank) : Bool :=
  decide (b.pos < P ∧ P ≤ b.neg ∧ b.neg < 2 * P ∧ b.av.Nodup) && excludes b.cost b.av

theorem accepts_sound {b : Bank} (h : accepts b = true) : b.valid := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩

def agrees (l : List (List ℕ)) (index : ℕ) (w : List ℕ) : Bool :=
  match l[index]? with
  | some x => x == w
  | none => false

theorem agrees_sound {l : List (List ℕ)} {index : ℕ} {w : List ℕ}
    (h : agrees l index w = true) : w ∈ l := by
  unfold agrees at h
  split at h
  next x e => exact (beq_iff_eq.mp h) ▸ List.mem_of_getElem? e
  next => contradiction

def grid (bs : List Bank) (k : ℕ) (rows : List (List ℕ))
    (choices : List ℕ) (defer : List (List ℕ)) : Bool :=
  match rows, choices with
  | [], [] => true
  | row :: tail, idx :: ids =>
    (if idx % 2 = 0 then agrees defer (idx / 2) row else closeNode bs k row (idx / 2)) &&
      grid bs k tail ids defer
  | _, _ => false

theorem grid_sound {bs : List Bank} {k : ℕ} (rows : List (List ℕ))
    (ids : List ℕ) (later : List (List ℕ))
    (valid : ∀ b ∈ bs, b.valid)
    (fallback : ∀ r ∈ later, r.Nodup → ¬ live bopP uopP M60 k r.toFinset)
    (ok : grid bs k rows ids later = true) :
    ∀ r ∈ rows, r.Nodup → ¬ live bopP uopP M60 k r.toFinset := by
  induction rows generalizing ids with
  | nil => simp
  | cons x xs ih =>
    cases ids with
    | nil => simp [grid] at ok
    | cons i is =>
      simp only [grid, Bool.and_eq_true] at ok
      intro r mem hn hl
      rcases List.mem_cons.mp mem with rfl | h
      · by_cases hi : i % 2 = 0
        · exact fallback _ (agrees_sound (by simpa [hi] using ok.1)) hn hl
        · exact closeNode_sound valid (by simpa [hi] using ok.1) hl
      · exact ih is ok.2 r h hn hl

def rowOK (bs : List Bank) (next : List (List ℕ)) (k : ℕ)
    (p : List ℕ × List ℕ) : Bool :=
  !(p.1 == [M60]) && grid bs (k+1) (kidsL (k+1) p.1) p.2 next

theorem descend {bs : List Bank} {k : ℕ} (ps : List (List ℕ × List ℕ))
    (next : List (List ℕ)) (valid : ∀ b ∈ bs, b.valid)
    (fallback : ∀ r ∈ next, r.Nodup → ¬ live bopP uopP M60 (k+1) r.toFinset)
    (ok : ps.all (rowOK bs next k) = true) :
    ∀ r ∈ ps.map Prod.fst, r.Nodup → ¬ live bopP uopP M60 (k+2) r.toFinset := by
  intro r hr hn
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)
  apply kids_refute hn
  · simpa using both.1
  · exact grid_sound _ _ _ valid fallback both.2

def joinChunks {α : Type} (parts : List (List α)) := parts.flatten
theorem allChunks {α : Type} (f : α → Bool) (parts : List (List α))
    (h : parts.all (fun p => p.all f) = true) : (joinChunks parts).all f = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨p,hp,hpa⟩ := List.mem_flatten.mp ha
  exact List.all_eq_true.mp (List.all_eq_true.mp h p hp) a hpa

def a3 : Nat := 0xfff0
def a4 : Nat := 0xfff00
def a5 : Nat := 0xfffff
def a6 : Nat := 0xfff000
def a7 : Nat := 0xffffff
def a8 : Nat := 0xffffff0
def a9 : Nat := 0xfff00000
def a10 : Nat := 0xfff000ff
def a11 : Nat := 0xffffff00
def a12 : Nat := 0xffffffff
def a13 : Nat := 0xfff000000
def a14 : Nat := 0xfff000fff
def a15 : Nat := 0xffffff000
def a16 : Nat := 0xfffffffff
def a17 : Nat := 0xfff00000000
def a18 : Nat := 0xfff000000ff
def a19 : Nat := 0xfffffffff00
def a20 : Nat := 0xfffffffffff
def a21 : Nat := 0x100100100100
def a22 : Nat := 0x200200200200
def a23 : Nat := 0x300300300300
def a24 : Nat := 0x400400400400
def a25 : Nat := 0x500500500500
def a26 : Nat := 0x600600600600
def a27 : Nat := 0x700700700700
def a28 : Nat := 0x800800800800
def a29 : Nat := 0x900900900900
def a30 : Nat := 0xa00a00a00a00
def a31 : Nat := 0xb00b00b00b00
def a32 : Nat := 0xc00c00c00c00
def a33 : Nat := 0xd00d00d00d00
def a34 : Nat := 0xe00e00e00e00
def a35 : Nat := 0xf00f00f00f00
def a36 : Nat := 0xfff000000000
def a37 : Nat := 0xfff000000fff
def a38 : Nat := 0xfff000fff000
def a39 : Nat := 0xfff000ffffff
def a40 : Nat := 0xffffff000000
def a41 : Nat := 0xffffff000fff
def a42 : Nat := 0xfffffffff000
def a43 : Nat := 0xffffffffffff
def a44 : Nat := 0x1001001001001
def a45 : Nat := 0x1101101101101
def a46 : Nat := 0x1201201201201
def a47 : Nat := 0x1301301301301
def a48 : Nat := 0x1401401401401
def a49 : Nat := 0x1801801801801
def a50 : Nat := 0x1a01a01a01a01
def a51 : Nat := 0x2002002002002
def a52 : Nat := 0x2102102102102
def a53 : Nat := 0x2202202202202
def a54 : Nat := 0x2402402402402
def a55 : Nat := 0x2502502502502
def a56 : Nat := 0x2602602602602
def a57 : Nat := 0x2702702702702
def a58 : Nat := 0x2e02e02e02e02
def a59 : Nat := 0x3003003003003
def a60 : Nat := 0x3103103103103
def a61 : Nat := 0x3403403403403
def a62 : Nat := 0x3503503503503
def a63 : Nat := 0x3603603603603
def a64 : Nat := 0x3703703703703
def a65 : Nat := 0x4004004004004
def a66 : Nat := 0x4104104104104
def a67 : Nat := 0x4204204204204
def a68 : Nat := 0x4804804804804
def a69 : Nat := 0x4904904904904
def a70 : Nat := 0x4a04a04a04a04
def a71 : Nat := 0x4b04b04b04b04
def a72 : Nat := 0x5005005005005
def a73 : Nat := 0x5105105105105
def a74 : Nat := 0x5205205205205
def a75 : Nat := 0x5805805805805
def a76 : Nat := 0x5905905905905
def a77 : Nat := 0x5a05a05a05a05
def a78 : Nat := 0x5b05b05b05b05
def a79 : Nat := 0x6006006006006
def a80 : Nat := 0x6106106106106
def a81 : Nat := 0x6c06c06c06c06
def a82 : Nat := 0x6f06f06f06f06
def a83 : Nat := 0x7007007007007
def a84 : Nat := 0x7107107107107
def a85 : Nat := 0x7407407407407
def a86 : Nat := 0x7d07d07d07d07
def a87 : Nat := 0x7e07e07e07e07
def a88 : Nat := 0x7f07f07f07f07
def a89 : Nat := 0x8008008008008
def a90 : Nat := 0x8108108108108
def a91 : Nat := 0x8208208208208
def a92 : Nat := 0x8408408408408
def a93 : Nat := 0x8508508508508
def a94 : Nat := 0x8608608608608
def a95 : Nat := 0x8708708708708
def a96 : Nat := 0x8e08e08e08e08
def a97 : Nat := 0x9009009009009
def a98 : Nat := 0xa00a00a00a00a
def a99 : Nat := 0xa10a10a10a10a
def a100 : Nat := 0xa40a40a40a40a
def a101 : Nat := 0xa50a50a50a50a
def a102 : Nat := 0xa60a60a60a60a
def a103 : Nat := 0xa70a70a70a70a
def a104 : Nat := 0xae0ae0ae0ae0a
def a105 : Nat := 0xaf0af0af0af0a
def a106 : Nat := 0xb00b00b00b00b
def a107 : Nat := 0xb10b10b10b10b
def a108 : Nat := 0xb40b40b40b40b
def a109 : Nat := 0xb50b50b50b50b
def a110 : Nat := 0xb60b60b60b60b
def a111 : Nat := 0xb70b70b70b70b
def a112 : Nat := 0xf00f00f00f00f
def a113 : Nat := 0xf40f40f40f40f
def a114 : Nat := 0xf50f50f50f50f
def a115 : Nat := 0xff0ff0ff0ff0f
def a116 : Nat := 0x10010010000000
def a117 : Nat := 0x10010010010010
def a118 : Nat := 0x1001001fff000f
def a119 : Nat := 0x10110110110110
def a120 : Nat := 0x10210210210210
def a121 : Nat := 0x10810810810810
def a122 : Nat := 0x10a10a10a10a10
def a123 : Nat := 0x10b10b10b10b10
def a124 : Nat := 0x10e10e10e10e10
def a125 : Nat := 0x11011011011011
def a126 : Nat := 0x14014014014014
def a127 : Nat := 0x14814814814814
def a128 : Nat := 0x14a14a14a14a14
def a129 : Nat := 0x14b14b14b14b14
def a130 : Nat := 0x15015015015015
def a131 : Nat := 0x15115115115115
def a132 : Nat := 0x15815815815815
def a133 : Nat := 0x15915915915915
def a134 : Nat := 0x15a15a15a15a15
def a135 : Nat := 0x15b15b15b15b15
def a136 : Nat := 0x17017017017017
def a137 : Nat := 0x18018018018018
def a138 : Nat := 0x18118118118118
def a139 : Nat := 0x18418418418418
def a140 : Nat := 0x18e18e18e18e18
def a141 : Nat := 0x18f18f18f18f18
def a142 : Nat := 0x1a01a01a01a01a
def a143 : Nat := 0x1a41a41a41a41a
def a144 : Nat := 0x1a51a51a51a51a
def a145 : Nat := 0x1af1af1af1af1a
def a146 : Nat := 0x1f01f01f01f01f
def a147 : Nat := 0x1f11f11f11f11f
def a148 : Nat := 0x1f51f51f51f51f
def a149 : Nat := 0x1ff1ff1ff1ff1f
def a150 : Nat := 0x20020020000000
def a151 : Nat := 0x2002002000000f
def a152 : Nat := 0x20020020020020
def a153 : Nat := 0x2002002ffffff0
def a154 : Nat := 0x2002002fffffff
def a155 : Nat := 0x20120120120120
def a156 : Nat := 0x20220220220220
def a157 : Nat := 0x20420420420420
def a158 : Nat := 0x20520520520520
def a159 : Nat := 0x20c20c20c20c20
def a160 : Nat := 0x21021021021021
def a161 : Nat := 0x21121121121121
def a162 : Nat := 0x21221221221221
def a163 : Nat := 0x21421421421421
def a164 : Nat := 0x21e21e21e21e21
def a165 : Nat := 0x21f21f21f21f21
def a166 : Nat := 0x22022022022022
def a167 : Nat := 0x23023023023023
def a168 : Nat := 0x23123123123123
def a169 : Nat := 0x23423423423423
def a170 : Nat := 0x23523523523523
def a171 : Nat := 0x27027027027027
def a172 : Nat := 0x27127127127127
def a173 : Nat := 0x27f27f27f27f27
def a174 : Nat := 0x28028028028028
def a175 : Nat := 0x28128128128128
def a176 : Nat := 0x28428428428428
def a177 : Nat := 0x28528528528528
def a178 : Nat := 0x29029029029029
def a179 : Nat := 0x2b12b12b12b12b
def a180 : Nat := 0x2bf2bf2bf2bf2b
def a181 : Nat := 0x2f52f52f52f52f
def a182 : Nat := 0x2ff2ff2ff2ff2f
def a183 : Nat := 0x30030030000000
def a184 : Nat := 0x3003003000000f
def a185 : Nat := 0x30030030030030
def a186 : Nat := 0x38038038038038
def a187 : Nat := 0x39039039039039
def a188 : Nat := 0x39139139139139
def a189 : Nat := 0x39f39f39f39f39
def a190 : Nat := 0x3b53b53b53b53b
def a191 : Nat := 0x3bf3bf3bf3bf3b
def a192 : Nat := 0x3f13f13f13f13f
def a193 : Nat := 0x3ff3ff3ff3ff3f
def a194 : Nat := 0x40040040000000
def a195 : Nat := 0x4004004000fff0
def a196 : Nat := 0x4004004000ffff
def a197 : Nat := 0x40040040040040
def a198 : Nat := 0x4004004fffffff
def a199 : Nat := 0x40140140140140
def a200 : Nat := 0x40240240240240
def a201 : Nat := 0x40340340340340
def a202 : Nat := 0x40440440440440
def a203 : Nat := 0x40640640640640
def a204 : Nat := 0x40740740740740
def a205 : Nat := 0x40a40a40a40a40
def a206 : Nat := 0x40e40e40e40e40
def a207 : Nat := 0x40f40f40f40f40
def a208 : Nat := 0x41041041041041
def a209 : Nat := 0x41241241241241
def a210 : Nat := 0x42042042042042
def a211 : Nat := 0x42142142142142
def a212 : Nat := 0x42242242242242
def a213 : Nat := 0x42742742742742
def a214 : Nat := 0x46046046046046
def a215 : Nat := 0x47247247247247
def a216 : Nat := 0x47347347347347
def a217 : Nat := 0x47f47f47f47f47
def a218 : Nat := 0x48048048048048
def a219 : Nat := 0x48148148148148
def a220 : Nat := 0x48248248248248
def a221 : Nat := 0x48748748748748
def a222 : Nat := 0x4a04a04a04a04a
def a223 : Nat := 0x4a14a14a14a14a
def a224 : Nat := 0x4a74a74a74a74a
def a225 : Nat := 0x4af4af4af4af4a
def a226 : Nat := 0x4f74f74f74f74f
def a227 : Nat := 0x4ff4ff4ff4ff4f
def a228 : Nat := 0x50050050000000
def a229 : Nat := 0x50050050050050
def a230 : Nat := 0x58058058058058
def a231 : Nat := 0x58258258258258
def a232 : Nat := 0x58358358358358
def a233 : Nat := 0x58f58f58f58f58
def a234 : Nat := 0x5a75a75a75a75a
def a235 : Nat := 0x5f35f35f35f35f
def a236 : Nat := 0x5f75f75f75f75f
def a237 : Nat := 0x5ff5ff5ff5ff5f
def a238 : Nat := 0x60060060000000
def a239 : Nat := 0x60060060060060
def a240 : Nat := 0x6006006ffffff0
def a241 : Nat := 0x6006006fffffff
def a242 : Nat := 0x60160160160160
def a243 : Nat := 0x60260260260260
def a244 : Nat := 0x60360360360360
def a245 : Nat := 0x60660660660660
def a246 : Nat := 0x60760760760760
def a247 : Nat := 0x61061061061061
def a248 : Nat := 0x61161161161161
def a249 : Nat := 0x61361361361361
def a250 : Nat := 0x61f61f61f61f61
def a251 : Nat := 0x62462462462462
def a252 : Nat := 0x63063063063063
def a253 : Nat := 0x63163163163163
def a254 : Nat := 0x63663663663663
def a255 : Nat := 0x63763763763763
def a256 : Nat := 0x67367367367367
def a257 : Nat := 0x67f67f67f67f67
def a258 : Nat := 0x68068068068068
def a259 : Nat := 0x68168168168168
def a260 : Nat := 0x68468468468468
def a261 : Nat := 0x68668668668668
def a262 : Nat := 0x68768768768768
def a263 : Nat := 0x6a46a46a46a46a
def a264 : Nat := 0x6b06b06b06b06b
def a265 : Nat := 0x6b16b16b16b16b
def a266 : Nat := 0x6b66b66b66b66b
def a267 : Nat := 0x6b76b76b76b76b
def a268 : Nat := 0x6ff6ff6ff6ff6f
def a269 : Nat := 0x70070070000000
def a270 : Nat := 0x70070070070070
def a271 : Nat := 0x79379379379379
def a272 : Nat := 0x79f79f79f79f79
def a273 : Nat := 0x7bf7bf7bf7bf7b
def a274 : Nat := 0x7f37f37f37f37f
def a275 : Nat := 0x7f77f77f77f77f
def a276 : Nat := 0x7ff7ff7ff7ff7f
def a277 : Nat := 0x80080080000000
def a278 : Nat := 0x80080080080080
def a279 : Nat := 0x80180180180180
def a280 : Nat := 0x80880880880880
def a281 : Nat := 0x80c80c80c80c80
def a282 : Nat := 0x80d80d80d80d80
def a283 : Nat := 0x84084084084084
def a284 : Nat := 0x84884884884884
def a285 : Nat := 0x84a84a84a84a84
def a286 : Nat := 0x84c84c84c84c84
def a287 : Nat := 0x85885885885885
def a288 : Nat := 0x86086086086086
def a289 : Nat := 0x86186186186186
def a290 : Nat := 0x86886886886886
def a291 : Nat := 0x86c86c86c86c86
def a292 : Nat := 0x86d86d86d86d86
def a293 : Nat := 0x86e86e86e86e86
def a294 : Nat := 0x87087087087087
def a295 : Nat := 0x87c87c87c87c87
def a296 : Nat := 0x90090090000000
def a297 : Nat := 0x90090090090090
def a298 : Nat := 0x90190190190190
def a299 : Nat := 0x90890890890890
def a300 : Nat := 0x90a90a90a90a90
def a301 : Nat := 0x90c90c90c90c90
def a302 : Nat := 0x94094094094094
def a303 : Nat := 0x94894894894894
def a304 : Nat := 0x94994994994994
def a305 : Nat := 0x94e94e94e94e94
def a306 : Nat := 0x94f94f94f94f94
def a307 : Nat := 0x95095095095095
def a308 : Nat := 0x96096096096096
def a309 : Nat := 0x97897897897897
def a310 : Nat := 0x97997997997997
def a311 : Nat := 0x97f97f97f97f97
def a312 : Nat := 0x98098098098098
def a313 : Nat := 0x98198198198198
def a314 : Nat := 0x98898898898898
def a315 : Nat := 0x98c98c98c98c98
def a316 : Nat := 0x98d98d98d98d98
def a317 : Nat := 0x9c09c09c09c09c
def a318 : Nat := 0x9c89c89c89c89c
def a319 : Nat := 0x9c99c99c99c99c
def a320 : Nat := 0x9cb9cb9cb9cb9c
def a321 : Nat := 0x9cf9cf9cf9cf9c
def a322 : Nat := 0x9e09e09e09e09e
def a323 : Nat := 0x9e19e19e19e19e
def a324 : Nat := 0x9ec9ec9ec9ec9e
def a325 : Nat := 0x9ed9ed9ed9ed9e
def a326 : Nat := 0x9ef9ef9ef9ef9e
def a327 : Nat := 0x9f99f99f99f99f
def a328 : Nat := 0x9fd9fd9fd9fd9f
def a329 : Nat := 0x9ff9ff9ff9ff9f
def a330 : Nat := 0xa00a00a0000000
def a331 : Nat := 0xa00a00a00a00a0
def a332 : Nat := 0xa00a00affffff0
def a333 : Nat := 0xa00a00afffffff
def a334 : Nat := 0xa01a01a01a01a0
def a335 : Nat := 0xa08a08a08a08a0
def a336 : Nat := 0xa09a09a09a09a0
def a337 : Nat := 0xa0ca0ca0ca0ca0
def a338 : Nat := 0xa0da0da0da0da0
def a339 : Nat := 0xa48a48a48a48a4
def a340 : Nat := 0xa50a50a50a50a5
def a341 : Nat := 0xa51a51a51a51a5
def a342 : Nat := 0xa58a58a58a58a5
def a343 : Nat := 0xa59a59a59a59a5
def a344 : Nat := 0xa71a71a71a71a7
def a345 : Nat := 0xa7da7da7da7da7
def a346 : Nat := 0xb00b00b0000000
def a347 : Nat := 0xb00b00b00b00b0
def a348 : Nat := 0xb01b01b01b01b0
def a349 : Nat := 0xb08b08b08b08b0
def a350 : Nat := 0xb50b50b50b50b5
def a351 : Nat := 0xb51b51b51b51b5
def a352 : Nat := 0xb58b58b58b58b5
def a353 : Nat := 0xb59b59b59b59b5
def a354 : Nat := 0xb5fb5fb5fb5fb5
def a355 : Nat := 0xb79b79b79b79b7
def a356 : Nat := 0xb7fb7fb7fb7fb7
def a357 : Nat := 0xb80b80b80b80b8
def a358 : Nat := 0xb81b81b81b81b8
def a359 : Nat := 0xb8db8db8db8db8
def a360 : Nat := 0xbd9bd9bd9bd9bd
def a361 : Nat := 0xbdfbdfbdfbdfbd
def a362 : Nat := 0xbf1bf1bf1bf1bf
def a363 : Nat := 0xbf9bf9bf9bf9bf
def a364 : Nat := 0xbfdbfdbfdbfdbf
def a365 : Nat := 0xbffbffbffbffbf
def a366 : Nat := 0xc00c00c0000000
def a367 : Nat := 0xc00c00c000000f
def a368 : Nat := 0xc00c00c000fff0
def a369 : Nat := 0xc00c00c000ffff
def a370 : Nat := 0xc00c00c00c00c0
def a371 : Nat := 0xc0ac0ac0ac0ac0
def a372 : Nat := 0xc0bc0bc0bc0bc0
def a373 : Nat := 0xc0fc0fc0fc0fc0
def a374 : Nat := 0xc40c40c40c40c4
def a375 : Nat := 0xc41c41c41c41c4
def a376 : Nat := 0xc48c48c48c48c4
def a377 : Nat := 0xc4bc4bc4bc4bc4
def a378 : Nat := 0xc61c61c61c61c6
def a379 : Nat := 0xc6fc6fc6fc6fc6
def a380 : Nat := 0xd00d00d0000000
def a381 : Nat := 0xd00d00d00d00d0
def a382 : Nat := 0xd01d01d01d01d0
def a383 : Nat := 0xd0ad0ad0ad0ad0
def a384 : Nat := 0xd0bd0bd0bd0bd0
def a385 : Nat := 0xd4ad4ad4ad4ad4
def a386 : Nat := 0xd4bd4bd4bd4bd4
def a387 : Nat := 0xd4fd4fd4fd4fd4
def a388 : Nat := 0xd7bd7bd7bd7bd7
def a389 : Nat := 0xd7fd7fd7fd7fd7
def a390 : Nat := 0xd80d80d80d80d8
def a391 : Nat := 0xd81d81d81d81d8
def a392 : Nat := 0xd8fd8fd8fd8fd8
def a393 : Nat := 0xdcbdcbdcbdcbdc
def a394 : Nat := 0xdcfdcfdcfdcfdc
def a395 : Nat := 0xde1de1de1de1de
def a396 : Nat := 0xdefdefdefdefde
def a397 : Nat := 0xdfbdfbdfbdfbdf
def a398 : Nat := 0xdffdffdffdffdf
def a399 : Nat := 0xe00e00e0000000
def a400 : Nat := 0xe00e00e00e00e0
def a401 : Nat := 0xe01e01e01e01e0
def a402 : Nat := 0xe02e02e02e02e0
def a403 : Nat := 0xe08e08e08e08e0
def a404 : Nat := 0xe0be0be0be0be0
def a405 : Nat := 0xe0ee0ee0ee0ee0
def a406 : Nat := 0xe0fe0fe0fe0fe0
def a407 : Nat := 0xe10e10e10e10e1
def a408 : Nat := 0xe40e40e40e40e4
def a409 : Nat := 0xe51e51e51e51e5
def a410 : Nat := 0xe5be5be5be5be5
def a411 : Nat := 0xe70e70e70e70e7
def a412 : Nat := 0xe71e71e71e71e7
def a413 : Nat := 0xe7ee7ee7ee7ee7
def a414 : Nat := 0xe7fe7fe7fe7fe7
def a415 : Nat := 0xea4ea4ea4ea4ea
def a416 : Nat := 0xea5ea5ea5ea5ea
def a417 : Nat := 0xea7ea7ea7ea7ea
def a418 : Nat := 0xeafeafeafeafea
def a419 : Nat := 0xeb5eb5eb5eb5eb
def a420 : Nat := 0xeb7eb7eb7eb7eb
def a421 : Nat := 0xebfebfebfebfeb
def a422 : Nat := 0xef5ef5ef5ef5ef
def a423 : Nat := 0xef7ef7ef7ef7ef
def a424 : Nat := 0xeffeffeffeffef
def a425 : Nat := 0xf00f00f00f00f0
def a426 : Nat := 0xf00f00ffff000f
def a427 : Nat := 0xf01f01f01f01f0
def a428 : Nat := 0xf0bf0bf0bf0bf0
def a429 : Nat := 0xf48f48f48f48f4
def a430 : Nat := 0xf49f49f49f49f4
def a431 : Nat := 0xf4bf4bf4bf4bf4
def a432 : Nat := 0xf4ff4ff4ff4ff4
def a433 : Nat := 0xf51f51f51f51f5
def a434 : Nat := 0xf59f59f59f59f5
def a435 : Nat := 0xf5af5af5af5af5
def a436 : Nat := 0xf5bf5bf5bf5bf5
def a437 : Nat := 0xf5ff5ff5ff5ff5
def a438 : Nat := 0xf79f79f79f79f7
def a439 : Nat := 0xf7bf7bf7bf7bf7
def a440 : Nat := 0xf7ff7ff7ff7ff7
def a441 : Nat := 0xf80f80f80f80f8
def a442 : Nat := 0xf83f83f83f83f8
def a443 : Nat := 0xf8ef8ef8ef8ef8
def a444 : Nat := 0xf8ff8ff8ff8ff8
def a445 : Nat := 0xf91f91f91f91f9
def a446 : Nat := 0xf9ff9ff9ff9ff9
def a447 : Nat := 0xfa5fa5fa5fa5fa
def a448 : Nat := 0xfa7fa7fa7fa7fa
def a449 : Nat := 0xfaffaffaffaffa
def a450 : Nat := 0xfb5fb5fb5fb5fb
def a451 : Nat := 0xfb7fb7fb7fb7fb
def a452 : Nat := 0xfbffbffbffbffb
def a453 : Nat := 0xfc9fc9fc9fc9fc
def a454 : Nat := 0xfcbfcbfcbfcbfc
def a455 : Nat := 0xfcffcffcffcffc
def a456 : Nat := 0xfd9fd9fd9fd9fd
def a457 : Nat := 0xfdbfdbfdbfdbfd
def a458 : Nat := 0xfdffdffdffdffd
def a459 : Nat := 0xfedfedfedfedfe
def a460 : Nat := 0xfeffeffeffeffe
def a461 : Nat := 0xff0ff0ff0ff0ff
def a462 : Nat := 0xff1ff1ff1ff1ff
def a463 : Nat := 0xff3ff3ff3ff3ff
def a464 : Nat := 0xff5ff5ff5ff5ff
def a465 : Nat := 0xff7ff7ff7ff7ff
def a466 : Nat := 0xff9ff9ff9ff9ff
def a467 : Nat := 0xffbffbffbffbff
def a468 : Nat := 0xffdffdffdffdff
def a469 : Nat := 0xffeffeffeffeff
def a470 : Nat := 0xfff00000000000
def a471 : Nat := 0xfff000000000ff
def a472 : Nat := 0xfff000000fff00
def a473 : Nat := 0xfff000000fffff
def a474 : Nat := 0xfff000ffffff00
def a475 : Nat := 0xfff000ffffffff
def a476 : Nat := 0xffffff00000000
def a477 : Nat := 0xffffff000fff00
def a478 : Nat := 0xffffff000fffff
def a479 : Nat := 0xffffffffffff00
def a480 : Nat := 0xffffffffffffff
def a481 : Nat := 0x100100100000000
def a482 : Nat := 0x10010010000000f
def a483 : Nat := 0x100100100100100
def a484 : Nat := 0x10010010ffffff0
def a485 : Nat := 0x10010010fffffff
def a486 : Nat := 0x110110110000000
def a487 : Nat := 0x11011011000000f
def a488 : Nat := 0x110110110110110
def a489 : Nat := 0x120120120000000
def a490 : Nat := 0x12012012000000f
def a491 : Nat := 0x12012012000ffff
def a492 : Nat := 0x12012012ffffff0
def a493 : Nat := 0x12012012fffffff
def a494 : Nat := 0x130130130000000
def a495 : Nat := 0x13013013000000f
def a496 : Nat := 0x140140140140140
def a497 : Nat := 0x14014014ffffff0
def a498 : Nat := 0x14014014fffffff
def a499 : Nat := 0x150150150150150
def a500 : Nat := 0x170170170170170
def a501 : Nat := 0x180180180180180
def a502 : Nat := 0x18018018fffffff
def a503 : Nat := 0x1a01a01a01a01a0
def a504 : Nat := 0x1a01a01afffffff
def a505 : Nat := 0x1f01f01f01f01f0
def a506 : Nat := 0x200200200000000
def a507 : Nat := 0x20020020000fff0
def a508 : Nat := 0x20020020000ffff
def a509 : Nat := 0x200200200200200
def a510 : Nat := 0x20020020fffffff
def a511 : Nat := 0x210210210000000
def a512 : Nat := 0x210210210210210
def a513 : Nat := 0x220220220220220
def a514 : Nat := 0x22022022ffffff0
def a515 : Nat := 0x22022022fffffff
def a516 : Nat := 0x230230230230230
def a517 : Nat := 0x240240240000000
def a518 : Nat := 0x24024024000fff0
def a519 : Nat := 0x24024024000ffff
def a520 : Nat := 0x24024024fffffff
def a521 : Nat := 0x250250250000000
def a522 : Nat := 0x260260260000000
def a523 : Nat := 0x26026026000fff0
def a524 : Nat := 0x26026026fffffff
def a525 : Nat := 0x270270270000000
def a526 : Nat := 0x270270270270270
def a527 : Nat := 0x280280280280280
def a528 : Nat := 0x290290290290290
def a529 : Nat := 0x2e02e02e000fff0
def a530 : Nat := 0x300300300000000
def a531 : Nat := 0x30030030000fff0
def a532 : Nat := 0x300300300300300
def a533 : Nat := 0x30030030fff0000
def a534 : Nat := 0x30030030ffffff0
def a535 : Nat := 0x30030030fffffff
def a536 : Nat := 0x310310310000000
def a537 : Nat := 0x340340340000000
def a538 : Nat := 0x34034034000fff0
def a539 : Nat := 0x34034034fffffff
def a540 : Nat := 0x350350350000000
def a541 : Nat := 0x360360360000000
def a542 : Nat := 0x370370370000000
def a543 : Nat := 0x380380380380380
def a544 : Nat := 0x390390390390390
def a545 : Nat := 0x400400400000000
def a546 : Nat := 0x400400400400400
def a547 : Nat := 0x410410410000000
def a548 : Nat := 0x410410410410410
def a549 : Nat := 0x420420420420420
def a550 : Nat := 0x42042042fffffff
def a551 : Nat := 0x460460460460460
def a552 : Nat := 0x480480480000000
def a553 : Nat := 0x480480480480480
def a554 : Nat := 0x48048048fffffff
def a555 : Nat := 0x490490490000000
def a556 : Nat := 0x4a04a04a0000000
def a557 : Nat := 0x4a04a04a04a04a0
def a558 : Nat := 0x4a04a04afffffff
def a559 : Nat := 0x4b04b04b0000000
def a560 : Nat := 0x500500500000000
def a561 : Nat := 0x50050050000000f
def a562 : Nat := 0x500500500500500
def a563 : Nat := 0x50050050ffffff0
def a564 : Nat := 0x50050050fffffff
def a565 : Nat := 0x510510510000000
def a566 : Nat := 0x520520520000000
def a567 : Nat := 0x580580580000000
def a568 : Nat := 0x580580580580580
def a569 : Nat := 0x58058058fffffff
def a570 : Nat := 0x590590590000000
def a571 : Nat := 0x5a05a05a0000000
def a572 : Nat := 0x5a05a05afffffff
def a573 : Nat := 0x5b05b05b0000000
def a574 : Nat := 0x600600600000000
def a575 : Nat := 0x60060060000000f
def a576 : Nat := 0x60060060000fff0
def a577 : Nat := 0x60060060000ffff
def a578 : Nat := 0x600600600600600
def a579 : Nat := 0x610610610000000
def a580 : Nat := 0x610610610610610
def a581 : Nat := 0x630630630630630
def a582 : Nat := 0x680680680680680
def a583 : Nat := 0x6b06b06b06b06b0
def a584 : Nat := 0x6c06c06c0000000
def a585 : Nat := 0x6f06f06f0000000
def a586 : Nat := 0x700700700000000
def a587 : Nat := 0x71071071fff000f
def a588 : Nat := 0x74074074000fff0
def a589 : Nat := 0x7d07d07d0000000
def a590 : Nat := 0x7e07e07e0000000
def a591 : Nat := 0x7f07f07ffff000f
def a592 : Nat := 0x800800800000000
def a593 : Nat := 0x80080080000000f
def a594 : Nat := 0x80080080000fff0
def a595 : Nat := 0x80080080000ffff
def a596 : Nat := 0x800800800800800
def a597 : Nat := 0x80080080ffffff0
def a598 : Nat := 0x81081081000000f
def a599 : Nat := 0x82082082000000f
def a600 : Nat := 0x82082082fffffff
def a601 : Nat := 0x840840840000000
def a602 : Nat := 0x84084084000000f
def a603 : Nat := 0x84084084000fff0
def a604 : Nat := 0x84084084000ffff
def a605 : Nat := 0x840840840840840
def a606 : Nat := 0x84084084ffffff0
def a607 : Nat := 0x85085085000000f
def a608 : Nat := 0x860860860000000
def a609 : Nat := 0x86086086000000f
def a610 : Nat := 0x86086086000fff0
def a611 : Nat := 0x86086086000ffff
def a612 : Nat := 0x860860860860860
def a613 : Nat := 0x86086086ffffff0
def a614 : Nat := 0x87087087000000f
def a615 : Nat := 0x870870870870870
def a616 : Nat := 0x8e08e08e0000000
def a617 : Nat := 0x8e08e08e000fff0
def a618 : Nat := 0x900900900900900
def a619 : Nat := 0x90090090fffffff
def a620 : Nat := 0x940940940940940
def a621 : Nat := 0x950950950950950
def a622 : Nat := 0x960960960960960
def a623 : Nat := 0x980980980980980
def a624 : Nat := 0x9c09c09c09c09c0
def a625 : Nat := 0x9e09e09e09e09e0
def a626 : Nat := 0xa00a00a00000000
def a627 : Nat := 0xa00a00a0000000f
def a628 : Nat := 0xa00a00a0000fff0
def a629 : Nat := 0xa00a00a0000ffff
def a630 : Nat := 0xa00a00a00a00a00
def a631 : Nat := 0xa00a00a0ffffff0
def a632 : Nat := 0xa10a10a1000000f
def a633 : Nat := 0xa40a40a40000000
def a634 : Nat := 0xa40a40a4000000f
def a635 : Nat := 0xa40a40a4000fff0
def a636 : Nat := 0xa40a40a4fffffff
def a637 : Nat := 0xa50a50a5000fff0
def a638 : Nat := 0xa50a50a50a50a50
def a639 : Nat := 0xa50a50a5fffffff
def a640 : Nat := 0xa60a60a6000000f
def a641 : Nat := 0xa70a70a7000000f
def a642 : Nat := 0xae0ae0ae000fff0
def a643 : Nat := 0xaf0af0af000fff0
def a644 : Nat := 0xaf0af0affff000f
def a645 : Nat := 0xaf0af0affffffff
def a646 : Nat := 0xb00b00b00000000
def a647 : Nat := 0xb00b00b0000000f
def a648 : Nat := 0xb00b00b0000fff0
def a649 : Nat := 0xb00b00b0000ffff
def a650 : Nat := 0xb00b00b00b00b00
def a651 : Nat := 0xb10b10b1000000f
def a652 : Nat := 0xb40b40b4000000f
def a653 : Nat := 0xb50b50b5000000f
def a654 : Nat := 0xb50b50b50b50b50
def a655 : Nat := 0xb60b60b60000000
def a656 : Nat := 0xb70b70b7000000f
def a657 : Nat := 0xb80b80b80b80b80
def a658 : Nat := 0xc00c00c00c00c00
def a659 : Nat := 0xc40c40c40c40c40
def a660 : Nat := 0xd00d00d00d00d00
def a661 : Nat := 0xd80d80d80d80d80
def a662 : Nat := 0xe00e00e00e00e00
def a663 : Nat := 0xe10e10e10e10e10
def a664 : Nat := 0xe40e40e40e40e40
def a665 : Nat := 0xe70e70e70e70e70
def a666 : Nat := 0xf00f00f00000000
def a667 : Nat := 0xf00f00f0000fff0
def a668 : Nat := 0xf00f00f00f00f00
def a669 : Nat := 0xf40f40f4000fff0
def a670 : Nat := 0xf50f50f50000000
def a671 : Nat := 0xf50f50f5000fff0
def a672 : Nat := 0xf50f50f5fff000f
def a673 : Nat := 0xf50f50f5fffffff
def a674 : Nat := 0xf80f80f80f80f80
def a675 : Nat := 0xff0ff0ff000fff0
def a676 : Nat := 0xff0ff0ff0ff0ff0
def a677 : Nat := 0xff0ff0fffff000f
def a678 : Nat := 0xff0ff0fffffffff
def a679 : Nat := 0xfff000000000000
def a680 : Nat := 0xfff000000000fff
def a681 : Nat := 0xfff000000fff000
def a682 : Nat := 0xfff000000ffffff
def a683 : Nat := 0xfff000fff000000
def a684 : Nat := 0xfff000fff000fff
def a685 : Nat := 0xfff000fffffffff
def a686 : Nat := 0xffffff000000fff
def a687 : Nat := 0xffffff000ffffff
def a688 : Nat := 0xfffffffff000fff
def a689 : Nat := 0xfffffffffffffff
def a690 : Nat := 0x1001001000000000
def a691 : Nat := 0x100100100000000f
def a692 : Nat := 0x1001001001001001
def a693 : Nat := 0x101101101000000f
def a694 : Nat := 0x1011011011011011
def a695 : Nat := 0x102102102000000f
def a696 : Nat := 0x1021021021021021
def a697 : Nat := 0x102102102fffffff
def a698 : Nat := 0x1031031031031031
def a699 : Nat := 0x1041041041041041
def a700 : Nat := 0x1051051051051051
def a701 : Nat := 0x1061061061061061
def a702 : Nat := 0x1071071071071071
def a703 : Nat := 0x1081081080000000
def a704 : Nat := 0x108108108000000f
def a705 : Nat := 0x1081081081081081
def a706 : Nat := 0x10a10a10a0000000
def a707 : Nat := 0x10a10a10a000000f
def a708 : Nat := 0x10a10a10a10a10a1
def a709 : Nat := 0x10a10a10affffff0
def a710 : Nat := 0x10b10b10b000000f
def a711 : Nat := 0x10b10b10b10b10b1
def a712 : Nat := 0x10e10e10e0000000
def a713 : Nat := 0x1101101101101101
def a714 : Nat := 0x110110110fffffff
def a715 : Nat := 0x1151151151151151
def a716 : Nat := 0x1181181181181181
def a717 : Nat := 0x11f11f11f11f11f1
def a718 : Nat := 0x1201201201201201
def a719 : Nat := 0x1211211211211211
def a720 : Nat := 0x1231231231231231
def a721 : Nat := 0x1271271271271271
def a722 : Nat := 0x1281281281281281
def a723 : Nat := 0x12b12b12b12b12b1
def a724 : Nat := 0x1391391391391391
def a725 : Nat := 0x13f13f13f13f13f1
def a726 : Nat := 0x1401401400000000
def a727 : Nat := 0x140140140000000f
def a728 : Nat := 0x1401401401401401
def a729 : Nat := 0x1421421421421421
def a730 : Nat := 0x1481481480000000
def a731 : Nat := 0x148148148000000f
def a732 : Nat := 0x1481481481481481
def a733 : Nat := 0x148148148fffffff
def a734 : Nat := 0x14a14a14a0000000
def a735 : Nat := 0x14a14a14a000000f
def a736 : Nat := 0x14a14a14a14a14a1
def a737 : Nat := 0x14b14b14b000000f
def a738 : Nat := 0x1501501500000000
def a739 : Nat := 0x150150150000000f
def a740 : Nat := 0x150150150ffffff0
def a741 : Nat := 0x151151151000000f
def a742 : Nat := 0x158158158000000f
def a743 : Nat := 0x158158158ffffff0
def a744 : Nat := 0x158158158fffffff
def a745 : Nat := 0x159159159000000f
def a746 : Nat := 0x15a15a15a0000000
def a747 : Nat := 0x15a15a15a000000f
def a748 : Nat := 0x15b15b15b000000f
def a749 : Nat := 0x1601601601601601
def a750 : Nat := 0x1611611611611611
def a751 : Nat := 0x1631631631631631
def a752 : Nat := 0x1681681681681681
def a753 : Nat := 0x16b16b16b16b16b1
def a754 : Nat := 0x1701701700000000
def a755 : Nat := 0x1801801800000000
def a756 : Nat := 0x180180180000000f
def a757 : Nat := 0x180180180000ffff
def a758 : Nat := 0x1801801801801801
def a759 : Nat := 0x181181181000000f
def a760 : Nat := 0x181181181fff000f
def a761 : Nat := 0x184184184000ffff
def a762 : Nat := 0x1861861861861861
def a763 : Nat := 0x18e18e18e000000f
def a764 : Nat := 0x18f18f18f000000f
def a765 : Nat := 0x18f18f18ffff000f
def a766 : Nat := 0x1901901901901901
def a767 : Nat := 0x1981981981981981
def a768 : Nat := 0x19e19e19e19e19e1
def a769 : Nat := 0x1a01a01a0000ffff
def a770 : Nat := 0x1a01a01a01a01a01
def a771 : Nat := 0x1a41a41a4000ffff
def a772 : Nat := 0x1a51a51a5000ffff
def a773 : Nat := 0x1a51a51a51a51a51
def a774 : Nat := 0x1a51a51a5fff0000
def a775 : Nat := 0x1a71a71a71a71a71
def a776 : Nat := 0x1af1af1af000ffff
def a777 : Nat := 0x1af1af1affff0000
def a778 : Nat := 0x1af1af1afffffff0
def a779 : Nat := 0x1b01b01b01b01b01
def a780 : Nat := 0x1b51b51b51b51b51
def a781 : Nat := 0x1b81b81b81b81b81
def a782 : Nat := 0x1bf1bf1bf1bf1bf1
def a783 : Nat := 0x1c41c41c41c41c41
def a784 : Nat := 0x1c61c61c61c61c61
def a785 : Nat := 0x1d01d01d01d01d01
def a786 : Nat := 0x1d81d81d81d81d81
def a787 : Nat := 0x1de1de1de1de1de1
def a788 : Nat := 0x1e01e01e01e01e01
def a789 : Nat := 0x1e51e51e51e51e51
def a790 : Nat := 0x1e71e71e71e71e71
def a791 : Nat := 0x1f01f01f0000000f
def a792 : Nat := 0x1f01f01f01f01f01
def a793 : Nat := 0x1f11f11f1000000f
def a794 : Nat := 0x1f11f11f1fff000f
def a795 : Nat := 0x1f51f51f5000ffff
def a796 : Nat := 0x1f51f51f51f51f51
def a797 : Nat := 0x1f51f51f5fff0000
def a798 : Nat := 0x1f51f51f5fff000f
def a799 : Nat := 0x1f51f51f5ffffff0
def a800 : Nat := 0x1f91f91f91f91f91
def a801 : Nat := 0x1ff1ff1ff000000f
def a802 : Nat := 0x1ff1ff1ff1ff1ff1
def a803 : Nat := 0x1ff1ff1fffff0000
def a804 : Nat := 0x1ff1ff1fffff000f
def a805 : Nat := 0x2002002000000000
def a806 : Nat := 0x200200200000000f
def a807 : Nat := 0x200200200000fff0
def a808 : Nat := 0x200200200000ffff
def a809 : Nat := 0x2002002002002002
def a810 : Nat := 0x200200200fff0000
def a811 : Nat := 0x200200200fff000f
def a812 : Nat := 0x200200200ffffff0
def a813 : Nat := 0x200200200fffffff
def a814 : Nat := 0x2012012012012012
def a815 : Nat := 0x201201201fff0000
def a816 : Nat := 0x202202202000ffff
def a817 : Nat := 0x2022022022022022
def a818 : Nat := 0x2042042040000000
def a819 : Nat := 0x204204204000fff0
def a820 : Nat := 0x2042042042042042
def a821 : Nat := 0x204204204ffffff0
def a822 : Nat := 0x2052052052052052
def a823 : Nat := 0x205205205ffffff0
def a824 : Nat := 0x2082082082082082
def a825 : Nat := 0x20c20c20c000000f
def a826 : Nat := 0x2102102100000000
def a827 : Nat := 0x210210210000000f
def a828 : Nat := 0x210210210000fff0
def a829 : Nat := 0x210210210000ffff
def a830 : Nat := 0x2102102102102102
def a831 : Nat := 0x210210210fff000f
def a832 : Nat := 0x210210210fffffff
def a833 : Nat := 0x2112112110000000
def a834 : Nat := 0x211211211fff0000
def a835 : Nat := 0x211211211fff000f
def a836 : Nat := 0x212212212000ffff
def a837 : Nat := 0x214214214000000f
def a838 : Nat := 0x21e21e21e0000000
def a839 : Nat := 0x21f21f21f0000000
def a840 : Nat := 0x21f21f21ffff000f
def a841 : Nat := 0x2202202202202202
def a842 : Nat := 0x220220220ffffff0
def a843 : Nat := 0x2212212212212212
def a844 : Nat := 0x230230230000000f
def a845 : Nat := 0x230230230fff000f
def a846 : Nat := 0x231231231ffffff0
def a847 : Nat := 0x234234234000fff0
def a848 : Nat := 0x234234234fffffff
def a849 : Nat := 0x235235235ffffff0
def a850 : Nat := 0x2402402402402402
def a851 : Nat := 0x2412412412412412
def a852 : Nat := 0x2422422422422422
def a853 : Nat := 0x2472472472472472
def a854 : Nat := 0x2482482482482482
def a855 : Nat := 0x2582582582582582
def a856 : Nat := 0x2602602602602602
def a857 : Nat := 0x2702702700000000
def a858 : Nat := 0x270270270000000f
def a859 : Nat := 0x2712712710000000
def a860 : Nat := 0x271271271fff000f
def a861 : Nat := 0x27f27f27f0000000
def a862 : Nat := 0x27f27f27ffff000f
def a863 : Nat := 0x280280280000fff0
def a864 : Nat := 0x280280280fff000f
def a865 : Nat := 0x280280280fffffff
def a866 : Nat := 0x281281281fffffff
def a867 : Nat := 0x284284284000fff0
def a868 : Nat := 0x285285285fffffff
def a869 : Nat := 0x290290290000000f
def a870 : Nat := 0x290290290fff000f
def a871 : Nat := 0x2b12b12b1fffffff
def a872 : Nat := 0x2bf2bf2bf000fff0
def a873 : Nat := 0x2e02e02e02e02e02
def a874 : Nat := 0x2f52f52f5000fff0
def a875 : Nat := 0x2f52f52f5fff000f
def a876 : Nat := 0x2f52f52f5fffffff
def a877 : Nat := 0x2ff2ff2ff000fff0
def a878 : Nat := 0x2ff2ff2fffff000f
def a879 : Nat := 0x2ff2ff2fffffffff
def a880 : Nat := 0x300300300000ffff
def a881 : Nat := 0x3003003003003003
def a882 : Nat := 0x3013013013013013
def a883 : Nat := 0x3403403403403403
def a884 : Nat := 0x3473473473473473
def a885 : Nat := 0x3583583583583583
def a886 : Nat := 0x35f35f35f35f35f3
def a887 : Nat := 0x3603603603603603
def a888 : Nat := 0x3613613613613613
def a889 : Nat := 0x3673673673673673
def a890 : Nat := 0x3793793793793793
def a891 : Nat := 0x37f37f37f37f37f3
def a892 : Nat := 0x380380380000000f
def a893 : Nat := 0x390390390000000f
def a894 : Nat := 0x391391391000000f
def a895 : Nat := 0x391391391fff0000
def a896 : Nat := 0x39f39f39f0000000
def a897 : Nat := 0x39f39f39f000000f
def a898 : Nat := 0x39f39f39ffff0000
def a899 : Nat := 0x3b53b53b5000ffff
def a900 : Nat := 0x3bf3bf3bf000ffff
def a901 : Nat := 0x3bf3bf3bffff0000
def a902 : Nat := 0x3bf3bf3bfffffff0
def a903 : Nat := 0x3bf3bf3bffffffff
def a904 : Nat := 0x3f13f13f1fff0000
def a905 : Nat := 0x3f83f83f83f83f83
def a906 : Nat := 0x3ff3ff3ff3ff3ff3
def a907 : Nat := 0x3ff3ff3fffff0000
def a908 : Nat := 0x3ff3ff3fffff000f
def a909 : Nat := 0x4004004000000000
def a910 : Nat := 0x400400400000000f
def a911 : Nat := 0x400400400000fff0
def a912 : Nat := 0x400400400000ffff
def a913 : Nat := 0x4004004004004004
def a914 : Nat := 0x400400400fff0000
def a915 : Nat := 0x400400400fff000f
def a916 : Nat := 0x400400400ffffff0
def a917 : Nat := 0x4014014014014014
def a918 : Nat := 0x401401401fff0000
def a919 : Nat := 0x4024024020000000
def a920 : Nat := 0x402402402000000f
def a921 : Nat := 0x402402402000fff0
def a922 : Nat := 0x402402402000ffff
def a923 : Nat := 0x4024024024024024
def a924 : Nat := 0x402402402fffffff
def a925 : Nat := 0x4034034030000000
def a926 : Nat := 0x4034034034034034
def a927 : Nat := 0x403403403fff0000
def a928 : Nat := 0x403403403fff000f
def a929 : Nat := 0x404404404ffffff0
def a930 : Nat := 0x4064064060000000
def a931 : Nat := 0x406406406000000f
def a932 : Nat := 0x406406406000ffff
def a933 : Nat := 0x406406406ffffff0
def a934 : Nat := 0x4074074074074074
def a935 : Nat := 0x407407407ffffff0
def a936 : Nat := 0x4084084084084084
def a937 : Nat := 0x40a40a40a0000000
def a938 : Nat := 0x40a40a40a40a40a4
def a939 : Nat := 0x40b40b40b40b40b4
def a940 : Nat := 0x40e40e40e0000000
def a941 : Nat := 0x40e40e40e000000f
def a942 : Nat := 0x40f40f40f0000000
def a943 : Nat := 0x40f40f40f40f40f4
def a944 : Nat := 0x40f40f40ffff000f
def a945 : Nat := 0x4104104100000000
def a946 : Nat := 0x4124124120000000
def a947 : Nat := 0x4184184184184184
def a948 : Nat := 0x41a41a41a41a41a4
def a949 : Nat := 0x4204204200000000
def a950 : Nat := 0x420420420000fff0
def a951 : Nat := 0x4204204204204204
def a952 : Nat := 0x4214214214214214
def a953 : Nat := 0x421421421ffffff0
def a954 : Nat := 0x422422422000000f
def a955 : Nat := 0x4234234234234234
def a956 : Nat := 0x427427427ffffff0
def a957 : Nat := 0x4284284284284284
def a958 : Nat := 0x4404404404404404
def a959 : Nat := 0x460460460000000f
def a960 : Nat := 0x4624624624624624
def a961 : Nat := 0x4684684684684684
def a962 : Nat := 0x46a46a46a46a46a4
def a963 : Nat := 0x4724724720000000
def a964 : Nat := 0x4734734730000000
def a965 : Nat := 0x473473473fff000f
def a966 : Nat := 0x47f47f47f0000000
def a967 : Nat := 0x47f47f47ffff000f
def a968 : Nat := 0x4804804800000000
def a969 : Nat := 0x480480480000fff0
def a970 : Nat := 0x480480480fffffff
def a971 : Nat := 0x481481481fffffff
def a972 : Nat := 0x482482482000000f
def a973 : Nat := 0x487487487fffffff
def a974 : Nat := 0x4a04a04a0000fff0
def a975 : Nat := 0x4a14a14a1fffffff
def a976 : Nat := 0x4a74a74a70000000
def a977 : Nat := 0x4af4af4af000fff0
def a978 : Nat := 0x4af4af4affff000f
def a979 : Nat := 0x4ea4ea4ea4ea4ea4
def a980 : Nat := 0x4f74f74f7000fff0
def a981 : Nat := 0x4ff4ff4ff000fff0
def a982 : Nat := 0x4ff4ff4fffff000f
def a983 : Nat := 0x500500500000ffff
def a984 : Nat := 0x5005005005005005
def a985 : Nat := 0x5025025025025025
def a986 : Nat := 0x5035035035035035
def a987 : Nat := 0x5085085085085085
def a988 : Nat := 0x50a50a50a50a50a5
def a989 : Nat := 0x50b50b50b50b50b5
def a990 : Nat := 0x50f50f50f50f50f5
def a991 : Nat := 0x51a51a51a51a51a5
def a992 : Nat := 0x51f51f51f51f51f5
def a993 : Nat := 0x5205205205205205
def a994 : Nat := 0x5235235235235235
def a995 : Nat := 0x5285285285285285
def a996 : Nat := 0x52f52f52f52f52f5
def a997 : Nat := 0x53b53b53b53b53b5
def a998 : Nat := 0x580580580000000f
def a999 : Nat := 0x582582582000000f
def a1000 : Nat := 0x5835835830000000
def a1001 : Nat := 0x583583583000000f
def a1002 : Nat := 0x583583583fff0000
def a1003 : Nat := 0x58f58f58f000000f
def a1004 : Nat := 0x58f58f58ffff0000
def a1005 : Nat := 0x5a75a75a7000fff0
def a1006 : Nat := 0x5a75a75a7000ffff
def a1007 : Nat := 0x5ea5ea5ea5ea5ea5
def a1008 : Nat := 0x5eb5eb5eb5eb5eb5
def a1009 : Nat := 0x5ef5ef5ef5ef5ef5
def a1010 : Nat := 0x5f35f35f30000000
def a1011 : Nat := 0x5f35f35f3000000f
def a1012 : Nat := 0x5f35f35f3fff0000
def a1013 : Nat := 0x5f35f35f3fff000f
def a1014 : Nat := 0x5f75f75f7000ffff
def a1015 : Nat := 0x5f75f75f7fff0000
def a1016 : Nat := 0x5f75f75f7ffffff0
def a1017 : Nat := 0x5f75f75f7fffffff
def a1018 : Nat := 0x5fa5fa5fa5fa5fa5
def a1019 : Nat := 0x5fb5fb5fb5fb5fb5
def a1020 : Nat := 0x5ff5ff5ff5ff5ff5
def a1021 : Nat := 0x5ff5ff5fffff0000
def a1022 : Nat := 0x5ff5ff5fffff000f
def a1023 : Nat := 0x600600600000fff0
def a1024 : Nat := 0x6006006006006006
def a1025 : Nat := 0x600600600fff0000
def a1026 : Nat := 0x600600600ffffff0
def a1027 : Nat := 0x600600600fffffff
def a1028 : Nat := 0x601601601fff0000
def a1029 : Nat := 0x602602602000ffff
def a1030 : Nat := 0x6026026026026026
def a1031 : Nat := 0x602602602fff0000
def a1032 : Nat := 0x602602602fff000f
def a1033 : Nat := 0x602602602ffffff0
def a1034 : Nat := 0x6036036036036036
def a1035 : Nat := 0x603603603fff0000
def a1036 : Nat := 0x603603603fff000f
def a1037 : Nat := 0x606606606000fff0
def a1038 : Nat := 0x607607607ffffff0
def a1039 : Nat := 0x6086086086086086
def a1040 : Nat := 0x60a60a60a60a60a6
def a1041 : Nat := 0x60b60b60b60b60b6
def a1042 : Nat := 0x610610610000ffff
def a1043 : Nat := 0x610610610fffffff
def a1044 : Nat := 0x611611611fff0000
def a1045 : Nat := 0x613613613fff0000
def a1046 : Nat := 0x61f61f61f0000000
def a1047 : Nat := 0x61f61f61ffff000f
def a1048 : Nat := 0x624624624000fff0
def a1049 : Nat := 0x624624624ffffff0
def a1050 : Nat := 0x630630630000fff0
def a1051 : Nat := 0x631631631ffffff0
def a1052 : Nat := 0x636636636000fff0
def a1053 : Nat := 0x636636636ffffff0
def a1054 : Nat := 0x637637637ffffff0
def a1055 : Nat := 0x6406406406406406
def a1056 : Nat := 0x6606606606606606
def a1057 : Nat := 0x6636636636636636
def a1058 : Nat := 0x6686686686686686
def a1059 : Nat := 0x66b66b66b66b66b6
def a1060 : Nat := 0x6736736730000000
def a1061 : Nat := 0x673673673fff000f
def a1062 : Nat := 0x67f67f67f0000000
def a1063 : Nat := 0x67f67f67ffff000f
def a1064 : Nat := 0x680680680000fff0
def a1065 : Nat := 0x681681681fffffff
def a1066 : Nat := 0x684684684000fff0
def a1067 : Nat := 0x686686686000fff0
def a1068 : Nat := 0x686686686fffffff
def a1069 : Nat := 0x687687687fffffff
def a1070 : Nat := 0x6a46a46a4000fff0
def a1071 : Nat := 0x6b06b06b0000fff0
def a1072 : Nat := 0x6b06b06b0fffffff
def a1073 : Nat := 0x6b16b16b1fffffff
def a1074 : Nat := 0x6b66b66b6000fff0
def a1075 : Nat := 0x6b76b76b7fffffff
def a1076 : Nat := 0x6ff6ff6fffff000f
def a1077 : Nat := 0x7007007007007007
def a1078 : Nat := 0x7027027027027027
def a1079 : Nat := 0x7037037037037037
def a1080 : Nat := 0x7087087087087087
def a1081 : Nat := 0x70a70a70a70a70a7
def a1082 : Nat := 0x70b70b70b70b70b7
def a1083 : Nat := 0x7407407407407407
def a1084 : Nat := 0x7427427427427427
def a1085 : Nat := 0x7487487487487487
def a1086 : Nat := 0x74a74a74a74a74a7
def a1087 : Nat := 0x74f74f74f74f74f7
def a1088 : Nat := 0x75a75a75a75a75a7
def a1089 : Nat := 0x75f75f75f75f75f7
def a1090 : Nat := 0x7607607607607607
def a1091 : Nat := 0x7637637637637637
def a1092 : Nat := 0x7687687687687687
def a1093 : Nat := 0x76b76b76b76b76b7
def a1094 : Nat := 0x77f77f77f77f77f7
def a1095 : Nat := 0x793793793000000f
def a1096 : Nat := 0x793793793fff000f
def a1097 : Nat := 0x79f79f79f000000f
def a1098 : Nat := 0x79f79f79ffff0000
def a1099 : Nat := 0x79f79f79ffff000f
def a1100 : Nat := 0x7bf7bf7bf000ffff
def a1101 : Nat := 0x7ea7ea7ea7ea7ea7
def a1102 : Nat := 0x7eb7eb7eb7eb7eb7
def a1103 : Nat := 0x7ef7ef7ef7ef7ef7
def a1104 : Nat := 0x7f37f37f3000000f
def a1105 : Nat := 0x7f37f37f3fff0000
def a1106 : Nat := 0x7f37f37f3fff000f
def a1107 : Nat := 0x7f77f77f7000000f
def a1108 : Nat := 0x7f77f77f7000ffff
def a1109 : Nat := 0x7f77f77f7fffffff
def a1110 : Nat := 0x7fa7fa7fa7fa7fa7
def a1111 : Nat := 0x7fb7fb7fb7fb7fb7
def a1112 : Nat := 0x7ff7ff7ff000000f
def a1113 : Nat := 0x7ff7ff7ff000ffff
def a1114 : Nat := 0x7ff7ff7ff7ff7ff7
def a1115 : Nat := 0x7ff7ff7fffff0000
def a1116 : Nat := 0x7ff7ff7fffff000f
def a1117 : Nat := 0x7ff7ff7fffffffff
def a1118 : Nat := 0x800800800000fff0
def a1119 : Nat := 0x8008008008008008
def a1120 : Nat := 0x800800800fff0000
def a1121 : Nat := 0x800800800ffffff0
def a1122 : Nat := 0x8018018018018018
def a1123 : Nat := 0x801801801fff0000
def a1124 : Nat := 0x8048048048048048
def a1125 : Nat := 0x8058058058058058
def a1126 : Nat := 0x8088088080000000
def a1127 : Nat := 0x808808808ffffff0
def a1128 : Nat := 0x80c80c80c0000000
def a1129 : Nat := 0x80c80c80c000fff0
def a1130 : Nat := 0x80c80c80c000ffff
def a1131 : Nat := 0x80c80c80cffffff0
def a1132 : Nat := 0x80d80d80dffffff0
def a1133 : Nat := 0x8108108108108108
def a1134 : Nat := 0x8148148148148148
def a1135 : Nat := 0x8158158158158158
def a1136 : Nat := 0x8408408400000000
def a1137 : Nat := 0x840840840ffffff0
def a1138 : Nat := 0x8488488480000000
def a1139 : Nat := 0x84a84a84a0000000
def a1140 : Nat := 0x84c84c84c0000000
def a1141 : Nat := 0x8588588580000000
def a1142 : Nat := 0x8608608600000000
def a1143 : Nat := 0x860860860000fff0
def a1144 : Nat := 0x860860860000ffff
def a1145 : Nat := 0x861861861ffffff0
def a1146 : Nat := 0x8688688680000000
def a1147 : Nat := 0x86c86c86c000fff0
def a1148 : Nat := 0x86d86d86dffffff0
def a1149 : Nat := 0x86e86e86e000fff0
def a1150 : Nat := 0x8708708700000000
def a1151 : Nat := 0x870870870000fff0
def a1152 : Nat := 0x87c87c87c000fff0
def a1153 : Nat := 0x8808808808808808
def a1154 : Nat := 0x8848848848848848
def a1155 : Nat := 0x8858858858858858
def a1156 : Nat := 0x8868868868868868
def a1157 : Nat := 0x8908908908908908
def a1158 : Nat := 0x8948948948948948
def a1159 : Nat := 0x8978978978978978
def a1160 : Nat := 0x8988988988988988
def a1161 : Nat := 0x89c89c89c89c89c8
def a1162 : Nat := 0x8a08a08a08a08a08
def a1163 : Nat := 0x8a48a48a48a48a48
def a1164 : Nat := 0x8a58a58a58a58a58
def a1165 : Nat := 0x8b08b08b08b08b08
def a1166 : Nat := 0x8b58b58b58b58b58
def a1167 : Nat := 0x8c48c48c48c48c48
def a1168 : Nat := 0x8e08e08e08e08e08
def a1169 : Nat := 0x8f48f48f48f48f48
def a1170 : Nat := 0x9009009000000000
def a1171 : Nat := 0x900900900000000f
def a1172 : Nat := 0x900900900000fff0
def a1173 : Nat := 0x9009009009009009
def a1174 : Nat := 0x901901901fff000f
def a1175 : Nat := 0x9049049049049049
def a1176 : Nat := 0x9059059059059059
def a1177 : Nat := 0x9089089080000000
def a1178 : Nat := 0x90a90a90a0000000
def a1179 : Nat := 0x90a90a90a000000f
def a1180 : Nat := 0x90c90c90c0000000
def a1181 : Nat := 0x9159159159159159
def a1182 : Nat := 0x9409409400000000
def a1183 : Nat := 0x9489489480000000
def a1184 : Nat := 0x9499499490000000
def a1185 : Nat := 0x94e94e94e0000000
def a1186 : Nat := 0x94f94f94f0000000
def a1187 : Nat := 0x94f94f94ffff000f
def a1188 : Nat := 0x9509509500000000
def a1189 : Nat := 0x950950950000000f
def a1190 : Nat := 0x9609609600000000
def a1191 : Nat := 0x9789789780000000
def a1192 : Nat := 0x9799799790000000
def a1193 : Nat := 0x979979979fff000f
def a1194 : Nat := 0x97f97f97f0000000
def a1195 : Nat := 0x97f97f97ffff000f
def a1196 : Nat := 0x980980980000000f
def a1197 : Nat := 0x980980980000fff0
def a1198 : Nat := 0x980980980000ffff
def a1199 : Nat := 0x981981981fffffff
def a1200 : Nat := 0x988988988000000f
def a1201 : Nat := 0x98c98c98c000fff0
def a1202 : Nat := 0x98c98c98c000ffff
def a1203 : Nat := 0x98d98d98dfffffff
def a1204 : Nat := 0x9949949949949949
def a1205 : Nat := 0x9979979979979979
def a1206 : Nat := 0x99c99c99c99c99c9
def a1207 : Nat := 0x99f99f99f99f99f9
def a1208 : Nat := 0x9a09a09a09a09a09
def a1209 : Nat := 0x9a59a59a59a59a59
def a1210 : Nat := 0x9b59b59b59b59b59
def a1211 : Nat := 0x9b79b79b79b79b79
def a1212 : Nat := 0x9bd9bd9bd9bd9bd9
def a1213 : Nat := 0x9bf9bf9bf9bf9bf9
def a1214 : Nat := 0x9c09c09c0000000f
def a1215 : Nat := 0x9c89c89c8000000f
def a1216 : Nat := 0x9c99c99c9fff0000
def a1217 : Nat := 0x9cb9cb9cb0000000
def a1218 : Nat := 0x9cf9cf9cf0000000
def a1219 : Nat := 0x9cf9cf9cf000000f
def a1220 : Nat := 0x9cf9cf9cffff0000
def a1221 : Nat := 0x9cf9cf9cffff000f
def a1222 : Nat := 0x9e09e09e0000fff0
def a1223 : Nat := 0x9e19e19e1fffffff
def a1224 : Nat := 0x9ec9ec9ec000fff0
def a1225 : Nat := 0x9ed9ed9ed000fff0
def a1226 : Nat := 0x9ed9ed9ed000ffff
def a1227 : Nat := 0x9ed9ed9edfff0000
def a1228 : Nat := 0x9ed9ed9edfffffff
def a1229 : Nat := 0x9ef9ef9ef000fff0
def a1230 : Nat := 0x9ef9ef9ef000ffff
def a1231 : Nat := 0x9ef9ef9effff0000
def a1232 : Nat := 0x9ef9ef9efffffff0
def a1233 : Nat := 0x9f49f49f49f49f49
def a1234 : Nat := 0x9f59f59f59f59f59
def a1235 : Nat := 0x9f79f79f79f79f79
def a1236 : Nat := 0x9f99f99f9000000f
def a1237 : Nat := 0x9f99f99f9fff0000
def a1238 : Nat := 0x9f99f99f9fff000f
def a1239 : Nat := 0x9fc9fc9fc9fc9fc9
def a1240 : Nat := 0x9fd9fd9fd000fff0
def a1241 : Nat := 0x9fd9fd9fd000ffff
def a1242 : Nat := 0x9fd9fd9fd9fd9fd9
def a1243 : Nat := 0x9fd9fd9fdfff0000
def a1244 : Nat := 0x9fd9fd9fdfff000f
def a1245 : Nat := 0x9fd9fd9fdffffff0
def a1246 : Nat := 0x9ff9ff9ff0000000
def a1247 : Nat := 0x9ff9ff9ff000fff0
def a1248 : Nat := 0x9ff9ff9ff000ffff
def a1249 : Nat := 0x9ff9ff9ff9ff9ff9
def a1250 : Nat := 0x9ff9ff9fffff0000
def a1251 : Nat := 0x9ff9ff9fffff000f
def a1252 : Nat := 0x9ff9ff9ffffffff0
def a1253 : Nat := 0xa00a00a00000fff0
def a1254 : Nat := 0xa00a00a00a00a00a
def a1255 : Nat := 0xa00a00a00fff0000
def a1256 : Nat := 0xa00a00a00ffffff0
def a1257 : Nat := 0xa00a00a00fffffff
def a1258 : Nat := 0xa01a01a01a01a01a
def a1259 : Nat := 0xa01a01a01fff0000
def a1260 : Nat := 0xa04a04a04a04a04a
def a1261 : Nat := 0xa05a05a05a05a05a
def a1262 : Nat := 0xa08a08a08000000f
def a1263 : Nat := 0xa08a08a08000ffff
def a1264 : Nat := 0xa08a08a08fff0000
def a1265 : Nat := 0xa08a08a08ffffff0
def a1266 : Nat := 0xa09a09a09fff0000
def a1267 : Nat := 0xa0ca0ca0cffffff0
def a1268 : Nat := 0xa0da0da0dffffff0
def a1269 : Nat := 0xa10a10a10a10a10a
def a1270 : Nat := 0xa14a14a14a14a14a
def a1271 : Nat := 0xa15a15a15a15a15a
def a1272 : Nat := 0xa40a40a40a40a40a
def a1273 : Nat := 0xa48a48a48ffffff0
def a1274 : Nat := 0xa50a50a50fff0000
def a1275 : Nat := 0xa51a51a51fff0000
def a1276 : Nat := 0xa58a58a58fff000f
def a1277 : Nat := 0xa59a59a59fff0000
def a1278 : Nat := 0xa71a71a71ffffff0
def a1279 : Nat := 0xa7da7da7dffffff0
def a1280 : Nat := 0xa84a84a84a84a84a
def a1281 : Nat := 0xa90a90a90a90a90a
def a1282 : Nat := 0xac0ac0ac0ac0ac0a
def a1283 : Nat := 0xad0ad0ad0ad0ad0a
def a1284 : Nat := 0xad4ad4ad4ad4ad4a
def a1285 : Nat := 0xaf5af5af5af5af5a
def a1286 : Nat := 0xb00b00b00b00b00b
def a1287 : Nat := 0xb00b00b00fff0000
def a1288 : Nat := 0xb00b00b00fff000f
def a1289 : Nat := 0xb00b00b00ffffff0
def a1290 : Nat := 0xb01b01b01fff000f
def a1291 : Nat := 0xb04b04b04b04b04b
def a1292 : Nat := 0xb05b05b05b05b05b
def a1293 : Nat := 0xb08b08b08fff000f
def a1294 : Nat := 0xb10b10b10b10b10b
def a1295 : Nat := 0xb14b14b14b14b14b
def a1296 : Nat := 0xb15b15b15b15b15b
def a1297 : Nat := 0xb50b50b50000fff0
def a1298 : Nat := 0xb51b51b51fff000f
def a1299 : Nat := 0xb58b58b580000000
def a1300 : Nat := 0xb59b59b590000000
def a1301 : Nat := 0xb5fb5fb5f0000000
def a1302 : Nat := 0xb5fb5fb5ffff000f
def a1303 : Nat := 0xb79b79b790000000
def a1304 : Nat := 0xb79b79b79fff000f
def a1305 : Nat := 0xb7fb7fb7f0000000
def a1306 : Nat := 0xb7fb7fb7ffff000f
def a1307 : Nat := 0xb80b80b80000fff0
def a1308 : Nat := 0xb81b81b81fffffff
def a1309 : Nat := 0xb8db8db8dfffffff
def a1310 : Nat := 0xb9cb9cb9cb9cb9cb
def a1311 : Nat := 0xbc0bc0bc0bc0bc0b
def a1312 : Nat := 0xbc4bc4bc4bc4bc4b
def a1313 : Nat := 0xbd0bd0bd0bd0bd0b
def a1314 : Nat := 0xbd4bd4bd4bd4bd4b
def a1315 : Nat := 0xbd7bd7bd7bd7bd7b
def a1316 : Nat := 0xbd9bd9bd9000000f
def a1317 : Nat := 0xbd9bd9bd9fff0000
def a1318 : Nat := 0xbd9bd9bd9fff000f
def a1319 : Nat := 0xbdcbdcbdcbdcbdcb
def a1320 : Nat := 0xbdfbdfbdf0000000
def a1321 : Nat := 0xbdfbdfbdf000000f
def a1322 : Nat := 0xbdfbdfbdfbdfbdfb
def a1323 : Nat := 0xbdfbdfbdffff0000
def a1324 : Nat := 0xbdfbdfbdffff000f
def a1325 : Nat := 0xbe0be0be0be0be0b
def a1326 : Nat := 0xbe5be5be5be5be5b
def a1327 : Nat := 0xbf0bf0bf0bf0bf0b
def a1328 : Nat := 0xbf1bf1bf1fffffff
def a1329 : Nat := 0xbf4bf4bf4bf4bf4b
def a1330 : Nat := 0xbf5bf5bf5bf5bf5b
def a1331 : Nat := 0xbf7bf7bf7bf7bf7b
def a1332 : Nat := 0xbf9bf9bf9000000f
def a1333 : Nat := 0xbf9bf9bf9fff0000
def a1334 : Nat := 0xbf9bf9bf9fff000f
def a1335 : Nat := 0xbfcbfcbfcbfcbfcb
def a1336 : Nat := 0xbfdbfdbfd0000000
def a1337 : Nat := 0xbfdbfdbfd000fff0
def a1338 : Nat := 0xbfdbfdbfd000ffff
def a1339 : Nat := 0xbfdbfdbfdbfdbfdb
def a1340 : Nat := 0xbfdbfdbfdfff0000
def a1341 : Nat := 0xbfdbfdbfdfff000f
def a1342 : Nat := 0xbfdbfdbfdffffff0
def a1343 : Nat := 0xbfdbfdbfdfffffff
def a1344 : Nat := 0xbffbffbff000000f
def a1345 : Nat := 0xbffbffbff000fff0
def a1346 : Nat := 0xbffbffbff000ffff
def a1347 : Nat := 0xbffbffbffbffbffb
def a1348 : Nat := 0xbffbffbfffff0000
def a1349 : Nat := 0xbffbffbfffff000f
def a1350 : Nat := 0xbffbffbffffffff0
def a1351 : Nat := 0xbffbffbfffffffff
def a1352 : Nat := 0xc00c00c00000fff0
def a1353 : Nat := 0xc00c00c00c00c00c
def a1354 : Nat := 0xc00c00c00fff0000
def a1355 : Nat := 0xc00c00c00ffffff0
def a1356 : Nat := 0xc00c00c00fffffff
def a1357 : Nat := 0xc06c06c06c06c06c
def a1358 : Nat := 0xc0ac0ac0afff0000
def a1359 : Nat := 0xc0bc0bc0bfff0000
def a1360 : Nat := 0xc0fc0fc0fffffff0
def a1361 : Nat := 0xc20c20c20c20c20c
def a1362 : Nat := 0xc40c40c40000000f
def a1363 : Nat := 0xc40c40c40000ffff
def a1364 : Nat := 0xc40c40c40fff0000
def a1365 : Nat := 0xc40c40c40ffffff0
def a1366 : Nat := 0xc41c41c41fff0000
def a1367 : Nat := 0xc48c48c48ffffff0
def a1368 : Nat := 0xc4bc4bc4bfff0000
def a1369 : Nat := 0xc61c61c61ffffff0
def a1370 : Nat := 0xc6fc6fc6fffffff0
def a1371 : Nat := 0xc80c80c80c80c80c
def a1372 : Nat := 0xc84c84c84c84c84c
def a1373 : Nat := 0xc86c86c86c86c86c
def a1374 : Nat := 0xc87c87c87c87c87c
def a1375 : Nat := 0xc90c90c90c90c90c
def a1376 : Nat := 0xc98c98c98c98c98c
def a1377 : Nat := 0xc9ec9ec9ec9ec9ec
def a1378 : Nat := 0xca0ca0ca0ca0ca0c
def a1379 : Nat := 0xd00d00d000000000
def a1380 : Nat := 0xd00d00d00d00d00d
def a1381 : Nat := 0xd00d00d00ffffff0
def a1382 : Nat := 0xd01d01d01fff000f
def a1383 : Nat := 0xd07d07d07d07d07d
def a1384 : Nat := 0xd0ad0ad0a0000000
def a1385 : Nat := 0xd0bd0bd0bfff000f
def a1386 : Nat := 0xd4ad4ad4a0000000
def a1387 : Nat := 0xd4bd4bd4b0000000
def a1388 : Nat := 0xd4fd4fd4f0000000
def a1389 : Nat := 0xd4fd4fd4ffff000f
def a1390 : Nat := 0xd7bd7bd7b0000000
def a1391 : Nat := 0xd7bd7bd7bfff000f
def a1392 : Nat := 0xd7fd7fd7f0000000
def a1393 : Nat := 0xd7fd7fd7ffff000f
def a1394 : Nat := 0xd80d80d80000fff0
def a1395 : Nat := 0xd80d80d80d80d80d
def a1396 : Nat := 0xd81d81d81fffffff
def a1397 : Nat := 0xd86d86d86d86d86d
def a1398 : Nat := 0xd8fd8fd8ffffffff
def a1399 : Nat := 0xd98d98d98d98d98d
def a1400 : Nat := 0xd9ed9ed9ed9ed9ed
def a1401 : Nat := 0xd9fd9fd9fd9fd9fd
def a1402 : Nat := 0xda0da0da0da0da0d
def a1403 : Nat := 0xda7da7da7da7da7d
def a1404 : Nat := 0xdb8db8db8db8db8d
def a1405 : Nat := 0xdbfdbfdbfdbfdbfd
def a1406 : Nat := 0xdcbdcbdcb0000000
def a1407 : Nat := 0xdcbdcbdcb000000f
def a1408 : Nat := 0xdcbdcbdcbfff0000
def a1409 : Nat := 0xdcbdcbdcbfff000f
def a1410 : Nat := 0xdcfdcfdcf0000000
def a1411 : Nat := 0xdcfdcfdcf000000f
def a1412 : Nat := 0xdcfdcfdcffff0000
def a1413 : Nat := 0xdcfdcfdcffff000f
def a1414 : Nat := 0xde1de1de1fffffff
def a1415 : Nat := 0xdefdefdef000fff0
def a1416 : Nat := 0xdefdefdef000ffff
def a1417 : Nat := 0xdefdefdeffff0000
def a1418 : Nat := 0xdefdefdeffff000f
def a1419 : Nat := 0xdefdefdefffffff0
def a1420 : Nat := 0xdefdefdeffffffff
def a1421 : Nat := 0xdfbdfbdfb0000000
def a1422 : Nat := 0xdfbdfbdfb000000f
def a1423 : Nat := 0xdfbdfbdfbfff0000
def a1424 : Nat := 0xdfbdfbdfbfff000f
def a1425 : Nat := 0xdfedfedfedfedfed
def a1426 : Nat := 0xdffdffdff0000000
def a1427 : Nat := 0xdffdffdff000000f
def a1428 : Nat := 0xdffdffdff000fff0
def a1429 : Nat := 0xdffdffdff000ffff
def a1430 : Nat := 0xdffdffdffdffdffd
def a1431 : Nat := 0xdffdffdfffff0000
def a1432 : Nat := 0xdffdffdfffff000f
def a1433 : Nat := 0xdffdffdffffffff0
def a1434 : Nat := 0xdffdffdfffffffff
def a1435 : Nat := 0xe00e00e000000000
def a1436 : Nat := 0xe00e00e00000fff0
def a1437 : Nat := 0xe00e00e00e00e00e
def a1438 : Nat := 0xe00e00e00fff0000
def a1439 : Nat := 0xe00e00e00ffffff0
def a1440 : Nat := 0xe01e01e01ffffff0
def a1441 : Nat := 0xe01e01e01fffffff
def a1442 : Nat := 0xe02e02e02e02e02e
def a1443 : Nat := 0xe02e02e02fff0000
def a1444 : Nat := 0xe02e02e02ffffff0
def a1445 : Nat := 0xe07e07e07e07e07e
def a1446 : Nat := 0xe08e08e08e08e08e
def a1447 : Nat := 0xe08e08e08fff0000
def a1448 : Nat := 0xe08e08e08fffffff
def a1449 : Nat := 0xe0ae0ae0ae0ae0ae
def a1450 : Nat := 0xe0be0be0bfff0000
def a1451 : Nat := 0xe0ee0ee0effffff0
def a1452 : Nat := 0xe0fe0fe0f000000f
def a1453 : Nat := 0xe0fe0fe0fffffff0
def a1454 : Nat := 0xe10e10e10e10e10e
def a1455 : Nat := 0xe10e10e10ffffff0
def a1456 : Nat := 0xe10e10e10fffffff
def a1457 : Nat := 0xe18e18e18e18e18e
def a1458 : Nat := 0xe21e21e21e21e21e
def a1459 : Nat := 0xe40e40e40e40e40e
def a1460 : Nat := 0xe40e40e40fff0000
def a1461 : Nat := 0xe51e51e51fff0000
def a1462 : Nat := 0xe5be5be5bfff0000
def a1463 : Nat := 0xe70e70e70ffffff0
def a1464 : Nat := 0xe71e71e71000000f
def a1465 : Nat := 0xe71e71e71ffffff0
def a1466 : Nat := 0xe7ee7ee7e000fff0
def a1467 : Nat := 0xe7fe7fe7fffffff0
def a1468 : Nat := 0xe7fe7fe7ffffffff
def a1469 : Nat := 0xe86e86e86e86e86e
def a1470 : Nat := 0xe94e94e94e94e94e
def a1471 : Nat := 0xea4ea4ea4ffffff0
def a1472 : Nat := 0xea5ea5ea50000000
def a1473 : Nat := 0xea5ea5ea5000000f
def a1474 : Nat := 0xea5ea5ea5ffffff0
def a1475 : Nat := 0xea5ea5ea5fffffff
def a1476 : Nat := 0xea7ea7ea70000000
def a1477 : Nat := 0xea7ea7ea7000000f
def a1478 : Nat := 0xea7ea7ea7ffffff0
def a1479 : Nat := 0xeafeafeaf0000000
def a1480 : Nat := 0xeafeafeaf000000f
def a1481 : Nat := 0xeafeafeaffff000f
def a1482 : Nat := 0xeafeafeafffffff0
def a1483 : Nat := 0xeafeafeaffffffff
def a1484 : Nat := 0xeb5eb5eb5000000f
def a1485 : Nat := 0xeb5eb5eb5ffffff0
def a1486 : Nat := 0xeb5eb5eb5fffffff
def a1487 : Nat := 0xeb7eb7eb70000000
def a1488 : Nat := 0xebfebfebfffffff0
def a1489 : Nat := 0xebfebfebffffffff
def a1490 : Nat := 0xee0ee0ee0ee0ee0e
def a1491 : Nat := 0xee7ee7ee7ee7ee7e
def a1492 : Nat := 0xef5ef5ef5000000f
def a1493 : Nat := 0xef5ef5ef5fff000f
def a1494 : Nat := 0xef5ef5ef5ffffff0
def a1495 : Nat := 0xef7ef7ef7ffffff0
def a1496 : Nat := 0xef7ef7ef7fffffff
def a1497 : Nat := 0xef8ef8ef8ef8ef8e
def a1498 : Nat := 0xeffeffeff000000f
def a1499 : Nat := 0xeffeffeffeffeffe
def a1500 : Nat := 0xeffeffefffff000f
def a1501 : Nat := 0xeffeffeffffffff0
def a1502 : Nat := 0xeffeffefffffffff
def a1503 : Nat := 0xf000000000000000
def a1504 : Nat := 0xf000000000fff000
def a1505 : Nat := 0xf000000fff000000
def a1506 : Nat := 0xf000000ffffff000
def a1507 : Nat := 0xf000fff000000000
def a1508 : Nat := 0xf000fff000fff000
def a1509 : Nat := 0xf000ffffff000000
def a1510 : Nat := 0xf000fffffffff000
def a1511 : Nat := 0xf000ffffffffffff
def a1512 : Nat := 0xf00f00f00f00f00f
def a1513 : Nat := 0xf00f00f00fff0000
def a1514 : Nat := 0xf00f00f00ffffff0
def a1515 : Nat := 0xf01f01f01fff000f
def a1516 : Nat := 0xf06f06f06f06f06f
def a1517 : Nat := 0xf07f07f07f07f07f
def a1518 : Nat := 0xf0af0af0af0af0af
def a1519 : Nat := 0xf0bf0bf0bfff000f
def a1520 : Nat := 0xf0ff0ff0ff0ff0ff
def a1521 : Nat := 0xf18f18f18f18f18f
def a1522 : Nat := 0xf1af1af1af1af1af
def a1523 : Nat := 0xf1ff1ff1ff1ff1ff
def a1524 : Nat := 0xf21f21f21f21f21f
def a1525 : Nat := 0xf27f27f27f27f27f
def a1526 : Nat := 0xf2bf2bf2bf2bf2bf
def a1527 : Nat := 0xf2ff2ff2ff2ff2ff
def a1528 : Nat := 0xf39f39f39f39f39f
def a1529 : Nat := 0xf3bf3bf3bf3bf3bf
def a1530 : Nat := 0xf3ff3ff3ff3ff3ff
def a1531 : Nat := 0xf40f40f40f40f40f
def a1532 : Nat := 0xf47f47f47f47f47f
def a1533 : Nat := 0xf48f48f48ffffff0
def a1534 : Nat := 0xf49f49f49000000f
def a1535 : Nat := 0xf49f49f49ffffff0
def a1536 : Nat := 0xf49f49f49fffffff
def a1537 : Nat := 0xf4af4af4af4af4af
def a1538 : Nat := 0xf4bf4bf4b0000000
def a1539 : Nat := 0xf4bf4bf4b000000f
def a1540 : Nat := 0xf4bf4bf4bffffff0
def a1541 : Nat := 0xf4ff4ff4f0000000
def a1542 : Nat := 0xf4ff4ff4f000000f
def a1543 : Nat := 0xf4ff4ff4ff4ff4ff
def a1544 : Nat := 0xf4ff4ff4fffffff0
def a1545 : Nat := 0xf4ff4ff4ffffffff
def a1546 : Nat := 0xf51f51f51fff000f
def a1547 : Nat := 0xf58f58f58f58f58f
def a1548 : Nat := 0xf59f59f59000000f
def a1549 : Nat := 0xf59f59f59ffffff0
def a1550 : Nat := 0xf5af5af5a0000000
def a1551 : Nat := 0xf5bf5bf5b0000000
def a1552 : Nat := 0xf5bf5bf5bfff000f
def a1553 : Nat := 0xf5ff5ff5f0000000
def a1554 : Nat := 0xf5ff5ff5f000000f
def a1555 : Nat := 0xf5ff5ff5ff5ff5ff
def a1556 : Nat := 0xf5ff5ff5ffffffff
def a1557 : Nat := 0xf61f61f61f61f61f
def a1558 : Nat := 0xf67f67f67f67f67f
def a1559 : Nat := 0xf6ff6ff6ff6ff6ff
def a1560 : Nat := 0xf79f79f79000000f
def a1561 : Nat := 0xf79f79f79f79f79f
def a1562 : Nat := 0xf79f79f79ffffff0
def a1563 : Nat := 0xf79f79f79fffffff
def a1564 : Nat := 0xf7bf7bf7b000000f
def a1565 : Nat := 0xf7bf7bf7b000fff0
def a1566 : Nat := 0xf7bf7bf7bf7bf7bf
def a1567 : Nat := 0xf7bf7bf7bfff000f
def a1568 : Nat := 0xf7bf7bf7bffffff0
def a1569 : Nat := 0xf7bf7bf7bfffffff
def a1570 : Nat := 0xf7ff7ff7f000000f
def a1571 : Nat := 0xf7ff7ff7ff7ff7ff
def a1572 : Nat := 0xf7ff7ff7ffff000f
def a1573 : Nat := 0xf7ff7ff7fffffff0
def a1574 : Nat := 0xf7ff7ff7ffffffff
def a1575 : Nat := 0xf80f80f80000fff0
def a1576 : Nat := 0xf83f83f830000000
def a1577 : Nat := 0xf83f83f83ffffff0
def a1578 : Nat := 0xf8ef8ef8e000fff0
def a1579 : Nat := 0xf8ff8ff8f0000000
def a1580 : Nat := 0xf8ff8ff8fffffff0
def a1581 : Nat := 0xf8ff8ff8ffffffff
def a1582 : Nat := 0xf91f91f910000000
def a1583 : Nat := 0xf91f91f91ffffff0
def a1584 : Nat := 0xf94f94f94f94f94f
def a1585 : Nat := 0xf97f97f97f97f97f
def a1586 : Nat := 0xf9cf9cf9cf9cf9cf
def a1587 : Nat := 0xf9ef9ef9ef9ef9ef
def a1588 : Nat := 0xf9ff9ff9f0000000
def a1589 : Nat := 0xf9ff9ff9ff9ff9ff
def a1590 : Nat := 0xf9ff9ff9fffffff0
def a1591 : Nat := 0xf9ff9ff9ffffffff
def a1592 : Nat := 0xfa5fa5fa50000000
def a1593 : Nat := 0xfa5fa5fa5000000f
def a1594 : Nat := 0xfa5fa5fa5fff0000
def a1595 : Nat := 0xfa5fa5fa5fffffff
def a1596 : Nat := 0xfa7fa7fa70000000
def a1597 : Nat := 0xfa7fa7fa7000000f
def a1598 : Nat := 0xfa7fa7fa7fff0000
def a1599 : Nat := 0xfa7fa7fa7fffffff
def a1600 : Nat := 0xfaffaffaf0000000
def a1601 : Nat := 0xfaffaffaf000000f
def a1602 : Nat := 0xfaffaffaffff0000
def a1603 : Nat := 0xfaffaffaffffffff
def a1604 : Nat := 0xfb5fb5fb50000000
def a1605 : Nat := 0xfb5fb5fb5000000f
def a1606 : Nat := 0xfb5fb5fb5fb5fb5f
def a1607 : Nat := 0xfb5fb5fb5fff0000
def a1608 : Nat := 0xfb5fb5fb5fffffff
def a1609 : Nat := 0xfb7fb7fb7fb7fb7f
def a1610 : Nat := 0xfb7fb7fb7fffffff
def a1611 : Nat := 0xfbdfbdfbdfbdfbdf
def a1612 : Nat := 0xfbffbffbf0000000
def a1613 : Nat := 0xfbffbffbffbffbff
def a1614 : Nat := 0xfbffbffbffff0000
def a1615 : Nat := 0xfbffbffbffffffff
def a1616 : Nat := 0xfc0fc0fc0fc0fc0f
def a1617 : Nat := 0xfc6fc6fc6fc6fc6f
def a1618 : Nat := 0xfc9fc9fc90000000
def a1619 : Nat := 0xfc9fc9fc9000000f
def a1620 : Nat := 0xfc9fc9fc9ffffff0
def a1621 : Nat := 0xfc9fc9fc9fffffff
def a1622 : Nat := 0xfcbfcbfcb0000000
def a1623 : Nat := 0xfcbfcbfcb000000f
def a1624 : Nat := 0xfcbfcbfcb000fff0
def a1625 : Nat := 0xfcbfcbfcbffffff0
def a1626 : Nat := 0xfcbfcbfcbfffffff
def a1627 : Nat := 0xfcffcffcf0000000
def a1628 : Nat := 0xfcffcffcfffffff0
def a1629 : Nat := 0xfcffcffcffffffff
def a1630 : Nat := 0xfd4fd4fd4fd4fd4f
def a1631 : Nat := 0xfd7fd7fd7fd7fd7f
def a1632 : Nat := 0xfd8fd8fd8fd8fd8f
def a1633 : Nat := 0xfd9fd9fd90000000
def a1634 : Nat := 0xfd9fd9fd9000000f
def a1635 : Nat := 0xfd9fd9fd9ffffff0
def a1636 : Nat := 0xfd9fd9fd9fffffff
def a1637 : Nat := 0xfdbfdbfdbfff000f
def a1638 : Nat := 0xfdbfdbfdbfffffff
def a1639 : Nat := 0xfdcfdcfdcfdcfdcf
def a1640 : Nat := 0xfdefdefdefdefdef
def a1641 : Nat := 0xfdffdffdf0000000
def a1642 : Nat := 0xfdffdffdf000000f
def a1643 : Nat := 0xfdffdffdffdffdff
def a1644 : Nat := 0xfdffdffdffff000f
def a1645 : Nat := 0xfdffdffdfffffff0
def a1646 : Nat := 0xfdffdffdffffffff
def a1647 : Nat := 0xfe0fe0fe0fe0fe0f
def a1648 : Nat := 0xfe7fe7fe7fe7fe7f
def a1649 : Nat := 0xfeafeafeafeafeaf
def a1650 : Nat := 0xfebfebfebfebfebf
def a1651 : Nat := 0xfedfedfed0000000
def a1652 : Nat := 0xfedfedfed000000f
def a1653 : Nat := 0xfedfedfedfff0000
def a1654 : Nat := 0xfedfedfedffffff0
def a1655 : Nat := 0xfedfedfedfffffff
def a1656 : Nat := 0xfeffeffef0000000
def a1657 : Nat := 0xfeffeffef000000f
def a1658 : Nat := 0xfeffeffeffeffeff
def a1659 : Nat := 0xfeffeffefffffff0
def a1660 : Nat := 0xfeffeffeffffffff
def a1661 : Nat := 0xff00000000000000
def a1662 : Nat := 0xff000000000000ff
def a1663 : Nat := 0xff000000fff00000
def a1664 : Nat := 0xff000000fff000ff
def a1665 : Nat := 0xff000000ffffff00
def a1666 : Nat := 0xff000000ffffffff
def a1667 : Nat := 0xff000fff00000000
def a1668 : Nat := 0xff000fff000000ff
def a1669 : Nat := 0xff000ffffff00000
def a1670 : Nat := 0xff000ffffff000ff
def a1671 : Nat := 0xff000fffffffffff
def a1672 : Nat := 0xff0ff0ff0000fff0
def a1673 : Nat := 0xff1ff1ff1000000f
def a1674 : Nat := 0xff1ff1ff1ffffff0
def a1675 : Nat := 0xff1ff1ff1fffffff
def a1676 : Nat := 0xff3ff3ff30000000
def a1677 : Nat := 0xff3ff3ff3fff0000
def a1678 : Nat := 0xff3ff3ff3ffffff0
def a1679 : Nat := 0xff3ff3ff3fffffff
def a1680 : Nat := 0xff4ff4ff4ff4ff4f
def a1681 : Nat := 0xff5ff5ff50000000
def a1682 : Nat := 0xff5ff5ff5000000f
def a1683 : Nat := 0xff5ff5ff5ff5ff5f
def a1684 : Nat := 0xff5ff5ff5fff0000
def a1685 : Nat := 0xff5ff5ff5fffffff
def a1686 : Nat := 0xff7ff7ff70000000
def a1687 : Nat := 0xff7ff7ff7ff7ff7f
def a1688 : Nat := 0xff7ff7ff7fff0000
def a1689 : Nat := 0xff7ff7ff7fffffff
def a1690 : Nat := 0xff8ff8ff8ff8ff8f
def a1691 : Nat := 0xff9ff9ff90000000
def a1692 : Nat := 0xff9ff9ff9000000f
def a1693 : Nat := 0xff9ff9ff9ff9ff9f
def a1694 : Nat := 0xff9ff9ff9ffffff0
def a1695 : Nat := 0xff9ff9ff9fffffff
def a1696 : Nat := 0xffaffaffaffaffaf
def a1697 : Nat := 0xffbffbffb0000000
def a1698 : Nat := 0xffbffbffb000000f
def a1699 : Nat := 0xffbffbffbffbffbf
def a1700 : Nat := 0xffbffbffbfff000f
def a1701 : Nat := 0xffbffbffbffffff0
def a1702 : Nat := 0xffbffbffbfffffff
def a1703 : Nat := 0xffcffcffcffcffcf
def a1704 : Nat := 0xffdffdffd0000000
def a1705 : Nat := 0xffdffdffd000000f
def a1706 : Nat := 0xffdffdffdffdffdf
def a1707 : Nat := 0xffdffdffdfff0000
def a1708 : Nat := 0xffdffdffdffffff0
def a1709 : Nat := 0xffdffdffdfffffff
def a1710 : Nat := 0xffeffeffe000fff0
def a1711 : Nat := 0xffeffeffeffeffef
def a1712 : Nat := 0xffeffeffefffffff
def a1713 : Nat := 0xffff000000000000
def a1714 : Nat := 0xffff000000000fff
def a1715 : Nat := 0xffff000000fff000
def a1716 : Nat := 0xffff000000ffffff
def a1717 : Nat := 0xffff000fff000000
def a1718 : Nat := 0xffff000fff000fff
def a1719 : Nat := 0xffff000fffffffff
def a1720 : Nat := 0xfffff00000000000
def a1721 : Nat := 0xfffff000000000ff
def a1722 : Nat := 0xfffff000fff000ff
def a1723 : Nat := 0xfffff000ffffff00
def a1724 : Nat := 0xfffff000ffffffff
def a1725 : Nat := 0xfffffff000000000
def a1726 : Nat := 0xfffffff000000fff
def a1727 : Nat := 0xfffffff000fff000
def a1728 : Nat := 0xfffffff000ffffff
def a1729 : Nat := 0xffffffff00000000
def a1730 : Nat := 0xffffffff000000ff
def a1731 : Nat := 0xffffffff000fff00
def a1732 : Nat := 0xffffffff000fffff
def a1733 : Nat := 0xfffffffff0000000
def a1734 : Nat := 0xfffffffff000000f
def a1735 : Nat := 0xfffffffff000fff0
def a1736 : Nat := 0xffffffffff000000
def a1737 : Nat := 0xffffffffff000fff
def a1738 : Nat := 0xfffffffffff00000
def a1739 : Nat := 0xfffffffffff000ff
def a1740 : Nat := 0xffffffffffff0000
def a1741 : Nat := 0xffffffffffff000f
def a1742 : Nat := 0xffffffffffffff00
def a1743 : Nat := 0xfffffffffffffff0
def a1744 : Nat := 0xffffffffffffffff
def joinWords (a b c d e : Nat) := a ||| ((b ||| ((c ||| ((d ||| (e <<< 64)) <<< 64)) <<< 64)) <<< 64)
def w0 := joinWords a36 0x0 0x0 0x0 0x0
def w1 := joinWords a1503 0xff 0x0 0x0 0x0
def w2 := joinWords 0x0 0x0 a3 0x0 0x0
def w3 := joinWords a43 0x0 a8 0x0 0x0
def w4 := joinWords 0x0 0x0 a116 a692 a21
def w5 := joinWords a43 0x0 a116 a692 a21
def w6 := joinWords a1503 a1664 a118 a692 a21
def w7 := joinWords a1511 a1664 a118 a692 a21
def w8 := joinWords 0x0 0x0 a150 a809 a22
def w9 := joinWords a6 0x0 a150 a809 a22
def w10 := joinWords a1503 0xff a150 a809 a22
def w11 := joinWords a1713 0xff a150 a809 a22
def w12 := joinWords a6 a4 a150 a809 a22
def w13 := joinWords a38 a4 a150 a809 a22
def w14 := joinWords a1715 a5 a150 a809 a22
def w15 := joinWords a6 a470 a150 a809 a22
def w16 := joinWords a6 a472 a150 a809 a22
def w17 := joinWords a1715 a473 a150 a809 a22
def w18 := joinWords a1713 a1730 a151 a809 a22
def w19 := joinWords a6 a1731 a151 a809 a22
def w20 := joinWords a685 a477 a153 a809 a22
def w21 := joinWords a687 a477 a153 a809 a22
def w22 := joinWords a682 a479 a153 a809 a22
def w23 := joinWords a685 a479 a153 a809 a22
def w24 := joinWords a687 a479 a153 a809 a22
def w25 := joinWords a689 a479 a153 a809 a22
def w26 := joinWords a682 a1731 a154 a809 a22
def w27 := joinWords a685 a1731 a154 a809 a22
def w28 := joinWords a687 a1731 a154 a809 a22
def w29 := joinWords a685 a1742 a154 a809 a22
def w30 := joinWords a687 a1742 a154 a809 a22
def w31 := joinWords a689 a1742 a154 a809 a22
def w32 := joinWords a1504 0xff a183 a881 a23
def w33 := joinWords a1716 0xff a183 a881 a23
def w34 := joinWords a1504 a12 a183 a881 a23
def w35 := joinWords a1504 a1721 a184 a881 a23
def w36 := joinWords a1716 a1730 a184 a881 a23
def w37 := joinWords a13 0x0 a194 a913 a24
def w38 := joinWords a1503 0xff a194 a913 a24
def w39 := joinWords a1713 0xff a194 a913 a24
def w40 := joinWords a13 0x0 a195 a913 a24
def w41 := joinWords a40 0x0 a195 a913 a24
def w42 := joinWords a1717 0xff a195 a913 a24
def w43 := joinWords a685 a1742 a196 a913 a24
def w44 := joinWords a1744 a1739 a198 a913 a24
def w45 := joinWords a685 a1742 a198 a913 a24
def w46 := joinWords a689 a1742 a198 a913 a24
def w47 := joinWords a1505 0xff a228 a984 a25
def w48 := joinWords a1503 0xff a238 a1024 a26
def w49 := joinWords a1505 0xff a238 a1024 a26
def w50 := joinWords a1713 0xff a238 a1024 a26
def w51 := joinWords a1715 a5 a238 a1024 a26
def w52 := joinWords a1728 a480 a240 a1024 a26
def w53 := joinWords a1728 a1732 a241 a1024 a26
def w54 := joinWords a1506 0xff a269 a1077 a27
def w55 := joinWords a1503 0xff a277 a1119 a28
def w56 := joinWords a1713 0xff a277 a1119 a28
def w57 := joinWords a1725 0xff a277 a1119 a28
def w58 := joinWords a1507 0xff a296 a1173 a29
def w59 := joinWords a1726 0xff a296 a1173 a29
def w60 := joinWords a1503 0xff a330 a1254 a30
def w61 := joinWords a1507 0xff a330 a1254 a30
def w62 := joinWords a1713 0xff a330 a1254 a30
def w63 := joinWords a1715 a5 a330 a1254 a30
def w64 := joinWords a1715 a473 a330 a1254 a30
def w65 := joinWords a689 a19 a332 a1254 a30
def w66 := joinWords a1719 a480 a332 a1254 a30
def w67 := joinWords a689 a1729 a333 a1254 a30
def w68 := joinWords a1719 a1732 a333 a1254 a30
def w69 := joinWords a1508 0xff a346 a1286 a31
def w70 := joinWords a1503 0xff a366 a1353 a32
def w71 := joinWords a1713 0xff a366 a1353 a32
def w72 := joinWords a689 a1742 a367 a1353 a32
def w73 := joinWords a1717 0xff a368 a1353 a32
def w74 := joinWords a1719 a1744 a369 a1353 a32
def w75 := joinWords a1737 0xff a380 a1380 a33
def w76 := joinWords a1503 0xff a399 a1437 a34
def w77 := joinWords a1713 0xff a399 a1437 a34
def w78 := joinWords a1713 a1664 a426 a1512 a35
def w79 := joinWords a1744 a1664 a426 a1512 a35
def w80 := joinWords 0x0 0x0 a481 a117 a44
def w81 := joinWords 0x0 a4 a481 a117 a44
def w82 := joinWords 0x0 a9 a481 a117 a44
def w83 := joinWords 0x0 a11 a481 a117 a44
def w84 := joinWords 0x0 a1742 a482 a117 a44
def w85 := joinWords a684 a17 a484 a117 a44
def w86 := joinWords a686 a17 a484 a117 a44
def w87 := joinWords a688 a17 a484 a117 a44
def w88 := joinWords a689 a17 a484 a117 a44
def w89 := joinWords a1718 a18 a484 a117 a44
def w90 := joinWords a1726 a18 a484 a117 a44
def w91 := joinWords a1737 a18 a484 a117 a44
def w92 := joinWords a688 a19 a484 a117 a44
def w93 := joinWords a685 a477 a484 a117 a44
def w94 := joinWords a687 a477 a484 a117 a44
def w95 := joinWords a1716 a478 a484 a117 a44
def w96 := joinWords a1719 a478 a484 a117 a44
def w97 := joinWords a1728 a478 a484 a117 a44
def w98 := joinWords a1744 a478 a484 a117 a44
def w99 := joinWords a1718 a1670 a485 a117 a44
def w100 := joinWords a1726 a1670 a485 a117 a44
def w101 := joinWords a1744 a1670 a485 a117 a44
def w102 := joinWords a684 a1729 a485 a117 a44
def w103 := joinWords a686 a1729 a485 a117 a44
def w104 := joinWords a688 a1729 a485 a117 a44
def w105 := joinWords a689 a1729 a485 a117 a44
def w106 := joinWords a1737 a1730 a485 a117 a44
def w107 := joinWords a682 a1731 a485 a117 a44
def w108 := joinWords a685 a1731 a485 a117 a44
def w109 := joinWords a687 a1731 a485 a117 a44
def w110 := joinWords a1719 a1732 a485 a117 a44
def w111 := joinWords a1728 a1732 a485 a117 a44
def w112 := joinWords a1744 a1732 a485 a117 a44
def w113 := joinWords a1714 a1739 a485 a117 a44
def w114 := joinWords a1726 a1739 a485 a117 a44
def w115 := joinWords a1744 a1739 a485 a117 a44
def w116 := joinWords a688 a1742 a485 a117 a44
def w117 := joinWords 0xfff a9 a486 a694 a45
def w118 := joinWords a1714 a10 a486 a694 a45
def w119 := joinWords a7 a11 a486 a694 a45
def w120 := joinWords 0xfff a1669 a487 a694 a45
def w121 := joinWords a7 a1742 a487 a694 a45
def w122 := joinWords a679 a4 a489 a814 a46
def w123 := joinWords a6 a11 a489 a814 a46
def w124 := joinWords a1713 a12 a489 a814 a46
def w125 := joinWords a679 a477 a489 a814 a46
def w126 := joinWords a6 a1742 a490 a814 a46
def w127 := joinWords a689 a1731 a491 a814 a46
def w128 := joinWords a689 a4 a492 a814 a46
def w129 := joinWords a1737 a1730 a493 a814 a46
def w130 := joinWords a689 a1731 a493 a814 a46
def w131 := joinWords a1716 a12 a494 a882 a47
def w132 := joinWords a1716 a1744 a495 a882 a47
def w133 := joinWords a1728 a478 a497 a917 a48
def w134 := joinWords a1728 a1732 a498 a917 a48
def w135 := joinWords a1719 a1732 a502 a1122 a49
def w136 := joinWords a1718 a1730 a504 a1258 a50
def w137 := joinWords a13 0x0 a506 a152 a51
def w138 := joinWords 0x0 a4 a506 a152 a51
def w139 := joinWords 0x0 a9 a506 a152 a51
def w140 := joinWords 0x0 a11 a506 a152 a51
def w141 := joinWords a13 0x0 a507 a152 a51
def w142 := joinWords a13 a11 a507 a152 a51
def w143 := joinWords a1719 a1732 a508 a152 a51
def w144 := joinWords a1719 a1732 a510 a152 a51
def w145 := joinWords a1744 a1732 a510 a152 a51
def w146 := joinWords a13 a9 a511 a696 a52
def w147 := joinWords a687 a479 a514 a817 a53
def w148 := joinWords a687 a1742 a515 a817 a53
def w149 := joinWords 0x0 0x0 a517 a923 a54
def w150 := joinWords a13 0x0 a517 a923 a54
def w151 := joinWords a1717 0xff a517 a923 a54
def w152 := joinWords a13 a11 a517 a923 a54
def w153 := joinWords 0x0 0x0 a518 a923 a54
def w154 := joinWords a13 0x0 a518 a923 a54
def w155 := joinWords a1717 0xff a518 a923 a54
def w156 := joinWords a685 a1731 a519 a923 a54
def w157 := joinWords a1744 a1732 a520 a923 a54
def w158 := joinWords a1511 a1739 a520 a923 a54
def w159 := joinWords a689 a1742 a520 a923 a54
def w160 := joinWords a1505 a10 a521 a985 a55
def w161 := joinWords a1505 0xff a522 a1030 a56
def w162 := joinWords a1717 0xff a522 a1030 a56
def w163 := joinWords a1503 a12 a522 a1030 a56
def w164 := joinWords a1505 0xff a523 a1030 a56
def w165 := joinWords a689 a1731 a524 a1030 a56
def w166 := joinWords a1506 a12 a525 a1078 a57
def w167 := joinWords a1505 0xff a529 a1442 a58
def w168 := joinWords 0x0 a4 a530 a185 a59
def w169 := joinWords 0x0 a9 a530 a185 a59
def w170 := joinWords a13 a9 a530 a185 a59
def w171 := joinWords 0x0 a11 a530 a185 a59
def w172 := joinWords a13 a9 a531 a185 a59
def w173 := joinWords a1503 a12 a533 a185 a59
def w174 := joinWords a1728 a480 a534 a185 a59
def w175 := joinWords a687 a1742 a535 a185 a59
def w176 := joinWords a14 a9 a536 a698 a60
def w177 := joinWords a13 a9 a537 a926 a61
def w178 := joinWords a1713 a10 a537 a926 a61
def w179 := joinWords a13 a11 a537 a926 a61
def w180 := joinWords a13 a4 a538 a926 a61
def w181 := joinWords a13 a9 a538 a926 a61
def w182 := joinWords a689 a1731 a539 a926 a61
def w183 := joinWords a1718 a10 a540 a986 a62
def w184 := joinWords a679 a4 a541 a1034 a63
def w185 := joinWords a685 a4 a541 a1034 a63
def w186 := joinWords a1719 a12 a542 a1079 a64
def w187 := joinWords 0x0 a9 a545 a197 a65
def w188 := joinWords 0x0 a11 a545 a197 a65
def w189 := joinWords a36 a9 a547 a699 a66
def w190 := joinWords a38 a11 a547 a699 a66
def w191 := joinWords a685 a1742 a550 a820 a67
def w192 := joinWords a36 0x0 a552 a1124 a68
def w193 := joinWords a1725 0xff a552 a1124 a68
def w194 := joinWords a36 a11 a552 a1124 a68
def w195 := joinWords a1744 a1732 a554 a1124 a68
def w196 := joinWords a1511 a1739 a554 a1124 a68
def w197 := joinWords a689 a1742 a554 a1124 a68
def w198 := joinWords a1507 a10 a555 a1175 a69
def w199 := joinWords a1507 0xff a556 a1260 a70
def w200 := joinWords a1725 0xff a556 a1260 a70
def w201 := joinWords a38 a4 a556 a1260 a70
def w202 := joinWords a1727 a5 a556 a1260 a70
def w203 := joinWords a1503 a12 a556 a1260 a70
def w204 := joinWords a689 a1731 a558 a1260 a70
def w205 := joinWords a1508 a12 a559 a1291 a71
def w206 := joinWords 0x0 a4 a560 a229 a72
def w207 := joinWords 0x0 a9 a560 a229 a72
def w208 := joinWords a36 a9 a560 a229 a72
def w209 := joinWords 0x0 a11 a560 a229 a72
def w210 := joinWords a1503 a1666 a561 a229 a72
def w211 := joinWords a684 a19 a563 a229 a72
def w212 := joinWords a1719 a480 a563 a229 a72
def w213 := joinWords a43 a1731 a564 a229 a72
def w214 := joinWords a684 a1742 a564 a229 a72
def w215 := joinWords a685 a1742 a564 a229 a72
def w216 := joinWords a37 a9 a565 a700 a73
def w217 := joinWords a6 a11 a566 a822 a74
def w218 := joinWords a36 a9 a567 a1125 a75
def w219 := joinWords a1713 a10 a567 a1125 a75
def w220 := joinWords a1725 a10 a567 a1125 a75
def w221 := joinWords a36 a11 a567 a1125 a75
def w222 := joinWords a688 a1729 a569 a1125 a75
def w223 := joinWords a689 a1731 a569 a1125 a75
def w224 := joinWords a688 a1742 a569 a1125 a75
def w225 := joinWords a1726 a10 a570 a1176 a76
def w226 := joinWords a1713 a12 a571 a1261 a77
def w227 := joinWords a689 a1731 a572 a1261 a77
def w228 := joinWords a1728 a12 a573 a1292 a78
def w229 := joinWords 0x0 a11 a574 a239 a79
def w230 := joinWords a1744 a1732 a575 a239 a79
def w231 := joinWords a13 a11 a576 a239 a79
def w232 := joinWords a1719 a1744 a577 a239 a79
def w233 := joinWords a42 a11 a579 a701 a80
def w234 := joinWords a40 0x0 a584 a1357 a81
def w235 := joinWords a1510 a12 a585 a1516 a82
def w236 := joinWords 0x0 a4 a586 a270 a83
def w237 := joinWords 0x0 a9 a586 a270 a83
def w238 := joinWords 0x0 a11 a586 a270 a83
def w239 := joinWords a1503 a1666 a587 a702 a84
def w240 := joinWords a13 a9 a588 a934 a85
def w241 := joinWords a1737 a10 a589 a1383 a86
def w242 := joinWords a689 a4 a590 a1445 a87
def w243 := joinWords a1744 a1666 a591 a1517 a88
def w244 := joinWords 0x0 a476 a592 a278 a89
def w245 := joinWords 0x0 a1661 a593 a278 a89
def w246 := joinWords 0x0 a1667 a593 a278 a89
def w247 := joinWords 0x0 a1720 a593 a278 a89
def w248 := joinWords 0x0 a1729 a593 a278 a89
def w249 := joinWords a13 0x0 a594 a278 a89
def w250 := joinWords a1719 a480 a594 a278 a89
def w251 := joinWords a13 a1667 a595 a278 a89
def w252 := joinWords a13 a1720 a595 a278 a89
def w253 := joinWords a13 a1729 a595 a278 a89
def w254 := joinWords a1744 a480 a597 a278 a89
def w255 := joinWords a13 a1661 a598 a705 a90
def w256 := joinWords a6 a1731 a599 a824 a91
def w257 := joinWords a687 a1731 a600 a824 a91
def w258 := joinWords a687 a1742 a600 a824 a91
def w259 := joinWords a13 0x0 a601 a936 a92
def w260 := joinWords a13 a1720 a602 a936 a92
def w261 := joinWords 0x0 0x0 a603 a936 a92
def w262 := joinWords a13 0x0 a603 a936 a92
def w263 := joinWords a13 a476 a603 a936 a92
def w264 := joinWords a685 a479 a603 a936 a92
def w265 := joinWords 0x0 a1729 a604 a936 a92
def w266 := joinWords a13 a1729 a604 a936 a92
def w267 := joinWords a689 a479 a606 a936 a92
def w268 := joinWords a1505 a1662 a607 a987 a93
def w269 := joinWords a1505 0xff a608 a1039 a94
def w270 := joinWords a1503 a1721 a609 a1039 a94
def w271 := joinWords a13 0x0 a610 a1039 a94
def w272 := joinWords a1505 0xff a610 a1039 a94
def w273 := joinWords a1505 a1721 a611 a1039 a94
def w274 := joinWords a689 a479 a613 a1039 a94
def w275 := joinWords a1506 a1721 a614 a1080 a95
def w276 := joinWords a1505 0xff a616 a1446 a96
def w277 := joinWords a1505 0xff a617 a1446 a96
def w278 := joinWords a686 a1729 a619 a297 a97
def w279 := joinWords a687 a1731 a619 a297 a97
def w280 := joinWords a1728 a1732 a619 a297 a97
def w281 := joinWords a13 0x0 a626 a331 a98
def w282 := joinWords a13 a1667 a627 a331 a98
def w283 := joinWords 0x0 0x0 a628 a331 a98
def w284 := joinWords a13 0x0 a628 a331 a98
def w285 := joinWords a13 a476 a628 a331 a98
def w286 := joinWords a1719 a478 a628 a331 a98
def w287 := joinWords a13 a1729 a629 a331 a98
def w288 := joinWords a1744 a478 a631 a331 a98
def w289 := joinWords a13 a1663 a632 a708 a99
def w290 := joinWords a13 0x0 a633 a938 a100
def w291 := joinWords 0x0 a476 a633 a938 a100
def w292 := joinWords a13 a1667 a634 a938 a100
def w293 := joinWords a13 a1720 a634 a938 a100
def w294 := joinWords a13 a1729 a634 a938 a100
def w295 := joinWords 0x0 0x0 a635 a938 a100
def w296 := joinWords a13 0x0 a635 a938 a100
def w297 := joinWords 0x0 a476 a635 a938 a100
def w298 := joinWords a1511 a1664 a636 a938 a100
def w299 := joinWords a43 0x0 a637 a988 a101
def w300 := joinWords a1505 a1664 a639 a988 a101
def w301 := joinWords a1505 a1721 a640 a1040 a102
def w302 := joinWords a1506 a1724 a641 a1081 a103
def w303 := joinWords a1717 0xff a642 a1449 a104
def w304 := joinWords a1744 0xff a643 a1518 a105
def w305 := joinWords 0x0 a1663 a644 a1518 a105
def w306 := joinWords a1744 a1664 a645 a1518 a105
def w307 := joinWords a13 a9 a646 a347 a106
def w308 := joinWords 0x0 a477 a646 a347 a106
def w309 := joinWords 0x0 a1669 a647 a347 a106
def w310 := joinWords a13 0x0 a648 a347 a106
def w311 := joinWords a13 a9 a648 a347 a106
def w312 := joinWords a13 a1669 a649 a347 a106
def w313 := joinWords a14 a1669 a651 a711 a107
def w314 := joinWords a16 a1742 a651 a711 a107
def w315 := joinWords a13 a1669 a652 a939 a108
def w316 := joinWords a1718 a1670 a653 a989 a109
def w317 := joinWords a679 a477 a655 a1041 a110
def w318 := joinWords a685 a477 a655 a1041 a110
def w319 := joinWords a1719 a1744 a656 a1082 a111
def w320 := joinWords a13 a9 a666 a425 a112
def w321 := joinWords a13 a9 a667 a425 a112
def w322 := joinWords a13 a11 a669 a943 a113
def w323 := joinWords 0x0 0x0 a670 a990 a114
def w324 := joinWords a43 a11 a671 a990 a114
def w325 := joinWords a1503 a1662 a672 a990 a114
def w326 := joinWords a1511 a1666 a673 a990 a114
def w327 := joinWords 0x0 0x0 a675 a1520 a115
def w328 := joinWords a1744 a12 a675 a1520 a115
def w329 := joinWords 0x0 a1661 a677 a1520 a115
def w330 := joinWords a1713 a1662 a677 a1520 a115
def w331 := joinWords 0x0 a1665 a677 a1520 a115
def w332 := joinWords a1744 a1666 a678 a1520 a115
def w333 := joinWords a36 0x0 a690 a483 a117
def w334 := joinWords 0x0 a476 a690 a483 a117
def w335 := joinWords 0x0 a1667 a691 a483 a117
def w336 := joinWords 0x0 a1720 a691 a483 a117
def w337 := joinWords a36 a1720 a691 a483 a117
def w338 := joinWords 0x0 a1729 a691 a483 a117
def w339 := joinWords a36 a1661 a693 a713 a119
def w340 := joinWords a37 a1667 a693 a713 a119
def w341 := joinWords a38 a1720 a693 a713 a119
def w342 := joinWords a6 a1731 a695 a830 a120
def w343 := joinWords a685 a1742 a697 a830 a120
def w344 := joinWords a36 0x0 a703 a1133 a121
def w345 := joinWords a36 a1720 a704 a1133 a121
def w346 := joinWords a1507 0xff a706 a1269 a122
def w347 := joinWords a38 a470 a706 a1269 a122
def w348 := joinWords a1503 a1721 a707 a1269 a122
def w349 := joinWords a689 a479 a709 a1269 a122
def w350 := joinWords a1508 a1721 a710 a1294 a123
def w351 := joinWords a1728 a1730 a710 a1294 a123
def w352 := joinWords a1507 0xff a712 a1454 a124
def w353 := joinWords a684 a1729 a714 a488 a125
def w354 := joinWords a1719 a1732 a714 a488 a125
def w355 := joinWords a36 0x0 a726 a496 a126
def w356 := joinWords a36 a1667 a727 a496 a126
def w357 := joinWords a36 0x0 a730 a1134 a127
def w358 := joinWords a36 a1667 a731 a1134 a127
def w359 := joinWords a36 a1720 a731 a1134 a127
def w360 := joinWords a36 a1729 a731 a1134 a127
def w361 := joinWords a1511 a1664 a733 a1134 a127
def w362 := joinWords a38 a472 a734 a1270 a128
def w363 := joinWords a1727 a473 a734 a1270 a128
def w364 := joinWords a1507 a1721 a735 a1270 a128
def w365 := joinWords a1508 a1724 a737 a1295 a129
def w366 := joinWords a36 a9 a738 a499 a130
def w367 := joinWords 0x0 a1669 a739 a499 a130
def w368 := joinWords a1737 a18 a740 a499 a130
def w369 := joinWords a37 a1669 a741 a715 a131
def w370 := joinWords a39 a1742 a741 a715 a131
def w371 := joinWords a36 a1669 a742 a1135 a132
def w372 := joinWords a688 a17 a743 a1135 a132
def w373 := joinWords a688 a19 a743 a1135 a132
def w374 := joinWords a1737 a1670 a744 a1135 a132
def w375 := joinWords a1744 a1670 a744 a1135 a132
def w376 := joinWords a1726 a1670 a745 a1181 a133
def w377 := joinWords a679 a477 a746 a1271 a134
def w378 := joinWords a687 a477 a746 a1271 a134
def w379 := joinWords a1713 a1744 a747 a1271 a134
def w380 := joinWords a1728 a1744 a748 a1296 a135
def w381 := joinWords a36 a9 a754 a500 a136
def w382 := joinWords 0x0 a476 a755 a501 a137
def w383 := joinWords a1744 a480 a755 a501 a137
def w384 := joinWords 0x0 a1729 a756 a501 a137
def w385 := joinWords a13 a1667 a757 a501 a137
def w386 := joinWords a13 a1720 a757 a501 a137
def w387 := joinWords a1719 a1744 a757 a501 a137
def w388 := joinWords a43 a1729 a759 a716 a138
def w389 := joinWords a1503 a1739 a760 a716 a138
def w390 := joinWords a13 a1667 a761 a947 a139
def w391 := joinWords a1503 a1721 a763 a1457 a140
def w392 := joinWords a1505 a1721 a763 a1457 a140
def w393 := joinWords a1713 a1730 a763 a1457 a140
def w394 := joinWords a1510 a1721 a764 a1521 a141
def w395 := joinWords a1713 a1739 a765 a1521 a141
def w396 := joinWords a1744 a1739 a765 a1521 a141
def w397 := joinWords a13 a1720 a769 a503 a142
def w398 := joinWords a13 a1729 a771 a948 a143
def w399 := joinWords a43 a1729 a772 a991 a144
def w400 := joinWords a1503 a10 a774 a991 a144
def w401 := joinWords a1744 a1730 a776 a1522 a145
def w402 := joinWords 0x0 a9 a777 a1522 a145
def w403 := joinWords a1713 a10 a777 a1522 a145
def w404 := joinWords a13 a9 a778 a1522 a145
def w405 := joinWords a13 a1669 a791 a505 a146
def w406 := joinWords 0x0 a1742 a791 a505 a146
def w407 := joinWords a41 a1669 a793 a717 a147
def w408 := joinWords a1503 a1744 a794 a717 a147
def w409 := joinWords a43 a1742 a795 a992 a148
def w410 := joinWords a1503 0xff a797 a992 a148
def w411 := joinWords a1503 a12 a797 a992 a148
def w412 := joinWords a1503 a1730 a798 a992 a148
def w413 := joinWords a1505 0xff a799 a992 a148
def w414 := joinWords a1744 a1744 a801 a1523 a149
def w415 := joinWords a1713 0xff a803 a1523 a149
def w416 := joinWords 0x0 a11 a803 a1523 a149
def w417 := joinWords a1713 a1730 a804 a1523 a149
def w418 := joinWords 0x0 a1742 a804 a1523 a149
def w419 := joinWords a1744 a1744 a804 a1523 a149
def w420 := joinWords 0x0 0x0 a805 a509 a152
def w421 := joinWords a686 a19 a805 a509 a152
def w422 := joinWords a689 a19 a805 a509 a152
def w423 := joinWords a682 a479 a805 a509 a152
def w424 := joinWords a687 a479 a805 a509 a152
def w425 := joinWords a1716 a480 a805 a509 a152
def w426 := joinWords a1728 a480 a805 a509 a152
def w427 := joinWords a680 a1742 a806 a509 a152
def w428 := joinWords a682 a1742 a806 a509 a152
def w429 := joinWords a686 a1742 a806 a509 a152
def w430 := joinWords a687 a1742 a806 a509 a152
def w431 := joinWords a689 a1742 a806 a509 a152
def w432 := joinWords 0x0 0x0 a807 a509 a152
def w433 := joinWords a684 a19 a807 a509 a152
def w434 := joinWords a689 a19 a807 a509 a152
def w435 := joinWords a1718 a20 a807 a509 a152
def w436 := joinWords a1719 a480 a807 a509 a152
def w437 := joinWords a684 a1742 a808 a509 a152
def w438 := joinWords a685 a1742 a808 a509 a152
def w439 := joinWords a688 a1742 a808 a509 a152
def w440 := joinWords a1719 a1744 a808 a509 a152
def w441 := joinWords a1737 a1744 a808 a509 a152
def w442 := joinWords a1744 a1744 a808 a509 a152
def w443 := joinWords 0x0 0x0 a810 a509 a152
def w444 := joinWords 0x0 a1667 a811 a509 a152
def w445 := joinWords a1726 a1671 a811 a509 a152
def w446 := joinWords a1744 a1671 a811 a509 a152
def w447 := joinWords a1744 a1744 a811 a509 a152
def w448 := joinWords 0x0 0x0 a812 a509 a152
def w449 := joinWords a1728 a480 a812 a509 a152
def w450 := joinWords a687 a1742 a813 a509 a152
def w451 := joinWords 0xfff 0x0 a815 a718 a155
def w452 := joinWords a688 a1742 a816 a841 a156
def w453 := joinWords a1737 a1744 a816 a841 a156
def w454 := joinWords a1728 a480 a818 a951 a157
def w455 := joinWords a679 0x0 a819 a951 a157
def w456 := joinWords a1713 0xff a821 a951 a157
def w457 := joinWords a1718 0xff a823 a993 a158
def w458 := joinWords a1716 a1744 a825 a1361 a159
def w459 := joinWords a680 a17 a826 a512 a160
def w460 := joinWords a1726 a18 a826 a512 a160
def w461 := joinWords a1716 a478 a826 a512 a160
def w462 := joinWords a1728 a478 a826 a512 a160
def w463 := joinWords a686 a1729 a827 a512 a160
def w464 := joinWords a689 a1729 a827 a512 a160
def w465 := joinWords a682 a1731 a827 a512 a160
def w466 := joinWords a687 a1731 a827 a512 a160
def w467 := joinWords a1716 a1732 a827 a512 a160
def w468 := joinWords a1728 a1732 a827 a512 a160
def w469 := joinWords a1718 a18 a828 a512 a160
def w470 := joinWords a1719 a478 a828 a512 a160
def w471 := joinWords a1744 a478 a828 a512 a160
def w472 := joinWords a684 a1729 a829 a512 a160
def w473 := joinWords a688 a1729 a829 a512 a160
def w474 := joinWords a1718 a1730 a829 a512 a160
def w475 := joinWords a1737 a1730 a829 a512 a160
def w476 := joinWords a685 a1731 a829 a512 a160
def w477 := joinWords a1744 a1732 a829 a512 a160
def w478 := joinWords a1737 a1744 a829 a512 a160
def w479 := joinWords a1744 a1670 a831 a512 a160
def w480 := joinWords a1726 a1739 a831 a512 a160
def w481 := joinWords a1744 a1739 a831 a512 a160
def w482 := joinWords a1744 a1670 a832 a512 a160
def w483 := joinWords a689 a17 a833 a719 a161
def w484 := joinWords 0xfff a9 a834 a719 a161
def w485 := joinWords 0xfff a1669 a835 a719 a161
def w486 := joinWords a1714 a1670 a835 a719 a161
def w487 := joinWords a1744 a1670 a835 a719 a161
def w488 := joinWords a1737 a1730 a836 a843 a162
def w489 := joinWords a1728 a1732 a837 a952 a163
def w490 := joinWords a1714 a18 a838 a1458 a164
def w491 := joinWords 0x0 a17 a839 a1524 a165
def w492 := joinWords a1744 a18 a839 a1524 a165
def w493 := joinWords 0x0 a1663 a840 a1524 a165
def w494 := joinWords a13 0x0 a842 a513 a166
def w495 := joinWords a687 a1742 a844 a516 a167
def w496 := joinWords a1726 a1744 a844 a516 a167
def w497 := joinWords a1726 a1744 a845 a516 a167
def w498 := joinWords a14 a9 a846 a720 a168
def w499 := joinWords a679 0x0 a847 a955 a169
def w500 := joinWords a1744 a1739 a848 a955 a169
def w501 := joinWords a1718 a10 a849 a994 a170
def w502 := joinWords a680 a19 a857 a526 a171
def w503 := joinWords a682 a1742 a858 a526 a171
def w504 := joinWords a689 a19 a859 a721 a172
def w505 := joinWords a1503 a1662 a860 a721 a172
def w506 := joinWords a1744 a20 a861 a1525 a173
def w507 := joinWords 0x0 a1661 a862 a1525 a173
def w508 := joinWords 0x0 a1665 a862 a1525 a173
def w509 := joinWords a1744 a1671 a862 a1525 a173
def w510 := joinWords 0x0 a17 a863 a527 a174
def w511 := joinWords a1726 a1744 a864 a527 a174
def w512 := joinWords a1744 a1744 a864 a527 a174
def w513 := joinWords 0x0 a1667 a865 a527 a174
def w514 := joinWords a14 a1667 a866 a722 a175
def w515 := joinWords a679 a17 a867 a957 a176
def w516 := joinWords a1718 a1668 a868 a995 a177
def w517 := joinWords a1728 a1732 a869 a528 a178
def w518 := joinWords a1744 a1739 a870 a528 a178
def w519 := joinWords a14 a1669 a871 a723 a179
def w520 := joinWords a1744 a18 a872 a1526 a180
def w521 := joinWords a689 a19 a874 a996 a181
def w522 := joinWords a1503 a1662 a875 a996 a181
def w523 := joinWords a1718 a1671 a876 a996 a181
def w524 := joinWords 0x0 0x0 a877 a1527 a182
def w525 := joinWords a1744 a20 a877 a1527 a182
def w526 := joinWords 0x0 a1661 a878 a1527 a182
def w527 := joinWords a1503 a1662 a878 a1527 a182
def w528 := joinWords a1718 a1671 a879 a1527 a182
def w529 := joinWords a1719 a1744 a880 a532 a185
def w530 := joinWords a1716 a1744 a892 a543 a186
def w531 := joinWords a680 a1729 a893 a544 a187
def w532 := joinWords a689 a1729 a894 a724 a188
def w533 := joinWords a1503 a10 a895 a724 a188
def w534 := joinWords 0x0 a476 a896 a1528 a189
def w535 := joinWords a1744 a1730 a897 a1528 a189
def w536 := joinWords 0x0 a9 a898 a1528 a189
def w537 := joinWords a1503 a10 a898 a1528 a189
def w538 := joinWords a689 a1729 a899 a997 a190
def w539 := joinWords a1744 a1730 a900 a1529 a191
def w540 := joinWords 0x0 a9 a901 a1529 a191
def w541 := joinWords a1503 a10 a901 a1529 a191
def w542 := joinWords a1505 a10 a902 a1529 a191
def w543 := joinWords a1744 a1739 a903 a1529 a191
def w544 := joinWords a1503 0xff a904 a725 a192
def w545 := joinWords a1503 0xff a907 a1530 a193
def w546 := joinWords 0x0 a11 a907 a1530 a193
def w547 := joinWords 0x0 a1720 a908 a1530 a193
def w548 := joinWords a1503 a1721 a908 a1530 a193
def w549 := joinWords 0x0 0x0 a909 a546 a197
def w550 := joinWords a6 0x0 a909 a546 a197
def w551 := joinWords a6 a4 a909 a546 a197
def w552 := joinWords 0x0 a470 a909 a546 a197
def w553 := joinWords a6 a470 a909 a546 a197
def w554 := joinWords a6 a472 a909 a546 a197
def w555 := joinWords a1744 a473 a909 a546 a197
def w556 := joinWords a1716 a478 a909 a546 a197
def w557 := joinWords a1716 a480 a909 a546 a197
def w558 := joinWords a1728 a480 a909 a546 a197
def w559 := joinWords a1716 a1732 a910 a546 a197
def w560 := joinWords a1728 a1732 a910 a546 a197
def w561 := joinWords 0x0 0x0 a911 a546 a197
def w562 := joinWords a1719 a480 a911 a546 a197
def w563 := joinWords a1719 a1732 a912 a546 a197
def w564 := joinWords a1744 a1744 a912 a546 a197
def w565 := joinWords 0x0 0x0 a914 a546 a197
def w566 := joinWords 0x0 a1720 a915 a546 a197
def w567 := joinWords a1744 a1724 a915 a546 a197
def w568 := joinWords a1744 a1744 a915 a546 a197
def w569 := joinWords 0x0 0x0 a916 a546 a197
def w570 := joinWords a1728 a480 a916 a546 a197
def w571 := joinWords a6 0x0 a918 a728 a199
def w572 := joinWords a6 0x0 a919 a850 a200
def w573 := joinWords a1715 0xff a919 a850 a200
def w574 := joinWords a6 a4 a919 a850 a200
def w575 := joinWords a6 a470 a919 a850 a200
def w576 := joinWords a6 a472 a919 a850 a200
def w577 := joinWords a682 a479 a919 a850 a200
def w578 := joinWords a687 a479 a919 a850 a200
def w579 := joinWords a6 a1729 a920 a850 a200
def w580 := joinWords a682 a1731 a920 a850 a200
def w581 := joinWords a687 a1731 a920 a850 a200
def w582 := joinWords a682 a1742 a920 a850 a200
def w583 := joinWords a687 a1742 a920 a850 a200
def w584 := joinWords a685 a479 a921 a850 a200
def w585 := joinWords a689 a479 a921 a850 a200
def w586 := joinWords a685 a1731 a922 a850 a200
def w587 := joinWords a689 a1742 a922 a850 a200
def w588 := joinWords a687 a1742 a924 a850 a200
def w589 := joinWords 0x0 a472 a925 a883 a201
def w590 := joinWords a43 a472 a925 a883 a201
def w591 := joinWords a1504 0xff a927 a883 a201
def w592 := joinWords a1504 a1721 a928 a883 a201
def w593 := joinWords a1504 a1724 a928 a883 a201
def w594 := joinWords a1511 a1724 a928 a883 a201
def w595 := joinWords a13 0x0 a929 a958 a202
def w596 := joinWords a1715 0xff a930 a1055 a203
def w597 := joinWords a1728 a1732 a931 a1055 a203
def w598 := joinWords a689 a1742 a932 a1055 a203
def w599 := joinWords a1503 0xff a933 a1055 a203
def w600 := joinWords a1506 0xff a935 a1083 a204
def w601 := joinWords a1715 a471 a937 a1272 a205
def w602 := joinWords a1715 a473 a940 a1459 a206
def w603 := joinWords a1716 a1732 a941 a1459 a206
def w604 := joinWords a1744 a473 a942 a1531 a207
def w605 := joinWords 0x0 a1663 a944 a1531 a207
def w606 := joinWords a6 a4 a945 a548 a208
def w607 := joinWords a6 a11 a945 a548 a208
def w608 := joinWords a6 a11 a946 a851 a209
def w609 := joinWords a1728 a480 a949 a549 a210
def w610 := joinWords 0x0 a4 a950 a549 a210
def w611 := joinWords a15 a11 a953 a729 a211
def w612 := joinWords a687 a1742 a954 a852 a212
def w613 := joinWords a1506 a12 a956 a1084 a213
def w614 := joinWords a1716 a1744 a959 a551 a214
def w615 := joinWords a6 a474 a963 a853 a215
def w616 := joinWords 0x0 a470 a964 a884 a216
def w617 := joinWords a43 a474 a964 a884 a216
def w618 := joinWords a1503 a1662 a965 a884 a216
def w619 := joinWords a1744 a475 a966 a1532 a217
def w620 := joinWords 0x0 a1661 a967 a1532 a217
def w621 := joinWords a1713 a1662 a967 a1532 a217
def w622 := joinWords a1744 a1724 a967 a1532 a217
def w623 := joinWords a6 a477 a968 a553 a218
def w624 := joinWords 0x0 a470 a969 a553 a218
def w625 := joinWords 0x0 a1720 a970 a553 a218
def w626 := joinWords a15 a1720 a971 a732 a219
def w627 := joinWords a687 a1742 a972 a854 a220
def w628 := joinWords a1506 a1721 a973 a1085 a221
def w629 := joinWords 0x0 a472 a974 a557 a222
def w630 := joinWords a15 a1723 a975 a736 a223
def w631 := joinWords 0x0 a472 a976 a1086 a224
def w632 := joinWords a1744 a473 a977 a1537 a225
def w633 := joinWords 0x0 a1663 a978 a1537 a225
def w634 := joinWords a6 a1723 a978 a1537 a225
def w635 := joinWords a43 a474 a980 a1087 a226
def w636 := joinWords 0x0 0x0 a981 a1543 a227
def w637 := joinWords a1744 a475 a981 a1543 a227
def w638 := joinWords 0x0 a1661 a982 a1543 a227
def w639 := joinWords 0x0 a1663 a982 a1543 a227
def w640 := joinWords a6 a1720 a982 a1543 a227
def w641 := joinWords a1719 a1744 a983 a562 a229
def w642 := joinWords a1716 a1744 a998 a568 a230
def w643 := joinWords a6 a1731 a999 a855 a231
def w644 := joinWords 0x0 a4 a1000 a885 a232
def w645 := joinWords a43 a1731 a1001 a885 a232
def w646 := joinWords a1503 a10 a1002 a885 a232
def w647 := joinWords a1744 a1732 a1003 a1547 a233
def w648 := joinWords 0x0 a9 a1004 a1547 a233
def w649 := joinWords 0x0 a4 a1005 a1088 a234
def w650 := joinWords a43 a1731 a1006 a1088 a234
def w651 := joinWords 0x0 0x0 a1010 a886 a235
def w652 := joinWords 0x0 a476 a1010 a886 a235
def w653 := joinWords a43 a1742 a1011 a886 a235
def w654 := joinWords a1503 0xff a1012 a886 a235
def w655 := joinWords a1503 a10 a1012 a886 a235
def w656 := joinWords a1511 a1744 a1013 a886 a235
def w657 := joinWords a43 a1742 a1014 a1089 a236
def w658 := joinWords a1503 0xff a1015 a1089 a236
def w659 := joinWords a1503 a10 a1015 a1089 a236
def w660 := joinWords a1505 0xff a1016 a1089 a236
def w661 := joinWords a1505 a10 a1016 a1089 a236
def w662 := joinWords a1511 a1744 a1017 a1089 a236
def w663 := joinWords 0x0 0x0 a1021 a1555 a237
def w664 := joinWords a1713 0xff a1021 a1555 a237
def w665 := joinWords 0x0 a9 a1021 a1555 a237
def w666 := joinWords 0x0 a1667 a1022 a1555 a237
def w667 := joinWords 0x0 a1669 a1022 a1555 a237
def w668 := joinWords 0x0 0x0 a1023 a578 a239
def w669 := joinWords 0x0 0x0 a1025 a578 a239
def w670 := joinWords a6 0x0 a1025 a578 a239
def w671 := joinWords a6 a4 a1025 a578 a239
def w672 := joinWords 0x0 0x0 a1026 a578 a239
def w673 := joinWords a1503 a10 a1026 a578 a239
def w674 := joinWords a686 a19 a1026 a578 a239
def w675 := joinWords a6 a472 a1026 a578 a239
def w676 := joinWords a1503 a1662 a1027 a578 a239
def w677 := joinWords 0x0 a1663 a1027 a578 a239
def w678 := joinWords a1744 a1671 a1027 a578 a239
def w679 := joinWords a688 a1742 a1027 a578 a239
def w680 := joinWords a1737 a1744 a1027 a578 a239
def w681 := joinWords a7 0x0 a1028 a749 a242
def w682 := joinWords a689 a1729 a1029 a856 a243
def w683 := joinWords a689 a1742 a1029 a856 a243
def w684 := joinWords a6 0x0 a1031 a856 a243
def w685 := joinWords a1713 0xff a1031 a856 a243
def w686 := joinWords a6 a4 a1031 a856 a243
def w687 := joinWords a1713 a1730 a1032 a856 a243
def w688 := joinWords a6 0x0 a1033 a856 a243
def w689 := joinWords a6 a470 a1033 a856 a243
def w690 := joinWords a1716 0xff a1035 a887 a244
def w691 := joinWords a1716 a1730 a1036 a887 a244
def w692 := joinWords a685 0x0 a1037 a1056 a245
def w693 := joinWords a1719 0xff a1038 a1090 a246
def w694 := joinWords a43 a1731 a1042 a580 a247
def w695 := joinWords a688 a1729 a1043 a580 a247
def w696 := joinWords a1726 a1730 a1043 a580 a247
def w697 := joinWords a1737 a1730 a1043 a580 a247
def w698 := joinWords a1726 a1739 a1043 a580 a247
def w699 := joinWords a7 a11 a1044 a750 a248
def w700 := joinWords a1716 a12 a1045 a888 a249
def w701 := joinWords a1744 a478 a1046 a1557 a250
def w702 := joinWords 0x0 a1663 a1047 a1557 a250
def w703 := joinWords 0x0 0x0 a1048 a960 a251
def w704 := joinWords 0x0 0x0 a1049 a960 a251
def w705 := joinWords 0x0 a4 a1050 a581 a252
def w706 := joinWords a16 a4 a1050 a581 a252
def w707 := joinWords a16 a11 a1051 a751 a253
def w708 := joinWords a679 a4 a1052 a1057 a254
def w709 := joinWords a685 a4 a1052 a1057 a254
def w710 := joinWords a1713 a12 a1053 a1057 a254
def w711 := joinWords a1719 a12 a1054 a1091 a255
def w712 := joinWords a689 a479 a1060 a889 a256
def w713 := joinWords a1503 a1662 a1061 a889 a256
def w714 := joinWords a1744 a480 a1062 a1558 a257
def w715 := joinWords 0x0 a1661 a1063 a1558 a257
def w716 := joinWords a1503 a1662 a1063 a1558 a257
def w717 := joinWords 0x0 a1663 a1063 a1558 a257
def w718 := joinWords 0x0 a476 a1064 a582 a258
def w719 := joinWords a16 a1729 a1065 a752 a259
def w720 := joinWords 0x0 0x0 a1066 a961 a260
def w721 := joinWords a679 a476 a1067 a1058 a261
def w722 := joinWords a685 a476 a1067 a1058 a261
def w723 := joinWords a1713 a1730 a1068 a1058 a261
def w724 := joinWords a1719 a1730 a1069 a1092 a262
def w725 := joinWords 0x0 0x0 a1070 a962 a263
def w726 := joinWords 0x0 a477 a1071 a583 a264
def w727 := joinWords a16 a477 a1071 a583 a264
def w728 := joinWords 0x0 a1742 a1072 a583 a264
def w729 := joinWords a16 a1742 a1073 a753 a265
def w730 := joinWords a679 a477 a1074 a1059 a266
def w731 := joinWords a1719 a1744 a1075 a1093 a267
def w732 := joinWords 0x0 a1661 a1076 a1559 a268
def w733 := joinWords a689 a1731 a1095 a890 a271
def w734 := joinWords a1744 a1744 a1096 a890 a271
def w735 := joinWords a1744 a1732 a1097 a1561 a272
def w736 := joinWords 0x0 a9 a1098 a1561 a272
def w737 := joinWords a1503 a10 a1098 a1561 a272
def w738 := joinWords 0x0 a1663 a1099 a1561 a272
def w739 := joinWords a1744 a1732 a1100 a1566 a273
def w740 := joinWords a689 a1742 a1104 a891 a274
def w741 := joinWords a1503 0xff a1105 a891 a274
def w742 := joinWords a1503 a10 a1105 a891 a274
def w743 := joinWords a1503 a1662 a1106 a891 a274
def w744 := joinWords a1719 a1744 a1107 a1094 a275
def w745 := joinWords a689 a1742 a1108 a1094 a275
def w746 := joinWords a1719 a1744 a1109 a1094 a275
def w747 := joinWords a1744 a1744 a1112 a1571 a276
def w748 := joinWords a1744 a1744 a1113 a1571 a276
def w749 := joinWords 0x0 0x0 a1115 a1571 a276
def w750 := joinWords a1503 0xff a1115 a1571 a276
def w751 := joinWords 0x0 a9 a1115 a1571 a276
def w752 := joinWords 0x0 a1661 a1116 a1571 a276
def w753 := joinWords a1719 a1744 a1117 a1571 a276
def w754 := joinWords 0x0 0x0 a1118 a596 a278
def w755 := joinWords 0x0 0x0 a1120 a596 a278
def w756 := joinWords 0x0 0x0 a1121 a596 a278
def w757 := joinWords a36 0x0 a1123 a758 a279
def w758 := joinWords a36 0x0 a1126 a1153 a280
def w759 := joinWords a1725 0xff a1126 a1153 a280
def w760 := joinWords a36 0x0 a1127 a1153 a280
def w761 := joinWords a1507 0xff a1128 a1371 a281
def w762 := joinWords a1725 0xff a1128 a1371 a281
def w763 := joinWords a40 0x0 a1129 a1371 a281
def w764 := joinWords a1736 0xff a1129 a1371 a281
def w765 := joinWords a689 a1742 a1130 a1371 a281
def w766 := joinWords a1503 0xff a1131 a1371 a281
def w767 := joinWords a1509 0xff a1132 a1395 a282
def w768 := joinWords a36 0x0 a1136 a605 a283
def w769 := joinWords a36 a11 a1136 a605 a283
def w770 := joinWords a36 0x0 a1137 a605 a283
def w771 := joinWords a36 0x0 a1138 a1154 a284
def w772 := joinWords a1725 0xff a1139 a1280 a285
def w773 := joinWords a1725 0xff a1140 a1372 a286
def w774 := joinWords a36 a11 a1141 a1155 a287
def w775 := joinWords a36 a9 a1142 a612 a288
def w776 := joinWords a36 a11 a1142 a612 a288
def w777 := joinWords a40 0x0 a1143 a612 a288
def w778 := joinWords a1744 a1732 a1144 a612 a288
def w779 := joinWords a40 a9 a1145 a762 a289
def w780 := joinWords a36 a11 a1146 a1156 a290
def w781 := joinWords 0x0 0x0 a1147 a1373 a291
def w782 := joinWords a1509 a10 a1148 a1397 a292
def w783 := joinWords a1509 0xff a1149 a1469 a293
def w784 := joinWords a36 a9 a1150 a615 a294
def w785 := joinWords a40 a9 a1151 a615 a294
def w786 := joinWords a40 a9 a1152 a1374 a295
def w787 := joinWords 0x0 0x0 a1170 a618 a297
def w788 := joinWords a36 0x0 a1170 a618 a297
def w789 := joinWords a36 a1667 a1171 a618 a297
def w790 := joinWords a1744 a480 a1172 a618 a297
def w791 := joinWords a36 a1661 a1174 a766 a298
def w792 := joinWords a36 0x0 a1177 a1157 a299
def w793 := joinWords a36 0x0 a1178 a1281 a300
def w794 := joinWords a1507 0xff a1178 a1281 a300
def w795 := joinWords a1507 a1721 a1179 a1281 a300
def w796 := joinWords a1507 0xff a1180 a1375 a301
def w797 := joinWords a36 0x0 a1182 a620 a302
def w798 := joinWords a36 0x0 a1183 a1158 a303
def w799 := joinWords a43 0x0 a1184 a1204 a304
def w800 := joinWords a1725 0xff a1185 a1470 a305
def w801 := joinWords a1744 0xff a1186 a1584 a306
def w802 := joinWords 0x0 a1663 a1187 a1584 a306
def w803 := joinWords a1744 a1664 a1187 a1584 a306
def w804 := joinWords a36 0x0 a1188 a621 a307
def w805 := joinWords a36 a9 a1188 a621 a307
def w806 := joinWords a36 a1669 a1189 a621 a307
def w807 := joinWords a36 a9 a1190 a622 a308
def w808 := joinWords a36 a11 a1191 a1159 a309
def w809 := joinWords 0x0 0x0 a1192 a1205 a310
def w810 := joinWords a43 a11 a1192 a1205 a310
def w811 := joinWords a1503 a1662 a1193 a1205 a310
def w812 := joinWords a1511 a1666 a1193 a1205 a310
def w813 := joinWords a679 0x0 a1194 a1585 a311
def w814 := joinWords 0x0 a4 a1194 a1585 a311
def w815 := joinWords a1744 a12 a1194 a1585 a311
def w816 := joinWords 0x0 a1661 a1195 a1585 a311
def w817 := joinWords a1744 a1666 a1195 a1585 a311
def w818 := joinWords a36 a1661 a1196 a623 a312
def w819 := joinWords a36 a1667 a1196 a623 a312
def w820 := joinWords a36 a1720 a1196 a623 a312
def w821 := joinWords a40 0x0 a1197 a623 a312
def w822 := joinWords a1744 a480 a1197 a623 a312
def w823 := joinWords a40 a1667 a1198 a623 a312
def w824 := joinWords a40 a1661 a1199 a767 a313
def w825 := joinWords a36 a1720 a1200 a1160 a314
def w826 := joinWords a1744 a480 a1201 a1376 a315
def w827 := joinWords a40 a1667 a1202 a1376 a315
def w828 := joinWords a1509 a1662 a1203 a1399 a316
def w829 := joinWords a36 a1667 a1214 a624 a317
def w830 := joinWords a36 a1729 a1215 a1161 a318
def w831 := joinWords a1503 a10 a1216 a1206 a319
def w832 := joinWords 0x0 0x0 a1217 a1310 a320
def w833 := joinWords a679 0x0 a1218 a1586 a321
def w834 := joinWords a1744 a1730 a1219 a1586 a321
def w835 := joinWords 0x0 a9 a1220 a1586 a321
def w836 := joinWords a1713 a10 a1220 a1586 a321
def w837 := joinWords a1744 a1739 a1221 a1586 a321
def w838 := joinWords a1744 a480 a1222 a625 a322
def w839 := joinWords a40 a1663 a1223 a768 a323
def w840 := joinWords 0x0 0x0 a1224 a1377 a324
def w841 := joinWords a40 0x0 a1224 a1377 a324
def w842 := joinWords a43 0x0 a1225 a1400 a325
def w843 := joinWords a43 a1729 a1226 a1400 a325
def w844 := joinWords a1503 a10 a1227 a1400 a325
def w845 := joinWords a1511 a1739 a1228 a1400 a325
def w846 := joinWords a683 0x0 a1229 a1587 a326
def w847 := joinWords a1744 a1730 a1230 a1587 a326
def w848 := joinWords 0x0 a9 a1231 a1587 a326
def w849 := joinWords a1713 a10 a1231 a1587 a326
def w850 := joinWords a13 a9 a1232 a1587 a326
def w851 := joinWords a43 a1742 a1236 a1207 a327
def w852 := joinWords a1503 0xff a1237 a1207 a327
def w853 := joinWords a1503 a12 a1237 a1207 a327
def w854 := joinWords a1503 a1730 a1238 a1207 a327
def w855 := joinWords a43 a11 a1240 a1401 a328
def w856 := joinWords a43 a1742 a1241 a1401 a328
def w857 := joinWords a1503 0xff a1243 a1401 a328
def w858 := joinWords a1503 a12 a1243 a1401 a328
def w859 := joinWords a1503 a1662 a1244 a1401 a328
def w860 := joinWords a1505 0xff a1245 a1401 a328
def w861 := joinWords a679 0x0 a1246 a1589 a329
def w862 := joinWords a1504 0xff a1246 a1589 a329
def w863 := joinWords 0x0 a4 a1246 a1589 a329
def w864 := joinWords a679 a476 a1246 a1589 a329
def w865 := joinWords 0x0 a477 a1246 a1589 a329
def w866 := joinWords a1744 a12 a1247 a1589 a329
def w867 := joinWords a689 a479 a1247 a1589 a329
def w868 := joinWords a1744 a1744 a1248 a1589 a329
def w869 := joinWords 0x0 0x0 a1250 a1589 a329
def w870 := joinWords a1713 0xff a1250 a1589 a329
def w871 := joinWords 0x0 a11 a1250 a1589 a329
def w872 := joinWords 0x0 a1729 a1251 a1589 a329
def w873 := joinWords a1744 a1744 a1251 a1589 a329
def w874 := joinWords a1717 0xff a1252 a1589 a329
def w875 := joinWords a13 a11 a1252 a1589 a329
def w876 := joinWords 0x0 0x0 a1253 a630 a331
def w877 := joinWords 0x0 0x0 a1255 a630 a331
def w878 := joinWords a36 0x0 a1255 a630 a331
def w879 := joinWords 0x0 0x0 a1256 a630 a331
def w880 := joinWords a1719 a480 a1256 a630 a331
def w881 := joinWords a685 a1742 a1257 a630 a331
def w882 := joinWords a37 0x0 a1259 a770 a334
def w883 := joinWords a687 a1742 a1262 a1162 a335
def w884 := joinWords a689 a1742 a1263 a1162 a335
def w885 := joinWords a36 0x0 a1264 a1162 a335
def w886 := joinWords a1713 0xff a1264 a1162 a335
def w887 := joinWords a36 0x0 a1265 a1162 a335
def w888 := joinWords a1726 0xff a1266 a1208 a336
def w889 := joinWords a1713 0xff a1267 a1378 a337
def w890 := joinWords a1737 0xff a1268 a1402 a338
def w891 := joinWords a36 0x0 a1273 a1163 a339
def w892 := joinWords 0x0 a9 a1274 a638 a340
def w893 := joinWords a37 a9 a1275 a773 a341
def w894 := joinWords a1744 a1739 a1276 a1164 a342
def w895 := joinWords a1726 a10 a1277 a1209 a343
def w896 := joinWords a41 a9 a1278 a775 a344
def w897 := joinWords a1737 a10 a1279 a1403 a345
def w898 := joinWords a36 0x0 a1287 a650 a347
def w899 := joinWords a1744 a1671 a1288 a650 a347
def w900 := joinWords a36 0x0 a1289 a650 a347
def w901 := joinWords a37 a1667 a1290 a779 a348
def w902 := joinWords a1744 a1671 a1293 a1165 a349
def w903 := joinWords a1737 a18 a1297 a654 a350
def w904 := joinWords a37 a1669 a1298 a780 a351
def w905 := joinWords a686 a17 a1299 a1166 a352
def w906 := joinWords a689 a17 a1300 a1210 a353
def w907 := joinWords 0x0 a17 a1301 a1606 a354
def w908 := joinWords a1744 a18 a1301 a1606 a354
def w909 := joinWords 0x0 a1663 a1302 a1606 a354
def w910 := joinWords a1726 a1670 a1302 a1606 a354
def w911 := joinWords a1744 a1670 a1302 a1606 a354
def w912 := joinWords a689 a19 a1303 a1211 a355
def w913 := joinWords a1503 a1662 a1304 a1211 a355
def w914 := joinWords a1744 a20 a1305 a1609 a356
def w915 := joinWords 0x0 a1661 a1306 a1609 a356
def w916 := joinWords a1726 a1671 a1306 a1609 a356
def w917 := joinWords a1744 a1671 a1306 a1609 a356
def w918 := joinWords 0x0 a17 a1307 a657 a357
def w919 := joinWords a41 a1667 a1308 a781 a358
def w920 := joinWords a1737 a1668 a1309 a1404 a359
def w921 := joinWords a689 a1729 a1316 a1212 a360
def w922 := joinWords a1503 a10 a1317 a1212 a360
def w923 := joinWords a1726 a1739 a1318 a1212 a360
def w924 := joinWords a1744 a1739 a1318 a1212 a360
def w925 := joinWords 0x0 a476 a1320 a1611 a361
def w926 := joinWords a1744 a1730 a1321 a1611 a361
def w927 := joinWords 0x0 a9 a1323 a1611 a361
def w928 := joinWords a1503 a10 a1323 a1611 a361
def w929 := joinWords a1726 a1739 a1324 a1611 a361
def w930 := joinWords a1744 a1739 a1324 a1611 a361
def w931 := joinWords a41 a1669 a1328 a782 a362
def w932 := joinWords a689 a1742 a1332 a1213 a363
def w933 := joinWords a1503 0xff a1333 a1213 a363
def w934 := joinWords a1503 a12 a1333 a1213 a363
def w935 := joinWords a1503 a1721 a1334 a1213 a363
def w936 := joinWords a1726 a1744 a1334 a1213 a363
def w937 := joinWords a1505 0xff a1336 a1405 a364
def w938 := joinWords a689 a19 a1337 a1405 a364
def w939 := joinWords a689 a1729 a1338 a1405 a364
def w940 := joinWords a689 a1742 a1338 a1405 a364
def w941 := joinWords a1503 0xff a1340 a1405 a364
def w942 := joinWords a1503 a1662 a1341 a1405 a364
def w943 := joinWords a1505 a10 a1342 a1405 a364
def w944 := joinWords a1737 a1670 a1343 a1405 a364
def w945 := joinWords a1737 a1739 a1343 a1405 a364
def w946 := joinWords a1744 a1744 a1344 a1613 a365
def w947 := joinWords 0x0 0x0 a1345 a1613 a365
def w948 := joinWords a1744 a1730 a1346 a1613 a365
def w949 := joinWords a1744 a1744 a1346 a1613 a365
def w950 := joinWords 0x0 0x0 a1348 a1613 a365
def w951 := joinWords a1726 a1744 a1349 a1613 a365
def w952 := joinWords a1744 a1744 a1349 a1613 a365
def w953 := joinWords a13 a9 a1350 a1613 a365
def w954 := joinWords a1744 a1671 a1351 a1613 a365
def w955 := joinWords a1737 a1744 a1351 a1613 a365
def w956 := joinWords 0x0 0x0 a1352 a658 a370
def w957 := joinWords 0x0 0x0 a1354 a658 a370
def w958 := joinWords 0x0 0x0 a1355 a658 a370
def w959 := joinWords a1719 a480 a1355 a658 a370
def w960 := joinWords a1719 a1732 a1356 a658 a370
def w961 := joinWords a1503 0xff a1358 a1282 a371
def w962 := joinWords a1508 0xff a1359 a1311 a372
def w963 := joinWords a1510 0xff a1360 a1616 a373
def w964 := joinWords a1728 a1732 a1362 a659 a374
def w965 := joinWords a1744 a1732 a1363 a659 a374
def w966 := joinWords a36 0x0 a1364 a659 a374
def w967 := joinWords a36 0x0 a1365 a659 a374
def w968 := joinWords a38 a11 a1366 a783 a375
def w969 := joinWords a36 0x0 a1367 a1167 a376
def w970 := joinWords a1508 a12 a1368 a1312 a377
def w971 := joinWords a42 a11 a1369 a784 a378
def w972 := joinWords a1510 a12 a1370 a1617 a379
def w973 := joinWords 0x0 a470 a1379 a660 a381
def w974 := joinWords a36 0x0 a1381 a660 a381
def w975 := joinWords a38 a1720 a1382 a785 a382
def w976 := joinWords a38 a470 a1384 a1283 a383
def w977 := joinWords a1508 a1721 a1385 a1313 a384
def w978 := joinWords a38 a472 a1386 a1284 a385
def w979 := joinWords 0x0 a472 a1387 a1314 a386
def w980 := joinWords a43 a472 a1387 a1314 a386
def w981 := joinWords a1744 a473 a1388 a1630 a387
def w982 := joinWords 0x0 a1663 a1389 a1630 a387
def w983 := joinWords 0x0 a470 a1390 a1315 a388
def w984 := joinWords a6 a470 a1390 a1315 a388
def w985 := joinWords a43 a474 a1390 a1315 a388
def w986 := joinWords a1503 a1662 a1391 a1315 a388
def w987 := joinWords a1504 a1721 a1391 a1315 a388
def w988 := joinWords a1511 a1724 a1391 a1315 a388
def w989 := joinWords 0x0 0x0 a1392 a1631 a389
def w990 := joinWords a6 a472 a1392 a1631 a389
def w991 := joinWords a1744 a475 a1392 a1631 a389
def w992 := joinWords 0x0 a1661 a1393 a1631 a389
def w993 := joinWords a1713 a1662 a1393 a1631 a389
def w994 := joinWords 0x0 a1663 a1393 a1631 a389
def w995 := joinWords a6 a1720 a1393 a1631 a389
def w996 := joinWords a1744 a1724 a1393 a1631 a389
def w997 := joinWords 0x0 a470 a1394 a661 a390
def w998 := joinWords a42 a1720 a1396 a786 a391
def w999 := joinWords a1510 a1721 a1398 a1632 a392
def w1000 := joinWords 0x0 a4 a1406 a1319 a393
def w1001 := joinWords a6 a4 a1406 a1319 a393
def w1002 := joinWords 0x0 a477 a1406 a1319 a393
def w1003 := joinWords a43 a1731 a1407 a1319 a393
def w1004 := joinWords a1503 a10 a1408 a1319 a393
def w1005 := joinWords a1503 a12 a1408 a1319 a393
def w1006 := joinWords a1504 a12 a1408 a1319 a393
def w1007 := joinWords a1511 a1744 a1409 a1319 a393
def w1008 := joinWords a681 a4 a1410 a1639 a394
def w1009 := joinWords a1744 a1732 a1411 a1639 a394
def w1010 := joinWords 0x0 a9 a1412 a1639 a394
def w1011 := joinWords a1713 a10 a1412 a1639 a394
def w1012 := joinWords a6 a11 a1412 a1639 a394
def w1013 := joinWords 0x0 a1669 a1413 a1639 a394
def w1014 := joinWords a42 a1723 a1414 a787 a395
def w1015 := joinWords 0x0 a4 a1415 a1640 a396
def w1016 := joinWords a1744 a473 a1415 a1640 a396
def w1017 := joinWords a43 a1731 a1416 a1640 a396
def w1018 := joinWords 0x0 a9 a1417 a1640 a396
def w1019 := joinWords a1504 a12 a1417 a1640 a396
def w1020 := joinWords 0x0 a1663 a1418 a1640 a396
def w1021 := joinWords a1505 a10 a1419 a1640 a396
def w1022 := joinWords a1510 a1724 a1420 a1640 a396
def w1023 := joinWords 0x0 0x0 a1421 a1322 a397
def w1024 := joinWords 0x0 a4 a1421 a1322 a397
def w1025 := joinWords a6 a4 a1421 a1322 a397
def w1026 := joinWords 0x0 a11 a1421 a1322 a397
def w1027 := joinWords 0x0 a476 a1421 a1322 a397
def w1028 := joinWords a6 a476 a1421 a1322 a397
def w1029 := joinWords a43 a1742 a1422 a1322 a397
def w1030 := joinWords a1503 0xff a1423 a1322 a397
def w1031 := joinWords a1503 a10 a1423 a1322 a397
def w1032 := joinWords a1511 a1744 a1424 a1322 a397
def w1033 := joinWords a6 a4 a1426 a1643 a398
def w1034 := joinWords 0x0 a470 a1426 a1643 a398
def w1035 := joinWords a1744 a1744 a1427 a1643 a398
def w1036 := joinWords 0x0 0x0 a1428 a1643 a398
def w1037 := joinWords 0x0 a470 a1428 a1643 a398
def w1038 := joinWords a43 a1742 a1429 a1643 a398
def w1039 := joinWords a1744 a1744 a1429 a1643 a398
def w1040 := joinWords 0x0 0x0 a1431 a1643 a398
def w1041 := joinWords a6 0x0 a1431 a1643 a398
def w1042 := joinWords a1504 0xff a1431 a1643 a398
def w1043 := joinWords a1713 0xff a1431 a1643 a398
def w1044 := joinWords a1744 a1744 a1432 a1643 a398
def w1045 := joinWords a1505 0xff a1433 a1643 a398
def w1046 := joinWords a1744 a1724 a1434 a1643 a398
def w1047 := joinWords 0x0 0x0 a1435 a662 a400
def w1048 := joinWords 0x0 0x0 a1436 a662 a400
def w1049 := joinWords 0x0 0x0 a1438 a662 a400
def w1050 := joinWords a6 a470 a1438 a662 a400
def w1051 := joinWords a6 a472 a1438 a662 a400
def w1052 := joinWords 0x0 0x0 a1439 a662 a400
def w1053 := joinWords a684 a19 a1439 a662 a400
def w1054 := joinWords a1718 a20 a1439 a662 a400
def w1055 := joinWords a43 0x0 a1440 a788 a401
def w1056 := joinWords a1503 a1664 a1441 a788 a401
def w1057 := joinWords a6 a4 a1443 a873 a402
def w1058 := joinWords a6 a470 a1443 a873 a402
def w1059 := joinWords 0x0 0x0 a1444 a873 a402
def w1060 := joinWords a6 a472 a1444 a873 a402
def w1061 := joinWords a36 0x0 a1447 a1168 a403
def w1062 := joinWords a688 a1742 a1448 a1168 a403
def w1063 := joinWords a1728 0xff a1450 a1325 a404
def w1064 := joinWords a1713 0xff a1451 a1490 a405
def w1065 := joinWords 0x0 a1663 a1452 a1647 a406
def w1066 := joinWords a1744 0xff a1453 a1647 a406
def w1067 := joinWords a1744 a473 a1453 a1647 a406
def w1068 := joinWords 0x0 0x0 a1455 a663 a407
def w1069 := joinWords a680 a17 a1455 a663 a407
def w1070 := joinWords a684 a1729 a1456 a663 a407
def w1071 := joinWords a36 0x0 a1460 a664 a408
def w1072 := joinWords a38 a4 a1460 a664 a408
def w1073 := joinWords a39 a11 a1461 a789 a409
def w1074 := joinWords a1728 a12 a1462 a1326 a410
def w1075 := joinWords 0x0 a11 a1463 a665 a411
def w1076 := joinWords a1503 a1662 a1464 a790 a412
def w1077 := joinWords a43 a11 a1465 a790 a412
def w1078 := joinWords a689 a19 a1465 a790 a412
def w1079 := joinWords a679 a4 a1466 a1491 a413
def w1080 := joinWords a1744 a12 a1467 a1648 a414
def w1081 := joinWords a1744 a475 a1467 a1648 a414
def w1082 := joinWords 0x0 a1661 a1468 a1648 a414
def w1083 := joinWords a13 0x0 a1471 a979 a415
def w1084 := joinWords 0x0 0x0 a1472 a1007 a416
def w1085 := joinWords a1503 a1664 a1473 a1007 a416
def w1086 := joinWords a43 0x0 a1474 a1007 a416
def w1087 := joinWords a1511 a1664 a1475 a1007 a416
def w1088 := joinWords 0x0 a472 a1476 a1101 a417
def w1089 := joinWords a6 a472 a1476 a1101 a417
def w1090 := joinWords a1503 a1664 a1477 a1101 a417
def w1091 := joinWords a1504 a1724 a1477 a1101 a417
def w1092 := joinWords a43 a472 a1478 a1101 a417
def w1093 := joinWords a679 0x0 a1479 a1649 a418
def w1094 := joinWords 0x0 a1663 a1480 a1649 a418
def w1095 := joinWords a1713 a1664 a1480 a1649 a418
def w1096 := joinWords 0x0 a1663 a1481 a1649 a418
def w1097 := joinWords a1744 0xff a1482 a1649 a418
def w1098 := joinWords a1744 a473 a1482 a1649 a418
def w1099 := joinWords a1744 a1664 a1483 a1649 a418
def w1100 := joinWords a1503 a1664 a1484 a1008 a419
def w1101 := joinWords a689 a17 a1485 a1008 a419
def w1102 := joinWords a1718 a1670 a1486 a1008 a419
def w1103 := joinWords a679 a477 a1487 a1102 a420
def w1104 := joinWords a1744 a478 a1488 a1650 a421
def w1105 := joinWords a1719 a1744 a1489 a1650 a421
def w1106 := joinWords a1503 a1662 a1492 a1009 a422
def w1107 := joinWords a1503 a1666 a1492 a1009 a422
def w1108 := joinWords a1503 a1662 a1493 a1009 a422
def w1109 := joinWords a43 a11 a1494 a1009 a422
def w1110 := joinWords a689 a19 a1494 a1009 a422
def w1111 := joinWords a1719 a20 a1495 a1103 a423
def w1112 := joinWords a689 a479 a1495 a1103 a423
def w1113 := joinWords a1719 a1744 a1496 a1103 a423
def w1114 := joinWords 0x0 a1661 a1498 a1658 a424
def w1115 := joinWords a1503 a1662 a1498 a1658 a424
def w1116 := joinWords a1713 a1662 a1498 a1658 a424
def w1117 := joinWords 0x0 a1665 a1498 a1658 a424
def w1118 := joinWords 0x0 a1661 a1500 a1658 a424
def w1119 := joinWords a1713 a1662 a1500 a1658 a424
def w1120 := joinWords 0x0 a1665 a1500 a1658 a424
def w1121 := joinWords a1744 a20 a1501 a1658 a424
def w1122 := joinWords a1744 a475 a1501 a1658 a424
def w1123 := joinWords a1744 a480 a1501 a1658 a424
def w1124 := joinWords a1744 a1666 a1502 a1658 a424
def w1125 := joinWords a1719 a1744 a1502 a1658 a424
def w1126 := joinWords a38 a470 a1513 a668 a425
def w1127 := joinWords a1737 a20 a1514 a668 a425
def w1128 := joinWords a39 a1729 a1515 a792 a427
def w1129 := joinWords a1728 a1730 a1519 a1327 a428
def w1130 := joinWords a36 0x0 a1533 a1169 a429
def w1131 := joinWords a1503 a1664 a1534 a1233 a430
def w1132 := joinWords a43 0x0 a1535 a1233 a430
def w1133 := joinWords a1511 a1664 a1536 a1233 a430
def w1134 := joinWords 0x0 a472 a1538 a1329 a431
def w1135 := joinWords a6 a472 a1538 a1329 a431
def w1136 := joinWords a1503 a1664 a1539 a1329 a431
def w1137 := joinWords a43 a472 a1540 a1329 a431
def w1138 := joinWords a679 0x0 a1541 a1680 a432
def w1139 := joinWords 0x0 a1663 a1542 a1680 a432
def w1140 := joinWords a1713 a1664 a1542 a1680 a432
def w1141 := joinWords a1744 a473 a1544 a1680 a432
def w1142 := joinWords 0x0 a1663 a1545 a1680 a432
def w1143 := joinWords a1744 a1664 a1545 a1680 a432
def w1144 := joinWords a1744 a1724 a1545 a1680 a432
def w1145 := joinWords a39 a1742 a1546 a796 a433
def w1146 := joinWords a1503 a1664 a1548 a1234 a434
def w1147 := joinWords a689 a17 a1549 a1234 a434
def w1148 := joinWords a679 a477 a1550 a1285 a435
def w1149 := joinWords a679 a477 a1551 a1330 a436
def w1150 := joinWords a1728 a1744 a1552 a1330 a436
def w1151 := joinWords a1744 a1744 a1552 a1330 a436
def w1152 := joinWords a1744 a478 a1553 a1683 a437
def w1153 := joinWords 0x0 a1663 a1554 a1683 a437
def w1154 := joinWords a1728 a1744 a1556 a1683 a437
def w1155 := joinWords a1503 a1662 a1560 a1235 a438
def w1156 := joinWords a1503 a1666 a1560 a1235 a438
def w1157 := joinWords a689 a19 a1562 a1235 a438
def w1158 := joinWords a1503 a1662 a1563 a1235 a438
def w1159 := joinWords a1744 a1671 a1563 a1235 a438
def w1160 := joinWords a1503 a1662 a1564 a1331 a439
def w1161 := joinWords 0x0 a470 a1565 a1331 a439
def w1162 := joinWords a1744 a1744 a1567 a1331 a439
def w1163 := joinWords a1728 a20 a1568 a1331 a439
def w1164 := joinWords a1728 a1744 a1569 a1331 a439
def w1165 := joinWords 0x0 a1661 a1570 a1687 a440
def w1166 := joinWords a1503 a1662 a1570 a1687 a440
def w1167 := joinWords 0x0 a1663 a1570 a1687 a440
def w1168 := joinWords a1728 a1744 a1572 a1687 a440
def w1169 := joinWords a1744 a480 a1573 a1687 a440
def w1170 := joinWords a1744 a1666 a1574 a1687 a440
def w1171 := joinWords a1744 a1671 a1574 a1687 a440
def w1172 := joinWords a1744 a1724 a1574 a1687 a440
def w1173 := joinWords 0x0 a476 a1575 a674 a441
def w1174 := joinWords a1503 a10 a1576 a905 a442
def w1175 := joinWords a1503 a10 a1577 a905 a442
def w1176 := joinWords a679 a476 a1578 a1497 a443
def w1177 := joinWords a679 0x0 a1579 a1690 a444
def w1178 := joinWords a1713 a10 a1579 a1690 a444
def w1179 := joinWords 0x0 a9 a1580 a1690 a444
def w1180 := joinWords a1744 a1730 a1581 a1690 a444
def w1181 := joinWords a1503 a10 a1582 a800 a445
def w1182 := joinWords a1503 a10 a1583 a800 a445
def w1183 := joinWords 0x0 a9 a1588 a1693 a446
def w1184 := joinWords 0x0 a9 a1590 a1693 a446
def w1185 := joinWords a1744 a1730 a1591 a1693 a446
def w1186 := joinWords a1503 a10 a1592 a1018 a447
def w1187 := joinWords a1503 a1739 a1593 a1018 a447
def w1188 := joinWords a1503 a10 a1594 a1018 a447
def w1189 := joinWords a43 a1729 a1595 a1018 a447
def w1190 := joinWords a1511 a1739 a1595 a1018 a447
def w1191 := joinWords a1503 a10 a1596 a1110 a448
def w1192 := joinWords a1504 a12 a1596 a1110 a448
def w1193 := joinWords a1503 a1670 a1597 a1110 a448
def w1194 := joinWords a1503 a10 a1598 a1110 a448
def w1195 := joinWords a1504 a12 a1598 a1110 a448
def w1196 := joinWords a43 a1731 a1599 a1110 a448
def w1197 := joinWords a1511 a1744 a1599 a1110 a448
def w1198 := joinWords a1507 0xff a1600 a1696 a449
def w1199 := joinWords 0x0 a9 a1600 a1696 a449
def w1200 := joinWords a1713 a10 a1600 a1696 a449
def w1201 := joinWords 0x0 a1669 a1601 a1696 a449
def w1202 := joinWords 0x0 a9 a1602 a1696 a449
def w1203 := joinWords a1744 a1730 a1603 a1696 a449
def w1204 := joinWords a1744 a1732 a1603 a1696 a449
def w1205 := joinWords a1503 a10 a1604 a1019 a450
def w1206 := joinWords a1503 a1722 a1605 a1019 a450
def w1207 := joinWords a1503 a10 a1607 a1019 a450
def w1208 := joinWords a689 a1729 a1608 a1019 a450
def w1209 := joinWords a1718 a1739 a1608 a1019 a450
def w1210 := joinWords a1744 a1739 a1608 a1019 a450
def w1211 := joinWords a1719 a1730 a1610 a1111 a451
def w1212 := joinWords a689 a1731 a1610 a1111 a451
def w1213 := joinWords a16 a1742 a1610 a1111 a451
def w1214 := joinWords a1719 a1744 a1610 a1111 a451
def w1215 := joinWords 0x0 a9 a1612 a1699 a452
def w1216 := joinWords a1503 a10 a1612 a1699 a452
def w1217 := joinWords 0x0 a9 a1614 a1699 a452
def w1218 := joinWords a1744 a1730 a1615 a1699 a452
def w1219 := joinWords a1744 a1732 a1615 a1699 a452
def w1220 := joinWords a1719 a1744 a1615 a1699 a452
def w1221 := joinWords a1503 a10 a1618 a1239 a453
def w1222 := joinWords a1503 a1739 a1619 a1239 a453
def w1223 := joinWords a1503 a10 a1620 a1239 a453
def w1224 := joinWords a43 a1729 a1621 a1239 a453
def w1225 := joinWords 0x0 0x0 a1622 a1335 a454
def w1226 := joinWords 0x0 a4 a1622 a1335 a454
def w1227 := joinWords a6 a4 a1622 a1335 a454
def w1228 := joinWords a1503 a10 a1622 a1335 a454
def w1229 := joinWords a1504 a12 a1622 a1335 a454
def w1230 := joinWords a1503 a1670 a1623 a1335 a454
def w1231 := joinWords a6 a4 a1624 a1335 a454
def w1232 := joinWords a1503 a10 a1625 a1335 a454
def w1233 := joinWords a43 a1731 a1626 a1335 a454
def w1234 := joinWords a1511 a1744 a1626 a1335 a454
def w1235 := joinWords a679 0x0 a1627 a1703 a455
def w1236 := joinWords 0x0 a9 a1627 a1703 a455
def w1237 := joinWords a1713 a10 a1627 a1703 a455
def w1238 := joinWords 0x0 a9 a1628 a1703 a455
def w1239 := joinWords a6 a11 a1628 a1703 a455
def w1240 := joinWords a1744 a1732 a1629 a1703 a455
def w1241 := joinWords a1744 a1739 a1629 a1703 a455
def w1242 := joinWords a1503 a10 a1633 a1242 a456
def w1243 := joinWords a1503 a1722 a1634 a1242 a456
def w1244 := joinWords a1503 a10 a1635 a1242 a456
def w1245 := joinWords a689 a1729 a1636 a1242 a456
def w1246 := joinWords a1726 a1739 a1636 a1242 a456
def w1247 := joinWords a1744 a1739 a1636 a1242 a456
def w1248 := joinWords a1728 a1744 a1637 a1339 a457
def w1249 := joinWords a1744 a1744 a1637 a1339 a457
def w1250 := joinWords a1728 a1730 a1638 a1339 a457
def w1251 := joinWords a689 a1731 a1638 a1339 a457
def w1252 := joinWords a39 a1742 a1638 a1339 a457
def w1253 := joinWords 0x0 a9 a1641 a1706 a458
def w1254 := joinWords a1503 a10 a1641 a1706 a458
def w1255 := joinWords a1744 a1732 a1642 a1706 a458
def w1256 := joinWords a1728 a1744 a1644 a1706 a458
def w1257 := joinWords 0x0 a9 a1645 a1706 a458
def w1258 := joinWords a1744 a1730 a1646 a1706 a458
def w1259 := joinWords a1744 a1732 a1646 a1706 a458
def w1260 := joinWords a1726 a1739 a1646 a1706 a458
def w1261 := joinWords a1728 a1744 a1646 a1706 a458
def w1262 := joinWords a1503 a10 a1651 a1425 a459
def w1263 := joinWords a1505 a10 a1651 a1425 a459
def w1264 := joinWords a1507 a10 a1651 a1425 a459
def w1265 := joinWords a1503 a1664 a1652 a1425 a459
def w1266 := joinWords a1503 a1739 a1652 a1425 a459
def w1267 := joinWords a1503 a10 a1653 a1425 a459
def w1268 := joinWords a43 0x0 a1654 a1425 a459
def w1269 := joinWords a1511 a1664 a1655 a1425 a459
def w1270 := joinWords a43 a1729 a1655 a1425 a459
def w1271 := joinWords a1511 a1739 a1655 a1425 a459
def w1272 := joinWords 0x0 0x0 a1656 a1711 a460
def w1273 := joinWords a1504 0xff a1656 a1711 a460
def w1274 := joinWords 0x0 a4 a1656 a1711 a460
def w1275 := joinWords 0x0 a9 a1656 a1711 a460
def w1276 := joinWords a13 a9 a1656 a1711 a460
def w1277 := joinWords a1503 a10 a1656 a1711 a460
def w1278 := joinWords a1505 a10 a1656 a1711 a460
def w1279 := joinWords a1713 a10 a1656 a1711 a460
def w1280 := joinWords a1717 a10 a1656 a1711 a460
def w1281 := joinWords a1504 a12 a1656 a1711 a460
def w1282 := joinWords a1715 a12 a1656 a1711 a460
def w1283 := joinWords 0x0 a472 a1656 a1711 a460
def w1284 := joinWords a38 a472 a1656 a1711 a460
def w1285 := joinWords 0x0 a1663 a1657 a1711 a460
def w1286 := joinWords a13 a1663 a1657 a1711 a460
def w1287 := joinWords a1713 a1664 a1657 a1711 a460
def w1288 := joinWords a1713 a1739 a1657 a1711 a460
def w1289 := joinWords a43 a472 a1659 a1711 a460
def w1290 := joinWords a1744 a473 a1659 a1711 a460
def w1291 := joinWords a1744 a1664 a1660 a1711 a460
def w1292 := joinWords a1511 a1724 a1660 a1711 a460
def w1293 := joinWords a1744 a1730 a1660 a1711 a460
def w1294 := joinWords a43 a1731 a1660 a1711 a460
def w1295 := joinWords a1744 a1732 a1660 a1711 a460
def w1296 := joinWords a1744 a1739 a1660 a1711 a460
def w1297 := joinWords 0x0 a477 a1672 a676 a461
def w1298 := joinWords a1503 a1721 a1673 a802 a462
def w1299 := joinWords a1503 0xff a1674 a802 a462
def w1300 := joinWords a43 a1742 a1675 a802 a462
def w1301 := joinWords a1503 0xff a1676 a906 a463
def w1302 := joinWords a1503 a10 a1676 a906 a463
def w1303 := joinWords a36 0x0 a1677 a906 a463
def w1304 := joinWords a1503 0xff a1678 a906 a463
def w1305 := joinWords a43 a1742 a1679 a906 a463
def w1306 := joinWords a1503 0xff a1681 a1020 a464
def w1307 := joinWords a36 a9 a1681 a1020 a464
def w1308 := joinWords a1503 a12 a1681 a1020 a464
def w1309 := joinWords a1503 a1721 a1682 a1020 a464
def w1310 := joinWords a1503 0xff a1684 a1020 a464
def w1311 := joinWords a689 a1742 a1685 a1020 a464
def w1312 := joinWords 0x0 0x0 a1686 a1114 a465
def w1313 := joinWords a1503 0xff a1686 a1114 a465
def w1314 := joinWords a1503 a10 a1686 a1114 a465
def w1315 := joinWords a1503 0xff a1688 a1114 a465
def w1316 := joinWords a43 a1742 a1689 a1114 a465
def w1317 := joinWords a689 a1742 a1689 a1114 a465
def w1318 := joinWords a1719 a1744 a1689 a1114 a465
def w1319 := joinWords a1503 0xff a1691 a1249 a466
def w1320 := joinWords a1503 a12 a1691 a1249 a466
def w1321 := joinWords a1503 a1721 a1692 a1249 a466
def w1322 := joinWords a1503 0xff a1694 a1249 a466
def w1323 := joinWords a689 a1742 a1695 a1249 a466
def w1324 := joinWords a1726 a1744 a1695 a1249 a466
def w1325 := joinWords 0x0 0x0 a1697 a1347 a467
def w1326 := joinWords a1503 0xff a1697 a1347 a467
def w1327 := joinWords a6 a4 a1697 a1347 a467
def w1328 := joinWords a1503 a10 a1697 a1347 a467
def w1329 := joinWords a689 a1742 a1698 a1347 a467
def w1330 := joinWords a1728 a1744 a1700 a1347 a467
def w1331 := joinWords a1503 0xff a1701 a1347 a467
def w1332 := joinWords a1507 0xff a1701 a1347 a467
def w1333 := joinWords a43 a1742 a1702 a1347 a467
def w1334 := joinWords a689 a1742 a1702 a1347 a467
def w1335 := joinWords a1728 a1744 a1702 a1347 a467
def w1336 := joinWords 0x0 0x0 a1704 a1430 a468
def w1337 := joinWords a1503 0xff a1704 a1430 a468
def w1338 := joinWords a1505 0xff a1704 a1430 a468
def w1339 := joinWords a1503 a10 a1704 a1430 a468
def w1340 := joinWords a1503 a12 a1704 a1430 a468
def w1341 := joinWords a1505 a12 a1704 a1430 a468
def w1342 := joinWords a1503 a1662 a1705 a1430 a468
def w1343 := joinWords a1505 a1662 a1705 a1430 a468
def w1344 := joinWords a1503 a1666 a1705 a1430 a468
def w1345 := joinWords a1505 a1721 a1705 a1430 a468
def w1346 := joinWords a1507 a1721 a1705 a1430 a468
def w1347 := joinWords a1503 a1744 a1705 a1430 a468
def w1348 := joinWords a1503 0xff a1707 a1430 a468
def w1349 := joinWords a689 a17 a1708 a1430 a468
def w1350 := joinWords a689 a19 a1708 a1430 a468
def w1351 := joinWords a689 a1729 a1709 a1430 a468
def w1352 := joinWords a41 a1738 a1709 a1430 a468
def w1353 := joinWords a1737 a1739 a1709 a1430 a468
def w1354 := joinWords a43 a1742 a1709 a1430 a468
def w1355 := joinWords a689 a1742 a1709 a1430 a468
def w1356 := joinWords a1737 a1744 a1709 a1430 a468
def w1357 := joinWords a679 a477 a1710 a1499 a469
def w1358 := joinWords a689 a477 a1710 a1499 a469
def w1359 := joinWords a1713 a1744 a1712 a1499 a469
def w1360 := joinWords a1503 0xff a1733 a1744 a480
def w1361 := joinWords a1507 0xff a1733 a1744 a480
def w1362 := joinWords 0x0 a9 a1733 a1744 a480
def w1363 := joinWords a36 a9 a1733 a1744 a480
def w1364 := joinWords 0x0 a1661 a1734 a1744 a480
def w1365 := joinWords 0x0 a1669 a1734 a1744 a480
def w1366 := joinWords a1503 a1721 a1734 a1744 a480
def w1367 := joinWords 0x0 0x0 a1735 a1744 a480
def w1368 := joinWords 0x0 0x0 a1740 a1744 a480
def w1369 := joinWords a1713 0xff a1740 a1744 a480
def w1370 := joinWords 0x0 a11 a1740 a1744 a480
def w1371 := joinWords a1744 a1744 a1741 a1744 a480
def w1372 := joinWords a1744 a20 a1743 a1744 a480
def w1373 := joinWords a1744 a475 a1743 a1744 a480
def w1374 := joinWords a1744 a1732 a1744 a1744 a480
def w1375 := joinWords a689 a1742 a1744 a1744 a480
def catalogPart0 : List (Bank) := [⟨w369,0,156,5,[w96,w207,w335,w355,w1094,w1098]⟩,⟨w730,48,157,7,[w168,w295,w479,w668,w803,w979]⟩,⟨w767,24,156,5,[w43,w70,w740,w741,w756,w758]⟩,⟨w255,24,156,3,[w1165,w1169,w1364]⟩,⟨w228,0,156,7,[w12,w62,w102,w209,w1186,w1189]⟩,⟨w690,0,156,5,[w11,w439,w572,w669,w856,w857]⟩,⟨w971,12,156,7,[w141,w229,w535,w536,w559,w958]⟩,⟨w890,0,156,7,[w40,w71,w428,w653,w654,w879]⟩]
def catalogPart1 : List (Bank) := [⟨w726,72,160,5,[w244,w283,w567,w668,w817,w907]⟩,⟨w1079,48,157,6,[w153,w236,w481,w644,w1048]⟩,⟨w1079,48,157,6,[w153,w396,w481,w644,w1048]⟩,⟨w350,12,156,5,[w23,w60,w336,w344,w1106,w1110]⟩,⟨w350,12,156,5,[w23,w336,w346,w1106,w1110]⟩,⟨w730,48,157,7,[w168,w244,w295,w479,w725,w803,w979]⟩,⟨w369,0,156,5,[w96,w335,w366,w1094,w1098]⟩,⟨w721,48,157,6,[w244,w446,w668,w817,w983]⟩]
def catalogPart2 : List (Bank) := [⟨w919,0,156,7,[w249,w425,w619,w620,w879,w900]⟩,⟨w611,12,156,5,[w140,w141,w560,w569,w926,w927]⟩,⟨w767,24,156,5,[w43,w70,w740,w741,w760,w1304]⟩,⟨w183,0,156,5,[w39,w109,w150,w169,w1228,w1233]⟩,⟨w726,72,160,5,[w244,w283,w567,w668,w917]⟩,⟨w351,0,156,6,[w15,w62,w344,w1106,w1110]⟩,⟨w47,24,156,3,[w1326,w1334,w1360]⟩,⟨w690,0,156,5,[w11,w439,w684,w856,w857,w1042]⟩]
def catalogPart3 : List (Bank) := [⟨w228,0,156,6,[w62,w102,w1186,w1189,w1196,w1308]⟩,⟨w117,0,156,3,[w1275,w1295,w1362]⟩,⟨w32,12,156,3,[w1337,w1355,w1360]⟩,⟨w699,0,156,5,[w83,w551,w697,w847,w848]⟩,⟨w131,0,156,5,[w11,w12,w83,w104,w1270,w1271]⟩,⟨w228,0,156,6,[w12,w209,w1186,w1189,w1200,w1208]⟩,⟨w709,0,157,7,[w154,w168,w480,w668,w833,w1001]⟩,⟨w146,24,156,3,[w1253,w1259,w1362]⟩]
def catalogPart4 : List (Bank) := [⟨w726,72,160,6,[w244,w567,w668,w817,w907]⟩,⟨w370,0,156,6,[w89,w209,w1094,w1097,w1098]⟩,⟨w971,12,156,6,[w141,w535,w536,w735,w958]⟩,⟨w514,0,156,5,[w251,w426,w448,w989,w991,w992]⟩,⟨w890,0,156,6,[w40,w653,w654,w740,w879]⟩,⟨w275,12,156,5,[w52,w247,w259,w1155,w1157]⟩,⟨w501,0,156,7,[w39,w154,w448,w466,w1003,w1004]⟩,⟨w183,0,156,5,[w39,w109,w177,w1228,w1233,w1237]⟩]
def catalogPart5 : List (Bank) := [⟨w824,24,156,5,[w250,w714,w715,w1082]⟩,⟨w613,12,156,7,[w140,w154,w569,w581,w921,w922]⟩,⟨w166,12,156,5,[w28,w140,w161,w1242,w1245,w1320]⟩,⟨w890,0,156,6,[w71,w428,w654,w656,w657,w879]⟩,⟨w998,12,156,7,[w249,w506,w507,w509,w557,w958]⟩,⟨w721,48,157,5,[w244,w261,w446,w668,w817,w983]⟩,⟨w189,36,156,3,[w1215,w1219,w1362]⟩,⟨w228,0,156,6,[w12,w102,w1186,w1189,w1200,w1308]⟩]
def catalogPart6 : List (Bank) := [⟨w779,24,156,5,[w143,w735,w736,w1184]⟩,⟨w710,48,157,6,[w153,w171,w464,w672,w837,w1000]⟩,⟨w824,24,156,5,[w250,w714,w752,w756,w788]⟩,⟨w710,48,157,6,[w153,w173,w464,w672,w834,w1000]⟩,⟨w901,0,156,5,[w436,w637,w788,w1118]⟩,⟨w1148,48,157,6,[w206,w306,w482,w631,w1047]⟩,⟨w700,0,156,7,[w11,w83,w473,w574,w843,w844]⟩,⟨w183,0,156,6,[w39,w109,w150,w169,w1233]⟩]
def catalogPart7 : List (Bank) := [⟨w824,24,156,5,[w250,w714,w715,w747,w756,w818]⟩,⟨w58,36,156,3,[w1313,w1317,w1360]⟩,⟨w757,36,156,3,[w748,w749,w1368]⟩,⟨w510,96,163,3,[w432,w447]⟩,⟨w710,48,157,6,[w153,w171,w464,w673,w834,w1000]⟩,⟨w319,0,156,7,[w50,w86,w171,w248,w290,w1131,w1137]⟩,⟨w726,72,160,6,[w244,w283,w567,w817,w907]⟩,⟨w693,0,156,7,[w40,w50,w429,w672,w851,w852]⟩]
def catalogPart8 : List (Bank) := [⟨w707,0,156,7,[w141,w171,w551,w672,w834,w835]⟩,⟨w624,108,163,3,[w561,w568]⟩,⟨w275,12,156,6,[w24,w48,w247,w259,w1155]⟩,⟨w1357,48,157,8,[w79,w236,w295,w382,w479,w589,w840]⟩,⟨w514,0,156,5,[w246,w249,w426,w448,w991,w992]⟩,⟨w709,0,157,6,[w154,w168,w481,w668,w833,w1001]⟩,⟨w721,48,157,5,[w261,w446,w668,w817,w1027]⟩,⟨w726,72,160,5,[w283,w567,w668,w817,w925]⟩]
def catalogPart9 : List (Bank) := [⟨w721,48,157,6,[w244,w261,w446,w817,w983]⟩,⟨w205,12,156,5,[w27,w60,w194,w1205,w1208]⟩,⟨w318,0,157,6,[w100,w168,w244,w298,w1135,w1138]⟩,⟨w339,36,156,3,[w1114,w1123,w1364]⟩,⟨w730,48,157,7,[w168,w479,w668,w803,w979,w1151]⟩,⟨w709,0,157,6,[w154,w168,w480,w668,w833,w1007]⟩,⟨w183,0,156,5,[w39,w109,w150,w169,w1228,w1234]⟩,⟨w225,0,156,5,[w108,w1191,w1196,w1200]⟩]
def catalogPart10 : List (Bank) := [⟨w205,12,156,5,[w27,w1205,w1208,w1308]⟩,⟨w378,0,157,6,[w99,w206,w334,w361,w1089,w1093]⟩,⟨w779,24,156,5,[w232,w735,w736,w756,w775]⟩,⟨w767,24,156,5,[w74,w740,w741,w756,w761]⟩,⟨w225,0,156,5,[w56,w215,w223,w1191,w1196]⟩,⟨w708,48,157,5,[w153,w481,w668,w837,w1024]⟩,⟨w205,12,156,5,[w68,w188,w204,w1205,w1208]⟩,⟨w708,48,157,5,[w153,w168,w668,w930,w1000]⟩]
def catalogPart11 : List (Bank) := [⟨w228,0,156,6,[w12,w62,w209,w1186,w1190,w1208]⟩,⟨w519,0,156,7,[w246,w284,w448,w462,w981,w982]⟩,⟨w1079,48,157,7,[w153,w396,w644,w734,w1048]⟩,⟨w628,12,156,7,[w247,w262,w569,w578,w912,w913]⟩,⟨w1079,48,157,7,[w153,w236,w481,w734,w1048]⟩,⟨w998,12,156,6,[w249,w506,w507,w547,w714,w958]⟩,⟨w919,0,156,6,[w249,w619,w620,w666,w714,w879]⟩,⟨w313,0,156,5,[w97,w246,w281,w1141,w1167]⟩]
def catalogPart12 : List (Bank) := [⟨w275,12,156,5,[w24,w247,w259,w1157,w1166]⟩,⟨w228,0,156,6,[w62,w102,w209,w1186,w1190,w1196]⟩,⟨w313,0,156,6,[w97,w169,w246,w281,w1139]⟩,⟨w571,12,156,3,[w949,w950,w1368]⟩,⟨w225,0,156,5,[w108,w193,w207,w1191,w1196]⟩,⟨w722,0,157,6,[w262,w445,w668,w813,w864,w988]⟩,⟨w727,0,160,6,[w284,w554,w668,w814,w865,w911]⟩,⟨w275,12,156,6,[w24,w48,w247,w259,w1157]⟩]
def catalogPart13 : List (Bank) := [⟨w313,0,156,5,[w174,w246,w281,w1139,w1141]⟩,⟨w275,12,156,5,[w24,w48,w260,w1155,w1157,w1350]⟩,⟨w131,0,156,5,[w14,w83,w104,w1262,w1270,w1294]⟩,⟨w319,0,156,7,[w16,w50,w171,w248,w290,w1131,w1147]⟩,⟨w380,0,156,8,[w16,w62,w85,w209,w1085,w1086]⟩,⟨w968,12,156,5,[w188,w539,w540,w563,w966]⟩,⟨w699,0,156,5,[w83,w475,w671,w847,w848,w1295]⟩,⟨w630,12,156,7,[w140,w284,w569,w609,w908,w909]⟩]
def catalogPart14 : List (Bank) := [⟨w1079,48,157,7,[w396,w481,w644,w649,w1048]⟩,⟨w1079,48,157,7,[w236,w481,w500,w644,w1048]⟩,⟨w690,0,156,5,[w11,w572,w679,w856,w857,w940]⟩,⟨w451,0,156,3,[w1039,w1040,w1368]⟩,⟨w350,12,156,5,[w23,w60,w345,w1106,w1110,w1309]⟩,⟨w380,0,156,7,[w62,w85,w338,w357,w1086,w1107]⟩,⟨w380,0,156,7,[w16,w209,w338,w357,w1086,w1095]⟩,⟨w890,0,156,6,[w40,w71,w654,w740,w879]⟩]
def catalogPart15 : List (Bank) := [⟨w971,12,156,6,[w141,w229,w536,w735,w958]⟩,⟨w275,12,156,5,[w24,w48,w247,w259,w1159]⟩,⟨w125,48,157,4,[w81,w101,w1291]⟩,⟨w516,0,156,7,[w39,w262,w448,w454,w985,w986]⟩,⟨w225,0,156,5,[w56,w108,w207,w223,w1191,w1196]⟩,⟨w519,0,156,7,[w311,w448,w462,w981,w982,w1013]⟩,⟨w225,0,156,5,[w135,w192,w207,w1191,w1196]⟩,⟨w628,12,156,7,[w272,w569,w578,w912,w913,w935]⟩]
def catalogPart16 : List (Bank) := [⟨w971,12,156,6,[w229,w536,w539,w559,w964]⟩,⟨w186,0,156,7,[w12,w50,w103,w171,w1221,w1224]⟩,⟨w125,48,157,4,[w81,w1283,w1291]⟩,⟨w350,12,156,5,[w60,w343,w344,w1106,w1110]⟩,⟨w369,0,156,5,[w207,w354,w355,w1094,w1098]⟩,⟨w205,12,156,5,[w60,w191,w192,w1205,w1208]⟩,⟨w457,0,156,5,[w42,w430,w448,w1029,w1030,w1039]⟩,⟨w718,96,163,5,[w446,w668,w873,w954]⟩]
def catalogPart17 : List (Bank) := [⟨w718,96,163,5,[w552,w668,w873,w1037]⟩,⟨w708,48,157,7,[w481,w668,w837,w1000,w1024]⟩,⟨w708,48,157,7,[w168,w481,w668,w930,w1000]⟩,⟨w228,0,156,7,[w12,w62,w102,w209,w226,w1186]⟩,⟨w317,48,157,4,[w101,w168,w291,w1134,w1143]⟩,⟨w600,12,156,5,[w48,w583,w595,w932,w933]⟩,⟨w1176,48,157,6,[w243,w332,w446,w616,w1048]⟩,⟨w888,0,156,5,[w56,w438,w657,w758,w1315]⟩]
def catalogPart18 : List (Bank) := [⟨w225,0,156,5,[w56,w108,w207,w1191,w1294]⟩,⟨w166,12,156,5,[w28,w48,w140,w1242,w1351]⟩,⟨w228,0,156,7,[w12,w62,w102,w1186,w1189,w1192]⟩,⟨w228,0,156,7,[w12,w102,w209,w1186,w1189,w1209]⟩,⟨w255,24,156,3,[w254,w1169]⟩,⟨w228,0,156,7,[w12,w62,w102,w209,w227,w1189]⟩,⟨w709,0,157,7,[w168,w480,w481,w668,w833,w1001]⟩,⟨w709,0,157,7,[w168,w480,w668,w833,w1001,w1007]⟩]
def catalogPart19 : List (Bank) := [⟨w166,12,156,5,[w28,w48,w152,w1242,w1245,w1258]⟩,⟨w380,0,156,7,[w16,w62,w85,w1085,w1086,w1107,w1187]⟩,⟨w1176,48,157,6,[w243,w261,w446,w616,w1048]⟩,⟨w380,0,156,7,[w16,w85,w209,w1085,w1086,w1095,w1187]⟩,⟨w895,0,156,6,[w56,w476,w650,w659,w771,w1194]⟩,⟨w350,12,156,6,[w60,w1106,w1110,w1113]⟩,⟨w369,0,156,6,[w207,w1094,w1098,w1105]⟩,⟨w708,48,157,6,[w153,w481,w668,w1000,w1241]⟩]
def catalogPart20 : List (Bank) := [⟨w708,48,157,6,[w153,w481,w668,w705,w1000]⟩,⟨w225,0,156,6,[w56,w108,w192,w207,w1196]⟩,⟨w131,0,156,5,[w11,w12,w116,w1262,w1270,w1351]⟩,⟨w1297,72,160,6,[w332,w491,w567,w1048]⟩,⟨w721,48,157,5,[w244,w261,w446,w668,w996]⟩,⟨w970,12,156,6,[w188,w538,w541,w586,w771,w1207]⟩,⟨w350,12,156,5,[w23,w60,w336,w1106,w1350]⟩,⟨w314,0,156,6,[w90,w171,w281,w1139,w1141]⟩]
def catalogPart21 : List (Bank) := [⟨w313,0,156,5,[w97,w169,w246,w1139,w1290]⟩,⟨w1129,0,156,8,[w62,w324,w325,w338,w433,w575]⟩,⟨w1176,48,157,7,[w243,w446,w616,w902,w1048]⟩,⟨w1176,48,157,7,[w243,w446,w616,w983,w1048]⟩,⟨w721,48,157,4,[w244,w261,w446,w817,w1161]⟩,⟨w693,0,156,7,[w40,w50,w688,w851,w852,w932]⟩,⟨w707,0,156,7,[w141,w171,w696,w834,w835,w1009]⟩,⟨w235,12,156,6,[w26,w76,w229,w1181,w1208]⟩]
def catalogPart22 : List (Bank) := [⟨w131,0,156,4,[w14,w116,w1262,w1270]⟩,⟨w708,48,157,6,[w153,w168,w481,w668,w832]⟩,⟨w708,48,157,6,[w80,w153,w668,w837,w1000]⟩,⟨w1145,0,156,8,[w209,w304,w305,w338,w469,w1051]⟩,⟨w1129,0,156,8,[w62,w324,w325,w338,w575,w1053]⟩,⟨w515,48,158,5,[w447,w996,w1036,w1172]⟩,⟨w890,0,156,7,[w40,w428,w653,w654,w879,w887]⟩,⟨w457,0,156,5,[w39,w40,w450,w1023,w1029,w1030]⟩]
def catalogPart23 : List (Bank) := [⟨w228,0,156,7,[w12,w102,w136,w221,w1186,w1189]⟩,⟨w228,0,156,7,[w12,w102,w200,w217,w1186,w1189]⟩,⟨w380,0,156,7,[w16,w62,w85,w209,w1086,w1187,w1268]⟩,⟨w968,12,156,5,[w188,w539,w563,w768,w1217]⟩,⟨w721,48,157,6,[w446,w668,w817,w873,w983]⟩,⟨w600,12,156,5,[w40,w48,w569,w933,w1329]⟩,⟨w498,0,156,5,[w141,w169,w448,w1010,w1255]⟩,⟨w225,0,156,6,[w56,w108,w192,w207,w1191]⟩]
def catalogPart24 : List (Bank) := [⟨w890,0,156,7,[w40,w71,w653,w654,w879,w887]⟩,⟨w369,0,156,6,[w96,w1094,w1098,w1122]⟩,⟨w700,0,156,7,[w11,w473,w574,w695,w843,w844]⟩,⟨w971,12,156,7,[w141,w535,w536,w559,w958,w967]⟩,⟨w380,0,156,8,[w16,w62,w85,w1085,w1086,w1187]⟩,⟨w350,12,156,6,[w23,w1106,w1110,w1121]⟩,⟨w700,0,156,7,[w83,w473,w574,w686,w843,w844]⟩,⟨w380,0,156,8,[w16,w85,w209,w1085,w1086,w1187]⟩]
def catalogPart25 : List (Bank) := [⟨w613,12,156,7,[w154,w164,w569,w581,w921,w922]⟩,⟨w501,0,156,7,[w154,w181,w448,w466,w1003,w1004]⟩,⟨w516,0,156,7,[w39,w262,w424,w448,w985,w993]⟩,⟨w120,0,156,4,[w82,w98,w1290]⟩,⟨w35,12,156,4,[w10,w25,w1350]⟩,⟨w228,0,156,7,[w12,w62,w102,w209,w1186,w1190]⟩,⟨w709,0,157,7,[w154,w168,w480,w481,w668,w833]⟩,⟨w709,0,157,7,[w154,w168,w668,w833,w1001,w1007]⟩]
def catalogPart26 : List (Bank) := [⟨w600,12,156,5,[w40,w48,w588,w932,w933,w1329]⟩,⟨w626,12,156,7,[w249,w569,w570,w914,w915]⟩,⟨w498,0,156,5,[w169,w468,w494,w1009,w1010]⟩,⟨w228,0,156,6,[w62,w102,w219,w1186,w1189]⟩,⟨w1074,0,156,7,[w62,w399,w400,w574,w1188,w1209]⟩,⟨w498,0,156,5,[w172,w448,w468,w1009,w1010,w1039]⟩,⟨w186,0,156,7,[w12,w50,w179,w1221,w1224,w1245]⟩,⟨w972,12,156,7,[w532,w533,w537,w542,w580,w958]⟩]
def catalogPart27 : List (Bank) := [⟨w1074,0,156,7,[w209,w399,w400,w472,w1188,w1195]⟩,⟨w228,0,156,6,[w12,w203,w209,w1186,w1189]⟩,⟨w186,0,156,7,[w103,w162,w171,w1221,w1224,w1233]⟩,⟨w897,0,156,7,[w465,w645,w646,w655,w661,w879]⟩,⟨w319,0,156,7,[w16,w50,w86,w171,w294,w1132,w1133]⟩,⟨w319,0,156,7,[w16,w50,w86,w171,w290,w1132,w1222]⟩,⟨w319,0,156,7,[w16,w50,w86,w171,w1132,w1222,w1268]⟩,⟨w728,72,160,6,[w283,w555,w677,w907,w1170]⟩]
def catalogPart28 : List (Bank) := [⟨w723,48,157,6,[w261,w422,w676,w983,w1170]⟩,⟨w451,0,156,3,[w442,w1039]⟩,⟨w340,0,156,4,[w333,w1114,w1122]⟩,⟨w228,0,156,7,[w62,w102,w200,w209,w1186,w1189]⟩,⟨w971,12,156,7,[w141,w229,w535,w536,w958,w967]⟩,⟨w228,0,156,7,[w12,w62,w209,w221,w1186,w1189]⟩,⟨w313,0,156,6,[w169,w281,w1139,w1141,w1286]⟩,⟨w708,48,157,6,[w168,w481,w668,w837,w1249]⟩]
def catalogPart29 : List (Bank) := [⟨w708,48,157,6,[w168,w668,w837,w1000,w1249]⟩,⟨w726,72,160,6,[w244,w283,w567,w907,w917]⟩,⟨w708,48,157,6,[w153,w481,w837,w1000,w1241]⟩,⟨w132,0,156,7,[w11,w19,w87,w1265,w1268]⟩,⟨w726,72,160,6,[w244,w567,w668,w907,w917]⟩,⟨w721,48,157,6,[w244,w261,w446,w983,w996]⟩,⟨w708,48,157,6,[w153,w168,w481,w705,w1000]⟩,⟨w132,0,156,7,[w16,w83,w104,w1265,w1268]⟩]
def catalogPart30 : List (Bank) := [⟨w721,48,157,6,[w244,w446,w668,w983,w996]⟩,⟨w350,12,156,6,[w23,w60,w348,w1106]⟩,⟨w32,12,156,3,[w10,w1336,w1337]⟩,⟨w117,0,156,3,[w82,w1272,w1275]⟩,⟨w32,12,156,3,[w31,w1336,w1355]⟩,⟨w351,0,156,6,[w15,w62,w1106,w1109,w1110]⟩,⟨w730,48,157,6,[w297,w479,w668,w803,w979]⟩,⟨w183,0,156,5,[w109,w151,w169,w1228,w1233,w1294]⟩]
def catalogPart31 : List (Bank) := [⟨w730,48,157,6,[w168,w297,w479,w668,w979]⟩,⟨w131,0,156,5,[w11,w12,w83,w104,w1262,w1271]⟩,⟨w228,0,156,6,[w62,w209,w1186,w1196,w1208]⟩,⟨w370,0,156,6,[w89,w209,w367,w1094,w1098]⟩,⟨w241,0,156,6,[w71,w107,w237,w1174,w1196,w1233]⟩,⟨w370,0,156,6,[w89,w1094,w1098,w1117]⟩,⟨w313,0,156,5,[w97,w169,w246,w281,w1144]⟩,⟨w711,0,156,7,[w50,w154,w171,w463,w672,w836,w1003]⟩]
def catalogPart32 : List (Bank) := [⟨w711,0,156,7,[w50,w154,w171,w574,w672,w853,w921]⟩,⟨w319,0,156,8,[w16,w50,w86,w171,w1131,w1132]⟩,⟨w341,12,156,4,[w333,w1114,w1121]⟩,⟨w708,48,157,6,[w153,w168,w500,w668,w837]⟩,⟨w708,48,157,6,[w153,w168,w668,w837,w1015]⟩,⟨w730,48,157,7,[w168,w295,w479,w518,w668,w803]⟩,⟨w275,12,156,6,[w48,w259,w1155,w1157,w1343]⟩,⟨w730,48,157,7,[w168,w295,w668,w803,w979,w1002]⟩]
def catalogPart33 : List (Bank) := [⟨w132,0,156,7,[w11,w16,w87,w124,w1265,w1268]⟩,⟨w380,0,156,8,[w16,w62,w85,w360,w1085,w1086]⟩,⟨w1297,72,160,7,[w491,w567,w817,w1048]⟩,⟨w132,0,156,7,[w16,w83,w87,w124,w1265,w1268]⟩,⟨w730,48,157,7,[w168,w295,w479,w668,w726,w979]⟩,⟨w1176,48,157,7,[w446,w616,w817,w1048]⟩,⟨w519,0,156,7,[w169,w284,w448,w462,w981,w994]⟩,⟨w571,12,156,3,[w564,w949]⟩]
def catalogPart34 : List (Bank) := [⟨w117,0,156,3,[w112,w1295]⟩,⟨w318,0,157,7,[w100,w168,w244,w290,w298,w1138]⟩,⟨w318,0,157,7,[w168,w244,w290,w298,w1135,w1138]⟩,⟨w380,0,156,7,[w16,w62,w85,w209,w338,w1084,w1087]⟩,⟨w58,36,156,3,[w55,w1312,w1313]⟩,⟨w767,24,156,5,[w43,w70,w72,w740,w741]⟩,⟨w205,12,156,5,[w27,w60,w188,w204,w1205,w1208]⟩,⟨w514,0,156,7,[w249,w448,w449,w991,w992]⟩]
def catalogPart35 : List (Bank) := [⟨w699,0,156,5,[w475,w607,w669,w847,w848]⟩,⟨w1074,0,156,7,[w62,w399,w400,w574,w650,w1070]⟩,⟨w1074,0,156,7,[w209,w399,w400,w472,w538,w1057]⟩,⟨w690,0,156,5,[w453,w572,w669,w856,w857]⟩,⟨w183,0,156,5,[w39,w109,w150,w169,w1233,w1234]⟩,⟨w166,12,156,5,[w28,w48,w140,w150,w1245,w1247]⟩,⟨w700,0,156,6,[w11,w83,w473,w686,w843,w845]⟩,⟨w700,0,156,6,[w11,w83,w574,w695,w843,w845]⟩]
def catalogPart36 : List (Bank) := [⟨w724,0,156,7,[w50,w262,w421,w575,w810,w854,w1158]⟩,⟨w319,0,156,7,[w50,w86,w171,w290,w1132,w1137,w1222]⟩,⟨w319,0,156,7,[w16,w50,w171,w290,w1132,w1147,w1222]⟩,⟨w721,48,157,6,[w446,w668,w817,w983,w1161]⟩,⟨w721,48,157,6,[w446,w668,w678,w817,w983]⟩,⟨w455,48,158,3,[w432,w447]⟩,⟨w166,12,156,5,[w28,w48,w140,w150,w1242,w1247]⟩,⟨w369,0,156,5,[w96,w207,w335,w1094,w1290]⟩]
def catalogPart37 : List (Bank) := [⟨w711,0,156,7,[w50,w171,w463,w672,w831,w843,w1003]⟩,⟨w711,0,156,7,[w50,w171,w574,w672,w831,w843,w921]⟩,⟨w275,12,156,5,[w24,w48,w247,w1155,w1350]⟩,⟨w380,0,156,7,[w62,w85,w1085,w1092,w1187]⟩,⟨w351,0,156,6,[w15,w1106,w1110,w1116]⟩,⟨w380,0,156,7,[w16,w209,w1085,w1101,w1187]⟩,⟨w711,0,156,7,[w50,w154,w171,w463,w1003,w1223]⟩,⟨w711,0,156,7,[w50,w154,w171,w574,w921,w1223]⟩]
def catalogPart38 : List (Bank) := [⟨w779,24,156,5,[w143,w735,w751,w756,w768]⟩,⟨w767,24,156,5,[w43,w740,w750,w756,w758]⟩,⟨w317,48,157,4,[w101,w168,w244,w1134,w1291]⟩,⟨w510,96,163,3,[w432,w1036]⟩,⟨w710,48,157,6,[w153,w171,w464,w672,w834,w1000]⟩,⟨w228,0,156,7,[w12,w62,w102,w1186,w1189,w1203]⟩,⟨w708,48,157,6,[w153,w168,w481,w837,w1249]⟩,⟨w708,48,157,6,[w153,w168,w481,w500,w837]⟩]
def catalogPart39 : List (Bank) := [⟨w700,0,156,7,[w11,w83,w473,w695,w843,w844]⟩,⟨w708,48,157,6,[w153,w168,w837,w1000,w1249]⟩,⟨w708,48,157,6,[w153,w168,w837,w1000,w1015]⟩,⟨w700,0,156,7,[w11,w83,w574,w686,w843,w844]⟩,⟨w629,72,161,5,[w568,w917,w947,w1171]⟩,⟨w275,12,156,6,[w48,w52,w259,w1155,w1157]⟩,⟨w313,0,156,6,[w169,w174,w281,w1139,w1141]⟩,⟨w919,0,156,7,[w425,w619,w620,w637,w879]⟩]
def catalogPart40 : List (Bank) := [⟨w721,48,157,6,[w446,w668,w720,w817,w983]⟩,⟨w501,0,156,7,[w39,w154,w181,w448,w1003,w1004]⟩,⟨w228,0,156,7,[w12,w62,w102,w227,w1186,w1189]⟩,⟨w34,12,156,4,[w10,w1339,w1351]⟩,⟨w1074,0,156,8,[w62,w399,w400,w574,w1070]⟩,⟨w613,12,156,7,[w140,w154,w164,w569,w921,w922]⟩,⟨w1074,0,156,8,[w209,w399,w400,w472,w1057]⟩,⟨w118,0,156,4,[w82,w1277,w1294]⟩]
def catalogPart41 : List (Bank) := [⟨w380,0,156,8,[w16,w85,w209,w360,w1085,w1086]⟩,⟨w132,0,156,7,[w11,w83,w87,w1266,w1268]⟩,⟨w132,0,156,7,[w11,w16,w83,w1266,w1268]⟩,⟨w47,24,156,3,[w46,w1334]⟩,⟨w791,36,156,5,[w732,w755,w790,w1123]⟩,⟨w1129,0,156,7,[w62,w323,w324,w325,w338,w433,w1058]⟩,⟨w1129,0,156,7,[w62,w323,w324,w325,w338,w575,w1053]⟩,⟨w183,0,156,5,[w39,w109,w150,w169,w1225]⟩]
def catalogPart42 : List (Bank) := [⟨w1129,0,156,7,[w62,w324,w325,w326,w338,w433,w1058]⟩,⟨w721,48,157,4,[w244,w261,w678,w817,w983]⟩,⟨w1129,0,156,7,[w62,w324,w325,w326,w338,w575,w1053]⟩,⟨w1129,0,156,7,[w62,w324,w325,w338,w433,w635,w976,w1049]⟩,⟨w1145,0,156,7,[w209,w304,w305,w338,w520,w554,w903,w1049]⟩,⟨w380,0,156,7,[w62,w85,w209,w1085,w1086,w1091,w1187]⟩,⟨w380,0,156,7,[w16,w62,w209,w1085,w1086,w1102,w1187]⟩,⟨w824,24,156,5,[w250,w383,w714,w715]⟩]
def catalogPart43 : List (Bank) := [⟨w975,12,156,5,[w525,w526,w641,w788,w957]⟩,⟨w901,0,156,5,[w529,w637,w638,w788,w877]⟩,⟨w610,72,161,3,[w947,w952,w1367]⟩,⟨w998,12,156,6,[w386,w506,w507,w714,w958]⟩,⟨w919,0,156,6,[w385,w619,w620,w714,w879]⟩,⟨w1074,0,156,7,[w62,w399,w400,w574,w774,w1070]⟩,⟨w380,0,156,7,[w62,w85,w1085,w1086,w1092,w1196]⟩,⟨w1074,0,156,7,[w399,w400,w403,w574,w1070]⟩]
def catalogPart44 : List (Bank) := [⟨w455,48,158,3,[w1036,w1044,w1371]⟩,⟨w1074,0,156,7,[w209,w399,w400,w472,w772,w1057]⟩,⟨w380,0,156,7,[w16,w209,w1085,w1086,w1101,w1208]⟩,⟨w1074,0,156,7,[w399,w400,w411,w472,w1057]⟩,⟨w275,12,156,5,[w24,w48,w260,w274,w1157]⟩,⟨w225,0,156,5,[w56,w108,w192,w1196,w1314]⟩,⟨w205,12,156,5,[w27,w188,w192,w1208,w1216]⟩,⟨w122,48,157,3,[w1274,w1296]⟩]
def catalogPart45 : List (Bank) := [⟨w975,12,156,5,[w525,w562,w788,w1118]⟩,⟨w122,48,157,3,[w81,w115]⟩,⟨w319,0,156,7,[w16,w50,w86,w171,w294,w1131,w1133]⟩,⟨w501,0,156,6,[w39,w181,w448,w466,w1004,w1007]⟩,⟨w613,12,156,6,[w140,w164,w569,w581,w922,w924]⟩,⟨w1063,0,156,6,[w62,w410,w437,w657,w856,w1049]⟩,⟨w709,0,157,6,[w154,w168,w480,w499,w668,w833]⟩,⟨w1073,0,156,6,[w209,w402,w539,w551,w847,w1049]⟩]
def catalogPart46 : List (Bank) := [⟨w711,0,156,7,[w50,w154,w171,w672,w831,w921,w1003]⟩,⟨w709,0,157,6,[w154,w168,w668,w833,w1001,w1015]⟩,⟨w971,12,156,6,[w229,w536,w539,w735,w958]⟩,⟨w890,0,156,6,[w71,w654,w657,w740,w879]⟩,⟨w275,12,156,5,[w24,w48,w260,w270,w1155]⟩,⟨w225,0,156,5,[w56,w108,w219,w1191,w1314]⟩,⟨w319,0,156,7,[w50,w86,w290,w294,w1131,w1137]⟩,⟨w319,0,156,7,[w16,w171,w290,w294,w1131,w1147]⟩]
def catalogPart47 : List (Bank) := [⟨w205,12,156,5,[w60,w188,w204,w1212]⟩,⟨w225,0,156,5,[w56,w207,w223,w1212]⟩,⟨w1066,0,156,7,[w77,w413,w427,w653,w1299]⟩,⟨w1077,0,156,7,[w238,w404,w535,w551,w1179]⟩,⟨w122,48,157,3,[w81,w1274]⟩,⟨w624,108,163,3,[w561,w947]⟩,⟨w122,48,157,3,[w115,w1296]⟩,⟨w708,48,157,6,[w153,w168,w481,w837,w1241]⟩]
def catalogPart48 : List (Bank) := [⟨w131,0,156,6,[w11,w83,w1262,w1270,w1353]⟩,⟨w708,48,157,6,[w153,w168,w705,w837,w1000]⟩,⟨w131,0,156,6,[w11,w83,w1262,w1270,w1281]⟩,⟨w275,12,156,6,[w48,w259,w260,w1155,w1157]⟩,⟨w313,0,156,6,[w169,w281,w282,w1139,w1141]⟩,⟨w919,0,156,7,[w249,w425,w619,w620,w821,w879]⟩,⟨w600,12,156,6,[w48,w583,w588,w932,w933]⟩,⟨w457,0,156,6,[w39,w430,w450,w1029,w1030]⟩]
def catalogPart49 : List (Bank) := [⟨w726,72,160,6,[w567,w668,w817,w907,w925]⟩,⟨w721,48,157,6,[w446,w668,w817,w983,w1027]⟩,⟨w166,12,156,6,[w48,w150,w152,w1242,w1245]⟩,⟨w519,0,156,7,[w284,w311,w448,w462,w981,w982]⟩,⟨w131,0,156,6,[w11,w104,w116,w1262,w1270]⟩,⟨w611,12,156,6,[w141,w560,w926,w927,w1258]⟩,⟨w971,12,156,7,[w141,w535,w536,w559,w777,w958]⟩,⟨w228,0,156,7,[w12,w62,w102,w226,w1186,w1189]⟩]
def catalogPart50 : List (Bank) := [⟨w968,12,156,6,[w539,w540,w563,w1218]⟩,⟨w610,72,161,3,[w561,w947]⟩,⟨w190,12,156,5,[w1215,w1218,w1363]⟩,⟨w228,0,156,7,[w12,w62,w1186,w1189,w1208]⟩,⟨w708,48,157,6,[w153,w500,w668,w837,w1000]⟩,⟨w708,48,157,6,[w153,w668,w837,w1000,w1024]⟩,⟨w708,48,157,6,[w153,w668,w837,w1000,w1015]⟩,⟨w707,0,156,7,[w141,w551,w672,w696,w834,w835]⟩]
def catalogPart51 : List (Bank) := [⟨w708,48,157,6,[w153,w668,w837,w1000,w1241]⟩,⟨w380,0,156,8,[w16,w62,w85,w1085,w1086,w1189]⟩,⟨w730,48,157,7,[w295,w479,w668,w803,w979,w1241]⟩,⟨w931,0,156,8,[w321,w461,w604,w605,w879]⟩,⟨w708,48,157,6,[w481,w500,w668,w837,w1000]⟩,⟨w708,48,157,6,[w481,w668,w837,w1000,w1249]⟩,⟨w131,0,156,6,[w12,w104,w1262,w1270,w1293]⟩,⟨w183,0,156,6,[w150,w151,w169,w1228,w1233]⟩]
def catalogPart52 : List (Bank) := [⟨w708,48,157,6,[w153,w168,w481,w668,w930]⟩,⟨w457,0,156,6,[w40,w430,w1029,w1030,w1333]⟩,⟨w890,0,156,7,[w40,w428,w653,w654,w763,w879]⟩,⟨w888,0,156,6,[w438,w657,w658,w1316]⟩,⟨w228,0,156,7,[w102,w209,w1186,w1189,w1196]⟩,⟨w708,48,157,6,[w153,w168,w481,w668,w1015]⟩,⟨w708,48,157,6,[w153,w168,w481,w500,w668]⟩,⟨w693,0,156,7,[w40,w429,w672,w688,w851,w852]⟩]
def catalogPart53 : List (Bank) := [⟨w708,48,157,6,[w153,w168,w481,w668,w705]⟩,⟨w455,48,158,3,[w432,w1036]⟩,⟨w131,0,156,6,[w12,w14,w83,w1262,w1270]⟩,⟨w59,0,156,5,[w1313,w1316,w1361]⟩,⟨w380,0,156,8,[w16,w85,w209,w1085,w1086,w1189]⟩,⟨w999,12,156,8,[w277,w504,w505,w577,w958]⟩,⟨w708,48,157,6,[w168,w481,w668,w1000,w1015]⟩,⟨w708,48,157,6,[w168,w481,w668,w1000,w1249]⟩]
def catalogPart54 : List (Bank) := [⟨w131,0,156,6,[w12,w104,w1262,w1270,w1354]⟩,⟨w225,0,156,6,[w108,w1191,w1196,w1316]⟩,⟨w972,12,156,8,[w167,w532,w533,w580,w958]⟩,⟨w897,0,156,8,[w240,w465,w645,w646,w879]⟩,⟨w54,12,156,5,[w37,w48,w1323,w1338]⟩,⟨w176,0,156,5,[w137,w169,w1240,w1276]⟩,⟨w681,0,156,5,[w441,w669,w868,w955]⟩,⟨w183,0,156,6,[w39,w134,w150,w169,w1233]⟩]
def catalogPart55 : List (Bank) := [⟨w681,0,156,5,[w550,w669,w868,w1041]⟩,⟨w350,12,156,6,[w23,w60,w349,w1110]⟩,⟨w176,0,156,5,[w111,w169,w1240,w1261]⟩,⟨w54,12,156,5,[w30,w48,w1323,w1335]⟩,⟨w313,0,156,6,[w97,w169,w1141,w1154]⟩,⟨w275,12,156,6,[w24,w48,w1157,w1164]⟩,⟨w124,48,157,4,[w105,w1274,w1293]⟩,⟨w146,24,156,3,[w145,w1259]⟩]
def catalogPart56 : List (Bank) := [⟨w700,0,156,7,[w11,w473,w574,w669,w843,w1267]⟩,⟨w700,0,156,7,[w83,w473,w574,w669,w843,w1267]⟩,⟨w378,0,157,7,[w99,w206,w334,w361,w1093]⟩,⟨w378,0,157,7,[w206,w334,w361,w1089,w1093]⟩,⟨w185,0,157,5,[w114,w150,w168,w1235,w1327]⟩,⟨w185,0,157,5,[w150,w168,w1227,w1235,w1260]⟩,⟨w968,12,156,5,[w188,w539,w540,w960,w965]⟩,⟨w1128,0,156,6,[w328,w329,w338,w528,w640,w1049]⟩]
def catalogPart57 : List (Bank) := [⟨w700,0,156,7,[w11,w83,w686,w843,w844,w945]⟩,⟨w888,0,156,5,[w56,w657,w658,w881,w884]⟩,⟨w700,0,156,7,[w11,w83,w695,w843,w844,w1019]⟩,⟨w919,0,156,6,[w249,w425,w619,w620,w666,w1082]⟩,⟨w890,0,156,6,[w71,w428,w653,w654,w657,w1304]⟩,⟨w824,24,156,5,[w387,w714,w715,w756,w822]⟩,⟨w1145,0,156,7,[w304,w305,w331,w338,w469,w634,w1049]⟩,⟨w225,0,156,5,[w56,w108,w218,w1191,w1196,w1212]⟩]
def catalogPart58 : List (Bank) := [⟨w897,0,156,7,[w71,w154,w503,w645,w646,w891]⟩,⟨w228,0,156,6,[w62,w214,w1186,w1189,w1196]⟩,⟨w700,0,156,6,[w11,w608,w695,w843,w844]⟩,⟨w369,0,156,5,[w96,w1094,w1098,w1201,w1365]⟩,⟨w1145,0,156,7,[w304,w305,w469,w554,w1096,w1120]⟩,⟨w380,0,156,7,[w62,w85,w342,w1085,w1086,w1092]⟩,⟨w380,0,156,7,[w62,w85,w360,w1085,w1086,w1092]⟩,⟨w302,12,156,6,[w48,w147,w257,w290,w1146,w1147]⟩]
def catalogPart59 : List (Bank) := [⟨w779,24,156,5,[w232,w735,w736,w756,w778]⟩,⟨w971,12,156,6,[w231,w535,w536,w735,w958]⟩,⟨w313,0,156,5,[w97,w282,w307,w1139,w1141]⟩,⟨w721,48,157,6,[w244,w446,w720,w817,w983]⟩,⟨w729,0,156,8,[w287,w554,w672,w801,w802,w910]⟩,⟨w1129,0,156,7,[w324,w325,w330,w338,w523,w575,w1049]⟩,⟨w131,0,156,6,[w104,w1262,w1270,w1279,w1282]⟩,⟨w228,0,156,6,[w63,w209,w1186,w1189,w1208]⟩]
def catalogPart60 : List (Bank) := [⟨w700,0,156,6,[w83,w488,w686,w843,w844]⟩,⟨w1129,0,156,7,[w324,w325,w433,w575,w1108,w1119]⟩,⟨w380,0,156,7,[w16,w209,w353,w1085,w1086,w1101]⟩,⟨w380,0,156,7,[w16,w209,w360,w1085,w1086,w1101]⟩,⟨w316,0,156,6,[w133,w169,w279,w290,w1136,w1137]⟩,⟨w767,24,156,5,[w74,w740,w741,w756,w765]⟩,⟨w890,0,156,6,[w73,w653,w654,w740,w879]⟩,⟨w275,12,156,5,[w24,w260,w269,w1155,w1157]⟩]
def catalogPart61 : List (Bank) := [⟨w721,48,157,5,[w244,w446,w720,w996]⟩,⟨w724,0,156,8,[w266,w421,w672,w810,w811,w987]⟩,⟨w131,0,156,6,[w12,w1262,w1270,w1340,w1356]⟩,⟨w972,12,156,7,[w167,w532,w533,w580,w733,w958]⟩,⟨w897,0,156,7,[w240,w465,w645,w646,w733,w879]⟩,⟨w890,0,156,6,[w40,w71,w428,w653,w656,w887]⟩,⟨w919,0,156,6,[w249,w425,w619,w622,w819,w879]⟩,⟨w228,0,156,6,[w12,w62,w102,w221,w1189,w1190]⟩]
def catalogPart62 : List (Bank) := [⟨w228,0,156,6,[w12,w102,w200,w209,w1189,w1190]⟩,⟨w600,12,156,5,[w40,w48,w588,w598,w932]⟩,⟨w690,0,156,5,[w11,w572,w679,w683,w856]⟩,⟨w824,24,156,5,[w250,w714,w752,w756,w822]⟩,⟨w839,24,156,6,[w286,w701,w717,w738,w756,w797]⟩,⟨w700,0,156,6,[w11,w473,w574,w669,w682,w843]⟩,⟨w730,48,157,7,[w244,w295,w308,w479,w803,w979]⟩,⟨w610,72,161,3,[w561,w568]⟩]
def catalogPart63 : List (Bank) := [⟨w700,0,156,6,[w83,w473,w574,w669,w694,w843]⟩,⟨w730,48,157,7,[w168,w244,w295,w479,w837,w979]⟩,⟨w131,0,156,6,[w11,w83,w104,w1262,w1271,w1281]⟩,⟨w131,0,156,6,[w11,w12,w83,w1262,w1271,w1353]⟩,⟨w690,0,156,5,[w11,w439,w669,w857,w1038]⟩,⟨w600,12,156,5,[w40,w48,w588,w599,w933]⟩,⟨w699,0,156,5,[w83,w551,w669,w848,w948]⟩,⟨w690,0,156,5,[w11,w572,w679,w685,w857]⟩]
def catalogPart64 : List (Bank) := [⟨w919,0,156,7,[w249,w425,w619,w620,w622,w879]⟩,⟨w514,0,156,6,[w249,w426,w448,w513,w992]⟩,⟨w727,0,160,6,[w284,w623,w668,w814,w911]⟩,⟨w722,0,157,6,[w262,w511,w668,w813,w988]⟩,⟨w626,12,156,6,[w249,w558,w569,w625,w915]⟩,⟨w890,0,156,6,[w71,w428,w654,w657,w883]⟩,⟨w890,0,156,6,[w71,w428,w654,w657,w886]⟩,⟨w721,48,157,6,[w244,w446,w817,w983,w1162]⟩]
def catalogPart65 : List (Bank) := [⟨w722,0,157,6,[w263,w445,w668,w813,w988]⟩,⟨w727,0,160,6,[w285,w554,w668,w814,w911]⟩,⟨w998,12,156,7,[w506,w507,w525,w557,w958]⟩,⟨w228,0,156,6,[w62,w102,w1186,w1192,w1196]⟩,⟨w228,0,156,6,[w62,w102,w219,w1186,w1196]⟩,⟨w131,0,156,6,[w11,w12,w123,w1262,w1351]⟩,⟨w54,12,156,5,[w37,w49,w1319,w1334]⟩,⟨w228,0,156,6,[w12,w209,w1186,w1208,w1209]⟩]
def catalogPart66 : List (Bank) := [⟨w228,0,156,6,[w12,w203,w209,w1186,w1208]⟩,⟨w131,0,156,6,[w83,w104,w129,w1262,w1294]⟩,⟨w501,0,156,6,[w39,w154,w448,w495,w1007]⟩,⟨w319,0,156,7,[w16,w50,w86,w248,w1156,w1268]⟩,⟨w319,0,156,7,[w16,w86,w171,w248,w1140,w1268]⟩,⟨w893,0,156,5,[w665,w739,w1202]⟩,⟨w962,12,156,5,[w545,w745,w1310]⟩,⟨w710,48,157,7,[w153,w464,w672,w837,w1000,w1005]⟩]
def catalogPart67 : List (Bank) := [⟨w710,48,157,7,[w153,w173,w464,w481,w672,w1000]⟩,⟨w131,0,156,7,[w11,w12,w104,w1270]⟩,⟨w131,0,156,7,[w11,w104,w1262,w1270]⟩,⟨w131,0,156,7,[w12,w83,w104,w1270]⟩,⟨w131,0,156,7,[w12,w83,w1262,w1270]⟩,⟨w131,0,156,7,[w11,w83,w104,w1262]⟩,⟨w131,0,156,7,[w11,w12,w83,w1262]⟩,⟨w183,0,156,7,[w39,w109,w150,w169]⟩]
def catalogPart68 : List (Bank) := [⟨w457,0,156,7,[w39,w40,w430,w1029]⟩,⟨w457,0,156,7,[w39,w430,w1029,w1030]⟩,⟨w457,0,156,7,[w39,w430,w448,w1030]⟩,⟨w514,0,156,7,[w249,w426,w448,w991]⟩,⟨w708,48,157,7,[w153,w168,w481,w837]⟩,⟨w708,48,157,7,[w153,w168,w837,w1000]⟩,⟨w708,48,157,7,[w153,w668,w837,w1000]⟩,⟨w708,48,157,7,[w153,w168,w481,w668]⟩]
def catalogPart69 : List (Bank) := [⟨w455,48,158,3,[w447,w1044]⟩,⟨w131,0,156,6,[w1,w12,w83,w104,w1270]⟩,⟨w610,72,161,3,[w568,w952]⟩,⟨w708,48,157,6,[w153,w168,w481,w837,w873]⟩,⟨w708,48,157,6,[w153,w168,w837,w873,w1000]⟩,⟨w708,48,157,6,[w153,w168,w420,w837,w1000]⟩,⟨w708,48,157,6,[w153,w168,w481,w549,w837]⟩,⟨w890,0,156,7,[w40,w71,w428,w653,w654,w883]⟩]
def catalogPart70 : List (Bank) := [⟨w971,12,156,7,[w141,w229,w535,w536,w559,w964]⟩,⟨w228,0,156,7,[w62,w102,w209,w1186,w1189,w1264]⟩,⟨w228,0,156,7,[w12,w62,w209,w1186,w1189,w1264]⟩,⟨w700,0,156,7,[w11,w83,w669,w686,w843,w844]⟩,⟨w700,0,156,7,[w11,w83,w669,w695,w843,w844]⟩,⟨w1129,0,156,8,[w62,w324,w325,w412,w433,w575]⟩,⟨w132,0,156,7,[w11,w18,w83,w87,w1265,w1268]⟩,⟨w132,0,156,7,[w11,w16,w83,w84,w1265,w1268]⟩]
def catalogPart71 : List (Bank) := [⟨w514,0,156,6,[w249,w426,w991,w992,w1035]⟩,⟨w919,0,156,7,[w249,w425,w619,w620,w819]⟩,⟨w919,0,156,7,[w249,w425,w619,w620,w879,w1081]⟩,⟨w611,12,156,6,[w140,w569,w926,w927,w953]⟩,⟨w457,0,156,6,[w39,w448,w1029,w1030,w1045]⟩,⟨w613,12,156,7,[w48,w140,w164,w569,w921,w922]⟩,⟨w501,0,156,7,[w39,w169,w181,w448,w1003,w1004]⟩,⟨w919,0,156,7,[w425,w619,w620,w819,w879]⟩]
def catalogPart72 : List (Bank) := [⟨w119,0,156,4,[w106,w1275,w1293]⟩,⟨w611,12,156,6,[w141,w560,w926,w927,w946]⟩,⟨w971,12,156,7,[w141,w535,w536,w559,w776]⟩,⟨w228,0,156,7,[w12,w62,w102,w222,w1186,w1189]⟩,⟨w699,0,156,6,[w475,w669,w671,w847,w848]⟩,⟨w897,0,156,8,[w71,w154,w503,w645,w646]⟩,⟨w708,48,157,6,[w153,w668,w705,w837,w1000]⟩,⟨w380,0,156,8,[w16,w62,w85,w342,w1085,w1086]⟩]
def catalogPart73 : List (Bank) := [⟨w485,0,156,6,[w443,w444,w471,w1016,w1020]⟩,⟨w971,12,156,7,[w535,w536,w539,w559,w958]⟩,⟨w708,48,157,6,[w481,w668,w703,w837,w1000]⟩,⟨w971,12,156,7,[w535,w536,w559,w776,w958]⟩,⟨w319,0,156,8,[w16,w50,w86,w294,w1131,w1132]⟩,⟨w33,0,156,4,[w9,w1337,w1354]⟩,⟨w628,12,156,7,[w262,w272,w569,w578,w912,w913]⟩,⟨w457,0,156,6,[w40,w430,w1029,w1030,w1035]⟩]
def catalogPart74 : List (Bank) := [⟨w890,0,156,7,[w40,w428,w653,w654,w762]⟩,⟨w228,0,156,7,[w12,w102,w201,w209,w1186,w1189]⟩,⟨w228,0,156,7,[w12,w102,w209,w226,w1186,w1189]⟩,⟨w972,12,156,8,[w154,w229,w532,w533,w603]⟩,⟨w708,48,157,6,[w153,w168,w481,w668,w1241]⟩,⟨w690,0,156,6,[w572,w669,w679,w856,w857]⟩,⟨w380,0,156,8,[w16,w85,w209,w353,w1085,w1086]⟩,⟨w592,12,156,6,[w565,w566,w585,w938,w942]⟩]
def catalogPart75 : List (Bank) := [⟨w890,0,156,7,[w428,w653,w654,w657,w879]⟩,⟨w708,48,157,6,[w168,w481,w668,w703,w1000]⟩,⟨w890,0,156,7,[w428,w653,w654,w762,w879]⟩,⟨w319,0,156,8,[w16,w86,w171,w294,w1131,w1132]⟩,⟨w131,0,156,6,[w11,w12,w104,w1270,w1271]⟩,⟨w131,0,156,6,[w12,w83,w104,w1270,w1271]⟩,⟨w456,48,158,4,[w431,w1035,w1036]⟩,⟨w166,12,156,6,[w48,w140,w148,w150,w1245]⟩]
def catalogPart76 : List (Bank) := [⟨w131,0,156,6,[w11,w83,w104,w130,w1270]⟩,⟨w131,0,156,6,[w11,w12,w83,w130,w1270]⟩,⟨w275,12,156,6,[w24,w48,w259,w270,w1157]⟩,⟨w275,12,156,6,[w48,w258,w259,w1157]⟩,⟨w313,0,156,6,[w169,w280,w281,w1141]⟩,⟨w600,12,156,6,[w48,w583,w595,w932]⟩,⟨w501,0,156,7,[w39,w154,w466,w1003,w1031]⟩,⟨w131,0,156,6,[w11,w12,w104,w130,w1270]⟩]
def catalogPart77 : List (Bank) := [⟨w132,0,156,7,[w11,w16,w87,w1266,w1268]⟩,⟨w613,12,156,7,[w140,w154,w581,w921,w928]⟩,⟨w131,0,156,6,[w12,w83,w104,w1270,w1354]⟩,⟨w131,0,156,6,[w12,w83,w104,w130,w1270]⟩,⟨w132,0,156,7,[w16,w83,w87,w1266,w1268]⟩,⟨w268,24,156,5,[w38,w267,w1160,w1169]⟩,⟨w289,24,156,5,[w139,w288,w1153,w1169]⟩,⟨w205,12,156,6,[w60,w188,w1205,w1214]⟩]
def catalogPart78 : List (Bank) := [⟨w571,12,156,3,[w565,w950]⟩,⟨w131,0,156,6,[w11,w83,w104,w124,w1262]⟩,⟨w225,0,156,6,[w56,w207,w1191,w1214]⟩,⟨w183,0,156,6,[w39,w134,w150,w169,w1228]⟩,⟨w451,0,156,3,[w443,w1040]⟩,⟨w131,0,156,6,[w11,w12,w83,w124,w1262]⟩,⟨w275,12,156,6,[w48,w258,w259,w1155]⟩,⟨w313,0,156,6,[w169,w280,w281,w1139]⟩]
def catalogPart79 : List (Bank) := [⟨w767,24,156,6,[w70,w741,w746,w756]⟩,⟨w600,12,156,6,[w48,w583,w595,w933]⟩,⟨w890,0,156,7,[w71,w428,w654,w879,w1029]⟩,⟨w484,0,156,5,[w443,w477,w1018,w1295]⟩,⟨w131,0,156,6,[w11,w12,w104,w124,w1262]⟩,⟨w166,12,156,6,[w48,w148,w150,w1242]⟩,⟨w591,12,156,5,[w565,w587,w941,w1355]⟩,⟨w131,0,156,6,[w12,w83,w104,w124,w1262]⟩]
def catalogPart80 : List (Bank) := [⟨w32,12,156,3,[w10,w31]⟩,⟨w183,0,156,6,[w39,w109,w150,w169,w178]⟩,⟨w380,0,156,7,[w3,w16,w62,w85,w209,w338,w1085]⟩,⟨w724,0,156,8,[w2,w50,w248,w421,w575,w809,w810,w811]⟩,⟨w724,0,156,8,[w2,w50,w248,w421,w575,w810,w811,w812]⟩,⟨w457,0,156,6,[w2,w430,w1029,w1030,w1043]⟩,⟨w1129,0,156,7,[w324,w325,w338,w433,w601]⟩,⟨w47,24,156,3,[w38,w1325,w1326]⟩]
def catalogPart81 : List (Bank) := [⟨w183,0,156,5,[w109,w134,w150,w169,w1225]⟩,⟨w767,24,156,5,[w43,w70,w740,w741,w744]⟩,⟨w690,0,156,5,[w11,w572,w856,w857,w862]⟩,⟨w600,12,156,5,[w40,w48,w932,w933,w937]⟩,⟨w888,0,156,5,[w56,w438,w657,w658,w745,w885]⟩,⟨w888,0,156,5,[w56,w438,w657,w658,w878]⟩,⟨w888,0,156,5,[w56,w438,w657,w658,w885,w1316]⟩,⟨w890,0,156,6,[w40,w71,w428,w653,w654,w887,w1333]⟩]
def catalogPart82 : List (Bank) := [⟨w767,24,156,5,[w43,w70,w740,w741,w760,w1332]⟩,⟨w228,0,156,6,[w13,w62,w102,w209,w1186,w1189]⟩,⟨w228,0,156,6,[w62,w102,w201,w209,w1186,w1189,w1192]⟩,⟨w690,0,156,5,[w11,w439,w684,w856,w857,w1354]⟩,⟨w600,12,156,5,[w40,w48,w588,w932,w933,w1322]⟩,⟨w600,12,156,5,[w40,w48,w588,w932,w933,w1335]⟩,⟨w968,12,156,5,[w188,w539,w540,w960,w966]⟩,⟨w1128,0,156,6,[w328,w329,w338,w435,w1050,w1126]⟩]
def catalogPart83 : List (Bank) := [⟨w1073,0,156,6,[w209,w401,w402,w474,w1071,w1072]⟩,⟨w228,0,156,6,[w12,w62,w104,w209,w1186,w1189]⟩,⟨w457,0,156,5,[w39,w40,w450,w1029,w1030,w1330]⟩,⟨w228,0,156,6,[w12,w62,w209,w222,w1186,w1189,w1209]⟩,⟨w690,0,156,5,[w11,w572,w679,w856,w857,w1354]⟩,⟨w690,0,156,5,[w11,w572,w679,w856,w857,w1348]⟩,⟨w690,0,156,5,[w11,w572,w679,w856,w857,w1355]⟩,⟨w457,0,156,5,[w39,w40,w450,w1029,w1030,w1335]⟩]
def catalogPart84 : List (Bank) := [⟨w888,0,156,5,[w56,w657,w658,w881,w885]⟩,⟨w1128,0,156,6,[w328,w329,w338,w553,w1054,w1127]⟩,⟨w1063,0,156,6,[w62,w409,w410,w572,w1061,w1062]⟩,⟨w690,0,156,5,[w11,w679,w684,w856,w857]⟩,⟨w1173,96,163,5,[w327,w419,w899,w973,w1048]⟩,⟨w350,12,156,5,[w23,w60,w337,w1106,w1110]⟩,⟨w975,12,156,5,[w525,w526,w547,w959]⟩,⟨w901,0,156,5,[w637,w638,w666,w880]⟩]
def catalogPart85 : List (Bank) := [⟨w350,12,156,5,[w23,w60,w1106,w1110,w1111]⟩,⟨w919,0,156,6,[w249,w425,w619,w620,w819,w879,w1035]⟩,⟨w350,12,156,5,[w23,w60,w345,w1106,w1110,w1346]⟩,⟨w901,0,156,5,[w436,w637,w638,w789,w898]⟩,⟨w350,12,156,5,[w23,w60,w65,w1106,w1110]⟩,⟨w998,12,156,6,[w249,w506,w507,w642,w974]⟩,⟨w997,108,163,4,[w524,w754,w787,w956]⟩,⟨w1173,96,163,5,[w327,w446,w954,w1048]⟩]
def catalogPart86 : List (Bank) := [⟨w919,0,156,6,[w249,w530,w619,w620,w900]⟩,⟨w691,0,156,6,[w11,w439,w579,w669,w855,w859]⟩,⟨w918,96,163,4,[w636,w754,w787,w876]⟩,⟨w1173,96,163,5,[w327,w552,w1037,w1048]⟩,⟨w890,0,156,6,[w41,w71,w428,w653,w654,w879]⟩,⟨w971,12,156,6,[w229,w535,w536,w539,w967]⟩,⟨w890,0,156,6,[w71,w653,w654,w657,w887]⟩,⟨w890,0,156,6,[w71,w428,w653,w654,w660,w763,w879]⟩]
def catalogPart87 : List (Bank) := [⟨w275,12,156,5,[w24,w48,w260,w1155,w1157,w1343]⟩,⟨w1079,48,157,6,[w236,w396,w481,w781,w1000,w1048]⟩,⟨w1079,48,157,6,[w236,w396,w644,w781,w894,w1048]⟩,⟨w514,0,156,5,[w251,w426,w448,w991,w992,w1035]⟩,⟨w275,12,156,5,[w24,w48,w260,w1155,w1157,w1321]⟩,⟨w514,0,156,5,[w251,w426,w448,w991,w992,w1039]⟩,⟨w275,12,156,5,[w24,w48,w260,w1155,w1157,w1345]⟩,⟨w824,24,156,5,[w387,w714,w715,w756,w818]⟩]
def catalogPart88 : List (Bank) := [⟨w920,0,156,7,[w71,w390,w423,w617,w618,w827,w879]⟩,⟨w824,24,156,5,[w387,w714,w715,w1082]⟩,⟨w626,12,156,6,[w252,w569,w914,w915,w1168]⟩,⟨w729,0,156,7,[w171,w287,w460,w675,w801,w802]⟩,⟨w514,0,156,6,[w251,w448,w991,w992,w1168]⟩,⟨w724,0,156,7,[w50,w266,w575,w674,w810,w811]⟩,⟨w275,12,156,5,[w24,w48,w1155,w1157,w1163]⟩,⟨w919,0,156,6,[w425,w619,w620,w819,w823,w879]⟩]
def catalogPart89 : List (Bank) := [⟨w721,48,157,5,[w446,w720,w817,w1027]⟩,⟨w721,48,157,5,[w512,w720,w817,w983]⟩,⟨w225,0,156,5,[w56,w108,w208,w1191,w1196]⟩,⟨w971,12,156,6,[w141,w535,w536,w546,w559,w1184]⟩,⟨w968,12,156,5,[w539,w540,w546,w960]⟩,⟨w968,12,156,5,[w539,w540,w546,w966]⟩,⟨w699,0,156,5,[w697,w847,w848,w871]⟩,⟨w1145,0,156,7,[w304,w305,w331,w418,w469,w554,w1049]⟩]
def catalogPart90 : List (Bank) := [⟨w1014,12,156,7,[w397,w492,w493,w508,w556,w958]⟩,⟨w205,12,156,5,[w27,w60,w1205,w1208,w1211]⟩,⟨w968,12,156,5,[w539,w540,w563,w769,w966]⟩,⟨w205,12,156,5,[w27,w60,w67,w1205,w1208]⟩,⟨w968,12,156,5,[w539,w540,w739,w966]⟩,⟨w971,12,156,6,[w141,w535,w536,w614,w967]⟩,⟨w184,48,157,4,[w44,w115,w149,w1241]⟩,⟨w131,0,156,5,[w11,w12,w116,w1262,w1270,w1353]⟩]
def catalogPart91 : List (Bank) := [⟨w225,0,156,5,[w56,w215,w1191,w1196,w1318]⟩,⟨w699,0,156,5,[w478,w551,w697,w847,w848]⟩,⟨w225,0,156,5,[w56,w215,w218,w1191,w1196]⟩,⟨w380,0,156,7,[w16,w62,w211,w338,w373,w1085,w1086]⟩,⟨w501,0,156,7,[w39,w154,w495,w1003,w1004,w1232]⟩,⟨w726,72,160,6,[w244,w283,w567,w917,w1171]⟩,⟨w131,0,156,6,[w11,w116,w1262,w1270,w1281]⟩,⟨w131,0,156,5,[w11,w12,w1262,w1270,w1273]⟩]
def catalogPart92 : List (Bank) := [⟨w228,0,156,6,[w12,w62,w221,w224,w1186,w1189]⟩,⟨w225,0,156,5,[w56,w1191,w1196,w1198]⟩,⟨w228,0,156,6,[w62,w221,w1186,w1189,w1196]⟩,⟨w132,0,156,6,[w11,w16,w84,w87,w1265,w1268,w1270]⟩,⟨w132,0,156,6,[w11,w16,w84,w87,w1265,w1266,w1268]⟩,⟨w369,0,156,5,[w212,w1094,w1098,w1201]⟩,⟨w369,0,156,5,[w96,w356,w367,w1094,w1098]⟩,⟨w726,72,160,5,[w283,w668,w873,w907,w996]⟩]
def catalogPart93 : List (Bank) := [⟨w904,0,156,6,[w470,w632,w633,w804,w877]⟩,⟨w369,0,156,5,[w96,w356,w366,w1094,w1098]⟩,⟨w904,0,156,6,[w470,w632,w633,w805,w806,w877]⟩,⟨w376,0,156,6,[w56,w93,w358,w371,w1090,w1092]⟩,⟨w699,0,156,6,[w475,w606,w669,w847,w848]⟩,⟨w726,72,160,5,[w283,w668,w907,w996,w1044]⟩,⟨w132,0,156,6,[w11,w19,w87,w126,w1265,w1268]⟩,⟨w369,0,156,5,[w356,w1094,w1098,w1104]⟩]
def catalogPart94 : List (Bank) := [⟨w132,0,156,6,[w11,w19,w1265,w1268,w1349]⟩,⟨w132,0,156,6,[w11,w19,w92,w1265,w1268]⟩,⟨w1297,72,160,6,[w283,w534,w567,w817,w1048]⟩,⟨w166,12,156,5,[w28,w48,w152,w1242,w1245,w1351]⟩,⟨w779,24,156,5,[w735,w736,w739,w770]⟩,⟨w707,0,156,7,[w496,w551,w672,w834,w835,w847]⟩,⟨w183,0,156,5,[w39,w109,w177,w1228,w1233,w1278]⟩,⟨w501,0,156,7,[w39,w448,w495,w1003,w1004,w1021]⟩]
def catalogPart95 : List (Bank) := [⟨w519,0,156,6,[w310,w448,w462,w981,w982]⟩,⟨w166,12,156,5,[w28,w48,w152,w1242,w1245,w1341]⟩,⟨w779,24,156,5,[w232,w735,w736,w753,w756]⟩,⟨w897,0,156,7,[w71,w240,w465,w645,w646,w786,w879]⟩,⟨w779,24,156,5,[w232,w735,w736,w1184]⟩,⟨w611,12,156,6,[w142,w569,w926,w927,w1256]⟩,⟨w501,0,156,7,[w39,w181,w448,w1003,w1004,w1248]⟩,⟨w183,0,156,5,[w39,w175,w177,w1228,w1233]⟩]
def catalogPart96 : List (Bank) := [⟨w75,0,156,6,[w37,w45,w71,w1301,w1305]⟩,⟨w519,0,156,6,[w311,w312,w448,w462,w981,w982]⟩,⟨w407,0,156,6,[w95,w320,w405,w1065,w1067]⟩,⟨w407,0,156,6,[w95,w320,w381,w1065,w1067]⟩,⟨w931,0,156,7,[w321,w461,w604,w605,w829,w879]⟩,⟨w313,0,156,5,[w174,w307,w1139,w1141]⟩,⟨w519,0,156,6,[w311,w448,w517,w981,w982]⟩,⟨w166,12,156,5,[w28,w48,w1242,w1245,w1250]⟩]
def catalogPart97 : List (Bank) := [⟨w896,0,156,6,[w467,w647,w648,w784,w785,w879]⟩,⟨w726,72,160,6,[w244,w567,w668,w917,w954]⟩,⟨w313,0,156,5,[w97,w282,w309,w1139,w1141]⟩,⟨w316,0,156,6,[w39,w94,w292,w315,w1136,w1137]⟩,⟨w839,24,156,6,[w701,w702,w756,w807,w838]⟩,⟨w225,0,156,5,[w57,w108,w207,w1191,w1196]⟩,⟨w890,0,156,6,[w40,w428,w653,w654,w664,w1304]⟩,⟨w888,0,156,5,[w657,w658,w664,w881]⟩]
def catalogPart98 : List (Bank) := [⟨w888,0,156,5,[w657,w658,w664,w885]⟩,⟨w690,0,156,5,[w684,w856,w857,w870]⟩,⟨w1129,0,156,7,[w324,w325,w330,w417,w433,w575,w1049]⟩,⟨w350,12,156,5,[w1106,w1110,w1115,w1125]⟩,⟨w920,0,156,7,[w390,w423,w617,w618,w621,w879]⟩,⟨w377,48,157,5,[w101,w1088,w1099,w1124]⟩,⟨w225,0,156,5,[w215,w1191,w1196,w1200]⟩,⟨w225,0,156,5,[w218,w1191,w1196,w1200]⟩]
def catalogPart99 : List (Bank) := [⟨w376,0,156,6,[w93,w358,w1090,w1092,w1095]⟩,⟨w132,0,156,6,[w19,w87,w1265,w1268,w1287]⟩,⟨w501,0,156,7,[w181,w448,w466,w1003,w1004,w1011]⟩,⟨w225,0,156,5,[w108,w207,w1191,w1196,w1213]⟩,⟨w888,0,156,5,[w438,w657,w658,w759,w885]⟩,⟨w225,0,156,5,[w108,w207,w213,w1191,w1196]⟩,⟨w131,0,156,5,[w14,w83,w104,w1262,w1270,w1281]⟩,⟨w205,12,156,5,[w68,w188,w1205,w1208,w1220]⟩]
def catalogPart100 : List (Bank) := [⟨w690,0,156,5,[w439,w573,w684,w856,w857]⟩,⟨w205,12,156,5,[w68,w188,w199,w1205,w1208]⟩,⟨w380,0,156,7,[w64,w85,w209,w338,w363,w1085,w1086]⟩,⟨w613,12,156,7,[w140,w154,w597,w921,w922,w1244]⟩,⟨w721,48,157,6,[w244,w261,w446,w996,w1172]⟩,⟨w972,12,156,7,[w154,w229,w532,w533,w603,w969]⟩,⟨w131,0,156,5,[w83,w104,w1262,w1270,w1352]⟩,⟨w228,0,156,6,[w102,w200,w202,w209,w1186,w1189]⟩]
def catalogPart101 : List (Bank) := [⟨w205,12,156,5,[w188,w1205,w1208,w1307]⟩,⟨w228,0,156,6,[w200,w209,w1186,w1189,w1208]⟩,⟨w131,0,156,6,[w14,w83,w1262,w1270,w1353]⟩,⟨w890,0,156,6,[w40,w458,w653,w654,w887]⟩,⟨w184,48,157,4,[w138,w149,w168,w1226]⟩,⟨w132,0,156,6,[w16,w18,w83,w87,w1265,w1268,w1270]⟩,⟨w132,0,156,6,[w16,w18,w83,w87,w1265,w1266,w1268]⟩,⟨w350,12,156,5,[w23,w1106,w1110,w1309,w1366]⟩]
def catalogPart102 : List (Bank) := [⟨w350,12,156,5,[w66,w1106,w1110,w1309]⟩,⟨w350,12,156,5,[w23,w345,w348,w1106,w1110]⟩,⟨w721,48,157,5,[w261,w668,w873,w917,w983]⟩,⟨w977,12,156,6,[w521,w522,w584,w793,w957]⟩,⟨w350,12,156,5,[w23,w345,w346,w1106,w1110]⟩,⟨w977,12,156,6,[w521,w522,w584,w794,w795,w957]⟩,⟨w365,12,156,6,[w20,w188,w359,w364,w1100,w1101]⟩,⟨w350,12,156,5,[w345,w1106,w1110,w1112]⟩]
def catalogPart103 : List (Bank) := [⟨w1176,48,157,6,[w261,w446,w652,w817,w1048]⟩,⟨w690,0,156,6,[w452,w572,w669,w856,w857]⟩,⟨w721,48,157,5,[w261,w668,w917,w952,w983]⟩,⟨w132,0,156,6,[w16,w83,w104,w129,w1265,w1268]⟩,⟨w132,0,156,6,[w83,w104,w1265,w1268,w1289]⟩,⟨w132,0,156,6,[w17,w83,w104,w1265,w1268]⟩,⟨w767,24,156,5,[w740,w741,w745,w760]⟩,⟨w693,0,156,7,[w429,w596,w672,w851,w852,w856]⟩]
def catalogPart104 : List (Bank) := [⟨w183,0,156,5,[w109,w151,w169,w1228,w1233,w1278]⟩,⟨w613,12,156,7,[w140,w569,w597,w921,w922,w943]⟩,⟨w628,12,156,6,[w271,w569,w578,w912,w913]⟩,⟨w183,0,156,5,[w109,w151,w169,w1228,w1233,w1280]⟩,⟨w767,24,156,5,[w74,w740,w741,w753,w756]⟩,⟨w972,12,156,7,[w167,w229,w532,w533,w580,w783,w958]⟩,⟨w767,24,156,5,[w74,w740,w741,w1304]⟩,⟨w613,12,156,7,[w140,w164,w569,w921,w922,w1248]⟩]
def catalogPart105 : List (Bank) := [⟨w166,12,156,5,[w53,w140,w161,w1242,w1245]⟩,⟨w233,12,156,6,[w137,w144,w229,w1183,w1185]⟩,⟨w457,0,156,6,[w42,w448,w1029,w1030,w1330]⟩,⟨w628,12,156,6,[w272,w273,w569,w578,w912,w913]⟩,⟨w394,12,156,6,[w22,w276,w392,w1076,w1078]⟩,⟨w394,12,156,6,[w22,w276,w352,w1076,w1078]⟩,⟨w999,12,156,7,[w277,w504,w505,w577,w825,w958]⟩,⟨w275,12,156,5,[w52,w269,w1155,w1157]⟩]
def catalogPart106 : List (Bank) := [⟨w628,12,156,6,[w272,w569,w627,w912,w913]⟩,⟨w183,0,156,5,[w109,w169,w1228,w1233,w1252]⟩,⟨w890,0,156,6,[w428,w653,w654,w762,w764,w879]⟩,⟨w767,24,156,5,[w740,w741,w756,w1303]⟩,⟨w721,48,157,6,[w244,w446,w668,w996,w1046]⟩,⟨w708,48,157,5,[w168,w703,w930,w1000]⟩,⟨w275,12,156,5,[w24,w260,w270,w1155,w1157]⟩,⟨w302,12,156,6,[w21,w140,w293,w301,w1146,w1147]⟩]
def catalogPart107 : List (Bank) := [⟨w828,24,156,6,[w712,w713,w756,w796,w826]⟩,⟨w205,12,156,5,[w68,w1205,w1208,w1308]⟩,⟨w205,12,156,5,[w199,w1205,w1208,w1308]⟩,⟨w365,12,156,6,[w20,w359,w1100,w1101,w1107]⟩,⟨w132,0,156,6,[w16,w104,w1265,w1268,w1344]⟩,⟨w613,12,156,7,[w164,w569,w581,w921,w922,w934]⟩,⟨w225,0,156,5,[w108,w193,w218,w1191,w1196]⟩,⟨w205,12,156,5,[w199,w1205,w1208,w1212]⟩]
def catalogPart108 : List (Bank) := [⟨w205,12,156,5,[w194,w1205,w1208,w1212]⟩,⟨w225,0,156,5,[w193,w1191,w1196,w1212]⟩,⟨w708,48,157,5,[w153,w668,w930,w1024]⟩,⟨w380,0,156,7,[w64,w211,w338,w1085,w1086]⟩,⟨w132,0,156,6,[w16,w18,w84,w87,w1265,w1268]⟩,⟨w708,48,157,6,[w153,w481,w705,w1000,w1241]⟩,⟨w183,0,156,5,[w109,w151,w177,w1228,w1233]⟩,⟨w501,0,156,6,[w155,w466,w1003,w1004,w1232]⟩]
def catalogPart109 : List (Bank) := [⟨w972,12,156,7,[w167,w532,w533,w580,w780,w958]⟩,⟨w972,12,156,7,[w167,w532,w533,w580,w1182]⟩,⟨w613,12,156,6,[w164,w569,w612,w921,w922]⟩,⟨w501,0,156,6,[w181,w466,w1003,w1004,w1232]⟩,⟨w897,0,156,7,[w240,w465,w645,w646,w773,w879]⟩,⟨w897,0,156,7,[w240,w465,w645,w646,w1175]⟩,⟨w501,0,156,6,[w181,w448,w489,w1003,w1004]⟩,⟨w890,0,156,6,[w40,w71,w428,w653,w656,w1304]⟩]
def catalogPart110 : List (Bank) := [⟨w919,0,156,6,[w249,w425,w619,w622,w666,w879]⟩,⟨w228,0,156,6,[w12,w62,w102,w1189,w1190,w1308]⟩,⟨w501,0,156,6,[w39,w181,w448,w466,w1003,w1007]⟩,⟨w228,0,156,6,[w12,w102,w209,w1189,w1190,w1200]⟩,⟨w613,12,156,6,[w140,w164,w569,w581,w921,w924]⟩,⟨w186,0,156,7,[w12,w103,w150,w171,w1224,w1228]⟩,⟨w186,0,156,7,[w12,w50,w103,w150,w1224,w1242]⟩,⟨w700,0,156,6,[w11,w83,w127,w473,w574,w843]⟩]
def catalogPart111 : List (Bank) := [⟨w888,0,156,5,[w56,w438,w657,w884,w1315]⟩,⟨w767,24,156,5,[w43,w70,w740,w760,w765]⟩,⟨w319,0,156,7,[w50,w86,w171,w256,w290,w1132,w1222]⟩,⟨w724,0,156,7,[w50,w262,w421,w689,w810,w854]⟩,⟨w319,0,156,7,[w16,w50,w171,w278,w290,w1132,w1222]⟩,⟨w724,0,156,7,[w50,w262,w575,w674,w810,w854]⟩,⟨w687,48,157,5,[w434,w866,w867,w1034]⟩,⟨w132,0,156,6,[w11,w16,w83,w87,w128,w1268]⟩]
def catalogPart112 : List (Bank) := [⟨w350,12,156,5,[w23,w60,w345,w349,w1110]⟩,⟨w611,12,156,6,[w140,w569,w926,w953,w1256]⟩,⟨w611,12,156,5,[w140,w926,w953,w1257]⟩,⟨w457,0,156,6,[w39,w448,w1029,w1045,w1330]⟩,⟨w457,0,156,5,[w39,w1029,w1045,w1331]⟩,⟨w721,48,157,6,[w244,w446,w817,w873,w983]⟩,⟨w710,48,157,6,[w171,w464,w673,w704,w834,w1000]⟩,⟨w723,48,157,6,[w265,w422,w676,w815,w983]⟩]
def catalogPart113 : List (Bank) := [⟨w225,0,156,5,[w56,w108,w223,w1196,w1314]⟩,⟨w710,48,157,6,[w153,w173,w464,w672,w834,w1026]⟩,⟨w710,48,157,6,[w153,w173,w464,w673,w834]⟩,⟨w700,0,156,6,[w11,w473,w686,w843,w858]⟩,⟨w700,0,156,6,[w11,w473,w695,w843,w858]⟩,⟨w198,36,156,5,[w55,w195,w1212,w1314]⟩,⟨w380,0,156,7,[w62,w85,w338,w372,w1086,w1107]⟩,⟨w131,0,156,5,[w11,w1270,w1281,w1340]⟩]
def catalogPart114 : List (Bank) := [⟨w319,0,156,7,[w50,w86,w290,w1132,w1156,w1222]⟩,⟨w132,0,156,6,[w11,w16,w1266,w1268,w1344]⟩,⟨w132,0,156,6,[w11,w18,w87,w1268,w1344]⟩,⟨w904,0,156,6,[w367,w470,w632,w639,w797,w877]⟩,⟨w904,0,156,6,[w470,w632,w639,w667,w797,w877]⟩,⟨w730,48,157,7,[w168,w295,w308,w479,w668,w803]⟩,⟨w904,0,156,6,[w470,w632,w639,w1096]⟩,⟨w302,12,156,6,[w48,w257,w290,w1147,w1156]⟩]
def catalogPart115 : List (Bank) := [⟨w160,24,156,5,[w38,w157,w1251,w1328]⟩,⟨w205,12,156,5,[w27,w60,w194,w204,w1208]⟩,⟨w131,0,156,6,[w11,w1270,w1281,w1353]⟩,⟨w132,0,156,6,[w11,w16,w87,w1266,w1268,w1347]⟩,⟨w519,0,156,6,[w284,w462,w981,w1013,w1142]⟩,⟨w302,12,156,6,[w48,w147,w290,w1147,w1243]⟩,⟨w132,0,156,6,[w11,w16,w92,w1266,w1268]⟩,⟨w904,0,156,6,[w470,w632,w797,w892,w1096]⟩]
def catalogPart116 : List (Bank) := [⟨w186,0,156,7,[w12,w50,w1224,w1246,w1263]⟩,⟨w166,12,156,5,[w28,w48,w152,w165,w1245]⟩,⟨w501,0,156,6,[w39,w181,w466,w1003,w1232]⟩,⟨w519,0,156,6,[w311,w462,w981,w1142]⟩,⟨w205,12,156,5,[w27,w188,w204,w1208,w1216]⟩,⟨w131,0,156,5,[w83,w1270,w1279,w1353]⟩,⟨w710,48,157,6,[w153,w171,w672,w837,w926,w1000]⟩,⟨w710,48,157,6,[w153,w171,w673,w837,w1000]⟩]
def catalogPart117 : List (Bank) := [⟨w700,0,156,6,[w83,w574,w686,w843,w849]⟩,⟨w700,0,156,6,[w83,w574,w695,w843,w849]⟩,⟨w198,36,156,5,[w187,w197,w1212,w1216]⟩,⟨w380,0,156,7,[w16,w209,w338,w362,w1086,w1095]⟩,⟨w828,24,156,6,[w264,w712,w716,w743,w756,w792]⟩,⟨w132,0,156,6,[w83,w87,w1266,w1268,w1287]⟩,⟨w319,0,156,7,[w16,w171,w290,w1132,w1140,w1222]⟩,⟨w977,12,156,6,[w348,w521,w527,w584,w792,w957]⟩]
def catalogPart118 : List (Bank) := [⟨w977,12,156,6,[w521,w527,w548,w584,w792,w957]⟩,⟨w730,48,157,7,[w168,w295,w668,w803,w837,w979]⟩,⟨w132,0,156,6,[w16,w83,w84,w1268,w1287]⟩,⟨w977,12,156,6,[w521,w527,w584,w1108]⟩,⟨w316,0,156,6,[w169,w279,w290,w1137,w1140]⟩,⟨w160,24,156,5,[w139,w159,w1251,w1254]⟩,⟨w782,24,156,6,[w156,w733,w737,w742,w756,w771]⟩,⟨w710,48,157,6,[w153,w173,w464,w672,w837]⟩]
def catalogPart119 : List (Bank) := [⟨w710,48,157,6,[w153,w173,w672,w837,w1000]⟩,⟨w379,48,157,6,[w88,w210,w1088,w1099]⟩,⟨w501,0,156,6,[w154,w448,w495,w1003,w1011]⟩,⟨w319,0,156,7,[w16,w86,w290,w1132,w1140,w1222]⟩,⟨w225,0,156,5,[w108,w193,w207,w223,w1196]⟩,⟨w131,0,156,6,[w83,w1270,w1281,w1353]⟩,⟨w132,0,156,6,[w16,w83,w87,w1266,w1268,w1288]⟩,⟨w132,0,156,6,[w17,w83,w87,w1266,w1268]⟩]
def catalogPart120 : List (Bank) := [⟨w316,0,156,6,[w133,w169,w290,w1137,w1230]⟩,⟨w977,12,156,6,[w521,w584,w792,w961,w1108]⟩,⟨w186,0,156,7,[w103,w171,w1224,w1229,w1263]⟩,⟨w183,0,156,5,[w109,w151,w169,w182,w1233]⟩,⟨w613,12,156,6,[w140,w164,w581,w921,w1244]⟩,⟨w628,12,156,6,[w272,w578,w912,w1158]⟩,⟨w613,12,156,6,[w154,w569,w597,w921,w934]⟩,⟨w319,0,156,7,[w16,w86,w290,w1132,w1156,w1222]⟩]
def catalogPart121 : List (Bank) := [⟨w890,0,156,6,[w40,w71,w428,w654,w656,w887]⟩,⟨w700,0,156,6,[w11,w83,w473,w686,w844,w845]⟩,⟨w700,0,156,6,[w11,w83,w574,w695,w844,w845]⟩,⟨w919,0,156,6,[w249,w425,w620,w622,w819,w879]⟩,⟨w228,0,156,6,[w12,w62,w102,w221,w1186,w1190]⟩,⟨w225,0,156,5,[w56,w215,w1191,w1197]⟩,⟨w228,0,156,6,[w12,w102,w200,w209,w1186,w1190]⟩,⟨w205,12,156,5,[w68,w188,w1205,w1210]⟩]
def catalogPart122 : List (Bank) := [⟨w378,0,157,6,[w99,w206,w334,w1089,w1093,w1103]⟩,⟨w225,0,156,5,[w56,w108,w207,w220,w1191]⟩,⟨w767,24,156,5,[w43,w70,w741,w760,w766]⟩,⟨w1063,0,156,6,[w62,w410,w437,w657,w662,w1049]⟩,⟨w1063,0,156,6,[w62,w410,w437,w657,w1310]⟩,⟨w681,0,156,5,[w441,w680,w869,w1039]⟩,⟨w378,0,157,6,[w99,w206,w334,w361,w1093,w1284]⟩,⟨w378,0,157,6,[w99,w206,w334,w361,w1093,w1292]⟩]
def catalogPart123 : List (Bank) := [⟨w228,0,156,6,[w62,w102,w209,w219,w1186]⟩,⟨w1073,0,156,6,[w209,w402,w539,w543,w551,w1049]⟩,⟨w1073,0,156,6,[w209,w402,w539,w551,w1202]⟩,⟨w681,0,156,5,[w550,w670,w869,w949]⟩,⟨w707,0,156,7,[w141,w171,w672,w835,w926,w1012]⟩,⟨w706,0,160,5,[w141,w668,w863,w930,w1033]⟩,⟨w1073,0,156,6,[w209,w402,w539,w739,w1049]⟩,⟨w693,0,156,7,[w40,w50,w672,w852,w936,w1029]⟩]
def catalogPart124 : List (Bank) := [⟨w692,0,157,5,[w40,w668,w861,w951,w1032]⟩,⟨w378,0,157,6,[w206,w334,w361,w374,w1089,w1093]⟩,⟨w378,0,157,6,[w206,w334,w361,w375,w1089,w1093]⟩,⟨w228,0,156,6,[w12,w62,w203,w209,w1186]⟩,⟨w1063,0,156,6,[w62,w410,w657,w745,w1049]⟩,⟨w882,0,156,5,[w440,w663,w748,w878]⟩,⟨w350,12,156,5,[w23,w60,w345,w348,w1106]⟩,⟨w722,0,157,6,[w262,w445,w668,w813,w988,w1028]⟩]
def catalogPart125 : List (Bank) := [⟨w998,12,156,6,[w249,w507,w714,w820,w958]⟩,⟨w370,0,156,6,[w89,w209,w368,w1094,w1098]⟩,⟨w1145,0,156,7,[w209,w305,w469,w632,w1016,w1049]⟩,⟨w727,0,160,6,[w284,w554,w668,w814,w911,w929]⟩,⟨w919,0,156,6,[w249,w620,w714,w819,w879]⟩,⟨w1129,0,156,7,[w62,w325,w521,w575,w938,w1049]⟩,⟨w351,0,156,6,[w15,w62,w347,w1106,w1110]⟩,⟨w351,0,156,6,[w15,w62,w348,w1106,w1110]⟩]
def catalogPart126 : List (Bank) := [⟨w380,0,156,7,[w62,w209,w1085,w1092,w1101]⟩,⟨w351,0,156,6,[w62,w1106,w1110,w1112]⟩,⟨w370,0,156,6,[w209,w1094,w1098,w1104]⟩,⟨w241,0,156,6,[w71,w107,w237,w1174,w1196,w1197]⟩,⟨w890,0,156,6,[w71,w428,w654,w657,w889]⟩,⟨w890,0,156,6,[w71,w428,w654,w657,w887]⟩,⟨w186,0,156,7,[w50,w103,w171,w1221,w1229,w1270]⟩,⟨w186,0,156,7,[w50,w51,w103,w171,w1221,w1270]⟩]
def catalogPart127 : List (Bank) := [⟨w1079,48,157,7,[w153,w236,w396,w481,w649]⟩,⟨w235,12,156,6,[w76,w229,w1181,w1208,w1212]⟩,⟨w709,0,157,6,[w158,w168,w480,w833,w1231]⟩,⟨w242,0,157,6,[w113,w158,w196,w236,w1177]⟩,⟨w186,0,156,7,[w12,w50,w171,w1221,w1246,w1270]⟩,⟨w1079,48,157,7,[w153,w236,w396,w500,w644]⟩,⟨w241,0,156,6,[w71,w237,w1174,w1196,w1212]⟩,⟨w709,0,157,6,[w158,w168,w698,w833,w1001]⟩]
def catalogPart128 : List (Bank) := [⟨w394,12,156,6,[w22,w76,w1076,w1110,w1298]⟩,⟨w394,12,156,6,[w22,w76,w391,w1076,w1110]⟩,⟨w693,0,156,7,[w50,w429,w672,w852,w860,w1029]⟩,⟨w707,0,156,7,[w171,w551,w672,w835,w850,w926]⟩,⟨w318,0,157,6,[w100,w168,w244,w1135,w1138,w1149]⟩,⟨w241,0,156,6,[w71,w107,w234,w237,w1174,w1233]⟩,⟨w963,12,156,6,[w76,w544,w582,w932,w940,w958]⟩,⟨w963,12,156,6,[w76,w544,w740,w745,w958]⟩]
def catalogPart129 : List (Bank) := [⟨w896,0,156,6,[w237,w648,w735,w739,w879]⟩,⟨w1073,0,156,6,[w402,w416,w539,w551,w1049]⟩,⟨w241,0,156,6,[w71,w107,w1174,w1196,w1302]⟩,⟨w205,12,156,5,[w27,w60,w194,w203,w1205]⟩,⟨w709,0,157,6,[w154,w480,w668,w833,w1007,w1025]⟩,⟨w380,0,156,7,[w62,w85,w338,w1085,w1092,w1268]⟩,⟨w228,0,156,6,[w62,w102,w221,w1186,w1196]⟩,⟨w971,12,156,6,[w141,w536,w735,w777,w958]⟩]
def catalogPart130 : List (Bank) := [⟨w228,0,156,6,[w62,w102,w222,w1186,w1196]⟩,⟨w117,0,156,3,[w1275,w1295,w1374]⟩,⟨w131,0,156,6,[w11,w12,w116,w124,w1262]⟩,⟨w709,0,157,6,[w154,w497,w668,w833,w1007]⟩,⟨w319,0,156,7,[w50,w86,w290,w1131,w1137,w1224]⟩,⟨w380,0,156,7,[w62,w85,w1085,w1092,w1189]⟩,⟨w132,0,156,6,[w11,w16,w1265,w1270,w1349]⟩,⟨w216,0,156,5,[w110,w208,w1199,w1219]⟩]
def catalogPart131 : List (Bank) := [⟨w727,0,160,6,[w284,w567,w668,w910,w990]⟩,⟨w121,0,156,5,[w91,w1285,w1290,w1373]⟩,⟨w319,0,156,7,[w50,w86,w290,w1131,w1137,w1233]⟩,⟨w779,24,156,5,[w735,w736,w739,w756]⟩,⟨w611,12,156,5,[w560,w927,w948,w1258]⟩,⟨w166,12,156,5,[w28,w48,w152,w163,w1242]⟩,⟨w709,0,157,6,[w180,w480,w668,w833,w1007]⟩,⟨w176,0,156,5,[w111,w170,w1236,w1259]⟩]
def catalogPart132 : List (Bank) := [⟨w131,0,156,5,[w12,w1262,w1293,w1351]⟩,⟨w225,0,156,5,[w108,w207,w219,w1191,w1200]⟩,⟨w1063,0,156,6,[w410,w415,w437,w657,w1049]⟩,⟨w241,0,156,6,[w107,w237,w1174,w1178,w1196]⟩,⟨w205,12,156,5,[w188,w1205,w1208,w1212]⟩,⟨w225,0,156,5,[w108,w193,w207,w219,w1191]⟩,⟨w32,12,156,3,[w1337,w1355,w1375]⟩,⟨w131,0,156,6,[w14,w83,w104,w124,w1262]⟩]
def catalogPart133 : List (Bank) := [⟨w709,0,157,6,[w154,w168,w481,w668,w929,w1001]⟩,⟨w380,0,156,7,[w16,w209,w338,w1085,w1101,w1268]⟩,⟨w228,0,156,6,[w12,w200,w209,w1186,w1208]⟩,⟨w890,0,156,6,[w40,w654,w740,w763,w879]⟩,⟨w228,0,156,6,[w12,w201,w209,w1186,w1208]⟩,⟨w709,0,157,6,[w154,w168,w481,w668,w1008]⟩,⟨w132,0,156,6,[w83,w87,w1265,w1270,w1289]⟩,⟨w319,0,156,7,[w16,w171,w290,w1131,w1147,w1224]⟩]
def catalogPart134 : List (Bank) := [⟨w380,0,156,7,[w16,w209,w1085,w1101,w1189]⟩,⟨w69,12,156,5,[w29,w61,w1306,w1317]⟩,⟨w722,0,157,6,[w262,w446,w668,w916,w984]⟩,⟨w36,0,156,5,[w15,w1342,w1350,w1372]⟩,⟨w319,0,156,7,[w16,w171,w290,w1131,w1147,w1245]⟩,⟨w767,24,156,5,[w740,w741,w745,w756]⟩,⟨w457,0,156,5,[w430,w1030,w1038,w1333]⟩,⟨w183,0,156,6,[w109,w169,w1228,w1294,w1333]⟩]
def catalogPart135 : List (Bank) := [⟨w183,0,156,5,[w109,w151,w169,w178,w1228]⟩,⟨w709,0,157,6,[w168,w481,w668,w846,w1001]⟩,⟨w54,12,156,5,[w30,w49,w1319,w1334]⟩,⟨w131,0,156,5,[w104,w1262,w1294,w1354]⟩,⟨w176,0,156,5,[w137,w170,w1236,w1259]⟩,⟨w228,0,156,6,[w12,w62,w102,w209,w227,w1190]⟩,⟨w132,0,156,6,[w11,w19,w83,w87,w1269]⟩,⟨w132,0,156,6,[w11,w16,w83,w104,w1269]⟩]
def catalogPart136 : List (Bank) := [⟨w700,0,156,6,[w11,w473,w608,w669,w845]⟩,⟨w613,12,156,6,[w140,w154,w569,w597,w924]⟩,⟨w700,0,156,6,[w83,w488,w574,w669,w845]⟩,⟨w319,0,156,7,[w16,w50,w86,w171,w290,w1222,w1268]⟩,⟨w131,0,156,5,[w11,w12,w83,w104,w122]⟩,⟨w1074,0,156,7,[w62,w209,w472,w574,w843,w1188]⟩,⟨w255,24,156,3,[w245,w254,w1364]⟩,⟨w1129,0,156,7,[w62,w433,w635,w792,w1108]⟩]
def catalogPart137 : List (Bank) := [⟨w350,12,156,5,[w60,w349,w1112]⟩,⟨w1129,0,156,7,[w62,w521,w575,w792,w1108]⟩,⟨w890,0,156,6,[w71,w428,w1029,w1304]⟩,⟨w380,0,156,7,[w16,w62,w85,w338,w1107,w1268]⟩,⟨w519,0,156,6,[w284,w448,w994,w1152]⟩,⟨w501,0,156,6,[w39,w466,w1017,w1031]⟩,⟨w380,0,156,7,[w16,w85,w209,w338,w1095,w1268]⟩,⟨w613,12,156,6,[w140,w581,w928,w939]⟩]
def catalogPart138 : List (Bank) := [⟨w501,0,156,6,[w39,w495,w1003,w1021,w1232]⟩,⟨w131,0,156,5,[w1270,w1279,w1282,w1353]⟩,⟨w613,12,156,6,[w140,w597,w921,w943,w1244]⟩,⟨w131,0,156,5,[w1270,w1281,w1340,w1356]⟩,⟨w132,0,156,5,[w17,w92,w1266,w1268]⟩,⟨w890,0,156,7,[w40,w428,w651,w653,w654,w879]⟩,⟨w779,24,156,5,[w143,w230,w735,w736]⟩,⟨w693,0,156,7,[w40,w50,w852,w1029,w1322,w1324]⟩]
def catalogPart139 : List (Bank) := [⟨w1073,0,156,6,[w402,w539,w551,w1202,w1370]⟩,⟨w369,0,156,5,[w1094,w1098,w1105,w1204]⟩,⟨w719,0,156,7,[w253,w672,w816,w916,w991]⟩,⟨w376,0,156,6,[w93,w1090,w1092,w1095,w1196]⟩,⟨w693,0,156,7,[w429,w672,w852,w870,w874,w1029]⟩,⟨w707,0,156,7,[w141,w171,w835,w926,w1238,w1239]⟩,⟨w1063,0,156,6,[w410,w437,w657,w1310,w1369]⟩,⟨w350,12,156,5,[w1106,w1110,w1113,w1311]⟩]
def catalogPart140 : List (Bank) := [⟨w719,0,156,7,[w253,w672,w816,w914,w995]⟩,⟨w365,12,156,6,[w20,w1100,w1101,w1107,w1208]⟩,⟨w707,0,156,7,[w551,w672,w835,w871,w875,w926]⟩,⟨w919,0,156,6,[w249,w425,w619,w622,w1082]⟩,⟨w998,12,156,6,[w249,w506,w509,w557,w1082]⟩,⟨w710,48,157,7,[w153,w464,w673,w834,w1000,w1005]⟩,⟨w719,0,156,7,[w249,w672,w872,w916,w991]⟩,⟨w186,0,156,6,[w50,w1233,w1246,w1263]⟩]
def catalogPart141 : List (Bank) := [⟨w711,0,156,7,[w154,w672,w836,w923,w1003]⟩,⟨w376,0,156,6,[w93,w1092,w1095,w1193]⟩,⟨w710,48,157,7,[w153,w171,w464,w481,w673,w1000]⟩,⟨w719,0,156,7,[w249,w672,w872,w914,w995]⟩,⟨w186,0,156,6,[w171,w1229,w1245,w1263]⟩,⟨w711,0,156,7,[w154,w672,w853,w921,w1006]⟩,⟨w365,12,156,6,[w20,w1101,w1107,w1206]⟩]
def catalogChunks := [catalogPart0,catalogPart1,catalogPart2,catalogPart3,catalogPart4,catalogPart5,catalogPart6,catalogPart7,catalogPart8,catalogPart9,catalogPart10,catalogPart11,catalogPart12,catalogPart13,catalogPart14,catalogPart15,catalogPart16,catalogPart17,catalogPart18,catalogPart19,catalogPart20,catalogPart21,catalogPart22,catalogPart23,catalogPart24,catalogPart25,catalogPart26,catalogPart27,catalogPart28,catalogPart29,catalogPart30,catalogPart31,catalogPart32,catalogPart33,catalogPart34,catalogPart35,catalogPart36,catalogPart37,catalogPart38,catalogPart39,catalogPart40,catalogPart41,catalogPart42,catalogPart43,catalogPart44,catalogPart45,catalogPart46,catalogPart47,catalogPart48,catalogPart49,catalogPart50,catalogPart51,catalogPart52,catalogPart53,catalogPart54,catalogPart55,catalogPart56,catalogPart57,catalogPart58,catalogPart59,catalogPart60,catalogPart61,catalogPart62,catalogPart63,catalogPart64,catalogPart65,catalogPart66,catalogPart67,catalogPart68,catalogPart69,catalogPart70,catalogPart71,catalogPart72,catalogPart73,catalogPart74,catalogPart75,catalogPart76,catalogPart77,catalogPart78,catalogPart79,catalogPart80,catalogPart81,catalogPart82,catalogPart83,catalogPart84,catalogPart85,catalogPart86,catalogPart87,catalogPart88,catalogPart89,catalogPart90,catalogPart91,catalogPart92,catalogPart93,catalogPart94,catalogPart95,catalogPart96,catalogPart97,catalogPart98,catalogPart99,catalogPart100,catalogPart101,catalogPart102,catalogPart103,catalogPart104,catalogPart105,catalogPart106,catalogPart107,catalogPart108,catalogPart109,catalogPart110,catalogPart111,catalogPart112,catalogPart113,catalogPart114,catalogPart115,catalogPart116,catalogPart117,catalogPart118,catalogPart119,catalogPart120,catalogPart121,catalogPart122,catalogPart123,catalogPart124,catalogPart125,catalogPart126,catalogPart127,catalogPart128,catalogPart129,catalogPart130,catalogPart131,catalogPart132,catalogPart133,catalogPart134,catalogPart135,catalogPart136,catalogPart137,catalogPart138,catalogPart139,catalogPart140,catalogPart141]
def catalog := joinChunks catalogChunks
def endpoint : List (List ℕ) := [[w5,w78,w296,w395,w486,w576,w1052],[w5,w239,w296,w408,w459,w593,w1052],[w6,w77,w398,w459,w590,w594,w1052],[w6,w77,w398,w459,w590,w1056],[w6,w78,w296,w395,w459,w590,w1052],[w6,w78,w398,w459,w590,w1052],[w6,w238,w398,w483,w487,w576,w1052],[w6,w238,w398,w483,w576,w1056],[w6,w239,w296,w408,w483,w576,w1052],[w6,w239,w398,w483,w576,w1052]]
def level2Part0 : List (List ℕ × List ℕ) := [([w4,w5,w6,w77,w238,w398,w459,w576,w1052],[551,669,667,281]),([w4,w5,w6,w77,w322,w384,w459,w576,w1052],[551,667,91]),([w4,w5,w6,w238,w303,w384,w459,w576,w1052],[551,669,17]),([w5,w6,w7,w77,w238,w398,w459,w576,w1052],[551,177,195,677,673,281])]
def level2Part1 : List (List ℕ × List ℕ) := [([w5,w6,w7,w77,w322,w384,w459,w576,w1052],[551,177,195,673,91]),([w5,w6,w7,w238,w303,w384,w459,w576,w1052],[551,177,195,677,17]),([w5,w6,w77,w238,w296,w384,w459,w590,w1056],[]),([w5,w6,w77,w238,w296,w384,w483,w576,w1056],[])]
def level2Part2 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w299,w384,w459,w576,w841,w1052],[57,11,213,25,41,29,11,211,55,47]),([w5,w6,w77,w238,w299,w389,w459,w576,w1052],[]),([w5,w6,w77,w238,w300,w384,w459,w576,w1056],[231,199]),([w5,w6,w77,w238,w300,w384,w459,w593,w1052],[61,45,63,7,199,41,917,17])]
def level2Part3 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w300,w384,w486,w576,w1052],[61,45,51,7,231,329,913,17]),([w5,w6,w77,w239,w296,w384,w483,w576,w1052],[]),([w5,w6,w77,w239,w299,w384,w459,w576,w1052],[]),([w5,w6,w77,w296,w459,w576,w798,w1068],[43,203,193,105,85,247,35,25,33])]
def level2Part4 : List (List ℕ × List ℕ) := [([w5,w6,w77,w322,w384,w459,w798,w1060],[345,573,573,727,345,221,1,47,47,5,305,47,47,47,1,79,1,79,5,47,5,47,305,47,1,79,1,47,221,47,47,221,1,961,221,47,1,707,221,47,47,1,1,1,47,47,47,5,23,5,47,47,47,1,47,5,5,5,47,47,47,1,47,305,47,47,1,79,1,47,79,47,1019,345,995,345,221,1,47,23,47,5,47,5,47,47,79,1]),([w5,w6,w77,w398,w459,w576,w590,w1052],[7,697,1,131,7,181,181,563]),([w5,w6,w77,w398,w459,w576,w808,w1052],[71,441,441,725,281,29,11,147,5,147,5,1041,29,11,71,29,29,29,5,147,147,29,5,71,23,29,11,29,147,29,5,29,5,29,29,29,11,29,29,5,147,5,29,5,147,71,11,11,29,5,5,147,71,71,5,699,147,29,23,5,29,5,29,29,29,11,29,745,281,713,281,29,29,147,11,147,5,29,5,71,11,29,23]),([w5,w6,w77,w398,w459,w576,w1056],[21,21,97,21,21,6,21,97,21,331,21,97,393,21,9,21,97,21,97,97,9,97,97,319,97,97,97,425,97,425,293,21,21,97,9,97,97,645])]
def level2Part5 : List (List ℕ × List ℕ) := [([w5,w6,w77,w398,w459,w590,w1052],[21,21,21,69,1,741,21,49,21,501,21,69,21,49,21,21,21,69,21,21,69,49,69,69,49,131,69,181,349,69,49,49,21,21,69,49,69,423,49]),([w5,w6,w78,w238,w296,w384,w459,w590,w1052],[]),([w5,w6,w78,w238,w299,w384,w459,w576,w1052],[]),([w5,w6,w78,w296,w395,w459,w576,w1052],[8,0,331,431,469,431,13,703])]
def level2Part6 : List (List ℕ × List ℕ) := [([w5,w6,w78,w398,w459,w576,w1052],[21,21,21,21,10,21,159,21,95,21,953,21,13,21,159,331,21,95,431,95,957,469,95,131,13,159,703,13,95,95,21,21,321,95,13,159,95]),([w5,w6,w238,w296,w459,w576,w798,w1059],[205,335,191,105,79,137,223,29,33]),([w5,w6,w238,w303,w384,w576,w798,w1069],[613,575,575,729,613,229,1,55,55,1,495,55,35,55,23,85,23,85,1,55,35,55,495,55,1,85,1,55,229,55,55,229,1,933,229,55,23,699,229,55,55,23,23,1,55,55,55,1,1,1,55,55,55,1,55,1,55,35,55,55,35,23,55,495,55,55,1,85,1,55,85,55,1023,613,997,613,229,23,55,1,55,35,495,1,55,35,85,23]),([w5,w6,w238,w398,w459,w483,w576,w1052],[7,5,695,119,7,185,185,565])]
def level2Part7 : List (List ℕ × List ℕ) := [([w5,w6,w238,w398,w459,w576,w800,w1052],[71,441,441,725,281,25,1,201,25,1043,25,1,71,11,71,25,11,25,11,201,25,71,1,71,1,25,1,25,201,11,11,25,25,25,1,25,11,25,25,11,25,1,71,11,201,71,71,1,25,25,1,25,1,25,25,25,1,71,71,71,1,707,71,25,1,1,25,745,281,713,281,25,11,201,11,25,25,71,1,71,35,25,1]),([w5,w6,w238,w398,w459,w576,w1056],[19,19,37,19,14,19,37,19,19,313,19,37,399,19,9,19,37,19,37,37,9,37,37,321,37,37,37,295,433,37,433,19,19,37,9,37,37,555]),([w5,w6,w238,w398,w483,w576,w1052],[19,19,19,73,19,743,19,59,5,501,19,73,19,59,19,19,19,19,73,19,73,59,73,73,59,119,185,73,59,347,73,59,19,19,73,59,435,73,59]),([w5,w6,w239,w296,w408,w459,w576,w1052],[16,2,313,439,477,439,15,711])]
def level2Part8 : List (List ℕ × List ℕ) := [([w5,w6,w239,w398,w459,w576,w1052],[19,19,19,18,19,161,19,19,95,19,19,161,979,19,15,313,19,95,439,95,981,477,95,119,161,15,95,711,15,95,19,19,319,95,161,15,95]),([w5,w6,w296,w384,w502,w602,w798,w1052],[41,1061,41,41,41,41,41,41,5,41,5,41,41,35,41,41,41,5,2217,41,5,41,35,41,41,41,41,5,353,353,353,5,75,35,209,353,41,41,75,75,977,75,5,5,5,209,5,353,41,35,75,1,5,75,5,75,41,41,5,75,35,209,41,41,5,75,41,35,929,41,75,41,41,41,41,41,353,353,353,5,75,5,209,137,41,35,75,75]),([w5,w77,w238,w300,w384,w459,w576,w1056],[759,757,45,2213,63,2209,7,9,9,231,231,199,199]),([w5,w77,w238,w300,w459,w576,w1056],[3,7,3,7,3,759,3,7,757,3,7,3,7,7,285,7,7,7,7,7,963,327,7,7,7,7,7,937,7,7,7,7,107,7,7,317,315,3,7,7,7,7,7,297])]
def level2Part9 : List (List ℕ × List ℕ) := [([w5,w77,w238,w384,w459,w576,w905,w1056],[301,303,301,473,463,451]),([w5,w77,w238,w384,w459,w576,w978,w1056],[301,303,303,481,465,543]),([w5,w77,w300,w384,w459,w576,w1056],[21,63,21,7,9,21,757,21,63,331,63,45,63,9,63,319,393,7,9,63,39,63,63,9,7,63,393,63,63,425,63,425,293,21,63,63,9,63,63,645]),([w5,w78,w296,w384,w486,w576,w1052],[21,21,13,21,2257,21,51,21,51,431,431,51,0,13,2211,469,953,51,13,51,51,51,51,51,13,51,13,51,51,51,331,51,51,51,21,321,51,13,1,51,51])]
def level2Part10 : List (List ℕ × List ℕ) := [([w5,w238,w300,w384,w459,w576,w1056],[19,45,19,7,9,759,19,45,19,313,45,45,45,9,45,321,399,7,9,45,39,45,45,9,45,7,399,45,45,295,433,45,433,19,45,45,9,45,45,663]),([w5,w239,w296,w384,w459,w593,w1052],[19,19,15,2267,19,53,19,19,53,439,439,53,2,15,2215,477,979,53,15,53,53,53,53,53,53,15,15,53,11,53,53,313,53,53,19,319,53,15,53,23,53]),([w6,w77,w238,w296,w384,w459,w590,w980,w1052],[511,605,1031]),([w6,w77,w238,w296,w384,w483,w576,w906,w1052],[513,607,1029])]
def level2Part11 : List (List ℕ × List ℕ) := [([w6,w77,w238,w296,w459,w590,w1056],[1069,3,67,507,3,81,757,3,67,3,81,2247,67,81,67,67,81,37,67,67,2237,327,81,67,81,81,387,81,507,67,81,131,67,81,261,317,117,3,67,81,67,81,503,687]),([w6,w77,w238,w296,w483,w576,w1056],[601,3,81,1067,3,43,759,3,43,2249,3,81,81,43,285,81,43,395,37,81,81,601,43,43,43,43,81,43,2225,119,43,81,43,245,81,117,315,3,81,43,43,483,81,687]),([w6,w77,w238,w299,w384,w459,w576,w842,w1052],[1065,1063,373]),([w6,w77,w238,w300,w459,w590,w1052],[3,3,317,3,7,757,3,7,7,7,7,7,7,7,7,7,7,327,7,7,7,7,63,7,7,7,7,7,1,7,261,7,7,3,7,7,7,7,503,7])]
def level2Part12 : List (List ℕ × List ℕ) := [([w6,w77,w238,w300,w483,w576,w1052],[3,3,315,3,7,759,3,7,7,7,285,7,7,45,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,245,7,7,7,3,7,7,7,483,7,7]),([w6,w77,w239,w296,w483,w576,w1052],[601,3,89,3,43,89,315,3,189,1067,3,43,89,309,285,89,43,395,73,89,89,43,309,43,309,189,309,43,119,43,131,43,245,189,43,43,43,3,89,309,43,483,189,43]),([w6,w77,w296,w384,w459,w590,w594,w1052],[1071,2251,4,225,63,151,181,51]),([w6,w77,w296,w384,w459,w590,w980,w1052],[511,605,749,505,77,151,719])]
def level2Part13 : List (List ℕ × List ℕ) := [([w6,w77,w296,w384,w459,w590,w1056],[1069,21,97,757,21,49,599,21,21,21,97,2251,97,49,97,21,97,97,319,6,49,21,49,97,225,49,21,701,21,599,181,97,2223,21,97,49,21,97,423,2221]),([w6,w77,w296,w384,w486,w590,w1052],[2257,21,51,2255,21,51,2253,21,21,21,51,51,51,21,51,51,51,2229,51,21,39,51,225,51,21,2227,21,51,51,51,51,51,21,51,51,21,1,487,51]),([w6,w77,w296,w459,w590,w808,w1052],[3,29,3,29,3,407,3,3,29,7,29,29,17,29,1059,29,29,29,203,29,29,29,119,3,131,7,29,203,7,29,3,245,261,15,91,203,29,29,93,29,203,29,3,29,29,461,1027,203,29]),([w6,w77,w300,w384,w459,w590,w1052],[21,21,2255,21,63,757,21,49,63,45,63,21,63,63,49,599,7,21,63,39,63,1,7,7,21,49,181,63,49,49,21,63,63,21,63,423,49])]
def level2Part14 : List (List ℕ × List ℕ) := [([w6,w77,w398,w459,w576,w590,w1052],[159,7,51,93,1047,1,97,1,93,1,1,1,1,1,1,225,93,1,7,181,93,1,181,563,93,1,1,1,1,249,1,93,93,1,747,1]),([w6,w77,w398,w459,w590,w1052],[1,10,69,15,599,49,2229,69,69,21,4,1,6,49,1,69,49,49,1,69,1,69,69,69,49,1,15,49,1,225,49,1,49,21,181,69,1,69,49,49,1,49,49,753,21,69,1,49,49,69,69,423,1049,49,1]),([w6,w78,w238,w296,w459,w590,w1052],[507,3,33,3,67,317,3,187,1025,1069,3,67,507,33,285,67,187,2219,363,67,327,33,67,33,33,387,33,67,67,119,131,67,187,261,67,67,67,3,537,33,67,187,503,67]),([w6,w78,w296,w384,w459,w590,w1052],[21,159,2259,21,21,2257,21,69,1071,1069,21,159,2233,159,8,21,469,159,10,159,21,159,69,225,79,21,2231,21,159,181,69,159,159,21,321,159,21,69,733,159])]
def level2Part15 : List (List ℕ × List ℕ) := [([w6,w238,w296,w384,w483,w487,w576,w1052],[1073,2261,12,227,45,151,185,53]),([w6,w238,w296,w384,w483,w576,w906,w1052],[513,607,751,587,83,151,723]),([w6,w238,w296,w384,w483,w576,w1056],[1067,19,37,759,19,59,603,19,19,2261,19,37,37,59,37,19,37,37,321,14,59,19,227,59,37,59,709,19,19,603,185,37,2235,19,37,59,19,435,37,555]),([w6,w238,w296,w384,w483,w593,w1052],[2267,19,53,2265,19,53,2263,19,19,19,53,53,53,19,53,53,53,2241,53,19,227,53,53,53,2239,19,19,53,53,53,53,53,19,53,53,19,485,23,53])]
def level2Part16 : List (List ℕ × List ℕ) := [([w6,w238,w296,w483,w576,w800,w1052],[3,25,3,25,3,409,3,3,25,7,25,25,25,25,25,25,1051,25,205,25,25,3,119,25,131,7,25,205,7,25,3,245,261,115,25,5,17,205,25,25,205,25,3,25,25,1033,525,205,25]),([w6,w238,w300,w384,w483,w576,w1052],[19,19,2265,19,45,759,19,45,45,45,45,19,45,45,45,603,7,19,45,45,45,23,7,7,19,45,185,45,45,45,19,45,5,19,435,45,45]),([w6,w238,w398,w459,w483,w576,w1052],[161,7,1055,5,53,5,37,5,115,5,5,5,5,23,5,227,115,5,7,185,5,5,5,23,185,23,565,5,23,557,5,115,5,553,5,23]),([w6,w238,w398,w483,w576,w1052],[5,18,73,5,603,59,19,12,2241,73,73,19,14,59,5,73,59,59,5,73,73,5,5,73,59,23,19,227,59,5,59,23,59,5,185,73,5,59,59,5,73,59,59,755,19,73,5,59,59,435,1057,73,5,59,23])]
def level2Part17 : List (List ℕ × List ℕ) := [([w6,w239,w296,w384,w483,w576,w1052],[19,161,2269,19,19,1073,2267,19,73,1067,19,161,2245,161,16,19,477,161,18,161,19,227,161,73,85,2243,19,19,161,185,161,73,161,19,319,161,19,739,73,161]),([w77,w238,w299,w389,w459,w576,w798],[125,145,125,125,1011,17,125,17,125,475,125,27,145,145,1005,11,145,467,11,145,145,27,17,705,17,693,135,11,231,11,199,9,27,621,627,1035,27,257,27,125,145,1039,363,629,623,27]),([w77,w238,w459,w483,w576,w798,w1056],[7,7,7,277,7,7,7,45,7,7,7,3,449,31,7,7,7,7,7,7,7,3,447,153,7,7,341,7,3,7,585,153,131,7,131,7,3,3,3,7,7,7,131,7,3,297]),([w77,w238,w459,w576,w590,w798,w1056],[7,7,7,65,7,7,7,7,7,7,3,449,7,7,7,275,7,7,7,63,7,3,447,153,7,7,153,7,119,7,3,343,7,3,7,583,119,1,3,7,7,7,7,119,3,297])]
def level2Part18 : List (List ℕ × List ℕ) := [([w77,w238,w459,w590,w798,w1056],[65,31,7,7,277,7,65,7,65,65,3,65,3,3,3,449,65,31,7,31,7,7,275,31,3,31,3,3,3,447,31,3,153,153,153,341,3,3,7,585,3,343,3,119,583,3,3,3,3,65,7,31,7,273,7,271,119,3,3,377,377]),([w77,w238,w483,w576,w798,w1056],[65,31,7,7,277,65,65,7,65,7,3,65,3,3,3,449,65,31,7,31,31,7,275,7,3,31,3,3,3,447,31,3,153,153,153,3,341,3,131,585,343,3,3,7,583,3,3,3,3,65,7,31,7,273,131,271,7,3,3,377,377])]
def level2Chunks := [level2Part0,level2Part1,level2Part2,level2Part3,level2Part4,level2Part5,level2Part6,level2Part7,level2Part8,level2Part9,level2Part10,level2Part11,level2Part12,level2Part13,level2Part14,level2Part15,level2Part16,level2Part17,level2Part18]
def level2 := joinChunks level2Chunks
def rows2 := level2.map Prod.fst
def level1Part0 : List (List ℕ × List ℕ) := [([w0,w5,w6,w77,w238,w296,w384,w459,w576,w1052],[11,1563,11,17,1429,11,11,1385,11,11,1355,11,11,1331,11,35,1315,11,39,1307,11,39,57,17,17,85,17,11,11,75,17,39,79,11,11,11,41,11,35,71,11,11,55,35,39,47,39,39]),([w4,w5,w6,w77,w238,w296,w384,w459,w576,w1052],[115,93,151,117,551,149,139,155,4,329,2,41,0,1287,669,667,17]),([w5,w6,w7,w77,w238,w296,w384,w459,w576,w1052],[551,87,177,195,1767,1763,1761,1759,10,329,8,41,6,1289,677,673,17]),([w5,w6,w8,w238,w296,w459,w576,w798,w1052],[205,335,1771,191,105,1669,1651,1639,50,79,137,223,29,33])]
def level1Part1 : List (List ℕ × List ℕ) := [([w5,w6,w77,w80,w296,w459,w576,w798,w1052],[43,203,193,1773,105,85,247,35,25,1521,1497,1489,30,33]),([w5,w6,w77,w238,w296,w299,w384,w459,w576,w798,w1052],[57,1,495,213,25,1511,41,29,211,16,11,233,55,47,219]),([w5,w6,w77,w238,w296,w300,w384,w459,w576,w798,w1052],[499,1665,213,25,1517,41,29,1393,1391,1,233,55,47,219]),([w5,w6,w77,w238,w296,w384,w388,w459,w576,w798,w1052],[57,85,1627,213,201,79,1479,41,147,1399,113,11,55,47,37])]
def level1Part2 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w389,w459,w576,w798,w1052],[157,5,85,1629,213,201,79,1481,41,147,1401,233,55,47,37]),([w5,w6,w77,w238,w296,w384,w414,w459,w576,w798],[671,57,149,215,123,163,193,191,443,85,253,75,25,79,209,267,29,211,265,263,113,1]),([w5,w6,w77,w238,w296,w384,w459,w483,w576,w798,w1052],[571,5,85,75,25,305,325,147,211,113,681,229,11,417,37]),([w5,w6,w77,w238,w296,w384,w459,w486,w576,w798,w1052],[589,85,1,75,25,305,1455,147,211,113,1335,1333,417,37])]
def level1Part3 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w576,w590,w798,w1052],[569,1,269,213,201,79,41,29,71,113,367,679,417,11,37]),([w5,w6,w77,w238,w296,w384,w459,w576,w593,w798,w1052],[157,269,1597,201,79,41,5,29,71,113,367,1317,47,37]),([w5,w6,w77,w238,w296,w384,w459,w576,w731,w1052],[61,57,149,139,123,553,99,93,151,117,85,175,75,79,41,171,71,27,143,141,55,47,1]),([w5,w6,w77,w238,w296,w384,w459,w576,w798,w1052,w1055],[57,85,75,25,79,41,29,211,1,233,1337,1319,1309,11])]
def level1Part4 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w576,w798,w1052,w1056],[157,1,85,75,25,79,41,29,211,233,1339,1321,37]),([w5,w6,w77,w238,w296,w384,w459,w576,w798,w1056],[61,149,139,155,163,331,313,577,175,171,143,141]),([w5,w6,w77,w238,w296,w384,w459,w576,w798,w1060],[157,569,157,1,417,39,47,269,1,5,1,1601,1,1,201,1,39,79,5,1,5,209,5,5,1,5,29,5,39,71,1,5,1,1,1,5,113,5,39,5,5,5,909,1,39,37,39,1,1]),([w5,w6,w77,w238,w296,w384,w459,w576,w798,w1069],[243,571,589,5,229,35,1333,85,35,23,5,1,35,75,35,5,25,35,35,305,23,5,5,1459,5,5,147,5,35,211,23,5,23,23,5,5,113,5,35,5,915,5,35,5,5,37,35,23,5])]
def level1Part5 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w576,w798,w1130],[57,17,17,11,17,17,85,11,11,75,17,39,1,1593,17,11,79,11,11,41,11,35,11,1445,11,11,71,11,11,11,1367,11,11,35,55,35,39,47,39,11]),([w5,w6,w77,w238,w296,w384,w459,w576,w799,w1052],[163,505,735,731,99,103,373,121,175,171,27,143,141]),([w5,w6,w77,w238,w296,w384,w459,w576,w800,w1052],[509,17,17,17,11,1,17,137,1,167,1,1,35,1,35,1,1603,1,1,1,427,137,1,35,41,137,35,137,71,1,35,1,113,35,35,55,35,1,1,221,1,1,1,1]),([w5,w6,w77,w238,w296,w384,w459,w576,w808,w1052],[243,91,91,91,11,5,91,137,269,137,11,5,75,137,5,137,5,165,5,11,5,5,1461,5,5,5,5,23,71,11,5,11,113,5,5,229,5,23,5,47,5,23,23,5])]
def level1Part6 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w576,w830,w1052],[57,57,157,113,11,5,233,85,35,11,1635,35,5,213,35,5,201,35,11,79,5,11,1485,5,5,325,5,5,147,5,11,5,1407,11,5,11,5,5,5,5,39,5,55,5,39,5,47,5,39,39,5]),([w5,w6,w77,w238,w296,w384,w459,w576,w841,w1052],[61,57,57,499,16,1021,1017,11,163,717,715,1391,999,287,971,1,1,11,253,213,1,1,25,1,11,945,11,1,11,325,11,23,267,29,11,11,923,1,11,23,1,1,265,263,233,11,11,23,55,23,1,1,47,1,1,1]),([w5,w6,w77,w238,w296,w384,w459,w576,w905,w1052],[61,243,571,589,291,681,379,17,333,193,609,101,1335,375,85,35,23,5,75,35,5,35,305,5,23,5,169,5,5,267,147,5,35,211,23,5,23,23,27,263,5,5,915,5,23,5,417,5,23,37,35,23]),([w5,w6,w77,w238,w296,w384,w459,w576,w978,w1052],[61,157,569,157,337,381,679,17,289,611,191,101,1317,287,269,1,1,5,253,173,1,1,201,1,39,79,5,1,5,209,5,5,5,71,1,5,1,1,27,265,5,5,5,367,5,1,909,1,1,37,39,1])]
def level1Part7 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w576,w1052,w1130],[57,57,157,1309,11,1,37,85,1,1,39,75,1,1,1,1,79,23,1,39,209,23,23,23,23,211,1,39,1,1,1,39,39,1,1345,23,1,23,1,1325,1,1,1,1]),([w5,w6,w77,w238,w296,w384,w459,w576,w1052,w1358],[61,2171,17,17,17,17,17,1285,17,17,61,1865,1809,17,999,17,17,1777,971,17,249,249,173,17,249,17,945,91,249,249,41,91,557,17,923,249,249,249,17,915,557,249,909,249,249,17]),([w5,w6,w77,w238,w296,w384,w459,w576,w1056],[61,1759,921,921,9,1973,14,37,1961,12,37,61,331,1565,313,1431,68,20,9,919,919,231,37,199,37,1677,117,117,9,37,1607,117,1529,37,37,9,1465,37,37,1411,9,9,9,9,37,37,231,231,199,199,279,1777,117,37,9,9,37,37,555]),([w5,w6,w77,w238,w296,w384,w459,w576,w1130],[17,987,987,1937,17,17,37,1,2027,219,37,17,37,1,37,11,1311,1,17,11,37,219,11,37,37,37,1,1313,37,1,219,219,1,219,37,35,37,1,1623,35,37,1,1611,219,37,1,1,219,1,37,219,11,37,37,11,219,11,929,37,37,23,77,1,1451,37,11,37,1,219,37,11,23,1,9,1,219,129,11,1377,35,33,1,1371,37,11,37,37,1,37,1349,37,1,37,1329,37,1957,17,1779,17,219,1,37,11,219,1,37,11,37,23,37,1,1299,39])]
def level1Part8 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w590,w798,w1052],[155,593,737,731,99,103,579,121,175,27,143]),([w5,w6,w77,w238,w296,w384,w459,w590,w1052],[155,195,93,741,151,501,42,49,187,12,437,53,947,931,695,679,349,117,17]),([w5,w6,w77,w238,w296,w384,w459,w593,w1052],[61,1013,2029,1977,485,53,925,925,1795,22,683,683,911,911,199,1679,53,1531,1469,1413,199,917,199,17]),([w5,w6,w77,w238,w296,w384,w459,w602,w798,w1052],[509,17,17,17,17,1,17,137,1,1681,1,1,35,1,35,1,1603,1,17,1,427,137,35,41,137,35,29,137,71,35,1,113,35,35,55,35,1,1,1,219,17,1,1])]
def level1Part9 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w615,w798,w1052],[905,597,1979,333,193,1811,101,287,567,1487,283,691,141]),([w5,w6,w77,w238,w296,w384,w459,w643,w798,w1052],[61,291,139,289,99,103,1781,121,175,171,283,1379]),([w5,w6,w77,w238,w296,w384,w459,w798,w944,w1052],[485,157,337,381,289,53,191,101,199,269,253,201,79,209,29,71,421,265,113,367,37,1]),([w5,w6,w77,w238,w296,w384,w459,w798,w978,w1052],[61,57,149,139,1965,123,99,103,443,121,85,175,75,79,41,71,1395,27,143,1353,55,47,11])]
def level1Part10 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w798,w1052,w1060],[57,57,157,39,1319,1,1321,85,1,1,39,25,1,39,1,1,79,23,1,39,209,23,29,23,23,211,1,39,1,1,1,233,39,39,23,1,1351,23,1,1,1325,39,1,1,1]),([w5,w6,w77,w238,w296,w384,w459,w798,w1056],[149,139,163,331,1813,1797,577,437,455,143,231,117]),([w5,w6,w77,w238,w296,w384,w459,w798,w1060],[345,573,573,1939,345,221,47,1,2037,47,47,5,417,47,39,47,1,221,1,221,5,1815,47,47,5,1783,47,417,47,1,1323,47,1,221,47,1,221,47,47,221,1,961,221,47,1,707,221,47,47,1,1,1,32,47,47,23,47,47,5,5,47,417,5,5,47,47,47,1,47,1,1415,47,47,47,23,47,47,47,1,1,5,5,5,47,47,39,1,39,417,47,47,1,417,1,47,1327,39,1019,345,995,345,221,1,47,5,47,1,47,5,47,5,47,39,1303,1]),([w5,w6,w77,w238,w296,w384,w459,w799,w1052],[2039,735,103,373,437,53,143,349,117])]
def level1Part11 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w841,w1052],[547,413,163,235,873,659,651,25,789,775,519,11,523,55,27]),([w5,w6,w77,w238,w296,w384,w459,w905,w1052],[291,413,333,1821,659,877,85,25,793,271,625,219]),([w5,w6,w77,w238,w296,w384,w483,w576,w798,w1052],[139,595,737,735,99,103,581,121,171,27,141]),([w5,w6,w77,w238,w296,w384,w483,w576,w1052],[139,177,115,743,151,501,59,26,189,14,973,959,429,51,697,681,117,347,17])]
def level1Part12 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w483,w798,w1052],[53,595,517,735,103,581,651,1619,143,199,457]),([w5,w6,w77,w238,w296,w384,w486,w576,w1052],[61,1015,2041,487,1983,955,955,51,1799,24,685,685,911,911,231,1685,1621,1533,51,1417,231,231,913,17]),([w5,w6,w77,w238,w296,w384,w490,w576,w798,w1052],[907,337,1985,591,1869,191,101,375,1637,561,421,143,689]),([w5,w6,w77,w238,w296,w384,w502,w576,w798,w1052],[243,91,91,91,11,5,91,137,269,137,5,75,137,5,25,137,5,1535,5,11,5,5,5,5,1461,5,11,23,71,5,11,113,5,5,23,5,47,5,23,37,11,23,5])]
def level1Part13 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w531,w576,w798,w1052],[61,291,155,289,99,103,1785,121,175,171,283,1379]),([w5,w6,w77,w238,w296,w384,w576,w798,w905,w1052],[61,57,149,123,1987,139,99,103,443,121,85,75,79,171,41,71,1397,27,141,1353,47,55,11]),([w5,w6,w77,w238,w296,w384,w576,w798,w1022,w1052],[487,243,291,379,333,193,51,101,231,85,75,25,305,267,147,211,283,263,113,47,37,1]),([w5,w6,w77,w238,w296,w384,w576,w798,w1052,w1069],[57,57,157,39,1337,1,1339,85,1,1,39,75,1,25,1,1,79,23,1,39,29,23,39,23,23,211,1,39,1,1,1,233,39,39,1,1,1351,1,1,1,1345,39,1,23,1])]
def level1Part14 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w576,w798,w1056],[149,155,163,1871,313,1801,577,429,459,141,199,117]),([w5,w6,w77,w238,w296,w384,w576,w798,w1069],[367,575,575,1941,675,55,229,1,2047,55,55,1,367,55,35,55,5,1341,1,1875,55,5,229,55,5,1787,55,367,55,1,1343,55,1,52,55,55,1,55,55,35,1,55,367,1,1,55,55,35,1,55,1,229,55,23,229,55,5,229,1,933,5,55,5,699,229,55,55,5,23,1,1419,55,55,55,1,55,55,55,1,23,1,5,5,55,55,35,5,55,367,55,39,1,367,1,55,1347,55,1023,675,997,675,55,1,229,5,55,1,55,5,367,1,55,35,1301,23]),([w5,w6,w77,w238,w296,w384,w576,w799,w1052],[505,731,99,373,429,51,141,347,117]),([w5,w6,w77,w238,w296,w384,w576,w841,w1052],[549,415,163,237,875,661,831,643,29,777,521,11,527,47,27])]
def level1Part15 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w576,w978,w1052],[337,415,289,1879,661,881,853,79,29,273,631,385]),([w5,w6,w77,w238,w296,w384,w590,w798,w1052],[51,593,453,731,99,579,643,1477,141,199,385]),([w5,w6,w77,w238,w296,w389,w459,w576,w798,w1052],[61,149,139,155,163,1881,1001,577,175,171,27]),([w5,w6,w77,w238,w296,w389,w459,w576,w1052],[61,1761,2049,18,9,61,189,189,13,187,187,15,311,311,307,307,7,9,685,685,13,683,683,15,919,919,255,13,13,1631,13,1633,13,251,15,15,935,1483,15,15,7,7,1131,7,9,13,15,1359,9,1357,9,279,999,13,15,9,1369,13,15,9])]
def level1Part16 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w389,w459,w798,w1052],[61,149,139,163,91,1883,17,1825,769,17,577,255,455,143,349,457]),([w5,w6,w77,w238,w296,w389,w576,w798,w1052],[61,149,155,163,91,1885,17,1827,773,17,577,251,459,141,347,385]),([w5,w6,w77,w238,w296,w393,w459,w576,w798,w1052],[61,509,337,381,203,591,1887,191,101,375,1637,427,41,561,29,71,421,143,113,55,221,219,1]),([w5,w6,w77,w238,w296,w398,w459,w576,w798,w1052],[57,57,499,1,211,11,1393,1,975,1,1,11,213,1,25,1,11,1,949,11,1,11,325,23,29,11,11,23,1,923,1,11,1,1,233,11,11,23,55,23,1,1,47,1,1,219,11,1,1])]
def level1Part17 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w406,w459,w576,w798,w1052],[61,243,597,205,379,333,193,1831,101,287,269,567,75,25,1487,71,283,141,113,229,47,37,5]),([w5,w6,w77,w238,w296,w459,w531,w576,w798,w1052],[61,291,2007,379,333,193,609,375,969,267,283]),([w5,w6,w77,w238,w296,w459,w576,w643,w798,w1052],[61,337,381,1999,289,611,191,287,253,943,421]),([w5,w6,w77,w238,w296,w459,w576,w798,w830,w1052],[57,17,17,11,17,17,85,17,11,75,39,11,1641,17,11,11,79,11,11,41,35,5,1491,11,11,11,11,71,11,35,55,35,39,47,39,11,1367,11,39,11])]
def level1Part18 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w459,w576,w798,w1052,w1080],[61,57,291,139,155,289,99,103,121,85,175,213,201,79,325,171,147,283,55,47,37,1]),([w5,w6,w77,w238,w296,w459,w576,w800,w1052],[205,335,1,191,105,529,7,1691,1,17,635,363,251,223,29,33]),([w5,w6,w77,w238,w296,w459,w576,w808,w1052],[43,203,193,3,105,535,255,247,25,7,1543,91,637,23,633,33]),([w5,w6,w77,w238,w296,w459,w576,w830,w1052],[17,989,989,1943,17,17,91,11,233,5,2009,113,5,2001,113,11,1363,233,17,17,5,91,233,113,113,5,1365,17,233,113,65,11,1693,113,233,113,5,35,5,113,113,113,11,113,1645,35,113,31,5,1545,113,233,11,5,113,113,5,5,5,5,113,1495,11,113,113,113,5,233,1423,11,109,11,27,233,5,5,35,5,113,233,113,5,39,5,113,233,39,11,39,1997,17,1793,17,113,17,113,5,233,11,113,5,113,5,1361,11,113,39])]
def level1Part19 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w459,w576,w905,w1052],[681,2003,193,541,407,721,255,223,25,251,223,15,119,245]),([w5,w6,w77,w238,w296,w459,w576,w978,w1052],[2013,679,405,191,409,105,255,247,1,251,137,29,131,261]),([w5,w6,w77,w238,w296,w459,w576,w1056],[3,3,81,3,81,3,90,3,81,88,3,81,3,3,1895,3,81,1837,3,81,70,3,107,3,81,3,81,81,81,285,81,107,81,37,81,81,963,327,81,107,81,81,81,81,937,107,81,107,81,107,81,81,317,315,3,3,81,81,107,81,81,687]),([w5,w6,w77,w238,w296,w459,w590,w1052],[3,3,3,33,387,3,33,1,639,3,67,3,2017,3,187,3,67,3,3,3,67,3,187,3,3,3,33,33,285,33,67,187,15,33,33,67,327,33,67,33,33,387,33,67,67,119,67,131,67,187,261,67,67,3,3,33,33,67,187,1375,67])]
def level1Part20 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w459,w643,w798,w1052],[61,141,61,2173,141,263,141,1029,141,263,141,141,141,689,263,1839,141,141,141,263,1697,689,263,17,1649,141,1507,141,1501,263,141,1425,263,263,263,141,1371,141,141,689,141,263,263,1373,141,263]),([w5,w6,w77,w238,w296,w483,w576,w1052],[3,3,395,3,89,3,89,3,1045,3,107,3,2017,3,189,3,491,3,3,3,107,3,3,189,3,3,89,89,285,89,107,395,73,89,89,491,327,89,107,13,89,189,89,491,107,119,107,131,107,245,189,491,419,3,3,89,89,107,1383,189,491]),([w5,w6,w77,w238,w296,w531,w576,w798,w1052],[61,143,61,2175,143,265,143,1031,143,265,143,143,265,1897,143,143,143,691,143,265,143,1655,143,1659,1549,91,691,265,1509,265,143,1427,265,265,265,143,1377,143,143,143,691,265,1381,265,143,265]),([w5,w6,w77,w238,w299,w384,w459,w576,w798,w1052],[149,595,593,505,99,103,445,121,175,171,143,141])]
def level1Part21 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w299,w384,w459,w576,w1052],[149,87,743,741,117,44,28,18,921,45,1663,63,1515,7,9,361,359,17]),([w5,w6,w77,w238,w299,w384,w459,w798,w1052],[595,2039,199,103,445,45,455,143,625,1387]),([w5,w6,w77,w238,w299,w384,w576,w798,w1052],[593,505,231,99,445,51,459,141,631,1389]),([w5,w6,w77,w238,w300,w384,w459,w576,w1052],[61,411,411,2055,2053,45,63,7,1799,24,1795,22,68,20,45,1667,63,1519,7,9,361,359,17])]
def level1Part22 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w300,w459,w576,w1052],[3,7,3,7,3,96,3,7,94,3,7,3,7,3,3,317,3,7,315,3,7,70,3,7,7,7,285,7,7,7,7,7,7,7,327,7,7,7,7,7,7,7,7,7,7,7,1,7,7,7,7,3,3,7,7,7,7,7,7]),([w5,w6,w77,w238,w303,w384,w459,w576,w798,w1052],[509,17,17,17,17,1,17,137,35,1,35,1,1681,1,1,1,167,1,17,1,137,35,41,137,35,29,137,17,71,35,1,113,35,17,35,55,35,1,1,221,1,219,1,1]),([w5,w6,w77,w238,w303,w459,w576,w798,w1052],[205,335,1,191,105,529,1,17,1695,1,1691,251,223,29,33]),([w5,w6,w77,w238,w322,w384,w459,w576,w798,w1052],[243,91,91,91,11,5,91,137,137,5,75,137,5,25,137,11,5,5,1535,5,5,1,5,5,165,5,11,23,71,5,11,113,5,11,5,229,23,5,47,5,23,37,23,5])]
def level1Part23 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w322,w459,w576,w798,w1052],[43,203,193,23,105,535,255,247,25,91,1547,23,15,1543,33]),([w5,w6,w77,w238,w384,w398,w459,w576,w798,w1052],[57,57,157,1399,11,5,1401,1709,35,5,85,35,11,213,35,5,201,35,11,1557,5,5,79,5,11,325,5,5,147,5,11,5,5,1,5,5,1407,5,11,39,11,5,55,5,39,5,47,5,39,37,39,5]),([w5,w6,w77,w238,w384,w459,w576,w798,w841,w1052],[61,57,139,123,2059,149,99,103,443,121,175,75,85,41,171,79,143,141,71,1397,55,1395,47,11]),([w5,w6,w77,w238,w384,w459,w576,w798,w1052,w1083],[671,215,123,163,193,191,443,1805,253,267,265,263])]
def level1Part24 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w384,w459,w576,w798,w1052,w1150],[1295,57,1021,1017,163,45,63,7,287,253,213,25,325,267,29,265,263,233,55,47,219,1]),([w5,w6,w77,w238,w384,w459,w576,w905,w1052],[301,303,301,885,72,75,167,473,165,113,463,783,9]),([w5,w6,w77,w238,w384,w459,w576,w978,w1052],[301,303,303,887,74,481,167,209,165,113,465,781,9]),([w5,w6,w77,w238,w398,w459,w576,w798,w1052],[71,441,441,725,281,71,71,1,1403,5,1043,211,1,1041,71,71,11,71,211,1,71,5,71,5,1405,211,71,71,1,1807,211,71,1,71,1711,71,1,35,1,71,71,1,13,1,56,71,71,35,1,1,71,1559,11,5,71,211,5,1,5,15,5,36,71,71,11,23,5,211,1,71,5,1409,71,11,1,211,5,211,71,35,1,1419,211,211,23,71,71,39,1,1415,71,211,1,1,71,211,39,745,281,713,281,71,1,71,5,1421,11,211,5,71,1,71,11,211,1])]
def level1Part25 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w398,w459,w576,w1052],[0,411,6,115,13,93,15,1,7,697,697,13,695,695,15,117,9,13,1577,13,15,1441,15,7,9,1417,13,13,1413,15,15,1411,9,13,15,9,13,9,5,13,5,13,15,13,9,1,15,9,13,15,13,1,15,15,9,13,15,9,1,13,15,361,13,9,359,15,9,279,299,923,13,15,9,13,15,9]),([w5,w6,w77,w239,w296,w384,w459,w576,w798,w1052],[61,149,139,155,163,1901,1001,313,175,27,143,141]),([w5,w6,w77,w239,w296,w384,w459,w576,w1052],[61,1763,61,2069,28,93,2067,26,93,49,49,15,95,95,63,93,307,307,51,93,925,925,15,313,1431,1723,93,93,15,93,1715,93,63,63,1439,15,51,51,15,1441,15,339,63,27,93,15,361,93,1433,93,747,1809,93,1447,93,15,93,15,93]),([w5,w6,w77,w239,w296,w384,w459,w798,w1052],[61,149,139,163,91,1903,3,1825,17,1813,85,1717,143,1437,1435])]
def level1Part26 : List (List ℕ × List ℕ) := [([w5,w6,w77,w239,w296,w384,w576,w798,w1052],[149,155,163,1905,1827,1823,313,63,93,141,347,385]),([w5,w6,w77,w239,w296,w459,w576,w1052],[3,3,33,3,3,98,3,89,507,3,33,3,307,3,1907,3,33,3,107,3,89,315,3,33,1837,3,307,33,309,285,33,107,89,15,33,33,307,327,309,107,13,309,33,309,307,107,89,107,33,107,89,33,307,307,3,3,33,309,107,89,33,307]),([w5,w6,w77,w296,w322,w384,w459,w576,w798,w1052],[57,57,499,1,1511,11,1517,1,1741,1,1,11,213,1,25,1,11,1,949,1,11,23,1,945,1,11,1,1,11,23,29,11,11,233,11,11,23,55,23,1,1,47,1,1,219,11,1,1]),([w5,w6,w77,w296,w384,w406,w459,w576,w798,w1052],[61,57,57,157,291,1479,139,155,11,289,99,1481,103,121,85,35,11,1737,35,5,175,213,35,5,201,35,11,1557,11,5,79,11,5,11,283,5,5,1485,5,11,39,5,171,147,5,11,5,55,5,39,5,47,5,39,37,11,39])]
def level1Part27 : List (List ℕ × List ℕ) := [([w5,w6,w77,w296,w384,w459,w502,w576,w798,w1052],[243,571,589,5,325,35,1455,85,35,23,5,5,35,75,35,5,25,35,35,211,23,5,23,23,23,5,5,5,113,5,35,5,169,5,35,5,1459,5,23,147,5,35,5,417,5,37,35,23,5]),([w5,w6,w77,w296,w384,w459,w576,w590,w1052],[2103,151,927,1,983,34,225,225,939,151,181,181,563]),([w5,w6,w77,w296,w384,w459,w576,w615,w798,w1052],[671,337,381,2073,289,611,101,287,253,421,265,943]),([w5,w6,w77,w296,w384,w459,w576,w798,w808,w1052],[57,17,17,11,17,17,85,17,11,11,75,39,11,1725,17,11,71,11,11,11,79,11,5,1491,11,11,11,35,41,35,55,35,39,39,47,39,11,1445,11,39,11])]
def level1Part28 : List (List ℕ × List ℕ) := [([w5,w6,w77,w296,w384,w459,w576,w798,w1052,w1180],[893,243,597,2083,379,333,193,101,287,269,567,75,25,71,283,691,141,113,229,47,37,1]),([w5,w6,w77,w296,w384,w459,w576,w798,w1056],[155,331,63,1849,1743,371,493,357,471,531,51,93]),([w5,w6,w77,w296,w384,w459,w576,w799,w1052],[505,735,2075,99,373,121,401,115,493,77,471,151,389,117]),([w5,w6,w77,w296,w384,w459,w576,w808,w1052],[17,991,991,1945,17,17,11,29,147,5,147,5,2077,29,11,91,29,17,17,29,5,147,147,29,5,91,17,29,65,11,1745,29,29,29,29,147,29,29,5,369,29,5,29,29,29,11,29,29,29,5,36,29,147,11,23,29,5,29,1553,11,109,11,27,23,129,5,1509,5,5,5,5,147,1493,11,29,5,5,147,1473,147,29,5,699,147,29,23,5,29,5,29,29,29,11,29,2071,17,1843,17,29,17,29,11,147,5,147,5,29,5,1443,11,29,23])]
def level1Part29 : List (List ℕ × List ℕ) := [([w5,w6,w77,w296,w384,w459,w576,w1056],[21,21,97,21,21,9,21,104,21,97,21,331,21,97,76,21,9,393,21,9,21,97,21,97,1747,97,9,97,9,97,97,319,38,9,9,9,97,9,97,9,9,97,9,393,97,97,425,97,425,293,21,21,97,9,9,97,97,645]),([w5,w6,w77,w296,w384,w459,w590,w798,w1052],[103,17,593,2089,17,737,21,2075,99,579,121,437,1727,493,77,517,941,349,1449]),([w5,w6,w77,w296,w384,w459,w590,w1052],[21,21,21,69,1,741,21,49,2091,21,21,21,501,21,69,21,49,21,21,49,21,21,69,21,21,437,69,49,69,21,69,69,49,40,49,21,49,69,49,225,49,21,701,21,49,69,181,349,69,49,49,21,21,69,49,21,69,423,49]),([w5,w6,w77,w296,w384,w459,w615,w798,w1052],[905,171,171,2177,171,267,171,267,171,171,171,561,111,1851,171,171,171,267,1749,561,171,1733,561,267,371,267,171,951,267,267,171,267,171,1499,267,171,933,1451,171,171,561,267,171,267,1453,171,267])]
def level1Part30 : List (List ℕ × List ℕ) := [([w5,w6,w77,w296,w384,w483,w576,w798,w1052],[2113,595,2093,737,735,99,581,121,401,1731,493,39,1505,1503,231,391]),([w5,w6,w77,w296,w384,w486,w576,w1052],[21,13,21,21,13,21,106,21,51,21,51,78,21,13,1857,21,51,685,21,13,1845,21,51,21,869,13,51,13,13,13,13,51,953,51,13,39,51,51,51,51,13,51,13,51,51,51,425,51,51,51,21,21,13,51,13,1,51,51]),([w5,w6,w77,w296,w384,w502,w576,w798,w1052],[41,1061,41,41,41,41,11,41,41,5,41,5,2087,41,41,11,41,41,35,1909,41,41,5,1853,41,5,41,41,41,23,41,11,41,325,41,41,325,35,5,41,5,66,41,209,41,11,41,41,35,41,5,325,325,11,5,23,209,325,41,11,209,11,951,23,39,5,5,5,1507,5,5,325,41,11,209,5,5,5,1463,41,41,5,23,209,41,41,5,209,209,209,41,11,929,41,209,41,41,41,41,41,41,35,325,11,325,5,1471,5,209,5,41,11,209,23]),([w5,w6,w77,w296,w384,w502,w576,w1052],[41,1947,41,115,13,1515,169,151,13,5,51,931,931,15,117,169,1581,13,1519,169,169,1483,13,51,1457,1469,15,15,41,1465,169,13,169,13,13,5,1735,13,15,13,169,169,13,169,1555,169,15,339,117,169,169,13,15,13,169,15,5,1467,169,5,15,169,2085,169,41,13,169,13,1475,15,169])]
def level1Part31 : List (List ℕ × List ℕ) := [([w5,w6,w77,w296,w388,w459,w576,w798,w1052],[829,2093,2089,795,99,297,121,401,371,7,357,517,151,389,391]),([w5,w6,w77,w296,w389,w459,w576,w798,w1052],[155,1911,51,647,1849,255,371,7,39,647,93,389,391]),([w5,w6,w77,w296,w398,w459,w576,w798,w1052],[749,717,297,313,401,201,797,39,471,531,55,219]),([w5,w6,w77,w296,w459,w576,w615,w798,w1052],[1051,2097,405,409,191,105,255,247,223,371,131,91,29,33])]
def level1Part32 : List (List ℕ × List ℕ) := [([w5,w6,w77,w296,w459,w576,w798,w1052,w1075],[43,123,665,193,1855,191,255,247,419,25,1739,641,559,453,419,33,29]),([w5,w6,w77,w296,w459,w576,w808,w1052],[3,3,29,3,3,3,3,2095,108,3,29,3,3,29,3,29,3,29,3,407,3,29,3,3,3,29,7,255,29,29,17,247,29,369,29,29,29,535,29,29,29,119,29,29,7,29,1561,7,29,245,29,13,91,637,29,29,23,29,29,633,29,3,3,29,29,461,29,821,29]),([w5,w6,w77,w299,w384,w459,w576,w798,w1052],[595,593,505,2105,99,445,121,45,371,7,357,471,531,389,1513]),([w5,w6,w77,w300,w384,w459,w576,w1052],[21,63,21,7,9,21,110,21,63,21,9,21,21,1857,21,63,293,21,63,76,21,9,431,63,45,63,9,63,63,9,393,7,9,63,39,63,35,1,7,63,9,9,63,63,649,63,9,9,21,21,63,63,9,63,63,9])]
def level1Part33 : List (List ℕ × List ℕ) := [([w5,w6,w77,w322,w384,w459,w576,w798,w1052],[91,727,1765,727,91,305,1,427,79,5,305,1,2109,79,79,11,79,79,1,79,5,1523,5,79,305,79,79,1,1861,79,1,427,427,79,79,183,1,1757,305,1,427,79,1,79,1,1753,427,79,79,1,1,1539,79,11,5,23,1,79,5,1527,79,11,1,23,79,5,1549,5,1,5,9,5,1545,79,79,11,79,5,305,79,79,1,305,79,23,79,79,79,1,32,79,79,1,1,79,79,79,2107,91,1859,91,427,1,1551,11,79,5,305,5,79,1,79,11,79,1]),([w5,w6,w77,w322,w384,w459,w576,w1052],[2,411,8,115,165,1,63,151,9,429,165,947,947,15,117,9,165,1589,165,63,1525,9,251,9,1533,165,165,1531,15,15,1529,9,9,165,1189,165,9,5,165,5,165,15,165,9,1,1541,9,1537,165,15,9,1,9,165,1,15,9,9,165,15,165,9,359,15,9,279,299,945,165,619,9,165,15,9]),([w5,w6,w77,w398,w459,w576,w1052],[21,21,619,13,13,1,819,9,13,807,13,1,114,40,112,34,801,9,9,1,48,13,9,393,9,953,13,13,293,293,293,1,38,9,1,13,9,9,1,13,1,13,1,13,9,1,9,9,1,225,9,1,9,13,181,13,1,649,13,9,9,1,9,1,279,21,299,21,13,1,9,9,13,13,805,1,9,1]),([w5,w6,w78,w238,w296,w384,w459,w576,w798,w1052],[61,149,139,155,163,1901,1881,331,171,27,143,141])]
def level1Part34 : List (List ℕ × List ℕ) := [([w5,w6,w78,w238,w296,w384,w459,w576,w1052],[61,1767,61,2119,44,115,59,59,13,2117,42,115,95,95,45,115,311,311,955,955,13,53,115,331,1565,45,45,1573,13,13,53,53,1589,115,115,13,1581,115,115,1577,13,1291,45,27,13,115,1567,115,359,115,2115,1865,1595,115,115,13,13,115,115]),([w5,w6,w78,w238,w296,w384,w459,w798,w1052],[149,139,163,1903,1883,1867,331,45,115,143,349,457]),([w5,w6,w78,w238,w296,w384,w576,w798,w1052],[61,149,155,163,17,1905,3,1885,17,1871,79,1583,141,1571,1569]),([w5,w6,w78,w238,w296,w459,w576,w1052],[3,3,3,33,3,601,3,89,116,3,33,3,311,3,1907,3,33,3,107,317,3,89,3,33,1895,3,311,1579,33,285,285,107,89,1,1575,363,311,327,33,107,13,33,33,33,311,107,89,107,33,107,89,33,311,311,3,3,537,33,107,89,33,311])]
def level1Part35 : List (List ℕ × List ℕ) := [([w5,w6,w78,w296,w384,w459,w576,w798,w1052],[155,1911,51,331,45,93,493,129,1587,1585,815,391]),([w5,w6,w78,w296,w384,w459,w576,w1052],[21,21,21,21,13,21,118,21,159,21,95,21,95,311,21,13,78,21,13,21,159,331,21,95,431,431,95,46,13,957,469,95,48,95,13,95,13,95,159,79,13,159,13,95,13,159,703,13,95,95,21,21,321,95,13,13,159,95]),([w5,w6,w238,w296,w303,w384,w459,w576,w798,w1052],[57,57,499,1,495,11,1665,1,1741,11,1,11,325,23,29,11,11,1,975,1,11,23,1,971,1,11,1,1,11,1,25,1,11,233,11,11,23,55,23,1,1,47,1,1,219,11,1,1]),([w5,w6,w238,w296,w384,w393,w459,w576,w798,w1052],[61,57,57,157,291,1627,139,155,11,289,103,1629,99,121,79,5,11,1737,5,5,325,5,5,171,147,5,11,1709,11,5,85,11,35,11,283,5,1,1635,5,11,39,175,5,201,35,11,5,55,5,39,5,47,5,39,37,11,39])]
def level1Part36 : List (List ℕ × List ℕ) := [([w5,w6,w238,w296,w384,w459,w483,w576,w1052],[2155,151,5,2121,985,54,227,227,965,151,185,185,565]),([w5,w6,w238,w296,w384,w459,w490,w576,w798,w1052],[1297,291,2129,379,333,609,101,375,267,283,969,263]),([w5,w6,w238,w296,w384,w459,w576,w602,w798,w1052],[157,569,157,1,213,39,1597,79,5,1,5,209,5,5,1,5,29,5,39,71,1,5,1,1,1,1,5,5,113,5,39,5,5,367,5,173,1,39,1,1601,1,1,201,1,39,37,39,1,1]),([w5,w6,w238,w296,w384,w459,w576,w798,w800,w1052],[57,17,17,11,17,17,79,11,11,11,41,35,11,1725,11,11,71,11,11,11,85,11,11,1641,11,11,11,35,55,35,39,75,39,47,39,39,1,1593,11,39,11])]
def level1Part37 : List (List ℕ × List ℕ) := [([w5,w6,w238,w296,w384,w459,w576,w798,w1052,w1300],[489,509,337,381,2125,591,191,101,375,427,41,561,29,71,421,143,689,113,55,221,219,1]),([w5,w6,w238,w296,w384,w459,w576,w798,w1056],[139,313,45,577,1751,369,497,479,355,657,53,115]),([w5,w6,w238,w296,w384,w459,w576,w799,w1052],[505,2131,731,103,373,121,403,93,497,479,83,151,397,117]),([w5,w6,w238,w296,w384,w459,w576,w800,w1052],[17,993,993,1949,17,25,1,25,201,17,2133,25,1,201,11,17,25,11,25,25,11,201,25,201,1,17,1,25,31,1,1753,25,25,11,25,201,11,11,25,25,25,25,1,371,25,11,25,25,25,1,56,25,201,11,25,1,1,25,1701,25,109,1,27,1,11,25,127,1,1649,39,11,201,1643,35,25,25,1,25,1,25,25,25,1,201,1615,137,25,1,707,201,25,1,1,25,2123,17,1913,17,25,11,25,1,201,11,25,25,201,1,1591,17,25,1])]
def level1Part38 : List (List ℕ × List ℕ) := [([w5,w6,w238,w296,w384,w459,w576,w1056],[19,19,37,19,19,9,124,19,37,19,19,313,19,37,80,19,9,399,19,9,19,37,19,37,1755,37,9,37,9,37,37,321,58,9,9,9,37,9,37,9,37,9,9,399,37,37,295,433,37,433,19,19,37,9,9,37,37,555]),([w5,w6,w238,w296,w384,w459,w590,w798,w1052],[2167,593,2141,737,731,103,579,121,403,1729,497,1657,11,1647,199,365]),([w5,w6,w238,w296,w384,w459,w593,w1052],[19,15,19,19,15,126,19,53,19,19,53,82,19,15,1925,19,53,683,19,15,1915,19,53,19,871,15,53,15,15,15,15,53,979,53,15,53,53,53,53,53,53,15,15,53,11,53,53,433,53,53,19,19,15,53,15,53,23,53]),([w5,w6,w238,w296,w384,w459,w602,w798,w1052],[17,2179,329,329,17,75,1,213,213,5,2139,75,1,329,75,17,17,75,5,1933,75,213,5,1919,213,75,1,329,17,1,75,1,75,213,75,75,213,5,5,66,75,75,5,1,75,5,75,75,75,75,1,213,213,213,75,1,1,213,75,75,75,1,977,1,5,1659,5,11,1,213,5,213,75,35,39,1,75,75,75,35,1,75,75,75,1,1605,75,75,1,1,125,1,1611,75,75,39,329,17,329,17,75,5,213,1,213,5,75,5,1613,1,75,17,75,1])]
def level1Part39 : List (List ℕ × List ℕ) := [([w5,w6,w238,w296,w384,w459,w602,w1052],[329,1951,329,93,15,1663,173,151,13,959,959,13,1,53,117,173,1715,15,1667,173,173,1633,13,1621,13,13,53,1599,125,1607,173,15,173,15,13,1735,15,13,1,15,173,173,13,173,13,173,1705,1293,117,75,173,13,1,13,173,13,5,13,173,5,1609,173,2127,173,173,15,173,13,13,1617,173]),([w5,w6,w238,w296,w384,w483,w576,w798,w1052],[99,31,595,2143,91,737,19,2131,103,581,121,429,927,497,453,83,967,347,1305]),([w5,w6,w238,w296,w384,w483,w576,w1052],[19,19,19,73,19,743,19,59,2145,19,19,5,501,19,73,19,59,19,19,59,19,19,19,73,19,429,73,59,73,19,73,73,59,60,59,19,59,227,59,73,59,709,19,19,59,185,73,59,347,73,59,19,19,73,59,19,435,73,59]),([w5,w6,w238,w296,w384,w490,w576,w798,w1052],[907,175,175,2181,175,253,175,253,175,175,175,567,253,1921,175,175,175,253,1757,567,175,1733,567,253,369,253,175,1707,253,253,175,1653,175,253,253,175,961,1623,175,175,567,253,175,1625,253,175,253])]
def level1Part40 : List (List ℕ × List ℕ) := [([w5,w6,w238,w296,w388,w459,w576,w798,w1052],[865,2143,2141,835,103,297,121,403,369,7,453,355,151,397,365]),([w5,w6,w238,w296,w389,w459,w576,w798,w1052],[139,1935,655,53,577,251,369,7,655,11,115,397,365]),([w5,w6,w238,w296,w398,w459,w576,w798,w1052],[751,715,297,287,403,147,837,479,11,233,47,365]),([w5,w6,w238,w296,w459,w490,w576,w798,w1052],[2149,1059,541,407,193,721,251,247,223,369,119,17,25,33])]
def level1Part41 : List (List ℕ × List ℕ) := [([w5,w6,w238,w296,w459,w576,w798,w1052,w1064],[43,123,665,191,1923,193,251,453,223,29,1739,587,559,419,517,33,25]),([w5,w6,w238,w296,w459,w576,w800,w1052],[3,3,25,3,3,128,3,25,3,3,2147,3,3,25,3,25,3,25,3,25,3,409,1,3,3,25,7,251,25,25,25,25,25,223,25,371,25,529,25,25,25,25,25,131,7,25,1713,7,25,25,261,1,25,25,1,17,635,25,25,363,25,3,3,25,25,25,525,537,25]),([w5,w6,w238,w299,w384,w459,w576,w798,w1052],[595,593,505,2157,103,445,121,63,369,7,479,355,657,397,1661]),([w5,w6,w238,w300,w384,w459,w576,w1052],[19,45,19,7,9,130,19,45,19,19,9,19,19,295,19,45,1925,19,45,80,19,9,439,45,45,45,9,45,45,9,399,7,9,45,39,45,45,9,45,7,9,9,45,45,9,653,45,9,19,19,45,5,9,45,45,9])]
def level1Part42 : List (List ℕ × List ℕ) := [([w5,w6,w238,w303,w384,w459,w576,w798,w1052],[17,729,1769,729,17,269,1,269,85,17,2163,85,1,269,85,11,17,85,11,85,1,1671,11,85,85,269,17,1,1929,85,1,269,269,85,11,11,269,85,23,179,1,1749,137,85,11,1745,269,85,11,23,1,1687,85,85,1,85,1,1,1,1675,85,85,1,1,11,35,85,1,1697,85,9,11,1693,85,85,11,85,85,85,85,35,1,52,85,85,23,269,85,85,1,269,85,1,1,85,85,85,2161,17,1927,17,269,11,1699,1,85,11,85,23,269,1,85,11,85,1]),([w5,w6,w238,w303,w384,w459,w576,w1052],[4,411,10,93,167,1,45,151,9,973,973,13,437,167,117,9,167,1723,167,45,1673,9,255,9,1685,13,13,1679,167,167,1677,9,1,167,799,167,9,13,167,13,1,167,167,9,1,1689,9,13,1683,167,9,9,9,13,1,167,9,9,13,167,361,13,9,167,9,279,299,971,167,1703,9,13,167,9]),([w5,w6,w238,w398,w459,w576,w1052],[19,19,867,15,15,9,857,9,5,134,60,132,54,5,841,15,839,9,9,5,64,15,5,399,9,295,295,295,979,15,15,9,58,9,5,15,9,9,5,15,5,5,5,15,9,9,5,227,9,5,9,9,9,185,15,5,5,9,9,5,653,15,9,9,279,19,299,19,15,5,9,9,855,5,15,5,9,9]),([w5,w6,w239,w296,w384,w459,w576,w798,w1052],[139,1935,53,313,45,93,497,1721,127,1719,847,365])]
def level1Part43 : List (List ℕ × List ℕ) := [([w5,w6,w239,w296,w384,w459,w576,w1052],[19,19,19,19,15,136,19,161,19,19,95,19,95,307,19,15,19,161,82,19,15,313,19,95,439,439,95,62,15,981,477,95,64,95,15,95,161,95,15,85,161,15,15,95,161,15,95,711,15,95,19,19,319,95,15,161,15,95]),([w5,w7,w77,w238,w296,w384,w459,w576,w798,w1052],[17,91,17,57,57,17,571,17,569,57,17,17,17,57,17,1769,17,57,57,329,17,569,993,17,17,1765,91,57,57,41,91,571,991,91,17,441,57,57,57,989,57,17,571,575,571,57,569,573,569,57,987,17,57,17]),([w5,w77,w78,w238,w296,w384,w459,w576,w798,w1052],[61,337,381,511,591,1887,1869,101,561,27,143,689]),([w5,w77,w238,w239,w296,w384,w459,w576,w798,w1052],[61,597,513,379,333,567,1831,1811,101,27,691,141])]
def level1Part44 : List (List ℕ × List ℕ) := [([w5,w77,w238,w296,w384,w389,w459,w576,w798,w1052],[291,61,139,155,289,99,175,103,171,27,1785,1781]),([w5,w77,w238,w296,w384,w459,w576,w798,w1052,w1056],[149,215,123,163,61,253,267,1805,265,263]),([w5,w77,w238,w296,w384,w459,w576,w798,w1052,w1358],[149,139,155,163,617,61,1927,175,329,1913,1859,41,171,1843,713,27,143,141,1793,997,995,1779,1]),([w5,w77,w238,w296,w384,w459,w576,w798,w1056],[121,287,607,121,375,605,121,287,2187,121,121,61,65,1929,375,121,375,375,31,1861,287,121,287,287,105,1807,287,121,121,375,121,287,375,121,287,121,121,375,287,287,121,231,199,117,1775])]
def level1Part45 : List (List ℕ × List ℕ) := [([w5,w77,w238,w296,w389,w459,w576,w798],[27,101,27,101,138,27,109,27,17,27,17,27,27,101,101,101,101,1011,17,101,17,475,101,101,101,27,101,101,1005,11,467,101,101,11,101,101,27,5,109,101,109,101,109,27,11,231,11,199,5,27,101,101,101,27,101,27,27,101,101,109,363,101,101,27]),([w5,w77,w238,w296,w389,w459,w576,w798,w1052],[445,445,2183,61,581,101,579,101,373,373,443,101,1917,83,1921,101,101,355,1919,101,1847,357,1853,77,1851,101,101,999,443,27,443,101,443,101,1787,101,443,101,1783,2189,101,101,7,1791,101,101,151,443]),([w5,w77,w238,w296,w459,w576,w798,w1052,w1056],[3,43,3,123,3,3,3,975,969,25,1923,193,949,943,29,1855,191,7,641,1,23,1]),([w5,w77,w238,w296,w459,w576,w798,w1056],[3,105,3,105,3,3,2195,3,721,2191,3,105,3,3,3,105,105,7,1931,105,105,105,721,105,105,105,3,105,449,7,1863,105,105,105,105,105,105,105,3,105,447,105,119,105,105,105,3,7,7,245,105,721,3,1,105,3,23,1,3,3,105,105,105,461,105,3,1789])]
def level1Part46 : List (List ℕ × List ℕ) := [([w5,w77,w238,w384,w459,w576,w798,w1056],[31,65,31,31,7,121,301,31,301,303,31,303,2197,31,31,31,65,31,65,121,45,277,39,65,481,31,65,31,31,587,31,121,31,31,473,31,275,17,31,31,17,1007,7,785,7,787,3,121,31,3,119,463,465,72,31,451,74,31,543,9,31,31,65,31,121,273,271,31,1803]),([w5,w77,w238,w459,w576,w798,w1056],[3,65,3,3,31,3,3,146,3,140,3,3,144,3,142,3,3,3,3,3,3,65,31,7,7,277,7,65,7,65,7,3,65,3,3,3,449,65,31,7,31,7,7,275,7,3,31,3,3,3,447,31,153,153,7,341,3,3,7,585,343,3,3,7,583,3,3,3,3,3,3,65,7,31,7,273,7,271,7,3,3,377,377]),([w5,w77,w239,w296,w384,w459,w576,w798,w1052],[61,1063,103,715,513,103,609,103,191,2199,103,103,191,103,191,609,355,1933,1833,103,715,103,27,191,103,609,103,1839,103,191,609,103,191,103,235,1815,103,191,1003,63,103,51,191,93,191]),([w5,w77,w239,w296,w384,w459,w798,w1052],[53,485,61,547,103,235,103,103,413,103,413,901,103,103,103,235,91,723,11,1841,235,1829,103,23,833,11,1819,103,767,235,235,3,1835,103,545,103,17,693,23,235,235,271,235,103,11,27,23,103,523,3,103,103,235,1821,103,199,1817,235,11,103,235,103,849,1003,235,103,521,103,235])]
def level1Part47 : List (List ℕ × List ℕ) := [([w5,w78,w238,w296,w384,w459,w576,w798,w1052],[61,1065,99,717,99,193,511,99,611,2205,99,99,1889,99,193,99,357,1909,193,611,717,99,27,193,99,1897,99,193,99,611,193,99,237,1875,611,99,99,1009,193,45,99,193,53,99,193]),([w5,w78,w238,w296,w384,w576,w798,w1052],[61,51,487,549,99,237,99,99,415,99,415,903,99,99,99,237,17,719,237,3,1891,99,489,99,17,705,1,1899,237,1893,99,1,811,17,1877,99,771,237,1,237,237,273,237,99,55,27,1,99,527,3,99,99,237,1879,99,137,1873,237,17,99,237,99,1009,817,237,99,519,99,237]),([w6,w7,w77,w238,w296,w384,w459,w576,w798,w1052],[17,17,17,91,499,17,157,589,157,17,17,157,17,729,17,499,157,329,17,157,1949,17,17,727,91,499,157,41,91,589,1945,91,17,725,499,157,499,1943,157,17,589,1941,589,157,157,1939,157,157,1937,17,157,17]),([w6,w77,w238,w296,w299,w384,w459,w576,w798,w1052],[717,715,61,2183,287,253,267,27,163,265,263])]
def level1Part48 : List (List ℕ × List ℕ) := [([w6,w77,w238,w296,w384,w459,w483,w576,w798,w1052],[193,609,101,61,375,2129,267,27,2007,263,333]),([w6,w77,w238,w296,w384,w459,w576,w590,w798,w1052],[611,191,101,61,287,253,2073,27,265,1999,289]),([w6,w77,w238,w296,w384,w459,w576,w798,w799,w1052],[99,103,443,61,121,175,171,2059,149,27,143,141,1987,139,1965,123]),([w6,w77,w238,w296,w384,w459,w576,w798,w1052,w1359],[99,103,2189,121,61,617,2161,175,329,2123,2107,41,171,2071,745,27,143,141,1997,1023,1019,1957,1955,1])]
def level1Part49 : List (List ℕ × List ℕ) := [([w6,w77,w238,w296,w384,w459,w576,w799,w1052],[2205,163,591,2199,163,333,373,163,289,61,163,2187,163,163,591,289,591,333,333,289,333,289,163,2061,27,163,289,333,289,289,333,1989,289,1967,163,591,333,163,289,333,289,1953,163]),([w6,w77,w238,w296,w384,w459,w590,w798,w1052],[511,155,511,155,379,155,155,155,605,155,123,203,155,1985,379,31,2109,379,155,357,2087,15,2077,155,1041,1017,123,27,123,155,1031,155,379,3,2001,379,123,84,123,155,2125,379,1017,155,379,733,123,123]),([w6,w77,w238,w296,w384,w459,w590,w1052],[2117,15,49,2053,195,3,187,1983,241,155,485,1959,1961,241,15,241,195,241,15,241,5,241,241,195,1,947,15,195,15,15,15,931,15,241,1,93,15,195,1,695,195,15,195,241,195,2063,123,195,15,241,1,151,15,195,241,1993,241,195,5,195,753,241,15,195,15,241,1969,195]),([w6,w77,w238,w296,w384,w483,w576,w798,w1052],[139,381,513,139,513,139,139,139,607,139,215,65,2163,381,139,355,2139,13,2133,205,139,1979,381,43,1043,1021,139,27,215,139,1029,139,381,3,2009,86,139,381,139,139,381,2083,1021,139,739,381,139,215])]
def level1Part50 : List (List ℕ × List ℕ) := [([w6,w77,w238,w296,w384,w483,w576,w1052],[13,59,2067,2055,177,3,189,139,487,1971,1977,239,1973,13,239,13,973,13,177,13,13,5,115,5,959,13,239,13,177,239,177,239,13,13,239,239,239,177,13,697,177,13,177,2065,177,239,177,177,13,151,13,239,13,177,1981,239,5,177,239,177,755,13,239,177,13,1991,239,177]),([w6,w77,w238,w296,w459,w483,w576,w798,w1052],[193,1001,721,255,2149,223,25,2111,43,223,2095,119,245,681,245,1995]),([w6,w77,w238,w296,w459,w576,w590,w798,w1052],[405,191,105,2165,247,335,2147,251,137,2097,29,131,261,261,679,33]),([w6,w77,w238,w296,w459,w590,w798,w1052],[405,3,335,3,203,3,297,3,407,3,3,3,2191,3,123,335,203,7,335,1053,1,247,1059,335,335,1,335,3,335,123,7,251,203,791,203,91,203,203,203,2099,3,108,203,3,203,123,615,119,3,131,779,3,7,123,3,245,261,2003,3,1,123,3,2005,123,123,1,3,33,3,335,203,153,461,1027,3,123])]
def level1Part51 : List (List ℕ × List ℕ) := [([w6,w77,w238,w296,w459,w590,w1052],[1,116,33,3,507,33,94,67,67,317,187,187,3,1025,1,88,67,33,33,33,1,33,67,1,1,187,33,15,1,33,33,33,67,1,1,823,33,67,33,33,15,33,33,1,387,33,33,67,33,67,187,67,1,639,67,67,1,1,3,187,2021,187,1,67,67,1,67,67,2193,3,33,1,33,15,67,1,187,113,503,503,67,1]),([w6,w77,w238,w296,w483,w576,w798,w1052],[3,205,2201,3,43,3,43,3,3,409,3,3,2195,3,43,205,43,7,255,205,43,205,2151,205,17,205,205,3,128,205,3,205,43,7,43,43,43,43,23,43,1051,3,43,3,43,43,3,119,43,131,43,3,7,43,3,245,261,3,2011,43,43,2013,3,23,43,3,3,43,3,205,43,43,1033,525,3,43]),([w6,w77,w238,w296,w483,w576,w1052],[3,601,89,3,98,43,96,43,43,3,89,315,189,189,3,90,43,89,43,43,13,859,89,43,43,13,395,89,73,13,89,89,89,43,43,23,43,43,23,13,13,43,43,23,189,43,43,43,23,3,1045,43,43,189,43,43,23,23,3,2019,189,189,13,43,43,23,43,43,883,3,89,13,43,23,43,23,483,2015,189,113,43,23]),([w6,w77,w238,w299,w384,w459,w576],[27,135,125,27,135,87,27,135,9,135,87,135,257,135,135,87,87,257,87,87,9,257,257,257,87,87,117,117,87,257,87,87,9,87,87,87,87,87,87,87,257,87,87,87,9,87,87,27,2043,257,27,2033,87,9,87,9,87,257,87,87,135,27,257,117,87,87,1037,1037,87,9,257,117,87,87])]
def level1Part52 : List (List ℕ × List ℕ) := [([w6,w77,w238,w299,w384,w459,w576,w798],[2207,27,125,2203,27,145,27,138,27,109,27,451,27,543,27,27,125,145,125,125,109,17,125,17,125,475,27,125,27,145,145,109,11,145,467,11,145,27,145,27,109,17,705,17,693,27,135,11,109,11,109,9,109,27,621,627,1035,27,257,27,27,125,145,1039,109,629,623,27]),([w6,w77,w238,w299,w384,w459,w576,w798,w1052],[1065,149,337,1063,149,597,149,445,149,291,149,149,337,291,337,291,597,291,597,337,92,149,291,291,291,337,291,149,149,2047,337,149,149,2037,9,2027,149,337,597,2057,291,291,337,149,149]),([w6,w77,w238,w299,w384,w459,w576,w1052],[2119,2069,149,411,2023,2049,2041,351,2029,87,9,921,799,87,9,553,2051,9,351,2031,87,2025,9,1,87,87,9,87,351,87,87,9,1,9,2045,351,2035,87,9,1,117,351,87,9,9,351,87,9,361,351,9,9,359,87,9,299,2159,87,279,9,351,87,9]),([w6,w77,w238,w459,w483,w576,w798,w1052],[3,3,3,7,3,7,3,3,140,3,7,7,7,7,277,7,7,7,45,5,7,539,7,3,7,7,31,7,7,7,7,7,7,533,7,3,7,7,153,7,7,341,7,3,7,7,153,131,7,131,7,7,3,3,3,3,7,7,7,131,7,3,7])]
def level1Part53 : List (List ℕ × List ℕ) := [([w6,w77,w238,w459,w576,w590,w798,w1052],[3,3,3,7,3,7,3,3,142,3,7,7,7,7,65,7,5,7,5,7,539,7,3,7,7,7,7,7,275,7,7,7,63,533,7,3,7,7,153,7,7,153,7,119,7,3,343,7,3,7,7,119,7,1,3,3,7,7,7,7,119,3,7]),([w6,w77,w238,w459,w590,w798,w1052],[3,3,3,3,3,3,3,889,3,3,3,3,3,3,3,144,3,123,3,65,31,7,7,277,7,65,7,65,65,3,65,3,3,65,123,7,31,7,31,7,7,275,31,3,533,31,3,3,31,123,7,3,153,153,153,341,3,3,7,7,3,343,3,7,123,3,3,3,3,3,3,65,7,31,7,273,7,271,119,3,3,123,7]),([w6,w77,w238,w483,w576,w798,w1052],[3,3,3,3,3,3,3,3,3,891,3,3,3,3,3,146,3,215,3,65,31,7,7,277,65,65,7,65,7,3,539,65,3,3,65,215,7,31,7,31,31,7,275,7,3,31,3,3,31,215,7,3,153,153,153,3,341,3,7,215,343,3,3,7,7,3,3,3,3,3,3,65,7,31,7,273,131,271,7,3,3,215,7]),([w6,w77,w296,w384,w459,w576,w590,w1052],[159,63,1,935,51,93,1047,1,97,983,1,1,1,15,1,1,1,1,1,112,1,15,1,93,225,1,1,225,1,15,1,939,15,1,15,151,15,1,181,93,1,181,563,93,1,1,1,1,249,1,1,15,93,1,747,1])]
def level1Part54 : List (List ℕ × List ℕ) := [([w6,w77,w296,w384,w459,w590,w798,w1052],[511,155,179,63,895,155,77,51,545,103,93,77,605,155,123,17,179,1053,179,77,1,179,179,1,179,77,179,123,39,749,749,77,809,825,17,1007,2079,77,39,123,77,39,77,77,77,2101,15,941,77,77,77,123,17,719,2081,77,1,1963,123,21,102,123,1,77,123,155,179,827,77,813,733,77,123]),([w6,w77,w296,w384,w459,w590,w1052],[1,118,69,110,49,49,15,599,21,106,69,69,21,100,1,104,49,1,69,49,1,69,49,49,1,69,1,69,69,69,49,1,1,114,49,49,49,49,69,49,1,225,49,49,1,1,49,15,49,1,701,49,49,49,49,21,181,69,1,69,49,49,1,49,49,753,21,69,1,49,1,49,15,69,69,423,1049,49,1]),([w6,w238,w296,w384,w459,w483,w576,w1052],[161,45,23,233,1055,5,53,5,37,985,5,23,5,5,5,5,5,5,23,132,23,5,227,23,5,227,23,5,23,5,965,5,5,5,151,5,5,23,185,5,5,5,23,185,23,565,5,23,557,5,23,5,5,553,5,23]),([w6,w238,w296,w384,w483,w576,w798,w1052],[513,139,183,45,663,139,83,99,53,489,115,83,607,139,215,5,183,2169,183,83,183,23,183,5,183,83,183,215,5,751,751,83,31,587,843,861,2135,83,45,215,83,2153,83,53,83,83,5,967,83,83,83,215,91,723,19,122,215,2137,83,23,1975,215,23,83,215,139,183,863,83,739,845,83,215])]
def level1Part55 : List (List ℕ × List ℕ) := [([w6,w238,w296,w384,w483,w576,w1052],[5,136,73,130,59,59,5,603,19,19,120,126,73,73,19,124,59,5,73,59,23,73,59,5,5,73,73,5,5,73,59,23,5,134,59,59,59,19,227,59,59,73,59,59,23,23,5,709,59,59,5,5,59,59,59,5,185,73,5,59,59,5,73,59,59,755,19,73,5,59,23,59,5,435,1057,73,5,59,23]),([w7,w77,w238,w296,w384,w459,w576,w798,w1052],[17,17,17,91,17,57,17,57,17,243,17,157,57,17,17,17,57,243,17,729,509,57,57,509,57,57,17,2181,243,17,2179,509,157,157,17,993,509,57,17,57,57,727,243,57,57,243,57,57,91,1061,243,243,243,91,2177,157,17,991,243,57,57,57,57,441,57,57,57,57,57,57,57,57,57,27,57,57,2175,57,57,2173,57,17,989,57,57,57,57,157,243,57,57,57,575,243,57,57,157,57,57,57,573,157,57,57,17,987,57,57,57,2185,17,509,17,243,91,57,57,57,57,243,243,157,157,57,17,57,57])]
def level1Chunks := [level1Part0,level1Part1,level1Part2,level1Part3,level1Part4,level1Part5,level1Part6,level1Part7,level1Part8,level1Part9,level1Part10,level1Part11,level1Part12,level1Part13,level1Part14,level1Part15,level1Part16,level1Part17,level1Part18,level1Part19,level1Part20,level1Part21,level1Part22,level1Part23,level1Part24,level1Part25,level1Part26,level1Part27,level1Part28,level1Part29,level1Part30,level1Part31,level1Part32,level1Part33,level1Part34,level1Part35,level1Part36,level1Part37,level1Part38,level1Part39,level1Part40,level1Part41,level1Part42,level1Part43,level1Part44,level1Part45,level1Part46,level1Part47,level1Part48,level1Part49,level1Part50,level1Part51,level1Part52,level1Part53,level1Part54,level1Part55]
def level1 := joinChunks level1Chunks
def rows1 := level1.map Prod.fst
def level0Part0 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w576],[27,27,135,13,13,135,15,15,9,414,135,339,135,135,13,13,5,135,13,5,135,15,13,135,13,5,135,15,135,339,135,5,135,13,135,13,13,135,15,15,13,15,13,9,13,13,13,13,13,5,13,5,1191,13,15,13,5,15,15,15,13,5,5,1163,15,13,5,5,5,5,13,9,339,13,13,339,15,15,5,5,5,5,13,15,5,135,27,135,27,13,13,15,5,339,9,13,5,13,5,15,5]),([w5,w6,w77,w238,w296,w459,w576,w1052],[3,3,395,33,33,387,33,33,1,639,107,3,412,162,89,89,1,408,158,33,33,1141,217,217,1,278,33,3,210,33,176,217,107,317,89,89,315,33,33,1,156,217,33,33,33,1,859,33,217,1,1,89,13,15,1,33,1,33,217,1,1,823,33,217,23,13,13,33,23,1,33,15,33,217,23,217,89,23,217,33,1,217,1,1,89,33,33,1,217,23,1,217,1,483,3,883,3,33,1,33,15,217,1,89,13,33,1,217,1]),([w5,w6,w77,w238,w459,w576,w798,w1052],[3,3,3,65,3,3,31,3,3,428,3,422,3,3,426,3,424,3,3,3,3,3,515,3,3,3,3,3,3,3,3,889,3,3,891,3,3,3,3,3,370,3,515,3,65,31,7,7,277,7,65,7,65,7,3,539,65,3,3,65,515,7,31,7,31,7,7,275,7,3,533,31,3,3,31,515,7,153,153,7,341,3,3,7,7,343,3,3,7,7,3,3,3,3,3,3,3,3,65,7,31,7,273,7,271,7,3,3,377,7]),([w5,w6,w77,w296,w384,w459,w576,w1052],[21,21,619,13,13,1,1171,9,819,9,9,13,807,13,1,434,236,430,218,801,9,9,1,282,13,262,9,9,9,393,9,242,13,13,293,293,293,1,232,9,1,869,13,9,1,13,9,9,1,13,1,13,1,13,9,1,1,268,9,9,9,9,13,9,9,225,1,9,1,1,9,9,9,1,1167,9,9,9,9,13,181,13,1,649,13,9,9,1,9,1,279,21,299,21,13,1,9,1,9,9,13,13,805,1,9,1])]
def level0Part1 : List (List ℕ × List ℕ) := [([w5,w6,w238,w296,w384,w459,w576,w1052],[19,19,867,15,15,9,1201,9,857,9,9,5,440,316,436,288,5,841,15,839,9,9,5,344,15,334,9,9,5,399,9,295,295,295,308,15,15,9,304,9,5,871,15,9,9,15,9,5,5,15,5,5,5,15,9,9,5,340,9,9,9,9,227,9,9,15,9,9,9,9,5,1197,5,9,5,5,9,9,9,185,15,5,5,9,9,5,653,15,9,9,279,19,299,19,15,5,9,9,9,5,855,5,15,5,9,9]),([w6,w77,w238,w296,w384,w459,w576,w1052],[1,13,5,15,1265,9,9,5,9,1253,13,13,1247,15,15,1,9,13,15,13,1,13,1,13,9,9,1,13,13,1,13,1,13,9,1,1,15,9,15,9,5,5,15,5,1,15,5,15,9,9,1,9,9,9,13,9,9,15,1,9,1,9,1,5,13,5,1,15,5,9,9,9,13,15,5,1,9,9,1,9,1,299,61,13,1,15,5,9,1,9,5,13,5,15,1,9,1]),([w5,w77,w238,w296,w384,w459,w576,w798,w1052],[489,1281,545,207,1,323,297,111,5,207,1,111,11,111,451,111,893,207,11,323,1221,111,5,879,879,207,5,111,11,111,1213,111,1,323,207,111,35,207,1,1215,207,111,35,111,207,111,1,323,323,207,323,111,323,111,11,1227,323,111,23,1225,111,207,1,1223,111,111,3,111,111,111,207,111,207,111,5,207,111,111,5,111,11,111,1283,1237,207,323,111,207,111,111,111]),([w5,w6,w77,w238,w296,w384,w459,w576,w1052],[61,2,411,4,115,13,93,15,1,420,168,9,151,9,5,400,94,13,1,396,66,15,117,9,13,272,13,15,204,15,174,9,9,3,126,9,98,13,13,68,15,15,9,60,9,13,15,9,338,13,9,13,9,5,13,5,312,13,15,13,9,1,266,15,9,15,9,13,246,15,13,1,15,15,9,1,200,9,9,9,13,9,15,339,9,9,9,9,13,1,15,9,9,13,15,5,361,13,9,5,359,15,9,279,299,58,13,15,9,9,13,15,9])]
def level0Part2 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w384,w459,w576,w798,w1052],[31,31,31,65,31,31,7,259,5,301,31,301,5,303,31,303,31,1269,31,31,31,259,31,31,17,31,3,31,31,885,31,887,31,31,17,368,31,259,65,31,65,259,5,277,5,481,65,481,31,1205,65,31,65,259,31,259,31,473,31,473,31,275,17,1175,31,31,31,259,7,785,7,787,3,1151,259,31,259,119,463,465,194,31,5,783,196,31,5,781,27,17,9,31,31,31,65,31,259,273,271,31,259]),([w5,w6,w77,w238,w296,w384,w459,w798,w1052],[61,1013,53,485,1153,127,11,547,170,547,517,127,23,413,96,413,11,901,86,127,199,1249,91,274,17,374,206,127,1143,873,3,659,128,127,769,877,1123,127,17,82,765,127,11,437,1147,651,1133,127,23,833,11,455,455,127,767,1193,127,789,127,127,35,793,17,127,127,803,23,775,519,271,88,127,11,27,23,523,127,523,3,127,127,763,90,127,35,349,625,1129,11,457,127,457,1251,1217,849,127,463,127,521,127,1111]),([w5,w6,w77,w238,w296,w384,w576,w798,w1052],[61,1015,1179,129,51,487,1,549,172,549,453,129,1,415,122,415,11,903,116,129,231,1257,91,378,276,129,17,208,1145,875,3,661,130,129,773,881,1125,129,17,112,129,761,11,831,129,129,39,853,11,129,129,851,1,429,1149,643,1135,129,1,811,17,459,459,129,771,1165,1,777,521,273,118,129,11,27,1,527,129,527,3,129,129,615,120,129,137,347,631,1127,11,385,129,385,1259,1219,129,817,465,129,519,129,1113]),([w5,w6,w77,w238,w296,w384,w459,w576,w798],[27,27,27,125,27,145,17,416,27,109,27,109,17,27,17,27,27,27,27,1235,27,125,5,1229,27,145,27,109,5,360,27,109,27,451,27,543,27,27,125,145,17,125,125,109,17,125,17,475,125,475,13,1185,125,27,5,145,145,109,11,467,145,467,11,145,5,1157,145,27,5,109,109,1105,109,1109,109,27,11,109,11,109,5,1139,109,27,621,627,1119,27,1121,27,27,27,125,145,109,109,629,623,27])]
def level0Part3 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w459,w576,w798,w1052],[3,3,3,1243,3,1245,3,3,3,410,3,402,3,406,3,404,3,3,3,665,3,1,405,3,405,3,541,3,541,3,297,3,407,3,409,3,3,1,366,3,364,529,535,7,255,180,1181,1,247,247,326,223,17,6,635,1,330,146,3,363,328,7,251,184,791,247,91,8,637,23,223,223,254,3,258,148,3,633,256,615,119,763,131,779,3,7,641,245,261,152,3,1,559,154,3,23,419,1,33,3,33,3,3,537,821,153,461,525,3,1137]),([w5,w6,w77,w296,w384,w459,w576,w798,w1052],[103,1209,829,179,17,260,248,77,17,240,17,432,234,77,21,228,795,1271,1,1071,280,179,63,895,35,1233,250,77,51,545,647,77,93,77,1,897,226,897,17,401,179,401,179,77,1,179,17,179,1,371,179,77,179,319,35,1177,252,77,809,825,803,77,797,77,39,1173,77,39,77,77,35,471,77,77,9,531,77,77,77,1169,765,77,1159,77,1,389,389,815,77,77,77,1161,1,391,77,391,1273,1231,179,827,77,813,77,77,1155]),([w5,w6,w238,w296,w384,w459,w576,w798,w1052],[99,1211,865,183,31,332,320,83,83,438,314,83,91,306,19,300,835,1277,5,1073,342,183,45,663,5,1241,322,83,655,83,53,489,115,83,23,899,298,899,5,403,183,403,183,83,11,183,11,183,5,369,183,83,183,321,5,1207,324,83,851,83,843,861,837,83,39,1203,11,479,83,83,83,11,83,83,5,657,83,83,83,1199,83,761,83,83,39,1195,1187,83,23,397,397,847,9,365,83,365,1279,1239,183,863,83,83,845,83,1183]),([w6,w77,w238,w296,w384,w459,w576,w798,w1052],[1,197,5,133,61,383,5,61,61,133,61,197,61,61,1,133,197,133,35,197,197,61,1,1255,197,133,35,197,1,197,197,133,5,133,133,61,11,133,11,1275,133,197,5,133,133,133,5,61,383,133,383,197,383,61,39,1267,383,133,11,1263,61,133,11,1261,61,197,5,61,61,133,133,197,133,61,1,133,197,61,23,133,1,133,61,197,133,383,61,133,197,61,133])]
def level0Part4 : List (List ℕ × List ℕ) := [([w5,w6,w77,w238,w296,w384,w459,w576,w798,w1052],[61,617,61,17,442,346,380,17,17,91,31,1,418,166,382,10,14,133,5,398,92,384,20,197,1,394,64,386,24,61,0,11,392,42,388,17,30,1107,1,376,270,348,17,207,5,372,202,350,91,12,3,5,362,124,352,16,22,26,17,27,1,358,34,354,32,137,65,1,336,178,284,1,132,286,35,83,1,318,100,290,35,355,1,310,70,292,1,13,1,302,44,294,17,1,31,1,264,182,212,11,136,214,5,357,5,244,102,216,5,77,1,238,72,220,5,15,5,230,46,222,11,23,259,1,198,134,186,11,23,1,50,188,11,109,1,27,27,190,1,129,5,164,104,138,5,127,1,160,74,140,5,3,5,150,48,142,11,39,5,52,106,35,1115,1,114,38,110,23,54,78,39,1117,1,84,36,80,1,9,1,62,40,56,39,390,17,356,17,296,1,224,5,192,1,144,5,108,5,76,1,28,11,18,1])]
def level0Chunks := [level0Part0,level0Part1,level0Part2,level0Part3,level0Part4]
def level0 := joinChunks level0Chunks
def rows0 := level0.map Prod.fst
def entryCodes : List ℕ := [0,1097,1099,1091,1089,22,2,6,8,10,14,419,1077,1103,1083,18,559,1101,1081,1085,20,4,1095,24,275,277,1093,16,1075,26,1079,28,1087,12,30,32]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC0 : catalogPart0.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC1 : catalogPart1.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC2 : catalogPart2.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC3 : catalogPart3.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC4 : catalogPart4.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC5 : catalogPart5.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC6 : catalogPart6.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC7 : catalogPart7.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC8 : catalogPart8.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC9 : catalogPart9.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC10 : catalogPart10.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC11 : catalogPart11.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC12 : catalogPart12.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC13 : catalogPart13.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC14 : catalogPart14.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC15 : catalogPart15.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC16 : catalogPart16.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC17 : catalogPart17.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC18 : catalogPart18.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC19 : catalogPart19.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC20 : catalogPart20.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC21 : catalogPart21.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC22 : catalogPart22.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC23 : catalogPart23.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC24 : catalogPart24.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC25 : catalogPart25.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC26 : catalogPart26.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC27 : catalogPart27.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC28 : catalogPart28.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC29 : catalogPart29.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC30 : catalogPart30.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC31 : catalogPart31.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC32 : catalogPart32.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC33 : catalogPart33.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC34 : catalogPart34.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC35 : catalogPart35.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC36 : catalogPart36.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC37 : catalogPart37.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC38 : catalogPart38.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC39 : catalogPart39.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC40 : catalogPart40.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC41 : catalogPart41.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC42 : catalogPart42.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC43 : catalogPart43.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC44 : catalogPart44.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC45 : catalogPart45.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC46 : catalogPart46.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC47 : catalogPart47.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC48 : catalogPart48.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC49 : catalogPart49.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC50 : catalogPart50.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC51 : catalogPart51.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC52 : catalogPart52.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC53 : catalogPart53.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC54 : catalogPart54.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC55 : catalogPart55.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC56 : catalogPart56.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC57 : catalogPart57.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC58 : catalogPart58.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC59 : catalogPart59.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC60 : catalogPart60.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC61 : catalogPart61.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC62 : catalogPart62.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC63 : catalogPart63.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC64 : catalogPart64.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC65 : catalogPart65.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC66 : catalogPart66.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC67 : catalogPart67.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC68 : catalogPart68.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC69 : catalogPart69.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC70 : catalogPart70.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC71 : catalogPart71.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC72 : catalogPart72.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC73 : catalogPart73.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC74 : catalogPart74.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC75 : catalogPart75.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC76 : catalogPart76.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC77 : catalogPart77.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC78 : catalogPart78.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC79 : catalogPart79.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC80 : catalogPart80.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC81 : catalogPart81.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC82 : catalogPart82.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC83 : catalogPart83.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC84 : catalogPart84.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC85 : catalogPart85.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC86 : catalogPart86.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC87 : catalogPart87.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC88 : catalogPart88.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC89 : catalogPart89.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC90 : catalogPart90.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC91 : catalogPart91.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC92 : catalogPart92.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC93 : catalogPart93.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC94 : catalogPart94.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC95 : catalogPart95.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC96 : catalogPart96.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC97 : catalogPart97.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC98 : catalogPart98.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC99 : catalogPart99.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC100 : catalogPart100.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC101 : catalogPart101.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC102 : catalogPart102.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC103 : catalogPart103.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC104 : catalogPart104.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC105 : catalogPart105.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC106 : catalogPart106.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC107 : catalogPart107.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC108 : catalogPart108.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC109 : catalogPart109.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC110 : catalogPart110.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC111 : catalogPart111.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC112 : catalogPart112.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC113 : catalogPart113.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC114 : catalogPart114.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC115 : catalogPart115.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC116 : catalogPart116.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC117 : catalogPart117.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC118 : catalogPart118.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC119 : catalogPart119.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC120 : catalogPart120.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC121 : catalogPart121.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC122 : catalogPart122.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC123 : catalogPart123.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC124 : catalogPart124.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC125 : catalogPart125.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC126 : catalogPart126.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC127 : catalogPart127.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC128 : catalogPart128.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC129 : catalogPart129.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC130 : catalogPart130.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC131 : catalogPart131.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC132 : catalogPart132.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC133 : catalogPart133.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC134 : catalogPart134.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC135 : catalogPart135.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC136 : catalogPart136.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC137 : catalogPart137.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC138 : catalogPart138.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC139 : catalogPart139.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC140 : catalogPart140.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogC141 : catalogPart141.all (accepts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma catalogOK : catalog.all (accepts) = true := by
  apply allChunks
  simp only [catalogChunks,List.all_cons,List.all_nil,catalogC0,catalogC1,catalogC2,catalogC3,catalogC4,catalogC5,catalogC6,catalogC7,catalogC8,catalogC9,catalogC10,catalogC11,catalogC12,catalogC13,catalogC14,catalogC15,catalogC16,catalogC17,catalogC18,catalogC19,catalogC20,catalogC21,catalogC22,catalogC23,catalogC24,catalogC25,catalogC26,catalogC27,catalogC28,catalogC29,catalogC30,catalogC31,catalogC32,catalogC33,catalogC34,catalogC35,catalogC36,catalogC37,catalogC38,catalogC39,catalogC40,catalogC41,catalogC42,catalogC43,catalogC44,catalogC45,catalogC46,catalogC47,catalogC48,catalogC49,catalogC50,catalogC51,catalogC52,catalogC53,catalogC54,catalogC55,catalogC56,catalogC57,catalogC58,catalogC59,catalogC60,catalogC61,catalogC62,catalogC63,catalogC64,catalogC65,catalogC66,catalogC67,catalogC68,catalogC69,catalogC70,catalogC71,catalogC72,catalogC73,catalogC74,catalogC75,catalogC76,catalogC77,catalogC78,catalogC79,catalogC80,catalogC81,catalogC82,catalogC83,catalogC84,catalogC85,catalogC86,catalogC87,catalogC88,catalogC89,catalogC90,catalogC91,catalogC92,catalogC93,catalogC94,catalogC95,catalogC96,catalogC97,catalogC98,catalogC99,catalogC100,catalogC101,catalogC102,catalogC103,catalogC104,catalogC105,catalogC106,catalogC107,catalogC108,catalogC109,catalogC110,catalogC111,catalogC112,catalogC113,catalogC114,catalogC115,catalogC116,catalogC117,catalogC118,catalogC119,catalogC120,catalogC121,catalogC122,catalogC123,catalogC124,catalogC125,catalogC126,catalogC127,catalogC128,catalogC129,catalogC130,catalogC131,catalogC132,catalogC133,catalogC134,catalogC135,catalogC136,catalogC137,catalogC138,catalogC139,catalogC140,catalogC141,Bool.and_self]
lemma soundCatalog : ∀ b ∈ catalog, b.valid := fun b hb => accepts_sound (List.all_eq_true.mp catalogOK b hb)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C0 : level2Part0.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C1 : level2Part1.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C2 : level2Part2.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C3 : level2Part3.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C4 : level2Part4.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C5 : level2Part5.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C6 : level2Part6.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C7 : level2Part7.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C8 : level2Part8.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C9 : level2Part9.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C10 : level2Part10.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C11 : level2Part11.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C12 : level2Part12.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C13 : level2Part13.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C14 : level2Part14.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C15 : level2Part15.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C16 : level2Part16.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C17 : level2Part17.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2C18 : level2Part18.all (rowOK catalog endpoint 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level2OK : level2.all (rowOK catalog endpoint 7) = true := by
  apply allChunks
  simp only [level2Chunks,List.all_cons,List.all_nil,level2C0,level2C1,level2C2,level2C3,level2C4,level2C5,level2C6,level2C7,level2C8,level2C9,level2C10,level2C11,level2C12,level2C13,level2C14,level2C15,level2C16,level2C17,level2C18,Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C0 : level1Part0.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C1 : level1Part1.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C2 : level1Part2.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C3 : level1Part3.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C4 : level1Part4.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C5 : level1Part5.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C6 : level1Part6.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C7 : level1Part7.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C8 : level1Part8.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C9 : level1Part9.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C10 : level1Part10.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C11 : level1Part11.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C12 : level1Part12.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C13 : level1Part13.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C14 : level1Part14.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C15 : level1Part15.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C16 : level1Part16.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C17 : level1Part17.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C18 : level1Part18.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C19 : level1Part19.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C20 : level1Part20.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C21 : level1Part21.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C22 : level1Part22.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C23 : level1Part23.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C24 : level1Part24.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C25 : level1Part25.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C26 : level1Part26.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C27 : level1Part27.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C28 : level1Part28.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C29 : level1Part29.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C30 : level1Part30.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C31 : level1Part31.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C32 : level1Part32.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C33 : level1Part33.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C34 : level1Part34.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C35 : level1Part35.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C36 : level1Part36.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C37 : level1Part37.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C38 : level1Part38.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C39 : level1Part39.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C40 : level1Part40.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C41 : level1Part41.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C42 : level1Part42.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C43 : level1Part43.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C44 : level1Part44.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C45 : level1Part45.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C46 : level1Part46.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C47 : level1Part47.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C48 : level1Part48.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C49 : level1Part49.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C50 : level1Part50.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C51 : level1Part51.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C52 : level1Part52.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C53 : level1Part53.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C54 : level1Part54.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C55 : level1Part55.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1OK : level1.all (rowOK catalog rows2 8) = true := by
  apply allChunks
  simp only [level1Chunks,List.all_cons,List.all_nil,level1C0,level1C1,level1C2,level1C3,level1C4,level1C5,level1C6,level1C7,level1C8,level1C9,level1C10,level1C11,level1C12,level1C13,level1C14,level1C15,level1C16,level1C17,level1C18,level1C19,level1C20,level1C21,level1C22,level1C23,level1C24,level1C25,level1C26,level1C27,level1C28,level1C29,level1C30,level1C31,level1C32,level1C33,level1C34,level1C35,level1C36,level1C37,level1C38,level1C39,level1C40,level1C41,level1C42,level1C43,level1C44,level1C45,level1C46,level1C47,level1C48,level1C49,level1C50,level1C51,level1C52,level1C53,level1C54,level1C55,Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level0C0 : level0Part0.all (rowOK catalog rows1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level0C1 : level0Part1.all (rowOK catalog rows1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level0C2 : level0Part2.all (rowOK catalog rows1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level0C3 : level0Part3.all (rowOK catalog rows1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level0C4 : level0Part4.all (rowOK catalog rows1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level0OK : level0.all (rowOK catalog rows1 9) = true := by
  apply allChunks
  simp only [level0Chunks,List.all_cons,List.all_nil,level0C0,level0C1,level0C2,level0C3,level0C4,Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma entryOK : grid catalog 11 ROOTS entryCodes rows0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf0 : nopt 8 [w5,w78,w296,w395,w486,w576,w1052] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf1 : nopt 8 [w5,w239,w296,w408,w459,w593,w1052] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf2 : nopt 8 [w6,w77,w398,w459,w590,w594,w1052] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf3 : nopt 8 [w6,w77,w398,w459,w590,w1056] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf4 : nopt 8 [w6,w78,w296,w395,w459,w590,w1052] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf5 : nopt 8 [w6,w78,w398,w459,w590,w1052] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf6 : nopt 8 [w6,w238,w398,w483,w487,w576,w1052] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf7 : nopt 8 [w6,w238,w398,w483,w576,w1056] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf8 : nopt 8 [w6,w239,w296,w408,w483,w576,w1052] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf9 : nopt 8 [w6,w239,w398,w483,w576,w1052] = false := by decide +kernel
lemma leafProof : ∀ l ∈ endpoint, l.Nodup → ¬ live bopP uopP M60 8 l.toFinset := by
  intro l hl hn h
  have yes := nopt_complete 8 l hn h
  simp only [endpoint,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [leaf0] at yes
  · simp [leaf1] at yes
  · simp [leaf2] at yes
  · simp [leaf3] at yes
  · simp [leaf4] at yes
  · simp [leaf5] at yes
  · simp [leaf6] at yes
  · simp [leaf7] at yes
  · simp [leaf8] at yes
  · simp [leaf9] at yes
lemma proof2 : ∀ l ∈ rows2, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset :=
  descend level2 endpoint soundCatalog leafProof level2OK
lemma proof1 : ∀ l ∈ rows1, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset :=
  descend level1 rows2 soundCatalog proof2 level1OK
lemma proof0 : ∀ l ∈ rows0, l.Nodup → ¬ live bopP uopP M60 11 l.toFinset :=
  descend level0 rows1 soundCatalog proof1 level0OK
theorem roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 11 l.toFinset :=
  grid_sound ROOTS entryCodes rows0 soundCatalog proof0 entryOK
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (21613103 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 10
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
  have hb := build_mono (to_buildP C.gates hF 10 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 11 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 11 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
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
      · cases hlen : Nat.beq l.length (11 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP

end PEqualNP.Outside.V_meta_123937__k12
namespace PEqualNP.Outside.V_meta_123937__k12.Finish
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Represents
theorem lower (D : Circuit) (hf : FanInTwo D) (hrep : Represents (fun (i j : Fin 5) => Nat.testBit 21613103 (5*i.val+j.val)) D) : 12 ≤ D.size := by
  by_contra h
  have hs : D.size ≤ 11 := by omega
  exact refute_core D (fun g hg => ⟨(hf g hg).1, (hf g hg).2, by simp [NT]⟩) hs hrep
end PEqualNP.Outside.V_meta_123937__k12.Finish

namespace PEqualNP.Outside.V_meta_123937__k12.Upper
private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 0]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [14, 8]⟩, ⟨.and, [17, 18]⟩, ⟨.not, [19]⟩, ⟨.and, [15, 20]⟩], 21⟩

theorem proof :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21613103 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro gate used
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_123937__k12.Upper

theorem PEqualNP.Outside.V_meta_123937__k12 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21613103 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21613103 (5 * i.val + j.val)) C →
  12 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123937__k12.Upper.proof, fun C hf _ hr => PEqualNP.Outside.V_meta_123937__k12.Finish.lower C hf hr⟩
