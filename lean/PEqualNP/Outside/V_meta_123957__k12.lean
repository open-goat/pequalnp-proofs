import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123957__k12

theorem engine_credit_bose317_V_meta_124620_k12_Apache2 : True := trivial

def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4000000 64) 0x0) 64) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffff 64) 0xffffffffffffffff) 64) 0xfffffffffc000000) 64) 0x0) 64) 0x0)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe01c0380700 64) 0xe01c0380700e01c0) 64) 0x380700e01c000000) 64) 0x0) 64) 0x3fffff)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700e01c03807 64) 0xe01c0380700e01) 64) 0xc0380700e0000000) 64) 0x0) 64) 0xfffffc00000)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x801002004008 64) 0x100200400801002) 64) 0x40080100000000) 64) 0xffffff) 64) 0xfffff00000000000)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x300600c018030 64) 0x600c0180300600c) 64) 0x180300600000000) 64) 0x1ffffffff000000) 64) 0x0)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0180300600c0 64) 0x180300600c018030) 64) 0x600c01803ffffff) 64) 0xfe00000000000000) 64) 0x0)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100200400801 64) 0x20040080100200) 64) 0x400801002000000f) 64) 0xfe000007ff000000) 64) 0x7ff000000007ff)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4008010020040 64) 0x801002004008010) 64) 0x200400800000000) 64) 0x3ff800000003) 64) 0xff800001fffff800)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1022044088110 64) 0x2204408811022044) 64) 0x881102204007ff0) 64) 0x1ffc) 64) 0xffe00000000)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa2544a89512a2 64) 0x544a89512a2544a8) 64) 0x9512a25448000000) 64) 0xffe000) 64) 0x0)
def bigNat_13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc8190320640c 64) 0x8190320640c81903) 64) 0x20640c8193ff8000) 64) 0x1ffc00000000000) 64) 0x0)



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

def P : ℕ := 154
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,1), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,2), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,4), (3,2), (3,3), (4,1), (4,3)]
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

def INP2P : List ℕ := [bigNat_4,bigNat_9,bigNat_5,bigNat_6,bigNat_13,bigNat_11,bigNat_7,bigNat_10,bigNat_12,bigNat_8]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (22658243 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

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

def a3 : Nat := 0x1ffc
def a4 : Nat := 0x1fff
def a5 : Nat := 0x3ff800
def a6 : Nat := 0x3fffff
def a7 : Nat := 0xffe000
def a8 : Nat := 0xffe003
def a9 : Nat := 0xfffffc
def a10 : Nat := 0xffffff
def a11 : Nat := 0x1ffc00000
def a12 : Nat := 0x1fffff800
def a13 : Nat := 0x1ffffffff
def a14 : Nat := 0x7ff000000
def a15 : Nat := 0x7ff001ffc
def a16 : Nat := 0x7ff001fff
def a17 : Nat := 0x7fffffffc
def a18 : Nat := 0x40080100200
def a19 : Nat := 0x80100200400
def a20 : Nat := 0xe01c0380700
def a21 : Nat := 0xffe00000000
def a22 : Nat := 0xffe000007ff
def a23 : Nat := 0xffe003fffff
def a24 : Nat := 0xfffffc00000
def a25 : Nat := 0xffffffff800
def a26 : Nat := 0xfffffffffff
def a27 : Nat := 0x100200400801
def a28 : Nat := 0x120240480901
def a29 : Nat := 0x1e03c0780f01
def a30 : Nat := 0x200400801002
def a31 : Nat := 0x240480901202
def a32 : Nat := 0x300600c01803
def a33 : Nat := 0x340680d01a03
def a34 : Nat := 0x3606c0d81b03
def a35 : Nat := 0x3ff800000000
def a36 : Nat := 0x3ff800000003
def a37 : Nat := 0x3ff800001fff
def a38 : Nat := 0x3ff800ffe003
def a39 : Nat := 0x3ff800ffffff
def a40 : Nat := 0x3fffff000000
def a41 : Nat := 0x3fffff001ffc
def a42 : Nat := 0x400801002004
def a43 : Nat := 0x480901202404
def a44 : Nat := 0x500a01402805
def a45 : Nat := 0x580b01602c05
def a46 : Nat := 0x600c01803006
def a47 : Nat := 0x700e01c03807
def a48 : Nat := 0x740e81d03a07
def a49 : Nat := 0x780f01e03c07
def a50 : Nat := 0x7e0fc1f83f07
def a51 : Nat := 0x801002004008
def a52 : Nat := 0x881102204408
def a53 : Nat := 0x8e11c2384708
def a54 : Nat := 0x901202404809
def a55 : Nat := 0xc0180300600c
def a56 : Nat := 0xc8190320640c
def a57 : Nat := 0xce19c338670c
def a58 : Nat := 0xd01a0340680d
def a59 : Nat := 0xd81b03606c0d
def a60 : Nat := 0xda1b43686d0d
def a61 : Nat := 0xde1bc3786f0d
def a62 : Nat := 0xe01c0380700e
def a63 : Nat := 0xe81d03a0740e
def a64 : Nat := 0xec1d83b0760e
def a65 : Nat := 0xf01e03c0780f
def a66 : Nat := 0xf81f03e07c0f
def a67 : Nat := 0xfe1fc3f87f0f
def a68 : Nat := 0x1002004008010
def a69 : Nat := 0x1022044088110
def a70 : Nat := 0x1082104208410
def a71 : Nat := 0x10a2144288510
def a72 : Nat := 0x10e21c4388710
def a73 : Nat := 0x1102204408811
def a74 : Nat := 0x1122244488911
def a75 : Nat := 0x11e23c4788f11
def a76 : Nat := 0x140280500a014
def a77 : Nat := 0x148290520a414
def a78 : Nat := 0x1502a0540a815
def a79 : Nat := 0x1582b0560ac15
def a80 : Nat := 0x15a2b4568ad15
def a81 : Nat := 0x1722e45c8b917
def a82 : Nat := 0x17e2fc5f8bf17
def a83 : Nat := 0x180300600c018
def a84 : Nat := 0x182304608c118
def a85 : Nat := 0x18a314628c518
def a86 : Nat := 0x192324648c919
def a87 : Nat := 0x19e33c678cf19
def a88 : Nat := 0x1c0380700e01c
def a89 : Nat := 0x1c8390720e41c
def a90 : Nat := 0x1ca394728e51c
def a91 : Nat := 0x1ce39c738e71c
def a92 : Nat := 0x1d03a0740e81d
def a93 : Nat := 0x1da3b4768ed1d
def a94 : Nat := 0x1de3bc778ef1d
def a95 : Nat := 0x1fe3fc7f8ff1f
def a96 : Nat := 0x2004008010020
def a97 : Nat := 0x2204408811022
def a98 : Nat := 0x2244488911222
def a99 : Nat := 0x2344688d11a23
def a100 : Nat := 0x2604c09813026
def a101 : Nat := 0x2744e89d13a27
def a102 : Nat := 0x280500a014028
def a103 : Nat := 0x288510a214428
def a104 : Nat := 0x2a4548a91522a
def a105 : Nat := 0x2e05c0b81702e
def a106 : Nat := 0x2ec5d8bb1762e
def a107 : Nat := 0x2f05e0bc1782f
def a108 : Nat := 0x2fc5f8bf17e2f
def a109 : Nat := 0x300600c018030
def a110 : Nat := 0x302604c098130
def a111 : Nat := 0x30e61cc398730
def a112 : Nat := 0x310620c418831
def a113 : Nat := 0x312624c498931
def a114 : Nat := 0x31e63cc798f31
def a115 : Nat := 0x320640c819032
def a116 : Nat := 0x324648c919232
def a117 : Nat := 0x330660cc19833
def a118 : Nat := 0x33666ccd99b33
def a119 : Nat := 0x3606c0d81b036
def a120 : Nat := 0x3726e4dc9b937
def a121 : Nat := 0x37e6fcdf9bf37
def a122 : Nat := 0x380700e01c038
def a123 : Nat := 0x382704e09c138
def a124 : Nat := 0x38e71ce39c738
def a125 : Nat := 0x392724e49c939
def a126 : Nat := 0x39e73ce79cf39
def a127 : Nat := 0x3c0780f01e03c
def a128 : Nat := 0x3c8790f21e43c
def a129 : Nat := 0x3ca794f29e53c
def a130 : Nat := 0x3ce79cf39e73c
def a131 : Nat := 0x3da7b4f69ed3d
def a132 : Nat := 0x3de7bcf79ef3d
def a133 : Nat := 0x3e07c0f81f03e
def a134 : Nat := 0x3ee7dcfb9f73e
def a135 : Nat := 0x3f07e0fc1f83f
def a136 : Nat := 0x3f27e4fc9f93f
def a137 : Nat := 0x3fa7f4fe9fd3f
def a138 : Nat := 0x3fe7fcff9ff3f
def a139 : Nat := 0x4008010020040
def a140 : Nat := 0x40280500a0140
def a141 : Nat := 0x4088110220440
def a142 : Nat := 0x40a81502a0540
def a143 : Nat := 0x40e81d03a0740
def a144 : Nat := 0x4108210420841
def a145 : Nat := 0x41282504a0941
def a146 : Nat := 0x41e83d07a0f41
def a147 : Nat := 0x4308610c21843
def a148 : Nat := 0x4408811022044
def a149 : Nat := 0x4488911222444
def a150 : Nat := 0x44a89512a2544
def a151 : Nat := 0x4508a11422845
def a152 : Nat := 0x4588b11622c45
def a153 : Nat := 0x45a8b516a2d45
def a154 : Nat := 0x4608c11823046
def a155 : Nat := 0x4708e11c23847
def a156 : Nat := 0x47e8fd1fa3f47
def a157 : Nat := 0x4809012024048
def a158 : Nat := 0x4889112224448
def a159 : Nat := 0x48a91522a4548
def a160 : Nat := 0x4c0981302604c
def a161 : Nat := 0x4c8991322644c
def a162 : Nat := 0x4ca99532a654c
def a163 : Nat := 0x4d09a1342684d
def a164 : Nat := 0x4d89b13626c4d
def a165 : Nat := 0x4da9b536a6d4d
def a166 : Nat := 0x4de9bd37a6f4d
def a167 : Nat := 0x4e09c1382704e
def a168 : Nat := 0x4fe9fd3fa7f4f
def a169 : Nat := 0x500a014028050
def a170 : Nat := 0x502a0540a8150
def a171 : Nat := 0x50aa1542a8550
def a172 : Nat := 0x510a214428851
def a173 : Nat := 0x512a2544a8951
def a174 : Nat := 0x540a81502a054
def a175 : Nat := 0x54aa9552aa554
def a176 : Nat := 0x550aa1542a855
def a177 : Nat := 0x55aab556aad55
def a178 : Nat := 0x572ae55cab957
def a179 : Nat := 0x57eafd5fabf57
def a180 : Nat := 0x580b01602c058
def a181 : Nat := 0x58ab1562ac558
def a182 : Nat := 0x5c0b81702e05c
def a183 : Nat := 0x5d0ba1742e85d
def a184 : Nat := 0x5dabb576aed5d
def a185 : Nat := 0x5febfd7faff5f
def a186 : Nat := 0x600c018030060
def a187 : Nat := 0x680d01a034068
def a188 : Nat := 0x700e01c038070
def a189 : Nat := 0x702e05c0b8170
def a190 : Nat := 0x70ee1dc3b8770
def a191 : Nat := 0x712e25c4b8971
def a192 : Nat := 0x71ee3dc7b8f71
def a193 : Nat := 0x772ee5dcbb977
def a194 : Nat := 0x77eefddfbbf77
def a195 : Nat := 0x782f05e0bc178
def a196 : Nat := 0x78ef1de3bc778
def a197 : Nat := 0x7caf95f2be57c
def a198 : Nat := 0x7cef9df3be77c
def a199 : Nat := 0x7f2fe5fcbf97f
def a200 : Nat := 0x7faff5febfd7f
def a201 : Nat := 0x7feffdffbff7f
def a202 : Nat := 0x8010020040080
def a203 : Nat := 0x80500a0140280
def a204 : Nat := 0x8110220440881
def a205 : Nat := 0x8210420841082
def a206 : Nat := 0x82504a0941282
def a207 : Nat := 0x8310620c41883
def a208 : Nat := 0x83506a0d41a83
def a209 : Nat := 0x83706e0dc1b83
def a210 : Nat := 0x8650ca1943286
def a211 : Nat := 0x87f0fe1fc3f87
def a212 : Nat := 0x8811022044088
def a213 : Nat := 0x8891122244488
def a214 : Nat := 0x88d11a2344688
def a215 : Nat := 0x88f11e23c4788
def a216 : Nat := 0x8c1182304608c
def a217 : Nat := 0x8c9192324648c
def a218 : Nat := 0x8d91b23646c8d
def a219 : Nat := 0x8e11c2384708e
def a220 : Nat := 0x8ed1da3b4768e
def a221 : Nat := 0x8ef1de3bc778e
def a222 : Nat := 0x8fd1fa3f47e8f
def a223 : Nat := 0x8ff1fe3fc7f8f
def a224 : Nat := 0x9012024048090
def a225 : Nat := 0xa0140280500a0
def a226 : Nat := 0xa0540a81502a0
def a227 : Nat := 0xa2144288510a2
def a228 : Nat := 0xa2544a89512a2
def a229 : Nat := 0xa2f45e8bd17a2
def a230 : Nat := 0xa3546a8d51aa3
def a231 : Nat := 0xa3f47e8fd1fa3
def a232 : Nat := 0xa754ea9d53aa7
def a233 : Nat := 0xa7f4fe9fd3fa7
def a234 : Nat := 0xa81502a0540a8
def a235 : Nat := 0xa8d51aa3546a8
def a236 : Nat := 0xaa1542a8550aa
def a237 : Nat := 0xaa554aa9552aa
def a238 : Nat := 0xaaf55eabd57aa
def a239 : Nat := 0xabf57eafd5fab
def a240 : Nat := 0xaed5dabb576ae
def a241 : Nat := 0xaef5debbd77ae
def a242 : Nat := 0xaff5febfd7faf
def a243 : Nat := 0xb01602c0580b0
def a244 : Nat := 0xb0560ac1582b0
def a245 : Nat := 0xb21642c8590b2
def a246 : Nat := 0xb2564ac9592b2
def a247 : Nat := 0xb2764ec9d93b2
def a248 : Nat := 0xb2f65ecbd97b2
def a249 : Nat := 0xb3766ecdd9bb3
def a250 : Nat := 0xb3f67ecfd9fb3
def a251 : Nat := 0xb776eedddbbb7
def a252 : Nat := 0xb7f6fedfdbfb7
def a253 : Nat := 0xb81702e05c0b8
def a254 : Nat := 0xb8f71ee3dc7b8
def a255 : Nat := 0xba774ee9dd3ba
def a256 : Nat := 0xbaf75eebdd7ba
def a257 : Nat := 0xbb776eedddbbb
def a258 : Nat := 0xbbf77eefddfbb
def a259 : Nat := 0xbe17c2f85f0be
def a260 : Nat := 0xbef7defbdf7be
def a261 : Nat := 0xbf17e2fc5f8bf
def a262 : Nat := 0xbf77eefddfbbf
def a263 : Nat := 0xbff7feffdffbf
def a264 : Nat := 0xc0180300600c0
def a265 : Nat := 0xc0580b01602c0
def a266 : Nat := 0xc0780f01e03c0
def a267 : Nat := 0xc0f81f03e07c0
def a268 : Nat := 0xc1182304608c1
def a269 : Nat := 0xc1f83f07e0fc1
def a270 : Nat := 0xc2184308610c2
def a271 : Nat := 0xc2584b09612c2
def a272 : Nat := 0xc2784f09e13c2
def a273 : Nat := 0xc318630c618c3
def a274 : Nat := 0xc3586b0d61ac3
def a275 : Nat := 0xc3786f0de1bc3
def a276 : Nat := 0xc4989312624c4
def a277 : Nat := 0xc618c318630c6
def a278 : Nat := 0xc718e31c638c7
def a279 : Nat := 0xc798f31e63cc7
def a280 : Nat := 0xc7d8fb1f63ec7
def a281 : Nat := 0xc7f8ff1fe3fc7
def a282 : Nat := 0xc8190320640c8
def a283 : Nat := 0xc8991322644c8
def a284 : Nat := 0xc8d91b23646c8
def a285 : Nat := 0xc8f91f23e47c8
def a286 : Nat := 0xc9f93f27e4fc9
def a287 : Nat := 0xcc198330660cc
def a288 : Nat := 0xcc999332664cc
def a289 : Nat := 0xccf99f33e67cc
def a290 : Nat := 0xcdf9bf37e6fcd
def a291 : Nat := 0xce19c338670ce
def a292 : Nat := 0xced9db3b676ce
def a293 : Nat := 0xcef9df3be77ce
def a294 : Nat := 0xcf19e33c678cf
def a295 : Nat := 0xcfd9fb3f67ecf
def a296 : Nat := 0xcff9ff3fe7fcf
def a297 : Nat := 0xd01a0340680d0
def a298 : Nat := 0xd03a0740e81d0
def a299 : Nat := 0xd0fa1f43e87d0
def a300 : Nat := 0xd13a2744e89d1
def a301 : Nat := 0xd1fa3f47e8fd1
def a302 : Nat := 0xd73ae75ceb9d7
def a303 : Nat := 0xd7faff5febfd7
def a304 : Nat := 0xd83b0760ec1d8
def a305 : Nat := 0xd9fb3f67ecfd9
def a306 : Nat := 0xdcbb9772ee5dc
def a307 : Nat := 0xdcfb9f73ee7dc
def a308 : Nat := 0xddfbbf77eefdd
def a309 : Nat := 0xdf3be77cef9df
def a310 : Nat := 0xdffbff7feffdf
def a311 : Nat := 0xe01c0380700e0
def a312 : Nat := 0xe21c4388710e2
def a313 : Nat := 0xe25c4b89712e2
def a314 : Nat := 0xe2fc5f8bf17e2
def a315 : Nat := 0xe31c638c718e3
def a316 : Nat := 0xe3fc7f8ff1fe3
def a317 : Nat := 0xe7dcfb9f73ee7
def a318 : Nat := 0xe7fcff9ff3fe7
def a319 : Nat := 0xe81d03a0740e8
def a320 : Nat := 0xe8dd1ba3746e8
def a321 : Nat := 0xeafd5fabf57ea
def a322 : Nat := 0xebfd7faff5feb
def a323 : Nat := 0xee1dc3b8770ee
def a324 : Nat := 0xeefddfbbf77ee
def a325 : Nat := 0xef1de3bc778ef
def a326 : Nat := 0xefddfbbf77eef
def a327 : Nat := 0xeffdffbff7fef
def a328 : Nat := 0xf01e03c0780f0
def a329 : Nat := 0xf03e07c0f81f0
def a330 : Nat := 0xf0fe1fc3f87f0
def a331 : Nat := 0xf1fe3fc7f8ff1
def a332 : Nat := 0xf27e4fc9f93f2
def a333 : Nat := 0xf2fe5fcbf97f2
def a334 : Nat := 0xf31e63cc798f3
def a335 : Nat := 0xf37e6fcdf9bf3
def a336 : Nat := 0xf3fe7fcff9ff3
def a337 : Nat := 0xf61ec3d87b0f6
def a338 : Nat := 0xf6fedfdbfb7f6
def a339 : Nat := 0xf73ee7dcfb9f7
def a340 : Nat := 0xf77eefddfbbf7
def a341 : Nat := 0xf7feffdffbff7
def a342 : Nat := 0xf81f03e07c0f8
def a343 : Nat := 0xf8ff1fe3fc7f8
def a344 : Nat := 0xfa7f4fe9fd3fa
def a345 : Nat := 0xfaff5febfd7fa
def a346 : Nat := 0xfb7f6fedfdbfb
def a347 : Nat := 0xfbff7feffdffb
def a348 : Nat := 0xfcbf97f2fe5fc
def a349 : Nat := 0xfcff9ff3fe7fc
def a350 : Nat := 0xfdffbff7feffd
def a351 : Nat := 0xfe1fc3f87f0fe
def a352 : Nat := 0xfeffdffbff7fe
def a353 : Nat := 0xff1fe3fc7f8ff
def a354 : Nat := 0xff7feffdffbff
def a355 : Nat := 0xffbff7feffdff
def a356 : Nat := 0xfffffffffffff
def a357 : Nat := 0x20040080000000
def a358 : Nat := 0x20040080100200
def a359 : Nat := 0x20040083ff8000
def a360 : Nat := 0x40080100000000
def a361 : Nat := 0x4008010000000f
def a362 : Nat := 0x40080100007fff
def a363 : Nat := 0x40080100200400
def a364 : Nat := 0x40080103ffffff
def a365 : Nat := 0x600c0180000000
def a366 : Nat := 0x600c0180300600
def a367 : Nat := 0x600c0183ff8000
def a368 : Nat := 0x600c0183ffffff
def a369 : Nat := 0x7ff00000000000
def a370 : Nat := 0x7ff000000007ff
def a371 : Nat := 0x7ff000003fffff
def a372 : Nat := 0x7ffffe00000000
def a373 : Nat := 0x7ffffe000007ff
def a374 : Nat := 0x7ffffe003fffff
def a375 : Nat := 0x7fffffffc007ff
def a376 : Nat := 0x7fffffffffffff
def a377 : Nat := 0x80100200000000
def a378 : Nat := 0x8010020000000f
def a379 : Nat := 0x80100200007ff0
def a380 : Nat := 0x80100200007fff
def a381 : Nat := 0x80100200400801
def a382 : Nat := 0x80100203ffffff
def a383 : Nat := 0xa0140280000000
def a384 : Nat := 0xa0140280500a01
def a385 : Nat := 0xa0140283fffff0
def a386 : Nat := 0xa0140283ffffff
def a387 : Nat := 0xc0180300000000
def a388 : Nat := 0xc0180300007ff0
def a389 : Nat := 0xc0180300600c01
def a390 : Nat := 0xc0180303ffffff
def a391 : Nat := 0xe01c0380000000
def a392 : Nat := 0xe01c0380700e01
def a393 : Nat := 0xe01c0383ffffff
def a394 : Nat := 0x100200400000000
def a395 : Nat := 0x100200400007fff
def a396 : Nat := 0x100200400801002
def a397 : Nat := 0x100200403ffffff
def a398 : Nat := 0x120240480901202
def a399 : Nat := 0x140280500000000
def a400 : Nat := 0x140280500007fff
def a401 : Nat := 0x180300600000000
def a402 : Nat := 0x18030060000000f
def a403 : Nat := 0x180300600007ff0
def a404 : Nat := 0x180300600007fff
def a405 : Nat := 0x180300600c01803
def a406 : Nat := 0x180300603ffffff
def a407 : Nat := 0x1a0340680d01a03
def a408 : Nat := 0x1c0380700000000
def a409 : Nat := 0x1c0380700e01c03
def a410 : Nat := 0x1e03c0780000000
def a411 : Nat := 0x1e03c0780f01e03
def a412 : Nat := 0x1ffc00000000000
def a413 : Nat := 0x1ffc00000001ffc
def a414 : Nat := 0x1ffc00000ffe000
def a415 : Nat := 0x1ffc00000fffffc
def a416 : Nat := 0x1ffc00000ffffff
def a417 : Nat := 0x1ffc007ff000000
def a418 : Nat := 0x1ffc007ff001ffc
def a419 : Nat := 0x1ffc007ffffe000
def a420 : Nat := 0x1ffc007fffffffc
def a421 : Nat := 0x1fffff800000000
def a422 : Nat := 0x1fffff800000003
def a423 : Nat := 0x1fffff800001ffc
def a424 : Nat := 0x1fffff800001fff
def a425 : Nat := 0x1fffff800ffe000
def a426 : Nat := 0x1fffff800ffe003
def a427 : Nat := 0x1fffff800ffffff
def a428 : Nat := 0x1ffffffff000000
def a429 : Nat := 0x1ffffffff000003
def a430 : Nat := 0x1ffffffff001ffc
def a431 : Nat := 0x1ffffffff001fff
def a432 : Nat := 0x1ffffffffffe000
def a433 : Nat := 0x1ffffffffffe003
def a434 : Nat := 0x1fffffffffffffc
def a435 : Nat := 0x1ffffffffffffff
def a436 : Nat := 0x200400800000000
def a437 : Nat := 0x20040080000000f
def a438 : Nat := 0x200400800007ff0
def a439 : Nat := 0x200400800007fff
def a440 : Nat := 0x200400801002004
def a441 : Nat := 0x200400803ff8000
def a442 : Nat := 0x200400803ff800f
def a443 : Nat := 0x200400803fffff0
def a444 : Nat := 0x200400803ffffff
def a445 : Nat := 0x22044088000000f
def a446 : Nat := 0x220440881102204
def a447 : Nat := 0x220440883ff8000
def a448 : Nat := 0x220440883ff800f
def a449 : Nat := 0x220440883fffff0
def a450 : Nat := 0x240480900000000
def a451 : Nat := 0x24048090000000f
def a452 : Nat := 0x240480900007fff
def a453 : Nat := 0x240480903ff8000
def a454 : Nat := 0x240480903ff800f
def a455 : Nat := 0x240480903fffff0
def a456 : Nat := 0x2604c0983ff8000
def a457 : Nat := 0x2604c0983ff800f
def a458 : Nat := 0x2604c0983ffffff
def a459 : Nat := 0x280500a00000000
def a460 : Nat := 0x280500a0000000f
def a461 : Nat := 0x280500a00007ff0
def a462 : Nat := 0x280500a00007fff
def a463 : Nat := 0x280500a01402805
def a464 : Nat := 0x280500a03fffff0
def a465 : Nat := 0x280500a03ffffff
def a466 : Nat := 0x2a0540a81502a05
def a467 : Nat := 0x2a0540a83fffff0
def a468 : Nat := 0x2c0580b03fffff0
def a469 : Nat := 0x2c0580b03ffffff
def a470 : Nat := 0x2e05c0b83fffff0
def a471 : Nat := 0x300600c00000000
def a472 : Nat := 0x300600c00007ff0
def a473 : Nat := 0x300600c00007fff
def a474 : Nat := 0x300600c01803006
def a475 : Nat := 0x300600c03fffff0
def a476 : Nat := 0x340680d00007fff
def a477 : Nat := 0x380700e00000000
def a478 : Nat := 0x380700e0000000f
def a479 : Nat := 0x380700e01c03807
def a480 : Nat := 0x380700e03ff8000
def a481 : Nat := 0x3a0740e81d03a07
def a482 : Nat := 0x400801000007ff0
def a483 : Nat := 0x400801000007fff
def a484 : Nat := 0x400801002004008
def a485 : Nat := 0x400801003ff8000
def a486 : Nat := 0x400801003ff800f
def a487 : Nat := 0x400801003fffff0
def a488 : Nat := 0x400801003ffffff
def a489 : Nat := 0x440881102204408
def a490 : Nat := 0x440881103ff8000
def a491 : Nat := 0x440881103fffff0
def a492 : Nat := 0x4608c1183fffff0
def a493 : Nat := 0x4608c1183ffffff
def a494 : Nat := 0x480901203ffffff
def a495 : Nat := 0x4c0981302604c09
def a496 : Nat := 0x500a01400000000
def a497 : Nat := 0x500a01400007fff
def a498 : Nat := 0x500a0140280500a
def a499 : Nat := 0x500a01403ff800f
def a500 : Nat := 0x500a01403fffff0
def a501 : Nat := 0x540a81503ff8000
def a502 : Nat := 0x580b01600000000
def a503 : Nat := 0x580b01600007ff0
def a504 : Nat := 0x580b01600007fff
def a505 : Nat := 0x5c0b81702e05c0b
def a506 : Nat := 0x5c0b81703fffff0
def a507 : Nat := 0x5c0b81703ffffff
def a508 : Nat := 0x5e0bc1782f05e0b
def a509 : Nat := 0x600c0180000000f
def a510 : Nat := 0x600c01800007ff0
def a511 : Nat := 0x600c01800007fff
def a512 : Nat := 0x600c0180300600c
def a513 : Nat := 0x600c01803ff8000
def a514 : Nat := 0x600c01803ff800f
def a515 : Nat := 0x600c01803fffff0
def a516 : Nat := 0x600c01803ffffff
def a517 : Nat := 0x620c4188310620c
def a518 : Nat := 0x640c8190320640c
def a519 : Nat := 0x640c81903ff8000
def a520 : Nat := 0x660cc198330660c
def a521 : Nat := 0x660cc1983ff8000
def a522 : Nat := 0x680d01a03fffff0
def a523 : Nat := 0x6c0d81b03606c0d
def a524 : Nat := 0x700e01c00000000
def a525 : Nat := 0x700e01c00007fff
def a526 : Nat := 0x700e01c0380700e
def a527 : Nat := 0x700e01c03ff8000
def a528 : Nat := 0x740e81d03ff8000
def a529 : Nat := 0x740e81d03ff800f
def a530 : Nat := 0x780f01e00007ff0
def a531 : Nat := 0x780f01e03c0780f
def a532 : Nat := 0x780f01e03fffff0
def a533 : Nat := 0x780f01e03ffffff
def a534 : Nat := 0x7c0f81f03e07c0f
def a535 : Nat := 0x7c0f81f03fffff0
def a536 : Nat := 0x7e0fc1f83f07e0f
def a537 : Nat := 0x801002004008010
def a538 : Nat := 0x821042084108210
def a539 : Nat := 0x8610c2184308610
def a540 : Nat := 0x881102204007ff0
def a541 : Nat := 0x881102204408811
def a542 : Nat := 0x8a1142284508a11
def a543 : Nat := 0x8c1182304007ff0
def a544 : Nat := 0x8c1182304608c11
def a545 : Nat := 0x8e11c2384708e11
def a546 : Nat := 0x901202404809012
def a547 : Nat := 0x981302604007ff0
def a548 : Nat := 0x981302604c09813
def a549 : Nat := 0x9a1342684d09a13
def a550 : Nat := 0x9c1382704007ff0
def a551 : Nat := 0x9c1382704e09c13
def a552 : Nat := 0xa01402804007ff0
def a553 : Nat := 0xa01402804007fff
def a554 : Nat := 0xa0140280500a014
def a555 : Nat := 0xa2144288510a214
def a556 : Nat := 0xa81502a04007ff0
def a557 : Nat := 0xa81502a0540a815
def a558 : Nat := 0xaa1542a8550aa15
def a559 : Nat := 0xb01602c0580b016
def a560 : Nat := 0xb81702e04007ff0
def a561 : Nat := 0xb81702e05c0b817
def a562 : Nat := 0xba1742e85d0ba17
def a563 : Nat := 0xbc1782f04007ff0
def a564 : Nat := 0xc0180300600c018
def a565 : Nat := 0xd01a0340680d01a
def a566 : Nat := 0xe01c0380700e01c
def a567 : Nat := 0xe81d03a04000000
def a568 : Nat := 0xe81d03a07ffffff
def a569 : Nat := 0xec1d83b04000000
def a570 : Nat := 0xf81f03e04000000
def a571 : Nat := 0xf81f03e07ffffff
def a572 : Nat := 0x1002004008010020
def a573 : Nat := 0x100200400bff800f
def a574 : Nat := 0x1022044088110220
def a575 : Nat := 0x1042084108210420
def a576 : Nat := 0x10620c4188310620
def a577 : Nat := 0x1102204408811022
def a578 : Nat := 0x1182304608c11823
def a579 : Nat := 0x11c2384708e11c23
def a580 : Nat := 0x1202404809012024
def a581 : Nat := 0x1402805008000000
def a582 : Nat := 0x140280500a014028
def a583 : Nat := 0x144288510a214428
def a584 : Nat := 0x1502a05408000000
def a585 : Nat := 0x1502a0540a81502a
def a586 : Nat := 0x1542a8550aa1542a
def a587 : Nat := 0x1582b05608000000
def a588 : Nat := 0x1602c0580800000f
def a589 : Nat := 0x1602c0580b01602c
def a590 : Nat := 0x1602c0580bfffff0
def a591 : Nat := 0x1642c8590b21642c
def a592 : Nat := 0x1702e05c0b81702e
def a593 : Nat := 0x17c2f85f0be17c2f
def a594 : Nat := 0x17e2fc5f8bf17e2f
def a595 : Nat := 0x180300600c018030
def a596 : Nat := 0x182304608c118230
def a597 : Nat := 0x184308610c218430
def a598 : Nat := 0x18630c618c318630
def a599 : Nat := 0x18c318630c618c31
def a600 : Nat := 0x18e31c638c718e31
def a601 : Nat := 0x190320640c819032
def a602 : Nat := 0x198330660cc19833
def a603 : Nat := 0x19c338670ce19c33
def a604 : Nat := 0x19e33c678cf19e33
def a605 : Nat := 0x1a0340680d01a034
def a606 : Nat := 0x1c0380700e01c038
def a607 : Nat := 0x1c4388710e21c438
def a608 : Nat := 0x1c638c718e31c638
def a609 : Nat := 0x1d03a0740e81d03a
def a610 : Nat := 0x1dc3b8770ee1dc3b
def a611 : Nat := 0x1de3bc778ef1de3b
def a612 : Nat := 0x1e03c0780c007ff0
def a613 : Nat := 0x1e03c0780f01e03c
def a614 : Nat := 0x1e63cc798f31e63c
def a615 : Nat := 0x1ec3d87b0f61ec3d
def a616 : Nat := 0x1f03e07c0f81f03e
def a617 : Nat := 0x1fc3f87f0fe1fc3f
def a618 : Nat := 0x1fe3fc7f8ff1fe3f
def a619 : Nat := 0x2004008010000000
def a620 : Nat := 0x2004008013ff8000
def a621 : Nat := 0x2004008013ff800f
def a622 : Nat := 0x2024048090000000
def a623 : Nat := 0x2024048090120240
def a624 : Nat := 0x2024048093ff8000
def a625 : Nat := 0x2024048093ffffff
def a626 : Nat := 0x2044088110000000
def a627 : Nat := 0x2044088113ff8000
def a628 : Nat := 0x2044088113ffffff
def a629 : Nat := 0x20640c8190000000
def a630 : Nat := 0x20640c8193ff8000
def a631 : Nat := 0x20640c8193ffffff
def a632 : Nat := 0x2084108213ff8000
def a633 : Nat := 0x20a4148290000000
def a634 : Nat := 0x20a4148293ff8000
def a635 : Nat := 0x20e41c8390000000
def a636 : Nat := 0x2144288513ff8000
def a637 : Nat := 0x21e43c8793ff8000
def a638 : Nat := 0x2204408811022044
def a639 : Nat := 0x2204408813ff8000
def a640 : Nat := 0x2204408813ff800f
def a641 : Nat := 0x2204408813fffff0
def a642 : Nat := 0x2224448891122244
def a643 : Nat := 0x2224448893ff8000
def a644 : Nat := 0x2224448893ff800f
def a645 : Nat := 0x2244488913ff8000
def a646 : Nat := 0x2244488913ff800f
def a647 : Nat := 0x2244488913fffff0
def a648 : Nat := 0x2244488913ffffff
def a649 : Nat := 0x22644c8993ff8000
def a650 : Nat := 0x22e45c8b91722e45
def a651 : Nat := 0x2304608c11823046
def a652 : Nat := 0x2324648c91923246
def a653 : Nat := 0x2444889113ffffff
def a654 : Nat := 0x24648c9193ff800f
def a655 : Nat := 0x24648c9193fffff0
def a656 : Nat := 0x2604c0981302604c
def a657 : Nat := 0x2624c4989312624c
def a658 : Nat := 0x2624c49893ff800f
def a659 : Nat := 0x2644c89913ff8000
def a660 : Nat := 0x2664cc9993ffffff
def a661 : Nat := 0x26e4dc9b93726e4d
def a662 : Nat := 0x2704e09c1382704e
def a663 : Nat := 0x2724e49c9392724e
def a664 : Nat := 0x27e4fc9f93f27e4f
def a665 : Nat := 0x280500a014028050
def a666 : Nat := 0x282504a094128250
def a667 : Nat := 0x288510a217ffffff
def a668 : Nat := 0x28c518a314000000
def a669 : Nat := 0x28e51ca394007ff0
def a670 : Nat := 0x28e51ca397fffff0
def a671 : Nat := 0x29e53ca794007ff0
def a672 : Nat := 0x2a0540a81502a054
def a673 : Nat := 0x2a0540a817fffff0
def a674 : Nat := 0x2a0540a817ffffff
def a675 : Nat := 0x2a2544a89512a254
def a676 : Nat := 0x2a2544a897fffff0
def a677 : Nat := 0x2a4548a917fffff0
def a678 : Nat := 0x2a4548a917ffffff
def a679 : Nat := 0x2a654ca997fffff0
def a680 : Nat := 0x2a8550aa17fffff0
def a681 : Nat := 0x2a8550aa17ffffff
def a682 : Nat := 0x2aa554aa97fffff0
def a683 : Nat := 0x2ac558ab17fffff0
def a684 : Nat := 0x2ac558ab17ffffff
def a685 : Nat := 0x2ae55cab9572ae55
def a686 : Nat := 0x2be57caf94007ff0
def a687 : Nat := 0x2e05c0b81702e05c
def a688 : Nat := 0x2e25c4b89712e25c
def a689 : Nat := 0x2ee5dcbb94000000
def a690 : Nat := 0x2ee5dcbb9772ee5d
def a691 : Nat := 0x2f05e0bc1782f05e
def a692 : Nat := 0x2fe5fcbf94000000
def a693 : Nat := 0x2fe5fcbf94007fff
def a694 : Nat := 0x2fe5fcbf97f2fe5f
def a695 : Nat := 0x344688d11bff800f
def a696 : Nat := 0x3546a8d51bff8000
def a697 : Nat := 0x3646c8d91bff8000
def a698 : Nat := 0x3646c8d91bff800f
def a699 : Nat := 0x3746e8dd1bff8000
def a700 : Nat := 0x3746e8dd1bff800f
def a701 : Nat := 0x380700e01c000000
def a702 : Nat := 0x384708e11c000000
def a703 : Nat := 0x38670ce19fff8000
def a704 : Nat := 0x388710e21c007ff0
def a705 : Nat := 0x38e71ce39ffffff0
def a706 : Nat := 0x398730e61c000000
def a707 : Nat := 0x398730e61c007ff0
def a708 : Nat := 0x39c738e71c007ff0
def a709 : Nat := 0x39e73ce79fff8000
def a710 : Nat := 0x39e73ce79ffffff0
def a711 : Nat := 0x3a0740e81c000000
def a712 : Nat := 0x3a0740e81d03a074
def a713 : Nat := 0x3a2744e89d13a274
def a714 : Nat := 0x3ae75ceb9d73ae75
def a715 : Nat := 0x3b0760ec1d83b076
def a716 : Nat := 0x3b8770ee1c000000
def a717 : Nat := 0x3b8770ee1c007ff0
def a718 : Nat := 0x3bc778ef1c000000
def a719 : Nat := 0x3be77cef9df3be77
def a720 : Nat := 0x3be77cef9fff8000
def a721 : Nat := 0x3be77cef9ffffff0
def a722 : Nat := 0x3c4788f11ffffff0
def a723 : Nat := 0x3c4788f11fffffff
def a724 : Nat := 0x3dc7b8f71ffffff0
def a725 : Nat := 0x3e07c0f81f03e07c
def a726 : Nat := 0x3e07c0f81fffffff
def a727 : Nat := 0x3e47c8f91ffffff0
def a728 : Nat := 0x3e47c8f91fffffff
def a729 : Nat := 0x3e67ccf99fffffff
def a730 : Nat := 0x3e87d0fa1fffffff
def a731 : Nat := 0x3ee7dcfb9f73ee7d
def a732 : Nat := 0x3ee7dcfb9fffffff
def a733 : Nat := 0x3f87f0fe1ffffff0
def a734 : Nat := 0x3f87f0fe1fffffff
def a735 : Nat := 0x3fc7f8ff1ffffff0
def a736 : Nat := 0x3fc7f8ff1fffffff
def a737 : Nat := 0x3fe7fcff9fffffff
def a738 : Nat := 0x4008010020000000
def a739 : Nat := 0x400801002000000f
def a740 : Nat := 0x4008010020007fff
def a741 : Nat := 0x4008010020040080
def a742 : Nat := 0x4008010023ff800f
def a743 : Nat := 0x4008010023ffffff
def a744 : Nat := 0x40280500a0000000
def a745 : Nat := 0x40280500a000000f
def a746 : Nat := 0x40280500a0007fff
def a747 : Nat := 0x40280500a3ffffff
def a748 : Nat := 0x404809012000000f
def a749 : Nat := 0x4048090120007fff
def a750 : Nat := 0x4048090120240480
def a751 : Nat := 0x4048090123ffffff
def a752 : Nat := 0x40680d01a0000000
def a753 : Nat := 0x40680d01a0340680
def a754 : Nat := 0x4088110220000000
def a755 : Nat := 0x408811022000000f
def a756 : Nat := 0x4088110223ff800f
def a757 : Nat := 0x4088110223ffffff
def a758 : Nat := 0x40a81502a0000000
def a759 : Nat := 0x40e81d03a0000000
def a760 : Nat := 0x40e81d03a0740e81
def a761 : Nat := 0x40e81d03a3ffffff
def a762 : Nat := 0x418831062000000f
def a763 : Nat := 0x4188310623ffffff
def a764 : Nat := 0x4208410820000000
def a765 : Nat := 0x420841082000000f
def a766 : Nat := 0x4208410820007fff
def a767 : Nat := 0x4208410823ff800f
def a768 : Nat := 0x4208410823ffffff
def a769 : Nat := 0x42284508a0000000
def a770 : Nat := 0x42284508a3ff800f
def a771 : Nat := 0x42684d09a3ff800f
def a772 : Nat := 0x4288510a20007fff
def a773 : Nat := 0x42a8550aa3ffffff
def a774 : Nat := 0x42e85d0ba3ffffff
def a775 : Nat := 0x4408811023ffffff
def a776 : Nat := 0x4448891122244488
def a777 : Nat := 0x44688d11a2344688
def a778 : Nat := 0x44e89d13a2744e89
def a779 : Nat := 0x4548a91522a4548a
def a780 : Nat := 0x4608c11823ffffff
def a781 : Nat := 0x4648c9192324648c
def a782 : Nat := 0x4809012024000000
def a783 : Nat := 0x4889112224000000
def a784 : Nat := 0x48c9192324007ff0
def a785 : Nat := 0x4989312624007ff0
def a786 : Nat := 0x49c9392724007ff0
def a787 : Nat := 0x4a09412824007fff
def a788 : Nat := 0x4a89512a24007fff
def a789 : Nat := 0x4b89712e24007fff
def a790 : Nat := 0x4e89d13a27ffffff
def a791 : Nat := 0x500a0140280500a0
def a792 : Nat := 0x504a0941282504a0
def a793 : Nat := 0x506a0d41a83506a0
def a794 : Nat := 0x50ca194328650ca1
def a795 : Nat := 0x540a81502a0540a8
def a796 : Nat := 0x544a89512a2544a8
def a797 : Nat := 0x546a8d51aa3546a8
def a798 : Nat := 0x54ea9d53aa754ea9
def a799 : Nat := 0x554aa9552aa554aa
def a800 : Nat := 0x560ac1582b0560ac
def a801 : Nat := 0x564ac9592b2564ac
def a802 : Nat := 0x580b01602c0580b0
def a803 : Nat := 0x584b09612c2584b0
def a804 : Nat := 0x586b0d61ac3586b0
def a805 : Nat := 0x5c4b89712e25c4b8
def a806 : Nat := 0x602c0580b3ff8000
def a807 : Nat := 0x602c0580b3ff800f
def a808 : Nat := 0x602c0580b3ffffff
def a809 : Nat := 0x606c0d81b0000000
def a810 : Nat := 0x606c0d81b03606c0
def a811 : Nat := 0x606c0d81b3ff8000
def a812 : Nat := 0x606c0d81b3ff800f
def a813 : Nat := 0x606c0d81b3ffffff
def a814 : Nat := 0x60ac1582b3ffffff
def a815 : Nat := 0x622c4588b3ff800f
def a816 : Nat := 0x626c4d89b3ff800f
def a817 : Nat := 0x646c8d91b3ffffff
def a818 : Nat := 0x666ccd99b33666cc
def a819 : Nat := 0x686d0da1b4000000
def a820 : Nat := 0x686d0da1b7ffffff
def a821 : Nat := 0x68ad15a2b4000000
def a822 : Nat := 0x68ad15a2b7ffffff
def a823 : Nat := 0x68ed1da3b4000000
def a824 : Nat := 0x69ed3da7b4007ff0
def a825 : Nat := 0x69ed3da7b7ffffff
def a826 : Nat := 0x6a2d45a8b7ffffff
def a827 : Nat := 0x6a6d4da9b7ffffff
def a828 : Nat := 0x6aad55aab7ffffff
def a829 : Nat := 0x6aed5dabb7ffffff
def a830 : Nat := 0x706e0dc1b83706e0
def a831 : Nat := 0x764ec9d93b2764ec
def a832 : Nat := 0x766ecdd9bb3766ec
def a833 : Nat := 0x76eedddbbb776eed
def a834 : Nat := 0x774ee9dd3ba774ee
def a835 : Nat := 0x776eedddbbb776ee
def a836 : Nat := 0x77eefddfbbf77eef
def a837 : Nat := 0x780f01e03c00000f
def a838 : Nat := 0x780f01e03c0780f0
def a839 : Nat := 0x784f09e13c2784f0
def a840 : Nat := 0x786f0de1bc00000f
def a841 : Nat := 0x786f0de1bc3786f0
def a842 : Nat := 0x786f0de1bfff800f
def a843 : Nat := 0x788f11e23c00000f
def a844 : Nat := 0x78cf19e33c00000f
def a845 : Nat := 0x78ef1de3bfff800f
def a846 : Nat := 0x798f31e63c00000f
def a847 : Nat := 0x798f31e63c007fff
def a848 : Nat := 0x79cf39e73c00000f
def a849 : Nat := 0x79cf39e73c007fff
def a850 : Nat := 0x79ef3de7bc00000f
def a851 : Nat := 0x79ef3de7bfff800f
def a852 : Nat := 0x7a0f41e83c00000f
def a853 : Nat := 0x7a6f4de9bfff800f
def a854 : Nat := 0x7b8f71ee3c000000
def a855 : Nat := 0x7b8f71ee3c007fff
def a856 : Nat := 0x7e0fc1f83c000000
def a857 : Nat := 0x7e4fc9f93c000000
def a858 : Nat := 0x7e4fc9f93f27e4fc
def a859 : Nat := 0x7e6fcdf9bc000000
def a860 : Nat := 0x7e6fcdf9bf37e6fc
def a861 : Nat := 0x7e6fcdf9bfffffff
def a862 : Nat := 0x7e8fd1fa3fffffff
def a863 : Nat := 0x7ecfd9fb3fffffff
def a864 : Nat := 0x7eefddfbbc000000
def a865 : Nat := 0x7eefddfbbf77eefd
def a866 : Nat := 0x7eefddfbbfffffff
def a867 : Nat := 0x7f4fe9fd3fa7f4fe
def a868 : Nat := 0x7f6fedfdbfb7f6fe
def a869 : Nat := 0x7f8ff1fe3c000000
def a870 : Nat := 0x7f8ff1fe3fff800f
def a871 : Nat := 0x7f8ff1fe3fffffff
def a872 : Nat := 0x7feffdffbc000000
def a873 : Nat := 0x7feffdffbc00000f
def a874 : Nat := 0x7feffdffbff7feff
def a875 : Nat := 0x7feffdffbfffffff
def a876 : Nat := 0x8010020040000000
def a877 : Nat := 0x8010020040080100
def a878 : Nat := 0x8010020043fffff0
def a879 : Nat := 0x8010020043ffffff
def a880 : Nat := 0x80300600c0000000
def a881 : Nat := 0x80300600c000000f
def a882 : Nat := 0x80300600c3ffffff
def a883 : Nat := 0x80700e01c0000000
def a884 : Nat := 0x80700e01c3ffffff
def a885 : Nat := 0x8090120240480901
def a886 : Nat := 0x80b01602c0580b01
def a887 : Nat := 0x80f01e03c0780f01
def a888 : Nat := 0x8110220440000000
def a889 : Nat := 0x8110220440881102
def a890 : Nat := 0x81302604c0000000
def a891 : Nat := 0x81702e05c0000000
def a892 : Nat := 0x8190320640000000
def a893 : Nat := 0x8190320640c81903
def a894 : Nat := 0x81b03606c0d81b03
def a895 : Nat := 0x81b03606c3ffffff
def a896 : Nat := 0x81d03a0740e81d03
def a897 : Nat := 0x81f03e07c0000000
def a898 : Nat := 0x81f03e07c0f81f03
def a899 : Nat := 0x8210420841082104
def a900 : Nat := 0x82304608c0007fff
def a901 : Nat := 0x82704e09c0007fff
def a902 : Nat := 0x8290520a41482905
def a903 : Nat := 0x82b0560ac1582b05
def a904 : Nat := 0x8390720e41c83907
def a905 : Nat := 0x8410821040000000
def a906 : Nat := 0x84708e11c3fffff0
def a907 : Nat := 0x8510a21440000000
def a908 : Nat := 0x8510a2144288510a
def a909 : Nat := 0x8550aa1540000000
def a910 : Nat := 0x8590b21640000000
def a911 : Nat := 0x8590b21640007ff0
def a912 : Nat := 0x85f0be17c3fffff0
def a913 : Nat := 0x8610c21840007ff0
def a914 : Nat := 0x8610c21843ff800f
def a915 : Nat := 0x8630c618c3ff8000
def a916 : Nat := 0x8670ce19c3ff8000
def a917 : Nat := 0x8670ce19c3fffff0
def a918 : Nat := 0x8710e21c40007fff
def a919 : Nat := 0x8710e21c43ffffff
def a920 : Nat := 0x8770ee1dc3ff8000
def a921 : Nat := 0x8790f21e43c8790f
def a922 : Nat := 0x87b0f61ec3fffff0
def a923 : Nat := 0x87f0fe1fc3fffff0
def a924 : Nat := 0x8811022044088110
def a925 : Nat := 0x8891122244488911
def a926 : Nat := 0x88b11622c4588b11
def a927 : Nat := 0x8911222444889112
def a928 : Nat := 0x8991322644c89913
def a929 : Nat := 0x89b13626c4d89b13
def a930 : Nat := 0x9012024048000000
def a931 : Nat := 0x9112224448000000
def a932 : Nat := 0x9112224448891122
def a933 : Nat := 0x91522a4548000000
def a934 : Nat := 0x9192324648000000
def a935 : Nat := 0x9192324648c91923
def a936 : Nat := 0x91b23646c8d91b23
def a937 : Nat := 0x9412825048000000
def a938 : Nat := 0x94328650c8000000
def a939 : Nat := 0x9512a25448000000
def a940 : Nat := 0x9552aa5548000000
def a941 : Nat := 0x9592b25648000000
def a942 : Nat := 0x9612c25848000000
def a943 : Nat := 0x9612c25848007fff
def a944 : Nat := 0x9712e25c48000000
def a945 : Nat := 0x9712e25c4bffffff
def a946 : Nat := 0x989312624c498931
def a947 : Nat := 0x98f31e63cc798f31
def a948 : Nat := 0x991322644c899132
def a949 : Nat := 0x999332664cc99933
def a950 : Nat := 0x9d93b2764c000000
def a951 : Nat := 0x9d93b2764c007ff0
def a952 : Nat := 0x9dd3ba774c000000
def a953 : Nat := 0x9dd3ba774c007ff0
def a954 : Nat := 0x9e13c2784c007ff0
def a955 : Nat := 0x9f93f27e4c000000
def a956 : Nat := 0x9f93f27e4c007ff0
def a957 : Nat := 0x9f93f27e4fffffff
def a958 : Nat := 0x9fd3fa7f4c000000
def a959 : Nat := 0x9fd3fa7f4c007ff0
def a960 : Nat := 0x9fd3fa7f4c007fff
def a961 : Nat := 0x9fd3fa7f4fffffff
def a962 : Nat := 0xa0740e81d3ff800f
def a963 : Nat := 0xa1b43686d0da1b43
def a964 : Nat := 0xa2144288510a2144
def a965 : Nat := 0xa2b4568ad15a2b45
def a966 : Nat := 0xa314628c518a3146
def a967 : Nat := 0xa394728e51ca3947
def a968 : Nat := 0xa3b4768ed1da3b47
def a969 : Nat := 0xa794f29e53ca794f
def a970 : Nat := 0xa7b4f69ed3da7b4f
def a971 : Nat := 0xa7f4fe9fd3fa7f4f
def a972 : Nat := 0xa81502a0540a8150
def a973 : Nat := 0xa89512a2544a8951
def a974 : Nat := 0xa8b516a2d45a8b51
def a975 : Nat := 0xa91522a4548a9152
def a976 : Nat := 0xa99532a654ca9953
def a977 : Nat := 0xa9b536a6d4da9b53
def a978 : Nat := 0xaa1542a8550aa154
def a979 : Nat := 0xaa9552aa554aa955
def a980 : Nat := 0xaab556aad55aab55
def a981 : Nat := 0xab1562ac558ab156
def a982 : Nat := 0xabb576aed5dabb57
def a983 : Nat := 0xaf95f2be57caf95f
def a984 : Nat := 0xaff5febfd7faff5f
def a985 : Nat := 0xb0760ec1d8000000
def a986 : Nat := 0xb1762ec5d8000000
def a987 : Nat := 0xb4768ed1dbff8000
def a988 : Nat := 0xb576aed5dbff8000
def a989 : Nat := 0xb676ced9dbff8000
def a990 : Nat := 0xb9f73ee7dc000000
def a991 : Nat := 0xbb9772ee5dcbb977
def a992 : Nat := 0xbc778ef1dffffff0
def a993 : Nat := 0xbd17a2f45c000000
def a994 : Nat := 0xbd57aaf55c000000
def a995 : Nat := 0xbd77aef5dfff8000
def a996 : Nat := 0xbd97b2f65c000000
def a997 : Nat := 0xbd97b2f65c007ff0
def a998 : Nat := 0xbdd7baf75c000000
def a999 : Nat := 0xbdd7baf75c007ff0
def a1000 : Nat := 0xbdf7bef7dc000000
def a1001 : Nat := 0xbdf7bef7dc007ff0
def a1002 : Nat := 0xbdf7bef7dfff8000
def a1003 : Nat := 0xbdf7bef7dffffff0
def a1004 : Nat := 0xbe77cef9dffffff0
def a1005 : Nat := 0xbf17e2fc5fffffff
def a1006 : Nat := 0xbf57eafd5c000000
def a1007 : Nat := 0xbf57eafd5fffffff
def a1008 : Nat := 0xbf77eefddfff8000
def a1009 : Nat := 0xbf77eefddfffffff
def a1010 : Nat := 0xbf97f2fe5c000000
def a1011 : Nat := 0xbf97f2fe5fcbf97f
def a1012 : Nat := 0xbf97f2fe5fffffff
def a1013 : Nat := 0xbfb7f6fedffffff0
def a1014 : Nat := 0xbfd7faff5c000000
def a1015 : Nat := 0xbfd7faff5c007ff0
def a1016 : Nat := 0xbfd7faff5fffffff
def a1017 : Nat := 0xbff7feffdc000000
def a1018 : Nat := 0xbff7feffdc007ff0
def a1019 : Nat := 0xbff7feffdc007fff
def a1020 : Nat := 0xbff7feffdffbff7f
def a1021 : Nat := 0xbff7feffdfff8000
def a1022 : Nat := 0xbff7feffdfff800f
def a1023 : Nat := 0xbff7feffdffffff0
def a1024 : Nat := 0xbff7feffdfffffff
def a1025 : Nat := 0xc018030060000000
def a1026 : Nat := 0xc018030063ff800f
def a1027 : Nat := 0xc0380700e0000000
def a1028 : Nat := 0xc0380700e000000f
def a1029 : Nat := 0xc0380700e0007fff
def a1030 : Nat := 0xc0380700e3ffffff
def a1031 : Nat := 0xc0780f01e0000000
def a1032 : Nat := 0xc0780f01e0007fff
def a1033 : Nat := 0xc1782f05e0000000
def a1034 : Nat := 0xc198330660000000
def a1035 : Nat := 0xc1d83b0760ec1d83
def a1036 : Nat := 0xc1f83f07e0000000
def a1037 : Nat := 0xc218430860000000
def a1038 : Nat := 0xc2384708e0000000
def a1039 : Nat := 0xc41883106000000f
def a1040 : Nat := 0xc5d8bb1762ec5d8b
def a1041 : Nat := 0xc5f8bf17e2fc5f8b
def a1042 : Nat := 0xc5f8bf17e3ffffff
def a1043 : Nat := 0xc618c3186000000f
def a1044 : Nat := 0xc618c31860007fff
def a1045 : Nat := 0xc638c718e3ff800f
def a1046 : Nat := 0xc638c718e3ffffff
def a1047 : Nat := 0xc678cf19e3ff800f
def a1048 : Nat := 0xc718e31c6000000f
def a1049 : Nat := 0xc778ef1de3ff800f
def a1050 : Nat := 0xc798f31e60007fff
def a1051 : Nat := 0xc7f8ff1fe3ffffff
def a1052 : Nat := 0xc8b91722e4007ff0
def a1053 : Nat := 0xc9b93726e4007ff0
def a1054 : Nat := 0xc9f93f27e4007ff0
def a1055 : Nat := 0xcab9572ae4007fff
def a1056 : Nat := 0xcbb9772ee4007ff0
def a1057 : Nat := 0xcbb9772ee4007fff
def a1058 : Nat := 0xcbf97f2fe4007ff0
def a1059 : Nat := 0xceb9d73ae7ffffff
def a1060 : Nat := 0xcef9df3be7fffff0
def a1061 : Nat := 0xcfb9f73ee7fffff0
def a1062 : Nat := 0xcfb9f73ee7ffffff
def a1063 : Nat := 0xd01a03406bff8000
def a1064 : Nat := 0xd03a0740e8000000
def a1065 : Nat := 0xd11a2344688d11a2
def a1066 : Nat := 0xd11a23446bffffff
def a1067 : Nat := 0xd13a2744e8000000
def a1068 : Nat := 0xd1da3b4768ed1da3
def a1069 : Nat := 0xd1fa3f47e8fd1fa3
def a1070 : Nat := 0xd41a835068000000
def a1071 : Nat := 0xd41a83506bff800f
def a1072 : Nat := 0xd51aa3546800000f
def a1073 : Nat := 0xd51aa3546a8d51aa
def a1074 : Nat := 0xd53aa754e8000000
def a1075 : Nat := 0xd5dabb576aed5dab
def a1076 : Nat := 0xd61ac3586800000f
def a1077 : Nat := 0xd81b03606c000000
def a1078 : Nat := 0xd8fb1f63ec7d8fb1
def a1079 : Nat := 0xd91b23646c8d91b2
def a1080 : Nat := 0xd99b33666c000000
def a1081 : Nat := 0xd9db3b676ced9db3
def a1082 : Nat := 0xd9fb3f67ecfd9fb3
def a1083 : Nat := 0xdc1b83706c007fff
def a1084 : Nat := 0xdcfb9f73ee7dcfb9
def a1085 : Nat := 0xdd1ba3746e8dd1ba
def a1086 : Nat := 0xdd9bb3766c000000
def a1087 : Nat := 0xdd9bb3766c007ff0
def a1088 : Nat := 0xdd9bb3766c007fff
def a1089 : Nat := 0xddbbb776ec000000
def a1090 : Nat := 0xddbbb776ec007ff0
def a1091 : Nat := 0xddbbb776ec007fff
def a1092 : Nat := 0xdddbbb776c007ff0
def a1093 : Nat := 0xddfbbf77ec000000
def a1094 : Nat := 0xddfbbf77ec007ff0
def a1095 : Nat := 0xddfbbf77eefddfbb
def a1096 : Nat := 0xde1bc3786c007fff
def a1097 : Nat := 0xdf9bf37e6c000000
def a1098 : Nat := 0xdf9bf37e6c007fff
def a1099 : Nat := 0xdf9bf37e6fffffff
def a1100 : Nat := 0xdfbbf77eec000000
def a1101 : Nat := 0xdfbbf77eec007fff
def a1102 : Nat := 0xdfbbf77eefff8000
def a1103 : Nat := 0xdfbbf77eeffffff0
def a1104 : Nat := 0xdfdbfb7f6c007fff
def a1105 : Nat := 0xdfdbfb7f6ffffff0
def a1106 : Nat := 0xdfdbfb7f6fffffff
def a1107 : Nat := 0xdffbff7fec000000
def a1108 : Nat := 0xdffbff7fec007fff
def a1109 : Nat := 0xdffbff7feffffff0
def a1110 : Nat := 0xdffbff7fefffffff
def a1111 : Nat := 0xe01c0380700e01c0
def a1112 : Nat := 0xe03c0780f01e03c0
def a1113 : Nat := 0xe03c0780f3ff8000
def a1114 : Nat := 0xe03c0780f3ffffff
def a1115 : Nat := 0xe07c0f81f3ff8000
def a1116 : Nat := 0xe07c0f81f3ff800f
def a1117 : Nat := 0xe0fc1f83f07e0fc1
def a1118 : Nat := 0xe11c2384708e11c2
def a1119 : Nat := 0xe19c338670ce19c3
def a1120 : Nat := 0xe1bc3786f0de1bc3
def a1121 : Nat := 0xe1fc3f87f0fe1fc3
def a1122 : Nat := 0xe21c4388710e21c4
def a1123 : Nat := 0xe23c4788f11e23c4
def a1124 : Nat := 0xe2fc5f8bf17e2fc5
def a1125 : Nat := 0xe33c678cf19e33c6
def a1126 : Nat := 0xe39c738e71ce39c7
def a1127 : Nat := 0xe3bc778ef1de3bc7
def a1128 : Nat := 0xe3fc7f8ff1fe3fc7
def a1129 : Nat := 0xe61cc398730e61cc
def a1130 : Nat := 0xe63cc798f31e63cc
def a1131 : Nat := 0xe63cc798f3ff800f
def a1132 : Nat := 0xe6fcdf9bf37e6fcd
def a1133 : Nat := 0xe71ce39c738e71ce
def a1134 : Nat := 0xe73ce79cf39e73ce
def a1135 : Nat := 0xe79cf39e73ce79cf
def a1136 : Nat := 0xe7bcf79ef3de7bcf
def a1137 : Nat := 0xe7dcfb9f73ee7dcf
def a1138 : Nat := 0xe7fcff9ff3fe7fcf
def a1139 : Nat := 0xe81d03a0740e81d0
def a1140 : Nat := 0xe83d07a0f41e83d0
def a1141 : Nat := 0xe8fd1fa3f47e8fd1
def a1142 : Nat := 0xe9bd37a6f4de9bd3
def a1143 : Nat := 0xe9fd3fa7f4007ff0
def a1144 : Nat := 0xe9fd3fa7f4fe9fd3
def a1145 : Nat := 0xeafd5fabf57eafd5
def a1146 : Nat := 0xebfd7faff400000f
def a1147 : Nat := 0xebfd7faff5febfd7
def a1148 : Nat := 0xee1dc3b8770ee1dc
def a1149 : Nat := 0xee3dc7b8f71ee3dc
def a1150 : Nat := 0xeefddfbbf77eefdd
def a1151 : Nat := 0xef1de3bc778ef1de
def a1152 : Nat := 0xef9df3be77cef9df
def a1153 : Nat := 0xeffdffbff4007ff0
def a1154 : Nat := 0xeffdffbff7feffdf
def a1155 : Nat := 0xf0fe1fc3f87f0fe1
def a1156 : Nat := 0xf11e23c4788f11e2
def a1157 : Nat := 0xf17e2fc5f8000000
def a1158 : Nat := 0xf1de3bc778ef1de3
def a1159 : Nat := 0xf1fe3fc7f8ff1fe3
def a1160 : Nat := 0xf45e8bd17a2f45e8
def a1161 : Nat := 0xf47e8fd1fa3f47e8
def a1162 : Nat := 0xf47e8fd1fbff800f
def a1163 : Nat := 0xf4fe9fd3fa7f4fe9
def a1164 : Nat := 0xf55eabd57aaf55ea
def a1165 : Nat := 0xf57eafd5fabf57ea
def a1166 : Nat := 0xf5debbd77aef5deb
def a1167 : Nat := 0xf5febfd7faff5feb
def a1168 : Nat := 0xf63ec7d8fbff800f
def a1169 : Nat := 0xf65ecbd97b2f65ec
def a1170 : Nat := 0xf67ecfd9fb3f67ec
def a1171 : Nat := 0xf67ecfd9fbff800f
def a1172 : Nat := 0xf6fedfdbfb7f6fed
def a1173 : Nat := 0xf71ee3dc7b8f71ee
def a1174 : Nat := 0xf73ee7dcfbff800f
def a1175 : Nat := 0xf75eebdd7baf75ee
def a1176 : Nat := 0xf77eefddfbbf77ee
def a1177 : Nat := 0xf77eefddfbff800f
def a1178 : Nat := 0xf7defbdf7bef7def
def a1179 : Nat := 0xf7feffdffbff7fef
def a1180 : Nat := 0xf81f03e07c0f81f0
def a1181 : Nat := 0xf83f07e0fc00000f
def a1182 : Nat := 0xf83f07e0fc1f83f0
def a1183 : Nat := 0xf87f0fe1fc000000
def a1184 : Nat := 0xf87f0fe1fc00000f
def a1185 : Nat := 0xf87f0fe1ffff8000
def a1186 : Nat := 0xf87f0fe1ffff800f
def a1187 : Nat := 0xf8bf17e2fc007ff0
def a1188 : Nat := 0xf8bf17e2fc007fff
def a1189 : Nat := 0xf8ff1fe3fc007ff0
def a1190 : Nat := 0xf8ff1fe3fc007fff
def a1191 : Nat := 0xf8ff1fe3fc7f8ff1
def a1192 : Nat := 0xf8ff1fe3ffff8000
def a1193 : Nat := 0xf8ff1fe3fffffff0
def a1194 : Nat := 0xf8ff1fe3ffffffff
def a1195 : Nat := 0xf91f23e47c8f91f2
def a1196 : Nat := 0xf93f27e4fc9f93f2
def a1197 : Nat := 0xf99f33e67ccf99f3
def a1198 : Nat := 0xf9bf37e6fc000000
def a1199 : Nat := 0xf9bf37e6fc00000f
def a1200 : Nat := 0xf9bf37e6fc007ff0
def a1201 : Nat := 0xf9bf37e6fc007fff
def a1202 : Nat := 0xf9bf37e6fcdf9bf3
def a1203 : Nat := 0xf9df3be77cef9df3
def a1204 : Nat := 0xf9ff3fe7fc000000
def a1205 : Nat := 0xf9ff3fe7fc00000f
def a1206 : Nat := 0xf9ff3fe7fc007ff0
def a1207 : Nat := 0xf9ff3fe7fc007fff
def a1208 : Nat := 0xf9ff3fe7fcff9ff3
def a1209 : Nat := 0xf9ff3fe7ffff800f
def a1210 : Nat := 0xf9ff3fe7fffffff0
def a1211 : Nat := 0xfa1f43e87d0fa1f4
def a1212 : Nat := 0xfa3f47e8fc000000
def a1213 : Nat := 0xfa3f47e8fc00000f
def a1214 : Nat := 0xfa3f47e8fd1fa3f4
def a1215 : Nat := 0xfa7f4fe9fc000000
def a1216 : Nat := 0xfa7f4fe9fc00000f
def a1217 : Nat := 0xfa7f4fe9ffff8000
def a1218 : Nat := 0xfa7f4fe9ffff800f
def a1219 : Nat := 0xfabf57eafc007fff
def a1220 : Nat := 0xfaff5febfd7faff5
def a1221 : Nat := 0xfaff5febffff8000
def a1222 : Nat := 0xfaff5febffffffff
def a1223 : Nat := 0xfb3f67ecfd9fb3f6
def a1224 : Nat := 0xfb9f73ee7dcfb9f7
def a1225 : Nat := 0xfbbf77eefc000000
def a1226 : Nat := 0xfbbf77eefc00000f
def a1227 : Nat := 0xfbbf77eefc007ff0
def a1228 : Nat := 0xfbbf77eefc007fff
def a1229 : Nat := 0xfbbf77eefddfbbf7
def a1230 : Nat := 0xfbff7feffc00000f
def a1231 : Nat := 0xfbff7feffc007fff
def a1232 : Nat := 0xfbff7feffdffbff7
def a1233 : Nat := 0xfbff7fefffff8000
def a1234 : Nat := 0xfbff7fefffff800f
def a1235 : Nat := 0xfbff7feffffffff0
def a1236 : Nat := 0xfbff7fefffffffff
def a1237 : Nat := 0xfc3f87f0ffffffff
def a1238 : Nat := 0xfc5f8bf17e2fc5f8
def a1239 : Nat := 0xfc7f8ff1fe3fc7f8
def a1240 : Nat := 0xfc7f8ff1ffffffff
def a1241 : Nat := 0xfcff9ff3fe7fcff9
def a1242 : Nat := 0xfd1fa3f47c000000
def a1243 : Nat := 0xfd3fa7f4fc00000f
def a1244 : Nat := 0xfd5fabf57c00000f
def a1245 : Nat := 0xfd5fabf57eafd5fa
def a1246 : Nat := 0xfd7faff5fc000000
def a1247 : Nat := 0xfd7faff5fc00000f
def a1248 : Nat := 0xfd7faff5febfd7fa
def a1249 : Nat := 0xfd7faff5ffff8000
def a1250 : Nat := 0xfd7faff5ffff800f
def a1251 : Nat := 0xfd9fb3f67c000000
def a1252 : Nat := 0xfd9fb3f67c00000f
def a1253 : Nat := 0xfd9fb3f67c007fff
def a1254 : Nat := 0xfdbfb7f6fc000000
def a1255 : Nat := 0xfdbfb7f6fc00000f
def a1256 : Nat := 0xfdbfb7f6fc007ff0
def a1257 : Nat := 0xfdbfb7f6fc007fff
def a1258 : Nat := 0xfddfbbf77c000000
def a1259 : Nat := 0xfddfbbf77c00000f
def a1260 : Nat := 0xfddfbbf77c007fff
def a1261 : Nat := 0xfddfbbf77eefddfb
def a1262 : Nat := 0xfddfbbf77ffffff0
def a1263 : Nat := 0xfdffbff7fc000000
def a1264 : Nat := 0xfdffbff7fc00000f
def a1265 : Nat := 0xfdffbff7fc007ff0
def a1266 : Nat := 0xfdffbff7fc007fff
def a1267 : Nat := 0xfdffbff7feffdffb
def a1268 : Nat := 0xfdffbff7ffff8000
def a1269 : Nat := 0xfdffbff7ffff800f
def a1270 : Nat := 0xfdffbff7fffffff0
def a1271 : Nat := 0xfdffbff7ffffffff
def a1272 : Nat := 0xfe00000000000000
def a1273 : Nat := 0xfe00000000000003
def a1274 : Nat := 0xfe00000000001ffc
def a1275 : Nat := 0xfe00000000001fff
def a1276 : Nat := 0xfe00000000ffe000
def a1277 : Nat := 0xfe00000000ffe003
def a1278 : Nat := 0xfe00000000fffffc
def a1279 : Nat := 0xfe00000000ffffff
def a1280 : Nat := 0xfe000007ff000000
def a1281 : Nat := 0xfe000007ff000003
def a1282 : Nat := 0xfe000007ff001ffc
def a1283 : Nat := 0xfe000007ff001fff
def a1284 : Nat := 0xfe000007ffffe000
def a1285 : Nat := 0xfe000007ffffe003
def a1286 : Nat := 0xfe000007fffffffc
def a1287 : Nat := 0xfe000007ffffffff
def a1288 : Nat := 0xfe003ff800000000
def a1289 : Nat := 0xfe003ff800000003
def a1290 : Nat := 0xfe003ff800001fff
def a1291 : Nat := 0xfe003ff800ffe003
def a1292 : Nat := 0xfe003ff800ffffff
def a1293 : Nat := 0xfe003fffff000000
def a1294 : Nat := 0xfe003fffff000003
def a1295 : Nat := 0xfe003fffff001fff
def a1296 : Nat := 0xfe003fffffffe003
def a1297 : Nat := 0xfe003fffffffffff
def a1298 : Nat := 0xfe1fc3f87f0fe1fc
def a1299 : Nat := 0xfe3fc7f8ff1fe3fc
def a1300 : Nat := 0xfe3fc7f8ffffffff
def a1301 : Nat := 0xfe5fcbf97f2fe5fc
def a1302 : Nat := 0xfe7fcff9fc000000
def a1303 : Nat := 0xfe7fcff9ff3fe7fc
def a1304 : Nat := 0xfe7fcff9fffffff0
def a1305 : Nat := 0xfe7fcff9ffffffff
def a1306 : Nat := 0xfebfd7fafc000000
def a1307 : Nat := 0xfebfd7faffffffff
def a1308 : Nat := 0xfedfdbfb7f6fedfd
def a1309 : Nat := 0xfeffdffbfc000000
def a1310 : Nat := 0xfeffdffbff7feffd
def a1311 : Nat := 0xfeffdffbffff8000
def a1312 : Nat := 0xfeffdffbffffffff
def a1313 : Nat := 0xff1fe3fc7c000000
def a1314 : Nat := 0xff1fe3fc7c00000f
def a1315 : Nat := 0xff1fe3fc7f8ff1fe
def a1316 : Nat := 0xff1fe3fc7ffffff0
def a1317 : Nat := 0xff1fe3fc7fffffff
def a1318 : Nat := 0xff3fe7fcfc000000
def a1319 : Nat := 0xff3fe7fcffffffff
def a1320 : Nat := 0xff5febfd7c000000
def a1321 : Nat := 0xff5febfd7c00000f
def a1322 : Nat := 0xff5febfd7faff5fe
def a1323 : Nat := 0xff5febfd7fffffff
def a1324 : Nat := 0xff7feffdfc000000
def a1325 : Nat := 0xff7feffdfc00000f
def a1326 : Nat := 0xff7feffdffbff7fe
def a1327 : Nat := 0xff7feffdffff8000
def a1328 : Nat := 0xff7feffdffffffff
def a1329 : Nat := 0xff80000000000000
def a1330 : Nat := 0xff800000003ff800
def a1331 : Nat := 0xff800001ffc00000
def a1332 : Nat := 0xff800001fffff800
def a1333 : Nat := 0xff800001ffffffff
def a1334 : Nat := 0xff800ffe00000000
def a1335 : Nat := 0xff800fffffc00000
def a1336 : Nat := 0xff800ffffffff800
def a1337 : Nat := 0xff800fffffffffff
def a1338 : Nat := 0xff9ff3fe7c000000
def a1339 : Nat := 0xff9ff3fe7c007fff
def a1340 : Nat := 0xff9ff3fe7fcff9ff
def a1341 : Nat := 0xff9ff3fe7fff800f
def a1342 : Nat := 0xff9ff3fe7fffffff
def a1343 : Nat := 0xffbff7fefc007ff0
def a1344 : Nat := 0xffbff7feffdffbff
def a1345 : Nat := 0xffbff7feffffffff
def a1346 : Nat := 0xffdffbff7c007fff
def a1347 : Nat := 0xffdffbff7feffdff
def a1348 : Nat := 0xffdffbff7fff800f
def a1349 : Nat := 0xffdffbff7fffffff
def a1350 : Nat := 0xffffc00000000000
def a1351 : Nat := 0xffffc00000ffffff
def a1352 : Nat := 0xffffc007ff000000
def a1353 : Nat := 0xffffc007ff001ffc
def a1354 : Nat := 0xffffc007ffffe000
def a1355 : Nat := 0xffffc007fffffffc
def a1356 : Nat := 0xffffc007ffffffff
def a1357 : Nat := 0xfffff00000000000
def a1358 : Nat := 0xfffff000000007ff
def a1359 : Nat := 0xfffff000003ff800
def a1360 : Nat := 0xfffff000003fffff
def a1361 : Nat := 0xfffff001ffc00000
def a1362 : Nat := 0xfffff001fffff800
def a1363 : Nat := 0xfffff001ffffffff
def a1364 : Nat := 0xfffffff800000003
def a1365 : Nat := 0xfffffff800001fff
def a1366 : Nat := 0xfffffff800ffe003
def a1367 : Nat := 0xfffffff800ffffff
def a1368 : Nat := 0xfffffffe00000000
def a1369 : Nat := 0xfffffffe000007ff
def a1370 : Nat := 0xfffffffe003fffff
def a1371 : Nat := 0xfffffffffc000000
def a1372 : Nat := 0xfffffffffc007ff0
def a1373 : Nat := 0xfffffffffc007fff
def a1374 : Nat := 0xffffffffff000000
def a1375 : Nat := 0xffffffffff000003
def a1376 : Nat := 0xffffffffff001ffc
def a1377 : Nat := 0xffffffffff001fff
def a1378 : Nat := 0xffffffffffc00000
def a1379 : Nat := 0xffffffffffc007ff
def a1380 : Nat := 0xffffffffffff8000
def a1381 : Nat := 0xffffffffffffe000
def a1382 : Nat := 0xffffffffffffe003
def a1383 : Nat := 0xfffffffffffff800
def a1384 : Nat := 0xfffffffffffffff0
def a1385 : Nat := 0xfffffffffffffffc
def a1386 : Nat := 0xffffffffffffffff
def joinWords (a b c d e : Nat) := a ||| ((b ||| ((c ||| ((d ||| (e <<< 64)) <<< 64)) <<< 64)) <<< 64)
def w0 := joinWords a5 0x0 0x0 0x0 0x0
def w1 := joinWords a21 0x0 0x0 0x0 0x0
def w2 := joinWords 0x0 a7 0x0 0x0 0x0
def w3 := joinWords 0x0 a412 0x0 0x0 0x0
def w4 := joinWords a1386 a1386 a573 a741 a18
def w5 := joinWords 0x0 a412 a619 a877 a19
def w6 := joinWords 0x0 0x0 a620 a877 a19
def w7 := joinWords 0x0 a412 a620 a877 a19
def w8 := joinWords a1379 a1386 a621 a877 a19
def w9 := joinWords a6 0x0 a701 a1111 a20
def w10 := joinWords 0x0 0x0 a738 a358 a27
def w11 := joinWords a21 0x0 a738 a358 a27
def w12 := joinWords a24 0x0 a738 a358 a27
def w13 := joinWords a1378 a4 a738 a358 a27
def w14 := joinWords a370 a1280 a739 a358 a27
def w15 := joinWords a1358 a1287 a739 a358 a27
def w16 := joinWords a1363 a1297 a739 a358 a27
def w17 := joinWords a370 a1352 a739 a358 a27
def w18 := joinWords a1363 a1375 a739 a358 a27
def w19 := joinWords a370 a1381 a739 a358 a27
def w20 := joinWords a1363 a1382 a739 a358 a27
def w21 := joinWords a1358 a1386 a739 a358 a27
def w22 := joinWords a1363 a1386 a739 a358 a27
def w23 := joinWords a1369 a1287 a740 a358 a27
def w24 := joinWords a373 a1376 a740 a358 a27
def w25 := joinWords a1386 a1377 a740 a358 a27
def w26 := joinWords a373 a1385 a740 a358 a27
def w27 := joinWords a1369 a1386 a740 a358 a27
def w28 := joinWords a1358 a1356 a742 a358 a27
def w29 := joinWords a370 a1374 a742 a358 a27
def w30 := joinWords a1363 a1375 a742 a358 a27
def w31 := joinWords a370 a1381 a742 a358 a27
def w32 := joinWords a375 a1381 a742 a358 a27
def w33 := joinWords a1358 a1386 a742 a358 a27
def w34 := joinWords a1379 a1386 a742 a358 a27
def w35 := joinWords a370 a1284 a743 a358 a27
def w36 := joinWords a1358 a1287 a743 a358 a27
def w37 := joinWords a1363 a1294 a743 a358 a27
def w38 := joinWords a1386 a1295 a743 a358 a27
def w39 := joinWords a1363 a1296 a743 a358 a27
def w40 := joinWords a1363 a1297 a743 a358 a27
def w41 := joinWords a1363 a1375 a743 a358 a27
def w42 := joinWords a373 a1376 a743 a358 a27
def w43 := joinWords a1363 a1382 a743 a358 a27
def w44 := joinWords a1358 a1386 a743 a358 a27
def w45 := joinWords a1363 a1386 a743 a358 a27
def w46 := joinWords a22 0x0 a782 a623 a28
def w47 := joinWords a26 0x0 a782 a623 a28
def w48 := joinWords a371 a1280 a837 a1112 a29
def w49 := joinWords a21 0x0 a876 a363 a30
def w50 := joinWords a24 0x0 a876 a363 a30
def w51 := joinWords a1335 a10 a876 a363 a30
def w52 := joinWords a1386 a435 a878 a363 a30
def w53 := joinWords a1386 a1367 a879 a363 a30
def w54 := joinWords 0x0 0x0 a930 a750 a31
def w55 := joinWords 0x0 a7 a930 a750 a31
def w56 := joinWords a369 a9 a930 a750 a31
def w57 := joinWords a11 0x0 a1025 a366 a32
def w58 := joinWords a21 0x0 a1025 a366 a32
def w59 := joinWords a24 0x0 a1025 a366 a32
def w60 := joinWords a372 a9 a1025 a366 a32
def w61 := joinWords a1379 a1386 a1026 a366 a32
def w62 := joinWords a1363 a435 a1063 a753 a33
def w63 := joinWords a22 0x0 a1077 a810 a34
def w64 := joinWords a373 a9 a1077 a810 a34
def w65 := joinWords a24 0x0 a357 a381 a42
def w66 := joinWords 0x0 a412 a357 a381 a42
def w67 := joinWords 0x0 0x0 a359 a381 a42
def w68 := joinWords 0x0 a412 a359 a381 a42
def w69 := joinWords 0x0 a412 a622 a885 a43
def w70 := joinWords 0x0 0x0 a624 a885 a43
def w71 := joinWords a24 0x0 a624 a885 a43
def w72 := joinWords 0x0 a412 a624 a885 a43
def w73 := joinWords a24 a412 a624 a885 a43
def w74 := joinWords 0x0 a1350 a625 a885 a43
def w75 := joinWords a11 0x0 a744 a384 a44
def w76 := joinWords a21 0x0 a744 a384 a44
def w77 := joinWords a24 0x0 a744 a384 a44
def w78 := joinWords a25 a35 a744 a384 a44
def w79 := joinWords a1336 a36 a744 a384 a44
def w80 := joinWords a1379 a1287 a745 a384 a44
def w81 := joinWords a1386 a1297 a745 a384 a44
def w82 := joinWords a375 a1381 a745 a384 a44
def w83 := joinWords a1379 a1386 a746 a384 a44
def w84 := joinWords a375 a1284 a747 a384 a44
def w85 := joinWords a1386 a1296 a747 a384 a44
def w86 := joinWords a1386 a1382 a747 a384 a44
def w87 := joinWords a24 0x0 a806 a886 a45
def w88 := joinWords a21 a412 a806 a886 a45
def w89 := joinWords a24 a412 a806 a886 a45
def w90 := joinWords a1358 a1386 a807 a886 a45
def w91 := joinWords a1363 a1386 a807 a886 a45
def w92 := joinWords a1379 a1386 a807 a886 a45
def w93 := joinWords a1363 a1386 a808 a886 a45
def w94 := joinWords a1369 a1386 a808 a886 a45
def w95 := joinWords a11 0x0 a880 a389 a46
def w96 := joinWords a24 0x0 a880 a389 a46
def w97 := joinWords a1386 a1375 a881 a389 a46
def w98 := joinWords a1386 a1294 a882 a389 a46
def w99 := joinWords 0x0 0x0 a1027 a392 a47
def w100 := joinWords a11 0x0 a1027 a392 a47
def w101 := joinWords a21 0x0 a1027 a392 a47
def w102 := joinWords a24 0x0 a1027 a392 a47
def w103 := joinWords a375 a1280 a1028 a392 a47
def w104 := joinWords a1386 a1375 a1028 a392 a47
def w105 := joinWords a375 a1376 a1029 a392 a47
def w106 := joinWords a1386 a1295 a1030 a392 a47
def w107 := joinWords a21 a7 a1064 a760 a48
def w108 := joinWords a11 0x0 a1113 a887 a49
def w109 := joinWords a21 0x0 a1113 a887 a49
def w110 := joinWords a1379 a1386 a1114 a887 a49
def w111 := joinWords a376 a1280 a1181 a1117 a50
def w112 := joinWords a1329 0x3 a360 a396 a51
def w113 := joinWords a1357 0x3 a360 a396 a51
def w114 := joinWords 0x0 a3 a360 a396 a51
def w115 := joinWords a369 a3 a360 a396 a51
def w116 := joinWords a1329 a4 a360 a396 a51
def w117 := joinWords a1357 a4 a360 a396 a51
def w118 := joinWords a369 a7 a360 a396 a51
def w119 := joinWords a1329 a8 a360 a396 a51
def w120 := joinWords a1357 a8 a360 a396 a51
def w121 := joinWords 0x0 a9 a360 a396 a51
def w122 := joinWords a369 a9 a360 a396 a51
def w123 := joinWords a1329 a10 a360 a396 a51
def w124 := joinWords a1357 a10 a360 a396 a51
def w125 := joinWords a1362 a37 a360 a396 a51
def w126 := joinWords a1386 a1297 a361 a396 a51
def w127 := joinWords a1386 a1386 a361 a396 a51
def w128 := joinWords a1379 a1386 a362 a396 a51
def w129 := joinWords a1363 a1292 a364 a396 a51
def w130 := joinWords a1386 a1292 a364 a396 a51
def w131 := joinWords 0x0 a412 a626 a889 a52
def w132 := joinWords 0x0 0x0 a627 a889 a52
def w133 := joinWords a1329 a4 a627 a889 a52
def w134 := joinWords a1329 a8 a627 a889 a52
def w135 := joinWords a1357 a8 a627 a889 a52
def w136 := joinWords a1329 a10 a627 a889 a52
def w137 := joinWords 0x0 a412 a627 a889 a52
def w138 := joinWords a375 a1353 a628 a889 a52
def w139 := joinWords a1386 a1382 a628 a889 a52
def w140 := joinWords a1360 a10 a702 a1118 a53
def w141 := joinWords a1358 a1287 a748 a398 a54
def w142 := joinWords a1358 a1386 a748 a398 a54
def w143 := joinWords a1363 a1386 a748 a398 a54
def w144 := joinWords a1369 a1386 a749 a398 a54
def w145 := joinWords a1363 a1297 a751 a398 a54
def w146 := joinWords 0x0 a412 a365 a405 a55
def w147 := joinWords a369 a413 a365 a405 a55
def w148 := joinWords 0x0 a415 a365 a405 a55
def w149 := joinWords a369 a415 a365 a405 a55
def w150 := joinWords a1329 a416 a365 a405 a55
def w151 := joinWords 0x0 0x0 a367 a405 a55
def w152 := joinWords a1357 0x3 a367 a405 a55
def w153 := joinWords 0x0 a412 a367 a405 a55
def w154 := joinWords 0x0 a1350 a368 a405 a55
def w155 := joinWords 0x0 0x0 a629 a893 a56
def w156 := joinWords 0x0 a412 a629 a893 a56
def w157 := joinWords a369 a413 a629 a893 a56
def w158 := joinWords 0x0 0x0 a630 a893 a56
def w159 := joinWords a24 0x0 a630 a893 a56
def w160 := joinWords a1329 a4 a630 a893 a56
def w161 := joinWords a1357 a4 a630 a893 a56
def w162 := joinWords 0x0 a412 a630 a893 a56
def w163 := joinWords a1357 a416 a630 a893 a56
def w164 := joinWords 0x0 a1272 a631 a893 a56
def w165 := joinWords a6 a412 a703 a1119 a57
def w166 := joinWords a1360 a416 a703 a1119 a57
def w167 := joinWords a369 0x0 a752 a407 a58
def w168 := joinWords a372 a3 a752 a407 a58
def w169 := joinWords a21 a412 a809 a894 a59
def w170 := joinWords a24 0x0 a811 a894 a59
def w171 := joinWords a370 a1352 a812 a894 a59
def w172 := joinWords a375 a1381 a812 a894 a59
def w173 := joinWords a1363 a1382 a812 a894 a59
def w174 := joinWords a1363 a1375 a813 a894 a59
def w175 := joinWords a1363 a1382 a813 a894 a59
def w176 := joinWords a373 a3 a819 a963 a60
def w177 := joinWords a373 a1274 a820 a963 a60
def w178 := joinWords 0x0 a1280 a840 a1120 a61
def w179 := joinWords a1360 a1356 a842 a1120 a61
def w180 := joinWords a1331 a8 a883 a409 a62
def w181 := joinWords a1386 a1297 a884 a409 a62
def w182 := joinWords a1386 a1375 a962 a896 a63
def w183 := joinWords 0x0 a7 a985 a1035 a64
def w184 := joinWords a1361 a8 a1031 a411 a65
def w185 := joinWords a372 a9 a1031 a411 a65
def w186 := joinWords a1378 a10 a1031 a411 a65
def w187 := joinWords a1379 a1386 a1032 a411 a65
def w188 := joinWords a11 0x0 a1115 a898 a66
def w189 := joinWords a24 a412 a1115 a898 a66
def w190 := joinWords a375 a1352 a1116 a898 a66
def w191 := joinWords a373 a9 a1183 a1121 a67
def w192 := joinWords a1386 a1287 a1184 a1121 a67
def w193 := joinWords 0x0 a412 a1185 a1121 a67
def w194 := joinWords a26 a412 a1185 a1121 a67
def w195 := joinWords a1386 a416 a1185 a1121 a67
def w196 := joinWords a1386 a1356 a1186 a1121 a67
def w197 := joinWords 0x0 0x0 a377 a440 a68
def w198 := joinWords 0x0 a3 a377 a440 a68
def w199 := joinWords a21 a3 a377 a440 a68
def w200 := joinWords 0x0 a14 a377 a440 a68
def w201 := joinWords a369 a15 a377 a440 a68
def w202 := joinWords 0x0 a35 a377 a440 a68
def w203 := joinWords 0x0 a40 a377 a440 a68
def w204 := joinWords 0x0 a412 a377 a440 a68
def w205 := joinWords 0x0 a417 a377 a440 a68
def w206 := joinWords 0x0 a418 a377 a440 a68
def w207 := joinWords 0x0 a421 a377 a440 a68
def w208 := joinWords 0x0 a428 a377 a440 a68
def w209 := joinWords a1332 a429 a377 a440 a68
def w210 := joinWords a376 a1381 a378 a440 a68
def w211 := joinWords a1379 a1386 a378 a440 a68
def w212 := joinWords a21 0x0 a379 a440 a68
def w213 := joinWords 0x0 a3 a379 a440 a68
def w214 := joinWords a21 a3 a379 a440 a68
def w215 := joinWords a1337 a37 a379 a440 a68
def w216 := joinWords a1337 a39 a379 a440 a68
def w217 := joinWords a21 a40 a379 a440 a68
def w218 := joinWords a21 a41 a379 a440 a68
def w219 := joinWords 0x0 a423 a379 a440 a68
def w220 := joinWords 0x0 a430 a379 a440 a68
def w221 := joinWords a1386 a1295 a380 a440 a68
def w222 := joinWords a1337 a1290 a382 a440 a68
def w223 := joinWords a1337 a1292 a382 a440 a68
def w224 := joinWords a1386 a1292 a382 a440 a68
def w225 := joinWords a1386 a1295 a382 a440 a68
def w226 := joinWords a1386 a1297 a382 a440 a68
def w227 := joinWords a1337 a1365 a382 a440 a68
def w228 := joinWords a1386 a1367 a382 a440 a68
def w229 := joinWords a1333 a1382 a382 a440 a68
def w230 := joinWords a1363 a1382 a382 a440 a68
def w231 := joinWords a1337 a1386 a382 a440 a68
def w232 := joinWords a21 a3 a540 a638 a69
def w233 := joinWords 0x0 a421 a632 a899 a70
def w234 := joinWords 0x0 a428 a632 a899 a70
def w235 := joinWords 0x7ff a1352 a667 a964 a71
def w236 := joinWords a23 a3 a704 a1122 a72
def w237 := joinWords a21 a14 a754 a446 a73
def w238 := joinWords a1358 a1386 a755 a446 a73
def w239 := joinWords a1363 a1386 a755 a446 a73
def w240 := joinWords a1358 a1386 a756 a446 a73
def w241 := joinWords a1363 a1386 a757 a446 a73
def w242 := joinWords a22 a14 a783 a642 a74
def w243 := joinWords a373 a15 a783 a642 a74
def w244 := joinWords a369 a1280 a843 a1123 a75
def w245 := joinWords a21 a412 a383 a463 a76
def w246 := joinWords 0x0 a417 a383 a463 a76
def w247 := joinWords a21 a412 a385 a463 a76
def w248 := joinWords a1337 a1366 a386 a463 a76
def w249 := joinWords a1386 a1367 a386 a463 a76
def w250 := joinWords 0x0 a417 a633 a902 a77
def w251 := joinWords 0x0 a417 a634 a902 a77
def w252 := joinWords 0x0 a421 a634 a902 a77
def w253 := joinWords a21 a417 a758 a466 a78
def w254 := joinWords a1336 a429 a758 a466 a78
def w255 := joinWords a1363 a1386 a814 a903 a79
def w256 := joinWords a22 a417 a821 a965 a80
def w257 := joinWords a26 a428 a821 a965 a80
def w258 := joinWords a22 a1352 a822 a965 a80
def w259 := joinWords 0x0 a3 a1052 a650 a81
def w260 := joinWords a24 a3 a1052 a650 a81
def w261 := joinWords a26 a3 a1187 a1124 a82
def w262 := joinWords a376 a1282 a1188 a1124 a82
def w263 := joinWords a1334 a4 a387 a474 a83
def w264 := joinWords 0x0 a413 a387 a474 a83
def w265 := joinWords a369 a418 a387 a474 a83
def w266 := joinWords a1334 a10 a388 a474 a83
def w267 := joinWords a1386 a1292 a390 a474 a83
def w268 := joinWords a1386 a1297 a390 a474 a83
def w269 := joinWords a1368 a10 a543 a651 a84
def w270 := joinWords 0x0 a413 a668 a966 a85
def w271 := joinWords a370 a418 a668 a966 a85
def w272 := joinWords a1330 a424 a668 a966 a85
def w273 := joinWords a21 0x0 a784 a652 a86
def w274 := joinWords a1357 a1285 a844 a1125 a87
def w275 := joinWords a21 a413 a391 a479 a88
def w276 := joinWords 0x0 a417 a391 a479 a88
def w277 := joinWords a1335 a424 a391 a479 a88
def w278 := joinWords a1386 a1377 a393 a479 a88
def w279 := joinWords 0x0 a417 a635 a904 a89
def w280 := joinWords a21 0x0 a669 a967 a90
def w281 := joinWords a21 a413 a670 a967 a90
def w282 := joinWords a1370 a416 a705 a1126 a91
def w283 := joinWords a372 a418 a759 a481 a92
def w284 := joinWords a1378 a431 a759 a481 a92
def w285 := joinWords a372 a1353 a761 a481 a92
def w286 := joinWords a373 a418 a823 a968 a93
def w287 := joinWords a1386 a431 a823 a968 a93
def w288 := joinWords a369 a1352 a845 a1127 a94
def w289 := joinWords 0x0 0x0 a1189 a1128 a95
def w290 := joinWords 0x0 a3 a1189 a1128 a95
def w291 := joinWords a1386 a10 a1189 a1128 a95
def w292 := joinWords a1386 a1287 a1190 a1128 a95
def w293 := joinWords 0x0 a412 a1192 a1128 a95
def w294 := joinWords 0x0 a413 a1193 a1128 a95
def w295 := joinWords a26 a413 a1193 a1128 a95
def w296 := joinWords a376 a1353 a1194 a1128 a95
def w297 := joinWords a1386 a1356 a1194 a1128 a95
def w298 := joinWords 0x0 a412 a394 a484 a96
def w299 := joinWords 0x0 a417 a394 a484 a96
def w300 := joinWords 0x0 a421 a394 a484 a96
def w301 := joinWords 0x0 a428 a394 a484 a96
def w302 := joinWords a376 a1376 a395 a484 a96
def w303 := joinWords a1386 a1297 a397 a484 a96
def w304 := joinWords a1386 a1377 a397 a484 a96
def w305 := joinWords 0x0 0x0 a888 a489 a97
def w306 := joinWords 0x0 a7 a888 a489 a97
def w307 := joinWords 0x0 a414 a888 a489 a97
def w308 := joinWords 0x0 0x0 a931 a776 a98
def w309 := joinWords 0x0 a7 a931 a776 a98
def w310 := joinWords a1363 a1297 a1066 a777 a99
def w311 := joinWords 0x0 a412 a890 a495 a100
def w312 := joinWords a21 a7 a1067 a778 a101
def w313 := joinWords 0x0 a414 a399 a498 a102
def w314 := joinWords a1329 a426 a399 a498 a102
def w315 := joinWords a1386 a1386 a400 a498 a102
def w316 := joinWords 0x0 a421 a636 a908 a103
def w317 := joinWords a369 a9 a933 a779 a104
def w318 := joinWords a1331 a426 a891 a505 a105
def w319 := joinWords 0x0 a414 a986 a1040 a106
def w320 := joinWords a1332 a426 a986 a1040 a106
def w321 := joinWords a369 a419 a1033 a508 a107
def w322 := joinWords a1361 a433 a1033 a508 a107
def w323 := joinWords a370 a419 a1157 a1041 a108
def w324 := joinWords 0x0 a14 a401 a512 a109
def w325 := joinWords 0x0 a40 a401 a512 a109
def w326 := joinWords 0x0 a412 a401 a512 a109
def w327 := joinWords 0x0 a417 a401 a512 a109
def w328 := joinWords 0x0 a421 a401 a512 a109
def w329 := joinWords 0x0 a428 a401 a512 a109
def w330 := joinWords a1386 a1297 a402 a512 a109
def w331 := joinWords a1386 a1375 a402 a512 a109
def w332 := joinWords a1337 a431 a403 a512 a109
def w333 := joinWords a1386 a1377 a404 a512 a109
def w334 := joinWords a1363 a1375 a406 a512 a109
def w335 := joinWords a21 a430 a547 a656 a110
def w336 := joinWords a6 a428 a706 a1129 a111
def w337 := joinWords a23 a430 a707 a1129 a111
def w338 := joinWords a370 a1374 a762 a517 a112
def w339 := joinWords a1363 a1375 a763 a517 a112
def w340 := joinWords a21 a3 a785 a657 a113
def w341 := joinWords a369 a1272 a846 a1130 a114
def w342 := joinWords a371 a1374 a846 a1130 a114
def w343 := joinWords a374 a1376 a847 a1130 a114
def w344 := joinWords 0x0 a419 a892 a518 a115
def w345 := joinWords 0x0 a417 a934 a781 a116
def w346 := joinWords 0x0 a419 a934 a781 a116
def w347 := joinWords a21 a14 a1034 a520 a117
def w348 := joinWords a372 a17 a1034 a520 a117
def w349 := joinWords a24 a40 a1034 a520 a117
def w350 := joinWords a373 a17 a1080 a818 a118
def w351 := joinWords a1386 a1375 a895 a523 a119
def w352 := joinWords 0x0 a3 a1053 a661 a120
def w353 := joinWords a22 a417 a1198 a1132 a121
def w354 := joinWords a376 a1374 a1199 a1132 a121
def w355 := joinWords a26 a430 a1200 a1132 a121
def w356 := joinWords a376 a1376 a1201 a1132 a121
def w357 := joinWords 0x0 a415 a408 a526 a122
def w358 := joinWords a369 a420 a408 a526 a122
def w359 := joinWords a1329 a427 a408 a526 a122
def w360 := joinWords a21 0x0 a550 a662 a123
def w361 := joinWords a1370 a435 a708 a1133 a124
def w362 := joinWords a1334 a10 a786 a663 a125
def w363 := joinWords a1357 a1277 a848 a1134 a126
def w364 := joinWords a1370 a1386 a849 a1134 a126
def w365 := joinWords 0x0 a412 a410 a531 a127
def w366 := joinWords 0x0 a417 a410 a531 a127
def w367 := joinWords 0x0 a428 a637 a921 a128
def w368 := joinWords a21 0x0 a671 a969 a129
def w369 := joinWords a21 a3 a671 a969 a129
def w370 := joinWords a21 a40 a671 a969 a129
def w371 := joinWords a6 a428 a709 a1135 a130
def w372 := joinWords a1360 a435 a709 a1135 a130
def w373 := joinWords a23 a430 a710 a1135 a130
def w374 := joinWords a1370 a435 a710 a1135 a130
def w375 := joinWords a21 a3 a824 a970 a131
def w376 := joinWords a1369 a1386 a825 a970 a131
def w377 := joinWords a369 a1272 a850 a1136 a132
def w378 := joinWords a369 a1293 a850 a1136 a132
def w379 := joinWords a1360 a1386 a851 a1136 a132
def w380 := joinWords a21 a415 a897 a534 a133
def w381 := joinWords a1335 a427 a897 a534 a133
def w382 := joinWords a21 a415 a990 a1137 a134
def w383 := joinWords a372 a420 a1036 a536 a135
def w384 := joinWords a1329 a10 a1054 a664 a136
def w385 := joinWords 0x0 a421 a1054 a664 a136
def w386 := joinWords a24 0x0 a1143 a971 a137
def w387 := joinWords a373 a420 a1204 a1138 a138
def w388 := joinWords a1386 a435 a1204 a1138 a138
def w389 := joinWords a1386 a1386 a1205 a1138 a138
def w390 := joinWords a1386 a435 a1206 a1138 a138
def w391 := joinWords a1386 a1386 a1207 a1138 a138
def w392 := joinWords a376 a1374 a1209 a1138 a138
def w393 := joinWords a1386 a1386 a1209 a1138 a138
def w394 := joinWords a26 a430 a1210 a1138 a138
def w395 := joinWords a1386 a435 a1210 a1138 a138
def w396 := joinWords 0x0 0x0 a436 a537 a139
def w397 := joinWords a5 0x0 a436 a537 a139
def w398 := joinWords a12 0x0 a436 a537 a139
def w399 := joinWords a1329 0x3 a436 a537 a139
def w400 := joinWords a1330 0x3 a436 a537 a139
def w401 := joinWords a1332 0x3 a436 a537 a139
def w402 := joinWords a1362 a4 a436 a537 a139
def w403 := joinWords a1362 a10 a436 a537 a139
def w404 := joinWords 0x0 a35 a436 a537 a139
def w405 := joinWords a5 a35 a436 a537 a139
def w406 := joinWords a12 a35 a436 a537 a139
def w407 := joinWords a1329 a36 a436 a537 a139
def w408 := joinWords a1330 a36 a436 a537 a139
def w409 := joinWords a1332 a36 a436 a537 a139
def w410 := joinWords a1333 a38 a436 a537 a139
def w411 := joinWords a1363 a427 a436 a537 a139
def w412 := joinWords a12 a428 a436 a537 a139
def w413 := joinWords 0x0 a1272 a437 a537 a139
def w414 := joinWords a1363 a1294 a437 a537 a139
def w415 := joinWords a1386 a1294 a437 a537 a139
def w416 := joinWords a1363 a1296 a437 a537 a139
def w417 := joinWords a1386 a1296 a437 a537 a139
def w418 := joinWords a1363 a1297 a437 a537 a139
def w419 := joinWords a1386 a1297 a437 a537 a139
def w420 := joinWords a1363 a1375 a437 a537 a139
def w421 := joinWords a1386 a1375 a437 a537 a139
def w422 := joinWords a1363 a1382 a437 a537 a139
def w423 := joinWords a1386 a1382 a437 a537 a139
def w424 := joinWords a1363 a1386 a437 a537 a139
def w425 := joinWords 0x0 0x0 a438 a537 a139
def w426 := joinWords a1337 a37 a438 a537 a139
def w427 := joinWords a1337 a39 a438 a537 a139
def w428 := joinWords a1337 a431 a438 a537 a139
def w429 := joinWords a1337 a435 a438 a537 a139
def w430 := joinWords a1386 a435 a438 a537 a139
def w431 := joinWords 0x0 a1272 a439 a537 a139
def w432 := joinWords a12 a1272 a439 a537 a139
def w433 := joinWords a1332 a1273 a439 a537 a139
def w434 := joinWords a1386 a1295 a439 a537 a139
def w435 := joinWords a1386 a1297 a439 a537 a139
def w436 := joinWords a1386 a1377 a439 a537 a139
def w437 := joinWords a1386 a1386 a439 a537 a139
def w438 := joinWords 0x0 0x0 a441 a537 a139
def w439 := joinWords a1333 a426 a441 a537 a139
def w440 := joinWords a1363 a427 a441 a537 a139
def w441 := joinWords a1363 a435 a441 a537 a139
def w442 := joinWords 0x0 a1272 a442 a537 a139
def w443 := joinWords a12 a1272 a442 a537 a139
def w444 := joinWords a1363 a1375 a442 a537 a139
def w445 := joinWords a1386 a1375 a442 a537 a139
def w446 := joinWords a1386 a1386 a442 a537 a139
def w447 := joinWords 0x0 0x0 a443 a537 a139
def w448 := joinWords a1337 a431 a443 a537 a139
def w449 := joinWords a1386 a435 a443 a537 a139
def w450 := joinWords 0x0 a1272 a444 a537 a139
def w451 := joinWords a12 a1272 a444 a537 a139
def w452 := joinWords a1332 a1273 a444 a537 a139
def w453 := joinWords a375 a1284 a444 a537 a139
def w454 := joinWords a376 a1284 a444 a537 a139
def w455 := joinWords a1379 a1287 a444 a537 a139
def w456 := joinWords a12 a1288 a444 a537 a139
def w457 := joinWords a1329 a1289 a444 a537 a139
def w458 := joinWords a1386 a1296 a444 a537 a139
def w459 := joinWords a1363 a1297 a444 a537 a139
def w460 := joinWords a375 a1381 a444 a537 a139
def w461 := joinWords a1386 a1382 a444 a537 a139
def w462 := joinWords a375 a1385 a444 a537 a139
def w463 := joinWords a1337 a1386 a444 a537 a139
def w464 := joinWords a5 0x0 a552 a665 a140
def w465 := joinWords a6 a1272 a553 a665 a140
def w466 := joinWords a5 0x0 a639 a924 a141
def w467 := joinWords a5 a421 a639 a924 a141
def w468 := joinWords a1386 a1287 a640 a924 a141
def w469 := joinWords a1386 a1386 a640 a924 a141
def w470 := joinWords 0x0 a412 a641 a924 a141
def w471 := joinWords a5 0x0 a673 a972 a142
def w472 := joinWords a6 a1272 a674 a972 a142
def w473 := joinWords a1333 a36 a711 a1139 a143
def w474 := joinWords a25 0x0 a764 a538 a144
def w475 := joinWords a1336 0x3 a764 a538 a144
def w476 := joinWords a1383 a4 a764 a538 a144
def w477 := joinWords a11 a1272 a765 a538 a144
def w478 := joinWords a24 a1272 a766 a538 a144
def w479 := joinWords a1386 a1297 a766 a538 a144
def w480 := joinWords a1386 a1386 a766 a538 a144
def w481 := joinWords a1363 a1382 a767 a538 a144
def w482 := joinWords a1363 a1386 a767 a538 a144
def w483 := joinWords a1358 a1287 a768 a538 a144
def w484 := joinWords a1358 a1356 a768 a538 a144
def w485 := joinWords a370 a1381 a768 a538 a144
def w486 := joinWords a1358 a1386 a768 a538 a144
def w487 := joinWords a1369 a1386 a768 a538 a144
def w488 := joinWords a26 a1272 a787 a666 a145
def w489 := joinWords a1386 a1275 a787 a666 a145
def w490 := joinWords a369 a1280 a852 a1140 a146
def w491 := joinWords a25 0x0 a1037 a539 a147
def w492 := joinWords a1386 a1297 a445 a541 a148
def w493 := joinWords a1386 a1382 a445 a541 a148
def w494 := joinWords a11 0x0 a447 a541 a148
def w495 := joinWords 0x0 a1272 a448 a541 a148
def w496 := joinWords a1386 a435 a449 a541 a148
def w497 := joinWords a12 0x0 a643 a925 a149
def w498 := joinWords a12 a421 a643 a925 a149
def w499 := joinWords a1363 a1386 a644 a925 a149
def w500 := joinWords a1386 a1386 a644 a925 a149
def w501 := joinWords a25 0x0 a676 a973 a150
def w502 := joinWords a12 0x0 a769 a542 a151
def w503 := joinWords a1336 0x3 a769 a542 a151
def w504 := joinWords a25 a35 a769 a542 a151
def w505 := joinWords a11 a1272 a770 a542 a151
def w506 := joinWords a13 a1272 a815 a926 a152
def w507 := joinWords a13 a1374 a815 a926 a152
def w508 := joinWords a26 a1272 a826 a974 a153
def w509 := joinWords a1386 a1377 a900 a544 a154
def w510 := joinWords a1336 a36 a1038 a545 a155
def w511 := joinWords a1337 a36 a1212 a1141 a156
def w512 := joinWords a1386 a1294 a1213 a1141 a156
def w513 := joinWords a1359 0x3 a450 a546 a157
def w514 := joinWords a1362 0x3 a450 a546 a157
def w515 := joinWords a1362 a4 a450 a546 a157
def w516 := joinWords a1362 a8 a450 a546 a157
def w517 := joinWords a1362 a39 a450 a546 a157
def w518 := joinWords a1363 a1297 a451 a546 a157
def w519 := joinWords a1386 a1297 a451 a546 a157
def w520 := joinWords a1363 a1386 a451 a546 a157
def w521 := joinWords a1386 a1386 a451 a546 a157
def w522 := joinWords a1386 a1297 a452 a546 a157
def w523 := joinWords a1386 a1386 a452 a546 a157
def w524 := joinWords a1329 0x3 a453 a546 a157
def w525 := joinWords a1357 a1273 a454 a546 a157
def w526 := joinWords a1329 a4 a455 a546 a157
def w527 := joinWords a1330 0x3 a645 a927 a158
def w528 := joinWords a1360 a1273 a646 a927 a158
def w529 := joinWords 0x0 0x0 a647 a927 a158
def w530 := joinWords a1386 a1377 a648 a927 a158
def w531 := joinWords a1330 a4 a677 a975 a159
def w532 := joinWords a1360 a1275 a678 a975 a159
def w533 := joinWords a1331 0x3 a456 a548 a160
def w534 := joinWords 0x0 a1272 a457 a548 a160
def w535 := joinWords a1386 a1377 a458 a548 a160
def w536 := joinWords a1332 a422 a649 a928 a161
def w537 := joinWords a1336 a4 a679 a976 a162
def w538 := joinWords a1361 a1273 a771 a549 a163
def w539 := joinWords a1361 a1375 a771 a549 a163
def w540 := joinWords a1363 a1273 a816 a929 a164
def w541 := joinWords a1386 a1275 a827 a977 a165
def w542 := joinWords a369 a1352 a853 a1142 a166
def w543 := joinWords a1386 a1386 a901 a551 a167
def w544 := joinWords a1386 a39 a1215 a1144 a168
def w545 := joinWords a1386 a1297 a1216 a1144 a168
def w546 := joinWords 0x0 a412 a1217 a1144 a168
def w547 := joinWords a1386 a1375 a1218 a1144 a168
def w548 := joinWords a12 a40 a459 a554 a169
def w549 := joinWords a5 a428 a459 a554 a169
def w550 := joinWords a12 a428 a459 a554 a169
def w551 := joinWords a1386 a1382 a460 a554 a169
def w552 := joinWords a1363 a1386 a460 a554 a169
def w553 := joinWords a1386 a1386 a460 a554 a169
def w554 := joinWords 0x0 a35 a461 a554 a169
def w555 := joinWords a21 a1272 a462 a554 a169
def w556 := joinWords 0x0 a1293 a462 a554 a169
def w557 := joinWords 0x0 a3 a464 a554 a169
def w558 := joinWords 0x0 a421 a464 a554 a169
def w559 := joinWords 0x0 a1374 a465 a554 a169
def w560 := joinWords a375 a1381 a465 a554 a169
def w561 := joinWords a5 a35 a556 a672 a170
def w562 := joinWords a1336 a37 a556 a672 a170
def w563 := joinWords a5 a421 a680 a978 a171
def w564 := joinWords a6 a1374 a681 a978 a171
def w565 := joinWords a24 a1293 a772 a555 a172
def w566 := joinWords a1378 a1295 a772 a555 a172
def w567 := joinWords a26 a1293 a788 a675 a173
def w568 := joinWords a24 a421 a467 a557 a174
def w569 := joinWords a25 a421 a682 a979 a175
def w570 := joinWords a24 a1374 a773 a558 a176
def w571 := joinWords a26 a1374 a828 a980 a177
def w572 := joinWords a1386 a1295 a1055 a685 a178
def w573 := joinWords a1386 a1295 a1219 a1145 a179
def w574 := joinWords a1329 a424 a468 a559 a180
def w575 := joinWords a1357 a1377 a469 a559 a180
def w576 := joinWords a1330 a424 a683 a981 a181
def w577 := joinWords a1360 a1377 a684 a981 a181
def w578 := joinWords a1335 a424 a470 a561 a182
def w579 := joinWords a1378 a1377 a774 a562 a183
def w580 := joinWords a1386 a1377 a829 a982 a184
def w581 := joinWords 0x0 a412 a1221 a1147 a185
def w582 := joinWords a1386 a1377 a1222 a1147 a185
def w583 := joinWords a1329 a429 a471 a564 a186
def w584 := joinWords a1337 a431 a472 a564 a186
def w585 := joinWords a1386 a1377 a473 a564 a186
def w586 := joinWords a1337 a431 a475 a564 a186
def w587 := joinWords a1386 a1386 a476 a565 a187
def w588 := joinWords a1332 a429 a477 a566 a188
def w589 := joinWords a1363 a1375 a478 a566 a188
def w590 := joinWords a1386 a1375 a478 a566 a188
def w591 := joinWords a1363 a435 a480 a566 a188
def w592 := joinWords a21 a3 a560 a687 a189
def w593 := joinWords a1333 a429 a716 a1148 a190
def w594 := joinWords a1337 a431 a717 a1148 a190
def w595 := joinWords a1386 a1377 a789 a688 a191
def w596 := joinWords 0x0 0x0 a854 a1149 a192
def w597 := joinWords a1386 a1377 a855 a1149 a192
def w598 := joinWords 0x0 a3 a1056 a690 a193
def w599 := joinWords a1386 a1377 a1057 a690 a193
def w600 := joinWords 0x0 0x0 a1225 a1150 a194
def w601 := joinWords 0x0 a412 a1225 a1150 a194
def w602 := joinWords a1337 a429 a1225 a1150 a194
def w603 := joinWords a1386 a1375 a1226 a1150 a194
def w604 := joinWords a1337 a431 a1227 a1150 a194
def w605 := joinWords a1386 a1377 a1228 a1150 a194
def w606 := joinWords a21 0x0 a563 a691 a195
def w607 := joinWords a372 a9 a563 a691 a195
def w608 := joinWords a1363 a435 a718 a1151 a196
def w609 := joinWords a25 0x0 a686 a983 a197
def w610 := joinWords a21 a3 a686 a983 a197
def w611 := joinWords a1333 a429 a720 a1152 a198
def w612 := joinWords a1363 a435 a720 a1152 a198
def w613 := joinWords a1337 a431 a721 a1152 a198
def w614 := joinWords a1386 a435 a721 a1152 a198
def w615 := joinWords a369 a9 a1058 a694 a199
def w616 := joinWords a1386 a1377 a1146 a984 a200
def w617 := joinWords a1386 a1386 a1230 a1154 a201
def w618 := joinWords a1386 a1386 a1231 a1154 a201
def w619 := joinWords 0x0 0x0 a1233 a1154 a201
def w620 := joinWords a1386 a1375 a1234 a1154 a201
def w621 := joinWords a1386 a435 a1235 a1154 a201
def w622 := joinWords a1386 a1377 a1236 a1154 a201
def w623 := joinWords 0x0 0x0 a482 a572 a202
def w624 := joinWords 0x0 a1272 a483 a572 a202
def w625 := joinWords a369 a1278 a483 a572 a202
def w626 := joinWords 0x0 0x0 a485 a572 a202
def w627 := joinWords 0x0 a1272 a486 a572 a202
def w628 := joinWords 0x0 0x0 a487 a572 a202
def w629 := joinWords 0x0 a1272 a488 a572 a202
def w630 := joinWords a1386 a1294 a488 a572 a202
def w631 := joinWords a1386 a1377 a488 a572 a202
def w632 := joinWords 0x0 0x0 a581 a791 a203
def w633 := joinWords 0x0 a7 a581 a791 a203
def w634 := joinWords a1363 a1375 a775 a574 a204
def w635 := joinWords 0x0 0x0 a905 a575 a205
def w636 := joinWords 0x0 a7 a905 a575 a205
def w637 := joinWords 0x0 0x0 a937 a792 a206
def w638 := joinWords 0x0 a7 a937 a792 a206
def w639 := joinWords a369 a9 a937 a792 a206
def w640 := joinWords 0x0 a1272 a1039 a576 a207
def w641 := joinWords a24 0x0 a1070 a793 a208
def w642 := joinWords a24 a7 a1070 a793 a208
def w643 := joinWords a1358 a1386 a1071 a793 a208
def w644 := joinWords a1379 a1386 a1071 a793 a208
def w645 := joinWords a22 a1272 a1083 a830 a209
def w646 := joinWords a373 a1278 a1083 a830 a209
def w647 := joinWords a24 a7 a938 a794 a210
def w648 := joinWords a22 a1272 a1237 a1155 a211
def w649 := joinWords 0x0 a7 a490 a577 a212
def w650 := joinWords 0x0 a9 a491 a577 a212
def w651 := joinWords a1386 a1377 a653 a932 a213
def w652 := joinWords a370 a1276 a695 a1065 a214
def w653 := joinWords 0x0 a9 a722 a1156 a215
def w654 := joinWords a370 a1278 a723 a1156 a215
def w655 := joinWords 0x0 a412 a492 a578 a216
def w656 := joinWords 0x0 a1350 a493 a578 a216
def w657 := joinWords 0x0 a1272 a654 a935 a217
def w658 := joinWords 0x0 0x0 a655 a935 a217
def w659 := joinWords a1363 a1375 a817 a936 a218
def w660 := joinWords a21 a9 a906 a579 a219
def w661 := joinWords 0x0 a7 a987 a1068 a220
def w662 := joinWords a21 a9 a992 a1158 a221
def w663 := joinWords a370 a1276 a1162 a1069 a222
def w664 := joinWords a373 a1278 a1240 a1159 a223
def w665 := joinWords 0x0 a1274 a494 a580 a224
def w666 := joinWords a1386 a1295 a494 a580 a224
def w667 := joinWords 0x0 0x0 a496 a582 a225
def w668 := joinWords 0x0 a7 a496 a582 a225
def w669 := joinWords 0x0 a425 a496 a582 a225
def w670 := joinWords a376 a1286 a497 a582 a225
def w671 := joinWords a1386 a1297 a497 a582 a225
def w672 := joinWords a1386 a1356 a499 a582 a225
def w673 := joinWords 0x0 a7 a500 a582 a225
def w674 := joinWords 0x0 a7 a584 a795 a226
def w675 := joinWords 0x0 a7 a907 a583 a227
def w676 := joinWords 0x0 a7 a939 a796 a228
def w677 := joinWords a6 a7 a993 a1160 a229
def w678 := joinWords a370 a1284 a1072 a797 a230
def w679 := joinWords 0x0 a7 a1242 a1161 a231
def w680 := joinWords a24 a7 a1074 a798 a232
def w681 := joinWords a376 a1284 a1243 a1163 a233
def w682 := joinWords 0x0 a414 a501 a585 a234
def w683 := joinWords 0x0 a414 a696 a1073 a235
def w684 := joinWords a1357 a8 a909 a586 a236
def w685 := joinWords a1357 a10 a940 a799 a237
def w686 := joinWords a1360 a10 a994 a1164 a238
def w687 := joinWords 0x0 a1280 a1244 a1165 a239
def w688 := joinWords a1360 a1287 a1244 a1165 a239
def w689 := joinWords 0x0 a414 a988 a1075 a240
def w690 := joinWords a1360 a416 a995 a1166 a241
def w691 := joinWords a1386 a10 a1246 a1167 a242
def w692 := joinWords 0x0 a1280 a1247 a1167 a242
def w693 := joinWords a369 a1280 a1247 a1167 a242
def w694 := joinWords a1357 a1283 a1247 a1167 a242
def w695 := joinWords a1386 a1287 a1247 a1167 a242
def w696 := joinWords 0x0 a412 a1249 a1167 a242
def w697 := joinWords a26 a414 a1249 a1167 a242
def w698 := joinWords a1386 a416 a1249 a1167 a242
def w699 := joinWords a376 a1354 a1250 a1167 a242
def w700 := joinWords a1360 a1356 a1250 a1167 a242
def w701 := joinWords a1386 a1356 a1250 a1167 a242
def w702 := joinWords 0x0 a414 a502 a589 a243
def w703 := joinWords 0x0 a425 a502 a589 a243
def w704 := joinWords 0x0 a9 a503 a589 a243
def w705 := joinWords a1386 a1297 a504 a589 a243
def w706 := joinWords 0x0 a421 a587 a800 a244
def w707 := joinWords 0x0 a40 a910 a591 a245
def w708 := joinWords a1337 a435 a911 a591 a245
def w709 := joinWords 0x0 a40 a941 a801 a246
def w710 := joinWords 0x0 a432 a941 a801 a246
def w711 := joinWords 0x0 a7 a950 a831 a247
def w712 := joinWords a21 a3 a951 a831 a247
def w713 := joinWords a21 a9 a951 a831 a247
def w714 := joinWords a6 a432 a996 a1169 a248
def w715 := joinWords a23 a434 a997 a1169 a248
def w716 := joinWords 0x0 a7 a1086 a832 a249
def w717 := joinWords a21 a3 a1087 a832 a249
def w718 := joinWords a373 a1385 a1088 a832 a249
def w719 := joinWords 0x0 a7 a1251 a1170 a250
def w720 := joinWords a369 a1272 a1252 a1170 a250
def w721 := joinWords a369 a1276 a1252 a1170 a250
def w722 := joinWords a369 a1374 a1252 a1170 a250
def w723 := joinWords a371 a1381 a1252 a1170 a250
def w724 := joinWords a374 a1385 a1253 a1170 a250
def w725 := joinWords 0x0 a7 a1089 a833 a251
def w726 := joinWords a11 a7 a1089 a833 a251
def w727 := joinWords 0x0 a425 a1089 a833 a251
def w728 := joinWords 0x0 a3 a1090 a833 a251
def w729 := joinWords a24 a3 a1090 a833 a251
def w730 := joinWords 0x0 a9 a1090 a833 a251
def w731 := joinWords a375 a1385 a1091 a833 a251
def w732 := joinWords a26 a432 a1254 a1172 a252
def w733 := joinWords a376 a1381 a1255 a1172 a252
def w734 := joinWords a26 a9 a1256 a1172 a252
def w735 := joinWords a26 a434 a1256 a1172 a252
def w736 := joinWords a376 a1286 a1257 a1172 a252
def w737 := joinWords a376 a1385 a1257 a1172 a252
def w738 := joinWords 0x0 a415 a506 a592 a253
def w739 := joinWords a369 a1355 a507 a592 a253
def w740 := joinWords 0x0 a415 a724 a1173 a254
def w741 := joinWords a1357 a8 a952 a834 a255
def w742 := joinWords 0x0 a428 a952 a834 a255
def w743 := joinWords a21 0x0 a953 a834 a255
def w744 := joinWords a1368 a4 a953 a834 a255
def w745 := joinWords a21 a428 a953 a834 a255
def w746 := joinWords a1360 a435 a998 a1175 a256
def w747 := joinWords a1370 a10 a999 a1175 a256
def w748 := joinWords a1370 a435 a999 a1175 a256
def w749 := joinWords a21 0x0 a1092 a835 a257
def w750 := joinWords a21 a421 a1092 a835 a257
def w751 := joinWords 0x0 0x0 a1258 a1176 a258
def w752 := joinWords a1357 a1273 a1259 a1176 a258
def w753 := joinWords a1357 a1281 a1259 a1176 a258
def w754 := joinWords a1357 a1285 a1259 a1176 a258
def w755 := joinWords a1360 a1386 a1259 a1176 a258
def w756 := joinWords a1370 a1287 a1260 a1176 a258
def w757 := joinWords a1370 a1386 a1260 a1176 a258
def w758 := joinWords 0x0 a3 a1262 a1176 a258
def w759 := joinWords a21 a415 a912 a593 a259
def w760 := joinWords 0x0 0x0 a1000 a1178 a260
def w761 := joinWords a12 0x0 a1000 a1178 a260
def w762 := joinWords 0x0 a7 a1000 a1178 a260
def w763 := joinWords a1357 a8 a1000 a1178 a260
def w764 := joinWords a21 0x0 a1001 a1178 a260
def w765 := joinWords a21 a3 a1001 a1178 a260
def w766 := joinWords a1368 a4 a1001 a1178 a260
def w767 := joinWords 0x0 0x0 a1002 a1178 a260
def w768 := joinWords a1357 0x3 a1002 a1178 a260
def w769 := joinWords 0x0 a412 a1002 a1178 a260
def w770 := joinWords 0x0 a428 a1002 a1178 a260
def w771 := joinWords a6 a432 a1002 a1178 a260
def w772 := joinWords a1360 a435 a1002 a1178 a260
def w773 := joinWords a23 a434 a1003 a1178 a260
def w774 := joinWords a1370 a435 a1003 a1178 a260
def w775 := joinWords a372 a1355 a1042 a594 a261
def w776 := joinWords a1329 a8 a1093 a836 a262
def w777 := joinWords a1357 a8 a1093 a836 a262
def w778 := joinWords 0x0 0x0 a1094 a836 a262
def w779 := joinWords a24 0x0 a1094 a836 a262
def w780 := joinWords a1329 a4 a1094 a836 a262
def w781 := joinWords a1357 a4 a1094 a836 a262
def w782 := joinWords 0x0 a412 a1094 a836 a262
def w783 := joinWords 0x0 a421 a1094 a836 a262
def w784 := joinWords a11 0x0 a1263 a1179 a263
def w785 := joinWords a1386 a435 a1263 a1179 a263
def w786 := joinWords 0x0 a1272 a1264 a1179 a263
def w787 := joinWords 0x0 a1293 a1264 a1179 a263
def w788 := joinWords a1386 a1386 a1264 a1179 a263
def w789 := joinWords 0x0 0x0 a1265 a1179 a263
def w790 := joinWords a1386 a435 a1265 a1179 a263
def w791 := joinWords a1386 a1287 a1266 a1179 a263
def w792 := joinWords a1386 a1386 a1266 a1179 a263
def w793 := joinWords 0x0 0x0 a1268 a1179 a263
def w794 := joinWords a11 0x0 a1268 a1179 a263
def w795 := joinWords a1361 0x3 a1268 a1179 a263
def w796 := joinWords 0x0 a7 a1268 a1179 a263
def w797 := joinWords 0x0 a412 a1268 a1179 a263
def w798 := joinWords 0x0 a414 a1268 a1179 a263
def w799 := joinWords a1369 a435 a1268 a1179 a263
def w800 := joinWords a1386 a435 a1268 a1179 a263
def w801 := joinWords a376 a1381 a1269 a1179 a263
def w802 := joinWords a1360 a1386 a1269 a1179 a263
def w803 := joinWords a1386 a1386 a1269 a1179 a263
def w804 := joinWords 0x0 a412 a1270 a1179 a263
def w805 := joinWords a21 a412 a1270 a1179 a263
def w806 := joinWords a1386 a435 a1270 a1179 a263
def w807 := joinWords a373 a1355 a1271 a1179 a263
def w808 := joinWords a22 a1381 a1271 a1179 a263
def w809 := joinWords a373 a1385 a1271 a1179 a263
def w810 := joinWords a376 a1385 a1271 a1179 a263
def w811 := joinWords a1369 a1386 a1271 a1179 a263
def w812 := joinWords 0x0 a1272 a509 a595 a264
def w813 := joinWords 0x0 0x0 a510 a595 a264
def w814 := joinWords 0x0 a1272 a511 a595 a264
def w815 := joinWords a12 a1272 a511 a595 a264
def w816 := joinWords 0x0 0x0 a513 a595 a264
def w817 := joinWords 0x0 a1272 a514 a595 a264
def w818 := joinWords a1330 a1289 a514 a595 a264
def w819 := joinWords 0x0 0x0 a515 a595 a264
def w820 := joinWords 0x0 a1272 a516 a595 a264
def w821 := joinWords a376 a1282 a516 a595 a264
def w822 := joinWords a1332 a1289 a516 a595 a264
def w823 := joinWords a1337 a1290 a516 a595 a264
def w824 := joinWords a1386 a1295 a516 a595 a264
def w825 := joinWords 0x0 a1350 a516 a595 a264
def w826 := joinWords a375 a1376 a516 a595 a264
def w827 := joinWords a1386 a1382 a588 a802 a265
def w828 := joinWords 0x0 a7 a590 a802 a265
def w829 := joinWords a5 0x0 a612 a838 a266
def w830 := joinWords a1330 a10 a612 a838 a266
def w831 := joinWords a1333 a1289 a726 a1180 a267
def w832 := joinWords a370 a1280 a780 a596 a268
def w833 := joinWords a1358 a1386 a780 a596 a268
def w834 := joinWords a369 a14 a856 a1182 a269
def w835 := joinWords a1337 a435 a913 a597 a270
def w836 := joinWords 0x0 a1276 a914 a597 a270
def w837 := joinWords a12 0x0 a942 a803 a271
def w838 := joinWords 0x0 a1272 a943 a803 a271
def w839 := joinWords a12 a1272 a943 a803 a271
def w840 := joinWords a1336 a10 a954 a839 a272
def w841 := joinWords a11 a1272 a1043 a598 a273
def w842 := joinWords a1361 a1277 a1043 a598 a273
def w843 := joinWords a24 a1272 a1044 a598 a273
def w844 := joinWords a13 a1272 a1076 a804 a274
def w845 := joinWords a1363 a1277 a1076 a804 a274
def w846 := joinWords a26 a1272 a1096 a841 a275
def w847 := joinWords a1386 a1279 a1096 a841 a275
def w848 := joinWords 0x0 a1272 a658 a946 a276
def w849 := joinWords a11 0x0 a915 a599 a277
def w850 := joinWords a11 a1272 a1045 a600 a278
def w851 := joinWords a24 a1272 a1046 a600 a278
def w852 := joinWords a11 a1272 a1131 a947 a279
def w853 := joinWords a13 a1272 a1168 a1078 a280
def w854 := joinWords a26 a1272 a1300 a1191 a281
def w855 := joinWords a376 a1280 a1300 a1191 a281
def w856 := joinWords a1337 a1289 a1300 a1191 a281
def w857 := joinWords a1386 a1294 a1300 a1191 a281
def w858 := joinWords a1329 a8 a519 a601 a282
def w859 := joinWords 0x0 0x0 a659 a948 a283
def w860 := joinWords 0x0 a412 a659 a948 a283
def w861 := joinWords a1330 a8 a697 a1079 a284
def w862 := joinWords a1360 a1277 a698 a1079 a284
def w863 := joinWords a1330 a10 a727 a1195 a285
def w864 := joinWords a1363 a1292 a728 a1195 a285
def w865 := joinWords a369 a17 a857 a1196 a286
def w866 := joinWords 0x0 0x0 a521 a602 a287
def w867 := joinWords 0x0 a1350 a660 a949 a288
def w868 := joinWords a1333 a1364 a729 a1197 a289
def w869 := joinWords a1363 a1367 a729 a1197 a289
def w870 := joinWords a369 a417 a859 a1202 a290
def w871 := joinWords a1363 a1375 a861 a1202 a290
def w872 := joinWords a1331 a8 a916 a603 a291
def w873 := joinWords a1335 a10 a917 a603 a291
def w874 := joinWords a1332 a8 a989 a1081 a292
def w875 := joinWords a1336 a10 a1004 a1203 a293
def w876 := joinWords a1361 a1277 a1047 a604 a294
def w877 := joinWords a1363 a1277 a1171 a1082 a295
def w878 := joinWords 0x0 a412 a1302 a1208 a296
def w879 := joinWords 0x0 a412 a1304 a1208 a296
def w880 := joinWords a1386 a1279 a1305 a1208 a296
def w881 := joinWords a1386 a1287 a1305 a1208 a296
def w882 := joinWords a1386 a1292 a1305 a1208 a296
def w883 := joinWords a1386 a1297 a1305 a1208 a296
def w884 := joinWords a1337 a1364 a1305 a1208 a296
def w885 := joinWords a1386 a1367 a1305 a1208 a296
def w886 := joinWords 0x0 a3 a522 a605 a297
def w887 := joinWords a21 a3 a567 a712 a298
def w888 := joinWords a21 a1274 a568 a712 a298
def w889 := joinWords a1337 a1290 a730 a1211 a299
def w890 := joinWords a1386 a1295 a790 a713 a300
def w891 := joinWords a1386 a1295 a862 a1214 a301
def w892 := joinWords a1386 a1295 a1059 a714 a302
def w893 := joinWords 0x0 0x0 a1306 a1220 a303
def w894 := joinWords a376 a1282 a1307 a1220 a303
def w895 := joinWords a1337 a1290 a1307 a1220 a303
def w896 := joinWords a1386 a1295 a1307 a1220 a303
def w897 := joinWords a372 a9 a569 a715 a304
def w898 := joinWords a1386 a1297 a863 a1223 a305
def w899 := joinWords a21 a3 a689 a991 a306
def w900 := joinWords a21 a413 a689 a991 a306
def w901 := joinWords a372 a415 a689 a991 a306
def w902 := joinWords a1337 a1365 a732 a1224 a307
def w903 := joinWords a369 a417 a864 a1229 a308
def w904 := joinWords a1386 a1290 a866 a1229 a308
def w905 := joinWords 0x0 0x0 a1060 a719 a309
def w906 := joinWords 0x0 0x0 a1309 a1232 a310
def w907 := joinWords 0x0 a412 a1309 a1232 a310
def w908 := joinWords 0x0 a412 a1311 a1232 a310
def w909 := joinWords a1386 a1297 a1312 a1232 a310
def w910 := joinWords a1386 a1377 a1312 a1232 a310
def w911 := joinWords a1329 a38 a524 a606 a311
def w912 := joinWords a1386 a1297 a525 a606 a311
def w913 := joinWords 0x0 a7 a527 a606 a311
def w914 := joinWords 0x0 a421 a527 a606 a311
def w915 := joinWords 0x0 a1272 a918 a607 a312
def w916 := joinWords a1337 a1292 a919 a607 a312
def w917 := joinWords a1332 a38 a944 a805 a313
def w918 := joinWords 0x0 a1276 a945 a805 a313
def w919 := joinWords a6 a1276 a1005 a1238 a314
def w920 := joinWords a1333 a1291 a1005 a1238 a314
def w921 := joinWords a1361 a1296 a1048 a608 a315
def w922 := joinWords 0x0 a7 a1313 a1239 a316
def w923 := joinWords a369 a14 a1313 a1239 a316
def w924 := joinWords a369 a1280 a1314 a1239 a316
def w925 := joinWords 0x0 a7 a1316 a1239 a316
def w926 := joinWords a369 a1280 a1317 a1239 a316
def w927 := joinWords a1363 a1296 a1317 a1239 a316
def w928 := joinWords a13 a1374 a1174 a1084 a317
def w929 := joinWords 0x0 0x0 a1318 a1241 a318
def w930 := joinWords 0x0 a7 a1318 a1241 a318
def w931 := joinWords a1337 a38 a1318 a1241 a318
def w932 := joinWords a26 a1276 a1319 a1241 a318
def w933 := joinWords a376 a1284 a1319 a1241 a318
def w934 := joinWords a1337 a1291 a1319 a1241 a318
def w935 := joinWords a1386 a1296 a1319 a1241 a318
def w936 := joinWords a1329 a426 a528 a609 a319
def w937 := joinWords a1357 a1382 a529 a609 a319
def w938 := joinWords a1330 a426 a699 a1085 a320
def w939 := joinWords a1360 a1382 a700 a1085 a320
def w940 := joinWords a1363 a39 a1006 a1245 a321
def w941 := joinWords a1360 a1279 a1007 a1245 a321
def w942 := joinWords a1363 a1292 a1007 a1245 a321
def w943 := joinWords 0x0 a9 a1320 a1248 a322
def w944 := joinWords 0x0 a14 a1320 a1248 a322
def w945 := joinWords a369 a15 a1320 a1248 a322
def w946 := joinWords a1357 a16 a1320 a1248 a322
def w947 := joinWords a369 a1282 a1321 a1248 a322
def w948 := joinWords a1363 a1297 a1321 a1248 a322
def w949 := joinWords a1360 a1287 a1323 a1248 a322
def w950 := joinWords a1363 a1297 a1323 a1248 a322
def w951 := joinWords a1331 a426 a920 a610 a323
def w952 := joinWords a1363 a427 a1008 a1261 a324
def w953 := joinWords a1333 a1366 a1009 a1261 a324
def w954 := joinWords a1363 a1367 a1009 a1261 a324
def w955 := joinWords a1361 a1382 a1049 a611 a325
def w956 := joinWords a1363 a1382 a1177 a1095 a326
def w957 := joinWords 0x0 a14 a1324 a1267 a327
def w958 := joinWords a1386 a39 a1324 a1267 a327
def w959 := joinWords 0x0 a412 a1324 a1267 a327
def w960 := joinWords 0x0 a414 a1324 a1267 a327
def w961 := joinWords a369 a417 a1324 a1267 a327
def w962 := joinWords a1386 a1297 a1325 a1267 a327
def w963 := joinWords 0x0 a412 a1327 a1267 a327
def w964 := joinWords 0x0 a414 a1327 a1267 a327
def w965 := joinWords a1386 a427 a1327 a1267 a327
def w966 := joinWords a1386 a1287 a1328 a1267 a327
def w967 := joinWords a1386 a1292 a1328 a1267 a327
def w968 := joinWords a1386 a1297 a1328 a1267 a327
def w969 := joinWords a1386 a1351 a1328 a1267 a327
def w970 := joinWords a369 a1352 a1328 a1267 a327
def w971 := joinWords a1337 a1366 a1328 a1267 a327
def w972 := joinWords a1386 a1367 a1328 a1267 a327
def w973 := joinWords 0x0 a35 a530 a613 a328
def w974 := joinWords a1329 a39 a530 a613 a328
def w975 := joinWords 0x0 a421 a532 a613 a328
def w976 := joinWords 0x0 a1374 a533 a613 a328
def w977 := joinWords a21 a3 a570 a725 a329
def w978 := joinWords a21 a1274 a571 a725 a329
def w979 := joinWords a5 a421 a733 a1298 a330
def w980 := joinWords a1333 a1375 a734 a1298 a330
def w981 := joinWords 0x0 a412 a869 a1299 a331
def w982 := joinWords a369 a417 a869 a1299 a331
def w983 := joinWords a369 a1272 a870 a1299 a331
def w984 := joinWords a1363 a1375 a871 a1299 a331
def w985 := joinWords a374 a1376 a871 a1299 a331
def w986 := joinWords a21 a3 a955 a858 a332
def w987 := joinWords a21 a3 a956 a858 a332
def w988 := joinWords a21 a9 a956 a858 a332
def w989 := joinWords a21 a1274 a957 a858 a332
def w990 := joinWords a1333 a433 a1010 a1301 a333
def w991 := joinWords a1337 a1292 a1012 a1301 a333
def w992 := joinWords a1333 a1382 a1012 a1301 a333
def w993 := joinWords a1337 a1386 a1012 a1301 a333
def w994 := joinWords a24 a1293 a1050 a614 a334
def w995 := joinWords a1378 a1297 a1050 a614 a334
def w996 := joinWords 0x0 a7 a1097 a860 a335
def w997 := joinWords a26 a1293 a1098 a860 a335
def w998 := joinWords a1386 a1297 a1098 a860 a335
def w999 := joinWords a1386 a1297 a1099 a860 a335
def w1000 := joinWords a369 a417 a1338 a1303 a336
def w1001 := joinWords a1386 a1297 a1339 a1303 a336
def w1002 := joinWords a369 a1272 a1341 a1303 a336
def w1003 := joinWords a1386 a1297 a1342 a1303 a336
def w1004 := joinWords a24 a421 a922 a615 a337
def w1005 := joinWords a25 a421 a1013 a1308 a338
def w1006 := joinWords 0x0 a3 a1061 a731 a339
def w1007 := joinWords 0x0 a1274 a1062 a731 a339
def w1008 := joinWords 0x0 a3 a1100 a865 a340
def w1009 := joinWords a21 a3 a1100 a865 a340
def w1010 := joinWords 0x0 a7 a1100 a865 a340
def w1011 := joinWords a1386 a1297 a1101 a865 a340
def w1012 := joinWords a376 a1381 a1101 a865 a340
def w1013 := joinWords a1386 a1386 a1101 a865 a340
def w1014 := joinWords 0x0 a7 a1102 a865 a340
def w1015 := joinWords 0x0 a3 a1103 a865 a340
def w1016 := joinWords a1337 a435 a1343 a1310 a341
def w1017 := joinWords a1337 a1292 a1345 a1310 a341
def w1018 := joinWords a26 a1374 a1345 a1310 a341
def w1019 := joinWords a1386 a1375 a1345 a1310 a341
def w1020 := joinWords a376 a1376 a1345 a1310 a341
def w1021 := joinWords a1386 a1377 a1345 a1310 a341
def w1022 := joinWords a1337 a1382 a1345 a1310 a341
def w1023 := joinWords a1329 a427 a535 a616 a342
def w1024 := joinWords a1330 a427 a735 a1315 a343
def w1025 := joinWords a1360 a1386 a736 a1315 a343
def w1026 := joinWords a1363 a1386 a736 a1315 a343
def w1027 := joinWords a21 0x0 a958 a867 a344
def w1028 := joinWords a372 a3 a958 a867 a344
def w1029 := joinWords a369 a7 a958 a867 a344
def w1030 := joinWords a372 a9 a958 a867 a344
def w1031 := joinWords a21 0x0 a959 a867 a344
def w1032 := joinWords a1360 a1386 a960 a867 a344
def w1033 := joinWords a21 a1272 a961 a867 a344
def w1034 := joinWords 0x0 a3 a1014 a1322 a345
def w1035 := joinWords a1386 a435 a1015 a1322 a345
def w1036 := joinWords a1363 a1386 a1016 a1322 a345
def w1037 := joinWords a1386 a1297 a1104 a868 a346
def w1038 := joinWords a1360 a1386 a1104 a868 a346
def w1039 := joinWords a21 0x0 a1105 a868 a346
def w1040 := joinWords a1386 a1297 a1106 a868 a346
def w1041 := joinWords a1386 a1386 a1346 a1326 a347
def w1042 := joinWords 0x0 a1272 a1348 a1326 a347
def w1043 := joinWords a1386 a1297 a1349 a1326 a347
def w1044 := joinWords a1363 a1386 a1349 a1326 a347
def w1045 := joinWords a1370 a1386 a1349 a1326 a347
def w1046 := joinWords a21 0x0 a692 a1011 a348
def w1047 := joinWords a21 a3 a692 a1011 a348
def w1048 := joinWords a21 a1272 a693 a1011 a348
def w1049 := joinWords a21 a1274 a693 a1011 a348
def w1050 := joinWords a1333 a1375 a737 a1340 a349
def w1051 := joinWords a1360 a1386 a737 a1340 a349
def w1052 := joinWords a369 a14 a872 a1344 a350
def w1053 := joinWords a369 a417 a872 a1344 a350
def w1054 := joinWords a369 a1272 a873 a1344 a350
def w1055 := joinWords a1363 a1375 a875 a1344 a350
def w1056 := joinWords a1363 a1386 a875 a1344 a350
def w1057 := joinWords a1335 a427 a923 a617 a351
def w1058 := joinWords a21 0x0 a1017 a1347 a352
def w1059 := joinWords a21 a3 a1017 a1347 a352
def w1060 := joinWords a21 a412 a1017 a1347 a352
def w1061 := joinWords a21 a413 a1017 a1347 a352
def w1062 := joinWords 0x0 a414 a1017 a1347 a352
def w1063 := joinWords a25 0x0 a1018 a1347 a352
def w1064 := joinWords a1336 a4 a1018 a1347 a352
def w1065 := joinWords a21 a1272 a1019 a1347 a352
def w1066 := joinWords a21 a1274 a1019 a1347 a352
def w1067 := joinWords a12 0x0 a1021 a1347 a352
def w1068 := joinWords a1363 a435 a1021 a1347 a352
def w1069 := joinWords 0x0 a1272 a1022 a1347 a352
def w1070 := joinWords a1336 a427 a1023 a1347 a352
def w1071 := joinWords a6 a1381 a1024 a1347 a352
def w1072 := joinWords a1360 a1386 a1024 a1347 a352
def w1073 := joinWords a1363 a1386 a1024 a1347 a352
def w1074 := joinWords a1378 a1386 a1051 a618 a353
def w1075 := joinWords a21 0x0 a1107 a874 a354
def w1076 := joinWords a369 a3 a1107 a874 a354
def w1077 := joinWords a372 a3 a1107 a874 a354
def w1078 := joinWords a1329 a4 a1107 a874 a354
def w1079 := joinWords a1386 a1297 a1108 a874 a354
def w1080 := joinWords a1386 a1386 a1108 a874 a354
def w1081 := joinWords 0x0 0x0 a1109 a874 a354
def w1082 := joinWords 0x0 a1272 a1110 a874 a354
def w1083 := joinWords 0x0 a3 a1153 a1020 a355
def w1084 := joinWords a21 0x0 a1371 a1386 a356
def w1085 := joinWords 0x0 a412 a1371 a1386 a356
def w1086 := joinWords 0x0 a414 a1371 a1386 a356
def w1087 := joinWords 0x0 0x0 a1372 a1386 a356
def w1088 := joinWords a1386 a1386 a1373 a1386 a356
def w1089 := joinWords 0x0 0x0 a1380 a1386 a356
def w1090 := joinWords 0x0 a7 a1380 a1386 a356
def w1091 := joinWords a1386 a435 a1384 a1386 a356
def w1092 := joinWords a1386 a1279 a1386 a1386 a356
def w1093 := joinWords a1386 a1297 a1386 a1386 a356
def w1094 := joinWords a1386 a1367 a1386 a1386 a356
def w1095 := joinWords a1363 a1386 a1386 a1386 a356
def catalogPart0 : List (Bank) := [⟨w256,0,154,6,[w40,w69,w205,w942,w1027]⟩,⟨w861,11,155,5,[w119,w132,w356,w436,w725,w816]⟩,⟨w488,0,154,5,[w12,w33,w398,w431,w764,w772]⟩,⟨w380,33,158,5,[w121,w146,w225,w326,w857,w922]⟩,⟨w846,0,154,7,[w33,w59,w368,w398,w609,w814]⟩,⟨w576,11,154,7,[w116,w137,w207,w417,w447,w728]⟩,⟨w1023,55,160,7,[w192,w193,w213,w328,w415,w819]⟩,⟨w538,22,157,5,[w113,w151,w429,w442,w720,w735]⟩]
def catalogPart1 : List (Bank) := [⟨w846,0,154,6,[w33,w59,w368,w372,w398,w814,w838]⟩,⟨w531,11,154,5,[w116,w132,w447,w461,w728,w733]⟩,⟨w256,0,154,6,[w40,w69,w76,w205,w942]⟩,⟨w283,33,157,5,[w115,w146,w205,w223,w923,w971]⟩,⟨w256,0,154,5,[w40,w69,w76,w205,w942,w1027]⟩,⟨w531,11,154,5,[w132,w133,w423,w447,w728,w733]⟩,⟨w380,33,158,6,[w121,w225,w326,w857,w922]⟩,⟨w759,33,158,7,[w121,w153,w221,w333,w512,w628]⟩]
def catalogPart2 : List (Bank) := [⟨w563,11,154,5,[w7,w207,w419,w447,w695,w778]⟩,⟨w845,0,155,7,[w57,w373,w401,w762,w763,w812]⟩,⟨w283,33,157,5,[w115,w146,w205,w231,w923,w934]⟩,⟨w861,11,155,6,[w119,w356,w436,w725,w816]⟩,⟨w738,66,160,6,[w221,w326,w546,w628,w668]⟩,⟨w258,0,154,6,[w72,w76,w205,w940,w1031,w1033]⟩,⟨w662,33,154,6,[w121,w182,w595,w617,w628]⟩,⟨w380,33,158,6,[w121,w146,w225,w857,w922]⟩]
def catalogPart3 : List (Bank) := [⟨w875,11,154,7,[w96,w158,w340,w342,w520,w638,w819]⟩,⟨w283,33,157,5,[w115,w146,w205,w223,w935]⟩,⟨w531,11,154,5,[w116,w132,w423,w447,w728,w801]⟩,⟨w488,0,154,5,[w12,w33,w398,w431,w764,w774]⟩,⟨w994,22,157,7,[w178,w195,w212,w440,w591,w814]⟩,⟨w846,0,154,7,[w33,w368,w372,w398,w491,w814]⟩,⟨w539,22,157,6,[w113,w153,w429,w442,w734,w753]⟩,⟨w664,0,154,7,[w18,w122,w158,w593,w638,w978]⟩]
def catalogPart4 : List (Bank) := [⟨w664,0,154,7,[w101,w122,w158,w592,w634,w638]⟩,⟨w538,22,157,5,[w151,w152,w429,w442,w720,w735]⟩,⟨w936,55,160,5,[w292,w293,w434,w669,w816,w914]⟩,⟨w862,0,155,6,[w120,w132,w400,w604,w725,w817]⟩,⟨w876,22,157,7,[w120,w151,w341,w604,w636,w817]⟩,⟨w501,11,154,6,[w65,w70,w424,w749,w755]⟩,⟨w283,33,157,6,[w146,w147,w205,w223,w934]⟩,⟨w380,33,158,5,[w121,w146,w225,w326,w857,w935]⟩]
def catalogPart5 : List (Bank) := [⟨w861,11,155,6,[w119,w356,w436,w725,w859]⟩,⟨w380,33,158,6,[w121,w225,w365,w857,w922]⟩,⟨w488,0,154,5,[w12,w33,w398,w432,w764,w772]⟩,⟨w381,22,158,6,[w123,w146,w199,w334,w855,w922]⟩,⟨w257,0,154,6,[w36,w69,w77,w208,w942,w1027]⟩,⟨w501,11,154,6,[w65,w70,w447,w749,w755]⟩,⟨w257,0,154,6,[w36,w69,w78,w208,w941,w1027]⟩,⟨w569,11,154,7,[w65,w72,w207,w418,w447,w749]⟩]
def catalogPart6 : List (Bank) := [⟨w862,0,155,6,[w128,w132,w400,w817]⟩,⟨w853,0,155,7,[w27,w70,w100,w361,w398,w848]⟩,⟨w936,55,160,5,[w292,w293,w300,w434,w816,w913]⟩,⟨w506,0,156,5,[w27,w398,w442,w748,w767,w794]⟩,⟨w938,11,155,7,[w137,w262,w300,w434,w776,w816]⟩,⟨w256,0,154,6,[w40,w69,w205,w942,w1075]⟩,⟨w861,11,155,5,[w119,w132,w436,w737,w816]⟩,⟨w877,0,155,7,[w24,w100,w158,w337,w516,w741,w817]⟩]
def catalogPart7 : List (Bank) := [⟨w739,44,160,6,[w327,w544,w546,w630,w665,w668]⟩,⟨w846,0,154,6,[w33,w368,w372,w398,w641,w814]⟩,⟨w740,66,154,6,[w126,w137,w326,w572,w628]⟩,⟨w565,22,157,5,[w203,w212,w431,w440,w692,w698]⟩,⟨w738,66,160,5,[w221,w326,w545,w546,w628,w668]⟩,⟨w508,0,154,7,[w21,w77,w398,w450,w743,w746]⟩,⟨w863,11,154,7,[w123,w132,w352,w603,w633,w819]⟩,⟨w488,0,154,5,[w33,w34,w398,w431,w764,w772]⟩]
def catalogPart8 : List (Bank) := [⟨w563,11,154,5,[w7,w419,w447,w695,w783,w804]⟩,⟨w1023,55,160,6,[w193,w292,w294,w328,w415,w819]⟩,⟨w323,0,155,6,[w106,w118,w156,w299,w889]⟩,⟨w846,0,154,7,[w33,w59,w368,w398,w814,w815]⟩,⟨w862,0,155,6,[w120,w132,w355,w400,w725,w826]⟩,⟨w256,0,154,5,[w69,w76,w205,w950,w1027]⟩,⟨w938,11,155,7,[w119,w137,w262,w300,w434,w824]⟩,⟨w563,11,154,5,[w7,w207,w419,w695,w1081]⟩]
def catalogPart9 : List (Bank) := [⟨w286,0,154,6,[w39,w76,w156,w205,w920,w1028]⟩,⟨w256,0,154,5,[w40,w69,w76,w205,w954,w1027]⟩,⟨w847,0,154,7,[w29,w59,w369,w371,w403,w638,w814]⟩,⟨w507,0,156,6,[w27,w75,w406,w442,w747,w769]⟩,⟨w477,22,157,3,[w413,w449,w1091]⟩,⟨w1023,55,160,7,[w192,w193,w213,w415,w819,w975]⟩,⟨w283,33,157,5,[w146,w205,w223,w934,w945]⟩,⟨w845,0,155,7,[w42,w57,w373,w401,w812]⟩]
def catalogPart10 : List (Bank) := [⟨w846,0,154,7,[w33,w368,w398,w814,w843]⟩,⟨w488,0,154,7,[w12,w398,w431,w482,w764]⟩,⟨w284,22,157,6,[w129,w146,w199,w208,w923,w932]⟩,⟨w979,11,154,6,[w7,w385,w419,w706,w819]⟩,⟨w286,0,154,7,[w39,w156,w205,w920,w986,w1028]⟩,⟨w854,0,154,8,[w21,w70,w102,w360,w388,w398,w820]⟩,⟨w538,22,157,5,[w113,w151,w463,w720,w735]⟩,⟨w313,77,160,3,[w907,w909,w1085]⟩]
def catalogPart11 : List (Bank) := [⟨w464,11,154,3,[w425,w446,w1087]⟩,⟨w538,22,157,6,[w113,w151,w429,w720,w735]⟩,⟨w853,0,155,6,[w27,w108,w398,w817,w852]⟩,⟨w488,0,154,4,[w34,w432,w482,w764,w772]⟩,⟨w1057,22,158,8,[w123,w153,w214,w328,w414,w819,w855]⟩,⟨w1024,11,154,8,[w123,w137,w259,w328,w415,w819]⟩,⟨w662,33,154,7,[w97,w158,w595,w628,w638,w650]⟩,⟨w531,11,154,5,[w132,w423,w447,w733,w780]⟩]
def catalogPart12 : List (Bank) := [⟨w285,33,157,6,[w115,w153,w205,w216,w926,w931]⟩,⟨w286,0,154,7,[w39,w115,w205,w920,w986,w999]⟩,⟨w177,0,154,7,[w76,w115,w158,w164,w987,w990]⟩,⟨w256,0,154,6,[w40,w69,w205,w954,w1027]⟩,⟨w649,77,160,3,[w618,w619,w1089]⟩,⟨w955,22,157,7,[w153,w261,w274,w301,w426,w684,w817]⟩,⟨w46,0,154,3,[w1058,w1073,w1084]⟩,⟨w541,0,154,7,[w19,w117,w158,w450,w503,w712,w990]⟩]
def catalogPart13 : List (Bank) := [⟨w256,0,154,6,[w40,w69,w93,w205,w942]⟩,⟨w387,0,154,8,[w37,w122,w156,w327,w831,w887]⟩,⟨w256,0,154,6,[w69,w205,w942,w1027,w1060]⟩,⟨w951,22,158,6,[w119,w153,w296,w300,w434,w736,w816]⟩,⟨w383,33,157,6,[w122,w146,w222,w306,w856,w982]⟩,⟨w847,0,154,7,[w33,w59,w369,w371,w401,w814]⟩,⟨w387,0,154,7,[w37,w101,w122,w156,w346,w887,w920]⟩,⟨w387,0,154,7,[w37,w101,w122,w156,w327,w889,w902]⟩]
def catalogPart14 : List (Bank) := [⟨w286,0,154,7,[w76,w115,w156,w279,w920,w986]⟩,⟨w489,0,154,7,[w12,w33,w401,w431,w765]⟩,⟨w283,33,157,5,[w146,w147,w205,w223,w923,w934]⟩,⟨w1023,55,160,6,[w193,w213,w328,w545,w547,w819]⟩,⟨w387,0,154,7,[w37,w101,w156,w327,w831,w897,w901]⟩,⟨w654,0,154,6,[w122,w132,w602,w633,w1007]⟩,⟨w846,0,154,6,[w33,w59,w368,w398,w772,w814]⟩,⟨w531,11,154,5,[w116,w132,w423,w447,w737]⟩]
def catalogPart15 : List (Bank) := [⟨w506,0,156,5,[w27,w75,w398,w442,w748,w767]⟩,⟨w257,0,154,6,[w36,w69,w77,w208,w941,w1027]⟩,⟨w846,0,154,7,[w33,w59,w368,w372,w398,w1048]⟩,⟨w877,0,155,8,[w24,w100,w120,w158,w401,w817]⟩,⟨w387,0,154,8,[w37,w101,w122,w309,w327,w887]⟩,⟨w565,22,157,5,[w217,w431,w440,w692,w698]⟩,⟨w994,22,157,6,[w178,w195,w212,w440,w707,w814]⟩,⟨w508,0,154,7,[w21,w87,w398,w450,w743,w1032]⟩]
def catalogPart16 : List (Bank) := [⟨w283,33,157,6,[w115,w146,w223,w923,w934]⟩,⟨w1023,55,160,7,[w193,w196,w213,w328,w415,w819]⟩,⟨w739,44,160,7,[w213,w327,w331,w546,w629,w668]⟩,⟨w256,0,154,6,[w40,w69,w76,w205,w1060]⟩,⟨w242,0,154,5,[w45,w200,w237,w1058]⟩,⟨w738,66,160,5,[w326,w545,w546,w666,w668]⟩,⟨w563,11,154,5,[w233,w419,w447,w695,w778]⟩,⟨w507,0,156,6,[w75,w406,w412,w442,w747,w769]⟩]
def catalogPart17 : List (Bank) := [⟨w846,0,154,7,[w33,w59,w368,w398,w811,w814]⟩,⟨w506,0,156,6,[w27,w75,w442,w748,w767]⟩,⟨w531,11,154,6,[w116,w132,w423,w728,w733]⟩,⟨w877,0,155,8,[w120,w158,w337,w401,w711,w817]⟩,⟨w466,11,156,3,[w438,w793]⟩,⟨w938,11,155,7,[w119,w296,w300,w434,w816]⟩,⟨w380,33,158,5,[w146,w225,w326,w857,w943]⟩,⟨w501,11,154,5,[w70,w71,w424,w447,w749,w755]⟩]
def catalogPart18 : List (Bank) := [⟨w538,22,157,5,[w151,w429,w442,w735,w752]⟩,⟨w506,0,156,5,[w75,w398,w442,w757,w767]⟩,⟨w283,33,157,6,[w115,w146,w205,w923,w934]⟩,⟨w759,33,158,7,[w121,w153,w326,w512,w628,w964]⟩,⟨w951,22,158,7,[w119,w296,w300,w434,w816]⟩,⟨w286,0,154,7,[w39,w156,w157,w205,w920,w986]⟩,⟨w853,0,155,7,[w70,w100,w361,w398,w767,w817]⟩,⟨w863,11,154,7,[w136,w352,w421,w633,w819]⟩]
def catalogPart19 : List (Bank) := [⟨w936,55,160,5,[w292,w293,w585,w668,w816]⟩,⟨w506,0,156,5,[w27,w75,w398,w748,w1069]⟩,⟨w937,44,160,6,[w291,w293,w302,w583,w668,w817]⟩,⟨w877,0,155,7,[w105,w120,w158,w337,w401,w726,w817]⟩,⟨w285,33,157,6,[w115,w153,w205,w223]⟩,⟨w506,0,156,5,[w27,w75,w398,w442,w767,w774]⟩,⟨w286,0,154,6,[w39,w76,w115,w156,w205,w986,w992]⟩,⟨w286,0,154,6,[w39,w76,w115,w156,w205,w991]⟩]
def catalogPart20 : List (Bank) := [⟨w387,0,154,7,[w37,w122,w156,w312,w327,w887,w920]⟩,⟨w283,33,157,4,[w147,w231,w923,w934]⟩,⟨w936,55,160,6,[w293,w300,w434,w668,w816]⟩,⟨w938,11,155,7,[w137,w262,w300,w434,w816,w1020]⟩,⟨w253,33,157,5,[w66,w205,w249,w967]⟩,⟨w256,0,154,6,[w69,w93,w205,w942,w1027]⟩,⟨w928,0,155,7,[w23,w72,w100,w361,w406,w742,w817]⟩,⟨w846,0,154,7,[w33,w59,w61,w368,w398,w814]⟩]
def catalogPart21 : List (Bank) := [⟨w525,44,160,4,[w399,w442,w793]⟩,⟨w532,0,154,6,[w117,w132,w400,w450,w728,w732]⟩,⟨w1023,55,160,7,[w192,w193,w213,w328,w389,w415]⟩,⟨w938,11,155,7,[w119,w137,w262,w300,w798,w816]⟩,⟨w531,11,154,6,[w116,w132,w447,w728,w733]⟩,⟨w872,22,158,6,[w119,w436,w719,w816]⟩,⟨w286,0,154,7,[w76,w115,w205,w920,w986,w1061]⟩,⟨w846,0,154,7,[w33,w59,w368,w398,w612,w814]⟩]
def catalogPart22 : List (Bank) := [⟨w846,0,154,7,[w33,w59,w368,w398,w814,w838]⟩,⟨w313,77,160,3,[w298,w906,w907]⟩,⟨w383,33,157,6,[w122,w146,w222,w344,w834,w856]⟩,⟨w863,11,154,6,[w123,w132,w354,w421,w633,w1006]⟩,⟨w245,33,159,3,[w204,w226,w1093]⟩,⟨w191,0,154,6,[w107,w122,w155,w977,w980]⟩,⟨w466,11,156,3,[w437,w438,w1089]⟩,⟨w237,33,157,3,[w200,w228]⟩]
def catalogPart23 : List (Bank) := [⟨w541,0,154,8,[w19,w77,w117,w158,w401,w450]⟩,⟨w845,0,155,6,[w42,w57,w373,w401,w762,w812]⟩,⟨w861,11,155,6,[w119,w132,w356,w396,w725]⟩,⟨w1004,22,158,7,[w68,w192,w247,w328,w418,w819]⟩,⟨w471,11,154,5,[w6,w447,w469,w788]⟩,⟨w531,11,154,6,[w132,w133,w423,w447,w733]⟩,⟨w846,0,154,7,[w33,w368,w372,w386,w398,w814]⟩,⟨w286,0,154,7,[w39,w156,w205,w265,w920,w986]⟩]
def catalogPart24 : List (Bank) := [⟨w286,0,154,7,[w76,w115,w156,w920,w986,w992]⟩,⟨w286,0,154,7,[w76,w156,w205,w920,w942,w986]⟩,⟨w854,0,154,8,[w21,w70,w102,w360,w398,w820,w1025]⟩,⟨w846,0,154,7,[w33,w59,w368,w398,w814,w833]⟩,⟨w938,11,155,7,[w119,w300,w434,w725,w816,w860]⟩,⟨w569,11,154,7,[w65,w207,w418,w447,w749,w1037]⟩,⟨w489,0,154,7,[w12,w31,w402,w431,w765]⟩,⟨w508,0,154,7,[w21,w70,w87,w398,w450,w743]⟩]
def catalogPart25 : List (Bank) := [⟨w567,0,154,7,[w12,w203,w240,w406,w431,w764]⟩,⟨w506,0,156,5,[w27,w75,w398,w443,w748,w767]⟩,⟨w846,0,154,7,[w33,w59,w372,w398,w609,w814]⟩,⟨w846,0,154,7,[w59,w368,w372,w398,w482,w814]⟩,⟨w846,0,154,7,[w59,w368,w372,w376,w398,w814]⟩,⟨w258,0,154,6,[w72,w88,w205,w940,w1033]⟩,⟨w664,0,154,7,[w18,w101,w122,w158,w594,w629,w988]⟩,⟨w46,0,154,3,[w11,w45,w1084]⟩]
def catalogPart26 : List (Bank) := [⟨w577,0,154,7,[w117,w137,w408,w453,w560,w728]⟩,⟨w664,0,154,7,[w101,w143,w158,w592,w608,w629]⟩,⟨w265,44,160,4,[w198,w205,w959]⟩,⟨w554,99,161,3,[w425,w789]⟩,⟨w488,0,154,6,[w1,w33,w398,w431,w772]⟩,⟨w664,0,154,7,[w18,w101,w122,w158,w592,w593,w629,w638]⟩,⟨w285,33,157,7,[w115,w153,w154,w216,w924,w931]⟩,⟨w380,33,158,6,[w121,w146,w225,w857,w935]⟩]
def catalogPart27 : List (Bank) := [⟨w353,0,154,7,[w40,w69,w101,w327,w345,w864]⟩,⟨w286,0,154,7,[w39,w76,w115,w175,w205,w920]⟩,⟨w357,66,160,5,[w225,w326,w883,w910]⟩,⟨w938,11,155,7,[w119,w262,w300,w434,w816,w1011]⟩,⟨w256,0,154,6,[w40,w93,w205,w942,w1027]⟩,⟨w256,0,154,6,[w40,w205,w250,w942,w1027]⟩,⟨w283,33,157,6,[w115,w146,w223,w934,w945]⟩,⟨w846,0,154,7,[w59,w368,w372,w398,w814,w837]⟩]
def catalogPart28 : List (Bank) := [⟨w505,22,157,5,[w67,w442,w496,w790]⟩,⟨w567,0,154,7,[w12,w28,w203,w431,w548,w764]⟩,⟨w256,0,154,6,[w40,w69,w76,w205,w1036]⟩,⟨w662,33,154,7,[w97,w121,w158,w628,w661]⟩,⟨w571,0,154,8,[w15,w72,w77,w406,w450,w745]⟩,⟨w506,0,156,6,[w75,w398,w442,w767,w774]⟩,⟨w508,0,154,7,[w70,w77,w90,w398,w450,w743]⟩,⟨w936,55,160,5,[w292,w293,w300,w434,w816,w912]⟩]
def catalogPart29 : List (Bank) := [⟨w506,0,156,5,[w27,w75,w442,w443,w748,w767]⟩,⟨w861,11,155,5,[w132,w356,w436,w776,w816]⟩,⟨w872,22,158,5,[w119,w151,w605,w719,w816]⟩,⟨w564,0,154,6,[w7,w211,w405,w450,w691,w778]⟩,⟨w284,22,157,6,[w117,w146,w199,w229,w932]⟩,⟨w842,22,157,5,[w394,w448,w636,w812,w1054]⟩,⟨w506,0,156,5,[w83,w398,w442,w748,w767]⟩,⟨w861,11,155,5,[w119,w132,w605,w725,w816]⟩]
def catalogPart30 : List (Bank) := [⟨w287,0,154,7,[w35,w79,w117,w156,w254,w986]⟩,⟨w569,11,154,6,[w207,w447,w492,w749,w1037]⟩,⟨w646,0,154,7,[w30,w58,w610,w624,w625]⟩,⟨w1004,22,158,7,[w68,w192,w212,w418,w819]⟩,⟨w488,0,154,7,[w12,w33,w431,w482,w764]⟩,⟨w477,22,157,3,[w413,w786]⟩,⟨w256,0,154,6,[w40,w69,w76,w197,w942]⟩,⟨w853,0,155,7,[w27,w70,w100,w361,w497,w817]⟩]
def catalogPart31 : List (Bank) := [⟨w380,33,158,6,[w121,w146,w225,w857,w943]⟩,⟨w759,33,158,7,[w121,w153,w221,w512,w925]⟩,⟨w283,33,157,6,[w115,w146,w267,w923,w934]⟩,⟨w284,22,157,7,[w117,w146,w208,w923,w932,w934]⟩,⟨w858,55,160,5,[w391,w436,w622,w816]⟩,⟨w283,33,157,6,[w146,w205,w923,w934,w945]⟩,⟨w524,55,160,3,[w438,w793]⟩,⟨w936,55,160,6,[w293,w300,w585,w668,w816]⟩]
def catalogPart32 : List (Bank) := [⟨w574,55,160,7,[w207,w219,w417,w447,w696]⟩,⟨w380,33,158,6,[w225,w326,w365,w857,w922]⟩,⟨w488,0,154,7,[w33,w431,w764,w772,w1063]⟩,⟨w242,0,154,5,[w45,w954,w972,w1058]⟩,⟨w245,33,159,3,[w204,w959]⟩,⟨w951,22,158,7,[w153,w296,w300,w434,w719,w816]⟩,⟨w556,88,161,4,[w404,w789,w800]⟩,⟨w846,0,154,7,[w59,w368,w372,w398,w764,w814]⟩]
def catalogPart33 : List (Bank) := [⟨w488,0,154,6,[w12,w431,w764,w772,w1063]⟩,⟨w556,88,161,4,[w404,w431,w789]⟩,⟨w285,33,157,7,[w115,w153,w216,w926,w931]⟩,⟨w508,0,154,7,[w77,w87,w398,w450,w743,w746]⟩,⟨w508,0,154,7,[w77,w398,w450,w497,w743,w746]⟩,⟨w286,0,154,7,[w76,w156,w205,w920,w1028]⟩,⟨w256,0,154,6,[w69,w205,w942,w1027,w1075]⟩,⟨w387,0,154,8,[w122,w156,w309,w327,w339,w831,w887]⟩]
def catalogPart34 : List (Bank) := [⟨w286,0,154,7,[w39,w76,w115,w156,w986,w991]⟩,⟨w382,33,154,7,[w98,w121,w156,w890,w891]⟩,⟨w561,11,154,5,[w202,w446,w554,w789]⟩,⟨w994,22,157,6,[w178,w195,w212,w591,w915]⟩,⟨w466,11,156,3,[w792,w793,w1089]⟩,⟨w245,33,159,3,[w959,w968,w1085]⟩,⟨w1023,55,160,6,[w193,w213,w545,w819,w975]⟩,⟨w951,22,158,6,[w119,w153,w296,w300,w434,w816,w911]⟩]
def catalogPart35 : List (Bank) := [⟨w876,22,157,6,[w120,w151,w341,w428,w735,w836]⟩,⟨w383,33,157,7,[w122,w146,w222,w344,w834]⟩,⟨w571,0,154,7,[w15,w72,w450,w504,w550,w686,w743]⟩,⟨w574,55,160,6,[w207,w213,w557,w696,w962]⟩,⟨w645,0,154,5,[w58,w62,w612,w637]⟩,⟨w265,44,160,4,[w198,w206,w959,w967]⟩,⟨w853,0,155,6,[w70,w94,w100,w361,w398,w817]⟩,⟨w507,0,156,6,[w27,w75,w406,w442,w747,w770]⟩]
def catalogPart36 : List (Bank) := [⟨w235,0,154,5,[w205,w958,w1079,w1082]⟩,⟨w271,0,154,5,[w131,w205,w934,w1008,w1076]⟩,⟨w938,11,155,6,[w119,w137,w296,w300,w816,w824]⟩,⟨w541,0,154,7,[w19,w77,w158,w450,w515,w712,w990]⟩,⟨w576,11,154,7,[w137,w207,w417,w447,w733,w780]⟩,⟨w569,11,154,6,[w72,w418,w447,w492,w750]⟩,⟨w840,11,154,7,[w50,w51,w375,w444,w813]⟩,⟨w877,0,155,7,[w120,w158,w594,w711,w817]⟩]
def catalogPart37 : List (Bank) := [⟨w506,0,156,4,[w83,w443,w748,w767]⟩,⟨w477,22,157,3,[w449,w806]⟩,⟨w464,11,154,3,[w446,w803]⟩,⟨w264,66,160,3,[w204,w959]⟩,⟨w1023,55,160,7,[w192,w193,w213,w328,w415,w975]⟩,⟨w359,55,160,6,[w198,w225,w328,w878,w881]⟩,⟨w846,0,154,7,[w33,w59,w368,w372,w814,w838]⟩,⟨w563,11,154,6,[w7,w233,w419,w695,w778]⟩]
def catalogPart38 : List (Bank) := [⟨w383,33,157,7,[w122,w146,w222,w366,w834,w856]⟩,⟨w563,11,154,6,[w7,w233,w447,w695,w778]⟩,⟨w574,55,160,6,[w213,w417,w695,w696,w966]⟩,⟨w284,22,157,7,[w117,w146,w199,w923,w932,w934]⟩,⟨w177,0,154,7,[w20,w76,w115,w158,w164,w990]⟩,⟨w283,33,157,6,[w115,w146,w923,w934,w1000]⟩,⟨w283,33,157,6,[w115,w147,w223,w923,w934]⟩,⟨w568,22,159,6,[w212,w418,w447,w695,w701]⟩]
def catalogPart39 : List (Bank) := [⟨w574,55,160,6,[w207,w213,w417,w558,w696]⟩,⟨w936,55,160,6,[w293,w300,w434,w669,w816]⟩,⟨w323,0,155,7,[w38,w99,w156,w299,w889]⟩,⟨w574,55,160,6,[w213,w417,w447,w558,w696]⟩,⟨w738,66,160,6,[w326,w546,w628,w666,w668]⟩,⟨w861,11,155,6,[w356,w436,w725,w816,w859]⟩,⟨w286,0,154,7,[w39,w115,w156,w168,w920,w986]⟩,⟨w501,11,154,6,[w70,w71,w424,w447,w755]⟩]
def catalogPart40 : List (Bank) := [⟨w997,0,154,8,[w28,w166,w280,w325,w349,w406,w814]⟩,⟨w565,22,157,6,[w203,w212,w440,w556,w692]⟩,⟨w846,0,154,7,[w33,w368,w372,w398,w772,w814]⟩,⟨w846,0,154,7,[w33,w368,w372,w398,w764,w814]⟩,⟨w569,11,154,7,[w72,w207,w447,w688,w749,w948]⟩,⟨w494,22,159,3,[w438,w793]⟩,⟨w498,11,156,6,[w435,w438,w756,w757,w797]⟩,⟨w565,22,157,6,[w203,w217,w431,w440,w692]⟩]
def catalogPart41 : List (Bank) := [⟨w256,0,154,6,[w40,w205,w942,w954,w1027]⟩,⟨w874,11,155,7,[w158,w343,w364,w436,w716,w816]⟩,⟨w877,0,155,8,[w24,w120,w158,w337,w401,w817]⟩,⟨w489,0,154,7,[w31,w402,w431,w765,w771]⟩,⟨w578,22,159,7,[w207,w416,w447,w696,w736]⟩,⟨w506,0,156,6,[w75,w442,w748,w757,w767]⟩,⟨w256,0,154,6,[w69,w205,w942,w950,w1027]⟩,⟨w472,0,154,6,[w6,w8,w397,w450,w785]⟩]
def catalogPart42 : List (Bank) := [⟨w237,33,157,3,[w228,w972]⟩,⟨w525,44,160,4,[w399,w790,w793]⟩,⟨w846,0,154,7,[w59,w368,w372,w398,w641,w814]⟩,⟨w488,0,154,6,[w12,w431,w764,w772,w811]⟩,⟨w488,0,154,6,[w12,w398,w431,w772,w1063]⟩,⟨w937,44,160,7,[w293,w301,w407,w668,w817,w821]⟩,⟨w921,22,157,7,[w295,w586,w675,w812]⟩,⟨w646,0,154,7,[w58,w611,w638,w1049]⟩]
def catalogPart43 : List (Bank) := [⟨w286,0,154,7,[w115,w156,w168,w205,w920,w986]⟩,⟨w579,22,157,8,[w117,w153,w208,w214,w410,w450]⟩,⟨w256,0,154,6,[w40,w69,w76,w205,w950]⟩,⟨w256,0,154,6,[w40,w69,w76,w205,w954]⟩,⟨w846,0,154,7,[w33,w59,w368,w398,w764,w814]⟩,⟨w846,0,154,7,[w33,w59,w368,w398,w814,w837]⟩,⟨w507,0,156,7,[w23,w75,w406,w442,w769,w1092]⟩,⟨w382,33,154,7,[w98,w121,w156,w890,w922]⟩]
def catalogPart44 : List (Bank) := [⟨w353,0,154,7,[w40,w69,w101,w327,w942]⟩,⟨w861,11,155,6,[w119,w436,w530,w816]⟩,⟨w576,11,154,7,[w137,w207,w417,w447,w699,w728]⟩,⟨w488,0,154,6,[w33,w398,w431,w478,w764]⟩,⟨w846,0,154,7,[w33,w368,w398,w641,w814]⟩,⟨w387,0,154,8,[w37,w122,w327,w887,w920]⟩,⟨w875,11,154,8,[w123,w340,w420,w647,w819]⟩,⟨w654,0,154,7,[w132,w598,w603,w629,w633]⟩]
def catalogPart45 : List (Bank) := [⟨w46,0,154,3,[w11,w1058]⟩,⟨w191,0,154,7,[w55,w101,w122,w155,w977,w1026]⟩,⟨w738,66,160,5,[w221,w326,w545,w546,w673]⟩,⟨w488,0,154,5,[w12,w33,w431,w432,w764,w772]⟩,⟨w979,11,154,6,[w7,w192,w419,w706,w783,w819]⟩,⟨w861,11,155,5,[w132,w356,w436,w816,w1014]⟩,⟨w936,55,160,5,[w293,w585,w668,w816,w914]⟩,⟨w387,0,154,7,[w37,w101,w156,w317,w327,w831,w897]⟩]
def catalogPart46 : List (Bank) := [⟨w576,11,154,7,[w137,w207,w417,w558,w681,w780]⟩,⟨w541,0,154,7,[w19,w77,w158,w450,w515,w714,w744]⟩,⟨w531,11,154,6,[w132,w447,w733,w780,w1013]⟩,⟨w286,0,154,6,[w39,w76,w156,w279,w920,w1028]⟩,⟨w541,0,154,7,[w19,w77,w161,w452,w712,w714]⟩,⟨w381,22,158,6,[w150,w199,w334,w855,w922]⟩,⟨w861,11,155,5,[w356,w436,w523,w725,w859]⟩,⟨w313,77,160,3,[w298,w303,w1093]⟩]
def catalogPart47 : List (Bank) := [⟨w951,22,158,6,[w119,w153,w296,w300,w816,w824]⟩,⟨w759,33,158,6,[w121,w153,w333,w547,w628]⟩,⟨w846,0,154,6,[w33,w368,w372,w491,w838]⟩,⟨w383,33,157,6,[w122,w146,w222,w344,w834,w934]⟩,⟨w318,22,158,5,[w119,w146,w304,w1086]⟩,⟨w256,0,154,5,[w40,w69,w241,w942,w1075]⟩,⟨w846,0,154,6,[w33,w372,w398,w772,w1048]⟩,⟨w569,11,154,6,[w72,w207,w688,w948,w1039]⟩]
def catalogPart48 : List (Bank) := [⟨w501,11,154,5,[w71,w424,w447,w749,w755,w1038]⟩,⟨w662,33,154,6,[w121,w182,w595,w596,w628,w658]⟩,⟨w951,22,158,6,[w119,w296,w300,w719,w824]⟩,⟨w286,0,154,7,[w39,w156,w169,w205,w920,w1028]⟩,⟨w284,22,157,6,[w129,w146,w199,w208,w923,w934]⟩,⟨w283,33,157,5,[w147,w205,w223,w923,w971]⟩,⟨w256,0,154,5,[w69,w205,w942,w950,w1075]⟩,⟨w532,0,154,6,[w117,w132,w400,w460,w732,w781]⟩]
def catalogPart49 : List (Bank) := [⟨w648,0,154,6,[w70,w91,w101,w606,w608,w629]⟩,⟨w775,33,157,7,[w122,w215,w327,w511,w542,w629,w656]⟩,⟨w538,22,157,6,[w151,w442,w735,w752,w1041]⟩,⟨w489,0,154,6,[w12,w33,w433,w765,w771]⟩,⟨w862,0,155,6,[w135,w355,w400,w725,w826]⟩,⟨w488,0,154,5,[w12,w34,w398,w431,w764,w772]⟩,⟨w877,0,155,7,[w105,w120,w158,w337,w516,w817]⟩,⟨w664,0,154,7,[w104,w122,w158,w593,w607,w629]⟩]
def catalogPart50 : List (Bank) := [⟨w286,0,154,6,[w85,w156,w205,w920,w1028]⟩,⟨w853,0,155,6,[w70,w94,w110,w361,w398,w817]⟩,⟨w846,0,154,6,[w368,w372,w398,w641,w833]⟩,⟨w380,33,158,6,[w121,w225,w326,w935,w960]⟩,⟨w64,0,154,5,[w56,w58,w1047,w1050]⟩,⟨w847,0,154,8,[w59,w369,w371,w401,w638,w814,w1051]⟩,⟨w938,11,155,6,[w119,w137,w296,w300,w434,w816]⟩,⟨w283,33,157,5,[w115,w146,w205,w223,w923,w934]⟩]
def catalogPart51 : List (Bank) := [⟨w571,0,154,7,[w15,w72,w77,w450,w550,w743,w940]⟩,⟨w488,0,154,5,[w12,w33,w398,w431,w774,w1063]⟩,⟨w875,11,154,7,[w96,w123,w158,w343,w520,w819]⟩,⟨w569,11,154,6,[w65,w72,w207,w459,w756]⟩,⟨w663,0,155,6,[w25,w99,w118,w613,w627,w657]⟩,⟨w576,11,154,7,[w137,w207,w417,w447,w699,w780]⟩,⟨w877,0,155,7,[w24,w100,w158,w516,w817,w850]⟩,⟨w662,33,154,6,[w121,w158,w182,w597,w628]⟩]
def catalogPart52 : List (Bank) := [⟨w874,11,155,6,[w119,w158,w509,w796,w816]⟩,⟨w537,11,154,6,[w116,w158,w447,w717,w758]⟩,⟨w569,11,154,6,[w72,w207,w447,w492,w500]⟩,⟨w506,0,156,5,[w27,w398,w442,w774,w794]⟩,⟨w537,11,154,6,[w158,w160,w447,w493,w717]⟩,⟨w874,11,155,6,[w158,w509,w543,w716,w816]⟩,⟨w664,0,154,7,[w101,w122,w143,w158,w594,w629]⟩,⟨w569,11,154,7,[w65,w72,w207,w418,w749,w788]⟩]
def catalogPart53 : List (Bank) := [⟨w938,11,155,7,[w119,w137,w300,w573,w798,w816]⟩,⟨w507,0,156,6,[w75,w412,w442,w769,w1035]⟩,⟨w664,0,154,7,[w101,w122,w158,w634,w638,w659]⟩,⟨w571,0,154,7,[w72,w77,w406,w450,w483,w745]⟩,⟨w563,11,154,6,[w207,w447,w778,w962,w1079]⟩,⟨w846,0,154,7,[w33,w59,w368,w376,w398,w814]⟩,⟨w938,11,155,7,[w119,w137,w314,w434,w816]⟩,⟨w323,0,155,7,[w118,w156,w299,w889,w1062]⟩]
def catalogPart54 : List (Bank) := [⟨w876,22,157,6,[w120,w151,w604,w636,w983,w1021]⟩,⟨w256,0,154,7,[w40,w69,w205,w942]⟩,⟨w488,0,154,7,[w12,w33,w398,w772]⟩,⟨w488,0,154,7,[w12,w398,w764,w772]⟩,⟨w506,0,156,7,[w27,w75,w748,w767]⟩,⟨w861,11,155,7,[w119,w356,w436,w725]⟩,⟨w283,33,157,7,[w115,w146,w923,w934]⟩,⟨w380,33,158,7,[w121,w225,w857,w922]⟩]
def catalogPart55 : List (Bank) := [⟨w565,22,157,7,[w212,w431,w692,w698]⟩,⟨w565,22,157,7,[w212,w431,w440,w698]⟩,⟨w574,55,160,7,[w207,w213,w447,w696]⟩,⟨w936,55,160,7,[w300,w434,w668,w816]⟩,⟨w488,0,154,6,[w0,w12,w33,w431,w764]⟩,⟨w464,11,154,3,[w425,w789]⟩,⟨w1023,55,160,7,[w2,w193,w213,w328,w415,w819]⟩,⟨w649,77,160,3,[w619,w626]⟩]
def catalogPart56 : List (Bank) := [⟨w237,33,157,3,[w200,w957]⟩,⟨w494,22,159,3,[w437,w792]⟩,⟨w465,0,154,4,[w397,w789,w800]⟩,⟨w256,0,154,6,[w10,w69,w205,w942,w1027]⟩,⟨w994,22,157,6,[w178,w195,w212,w325,w440,w814]⟩,⟨w506,0,156,6,[w27,w75,w748,w767,w790]⟩,⟨w861,11,155,6,[w119,w132,w356,w436,w737]⟩,⟨w861,11,155,6,[w119,w132,w356,w436,w1013]⟩]
def catalogPart57 : List (Bank) := [⟨w506,0,156,6,[w27,w75,w748,w767,w811]⟩,⟨w506,0,156,6,[w27,w75,w748,w767,w1069]⟩,⟨w563,11,154,6,[w7,w447,w695,w778,w788]⟩,⟨w565,22,157,6,[w212,w440,w692,w698,w969]⟩,⟨w938,11,155,7,[w119,w137,w262,w434,w727]⟩,⟨w380,33,158,6,[w121,w146,w225,w857,w1003]⟩,⟨w1023,55,160,7,[w192,w193,w213,w415,w819,w881]⟩,⟨w467,11,156,4,[w438,w791,w797]⟩]
def catalogPart58 : List (Bank) := [⟨w501,11,154,6,[w65,w70,w447,w755,w779]⟩,⟨w256,0,154,6,[w40,w69,w76,w942,w1075]⟩,⟨w247,33,159,4,[w204,w962,w963]⟩,⟨w568,22,159,6,[w207,w447,w695,w696,w805]⟩,⟨w478,22,157,4,[w441,w786,w800]⟩,⟨w554,99,161,3,[w446,w803]⟩,⟨w846,0,154,7,[w33,w59,w372,w398,w643,w814]⟩,⟨w488,0,154,6,[w12,w33,w431,w482,w772]⟩]
def catalogPart59 : List (Bank) := [⟨w256,0,154,6,[w40,w69,w76,w250,w942]⟩,⟨w256,0,154,6,[w40,w69,w76,w942,w967]⟩,⟨w283,33,157,6,[w115,w146,w923,w934,w961]⟩,⟨w245,33,159,3,[w226,w968]⟩,⟨w506,0,156,6,[w27,w75,w398,w480,w748]⟩,⟨w471,11,154,5,[w447,w778,w788,w1080]⟩,⟨w563,11,154,6,[w419,w447,w695,w778,w1079]⟩,⟨w936,55,160,6,[w292,w585,w668,w816]⟩]
def catalogPart60 : List (Bank) := [⟨w253,33,157,5,[w205,w944,w967,w1043]⟩,⟨w738,66,160,6,[w326,w545,w666,w668]⟩,⟨w531,11,154,6,[w132,w447,w728,w733,w788]⟩,⟨w531,11,154,6,[w132,w133,w447,w728,w733]⟩,⟨w951,22,158,7,[w153,w262,w292,w434,w719,w816]⟩,⟨w283,33,157,6,[w146,w205,w923,w934,w967]⟩,⟨w682,77,160,5,[w298,w581,w618,w671]⟩,⟨w936,55,160,6,[w293,w300,w434,w582,w816]⟩]
def catalogPart61 : List (Bank) := [⟨w738,66,160,6,[w221,w326,w546,w628,w673]⟩,⟨w574,55,160,6,[w207,w213,w447,w458,w696]⟩,⟨w936,55,160,6,[w293,w300,w668,w816,w912]⟩,⟨w682,77,160,5,[w581,w626,w671,w909]⟩,⟨w566,22,157,7,[w214,w431,w440,w693,w697]⟩,⟨w1057,22,158,8,[w111,w153,w214,w518,w819]⟩,⟨w875,11,154,8,[w96,w158,w342,w362,w420]⟩,⟨w738,66,160,6,[w326,w546,w628,w668,w705]⟩]
def catalogPart62 : List (Bank) := [⟨w646,0,154,7,[w30,w58,w611,w624,w639]⟩,⟨w489,0,154,7,[w12,w31,w402,w431,w771]⟩,⟨w936,55,160,6,[w300,w434,w668,w816,w912]⟩,⟨w488,0,154,6,[w33,w34,w398,w431,w772]⟩,⟨w47,0,154,4,[w44,w1058,w1072]⟩,⟨w501,11,154,6,[w70,w71,w447,w749,w755]⟩,⟨w497,11,156,5,[w437,w757,w793,w1045]⟩,⟨w846,0,154,7,[w33,w368,w372,w398,w643,w814]⟩]
def catalogPart63 : List (Bank) := [⟨w872,22,158,6,[w119,w151,w436,w737]⟩,⟨w1004,22,158,7,[w68,w212,w328,w418,w696,w819]⟩,⟨w994,22,157,7,[w178,w212,w325,w440,w707,w814]⟩,⟨w846,0,154,7,[w33,w368,w372,w398,w838]⟩,⟨w275,33,159,5,[w114,w226,w264,w959]⟩,⟨w488,0,154,6,[w33,w398,w431,w772,w774]⟩,⟨w501,11,154,6,[w70,w424,w755,w779]⟩,⟨w256,0,154,6,[w40,w69,w205,w942,w1036]⟩]
def catalogPart64 : List (Bank) := [⟨w286,0,154,7,[w39,w156,w205,w253,w920,w986]⟩,⟨w489,0,154,7,[w31,w401,w431,w478,w765,w771]⟩,⟨w1057,22,158,8,[w153,w214,w328,w518,w819]⟩,⟨w1057,22,158,8,[w153,w266,w328,w414,w819]⟩,⟨w283,33,157,6,[w115,w146,w223,w934,w935]⟩,⟨w506,0,156,6,[w75,w398,w748,w767,w811]⟩,⟨w508,0,154,7,[w70,w77,w90,w450,w743,w746]⟩,⟨w283,33,157,6,[w115,w146,w223,w934,w961]⟩]
def catalogPart65 : List (Bank) := [⟨w358,44,160,6,[w198,w225,w327,w878,w882]⟩,⟨w488,0,154,6,[w12,w398,w764,w772,w800]⟩,⟨w488,0,154,6,[w12,w398,w432,w764,w772]⟩,⟨w876,22,157,7,[w120,w151,w355,w428,w636,w836]⟩,⟨w876,22,157,7,[w120,w151,w355,w636,w817,w835]⟩,⟨w565,22,157,6,[w212,w217,w431,w440,w698]⟩,⟨w507,0,156,7,[w27,w75,w406,w747,w769]⟩,⟨w507,0,156,7,[w27,w75,w442,w747,w769]⟩]
def catalogPart66 : List (Bank) := [⟨w383,33,157,7,[w122,w146,w222,w306,w344,w856]⟩,⟨w565,22,157,6,[w212,w431,w440,w698,w969]⟩,⟨w353,0,154,7,[w69,w101,w308,w327,w864,w1027]⟩,⟨w488,0,154,6,[w12,w398,w431,w482,w772]⟩,⟨w285,33,157,7,[w115,w153,w205,w926,w931]⟩,⟨w191,0,154,7,[w55,w101,w122,w183,w977,w980]⟩,⟨w876,22,157,7,[w120,w355,w428,w636,w983]⟩,⟨w383,33,157,7,[w122,w222,w306,w856,w982]⟩]
def catalogPart67 : List (Bank) := [⟨w877,0,155,8,[w100,w144,w158,w337,w401]⟩,⟨w538,22,157,6,[w151,w429,w735,w752]⟩,⟨w286,0,154,7,[w76,w156,w175,w205,w920,w986]⟩,⟨w489,0,154,7,[w12,w13,w401,w431,w765,w771]⟩,⟨w862,0,155,7,[w132,w355,w400,w725,w731,w817]⟩,⟨w283,33,157,6,[w146,w205,w223,w934,w1022]⟩,⟨w489,0,154,7,[w12,w402,w431,w765,w771]⟩,⟨w286,0,154,7,[w85,w115,w205,w920,w986]⟩]
def catalogPart68 : List (Bank) := [⟨w286,0,154,7,[w115,w156,w205,w920,w986,w1036]⟩,⟨w286,0,154,7,[w39,w76,w115,w156,w934,w986]⟩,⟨w506,0,156,6,[w27,w75,w442,w767,w774]⟩,⟨w488,0,154,6,[w12,w33,w431,w764,w811]⟩,⟨w488,0,154,6,[w12,w33,w431,w432,w764]⟩,⟨w488,0,154,6,[w12,w33,w431,w478,w764]⟩,⟨w1024,11,154,8,[w123,w137,w259,w415,w590,w819]⟩,⟨w567,0,154,7,[w12,w28,w431,w764,w952]⟩]
def catalogPart69 : List (Bank) := [⟨w569,11,154,7,[w65,w72,w207,w418,w447,w499]⟩,⟨w569,11,154,7,[w65,w207,w418,w447,w749,w805]⟩,⟨w569,11,154,7,[w65,w207,w252,w418,w447,w749]⟩,⟨w861,11,155,6,[w119,w436,w737,w816]⟩,⟨w1024,11,154,8,[w123,w259,w590,w674,w819]⟩,⟨w286,0,154,7,[w39,w76,w115,w205,w991]⟩,⟨w740,66,154,7,[w126,w326,w628,w674,w892]⟩,⟨w243,0,154,6,[w11,w43,w200,w201,w1059]⟩]
def catalogPart70 : List (Bank) := [⟨w489,0,154,7,[w12,w31,w401,w431,w765,w1071]⟩,⟨w1005,11,154,8,[w179,w273,w328,w418,w819]⟩,⟨w506,0,156,6,[w75,w398,w757,w767]⟩,⟨w286,0,154,7,[w76,w115,w156,w927,w986]⟩,⟨w488,0,154,6,[w12,w398,w431,w764,w774]⟩,⟨w191,0,154,7,[w55,w101,w122,w155,w977,w992]⟩,⟨w465,0,154,4,[w397,w431,w789]⟩,⟨w488,0,154,6,[w12,w398,w431,w478,w764]⟩]
def catalogPart71 : List (Bank) := [⟨w571,0,154,8,[w77,w238,w406,w450,w743]⟩,⟨w845,0,155,7,[w57,w613,w762,w812]⟩,⟨w191,0,154,6,[w41,w55,w101,w122,w977]⟩,⟨w653,66,154,5,[w127,w132,w599,w600,w616]⟩,⟨w738,66,160,5,[w221,w326,w330,w545,w546,w628]⟩,⟨w488,0,154,5,[w12,w33,w764,w772,w799]⟩,⟨w938,11,155,6,[w119,w137,w262,w300,w530,w816,w1011]⟩,⟨w936,55,160,5,[w292,w293,w300,w582,w824]⟩]
def catalogPart72 : List (Bank) := [⟨w936,55,160,5,[w292,w293,w300,w824,w908]⟩,⟨w936,55,160,5,[w292,w293,w300,w824,w912]⟩,⟨w936,55,160,5,[w292,w293,w300,w824,w913]⟩,⟨w955,22,157,7,[w120,w153,w244,w261,w301,w823,w916]⟩,⟨w846,0,154,6,[w33,w59,w368,w372,w838,w839]⟩,⟨w321,44,157,5,[w130,w146,w891,w893,w904]⟩,⟨w936,55,160,5,[w292,w293,w434,w669,w913]⟩,⟨w936,55,160,5,[w292,w293,w582,w585,w816]⟩]
def catalogPart73 : List (Bank) := [⟨w563,11,154,5,[w7,w470,w553,w695,w778]⟩,⟨w936,55,160,5,[w292,w293,w585,w791,w816]⟩,⟨w973,99,161,4,[w289,w623,w667,w813]⟩,⟨w277,22,159,5,[w116,w230,w263,w933,w959]⟩,⟨w759,33,158,6,[w121,w153,w278,w326,w512,w628,w1001]⟩,⟨w738,66,160,5,[w333,w545,w546,w582,w628]⟩,⟨w829,11,154,4,[w4,w393,w446,w632]⟩,⟨w738,66,160,5,[w221,w326,w545,w546,w628,w705]⟩]
def catalogPart74 : List (Bank) := [⟨w863,11,154,6,[w123,w132,w354,w730,w819,w827]⟩,⟨w563,11,154,5,[w7,w419,w447,w695,w783,w1079]⟩,⟨w563,11,154,5,[w7,w419,w447,w695,w783,w1081]⟩,⟨w738,66,160,5,[w333,w545,w546,w628,w702]⟩,⟨w738,66,160,5,[w333,w545,w546,w628,w705]⟩,⟨w775,33,157,7,[w122,w153,w332,w490,w511,w629,w708]⟩,⟨w738,66,160,5,[w333,w545,w546,w628,w879]⟩,⟨w563,11,154,5,[w7,w233,w419,w695,w1081]⟩]
def catalogPart75 : List (Bank) := [⟨w563,11,154,5,[w7,w419,w447,w468,w695]⟩,⟨w979,11,154,6,[w7,w192,w419,w706,w905]⟩,⟨w1023,55,160,6,[w192,w193,w590,w668,w704,w819]⟩,⟨w1023,55,160,6,[w192,w193,w590,w668,w886]⟩,⟨w861,11,155,5,[w119,w356,w436,w859,w1013]⟩,⟨w861,11,155,5,[w119,w356,w605,w725,w859]⟩,⟨w258,0,154,6,[w16,w74,w76,w251,w940,w1031]⟩,⟨w380,33,158,5,[w121,w225,w365,w857,w1003]⟩]
def catalogPart76 : List (Bank) := [⟨w938,11,155,6,[w119,w262,w316,w585,w725,w816]⟩,⟨w936,55,160,5,[w292,w585,w668,w816,w912]⟩,⟨w759,33,158,6,[w121,w326,w512,w655,w666,w922]⟩,⟨w563,11,154,5,[w207,w419,w695,w1079,w1081]⟩,⟨w861,11,155,5,[w356,w391,w436,w725,w859]⟩,⟨w936,55,160,5,[w293,w297,w300,w816,w824]⟩,⟨w383,33,157,6,[w146,w149,w222,w344,w834,w856]⟩,⟨w863,11,154,6,[w132,w352,w354,w389,w521]⟩]
def catalogPart77 : List (Bank) := [⟨w861,11,155,5,[w132,w356,w436,w776,w859]⟩,⟨w1023,55,160,6,[w193,w213,w328,w545,w704,w819]⟩,⟨w1057,22,158,7,[w111,w153,w214,w328,w518,w819,w948]⟩,⟨w842,22,157,5,[w377,w394,w621,w636,w812]⟩,⟨w489,0,154,6,[w12,w31,w431,w765,w771,w808]⟩,⟨w861,11,155,5,[w132,w356,w776,w816,w1013]⟩,⟨w759,33,158,7,[w153,w221,w326,w512,w628,w1019]⟩,⟨w380,33,158,5,[w146,w225,w365,w857,w943]⟩]
def catalogPart78 : List (Bank) := [⟨w1057,22,158,7,[w111,w153,w214,w518,w589,w679,w819]⟩,⟨w1023,55,160,6,[w193,w213,w545,w703,w819]⟩,⟨w974,55,161,5,[w290,w620,w668,w672,w813]⟩,⟨w873,22,158,6,[w151,w354,w356,w520,w719,w819]⟩,⟨w531,11,154,5,[w132,w423,w529,w733,w780]⟩,⟨w863,11,154,6,[w132,w354,w384,w421,w633,w1006]⟩,⟨w387,0,154,7,[w37,w101,w156,w327,w831,w897,w1030]⟩,⟨w863,11,154,6,[w132,w354,w384,w421,w828]⟩]
def catalogPart79 : List (Bank) := [⟨w272,11,154,5,[w131,w207,w933,w935,w1078]⟩,⟨w1023,55,160,6,[w193,w292,w328,w545,w819]⟩,⟨w531,11,154,6,[w132,w447,w733,w780,w1080]⟩,⟨w489,0,154,6,[w12,w31,w433,w766,w771]⟩,⟨w286,0,154,6,[w39,w76,w156,w920,w992,w1028]⟩,⟨w383,33,157,6,[w146,w267,w366,w834,w856]⟩,⟨w286,0,154,7,[w39,w76,w156,w920,w967,w1028]⟩,⟨w270,66,154,4,[w5,w131,w204,w929]⟩]
def catalogPart80 : List (Bank) := [⟨w830,11,154,5,[w392,w445,w633,w813,w1083]⟩,⟨w380,33,158,5,[w146,w326,w857,w943,w1003]⟩,⟨w489,0,154,6,[w12,w31,w402,w431,w481,w771]⟩,⟨w566,22,157,6,[w218,w431,w440,w693,w697]⟩,⟨w380,33,158,5,[w148,w225,w278,w326,w857]⟩,⟨w861,11,155,5,[w134,w356,w436,w530,w816]⟩,⟨w936,55,160,5,[w297,w300,w434,w816,w908]⟩,⟨w863,11,154,6,[w136,w352,w354,w421,w828]⟩]
def catalogPart81 : List (Bank) := [⟨w863,11,154,6,[w136,w354,w421,w633,w1006]⟩,⟨w380,33,158,5,[w225,w268,w365,w857,w922]⟩,⟨w531,11,154,5,[w423,w447,w728,w733,w1012]⟩,⟨w264,66,160,3,[w204,w226,w1093]⟩,⟨w381,22,158,6,[w123,w146,w199,w334,w881,w922]⟩,⟨w759,33,158,6,[w121,w153,w333,w545,w628]⟩,⟨w380,33,158,5,[w121,w146,w225,w264,w326]⟩,⟨w872,22,158,5,[w119,w151,w605,w719,w866]⟩]
def catalogPart82 : List (Bank) := [⟨w955,22,157,7,[w120,w153,w244,w584,w675,w817]⟩,⟨w541,0,154,7,[w19,w117,w158,w401,w714,w729,w989]⟩,⟨w381,22,158,6,[w123,w146,w328,w857,w894,w922]⟩,⟨w256,0,154,5,[w40,w69,w942,w1036,w1075]⟩,⟨w256,0,154,5,[w40,w69,w250,w942,w1075]⟩,⟨w237,33,157,3,[w957,w972,w1094]⟩,⟨w846,0,154,6,[w33,w372,w398,w643,w1048]⟩,⟨w660,33,158,5,[w121,w151,w631,w1090]⟩]
def catalogPart83 : List (Bank) := [⟨w256,0,154,5,[w40,w93,w205,w942,w1075]⟩,⟨w951,22,158,6,[w119,w296,w300,w434,w535,w816]⟩,⟨w506,0,156,5,[w27,w398,w442,w505,w748,w794]⟩,⟨w533,22,159,5,[w112,w438,w523,w810]⟩,⟨w951,22,158,6,[w119,w296,w585,w719,w816]⟩,⟨w258,0,154,6,[w16,w88,w205,w940,w1033]⟩,⟨w759,33,158,6,[w121,w333,w547,w628,w922]⟩,⟨w256,0,154,5,[w40,w250,w942,w1027,w1075]⟩]
def catalogPart84 : List (Bank) := [⟨w494,22,159,3,[w437,w438,w1088]⟩,⟨w380,33,158,5,[w121,w225,w365,w935]⟩,⟨w849,22,158,5,[w751,w793,w816]⟩,⟨w256,0,154,5,[w40,w205,w250,w942,w1075]⟩,⟨w872,22,158,5,[w151,w391,w605,w719,w816]⟩,⟨w877,0,155,7,[w24,w158,w184,w337,w516,w817]⟩,⟨w380,33,158,5,[w146,w326,w883,w896,w922]⟩,⟨w664,0,154,7,[w18,w158,w185,w593,w607,w629]⟩]
def catalogPart85 : List (Bank) := [⟨w537,11,154,6,[w158,w447,w520,w717,w723,w729]⟩,⟨w489,0,154,6,[w31,w402,w431,w476,w765,w771]⟩,⟨w489,0,154,6,[w31,w402,w431,w765,w771,w1072]⟩,⟨w847,0,154,7,[w29,w369,w371,w403,w642,w814]⟩,⟨w877,0,155,7,[w24,w158,w337,w516,w817,w850]⟩,⟨w286,0,154,6,[w39,w156,w205,w920,w1009,w1028]⟩,⟨w286,0,154,6,[w39,w156,w205,w920,w1028,w1077]⟩,⟨w387,0,154,7,[w37,w156,w312,w327,w831,w897]⟩]
def catalogPart86 : List (Bank) := [⟨w283,33,157,5,[w147,w205,w223,w923,w967]⟩,⟨w540,0,156,6,[w26,w401,w442,w715,w768,w795]⟩,⟨w951,22,158,6,[w296,w297,w300,w434,w719,w816]⟩,⟨w271,0,154,5,[w131,w205,w934,w935,w1076]⟩,⟨w846,0,154,6,[w33,w59,w368,w372,w398,w643,w814]⟩,⟨w846,0,154,6,[w33,w59,w368,w372,w398,w833]⟩,⟨w939,0,155,7,[w120,w137,w138,w261,w301,w817,w818]⟩,⟨w383,33,157,6,[w122,w146,w222,w856,w870,w1053]⟩]
def catalogPart87 : List (Bank) := [⟨w937,44,160,6,[w291,w293,w296,w583,w668,w817]⟩,⟨w258,0,154,6,[w72,w76,w91,w205,w940,w1033]⟩,⟨w841,22,157,4,[w52,w395,w449,w635]⟩,⟨w652,0,155,5,[w118,w132,w604,w651,w1010]⟩,⟨w862,0,155,6,[w120,w132,w355,w400,w777,w826]⟩,⟨w846,0,154,6,[w59,w368,w372,w398,w814,w1063]⟩,⟨w528,0,156,5,[w113,w462,w513,w735,w793]⟩,⟨w846,0,154,6,[w59,w368,w372,w609,w814,w837]⟩]
def catalogPart88 : List (Bank) := [⟨w876,22,157,6,[w120,w151,w355,w721,w817,w835]⟩,⟨w937,44,160,6,[w291,w293,w302,w407,w668,w821]⟩,⟨w258,0,154,6,[w72,w74,w76,w239,w940,w1031]⟩,⟨w575,44,160,6,[w210,w213,w457,w691,w696]⟩,⟨w564,0,154,6,[w7,w234,w405,w455,w691,w778]⟩,⟨w256,0,154,5,[w69,w76,w255,w942,w1027]⟩,⟨w347,33,157,4,[w53,w228,w305,w885]⟩,⟨w937,44,160,6,[w291,w293,w583,w668,w670,w817]⟩]
def catalogPart89 : List (Bank) := [⟨w846,0,154,6,[w59,w372,w398,w609,w764,w814]⟩,⟨w353,0,154,6,[w69,w101,w310,w327,w864,w1027]⟩,⟨w575,44,160,6,[w220,w407,w454,w691,w696]⟩,⟨w177,0,154,6,[w76,w115,w164,w173,w987,w990]⟩,⟨w937,44,160,6,[w291,w296,w301,w407,w670,w817]⟩,⟨w472,0,154,6,[w8,w450,w466,w778,w785]⟩,⟨w256,0,154,5,[w76,w93,w250,w942,w1027]⟩,⟨w383,33,157,6,[w122,w222,w366,w856,w870]⟩]
def catalogPart90 : List (Bank) := [⟨w285,33,157,6,[w115,w154,w205,w216,w926,w931]⟩,⟨w285,33,157,6,[w115,w205,w216,w926,w931,w970]⟩,⟨w285,33,157,6,[w115,w205,w216,w926,w931,w1001]⟩,⟨w507,0,156,6,[w27,w75,w406,w442,w747,w811]⟩,⟨w507,0,156,6,[w27,w75,w406,w442,w479,w747]⟩,⟨w507,0,156,6,[w75,w412,w442,w747,w770]⟩,⟨w564,0,154,6,[w450,w549,w691,w778,w1079]⟩,⟨w285,33,157,6,[w115,w154,w205,w223,w931]⟩]
def catalogPart91 : List (Bank) := [⟨w285,33,157,6,[w153,w205,w216,w926,w931,w947]⟩,⟨w538,22,157,5,[w151,w429,w534,w735,w752]⟩,⟨w955,22,157,7,[w153,w261,w274,w301,w426,w754,w817]⟩,⟨w876,22,157,6,[w151,w355,w363,w428,w836]⟩,⟨w538,22,157,5,[w151,w442,w735,w752,w1016]⟩,⟨w284,22,157,6,[w129,w146,w199,w208,w932,w946]⟩,⟨w877,0,155,7,[w100,w144,w158,w337,w516,w817]⟩,⟨w955,22,157,7,[w153,w261,w274,w301,w817,w823]⟩]
def catalogPart92 : List (Bank) := [⟨w539,22,157,6,[w153,w427,w442,w722,w734,w753]⟩,⟨w283,33,157,5,[w146,w223,w276,w934,w945]⟩,⟨w383,33,157,6,[w146,w222,w344,w856,w865]⟩,⟨w283,33,157,5,[w146,w205,w934,w945,w1017]⟩,⟨w286,0,154,6,[w76,w145,w156,w205,w920,w1028]⟩,⟨w664,0,154,7,[w101,w143,w158,w593,w607,w629]⟩,⟨w283,33,157,6,[w146,w205,w934,w945,w1043]⟩,⟨w285,33,157,6,[w153,w205,w223,w931,w947]⟩]
def catalogPart93 : List (Bank) := [⟨w566,22,157,6,[w218,w431,w439,w694,w697]⟩,⟨w283,33,157,5,[w205,w223,w934,w945,w1003]⟩,⟨w271,0,154,5,[w131,w139,w205,w934,w1076]⟩,⟨w387,0,154,7,[w101,w156,w174,w327,w831,w897]⟩,⟨w348,33,157,5,[w227,w306,w324,w884,w1052]⟩,⟨w283,33,157,5,[w146,w205,w223,w248,w934]⟩,⟨w285,33,157,6,[w153,w205,w216,w926,w931,w1022]⟩,⟨w845,0,155,6,[w57,w373,w401,w763,w809,w812]⟩]
def catalogPart94 : List (Bank) := [⟨w489,0,154,6,[w12,w402,w431,w765,w771,w1064]⟩,⟨w995,22,157,7,[w194,w214,w378,w440,w675,w814]⟩,⟨w284,22,157,6,[w129,w146,w199,w229,w932]⟩,⟨w654,0,154,6,[w132,w602,w615,w633,w1007]⟩,⟨w383,33,157,6,[w149,w222,w306,w856,w982]⟩,⟨w286,0,154,6,[w76,w205,w279,w920,w1028]⟩,⟨w286,0,154,6,[w76,w205,w920,w999,w1028]⟩,⟨w488,0,154,5,[w34,w398,w431,w478,w764,w772]⟩]
def catalogPart95 : List (Bank) := [⟨w877,0,155,7,[w105,w120,w158,w337,w401,w718,w817]⟩,⟨w877,0,155,7,[w105,w120,w158,w337,w401,w731,w817]⟩,⟨w505,22,157,5,[w67,w430,w495,w792]⟩,⟨w506,0,156,6,[w83,w442,w748,w767,w1067]⟩,⟨w253,33,157,5,[w66,w224,w246,w968]⟩,⟨w287,0,154,7,[w84,w117,w156,w209,w919,w986]⟩,⟨w258,0,154,6,[w72,w81,w205,w940,w1033]⟩,⟨w571,0,154,7,[w72,w80,w406,w450,w686,w745]⟩]
def catalogPart96 : List (Bank) := [⟨w506,0,156,5,[w83,w398,w442,w748,w811]⟩,⟨w506,0,156,5,[w83,w398,w442,w748,w794]⟩,⟨w541,0,154,7,[w82,w117,w172,w401,w450,w712,w714]⟩,⟨w489,0,154,6,[w32,w402,w431,w765,w771]⟩,⟨w322,22,157,6,[w120,w146,w301,w306,w895,w903]⟩,⟨w256,0,154,5,[w69,w93,w205,w942,w1075]⟩,⟨w538,22,157,5,[w113,w151,w429,w790,w1002]⟩,⟨w877,0,155,7,[w120,w158,w187,w337,w401,w817]⟩]
def catalogPart97 : List (Bank) := [⟨w571,0,154,7,[w72,w89,w450,w550,w686,w743]⟩,⟨w176,0,154,5,[w115,w155,w986,w992,w1034]⟩,⟨w846,0,154,6,[w368,w372,w398,w641,w644,w814]⟩,⟨w844,0,155,5,[w374,w614,w784,w812]⟩,⟨w383,33,157,6,[w122,w146,w222,w934,w982]⟩,⟨w256,0,154,5,[w69,w205,w241,w942,w1075]⟩,⟨w488,0,154,5,[w431,w474,w772,w1063]⟩,⟨w955,22,157,7,[w120,w288,w295,w301,w426,w817]⟩]
def catalogPart98 : List (Bank) := [⟨w508,0,154,6,[w87,w92,w398,w450,w743,w746]⟩,⟨w853,0,155,6,[w108,w361,w398,w767,w817]⟩,⟨w283,33,157,5,[w146,w205,w223,w265,w945]⟩,⟨w541,0,154,7,[w142,w170,w401,w450,w712,w714]⟩,⟨w286,0,154,6,[w156,w168,w205,w920,w1028]⟩,⟨w862,0,155,7,[w132,w355,w400,w796,w817]⟩,⟨w256,0,154,5,[w40,w69,w205,w950,w1075]⟩,⟨w938,11,155,6,[w119,w137,w292,w300,w824]⟩]
def catalogPart99 : List (Bank) := [⟨w576,11,154,6,[w116,w137,w447,w551,w695,w728]⟩,⟨w938,11,155,6,[w119,w137,w296,w300,w434,w824]⟩,⟨w938,11,155,6,[w119,w137,w296,w300,w798,w816]⟩,⟨w938,11,155,6,[w119,w137,w300,w356,w824]⟩,⟨w861,11,155,5,[w119,w132,w391,w436,w737]⟩,⟨w861,11,155,5,[w119,w132,w436,w524,w816]⟩,⟨w938,11,155,6,[w119,w137,w300,w434,w736,w824]⟩,⟨w863,11,154,6,[w123,w132,w352,w421,w733,w828]⟩]
def catalogPart100 : List (Bank) := [⟨w861,11,155,5,[w119,w132,w605,w725,w859]⟩,⟨w846,0,154,6,[w33,w59,w368,w612,w838]⟩,⟨w861,11,155,5,[w119,w132,w737,w796,w816]⟩,⟨w938,11,155,6,[w119,w137,w300,w736,w816,w824]⟩,⟨w320,11,155,6,[w95,w119,w156,w891,w985,w996]⟩,⟨w383,33,157,7,[w122,w146,w222,w307,w834,w856]⟩,⟨w938,11,155,6,[w119,w137,w434,w736,w737,w816]⟩,⟨w387,0,154,7,[w37,w101,w122,w156,w346,w887,w992]⟩]
def catalogPart101 : List (Bank) := [⟨w570,22,157,7,[w68,w212,w411,w450,w687,w691]⟩,⟨w1024,11,154,7,[w123,w137,w259,w590,w603,w674,w819]⟩,⟨w563,11,154,5,[w7,w419,w447,w782]⟩,⟨w387,0,154,7,[w37,w101,w122,w156,w327,w889,w900]⟩,⟨w488,0,154,5,[w12,w33,w398,w431,w774,w1065]⟩,⟨w387,0,154,7,[w37,w101,w122,w156,w327,w889,w920]⟩,⟨w387,0,154,7,[w37,w101,w122,w156,w327,w889,w991]⟩,⟨w563,11,154,5,[w7,w419,w447,w783,w791]⟩]
def catalogPart102 : List (Bank) := [⟨w286,0,154,6,[w39,w76,w115,w156,w991,w993]⟩,⟨w997,0,154,7,[w28,w59,w282,w406,w709,w814]⟩,⟨w576,11,154,7,[w116,w137,w207,w417,w447,w791]⟩,⟨w176,0,154,5,[w43,w76,w115,w155,w167]⟩,⟨w846,0,154,6,[w33,w59,w398,w772,w774,w814]⟩,⟨w740,66,154,6,[w126,w137,w326,w892,w930]⟩,⟨w863,11,154,6,[w123,w132,w603,w633,w1006]⟩,⟨w563,11,154,5,[w7,w419,w447,w783,w788]⟩]
def catalogPart103 : List (Bank) := [⟨w740,66,154,6,[w126,w137,w599,w601,w628]⟩,⟨w571,0,154,7,[w15,w72,w77,w406,w450,w745,w748]⟩,⟨w997,0,154,7,[w28,w59,w370,w406,w690,w814]⟩,⟨w554,99,161,3,[w425,w446]⟩,⟨w567,0,154,6,[w12,w28,w431,w548,w1065]⟩,⟨w938,11,155,6,[w119,w296,w300,w434,w530,w816]⟩,⟨w938,11,155,6,[w119,w296,w300,w434,w736,w816]⟩,⟨w527,11,156,5,[w112,w438,w523,w810]⟩]
def catalogPart104 : List (Bank) := [⟨w569,11,154,6,[w65,w207,w459,w700,w749]⟩,⟨w569,11,154,6,[w65,w447,w552,w700,w749]⟩,⟨w501,11,154,5,[w65,w424,w447,w757,w802]⟩,⟨w861,11,155,5,[w119,w436,w605,w725,w859]⟩,⟨w256,0,154,5,[w40,w76,w205,w237,w1027]⟩,⟨w861,11,155,5,[w119,w436,w737,w859]⟩,⟨w938,11,155,6,[w119,w434,w725,w860,w914]⟩,⟨w861,11,155,5,[w132,w391,w605,w725,w816]⟩]
def catalogPart105 : List (Bank) := [⟨w877,0,155,7,[w24,w100,w158,w361,w516,w817]⟩,⟨w286,0,154,6,[w39,w76,w156,w942,w986,w992]⟩,⟨w287,0,154,7,[w35,w77,w125,w156,w941,w986]⟩,⟨w531,11,154,5,[w133,w423,w447,w728,w788]⟩,⟨w997,0,154,7,[w28,w59,w280,w406,w709,w814]⟩,⟨w489,0,154,6,[w12,w31,w402,w431,w765,w1068]⟩,⟨w846,0,154,7,[w33,w59,w368,w398,w491,w814]⟩,⟨w847,0,154,7,[w29,w59,w369,w403,w771,w814]⟩]
def catalogPart106 : List (Bank) := [⟨w382,33,154,7,[w98,w121,w156,w351,w890]⟩,⟨w576,11,154,6,[w137,w447,w519,w551,w728]⟩,⟨w1024,11,154,7,[w137,w259,w519,w590,w819]⟩,⟨w938,11,155,6,[w137,w522,w587,w816]⟩,⟨w489,0,154,6,[w12,w31,w402,w431,w773]⟩,⟨w531,11,154,5,[w132,w423,w447,w526,w780]⟩,⟨w738,66,160,6,[w326,w546,w666,w668,w883]⟩,⟨w489,0,154,6,[w12,w31,w402,w431,w1066]⟩]
def catalogPart107 : List (Bank) := [⟨w531,11,154,5,[w133,w423,w447,w728,w801]⟩,⟨w537,11,154,6,[w65,w160,w422,w447,w717,w802]⟩,⟨w531,11,154,5,[w133,w423,w447,w1015]⟩,⟨w286,0,154,6,[w39,w76,w205,w953,w954,w986]⟩,⟨w323,0,155,6,[w38,w99,w299,w902,w1029]⟩,⟨w537,11,154,7,[w65,w159,w447,w520,w717]⟩,⟨w664,0,154,7,[w18,w122,w158,w185,w594,w629]⟩,⟨w846,0,154,6,[w33,w368,w398,w491,w838]⟩]
def catalogPart108 : List (Bank) := [⟨w323,0,155,6,[w38,w118,w156,w299,w991]⟩,⟨w569,11,154,6,[w72,w207,w749,w948,w1039]⟩,⟨w382,33,154,6,[w121,w156,w351,w890,w981]⟩,⟨w571,0,154,7,[w15,w72,w450,w550,w743,w746]⟩,⟨w256,0,154,5,[w40,w69,w205,w1036,w1075]⟩,⟨w488,0,154,5,[w33,w398,w478,w1065]⟩,⟨w648,0,154,6,[w22,w109,w606,w612,w629]⟩,⟨w387,0,154,7,[w37,w122,w312,w327,w868,w887]⟩]
def catalogPart109 : List (Bank) := [⟨w256,0,154,5,[w40,w205,w954,w1075]⟩,⟨w877,0,155,7,[w24,w120,w188,w401,w715,w817]⟩,⟨w501,11,154,5,[w71,w424,w447,w1039]⟩,⟨w387,0,154,8,[w37,w122,w309,w327,w887,w980]⟩,⟨w489,0,154,6,[w13,w31,w401,w431,w765,w772]⟩,⟨w874,11,155,6,[w158,w180,w364,w436,w816]⟩,⟨w319,77,155,5,[w156,w181,w898,w999]⟩,⟨w287,0,154,7,[w35,w79,w125,w156,w208,w986]⟩]
def catalogPart110 : List (Bank) := [⟨w319,77,155,5,[w156,w311,w981,w999]⟩,⟨w683,77,155,6,[w137,w315,w601,w626,w1011]⟩,⟨w646,0,154,7,[w30,w58,w60,w624,w638]⟩,⟨w541,0,154,7,[w77,w117,w158,w401,w485,w712,w723]⟩,⟨w506,0,156,5,[w75,w398,w757,w767,w1069]⟩,⟨w257,0,154,6,[w69,w77,w208,w942,w949,w1027]⟩,⟨w506,0,156,5,[w75,w442,w502,w757,w767]⟩,⟨w508,0,154,6,[w70,w77,w451,w743,w755]⟩]
def catalogPart111 : List (Bank) := [⟨w256,0,154,5,[w69,w76,w950,w1027,w1036]⟩,⟨w507,0,156,6,[w27,w75,w406,w442,w756,w769]⟩,⟨w256,0,154,5,[w69,w76,w950,w1027,w1044]⟩,⟨w256,0,154,5,[w69,w76,w250,w950,w1027]⟩,⟨w507,0,156,6,[w75,w412,w442,w756,w769]⟩,⟨w256,0,154,5,[w69,w76,w205,w950,w1075]⟩,⟨w256,0,154,5,[w76,w205,w950,w1027,w1040]⟩,⟨w350,0,154,6,[w58,w309,w324,w869,w871,w899]⟩]
def catalogPart112 : List (Bank) := [⟨w540,0,156,6,[w75,w144,w401,w442,w724,w767]⟩,⟨w64,0,154,5,[w55,w58,w1047,w1055,w1056]⟩,⟨w64,0,154,5,[w55,w58,w60,w1047,w1055]⟩,⟨w540,0,156,6,[w75,w442,w514,w724,w767]⟩,⟨w46,0,154,3,[w1058,w1073,w1095]⟩,⟨w191,0,154,6,[w107,w122,w155,w977,w984]⟩,⟨w508,0,154,6,[w87,w398,w450,w743,w755]⟩,⟨w862,0,155,6,[w120,w132,w390,w400,w725,w826]⟩]
def catalogPart113 : List (Bank) := [⟨w508,0,154,7,[w70,w77,w90,w398,w450,w748]⟩,⟨w63,0,154,4,[w49,w54,w58,w1046]⟩,⟨w652,0,155,5,[w118,w132,w631,w1090]⟩,⟨w844,0,155,5,[w57,w640,w760,w812]⟩,⟨w507,0,156,6,[w75,w412,w442,w748,w769]⟩,⟨w507,0,156,6,[w27,w75,w406,w442,w757,w769]⟩,⟨w571,0,154,7,[w72,w77,w406,w483,w559,w743]⟩,⟨w567,0,154,6,[w12,w431,w484,w548,w764]⟩]
def catalogPart114 : List (Bank) := [⟨w541,0,154,7,[w77,w117,w158,w401,w485,w715]⟩,⟨w541,0,154,7,[w77,w117,w158,w401,w485,w989]⟩,⟨w565,22,157,6,[w431,w440,w555,w698,w787]⟩,⟨w508,0,154,6,[w77,w398,w486,w743,w772]⟩,⟨w387,0,154,7,[w101,w122,w309,w339,w868,w887]⟩,⟨w489,0,154,6,[w12,w33,w401,w431,w765,w802]⟩,⟨w846,0,154,7,[w33,w59,w368,w379,w398,w814]⟩,⟨w847,0,154,7,[w33,w59,w369,w401,w771,w814]⟩]
def catalogPart115 : List (Bank) := [⟨w286,0,154,6,[w76,w145,w156,w205,w991]⟩,⟨w489,0,154,6,[w12,w33,w401,w431,w1066]⟩,⟨w862,0,155,6,[w132,w135,w400,w725,w826]⟩,⟨w489,0,154,6,[w12,w402,w431,w485,w765]⟩,⟨w877,0,155,7,[w105,w120,w158,w361,w401,w817]⟩,⟨w286,0,154,7,[w85,w115,w156,w205,w953,w986]⟩,⟨w286,0,154,6,[w85,w115,w156,w205,w991]⟩,⟨w664,0,154,7,[w104,w122,w158,w594,w629]⟩]
def catalogPart116 : List (Bank) := [⟨w506,0,156,5,[w442,w502,w767,w811]⟩,⟨w505,22,157,5,[w67,w430,w806,w1042]⟩,⟨w569,11,154,7,[w72,w73,w207,w447,w749,w948]⟩,⟨w387,0,154,7,[w122,w156,w309,w339,w887,w980]⟩,⟨w565,22,157,6,[w212,w431,w440,w787,w965]⟩,⟨w506,0,156,5,[w398,w442,w487,w794]⟩,⟨w489,0,154,6,[w33,w401,w431,w475,w765]⟩,⟨w286,0,154,6,[w169,w205,w971,w986]⟩]
def catalogPart117 : List (Bank) := [⟨w571,0,154,6,[w72,w80,w456,w686,w745]⟩,⟨w506,0,156,4,[w502,w761,w767]⟩,⟨w662,33,154,6,[w97,w121,w158,w595,w628,w638]⟩,⟨w177,0,154,6,[w43,w76,w86,w115,w158]⟩,⟨w508,0,154,6,[w87,w92,w398,w450,w743,w772]⟩,⟨w646,0,154,6,[w58,w60,w634,w638]⟩]
def catalogChunks := [catalogPart0,catalogPart1,catalogPart2,catalogPart3,catalogPart4,catalogPart5,catalogPart6,catalogPart7,catalogPart8,catalogPart9,catalogPart10,catalogPart11,catalogPart12,catalogPart13,catalogPart14,catalogPart15,catalogPart16,catalogPart17,catalogPart18,catalogPart19,catalogPart20,catalogPart21,catalogPart22,catalogPart23,catalogPart24,catalogPart25,catalogPart26,catalogPart27,catalogPart28,catalogPart29,catalogPart30,catalogPart31,catalogPart32,catalogPart33,catalogPart34,catalogPart35,catalogPart36,catalogPart37,catalogPart38,catalogPart39,catalogPart40,catalogPart41,catalogPart42,catalogPart43,catalogPart44,catalogPart45,catalogPart46,catalogPart47,catalogPart48,catalogPart49,catalogPart50,catalogPart51,catalogPart52,catalogPart53,catalogPart54,catalogPart55,catalogPart56,catalogPart57,catalogPart58,catalogPart59,catalogPart60,catalogPart61,catalogPart62,catalogPart63,catalogPart64,catalogPart65,catalogPart66,catalogPart67,catalogPart68,catalogPart69,catalogPart70,catalogPart71,catalogPart72,catalogPart73,catalogPart74,catalogPart75,catalogPart76,catalogPart77,catalogPart78,catalogPart79,catalogPart80,catalogPart81,catalogPart82,catalogPart83,catalogPart84,catalogPart85,catalogPart86,catalogPart87,catalogPart88,catalogPart89,catalogPart90,catalogPart91,catalogPart92,catalogPart93,catalogPart94,catalogPart95,catalogPart96,catalogPart97,catalogPart98,catalogPart99,catalogPart100,catalogPart101,catalogPart102,catalogPart103,catalogPart104,catalogPart105,catalogPart106,catalogPart107,catalogPart108,catalogPart109,catalogPart110,catalogPart111,catalogPart112,catalogPart113,catalogPart114,catalogPart115,catalogPart116,catalogPart117]
def catalog := joinChunks catalogChunks
def endpoint : List (List ℕ) := [[w141,w189,w232,w409,w820,w976],[w141,w189,w335,w409,w820]]
def level2Part0 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w335,w676,w822],[19,19,19,37,85,37,37,37,85,37,37,37,173,37,19,37,19,19,37,37,19,1873,19,19,19,19,791,19,19,85,19,19,19,19,19,19,19,19,19,85,19,19,773,19,85,19,19,19,19,19,19,19,19,19,85,745,85,85,85,85,85,19,19,19,37,37,19,85,19,37,37,19,173,19,19,37,37,19,19,37,19,37,37,19,19,19,19,85,85,85,85,173,173,19,19,37,37]),([w9,w14,w102,w163,w335,w409,w676,w820],[27,27,27,5,67,251,67,67,67,67,67,67,67,5,67,27,27,67,27,27,27,27,5,27,5,27,27,27,27,27,27,793,27,5,27,251,27,27,27,27,27,5,27,27,5,67,5,251,17,5,5,5,251,5,67,5,67,27,27,67,67,323,27,27,323,745,323,323,323,5,27,323,27,67,67,27,27,27,27,251,5,67,67,129,129,27,5,323,323]),([w9,w14,w124,w162,w588,w676,w888],[15,87,87,1,7,87,199,87,63,87,1,87,1,1,87,331,15,63,87,1,1,205,1,299,1,299,1,63,1,1,169,15,63,761,1,1,361,1,1,87,87,1,195,63,1,209]),([w9,w14,w124,w588,w676,w888],[7,7,29,1,1,1,63,29,1,29,1,1,7,29,29,1,1,7,63,29,29,1,1,1,195,29,1,63,1,1,1,1,169,1,1,1,1,63,63,1,1,1,29,7,29,7,1,1,63,63,1,1,209,441])]
def level2Part1 : List (List ℕ × List ℕ) := [([w9,w102,w124,w162,w588,w676,w888],[61,113,61,43,459,61,235,43,61,113,43,113,411,113,411,1,235,1,113,43,15,153,35,77,43,43,235,15,43,35,15,43,337,225,235,301,43,329,349,43,235,43,61,113,43,577,235,43,569]),([w9,w103,w124,w162,w232,w329,w676,w822],[7,19,51,183,51,7,51,183,51,7,823,51,593,51,51,19,19,7,51,19,19,7,7,7,19,19,19,183,19,19,19,7,19,19,19,19,19,7,19,183,183,183,183,183,801,183,19,19,19,19,7,51,183,19,19,19,7,51,19,1873,593,19,19,593,19,19,7,51,19,19,19,19,7,19,7,19,51,19,51,7,19,19,183,183,183,183,183,183,19,19,19,19,51,7]),([w9,w124,w162,w189,w190,w232,w329,w409,w820],[1881,831,259,259,755,141,795,559]),([w9,w124,w162,w588,w676,w888],[61,1,1,15,199,61,1,61,63,61,1,1,1,15,61,1,77,1,1,1,63,1,1,1,1,1,1,169,1,15,63,63,301,1,1,1,213,213,1,1,1,63,63,1,1,1,61,15,1,1,195,153,63,63,1,1,209,331])]
def level2Part2 : List (List ℕ × List ℕ) := [([w14,w102,w124,w162,w232,w409,w676,w825],[227,65,103,73,115,27,49,17]),([w14,w102,w162,w232,w409,w517,w820,w976],[163,163,45,59,161,9,135]),([w14,w102,w162,w232,w517,w820,w976],[335,49,9,49,111,49,163,49,49,557,9,59,161,557,161,57,161,9,111,9,9,9,9,111,135,121,49,389,9,111,273,171,57]),([w14,w102,w162,w335,w517,w820],[31,167,31,31,9,9,9,31,31,9,31,163,31,31,31,31,9,167,9,9,111,111,31,59,167,167,161,167,9,9,9,9,9,9,9,9,9,9,111,111,31,135,135,31,31,167,129,9,9,111,111,273,273,171,171])]
def level2Part3 : List (List ℕ × List ℕ) := [([w14,w124,w162,w232,w588,w593,w676,w820],[153,747,583,365,63,551]),([w14,w124,w189,w232,w409,w820,w976],[0,45,9,335,45,181,45,45,45,45,589,9,9,45,485,9,485,9,69,45,181,181,9,9,9,181,135,45,45,9,255,181,45,45,13]),([w14,w124,w189,w335,w409,w820],[3,2,45,9,9,3,335,45,3,45,3,45,45,45,3,45,45,9,589,9,3,9,9,9,9,45,9,9,485,9,3,181,3,45,45,9,181,3,9,9,3,181,45,135,45,45,3,9,9,255,255,181,3,45,45,45,45]),([w17,w102,w124,w162,w232,w409,w676,w820],[65,73,115,27,49,17])]
def level2Part4 : List (List ℕ × List ℕ) := [([w102,w124,w162,w329,w473,w676,w888],[71,43,71,71,411,71,71,1,113,1,71,43,15,153,43,77,43,71,43,43,113,15,43,43,15,43,337,225,71,281,849,43,329,349,71,113,43,71,43,113,43,71,43,577,71,113,43,569]),([w102,w141,w162,w232,w409,w820,w976],[97,0,97,9,59,161,97,161,57,161,9,415,489,163,391,13,9,97,9,419,9,9,9,9,97,135,135,97,155,9,97,273,171,13]),([w102,w141,w162,w335,w409,w820],[3,97,97,3,2,97,9,9,3,3,3,31,31,97,161,97,9,9,9,3,167,97,9,167,31,31,3,167,167,3,9,9,31,9,9,9,3,9,9,3,97,31,135,31,97,3,167,129,9,9,97,3,31,31,171,171]),([w124,w162,w232,w329,w510,w676,w832],[93,841,21,93,93,65,93,843,93,93,189,263,137,65,65,3,281,833,11,393,53,587,137,65,11,177,137,11,21,415,65,481,65,11,65,417,11,1877,865,11,93,483,137,65,835,11,1875])]
def level2Part5 : List (List ℕ × List ℕ) := [([w124,w162,w329,w473,w676,w888],[1,77,1,1,63,1,1,1,313,1,1,1,1,1,1,169,1,15,63,63,15,199,313,863,1,1,1,213,213,1,63,313,63,1,1,1,15,63,1,1,1,23,313,1,1,1,1,1,195,153,63,15,265,23,1,1,209,331]),([w124,w162,w329,w510,w676,w832],[21,379,21,21,65,21,21,21,1883,21,11,21,11,11,21,189,21,65,53,65,11,377,837,455,11,11,21,435,853,21,481,65,11,65,11,11,11,417,65,11,11,11,113,1879,11,11,11,21,21,483,177,65,53,453,113,11,11,263,263]),([w141,w189,w232,w329,w409,w820],[287,335,335,3,859,97,3,861,9,9,489,45,45,3,391,391,3,97,9,3,9,3,45,45,9,181,3,2,97,9,3,9,9,9,3,97,3,45,9,9,0,9,45,135,45,327,287,255,255,97,3,9,3,45,45,45,45])]
def level2Chunks := [level2Part0,level2Part1,level2Part2,level2Part3,level2Part4,level2Part5]
def level2 := joinChunks level2Chunks
def rows2 := level2.map Prod.fst
def level1Part0 : List (List ℕ × List ℕ) := [([w3,w14,w102,w124,w162,w232,w409,w676,w820],[30,1621,1617,1611,16,227,65,103,73,115,27,49,17]),([w9,w14,w102,w124,w162,w171,w232,w329,w409,w676,w820],[53,55,109,127,1385,287,127,79,27,129,69,19,17]),([w9,w14,w102,w124,w162,w189,w232,w329,w409,w676,w820],[53,55,109,795,3,215,27,129,69,19,17]),([w9,w14,w102,w124,w162,w232,w281,w329,w409,w676,w820],[315,55,55,109,127,103,115,67,129,1177,69,85,17])]
def level1Part1 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w281,w329,w409,w820],[813,1623,813,133,573,215,381,1289,131,17,175,99,1179,245,99,141,7]),([w9,w14,w102,w124,w162,w232,w329,w388,w409,w676],[139,147,319,89,1593,51,157,217,23,107,93,79,229,145,165,285,83,37,87,357,243,3]),([w9,w14,w102,w124,w162,w232,w329,w409,w536,w676,w820],[147,55,237,51,23,79,229,37,253,1149,85,17]),([w9,w14,w102,w124,w162,w232,w329,w409,w536,w820],[1659,223,351,133,785,1331,59,1291,231,17,175,201,31,57,57,1151,3])]
def level1Part2 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w409,w562,w676,w820],[147,819,109,51,23,3,79,67,1187,1183,69,463,403,463,101]),([w9,w14,w102,w124,w162,w232,w329,w409,w580,w820],[139,53,55,89,51,157,151,193,23,107,93,27,145,165,17,175,201,37,143,1167,19,3]),([w9,w14,w102,w124,w162,w232,w329,w409,w676,w820,w851],[53,239,109,1519,1333,79,27,37,69,19,101,79]),([w9,w14,w102,w124,w162,w232,w329,w409,w676,w820,w867],[147,55,237,51,23,79,229,5,37,253,727,17])]
def level1Part3 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w409,w676,w820,w888],[147,1625,109,51,23,79,67,1189,3,69,465,101,101]),([w9,w14,w102,w124,w162,w232,w329,w409,w676,w820,w976],[53,55,317,109,51,23,79,27,5,37,69,19,17,17]),([w9,w14,w102,w124,w162,w232,w329,w409,w676,w822],[25,147,7,85,319,7,403,85,7,7,1597,7,25,51,7,121,7,7,7,25,23,121,23,7,121,79,79,25,229,25,85,7,25,25,85,37,403,37,403,403,7,85,357,85,25,1155,7,25,725,25,7,7]),([w9,w14,w102,w124,w162,w232,w329,w409,w676,w832],[1767,125,1457,1411,107,469,191,49,105,83,81,87])]
def level1Part4 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w409,w676,w867],[1769,1601,1459,1431,1413,1399,107,1311,307,1257,149,1233,1213,1169]),([w9,w14,w102,w124,w162,w232,w329,w409,w676,w888],[291,479,289,151,1315,73,1259,567,105,83,305]),([w9,w14,w102,w124,w162,w232,w329,w409,w676,w918],[5,53,5,55,15,5,5,1599,15,5,51,33,33,33,5,23,5,5,561,33,5,27,5,5,5,5,5,37,15,15,5,1165,5,5,25,19,25,5]),([w9,w14,w102,w124,w162,w232,w329,w409,w677,w820],[7,7,121,119,5,1661,7,119,7,1627,7,15,15,7,7,7,51,7,121,7,7,119,23,121,23,79,67,119,5,37,15,15,15,69,15,7,173,7,7,7,7])]
def level1Part5 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w409,w678,w820],[33,53,7,53,239,7,3,3,125,7,1521,3,3,33,1433,3,1385,3,7,33,287,3,287,107,469,79,3,33,27,33,27,191,49,5,105,83,81,129,3,3,3,143,87,3,7,19,7,7,7]),([w9,w14,w102,w124,w162,w232,w329,w409,w680,w820],[79,33,53,79,53,239,79,3,3,79,3,311,3,3,3,3,33,3,215,3,215,3,3,3,3,79,79,27,33,5,129,3,3,3,3,79,19,79,19,79,3]),([w9,w14,w102,w124,w162,w232,w329,w409,w685,w820],[139,89,203,151,1401,107,93,735,111,269,307,143,1171,243]),([w9,w14,w102,w124,w162,w232,w329,w409,w710,w820],[5,53,15,5,55,15,3,333,15,3,109,15,5,127,3,3,3,3,3,3,5,103,3,5,3,3,27,5,5,5,5,3,5,3,1191,3,3,3,3,427,69,427,19,85,19,17,3])]
def level1Part6 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w409,w713,w820],[291,241,315,15,315,413,15,3,3,479,109,15,15,477,3,3,289,3,3,151,3,137,241,103,3,103,73,3,67,241,67,241,1235,5,105,1177,1215,81,1193,3,3,1183,305,69,3,15,463,173,403,465,101]),([w9,w14,w102,w124,w162,w232,w329,w409,w820,w867],[825,223,133,787,771,1293,149,17,1197,1153,1145]),([w9,w14,w102,w124,w162,w232,w329,w409,w820,w917],[139,25,147,7,147,319,7,463,317,7,51,7,121,157,7,217,7,193,7,25,23,121,23,107,79,229,25,229,145,25,5,285,83,1149,1209,37,463,37,463,267,463,427,1155,7,7,725,7,25]),([w9,w14,w102,w124,w162,w232,w329,w409,w820,w918],[17,147,7,17,319,7,101,17,7,7,51,7,101,7,7,7,7,17,23,101,17,101,79,229,17,17,17,5,5,17,37,101,17,7,101,101,17,17,7,1157,7,7,7,7])]
def level1Part7 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w409,w918],[7,7,101,101,17,17,5,101,17,17,7,101,101,15,101,17,15,101,7,1603,7,5,101,7,101,101,33,5,1463,17,101,17,17,101,5,17,7,7,101,101,17,17,5,101,17,17,15,101,17,1,7,757,101,5,101,5,1295,17,17,5,5,1263,17,5,5,17,5,17,17,5,5,17,5,17,5,101,17,15,101,7,101,17,5,551,17,5,17,7,725,1161,25,101,7,101,7,101,33,17,5,17,5,101,15,17,5,725,7,1143,25]),([w9,w14,w102,w124,w162,w232,w329,w473,w676,w820],[1771,1679,1609,157,217,193,107,1265,165,285,83,1211,267,87]),([w9,w14,w102,w124,w162,w232,w329,w510,w676,w820],[1773,339,1465,471,137,1353,1317,191,1239,105,83,81,143]),([w9,w14,w102,w124,w162,w232,w329,w517,w676,w820],[139,89,1467,151,1405,107,93,739,111,83,307,143])]
def level1Part8 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w517,w820],[1681,1663,17,821,797,1469,17,1355,1335,17,17,17,1267,175,17,17,31,201,5]),([w9,w14,w102,w124,w162,w232,w329,w588,w676,w820],[291,125,289,309,137,107,191,467,1217,81,359]),([w9,w14,w102,w124,w162,w232,w329,w676,w807,w820],[139,147,319,1605,51,157,217,193,23,107,79,229,145,285,83,553,37,267,357,725,243,3]),([w9,w14,w102,w124,w162,w232,w329,w676,w820,w822],[25,147,7,147,319,7,465,19,1607,7,7,51,7,19,7,7,7,7,25,23,19,23,79,19,19,229,25,229,19,25,7,727,37,465,19,465,7,465,357,19,19,7,1157,19,7,7,7])]
def level1Part9 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w676,w820,w917],[139,53,55,51,157,151,1409,193,23,107,27,145,1243,165,83,307,37,1185,143,243,19,5]),([w9,w14,w102,w124,w162,w232,w329,w676,w822],[7,1775,7,19,173,85,85,7,1665,173,85,85,7,823,173,173,173,173,19,19,7,173,19,19,7,7,7,10,19,19,19,7,791,19,19,85,19,19,7,1415,19,19,19,19,7,7,19,85,19,19,773,19,85,19,19,107,19,19,19,19,19,19,7,19,25,745,85,85,85,25,1271,85,19,19,19,19,7,25,85,19,83,19,19,7,85,19,0,173,19,19,173,19,19,7,173,19,19,19,19,7,19,7,19,1159,19,173,7,19,7,19,19,85,25,85,85,173,173,19,19,19,19,1147,7]),([w9,w14,w102,w124,w162,w232,w329,w820,w822],[581,581,223,133,1471,1389,753,753,355,1227,233,509,175,1153,31,727]),([w9,w14,w102,w124,w162,w232,w335,w409,w676,w820],[241,315,315,3,1631,15,3,3,109,15,15,477,3,3,3,3,3,241,103,3,103,3,3,215,3,15,67,241,67,3,241,15,129,1187,1193,3,15,3,1189,69,3,15,463,173,403,465,101,15,101,3])]
def level1Part10 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w336,w409,w676,w820],[1777,1683,1609,51,157,217,193,23,1319,73,79,67,1273,165,285,81,37,267,87,69,173,101,7]),([w9,w14,w102,w124,w162,w232,w338,w409,w676,w820],[1779,125,1473,1411,763,73,191,49,105,83,81,143]),([w9,w14,w102,w124,w162,w232,w367,w409,w676,w820],[1783,125,1475,1437,1419,1417,1321,73,269,743,149,1247,1213,1199]),([w9,w14,w102,w124,w162,w232,w409,w588,w676,w820],[139,817,157,193,107,565,145,1249,285,81,267])]
def level1Part11 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w409,w676,w710,w820],[5,53,5,55,15,15,5,221,15,5,5,51,33,33,33,5,23,5,3,759,33,5,27,5,5,5,5,5,15,37,15,25,19,25,5,1165,5,25,5]),([w9,w14,w102,w124,w162,w232,w409,w676,w820,w880],[291,53,55,125,109,127,289,137,103,1323,73,115,27,191,49,467,81,359,19,17,3]),([w9,w14,w102,w124,w162,w232,w409,w710,w820],[3,69,69,69,253,69,5,69,253,69,253,3,1635,69,69,15,15,69,5,69,1615,15,69,3,69,69,3,3,1477,33,69,253,69,3,69,3,69,3,69,69,253,33,3,69,253,69,425,3,107,3,3,69,3,69,69,5,1229,253,253,5,3,69,5,1251,25,5,5,25,69,253,3,5,5,253,69,3,69,729,15,21,3,1203,69,3,357,25,357,357,25,5,357,69,15,69,3,69,3,69,5,253,5,69,3,357,25,1163,5,357,25]),([w9,w14,w102,w124,w162,w232,w517,w676,w820],[139,1685,545,89,703,25,445,533,637,93,431,25,21,501,57,497,429,499])]
def level1Part12 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w588,w676,w820],[61,1785,87,87,87,1585,29,1667,87,1619,87,87,1531,41,61,87,61,87,1393,87,1423,87,87,305,1305,39,1337,305,305,123,371,747,1175,305,1171,1253,1169,87,305,1205,1207,305,87,551,87,87,305,733,1219,305,1173,1167,87]),([w9,w14,w102,w124,w162,w236,w329,w409,w676,w820],[3,7,121,119,7,1669,7,119,15,7,7,7,1627,7,15,7,51,7,121,7,7,119,23,121,79,79,67,119,15,37,15,15,69,15,15,7,173,7,7,101,7,7]),([w9,w14,w102,w124,w162,w260,w329,w409,w676,w820],[1787,125,339,1479,471,137,1357,1317,191,1255,105,269,81,305]),([w9,w14,w102,w124,w162,w269,w329,w409,w676,w820],[139,89,1481,151,783,107,73,739,735,269,81,1175,243])]
def level1Part13 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w269,w329,w409,w820],[283,17,1637,799,1483,17,1359,297,17,17,17,1267,201,17,17,175,141,5]),([w9,w14,w102,w124,w162,w329,w335,w409,w676,w820],[5,53,15,5,1647,15,3,55,15,3,109,15,5,127,3,3,3,3,3,3,5,103,3,5,3,115,3,27,5,5,5,5,3,5,3,37,3,1191,3,5,37,3,37,19,37,19,17,17,3]),([w9,w14,w102,w124,w162,w329,w335,w409,w820],[283,17,1649,413,311,219,17,297,17,17,17,355,49,17,17,141,5]),([w9,w14,w102,w124,w162,w329,w409,w676,w713,w820],[139,53,89,55,51,157,151,1427,193,23,73,27,165,1283,145,269,81,1205,37,1185,19,5])]
def level1Part14 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w329,w409,w676,w820,w888],[139,89,157,217,113,73,165,105,83,1221,87,243]),([w9,w14,w102,w124,w162,w329,w409,w676,w820,w956],[291,315,479,109,477,289,151,137,103,73,215,67,1285,105,555,81,305,69,173,101,3]),([w9,w14,w102,w124,w162,w329,w409,w676,w832],[11,693,53,705,7,7,507,435,7,619,503,49,105,81,433]),([w9,w14,w102,w124,w162,w329,w409,w676,w888],[267,143,267,143,267,359,1645,267,267,1643,113,113,1533,43,1487,143,143,143,1395,143,359,143,143,143,143,39,1339,143,267,143,143,1297,143,267,143,143,1199,359,1207,359,267,1203,267,143,243,177,143,143,143,1223,359,267,143,1181])]
def level1Part15 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w335,w409,w676,w820],[3,37,37,37,129,37,5,37,251,37,3,37,1651,15,15,37,31,5,1653,37,37,15,37,3,1535,129,129,3,3,1489,129,129,251,129,3,3,37,129,37,37,3,1429,37,129,129,129,3,1341,129,251,129,3,3,3,73,37,3,129,37,37,37,5,2,129,251,5,3,129,5,1287,37,17,5,5,37,3,251,37,5,5,81,37,3,37,3,1195,37,15,3,37,37,37,37,37,0,37,37,37,5,37,37,37,37,15,129,3,129,3,129,5,251,5,1201,3,37,37,37,5,37,37]),([w9,w14,w102,w124,w163,w232,w329,w409,w676,w820],[1687,119,5,147,119,5,55,119,55,5,237,119,5,127,33,33,5,33,33,33,1377,33,5,103,33,5,115,33,5,5,241,5,5,25,17,5,5,5,25,5,129,241,5,241,253,5,5,25,85,25,25,17,5,17,5]),([w9,w14,w102,w124,w165,w232,w329,w409,w676,w820],[7,7,121,119,7,1669,7,15,15,7,7,5,1661,7,15,7,51,7,121,7,7,119,121,79,79,15,67,119,15,37,15,15,69,15,7,173,7,7,101,7,7]),([w9,w14,w102,w124,w171,w232,w329,w409,w676,w820],[33,7,239,7,3,3,125,109,7,33,1537,3,3,3,3,7,1433,3,33,7,33,287,3,287,1329,469,79,3,33,33,191,49,17,105,83,81,129,3,3,3,143,87,69,3,33,7,19,7,7,101,33,7])]
def level1Part16 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w189,w232,w329,w409,w676,w820],[121,33,121,239,121,3,3,109,121,33,3,1539,3,3,3,3,33,3,3,3,3,121,3,215,3,33,1333,27,33,17,129,3,3,3,69,3,121,19,121,19,101,101,3]),([w9,w14,w102,w124,w232,w329,w367,w409,w676,w820],[291,125,289,575,137,1351,73,191,49,467,359,1217]),([w9,w14,w102,w124,w232,w329,w409,w676,w820,w867],[139,89,157,217,1441,107,93,145,165,285,1221,87,243]),([w9,w14,w102,w124,w232,w329,w409,w676,w820,w998],[1789,55,857,237,127,1491,1449,1445,361,1345,115,1303,149,751,371,251,1223,1219,253,85,17,3])]
def level1Part17 : List (List ℕ × List ℕ) := [([w9,w14,w102,w140,w162,w232,w329,w409,w676,w820],[1791,1683,1679,51,157,217,193,23,107,73,79,67,165,83,1225,37,267,87,69,173,101,7]),([w9,w14,w102,w141,w162,w232,w329,w409,w676,w820],[1793,125,1473,1457,107,469,105,83,81,143,87]),([w9,w14,w102,w162,w163,w232,w329,w409,w676,w820],[5,1713,67,5,5,55,55,5,237,5,127,27,27,27,5,779,27,5,5,115,5,67,5,5,229,5,5,229,5,251,67,5,67,253,5,5,229,85,85,229,17,5,17,5]),([w9,w14,w102,w162,w186,w232,w329,w409,w676,w820],[1797,53,239,125,109,471,137,1357,1353,27,269,81,191,1239,129,143,305,69,19,101,3])]
def level1Part18 : List (List ℕ × List ℕ) := [([w9,w14,w102,w162,w232,w269,w329,w409,w676,w820],[291,479,151,137,1371,73,1299,81,1259,105,305]),([w9,w14,w102,w162,w232,w269,w329,w409,w820],[283,3,133,573,409,203,215,131,381,131,17,175,99,69,741,3,245,111,141]),([w9,w14,w102,w162,w232,w329,w409,w517,w676,w820],[139,583,217,193,107,777,83,749,267,1249,285]),([w9,w14,w102,w162,w232,w329,w409,w517,w820],[825,223,117,351,133,785,407,407,771,1,59,175,231,17,99,31,405,233,7,57,121])]
def level1Part19 : List (List ℕ × List ℕ) := [([w9,w14,w102,w162,w232,w329,w409,w676,w685,w820],[139,89,151,1503,157,193,107,93,269,307,1283,145,143,1253,1243,165]),([w9,w14,w102,w162,w232,w329,w409,w676,w820,w976],[719,317,125,1497,475,475,107,73,515,635,371,515,37,1281,733,69,19,731,731]),([w9,w14,w102,w162,w232,w329,w409,w676,w820,w1018],[139,147,55,89,237,127,151,1501,103,107,93,115,269,307,371,129,143,733,69,85,17,17,3]),([w9,w14,w102,w162,w232,w329,w517,w676,w820],[49,1799,165,49,165,1705,165,49,165,1691,95,1695,49,49,1543,49,149,47,1507,49,49,49,165,49,165,425,107,1255,1361,1239,1363,1,1367,149,49,749,149,165,49,1287,1235,165,567,165,49,1251,1237,165,165,49,1365,149,1285,49,1241,165,165])]
def level1Part20 : List (List ℕ × List ℕ) := [([w9,w14,w102,w162,w232,w329,w517,w820],[49,49,231,171,9,231,149,111,821,231,111,231,49,117,351,231,389,7,797,49,231,49,149,49,111,7,49,49,407,49,17,231,149,111,111,231,49,1,59,231,1369,149,111,49,149,17,149,149,99,149,49,31,31,49,111,405,111,7,57,49,557,121,509,231,49,231,149,111,49,1245,1231]),([w9,w14,w102,w162,w269,w329,w409,w676,w820],[1383,191,827,1273,191,1265,145,579,191,801,191,1493,191,191,191,145,75,783,191,145,191,1373,1,73,191,145,1,1375,743,743,191,1257,145,1261,145,191,145,145,145,373,145,1271,75,1263,1707,191,191,1303,1279,191,145,145,145]),([w9,w14,w102,w162,w269,w329,w409,w820],[131,131,131,283,131,827,3,131,131,585,233,131,233,131,799,131,131,131,1495,131,409,131,131,233,3,131,17,131,775,131,381,131,641,1,59,131,233,17,233,233,1275,495,233,17,99,69,355,1269,233,3,201,57,737,233,201,141,141,233,131,131,131,439,327,1277,233,233]),([w9,w14,w102,w163,w232,w329,w409,w676,w820],[27,27,27,5,67,1715,67,67,67,67,67,67,27,27,25,67,5,67,27,27,67,27,27,27,27,5,27,27,5,1513,27,27,27,27,27,25,793,27,5,27,1379,27,27,27,27,25,27,5,27,27,27,27,5,67,5,5,5,229,17,5,5,5,229,5,2,67,27,27,67,67,27,27,25,1297,67,5,747,27,5,1229,27,27,5,27,229,27,25,25,745,229,229,25,5,1295,27,229,25,67,67,27,27,27,27,1301,5,67,67,27,5,229,25,27,5,229,25])]
def level1Part21 : List (List ℕ × List ℕ) := [([w9,w14,w103,w124,w162,w232,w329,w409,w676,w820],[3,7,33,53,7,53,239,7,3,3,109,7,33,3,33,1537,3,127,3,3,3,7,1521,3,33,3,7,33,287,3,127,79,3,33,27,33,27,33,129,3,3,3,69,3,33,7,19,7,7,101,33,7,3]),([w9,w14,w124,w162,w186,w232,w329,w409,w676,w820],[139,1753,119,5,147,119,5,55,119,55,5,89,237,119,5,33,33,151,33,1549,1377,5,5,241,5,25,5,25,103,5,33,269,81,107,93,5,5,129,241,5,241,143,1305,253,5,5,25,243,85,25,25,17,5,17]),([w9,w14,w124,w162,w186,w232,w329,w409,w820],[1755,283,17,1725,17,1551,17,1359,175,1355,201,17,17,17,1307,141,5]),([w9,w14,w124,w162,w189,w232,w329,w409,w676,w820],[5,5,839,23,5,55,55,5,237,23,5,287,127,127,287,5,779,5,5,5,5,103,3,5,23,5,5,23,5,251,103,5,103,253,5,5,23,85,23,23,17,5,17,5])]
def level1Part22 : List (List ℕ × List ℕ) := [([w9,w14,w124,w162,w189,w232,w329,w409,w820],[13,17,9,1741,13,17,831,13,215,13,17,219,17,1567,13,17,803,13,12,159,17,259,17,17,259,775,17,149,17,17,215,57,17,17,1331,17,771,755,215,17,141,141,753,13,13,17,17,5,559,559,215,17,343,341]),([w9,w14,w124,w162,w232,w260,w329,w409,w676,w820],[291,125,289,151,137,1371,1361,105,1343,81,1315,305]),([w9,w14,w124,w162,w232,w329,w409,w510,w676,w820],[139,207,157,217,193,145,777,105,83,81,267,565]),([w9,w14,w124,w162,w232,w329,w409,w676,w680,w820],[5,53,15,5,55,15,5,5,321,15,5,33,33,51,33,27,5,5,5,5,5,5,5,37,15,15,3,759,5,5,25,19,25,5,561,5,25,5])]
def level1Part23 : List (List ℕ × List ℕ) := [([w9,w14,w124,w162,w232,w329,w409,w676,w820,w1025],[1801,53,239,125,109,1573,471,137,339,27,191,1365,105,269,81,129,143,305,69,19,101,3]),([w9,w14,w124,w162,w232,w329,w409,w676,w888],[199,1731,1729,205,67,169,567,361,1313,563,561]),([w9,w14,w124,w162,w232,w329,w409,w680,w820],[11,3,1803,79,79,115,79,79,5,1743,79,115,79,3,79,215,15,79,115,15,15,79,5,79,79,3,33,79,115,79,3,79,3,1561,3,79,3,79,1557,33,75,3,805,79,5,115,115,5,3,1375,115,5,5,1367,25,5,33,25,115,39,3,1347,5,79,3,115,79,5,81,79,3,215,115,3,79,3,215,3,79,3,79,3,115,79,3,79,25,79,79,25,5,79,79,15,79,3,115,5,115,5,215,3,115,3,79,25,1309,33,79,25]),([w9,w14,w124,w162,w232,w329,w588,w676,w820],[199,1735,125,237,5,543,67,169,383,49,15,443,5,63,1,17])]
def level1Part24 : List (List ℕ × List ℕ) := [([w9,w14,w124,w162,w232,w588,w676,w820],[15,87,87,1,7,199,87,199,87,87,24,87,1,87,1,1,1,87,331,87,205,5,153,87,1,1,1,1,299,1,299,1,169,1,383,1,1,1,521,361,15,443,761,1,1,1,5,647,1,4,1313,1,1,1,1,551,1,1,87,87,1,195,209,519,1,1]),([w9,w14,w124,w162,w329,w409,w676,w888],[15,669,659,1,7,657,199,653,63,767,767,1,765,765,1,597,1,1,441,331,15,63,491,1,1325,1,1,205,1,299,1,299,1,63,1,1,1,1,169,15,63,651,1,1327,1,1,361,4,63,1,563,63,1,63,1,1,1,1,1,265,213,1,195,63,1,1,209]),([w9,w14,w124,w189,w232,w329,w409,w676,w820],[11,3,1805,23,23,103,23,5,23,3,23,103,23,23,103,23,23,23,11,5,1747,23,23,23,23,41,3,1575,33,3,287,1569,287,3,3,3,23,287,23,23,3,23,5,103,1381,103,3,103,5,5,23,23,17,5,105,5,23,3,103,3,103,3,23,3,23,5,23,3,1341,103,103,3,23,103,23,23,3,1339,23,3,1337,23,3,103,23,5,23,23,23,23,23,773,23,23,23,5,23,23,23,23,23,287,3,103,5,769,769,103,3,103,3,23,23,23,5,23,23]),([w9,w14,w124,w232,w588,w676,w820],[7,7,29,1,1,7,29,15,1,1751,29,1,29,1,1,29,1,1,1,1,29,195,29,7,543,29,29,1,1,1,1,1,1,169,1,1,383,1,1,1,1,1,1,15,347,347,1,1,1,6,347,1,1,1,1,1,1,1,1,1,1,29,7,29,7,1,1,209,15,1349,427,1,1,1,1])]
def level1Part25 : List (List ℕ × List ℕ) := [([w9,w14,w124,w329,w409,w676,w888],[7,7,29,1,1,29,63,15,1,1,1,1,715,29,1,1,7,29,29,1,1,7,63,29,29,1,1,29,1,1,1,195,29,1,63,1,1,1,1,1,1,1,169,1,1,6,63,1,1,1,1,1,15,63,1,1,1,1,1,1,1,1,29,7,29,7,1,1,63,15,1,1,1,1,209,441]),([w9,w48,w102,w124,w162,w232,w329,w409,w676,w820],[1791,1777,1771,157,217,781,73,1383,165,105,83,81,267,87]),([w9,w102,w103,w124,w162,w232,w329,w409,w676,w820],[121,33,53,121,239,121,3,3,109,121,33,3,1539,3,795,3,3,3,3,121,3,311,3,33,1519,3,3,27,33,33,129,3,3,3,69,3,121,19,121,19,101,101,3]),([w9,w102,w124,w141,w162,w232,w329,w409,w676,w820],[139,89,107,93,1481,1467,203,83,81,143,61,243])]
def level1Part26 : List (List ℕ × List ℕ) := [([w9,w102,w124,w141,w162,w232,w329,w409,w820],[419,283,17,845,1551,297,17,17,17,1483,175,1469,201,17,17,17,31,141,5]),([w9,w102,w124,w162,w171,w232,w329,w409,w676,w820],[55,125,237,127,1547,1545,115,1493,149,105,1437,1431,1419,1399,251,1395,1393,253,85,17,5]),([w9,w102,w124,w162,w171,w232,w329,w409,w820],[13,17,17,1809,13,573,13,17,351,13,17,1567,13,17,803,13,803,381,59,17,17,17,219,17,1495,17,573,149,17,785,375,17,573,1439,17,17,1435,17,785,787,17,787,1391,1387,31,31,17,245,57,141,141,1389,13,13,17,17,5,1403,295,17,343,341]),([w9,w102,w124,w162,w232,w329,w338,w409,w676,w820],[291,125,1563,73,191,49,105,575,81,359,309])]
def level1Part27 : List (List ℕ × List ℕ) := [([w9,w102,w124,w162,w232,w329,w409,w562,w676,w820],[819,71,205,153,339,153,579,1505,579,35,83,81,571,1425,43,271,1407,403,1403]),([w9,w102,w124,w162,w232,w329,w409,w580,w820],[89,23,1,145,165,15,225,197,43,61]),([w9,w102,w124,w162,w232,w329,w409,w676,w678,w820],[53,55,89,23,107,93,51,27,145,165,1503,157,83,81,37,1427,143,1423,1409,19,5]),([w9,w102,w124,w162,w232,w329,w409,w676,w820,w832],[89,107,93,145,165,105,83,1441,113,87,193])]
def level1Part28 : List (List ℕ × List ℕ) := [([w9,w102,w124,w162,w232,w329,w409,w676,w820,w1070],[53,239,125,109,287,205,153,79,339,27,191,49,105,83,81,129,143,87,69,19,101,3]),([w9,w102,w124,w162,w232,w329,w409,w676,w832],[193,1807,29,1831,113,1825,193,137,193,193,137,1549,137,137,865,137,193,805,475,475,793,21,783,783,137,1405,193,1401,193,39,83,1417,137,1399,1443,493,1429,137,193,137,193,193,193,193,193,137,1501,1445,137,137,193,193,1397]),([w9,w102,w124,w162,w232,w329,w409,w676,w888],[71,71,43,103,15,541,43,311,15,1511,567,43,35,349,225,81,151,43,61,43,43]),([w9,w102,w124,w162,w232,w329,w409,w685,w820],[89,103,115,735,111,225,197,43,271])]
def level1Part29 : List (List ℕ × List ℕ) := [([w9,w102,w124,w162,w232,w329,w473,w676,w820],[205,387,385,23,1559,539,165,203,83,197,113,61]),([w9,w102,w124,w162,w232,w329,w517,w676,w820],[723,89,689,103,115,739,571,111,225,197,43,271]),([w9,w102,w124,w162,w232,w329,w588,w676,w820],[1817,71,103,367,115,539,421,149,35,1451,81,235]),([w9,w102,w124,w162,w232,w338,w409,w676,w820],[217,151,29,1833,217,1819,309,125,217,217,471,151,763,471,151,471,217,1561,123,151,1513,151,151,41,1507,151,217,151,151,1419,1447,29,81,1413,217,151,151,151,217,217,151,373,217,1415,217,471,151,1449,151,1421,217,151,217])]
def level1Part30 : List (List ℕ × List ℕ) := [([w9,w102,w124,w162,w232,w409,w588,w676,w820],[25,817,23,205,1,565,363,145,271,41,1509,35,537,83,197,271,271,43,43,43]),([w9,w102,w124,w162,w232,w588,w676,w820],[61,309,61,271,5,459,61,61,25,61,851,5,61,61,473,309,271,5,535,309,1553,15,61,1,367,1,309,61,309,153,35,77,15,271,61,41,271,421,15,271,35,271,337,329,61,225,537,301,61,197,473,61,61,61,61,8,61,473,61,43,61,61,309,271,1453,61,679,61,473]),([w9,w102,w124,w162,w269,w329,w409,w676,w820],[89,1577,103,115,739,735,675,575,307,43,271]),([w9,w102,w124,w162,w329,w409,w676,w820,w888],[89,23,363,153,165,35,337,145,83,1455,473])]
def level1Part31 : List (List ℕ × List ℕ) := [([w9,w102,w124,w162,w329,w409,w676,w888],[113,113,113,43,459,113,235,32,113,43,43,71,113,43,113,411,113,411,113,235,1,43,1,113,43,15,153,35,77,43,235,43,43,43,15,43,35,15,43,337,225,235,449,43,301,43,329,349,8,235,43,43,151,43,43,43,43,43,113,113,43,577,235,43,43,569]),([w9,w102,w124,w232,w329,w367,w409,w676,w820],[71,103,115,1515,149,35,235,1451,525,81]),([w9,w102,w124,w232,w329,w409,w676,w820,w867],[89,363,23,145,165,35,1455,473,531,83]),([w9,w102,w124,w232,w329,w409,w676,w820,w998],[857,115,5,1517,149,35,577,1453,119,5])]
def level1Part32 : List (List ℕ × List ℕ) := [([w9,w102,w141,w162,w232,w329,w409,w676,w820],[157,1835,157,1841,157,289,289,125,157,157,11,1839,1575,1479,289,1465,157,1461,157,1475,289,1459,157,493,1489,289,157,21,1487,289,157,47,61,289,157,157,1477,157,157,373,157,791,75,1463,157,1573,1499,1491,289,289,157,157,157]),([w9,w102,w141,w162,w232,w329,w409,w820],[13,13,3,1837,9,13,219,3,845,13,203,13,219,13,351,13,389,7,13,297,13,219,13,203,13,219,59,13,185,17,219,219,1485,203,7,175,789,407,3,201,219,203,57,219,219,505,17,99,69,31,31,219,203,405,3,203,7,57,219,155,121,141,141,1471,13,13,327,219,203,219,343,341]),([w9,w102,w141,w162,w232,w409,w820],[13,13,13,7,487,13,9,7,13,13,7,547,13,203,13,7,31,7,13,47,7,7,13,13,13,13,13,13,13,7,31,13,13,47,13,57,57,57,487,203,7,487,31,31,7,487,47,57,203,57,57,31,31,7,57,47,203,31,31,7,47,7,47,7,13,7,13,13,155,155,57,57,203,69,31,7,47,7]),([w9,w102,w162,w232,w269,w329,w409,w676,w820],[71,71,71,103,15,541,153,311,575,81,151,529,579,527,15,1511,529,579,35,61,271,447])]
def level1Part33 : List (List ℕ × List ℕ) := [([w9,w102,w162,w232,w329,w409,w517,w676,w820],[25,583,23,205,1,777,363,83,197,681,1505,145,579,527,43,43,25,1509,447,43,447]),([w9,w103,w124,w162,w232,w329,w409,w676,w820],[3,51,51,127,51,7,51,127,51,3,1853,51,477,51,51,127,51,7,125,7,7,51,51,51,7,3,33,3,1541,127,127,3,3,3,3,3,51,3,1523,51,33,3,51,33,127,127,127,3,801,127,127,7,1543,51,51,33,33,51,127,3,127,51,51,7,51,3,1535,477,127,3,51,477,51,51,3,1533,51,3,1531,51,3,127,51,51,51,51,51,51,7,10,51,51,7,7,51,51,51,51,7,1555,3,127,33,127,127,477,3,127,3,51,7,51,33,51,7]),([w9,w103,w124,w162,w232,w329,w409,w820],[3,13,1849,13,1851,13,1855,13,133,13,311,133,13,133,3,1551,13,803,13,133,7,133,3,127,259,127,799,799,133,175,311,797,797,133,201,133,375,133,133,1529,127,1527,133,133,1525,133,31,31,311,133,133,133,133,311,133,141,133,133,13,13,327,439,127,133,311,133,133]),([w9,w124,w162,w189,w232,w329,w409,w676,w820],[5,839,1861,35,779,775,149,35,103,1571,5,115,411,1553])]
def level1Part34 : List (List ℕ × List ℕ) := [([w9,w124,w162,w232,w329,w409,w510,w676,w820],[207,145,153,777,809,83,23,197,1565,153,153,153,43,43,565,363]),([w9,w124,w162,w232,w329,w409,w676,w680,w820],[89,5,321,145,165,15,225,807,23,197,43,61,25,759,5,561]),([w9,w124,w162,w232,w588,w676,w820],[61,1,1,5,199,61,15,15,1,61,851,61,1,1,1,61,1,1,1,77,1,1,1,61,1,1,1,383,1,1,1,1,1,1,1,213,61,61,5,443,205,301,1,1,1,1,1,5,61,61,1,1,1,14,61,1,1,1,1,1,1,1,1,1,1,61,15,1,1,195,5,61,15,519,205,1,1,1,1]),([w9,w124,w162,w329,w409,w676,w888],[313,1,1,15,199,153,313,63,15,1,40,313,1,1,1,1,1,15,313,1,77,1,1,63,1,1,1,1,1,1,1,1,1,1,169,1,15,63,63,449,1,1,301,1,1,1,213,213,1,14,63,1,1,1,1,1,15,63,1,1,1,1,1,1,1,1,265,15,1,1,195,153,63,15,1,1,1,1,209,331])]
def level1Part35 : List (List ℕ × List ℕ) := [([w9,w189,w232,w329,w409,w676,w820],[23,1871,23,23,23,23,35,23,23,23,23,23,23,23,23,23,23,35,35,35,35,35,35,23,23,23,23,1579,23,23,23,23,35,35,35,23,23,35,23,23,23,687,35,23,23,23,685,35,23,23,23,23,35,23,23,23,23,23,23,23,23,23,23,23,811,811,35,35,35,35,23,23,23,23,23,23]),([w14,w48,w102,w124,w162,w232,w329,w409,w676,w820],[1793,1779,1767,1581,73,191,49,105,83,81,143,87]),([w14,w102,w124,w140,w162,w232,w329,w409,w676,w820],[127,33,33,33,139,33,151,33,1807,1753,33,5,103,33,5,107,73,115,33,5,1687,5,5,5,25,5,25,147,119,5,55,5,89,5,5,83,307,129,241,5,241,143,1585,253,5,5,25,243,85,25,25,17,5,17]),([w14,w102,w124,w140,w162,w232,w329,w409,w820],[1849,419,17,1755,297,17,17,175,1681,201,17,1637,17,17,31,1583,5])]
def level1Part36 : List (List ℕ × List ℕ) := [([w14,w102,w124,w140,w162,w232,w409,w676,w820],[445,139,533,1757,93,431,621,1685,613,623,501,89,497,429,499]),([w14,w102,w124,w162,w165,w232,w329,w409,w676,w820],[127,53,53,53,5,5,839,53,5,115,53,5,5,1713,5,5,5,5,315,5,5,147,5,5,147,55,5,5,251,315,5,315,253,5,5,147,85,85,147,17,5,17,5]),([w14,w102,w124,w162,w165,w232,w329,w409,w820],[1851,13,13,219,17,13,17,13,17,13,1741,13,17,159,17,259,17,17,259,827,17,149,17,375,17,813,57,17,17,1659,17,825,223,375,813,3,31,31,17,581,1587,581,13,13,17,17,5,905,119,295,17,1589,341]),([w14,w102,w124,w162,w232,w236,w329,w409,w676,w820],[477,3,3,3,3,3,55,103,3,55,3,3,215,3,15,67,55,55,3,55,55,15,55,55,3,1631,3,3,819,413,3,15,3,1625,3,109,15,15,69,3,15,463,173,403,465,101,15,101,3])]
def level1Part37 : List (List ℕ × List ℕ) := [([w14,w102,w124,w162,w232,w236,w329,w409,w820],[133,203,573,215,215,13,259,3,111,437,1623,283,813,69,31,3,141,55]),([w14,w102,w124,w162,w232,w329,w336,w409,w676,w820],[127,3,3,289,3,3,291,3,137,5,103,3,5,1737,3,73,115,3,5,27,5,5,191,5,5,49,5,467,3,5,81,1647,3,3,55,3,15,3,359,317,333,3,5,317,125,109,15,5,317,19,85,19,17,5,17]),([w14,w102,w124,w162,w232,w329,w336,w409,w820],[311,219,17,297,17,1733,17,17,585,355,49,17,1649,413,601,1591,5]),([w14,w102,w124,w162,w232,w329,w409,w473,w676,w820],[157,217,193,107,207,145,583,285,83,1671,267,817])]
def level1Part38 : List (List ℕ × List ℕ) := [([w14,w102,w124,w162,w232,w329,w409,w676,w677,w820],[51,33,33,33,5,23,33,5,5,321,33,5,27,5,5,5,5,5,5,5,37,15,5,15,55,15,5,221,5,5,5,25,19,25,5,1599,5,25,5]),([w14,w102,w124,w162,w232,w329,w409,w676,w820,w1074],[51,157,217,193,23,415,73,79,67,1707,165,285,83,365,37,177,87,69,173,101,3]),([w14,w102,w124,w162,w232,w329,w409,w677,w820],[7,109,109,33,5,1839,33,109,237,109,109,5,109,7,7,109,7,7,109,237,33,109,5,1747,109,237,109,425,15,107,109,109,7,109,5,109,109,5,237,237,5,5,109,5,5,1695,25,5,119,25,109,109,5,83,5,237,5,119,29,5,1675,237,237,5,1653,109,109,15,109,7,109,1641,15,21,7,1643,109,5,109,5,109,1613,15,109,7,815,7,1597,1607,7,5,815,109,7,109,33,237,5,237,5,109,15,109,5,1605,7,1595,15,1593,7]),([w14,w102,w124,w162,w232,w329,w409,w689,w820],[227,461,401,1813,399,833,115,149,263,281,457,451,3])]
def level1Part39 : List (List ℕ × List ℕ) := [([w14,w102,w124,w162,w232,w329,w409,w710,w820],[227,5,65,103,265,73,115,27,49,3,5,167,3,549,17]),([w14,w102,w124,w162,w232,w335,w409,w676,w820],[227,151,137,103,73,713,303,397,3,697,423,333,353]),([w14,w102,w124,w162,w232,w409,w588,w676,w820],[227,163,163,65,255,565,321,303,1699,365,3,177,221,353]),([w14,w102,w124,w162,w232,w409,w676,w820,w976],[227,1821,531,255,93,321,711,303,397,189,1677,1141,1655,423,353,221])]
def level1Part40 : List (List ℕ × List ℕ) := [([w14,w102,w124,w162,w232,w409,w710,w820],[11,227,11,95,11,461,11,333,11,163,5,11,11,221,11,95,11,399,11,11,11,221,11,265,11,221,11,303,95,1689,5,95,397,95,221,95,95,189,263,333,281,221,3,3,221,333,177,5,333,729,21,221,3,221,221,549,221,11,11,95,395,333,221,701,221]),([w14,w102,w124,w162,w232,w409,w820,w976],[155,34,155,9,155,9,155,247,155,163,155,155,155,9,26,155,9,59,161,155,161,57,161,9,9,20,9,18,189,9,189,9,69,9,247,9,707,9,9,9,9,247,135,135,155,155,9,9,247,273,171,13]),([w14,w102,w124,w162,w236,w329,w409,w676,w820],[3,1853,239,239,3,3,1841,55,239,55,55,3,239,3,3,7,239,55,55,3,1825,7,239,55,55,3,239,55,55,3,239,3,3,73,121,3,239,55,55,239,55,55,55,55,3,55,55,7,1705,55,55,15,55,55,7,55,39,3,83,55,55,55,7,55,3,1633,55,15,7,319,7,1629,55,15,3,319,3,55,257,3,1635,55,55,15,55,319,55,55,7,823,319,319,7,7,55,319,55,239,3,239,3,55,55,55,55,1639,15,55,3,319,7,55,15,319,7]),([w14,w102,w124,w162,w236,w329,w409,w820],[1855,13,13,845,13,845,13,1809,13,13,7,13,13,223,13,13,1725,13,831,13,13,13,413,223,13,185,55,259,55,3,1637,175,355,821,821,223,201,223,223,223,223,57,609,55,495,223,223,99,223,69,31,413,177,3,7,57,413,155,141,141,223,13,13,327,439,55,295,413,223,223])]
def level1Part41 : List (List ℕ × List ℕ) := [([w14,w102,w124,w162,w329,w335,w409,w676,w820],[227,5,65,103,73,115,27,49,3,3,3,167,17]),([w14,w102,w124,w162,w329,w409,w676,w820,w888],[71,1843,1829,1827,177,1749,93,177,321,1739,177,177,1717,1711,1709,39,393,1657,221,1655]),([w14,w102,w124,w162,w335,w409,w820],[3,167,3,3,36,31,9,9,31,9,9,3,31,3,31,31,31,3,31,31,167,9,9,3,28,167,9,9,3,3,3,31,31,167,161,167,9,9,9,3,9,9,9,22,9,31,9,9,189,9,3,9,9,31,9,9,9,3,9,9,3,247,31,135,31,31,3,167,3,9,9,9,9,247,3,31,31,171,171]),([w14,w102,w124,w165,w232,w329,w409,w676,w820],[7,53,53,53,5,53,7,53,53,5,1833,53,7,53,53,53,7,1831,7,53,147,53,5,53,53,15,1745,53,53,7,53,13,5,1743,53,53,53,53,5,147,1719,119,147,5,827,147,5,5,147,53,17,5,1721,5,147,7,315,3,5,53,7,147,5,53,5,147,5,315,53,15,147,315,53,15,7,147,5,1667,53,5,53,53,5,53,147,53,53,7,1665,147,147,7,5,53,147,53,53,7,53,53,147,5,1673,119,315,15,53,5,147,7,53,5,147,7])]
def level1Part42 : List (List ℕ × List ℕ) := [([w14,w102,w162,w163,w232,w329,w409,w676,w820],[227,401,1845,399,841,115,27,149,457,451,1689,17]),([w14,w102,w162,w232,w329,w336,w409,w676,w820],[261,261,137,317,523,665,1761,73,3,53,317,513,359,317,511,627,625,317,125,19,317]),([w14,w102,w162,w232,w329,w409,w517,w676,w820],[401,163,163,65,255,1759,321,123,365,457,177,1699,221,699,353]),([w14,w102,w162,w232,w329,w409,w517,w820],[117,117,9,117,409,117,163,117,117,163,117,163,117,45,117,9,117,9,117,59,117,59,117,59,117,161,9,437,9,9,117,9,31,31,9,9,9,9,9,9,1701,9,117,9,175,9,18,117,135,135,117,117,9,295,9,117,273,171])]
def level1Part43 : List (List ℕ × List ℕ) := [([w14,w102,w162,w232,w329,w517,w820],[49,335,49,49,9,9,49,111,49,9,49,9,9,49,163,49,49,49,49,9,1723,9,9,111,111,1697,9,9,117,59,1693,829,161,829,9,111,9,9,9,9,9,9,9,9,9,9,22,111,9,9,9,9,9,111,111,9,1703,9,9,20,9,117,135,135,49,49,389,117,9,9,111,111,9,9,273,273,171,171]),([w14,w124,w162,w232,w329,w336,w409,w676,w820],[1863,67,585,1763,49,15,315,655,63,1735,333,643,125,237,17]),([w14,w124,w162,w232,w329,w409,w510,w676,w820],[1869,1865,65,303,1759,39,365,587,177,565,221,321,1727]),([w14,w124,w162,w232,w329,w510,w676,w820],[11,93,11,1857,11,73,11,73,11,11,11,38,11,93,93,841,21,93,93,73,93,843,93,93,93,263,73,73,73,3,281,833,11,93,53,587,73,73,11,177,73,11,21,93,73,481,73,11,73,93,3,11,93,93,757,11,93,11,93,483,73,73,835,11,93])]
def level1Part44 : List (List ℕ × List ℕ) := [([w14,w124,w162,w329,w510,w676,w820],[11,11,21,11,11,671,11,11,11,11,11,11,11,11,11,11,42,11,21,11,21,379,21,21,207,21,21,21,1765,21,11,21,11,21,21,21,207,53,177,11,377,837,455,11,11,21,21,21,21,481,207,11,207,11,11,207,21,21,11,11,11,21,21,11,11,11,11,11,21,21,483,177,207,53,453,453,11,11,21,21]),([w14,w124,w189,w232,w329,w409,w820],[3,44,45,9,9,3,335,45,45,181,3,3,45,3,45,45,45,3,45,45,9,589,9,3,9,9,9,9,9,9,9,45,9,9,485,9,3,181,9,3,9,3,45,45,9,181,3,28,181,9,3,9,9,9,3,181,3,45,9,9,26,9,45,135,45,45,3,9,9,255,255,181,3,9,3,45,45,45,45]),([w48,w102,w124,w162,w232,w329,w409,w676,w820],[1795,139,1781,291,1797,139,1805,781,1787,291,1773,139,1803,139,139,291,41,1799,139,139,139,139,1783,291,1769,139,291,139,291,139,47,1785,291,139,139,139,373,139,1775,1811,1801,139,1789,291,291,139,139,139]),([w102,w124,w162,w232,w329,w336,w409,w676,w820],[103,367,115,585,421,149,35,81,235,1817,525,71])]
def level1Part45 : List (List ℕ × List ℕ) := [([w102,w124,w162,w232,w329,w409,w473,w676,w820],[23,71,1,207,363,145,71,41,583,809,83,197,71,71,43,43,25,817,43]),([w102,w124,w162,w232,w329,w409,w676,w820,w832],[11,1867,11,93,11,321,11,303,1847,189,189,39,25,393,855,21,1827,1823,221,1821,531,65,11]),([w102,w124,w162,w232,w329,w409,w676,w832],[11,95,3,11,1859,11,11,11,65,38,11,65,805,11,11,11,11,25,303,95,1845,21,95,95,65,95,65,95,95,189,263,137,39,65,3,65,281,65,1813,11,25,393,53,855,137,65,137,65,137,11,21,415,65,65,65,11,65,417,65,11,65,11,11,11,95,395,137,65,65,11,847]),([w102,w124,w162,w232,w329,w473,w676,w820],[71,89,71,71,1861,15,71,71,71,1,205,1,71,89,71,89,89,77,15,89,71,89,71,41,89,387,15,89,89,89,89,329,71,71,225,71,281,849,89,197,197,89,71,71,71,71,71,89,32,71,89,25,71,385,25,89,71,89,89,43,89,71,89,857,71,71,1815,89,89])]
def level1Part46 : List (List ℕ × List ℕ) := [([w102,w124,w162,w329,w409,w676,w832],[11,21,11,11,639,11,11,65,11,11,42,11,21,11,11,11,11,11,11,21,379,21,21,65,21,21,21,21,21,11,21,11,11,21,189,21,65,53,65,377,21,21,455,11,11,21,435,853,21,21,21,11,65,11,11,11,417,65,21,11,11,21,21,11,11,11,11,11,21,21,395,177,65,53,21,21,11,11,263,263]),([w102,w124,w232,w329,w409,w676,w832],[11,95,11,3,3,11,39,3,3,65,11,3,717,11,11,11,3,11,11,3,39,95,39,39,25,65,25,11,11,3,189,95,3,39,3,39,65,39,39,11,11,3,1117,39,3,39,65,39,3,11,11,3,39,417,39,65,11,11,25,29,11,11,11,11,3,95,25,39,3,39,3,65,25,11,11,349,29]),([w102,w141,w162,w232,w329,w409,w820],[3,97,97,3,44,97,9,9,3,3,97,9,3,3,59,97,97,161,97,9,9,9,3,859,97,3,861,9,9,489,163,419,3,391,391,9,97,9,9,3,9,9,419,9,9,9,3,36,97,9,3,9,9,9,3,97,3,419,9,9,34,9,117,135,135,97,3,327,95,9,9,97,3,9,3,273,117,171,171]),([w124,w162,w232,w329,w473,w676,w820],[1,77,1,1,1,169,1,1,207,1,1,1,387,1,1,1,1,1,1,1,213,213,153,15,207,153,15,199,367,863,1,1,1,1,1,15,15,15,591,591,1,1,1,40,591,1,1,1,207,385,207,1,1,1,207,1,1,1,1,1,1,1,1,1,1,1,1,195,119,209,15,207,15,265,23,1,1,1,1])]
def level1Chunks := [level1Part0,level1Part1,level1Part2,level1Part3,level1Part4,level1Part5,level1Part6,level1Part7,level1Part8,level1Part9,level1Part10,level1Part11,level1Part12,level1Part13,level1Part14,level1Part15,level1Part16,level1Part17,level1Part18,level1Part19,level1Part20,level1Part21,level1Part22,level1Part23,level1Part24,level1Part25,level1Part26,level1Part27,level1Part28,level1Part29,level1Part30,level1Part31,level1Part32,level1Part33,level1Part34,level1Part35,level1Part36,level1Part37,level1Part38,level1Part39,level1Part40,level1Part41,level1Part42,level1Part43,level1Part44,level1Part45,level1Part46]
def level1 := joinChunks level1Chunks
def rows1 := level1.map Prod.fst
def level0Part0 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w409],[3,13,13,13,13,13,13,99,13,13,13,13,3,13,13,13,99,13,13,13,3,13,3,3,1073,13,99,13,13,245,13,13,99,3,3,13,3,13,407,13,13,99,13,3,13,13,3,99,3,13,99,3,3,13,17,17,3,989,99,99,99,99,99,17,17,99,99,245,99,99,3,245,17,245,505,245,3,99,3,99,405,99,3,99,13,13,13,3,13,3,99,17,245,17,99,3,99,3,343,121]),([w9,w14,w102,w124,w162,w232,w409,w820],[7,13,7,13,13,13,13,57,13,9,7,13,13,7,547,13,547,13,7,31,7,13,47,7,7,13,13,7,260,13,57,13,13,57,13,13,1041,13,13,31,7,7,13,7,13,57,13,13,13,13,13,13,7,31,13,13,47,13,57,57,57,57,57,7,987,57,31,31,57,47,47,57,437,57,57,31,31,7,57,47,603,31,31,7,47,7,47,7,13,7,13,7,13,13,57,57,57,57,295,69,31,7,47,7]),([w9,w14,w102,w162,w232,w329,w409,w820],[3,13,7,13,13,13,7,283,13,159,13,3,13,13,13,159,13,7,41,7,13,629,7,3,13,3,13,159,13,13,105,3,3,13,3,13,41,7,3,13,7,3,297,13,159,13,3,105,3,13,159,3,3,41,13,13,185,13,159,105,105,3,159,159,41,41,7,159,3,159,3,105,41,41,3,105,105,3,41,41,159,155,159,7,629,7,13,7,13,3,13,3,159,159,105,3,159,3,41,7,341,7]),([w9,w102,w162,w232,w329,w409,w676,w820],[77,261,41,15,35,35,15,15,77,35,15,15,1139,77,77,41,15,15,77,77,77,35,280,261,35,35,15,35,35,261,35,35,41,77,41,15,261,77,261,77,77,35,35,35,15,35,35,35,77,35,35,77,35,35,77,35,15,15,35,77,35,35,77,15,15,687,35,77,35,15,685,35,77,35,15,15,35,77,35,77,77,77,41,77,15,77,77,15,261,41,35,35,35,15,35,15,77,41,77,15,77,77])]
def level0Part1 : List (List ℕ × List ℕ) := [([w9,w14,w124,w232,w329,w409,w676,w820],[7,7,29,1,1,7,29,15,29,123,15,1,1,1,1,715,29,1,1,29,1,1,1,1,29,195,29,7,123,29,29,1,1,29,1,1,1,1,1,1,169,1,1,123,1,1,1,1,1,1,1,1,1,15,15,347,1,1,347,1,1,1,200,347,1,1,1,198,123,1,1,1,1,1,123,1,1,1,1,1,1,1,1,1,1,29,7,29,7,1,1,209,15,123,15,1,1,1,1,1,1]),([w9,w14,w124,w162,w232,w329,w409,w820],[7,7,185,59,59,7,1123,185,59,59,7,185,185,185,59,59,1,211,7,185,211,7,1,59,59,185,59,59,185,409,185,7,59,185,211,7,1,7,1,59,17,1,1031,59,661,59,59,59,17,1,1029,59,211,1,59,211,1,59,661,59,17,17,59,211,59,1,59,17,59,59,517,211,211,1,245,211,1,57,59,59,211,59,1,211,1,161,7,185,7,59,1,59,17,295,215,59,17,211,1,211,1]),([w9,w124,w162,w232,w329,w409,w676,w820],[387,1,1,5,199,119,15,15,385,279,15,1,374,691,1,1,1,1,1,691,1,1,1,77,1,1,169,1,169,1,1,279,1,1,663,1,1,1,1,1,1,1,1,1,213,213,153,5,279,5,449,1,1,301,1,1,1,1,1,5,15,279,1,1,279,1,1,1,278,279,1,1,1,276,279,1,1,1,1,1,279,1,1,1,1,1,1,1,1,1,1,265,15,1,1,195,5,209,15,279,5,1,1,1,1,1,1]),([w14,w102,w124,w232,w329,w409,w676,w820],[3,11,3,3,11,11,11,39,3,3,1137,11,39,3,11,163,11,11,11,11,3,370,11,249,11,11,95,11,3,3,11,39,3,3,249,11,3,717,11,11,11,11,249,11,3,39,95,39,39,25,249,25,11,11,95,189,25,3,39,3,39,249,39,39,11,11,3,249,39,3,1113,39,249,39,3,11,11,39,249,39,249,11,11,25,25,11,11,11,11,3,11,3,95,25,39,3,39,3,249,25,11,11,249,25])]
def level0Part2 : List (List ℕ × List ℕ) := [([w14,w102,w124,w162,w232,w329,w409,w820],[3,187,3,3,372,187,9,9,187,9,9,187,247,3,3,187,3,187,163,117,3,187,187,187,9,9,3,354,187,9,9,3,3,187,9,3,3,59,117,187,161,187,9,9,9,3,9,9,9,9,9,9,344,9,342,9,9,189,9,9,247,9,9,3,9,9,707,9,9,9,3,332,247,9,3,9,9,9,3,247,3,1101,9,9,322,9,117,135,135,187,3,187,3,9,9,9,9,247,3,9,3,273,117,171,171]),([w14,w102,w124,w162,w329,w409,w676,w820],[11,11,5,227,11,21,11,11,461,11,5,11,11,11,21,11,11,11,11,11,368,11,21,11,11,21,11,5,399,11,11,265,11,11,352,11,21,11,5,11,11,11,21,11,5,379,5,21,369,5,5,397,21,21,21,5,21,5,21,21,21,369,5,5,377,21,21,455,11,5,5,21,21,5,21,21,5,433,369,11,5,369,21,21,21,11,11,21,21,5,11,11,11,11,11,11,21,5,395,5,369,5,21,21,11,5,21,21]),([w9,w14,w102,w124,w232,w329,w409,w676,w820],[3,29,29,39,29,123,3,1115,29,39,29,39,25,29,11,1111,29,123,29,29,7,1087,29,39,3,29,29,39,7,1071,29,39,29,29,29,123,3,1069,29,29,39,123,15,39,39,39,1,29,1,807,39,123,39,29,3,39,123,39,7,29,15,123,123,29,39,39,39,29,39,123,3,963,39,29,7,959,39,29,25,123,39,29,29,123,29,29,15,123,29,29,39,123,39,39,29,123,29]),([w9,w14,w102,w124,w162,w232,w329,w409,w820],[3,13,13,13,13,286,9,283,13,292,13,3,326,13,296,13,300,13,351,13,389,7,268,13,13,3,258,13,208,13,212,13,13,409,7,13,13,407,3,13,13,172,13,297,13,176,13,13,381,13,641,1,59,13,185,159,17,259,17,3,164,104,146,175,355,7,160,64,150,201,895,375,437,8,57,609,17,495,505,14,17,99,50,69,31,31,108,603,405,3,245,7,57,601,155,121,141,141,76,13,13,13,327,439,17,295,925,343,341])]
def level0Part3 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w329,w409,w676,w820],[11,693,293,415,293,21,5,695,293,695,293,453,21,21,5,705,293,21,293,21,7,999,7,507,507,21,435,671,7,619,943,21,941,21,21,1065,116,21,971,21,5,639,555,521,1,503,503,21,1,21,937,21,21,379,21,599,7,995,21,21,21,993,21,21,21,21,119,945,377,21,295,21,5,617,617,21,7,21,21,433,433,21,939,21,21,21,21,21,5,21,293,329,1023,21,961,947,21,21,21]),([w9,w14,w102,w124,w162,w232,w329,w676,w820],[3,667,667,91,1001,345,965,91,5,1093,3,275,917,91,5,91,553,281,91,91,3,789,91,91,91,1037,91,275,33,1055,91,91,91,91,3,91,345,91,5,1003,15,929,345,275,345,91,1,91,345,491,91,967,3,741,91,275,91,91,15,105,91,91,91,509,935,275,91,611,611,91,343,91,5,915,91,275,275,91,3,275,33,91,91,423,5,605,91,605,1099,91,345,91,955,275,91,91,907]),([w9,w102,w124,w162,w232,w329,w409,w676,w820],[205,721,387,723,5,459,71,1129,385,358,25,366,232,360,5,1131,901,1133,1079,689,5,535,535,270,15,541,673,367,1,272,1,677,677,274,595,153,35,77,15,539,244,262,571,421,41,1085,234,264,15,35,230,35,675,337,329,349,119,225,225,250,449,537,301,1067,5,197,197,252,151,1051,529,681,216,527,1061,15,248,228,246,25,242,236,240,25,1057,525,531,447,1049,43,1045,5,1047,1135,1089,1083,254,1063,1059,679,218,1043]),([w9,w14,w102,w124,w162,w232,w329,w409,w676],[15,1125,179,75,179,277,179,75,15,179,119,179,179,75,15,179,13,909,179,75,75,277,5,1075,75,75,75,1035,75,179,5,1053,75,75,75,595,75,75,277,75,3,277,33,1021,277,179,277,75,3,277,3,1009,277,75,33,75,5,737,75,179,75,75,5,75,17,75,933,179,3,607,607,75,553,899,201,75,5,75,179,597,179,75,3,75,3,921,75,75,911,75,179,75,277,75,953,179,75,913,75])]
def level0Part4 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w409,w676,w820],[47,1127,47,47,47,1091,47,288,29,7,47,47,7,545,47,545,47,1103,47,47,7,703,47,257,47,47,47,1033,25,445,47,445,47,1039,47,673,47,47,47,257,25,533,47,47,969,637,33,623,33,931,33,615,615,47,13,431,431,257,919,47,25,621,21,501,33,985,94,47,57,497,613,47,555,951,927,47,175,257,7,429,429,47,423,47,923,257,7,47,47,257,47,47,7,499,257,47,47,47,1017,631,957,949,47,257,47]),([w9,w14,w102,w162,w232,w329,w409,w676,w820],[15,719,41,41,41,41,7,709,41,709,7,41,41,338,15,125,41,41,7,41,41,1121,41,41,41,1077,41,325,15,261,41,261,41,41,41,1081,41,683,41,683,3,523,41,523,27,665,41,325,41,1025,3,73,41,41,3,41,41,1027,599,325,3,515,509,41,355,751,7,635,27,513,325,41,325,991,7,633,325,633,3,511,511,41,3,627,625,631,154,41,981,41,979,7,977,41,41,41,997,325,983,41,975,973]),([w9,w14,w124,w162,w232,w329,w409,w676,w820],[15,669,659,1,7,199,657,199,7,1019,653,346,1,649,649,1,1,645,645,1,1005,1,1,1,441,331,897,205,5,543,491,1,1007,1,1,1,1,299,1,299,1,169,1,169,1,383,1,663,1,1,1,1,1,1,521,361,15,443,651,1,1011,1,1,1,5,655,517,1,647,1,1,194,186,1,1,192,190,1,1,563,1013,1,643,1,1,1,1,1,1,1015,1,1,265,213,1,195,209,519,1,1,1]),([w14,w102,w124,w162,w232,w329,w409,w676,w820],[11,11,5,227,11,95,11,461,11,721,5,401,11,401,11,163,11,11,11,364,11,362,11,95,3,255,11,399,11,11,11,265,3,350,11,348,3,713,11,11,11,711,11,25,303,95,336,5,95,95,1119,5,397,95,340,9,95,95,189,263,1107,39,0,3,1109,281,365,310,11,25,393,5,457,314,328,891,177,697,11,21,330,3,451,451,316,3,320,312,11,549,318,699,11,89,1097,11,353,11,353,11,11,95,395,1105,701,1095,11,847])]
def level0Part5 : List (List ℕ × List ℕ) := [([w9,w14,w102,w124,w162,w232,w329,w409,w676,w820],[11,3,356,202,282,7,121,136,284,119,29,5,334,124,290,119,293,3,324,98,294,15,80,298,15,889,7,125,58,302,7,11,5,308,38,304,15,7,903,339,3,266,168,204,3,41,3,256,138,206,33,126,210,2,3,47,3,238,82,214,3,7,40,220,33,75,3,226,30,222,7,142,170,33,39,3,196,128,174,4,425,3,107,100,178,3,3,1,3,73,60,180,121,1,3,188,42,182,33,20,123,371,5,166,122,140,5,21,3,162,102,144,241,5,41,5,158,62,148,25,893,17,5,105,44,152,5,25,6,39,3,83,84,130,5,12,5,29,5,81,32,132,22,493,3,120,78,106,3,16,48,110,15,21,3,118,34,112,24,47,3,96,66,86,427,257,3,92,46,88,5,26,52,72,25,373,243,7,74,28,70,7,75,5,56,36,54,25,306,7,224,3,184,3,156,5,134,5,114,3,90,3,68,7,18,5,10,7])]
def level0Chunks := [level0Part0,level0Part1,level0Part2,level0Part3,level0Part4,level0Part5]
def level0 := joinChunks level0Chunks
def rows0 := level0.map Prod.fst
def entryCodes : List ℕ := [0,873,869,875,871,30,2,4,10,16,22,881,885,517,489,26,877,879,883,32,513,867,18,24,887,8,14,20,6,34,12,36,163,28,38,40]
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
lemma catalogOK : catalog.all (accepts) = true := by
  apply allChunks
  simp only [catalogChunks,List.all_cons,List.all_nil,catalogC0,catalogC1,catalogC2,catalogC3,catalogC4,catalogC5,catalogC6,catalogC7,catalogC8,catalogC9,catalogC10,catalogC11,catalogC12,catalogC13,catalogC14,catalogC15,catalogC16,catalogC17,catalogC18,catalogC19,catalogC20,catalogC21,catalogC22,catalogC23,catalogC24,catalogC25,catalogC26,catalogC27,catalogC28,catalogC29,catalogC30,catalogC31,catalogC32,catalogC33,catalogC34,catalogC35,catalogC36,catalogC37,catalogC38,catalogC39,catalogC40,catalogC41,catalogC42,catalogC43,catalogC44,catalogC45,catalogC46,catalogC47,catalogC48,catalogC49,catalogC50,catalogC51,catalogC52,catalogC53,catalogC54,catalogC55,catalogC56,catalogC57,catalogC58,catalogC59,catalogC60,catalogC61,catalogC62,catalogC63,catalogC64,catalogC65,catalogC66,catalogC67,catalogC68,catalogC69,catalogC70,catalogC71,catalogC72,catalogC73,catalogC74,catalogC75,catalogC76,catalogC77,catalogC78,catalogC79,catalogC80,catalogC81,catalogC82,catalogC83,catalogC84,catalogC85,catalogC86,catalogC87,catalogC88,catalogC89,catalogC90,catalogC91,catalogC92,catalogC93,catalogC94,catalogC95,catalogC96,catalogC97,catalogC98,catalogC99,catalogC100,catalogC101,catalogC102,catalogC103,catalogC104,catalogC105,catalogC106,catalogC107,catalogC108,catalogC109,catalogC110,catalogC111,catalogC112,catalogC113,catalogC114,catalogC115,catalogC116,catalogC117,Bool.and_self]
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
lemma level2OK : level2.all (rowOK catalog endpoint 7) = true := by
  apply allChunks
  simp only [level2Chunks,List.all_cons,List.all_nil,level2C0,level2C1,level2C2,level2C3,level2C4,level2C5,Bool.and_self]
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
lemma level1OK : level1.all (rowOK catalog rows2 8) = true := by
  apply allChunks
  simp only [level1Chunks,List.all_cons,List.all_nil,level1C0,level1C1,level1C2,level1C3,level1C4,level1C5,level1C6,level1C7,level1C8,level1C9,level1C10,level1C11,level1C12,level1C13,level1C14,level1C15,level1C16,level1C17,level1C18,level1C19,level1C20,level1C21,level1C22,level1C23,level1C24,level1C25,level1C26,level1C27,level1C28,level1C29,level1C30,level1C31,level1C32,level1C33,level1C34,level1C35,level1C36,level1C37,level1C38,level1C39,level1C40,level1C41,level1C42,level1C43,level1C44,level1C45,level1C46,Bool.and_self]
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
lemma level0C5 : level0Part5.all (rowOK catalog rows1 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level0OK : level0.all (rowOK catalog rows1 9) = true := by
  apply allChunks
  simp only [level0Chunks,List.all_cons,List.all_nil,level0C0,level0C1,level0C2,level0C3,level0C4,level0C5,Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma entryOK : grid catalog 11 ROOTS entryCodes rows0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf0 : nopt 8 [w141,w189,w232,w409,w820,w976] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf1 : nopt 8 [w141,w189,w335,w409,w820] = false := by decide +kernel
lemma leafProof : ∀ l ∈ endpoint, l.Nodup → ¬ live bopP uopP M60 8 l.toFinset := by
  intro l hl hn h
  have yes := nopt_complete 8 l hn h
  simp only [endpoint,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl
  · simp [leaf0] at yes
  · simp [leaf1] at yes
lemma proof2 : ∀ l ∈ rows2, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset :=
  descend level2 endpoint soundCatalog leafProof level2OK
lemma proof1 : ∀ l ∈ rows1, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset :=
  descend level1 rows2 soundCatalog proof2 level1OK
lemma proof0 : ∀ l ∈ rows0, l.Nodup → ¬ live bopP uopP M60 11 l.toFinset :=
  descend level0 rows1 soundCatalog proof1 level0OK
theorem roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 11 l.toFinset :=
  grid_sound ROOTS entryCodes rows0 soundCatalog proof0 entryOK
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (22658243 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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

end PEqualNP.Outside.V_meta_123957__k12
namespace PEqualNP.Outside.V_meta_123957__k12.Finish
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Represents
theorem lower (D : Circuit) (hf : FanInTwo D) (hrep : Represents (fun (i j : Fin 5) => Nat.testBit 22658243 (5*i.val+j.val)) D) : 12 ≤ D.size := by
  by_contra h
  have hs : D.size ≤ 11 := by omega
  exact refute_core D (fun g hg => ⟨(hf g hg).1, (hf g hg).2, by simp [NT]⟩) hs hrep
end PEqualNP.Outside.V_meta_123957__k12.Finish

namespace PEqualNP.Outside.V_meta_123957__k12.Upper
private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 17]⟩, ⟨.not, [19]⟩, ⟨.and, [20, 18]⟩], 21⟩

theorem proof :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658243 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro gate used
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl  <;> simp

end PEqualNP.Outside.V_meta_123957__k12.Upper

theorem PEqualNP.Outside.V_meta_123957__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658243 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658243 (5 * i.val + j.val)) C →
  12 ≤ C.size)) :=
  ⟨PEqualNP.Outside.V_meta_123957__k12.Upper.proof, fun C hf _ hr => PEqualNP.Outside.V_meta_123957__k12.Finish.lower C hf hr⟩
