import PEqualNP.Defs

-- This proof modifies the circuit verifier from V_meta_124058__k9.lean and the deletion argument from V_meta_123955__k11.lean for table 10787969.
-- It adapts the known-minor check and representation proof from L-meta-123639 (NewEngine.lean and FastCore.lean) and the forced-rectangle argument from L-meta-123683 (Hull.lean).

namespace PEqualNP.Outside.V_meta_123678__k11
def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_1 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10000) 64) 0x0) 64) 0x0
def bigNat_2 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff
def bigNat_3 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffff0000) 64) 0x0) 64) 0x0
def bigNat_4 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1c0701c) 64) 0x780700e01e07000) 64) 0x10410042004f0000) 64) 0x0) 64) 0xffc00000000003f
def bigNat_5 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe0380e0) 64) 0x380780700e00001c) 64) 0x2082080427900000) 64) 0x1f) 64) 0xf000000000001fc0
def bigNat_6 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x100c0100) 64) 0xc000000000018060) 64) 0x40040198c0000000) 64) 0x7fffffffe0) 64) 0x7ffe000
def bigNat_7 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe0300000) 64) 0x18018070060380) 64) 0x138722008000000) 64) 0xfffff8000000000) 64) 0x3ff8000000
def bigNat_8 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe03) 64) 0x600e0180180c03) 64) 0x8e0084011020ffff) 64) 0xf000000000000000) 64) 0x3ffc000000000
def bigNat_9 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2008220) 64) 0x20821000080000) 64) 0x8200880120b00000) 64) 0x3ff800001ffe0) 64) 0xffc0000f801e03f
def bigNat_10 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x24400044) 64) 0x889100012221084) 64) 0x1c810260101003f) 64) 0xf00000000ffe0000) 64) 0xfc0003e0000
def bigNat_11 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x40901409) 64) 0x1000482a0400501) 64) 0x410264018420000) 64) 0x7ff000001f) 64) 0xf000000007c01fc0
def bigNat_12 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x52000) 64) 0x520220240480a028) 64) 0x700700884204ffc0) 64) 0xffc000000000000) 64) 0x3f03f00000000
def bigNat_13 : Nat := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x992a4992) 64) 0xa454494949154a52) 64) 0x820411084080000) 64) 0x0) 64) 0x0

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

def P : ℕ := 144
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(0,1),(0,2),(0,3),(0,4),(1,0),(4,0),(0,2),(1,0),(1,1),(1,3),(1,4),(3,2),(4,2),(1,0),(2,3),(2,4),(4,0),(0,1),(1,1),(2,3),(2,4),(3,1),(0,2),(2,3),(2,4),(3,2),(4,2),(1,0),(3,1),(3,2),(3,4),(4,0),(0,3),(1,3),(2,3),(3,1),(3,2),(3,4),(0,1),(1,1),(3,1),(4,0),(4,2),(4,4),(0,3),(1,3),(2,3),(4,0),(4,2),(4,4),(1,1),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(3,4),(4,2),(4,4),(0,1),(0,3),(0,4),(2,3),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(3,1),(3,2),(3,4),(4,2),(4,4),(0,2),(0,3),(0,4),(1,0),(1,3),(1,4),(3,2),(3,4),(4,0),(4,2),(4,4),(0,1),(0,3),(0,4),(1,0),(1,1),(1,3),(1,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,1),(1,3),(1,4),(2,3),(2,4),(4,2),(4,4),(0,1),(0,2),(0,4),(1,0),(1,1),(1,4),(2,4),(4,0),(4,2),(4,4),(0,2),(0,3),(0,4),(1,0),(1,3),(1,4),(2,3),(2,4),(3,2),(3,4),(0,1),(0,2),(0,4),(1,0),(1,1),(1,4),(2,4),(3,1),(3,2),(3,4)]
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

def INP2P : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (10787969 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel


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

def survivors (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.map f).filter (fun x => decide (¬ Dead x))

theorem survivors_pool (f : ℕ → ℕ) (l : List ℕ) :
    (survivors f l).toFinset = pool f l.toFinset := by
  ext x; simp [survivors, pool]

def maskOf : ℕ → List ℕ → ℕ
  | _, [] => 0
  | s, x :: xs => (if s.testBit 0 then x else 0) ||| maskOf (s >>> 1) xs

def plans : List (ℕ × ℕ × ℕ × ℕ) :=
  [(495,131,13,149), (503,131,13,149), (507,131,13,149), (509,68,0,145), (510,264,0,144), (511,1,6,148),
   (523511,131,13,149), (523515,131,13,149), (523517,131,13,149), (523518,257,6,148), (751,643,13,149), (759,643,13,149),
   (763,547,17,155), (765,588,0,145), (766,588,0,145), (879,588,0,145), (887,773,6,148), (891,553,6,152),
   (893,549,6,152), (894,588,0,145), (943,643,13,149), (951,773,6,148), (955,643,13,149), (957,773,6,148),
   (958,780,0,144), (975,588,0,145), (983,643,13,149), (987,643,13,149), (989,588,0,145), (990,646,0,144),
   (1015,561,6,152), (1023,545,6,152), (1047607,547,17,155), (1047611,561,6,152), (1047613,547,17,155), (1047614,561,6,152),
   (1047639,553,6,152), (1047643,549,6,152), (1047645,553,6,152), (1047646,549,6,152), (1047655,553,6,152), (1047659,561,6,152),
   (1047661,547,17,155), (1047662,549,6,152)]

def planAt (path : ℕ) : ℕ × ℕ × ℕ :=
  ((plans.find? (fun v => v.1 == path)).getD (0, 0, 0, P)).2

def cut (r : ℕ × ℕ × ℕ) : ℕ → ℕ := project (M2 ^^^ maskOf r.1 INP2P) r.2.1 r.2.2

def chk (known : ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, k, ws => !viable k ws || (known k ws || !nopt k ws)
  | d + 1, path, k, ws =>
    !viable k ws ||
      (bif Nat.beq (planAt path).1 0 then (known k ws || !nopt k ws) else
        decide ((planAt path).2.1 < P ∧ P ≤ (planAt path).2.2 ∧ (planAt path).2.2 < 2 * P) &&
        decide (survivors (cut (planAt path)) ws).Nodup &&
        (survivors (cut (planAt path)) ws).sublists.all (fun l =>
          chk known d (path * 1024 + enc ((survivors (cut (planAt path)) ws).map (fun x => l.contains x)))
            (k - lost (cut (planAt path)) ws.toFinset) l))

theorem chk_sound (known : ℕ → List ℕ → Bool)
    (hk : ∀ k (ws : List ℕ), known k ws = true → live bopP uopP M60 k ws.toFinset → False) : ∀ (d path k : ℕ) (ws : List ℕ), ws.Nodup → chk known d path k ws = true →
    live bopP uopP M60 k ws.toFinset → False := by
  intro d
  induction d with
  | zero =>
    intro path k ws nd h bad
    have hx : known k ws = false := Bool.eq_false_iff.mpr (fun hc => hk k ws hc bad)
    simp [chk, hx, live_viable nd bad, nopt_complete k ws nd bad] at h
  | succ d ih =>
    intro path k ws nd h bad
    have hx : known k ws = false := Bool.eq_false_iff.mpr (fun hc => hk k ws hc bad)
    rw [chk, live_viable nd bad] at h
    cases hr : Nat.beq (planAt path).1 0
    · rw [hr] at h
      simp only [Bool.not_true, Bool.false_or, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at h
      obtain ⟨⟨hpq, hxs⟩, hall⟩ := h
      obtain ⟨j, hj, hb⟩ := restrict_live (project_hom hpq.1 hpq.2.1 hpq.2.2) bad
      have hb' := build_mono hb (Nat.le_sub_of_add_le hj)
      rw [← survivors_pool] at hb'
      obtain ⟨S, hS, hlive⟩ := compress hb'
      have hl : ((survivors (cut (planAt path)) ws).filter (fun x => decide (x ∈ S))).toFinset = S := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
      exact ih _ _ _ (hxs.filter _) (hall _ (List.mem_sublists.mpr List.filter_sublist)) (hl ▸ hlive)
    · rw [hr] at h
      simp [hx, nopt_complete k ws nd bad] at h

section ForcedRectangles

variable {X Y : Type}

def Rectangular (f : X → Y → ℕ) : Prop :=
  ∀ p q p' q', f p q = f p' q' → f p q' = f p q

def splitLabel (f : X → Y → ℕ) (z : ℕ) (choice : X → Y → ℕ) (p : X) (q : Y) : ℕ :=
  if f p q = z then choice p q else f p q

theorem split_rectangular (f : X → Y → ℕ) (hf : Rectangular f) {z a b : ℕ}
    (choice : X → Y → ℕ) (values : ∀ p q, choice p q = a ∨ choice p q = b)
    (axis : (∀ p q q', choice p q' = choice p q) ∨
            (∀ p p' q, choice p q = choice p' q))
    (absent : ∀ p q, f p q ≠ a ∧ f p q ≠ b) :
    Rectangular (splitLabel f z choice) := by
  let restore := fun w => if w = a ∨ w = b then z else w
  have inv (p : X) (q : Y) : restore (splitLabel f z choice p q) = f p q := by
    by_cases e : f p q = z
    · simp [restore, splitLabel, e, values p q]
    · simp [restore, splitLabel, e, (absent p q).1, (absent p q).2]
  intro p q p' q' eq
  have old : f p q = f p' q' := (inv p q).symm.trans ((congrArg restore eq).trans (inv p' q'))
  have cross := hf p q p' q' old
  by_cases ez : f p q = z
  · have ez' : f p' q' = z := old.symm.trans ez
    have e := eq
    simp only [splitLabel, ez, ez', ite_true] at e
    simp only [splitLabel, cross, ez, ite_true]
    rcases axis with axis | axis
    · exact axis _ _ _
    · exact (axis p p' q').trans e.symm
  · simp only [splitLabel, cross, ez, ite_false]

def ForwardSeparator (pos : X → ℕ) (neg : Y → ℕ) (w : ℕ) (p : X) (q : Y) : Prop :=
  w.testBit (pos p) = true ∧ w.testBit (neg q) = false

theorem tight_rectangles (pos : X → ℕ) (neg : Y → ℕ)
    (hp : ∀ x, M60.testBit (pos x) = true) (hn : ∀ y, M60.testBit (neg y) = false)
    {k : ℕ} {s : Finset ℕ} (hl : live bopP uopP M60 k s) (hc : s.card = k + 1) :
    ∃ f : X → Y → ℕ, Rectangular f ∧ ∀ p q, f p q ∈ s ∧ ForwardSeparator pos neg (f p q) p q := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at hl
    exact ⟨fun _ _ => M60, fun _ _ _ _ _ => rfl, fun p q => ⟨hl ▸ Finset.mem_singleton_self _, hp p, hn q⟩⟩
  | succ k ih =>
    rcases hl with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
      ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip
      omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have nextCard : (insert z rest).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hzr]
        omega
      have har : a ∉ insert b rest := by
        intro h
        rw [Finset.insert_eq_of_mem h] at hc
        omega
      have hbr : b ∉ rest := by
        intro h
        rw [Finset.insert_eq_of_mem h] at h1 hc
        omega
      obtain ⟨f, rf, hf⟩ := ih tail nextCard
      have absent (p : X) (q : Y) : f p q ≠ a ∧ f p q ≠ b := by
        have m := Finset.mem_insert.mp (hf p q).1
        constructor
        · rintro e
          rw [e] at m
          rcases m with e | m
          · exact hout (e ▸ ha)
          · exact har (Finset.mem_insert_of_mem m)
        · rintro e
          rw [e] at m
          rcases m with e | m
          · exact hout (e ▸ hb)
          · exact hbr m
      have liftChoice (g : X → Y → ℕ) (range : ∀ p q, g p q = a ∨ g p q = b)
          (axis : (∀ p q q', g p q' = g p q) ∨ (∀ p p' q, g p q = g p' q))
          (correct : ∀ p q, f p q = z → ForwardSeparator pos neg (g p q) p q) :
          ∃ f' : X → Y → ℕ, Rectangular f' ∧ ∀ p q,
            f' p q ∈ insert a (insert b rest) ∧ ForwardSeparator pos neg (f' p q) p q := by
        refine ⟨splitLabel f z g, split_rectangular f rf g range axis absent, ?_⟩
        intro p q
        by_cases e : f p q = z
        · simp only [splitLabel, e, ite_true]
          exact ⟨(range p q).elim (fun h => h ▸ ha) (fun h => h ▸ hb), correct p q e⟩
        · simp only [splitLabel, e, ite_false]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp (hf p q).1).resolve_left e)), (hf p q).2⟩
      have hop := (Finset.mem_filter.mp hz).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hop
      rcases hop with h | h
      · apply liftChoice (fun _ q => if a.testBit (neg q) then b else a)
        · intro p q; split <;> simp
        · exact Or.inr (fun _ _ _ => rfl)
        · intro p q e
          have ok := (hf p q).2
          rw [e, h] at ok
          simp only [ForwardSeparator, Nat.testBit_land, Bool.and_eq_true] at ok
          unfold ForwardSeparator
          cases ha' : a.testBit (neg q) <;> simp_all
      · apply liftChoice (fun p _ => if a.testBit (pos p) then a else b)
        · intro p q; split <;> simp
        · exact Or.inl (fun _ _ _ => rfl)
        · intro p q e
          have ok := (hf p q).2
          rw [e, h] at ok
          simp only [ForwardSeparator, Nat.testBit_lor] at ok
          unfold ForwardSeparator
          cases ha' : a.testBit (pos p) <;> simp_all
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail
      rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest
      omega

def ForcedPair (s : Finset ℕ) (pos : X → ℕ) (neg : Y → ℕ) (w : ℕ) (p : X) (q : Y) : Prop :=
  ∀ v ∈ s, ForwardSeparator pos neg v p q → v = w

theorem tight_forced_hulls_eq (pos : X → ℕ) (neg : Y → ℕ)
    (hp : ∀ x, M60.testBit (pos x) = true) (hn : ∀ y, M60.testBit (neg y) = false)
    {k : ℕ} {s : Finset ℕ} (hl : live bopP uopP M60 k s) (hc : s.card = k + 1)
    (a b : ℕ) (p : X) (q : Y)
    (ax : ∃ q', ForcedPair s pos neg a p q') (ay : ∃ p', ForcedPair s pos neg a p' q)
    (bx : ∃ q', ForcedPair s pos neg b p q') (by' : ∃ p', ForcedPair s pos neg b p' q) : a = b := by
  obtain ⟨f, rf, hf⟩ := tight_rectangles pos neg hp hn hl hc
  have atCorner (w : ℕ) (rx : ∃ q', ForcedPair s pos neg w p q')
      (cy : ∃ p', ForcedPair s pos neg w p' q) : f p q = w := by
    obtain ⟨q', hq⟩ := rx
    obtain ⟨p', hp'⟩ := cy
    have one := hq _ (hf p q').1 (hf p q').2
    have two := hp' _ (hf p' q).1 (hf p' q).2
    exact (rf p q' p' q (one.trans two.symm)).trans one
  exact (atCorner a ax ay).symm.trans (atCorner b bx by')

end ForcedRectangles

def positiveIndex (t : ℕ) (i : Fin 3) : ℕ := ((t >>> (8 * i.val)) % 256) % P

def negativeIndex (t : ℕ) (i : Fin 3) : ℕ := P + ((t >>> (8 * (3 + i.val))) % 256)

def forcedAt (ws : List ℕ) (a u v : ℕ) : Bool :=
  ws.all (fun w => w == a || !(w.testBit u && !(w.testBit v)))

theorem forcedAt_sound (ws : List ℕ) (p q : Fin 3 → ℕ) (a : ℕ) (i j : Fin 3)
    (h : forcedAt ws a (p i) (q j) = true) : ForcedPair ws.toFinset p q a i j := by
  intro w hw sep
  obtain ⟨hy, hn⟩ := sep
  have hs := List.all_eq_true.mp h w (List.mem_toFinset.mp hw)
  simpa [hy, hn] using hs

def hasConflict (k : ℕ) (ws : List ℕ) (t : ℕ) : Bool :=
  let a := ws.getD ((t >>> 48) % 16) 0
  let b := ws.getD ((t >>> 52) % 16) 0
  let p := positiveIndex t
  let q := negativeIndex t
  Nat.beq ws.length (k + 1) && !(a == b) &&
    forcedAt ws a (p 0) (q 1) && forcedAt ws a (p 1) (q 0) &&
    forcedAt ws b (p 0) (q 2) && forcedAt ws b (p 2) (q 0)

theorem hasConflict_sound (k : ℕ) (ws : List ℕ) (t : ℕ) (nd : ws.Nodup)
    (h : hasConflict k ws t = true) (bad : live bopP uopP M60 k ws.toFinset) : False := by
  simp only [hasConflict, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨hlen, ne⟩, ax⟩, ay⟩, bx⟩, by'⟩ := h
  apply ne
  apply tight_forced_hulls_eq (positiveIndex t) (negativeIndex t) _ _ bad
    ((List.toFinset_card_of_nodup nd).trans hlen) _ _ 0 0
  · exact ⟨1, forcedAt_sound _ _ _ _ _ _ ax⟩
  · exact ⟨1, forcedAt_sound _ _ _ _ _ _ ay⟩
  · exact ⟨2, forcedAt_sound _ _ _ _ _ _ bx⟩
  · exact ⟨2, forcedAt_sound _ _ _ _ _ _ by'⟩
  · intro i
    simp only [testBit_M60, decide_eq_true_eq, positiveIndex]
    exact Nat.mod_lt _ (by decide)
  · intro j
    simp [testBit_M60, negativeIndex]

def checkPairs (f : List ℕ → ℕ → Bool) : List (List ℕ) → List ℕ → Bool
  | [], [] => true
  | c :: cs, t :: ts => f c t && checkPairs f cs ts
  | _, _ => false

theorem checkPairs_of_mem {f : List ℕ → ℕ → Bool} (cs : List (List ℕ)) (ts : List ℕ)
    (h : checkPairs f cs ts = true) {c : List ℕ} (hc : c ∈ cs) : ∃ t, f c t = true := by
  induction cs generalizing ts with
  | nil => simp at hc
  | cons a cs ih =>
    cases ts with
    | nil => simp [checkPairs] at h
    | cons t ts =>
      have both := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hc with rfl | mem
      · exact ⟨t, both.1⟩
      · exact ih ts both.2 mem

def checkGateTree (table : ℕ → List ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, ws, _ => !nopt 0 ws
  | 1, ws, _ => !nopt 1 ws
  | k + 2, ws, id =>
    !(ws == [M60]) && checkPairs (fun c t =>
      bif t.testBit 0 then hasConflict (k + 1) c (t >>> 1)
      else checkGateTree table (k + 1) c (t >>> 1)) (kidsL (k + 1) ws) (table id)

theorem checkGateTree_sound (table : ℕ → List ℕ) : ∀ k ws id,
    ws.Nodup → checkGateTree table k ws id = true → live bopP uopP M60 k ws.toFinset → False := by
  intro k
  induction k with
  | zero =>
    intro ws id hn h bad
    simp [checkGateTree, nopt_complete _ _ hn bad] at h
  | succ k ih =>
    cases k with
    | zero =>
      intro ws id hn h bad
      simp [checkGateTree, nopt_complete _ _ hn bad] at h
    | succ k =>
      intro ws id hn h bad
      have both := Bool.and_eq_true_iff.mp h
      have hng : ws ≠ [M60] := by simpa using both.1
      obtain ⟨c, hc, hnc, hlive⟩ := step_kidsL hn bad hng
      obtain ⟨t, ht⟩ := checkPairs_of_mem _ _ both.2 hc
      cases e : t.testBit 0
      · rw [e] at ht
        exact ih _ _ hnc ht hlive
      · rw [e] at ht
        exact hasConflict_sound _ _ _ hnc ht hlive

def gateOptions0 : List ℕ := [46724966765049371, 2, 46724966765049371, 18588421597449305, 4, 164, 192, 56888800513366563, 46162016811628059, 72640429861263425, 46724966765049371, 220, 37154817556887067, 18588421597449305, 222, 352, 366, 37154817556887067, 37154817556887067, 54054259836213325, 18025471644027993, 390, 438, 450, 46162016811628059, 470, 18025471644027993, 474, 576, 588, 54054259836213325, 37154817556887067, 37154817556887067, 46724966765049371, 606, 37154817556887067, 9018272389287001, 608, 648, 654, 9018272389287001, 18588421597449305, 664, 9018272389287001, 9018272389287001, 9018272389287001, 18588421597449305, 666, 9018272389287001, 668, 674, 9018272389287001, 9018272389287001, 684, 704, 708, 9018272389287001, 714, 18588421597449305, 740, 9018272389287001, 9018272389287001, 18588421597449305, 742, 9018272389287001, 18588421597449305, 744, 9018272389287001, 9018272389287001, 9018272389287001, 9018272389287001, 746, 762, 764, 9018272389287001, 9018272389287001, 768, 784, 786, 9018272389287001, 788, 9018272389287001, 790, 9018272389287001, 794, 9033665552075865, 796, 9018315338959961, 798, 9018272389287001, 802, 37154817556887067, 804, 9018272389287001, 806, 54054259836213325]
def gateOptions1 : List ℕ := []
def gateOptions2 : List ℕ := [37154817455574043, 47318651137432099, 18597140044857433, 6, 14, 36591867502152731, 18597140044857433, 22, 82, 86, 45599015418600013, 27584668247411739, 9027093915910233, 37154817455574043, 27584668247411739, 18034190091436121, 47318651137432099, 18597140044857433, 55762934793509421, 18597140044857433, 55762926203574829, 18597140044857433, 37748501929269795, 18597140381843545, 37748501929269795, 94, 98, 9026990836695129, 9026990836695129, 106, 108, 9026990836695129, 112, 18597140044857433, 9026990836695129, 9026990836695129, 18597140044857433, 9026990836695129, 18597140044857433, 9026990836695129, 9026990836695129, 9026990836695129, 9026990836695129, 126, 140, 142, 9026990836695129, 9026990836695129, 146, 148, 9026990836695129, 150, 9026990836695129, 152, 9026990836695129, 154, 9038028902645849, 156, 9026990836695129, 158, 9026990836695129, 160, 9026991172239449, 162, 9026990836695129]
def gateOptions3 : List ℕ := [27584668247411739, 8, 27584625297738779, 36028866210437709, 18014519039249435, 9033665212331609, 18014519039249435, 18577468992670747, 9026991172239449, 18597140044857433, 12, 9026990736031833, 27584668247411739, 27584668247411739]
def gateOptions4 : List ℕ := [9007276834835483, 9007276834835483, 18577426042997787, 10, 18014476089570843, 18014476089576475, 18014476089576475]
def gateOptions5 : List ℕ := [9007276834829851, 18577426042992155]
def gateOptions6 : List ℕ := [10, 27584625297733147, 27021675346277977, 9033665212331609, 9026990736031833, 18597139944194137]
def gateOptions7 : List ℕ := [16, 20, 9018314999215705]
def gateOptions8 : List ℕ := [18, 9018314999215643]
def gateOptions9 : List ℕ := [9018314999215643]
def gateOptions10 : List ℕ := [18, 9018314999215705]
def gateOptions11 : List ℕ := [27584625297738779, 27021675344317467, 37737507215649827, 46181790469069357, 27584625399051803, 46181781879134765, 27584625297738779, 28167357604829731, 27584625297738779, 28167357604829731, 27584625297738779, 16, 24, 18014476089576475, 27021675344317467, 32, 34, 18014476089576475, 38, 27584625297738779, 18014476089576475, 18014476089576475, 27584625399051803, 54043290323917367, 27584625297738779, 18040864469956123, 27584625297738779, 27021666787924557, 18014476089576475, 18014476089576475, 48, 60, 62, 18014476089576475, 18014476089576475, 66, 68, 18014476089576475, 70, 18014476089576475, 72, 18025514256840219, 74, 18014476089576475, 76, 18014476089576475, 78, 18014476089576475, 80, 18014476089576475]
def gateOptions12 : List ℕ := [9033665212331547, 18014467533183565, 9007276834835483, 26, 18577426042997787, 18577426042997787, 30, 9007276834829851, 9007276834835483, 9007276834835483]
def gateOptions13 : List ℕ := [18577426042997787, 18577426042997787, 18577426042997787, 18577426042997787, 28, 18577426042992155, 18577426042997787]
def gateOptions14 : List ℕ := [18577426042992155, 18577426042992155, 18577426042992155]
def gateOptions15 : List ℕ := [9033665212331547, 28, 18577426042992155, 18577426042992155]
def gateOptions16 : List ℕ := [9018315002099227]
def gateOptions17 : List ℕ := [9007276834835483, 9007276834835483, 36, 9007276834829851, 9007276834835483, 18577426042997787]
def gateOptions19 : List ℕ := [18577426042997787, 40, 18577426042997787, 27021666787924557, 44, 18577426042997787, 9007276834835483, 18577426042997787, 28167357604829731, 28147575251160091, 18577426042997787, 46, 18577426042992155, 18577426042997787, 18577426042997787]
def gateOptions20 : List ℕ := [18597208396660771, 18577426042997787, 9007276832607259, 42, 9007276834829851, 9007276834835483, 9007276834835483]
def gateOptions21 : List ℕ := [27604407649959971, 18577426042992155, 9007276832601627]
def gateOptions22 : List ℕ := [18597208391686691, 9007276834829851]
def gateOptions23 : List ℕ := [18577426042992155, 42, 18577426042992155, 36028866042665527, 18577426042992155, 37174556858128931, 28147575251154459, 18577426042992155]
def gateOptions24 : List ℕ := [27584625297733147, 27021675344311835, 37737532846252589, 37174591214328365, 27584625297733147, 46181756112869923, 37737532577815085, 28167383369652781, 27584625297733147, 18, 30, 18014476089570843, 46, 27584625297733147, 18014476089570843, 27021675344311835, 18014476089570843, 27584625297733147, 18040864469300763, 27584625399051803, 28167383638090285, 18014476089570843, 18014476089570843, 50, 18014476089570843, 52, 18025514256184859, 54, 18014476089570843, 56, 18014476089570843, 58, 18014476089570843]
def gateOptions25 : List ℕ := [18014476089570843]
def gateOptions30 : List ℕ := [27584625297733147, 37174582624393773, 9007276834829851, 27021675344311835, 36, 18014476089570843, 9007276834829851, 18577426042992155, 27584625299699227, 45036065297406519, 18014476089570843, 18014476089576475]
def gateOptions31 : List ℕ := [27584625297738779, 28167383369652781, 9007276834835483, 18577426042997787, 18014476089570843, 27584625297733147, 36028866042665549, 18014476089570843, 64, 18014476089576475, 18014476089576475, 18014476089570843]
def gateOptions32 : List ℕ := [9007276834835483, 18577426042997787]
def gateOptions33 : List ℕ := [18014476089576475]
def gateOptions34 : List ℕ := [27584625297738779, 9007276834835483, 18014476089576475, 18577426042997787, 27021666787924557, 64, 18014476089576475, 18014476089576475]
def gateOptions35 : List ℕ := [50, 18014476089576475]
def gateOptions36 : List ℕ := [52, 18014476089576475]
def gateOptions37 : List ℕ := [54, 18014476089576475]
def gateOptions39 : List ℕ := [56, 18014476089576475]
def gateOptions41 : List ℕ := [27584625297738779, 37737506812992035, 27584625297738779, 8, 27584625297738779, 27021675344317467, 18014476089576475, 18014476089576475, 27584625297738779, 18014476089576475, 18577426042997787, 18577426042997787, 28147575251160091, 84, 27584625297733147, 27584625297738779, 27584625297738779, 18014527629184027]
def gateOptions42 : List ℕ := [27584625297733147, 37737532577815085, 27584625297733147, 10, 27584625297733147, 27021675344311835, 18014476089570843, 27584625297733147, 18014476089570843, 18577426042992155, 28147575251154459, 18014527629178395]
def gateOptions43 : List ℕ := [27584625297738841, 46192785585347117, 88, 18014476089576475, 18014476192200281, 36028866210437709, 18014476192200281, 27584625400362585, 27584625399051803, 18014476089576537, 27584625297738779, 18040907419629083, 18014476190889561, 92, 27021675346277977, 27021675446941273, 27021675446941273, 18014476089576475]
def gateOptions44 : List ℕ := [9007276834835483, 9007276834835483, 26, 18577426042997787, 18577426042997787, 90, 9007276834829851, 9007276834835483, 9007276834835483]
def gateOptions45 : List ℕ := [9007276834829851, 28, 18577426042992155, 18577426042992155]
def gateOptions46 : List ℕ := [27584625297733209, 37185586330606125, 90, 18014476089570843, 18014476091536985, 18014476091536985, 27584625299699289, 27584625297733147, 18040907320276507, 27584625299699227, 18014476089570905, 18014476089570843]
def gateOptions47 : List ℕ := [16, 96, 9038028902645849]
def gateOptions48 : List ℕ := [18, 9038028902645849]
def gateOptions49 : List ℕ := [88, 18577426042997787, 18014476192200281, 18577468992670747, 9026990836695129, 9026990836695129, 9026990836695129, 100, 18597140044857433, 18597140044857433, 104, 9026990736031833, 9026990836695129, 9026990836695129]
def gateOptions50 : List ℕ := [18597140044857433, 18597140044857433, 18597140044857433, 18597140044857433, 18597140044857433, 26, 28147575251160091, 27584625400362585, 102, 18597139944194137, 18597140044857433]
def gateOptions51 : List ℕ := [18597139944194137, 18597139944194137, 18597139944194137, 18597139944194137, 28, 28147575251154459, 27584625299699289]
def gateOptions52 : List ℕ := [90, 18577426042992155, 18014476091536985, 9026990736031833, 9026990736031833, 102, 18597139944194137, 18597139944194137]
def gateOptions53 : List ℕ := [32, 9038028902645849]
def gateOptions54 : List ℕ := [34, 18577426042997787, 18014476192200281, 18577468992670747, 9026991172239449, 18597140044857433, 9026990836695129, 9026990836695129, 9026990836695129, 110, 9026990736031833, 9026990836695129, 18597140044857433]
def gateOptions55 : List ℕ := [36, 18577426042992155, 18014476091536985, 9026990736031833, 9026990736031833, 18597139944194137]
def gateOptions56 : List ℕ := [114, 18597140044857433, 28147618200833051, 18597140044857433, 118, 18597140044857433, 9026990836695129, 122, 18597140044857433, 9026990836695129, 18597140044857433, 38, 28147575251160091, 27584625400362585, 37748501929269795, 28167289253019737, 18597140044857433, 124, 18597139944194137, 18597140044857433, 18597140044857433]
def gateOptions57 : List ℕ := [40, 18577426042997787, 18014476188005977, 28178352721107491, 9026990737457241, 116, 9026990736031833, 9026990836678745, 9026990836678745]
def gateOptions58 : List ℕ := [42, 18577426042992155, 18014476091536985, 36048656951279681, 9026990736015449]
def gateOptions59 : List ℕ := [40, 18577426042997787, 18014476192200281, 28178352721100835, 18597140044857433, 9026990836695129, 120, 9026990736031833, 9026990836695129, 9026990836695129]
def gateOptions60 : List ℕ := [42, 18577426042992155, 18014476091536985, 36048656951302209, 18597139944194137, 9026990736031833]
def gateOptions61 : List ℕ := [44, 18577426042997787, 18014476192200281, 28178352716126755, 9026990736031833]
def gateOptions62 : List ℕ := [116, 18597139944194137, 28147618200827419, 18597139944194137, 120, 18597139944194137, 9026990736031833, 18597139944194137, 46, 28147575251154459, 27584625299699289, 45618806159464513, 28167289152356441, 18597139944194137]
def gateOptions63 : List ℕ := [37154817455568411, 47318676902255149, 18597139944194137, 12, 20, 9026990736031833, 18597139944194137, 48, 84, 92, 54606214507550775, 9027093915910233, 37154817455568411, 27584668247406107, 18034189990772825, 9026990736031833, 18597139944194137, 46755735538768429, 18597139944194137, 54063055460784193, 47318676902255149, 37748527694092845, 96, 104, 9026990736031833, 124, 18597139944194137, 9026990736031833, 9026990736031833, 9026990736031833, 18597139944194137, 9026990736031833, 18597139944194137, 9026990736031833, 9026990736031833, 9026990736031833, 128, 9026990736031833, 130, 9026990736031833, 132, 9038028902645849, 134, 9026990736031833, 136, 9026990736031833, 138, 9026990736031833]
def gateOptions64 : List ℕ := [9026990736031833]
def gateOptions65 : List ℕ := [50, 9026990736031833]
def gateOptions66 : List ℕ := [52, 9026990736031833]
def gateOptions68 : List ℕ := [56, 9026990736031833]
def gateOptions69 : List ℕ := [58, 9026990736031833]
def gateOptions70 : List ℕ := [9026990736031833, 60, 27584625297733147, 27021675346277977, 27584668247406107, 18597139944194137, 46755726948833837, 9026990736031833, 9026990736031833, 110, 9026990736031833, 9026990736031833, 18597139944194137, 18597139944194137, 9026990736031833, 9026990736031833, 9026990836695129]
def gateOptions71 : List ℕ := [27584668247411739, 62, 27584625297738779, 27021675446941273, 37154817455568411, 27584668247411739, 18597139945635929, 37748527694092845, 9026990836695129, 18597140044857433, 9026990736031833, 9026990836695129, 9026990736031833, 144, 9026990836695129, 9026990836695129, 9026990736031833]
def gateOptions72 : List ℕ := [27584668247411739, 64, 27584625297738779, 27021675446941273, 9026990836695129, 18597140044857433]
def gateOptions73 : List ℕ := [66, 9026991172239449]
def gateOptions74 : List ℕ := [27584668247411739, 68, 27584625297738779, 27021675446941273, 27584668247411739, 18597140381843545, 9026990836695129, 9026990836695129, 18597140044857433, 9026990836695129, 144, 9026990836695129, 9026990836695129]
def gateOptions75 : List ℕ := [128, 9026990836695129]
def gateOptions76 : List ℕ := [70, 130, 9026990836695129]
def gateOptions77 : List ℕ := [72, 132, 9026990836695129]
def gateOptions78 : List ℕ := [134, 9026990836695129]
def gateOptions79 : List ℕ := [76, 9026990836695129]
def gateOptions80 : List ℕ := [78, 136, 9026990836695129]
def gateOptions81 : List ℕ := [80, 9026990836695129]
def gateOptions82 : List ℕ := [37154817455574043, 37154817556887067, 9026990836695129, 9038028902645849, 18597140044857433, 27584668247411739, 18597140044857433, 166, 37154817556887067, 27584668348724763, 27584668348724763, 178, 37154817556887067, 36591867603465755, 180, 37154774607214107, 63613439699851831, 37717767510308379, 63633230606522433, 186, 37154817556887067, 28147618302146075, 37717767510308379, 188, 37154817455568411, 37154817556231707, 190, 37154817556887067, 9026990836695129]
def gateOptions83 : List ℕ := [168, 27584668348724763, 27021718395303451, 170, 27584625399051803, 54043290491689527, 28147618302146075, 54063081398360129, 174, 27584668348724763, 18577469093983771, 28147618302146075, 176, 27584668247406107, 27584668348069403, 27584668348724763]
def gateOptions84 : List ℕ := [45036091236948535, 18014519139907099, 18014519140562459]
def gateOptions85 : List ℕ := [45036091069176375, 9007276936148507, 18577426144310811, 172, 18014476089570843, 18014476190234139, 18014476190889499]
def gateOptions87 : List ℕ := [37717690301555201]
def gateOptions88 : List ℕ := [27584668247406107, 172, 27584625297733147, 45036065465178679, 18577468992665115, 28147618200827419]
def gateOptions89 : List ℕ := [27584668247411739, 9018314999215705, 9018263459608153, 168, 27584668348724763, 18014519140562459, 18014519140562459, 54606240445110839, 27584668348069403, 27584668348724763]
def gateOptions90 : List ℕ := [27021675344317467, 27584625297738779, 54043290323917367, 27584625399051803, 18014476089576475, 27584625297738779, 170, 27584625399051803, 18014476190889499, 18014476190889499, 54606240277338679, 18577426144310811, 28147575352473115, 182, 27584625297733147, 27584625398396443, 184, 27584625399051803, 18014476089576475]
def gateOptions91 : List ℕ := [27021675344311835, 27584625297733147, 45036065297406519, 27584625297733147, 172, 27584625297733147, 18014476089570843, 27584625297733147, 18014476089570843, 18577426042992155, 28147575251154459, 18014476089570843]
def gateOptions93 : List ℕ := [28147618234387483, 9038028902645849, 18597140044857433, 174, 28147618302146075, 18577469093983771, 18577469093983771, 47287891049325057]
def gateOptions94 : List ℕ := [37154817455568411, 37154817455568411, 9026990736031833, 9038028801982553, 18597139944194137, 176, 37154817455568411, 27584668247406107, 18597139944194137, 27584668247406107, 37154817455568411, 182, 37154774505895451, 54606214673340983, 28147618200827419, 37717767408989723, 9026990736031833]
def gateOptions95 : List ℕ := [184, 9026990836695129]
def gateOptions96 : List ℕ := [36591867502152731, 194, 46161965372037197, 196, 46161965204265037, 36591824990653529, 18034190091436121, 208, 18034190428422233, 9026991173681241, 18597140044857433, 9026991173681241, 9026991172239449, 9026990836695129, 18597140381843545, 9026990836695129, 37748501929269795, 18034190428422233, 214, 18034190428422233, 27604339636584537, 216, 18034189992214617, 18034190092877913, 218, 18034190428422233, 18034190428422233, 9027093915910233]
def gateOptions97 : List ℕ := [9033656622397017]
def gateOptions98 : List ℕ := [27584625297738779, 198, 27584625297738841, 27021675344317467, 27584625297738841, 36028866042665549, 18014476089576537, 18014476089576537, 27584625297738779, 18014476089576537, 28167357604829731, 18577426042997849, 18577426042997849, 28147575251160153, 204, 27584625297738841, 27584625297738841, 206, 27584625297738841, 27584625297738841, 18014476089576475]
def gateOptions99 : List ℕ := [18597208396667427, 9007276834835483, 9007276834835483, 18577426042997787, 200, 18014476089570843, 18014476089576475, 202, 18014476089576475, 18014476089576475]
def gateOptions102 : List ℕ := [27584625297733147, 200, 27584625297738841, 27021675344311835, 27584625297733209, 45036065297406541, 18014476089576537, 27584625297738779, 18014476089570905, 18577426042997849, 28147575251160153, 18014476089570843]
def gateOptions103 : List ℕ := [202, 27584625297738841, 27021675344317467, 36028866042665549, 18014476089576537, 27584625297738779, 18577426042997849, 28147575251160153]
def gateOptions104 : List ℕ := [27584668247411739, 198, 27584625297738779, 27021675782491225, 28178352721107491, 9026991173681241, 9026991172239449, 18597140044857433, 210, 9026990736031833, 9026990838136921, 212, 9026991173681241, 9026991173681241]
def gateOptions105 : List ℕ := [9026990736031833, 200, 27584625297733147, 27021675346277977, 9026990736031833, 18597139944194137]
def gateOptions106 : List ℕ := [27584668247411739, 202, 27584625297738779, 27021675782491225, 9026991173681241, 18597140381843545]
def gateOptions107 : List ℕ := [9027093915910233]
def gateOptions108 : List ℕ := [36591867502152731, 18034189992214617, 204, 47307681785977389, 36591824554445913, 18034189990772825, 210, 18034189992214617, 9026990736031833, 18597139944194137, 9026990737473625, 9026990737473625, 18597139945635929, 9026990736031833, 18034189992214617, 27604339200376921, 9027093815246937]
def gateOptions109 : List ℕ := [36591867502152731, 46161965372037197, 206, 46161965204265037, 36591824990653529, 212, 18034190428422233, 9026991173681241, 9026991173681241, 9026991172239449, 18597140381843545, 18034190428422233, 27604339636584537]
def gateOptions111 : List ℕ := [47318651305204259, 37154817556887067, 224, 242, 246, 36591867603465755, 37154817556887067, 254, 286, 290, 56875580903924301, 27584668348724763, 37154817556887067, 27584668348724763, 37154817556887067, 27584668348724763, 37154817556887067, 296, 298, 47318651305204259, 47318651305208867, 54063030397059161, 54063030397059161, 37154817556887067, 37748502097041955, 47318651305204259, 37748502097041955, 302, 304, 54063030397059161, 36591867603465755, 306, 320, 322, 27584668348724763, 326, 37154817556887067, 27584668348724763, 27584668348724763, 37154817556887067, 54063030397059161, 37154817891776027, 27595663465002523, 37748613967522851, 37154817556887067, 27584668348724763, 27584668348724763, 334, 336, 27584668348724763, 27584668348724763, 27584668348724763, 338, 27584676938659355, 340, 27584668348724763, 342, 27595663465002523, 344, 27584668348724763, 346, 27584668348724763, 348, 27584668683613723, 350, 46755701351782947]
def gateOptions112 : List ℕ := [27584668348724763, 37748502097041955, 37748502097046563, 45598989886439425, 45598989886439425, 27584668348724763, 28178352888879651, 37748502097041955, 28178352888879651, 27584668348724763, 226, 228, 47305431692878413, 27021718395303451, 18014519140562459, 27584668348724763, 18014519140562459, 27584668348724763, 18014519140562459, 27584668348724763, 45598989886439425, 27584668683613723, 18025514256840219, 28178464759360547, 27584668348724763, 18014519140562459, 18014519140562459, 18014519140562459, 18014519140562459, 18014519140562459, 230, 18014519140562459, 232, 18025522846774811, 234, 18014519140562459, 236, 18014519140562459, 238, 18014519475451419, 240, 37185552143620643]
def gateOptions113 : List ℕ := [9018323589150235]
def gateOptions114 : List ℕ := [9018314999215643, 18608315349860387]
def gateOptions115 : List ℕ := [18014519140562459]
def gateOptions121 : List ℕ := [37748502097041955, 27584668348724763, 244, 27584625399051803, 47305431692878413, 18014519140562459, 27584668348724763, 18014519140562459, 27584668348724763, 18014519140562459, 47305431692878413, 18577469093983771, 28147618302146075, 27584668247406107, 18014527730497051]
def gateOptions122 : List ℕ := [37735282316943949, 9007276936148507, 18577426144310811, 18014476089570843]
def gateOptions123 : List ℕ := [27584668348724763, 248, 37748502097041955, 27584668348724763, 45598989886439513, 27021718395303451, 250, 27021718395303451, 18014519140562459, 27584668348724763, 18014519140562459, 18014519140562459, 252, 46724889793282137, 18025514256840219]
def gateOptions124 : List ℕ := [37154740585119745]
def gateOptions125 : List ℕ := [37154740585119833]
def gateOptions127 : List ℕ := [27584625399051803, 37737506980764195, 37737506980768803, 46181730339527213, 46181730339527213, 27584625399051803, 28167357772601891, 37737506980764195, 28167357772601891, 27584625399051803, 252, 256, 47305431525106253, 27021675445630491, 258, 260, 18014476190889499, 264, 27584625399051803, 18014476190889499, 18014476190889499, 27584625399051803, 54043290323917367, 27584625400362523, 18025471307167259, 27584625399051803, 28167469643082787, 27584625399051803, 18014476190889499, 18014476190889499, 270, 272, 18014476190889499, 18014476190889499, 18014476190889499, 274, 18014476190889499, 276, 18025514256840219, 278, 18014476190889499, 280, 18014476190889499, 282, 18014476525778459, 284, 18014476192200219]
def gateOptions128 : List ℕ := [9018272049542683, 18597320233582627, 9007277271037467, 18577426145621531, 9007276834829851]
def gateOptions130 : List ℕ := [36611581131364909, 18577426144310811, 9007277271037467, 9007276936148507, 262, 9007276834829851, 9007276936148507, 18577426144310811]
def gateOptions132 : List ℕ := [18577426144310811, 266, 18577426144310811, 37735282316943949, 268, 18577426144310811, 9007276936148507, 18577426144310811, 28167357604829731, 18577426042992155]
def gateOptions133 : List ℕ := [18597208396660771, 9007276834829851]
def gateOptions135 : List ℕ := [37174531084786221, 9007276834829851, 262, 18014476089570843, 9007276834829851, 18577426042992155, 45036065297406519, 27584625297733147]
def gateOptions137 : List ℕ := [18014476190889499]
def gateOptions143 : List ℕ := [37737506980764195, 27584625399051803, 244, 27584625399051803, 27021675445630491, 18014476190889499, 27584625399051803, 18014476190889499, 27584625399051803, 18014476190889499, 47305431525106253, 288, 18577426144310811, 28147575352473115, 27584625297733147, 18014527730497051]
def gateOptions144 : List ℕ := [9007328475756059]
def gateOptions145 : List ℕ := [46744681002582105, 37737506980768803, 46192725455804973, 292, 18014476192200219, 46181731049160793, 228, 46724889793282137, 47305431692878413, 294, 46744681002582105, 46181731044180057, 46744681002582105, 27584625399051803, 46181730607964761, 27584625400362523, 18025514256840219, 28178464558045219, 46744680561393753, 18014476190889499]
def gateOptions146 : List ℕ := [37735282316943949, 9007276937459227, 18577426145621531, 9007276834829851]
def gateOptions147 : List ℕ := [27615334211000867, 18577426144310811, 9018315002099227, 18608315344902179]
def gateOptions148 : List ℕ := [18577469093969947]
def gateOptions149 : List ℕ := [248, 27584668348724763, 27584668348724763, 46744681002582105, 45055831142318169, 300, 28147618302146075, 18577469093983771, 28147618302146075, 18577469093969947]
def gateOptions150 : List ℕ := [37174531794419801]
def gateOptions151 : List ℕ := [252, 18588464207377947]
def gateOptions152 : List ℕ := [292, 47305431525106253, 46181731049160793, 228, 47305431692878413, 46724889793282137, 18588464207377947, 28178464558022691, 18577469428872731, 28147618637035035, 18577468992665115]
def gateOptions153 : List ℕ := [37748433372584483, 28147618302146075, 288, 294, 47287839509717505, 28147618302146075, 18577469093983771, 28147618302146075, 18577469093983771, 28147618302146075, 18577469093983771, 37748433372589091, 37185483419163171, 28147618302146075, 45055831137337433, 28147618302146075, 28178284164422179, 37748433372584483, 28178284164422179, 28147618302146075, 18577469428872731, 28147618637035035, 18588464210261531, 28178464754379811, 28147618302146075, 18577469093983771, 18577469093983771, 18577469093983771, 18577469093983771, 18577469093983771, 308, 18577477683918363, 310, 18577469093983771, 312, 18577469093983771, 314, 18588464210261531, 316, 18577469428872731, 318, 37185483419163171]
def gateOptions154 : List ℕ := [18577469093983771]
def gateOptions160 : List ℕ := [28147618302146075, 250, 27584668348724763, 27021718395303451, 258, 46744681002582105, 28147618302146075, 300, 37748433372584483, 28147618302146075, 45055831142318169, 28147618302146075, 18577469093983771, 18577469093983771, 18588464210261531]
def gateOptions161 : List ℕ := [260, 18577426144310811, 46181731044180057, 18577469093983771, 18577469093983771, 45055831137337433, 28147618302146075, 45055831137337433, 18577469428872731, 28147618302146075, 18577469093983771, 18577469093983771, 324, 18577468992665115, 18577469093983771, 28147618302146075, 18577469093983771]
def gateOptions162 : List ℕ := [262, 18577426042992155, 37174531353231449, 18577468992665115, 18577468992665115, 28147618200827419]
def gateOptions163 : List ℕ := [328, 28147618302146075, 28147618302146075, 28147618302146075, 330, 28147618302146075, 45055831142318169, 332, 28147618302146075, 18577469093983771, 28147618302146075, 264, 28147575352473115, 46744681002582105, 37748501929269795, 28147618200827419]
def gateOptions164 : List ℕ := [266, 18577426144310811, 37174531794419713, 28178352721107491, 18577468992665115]
def gateOptions165 : List ℕ := [266, 18577426141427227, 37174531794419801, 28178352721100835, 18577468992665115]
def gateOptions166 : List ℕ := [268, 18577426144310811, 37174531789439065, 28178352716126755, 18577468992665115]
def gateOptions167 : List ℕ := [27584668247406107, 270, 27584625297733147, 46744680561393753, 27584668247406107, 45055830701129817, 18577468992665115, 324, 27584668247406107, 18577468992665115, 28147618200827419, 45055830701129817, 37154817455568411]
def gateOptions168 : List ℕ := [272, 27584668247406107]
def gateOptions169 : List ℕ := [308, 27584668348724763]
def gateOptions170 : List ℕ := [230, 274, 310, 27584668348724763]
def gateOptions171 : List ℕ := [276, 27584668348724763]
def gateOptions172 : List ℕ := [234, 312, 27584668348724763]
def gateOptions173 : List ℕ := [236, 280, 27584668348724763]
def gateOptions174 : List ℕ := [238, 282, 316, 27584668348724763]
def gateOptions175 : List ℕ := [240, 284, 318, 27584668348724763]
def gateOptions176 : List ℕ := [37154817556887067, 37154817556887067, 37154817556887067, 166, 37154817556887067, 47318651305204259, 36591867603465755, 63070280653101121, 37154817556887067, 27584668348724763, 27584668348724763, 354, 37154817556887067, 36591867603465755, 356, 37154774607214107, 63613439699851831, 360, 37717767510308379, 63633230606522433, 362, 37154817556887067, 28147618302146075, 37717767510308379, 364, 37154817455568411, 37154817556231707, 37154817556887067, 27584668348724763]
def gateOptions177 : List ℕ := [27584668348724763, 168, 27584668348724763, 37748502097041955, 27584668348724763, 27021718395303451, 54043290491689527, 27584668348724763, 18014519140562459, 18014519140562459, 54606240445110839, 27584668348069403, 27584668348724763, 18014519140562459]
def gateOptions178 : List ℕ := [27584625399051803, 170, 27584625399051803, 37737506980764195, 27021675445630491, 27584625399051803, 54043290323917367, 27584625399051803, 18014476190889499, 18014476190889499, 54606240277338679, 18577426144310811, 28147575352473115, 358, 27584625297733147, 27584625398396443, 27584625399051803, 18014476190889499]
def gateOptions179 : List ℕ := [172, 27584625297733147, 37737481038207533, 27021675344311835, 45036065297406519, 27584625297733147, 18577426042992155, 28147575251154459]
def gateOptions181 : List ℕ := [28147618302146075, 28147618302146075, 28147618302146075, 174, 28147618302146075, 37748433372584483, 45066826253615193, 28147618302146075, 18577469093983771, 18577469093983771, 47287839509717505, 18577469093983771]
def gateOptions182 : List ℕ := [37154817455568411, 176, 37154817455568411, 47318625362647597, 36591867502147099, 45066825817407577, 37154817455568411, 37154817455568411, 358, 37154774505895451, 54606214673340983, 28147618200827419, 37717767408989723]
def gateOptions183 : List ℕ := [368, 27584668348724763, 27021718395303451, 372, 27584625399051803, 55751880257323097, 27584668348724763, 378, 37748502097041955, 28147618302146075, 37748502097041955, 37748501929269795, 54063030397059161, 382, 27584668348724763, 18577469093983771, 326, 37154817556887067, 28147618302146075, 27584668348724763, 28147618302146075, 37154817891776027, 45055831142318169, 27584668348724763, 386, 27584668247406107, 27584668348724763, 388, 27584668348724763, 27584668348724763, 27584668683613723]
def gateOptions184 : List ℕ := [28178352888879651, 46161939839860825, 27584668348724763, 18014519140562459, 27584668683613723, 36622628496883713, 18014519140562459, 18014519140562459, 370, 18014519140562459, 18014519140562459, 18014519475451419]
def gateOptions186 : List ℕ := [28167357772601891, 28167357772601891, 28167357604829731, 46742481577452109, 9007276936148507, 264, 27584625399051803, 18577426144310811, 18014476190889499, 18577426144310811, 27584625400362523, 37735282316943949, 18014476190889499, 374, 18014476089570843, 18014476190889499, 376, 18014476190889499, 18014476190889499, 18014476525778459]
def gateOptions188 : List ℕ := [28167357772601891, 28167357604829731, 37735282322711117, 9007276936148507, 18577426144310811, 18577426144310811, 18014476089570843]
def gateOptions189 : List ℕ := [46181731049160793, 18577469093969947, 28147618302146075, 36048631887577177, 18577469093969947, 380, 18577469093969947, 18577469093969947]
def gateOptions191 : List ℕ := [46181731049160793, 18577469093983771, 28178284164422179, 28147618637035035, 36048631887577177, 28147618302146075, 18577469093983771, 18577469093983771, 384, 18577469093983771, 18577469093983771, 18577469428872731]
def gateOptions192 : List ℕ := [37174531789439065]
def gateOptions193 : List ℕ := [374, 27584668247406107]
def gateOptions194 : List ℕ := [370, 27584668348724763, 27021718395303451, 376, 27584625399051803, 46744681002582105, 380, 37748502097041955, 28147618302146075, 37748501929269795, 45055831142318169, 384, 27584668348724763, 18577469093983771, 28147618302146075, 28147618302146075, 27584668247406107]
def gateOptions195 : List ℕ := [27595543542778969, 178, 194, 47318651305204259, 37154817556887067, 36591867603465755, 63613439699851831, 37154817556887067, 18025463054093401, 27595543542778969, 224, 354, 368, 27584668348724763, 27584668348724763, 27032593589357657, 45047060581472333, 27595543542778969, 18025394334616665, 18025394334616665, 18025394334616665, 27595543542778969, 18025394334616665, 27032593589357657, 392, 396, 45047060581472333, 27032593589357657, 27584668348724763, 27595543542778969, 27584668348724763, 37154817556887067, 27584668348724763, 27595543542778969, 18025394334616665, 27595543542778969, 18025394334616665, 18025394334616665, 18025394334616665, 18025394334616665, 400, 402, 18025394334616665, 18025394334616665, 406, 420, 422, 18025394334616665, 424, 18025394334616665, 426, 18040856216882265, 428, 18025394334616665, 430, 18025394334616665, 432, 27584668348724763, 434, 18025394334616665, 436, 45047060581472333]
def gateOptions196 : List ℕ := [226, 394, 18025394332650585]
def gateOptions197 : List ℕ := [18025394330422361]
def gateOptions198 : List ℕ := [54606240445110839, 27595663462118939, 228, 54606240445110839, 46161939839860825, 18025394334616665, 18025394332650585, 36602742797519961, 27032593249619033, 398, 27032593589357657, 27032593585163353]
def gateOptions199 : List ℕ := [27595663462118939, 18025394330422361]
def gateOptions200 : List ℕ := [18025393994878041]
def gateOptions201 : List ℕ := [27584668348069403, 27584668348069403, 27584668348069403, 18025393994878041, 27032593249619033, 27595543203040345, 18025393994878041, 404, 18025393994878041, 18025393994878041]
def gateOptions202 : List ℕ := [27584668348069403, 27584668348069403, 27032593249619033]
def gateOptions203 : List ℕ := [27595543538584665, 47318651305204259, 37154817556887067, 36591867603465755, 27595663498556955, 37154817556887067, 18025463049899097, 27595543538584665, 27584668348724763, 27032593585163353, 45047060581472333, 27595543538584665, 18025394330422361, 18025394330422361, 27595543538584665, 18025394330422361, 27032593585163353, 394, 398, 45047060581472333, 27032593585163353, 27584668348724763, 37154817556887067, 18040787493211225, 27595543538584665, 18025394330422361, 27595543538584665, 18025394330422361, 18025394330422361, 18025394330422361, 408, 18025394330422361, 410, 18040856212687961, 412, 18025394330422361, 414, 18025394330422361, 416, 27584668348724763, 418, 27584668348724763]
def gateOptions210 : List ℕ := [27595543538584665, 370, 27584668348724763, 18014519140562459, 18025394334616665, 27032593589357657, 27595543542778969, 27584668348724763, 27595543538584665, 18025394334616665, 18025394330422361, 18025394330422361]
def gateOptions211 : List ℕ := [27584668348724763, 27584668348724763, 27584668348724763, 27595543538584665, 18025394330422361, 27032593585163353, 27595543538584665, 27584668348724763, 18025394330422361, 18025394330422361, 404, 18025394330422361, 18025393994878041, 27584668382279195]
def gateOptions212 : List ℕ := [408, 18025394334616665]
def gateOptions213 : List ℕ := [230, 410, 18025394334616665]
def gateOptions214 : List ℕ := [232, 412, 18025394334616665]
def gateOptions215 : List ℕ := [234, 414, 18025394334616665]
def gateOptions216 : List ℕ := [236, 416, 18025394334616665]
def gateOptions217 : List ℕ := [18025394334616665]
def gateOptions218 : List ℕ := [240, 18025394334616665]
def gateOptions219 : List ℕ := [37154817556887067, 37154817556887067, 6, 37154817556887067, 46161965372037197, 242, 37154817556887067, 27584668348724763, 45047060581472333, 27032593589357657, 440, 37154774607214107, 45047060581472333, 27584668348724763, 27584668348724763, 37154817556887067, 27584668348724763, 45047060581472333, 45047060581472333, 28147618302146075, 18588421597449305, 446, 37154817455568411, 37154817556231707, 448, 37154817556887067, 37154817556887067, 18025394334616665]
def gateOptions220 : List ℕ := [8, 27584625399051803, 27584625297738841, 244, 27584625399051803, 18014476190889499, 27032670460595289, 36039861158959181, 18577426144310811, 27595620414016601, 442, 27584625297733147, 27584625398396443, 444, 27584625399051803, 27584625399051803]
def gateOptions221 : List ℕ := [10, 27584625297733147, 27584625297738841, 27584625297733147, 27032670460595289, 18577426042992155, 27595620414016601]
def gateOptions222 : List ℕ := [27584625297738841, 27032670460595289, 36039861158959181, 27595620414016601]
def gateOptions223 : List ℕ := [37154817455568411, 12, 37154817455568411, 18034189992214617, 37154817455568411, 27032593249619033, 442, 37154774505895451, 54054259670407245, 18040864467078233, 27595543203040345, 9018271953079385, 28147618200827419, 18588421161241689]
def gateOptions224 : List ℕ := [37154817556887067, 37154817556887067, 46161965372037197, 27032593585163353, 27032593585163353, 444, 37154774607214107, 45047060581472333, 27584668348724763, 27595543538584665, 18040864802622553, 45047060581472333, 45047060581472333, 37717767510308379, 18025394330422361]
def gateOptions225 : List ℕ := [14, 36591867603465755, 36591867603465755, 246, 36591867603465755, 27021718395303451, 27032593589357657, 452, 27032593589357657, 27032593589357657, 18025394334616665, 27032593589357657, 456, 27032593589357657, 18025394334616665, 27595543542778969, 18025394334616665, 18025394334616665, 460, 36039792844098649, 466, 27032593253813337, 468, 27032593589357657, 27032593589357657, 18025514593700953]
def gateOptions226 : List ℕ := [27584668348724763, 248, 27584668348724763, 18014519140562459, 27032593589357657, 18025393999072345, 454, 18025394334616665, 18025394334616665]
def gateOptions227 : List ℕ := [27032593589357657]
def gateOptions228 : List ℕ := [27584668348724763, 250, 27584668348724763, 18014519140562459, 27032593589357657, 18025393994878041, 458, 18025394334616665, 18025394330422361]
def gateOptions229 : List ℕ := [27032593585163353]
def gateOptions230 : List ℕ := [16, 252, 462, 464, 18025514591734873]
def gateOptions231 : List ℕ := [18, 18025514253962329]
def gateOptions232 : List ℕ := [18025514589506649]
def gateOptions233 : List ℕ := [20, 462, 18025514253962329]
def gateOptions234 : List ℕ := [36591867603465755, 27032593585163353, 454, 27032593589357657, 27032593589357657, 18025394334616665, 27032593585163353, 458, 27032593589357657, 18025394330422361, 27595543542778969, 18025394330422361, 464, 36039792844098649, 18025514589506649]
def gateOptions235 : List ℕ := [472]
def gateOptions237 : List ℕ := [36602819668757593, 22, 180, 196, 47307656188926499, 36039869715336281, 37154774607214107, 63613439532079671, 37154774607214107, 27584625399051803, 36602819668757593, 254, 356, 372, 27584625399051803, 27584625399051803, 36039869715336281, 476, 482, 36039869715336281, 36602819668757593, 45047060413700173, 27032670460595289, 27032670460595289, 36602819668757593, 27032670460595289, 36039869715336281, 460, 488, 45047060413700173, 36039869715336281, 498, 500, 27032670460595289, 504, 36602819668757593, 27032670460595289, 27032670460595289, 36602820106931289, 63613439532079671, 36602819668757593, 36039861158959181, 36602819668757593, 36039861158959181, 27032670460595289, 27032670460595289, 524, 538, 540, 27032670460595289, 27032670460595289, 544, 558, 560, 27032670460595289, 562, 27032670460595289, 564, 27048063623384153, 566, 27032713846475865, 568, 27032670460595289, 570, 27032670460595289, 572, 27032670460595289, 574, 27032670460595289]
def gateOptions238 : List ℕ := [198, 37737506980764195, 27584625297738841, 28167357772601891, 27595620414016601, 18025471205330009, 18025471205854297, 18025471205854297, 18025471205854297, 18025471205854297, 27595620414016601, 478, 27032670460595289, 27032670460595289, 480, 27032670460595289, 27032670460595289]
def gateOptions239 : List ℕ := [200, 27584625297733147, 27584625297738841, 18025471205854297, 18025471205854297, 27595620414016601]
def gateOptions240 : List ℕ := [202, 37737506980764195, 27584625297738841, 27595620414016601, 18025471205330009, 18025471205854297, 18025471205854297, 27595620414016601]
def gateOptions241 : List ℕ := [484, 486, 18025514591734873]
def gateOptions242 : List ℕ := [18025514256190553]
def gateOptions243 : List ℕ := [18025514591734873]
def gateOptions244 : List ℕ := [24, 54606240277338679, 18577426042997849, 27595620512445979, 256, 54606240277338679, 46742481577452109, 18025471205854297, 27032661904218189, 27032661904218189, 18577426479199771, 490, 45610010367121485, 27595620414016601, 494, 18577426042992155, 54054259668441165, 496, 36039861158959181, 36039861158959181]
def gateOptions245 : List ℕ := [27595620414016601, 27595620414016601, 27595620414016601, 27595620414016601, 27595620414016601, 26, 28147575353783835, 28147575251160153, 492, 27595620414016601, 27595620414016601]
def gateOptions246 : List ℕ := [27595620414016601, 27595620414016601, 27595620414016601, 27595620414016601, 28, 28147575251154459, 28147575251160153]
def gateOptions247 : List ℕ := [30, 18577426042992155, 18577426042997849, 18577426042992155, 18577426042992155, 18025471205854297, 18040864467078233, 492, 28147575251154459, 27595620414016601]
def gateOptions248 : List ℕ := [18577426042997849, 27595620512445979, 18025471205854297, 18040864802622553, 27595620414016601]
def gateOptions249 : List ℕ := [32, 258, 18025514591734873]
def gateOptions250 : List ℕ := [34, 18577426144310811, 18577426042997849, 18577426144310811, 260, 18577426144310811, 9007276936148507, 18025470936894553, 18025471205854297, 27595620145056857, 18577426479199771, 18025471205854297, 502, 18025471205854297, 18025471205854297, 27595620414016601, 18025471205854297]
def gateOptions251 : List ℕ := [36, 18577426042992155, 18577426042997849, 262, 18577426042992155, 9007276834829851, 18025471205854297, 18577426042992155, 27595620414016601, 18025471205854297]
def gateOptions252 : List ℕ := [27595620414016601, 506, 27595620414016601, 27032670460595289, 512, 27595620414016601, 36039861158959181, 518, 27595620414016601, 18025471205854297, 27595620414016601, 38, 28147575352473115, 28147575251160153, 264, 28147575352473115, 18577426144310811, 27595620414016601, 37165769622178905, 27595620414016601, 520, 27595620414016601, 27595620414016601, 522, 27595620414016601, 27595620414016601]
def gateOptions253 : List ℕ := [18577426042997849, 9007276936134683, 18025471205854297, 508, 18025471205854297, 18025471205854297, 510, 18025471205854297, 18025471205854297]
def gateOptions254 : List ℕ := [18577426042997849, 18025471205854297]
def gateOptions256 : List ℕ := [40, 18577426141427227, 18577426042997849, 266, 18577426141427227, 9007276933264923, 18025471205854297, 27595620414016601, 18025471203626073, 514, 18025471205854297, 18025471205854297, 516, 18025471205854297, 18025471205854297]
def gateOptions257 : List ℕ := [42, 18577426042992155, 18577426042997849, 18577426042992155, 18025471205854297, 27595620414016601, 18025471203626073]
def gateOptions258 : List ℕ := [18577426042997849, 18025471203626073]
def gateOptions259 : List ℕ := [44, 18577426144310811, 18577426042997849, 268, 18577426144310811, 9007276936148507, 18025471205854297, 18025471205854297, 18025471205854297]
def gateOptions260 : List ℕ := [27595620414016601, 508, 27595620414016601, 27032670460595289, 514, 27595620414016601, 45047060413700173, 27595620414016601, 46, 28147575251154459, 28147575251160153, 28147575251154459, 27595620414016601, 37165769622178905, 27595620414016601]
def gateOptions261 : List ℕ := [27595620414016601, 510, 27595620414016601, 27032670460595289, 516, 27595620414016601, 36039861158959181, 27595620414016601, 28147575251160153, 27595620414016601]
def gateOptions262 : List ℕ := [36602819668757593, 48, 182, 204, 47307681785977389, 36039869715336281, 37154774505895451, 54606214505568823, 36602819668757593, 358, 374, 27584625297733147, 37154774505895451, 27584625297733147, 36039869715336281, 478, 484, 36039869715336281, 36602819668757593, 54054259668441165, 27032670460595289, 36602819668757593, 27032670460595289, 36039869715336281, 462, 494, 27584625297733147, 520, 36602819668757593, 27032670460595289, 36039869715336281, 27032670460595289, 36602819668757593, 27048063724047449, 36602819770076249, 37737532846252589, 27032670460595289, 27032670460595289, 526, 27032670460595289, 528, 27048063623384153, 530, 27032713510931545, 532, 27032670460595289, 534, 27032670460595289, 536, 27032670460595289]
def gateOptions263 : List ℕ := [27032670460595289]
def gateOptions265 : List ℕ := [52, 27032670460595289]
def gateOptions266 : List ℕ := [54, 27032670460595289]
def gateOptions267 : List ℕ := [56, 27032670460595289]
def gateOptions268 : List ℕ := [58, 27032670460595289]
def gateOptions269 : List ℕ := [60, 27584625297733147, 27584625297738841, 37154774505895451, 27584625297733147, 270, 27584625297733147, 18014476089570843, 27032670460595289, 27032670460595289, 18577426042992155, 36039869715336281, 502, 27032670460595289, 18025471205854297, 27595620414016601, 36602819670723673, 54606214505568823, 27032670460595289, 27032670460595289, 27032670460595289]
def gateOptions270 : List ℕ := [62, 27584625398396443, 27584625297738841, 272, 27584625398396443, 27584625398396443, 27032670460595289, 36602819668757593, 27032670460595289, 54054259668441165, 27595620414016601, 27032670460595289, 36602819668757593, 45047060413700173, 27032670460595289, 542, 27032670460595289, 27032670460595289, 27032670460595289]
def gateOptions271 : List ℕ := [64, 27584625398396443, 27584625297738841, 27584625398396443, 27032670460595289, 45047060413700173, 27595620414016601]
def gateOptions272 : List ℕ := [36602819668757593, 184, 206, 47307656188926499, 36039869715336281, 37154774607214107, 27595620548883995, 37154774607214107, 27584625399051803, 36602819668757593, 27584625399051803, 36039869715336281, 480, 486, 36039869715336281, 36602819668757593, 45047060413700173, 27032670460595289, 36602819668757593, 27032670460595289, 36039869715336281, 464, 496, 45047060413700173, 36039869715336281, 27032670460595289, 522, 36602819668757593, 27032670460595289, 36602820105620569, 54606240273144375, 36602819668757593, 27048064059591769, 27032670460595289, 27032670460595289, 546, 27032670460595289, 548, 27048063623384153, 550, 27032713846475865, 552, 27032670460595289, 554, 27032670460595289, 556, 27032670460595289]
def gateOptions279 : List ℕ := [66, 27584625297738841, 36602819668757593, 376, 27584625399051803, 18014476190889499, 27032670460595289, 27032670460595289, 36039861158959181, 18025471205854297, 522, 36602819668757593, 27595620414016601, 27032670460595289, 27595620414016601, 36602819668757593, 36039861158959181, 27032670460595289, 27032670460595289, 27032670460595289]
def gateOptions280 : List ℕ := [68, 27584625399051803, 27584625297738841, 27584625399051803, 27584625399051803, 27032670460595289, 36602819668757593, 27032670460595289, 36039861158959181, 27032670460595289, 27595620414016601, 36602819668757593, 36039861158959181, 27032670460595289, 542, 27032670460595289, 27032670460595289, 27032670460595289]
def gateOptions281 : List ℕ := [526, 546, 27032670460595289]
def gateOptions282 : List ℕ := [274, 528, 548, 27032670460595289]
def gateOptions283 : List ℕ := [72, 276, 530, 550, 27032670460595289]
def gateOptions284 : List ℕ := [74, 278, 532, 552, 27032670460595289]
def gateOptions285 : List ℕ := [76, 280, 554, 27032670460595289]
def gateOptions286 : List ℕ := [78, 534, 27032670460595289]
def gateOptions287 : List ℕ := [80, 284, 27032670460595289]
def gateOptions288 : List ℕ := [37154774607214107, 37154774607214107, 82, 37154774607214107, 46161965204265037, 286, 37154774607214107, 27584625399051803, 36039869715336281, 36039869715336281, 440, 37154774607214107, 36591824653792795, 27584625399051803, 27048063623384153, 36602819668757593, 27584625399051803, 578, 45047060413700173, 45047060413700173, 582, 28147575352473115, 37717724560635419, 584, 37154774505895451, 37154774606558747, 586, 37154774607214107, 37154774607214107, 27032670460595289]
def gateOptions289 : List ℕ := [580, 18025471205330009]
def gateOptions290 : List ℕ := [18025471205330009]
def gateOptions291 : List ℕ := [288, 18025470936894553]
def gateOptions292 : List ℕ := [37154774505895451, 37154774505895451, 84, 37154774505895451, 47307681785977389, 37154774505895451, 36039869715336281, 36039869715336281, 442, 37154774505895451, 36591824552474139, 27048063623384153, 36602819668757593, 27584625297733147, 37154774505895451, 28147575251154459, 37717724459316763, 27032670460595289]
def gateOptions293 : List ℕ := [37154774607214107, 37154774607214107, 46161965204265037, 36039869715336281, 36039869715336281, 444, 37154774607214107, 36591824653792795, 27584625399051803, 36602819668757593, 27048063623384153, 580, 45047060413700173, 45047060413700173, 37717724560635419, 27032670460595289]
def gateOptions294 : List ℕ := [86, 63613439699851831, 36591824990653529, 36602862721054235, 290, 63613439699851831, 55751880257323097, 590, 36039870153509977, 36039870153509977, 36602819668757593, 27032670898768985, 594, 27032670460595289, 27032670898768985, 396, 36039792844098649, 45047060581472333, 600, 36039870153509977, 27032670898768985, 36602820106931289, 36602820106931289, 27032670460595289, 36602819668757593, 27032670898768985, 27032670896802905, 602, 36039869717302361, 36039869817965657, 604, 36039870153509977, 36039870153509977, 27032670460595289]
def gateOptions295 : List ℕ := [27595663466299419, 46181731049160793, 27595620414016601, 18025471205330009, 18025471644027993, 18025471642061913, 27032670563224665, 592, 27032670898768985, 27032670898768985]
def gateOptions296 : List ℕ := [27595663466299419, 27595620414016601, 18025471205330009, 18025471642061913]
def gateOptions297 : List ℕ := [88, 18577426145621531, 18577426042997849, 292, 18577426145621531, 9007276937459227, 18025471205854297, 36039861158959181, 18025471205854297, 490, 27595620414016601, 27595620414016601, 596, 18025471205854297, 18025471205854297, 598, 18025471205854297, 18025471205854297]
def gateOptions298 : List ℕ := [90, 18577426042992155, 18577426042997849, 18577426042992155, 18025471205854297, 18577426042992155, 492, 27595620414016601, 27595620414016601]
def gateOptions299 : List ℕ := [18577426042997849, 18025471205854297, 36039861158959181, 27595620414016601]
def gateOptions300 : List ℕ := [47287891049325057, 27595663466313243, 294, 47287839509717505, 46181731049160793, 18025470936894553, 27595620145056857, 18025471644027993, 18025471642061913, 27032670898768985]
def gateOptions301 : List ℕ := [92, 54606214673340983, 36591824554445913, 36602862620390939, 54606214673340983, 36039869717302361, 36602819668757593, 27032670462561369, 596, 27032670460595289, 27032670462561369, 54054259670407245, 36602819670723673, 36602819668757593, 27032670462561369, 36602819670723673, 27032670460595289, 27032670460595289]
def gateOptions302 : List ℕ := [36591824990653529, 36602862721054235, 592, 36039870153509977, 36039870153509977, 36602819668757593, 27032670898768985, 598, 27032670460595289, 27032670898768985, 398, 36039792844098649, 45047060581472333, 36039870153509977, 36602820106931289, 36602820105620569, 27032670460595289, 36602819668757593, 27032670896802905, 27032670460595289]
def gateOptions304 : List ℕ := [37717767510294555, 37717767510294555, 18588421597449305, 47318651305204259, 28158613451964443, 37717767510294555, 28147618302132251, 18588421597449305, 360, 378, 28147618302132251, 28147618302132251, 18025471644027993, 45047060581472333, 18025471644027993, 578, 590, 45047060581472333, 28147618302132251, 28147618302132251, 37717767510294555, 28147618302132251, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 9018272389287001, 610, 612, 9018272389287001, 9018272389287001, 616, 630, 632, 9018272389287001, 634, 9018272389287001, 636, 9018272389287001, 638, 9033708501748825, 640, 9018272389287001, 642, 28147618302132251, 644, 9018272389287001, 646, 28147618335686683]
def gateOptions305 : List ℕ := [9018272053742681]
def gateOptions306 : List ℕ := [28147618301476891, 27032670563224665, 28147618301476891, 18588421161241689, 9018272053742681, 614, 9018272053742681, 9018272053742681]
def gateOptions307 : List ℕ := [27032670563224665]
def gateOptions308 : List ℕ := [37717767510294555, 37717767510294555, 18588421597449305, 47318651305204259, 28158613451964443, 37717767510294555, 28147618302132251, 18588421597449305, 28147618302132251, 18025471644027993, 45047060581472333, 18025471644027993, 580, 592, 45047060581472333, 28147618302132251, 37717767510294555, 9033665552075865, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 618, 9018272389287001, 620, 9018272389287001, 622, 9033708501748825, 624, 9018272389287001, 626, 28147618302132251, 628, 28147618302132251]
def gateOptions309 : List ℕ := [9018272389287001]
def gateOptions315 : List ℕ := [18588421597449305, 380, 28147618302132251, 18577469093969947, 27032670898768985, 28147618302132251, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001]
def gateOptions316 : List ℕ := [28147618302132251, 27032670898768985, 37717767510294555, 28147618302132251, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 614, 9018272389287001, 9018272053742681, 28147618335686683]
def gateOptions317 : List ℕ := [618, 9018272389287001]
def gateOptions318 : List ℕ := [620, 9018272389287001]
def gateOptions319 : List ℕ := [622, 9018272389287001]
def gateOptions320 : List ℕ := [624, 9018272389287001]
def gateOptions321 : List ℕ := [626, 9018272389287001]
def gateOptions324 : List ℕ := [18588421597449305, 208, 47318651305204259, 18034190428422233, 296, 37748502097041955, 37717767510294555, 45047060581472333, 476, 45047060413700173, 36039870153509977, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 18588421597449305, 650, 9018271953079385, 9018272053742681, 652, 9018272389287001, 9018272389287001, 9033665552075865]
def gateOptions325 : List ℕ := [210, 47318676902255149, 18034189992214617, 37717767509639195, 9018271953079385, 478, 37154774505895451, 36039869717302361, 9018271953079385, 9018271953079385, 18588421161241689, 9018271953079385, 18588421161241689]
def gateOptions326 : List ℕ := [18588421597449305, 212, 47318651305204259, 18034190428422233, 37717767510294555, 45047060581472333, 480, 45047060413700173, 36039870153509977, 18588421597449305, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 18588421597449305, 9033665552075865]
def gateOptions327 : List ℕ := [37154817556887067, 37717767510308379, 298, 37717767510308379, 28147618302146075, 18025471644027993, 452, 37154817556887067, 27032593589357657, 482, 36039870153509977, 9018272389287001, 9018272389287001, 656, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 660, 9018272053742681, 662, 9018272389287001, 9018272389287001, 9018315338959961]
def gateOptions328 : List ℕ := [28147618302146075, 300, 28147618302146075, 18577469093983771, 27032670898768985, 9018272053742681, 658, 9018272389287001, 9018272389287001]
def gateOptions329 : List ℕ := [27032670898768985]
def gateOptions330 : List ℕ := [484, 9018315003415641]
def gateOptions331 : List ℕ := [37154817556887067, 18025471644027993, 454, 37154817556887067, 27032593589357657, 486, 36039870153509977, 9018272389287001, 9018272389287001, 658, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018315338959961]
def gateOptions334 : List ℕ := [94, 302, 460, 670, 672, 9018315338959961]
def gateOptions335 : List ℕ := [96, 462, 9018315003415641]
def gateOptions336 : List ℕ := [464, 9018315338959961]
def gateOptions337 : List ℕ := [98, 63633230606522433, 18034190428422233, 37165812670281243, 304, 63633230606522433, 54063030397059161, 594, 45047060413700173, 27032670898768985, 396, 45047060581472333, 36039792844098649, 9018272389287001, 9018272389287001, 9018272389287001, 9018272389287001, 676, 18588421597449305, 18588421597449305, 680, 9018271953079385, 9018272053742681, 682, 9018272389287001, 9018272389287001]
def gateOptions338 : List ℕ := [18588421597449305, 18588421597449305, 18588421597449305, 18588421597449305, 18588421597449305, 18588421597449305, 100, 37717767845197339, 27604339636584537, 490, 37717724895524379, 36602820106931289, 678, 18588421161241689, 18588421261904985]
def gateOptions339 : List ℕ := [18588421161241689, 18588421161241689, 18588421161241689, 18588421161241689, 18588421161241689, 102, 37717767408989723, 27604339200376921, 492, 37717724459316763, 36602819670723673]
def gateOptions340 : List ℕ := [104, 28147618200827419, 18034189992214617, 28147618200827419, 28147618200827419, 596, 28147575251154459, 27032670462561369, 28147618200827419, 9018271953079385, 9018271953079385, 678, 18588421161241689, 18588421161241689]
def gateOptions341 : List ℕ := [18034190428422233, 37165812670281243, 598, 45047060413700173, 27032670898768985, 398, 45047060581472333, 36039792844098649, 9018272389287001, 9018272389287001, 18588421597449305]
def gateOptions342 : List ℕ := [37717767510308379, 37717767510308379, 18588421597449305, 186, 214, 47318582585727523, 56858040257487361, 37717767510308379, 9018272389287001, 18588421597449305, 306, 362, 382, 28147618302146075, 28147618302146075, 45046991861995597, 18025471644027993, 582, 600, 45046991861995597, 18025471644027993, 28147618302146075, 28147618302146075, 37717767510308379, 28147618302146075, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 9018272389287001, 686, 688, 9018272389287001, 690, 9018272389287001, 692, 9018272389287001, 694, 9033665552075865, 696, 9018272389287001, 698, 28158613418423835, 700, 9018272389287001, 702, 45046991861995597]
def gateOptions343 : List ℕ := [384, 28147618302146075, 18577469093983771, 27032670898768985, 28147618302146075, 9018272389287001, 9018272389287001, 18588421597449305]
def gateOptions344 : List ℕ := [28147618335700507]
def gateOptions346 : List ℕ := [308, 9018272389287001]
def gateOptions347 : List ℕ := [310, 9018272389287001]
def gateOptions348 : List ℕ := [312, 9018272389287001]
def gateOptions349 : List ℕ := [314, 9018272389287001]
def gateOptions351 : List ℕ := [318, 9018272389287001]
def gateOptions352 : List ℕ := [106, 37154817556887067, 37154817556887067, 320, 37154817556887067, 27584668348724763, 18025471644027993, 456, 37154817556887067, 27032593589357657, 498, 36039870153509977, 9018272389287001, 656, 9018272389287001, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 9018272053742681, 706, 9018272389287001, 9018272389287001, 9018315338959961]
def gateOptions353 : List ℕ := [37154817556887067, 458, 37154817556887067, 27032593589357657, 36039870153509977, 658, 9018272389287001, 9018272389287001, 9018272389287001, 18588421597449305]
def gateOptions354 : List ℕ := [108, 28147618302146075, 18034190428422233, 37717767510308379, 28147618302146075, 322, 28147618302146075, 18577469093983771, 500, 28147575352473115, 27032670898768985, 28147618302146075, 28147618302146075, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 9018272389287001, 710, 9018271953079385, 9018272389287001, 18588421597449305, 712, 9018272389287001, 28147618302146075]
def gateOptions355 : List ℕ := [110, 28147618200827419, 18034189992214617, 324, 28147618200827419, 18577468992665115, 502, 28147575251154459, 27032670462561369, 28147618200827419, 9018271953079385, 9018271953079385, 18588421161241689, 9018271953079385]
def gateOptions356 : List ℕ := [28147618302146075]
def gateOptions357 : List ℕ := [18588421597449305, 716, 18588421597449305, 37717767510308379, 722, 18588421597449305, 9018272389287001, 728, 18588421597449305, 9018272389287001, 734, 18588421597449305, 9018272389287001, 18588421597449305, 112, 37717767510308379, 27604339636584537, 326, 37717767510308379, 28147618302146075, 504, 37717724560635419, 36602820106931289, 18588421597449305, 28158570805611609, 18588421597449305, 736, 18588421161241689, 18588421261904985, 738, 18588421597449305, 18588421597449305]
def gateOptions358 : List ℕ := [114, 28147618302146075, 18034190428422233, 328, 28147618302146075, 18577469093983771, 512, 28147575352473115, 27032670898768985, 9018272389287001, 9018271948885081, 718, 9018271953079385, 9018272049548377, 720, 9018272389287001, 9018272385092697]
def gateOptions359 : List ℕ := [116, 28147618200827419, 18034189992214617, 28147618200827419, 514, 28147575251154459, 27032670462561369, 9018271953079385, 9018271948885081]
def gateOptions360 : List ℕ := [18034190428405849, 516, 28147575352473115, 27032670894574681, 9018271948885081]
def gateOptions361 : List ℕ := [18034190428422233, 18577469093969947, 506, 28147575352459291, 27032670898768985, 9018272389287001, 724, 9018271953079385, 9018272053742681, 726, 9018272389287001, 9018272389287001]
def gateOptions362 : List ℕ := [18034189992214617, 508, 28147575251154459, 27032670462561369, 9018271953079385]
def gateOptions363 : List ℕ := [18034190428422233, 510, 28147575352459291, 27032670898768985, 9018271953079385]
def gateOptions364 : List ℕ := [118, 28147618299262491, 18034190428422233, 330, 28147618299262491, 18577469091100187, 512, 28147575349589531, 27032670898768985, 9018272389287001, 18588421597449305, 9018272389287001, 730, 9018271953079385, 9018272053742681, 732, 9018272389287001, 9018272389287001]
def gateOptions365 : List ℕ := [120, 28147618200827419, 18034189992214617, 28147618200827419, 514, 28147575251154459, 27032670462561369, 9018271953079385, 18588421161241689, 9018271953079385]
def gateOptions366 : List ℕ := [18034190428422233, 516, 28147575349589531, 27032670898768985, 9018271953079385]
def gateOptions367 : List ℕ := [122, 28147618302146075, 18034190428422233, 332, 28147618302146075, 18577469093983771, 518, 28147575352473115, 27032670898768985, 9018272389287001, 9018271953079385, 9018272389287001]
def gateOptions368 : List ℕ := [18588421161241689, 718, 18588421161241689, 37717767408989723, 724, 18588421161241689, 9018271953079385, 730, 18588421161241689, 9018271953079385, 18588421161241689, 124, 37717767408989723, 27604339200376921, 37717767408989723, 520, 37717724459316763, 36602819670723673, 18588421161241689, 28158570369403993, 18588421161241689]
def gateOptions369 : List ℕ := [18588421597449305, 720, 18588421597449305, 37717767510308379, 726, 18588421597449305, 9018272389287001, 732, 18588421597449305, 9018272389287001, 18588421597449305, 27604339636584537, 522, 37717724560635419, 36602820106931289, 18588421161241689]
def gateOptions373 : List ℕ := [46724966663730715, 46724966663730715, 18588421161241689, 126, 188, 216, 56888826110417453, 9018271953079385, 63633204836718657, 18588421161241689, 364, 386, 37154817455568411, 46724966663730715, 37154817455568411, 56888826110417453, 18025471207820377, 446, 466, 46162016710309403, 18025471207820377, 524, 584, 602, 63061458925148237, 9033665216531545, 46724966663730715, 37154817455568411, 9018271953079385, 650, 660, 9018271953079385, 18588421161241689, 9018271953079385, 9018271953079385, 18588421161241689, 9018271953079385, 670, 680, 9018271953079385, 736, 18588421161241689, 9018271953079385, 9018271953079385, 9018271953079385, 18588421161241689, 9018271953079385, 18588421161241689, 9018271953079385, 9018271953079385, 9018271953079385, 748, 9018271953079385, 750, 9018271953079385, 752, 9033665115868249, 754, 9018315003415641, 756, 9018271953079385, 758, 9018271953079385, 760, 9018271953079385]
def gateOptions374 : List ℕ := [526, 9018271953079385]
def gateOptions375 : List ℕ := [128, 9018271953079385]
def gateOptions376 : List ℕ := [528, 9018271953079385]
def gateOptions377 : List ℕ := [132, 530, 9018271953079385]
def gateOptions378 : List ℕ := [134, 9018271953079385]
def gateOptions379 : List ℕ := [136, 534, 9018271953079385]
def gateOptions380 : List ℕ := [138, 536, 9018271953079385]
def gateOptions381 : List ℕ := [140, 37154817455568411, 18034189992214617, 46724966663730715, 37154817455568411, 334, 37154817455568411, 27584668247406107, 400, 37154817455568411, 538, 37154774505895451, 36039869717302361, 37154817455568411, 610, 9018271953079385, 9018271953079385, 9018271953079385, 9018271953079385, 710, 9018271953079385, 9018271953079385, 18588421161241689, 18588421161241689, 9018271953079385, 9018271953079385, 9018271953079385, 9018272053742681]
def gateOptions382 : List ℕ := [142, 37154817556231707, 18034190092877913, 336, 37154817556231707, 37154817556231707, 402, 37154817556231707, 27032593253813337, 540, 37154774606558747, 36039869817965657, 46724966663730715, 37154817556231707, 612, 9018272053742681, 9018272053742681, 18588421161241689, 9018272053742681, 9018272053742681, 18588421261904985, 9018271953079385, 9018272053742681, 9018272053742681, 9018271953079385, 766, 9018272053742681, 9018272053742681, 9018271953079385]
def gateOptions383 : List ℕ := [144, 37154817556231707, 18034190092877913, 37154817556231707, 404, 37154817556231707, 27032593253813337, 542, 37154774606558747, 36039869817965657, 614, 9018272053742681, 9018272053742681, 9018272053742681, 18588421261904985, 9018272053742681]
def gateOptions384 : List ℕ := [46724966765049371, 46724966765049371, 18588421597449305, 190, 218, 56888800513366563, 46162016811628059, 37165812706719259, 46724966765049371, 37154817556887067, 18588421597449305, 37154817556887067, 54054259836213325, 18025471644027993, 406, 448, 468, 46162016811628059, 18025471644027993, 544, 586, 604, 54054259836213325, 37154817556887067, 46724966765049371, 9033665552075865, 9018272389287001, 616, 652, 662, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 672, 682, 9018272389287001, 9018272389287001, 706, 712, 9018272389287001, 738, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 9018272389287001, 770, 9018272389287001, 772, 9018272389287001, 774, 9033665552075865, 776, 9018315338959961, 778, 9018272389287001, 780, 37154817556887067, 782, 37154817556887067]
def gateOptions385 : List ℕ := [408, 546, 618, 9018272389287001]
def gateOptions387 : List ℕ := [410, 548, 9018272389287001]
def gateOptions388 : List ℕ := [550, 9018272389287001]
def gateOptions389 : List ℕ := [414, 624, 9018272389287001]
def gateOptions390 : List ℕ := [416, 554, 626, 9018272389287001]
def gateOptions391 : List ℕ := [418, 556, 628, 9018272389287001]
def gateOptions392 : List ℕ := [146, 18034190428422233, 18588421597449305, 388, 37154817556887067, 27584668348724763, 420, 37154817556887067, 27032593589357657, 558, 37154774607214107, 36039870153509977, 37154817556887067, 630, 9018272389287001, 9018272389287001, 9018272389287001, 9018272389287001, 686, 9018272389287001, 9018272389287001, 738, 18588421597449305, 18588421597449305, 9018272389287001, 18588421597449305, 18588421597449305, 9018272389287001, 9018272389287001, 9018271953079385, 9018272389287001]
def gateOptions393 : List ℕ := [148, 37154817556887067, 18034190428422233, 37154817556887067, 37154817556887067, 422, 37154817556887067, 27032593589357657, 560, 37154774607214107, 36039870153509977, 46724966765049371, 37154817556887067, 632, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 688, 9018272389287001, 9018272389287001, 18588421597449305, 9018272389287001, 9018272389287001, 766, 9018272389287001, 9018272053742681, 37154817590441499]
def gateOptions394 : List ℕ := [424, 562, 634, 690, 748, 770, 9018272389287001]
def gateOptions395 : List ℕ := [150, 338, 636, 692, 792, 750, 772, 9018272389287001]
def gateOptions397 : List ℕ := [340, 426, 564, 694, 752, 774, 9018272389287001]
def gateOptions398 : List ℕ := [154, 342, 566, 754, 776, 9018272389287001]
def gateOptions399 : List ℕ := [156, 344, 430, 800, 640, 696, 756, 778, 9018272389287001]
def gateOptions401 : List ℕ := [158, 346, 432, 570, 642, 780, 9018272389287001]
def gateOptions402 : List ℕ := [160, 434, 572, 644, 700, 758, 9018272389287001]
def gateOptions403 : List ℕ := [162, 350, 436, 574, 646, 702, 9018272389287001]

def gateBlock0 (i : Nat) : List Nat := (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then gateOptions0 else gateOptions1) else (if i < 3 then gateOptions2 else gateOptions3)) else (if i < 6 then (if i < 5 then gateOptions4 else gateOptions5) else (if i < 7 then gateOptions6 else gateOptions7))) else (if i < 12 then (if i < 10 then (if i < 9 then gateOptions8 else gateOptions9) else (if i < 11 then gateOptions10 else gateOptions11)) else (if i < 14 then (if i < 13 then gateOptions12 else gateOptions13) else (if i < 15 then gateOptions14 else gateOptions15))))
def gateBlock16 (i : Nat) : List Nat := (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then gateOptions16 else gateOptions17) else (if i < 19 then gateOptions5 else gateOptions19)) else (if i < 22 then (if i < 21 then gateOptions20 else gateOptions21) else (if i < 23 then gateOptions22 else gateOptions23))) else (if i < 28 then (if i < 26 then (if i < 25 then gateOptions24 else gateOptions25) else (if i < 27 then gateOptions25 else gateOptions25)) else (if i < 30 then (if i < 29 then gateOptions25 else gateOptions25) else (if i < 31 then gateOptions30 else gateOptions31))))
def gateBlock32 (i : Nat) : List Nat := (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then gateOptions32 else gateOptions33) else (if i < 35 then gateOptions34 else gateOptions35)) else (if i < 38 then (if i < 37 then gateOptions36 else gateOptions37) else (if i < 39 then gateOptions33 else gateOptions39))) else (if i < 44 then (if i < 42 then (if i < 41 then gateOptions33 else gateOptions41) else (if i < 43 then gateOptions42 else gateOptions43)) else (if i < 46 then (if i < 45 then gateOptions44 else gateOptions45) else (if i < 47 then gateOptions46 else gateOptions47))))
def gateBlock48 (i : Nat) : List Nat := (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then gateOptions48 else gateOptions49) else (if i < 51 then gateOptions50 else gateOptions51)) else (if i < 54 then (if i < 53 then gateOptions52 else gateOptions53) else (if i < 55 then gateOptions54 else gateOptions55))) else (if i < 60 then (if i < 58 then (if i < 57 then gateOptions56 else gateOptions57) else (if i < 59 then gateOptions58 else gateOptions59)) else (if i < 62 then (if i < 61 then gateOptions60 else gateOptions61) else (if i < 63 then gateOptions62 else gateOptions63))))
def gateBlock64 (i : Nat) : List Nat := (if i < 72 then (if i < 68 then (if i < 66 then (if i < 65 then gateOptions64 else gateOptions65) else (if i < 67 then gateOptions66 else gateOptions64)) else (if i < 70 then (if i < 69 then gateOptions68 else gateOptions69) else (if i < 71 then gateOptions70 else gateOptions71))) else (if i < 76 then (if i < 74 then (if i < 73 then gateOptions72 else gateOptions73) else (if i < 75 then gateOptions74 else gateOptions75)) else (if i < 78 then (if i < 77 then gateOptions76 else gateOptions77) else (if i < 79 then gateOptions78 else gateOptions79))))
def gateBlock80 (i : Nat) : List Nat := (if i < 88 then (if i < 84 then (if i < 82 then (if i < 81 then gateOptions80 else gateOptions81) else (if i < 83 then gateOptions82 else gateOptions83)) else (if i < 86 then (if i < 85 then gateOptions84 else gateOptions85) else (if i < 87 then gateOptions5 else gateOptions87))) else (if i < 92 then (if i < 90 then (if i < 89 then gateOptions88 else gateOptions89) else (if i < 91 then gateOptions90 else gateOptions91)) else (if i < 94 then (if i < 93 then gateOptions33 else gateOptions93) else (if i < 95 then gateOptions94 else gateOptions95))))
def gateBlock96 (i : Nat) : List Nat := (if i < 104 then (if i < 100 then (if i < 98 then (if i < 97 then gateOptions96 else gateOptions97) else (if i < 99 then gateOptions98 else gateOptions99)) else (if i < 102 then (if i < 101 then gateOptions5 else gateOptions32) else (if i < 103 then gateOptions102 else gateOptions103))) else (if i < 108 then (if i < 106 then (if i < 105 then gateOptions104 else gateOptions105) else (if i < 107 then gateOptions106 else gateOptions107)) else (if i < 110 then (if i < 109 then gateOptions108 else gateOptions109) else (if i < 111 then gateOptions1 else gateOptions111))))
def gateBlock112 (i : Nat) : List Nat := (if i < 120 then (if i < 116 then (if i < 114 then (if i < 113 then gateOptions112 else gateOptions113) else (if i < 115 then gateOptions114 else gateOptions115)) else (if i < 118 then (if i < 117 then gateOptions115 else gateOptions115) else (if i < 119 then gateOptions115 else gateOptions115))) else (if i < 124 then (if i < 122 then (if i < 121 then gateOptions115 else gateOptions121) else (if i < 123 then gateOptions122 else gateOptions123)) else (if i < 126 then (if i < 125 then gateOptions124 else gateOptions125) else (if i < 127 then gateOptions9 else gateOptions127))))
def gateBlock128 (i : Nat) : List Nat := (if i < 136 then (if i < 132 then (if i < 130 then (if i < 129 then gateOptions128 else gateOptions16) else (if i < 131 then gateOptions130 else gateOptions5)) else (if i < 134 then (if i < 133 then gateOptions132 else gateOptions133) else (if i < 135 then gateOptions22 else gateOptions135))) else (if i < 140 then (if i < 138 then (if i < 137 then gateOptions25 else gateOptions137) else (if i < 139 then gateOptions137 else gateOptions137)) else (if i < 142 then (if i < 141 then gateOptions137 else gateOptions137) else (if i < 143 then gateOptions137 else gateOptions143))))
def gateBlock144 (i : Nat) : List Nat := (if i < 152 then (if i < 148 then (if i < 146 then (if i < 145 then gateOptions144 else gateOptions145) else (if i < 147 then gateOptions146 else gateOptions147)) else (if i < 150 then (if i < 149 then gateOptions148 else gateOptions149) else (if i < 151 then gateOptions150 else gateOptions151))) else (if i < 156 then (if i < 154 then (if i < 153 then gateOptions152 else gateOptions153) else (if i < 155 then gateOptions154 else gateOptions154)) else (if i < 158 then (if i < 157 then gateOptions154 else gateOptions154) else (if i < 159 then gateOptions154 else gateOptions154))))
def gateBlock160 (i : Nat) : List Nat := (if i < 168 then (if i < 164 then (if i < 162 then (if i < 161 then gateOptions160 else gateOptions161) else (if i < 163 then gateOptions162 else gateOptions163)) else (if i < 166 then (if i < 165 then gateOptions164 else gateOptions165) else (if i < 167 then gateOptions166 else gateOptions167))) else (if i < 172 then (if i < 170 then (if i < 169 then gateOptions168 else gateOptions169) else (if i < 171 then gateOptions170 else gateOptions171)) else (if i < 174 then (if i < 173 then gateOptions172 else gateOptions173) else (if i < 175 then gateOptions174 else gateOptions175))))
def gateBlock176 (i : Nat) : List Nat := (if i < 184 then (if i < 180 then (if i < 178 then (if i < 177 then gateOptions176 else gateOptions177) else (if i < 179 then gateOptions178 else gateOptions179)) else (if i < 182 then (if i < 181 then gateOptions148 else gateOptions181) else (if i < 183 then gateOptions182 else gateOptions183))) else (if i < 188 then (if i < 186 then (if i < 185 then gateOptions184 else gateOptions125) else (if i < 187 then gateOptions186 else gateOptions25)) else (if i < 190 then (if i < 189 then gateOptions188 else gateOptions189) else (if i < 191 then gateOptions150 else gateOptions191))))
def gateBlock192 (i : Nat) : List Nat := (if i < 200 then (if i < 196 then (if i < 194 then (if i < 193 then gateOptions192 else gateOptions193) else (if i < 195 then gateOptions194 else gateOptions195)) else (if i < 198 then (if i < 197 then gateOptions196 else gateOptions197) else (if i < 199 then gateOptions198 else gateOptions199))) else (if i < 204 then (if i < 202 then (if i < 201 then gateOptions200 else gateOptions201) else (if i < 203 then gateOptions202 else gateOptions203)) else (if i < 206 then (if i < 205 then gateOptions197 else gateOptions197) else (if i < 207 then gateOptions197 else gateOptions197))))
def gateBlock208 (i : Nat) : List Nat := (if i < 216 then (if i < 212 then (if i < 210 then (if i < 209 then gateOptions197 else gateOptions197) else (if i < 211 then gateOptions210 else gateOptions211)) else (if i < 214 then (if i < 213 then gateOptions212 else gateOptions213) else (if i < 215 then gateOptions214 else gateOptions215))) else (if i < 220 then (if i < 218 then (if i < 217 then gateOptions216 else gateOptions217) else (if i < 219 then gateOptions218 else gateOptions219)) else (if i < 222 then (if i < 221 then gateOptions220 else gateOptions221) else (if i < 223 then gateOptions222 else gateOptions223))))
def gateBlock224 (i : Nat) : List Nat := (if i < 232 then (if i < 228 then (if i < 226 then (if i < 225 then gateOptions224 else gateOptions225) else (if i < 227 then gateOptions226 else gateOptions227)) else (if i < 230 then (if i < 229 then gateOptions228 else gateOptions229) else (if i < 231 then gateOptions230 else gateOptions231))) else (if i < 236 then (if i < 234 then (if i < 233 then gateOptions232 else gateOptions233) else (if i < 235 then gateOptions234 else gateOptions235)) else (if i < 238 then (if i < 237 then gateOptions1 else gateOptions237) else (if i < 239 then gateOptions238 else gateOptions239))))
def gateBlock240 (i : Nat) : List Nat := (if i < 248 then (if i < 244 then (if i < 242 then (if i < 241 then gateOptions240 else gateOptions241) else (if i < 243 then gateOptions242 else gateOptions243)) else (if i < 246 then (if i < 245 then gateOptions244 else gateOptions245) else (if i < 247 then gateOptions246 else gateOptions247))) else (if i < 252 then (if i < 250 then (if i < 249 then gateOptions248 else gateOptions249) else (if i < 251 then gateOptions250 else gateOptions251)) else (if i < 254 then (if i < 253 then gateOptions252 else gateOptions253) else (if i < 255 then gateOptions254 else gateOptions254))))
def gateBlock256 (i : Nat) : List Nat := (if i < 264 then (if i < 260 then (if i < 258 then (if i < 257 then gateOptions256 else gateOptions257) else (if i < 259 then gateOptions258 else gateOptions259)) else (if i < 262 then (if i < 261 then gateOptions260 else gateOptions261) else (if i < 263 then gateOptions262 else gateOptions263))) else (if i < 268 then (if i < 266 then (if i < 265 then gateOptions263 else gateOptions265) else (if i < 267 then gateOptions266 else gateOptions267)) else (if i < 270 then (if i < 269 then gateOptions268 else gateOptions269) else (if i < 271 then gateOptions270 else gateOptions271))))
def gateBlock272 (i : Nat) : List Nat := (if i < 280 then (if i < 276 then (if i < 274 then (if i < 273 then gateOptions272 else gateOptions263) else (if i < 275 then gateOptions263 else gateOptions263)) else (if i < 278 then (if i < 277 then gateOptions263 else gateOptions263) else (if i < 279 then gateOptions263 else gateOptions279))) else (if i < 284 then (if i < 282 then (if i < 281 then gateOptions280 else gateOptions281) else (if i < 283 then gateOptions282 else gateOptions283)) else (if i < 286 then (if i < 285 then gateOptions284 else gateOptions285) else (if i < 287 then gateOptions286 else gateOptions287))))
def gateBlock288 (i : Nat) : List Nat := (if i < 296 then (if i < 292 then (if i < 290 then (if i < 289 then gateOptions288 else gateOptions289) else (if i < 291 then gateOptions290 else gateOptions291)) else (if i < 294 then (if i < 293 then gateOptions292 else gateOptions293) else (if i < 295 then gateOptions294 else gateOptions295))) else (if i < 300 then (if i < 298 then (if i < 297 then gateOptions296 else gateOptions297) else (if i < 299 then gateOptions298 else gateOptions299)) else (if i < 302 then (if i < 301 then gateOptions300 else gateOptions301) else (if i < 303 then gateOptions302 else gateOptions1))))
def gateBlock304 (i : Nat) : List Nat := (if i < 312 then (if i < 308 then (if i < 306 then (if i < 305 then gateOptions304 else gateOptions305) else (if i < 307 then gateOptions306 else gateOptions307)) else (if i < 310 then (if i < 309 then gateOptions308 else gateOptions309) else (if i < 311 then gateOptions309 else gateOptions309))) else (if i < 316 then (if i < 314 then (if i < 313 then gateOptions309 else gateOptions309) else (if i < 315 then gateOptions309 else gateOptions315)) else (if i < 318 then (if i < 317 then gateOptions316 else gateOptions317) else (if i < 319 then gateOptions318 else gateOptions319))))
def gateBlock320 (i : Nat) : List Nat := (if i < 328 then (if i < 324 then (if i < 322 then (if i < 321 then gateOptions320 else gateOptions321) else (if i < 323 then gateOptions309 else gateOptions309)) else (if i < 326 then (if i < 325 then gateOptions324 else gateOptions325) else (if i < 327 then gateOptions326 else gateOptions327))) else (if i < 332 then (if i < 330 then (if i < 329 then gateOptions328 else gateOptions329) else (if i < 331 then gateOptions330 else gateOptions331)) else (if i < 334 then (if i < 333 then gateOptions1 else gateOptions1) else (if i < 335 then gateOptions334 else gateOptions335))))
def gateBlock336 (i : Nat) : List Nat := (if i < 344 then (if i < 340 then (if i < 338 then (if i < 337 then gateOptions336 else gateOptions337) else (if i < 339 then gateOptions338 else gateOptions339)) else (if i < 342 then (if i < 341 then gateOptions340 else gateOptions341) else (if i < 343 then gateOptions342 else gateOptions343))) else (if i < 348 then (if i < 346 then (if i < 345 then gateOptions344 else gateOptions309) else (if i < 347 then gateOptions346 else gateOptions347)) else (if i < 350 then (if i < 349 then gateOptions348 else gateOptions349) else (if i < 351 then gateOptions309 else gateOptions351))))
def gateBlock352 (i : Nat) : List Nat := (if i < 360 then (if i < 356 then (if i < 354 then (if i < 353 then gateOptions352 else gateOptions353) else (if i < 355 then gateOptions354 else gateOptions355)) else (if i < 358 then (if i < 357 then gateOptions356 else gateOptions357) else (if i < 359 then gateOptions358 else gateOptions359))) else (if i < 364 then (if i < 362 then (if i < 361 then gateOptions360 else gateOptions361) else (if i < 363 then gateOptions362 else gateOptions363)) else (if i < 366 then (if i < 365 then gateOptions364 else gateOptions365) else (if i < 367 then gateOptions366 else gateOptions367))))
def gateBlock368 (i : Nat) : List Nat := (if i < 376 then (if i < 372 then (if i < 370 then (if i < 369 then gateOptions368 else gateOptions369) else (if i < 371 then gateOptions1 else gateOptions1)) else (if i < 374 then (if i < 373 then gateOptions1 else gateOptions373) else (if i < 375 then gateOptions374 else gateOptions375))) else (if i < 380 then (if i < 378 then (if i < 377 then gateOptions376 else gateOptions377) else (if i < 379 then gateOptions378 else gateOptions379)) else (if i < 382 then (if i < 381 then gateOptions380 else gateOptions381) else (if i < 383 then gateOptions382 else gateOptions383))))
def gateBlock384 (i : Nat) : List Nat := (if i < 392 then (if i < 388 then (if i < 386 then (if i < 385 then gateOptions384 else gateOptions385) else (if i < 387 then gateOptions318 else gateOptions387)) else (if i < 390 then (if i < 389 then gateOptions388 else gateOptions389) else (if i < 391 then gateOptions390 else gateOptions391))) else (if i < 396 then (if i < 394 then (if i < 393 then gateOptions392 else gateOptions393) else (if i < 395 then gateOptions394 else gateOptions395)) else (if i < 398 then (if i < 397 then gateOptions1 else gateOptions397) else (if i < 399 then gateOptions398 else gateOptions399))))
def gateBlock400 (i : Nat) : List Nat := (if i < 402 then (if i < 401 then gateOptions1 else gateOptions401) else (if i < 403 then gateOptions402 else gateOptions403))
def gateTable (i : Nat) : List Nat := (if i < 208 then (if i < 96 then (if i < 48 then (if i < 16 then gateBlock0 i else (if i < 32 then gateBlock16 i else gateBlock32 i)) else (if i < 64 then gateBlock48 i else (if i < 80 then gateBlock64 i else gateBlock80 i))) else (if i < 144 then (if i < 112 then gateBlock96 i else (if i < 128 then gateBlock112 i else gateBlock128 i)) else (if i < 176 then (if i < 160 then gateBlock144 i else gateBlock160 i) else (if i < 192 then gateBlock176 i else gateBlock192 i)))) else (if i < 304 then (if i < 256 then (if i < 224 then gateBlock208 i else (if i < 240 then gateBlock224 i else gateBlock240 i)) else (if i < 272 then gateBlock256 i else (if i < 288 then gateBlock272 i else gateBlock288 i))) else (if i < 352 then (if i < 320 then gateBlock304 i else (if i < 336 then gateBlock320 i else gateBlock336 i)) else (if i < 384 then (if i < 368 then gateBlock352 i else gateBlock368 i) else (if i < 400 then gateBlock384 i else gateBlock400 i)))))

def criticalInput : List Nat := survivors (cut (planAt 511)) (INP2P.take 9)

def criticalSorted : List Nat := sortL criticalInput

def firstGateCases := kidsL 8 criticalSorted
def checkFirst (c : List ℕ) (t : ℕ) : Bool :=
  bif t.testBit 0 then hasConflict 8 c (t >>> 1) else checkGateTree gateTable 8 c (t >>> 1)

theorem checkedZip {f : List ℕ → ℕ → Bool} (cs : List (List ℕ)) (ts : List ℕ)
    (hlen : cs.length = ts.length)
    (good : (cs.zip ts).all (fun e => f e.1 e.2) = true) : checkPairs f cs ts = true := by
  induction cs generalizing ts with
  | nil => cases ts <;> simp_all [checkPairs]
  | cons c cs ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      have hx : f c t = true ∧ (cs.zip ts).all (fun e => f e.1 e.2) = true := by simpa using good
      exact Bool.and_eq_true_iff.mpr ⟨hx.1, ih ts (by simpa using hlen) hx.2⟩

def firstPairs : List (List ℕ × ℕ) := firstGateCases.zip (gateTable 0)

def branchTest (e : List ℕ × ℕ) : Bool := checkFirst e.1 e.2

theorem knownFromGroups (groups : firstPairs.all branchTest = true) :
    live bopP uopP M60 9 criticalInput.toFinset → False := by
  intro bad
  have nd : criticalInput.Nodup := by decide +kernel
  have good : checkGateTree gateTable 9 criticalSorted 0 = true := by
    change (!(criticalSorted == [M60]) && checkPairs checkFirst firstGateCases (gateTable 0)) = true
    apply Bool.and_eq_true_iff.mpr
    exact ⟨by decide +kernel, checkedZip _ _ (by decide +kernel) groups⟩
  apply checkGateTree_sound gateTable 9 criticalSorted 0 (sortL_nodup nd) good
  simpa only [criticalSorted, sortL_toFinset] using bad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup0 : ((firstPairs.drop 0).take 4).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup1 : ((firstPairs.drop 4).take 1).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup2 : ((firstPairs.drop 5).take 9).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup3 : ((firstPairs.drop 14).take 1).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup4 : ((firstPairs.drop 15).take 6).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup5 : ((firstPairs.drop 21).take 2).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup6 : ((firstPairs.drop 23).take 4).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup7 : ((firstPairs.drop 27).take 1).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup8 : ((firstPairs.drop 28).take 9).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup9 : ((firstPairs.drop 37).take 12).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup10 : ((firstPairs.drop 49).take 4).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup11 : ((firstPairs.drop 53).take 4).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup12 : ((firstPairs.drop 57).take 6).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup13 : ((firstPairs.drop 63).take 8).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup14 : ((firstPairs.drop 71).take 1).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup15 : ((firstPairs.drop 72).take 4).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup16 : ((firstPairs.drop 76).take 1).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup17 : ((firstPairs.drop 77).take 11).all branchTest = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branchGroup18 : (firstPairs.drop 88).all branchTest = true := by decide +kernel

theorem branchChecked : firstPairs.all branchTest = true := by
  apply all_first firstPairs branchTest 4 (by simpa using branchGroup0)
  apply all_next firstPairs branchTest 4 1 branchGroup1
  apply all_next firstPairs branchTest 5 9 branchGroup2
  apply all_next firstPairs branchTest 14 1 branchGroup3
  apply all_next firstPairs branchTest 15 6 branchGroup4
  apply all_next firstPairs branchTest 21 2 branchGroup5
  apply all_next firstPairs branchTest 23 4 branchGroup6
  apply all_next firstPairs branchTest 27 1 branchGroup7
  apply all_next firstPairs branchTest 28 9 branchGroup8
  apply all_next firstPairs branchTest 37 12 branchGroup9
  apply all_next firstPairs branchTest 49 4 branchGroup10
  apply all_next firstPairs branchTest 53 4 branchGroup11
  apply all_next firstPairs branchTest 57 6 branchGroup12
  apply all_next firstPairs branchTest 63 8 branchGroup13
  apply all_next firstPairs branchTest 71 1 branchGroup14
  apply all_next firstPairs branchTest 72 4 branchGroup15
  apply all_next firstPairs branchTest 76 1 branchGroup16
  apply all_next firstPairs branchTest 77 11 branchGroup17
  exact branchGroup18

def knownMinor (k : ℕ) (ws : List ℕ) : Bool := k == 9 && ws == criticalInput

theorem knownMinor_sound (k : ℕ) (ws : List ℕ) (h : knownMinor k ws = true)
    (bad : live bopP uopP M60 k ws.toFinset) : False := by
  simp only [knownMinor, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact knownFromGroups branchChecked bad

def checkRoot (l : List ℕ) : Bool := chk knownMinor 6 (enc (INP2P.map (fun x => l.contains x))) 10 l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootGroup0 : ((ROOTS.drop 0).take 4).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootGroup1 : ((ROOTS.drop 4).take 1).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootGroup2 : ((ROOTS.drop 5).take 1).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootGroup3 : ((ROOTS.drop 6).take 15).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootGroup4 : ((ROOTS.drop 21).take 10).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootGroup5 : ((ROOTS.drop 31).take 4).all checkRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootGroup6 : (ROOTS.drop 35).all checkRoot = true := by decide +kernel

theorem rootChecked : ROOTS.all checkRoot = true := by
  apply all_first ROOTS checkRoot 4 (by simpa using rootGroup0)
  apply all_next ROOTS checkRoot 4 1 rootGroup1
  apply all_next ROOTS checkRoot 5 1 rootGroup2
  apply all_next ROOTS checkRoot 6 15 rootGroup3
  apply all_next ROOTS checkRoot 21 10 rootGroup4
  apply all_next ROOTS checkRoot 31 4 rootGroup5
  exact rootGroup6

theorem roots_no_live (l : List ℕ) (hl : l ∈ ROOTS) (hn : l.Nodup)
    (h : live bopP uopP M60 10 l.toFinset) : False :=
  chk_sound knownMinor knownMinor_sound _ _ _ l hn (List.all_eq_true.mp rootChecked l hl) h

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (10787969 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
    have h : (rows2P.map (fun p => (C.gates.foldl step (oneRow p)).getD C.output false)) =
        rows2P.map (fun p => (10787969 : ℕ).testBit (5 * p.1.val + p.2.val)) := by
      apply List.map_congr_left
      intro p _
      exact hrep p.1 p.2
    calc
      beh (stepAll C.gates X2P) C.output =
          enc (rows2P.map (fun p => (C.gates.foldl step (oneRow p)).getD C.output false)) := by
            simp only [beh, stepAll_eq, X2P, List.map_map, Function.comp_def]
      _ = M60 := (congrArg enc h).trans hGOAL_eq
  have hb := build_mono (to_buildP C.gates hF 10 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 10 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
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
      · cases hlen : Nat.beq l.length (10 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP
def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 19]⟩], 20⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem wit_size : wit.size ≤ 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787969 (5 * i.val + j.val)) wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787969 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.V_meta_123678__k11.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.V_meta_123678__k11.NT]⟩) hs hrep

end PEqualNP.Outside.V_meta_123678__k11

theorem PEqualNP.Outside.V_meta_123678__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787969 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787969 (5 * i.val + j.val)) C →
  11 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_123678__k11.wit, PEqualNP.Outside.V_meta_123678__k11.wit_basis, PEqualNP.Outside.V_meta_123678__k11.wit_back, PEqualNP.Outside.V_meta_123678__k11.wit_size, PEqualNP.Outside.V_meta_123678__k11.wit_rep⟩,
    fun C h1 h2 h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => PEqualNP.Outside.V_meta_123678__k11.no_smaller ⟨C, h1, h2, h, h3⟩)⟩
