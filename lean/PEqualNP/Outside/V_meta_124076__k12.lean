import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124076__k12

theorem engine_credit_bose317_V_meta_124620_k12_Apache2 : True := trivial

def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100 64) 0x0) 64) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffff00) 64) 0x0) 64) 0x0)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x707 64) 0x707070707070707) 64) 0x707070707070700) 64) 0x0) 64) 0xffff)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1818 64) 0x1818181818181818) 64) 0x1818181818181800) 64) 0x0) 64) 0xffffff0000)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2020 64) 0x2020202020202020) 64) 0x2020202020202000) 64) 0xff) 64) 0xffffff0000000000)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4040 64) 0x4040404040404040) 64) 0x4040404040404000) 64) 0xffffffff00) 64) 0x0)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8080 64) 0x8080808080808080) 64) 0x80808080808080ff) 64) 0xffffff0000000000) 64) 0x0)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x101 64) 0x101010101010101) 64) 0x101010101010100) 64) 0xff000000ff00) 64) 0xff0000ff0000)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x808 64) 0x808080808080808) 64) 0x808080808080800) 64) 0xff000000ff0000) 64) 0xff0000000000ff)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8080 64) 0x8080808080808080) 64) 0x8080808080808000) 64) 0xff000000) 64) 0xff000000ff00ff00)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4242 64) 0x4242424242424242) 64) 0x4242424242424200) 64) 0xff000000000000ff) 64) 0xff00000000)
def bigNat_13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3434 64) 0x3434343434343434) 64) 0x34343434343434ff) 64) 0xff00000000) 64) 0x0)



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

def P : ℕ := 136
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

def rows2P : List (Fin 5 × Fin 5) := [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,3), (1,3), (1,3), (1,3), (1,3), (1,3), (1,3), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,0), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,1), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,2), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (2,3), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,1), (3,2), (3,2), (3,2), (3,2), (3,2), (3,2), (3,2), (3,2), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,4), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,1), (4,1), (4,1), (4,1), (4,1), (4,1), (4,1), (4,1), (4,3), (4,3), (4,3), (4,3), (4,3), (4,3), (4,3), (4,3), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (4,4), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2), (0,0), (0,3), (0,4), (1,1), (1,4), (2,4), (3,3), (4,2)]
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

def INP2P : List ℕ := [bigNat_9,bigNat_4,bigNat_10,bigNat_5,bigNat_6,bigNat_13,bigNat_7,bigNat_12,bigNat_11,bigNat_8]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (29080998 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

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

def a11 : Nat := 0x1010
def a12 : Nat := 0x1212
def a13 : Nat := 0x1414
def a14 : Nat := 0x1818
def a15 : Nat := 0x1919
def a16 : Nat := 0x1c1c
def a17 : Nat := 0x1d1d
def a18 : Nat := 0x1f1f
def a19 : Nat := 0x2020
def a20 : Nat := 0x2121
def a21 : Nat := 0x2222
def a22 : Nat := 0x2424
def a23 : Nat := 0x2727
def a24 : Nat := 0x2828
def a25 : Nat := 0x2929
def a26 : Nat := 0x2f2f
def a27 : Nat := 0x3030
def a28 : Nat := 0x3434
def a29 : Nat := 0x3535
def a30 : Nat := 0x3636
def a31 : Nat := 0x3737
def a32 : Nat := 0x3838
def a33 : Nat := 0x3c3c
def a34 : Nat := 0x3d3d
def a35 : Nat := 0x3e3e
def a36 : Nat := 0x3f3f
def a37 : Nat := 0x4040
def a38 : Nat := 0x4141
def a39 : Nat := 0x4242
def a40 : Nat := 0x4343
def a41 : Nat := 0x4444
def a42 : Nat := 0x4747
def a43 : Nat := 0x4848
def a44 : Nat := 0x4a4a
def a45 : Nat := 0x4b4b
def a46 : Nat := 0x4f4f
def a47 : Nat := 0x5050
def a48 : Nat := 0x5454
def a49 : Nat := 0x5656
def a50 : Nat := 0x5757
def a51 : Nat := 0x5858
def a52 : Nat := 0x5a5a
def a53 : Nat := 0x5b5b
def a54 : Nat := 0x5e5e
def a55 : Nat := 0x5f5f
def a56 : Nat := 0x6060
def a57 : Nat := 0x6161
def a58 : Nat := 0x6262
def a59 : Nat := 0x6363
def a60 : Nat := 0x6666
def a61 : Nat := 0x6767
def a62 : Nat := 0x6b6b
def a63 : Nat := 0x6f6f
def a64 : Nat := 0x7070
def a65 : Nat := 0x7474
def a66 : Nat := 0x7777
def a67 : Nat := 0x7878
def a68 : Nat := 0x7979
def a69 : Nat := 0x7b7b
def a70 : Nat := 0x7d7d
def a71 : Nat := 0x7e7e
def a72 : Nat := 0x7f7f
def a73 : Nat := 0x8080
def a74 : Nat := 0x8181
def a75 : Nat := 0x8282
def a76 : Nat := 0x8383
def a77 : Nat := 0x8484
def a78 : Nat := 0x8585
def a79 : Nat := 0x8686
def a80 : Nat := 0x8787
def a81 : Nat := 0x8888
def a82 : Nat := 0x8989
def a83 : Nat := 0x8a8a
def a84 : Nat := 0x8b8b
def a85 : Nat := 0x8f8f
def a86 : Nat := 0x9090
def a87 : Nat := 0x9494
def a88 : Nat := 0x9595
def a89 : Nat := 0x9696
def a90 : Nat := 0x9797
def a91 : Nat := 0x9898
def a92 : Nat := 0x9999
def a93 : Nat := 0x9c9c
def a94 : Nat := 0x9d9d
def a95 : Nat := 0x9e9e
def a96 : Nat := 0x9f9f
def a97 : Nat := 0xa0a0
def a98 : Nat := 0xa1a1
def a99 : Nat := 0xa4a4
def a100 : Nat := 0xa5a5
def a101 : Nat := 0xa6a6
def a102 : Nat := 0xa7a7
def a103 : Nat := 0xa8a8
def a104 : Nat := 0xa9a9
def a105 : Nat := 0xafaf
def a106 : Nat := 0xb0b0
def a107 : Nat := 0xb4b4
def a108 : Nat := 0xb5b5
def a109 : Nat := 0xb6b6
def a110 : Nat := 0xb7b7
def a111 : Nat := 0xb8b8
def a112 : Nat := 0xb9b9
def a113 : Nat := 0xbcbc
def a114 : Nat := 0xbdbd
def a115 : Nat := 0xbebe
def a116 : Nat := 0xbfbf
def a117 : Nat := 0xc0c0
def a118 : Nat := 0xc1c1
def a119 : Nat := 0xc2c2
def a120 : Nat := 0xc3c3
def a121 : Nat := 0xc6c6
def a122 : Nat := 0xc7c7
def a123 : Nat := 0xc8c8
def a124 : Nat := 0xcaca
def a125 : Nat := 0xcbcb
def a126 : Nat := 0xcfcf
def a127 : Nat := 0xd0d0
def a128 : Nat := 0xd6d6
def a129 : Nat := 0xd7d7
def a130 : Nat := 0xd8d8
def a131 : Nat := 0xd9d9
def a132 : Nat := 0xdbdb
def a133 : Nat := 0xdede
def a134 : Nat := 0xdfdf
def a135 : Nat := 0xe0e0
def a136 : Nat := 0xe1e1
def a137 : Nat := 0xe3e3
def a138 : Nat := 0xe6e6
def a139 : Nat := 0xe7e7
def a140 : Nat := 0xe9e9
def a141 : Nat := 0xebeb
def a142 : Nat := 0xefef
def a143 : Nat := 0xf0f0
def a144 : Nat := 0xf5f5
def a145 : Nat := 0xf6f6
def a146 : Nat := 0xf7f7
def a147 : Nat := 0xf8f8
def a148 : Nat := 0xfbfb
def a149 : Nat := 0xfdfd
def a150 : Nat := 0xfefe
def a151 : Nat := 0xff00
def a152 : Nat := 0xffff
def a153 : Nat := 0xff0000
def a154 : Nat := 0xff00ff
def a155 : Nat := 0xffff00
def a156 : Nat := 0xffffff
def a157 : Nat := 0xff000000
def a158 : Nat := 0xff0000ff
def a159 : Nat := 0xff00ff00
def a160 : Nat := 0xff00ffff
def a161 : Nat := 0xffff0000
def a162 : Nat := 0xffff00ff
def a163 : Nat := 0xffffff00
def a164 : Nat := 0xffffffff
def a165 : Nat := 0xff00000000
def a166 : Nat := 0xff000000ff
def a167 : Nat := 0xff0000ff00
def a168 : Nat := 0xff0000ffff
def a169 : Nat := 0xff00ff0000
def a170 : Nat := 0xff00ff00ff
def a171 : Nat := 0xff00ffff00
def a172 : Nat := 0xff00ffffff
def a173 : Nat := 0xffff000000
def a174 : Nat := 0xffff0000ff
def a175 : Nat := 0xffff00ff00
def a176 : Nat := 0xffff00ffff
def a177 : Nat := 0xffffff0000
def a178 : Nat := 0xffffff00ff
def a179 : Nat := 0xffffffff00
def a180 : Nat := 0xffffffffff
def a181 : Nat := 0xff0000000000
def a182 : Nat := 0xff00000000ff
def a183 : Nat := 0xff000000ff00
def a184 : Nat := 0xff000000ffff
def a185 : Nat := 0xff0000ff0000
def a186 : Nat := 0xff0000ffff00
def a187 : Nat := 0xff0000ffffff
def a188 : Nat := 0xff00ff00ff00
def a189 : Nat := 0xff00ff00ffff
def a190 : Nat := 0xff00ffff0000
def a191 : Nat := 0xff00ffffff00
def a192 : Nat := 0xffff00000000
def a193 : Nat := 0xffff0000ff00
def a194 : Nat := 0xffff0000ffff
def a195 : Nat := 0xffff00ff0000
def a196 : Nat := 0xffff00ffffff
def a197 : Nat := 0xffffff00ff00
def a198 : Nat := 0xffffff00ffff
def a199 : Nat := 0xffffffff0000
def a200 : Nat := 0xffffffffff00
def a201 : Nat := 0xffffffffffff
def a202 : Nat := 0xff000000000000
def a203 : Nat := 0xff0000000000ff
def a204 : Nat := 0xff00000000ffff
def a205 : Nat := 0xff000000ff0000
def a206 : Nat := 0xff000000ff00ff
def a207 : Nat := 0xff0000ffff0000
def a208 : Nat := 0xff0000ffff00ff
def a209 : Nat := 0xff00ff00000000
def a210 : Nat := 0xff00ff000000ff
def a211 : Nat := 0xff00ff0000ffff
def a212 : Nat := 0xff00ff00ff0000
def a213 : Nat := 0xff00ff00ff00ff
def a214 : Nat := 0xff00ffffff0000
def a215 : Nat := 0xff00ffffff00ff
def a216 : Nat := 0xff00ffffffff00
def a217 : Nat := 0xff00ffffffffff
def a218 : Nat := 0xffff0000000000
def a219 : Nat := 0xffff00000000ff
def a220 : Nat := 0xffff000000ff00
def a221 : Nat := 0xffff0000ff0000
def a222 : Nat := 0xffff0000ff00ff
def a223 : Nat := 0xffff0000ffff00
def a224 : Nat := 0xffff0000ffffff
def a225 : Nat := 0xffff00ff000000
def a226 : Nat := 0xffff00ffffff00
def a227 : Nat := 0xffff00ffffffff
def a228 : Nat := 0xffffff00000000
def a229 : Nat := 0xffffff00ff0000
def a230 : Nat := 0xffffff00ff00ff
def a231 : Nat := 0xffffff00ffff00
def a232 : Nat := 0xffffff00ffffff
def a233 : Nat := 0xffffffffff00ff
def a234 : Nat := 0xffffffffffff00
def a235 : Nat := 0xffffffffffffff
def a236 : Nat := 0x101010101010100
def a237 : Nat := 0x101010101010101
def a238 : Nat := 0x202020202020200
def a239 : Nat := 0x202020202020202
def a240 : Nat := 0x404040404040400
def a241 : Nat := 0x404040404040404
def a242 : Nat := 0x4040404040404ff
def a243 : Nat := 0x707070707070700
def a244 : Nat := 0x707070707070707
def a245 : Nat := 0x808080808080800
def a246 : Nat := 0x808080808080808
def a247 : Nat := 0x8080808080808ff
def a248 : Nat := 0x909090909090900
def a249 : Nat := 0x909090909090909
def a250 : Nat := 0xa0a0a0a0a0a0a00
def a251 : Nat := 0xa0a0a0a0a0a0a0a
def a252 : Nat := 0xa0a0a0a0a0a0aff
def a253 : Nat := 0xb0b0b0b0b0b0b00
def a254 : Nat := 0xb0b0b0b0b0b0b0b
def a255 : Nat := 0xf0f0f0f0f0f0f00
def a256 : Nat := 0xf0f0f0f0f0f0f0f
def a257 : Nat := 0x1010101010101000
def a258 : Nat := 0x1010101010101010
def a259 : Nat := 0x10101010101010ff
def a260 : Nat := 0x1212121212121200
def a261 : Nat := 0x1212121212121212
def a262 : Nat := 0x1414141414141400
def a263 : Nat := 0x1414141414141414
def a264 : Nat := 0x14141414141414ff
def a265 : Nat := 0x1818181818181800
def a266 : Nat := 0x1818181818181818
def a267 : Nat := 0x18181818181818ff
def a268 : Nat := 0x1919191919191900
def a269 : Nat := 0x1919191919191919
def a270 : Nat := 0x1c1c1c1c1c1c1c00
def a271 : Nat := 0x1c1c1c1c1c1c1c1c
def a272 : Nat := 0x1c1c1c1c1c1c1cff
def a273 : Nat := 0x1d1d1d1d1d1d1d00
def a274 : Nat := 0x1d1d1d1d1d1d1d1d
def a275 : Nat := 0x1d1d1d1d1d1d1dff
def a276 : Nat := 0x1f1f1f1f1f1f1f00
def a277 : Nat := 0x1f1f1f1f1f1f1f1f
def a278 : Nat := 0x2020202020202000
def a279 : Nat := 0x2020202020202020
def a280 : Nat := 0x20202020202020ff
def a281 : Nat := 0x2121212121212100
def a282 : Nat := 0x2121212121212121
def a283 : Nat := 0x2222222222222200
def a284 : Nat := 0x2222222222222222
def a285 : Nat := 0x2424242424242400
def a286 : Nat := 0x2424242424242424
def a287 : Nat := 0x24242424242424ff
def a288 : Nat := 0x2727272727272700
def a289 : Nat := 0x2727272727272727
def a290 : Nat := 0x2828282828282800
def a291 : Nat := 0x2828282828282828
def a292 : Nat := 0x28282828282828ff
def a293 : Nat := 0x2929292929292900
def a294 : Nat := 0x2929292929292929
def a295 : Nat := 0x2f2f2f2f2f2f2f00
def a296 : Nat := 0x2f2f2f2f2f2f2f2f
def a297 : Nat := 0x3030303030303000
def a298 : Nat := 0x3030303030303030
def a299 : Nat := 0x30303030303030ff
def a300 : Nat := 0x3434343434343400
def a301 : Nat := 0x3434343434343434
def a302 : Nat := 0x34343434343434ff
def a303 : Nat := 0x3535353535353500
def a304 : Nat := 0x3535353535353535
def a305 : Nat := 0x35353535353535ff
def a306 : Nat := 0x3636363636363600
def a307 : Nat := 0x3636363636363636
def a308 : Nat := 0x3737373737373737
def a309 : Nat := 0x37373737373737ff
def a310 : Nat := 0x3838383838383800
def a311 : Nat := 0x3838383838383838
def a312 : Nat := 0x3c3c3c3c3c3c3c00
def a313 : Nat := 0x3c3c3c3c3c3c3c3c
def a314 : Nat := 0x3c3c3c3c3c3c3cff
def a315 : Nat := 0x3d3d3d3d3d3d3d00
def a316 : Nat := 0x3d3d3d3d3d3d3d3d
def a317 : Nat := 0x3d3d3d3d3d3d3dff
def a318 : Nat := 0x3e3e3e3e3e3e3e00
def a319 : Nat := 0x3e3e3e3e3e3e3e3e
def a320 : Nat := 0x3e3e3e3e3e3e3eff
def a321 : Nat := 0x3f3f3f3f3f3f3f00
def a322 : Nat := 0x3f3f3f3f3f3f3f3f
def a323 : Nat := 0x3f3f3f3f3f3f3fff
def a324 : Nat := 0x4040404040404000
def a325 : Nat := 0x4040404040404040
def a326 : Nat := 0x40404040404040ff
def a327 : Nat := 0x4141414141414100
def a328 : Nat := 0x4141414141414141
def a329 : Nat := 0x4242424242424200
def a330 : Nat := 0x4242424242424242
def a331 : Nat := 0x42424242424242ff
def a332 : Nat := 0x4343434343434300
def a333 : Nat := 0x4343434343434343
def a334 : Nat := 0x4444444444444444
def a335 : Nat := 0x44444444444444ff
def a336 : Nat := 0x4747474747474700
def a337 : Nat := 0x4747474747474747
def a338 : Nat := 0x4848484848484800
def a339 : Nat := 0x4848484848484848
def a340 : Nat := 0x48484848484848ff
def a341 : Nat := 0x4a4a4a4a4a4a4a00
def a342 : Nat := 0x4a4a4a4a4a4a4a4a
def a343 : Nat := 0x4a4a4a4a4a4a4aff
def a344 : Nat := 0x4b4b4b4b4b4b4b00
def a345 : Nat := 0x4b4b4b4b4b4b4b4b
def a346 : Nat := 0x4f4f4f4f4f4f4f00
def a347 : Nat := 0x4f4f4f4f4f4f4f4f
def a348 : Nat := 0x5050505050505000
def a349 : Nat := 0x5050505050505050
def a350 : Nat := 0x50505050505050ff
def a351 : Nat := 0x5454545454545400
def a352 : Nat := 0x5454545454545454
def a353 : Nat := 0x54545454545454ff
def a354 : Nat := 0x5656565656565600
def a355 : Nat := 0x5656565656565656
def a356 : Nat := 0x5757575757575700
def a357 : Nat := 0x5757575757575757
def a358 : Nat := 0x5858585858585800
def a359 : Nat := 0x5858585858585858
def a360 : Nat := 0x5a5a5a5a5a5a5a00
def a361 : Nat := 0x5a5a5a5a5a5a5a5a
def a362 : Nat := 0x5b5b5b5b5b5b5b00
def a363 : Nat := 0x5b5b5b5b5b5b5b5b
def a364 : Nat := 0x5e5e5e5e5e5e5e00
def a365 : Nat := 0x5e5e5e5e5e5e5e5e
def a366 : Nat := 0x5e5e5e5e5e5e5eff
def a367 : Nat := 0x5f5f5f5f5f5f5f00
def a368 : Nat := 0x5f5f5f5f5f5f5f5f
def a369 : Nat := 0x5f5f5f5f5f5f5fff
def a370 : Nat := 0x6060606060606000
def a371 : Nat := 0x6060606060606060
def a372 : Nat := 0x60606060606060ff
def a373 : Nat := 0x6161616161616100
def a374 : Nat := 0x6161616161616161
def a375 : Nat := 0x6262626262626200
def a376 : Nat := 0x6262626262626262
def a377 : Nat := 0x6363636363636300
def a378 : Nat := 0x6363636363636363
def a379 : Nat := 0x6666666666666600
def a380 : Nat := 0x6666666666666666
def a381 : Nat := 0x6767676767676700
def a382 : Nat := 0x6767676767676767
def a383 : Nat := 0x6b6b6b6b6b6b6b00
def a384 : Nat := 0x6b6b6b6b6b6b6b6b
def a385 : Nat := 0x6f6f6f6f6f6f6f00
def a386 : Nat := 0x6f6f6f6f6f6f6f6f
def a387 : Nat := 0x6f6f6f6f6f6f6fff
def a388 : Nat := 0x7070707070707000
def a389 : Nat := 0x7070707070707070
def a390 : Nat := 0x70707070707070ff
def a391 : Nat := 0x7474747474747400
def a392 : Nat := 0x7474747474747474
def a393 : Nat := 0x74747474747474ff
def a394 : Nat := 0x7777777777777700
def a395 : Nat := 0x7777777777777777
def a396 : Nat := 0x77777777777777ff
def a397 : Nat := 0x7878787878787800
def a398 : Nat := 0x7878787878787878
def a399 : Nat := 0x78787878787878ff
def a400 : Nat := 0x7979797979797900
def a401 : Nat := 0x7979797979797979
def a402 : Nat := 0x7b7b7b7b7b7b7b00
def a403 : Nat := 0x7b7b7b7b7b7b7b7b
def a404 : Nat := 0x7d7d7d7d7d7d7d00
def a405 : Nat := 0x7d7d7d7d7d7d7d7d
def a406 : Nat := 0x7d7d7d7d7d7d7dff
def a407 : Nat := 0x7e7e7e7e7e7e7e00
def a408 : Nat := 0x7e7e7e7e7e7e7e7e
def a409 : Nat := 0x7f7f7f7f7f7f7f00
def a410 : Nat := 0x7f7f7f7f7f7f7f7f
def a411 : Nat := 0x7f7f7f7f7f7f7fff
def a412 : Nat := 0x8080808080808000
def a413 : Nat := 0x8080808080808080
def a414 : Nat := 0x80808080808080ff
def a415 : Nat := 0x8181818181818100
def a416 : Nat := 0x8181818181818181
def a417 : Nat := 0x81818181818181ff
def a418 : Nat := 0x8282828282828200
def a419 : Nat := 0x8282828282828282
def a420 : Nat := 0x82828282828282ff
def a421 : Nat := 0x8383838383838300
def a422 : Nat := 0x8383838383838383
def a423 : Nat := 0x8484848484848484
def a424 : Nat := 0x84848484848484ff
def a425 : Nat := 0x8585858585858585
def a426 : Nat := 0x85858585858585ff
def a427 : Nat := 0x8686868686868686
def a428 : Nat := 0x86868686868686ff
def a429 : Nat := 0x8787878787878700
def a430 : Nat := 0x8787878787878787
def a431 : Nat := 0x87878787878787ff
def a432 : Nat := 0x8888888888888800
def a433 : Nat := 0x8888888888888888
def a434 : Nat := 0x88888888888888ff
def a435 : Nat := 0x8989898989898900
def a436 : Nat := 0x8989898989898989
def a437 : Nat := 0x89898989898989ff
def a438 : Nat := 0x8a8a8a8a8a8a8a00
def a439 : Nat := 0x8a8a8a8a8a8a8a8a
def a440 : Nat := 0x8b8b8b8b8b8b8b00
def a441 : Nat := 0x8b8b8b8b8b8b8b8b
def a442 : Nat := 0x8f8f8f8f8f8f8f00
def a443 : Nat := 0x8f8f8f8f8f8f8f8f
def a444 : Nat := 0x8f8f8f8f8f8f8fff
def a445 : Nat := 0x9090909090909000
def a446 : Nat := 0x9090909090909090
def a447 : Nat := 0x90909090909090ff
def a448 : Nat := 0x9494949494949494
def a449 : Nat := 0x94949494949494ff
def a450 : Nat := 0x9595959595959595
def a451 : Nat := 0x95959595959595ff
def a452 : Nat := 0x9696969696969696
def a453 : Nat := 0x96969696969696ff
def a454 : Nat := 0x9797979797979797
def a455 : Nat := 0x97979797979797ff
def a456 : Nat := 0x9898989898989800
def a457 : Nat := 0x9898989898989898
def a458 : Nat := 0x98989898989898ff
def a459 : Nat := 0x9999999999999900
def a460 : Nat := 0x9999999999999999
def a461 : Nat := 0x99999999999999ff
def a462 : Nat := 0x9c9c9c9c9c9c9c9c
def a463 : Nat := 0x9c9c9c9c9c9c9cff
def a464 : Nat := 0x9d9d9d9d9d9d9d9d
def a465 : Nat := 0x9d9d9d9d9d9d9dff
def a466 : Nat := 0x9e9e9e9e9e9e9e9e
def a467 : Nat := 0x9e9e9e9e9e9e9eff
def a468 : Nat := 0x9f9f9f9f9f9f9f00
def a469 : Nat := 0x9f9f9f9f9f9f9f9f
def a470 : Nat := 0x9f9f9f9f9f9f9fff
def a471 : Nat := 0xa0a0a0a0a0a0a000
def a472 : Nat := 0xa0a0a0a0a0a0a0a0
def a473 : Nat := 0xa0a0a0a0a0a0a0ff
def a474 : Nat := 0xa1a1a1a1a1a1a100
def a475 : Nat := 0xa1a1a1a1a1a1a1a1
def a476 : Nat := 0xa1a1a1a1a1a1a1ff
def a477 : Nat := 0xa4a4a4a4a4a4a4a4
def a478 : Nat := 0xa4a4a4a4a4a4a4ff
def a479 : Nat := 0xa5a5a5a5a5a5a5a5
def a480 : Nat := 0xa5a5a5a5a5a5a5ff
def a481 : Nat := 0xa6a6a6a6a6a6a6a6
def a482 : Nat := 0xa6a6a6a6a6a6a6ff
def a483 : Nat := 0xa7a7a7a7a7a7a700
def a484 : Nat := 0xa7a7a7a7a7a7a7a7
def a485 : Nat := 0xa7a7a7a7a7a7a7ff
def a486 : Nat := 0xa8a8a8a8a8a8a8a8
def a487 : Nat := 0xa8a8a8a8a8a8a8ff
def a488 : Nat := 0xa9a9a9a9a9a9a900
def a489 : Nat := 0xa9a9a9a9a9a9a9a9
def a490 : Nat := 0xa9a9a9a9a9a9a9ff
def a491 : Nat := 0xafafafafafafaf00
def a492 : Nat := 0xafafafafafafafaf
def a493 : Nat := 0xafafafafafafafff
def a494 : Nat := 0xb0b0b0b0b0b0b0b0
def a495 : Nat := 0xb0b0b0b0b0b0b0ff
def a496 : Nat := 0xb4b4b4b4b4b4b4b4
def a497 : Nat := 0xb4b4b4b4b4b4b4ff
def a498 : Nat := 0xb5b5b5b5b5b5b500
def a499 : Nat := 0xb5b5b5b5b5b5b5b5
def a500 : Nat := 0xb5b5b5b5b5b5b5ff
def a501 : Nat := 0xb6b6b6b6b6b6b6b6
def a502 : Nat := 0xb6b6b6b6b6b6b6ff
def a503 : Nat := 0xb7b7b7b7b7b7b7b7
def a504 : Nat := 0xb7b7b7b7b7b7b7ff
def a505 : Nat := 0xb8b8b8b8b8b8b800
def a506 : Nat := 0xb8b8b8b8b8b8b8b8
def a507 : Nat := 0xb8b8b8b8b8b8b8ff
def a508 : Nat := 0xb9b9b9b9b9b9b900
def a509 : Nat := 0xb9b9b9b9b9b9b9b9
def a510 : Nat := 0xb9b9b9b9b9b9b9ff
def a511 : Nat := 0xbcbcbcbcbcbcbcbc
def a512 : Nat := 0xbcbcbcbcbcbcbcff
def a513 : Nat := 0xbdbdbdbdbdbdbd00
def a514 : Nat := 0xbdbdbdbdbdbdbdbd
def a515 : Nat := 0xbdbdbdbdbdbdbdff
def a516 : Nat := 0xbebebebebebebebe
def a517 : Nat := 0xbebebebebebebeff
def a518 : Nat := 0xbfbfbfbfbfbfbf00
def a519 : Nat := 0xbfbfbfbfbfbfbfbf
def a520 : Nat := 0xbfbfbfbfbfbfbfff
def a521 : Nat := 0xc0c0c0c0c0c0c000
def a522 : Nat := 0xc0c0c0c0c0c0c0c0
def a523 : Nat := 0xc0c0c0c0c0c0c0ff
def a524 : Nat := 0xc1c1c1c1c1c1c100
def a525 : Nat := 0xc1c1c1c1c1c1c1c1
def a526 : Nat := 0xc2c2c2c2c2c2c200
def a527 : Nat := 0xc2c2c2c2c2c2c2c2
def a528 : Nat := 0xc2c2c2c2c2c2c2ff
def a529 : Nat := 0xc3c3c3c3c3c3c300
def a530 : Nat := 0xc3c3c3c3c3c3c3c3
def a531 : Nat := 0xc3c3c3c3c3c3c3ff
def a532 : Nat := 0xc6c6c6c6c6c6c6c6
def a533 : Nat := 0xc6c6c6c6c6c6c6ff
def a534 : Nat := 0xc7c7c7c7c7c7c700
def a535 : Nat := 0xc7c7c7c7c7c7c7c7
def a536 : Nat := 0xc7c7c7c7c7c7c7ff
def a537 : Nat := 0xc8c8c8c8c8c8c800
def a538 : Nat := 0xc8c8c8c8c8c8c8c8
def a539 : Nat := 0xcacacacacacaca00
def a540 : Nat := 0xcacacacacacacaca
def a541 : Nat := 0xcbcbcbcbcbcbcb00
def a542 : Nat := 0xcbcbcbcbcbcbcbcb
def a543 : Nat := 0xcbcbcbcbcbcbcbff
def a544 : Nat := 0xcfcfcfcfcfcfcf00
def a545 : Nat := 0xcfcfcfcfcfcfcfcf
def a546 : Nat := 0xcfcfcfcfcfcfcfff
def a547 : Nat := 0xd0d0d0d0d0d0d0d0
def a548 : Nat := 0xd0d0d0d0d0d0d0ff
def a549 : Nat := 0xd6d6d6d6d6d6d6d6
def a550 : Nat := 0xd6d6d6d6d6d6d6ff
def a551 : Nat := 0xd7d7d7d7d7d7d7d7
def a552 : Nat := 0xd7d7d7d7d7d7d7ff
def a553 : Nat := 0xd8d8d8d8d8d8d8d8
def a554 : Nat := 0xd8d8d8d8d8d8d8ff
def a555 : Nat := 0xd9d9d9d9d9d9d9d9
def a556 : Nat := 0xd9d9d9d9d9d9d9ff
def a557 : Nat := 0xdbdbdbdbdbdbdb00
def a558 : Nat := 0xdbdbdbdbdbdbdbdb
def a559 : Nat := 0xdbdbdbdbdbdbdbff
def a560 : Nat := 0xdededededededede
def a561 : Nat := 0xdededededededeff
def a562 : Nat := 0xdfdfdfdfdfdfdf00
def a563 : Nat := 0xdfdfdfdfdfdfdfdf
def a564 : Nat := 0xdfdfdfdfdfdfdfff
def a565 : Nat := 0xe0e0e0e0e0e0e0e0
def a566 : Nat := 0xe0e0e0e0e0e0e0ff
def a567 : Nat := 0xe1e1e1e1e1e1e100
def a568 : Nat := 0xe1e1e1e1e1e1e1e1
def a569 : Nat := 0xe3e3e3e3e3e3e300
def a570 : Nat := 0xe3e3e3e3e3e3e3e3
def a571 : Nat := 0xe3e3e3e3e3e3e3ff
def a572 : Nat := 0xe6e6e6e6e6e6e6e6
def a573 : Nat := 0xe6e6e6e6e6e6e6ff
def a574 : Nat := 0xe7e7e7e7e7e7e700
def a575 : Nat := 0xe7e7e7e7e7e7e7e7
def a576 : Nat := 0xe7e7e7e7e7e7e7ff
def a577 : Nat := 0xe9e9e9e9e9e9e9e9
def a578 : Nat := 0xe9e9e9e9e9e9e9ff
def a579 : Nat := 0xebebebebebebeb00
def a580 : Nat := 0xebebebebebebebeb
def a581 : Nat := 0xebebebebebebebff
def a582 : Nat := 0xefefefefefefef00
def a583 : Nat := 0xefefefefefefefef
def a584 : Nat := 0xefefefefefefefff
def a585 : Nat := 0xf0f0f0f0f0f0f0f0
def a586 : Nat := 0xf0f0f0f0f0f0f0ff
def a587 : Nat := 0xf5f5f5f5f5f5f500
def a588 : Nat := 0xf5f5f5f5f5f5f5f5
def a589 : Nat := 0xf6f6f6f6f6f6f6f6
def a590 : Nat := 0xf6f6f6f6f6f6f6ff
def a591 : Nat := 0xf7f7f7f7f7f7f700
def a592 : Nat := 0xf7f7f7f7f7f7f7f7
def a593 : Nat := 0xf7f7f7f7f7f7f7ff
def a594 : Nat := 0xf8f8f8f8f8f8f8f8
def a595 : Nat := 0xf8f8f8f8f8f8f8ff
def a596 : Nat := 0xfbfbfbfbfbfbfb00
def a597 : Nat := 0xfbfbfbfbfbfbfbfb
def a598 : Nat := 0xfbfbfbfbfbfbfbff
def a599 : Nat := 0xfdfdfdfdfdfdfdfd
def a600 : Nat := 0xfdfdfdfdfdfdfdff
def a601 : Nat := 0xfefefefefefefefe
def a602 : Nat := 0xfefefefefefefeff
def a603 : Nat := 0xff00000000000000
def a604 : Nat := 0xff000000000000ff
def a605 : Nat := 0xff0000000000ff00
def a606 : Nat := 0xff000000ff000000
def a607 : Nat := 0xff000000ff0000ff
def a608 : Nat := 0xff000000ff00ff00
def a609 : Nat := 0xff000000ff00ffff
def a610 : Nat := 0xff000000ffff00ff
def a611 : Nat := 0xff000000ffffff00
def a612 : Nat := 0xff0000ff00000000
def a613 : Nat := 0xff0000ff000000ff
def a614 : Nat := 0xff0000ff00ff0000
def a615 : Nat := 0xff0000ffff000000
def a616 : Nat := 0xff0000ffff0000ff
def a617 : Nat := 0xff0000ffff00ff00
def a618 : Nat := 0xff0000ffff00ffff
def a619 : Nat := 0xff0000ffffff0000
def a620 : Nat := 0xff0000ffffff00ff
def a621 : Nat := 0xff0000ffffffff00
def a622 : Nat := 0xff0000ffffffffff
def a623 : Nat := 0xff00ff0000000000
def a624 : Nat := 0xff00ff00000000ff
def a625 : Nat := 0xff00ff000000ff00
def a626 : Nat := 0xff00ff000000ffff
def a627 : Nat := 0xff00ff0000ff0000
def a628 : Nat := 0xff00ff00ff00ff00
def a629 : Nat := 0xff00ff00ff00ffff
def a630 : Nat := 0xff00ff00ffff0000
def a631 : Nat := 0xff00ff00ffffff00
def a632 : Nat := 0xff00ff00ffffffff
def a633 : Nat := 0xff00ffff00000000
def a634 : Nat := 0xff00ffff0000ffff
def a635 : Nat := 0xff00ffffff00ff00
def a636 : Nat := 0xff00ffffff00ffff
def a637 : Nat := 0xff00ffffffff0000
def a638 : Nat := 0xff00ffffffffff00
def a639 : Nat := 0xff00ffffffffffff
def a640 : Nat := 0xffff000000000000
def a641 : Nat := 0xffff0000000000ff
def a642 : Nat := 0xffff00000000ff00
def a643 : Nat := 0xffff00000000ffff
def a644 : Nat := 0xffff000000ff0000
def a645 : Nat := 0xffff000000ff00ff
def a646 : Nat := 0xffff0000ff000000
def a647 : Nat := 0xffff0000ff00ff00
def a648 : Nat := 0xffff0000ff00ffff
def a649 : Nat := 0xffff0000ffff0000
def a650 : Nat := 0xffff0000ffff00ff
def a651 : Nat := 0xffff00ff00000000
def a652 : Nat := 0xffff00ff00ff0000
def a653 : Nat := 0xffff00ff00ff00ff
def a654 : Nat := 0xffff00ffff000000
def a655 : Nat := 0xffff00ffff00ffff
def a656 : Nat := 0xffff00ffffff0000
def a657 : Nat := 0xffff00ffffff00ff
def a658 : Nat := 0xffff00ffffffffff
def a659 : Nat := 0xffffff0000000000
def a660 : Nat := 0xffffff00000000ff
def a661 : Nat := 0xffffff000000ff00
def a662 : Nat := 0xffffff000000ffff
def a663 : Nat := 0xffffff0000ff0000
def a664 : Nat := 0xffffff0000ff00ff
def a665 : Nat := 0xffffff0000ffff00
def a666 : Nat := 0xffffff0000ffffff
def a667 : Nat := 0xffffff00ff000000
def a668 : Nat := 0xffffff00ff0000ff
def a669 : Nat := 0xffffff00ff00ff00
def a670 : Nat := 0xffffff00ff00ffff
def a671 : Nat := 0xffffff00ffff0000
def a672 : Nat := 0xffffff00ffff00ff
def a673 : Nat := 0xffffff00ffffff00
def a674 : Nat := 0xffffff00ffffffff
def a675 : Nat := 0xffffffff00000000
def a676 : Nat := 0xffffffff000000ff
def a677 : Nat := 0xffffffff0000ff00
def a678 : Nat := 0xffffffff0000ffff
def a679 : Nat := 0xffffffff00ff0000
def a680 : Nat := 0xffffffff00ff00ff
def a681 : Nat := 0xffffffff00ffff00
def a682 : Nat := 0xffffffff00ffffff
def a683 : Nat := 0xffffffffff000000
def a684 : Nat := 0xffffffffff0000ff
def a685 : Nat := 0xffffffffff00ff00
def a686 : Nat := 0xffffffffff00ffff
def a687 : Nat := 0xffffffffffff0000
def a688 : Nat := 0xffffffffffff00ff
def a689 : Nat := 0xffffffffffffff00
def a690 : Nat := 0xffffffffffffffff
def joinWords (a b c d e : Nat) := a ||| ((b ||| ((c ||| ((d ||| (e <<< 64)) <<< 64)) <<< 64)) <<< 64)
def w0 := joinWords a151 0x0 0x0 0x0 0x0
def w1 := joinWords a165 0x0 0x0 0x0 0x0
def w2 := joinWords a181 0x0 0x0 0x0 0x0
def w3 := joinWords 0x0 a153 0x0 0x0 0x0
def w4 := joinWords 0x0 a179 0x0 0x0 0x0
def w5 := joinWords a203 a205 0x0 0x0 0x0
def w6 := joinWords a185 a183 a236 a237 0x101
def w7 := joinWords a165 0x0 a238 a239 0x202
def w8 := joinWords a165 0xff a238 a239 0x202
def w9 := joinWords 0x0 a603 a238 a239 0x202
def w10 := joinWords a165 a603 a238 a239 0x202
def w11 := joinWords 0x0 0x0 a240 a241 0x404
def w12 := joinWords 0x0 a165 a240 a241 0x404
def w13 := joinWords 0x0 0x0 a242 a241 0x404
def w14 := joinWords 0x0 a165 a242 a241 0x404
def w15 := joinWords a688 a235 a242 a241 0x404
def w16 := joinWords a688 a658 a242 a241 0x404
def w17 := joinWords a686 a690 a242 a241 0x404
def w18 := joinWords a152 0x0 a243 a244 0x707
def w19 := joinWords a187 a183 a243 a244 0x707
def w20 := joinWords 0x0 0x0 a245 a246 0x808
def w21 := joinWords a153 0x0 a245 a246 0x808
def w22 := joinWords a161 0x0 a245 a246 0x808
def w23 := joinWords a165 0x0 a245 a246 0x808
def w24 := joinWords a169 0x0 a245 a246 0x808
def w25 := joinWords a173 0x0 a245 a246 0x808
def w26 := joinWords a177 0x0 a245 a246 0x808
def w27 := joinWords a195 0x0 a245 a246 0x808
def w28 := joinWords a611 0x0 a245 a246 0x808
def w29 := joinWords a671 0x0 a245 a246 0x808
def w30 := joinWords a229 0xff a245 a246 0x808
def w31 := joinWords a687 0xff a245 a246 0x808
def w32 := joinWords a153 a155 a245 a246 0x808
def w33 := joinWords a159 a157 a245 a246 0x808
def w34 := joinWords a163 a157 a245 a246 0x808
def w35 := joinWords a179 a157 a245 a246 0x808
def w36 := joinWords a621 a157 a245 a246 0x808
def w37 := joinWords a203 a205 a245 a246 0x808
def w38 := joinWords a670 a208 a245 a246 0x808
def w39 := joinWords a660 a217 a245 a246 0x808
def w40 := joinWords a664 a224 a245 a246 0x808
def w41 := joinWords a674 a227 a245 a246 0x808
def w42 := joinWords a222 a234 a245 a246 0x808
def w43 := joinWords a674 a234 a245 a246 0x808
def w44 := joinWords a664 a235 a245 a246 0x808
def w45 := joinWords a676 a645 a245 a246 0x808
def w46 := joinWords a210 a658 a245 a246 0x808
def w47 := joinWords a655 a658 a245 a246 0x808
def w48 := joinWords a676 a658 a245 a246 0x808
def w49 := joinWords a686 a658 a245 a246 0x808
def w50 := joinWords a680 a666 a245 a246 0x808
def w51 := joinWords a230 a690 a245 a246 0x808
def w52 := joinWords a680 a690 a245 a246 0x808
def w53 := joinWords a660 a213 a247 a246 0x808
def w54 := joinWords a688 a213 a247 a246 0x808
def w55 := joinWords a670 a215 a247 a246 0x808
def w56 := joinWords a690 a215 a247 a246 0x808
def w57 := joinWords a203 a216 a247 a246 0x808
def w58 := joinWords a660 a217 a247 a246 0x808
def w59 := joinWords a664 a232 a247 a246 0x808
def w60 := joinWords a222 a234 a247 a246 0x808
def w61 := joinWords a664 a235 a247 a246 0x808
def w62 := joinWords a688 a235 a247 a246 0x808
def w63 := joinWords a676 a653 a247 a246 0x808
def w64 := joinWords a688 a653 a247 a246 0x808
def w65 := joinWords a210 a658 a247 a246 0x808
def w66 := joinWords a215 a658 a247 a246 0x808
def w67 := joinWords a676 a658 a247 a246 0x808
def w68 := joinWords a688 a658 a247 a246 0x808
def w69 := joinWords a210 a664 a247 a246 0x808
def w70 := joinWords a222 a665 a247 a246 0x808
def w71 := joinWords a664 a666 a247 a246 0x808
def w72 := joinWords a680 a666 a247 a246 0x808
def w73 := joinWords a648 a671 a247 a246 0x808
def w74 := joinWords a655 a672 a247 a246 0x808
def w75 := joinWords a670 a672 a247 a246 0x808
def w76 := joinWords a686 a672 a247 a246 0x808
def w77 := joinWords a674 a673 a247 a246 0x808
def w78 := joinWords a674 a674 a247 a246 0x808
def w79 := joinWords a203 a679 a247 a246 0x808
def w80 := joinWords a660 a680 a247 a246 0x808
def w81 := joinWords a676 a680 a247 a246 0x808
def w82 := joinWords a688 a680 a247 a246 0x808
def w83 := joinWords a648 a687 a247 a246 0x808
def w84 := joinWords a658 a687 a247 a246 0x808
def w85 := joinWords a670 a687 a247 a246 0x808
def w86 := joinWords a655 a688 a247 a246 0x808
def w87 := joinWords a670 a688 a247 a246 0x808
def w88 := joinWords a686 a688 a247 a246 0x808
def w89 := joinWords a690 a688 a247 a246 0x808
def w90 := joinWords a648 a689 a247 a246 0x808
def w91 := joinWords a674 a689 a247 a246 0x808
def w92 := joinWords a210 a690 a247 a246 0x808
def w93 := joinWords a655 a690 a247 a246 0x808
def w94 := joinWords a674 a690 a247 a246 0x808
def w95 := joinWords a676 a690 a247 a246 0x808
def w96 := joinWords a680 a690 a247 a246 0x808
def w97 := joinWords a686 a690 a247 a246 0x808
def w98 := joinWords a154 0x0 a248 a249 0x909
def w99 := joinWords a164 0x0 a248 a249 0x909
def w100 := joinWords a222 0x0 a248 a249 0x909
def w101 := joinWords a674 0x0 a248 a249 0x909
def w102 := joinWords a154 a155 a248 a249 0x909
def w103 := joinWords a222 a155 a248 a249 0x909
def w104 := joinWords a164 a163 a248 a249 0x909
def w105 := joinWords a166 0x0 a250 a251 0xa0a
def w106 := joinWords a210 0xff a250 a251 0xa0a
def w107 := joinWords a177 a603 a250 a251 0xa0a
def w108 := joinWords a177 a604 a250 a251 0xa0a
def w109 := joinWords a686 a684 a252 a251 0xa0a
def w110 := joinWords a655 a690 a252 a251 0xa0a
def w111 := joinWords a686 a690 a252 a251 0xa0a
def w112 := joinWords a170 0x0 a253 a254 0xb0b
def w113 := joinWords a230 0xff a253 a254 0xb0b
def w114 := joinWords a202 a205 a255 a256 0xf0f
def w115 := joinWords a204 a205 a255 a256 0xf0f
def w116 := joinWords a153 0x0 a257 a258 a11
def w117 := joinWords a161 0x0 a257 a258 a11
def w118 := joinWords a173 0x0 a257 a258 a11
def w119 := joinWords a177 0x0 a257 a258 a11
def w120 := joinWords 0x0 a165 a257 a258 a11
def w121 := joinWords 0x0 0x0 a259 a258 a11
def w122 := joinWords a177 a603 a260 a261 a12
def w123 := joinWords 0x0 0x0 a262 a263 a13
def w124 := joinWords 0x0 a165 a262 a263 a13
def w125 := joinWords 0x0 0x0 a264 a263 a13
def w126 := joinWords a161 0x0 a264 a263 a13
def w127 := joinWords a173 0x0 a264 a263 a13
def w128 := joinWords 0x0 a165 a264 a263 a13
def w129 := joinWords 0x0 a175 a264 a263 a13
def w130 := joinWords 0x0 a179 a264 a263 a13
def w131 := joinWords 0x0 a651 a264 a263 a13
def w132 := joinWords 0x0 a675 a264 a263 a13
def w133 := joinWords a153 0x0 a265 a266 a14
def w134 := joinWords a157 0x0 a265 a266 a14
def w135 := joinWords a161 0x0 a265 a266 a14
def w136 := joinWords a165 0x0 a265 a266 a14
def w137 := joinWords a169 0x0 a265 a266 a14
def w138 := joinWords a173 0x0 a265 a266 a14
def w139 := joinWords a177 0x0 a265 a266 a14
def w140 := joinWords a159 a157 a265 a266 a14
def w141 := joinWords a175 a157 a265 a266 a14
def w142 := joinWords a611 a157 a265 a266 a14
def w143 := joinWords a617 a157 a265 a266 a14
def w144 := joinWords a215 a205 a265 a266 a14
def w145 := joinWords a688 a224 a265 a266 a14
def w146 := joinWords a688 a690 a265 a266 a14
def w147 := joinWords a658 a671 a267 a266 a14
def w148 := joinWords a690 a673 a267 a266 a14
def w149 := joinWords a181 a183 a268 a269 a15
def w150 := joinWords a199 a183 a268 a269 a15
def w151 := joinWords a169 a165 a270 a271 a16
def w152 := joinWords a160 a177 a270 a271 a16
def w153 := joinWords a161 0x0 a272 a271 a16
def w154 := joinWords a161 a165 a272 a271 a16
def w155 := joinWords a165 a165 a272 a271 a16
def w156 := joinWords a670 a688 a272 a271 a16
def w157 := joinWords a690 a688 a272 a271 a16
def w158 := joinWords a674 a690 a272 a271 a16
def w159 := joinWords a154 0x0 a273 a274 a17
def w160 := joinWords a154 a171 a273 a274 a17
def w161 := joinWords a154 a218 a275 a274 a17
def w162 := joinWords a201 a183 a276 a277 a18
def w163 := joinWords a217 a205 a276 a277 a18
def w164 := joinWords a235 a223 a276 a277 a18
def w165 := joinWords a218 0x0 a278 a279 a19
def w166 := joinWords a623 0x0 a278 a279 a19
def w167 := joinWords a640 0x0 a278 a279 a19
def w168 := joinWords a659 0x0 a278 a279 a19
def w169 := joinWords 0x0 0xff a278 a279 a19
def w170 := joinWords a181 0xff a278 a279 a19
def w171 := joinWords a202 0xff a278 a279 a19
def w172 := joinWords a218 0xff a278 a279 a19
def w173 := joinWords a603 0xff a278 a279 a19
def w174 := joinWords a623 0xff a278 a279 a19
def w175 := joinWords a640 0xff a278 a279 a19
def w176 := joinWords a659 0xff a278 a279 a19
def w177 := joinWords a669 a157 a278 a279 a19
def w178 := joinWords a647 a158 a278 a279 a19
def w179 := joinWords a688 a658 a278 a279 a19
def w180 := joinWords a674 a670 a280 a279 a19
def w181 := joinWords a690 a670 a280 a279 a19
def w182 := joinWords a663 a184 a281 a282 a20
def w183 := joinWords a623 a604 a283 a284 a21
def w184 := joinWords 0x0 a165 a285 a286 a22
def w185 := joinWords 0x0 0x0 a287 a286 a22
def w186 := joinWords a623 0x0 a287 a286 a22
def w187 := joinWords a603 0xff a287 a286 a22
def w188 := joinWords 0x0 a165 a287 a286 a22
def w189 := joinWords 0x0 a175 a287 a286 a22
def w190 := joinWords a215 a658 a287 a286 a22
def w191 := joinWords a662 0xff a288 a289 a23
def w192 := joinWords a666 a184 a288 a289 a23
def w193 := joinWords a660 a206 a290 a291 a24
def w194 := joinWords a680 a690 a290 a291 a24
def w195 := joinWords a670 a672 a292 a291 a24
def w196 := joinWords a686 a672 a292 a291 a24
def w197 := joinWords a674 a674 a292 a291 a24
def w198 := joinWords a686 a690 a292 a291 a24
def w199 := joinWords a153 a183 a293 a294 a25
def w200 := joinWords 0x0 a205 a295 a296 a26
def w201 := joinWords a662 a206 a295 a296 a26
def w202 := joinWords a666 a224 a295 a296 a26
def w203 := joinWords 0x0 a165 a297 a298 a27
def w204 := joinWords a202 a166 a297 a298 a27
def w205 := joinWords 0x0 0x0 a299 a298 a27
def w206 := joinWords 0x0 a165 a299 a298 a27
def w207 := joinWords 0x0 a177 a299 a298 a27
def w208 := joinWords a196 a639 a299 a298 a27
def w209 := joinWords 0x0 a651 a299 a298 a27
def w210 := joinWords a632 a685 a299 a298 a27
def w211 := joinWords 0x0 0x0 a300 a301 a28
def w212 := joinWords 0x0 a165 a300 a301 a28
def w213 := joinWords a202 a166 a300 a301 a28
def w214 := joinWords a218 a166 a300 a301 a28
def w215 := joinWords a640 a166 a300 a301 a28
def w216 := joinWords 0x0 a171 a300 a301 a28
def w217 := joinWords 0x0 a179 a300 a301 a28
def w218 := joinWords 0x0 0x0 a302 a301 a28
def w219 := joinWords a623 0x0 a302 a301 a28
def w220 := joinWords a659 0x0 a302 a301 a28
def w221 := joinWords a640 0xff a302 a301 a28
def w222 := joinWords 0x0 a165 a302 a301 a28
def w223 := joinWords a659 a166 a302 a301 a28
def w224 := joinWords 0x0 a218 a302 a301 a28
def w225 := joinWords 0x0 a640 a302 a301 a28
def w226 := joinWords a658 a687 a302 a301 a28
def w227 := joinWords a153 a183 a303 a304 a29
def w228 := joinWords a185 a193 a305 a304 a29
def w229 := joinWords a165 0xff a306 a307 a30
def w230 := joinWords a152 a165 a309 a308 a31
def w231 := joinWords a662 a166 a309 a308 a31
def w232 := joinWords a202 0x0 a310 a311 a32
def w233 := joinWords a221 0x0 a310 a311 a32
def w234 := joinWords a671 0x0 a310 a311 a32
def w235 := joinWords a209 0xff a310 a311 a32
def w236 := joinWords a229 0xff a310 a311 a32
def w237 := joinWords a687 0xff a310 a311 a32
def w238 := joinWords a673 a157 a310 a311 a32
def w239 := joinWords a221 a171 a310 a311 a32
def w240 := joinWords a646 a177 a310 a311 a32
def w241 := joinWords a165 a165 a312 a313 a33
def w242 := joinWords a169 a165 a312 a313 a33
def w243 := joinWords a229 a166 a312 a313 a33
def w244 := joinWords a177 a165 a314 a313 a33
def w245 := joinWords a203 a212 a314 a313 a33
def w246 := joinWords a210 a658 a314 a313 a33
def w247 := joinWords a655 a658 a314 a313 a33
def w248 := joinWords a222 a681 a314 a313 a33
def w249 := joinWords a648 a687 a314 a313 a33
def w250 := joinWords a658 a687 a314 a313 a33
def w251 := joinWords a674 a689 a314 a313 a33
def w252 := joinWords a655 a690 a314 a313 a33
def w253 := joinWords a686 a690 a314 a313 a33
def w254 := joinWords a222 0x0 a315 a316 a34
def w255 := joinWords a222 a171 a315 a316 a34
def w256 := joinWords a674 a179 a315 a316 a34
def w257 := joinWords 0x0 a183 a315 a316 a34
def w258 := joinWords a177 a183 a315 a316 a34
def w259 := joinWords a181 a183 a315 a316 a34
def w260 := joinWords a623 a184 a315 a316 a34
def w261 := joinWords a222 a218 a317 a316 a34
def w262 := joinWords a210 0xff a318 a319 a35
def w263 := joinWords a210 a641 a320 a319 a35
def w264 := joinWords a230 0xff a321 a322 a36
def w265 := joinWords a690 0xff a321 a322 a36
def w266 := joinWords a690 a184 a321 a322 a36
def w267 := joinWords 0x0 a205 a321 a322 a36
def w268 := joinWords a202 a205 a321 a322 a36
def w269 := joinWords a640 a206 a321 a322 a36
def w270 := joinWords a690 a206 a321 a322 a36
def w271 := joinWords a690 a224 a321 a322 a36
def w272 := joinWords 0x0 a165 a323 a322 a36
def w273 := joinWords a180 a165 a323 a322 a36
def w274 := joinWords a690 a166 a323 a322 a36
def w275 := joinWords a201 a193 a323 a322 a36
def w276 := joinWords a690 a194 a323 a322 a36
def w277 := joinWords a202 a212 a323 a322 a36
def w278 := joinWords a217 a212 a323 a322 a36
def w279 := joinWords a662 a213 a323 a322 a36
def w280 := joinWords a690 a213 a323 a322 a36
def w281 := joinWords a235 a231 a323 a322 a36
def w282 := joinWords a666 a232 a323 a322 a36
def w283 := joinWords a690 a232 a323 a322 a36
def w284 := joinWords 0x0 0x0 a324 a325 a37
def w285 := joinWords a165 0x0 a324 a325 a37
def w286 := joinWords a177 0x0 a324 a325 a37
def w287 := joinWords 0x0 0xff a324 a325 a37
def w288 := joinWords a165 0xff a324 a325 a37
def w289 := joinWords a218 0xff a324 a325 a37
def w290 := joinWords 0x0 a153 a324 a325 a37
def w291 := joinWords a202 a154 a324 a325 a37
def w292 := joinWords 0x0 a155 a324 a325 a37
def w293 := joinWords a181 a155 a324 a325 a37
def w294 := joinWords 0x0 a157 a324 a325 a37
def w295 := joinWords 0x0 a159 a324 a325 a37
def w296 := joinWords 0x0 a161 a324 a325 a37
def w297 := joinWords 0x0 a163 a324 a325 a37
def w298 := joinWords a159 a163 a324 a325 a37
def w299 := joinWords a608 a163 a324 a325 a37
def w300 := joinWords 0x0 a165 a324 a325 a37
def w301 := joinWords 0x0 a167 a324 a325 a37
def w302 := joinWords 0x0 a169 a324 a325 a37
def w303 := joinWords 0x0 a171 a324 a325 a37
def w304 := joinWords 0x0 a173 a324 a325 a37
def w305 := joinWords 0x0 a175 a324 a325 a37
def w306 := joinWords 0x0 a177 a324 a325 a37
def w307 := joinWords a608 a177 a324 a325 a37
def w308 := joinWords 0x0 a179 a324 a325 a37
def w309 := joinWords a201 a200 a324 a325 a37
def w310 := joinWords a202 a216 a324 a325 a37
def w311 := joinWords a233 a234 a324 a325 a37
def w312 := joinWords a235 a234 a324 a325 a37
def w313 := joinWords a666 a235 a324 a325 a37
def w314 := joinWords a165 a603 a324 a325 a37
def w315 := joinWords 0x0 a604 a324 a325 a37
def w316 := joinWords a165 a604 a324 a325 a37
def w317 := joinWords a165 a610 a324 a325 a37
def w318 := joinWords a165 a611 a324 a325 a37
def w319 := joinWords 0x0 a616 a324 a325 a37
def w320 := joinWords 0x0 a618 a324 a325 a37
def w321 := joinWords 0x0 a620 a324 a325 a37
def w322 := joinWords a639 a629 a324 a325 a37
def w323 := joinWords 0x0 a659 a324 a325 a37
def w324 := joinWords a232 a666 a324 a325 a37
def w325 := joinWords a690 a674 a324 a325 a37
def w326 := joinWords a215 a216 a326 a325 a37
def w327 := joinWords a688 a217 a326 a325 a37
def w328 := joinWords a690 a217 a326 a325 a37
def w329 := joinWords 0x0 a624 a326 a325 a37
def w330 := joinWords a682 a634 a326 a325 a37
def w331 := joinWords 0x0 a641 a326 a325 a37
def w332 := joinWords 0x0 a652 a326 a325 a37
def w333 := joinWords a165 a660 a326 a325 a37
def w334 := joinWords a639 a670 a326 a325 a37
def w335 := joinWords a690 a670 a326 a325 a37
def w336 := joinWords a690 a674 a326 a325 a37
def w337 := joinWords 0x0 a681 a326 a325 a37
def w338 := joinWords a690 a686 a326 a325 a37
def w339 := joinWords a632 a689 a326 a325 a37
def w340 := joinWords a639 a690 a326 a325 a37
def w341 := joinWords a185 a200 a327 a328 a38
def w342 := joinWords a165 0x0 a329 a330 a39
def w343 := joinWords 0x0 0xff a329 a330 a39
def w344 := joinWords a165 0xff a329 a330 a39
def w345 := joinWords a192 0xff a329 a330 a39
def w346 := joinWords a228 0xff a329 a330 a39
def w347 := joinWords a675 0xff a329 a330 a39
def w348 := joinWords a165 a155 a329 a330 a39
def w349 := joinWords a165 a171 a329 a330 a39
def w350 := joinWords a165 a172 a329 a330 a39
def w351 := joinWords 0x0 a603 a329 a330 a39
def w352 := joinWords a165 a603 a329 a330 a39
def w353 := joinWords a177 a603 a329 a330 a39
def w354 := joinWords 0x0 a604 a329 a330 a39
def w355 := joinWords a165 a604 a329 a330 a39
def w356 := joinWords a623 a604 a329 a330 a39
def w357 := joinWords a659 a604 a329 a330 a39
def w358 := joinWords 0x0 a608 a329 a330 a39
def w359 := joinWords a165 a611 a329 a330 a39
def w360 := joinWords a165 a622 a329 a330 a39
def w361 := joinWords a165 a659 a329 a330 a39
def w362 := joinWords a690 a178 a331 a330 a39
def w363 := joinWords a165 a659 a331 a330 a39
def w364 := joinWords a185 a181 a332 a333 a40
def w365 := joinWords a165 a604 a332 a333 a40
def w366 := joinWords a195 a626 a332 a333 a40
def w367 := joinWords 0xff a665 a332 a333 a40
def w368 := joinWords 0x0 a173 a335 a334 a41
def w369 := joinWords 0x0 a177 a335 a334 a41
def w370 := joinWords a152 a179 a336 a337 a42
def w371 := joinWords a187 a200 a336 a337 a42
def w372 := joinWords a168 a604 a336 a337 a42
def w373 := joinWords a168 a622 a336 a337 a42
def w374 := joinWords a196 a639 a336 a337 a42
def w375 := joinWords a165 a153 a338 a339 a43
def w376 := joinWords a209 a154 a338 a339 a43
def w377 := joinWords a169 a155 a338 a339 a43
def w378 := joinWords a654 a162 a338 a339 a43
def w379 := joinWords a177 a163 a338 a339 a43
def w380 := joinWords a203 a216 a338 a339 a43
def w381 := joinWords a664 a235 a338 a339 a43
def w382 := joinWords a674 a235 a338 a339 a43
def w383 := joinWords a165 a644 a338 a339 a43
def w384 := joinWords a660 a217 a340 a339 a43
def w385 := joinWords a664 a235 a340 a339 a43
def w386 := joinWords a670 a690 a340 a339 a43
def w387 := joinWords a674 a690 a340 a339 a43
def w388 := joinWords a169 0x0 a341 a342 a44
def w389 := joinWords a229 0xff a341 a342 a44
def w390 := joinWords a166 a153 a341 a342 a44
def w391 := joinWords a210 a154 a341 a342 a44
def w392 := joinWords a686 a178 a343 a342 a44
def w393 := joinWords a686 a672 a343 a342 a44
def w394 := joinWords a686 a688 a343 a342 a44
def w395 := joinWords a170 a155 a344 a345 a45
def w396 := joinWords a230 a156 a344 a345 a45
def w397 := joinWords a180 a163 a344 a345 a45
def w398 := joinWords a690 a164 a344 a345 a45
def w399 := joinWords a185 a181 a344 a345 a45
def w400 := joinWords a165 a604 a344 a345 a45
def w401 := joinWords a170 a665 a344 a345 a45
def w402 := joinWords a202 a202 a346 a347 a46
def w403 := joinWords a202 a205 a346 a347 a46
def w404 := joinWords a202 a214 a346 a347 a46
def w405 := joinWords a202 a216 a346 a347 a46
def w406 := joinWords a224 a234 a346 a347 a46
def w407 := joinWords a211 a658 a346 a347 a46
def w408 := joinWords a232 a690 a346 a347 a46
def w409 := joinWords a165 a165 a348 a349 a47
def w410 := joinWords a639 a685 a350 a349 a47
def w411 := joinWords a690 a686 a350 a349 a47
def w412 := joinWords 0x0 a169 a351 a352 a48
def w413 := joinWords 0x0 a171 a351 a352 a48
def w414 := joinWords 0x0 a177 a351 a352 a48
def w415 := joinWords 0x0 a169 a353 a352 a48
def w416 := joinWords 0x0 a173 a353 a352 a48
def w417 := joinWords 0x0 a175 a353 a352 a48
def w418 := joinWords a165 a165 a354 a355 a49
def w419 := joinWords a169 a167 a356 a357 a50
def w420 := joinWords a179 a175 a356 a357 a50
def w421 := joinWords a165 a169 a358 a359 a51
def w422 := joinWords a169 a171 a358 a359 a51
def w423 := joinWords a617 a177 a358 a359 a51
def w424 := joinWords a169 0x0 a360 a361 a52
def w425 := joinWords a177 a604 a360 a361 a52
def w426 := joinWords a181 a181 a362 a363 a53
def w427 := joinWords a190 a181 a362 a363 a53
def w428 := joinWords a181 a183 a362 a363 a53
def w429 := joinWords a181 a197 a362 a363 a53
def w430 := joinWords 0x0 a604 a362 a363 a53
def w431 := joinWords a173 a604 a362 a363 a53
def w432 := joinWords a181 a626 a362 a363 a53
def w433 := joinWords a166 a169 a364 a365 a54
def w434 := joinWords a176 a177 a364 a365 a54
def w435 := joinWords a166 a652 a366 a365 a54
def w436 := joinWords a170 a171 a367 a368 a55
def w437 := joinWords a201 a200 a367 a368 a55
def w438 := joinWords a217 a216 a367 a368 a55
def w439 := joinWords a235 a234 a367 a368 a55
def w440 := joinWords a180 a622 a367 a368 a55
def w441 := joinWords a201 a626 a367 a368 a55
def w442 := joinWords a201 a639 a367 a368 a55
def w443 := joinWords a217 a645 a367 a368 a55
def w444 := joinWords a217 a658 a367 a368 a55
def w445 := joinWords a235 a666 a367 a368 a55
def w446 := joinWords a235 a690 a367 a368 a55
def w447 := joinWords a170 a681 a369 a368 a55
def w448 := joinWords 0x0 a166 a370 a371 a56
def w449 := joinWords a181 a168 a370 a371 a56
def w450 := joinWords a202 a170 a370 a371 a56
def w451 := joinWords a218 a172 a370 a371 a56
def w452 := joinWords a603 a174 a370 a371 a56
def w453 := joinWords 0x0 a613 a372 a371 a56
def w454 := joinWords a181 a634 a372 a371 a56
def w455 := joinWords a202 a653 a372 a371 a56
def w456 := joinWords a690 a670 a372 a371 a56
def w457 := joinWords a153 a181 a373 a374 a57
def w458 := joinWords a228 0xff a375 a376 a58
def w459 := joinWords a675 a604 a375 a376 a58
def w460 := joinWords a153 a181 a377 a378 a59
def w461 := joinWords a663 a181 a377 a378 a59
def w462 := joinWords a153 a183 a377 a378 a59
def w463 := joinWords a165 a603 a377 a378 a59
def w464 := joinWords a651 a604 a377 a378 a59
def w465 := joinWords a165 a619 a377 a378 a59
def w466 := joinWords 0x0 a166 a379 a380 a60
def w467 := joinWords a203 a170 a379 a380 a60
def w468 := joinWords a605 a174 a379 a380 a60
def w469 := joinWords a181 a168 a381 a382 a61
def w470 := joinWords a219 a172 a381 a382 a61
def w471 := joinWords a625 a176 a381 a382 a61
def w472 := joinWords a662 a180 a381 a382 a61
def w473 := joinWords a666 a201 a381 a382 a61
def w474 := joinWords a678 a604 a381 a382 a61
def w475 := joinWords a678 a622 a381 a382 a61
def w476 := joinWords a682 a626 a381 a382 a61
def w477 := joinWords a682 a639 a381 a382 a61
def w478 := joinWords a153 a181 a383 a384 a62
def w479 := joinWords a627 a181 a383 a384 a62
def w480 := joinWords a153 a183 a383 a384 a62
def w481 := joinWords a153 a197 a383 a384 a62
def w482 := joinWords a165 a603 a383 a384 a62
def w483 := joinWords a612 a604 a383 a384 a62
def w484 := joinWords a169 a625 a383 a384 a62
def w485 := joinWords 0x0 a202 a385 a386 a63
def w486 := joinWords a640 a202 a385 a386 a63
def w487 := joinWords a659 a202 a385 a386 a63
def w488 := joinWords a640 a205 a385 a386 a63
def w489 := joinWords 0x0 a214 a385 a386 a63
def w490 := joinWords a662 a217 a385 a386 a63
def w491 := joinWords a666 a235 a385 a386 a63
def w492 := joinWords a678 a645 a385 a386 a63
def w493 := joinWords a678 a658 a385 a386 a63
def w494 := joinWords a682 a666 a385 a386 a63
def w495 := joinWords a682 a690 a385 a386 a63
def w496 := joinWords 0x0 a604 a387 a386 a63
def w497 := joinWords 0x0 a612 a387 a386 a63
def w498 := joinWords a165 a166 a388 a389 a64
def w499 := joinWords a195 a168 a388 a389 a64
def w500 := joinWords 0x0 a169 a388 a389 a64
def w501 := joinWords a639 a198 a388 a389 a64
def w502 := joinWords a639 a686 a390 a389 a64
def w503 := joinWords 0x0 a169 a391 a392 a65
def w504 := joinWords 0x0 a179 a393 a392 a65
def w505 := joinWords a195 a168 a394 a395 a66
def w506 := joinWords a153 a181 a394 a395 a66
def w507 := joinWords a185 a181 a394 a395 a66
def w508 := joinWords a663 a181 a394 a395 a66
def w509 := joinWords a153 a183 a394 a395 a66
def w510 := joinWords a185 a183 a394 a395 a66
def w511 := joinWords a153 a191 a394 a395 a66
def w512 := joinWords a165 a603 a394 a395 a66
def w513 := joinWords a651 a604 a394 a395 a66
def w514 := joinWords 0x0 0x0 a396 a395 a66
def w515 := joinWords a640 0x0 a396 a395 a66
def w516 := joinWords 0x0 a165 a396 a395 a66
def w517 := joinWords a662 a166 a396 a395 a66
def w518 := joinWords 0x0 a177 a396 a395 a66
def w519 := joinWords a152 a179 a396 a395 a66
def w520 := joinWords a662 a180 a396 a395 a66
def w521 := joinWords a185 a181 a396 a395 a66
def w522 := joinWords a153 a193 a396 a395 a66
def w523 := joinWords a187 a200 a396 a395 a66
def w524 := joinWords a666 a201 a396 a395 a66
def w525 := joinWords a168 a613 a396 a395 a66
def w526 := joinWords a678 a613 a396 a395 a66
def w527 := joinWords a168 a622 a396 a395 a66
def w528 := joinWords a678 a622 a396 a395 a66
def w529 := joinWords a682 a634 a396 a395 a66
def w530 := joinWords a196 a639 a396 a395 a66
def w531 := joinWords a682 a639 a396 a395 a66
def w532 := joinWords a209 a170 a397 a398 a67
def w533 := joinWords a229 a172 a397 a398 a67
def w534 := joinWords a654 a178 a397 a398 a67
def w535 := joinWords a209 a653 a399 a398 a67
def w536 := joinWords a229 a682 a399 a398 a67
def w537 := joinWords a177 a181 a400 a401 a68
def w538 := joinWords a623 a182 a400 a401 a68
def w539 := joinWords 0x0 a197 a400 a401 a68
def w540 := joinWords a161 a181 a402 a403 a69
def w541 := joinWords a623 a181 a402 a403 a69
def w542 := joinWords a659 a181 a402 a403 a69
def w543 := joinWords a161 a183 a402 a403 a69
def w544 := joinWords a623 a183 a402 a403 a69
def w545 := joinWords 0x0 a603 a402 a403 a69
def w546 := joinWords a173 a603 a402 a403 a69
def w547 := joinWords a603 a604 a402 a403 a69
def w548 := joinWords a640 a604 a402 a403 a69
def w549 := joinWords 0x0 a188 a404 a405 a70
def w550 := joinWords a153 a188 a404 a405 a70
def w551 := joinWords a181 a188 a404 a405 a70
def w552 := joinWords 0x0 a191 a404 a405 a70
def w553 := joinWords a181 a181 a406 a405 a70
def w554 := joinWords a210 a170 a407 a408 a71
def w555 := joinWords a655 a178 a407 a408 a71
def w556 := joinWords 0x0 a159 a409 a410 a72
def w557 := joinWords a230 a172 a409 a410 a72
def w558 := joinWords a690 a180 a409 a410 a72
def w559 := joinWords 0x0 a181 a409 a410 a72
def w560 := joinWords a181 a181 a409 a410 a72
def w561 := joinWords a690 a201 a409 a410 a72
def w562 := joinWords 0x0 a202 a409 a410 a72
def w563 := joinWords a202 a202 a409 a410 a72
def w564 := joinWords 0x0 a205 a409 a410 a72
def w565 := joinWords 0x0 a207 a409 a410 a72
def w566 := joinWords a690 a235 a409 a410 a72
def w567 := joinWords 0x0 a603 a409 a410 a72
def w568 := joinWords a165 a603 a409 a410 a72
def w569 := joinWords 0x0 a604 a409 a410 a72
def w570 := joinWords a690 a622 a409 a410 a72
def w571 := joinWords 0x0 a625 a409 a410 a72
def w572 := joinWords a177 a625 a409 a410 a72
def w573 := joinWords a181 a626 a409 a410 a72
def w574 := joinWords a690 a639 a409 a410 a72
def w575 := joinWords a690 a658 a409 a410 a72
def w576 := joinWords a690 a666 a409 a410 a72
def w577 := joinWords a690 a690 a409 a410 a72
def w578 := joinWords 0x0 0x0 a411 a410 a72
def w579 := joinWords a157 0x0 a411 a410 a72
def w580 := joinWords a646 0x0 a411 a410 a72
def w581 := joinWords 0x0 a165 a411 a410 a72
def w582 := joinWords a153 a181 a411 a410 a72
def w583 := joinWords a181 a193 a411 a410 a72
def w584 := joinWords a153 a197 a411 a410 a72
def w585 := joinWords a690 a201 a411 a410 a72
def w586 := joinWords a202 a202 a411 a410 a72
def w587 := joinWords a202 a212 a411 a410 a72
def w588 := joinWords a690 a217 a411 a410 a72
def w589 := joinWords a235 a234 a411 a410 a72
def w590 := joinWords a666 a235 a411 a410 a72
def w591 := joinWords a690 a235 a411 a410 a72
def w592 := joinWords a165 a612 a411 a410 a72
def w593 := joinWords 0x0 a613 a411 a410 a72
def w594 := joinWords a180 a622 a411 a410 a72
def w595 := joinWords a680 a622 a411 a410 a72
def w596 := joinWords a690 a622 a411 a410 a72
def w597 := joinWords a690 a634 a411 a410 a72
def w598 := joinWords a201 a639 a411 a410 a72
def w599 := joinWords a690 a639 a411 a410 a72
def w600 := joinWords a678 a653 a411 a410 a72
def w601 := joinWords a690 a653 a411 a410 a72
def w602 := joinWords a211 a658 a411 a410 a72
def w603 := joinWords a217 a658 a411 a410 a72
def w604 := joinWords a678 a658 a411 a410 a72
def w605 := joinWords a690 a658 a411 a410 a72
def w606 := joinWords a680 a662 a411 a410 a72
def w607 := joinWords a680 a676 a411 a410 a72
def w608 := joinWords a230 a682 a411 a410 a72
def w609 := joinWords a235 a682 a411 a410 a72
def w610 := joinWords a680 a682 a411 a410 a72
def w611 := joinWords a682 a682 a411 a410 a72
def w612 := joinWords a690 a682 a411 a410 a72
def w613 := joinWords a170 a690 a411 a410 a72
def w614 := joinWords a230 a690 a411 a410 a72
def w615 := joinWords a680 a690 a411 a410 a72
def w616 := joinWords a682 a690 a411 a410 a72
def w617 := joinWords 0x0 0x0 a412 a413 a73
def w618 := joinWords a151 0x0 a412 a413 a73
def w619 := joinWords a157 0x0 a412 a413 a73
def w620 := joinWords a159 0x0 a412 a413 a73
def w621 := joinWords a603 0x0 a412 a413 a73
def w622 := joinWords a605 0x0 a412 a413 a73
def w623 := joinWords a606 0x0 a412 a413 a73
def w624 := joinWords a608 0x0 a412 a413 a73
def w625 := joinWords a669 0x0 a412 a413 a73
def w626 := joinWords a647 0xff a412 a413 a73
def w627 := joinWords 0x0 a157 a412 a413 a73
def w628 := joinWords a151 a157 a412 a413 a73
def w629 := joinWords a157 a157 a412 a413 a73
def w630 := joinWords a159 a157 a412 a413 a73
def w631 := joinWords a603 a157 a412 a413 a73
def w632 := joinWords a605 a157 a412 a413 a73
def w633 := joinWords a606 a157 a412 a413 a73
def w634 := joinWords a608 a157 a412 a413 a73
def w635 := joinWords a159 a163 a412 a413 a73
def w636 := joinWords a603 a175 a412 a413 a73
def w637 := joinWords a159 a177 a412 a413 a73
def w638 := joinWords a603 a177 a412 a413 a73
def w639 := joinWords a159 a179 a412 a413 a73
def w640 := joinWords a606 a179 a412 a413 a73
def w641 := joinWords 0x0 a181 a412 a413 a73
def w642 := joinWords a623 a181 a412 a413 a73
def w643 := joinWords a632 a188 a412 a413 a73
def w644 := joinWords a674 a189 a412 a413 a73
def w645 := joinWords a632 a200 a412 a413 a73
def w646 := joinWords 0x0 a202 a412 a413 a73
def w647 := joinWords a658 a207 a412 a413 a73
def w648 := joinWords a670 a208 a412 a413 a73
def w649 := joinWords a690 a208 a412 a413 a73
def w650 := joinWords a658 a216 a412 a413 a73
def w651 := joinWords a670 a217 a412 a413 a73
def w652 := joinWords 0x0 a218 a412 a413 a73
def w653 := joinWords a159 a218 a412 a413 a73
def w654 := joinWords a608 a218 a412 a413 a73
def w655 := joinWords a659 a218 a412 a413 a73
def w656 := joinWords a159 a225 a412 a413 a73
def w657 := joinWords 0x0 a226 a412 a413 a73
def w658 := joinWords a674 a226 a412 a413 a73
def w659 := joinWords a690 a226 a412 a413 a73
def w660 := joinWords a674 a227 a412 a413 a73
def w661 := joinWords a690 a227 a412 a413 a73
def w662 := joinWords a674 a234 a412 a413 a73
def w663 := joinWords a690 a234 a412 a413 a73
def w664 := joinWords a674 a235 a412 a413 a73
def w665 := joinWords a690 a235 a412 a413 a73
def w666 := joinWords 0x0 a603 a412 a413 a73
def w667 := joinWords 0x0 a623 a412 a413 a73
def w668 := joinWords a181 a623 a412 a413 a73
def w669 := joinWords a639 a629 a412 a413 a73
def w670 := joinWords a639 a639 a412 a413 a73
def w671 := joinWords a690 a639 a412 a413 a73
def w672 := joinWords 0x0 a640 a412 a413 a73
def w673 := joinWords a608 a640 a412 a413 a73
def w674 := joinWords a640 a641 a412 a413 a73
def w675 := joinWords a658 a650 a412 a413 a73
def w676 := joinWords a686 a650 a412 a413 a73
def w677 := joinWords a655 a658 a412 a413 a73
def w678 := joinWords a658 a658 a412 a413 a73
def w679 := joinWords a686 a658 a412 a413 a73
def w680 := joinWords 0x0 a659 a412 a413 a73
def w681 := joinWords a159 a667 a412 a413 a73
def w682 := joinWords a690 a674 a412 a413 a73
def w683 := joinWords a690 a690 a412 a413 a73
def w684 := joinWords 0x0 0x0 a414 a413 a73
def w685 := joinWords 0x0 a181 a414 a413 a73
def w686 := joinWords a632 a197 a414 a413 a73
def w687 := joinWords a674 a198 a414 a413 a73
def w688 := joinWords a674 a201 a414 a413 a73
def w689 := joinWords 0x0 a202 a414 a413 a73
def w690 := joinWords 0x0 a214 a414 a413 a73
def w691 := joinWords a658 a214 a414 a413 a73
def w692 := joinWords a690 a214 a414 a413 a73
def w693 := joinWords a670 a215 a414 a413 a73
def w694 := joinWords a690 a215 a414 a413 a73
def w695 := joinWords 0x0 a218 a414 a413 a73
def w696 := joinWords a159 a218 a414 a413 a73
def w697 := joinWords a608 a218 a414 a413 a73
def w698 := joinWords a690 a235 a414 a413 a73
def w699 := joinWords 0x0 a603 a414 a413 a73
def w700 := joinWords 0x0 a623 a414 a413 a73
def w701 := joinWords a690 a636 a414 a413 a73
def w702 := joinWords a639 a639 a414 a413 a73
def w703 := joinWords a690 a639 a414 a413 a73
def w704 := joinWords 0x0 a640 a414 a413 a73
def w705 := joinWords a165 a641 a414 a413 a73
def w706 := joinWords a690 a657 a414 a413 a73
def w707 := joinWords a658 a658 a414 a413 a73
def w708 := joinWords a690 a658 a414 a413 a73
def w709 := joinWords 0x0 a659 a414 a413 a73
def w710 := joinWords a233 a665 a414 a413 a73
def w711 := joinWords a235 a665 a414 a413 a73
def w712 := joinWords a666 a666 a414 a413 a73
def w713 := joinWords a688 a666 a414 a413 a73
def w714 := joinWords a608 a667 a414 a413 a73
def w715 := joinWords a670 a672 a414 a413 a73
def w716 := joinWords a690 a673 a414 a413 a73
def w717 := joinWords a674 a674 a414 a413 a73
def w718 := joinWords a666 a678 a414 a413 a73
def w719 := joinWords a215 a679 a414 a413 a73
def w720 := joinWords a688 a680 a414 a413 a73
def w721 := joinWords a233 a689 a414 a413 a73
def w722 := joinWords a196 a690 a414 a413 a73
def w723 := joinWords a215 a690 a414 a413 a73
def w724 := joinWords a233 a690 a414 a413 a73
def w725 := joinWords a639 a690 a414 a413 a73
def w726 := joinWords a658 a690 a414 a413 a73
def w727 := joinWords a185 a151 a415 a416 a74
def w728 := joinWords a151 a181 a415 a416 a74
def w729 := joinWords a625 a181 a415 a416 a74
def w730 := joinWords a151 a188 a415 a416 a74
def w731 := joinWords a631 a188 a415 a416 a74
def w732 := joinWords a152 a218 a415 a416 a74
def w733 := joinWords a662 a218 a415 a416 a74
def w734 := joinWords a185 a661 a417 a416 a74
def w735 := joinWords a151 a603 a418 a419 a75
def w736 := joinWords a175 a603 a418 a419 a75
def w737 := joinWords a605 a604 a418 a419 a75
def w738 := joinWords a165 a659 a418 a419 a75
def w739 := joinWords a165 a623 a420 a419 a75
def w740 := joinWords 0x0 a624 a420 a419 a75
def w741 := joinWords a690 a658 a420 a419 a75
def w742 := joinWords a165 a659 a420 a419 a75
def w743 := joinWords a175 a659 a420 a419 a75
def w744 := joinWords a151 a623 a421 a422 a76
def w745 := joinWords a151 0x0 a424 a423 a77
def w746 := joinWords a151 a173 a424 a423 a77
def w747 := joinWords a690 a235 a424 a423 a77
def w748 := joinWords 0x0 a633 a424 a423 a77
def w749 := joinWords a217 a658 a424 a423 a77
def w750 := joinWords a690 a658 a424 a423 a77
def w751 := joinWords a151 a181 a426 a425 a78
def w752 := joinWords a152 a218 a426 a425 a78
def w753 := joinWords a151 a603 a428 a427 a79
def w754 := joinWords a152 a640 a428 a427 a79
def w755 := joinWords a609 a157 a429 a430 a80
def w756 := joinWords a187 a661 a431 a430 a80
def w757 := joinWords a609 a667 a431 a430 a80
def w758 := joinWords a632 a669 a431 a430 a80
def w759 := joinWords a163 0x0 a432 a433 a81
def w760 := joinWords a611 0x0 a432 a433 a81
def w761 := joinWords a673 0x0 a432 a433 a81
def w762 := joinWords a163 a157 a432 a433 a81
def w763 := joinWords a157 a202 a432 a433 a81
def w764 := joinWords a646 a202 a432 a433 a81
def w765 := joinWords a157 a207 a432 a433 a81
def w766 := joinWords a648 a207 a432 a433 a81
def w767 := joinWords a161 a218 a432 a433 a81
def w768 := joinWords a671 a218 a432 a433 a81
def w769 := joinWords a161 a226 a432 a433 a81
def w770 := joinWords a173 a640 a432 a433 a81
def w771 := joinWords a654 a641 a432 a433 a81
def w772 := joinWords a686 a658 a432 a433 a81
def w773 := joinWords a177 a659 a432 a433 a81
def w774 := joinWords a674 a235 a434 a433 a81
def w775 := joinWords a686 a657 a434 a433 a81
def w776 := joinWords a655 a658 a434 a433 a81
def w777 := joinWords a686 a658 a434 a433 a81
def w778 := joinWords a203 a663 a434 a433 a81
def w779 := joinWords a664 a666 a434 a433 a81
def w780 := joinWords a676 a680 a434 a433 a81
def w781 := joinWords a203 a689 a434 a433 a81
def w782 := joinWords a222 a689 a434 a433 a81
def w783 := joinWords a210 a690 a434 a433 a81
def w784 := joinWords a676 a690 a434 a433 a81
def w785 := joinWords a680 a690 a434 a433 a81
def w786 := joinWords a164 a218 a435 a436 a82
def w787 := joinWords a674 a218 a435 a436 a82
def w788 := joinWords a164 a226 a435 a436 a82
def w789 := joinWords a674 a226 a435 a436 a82
def w790 := joinWords a674 a673 a437 a436 a82
def w791 := joinWords a176 a640 a438 a439 a83
def w792 := joinWords a655 a641 a438 a439 a83
def w793 := joinWords a180 a659 a440 a441 a84
def w794 := joinWords a690 a660 a440 a441 a84
def w795 := joinWords 0x0 0x0 a442 a443 a85
def w796 := joinWords a202 a153 a442 a443 a85
def w797 := joinWords a202 a205 a442 a443 a85
def w798 := joinWords a202 a644 a444 a443 a85
def w799 := joinWords a202 a663 a444 a443 a85
def w800 := joinWords a674 a673 a444 a443 a85
def w801 := joinWords a690 a208 a445 a446 a86
def w802 := joinWords a690 a226 a445 a446 a86
def w803 := joinWords a690 a227 a445 a446 a86
def w804 := joinWords a690 a234 a445 a446 a86
def w805 := joinWords a690 a235 a445 a446 a86
def w806 := joinWords a690 a650 a445 a446 a86
def w807 := joinWords a658 a658 a445 a446 a86
def w808 := joinWords a690 a658 a445 a446 a86
def w809 := joinWords a690 a690 a445 a446 a86
def w810 := joinWords a157 0x0 a447 a446 a86
def w811 := joinWords a690 a673 a447 a446 a86
def w812 := joinWords a159 0x0 a449 a448 a87
def w813 := joinWords a159 a173 a449 a448 a87
def w814 := joinWords 0x0 a181 a449 a448 a87
def w815 := joinWords a674 a235 a449 a448 a87
def w816 := joinWords a690 a235 a449 a448 a87
def w817 := joinWords 0x0 a633 a449 a448 a87
def w818 := joinWords 0x0 a651 a449 a448 a87
def w819 := joinWords a163 a181 a451 a450 a88
def w820 := joinWords a163 a197 a451 a450 a88
def w821 := joinWords a175 a603 a453 a452 a89
def w822 := joinWords a179 a623 a455 a454 a90
def w823 := joinWords a159 0x0 a456 a457 a91
def w824 := joinWords a163 0x0 a456 a457 a91
def w825 := joinWords a611 0x0 a456 a457 a91
def w826 := joinWords a617 0x0 a456 a457 a91
def w827 := joinWords a175 a157 a456 a457 a91
def w828 := joinWords a621 a157 a456 a457 a91
def w829 := joinWords a157 a202 a458 a457 a91
def w830 := joinWords a161 a218 a458 a457 a91
def w831 := joinWords a177 a659 a458 a457 a91
def w832 := joinWords a658 a690 a458 a457 a91
def w833 := joinWords a181 a151 a459 a460 a92
def w834 := joinWords a195 a151 a459 a460 a92
def w835 := joinWords a181 a625 a461 a460 a92
def w836 := joinWords a690 a673 a461 a460 a92
def w837 := joinWords a160 a202 a463 a462 a93
def w838 := joinWords a160 a214 a463 a462 a93
def w839 := joinWords a164 a218 a465 a464 a94
def w840 := joinWords a164 a234 a465 a464 a94
def w841 := joinWords a176 a640 a467 a466 a95
def w842 := joinWords 0x0 0x0 a468 a469 a96
def w843 := joinWords a622 a157 a468 a469 a96
def w844 := joinWords a639 a188 a468 a469 a96
def w845 := joinWords a690 a226 a468 a469 a96
def w846 := joinWords a180 a659 a470 a469 a96
def w847 := joinWords a201 a661 a470 a469 a96
def w848 := joinWords a235 a665 a470 a469 a96
def w849 := joinWords a622 a667 a470 a469 a96
def w850 := joinWords a639 a669 a470 a469 a96
def w851 := joinWords a658 a671 a470 a469 a96
def w852 := joinWords a690 a673 a470 a469 a96
def w853 := joinWords a642 0x0 a471 a472 a97
def w854 := joinWords a669 0x0 a471 a472 a97
def w855 := joinWords a647 0xff a471 a472 a97
def w856 := joinWords a642 a158 a471 a472 a97
def w857 := joinWords a669 a158 a471 a472 a97
def w858 := joinWords a690 a208 a471 a472 a97
def w859 := joinWords a690 a227 a471 a472 a97
def w860 := joinWords a686 a658 a471 a472 a97
def w861 := joinWords a603 0x0 a473 a472 a97
def w862 := joinWords a623 a181 a473 a472 a97
def w863 := joinWords a623 a197 a473 a472 a97
def w864 := joinWords a640 a202 a473 a472 a97
def w865 := joinWords a640 a214 a473 a472 a97
def w866 := joinWords a659 a218 a473 a472 a97
def w867 := joinWords a603 a604 a473 a472 a97
def w868 := joinWords a659 a660 a473 a472 a97
def w869 := joinWords a153 a151 a474 a475 a98
def w870 := joinWords a153 a183 a474 a475 a98
def w871 := joinWords a153 a661 a476 a475 a98
def w872 := joinWords a605 0x0 a478 a477 a99
def w873 := joinWords a605 a173 a478 a477 a99
def w874 := joinWords 0x0 a181 a478 a477 a99
def w875 := joinWords a643 a202 a478 a477 a99
def w876 := joinWords 0x0 a633 a478 a477 a99
def w877 := joinWords a658 a658 a478 a477 a99
def w878 := joinWords a233 a681 a478 a477 a99
def w879 := joinWords a625 a181 a480 a479 a100
def w880 := joinWords a625 a197 a480 a479 a100
def w881 := joinWords a662 a218 a480 a479 a100
def w882 := joinWords a605 a604 a482 a481 a101
def w883 := joinWords a643 a641 a482 a481 a101
def w884 := joinWords a670 a158 a483 a484 a102
def w885 := joinWords a674 a189 a483 a484 a102
def w886 := joinWords a625 a624 a485 a484 a102
def w887 := joinWords a666 a662 a485 a484 a102
def w888 := joinWords a670 a668 a485 a484 a102
def w889 := joinWords a674 a670 a485 a484 a102
def w890 := joinWords a676 a690 a487 a486 a103
def w891 := joinWords a153 a151 a488 a489 a104
def w892 := joinWords a674 a227 a488 a489 a104
def w893 := joinWords a153 a625 a490 a489 a104
def w894 := joinWords a674 a674 a490 a489 a104
def w895 := joinWords 0x0 0x0 a491 a492 a105
def w896 := joinWords 0x0 a153 a491 a492 a105
def w897 := joinWords a202 a154 a491 a492 a105
def w898 := joinWords a218 a154 a491 a492 a105
def w899 := joinWords a640 a154 a491 a492 a105
def w900 := joinWords a202 a206 a491 a492 a105
def w901 := joinWords a670 a208 a491 a492 a105
def w902 := joinWords a674 a227 a491 a492 a105
def w903 := joinWords 0x0 a644 a493 a492 a105
def w904 := joinWords a666 a666 a493 a492 a105
def w905 := joinWords a670 a672 a493 a492 a105
def w906 := joinWords a674 a674 a493 a492 a105
def w907 := joinWords a606 0x0 a495 a494 a106
def w908 := joinWords a630 a181 a495 a494 a106
def w909 := joinWords 0x0 a202 a495 a494 a106
def w910 := joinWords 0x0 a209 a495 a494 a106
def w911 := joinWords 0x0 a218 a497 a496 a107
def w912 := joinWords 0x0 a675 a497 a496 a107
def w913 := joinWords a153 a151 a498 a499 a108
def w914 := joinWords a185 a151 a498 a499 a108
def w915 := joinWords a221 a152 a498 a499 a108
def w916 := joinWords a153 a167 a498 a499 a108
def w917 := joinWords a153 a183 a498 a499 a108
def w918 := joinWords a153 a661 a498 a499 a108
def w919 := joinWords a631 a181 a500 a499 a108
def w920 := joinWords a617 a604 a502 a501 a109
def w921 := joinWords a670 a174 a504 a503 a110
def w922 := joinWords a674 a198 a504 a503 a110
def w923 := joinWords a152 a675 a504 a503 a110
def w924 := joinWords a662 a676 a504 a503 a110
def w925 := joinWords a609 a683 a504 a503 a110
def w926 := joinWords a670 a684 a504 a503 a110
def w927 := joinWords a632 a685 a504 a503 a110
def w928 := joinWords a674 a686 a504 a503 a110
def w929 := joinWords a673 0x0 a505 a506 a111
def w930 := joinWords a689 a158 a505 a506 a111
def w931 := joinWords a646 a202 a507 a506 a111
def w932 := joinWords a646 a214 a507 a506 a111
def w933 := joinWords a671 a218 a507 a506 a111
def w934 := joinWords a671 a234 a507 a506 a111
def w935 := joinWords a654 a641 a507 a506 a111
def w936 := joinWords a169 a151 a508 a509 a112
def w937 := joinWords a218 a152 a508 a509 a112
def w938 := joinWords a229 a152 a508 a509 a112
def w939 := joinWords 0x0 a625 a510 a509 a112
def w940 := joinWords a648 a202 a512 a511 a113
def w941 := joinWords a203 a679 a512 a511 a113
def w942 := joinWords a169 a151 a513 a514 a114
def w943 := joinWords a195 a151 a513 a514 a114
def w944 := joinWords a229 a152 a513 a514 a114
def w945 := joinWords 0x0 a625 a513 a514 a114
def w946 := joinWords a181 a625 a513 a514 a114
def w947 := joinWords 0x0 a661 a513 a514 a114
def w948 := joinWords a674 a180 a515 a514 a114
def w949 := joinWords a674 a218 a515 a514 a114
def w950 := joinWords a674 a234 a515 a514 a114
def w951 := joinWords a674 a684 a515 a514 a114
def w952 := joinWords a674 a689 a515 a514 a114
def w953 := joinWords a674 a690 a515 a514 a114
def w954 := joinWords a655 a641 a517 a516 a115
def w955 := joinWords 0x0 0xff a518 a519 a116
def w956 := joinWords 0x0 a153 a518 a519 a116
def w957 := joinWords a202 a153 a518 a519 a116
def w958 := joinWords 0x0 a165 a518 a519 a116
def w959 := joinWords a202 a169 a518 a519 a116
def w960 := joinWords a690 a189 a518 a519 a116
def w961 := joinWords a690 a208 a518 a519 a116
def w962 := joinWords a690 a227 a518 a519 a116
def w963 := joinWords 0x0 a623 a518 a519 a116
def w964 := joinWords 0x0 a165 a520 a519 a116
def w965 := joinWords a690 a174 a520 a519 a116
def w966 := joinWords a690 a198 a520 a519 a116
def w967 := joinWords a202 a212 a520 a519 a116
def w968 := joinWords a690 a215 a520 a519 a116
def w969 := joinWords 0x0 a612 a520 a519 a116
def w970 := joinWords 0x0 a633 a520 a519 a116
def w971 := joinWords a202 a652 a520 a519 a116
def w972 := joinWords a690 a660 a520 a519 a116
def w973 := joinWords a690 a662 a520 a519 a116
def w974 := joinWords a690 a664 a520 a519 a116
def w975 := joinWords a690 a666 a520 a519 a116
def w976 := joinWords a690 a668 a520 a519 a116
def w977 := joinWords a690 a670 a520 a519 a116
def w978 := joinWords a690 a672 a520 a519 a116
def w979 := joinWords a690 a674 a520 a519 a116
def w980 := joinWords a201 a677 a520 a519 a116
def w981 := joinWords a690 a678 a520 a519 a116
def w982 := joinWords a666 a682 a520 a519 a116
def w983 := joinWords a622 a683 a520 a519 a116
def w984 := joinWords a690 a684 a520 a519 a116
def w985 := joinWords a639 a685 a520 a519 a116
def w986 := joinWords a690 a686 a520 a519 a116
def w987 := joinWords a670 a688 a520 a519 a116
def w988 := joinWords a159 a161 a521 a522 a117
def w989 := joinWords a159 a163 a521 a522 a117
def w990 := joinWords a603 a175 a521 a522 a117
def w991 := joinWords a606 a175 a521 a522 a117
def w992 := joinWords a159 a177 a521 a522 a117
def w993 := joinWords a608 a179 a521 a522 a117
def w994 := joinWords a658 a216 a521 a522 a117
def w995 := joinWords a670 a217 a521 a522 a117
def w996 := joinWords a690 a217 a521 a522 a117
def w997 := joinWords a690 a234 a521 a522 a117
def w998 := joinWords a674 a235 a521 a522 a117
def w999 := joinWords a690 a235 a521 a522 a117
def w1000 := joinWords 0x0 a606 a521 a522 a117
def w1001 := joinWords a173 a606 a521 a522 a117
def w1002 := joinWords 0x0 a628 a521 a522 a117
def w1003 := joinWords a177 a628 a521 a522 a117
def w1004 := joinWords a165 a640 a521 a522 a117
def w1005 := joinWords 0x0 a649 a521 a522 a117
def w1006 := joinWords a640 a650 a521 a522 a117
def w1007 := joinWords 0x0 a673 a521 a522 a117
def w1008 := joinWords a690 a674 a521 a522 a117
def w1009 := joinWords a690 a217 a523 a522 a117
def w1010 := joinWords a690 a235 a523 a522 a117
def w1011 := joinWords 0x0 a615 a523 a522 a117
def w1012 := joinWords a165 a623 a523 a522 a117
def w1013 := joinWords a690 a636 a523 a522 a117
def w1014 := joinWords 0x0 a689 a523 a522 a117
def w1015 := joinWords a233 a689 a523 a522 a117
def w1016 := joinWords a185 a171 a524 a525 a118
def w1017 := joinWords a151 a606 a526 a527 a119
def w1018 := joinWords a617 a607 a526 a527 a119
def w1019 := joinWords 0x0 a623 a526 a527 a119
def w1020 := joinWords 0x0 a660 a526 a527 a119
def w1021 := joinWords a165 a623 a528 a527 a119
def w1022 := joinWords 0x0 a624 a528 a527 a119
def w1023 := joinWords a690 a657 a528 a527 a119
def w1024 := joinWords a165 a660 a528 a527 a119
def w1025 := joinWords a658 a690 a528 a527 a119
def w1026 := joinWords a185 0x0 a529 a530 a120
def w1027 := joinWords a165 0xff a529 a530 a120
def w1028 := joinWords a185 a151 a529 a530 a120
def w1029 := joinWords a195 a152 a529 a530 a120
def w1030 := joinWords a185 a181 a529 a530 a120
def w1031 := joinWords a151 a628 a529 a530 a120
def w1032 := joinWords a179 a628 a529 a530 a120
def w1033 := joinWords a625 a629 a529 a530 a120
def w1034 := joinWords a152 a673 a529 a530 a120
def w1035 := joinWords a662 a674 a529 a530 a120
def w1036 := joinWords a185 a218 a531 a530 a120
def w1037 := joinWords a165 a641 a531 a530 a120
def w1038 := joinWords a195 a662 a531 a530 a120
def w1039 := joinWords a670 a674 a531 a530 a120
def w1040 := joinWords a151 a615 a533 a532 a121
def w1041 := joinWords a152 a656 a533 a532 a121
def w1042 := joinWords a609 a179 a534 a535 a122
def w1043 := joinWords a632 a200 a534 a535 a122
def w1044 := joinWords a618 a622 a534 a535 a122
def w1045 := joinWords a639 a639 a534 a535 a122
def w1046 := joinWords a151 a635 a536 a535 a122
def w1047 := joinWords a168 a660 a536 a535 a122
def w1048 := joinWords a618 a668 a536 a535 a122
def w1049 := joinWords a639 a670 a536 a535 a122
def w1050 := joinWords a609 a689 a536 a535 a122
def w1051 := joinWords a632 a689 a536 a535 a122
def w1052 := joinWords a618 a690 a536 a535 a122
def w1053 := joinWords a639 a690 a536 a535 a122
def w1054 := joinWords a173 a649 a537 a538 a123
def w1055 := joinWords a654 a650 a537 a538 a123
def w1056 := joinWords a177 a673 a537 a538 a123
def w1057 := joinWords a687 a674 a537 a538 a123
def w1058 := joinWords a176 a649 a539 a540 a124
def w1059 := joinWords a690 a622 a541 a542 a125
def w1060 := joinWords a180 a673 a541 a542 a125
def w1061 := joinWords a690 a674 a541 a542 a125
def w1062 := joinWords a690 a674 a543 a542 a125
def w1063 := joinWords a230 a690 a543 a542 a125
def w1064 := joinWords a209 a154 a544 a545 a126
def w1065 := joinWords a202 a169 a544 a545 a126
def w1066 := joinWords a202 a177 a544 a545 a126
def w1067 := joinWords a690 a674 a544 a545 a126
def w1068 := joinWords a690 a690 a544 a545 a126
def w1069 := joinWords a202 a202 a546 a545 a126
def w1070 := joinWords a690 a674 a546 a545 a126
def w1071 := joinWords a173 a615 a548 a547 a127
def w1072 := joinWords a177 a635 a548 a547 a127
def w1073 := joinWords a175 a615 a550 a549 a128
def w1074 := joinWords a179 a635 a552 a551 a129
def w1075 := joinWords a173 a656 a554 a553 a130
def w1076 := joinWords a181 a623 a556 a555 a131
def w1077 := joinWords a690 a689 a556 a555 a131
def w1078 := joinWords 0x0 0xff a557 a558 a132
def w1079 := joinWords a165 0xff a557 a558 a132
def w1080 := joinWords 0x0 a151 a557 a558 a132
def w1081 := joinWords a690 a674 a557 a558 a132
def w1082 := joinWords a690 a690 a557 a558 a132
def w1083 := joinWords 0x0 a604 a559 a558 a132
def w1084 := joinWords a181 a626 a559 a558 a132
def w1085 := joinWords a176 a656 a561 a560 a133
def w1086 := joinWords 0x0 a167 a562 a563 a134
def w1087 := joinWords a622 a607 a562 a563 a134
def w1088 := joinWords a639 a639 a562 a563 a134
def w1089 := joinWords a658 a658 a562 a563 a134
def w1090 := joinWords a201 a662 a564 a563 a134
def w1091 := joinWords a622 a668 a564 a563 a134
def w1092 := joinWords a180 a689 a564 a563 a134
def w1093 := joinWords a639 a689 a564 a563 a134
def w1094 := joinWords a658 a689 a564 a563 a134
def w1095 := joinWords a690 a689 a564 a563 a134
def w1096 := joinWords a201 a690 a564 a563 a134
def w1097 := joinWords a217 a690 a564 a563 a134
def w1098 := joinWords a235 a690 a564 a563 a134
def w1099 := joinWords a603 a616 a566 a565 a135
def w1100 := joinWords a623 a636 a566 a565 a135
def w1101 := joinWords a640 a657 a566 a565 a135
def w1102 := joinWords a659 a690 a566 a565 a135
def w1103 := joinWords a153 a171 a567 a568 a136
def w1104 := joinWords a153 0x0 a569 a570 a137
def w1105 := joinWords a165 0x0 a569 a570 a137
def w1106 := joinWords a209 0xff a569 a570 a137
def w1107 := joinWords a169 a151 a569 a570 a137
def w1108 := joinWords a229 a152 a569 a570 a137
def w1109 := joinWords a165 a169 a569 a570 a137
def w1110 := joinWords a165 a177 a569 a570 a137
def w1111 := joinWords a163 a188 a569 a570 a137
def w1112 := joinWords a163 a200 a569 a570 a137
def w1113 := joinWords a165 a603 a569 a570 a137
def w1114 := joinWords a165 a614 a569 a570 a137
def w1115 := joinWords a153 a218 a571 a570 a137
def w1116 := joinWords a153 a220 a571 a570 a137
def w1117 := joinWords a165 a640 a571 a570 a137
def w1118 := joinWords a605 a616 a573 a572 a138
def w1119 := joinWords a643 a657 a573 a572 a138
def w1120 := joinWords a181 0x0 a574 a575 a139
def w1121 := joinWords a686 a622 a574 a575 a139
def w1122 := joinWords a625 a636 a576 a575 a139
def w1123 := joinWords a682 a662 a576 a575 a139
def w1124 := joinWords a686 a668 a576 a575 a139
def w1125 := joinWords a662 a690 a576 a575 a139
def w1126 := joinWords a670 a690 a576 a575 a139
def w1127 := joinWords a674 a690 a576 a575 a139
def w1128 := joinWords a678 a690 a576 a575 a139
def w1129 := joinWords a686 a690 a576 a575 a139
def w1130 := joinWords a153 a623 a578 a577 a140
def w1131 := joinWords 0x0 a151 a579 a580 a141
def w1132 := joinWords a169 a151 a579 a580 a141
def w1133 := joinWords a690 a674 a579 a580 a141
def w1134 := joinWords a153 a181 a581 a580 a141
def w1135 := joinWords a690 a674 a581 a580 a141
def w1136 := joinWords 0x0 a169 a582 a583 a142
def w1137 := joinWords a674 a235 a582 a583 a142
def w1138 := joinWords a686 a658 a582 a583 a142
def w1139 := joinWords a690 a690 a582 a583 a142
def w1140 := joinWords 0x0 a202 a584 a583 a142
def w1141 := joinWords a690 a674 a584 a583 a142
def w1142 := joinWords a662 a690 a584 a583 a142
def w1143 := joinWords a670 a690 a584 a583 a142
def w1144 := joinWords a682 a690 a584 a583 a142
def w1145 := joinWords a615 a616 a586 a585 a143
def w1146 := joinWords a637 a636 a586 a585 a143
def w1147 := joinWords a153 0x0 a587 a588 a144
def w1148 := joinWords a153 a155 a587 a588 a144
def w1149 := joinWords a185 a155 a587 a588 a144
def w1150 := joinWords a153 a163 a587 a588 a144
def w1151 := joinWords a153 a186 a587 a588 a144
def w1152 := joinWords a153 a659 a587 a588 a144
def w1153 := joinWords a617 a616 a590 a589 a145
def w1154 := joinWords a153 0x0 a591 a592 a146
def w1155 := joinWords a165 0x0 a591 a592 a146
def w1156 := joinWords a185 0x0 a591 a592 a146
def w1157 := joinWords a165 0xff a591 a592 a146
def w1158 := joinWords a169 a151 a591 a592 a146
def w1159 := joinWords a185 a151 a591 a592 a146
def w1160 := joinWords a195 a152 a591 a592 a146
def w1161 := joinWords a229 a152 a591 a592 a146
def w1162 := joinWords a169 a155 a591 a592 a146
def w1163 := joinWords 0x0 a165 a591 a592 a146
def w1164 := joinWords a165 a165 a591 a592 a146
def w1165 := joinWords a165 a166 a591 a592 a146
def w1166 := joinWords a185 a167 a591 a592 a146
def w1167 := joinWords a163 a181 a591 a592 a146
def w1168 := joinWords a153 a218 a591 a592 a146
def w1169 := joinWords a185 a218 a591 a592 a146
def w1170 := joinWords a153 a220 a591 a592 a146
def w1171 := joinWords a175 a603 a591 a592 a146
def w1172 := joinWords a169 a625 a591 a592 a146
def w1173 := joinWords a165 a641 a591 a592 a146
def w1174 := joinWords a169 a661 a591 a592 a146
def w1175 := joinWords a185 a181 a593 a592 a146
def w1176 := joinWords 0x0 a202 a593 a592 a146
def w1177 := joinWords a185 a218 a593 a592 a146
def w1178 := joinWords a686 a616 a593 a592 a146
def w1179 := joinWords a686 a622 a593 a592 a146
def w1180 := joinWords a638 a636 a593 a592 a146
def w1181 := joinWords a678 a676 a593 a592 a146
def w1182 := joinWords a682 a678 a593 a592 a146
def w1183 := joinWords a686 a684 a593 a592 a146
def w1184 := joinWords a690 a686 a593 a592 a146
def w1185 := joinWords a609 a689 a593 a592 a146
def w1186 := joinWords a632 a689 a593 a592 a146
def w1187 := joinWords a168 a690 a593 a592 a146
def w1188 := joinWords a618 a690 a593 a592 a146
def w1189 := joinWords a670 a690 a593 a592 a146
def w1190 := joinWords a674 a690 a593 a592 a146
def w1191 := joinWords a678 a690 a593 a592 a146
def w1192 := joinWords a686 a690 a593 a592 a146
def w1193 := joinWords a654 a657 a595 a594 a147
def w1194 := joinWords a687 a690 a595 a594 a147
def w1195 := joinWords a165 0x0 a596 a597 a148
def w1196 := joinWords a202 0xff a596 a597 a148
def w1197 := joinWords a603 0xff a596 a597 a148
def w1198 := joinWords a153 a151 a596 a597 a148
def w1199 := joinWords a153 a181 a596 a597 a148
def w1200 := joinWords a690 a674 a596 a597 a148
def w1201 := joinWords 0x0 a603 a598 a597 a148
def w1202 := joinWords a690 a674 a598 a597 a148
def w1203 := joinWords a674 a690 a600 a599 a149
def w1204 := joinWords a655 a657 a602 a601 a150
def w1205 := joinWords a153 0x0 a689 a690 a152
def w1206 := joinWords a165 0x0 a689 a690 a152
def w1207 := joinWords 0x0 a165 a689 a690 a152
def w1208 := joinWords 0x0 a181 a689 a690 a152
def w1209 := joinWords a690 a235 a689 a690 a152
def w1210 := joinWords 0x0 a603 a689 a690 a152
def w1211 := joinWords a173 a606 a689 a690 a152
def w1212 := joinWords a690 a690 a689 a690 a152
def w1213 := joinWords 0x0 0x0 a690 a690 a152
def w1214 := joinWords a603 0x0 a690 a690 a152
def w1215 := joinWords a690 a657 a690 a690 a152
def w1216 := joinWords a658 a658 a690 a690 a152
def w1217 := joinWords a690 a658 a690 a690 a152
def w1218 := joinWords a690 a676 a690 a690 a152
def w1219 := joinWords a690 a680 a690 a690 a152
def w1220 := joinWords a690 a684 a690 a690 a152
def w1221 := joinWords a639 a686 a690 a690 a152
def w1222 := joinWords a690 a686 a690 a690 a152
def w1223 := joinWords a686 a688 a690 a690 a152
def w1224 := joinWords a639 a689 a690 a690 a152
def w1225 := joinWords a180 a690 a690 a690 a152
def w1226 := joinWords a201 a690 a690 a690 a152
def w1227 := joinWords a217 a690 a690 a690 a152
def w1228 := joinWords a680 a690 a690 a690 a152
def w1229 := joinWords a686 a690 a690 a690 a152
def catalogPart0 : List (Bank) := [⟨w879,8,136,5,[w166,w185,w426,w444,w678,w685]⟩,⟨w395,0,136,5,[w24,w87,w292,w342,w913,w926]⟩,⟨w532,32,139,5,[w171,w203,w302,w334,w796,w850]⟩,⟨w449,40,141,4,[w287,w301,w958]⟩,⟨w879,8,136,6,[w185,w444,w678,w685,w877]⟩,⟨w470,0,136,7,[w184,w303,w343,w833,w849,w851]⟩,⟨w255,0,136,7,[w74,w133,w165,w212,w216,w1048]⟩,⟨w839,0,136,7,[w48,w135,w460,w475,w620,w695]⟩]
def catalogPart1 : List (Bank) := [⟨w1118,8,137,7,[w173,w188,w304,w430,w659,w699]⟩,⟨w879,8,136,5,[w166,w426,w603,w678,w685]⟩,⟨w1031,8,136,6,[w280,w351,w667,w694]⟩,⟨w395,0,136,5,[w24,w87,w292,w342,w913,w1183]⟩,⟨w931,24,139,5,[w402,w598,w670,w689]⟩,⟨w821,8,137,5,[w118,w125,w482,w491,w664,w699]⟩,⟨w935,24,139,6,[w205,w402,w437,w645,w704,w705]⟩,⟨w879,8,136,5,[w166,w185,w426,w444,w678,w726]⟩]
def catalogPart2 : List (Bank) := [⟨w395,0,136,5,[w24,w87,w342,w348,w913,w926]⟩,⟨w1074,8,136,7,[w128,w199,w201,w305,w352,w700,w801]⟩,⟨w433,0,137,6,[w78,w124,w302,w889,w1105]⟩,⟨w532,32,139,5,[w171,w203,w302,w334,w852]⟩,⟨w532,32,139,6,[w203,w302,w334,w502,w850]⟩,⟨w433,0,137,6,[w78,w124,w136,w302,w889]⟩,⟨w401,0,136,6,[w24,w55,w87,w292,w352,w921]⟩,⟨w1122,8,136,7,[w149,w163,w174,w188,w354,w700,w994]⟩]
def catalogPart3 : List (Bank) := [⟨w881,0,136,6,[w168,w185,w440,w542,w622,w723]⟩,⟨w931,24,139,5,[w167,w205,w402,w442,w670,w689]⟩,⟨w100,0,136,4,[w21,w93,w1188]⟩,⟨w532,32,139,5,[w171,w302,w334,w796,w985]⟩,⟨w1031,8,136,5,[w295,w601,w667,w694]⟩,⟨w534,24,139,6,[w203,w288,w306,w339,w796,w847]⟩,⟨w433,0,137,5,[w78,w136,w302,w928,w986,w1105]⟩,⟨w533,16,139,7,[w172,w203,w288,w796,w849,w850]⟩]
def catalogPart4 : List (Bank) := [⟨w436,0,136,7,[w20,w124,w137,w303,w342,w869,w888]⟩,⟨w879,8,136,5,[w186,w426,w444,w678,w685]⟩,⟨w1099,56,141,5,[w271,w272,w304,w315,w659,w699]⟩,⟨w433,0,137,6,[w78,w124,w302,w889,w1195]⟩,⟨w396,0,136,7,[w24,w84,w292,w344,w914,w925]⟩,⟨w838,0,138,6,[w52,w134,w476,w516,w630,w689]⟩,⟨w397,0,136,6,[w26,w80,w298,w342,w913,w924]⟩,⟨w810,24,140,3,[w683,w684,w1212]⟩]
def catalogPart5 : List (Bank) := [⟨w735,8,137,3,[w666,w698,w1210]⟩,⟨w954,0,137,7,[w42,w138,w175,w218,w371,w624,w1037]⟩,⟨w535,32,139,6,[w171,w206,w302,w322,w798,w844]⟩,⟨w397,0,136,6,[w35,w80,w297,w342,w924]⟩,⟨w879,8,136,5,[w166,w185,w446,w678,w685]⟩,⟨w949,0,136,7,[w135,w168,w218,w364,w373,w624,w783]⟩,⟨w1054,24,139,5,[w267,w276,w296,w314,w672,w687]⟩,⟨w1100,40,141,7,[w272,w281,w305,w315,w631,w700]⟩]
def catalogPart6 : List (Bank) := [⟨w819,8,136,5,[w117,w478,w493,w679,w814]⟩,⟨w837,0,138,6,[w52,w134,w477,w514,w689]⟩,⟨w396,0,136,6,[w24,w83,w292,w346,w914,w925]⟩,⟨w1034,0,136,6,[w257,w274,w327,w351,w628,w680]⟩,⟨w880,8,136,6,[w188,w428,w443,w544,w678,w685]⟩,⟨w532,32,139,6,[w171,w203,w334,w796,w850]⟩,⟨w1031,8,136,5,[w257,w280,w295,w694,w1019]⟩,⟨w931,24,139,5,[w167,w205,w402,w689,w1088]⟩]
def catalogPart7 : List (Bank) := [⟨w949,0,136,7,[w46,w168,w218,w373,w427,w695,w825]⟩,⟨w1031,8,136,5,[w257,w280,w295,w351,w667,w694]⟩,⟨w837,0,138,6,[w52,w134,w477,w514,w620]⟩,⟨w1122,8,136,7,[w149,w163,w188,w270,w305,w647,w1022]⟩,⟨w261,0,136,6,[w47,w133,w165,w218,w1030,w1044]⟩,⟨w787,0,136,7,[w22,w65,w527,w528,w624,w652]⟩,⟨w881,0,136,6,[w179,w185,w426,w440,w622,w695]⟩,⟨w554,0,137,7,[w77,w136,w171,w503,w758,w1027]⟩]
def catalogPart8 : List (Bank) := [⟨w436,0,136,7,[w124,w137,w303,w342,w869,w905]⟩,⟨w949,0,136,7,[w46,w135,w168,w218,w373,w624,w1036]⟩,⟨w557,0,136,8,[w73,w137,w303,w344,w727,w757]⟩,⟨w821,8,137,5,[w118,w125,w482,w699,w1137]⟩,⟨w819,8,136,5,[w125,w493,w540,w679,w685]⟩,⟨w98,0,136,3,[w21,w97,w1229]⟩,⟨w949,0,136,7,[w46,w135,w218,w364,w373,w695,w854]⟩,⟨w395,0,136,5,[w87,w89,w292,w342,w913,w926]⟩]
def catalogPart9 : List (Bank) := [⟨w931,24,139,5,[w167,w205,w402,w442,w725]⟩,⟨w879,8,136,4,[w642,w678,w685]⟩,⟨w1031,8,136,6,[w257,w280,w295,w351,w694]⟩,⟨w1031,8,136,6,[w257,w280,w295,w351,w667]⟩,⟨w555,0,137,7,[w70,w138,w175,w248,w307,w756,w1027]⟩,⟨w447,0,136,7,[w75,w128,w137,w303,w352,w870]⟩,⟨w395,0,136,6,[w24,w87,w342,w926,w984]⟩,⟨w932,24,139,6,[w167,w206,w404,w441,w669,w689]⟩]
def catalogPart10 : List (Bank) := [⟨w919,8,136,6,[w218,w407,w427,w479,w677,w685]⟩,⟨w882,8,137,5,[w185,w439,w547,w663,w699]⟩,⟨w395,0,136,5,[w24,w87,w342,w926,w1148]⟩,⟨w401,0,136,6,[w24,w55,w292,w352,w918,w921]⟩,⟨w1118,8,137,7,[w164,w188,w304,w430,w699,w845]⟩,⟨w534,24,139,6,[w180,w203,w288,w306,w796,w847]⟩,⟨w861,56,141,3,[w683,w684,w1213]⟩,⟨w879,8,136,5,[w185,w444,w541,w678,w685]⟩]
def catalogPart11 : List (Bank) := [⟨w786,0,136,5,[w22,w67,w506,w528,w620,w652]⟩,⟨w397,0,136,6,[w26,w80,w297,w342,w913,w924]⟩,⟨w949,0,136,7,[w46,w168,w218,w364,w695,w825,w1044]⟩,⟨w787,0,136,7,[w65,w507,w527,w624,w652,w767]⟩,⟨w532,32,139,5,[w203,w302,w334,w850,w897]⟩,⟨w1122,8,136,7,[w149,w163,w188,w305,w354,w700,w858]⟩,⟨w837,0,138,5,[w52,w477,w579,w620,w689,w829]⟩,⟨w940,0,138,6,[w134,w194,w514,w689,w1045]⟩]
def catalogPart12 : List (Bank) := [⟨w886,8,136,6,[w183,w185,w438,w650,w700]⟩,⟨w728,8,136,3,[w641,w708,w1217]⟩,⟨w837,0,138,4,[w477,w514,w785,w823]⟩,⟨w787,0,136,7,[w22,w29,w507,w527,w624,w652]⟩,⟨w1099,56,141,7,[w272,w304,w659,w699,w1008]⟩,⟨w1100,40,141,7,[w272,w312,w315,w631,w700]⟩,⟨w557,0,136,8,[w73,w137,w172,w212,w303,w344]⟩,⟨w1074,8,136,7,[w119,w199,w201,w305,w648,w817,w1021]⟩]
def catalogPart13 : List (Bank) := [⟨w879,8,136,6,[w185,w444,w678,w685,w1097]⟩,⟨w931,24,139,5,[w167,w402,w442,w670,w909]⟩,⟨w532,32,139,5,[w204,w302,w334,w796,w850]⟩,⟨w448,64,141,3,[w300,w336,w1207]⟩,⟨w434,0,137,6,[w71,w124,w141,w306,w887,w1105]⟩,⟨w882,8,137,5,[w173,w185,w446,w663,w699]⟩,⟨w395,0,136,5,[w24,w87,w292,w342,w928]⟩,⟨w1100,40,141,7,[w272,w305,w315,w631,w711]⟩]
def catalogPart14 : List (Bank) := [⟨w557,0,136,7,[w73,w212,w236,w303,w344,w757,w834]⟩,⟨w449,40,141,4,[w287,w958,w978]⟩,⟨w100,0,136,4,[w21,w1156,w1188]⟩,⟨w820,8,136,6,[w117,w128,w492,w676,w679,w685]⟩,⟨w554,0,137,7,[w77,w136,w171,w251,w302,w758]⟩,⟨w1118,8,137,7,[w188,w281,w304,w430,w659,w699]⟩,⟨w436,0,136,7,[w75,w124,w303,w342,w869,w1126]⟩,⟨w786,0,136,5,[w22,w67,w506,w528,w652,w653]⟩]
def catalogPart15 : List (Bank) := [⟨w1031,8,136,5,[w257,w295,w351,w667,w968]⟩,⟨w396,0,136,6,[w24,w83,w292,w344,w915,w925]⟩,⟨w1145,24,140,7,[w164,w272,w304,w445,w658,w699]⟩,⟨w954,0,137,8,[w42,w138,w365,w371,w624,w704]⟩,⟨w1122,8,136,8,[w149,w163,w305,w354,w647,w700]⟩,⟨w764,24,139,4,[w598,w646,w702]⟩,⟨w839,0,136,7,[w48,w135,w475,w528,w620,w695]⟩,⟨w1033,8,136,7,[w278,w354,w667,w691,w1002]⟩]
def catalogPart16 : List (Bank) := [⟨w793,0,136,7,[w10,w58,w107,w520,w620,w680]⟩,⟨w787,0,136,7,[w22,w527,w624,w652,w776]⟩,⟨w1074,8,136,8,[w119,w128,w305,w352,w648,w700]⟩,⟨w949,0,136,8,[w46,w135,w168,w218,w624,w695]⟩,⟨w931,24,139,5,[w167,w205,w402,w442,w617]⟩,⟨w1119,0,137,7,[w162,w175,w188,w306,w430,w632,w710]⟩,⟨w883,0,137,6,[w175,w185,w437,w548,w622,w721]⟩,⟨w879,8,136,5,[w603,w678,w685,w1216]⟩]
def catalogPart17 : List (Bank) := [⟨w879,8,136,5,[w603,w678,w685,w1227]⟩,⟨w1002,72,142,4,[w567,w627,w667]⟩,⟨w1072,16,140,7,[w270,w305,w314,w629,w712]⟩,⟨w1072,16,140,7,[w270,w313,w314,w629,w700]⟩,⟨w1040,8,137,5,[w271,w368,w545,w661,w699]⟩,⟨w954,0,137,7,[w138,w175,w371,w624,w1037,w1063]⟩,⟨w745,8,138,3,[w683,w684,w1212]⟩,⟨w454,40,141,5,[w301,w329,w964]⟩]
def catalogPart18 : List (Bank) := [⟨w436,0,136,6,[w75,w124,w303,w342,w888,w936]⟩,⟨w101,0,136,5,[w28,w92,w1187]⟩,⟨w837,0,138,5,[w134,w495,w514,w620,w689]⟩,⟨w932,24,139,6,[w403,w441,w586,w670,w689]⟩,⟨w839,0,136,7,[w48,w460,w475,w620,w695,w1128]⟩,⟨w554,0,137,7,[w136,w171,w302,w758,w1027,w1165]⟩,⟨w1101,48,141,7,[w272,w312,w315,w631,w704]⟩,⟨w261,0,136,7,[w47,w133,w165,w218,w224,w1044]⟩]
def catalogPart19 : List (Bank) := [⟨w787,0,136,7,[w22,w65,w527,w596,w624]⟩,⟨w788,0,136,7,[w22,w67,w526,w630,w652]⟩,⟨w532,32,139,5,[w171,w203,w340,w796,w850]⟩,⟨w401,0,136,6,[w24,w55,w292,w361,w917,w921]⟩,⟨w435,0,137,6,[w41,w136,w302,w885,w1117]⟩,⟨w879,8,136,5,[w166,w185,w426,w444,w617]⟩,⟨w535,32,139,6,[w206,w302,w332,w334,w797,w844]⟩,⟨w791,0,137,5,[w62,w512,w524,w620,w672]⟩]
def catalogPart20 : List (Bank) := [⟨w1031,8,136,5,[w280,w351,w549,w667,w694]⟩,⟨w396,0,136,6,[w24,w83,w87,w292,w344,w925]⟩,⟨w1100,40,141,7,[w272,w305,w315,w609,w700]⟩,⟨w839,0,136,6,[w135,w460,w620,w695,w784]⟩,⟨w1073,8,137,7,[w118,w128,w304,w482,w660,w699]⟩,⟨w433,0,137,6,[w78,w302,w889,w977,w1105]⟩,⟨w396,0,136,7,[w83,w292,w344,w377,w914,w925]⟩,⟨w396,0,136,7,[w24,w83,w292,w344,w914,w983]⟩]
def catalogPart21 : List (Bank) := [⟨w433,0,137,6,[w78,w124,w136,w302,w1164]⟩,⟨w839,0,136,7,[w48,w135,w460,w620,w695,w830]⟩,⟨w786,0,136,7,[w22,w506,w620,w652,w777]⟩,⟨w1122,8,136,6,[w163,w305,w647,w1022,w1084]⟩,⟨w367,0,136,4,[w328,w351,w947,w965]⟩,⟨w949,0,136,6,[w46,w218,w695,w825,w929]⟩,⟨w395,0,136,6,[w87,w292,w342,w913,w926]⟩,⟨w395,0,136,6,[w24,w292,w342,w913,w926]⟩]
def catalogPart22 : List (Bank) := [⟨w931,24,139,6,[w167,w205,w402,w442,w670]⟩,⟨w841,0,137,7,[w44,w138,w463,w473,w620,w704]⟩,⟨w1073,8,137,7,[w118,w202,w304,w494,w660,w699]⟩,⟨w532,32,139,6,[w171,w203,w302,w796,w850]⟩,⟨w1145,24,140,7,[w164,w272,w304,w316,w699,w845]⟩,⟨w839,0,136,7,[w48,w125,w153,w460,w620,w695]⟩,⟨w787,0,136,7,[w22,w67,w507,w624,w652]⟩,⟨w98,0,136,3,[w97,w1192]⟩]
def catalogPart23 : List (Bank) := [⟨w436,0,136,7,[w75,w124,w137,w303,w393,w888]⟩,⟨w820,8,136,6,[w128,w480,w492,w543,w679,w685]⟩,⟨w1085,0,137,7,[w138,w192,w381,w463,w630,w704,w818]⟩,⟨w1118,8,137,6,[w173,w430,w659,w699,w997]⟩,⟨w940,0,138,6,[w134,w194,w408,w514,w624,w689]⟩,⟨w1040,8,137,4,[w271,w999,w1201]⟩,⟨w448,64,141,3,[w300,w958]⟩,⟨w433,0,137,6,[w78,w124,w136,w284,w889]⟩]
def catalogPart24 : List (Bank) := [⟨w753,8,137,5,[w13,w566,w699,w747]⟩,⟨w1075,24,139,7,[w200,w266,w314,w489,w644,w704]⟩,⟨w554,0,137,7,[w136,w212,w251,w302,w758,w1027]⟩,⟨w787,0,136,7,[w22,w65,w507,w625,w652]⟩,⟨w793,0,136,7,[w10,w26,w58,w520,w620,w738]⟩,⟨w949,0,136,8,[w46,w135,w373,w624,w695,w911]⟩,⟨w840,0,136,7,[w45,w128,w135,w462,w474,w639,w695]⟩,⟨w557,0,136,7,[w242,w303,w344,w727,w757,w1039]⟩]
def catalogPart25 : List (Bank) := [⟨w949,0,136,7,[w46,w135,w218,w364,w695,w854,w1044]⟩,⟨w1119,0,137,7,[w175,w306,w430,w632,w710,w878]⟩,⟨w820,8,136,6,[w117,w129,w481,w492,w676,w685]⟩,⟨w1003,16,142,5,[w556,w667,w694,w1215]⟩,⟨w557,0,136,7,[w73,w137,w172,w212,w239,w1048]⟩,⟨w469,40,136,5,[w301,w343,w836,w1086]⟩,⟨w254,0,136,5,[w93,w133,w165,w252]⟩,⟨w377,16,139,4,[w285,w956,w984]⟩]
def catalogPart26 : List (Bank) := [⟨w255,0,136,6,[w74,w133,w165,w212,w1028,w1048]⟩,⟨w813,8,138,6,[w494,w495,w581,w682,w684]⟩,⟨w754,0,137,6,[w13,w15,w561,w618,w704]⟩,⟨w106,0,137,4,[w23,w1157,w1186]⟩,⟨w786,0,136,7,[w67,w528,w531,w620,w652]⟩,⟨w436,0,136,7,[w75,w124,w137,w303,w888,w936]⟩,⟨w729,8,136,4,[w603,w641,w707]⟩,⟨w787,0,136,7,[w22,w65,w527,w625,w652]⟩]
def catalogPart27 : List (Bank) := [⟨w949,0,136,8,[w46,w135,w218,w624,w695,w1044]⟩,⟨w1031,8,136,5,[w257,w280,w358,w667,w694]⟩,⟨w879,8,136,5,[w166,w185,w426,w444,w685,w726]⟩,⟨w433,0,137,5,[w78,w124,w387,w889,w1195]⟩,⟨w433,0,137,6,[w78,w136,w302,w1135]⟩,⟨w1074,8,136,7,[w119,w128,w201,w305,w352,w648,w893]⟩,⟨w787,0,136,6,[w22,w527,w528,w624,w783]⟩,⟨w450,48,141,4,[w287,w302,w958]⟩]
def catalogPart28 : List (Bank) := [⟨w728,8,136,3,[w605,w708]⟩,⟨w862,40,141,4,[w578,w621,w685]⟩,⟨w745,8,138,3,[w577,w683]⟩,⟨w861,56,141,3,[w578,w684]⟩,⟨w554,0,137,7,[w77,w148,w171,w302,w758,w1027]⟩,⟨w745,8,138,3,[w578,w684]⟩,⟨w436,0,136,7,[w75,w124,w137,w303,w349,w869]⟩,⟨w1193,24,139,8,[w114,w162,w306,w316,w643,w704]⟩]
def catalogPart29 : List (Bank) := [⟨w786,0,136,6,[w67,w506,w620,w652,w767]⟩,⟨w1058,0,137,7,[w25,w296,w385,w512,w630,w672]⟩,⟨w788,0,136,7,[w22,w63,w526,w528,w630,w652]⟩,⟨w879,8,136,5,[w166,w426,w444,w678,w874]⟩,⟨w261,0,136,6,[w47,w133,w165,w224,w1030,w1044]⟩,⟨w1054,24,139,6,[w276,w565,w672,w687,w1004]⟩,⟨w1054,24,139,6,[w314,w565,w672,w687,w966]⟩,⟨w397,0,136,6,[w26,w80,w297,w342,w913,w926]⟩]
def catalogPart30 : List (Bank) := [⟨w1085,0,137,7,[w128,w138,w381,w463,w630,w704,w885]⟩,⟨w1119,0,137,7,[w175,w188,w430,w632,w710,w1015]⟩,⟨w557,0,136,7,[w73,w137,w214,w303,w344,w727]⟩,⟨w840,0,136,7,[w45,w135,w474,w639,w695,w1112]⟩,⟨w396,0,136,6,[w24,w83,w292,w344,w925,w1149]⟩,⟨w436,0,136,7,[w75,w124,w303,w342,w888,w1126]⟩,⟨w557,0,136,7,[w73,w137,w172,w303,w344,w758]⟩,⟨w1031,8,136,4,[w257,w280,w1009,w1019]⟩]
def catalogPart31 : List (Bank) := [⟨w401,0,136,6,[w24,w87,w292,w352,w1158]⟩,⟨w533,16,139,6,[w172,w203,w288,w303,w796,w849]⟩,⟨w396,0,136,6,[w24,w83,w292,w344,w914,w925]⟩,⟨w535,32,139,7,[w171,w206,w209,w322,w797,w844]⟩,⟨w1071,24,140,6,[w271,w304,w660,w699,w1008]⟩,⟨w409,32,140,3,[w336,w979]⟩,⟨w882,8,137,6,[w185,w187,w439,w663,w699]⟩,⟨w729,8,136,4,[w560,w603,w641]⟩]
def catalogPart32 : List (Bank) := [⟨w764,24,139,4,[w563,w598,w646]⟩,⟨w1099,56,141,6,[w272,w315,w659,w699,w1011]⟩,⟨w949,0,136,8,[w46,w135,w364,w373,w624,w695]⟩,⟨w433,0,137,6,[w78,w158,w302,w889,w1105]⟩,⟨w532,32,139,6,[w171,w203,w334,w850,w897]⟩,⟨w397,0,136,7,[w26,w297,w342,w913,w924,w926]⟩,⟨w395,0,136,6,[w24,w342,w913,w926,w1148]⟩,⟨w396,0,136,7,[w24,w292,w344,w346,w914,w925]⟩]
def catalogPart33 : List (Bank) := [⟨w1017,8,137,5,[w294,w567,w698,w1000]⟩,⟨w433,0,137,6,[w78,w124,w136,w302,w1127]⟩,⟨w862,40,141,4,[w575,w578,w621]⟩,⟨w1002,72,142,4,[w567,w588,w627]⟩,⟨w786,0,136,6,[w22,w528,w620,w652,w777]⟩,⟨w1122,8,136,8,[w174,w188,w305,w354,w647,w700]⟩,⟨w1060,0,136,8,[w26,w53,w297,w352,w630,w680]⟩,⟨w376,32,139,4,[w290,w340,w957,w985]⟩]
def catalogPart34 : List (Bank) := [⟨w375,32,139,3,[w956,w986,w1222]⟩,⟨w931,24,139,6,[w402,w670,w689,w1096]⟩,⟨w554,0,137,7,[w77,w302,w758,w1027,w1106]⟩,⟨w838,0,138,6,[w134,w476,w494,w516,w637,w689]⟩,⟨w1085,0,137,7,[w128,w138,w192,w381,w463,w630,w779]⟩,⟨w840,0,136,7,[w135,w462,w474,w639,w695,w772]⟩,⟨w535,32,139,6,[w206,w302,w322,w798,w844,w900]⟩,⟨w819,8,136,5,[w117,w125,w478,w685,w1138]⟩]
def catalogPart35 : List (Bank) := [⟨w105,0,137,3,[w23,w94,w1206]⟩,⟨w397,0,136,6,[w26,w80,w298,w342,w924,w1150]⟩,⟨w863,40,141,5,[w581,w636,w685]⟩,⟨w256,0,136,7,[w69,w142,w212,w238,w1047]⟩,⟨w396,0,136,7,[w24,w292,w344,w925,w1149]⟩,⟨w1032,8,136,6,[w258,w279,w295,w352,w667,w693]⟩,⟨w536,16,139,7,[w206,w303,w316,w799,w843]⟩,⟨w1031,8,136,6,[w295,w667,w694,w1023]⟩]
def catalogPart36 : List (Bank) := [⟨w240,24,139,4,[w181,w203,w1066,w1090]⟩,⟨w375,32,139,3,[w290,w338]⟩,⟨w409,32,140,3,[w300,w336]⟩,⟨w433,0,137,6,[w78,w124,w136,w889,w977]⟩,⟨w829,24,139,5,[w485,w574,w689,w1139]⟩,⟨w1011,88,142,4,[w567,w661,w699]⟩,⟨w1099,56,141,6,[w272,w304,w315,w659,w1011]⟩,⟨w433,0,137,6,[w78,w302,w889,w928,w1105]⟩]
def catalogPart37 : List (Bank) := [⟨w554,0,137,7,[w77,w212,w302,w450,w758,w1027]⟩,⟨w436,0,136,7,[w124,w137,w303,w869,w888,w1107]⟩,⟨w433,0,137,6,[w78,w124,w136,w302,w928]⟩,⟨w1040,8,137,6,[w545,w661,w699,w1011]⟩,⟨w391,0,137,6,[w23,w91,w290,w291,w1157]⟩,⟨w436,0,136,7,[w75,w124,w137,w303,w888,w894]⟩,⟨w786,0,136,6,[w22,w67,w528,w652,w777]⟩,⟨w377,16,139,4,[w285,w292,w956]⟩]
def catalogPart38 : List (Bank) := [⟨w554,0,137,7,[w77,w136,w171,w758,w977,w1027]⟩,⟨w1085,0,137,7,[w40,w128,w192,w463,w704,w827,w992]⟩,⟨w534,24,139,6,[w180,w203,w288,w306,w796,w850]⟩,⟨w1085,0,137,7,[w128,w138,w192,w306,w630,w779,w1117]⟩,⟨w931,24,139,6,[w442,w670,w689,w1068]⟩,⟨w786,0,136,5,[w68,w506,w528,w620,w652]⟩,⟨w554,0,137,6,[w241,w251,w302,w758,w1027]⟩,⟨w745,8,138,3,[w683,w684,w1213]⟩]
def catalogPart39 : List (Bank) := [⟨w1118,8,137,6,[w188,w430,w699,w859,w997]⟩,⟨w1073,8,137,6,[w128,w304,w699,w803,w816]⟩,⟨w555,0,137,7,[w70,w143,w175,w212,w423,w1027]⟩,⟨w880,8,136,6,[w188,w443,w444,w544,w675,w685]⟩,⟨w398,0,136,7,[w26,w79,w299,w344,w923]⟩,⟨w812,8,138,5,[w495,w616,w684,w809]⟩,⟨w395,0,136,6,[w87,w342,w377,w926,w1148]⟩,⟨w788,0,136,6,[w22,w526,w528,w630,w780]⟩]
def catalogPart40 : List (Bank) := [⟨w839,0,136,6,[w135,w475,w528,w620,w784]⟩,⟨w533,16,139,6,[w203,w210,w288,w303,w849,w898]⟩,⟨w1118,8,137,7,[w281,w304,w609,w659,w699]⟩,⟨w395,0,136,6,[w24,w87,w342,w377]⟩,⟨w1031,8,136,6,[w351,w667,w694,w1002]⟩,⟨w767,16,139,4,[w562,w596,w619]⟩,⟨w263,0,137,7,[w43,w136,w171,w218,w225,w1043]⟩,⟨w534,24,139,7,[w175,w203,w306,w796,w847,w850]⟩]
def catalogPart41 : List (Bank) := [⟨w1099,56,141,6,[w271,w272,w315,w659,w975]⟩,⟨w532,32,139,6,[w171,w203,w456,w796,w850]⟩,⟨w532,32,139,6,[w171,w334,w796,w850,w959]⟩,⟨w1075,24,139,7,[w200,w266,w306,w314,w644,w903]⟩,⟨w421,32,139,5,[w302,w896,w977,w1141]⟩,⟨w907,24,140,5,[w446,w578,w683,w1098]⟩,⟨w737,8,137,4,[w569,w589,w666]⟩,⟨w792,0,137,7,[w25,w60,w523,w626,w672]⟩]
def catalogPart42 : List (Bank) := [⟨w498,32,140,5,[w336,w852,w958,w1095]⟩,⟨w554,0,137,7,[w77,w171,w212,w235,w758,w1027]⟩,⟨w821,8,137,6,[w125,w127,w491,w664,w699]⟩,⟨w401,0,136,7,[w55,w292,w352,w361,w917,w921]⟩,⟨w1073,8,137,7,[w128,w202,w304,w482,w699,w902]⟩,⟨w396,0,136,7,[w83,w292,w344,w346,w914,w925]⟩,⟨w786,0,136,6,[w22,w506,w528,w652,w1167]⟩,⟨w1101,48,141,7,[w272,w306,w315,w631,w711]⟩]
def catalogPart43 : List (Bank) := [⟨w395,0,136,6,[w292,w342,w913,w926,w942]⟩,⟨w1058,0,137,7,[w25,w59,w296,w512,w672,w988]⟩,⟨w554,0,137,7,[w77,w136,w171,w212,w1027,w1049]⟩,⟨w1073,8,137,7,[w118,w304,w482,w592,w660,w699]⟩,⟨w1073,8,137,7,[w118,w304,w482,w660,w699,w1133]⟩,⟨w395,0,136,6,[w24,w292,w342,w913,w1189]⟩,⟨w105,0,137,3,[w23,w1155]⟩,⟨w422,16,139,6,[w285,w303,w896,w906,w976]⟩]
def catalogPart44 : List (Bank) := [⟨w744,8,136,5,[w9,w588,w667,w741]⟩,⟨w788,0,136,7,[w22,w63,w526,w635,w652]⟩,⟨w787,0,136,7,[w22,w65,w527,w614,w652]⟩,⟨w767,16,139,4,[w562,w619,w652]⟩,⟨w112,0,136,5,[w7,w24,w111,w1189]⟩,⟨w1040,8,137,5,[w271,w304,w661,w1201,w1202]⟩,⟨w1074,8,136,7,[w119,w199,w201,w352,w417,w700,w995]⟩,⟨w532,32,139,5,[w171,w334,w500,w796,w850]⟩]
def catalogPart45 : List (Bank) := [⟨w554,0,137,7,[w77,w136,w212,w251,w302,w758]⟩,⟨w468,8,137,5,[w184,w848,w955,w1078]⟩,⟨w535,32,139,6,[w302,w334,w797,w844,w959]⟩,⟨w255,0,136,6,[w74,w133,w165,w216,w1028,w1048]⟩,⟨w880,8,136,6,[w428,w443,w678,w685,w1081]⟩,⟨w395,0,136,5,[w87,w292,w388,w913,w926]⟩,⟨w819,8,136,5,[w126,w478,w493,w679,w685,w808]⟩,⟨w840,0,136,7,[w45,w462,w474,w639,w695,w1121]⟩]
def catalogPart46 : List (Bank) := [⟨w532,32,139,6,[w302,w334,w796,w1093]⟩,⟨w788,0,136,6,[w22,w67,w509,w526,w610,w652]⟩,⟨w435,0,137,6,[w128,w136,w382,w885,w1113]⟩,⟨w1060,0,136,7,[w26,w227,w231,w352,w384,w680,w989]⟩,⟨w838,0,138,6,[w52,w134,w476,w615,w630,w689]⟩,⟨w535,32,139,6,[w206,w302,w334,w844,w900]⟩,⟨w396,0,136,7,[w24,w344,w914,w925,w984]⟩,⟨w881,0,136,6,[w185,w426,w440,w622,w695,w723]⟩]
def catalogPart47 : List (Bank) := [⟨w98,0,136,3,[w1154,w1192,w1229]⟩,⟨w471,8,136,6,[w184,w305,w343,w833,w851,w974]⟩,⟨w753,8,137,5,[w13,w591,w665,w1201]⟩,⟨w1118,8,137,6,[w188,w281,w430,w699,w997]⟩,⟨w1118,8,137,6,[w188,w304,w845,w1083]⟩,⟨w554,0,137,6,[w77,w136,w302,w927,w928,w1027]⟩,⟨w819,8,136,5,[w126,w478,w604,w679,w685]⟩,⟨w396,0,136,6,[w30,w83,w292,w344,w914,w926]⟩]
def catalogPart48 : List (Bank) := [⟨w949,0,136,7,[w135,w168,w218,w364,w407,w624,w783]⟩,⟨w395,0,136,5,[w24,w292,w342,w913,w987]⟩,⟨w1073,8,137,7,[w118,w128,w304,w482,w566,w660]⟩,⟨w1119,0,137,7,[w175,w188,w306,w632,w710,w878]⟩,⟨w949,0,136,7,[w135,w218,w364,w624,w783,w890]⟩,⟨w882,8,137,6,[w185,w663,w699,w867]⟩,⟨w396,0,136,7,[w24,w292,w344,w914,w1185]⟩,⟨w533,16,139,6,[w172,w210,w303,w334,w796,w849]⟩]
def catalogPart49 : List (Bank) := [⟨w787,0,136,6,[w22,w65,w508,w527,w654]⟩,⟨w886,8,136,6,[w185,w438,w553,w650,w740]⟩,⟨w933,16,139,6,[w205,w402,w440,w623,w695,w722]⟩,⟨w1033,8,136,6,[w278,w295,w354,w667,w691,w694]⟩,⟨w1032,8,136,6,[w258,w279,w295,w353,w667,w693]⟩,⟨w934,16,139,7,[w206,w403,w441,w640,w695]⟩,⟨w1032,8,136,6,[w279,w295,w352,w667,w693,w694]⟩,⟨w1032,8,136,6,[w279,w352,w550,w667,w694]⟩]
def catalogPart50 : List (Bank) := [⟨w788,0,136,6,[w63,w526,w528,w652,w762]⟩,⟨w161,0,136,5,[w125,w133,w1121,w1154]⟩,⟨w255,0,136,7,[w133,w165,w212,w1048,w1166]⟩,⟨w533,16,139,7,[w172,w288,w796,w849,w959]⟩,⟨w881,0,136,6,[w179,w185,w440,w542,w622,w695]⟩,⟨w533,16,139,7,[w203,w288,w303,w502,w849]⟩,⟨w1035,0,136,7,[w273,w297,w357,w632,w719]⟩,⟨w533,16,139,7,[w203,w303,w796,w849,w1064]⟩]
def catalogPart51 : List (Bank) := [⟨w557,0,136,8,[w137,w212,w303,w344,w757,w1029]⟩,⟨w880,8,136,7,[w188,w443,w675,w685,w862]⟩,⟨w1122,8,136,8,[w163,w305,w354,w647,w700,w876]⟩,⟨w557,0,136,7,[w73,w137,w172,w212,w239,w303]⟩,⟨w436,0,136,6,[w75,w137,w303,w342,w926,w928]⟩,⟨w1073,8,137,7,[w118,w494,w611,w660,w699]⟩,⟨w1032,8,136,6,[w295,w352,w571,w667,w694]⟩,⟨w787,0,136,7,[w65,w527,w594,w624,w652]⟩]
def catalogPart52 : List (Bank) := [⟨w730,8,136,5,[w641,w706,w1219]⟩,⟨w882,8,137,5,[w187,w430,w439,w663,w699]⟩,⟨w1119,0,137,7,[w162,w188,w306,w430,w632,w710,w856]⟩,⟨w840,0,136,7,[w45,w128,w135,w474,w639,w695,w1116]⟩,⟨w554,0,137,7,[w77,w171,w302,w758,w1027,w1049]⟩,⟨w763,24,139,3,[w599,w703]⟩,⟨w763,24,139,3,[w562,w646]⟩,⟨w786,0,136,6,[w0,w22,w67,w506,w652]⟩]
def catalogPart53 : List (Bank) := [⟨w1000,88,142,3,[w567,w666]⟩,⟨w448,64,141,3,[w958,w979]⟩,⟨w735,8,137,3,[w567,w666]⟩,⟨w1000,88,142,3,[w591,w698]⟩,⟨w375,32,139,3,[w290,w956]⟩,⟨w1054,24,139,6,[w267,w276,w314,w687,w981]⟩,⟨w534,24,139,7,[w175,w203,w288,w796,w847,w850]⟩,⟨w433,0,137,6,[w78,w124,w136,w889,w1195]⟩]
def catalogPart54 : List (Bank) := [⟨w433,0,137,6,[w78,w124,w136,w412,w889]⟩,⟨w532,32,139,6,[w171,w204,w334,w796,w850]⟩,⟨w1071,24,140,6,[w271,w283,w314,w660,w699]⟩,⟨w810,24,140,3,[w577,w683]⟩,⟨w554,0,137,7,[w77,w136,w171,w758,w1027,w1051]⟩,⟨w532,32,139,6,[w203,w302,w796,w850,w897]⟩,⟨w872,8,138,5,[w446,w578,w683,w1098]⟩,⟨w1099,56,141,6,[w272,w304,w319,w659,w699]⟩]
def catalogPart55 : List (Bank) := [⟨w882,8,137,6,[w185,w439,w446,w663,w699]⟩,⟨w873,8,138,6,[w445,w446,w581,w682,w684]⟩,⟨w812,8,138,5,[w495,w578,w683,w1144]⟩,⟨w791,0,137,6,[w61,w524,w531,w620,w672]⟩,⟨w788,0,136,7,[w63,w509,w526,w635,w652]⟩,⟨w554,0,137,7,[w77,w213,w302,w758,w1027]⟩,⟨w837,0,138,6,[w134,w477,w495,w514,w689]⟩,⟨w395,0,136,6,[w292,w342,w913,w926,w987]⟩]
def catalogPart56 : List (Bank) := [⟨w401,0,136,7,[w24,w292,w352,w361,w917,w921]⟩,⟨w791,0,137,6,[w25,w512,w524,w672,w1171]⟩,⟨w535,32,139,7,[w171,w206,w302,w798,w844]⟩,⟨w375,32,139,3,[w338,w986]⟩,⟨w436,0,136,7,[w137,w151,w303,w342,w869,w888]⟩,⟨w436,0,136,7,[w137,w303,w342,w413,w869,w888]⟩,⟨w395,0,136,6,[w24,w292,w342,w913,w928]⟩,⟨w433,0,137,6,[w78,w124,w136,w302,w906]⟩]
def catalogPart57 : List (Bank) := [⟨w554,0,137,7,[w77,w136,w171,w212,w800,w1027]⟩,⟨w1073,8,137,7,[w118,w271,w304,w482,w660,w699]⟩,⟨w390,0,137,5,[w94,w290,w375,w1155]⟩,⟨w436,0,136,7,[w124,w137,w156,w303,w342,w869]⟩,⟨w791,0,137,6,[w25,w512,w531,w620,w672]⟩,⟨w102,0,136,4,[w21,w88,w1183]⟩,⟨w1056,16,139,7,[w267,w274,w297,w629,w680,w1001]⟩,⟨w1056,16,139,7,[w267,w274,w314,w629,w718]⟩]
def catalogPart58 : List (Bank) := [⟨w839,0,136,7,[w48,w135,w475,w620,w695,w812]⟩,⟨w533,16,139,7,[w180,w203,w303,w796,w849]⟩,⟨w786,0,136,6,[w67,w68,w528,w620,w652]⟩,⟨w401,0,136,7,[w55,w292,w352,w918,w921]⟩,⟨w787,0,136,7,[w22,w67,w527,w624,w652]⟩,⟨w255,0,136,7,[w133,w196,w212,w1048]⟩,⟨w436,0,136,7,[w75,w124,w137,w303,w889]⟩,⟨w401,0,136,6,[w24,w55,w292,w917,w921,w948]⟩]
def catalogPart59 : List (Bank) := [⟨w788,0,136,6,[w22,w63,w509,w526,w607,w652]⟩,⟨w1074,8,136,7,[w119,w128,w199,w201,w305,w901,w1021]⟩,⟨w820,8,136,6,[w117,w128,w480,w492,w685,w1138]⟩,⟨w395,0,136,5,[w24,w87,w292,w348,w913,w926]⟩,⟨w1122,8,136,7,[w149,w163,w188,w270,w354,w700,w994]⟩,⟨w949,0,136,7,[w46,w135,w218,w364,w373,w854,w911]⟩,⟨w468,8,137,5,[w184,w304,w848,w852,w1197]⟩,⟨w949,0,136,7,[w46,w135,w220,w364,w373,w697]⟩]
def catalogPart60 : List (Bank) := [⟨w954,0,137,7,[w42,w138,w221,w371,w624,w1037]⟩,⟨w1040,8,137,6,[w271,w368,w545,w661,w1011]⟩,⟨w1073,8,137,6,[w128,w202,w304,w482,w497,w699]⟩,⟨w949,0,136,7,[w46,w168,w218,w364,w373,w825,w911]⟩,⟨w954,0,137,7,[w42,w175,w218,w371,w431,w624,w1037]⟩,⟨w954,0,137,7,[w42,w175,w218,w371,w431,w704,w826]⟩,⟨w434,0,137,6,[w71,w124,w141,w414,w887,w1105]⟩,⟨w434,0,137,6,[w71,w124,w141,w887,w1110]⟩]
def catalogPart61 : List (Bank) := [⟨w839,0,136,6,[w48,w153,w460,w475,w696]⟩,⟨w435,0,137,6,[w41,w155,w302,w885,w1117]⟩,⟨w949,0,136,7,[w46,w218,w234,w364,w373,w695,w825]⟩,⟨w920,8,137,6,[w218,w406,w431,w662,w699]⟩,⟨w557,0,136,7,[w73,w303,w344,w727,w757,w1039]⟩,⟨w535,32,139,6,[w171,w206,w302,w322,w501,w844]⟩,⟨w261,0,136,6,[w133,w165,w218,w252,w1030,w1044]⟩,⟨w788,0,136,6,[w22,w67,w509,w526,w596,w630]⟩]
def catalogPart62 : List (Bank) := [⟨w152,0,138,4,[w96,w134,w1123,w1163]⟩,⟨w788,0,136,6,[w22,w509,w526,w630,w652,w1167]⟩,⟨w532,32,139,5,[w171,w302,w334,w796,w850,w959]⟩,⟨w535,32,139,6,[w171,w209,w302,w322,w798,w844]⟩,⟨w535,32,139,6,[w171,w302,w322,w798,w844,w971]⟩,⟨w535,32,139,6,[w171,w302,w322,w798,w844,w1067]⟩,⟨w787,0,136,6,[w22,w67,w507,w527,w654]⟩,⟨w1101,48,141,6,[w276,w312,w315,w631,w704]⟩]
def catalogPart63 : List (Bank) := [⟨w864,48,141,5,[w621,w689,w1214]⟩,⟨w395,0,136,5,[w24,w89,w292,w342,w913,w926]⟩,⟨w401,0,136,6,[w56,w292,w361,w917,w921]⟩,⟨w396,0,136,6,[w84,w292,w346,w914,w925]⟩,⟨w1073,8,137,6,[w118,w128,w304,w494,w717]⟩,⟨w395,0,136,5,[w24,w87,w292,w342,w913,w1189]⟩,⟨w397,0,136,6,[w26,w80,w298,w342,w913,w926]⟩,⟨w788,0,136,6,[w22,w63,w509,w635,w652,w1179]⟩]
def catalogPart64 : List (Bank) := [⟨w788,0,136,6,[w22,w63,w509,w635,w652,w769]⟩,⟨w395,0,136,5,[w24,w87,w348,w913,w1183]⟩,⟨w840,0,136,7,[w45,w135,w462,w639,w695,w1121]⟩,⟨w554,0,137,6,[w77,w136,w212,w889,w1027,w1051]⟩,⟨w879,8,136,5,[w186,w426,w603,w678,w685]⟩,⟨w1073,8,137,6,[w128,w304,w494,w699,w803]⟩,⟨w1073,8,137,6,[w304,w482,w699,w803,w1133]⟩,⟨w433,0,137,6,[w78,w302,w421,w1105]⟩]
def catalogPart65 : List (Bank) := [⟨w919,8,136,6,[w218,w219,w399,w685,w807]⟩,⟨w788,0,136,6,[w22,w67,w509,w604,w630,w652]⟩,⟨w840,0,136,7,[w48,w135,w462,w526,w630,w695]⟩,⟨w949,0,136,7,[w135,w218,w220,w364,w624,w783]⟩,⟨w949,0,136,7,[w135,w218,w364,w624,w783,w866]⟩,⟨w822,8,136,6,[w119,w490,w491,w651,w739]⟩,⟨w1074,8,136,7,[w119,w201,w202,w352,w700,w995]⟩,⟨w1074,8,136,7,[w119,w128,w201,w305,w352,w893,w901]⟩]
def catalogPart66 : List (Bank) := [⟨w401,0,136,6,[w24,w55,w292,w361,w918,w921]⟩,⟨w1056,16,139,6,[w267,w274,w318,w629,w718]⟩,⟨w1074,8,136,7,[w119,w201,w305,w352,w648,w817,w893]⟩,⟨w840,0,136,7,[w45,w135,w474,w639,w695,w1111]⟩,⟨w949,0,136,7,[w46,w135,w218,w373,w461,w624,w1036]⟩,⟨w880,8,136,6,[w188,w443,w583,w678,w685]⟩,⟨w557,0,136,7,[w73,w137,w212,w303,w458,w757,w1029]⟩,⟨w879,8,136,6,[w444,w678,w685,w1082]⟩]
def catalogPart67 : List (Bank) := [⟨w949,0,136,7,[w46,w168,w218,w373,w427,w624,w1036]⟩,⟨w839,0,136,6,[w48,w125,w475,w540,w696]⟩,⟨w1032,8,136,6,[w258,w279,w352,w550,w667,w693]⟩,⟨w839,0,136,7,[w48,w475,w528,w540,w620,w695]⟩,⟨w949,0,136,7,[w46,w168,w218,w373,w521,w695,w825]⟩,⟨w436,0,136,6,[w75,w124,w303,w424,w888,w1107]⟩,⟨w787,0,136,6,[w65,w527,w528,w652,w760]⟩,⟨w768,16,139,5,[w563,w623,w722,w1225]⟩]
def catalogPart68 : List (Bank) := [⟨w398,0,136,7,[w36,w79,w299,w344,w923]⟩,⟨w499,16,140,6,[w288,w851,w958,w1094]⟩,⟨w1146,16,140,7,[w272,w443,w633,w700,w991]⟩,⟨w436,0,136,6,[w124,w303,w342,w888,w905,w936]⟩,⟨w949,0,136,7,[w135,w168,w218,w373,w521,w624,w783]⟩,⟨w436,0,136,6,[w137,w156,w303,w342,w888,w916]⟩,⟨w839,0,136,6,[w135,w475,w620,w784,w1115]⟩,⟨w536,16,139,7,[w206,w303,w333,w799,w843]⟩]
def catalogPart69 : List (Bank) := [⟨w113,0,136,6,[w8,w24,w110,w1185]⟩,⟨w1035,0,136,7,[w273,w326,w632,w680,w1020]⟩,⟨w794,0,136,7,[w108,w519,w624,w680,w781]⟩,⟨w934,16,139,7,[w206,w405,w633,w695,w1087]⟩,⟨w1074,8,136,7,[w119,w128,w202,w305,w352,w715]⟩,⟨w787,0,136,6,[w22,w65,w530,w625,w652]⟩,⟨w1073,8,137,7,[w118,w304,w416,w494,w660,w699]⟩,⟨w554,0,137,7,[w77,w136,w212,w302,w532,w1106]⟩]
def catalogPart70 : List (Bank) := [⟨w397,0,136,6,[w35,w80,w297,w342,w379]⟩,⟨w841,0,137,6,[w44,w138,w473,w617,w620,w1117]⟩,⟨w846,0,136,7,[w39,w139,w457,w472,w620,w742,w743]⟩,⟨w1122,8,136,6,[w149,w163,w188,w270,w994,w1022]⟩,⟨w555,0,137,7,[w70,w138,w212,w284,w307,w756,w1027]⟩,⟨w1122,8,136,6,[w149,w163,w188,w994,w1022,w1025]⟩,⟨w261,0,136,6,[w47,w133,w224,w233,w1030,w1044]⟩,⟨w1073,8,137,6,[w128,w304,w482,w617,w699,w803]⟩]
def catalogPart71 : List (Bank) := [⟨w1153,8,137,7,[w173,w222,w304,w400,w699,w802,w811]⟩,⟨w919,8,136,6,[w218,w399,w685,w807,w862]⟩,⟨w557,0,136,7,[w73,w242,w303,w344,w757,w1029]⟩,⟨w949,0,136,6,[w168,w218,w373,w521,w783,w825]⟩,⟨w447,0,136,7,[w20,w75,w128,w137,w303,w352,w884]⟩,⟨w949,0,136,6,[w168,w218,w373,w783,w825,w832]⟩,⟨w840,0,136,7,[w45,w135,w526,w639,w695,w769]⟩,⟨w954,0,137,7,[w42,w431,w523,w624,w704,w771]⟩]
def catalogPart72 : List (Bank) := [⟨w1119,0,137,7,[w275,w306,w430,w632,w710,w1006]⟩,⟨w840,0,136,7,[w48,w135,w526,w630,w695,w769]⟩,⟨w395,0,136,7,[w292,w342,w913,w926]⟩,⟨w433,0,137,7,[w78,w124,w302,w889]⟩,⟨w786,0,136,7,[w22,w506,w528,w620]⟩,⟨w786,0,136,7,[w22,w67,w528,w620]⟩,⟨w786,0,136,7,[w67,w506,w528,w652]⟩,⟨w786,0,136,7,[w22,w67,w506,w652]⟩]
def catalogPart73 : List (Bank) := [⟨w819,8,136,7,[w117,w125,w478,w493]⟩,⟨w791,0,137,7,[w25,w61,w524,w620]⟩,⟨w532,32,139,7,[w171,w203,w796,w850]⟩,⟨w1054,24,139,7,[w267,w276,w314,w672]⟩,⟨w1054,24,139,7,[w276,w314,w672,w687]⟩,⟨w1071,24,140,7,[w271,w304,w314,w660]⟩,⟨w1071,24,140,7,[w271,w314,w660,w699]⟩,⟨w1099,56,141,7,[w272,w304,w315,w699]⟩]
def catalogPart74 : List (Bank) := [⟨w728,8,136,3,[w559,w605]⟩,⟨w791,0,137,6,[w1,w61,w524,w620,w672]⟩,⟨w395,0,136,6,[w3,w24,w342,w913,w926]⟩,⟨w864,48,141,4,[w578,w621,w689]⟩,⟨w1073,8,137,7,[w11,w118,w304,w482,w660,w699]⟩,⟨w819,8,136,6,[w117,w125,w478,w493,w575]⟩,⟨w819,8,136,6,[w117,w125,w478,w493,w582]⟩,⟨w821,8,137,6,[w118,w125,w491,w546,w699]⟩]
def catalogPart75 : List (Bank) := [⟨w770,24,139,4,[w562,w585,w688]⟩,⟨w791,0,137,6,[w25,w61,w524,w672,w774]⟩,⟨w1031,8,136,6,[w257,w280,w351,w588,w667]⟩,⟨w765,24,139,4,[w564,w597,w646]⟩,⟨w746,8,138,4,[w576,w581,w684]⟩,⟨w532,32,139,6,[w171,w203,w796,w850,w1065]⟩,⟨w532,32,139,6,[w171,w203,w796,w850,w959]⟩,⟨w1071,24,140,6,[w271,w304,w314,w566,w660]⟩]
def catalogPart76 : List (Bank) := [⟨w1071,24,140,6,[w271,w304,w314,w592,w699]⟩,⟨w1071,24,140,6,[w271,w304,w314,w660,w717]⟩,⟨w1040,8,137,6,[w271,w368,w545,w699]⟩,⟨w1040,8,137,6,[w271,w545,w661,w699,w1200]⟩,⟨w879,8,136,6,[w185,w426,w444,w575,w685]⟩,⟨w532,32,139,6,[w203,w334,w796,w850,w897]⟩,⟨w532,32,139,6,[w203,w302,w796,w850,w977]⟩,⟨w1099,56,141,6,[w272,w304,w315,w566,w659]⟩]
def catalogPart77 : List (Bank) := [⟨w1099,56,141,6,[w272,w304,w315,w593,w699]⟩,⟨w452,56,141,4,[w287,w304,w958]⟩,⟨w1099,56,141,6,[w272,w304,w315,w699,w716]⟩,⟨w882,8,137,6,[w185,w439,w547,w663]⟩,⟨w882,8,137,6,[w185,w439,w547,w699]⟩,⟨w1099,56,141,6,[w272,w315,w659,w699,w975]⟩,⟨w1055,24,139,7,[w268,w275,w316,w672,w687]⟩,⟨w791,0,137,6,[w61,w62,w524,w620,w672]⟩]
def catalogPart78 : List (Bank) := [⟨w99,0,136,4,[w95,w1154,w1191]⟩,⟨w554,0,137,7,[w77,w212,w302,w758,w850,w1027]⟩,⟨w1054,24,139,6,[w267,w296,w314,w687,w1005]⟩,⟨w736,8,137,4,[w568,w590,w666]⟩,⟨w395,0,136,6,[w87,w292,w348,w913,w926]⟩,⟨w821,8,137,6,[w125,w491,w546,w664]⟩,⟨w395,0,136,6,[w87,w292,w913,w926,w953]⟩,⟨w433,0,137,6,[w78,w124,w302,w889,w1127]⟩]
def catalogPart79 : List (Bank) := [⟨w390,0,137,5,[w94,w928,w986,w1155]⟩,⟨w498,32,140,5,[w169,w336,w448,w958]⟩,⟨w433,0,137,6,[w78,w302,w412,w889,w1105]⟩,⟨w787,0,136,7,[w65,w507,w527,w625,w652]⟩,⟨w532,32,139,6,[w171,w203,w334,w850,w852]⟩,⟨w532,32,139,6,[w171,w203,w334,w850,w959]⟩,⟨w732,0,136,4,[w559,w596,w618]⟩,⟨w1005,80,142,4,[w567,w585,w627]⟩]
def catalogPart80 : List (Bank) := [⟨w112,0,136,5,[w24,w1147,w1189,w1203]⟩,⟨w421,32,139,5,[w120,w302,w411,w977]⟩,⟨w395,0,136,6,[w24,w342,w348,w913,w926]⟩,⟨w395,0,136,6,[w24,w342,w913,w926,w1189]⟩,⟨w788,0,136,7,[w22,w67,w509,w526,w630]⟩,⟨w788,0,136,7,[w22,w67,w509,w526,w652]⟩,⟨w1054,24,139,6,[w276,w314,w672,w687,w981]⟩,⟨w1054,24,139,6,[w276,w314,w672,w687,w1013]⟩]
def catalogPart81 : List (Bank) := [⟨w535,32,139,7,[w171,w206,w322,w798,w844]⟩,⟨w788,0,136,7,[w22,w509,w526,w635,w652]⟩,⟨w261,0,136,7,[w133,w165,w224,w1030,w1044]⟩,⟨w396,0,136,7,[w24,w292,w344,w914,w925,w926]⟩,⟨w931,24,139,6,[w205,w442,w486,w670]⟩,⟨w931,24,139,6,[w205,w442,w486,w689]⟩,⟨w787,0,136,7,[w22,w507,w527,w625,w652]⟩,⟨w395,0,136,6,[w292,w342,w386,w913,w926]⟩]
def catalogPart82 : List (Bank) := [⟨w395,0,136,6,[w292,w342,w388,w913,w926]⟩,⟨w395,0,136,6,[w292,w342,w913,w926,w1189]⟩,⟨w395,0,136,6,[w292,w342,w913,w926,w1158]⟩,⟨w839,0,136,7,[w48,w135,w460,w493,w620,w695]⟩,⟨w255,0,136,7,[w74,w133,w165,w212,w1028,w1091]⟩,⟨w786,0,136,6,[w22,w67,w506,w615,w652]⟩,⟨w786,0,136,6,[w22,w67,w506,w652,w653]⟩,⟨w786,0,136,6,[w22,w67,w506,w652,w767]⟩]
def catalogPart83 : List (Bank) := [⟨w1073,8,137,7,[w118,w128,w304,w660,w699,w815]⟩,⟨w788,0,136,7,[w22,w63,w509,w630,w652,w1218]⟩,⟨w1058,0,137,7,[w25,w59,w512,w672,w922]⟩,⟨w1073,8,137,7,[w118,w304,w416,w482,w660,w699]⟩,⟨w841,0,137,7,[w44,w138,w620,w704,w1117]⟩,⟨w787,0,136,7,[w22,w65,w507,w624,w652,w1187]⟩,⟨w949,0,136,8,[w46,w135,w220,w364,w624,w695]⟩,⟨w1118,8,137,7,[w304,w430,w659,w699,w859]⟩]
def catalogPart84 : List (Bank) := [⟨w949,0,136,8,[w46,w135,w364,w624,w695,w866]⟩,⟨w1073,8,137,7,[w304,w482,w660,w699,w803]⟩,⟨w837,0,138,6,[w134,w495,w514,w620]⟩,⟨w395,0,136,6,[w24,w292,w342,w377,w913]⟩,⟨w1085,0,137,8,[w138,w381,w463,w630,w704]⟩,⟨w792,0,137,7,[w25,w61,w624,w672]⟩,⟨w879,8,136,6,[w185,w444,w446,w678,w685]⟩,⟨w436,0,136,7,[w75,w124,w137,w342,w888,w916]⟩]
def catalogPart85 : List (Bank) := [⟨w786,0,136,6,[w22,w67,w528,w596,w620]⟩,⟨w786,0,136,6,[w22,w67,w528,w615,w652]⟩,⟨w786,0,136,6,[w22,w67,w528,w620,w653]⟩,⟨w751,8,136,5,[w13,w575,w685,w750]⟩,⟨w436,0,136,7,[w75,w124,w137,w303,w418,w888]⟩,⟨w793,0,136,7,[w26,w58,w520,w620,w1152]⟩,⟨w1031,8,136,6,[w280,w351,w549,w694]⟩,⟨w1031,8,136,6,[w280,w351,w549,w667]⟩]
def catalogPart86 : List (Bank) := [⟨w395,0,136,6,[w24,w87,w342,w348,w926]⟩,⟨w1056,16,139,7,[w267,w274,w314,w330,w629,w680]⟩,⟨w436,0,136,7,[w75,w137,w303,w342,w418,w888]⟩,⟨w879,8,136,6,[w185,w444,w541,w678]⟩,⟨w879,8,136,6,[w185,w444,w541,w685]⟩,⟨w533,16,139,7,[w180,w203,w288,w796,w849]⟩,⟨w879,8,136,6,[w185,w186,w444,w678,w685]⟩,⟨w819,8,136,6,[w125,w493,w540,w679]⟩]
def catalogPart87 : List (Bank) := [⟨w819,8,136,6,[w125,w493,w540,w685]⟩,⟨w819,8,136,6,[w125,w126,w493,w679,w685]⟩,⟨w395,0,136,6,[w87,w292,w342,w926,w1148]⟩,⟨w395,0,136,6,[w87,w292,w342,w926,w1158]⟩,⟨w396,0,136,7,[w83,w292,w344,w915,w925]⟩,⟨w752,0,136,6,[w13,w16,w570,w618,w695]⟩,⟨w395,0,136,6,[w24,w292,w342,w926,w1148]⟩,⟨w786,0,136,6,[w22,w528,w620,w652,w1167]⟩]
def catalogPart88 : List (Bank) := [⟨w401,0,136,7,[w24,w292,w352,w918,w921]⟩,⟨w396,0,136,7,[w24,w292,w344,w915,w925]⟩,⟨w1074,8,136,8,[w119,w202,w305,w352,w648,w700]⟩,⟨w1074,8,136,8,[w119,w305,w352,w648,w700,w892]⟩,⟨w839,0,136,7,[w48,w135,w620,w695,w1115]⟩,⟨w395,0,136,5,[w20,w292,w388,w913,w926]⟩,⟨w436,0,136,7,[w20,w303,w342,w869,w888,w1135]⟩,⟨w786,0,136,5,[w22,w67,w506,w528,w595]⟩]
def catalogPart89 : List (Bank) := [⟨w1031,8,136,5,[w257,w280,w351,w945,w1009]⟩,⟨w1031,8,136,5,[w257,w280,w571,w667,w1009]⟩,⟨w1074,8,136,7,[w119,w128,w199,w201,w490,w648,w1021]⟩,⟨w395,0,136,5,[w24,w87,w913,w926,w951]⟩,⟨w840,0,136,7,[w45,w135,w462,w474,w522,w639,w695]⟩,⟨w261,0,136,6,[w47,w133,w165,w1030,w1044,w1059]⟩,⟨w435,0,137,6,[w41,w131,w136,w415,w885,w1113]⟩,⟨w435,0,137,6,[w41,w131,w136,w885,w1114]⟩]
def catalogPart90 : List (Bank) := [⟨w1017,8,137,5,[w283,w612,w666,w1010]⟩,⟨w932,24,139,6,[w206,w403,w441,w488,w670,w689]⟩,⟨w787,0,136,6,[w22,w65,w507,w527,w613,w652]⟩,⟨w954,0,137,7,[w42,w138,w218,w371,w464,w624,w1037]⟩,⟨w954,0,137,7,[w42,w138,w218,w371,w464,w704,w855]⟩,⟨w792,0,137,6,[w25,w60,w513,w523,w673]⟩,⟨w466,64,137,4,[w12,w184,w300,w842]⟩,⟨w256,0,136,7,[w69,w135,w177,w212,w217,w1028,w1047]⟩]
def catalogPart91 : List (Bank) := [⟨w1055,24,139,6,[w268,w275,w317,w672,w687]⟩,⟨w554,0,137,6,[w77,w136,w212,w758,w1051,w1106]⟩,⟨w555,0,137,7,[w70,w138,w215,w307,w756,w1027]⟩,⟨w535,32,139,6,[w209,w322,w797,w844,w960]⟩,⟨w469,40,136,5,[w301,w343,w836,w842,w1080]⟩,⟨w861,56,141,3,[w683,w684,w1212]⟩,⟨w535,32,139,6,[w209,w302,w334,w797,w844]⟩,⟨w535,32,139,6,[w302,w334,w797,w844,w1067]⟩]
def catalogPart92 : List (Bank) := [⟨w880,8,136,6,[w189,w428,w443,w678,w685]⟩,⟨w1099,56,141,5,[w315,w659,w969,w1011]⟩,⟨w555,0,137,7,[w70,w138,w178,w307,w756,w1027]⟩,⟨w554,0,137,6,[w77,w136,w503,w758,w1106]⟩,⟨w433,0,137,5,[w78,w124,w889,w1127,w1195]⟩,⟨w840,0,136,7,[w45,w154,w462,w474,w639,w695]⟩,⟨w436,0,136,6,[w75,w151,w349,w869,w888]⟩,⟨w433,0,137,5,[w78,w158,w302,w889,w1195]⟩]
def catalogPart93 : List (Bank) := [⟨w419,16,136,5,[w301,w342,w894,w895,w1131]⟩,⟨w433,0,137,5,[w78,w302,w412,w889,w1195]⟩,⟨w1071,24,140,5,[w304,w699,w962,w1008]⟩,⟨w554,0,137,6,[w77,w212,w235,w302,w758,w1079]⟩,⟨w534,24,139,6,[w203,w288,w796,w850,w973]⟩,⟨w434,0,137,7,[w33,w71,w124,w306,w887,w1105]⟩,⟨w787,0,136,6,[w65,w507,w527,w625,w652,w761]⟩,⟨w841,0,137,7,[w44,w125,w473,w482,w620,w704]⟩]
def catalogPart94 : List (Bank) := [⟨w554,0,137,6,[w77,w212,w302,w758,w1079,w1106]⟩,⟨w396,0,136,6,[w83,w292,w346,w389,w914,w925]⟩,⟨w920,8,137,6,[w218,w406,w483,w699,w804]⟩,⟨w534,24,139,6,[w203,w288,w339,w796,w850]⟩,⟨w532,32,139,5,[w204,w302,w334,w796,w977]⟩,⟨w532,32,139,5,[w204,w302,w334,w796,w985]⟩,⟨w940,0,138,6,[w51,w374,w515,w580,w624,w689]⟩,⟨w1193,24,139,7,[w114,w272,w306,w316,w643,w704]⟩]
def catalogPart95 : List (Bank) := [⟨w557,0,136,7,[w73,w242,w243,w303,w344,w727,w757]⟩,⟨w829,24,139,5,[w485,w599,w671,w1140]⟩,⟨w421,32,139,5,[w335,w896,w986,w1136]⟩,⟨w1145,24,140,6,[w304,w316,w699,w845,w1008]⟩,⟨w1073,8,137,7,[w202,w304,w546,w660,w699,w1133]⟩,⟨w435,0,137,6,[w128,w136,w302,w885,w902,w1117]⟩,⟨w467,0,137,5,[w184,w302,w850,w852,w1196]⟩,⟨w433,0,137,5,[w124,w302,w889,w906,w1195]⟩]
def catalogPart96 : List (Bank) := [⟨w159,0,136,4,[w116,w123,w1104,w1129]⟩,⟨w395,0,136,5,[w20,w292,w342,w913,w926]⟩,⟨w875,0,138,5,[w167,w442,w578,w724,w853]⟩,⟨w788,0,136,6,[w22,w67,w509,w526,w656]⟩,⟨w1041,0,137,6,[w14,w266,w369,w545,w628,w713]⟩,⟨w1101,48,141,6,[w266,w272,w321,w631,w711]⟩,⟨w261,0,136,6,[w133,w165,w224,w247,w1030,w1044]⟩,⟨w433,0,137,5,[w136,w158,w412,w889,w1105]⟩]
def catalogPart97 : List (Bank) := [⟨w261,0,136,6,[w133,w165,w224,w252,w1030,w1044]⟩,⟨w838,0,138,6,[w52,w134,w476,w518,w630,w689]⟩,⟨w765,24,139,4,[w597,w646,w701]⟩,⟨w555,0,137,7,[w77,w138,w175,w307,w756,w1027]⟩,⟨w931,24,139,5,[w205,w442,w486,w670,w909]⟩,⟨w534,24,139,6,[w180,w203,w288,w306,w847,w899]⟩,⟨w554,0,137,6,[w136,w197,w212,w302,w758,w1106]⟩,⟨w932,24,139,6,[w206,w404,w441,w488,w669,w689]⟩]
def catalogPart98 : List (Bank) := [⟨w532,32,139,5,[w203,w334,w500,w850,w897]⟩,⟨w1055,24,139,6,[w269,w275,w317,w672,w686]⟩,⟨w532,32,139,5,[w302,w334,w850,w897,w1070]⟩,⟨w532,32,139,5,[w203,w334,w850,w979]⟩,⟨w949,0,136,7,[w135,w218,w246,w364,w373,w695,w854]⟩,⟨w532,32,139,5,[w203,w302,w334,w410,w850]⟩,⟨w535,32,139,6,[w206,w302,w322,w798,w844,w1093]⟩,⟨w535,32,139,6,[w206,w302,w334,w798,w844]⟩]
def catalogPart99 : List (Bank) := [⟨w932,24,139,6,[w206,w404,w441,w669,w689,w690]⟩,⟨w1101,48,141,6,[w272,w312,w315,w631,w711]⟩,⟨w932,24,139,6,[w206,w404,w441,w670,w689]⟩,⟨w1101,48,141,6,[w276,w306,w315,w631,w711]⟩,⟨w535,32,139,6,[w302,w322,w798,w844,w967]⟩,⟨w932,24,139,6,[w404,w441,w587,w669,w689]⟩,⟨w1101,48,141,6,[w306,w315,w659,w704,w960]⟩,⟨w932,24,139,6,[w207,w404,w441,w669,w689]⟩]
def catalogPart100 : List (Bank) := [⟨w932,24,139,6,[w404,w441,w669,w689,w910]⟩,⟨w932,24,139,6,[w404,w441,w669,w689,w1067]⟩,⟨w788,0,136,6,[w64,w509,w526,w635,w652]⟩,⟨w1085,0,137,7,[w128,w145,w192,w465,w630,w704]⟩,⟨w837,0,138,5,[w146,w477,w579,w620,w689]⟩,⟨w837,0,138,5,[w146,w477,w615,w620,w689]⟩,⟨w557,0,136,7,[w147,w172,w250,w303,w344,w727,w757]⟩,⟨w787,0,136,6,[w66,w507,w527,w625,w652]⟩]
def catalogPart101 : List (Bank) := [⟨w931,24,139,5,[w167,w205,w574,w670,w1069]⟩,⟨w949,0,136,7,[w168,w218,w246,w364,w373,w695,w825]⟩,⟨w254,0,136,5,[w165,w211,w1026,w1052,w1120]⟩,⟨w433,0,137,5,[w124,w302,w387,w889,w1195]⟩,⟨w105,0,137,3,[w1155,w1190,w1206]⟩,⟨w436,0,136,6,[w151,w157,w303,w342,w869,w888]⟩,⟨w557,0,136,7,[w195,w242,w303,w344,w727,w757]⟩,⟨w532,32,139,5,[w302,w334,w502,w985]⟩]
def catalogPart102 : List (Bank) := [⟨w433,0,137,5,[w78,w124,w302,w906,w1195]⟩,⟨w554,0,137,6,[w77,w241,w302,w800,w1027]⟩,⟨w1058,0,137,6,[w25,w59,w296,w383,w512,w672]⟩,⟨w262,0,137,5,[w91,w136,w171,w211,w232]⟩,⟨w420,8,136,6,[w119,w124,w342,w891,w905,w1142]⟩,⟨w420,8,136,6,[w119,w124,w342,w891,w905,w1143]⟩,⟨w395,0,136,5,[w24,w87,w348,w913,w1189]⟩,⟨w557,0,136,7,[w73,w137,w172,w212,w350,w727,w1052]⟩]
def catalogPart103 : List (Bank) := [⟨w554,0,137,6,[w77,w136,w171,w212,w1049,w1053]⟩,⟨w1073,8,137,6,[w118,w282,w304,w482,w717]⟩,⟨w821,8,137,5,[w118,w495,w590,w664,w699]⟩,⟨w1073,8,137,6,[w118,w282,w482,w699,w998]⟩,⟨w838,0,138,6,[w50,w134,w606,w637,w689]⟩,⟨w433,0,137,5,[w78,w136,w302,w375,w1105]⟩,⟨w949,0,136,7,[w46,w135,w168,w364,w911,w1044]⟩,⟨w447,0,136,7,[w38,w132,w137,w337,w352,w870]⟩]
def catalogPart104 : List (Bank) := [⟨w555,0,137,7,[w70,w138,w175,w307,w758,w1027]⟩,⟨w1040,8,137,5,[w576,w661,w699,w999]⟩,⟨w1033,8,136,6,[w259,w280,w354,w667,w694]⟩,⟨w879,8,136,5,[w186,w426,w575,w678,w685]⟩,⟨w1031,8,136,5,[w257,w601,w667,w694]⟩,⟨w471,8,136,6,[w184,w305,w343,w833,w851,w978]⟩,⟨w787,0,136,6,[w22,w65,w507,w625,w652,w1179]⟩,⟨w792,0,137,6,[w25,w60,w530,w626,w672]⟩]
def catalogPart105 : List (Bank) := [⟨w792,0,137,6,[w25,w60,w624,w674,w1173]⟩,⟨w396,0,136,6,[w24,w83,w292,w344,w914,w1185]⟩,⟨w880,8,136,6,[w188,w428,w444,w678,w685]⟩,⟨w1099,56,141,6,[w272,w315,w659,w975,w1011]⟩,⟨w555,0,137,7,[w70,w138,w212,w307,w758,w1027]⟩,⟨w919,8,136,6,[w117,w219,w399,w604,w677,w685]⟩,⟨w882,8,137,5,[w446,w589,w663,w699]⟩,⟨w554,0,137,6,[w77,w136,w302,w927,w1106]⟩]
def catalogPart106 : List (Bank) := [⟨w1040,8,137,6,[w304,w545,w699,w962,w1200]⟩,⟨w554,0,137,7,[w77,w136,w302,w450,w1027]⟩,⟨w396,0,136,6,[w30,w83,w344,w914,w983]⟩,⟨w433,0,137,6,[w78,w302,w928,w977,w1105]⟩,⟨w395,0,136,5,[w87,w292,w388,w913,w1189]⟩,⟨w433,0,137,5,[w78,w302,w928,w1195]⟩,⟨w821,8,137,5,[w495,w664,w699,w805]⟩,⟨w555,0,137,7,[w70,w143,w178,w212,w306,w1027]⟩]
def catalogPart107 : List (Bank) := [⟨w103,0,136,5,[w32,w86,w1159,w1188]⟩,⟨w434,0,137,6,[w124,w138,w306,w889,w904,w1105]⟩,⟨w433,0,137,5,[w124,w136,w302,w906,w1195]⟩,⟨w433,0,137,5,[w124,w136,w906,w1105,w1127]⟩,⟨w838,0,138,6,[w52,w134,w494,w516,w630,w689]⟩,⟨w554,0,137,6,[w136,w212,w302,w800,w889,w1027]⟩,⟨w1119,0,137,7,[w164,w188,w311,w430,w632,w704]⟩,⟨w436,0,136,7,[w137,w303,w342,w869,w905,w1135]⟩]
def catalogPart108 : List (Bank) := [⟨w436,0,136,6,[w151,w303,w342,w869,w905]⟩,⟨w949,0,136,7,[w135,w168,w218,w364,w475,w624,w783]⟩,⟨w954,0,137,7,[w138,w175,w218,w374,w624,w782]⟩,⟨w1005,80,142,4,[w567,w627,w672]⟩,⟨w447,0,136,7,[w75,w128,w137,w337,w352,w870]⟩,⟨w839,0,136,6,[w135,w460,w528,w620,w784]⟩,⟨w435,0,137,6,[w78,w136,w302,w1113,w1164]⟩,⟨w949,0,136,7,[w135,w168,w364,w624,w783,w911]⟩]
def catalogPart109 : List (Bank) := [⟨w555,0,137,7,[w77,w138,w175,w306,w758,w1027]⟩,⟨w787,0,136,6,[w22,w67,w507,w604,w624,w652]⟩,⟨w554,0,137,6,[w136,w197,w212,w302,w1049]⟩,⟨w733,0,136,5,[w560,w622,w723,w1225]⟩,⟨w787,0,136,6,[w22,w507,w625,w652,w783]⟩,⟨w789,0,136,7,[w22,w65,w510,w527,w634,w652]⟩,⟨w554,0,137,6,[w77,w136,w197,w302,w1027]⟩,⟨w397,0,136,6,[w82,w297,w342,w913,w926]⟩]
def catalogPart110 : List (Bank) := [⟨w554,0,137,6,[w148,w171,w212,w302,w1049]⟩,⟨w829,24,139,5,[w121,w599,w671,w1140]⟩,⟨w837,0,138,5,[w579,w620,w689,w785]⟩,⟨w787,0,136,6,[w67,w507,w624,w652,w760]⟩,⟨w436,0,136,7,[w75,w124,w303,w342,w888,w891]⟩,⟨w401,0,136,6,[w24,w55,w292,w352,w392,w921]⟩,⟨w786,0,136,5,[w22,w67,w528,w759,w1168]⟩,⟨w1074,8,136,7,[w119,w128,w201,w305,w484,w648,w1021]⟩]
def catalogPart111 : List (Bank) := [⟨w822,8,136,6,[w119,w122,w125,w490,w651,w1130]⟩,⟨w401,0,136,6,[w24,w55,w292,w918,w921,w1174]⟩,⟨w401,0,136,6,[w24,w55,w292,w323,w921]⟩,⟨w401,0,136,6,[w24,w55,w352,w918,w921,w1151]⟩,⟨w1031,8,136,5,[w280,w351,w549,w694,w1019]⟩,⟨w1031,8,136,5,[w280,w351,w549,w667,w968]⟩,⟨w788,0,136,6,[w22,w63,w511,w526,w656]⟩,⟨w395,0,136,5,[w24,w87,w926,w953,w1148]⟩]
def catalogPart112 : List (Bank) := [⟨w1074,8,136,7,[w119,w128,w201,w352,w490,w648,w893]⟩,⟨w395,0,136,5,[w24,w87,w109,w342,w926]⟩,⟨w788,0,136,6,[w22,w63,w526,w635,w652,w775]⟩,⟨w261,0,136,6,[w47,w133,w165,w224,w1044,w1175]⟩,⟨w255,0,136,6,[w74,w133,w165,w216,w1048,w1166]⟩,⟨w1072,16,140,6,[w270,w305,w314,w629,w712,w982]⟩,⟨w261,0,136,6,[w47,w133,w165,w224,w1044,w1177]⟩,⟨w447,0,136,7,[w38,w137,w303,w363,w871,w884]⟩]
def catalogPart113 : List (Bank) := [⟨w820,8,136,6,[w117,w481,w492,w584,w676,w685]⟩,⟨w1046,8,136,6,[w270,w351,w539,w649,w748]⟩,⟨w1072,16,140,6,[w270,w313,w629,w700,w1012]⟩,⟨w730,8,136,4,[w601,w641,w706]⟩,⟨w1046,8,136,6,[w270,w351,w649,w939,w996]⟩,⟨w879,8,136,5,[w185,w444,w541,w617]⟩,⟨w879,8,136,5,[w185,w444,w541,w685,w1089]⟩,⟨w949,0,136,7,[w46,w135,w218,w373,w461,w695,w854]⟩]
def catalogPart114 : List (Bank) := [⟨w396,0,136,6,[w24,w83,w292,w346,w915,w925]⟩,⟨w396,0,136,6,[w24,w83,w292,w915,w925,w1161]⟩,⟨w886,8,136,6,[w185,w438,w538,w650,w740]⟩,⟨w396,0,136,6,[w24,w83,w344,w915,w925,w1149]⟩,⟨w1033,8,136,6,[w260,w278,w354,w667,w694]⟩,⟨w1100,40,141,6,[w271,w272,w320,w631,w700]⟩,⟨w1122,8,136,7,[w163,w188,w270,w305,w354,w647,w835]⟩,⟨w396,0,136,6,[w24,w83,w344,w925,w926,w1149]⟩]
def catalogPart115 : List (Bank) := [⟨w949,0,136,7,[w46,w135,w218,w373,w521,w695,w854]⟩,⟨w949,0,136,7,[w46,w135,w218,w234,w373,w624,w1036]⟩,⟨w879,8,136,5,[w185,w444,w678,w685,w749]⟩,⟨w1033,8,136,6,[w278,w295,w354,w668,w691]⟩,⟨w1033,8,136,6,[w278,w295,w354,w667,w692]⟩,⟨w396,0,136,6,[w24,w83,w292,w345,w925]⟩,⟨w1033,8,136,6,[w278,w295,w573,w691,w946]⟩,⟨w1122,8,136,7,[w163,w188,w305,w432,w647,w1022]⟩]
def catalogPart116 : List (Bank) := [⟨w396,0,136,6,[w24,w83,w289,w292,w925]⟩,⟨w557,0,136,7,[w73,w137,w212,w303,w458,w757,w1108]⟩,⟨w886,8,136,6,[w183,w185,w438,w650,w1076]⟩,⟨w1033,8,136,6,[w278,w295,w356,w667,w694]⟩,⟨w1122,8,136,7,[w163,w188,w305,w647,w835,w1022]⟩,⟨w396,0,136,6,[w24,w83,w293,w344,w925]⟩,⟨w396,0,136,6,[w24,w83,w344,w346,w925,w1149]⟩,⟨w1100,40,141,6,[w272,w312,w315,w631,w711]⟩]
def catalogPart117 : List (Bank) := [⟨w880,8,136,6,[w188,w429,w443,w675,w685]⟩,⟨w1033,8,136,6,[w278,w354,w551,w667,w694]⟩,⟨w880,8,136,6,[w188,w429,w443,w678,w685]⟩,⟨w1100,40,141,6,[w272,w315,w631,w711,w990]⟩,⟨w1122,8,136,7,[w163,w188,w354,w700,w858,w994]⟩,⟨w1100,40,141,6,[w280,w305,w315,w631,w711]⟩,⟨w1100,40,141,6,[w280,w312,w315,w631,w700]⟩,⟨w933,16,139,6,[w208,w402,w440,w623,w722]⟩]
def catalogPart118 : List (Bank) := [⟨w880,8,136,6,[w429,w443,w583,w675,w685]⟩,⟨w255,0,136,6,[w74,w133,w216,w233,w1048]⟩,⟨w1100,40,141,6,[w305,w315,w631,w711,w970]⟩,⟨w1100,40,141,6,[w305,w315,w631,w711,w1008]⟩,⟨w1100,40,141,6,[w305,w315,w659,w700,w961]⟩,⟨w880,8,136,6,[w189,w429,w443,w675,w685]⟩,⟨w396,0,136,6,[w27,w83,w292,w344,w925]⟩,⟨w161,0,136,5,[w49,w125,w1121,w1199]⟩]
def catalogPart119 : List (Bank) := [⟨w819,8,136,5,[w125,w493,w540,w685,w1138]⟩,⟨w1032,8,136,6,[w258,w279,w295,w572,w667,w693]⟩,⟨w822,8,136,6,[w125,w490,w537,w651,w739]⟩,⟨w160,0,136,5,[w76,w124,w1124,w1129,w1198]⟩,⟨w436,0,136,6,[w75,w124,w349,w888,w936]⟩,⟨w919,8,136,6,[w218,w407,w427,w493,w677,w685]⟩,⟨w557,0,136,7,[w73,w212,w303,w344,w757,w834,w938]⟩,⟨w919,8,136,6,[w218,w407,w427,w685,w860]⟩]
def catalogPart120 : List (Bank) := [⟨w396,0,136,6,[w83,w292,w925,w943,w1160]⟩,⟨w557,0,136,7,[w73,w212,w303,w458,w757,w834]⟩,⟨w536,16,139,7,[w206,w303,w333,w797,w844]⟩,⟨w533,16,139,6,[w203,w288,w339,w796,w850]⟩,⟨w436,0,136,7,[w75,w303,w342,w888,w936,w1135]⟩,⟨w159,0,136,4,[w17,w97,w123,w1129]⟩,⟨w1056,16,139,6,[w267,w297,w314,w629,w718,w1007]⟩,⟨w1032,8,136,6,[w279,w286,w295,w667,w693]⟩]
def catalogPart121 : List (Bank) := [⟨w1032,8,136,6,[w279,w295,w353,w667,w694]⟩,⟨w1003,16,142,5,[w556,w667,w694,w1211]⟩,⟨w395,0,136,5,[w87,w342,w388,w926,w1148]⟩,⟨w397,0,136,6,[w35,w80,w298,w342,w924]⟩,⟨w839,0,136,6,[w48,w153,w475,w620,w1115]⟩,⟨w436,0,136,6,[w75,w151,w342,w888,w1103]⟩,⟨w839,0,136,6,[w48,w475,w620,w824,w1115]⟩,⟨w1072,16,140,6,[w305,w314,w660,w700,w961]⟩]
def catalogPart122 : List (Bank) := [⟨w820,8,136,6,[w481,w492,w676,w685,w806]⟩,⟨w396,0,136,6,[w83,w292,w344,w915,w925,w944]⟩,⟨w919,8,136,6,[w218,w407,w479,w685,w807]⟩,⟨w787,0,136,6,[w29,w65,w527,w625,w652]⟩,⟨w794,0,136,7,[w31,w57,w108,w519,w624,w680]⟩,⟨w396,0,136,6,[w30,w83,w292,w346,w925]⟩,⟨w949,0,136,7,[w46,w218,w373,w695,w825,w854]⟩,⟨w1146,16,140,7,[w272,w305,w324,w443,w633,w700]⟩]
def catalogPart123 : List (Bank) := [⟨w398,0,136,7,[w36,w79,w297,w347,w923]⟩,⟨w396,0,136,6,[w24,w85,w292,w344,w925]⟩,⟨w949,0,136,7,[w135,w168,w218,w373,w407,w624,w1036]⟩,⟨w395,0,136,5,[w24,w342,w926,w987,w1148]⟩,⟨w470,0,136,6,[w184,w303,w343,w849,w851,w937]⟩,⟨w401,0,136,6,[w24,w292,w361,w921,w1172]⟩,⟨w401,0,136,6,[w24,w87,w292,w361,w921]⟩,⟨w1034,0,136,6,[w274,w327,w351,w552,w628,w680]⟩]
def catalogPart124 : List (Bank) := [⟨w401,0,136,6,[w24,w87,w352,w921,w1151]⟩,⟨w395,0,136,5,[w24,w342,w926,w1162]⟩,⟨w788,0,136,6,[w22,w67,w526,w630,w652,w775]⟩,⟨w1034,0,136,6,[w274,w327,w351,w628,w720]⟩,⟨w933,16,139,6,[w168,w208,w440,w623,w722]⟩,⟨w436,0,136,6,[w75,w137,w156,w303,w342,w888]⟩,⟨w881,0,136,6,[w168,w190,w440,w622,w723]⟩,⟨w451,40,141,5,[w291,w303,w959,w976]⟩]
def catalogPart125 : List (Bank) := [⟨w1102,40,141,7,[w265,w277,w310,w315,w631,w709]⟩,⟨w949,0,136,7,[w135,w168,w373,w624,w783,w911]⟩,⟨w786,0,136,6,[w22,w528,w652,w777,w1167]⟩,⟨w840,0,136,7,[w48,w130,w135,w474,w630,w695]⟩,⟨w933,16,139,6,[w205,w440,w487,w623,w722]⟩,⟨w881,0,136,6,[w179,w185,w440,w622,w723]⟩,⟨w787,0,136,6,[w22,w67,w527,w625,w652]⟩,⟨w396,0,136,6,[w24,w87,w292,w346,w925]⟩]
def catalogPart126 : List (Bank) := [⟨w396,0,136,6,[w24,w87,w344,w925,w1149]⟩,⟨w789,0,136,7,[w22,w63,w65,w525,w634,w652]⟩,⟨w949,0,136,7,[w135,w218,w373,w624,w783,w1036]⟩,⟨w787,0,136,6,[w22,w527,w625,w652,w783]⟩,⟨w1102,40,141,7,[w272,w309,w310,w315,w631,w709]⟩,⟨w1056,16,139,6,[w280,w297,w314,w629,w718]⟩,⟨w788,0,136,6,[w64,w511,w526,w630,w652]⟩,⟨w787,0,136,6,[w66,w508,w527,w624,w652]⟩]
def catalogPart127 : List (Bank) := [⟨w395,0,136,5,[w24,w87,w292,w928,w1158]⟩,⟨w395,0,136,5,[w24,w87,w292,w928,w1183]⟩,⟨w1046,8,136,6,[w14,w271,w305,w576,w649,w700]⟩,⟨w788,0,136,6,[w22,w63,w529,w635,w652]⟩,⟨w819,8,136,5,[w117,w495,w582,w679,w685]⟩,⟨w819,8,136,5,[w117,w495,w604,w679,w685]⟩,⟨w822,8,136,6,[w10,w119,w491,w590,w651,w700]⟩,⟨w879,8,136,5,[w446,w603,w678,w685]⟩]
def catalogPart128 : List (Bank) := [⟨w949,0,136,7,[w46,w168,w218,w374,w695,w825]⟩,⟨w949,0,136,7,[w135,w168,w218,w374,w624,w783]⟩,⟨w788,0,136,6,[w22,w67,w529,w630,w652]⟩,⟨w787,0,136,6,[w22,w67,w530,w624,w652]⟩,⟨w255,0,136,6,[w74,w133,w165,w212,w239]⟩,⟨w254,0,136,5,[w93,w133,w165,w211,w232]⟩,⟨w728,8,136,3,[w641,w708,w1208]⟩,⟨w1060,0,136,7,[w26,w53,w297,w517,w630,w680]⟩]
def catalogPart129 : List (Bank) := [⟨w557,0,136,7,[w73,w137,w172,w212,w303,w1048,w1049]⟩,⟨w1017,8,137,5,[w294,w612,w666,w1010]⟩,⟨w793,0,136,6,[w26,w58,w620,w738,w773]⟩,⟨w395,0,136,5,[w24,w87,w342,w377,w1148]⟩,⟨w557,0,136,7,[w73,w137,w172,w212,w1016,w1048]⟩,⟨w788,0,136,6,[w22,w63,w528,w635,w652]⟩,⟨w788,0,136,6,[w22,w63,w630,w657,w1170]⟩,⟨w395,0,136,5,[w24,w87,w984,w1183]⟩]
def catalogPart130 : List (Bank) := [⟨w433,0,137,6,[w78,w136,w302,w928,w1164]⟩,⟨w837,0,138,6,[w52,w134,w620,w829,w1176]⟩,⟨w264,0,136,6,[w90,w137,w172,w229,w1052]⟩,⟨w255,0,136,6,[w74,w133,w165,w216,w239]⟩,⟨w436,0,136,6,[w75,w137,w303,w342,w1103]⟩,⟨w879,8,136,5,[w185,w541,w678,w685,w862]⟩,⟨w949,0,136,7,[w46,w135,w461,w527,w624,w695]⟩,⟨w787,0,136,6,[w22,w65,w528,w625,w652]⟩]
def catalogPart131 : List (Bank) := [⟨w787,0,136,6,[w22,w65,w624,w655,w1169]⟩,⟨w787,0,136,6,[w22,w65,w625,w652,w1169]⟩,⟨w787,0,136,6,[w22,w65,w625,w652,w768]⟩,⟨w98,0,136,3,[w21,w97,w1205]⟩,⟨w919,8,136,6,[w218,w427,w677,w685,w908]⟩,⟨w786,0,136,5,[w67,w620,w767,w1168]⟩,⟨w793,0,136,6,[w58,w107,w620,w680,w773]⟩,⟨w819,8,136,5,[w126,w679,w685,w1134]⟩]
def catalogPart132 : List (Bank) := [⟨w436,0,136,6,[w124,w137,w303,w342,w905,w936]⟩,⟨w786,0,136,5,[w22,w604,w652,w777]⟩,⟨w788,0,136,6,[w22,w67,w600,w630,w652]⟩,⟨w787,0,136,6,[w22,w67,w602,w624,w652]⟩,⟨w397,0,136,6,[w26,w297,w342,w926,w1158]⟩,⟨w949,0,136,7,[w135,w168,w218,w624,w783,w1036]⟩,⟨w881,0,136,6,[w168,w185,w622,w723,w866]⟩,⟨w786,0,136,5,[w22,w652,w777,w1179]⟩]
def catalogPart133 : List (Bank) := [⟨w390,0,137,5,[w23,w290,w387,w1184]⟩,⟨w788,0,136,6,[w22,w67,w528,w630,w652]⟩,⟨w788,0,136,6,[w22,w67,w630,w652,w1178]⟩,⟨w788,0,136,6,[w22,w67,w630,w652,w769]⟩,⟨w436,0,136,7,[w75,w137,w303,w342,w894]⟩,⟨w396,0,136,6,[w24,w87,w292,w344,w926]⟩,⟨w787,0,136,6,[w22,w67,w624,w652,w1169]⟩,⟨w532,32,139,3,[w204,w340,w796,w850]⟩]
def catalogPart134 : List (Bank) := [⟨w882,8,137,5,[w187,w439,w446,w663,w699]⟩,⟨w433,0,137,5,[w78,w136,w889,w928,w1109]⟩,⟨w505,16,136,6,[w226,w301,w790,w795,w952]⟩,⟨w1101,48,141,5,[w276,w321,w631,w711]⟩,⟨w1060,0,136,6,[w54,w227,w231,w359,w681]⟩,⟨w532,32,139,5,[w302,w334,w985,w1221]⟩,⟨w378,24,139,5,[w288,w339,w980,w1224]⟩,⟨w865,48,141,5,[w581,w638,w689]⟩]
def catalogPart135 : List (Bank) := [⟨w395,0,136,5,[w24,w87,w348,w377,w913]⟩,⟨w396,0,136,6,[w30,w83,w292,w377,w914]⟩,⟨w554,0,137,6,[w77,w136,w212,w235,w421]⟩,⟨w557,0,136,7,[w73,w242,w303,w344,w727,w1050]⟩,⟨w819,8,136,5,[w125,w478,w575,w808]⟩,⟨w764,24,139,5,[w646,w702,w1226]⟩,⟨w395,0,136,5,[w24,w87,w348,w926,w928]⟩,⟨w455,48,141,5,[w302,w331,w964]⟩]
def catalogPart136 : List (Bank) := [⟨w554,0,137,7,[w77,w171,w302,w758,w1027,w1062]⟩,⟨w367,0,136,4,[w328,w351,w362,w965]⟩,⟨w367,0,136,4,[w351,w947,w963,w965]⟩,⟨w788,0,136,5,[w64,w511,w526,w656]⟩,⟨w787,0,136,5,[w66,w508,w527,w654]⟩,⟨w788,0,136,5,[w526,w528,w762,w780]⟩,⟨w787,0,136,5,[w527,w528,w760,w783]⟩,⟨w788,0,136,5,[w64,w529,w635,w652]⟩]
def catalogPart137 : List (Bank) := [⟨w787,0,136,5,[w66,w530,w625,w652]⟩,⟨w949,0,136,6,[w168,w218,w374,w783,w825]⟩,⟨w420,8,136,6,[w119,w124,w305,w342,w905,w1132]⟩,⟨w1099,56,141,6,[w272,w593,w699,w997]⟩,⟨w453,64,141,5,[w300,w325,w1209]⟩,⟨w99,0,136,5,[w22,w95,w1228]⟩,⟨w1118,8,137,6,[w304,w430,w659,w699,w1008]⟩,⟨w787,0,136,6,[w22,w65,w624,w652,w768]⟩]
def catalogPart138 : List (Bank) := [⟨w469,40,136,5,[w301,w343,w1077,w1086]⟩,⟨w469,40,136,5,[w301,w343,w1086,w1095]⟩,⟨w920,8,137,6,[w173,w218,w408,w496,w699]⟩,⟨w499,16,140,6,[w170,w288,w449,w958]⟩,⟨w104,0,136,5,[w34,w81,w1181,w1220]⟩,⟨w152,0,138,6,[w72,w140,w1123,w1182]⟩,⟨w557,0,136,7,[w73,w137,w212,w236,w303,w1048]⟩,⟨w786,0,136,5,[w22,w67,w604,w620,w1168]⟩]
def catalogPart139 : List (Bank) := [⟨w395,0,136,5,[w24,w87,w1183,w1223]⟩,⟨w557,0,136,7,[w73,w137,w172,w249,w303,w1048]⟩,⟨w395,0,136,6,[w24,w87,w292,w394]⟩,⟨w254,0,136,5,[w93,w133,w198,w252]⟩,⟨w254,0,136,5,[w93,w133,w252,w253]⟩,⟨w786,0,136,6,[w528,w596,w620,w784]⟩]
def catalogChunks := [catalogPart0,catalogPart1,catalogPart2,catalogPart3,catalogPart4,catalogPart5,catalogPart6,catalogPart7,catalogPart8,catalogPart9,catalogPart10,catalogPart11,catalogPart12,catalogPart13,catalogPart14,catalogPart15,catalogPart16,catalogPart17,catalogPart18,catalogPart19,catalogPart20,catalogPart21,catalogPart22,catalogPart23,catalogPart24,catalogPart25,catalogPart26,catalogPart27,catalogPart28,catalogPart29,catalogPart30,catalogPart31,catalogPart32,catalogPart33,catalogPart34,catalogPart35,catalogPart36,catalogPart37,catalogPart38,catalogPart39,catalogPart40,catalogPart41,catalogPart42,catalogPart43,catalogPart44,catalogPart45,catalogPart46,catalogPart47,catalogPart48,catalogPart49,catalogPart50,catalogPart51,catalogPart52,catalogPart53,catalogPart54,catalogPart55,catalogPart56,catalogPart57,catalogPart58,catalogPart59,catalogPart60,catalogPart61,catalogPart62,catalogPart63,catalogPart64,catalogPart65,catalogPart66,catalogPart67,catalogPart68,catalogPart69,catalogPart70,catalogPart71,catalogPart72,catalogPart73,catalogPart74,catalogPart75,catalogPart76,catalogPart77,catalogPart78,catalogPart79,catalogPart80,catalogPart81,catalogPart82,catalogPart83,catalogPart84,catalogPart85,catalogPart86,catalogPart87,catalogPart88,catalogPart89,catalogPart90,catalogPart91,catalogPart92,catalogPart93,catalogPart94,catalogPart95,catalogPart96,catalogPart97,catalogPart98,catalogPart99,catalogPart100,catalogPart101,catalogPart102,catalogPart103,catalogPart104,catalogPart105,catalogPart106,catalogPart107,catalogPart108,catalogPart109,catalogPart110,catalogPart111,catalogPart112,catalogPart113,catalogPart114,catalogPart115,catalogPart116,catalogPart117,catalogPart118,catalogPart119,catalogPart120,catalogPart121,catalogPart122,catalogPart123,catalogPart124,catalogPart125,catalogPart126,catalogPart127,catalogPart128,catalogPart129,catalogPart130,catalogPart131,catalogPart132,catalogPart133,catalogPart134,catalogPart135,catalogPart136,catalogPart137,catalogPart138,catalogPart139]
def catalog := joinChunks catalogChunks
def endpoint : List (List ℕ) := [[w6,w18,w37,w191,w993,w1024],[w6,w18,w37,w222,w244,w993,w1024],[w6,w18,w37,w244,w993,w1024],[w6,w18,w244,w993,w1024],[w6,w37,w139,w222,w993,w1024,w1042],[w6,w37,w139,w993,w1024,w1042],[w18,w37,w139,w222,w993,w1024,w1038],[w18,w37,w139,w993,w1024,w1038],[w18,w37,w191,w308,w634,w1024,w1038],[w18,w176,w222,w308,w372,w778,w828],[w18,w176,w308,w355,w778,w828,w941],[w18,w222,w308,w355,w778,w828,w930],[w37,w139,w308,w634,w709,w1024,w1057],[w37,w139,w355,w634,w709,w993,w1057],[w37,w222,w228,w308,w709,w828,w930],[w37,w308,w355,w634,w709,w828,w1057],[w139,w308,w355,w634,w709,w778,w1057],[w176,w222,w228,w308,w778,w828],[w176,w222,w308,w372,w778,w828],[w176,w222,w372,w778,w828],[w176,w308,w355,w778,w828,w941],[w222,w308,w355,w778,w828,w930],[w230,w380,w425,w634,w709]]
def level2Part0 : List (List ℕ × List ℕ) := [([w4,w18,w37,w139,w176,w222,w634,w709],[307,13,231,19,125,49,113,141,97]),([w5,w6,w18,w222,w308,w355,w634,w709],[11,301,267,203,223,19,135,47,119]),([w6,w18,w37,w139,w176,w222,w360,w714],[145,145,145,145,31,31,1075,31,33,785,33,145,33,33,31,31,33,33,31,31,31,145,33,33,33,145,33,33,31,145,31,31,33,33,31,2153,31,31,31,31,1005,31,31,33,31,31,31,31,31,31,33,31,31,977,31,33,31,31,31,31,31,33,959,33,33,33,31,31,33,33,31,31,33,33,31,31,145,145,145,145,31,31,31,31,33,33,33,33,31,31,33,33]),([w6,w18,w37,w139,w176,w222,w993,w1024],[83,37,371,83,495,29,105,83,77,83,77,83,839,551,495,1127,77,949,1023,65,65,1013,65,747,495,77,153,77,495,77,77,979,15,77,961,417,83,81,495,495,77,77,945,943])]
def level2Part1 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w993,w1024],[83,1051,83,379,5,83,5,83,83,487,83,839,379,331,379,1127,15,1029,1,453,79,457,379,379,1,379,379,555,379,283,379,15,5,581,15,79,5,215,1,173,1123,1125,83,339,299,297,15,609,233]),([w6,w18,w37,w139,w222,w355,w709,w857,w993],[289,167,129,85,473,311]),([w6,w18,w37,w139,w222,w993,w1024],[7,29,29,53,1,795,29,105,29,787,1,29,429,7,29,12,5,11,105,29,105,5,29,757,29,8,29,11,105,11,73,105,389,29,105,251,5,105,423,1,4,105,2,105,333,105,183,1,173,5,215,1129,1131,9,29,41,105,729,723,721]),([w6,w18,w37,w139,w223,w360,w634,w709],[27,835,2173,835,27,27,67,27,33,27,67,33,27,1059,33,27,67,67,33,2147,33,33,67,2145,67,67,33,33,33,27,67,67,67,27,33,27,67,33,27,2151,33,33,67,33,33,67,67,33,33,33,27,33,27,33,33,33,27,33,33,33,33,959,33,33,33,835,27,2161,2143,67,27,67,67,33,33,67,67,33,33,33,33])]
def level2Part2 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w993,w1024],[5,29,5,29,105,29,1,29,29,1,29,1071,29,5,29,14,29,1,105,29,29,105,29,5,10,29,1,29,29,105,1,105,1,1,105,617,105,1,105,283,105,1,737,105,1,547,105,1129,1131,9,5,29,5,41,1,105,1,295,295,233,725]),([w6,w18,w37,w176,w993,w1024],[5,425,5,37,371,37,5,37,15,5,37,487,37,5,37,839,37,5,79,0,15,15,5,237,735,5,297,297,15,15,15,15,555,371,5,283,371,5,593,15,15,549,15,1123,1125,37,5,339,5,299,79,15,15,331,331,233,519]),([w6,w18,w37,w191,w308,w634,w1024],[5,5,79,5,5,15,5,5,5,16,79,419,5,15,5,5,119,1,79,15,79,5,579,79,15,5,1,0,15,5,5,5,79,79,15,5,519]),([w6,w18,w37,w191,w355,w709,w993],[5,5,79,5,5,15,5,5,5,487,79,5,297,5,5,735,47,1,79,79,15,5,555,15,79,1,215,0,15,5,5,5,79,79,15,5,331])]
def level2Part3 : List (List ℕ × List ℕ) := [([w6,w18,w37,w222,w244,w308,w634,w1024],[787,757,761,621,11,2]),([w6,w18,w37,w222,w244,w355,w709,w993],[1067,11,759,621,11,2]),([w6,w18,w37,w222,w308,w355,w709,w828,w930],[799,837,35,1133]),([w6,w18,w37,w244,w308,w634,w1024],[25,25,53,1,25,25,25,25,55,25,1141,25,11,119,25,335,25,25,25,55,25,1,11,73,25,119,25,119,55,11,119,423,25,55,79,4,25,55,25,9,25,119,985,25,55,2149])]
def level2Part4 : List (List ℕ × List ℕ) := [([w6,w18,w37,w244,w355,w709,w993],[25,25,47,1,25,25,25,25,55,25,429,25,11,11,47,25,335,25,25,55,25,2167,1,11,73,47,25,11,47,55,25,47,251,25,55,79,4,25,55,55,9,25,47,729,25,55,723]),([w6,w18,w139,w222,w355,w380,w634,w709,w857],[345,401,439,373,121]),([w6,w18,w139,w222,w355,w380,w709,w857],[75,75,1115,75,103,75,103,75,75,75,577,577,1043,577,481,439,103,75,103,477,103,745,373,103,373,121,75,577,103,103,75,995,577,739]),([w6,w18,w139,w222,w993,w1024],[5,5,5,29,11,29,73,29,5,29,569,29,5,29,817,29,29,11,11,5,73,29,5,29,781,29,5,29,11,6,11,73,11,5,333,11,11,183,11,29,1009,73,5,41,41,229,229,29,5,29,5,11,11,73,73,749,229,389,229])]
def level2Part5 : List (List ℕ × List ℕ) := [([w6,w18,w144,w176,w222,w308,w355,w714],[39,1113,39,39,39,31,31,39,2185,39,39,143,39,31,2183,31,39,31,31,39,39,31,31,39,143,39,39,39,143,39,39,31,31,31,1017,39,31,31,39,39,31,31,31,31,143,31,31,31,31,31,31,31,143,143,143,143,31,31,1015,31,39,39,31,31,31,39,39,31,2153,31,31,31,31,31,31,31,39,39,39,39,31,31,143,143,143,143,31,31,31,31,39,39]),([w6,w18,w176,w222,w308,w355,w778,w828],[17,85,2195,35,49,85,35,85,1143,49,799,85,197,85,197,85,35,85,197,85,1035,35,35,269,35,197,35,837,973,197,989,1001,269,197,975,65,85,85,35,79,197,197,987,965]),([w6,w18,w244,w308,w634,w1024],[25,25,11,25,25,25,25,25,25,25,11,11,11,25,1141,25,25,335,25,25,25,25,11,25,11,11,25,25,25,25,25,11,11,11,11,183,2155,11,6,25,11,11,25,25,11,11,25,25,25,25,399,399,25,25,11,11,621,229]),([w6,w18,w244,w355,w709,w993],[25,25,11,25,25,25,25,25,11,25,11,11,25,25,569,25,25,335,25,25,25,25,11,11,11,25,781,25,11,25,25,11,11,11,73,333,2157,11,6,25,11,11,25,25,11,11,25,25,25,25,399,399,25,25,11,11,749,229])]
def level2Part6 : List (List ℕ × List ℕ) := [([w6,w37,w139,w222,w355,w709,w993,w1042],[795,2159,251,251,2167,181,173,8,59,59]),([w6,w37,w139,w355,w709,w993,w1042],[59,53,59,59,295,59,59,2209,2211,411,411,411,295,411,59,617,411,617,411,295,411,59,181,411,737,61,237,10,295,59,59,295,59,59,59,41,237,295,59,295,295]),([w6,w37,w222,w308,w355,w709,w828,w930],[195,837,217,35,217,461,625,81]),([w6,w37,w222,w308,w709,w828,w930],[43,35,43,28,43,43,225,43,427,427,35,421,35,837,35,43,35,35,43,627,627,529,43,625,2163,2165,5,851,43,43,43,35,441,583,43,531,359])]
def level2Part7 : List (List ℕ × List ℕ) := [([w6,w139,w222,w308,w755,w1024],[5,29,11,29,73,29,5,29,29,29,5,5,5,29,817,29,11,11,73,11,11,29,11,5,41,11,11,2171,11,29,29,29,5,73,41,5,41,41,5,29,41,29,29,29,5,41,29,5,11,11,73,73,29,29,41,5,389,229]),([w6,w176,w222,w308,w355,w778,w828],[3,35,17,1143,1,197,17,197,3,139,1,195,35,1041,35,197,3,35,35,1139,35,837,197,337,197,403,1,459,81,461,197,197,197,483,197,629,3,561,17,81,1135,1137,17,35,1037,197,197,2169,237]),([w6,w176,w222,w308,w778,w828],[3,35,17,17,34,17,17,17,17,3,603,17,17,427,17,3,509,3,35,269,35,3,35,779,35,3,35,837,35,3,81,3,233,775,3,385,627,17,483,269,3,629,269,1135,1137,17,17,35,3,441,3,269,81,337,337,237,531]),([w18,w37,w139,w176,w222,w308,w634,w1024,w1038],[2197,747,839,83])]
def level2Part8 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w308,w634,w1024,w1038],[313,457,283,79,173,839,313,83]),([w18,w37,w139,w222,w308,w634,w1024,w1038],[761,7,2175,423,1141,1087,711,215,12]),([w18,w37,w139,w222,w993,w1024],[1,9,7,287,9,7,7,287,123,123,7,433,287,1,209,209,9,1,1,9,123,9,1,9,259,9,1,9,1105,9,1,123,9,1,9,333,9,1,9,183,9,1,9,9,7,395,53,53,53,287,7,9,1,9,1,123,53,709,53,305,53]),([w18,w37,w139,w308,w634,w1024,w1038],[343,29,343,29,29,317,29,29,29,343,343,343,29,343,317,283,343,283,53,229,343,29,317,547,343,547,547,14,29,317,29,29,29,317,109,29,41,343,29,317,725,7])]
def level2Part9 : List (List ℕ × List ℕ) := [([w18,w37,w139,w355,w857,w912],[21,21,21,63,21,21,13,63,13,13,3,157,63,3,63,63,21,21,21,13,13,3,21,157,21,3,21,157,21,13,21,13,3,21,157,21,3,21,3,157,13,3,157,13,3,3,63,63,21,21,21,21,13,13,157,3,157,3]),([w18,w37,w176,w222,w308,w372,w709,w828],[635,801,18,1085,303,13]),([w18,w37,w176,w308,w634,w1024,w1038],[16,37,419,83,37,841,841,37,83,585,37,283,2177,283,3,283,37,83,37,549,37,549,549,839,83,37,51,83,37,37,1039,299,37,83,37,519,349]),([w18,w37,w176,w355,w828,w912],[21,21,21,63,21,21,13,63,13,13,3,157,63,3,63,63,3,21,21,21,21,13,13,21,21,3,21,87,21,3,21,13,3,21,567,21,3,3,13,407,13,3,87,13,3,87,63,63,21,21,21,3,13,13,491,227,87,3])]
def level2Part10 : List (List ℕ × List ℕ) := [([w18,w37,w222,w308,w355,w709,w828,w930],[2221,139,22,1133,53,567,415,407,407]),([w18,w139,w176,w222,w308,w355,w634,w734,w778],[479,217,101,171,127,77]),([w18,w139,w176,w222,w308,w372,w634,w778],[641,639,18,445,13,13]),([w18,w139,w176,w222,w355,w380,w634,w709,w734],[481,439,577,373,345])]
def level2Part11 : List (List ℕ × List ℕ) := [([w18,w139,w176,w222,w355,w380,w634,w734],[159,75,159,2223,481,159,345,345,75,439,345,75,75,75,1007,75,75,75,345,345,745,345,373,75,475,345,159,345,75,345,75,2181,345,2179]),([w18,w139,w176,w308,w355,w634,w778,w941],[2227,195,20,45,813,639,275,275,207,45]),([w18,w139,w182,w222,w355,w380,w634,w709],[1045,159,175,159,481,103,75,439,103,75,103,477,75,75,103,175,103,373,75,475,741,741,993,785,159,103,75,103,75,175,739,991]),([w18,w176,w222,w308,w355,w778,w828],[2189,35,3,635,45,2187,49,1,36,18,49,1,195,3,139,35,45,35,7,1,813,35,49,1,35,451,7,35,22,3,13,49,45,49,45,20,45,13,49,13,49,21,49,275,3,49,415,49,369,49,407,1145,1147,1121,35,45,49,49,803,491])]
def level2Part12 : List (List ℕ × List ℕ) := [([w18,w176,w222,w355,w778,w828],[63,21,21,3,63,21,13,38,63,13,13,21,833,63,3,157,63,3,3,3,21,13,3,21,819,21,3,21,567,21,21,13,13,3,21,807,21,3,21,3,369,13,13,407,13,227,227,63,63,21,3,21,3,13,13,805,227,491,227]),([w18,w222,w308,w355,w778,w828],[7,95,291,95,95,9,9,1,95,9,1,209,7,7,335,7,1,9,9,291,9,9,7,821,291,1,9,9,9,1,1,1,9,255,9,1,9,1091,9,1,9,815,9,1,9,201,9,7,7,95,7,291,45,9,1,9,1,811,7,325,7]),([w18,w222,w380,w425,w634,w709],[7,44,95,123,95,1,9,9,1,95,9,7,433,7,95,209,7,1,9,9,1,123,9,9,9,9,7,395,53,9,1,1,1,9,259,9,1,9,255,9,1,9,201,9,1,9,183,9,7,7,95,7,123,53,9,1,9,1,325,7,305,7]),([w18,w244,w308,w355,w634,w734],[25,335,25,25,25,25,25,25,11,25,11,11,25,25,25,25,25,11,25,25,11,11,11,11,55,55,25,25,11,25,11,11,25,25,55,25,25,11,11,11,25,55,25,11,11,25,25,399,399,25,25,25,25,11,11,55,55])]
def level2Part13 : List (List ℕ × List ℕ) := [([w19,w144,w176,w222,w308,w355,w634,w709],[27,39,27,39,39,39,319,39,27,39,39,39,89,39,39,39,27,39,27,89,69,89,319,89,27,89,69,89,39,39,27,39,27,319,319,319,27,27,89,27,2193,39,39,27,89,89,39,39,39,27,89,89,89,27,2191,39,39,39,39,39,39,1113,39,39,39,39,39,89,69,319,27,319,319,89,27,89,89,39,39,39,39]),([w37,w139,w222,w372,w709,w857],[57,57,57,23,23,57,57,57,13,57,13,13,23,57,23,23,23,23,13,57,57,57,13,13,13,57,23,23,23,827,23,13,23,13,13,23,23,13,13,13,13,23,23,13,13,57,57,57,57,23,23,409,409,13,13,23,23]),([w37,w139,w230,w308,w355,w634,w709,w1057],[1155,1153,139,1151,7,215,1149,7]),([w37,w139,w230,w308,w634,w709,w1024],[7,7,1107,7,19,7,7,1103,7,7,7,53,367,7,19,7,7,183,7,7,183,7,53,19,7,7,7,273,633,19,7,19,7,19,7,7,7,7,24,19,7,7,53])]
def level2Part14 : List (List ℕ × List ℕ) := [([w37,w139,w230,w355,w634,w709,w993],[7,7,7,19,259,7,7,573,7,7,259,7,53,367,1093,7,19,7,1089,7,7,7,7,7,53,381,7,271,271,7,7,53,19,7,19,7,19,7,7,7,7,7,26,19,7,7,53]),([w37,w139,w230,w355,w709,w993],[19,7,7,7,19,19,19,19,19,7,19,633,7,7,19,259,19,7,831,19,7,19,19,19,19,183,7,7,19,333,19,7,2199,19,7,273,273,53,271,271,7,19,633,19,19,19,19,7,53,19,7,19,7,1149,1149,19,19,305,7,709,53]),([w37,w139,w308,w355,w634,w709,w1057],[147,1155,147,147,147,147,147,251,1153,147,32,147,147,147,1151,147,147,147,30,147,465,147,147,1149,147,26,147,275,147,147,201,147,24,147,2205,2207,147,147,147,147,2203,2201,7]),([w37,w176,w222,w228,w308,w709,w828],[17,3,421,17,3,17,81,17,34,17,3,3,3,3,81,3,3,3,28,81,3,3,113,81,1,3,1,81,3,545,17,3,3,81,81,3,531])]
def level2Part15 : List (List ℕ × List ℕ) := [([w37,w176,w222,w308,w372,w709,w828],[57,23,57,23,57,57,113,57,36,57,23,57,23,23,7,1,23,23,23,23,2221,23,13,113,23,635,23,23,23,1,13,801,113,23,13,113,415,23,81,57,23,23,113,823,23,2213]),([w37,w176,w222,w372,w709,w828],[23,57,23,23,57,23,23,57,57,57,13,38,57,13,13,57,57,23,23,13,23,23,23,13,13,13,23,567,23,23,2219,23,13,23,13,13,23,23,13,13,13,13,407,2217,13,13,57,57,23,23,23,23,409,409,13,13,2215,227]),([w37,w222,w308,w355,w709,w828,w930],[35,87,35,347,35,347,42,35,87,35,35,35,347,87,347,87,87,87,87,347,347,347,87,647,347,647,7,227,87,575,347,575,575,87,87,35,87,157,347,87,829,53]),([w37,w230,w308,w355,w634,w709,w828],[7,1111,7,19,7,19,7,7,573,7,7,7,19,381,7,7,7,271,19,1089,19,7,19,7,19,7,201,19,7,19,7,201,19,7,7,7,7,30,19,19,7,7,7])]
def level2Part16 : List (List ℕ × List ℕ) := [([w37,w230,w308,w425,w634,w709],[7,19,19,7,44,19,19,19,7,19,19,259,7,7,19,1109,7,19,19,19,7,645,19,7,271,271,7,273,273,19,19,7,19,1093,19,19,255,19,7,19,201,19,7,19,183,19,7,7,19,7,1151,1151,19,19,19,19,325,7,305,7]),([w139,w176,w222,w228,w308,w634,w778],[17,3,3,17,17,81,34,17,3,3,3,3,81,3,3,3,779,81,385,3,3,775,49,81,1,81,1,139,3,483,17,3,3,81,81,3,337]),([w139,w176,w222,w308,w372,w634,w778],[49,23,23,49,49,49,36,49,23,23,23,7,1,23,23,23,23,451,23,13,13,49,23,641,23,23,23,2227,1,13,639,13,49,23,49,49,275,23,81,23,49,23,23,49,823,23,803]),([w139,w176,w222,w372,w634,w778],[57,23,23,23,23,13,57,57,13,38,57,13,13,49,57,23,23,13,23,23,13,23,13,13,23,23,819,23,23,827,23,23,13,13,13,23,807,23,13,13,13,63,833,2225,13,13,57,49,23,23,23,23,409,409,13,13,805,227])]
def level2Part17 : List (List ℕ × List ℕ) := [([w139,w176,w308,w355,w634,w778,w941],[403,45,403,413,403,40,403,45,45,403,45,7,45,45,45,2231,2233,413,413,413,45,649,413,649,413,413,45,207,413,2229,61,233,45,45,403,45,157,233,45,497,497]),([w139,w222,w308,w355,w734,w755],[11,11,73,11,11,191,11,11,191,11,5,41,11,5,41,11,51,191,73,41,41,41,5,41,41,5,73,41,51,51,5,191,41,41,5,191,41,41,5,191,41,41,5,41,5,5,11,11,73,73,191,51,191,51,41,5,41,5]),([w139,w230,w308,w355,w634,w709,w778],[367,7,19,1109,7,19,7,7,7,7,7,19,381,7,7,273,273,7,7,19,633,19,7,255,19,7,255,19,7,19,7,7,1103,19,7,19,7,7,7,7,7,32,19,19,7,7,7]),([w139,w230,w308,w355,w634,w778],[7,2235,19,19,19,19,7,19,19,19,7,19,573,7,19,7,7,19,19,19,7,645,19,7,271,271,7,273,273,19,19,19,7,19,573,19,7,19,255,19,19,201,19,7,19,815,19,7,7,19,7,1153,1153,19,19,19,19,325,7,811,7])]
def level2Part18 : List (List ℕ × List ℕ) := [([w139,w230,w355,w380,w634,w709],[7,831,19,7,44,19,19,19,19,7,19,7,19,1111,7,19,183,7,7,645,19,19,19,19,7,271,271,7,273,273,19,19,19,19,201,19,7,19,1107,19,7,19,259,19,7,19,255,19,7,7,19,7,1155,1155,19,19,19,19,325,7,305,7]),([w176,w222,w308,w355,w778,w828],[3,45,3,35,49,35,1,35,35,1,35,1139,35,3,35,42,35,1,49,45,45,49,45,3,40,45,1,45,45,49,1,49,1,1,49,649,49,1,49,647,49,1,369,49,1,575,49,1145,1147,35,3,45,3,49,1,49,1,497,497,237,829])]
def level2Chunks := [level2Part0,level2Part1,level2Part2,level2Part3,level2Part4,level2Part5,level2Part6,level2Part7,level2Part8,level2Part9,level2Part10,level2Part11,level2Part12,level2Part13,level2Part14,level2Part15,level2Part16,level2Part17,level2Part18]
def level2 := joinChunks level2Chunks
def rows2 := level2.map Prod.fst
def level1Part0 : List (List ℕ × List ℕ) := [([w2,w18,w37,w139,w222,w308,w355,w634,w709],[1971,1901,1867,1851,1849,1847,235,103,45,71,35,59,29]),([w6,w18,w20,w37,w222,w308,w355,w634,w709],[1769,203,223,11,19,135,1519,1503,1499,301,267,47,119]),([w6,w18,w37,w139,w176,w222,w308,w355,w558,w634],[221,289,243,165,129,61,23,479,39,185,991,55,71,217,213,101,171,127,33,77,121,179,1]),([w6,w18,w37,w139,w176,w222,w308,w355,w608,w709],[221,289,243,165,167,129,61,23,39,185,739,85,55,71,213,101,127,473,33,311,179,121,1])]
def level1Part1 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w308,w355,w617],[265,1903,265,315,1819,265,179,265,179,563,265,121,265,121,265,121,129,265,315,265,179,265,121,265,121,65,557,315,179,315,179,741,315,121,315,121,315,179,71,315,121,315,121,179,957,179,121,179,121,127,179,121,179,121,121,121,121,121,121,265,265,315,315,179,179,121,121,121]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709,w766],[89,19,23,5,143,997,55,67,33,31]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709,w778],[89,19,23,143,997,1,55,67,33,437]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709,w828],[89,19,23,1011,733,1,67,33,31])]
def level1Part2 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709,w831],[89,19,23,1011,189,67,33,437]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709,w993],[89,19,1019,23,39,55,67,951,1,31]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709,w1014],[89,19,1019,23,39,55,67,3,951,239]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709,w1018],[89,19,23,39,55,67,33,31])]
def level1Part3 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709,w1024],[89,19,23,39,55,67,33,1,239]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w714],[221,5,5,5,5,5,3,61,5,3,31,23,5,23,3,5,39,31,31,31,31,3,55,31,3,3,31,213,3,3,3,3,3,33,31,31,3,31,31,3]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w734],[1073,1065,1783,129,135,185,75,71,111,163,171,127,211,1425,83,121]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w778],[137,175,321,769,135,557,553,71,35,163,187,127,97,47,121])]
def level1Part4 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w308,w355,w634,w912],[571,243,1799,165,167,129,241,1561,1549,103,989,71,967,97,101,955,1437,77,121]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w1024],[137,175,1785,1775,131,129,559,125,75,969,111,1447,141,127,83,397,121]),([w6,w18,w37,w139,w176,w222,w308,w355,w709,w714],[221,5,5,5,5,3,5,3,61,5,3,239,23,5,23,5,39,143,437,437,3,437,3,55,437,3,437,213,3,3,3,3,3,33,239,33,239,3,239,3]),([w6,w18,w37,w139,w176,w222,w308,w355,w709,w755],[135,1905,1821,1787,1055,1715,755,1641,185,159,85,71,957,171,127,211,949,947,121])]
def level1Part5 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w308,w355,w709,w828],[113,175,321,1773,129,35,125,103,267,981,971,163,187,127,471,109,121]),([w6,w18,w37,w139,w176,w222,w308,w355,w709,w857],[137,1823,165,167,129,135,1563,75,1541,71,35,1449,127,97,109,121]),([w6,w18,w37,w139,w176,w222,w308,w355,w709,w993],[137,175,563,131,129,135,125,743,91,71,163,717,97,83,121]),([w6,w18,w37,w139,w176,w222,w308,w355,w714],[5,1113,145,145,5,31,5,1075,31,3,785,145,145,239,145,5,1789,31,145,31,31,3,5,5,129,31,31,145,239,145,3,1651,145,239,145,145,31,31,5,1017,145,31,31,3,5,31,40,31,31,31,3,1005,31,31,239,31,31,1543,31,31,3,31,31,239,31,3,977,31,239,31,31,31,71,31,3,31,3,959,239,239,3,31,3,1451,31,3,3,3,127,31,31,3,3,31,4,31,31,31,3,31,3,31,145,5,145,5,31,31,31,31,239,3,239,3,31,31,31,31,1423,3])]
def level1Part6 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w308,w360,w634,w709],[89,27,51,27,1,27,27,27,19,51,177,1645,51,1,219,51,1,319,1,1,1,1,1,27,189,1,177,1,67,27,177,27,1,177,1,951,951,31,31,239,1]),([w6,w18,w37,w139,w176,w222,w308,w366,w634,w709],[2033,5,5,27,69,27,783,5,93,1,5,5,293,27,61,5,93,27,219,5,51,135,39,27,69,185,27,75,85,27,55,69,93,71,111,213,27,93,163,171,127,211,27,1427,83,265,145,5,5]),([w6,w18,w37,w139,w176,w222,w308,w372,w634,w709],[5,2035,5,5,5,5,1,69,69,93,5,1653,5,93,51,5,5,5,39,69,69,69,93,55,69,213,93,309,51,145,5,5,5]),([w6,w18,w37,w139,w176,w222,w308,w425,w634,w709],[793,175,321,1777,1717,241,1419,125,103,267,1495,971,163,187,281,471,47,315])]
def level1Part7 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w308,w459,w634,w709],[137,1825,165,167,129,135,1565,75,269,71,35,1449,281,97,77,179]),([w6,w18,w37,w139,w176,w222,w308,w634,w709,w950],[89,137,175,1791,131,293,19,559,619,125,75,91,189,111,67,141,727,97,397,417,121,31,1]),([w6,w18,w37,w139,w176,w222,w308,w634,w709,w1024],[289,243,165,1057,129,479,185,475,615,217,171,127,207,77,179]),([w6,w18,w37,w139,w176,w222,w308,w634,w778],[941,603,427,931,43,443,17,911,597,27,43,557,233,69,553,35,187,207])]
def level1Part8 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w308,w634,w1024],[83,37,1909,83,109,29,1829,83,109,83,109,83,83,83,62,1531,109,119,109,1429,83,947,947,311,65,65,1013,65,747,109,109,109,109,109,83,109,109,311,979,109,311,15,109,961,109,311,109,83,6,83,311,83,179,83,81,109,109,109,109,83,311,943]),([w6,w18,w37,w139,w176,w222,w341,w355,w634,w709],[1077,1831,1783,293,135,185,85,71,111,163,171,127,211,83,265]),([w6,w18,w37,w139,w176,w222,w355,w360,w634,w709],[89,51,51,51,33,19,33,1,1027,51,1,1,619,1,1,1,1,33,189,1,33,1,1,67,33,33,1,33,33,33,1,33,31,31,33,1]),([w6,w18,w37,w139,w176,w222,w355,w370,w634,w709],[1911,631,1793,1719,1031,1641,39,185,159,85,55,1481,111,213,1459,171,211,417,309,1429,949,265,145,5])]
def level1Part9 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w355,w380,w634,w709],[137,175,443,1721,135,1567,553,439,35,163,187,281,97,109,315]),([w6,w18,w37,w139,w176,w222,w355,w504,w634,w709],[571,243,1801,165,167,771,241,1569,1551,103,1545,731,973,281,101,1455,1437,109,179]),([w6,w18,w37,w139,w176,w222,w355,w634,w709,w972],[89,137,175,131,293,19,219,135,319,125,91,189,545,111,67,163,141,97,83,417,121,31,1]),([w6,w18,w37,w139,w176,w222,w355,w634,w709,w993],[289,243,167,129,1021,185,85,71,611,101,10,473,311,77])]
def level1Part10 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w222,w355,w634,w778],[923,63,631,443,913,693,241,557,661,545,35,187,661]),([w6,w18,w37,w139,w176,w222,w355,w709,w857],[63,3,1833,167,129,1669,23,241,3,521,553,675,35,15,3,659,503]),([w6,w18,w37,w139,w176,w222,w355,w709,w993],[691,499,2039,37,371,371,47,59,105,105,77,1433,77,1427,397,1425,77,47,129,551,47,953,77,77,1655,949,1023,65,47,1605,47,1443,47,77,47,77,47,77,47,77,47,1483,47,397,15,77,1461,77,397,77,77,6,397,77,77,1797,1025,47,47,77,77,397,77,945]),([w6,w18,w37,w139,w176,w222,w360,w634,w709],[27,309,309,51,27,1,1913,309,27,1835,27,309,33,33,5,1,51,33,27,1059,33,1,309,309,309,33,33,33,309,33,33,1,309,1647,51,33,33,33,1,1607,435,435,1,1,1571,27,435,33,33,1,1,33,1,1547,33,435,33,33,1,1485,435,33,33,1,1,1,975,33,33,27,14,33,33,33,1,33,27,1457,33,33,1,33,33,33,1439,33,1,33,1,33,33,4,33,33,33,309,27,309,51,435,1,435,1,33,27,33,33,1431,1,33,33,33,33])]
def level1Part11 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w223,w308,w355,w634,w709],[221,27,93,3,27,27,27,1671,93,3,61,93,3,27,23,93,23,143,27,115,3,27,27,1513,115,3,189,115,3,27,3,177,3,3,3,33,27,33,239,3,3,3]),([w6,w18,w37,w139,w176,w228,w308,w355,w634,w709],[2041,5,5,27,27,783,5,51,5,5,293,27,61,5,93,27,219,5,51,135,39,27,69,185,27,75,85,27,69,71,111,27,163,171,127,211,309,27,51,1433,83,265,145,5,5]),([w6,w18,w37,w139,w176,w230,w308,w355,w634,w709],[5,2043,5,5,5,5,5,69,69,93,51,5,1653,5,51,3,5,5,39,69,69,69,93,69,213,93,309,51,145,5,5,5]),([w6,w18,w37,w139,w176,w244,w308,w355,w634,w709],[89,69,69,1,69,69,69,69,115,69,1,219,69,1,1,1609,1,1,1,115,1,1,1,1,733,189,67,115,435,1,1,31,31,437,1])]
def level1Part12 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w245,w308,w355,w634,w709],[89,27,69,27,137,175,27,321,27,443,27,69,1,219,69,1,135,1611,1,1,1,1,997,997,27,733,1,115,1487,35,27,163,187,281,97,435,1,1,47,109,315,31,31,437]),([w6,w18,w37,w139,w176,w308,w355,w504,w634,w709],[137,175,405,131,293,135,125,1555,91,1491,111,163,141,717,83,121]),([w6,w18,w37,w139,w176,w308,w355,w634,w709,w912],[289,243,165,1061,129,479,185,373,999,71,217,101,171,77,207,179]),([w6,w18,w37,w139,w176,w308,w355,w634,w709,w1061],[221,571,243,165,167,771,23,241,143,1573,103,1003,731,79,101,1467,501,33,77,109,179,239,1])]
def level1Part13 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w308,w355,w634,w912],[211,211,471,211,97,97,1811,211,97,211,97,211,1805,211,97,211,97,211,97,1661,211,473,65,97,97,211,373,97,97,97,1553,471,97,471,97,967,471,473,97,97,955,97,473,97,383,97,1439,97,473,179,211,211,97,471,97,97,97,473,1435]),([w6,w18,w37,w139,w176,w308,w634,w709,w1024],[493,1813,1807,81,39,475,615,79,173,153]),([w6,w18,w37,w139,w176,w308,w634,w1024],[83,1051,83,207,5,83,5,83,83,15,83,313,83,64,207,331,715,119,15,873,15,313,1,453,79,457,207,715,1,207,207,15,207,313,207,283,715,15,507,15,5,313,15,79,15,15,5,313,1,173,8,15,313,15,313,313,83,339,207,297,15,15,313,233]),([w6,w18,w37,w139,w176,w355,w634,w709,w993],[493,15,1063,1817,1815,1667,61,1665,39,1559,85,1557,15,5,611,15,5,1477,15,313,15,121])]
def level1Part14 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w355,w709,w993],[27,1053,153,1053,153,47,5,153,5,105,153,15,153,153,153,487,1,47,331,47,953,15,1,1441,15,453,153,61,1029,27,457,47,47,1,47,47,15,47,153,47,555,47,15,15,15,47,79,5,581,1,15,15,153,5,215,8,15,153,15,15,121,153,339,47,47,15,15,153,609]),([w6,w18,w37,w139,w182,w222,w308,w355,w634,w709],[161,1831,1065,129,135,75,85,71,111,163,127,211,105,83,265]),([w6,w18,w37,w139,w191,w222,w308,w355,w634,w709],[1915,1839,1837,1723,1031,755,39,185,159,85,55,71,111,213,171,719,211,309,953,119,265,145,5]),([w6,w18,w37,w139,w191,w308,w355,w634,w709],[279,277,331,1031,453,39,1,159,85,953,119])]
def level1Part15 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w193,w222,w308,w355,w634,w709],[137,321,443,377,135,1567,557,71,35,281,97,47,109,315]),([w6,w18,w37,w139,w193,w308,w355,w634,w709],[89,703,279,277,377,219,387,665,585,557,1,47,207]),([w6,w18,w37,w139,w222,w223,w308,w355,w634,w709],[221,93,93,93,3,1033,93,3,3,177,23,23,143,115,115,3,1515,115,3,3,3,177,177,3,3,3,33,177,33,239,3,3,3]),([w6,w18,w37,w139,w222,w237,w308,w355,w634,w709],[89,225,175,321,1843,129,19,219,241,65,103,267,1495,981,67,281,471,163,187,435,47,109,315,31,1])]
def level1Part16 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w222,w237,w355,w634,w709],[225,631,927,129,1701,1673,241,65,1575,267,869,863,1497,859,1463,187]),([w6,w18,w37,w139,w222,w308,w355,w459,w634,w709],[137,1869,1069,175,131,129,559,75,91,1505,111,727,97,163,397,1447,121]),([w6,w18,w37,w139,w222,w308,w355,w634,w709,w857],[289,165,167,129,401,34,85,71,613,127,473,10,311,121]),([w6,w18,w37,w139,w222,w308,w355,w634,w709,w1014],[161,489,789,489,11,1683,401,11,1585,751,751,71,111,215,173,501,173,543,59,29,59,437])]
def level1Part17 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w222,w308,w355,w634,w709,w1092],[221,137,165,167,129,61,23,135,143,75,1581,189,71,35,215,97,501,33,77,109,179,239,1]),([w6,w18,w37,w139,w222,w308,w355,w634,w734],[229,1073,1887,1871,1853,11,235,169,11,159,85,25,71,111,59,29]),([w6,w18,w37,w139,w222,w308,w355,w634,w778],[53,161,203,53,769,19,169,267,1593,1587,543,1523,245,361,47,119]),([w6,w18,w37,w139,w222,w308,w355,w634,w1024],[161,1873,1855,131,11,19,401,11,159,423,91,25,969,111,215,105])]
def level1Part18 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w222,w308,w355,w709,w857],[329,171,1115,37,1919,171,187,171,1841,107,1875,171,141,171,141,171,171,171,129,171,187,171,141,141,1679,171,1677,65,65,1615,187,1577,141,36,187,141,187,171,141,71,187,141,187,1501,1455,141,955,955,171,383,141,1457,141,171,121,171,171,187,187,1467,141,141,171,1445]),([w6,w18,w37,w139,w222,w308,w355,w709,w993],[161,1,1877,131,59,11,19,1685,401,11,47,1589,91,59,25,333,983,111,1,1473,59,29,59,29,29]),([w6,w18,w37,w139,w222,w308,w366,w634,w709],[229,1921,783,511,1853,377,235,5,169,447,159,85,25,71,111,59,29]),([w6,w18,w37,w139,w222,w308,w459,w634,w709],[163,37,1923,163,163,163,101,163,163,163,1859,101,1861,163,101,1533,163,1695,1459,163,957,101,65,65,1015,163,101,163,163,65,269,163,101,163,1507,37,1509,163,101,1479,101,163,101,101,163,163,101,957,101,101,1451,163,1119,163,163,101,163,1453,101,101])]
def level1Part19 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w222,w308,w634,w709,w1024],[225,489,29,7,1865,11,763,29,755,11,475,29,5,1583,55,613,183,71,29,5,1469,59,29,29,59]),([w6,w18,w37,w139,w222,w308,w634,w1024],[7,29,29,53,1,1925,29,119,29,787,1,29,29,29,317,7,29,66,5,11,119,29,119,5,29,757,29,29,761,29,317,29,11,119,11,73,119,389,29,119,29,119,251,5,119,423,1,30,119,24,119,29,119,317,119,183,1,29,455,173,5,215,12,29,317,29,29,59,9,29,41,119,1471,29,317,721]),([w6,w18,w37,w139,w222,w341,w355,w634,w709],[229,1927,1889,511,1871,377,235,169,447,159,85,25,71,111,59,29]),([w6,w18,w37,w139,w222,w355,w380,w634,w709],[53,161,53,223,1725,19,169,301,1595,513,1587,1525,245,361,119,47])]
def level1Part20 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w222,w355,w634,w709,w993],[225,429,1879,429,11,763,1689,11,251,85,251,55,71,1511,173,317]),([w6,w18,w37,w139,w222,w355,w709,w993],[7,59,59,47,1,795,59,47,59,1067,59,105,7,59,59,1,59,429,5,11,11,47,59,47,5,759,59,759,59,59,59,59,48,11,47,11,47,47,389,47,105,5,47,59,47,47,251,1,32,47,26,47,105,47,59,47,333,381,105,5,59,1,173,12,105,59,29,59,59,9,59,41,47,729,105,59,723]),([w6,w18,w37,w139,w223,w308,w355,w634,w709],[27,213,213,93,27,27,67,3,93,27,1885,27,213,67,67,213,3,1883,213,27,67,67,3,213,1691,93,213,67,67,67,213,67,67,3,213,213,27,67,67,67,3,67,27,1007,27,67,67,3,1591,67,3,67,1517,67,67,67,67,3,67,67,3,67,3,67,3,3,3,3,27,14,67,67,67,3,1461,67,67,67,3,961,67,3,959,213,213,3,213,27,213,93,67,27,67,67,1465,3,67,27,67,67,213,3,213,3]),([w6,w18,w37,w139,w228,w308,w355,w634,w709],[229,1889,783,511,1887,377,169,447,159,85,25,71,111,59,29])]
def level1Part21 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w230,w308,w355,w634,w709],[7,2047,1079,203,223,5,1703,5,1693,51,159,85,25,245,111,59,29]),([w6,w18,w37,w139,w237,w308,w355,w634,w709],[89,5,279,277,915,219,387,267,507,871,47,715]),([w6,w18,w37,w139,w244,w308,w355,w634,w709],[1,203,223,11,335,19,169,11,73,301,267,25,1,47,119]),([w6,w18,w37,w139,w245,w308,w355,w634,w709],[53,161,203,223,19,169,1595,543,513,1593,1,245,361,47,119])]
def level1Part22 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w308,w355,w504,w634,w709],[161,1899,131,215,377,19,401,125,1599,91,215,983,25,111,1473,963,215,29,29,173,215]),([w6,w18,w37,w139,w308,w355,w634,w709,w857],[493,279,15,1897,277,357,401,39,387,1597,85,15,613,15,1477,505,15,313,15,15]),([w6,w18,w37,w139,w308,w355,w634,w709,w912],[225,489,173,1893,11,173,755,285,11,1601,173,999,71,613,55,59,59,1475,173,173,1469]),([w6,w18,w37,w139,w308,w355,w634,w709,w1061],[1929,489,1895,1727,1697,5,1421,1603,1003,1529,1527,1,729,1471])]
def level1Part23 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w308,w634,w1024],[5,29,5,29,119,29,1,29,29,1,29,29,29,29,133,5,5,29,70,29,1,119,29,29,119,29,29,29,29,5,133,5,1,29,29,119,1,119,1,1,119,29,1,119,133,119,1,119,283,119,119,29,1,1,133,119,1,547,119,1,16,29,133,29,1,29,5,133,9,5,29,5,41,1,119,1,29,1,133,5,233,725]),([w6,w18,w37,w139,w355,w709,w993],[5,59,5,59,47,47,1,59,47,59,105,51,5,59,59,5,1,59,1071,59,1,47,47,59,47,47,1,59,51,59,59,5,5,50,59,47,1,47,1,47,105,1,1,47,59,47,1,47,617,47,1,105,1,47,59,47,1,737,47,1,16,105,59,59,1,105,5,59,9,5,59,5,41,1,47,1,105,1,59,5,295,295]),([w6,w18,w37,w144,w176,w222,w308,w355,w634,w709],[89,27,69,27,27,27,1,69,27,19,69,115,1,219,69,1,1,27,1611,1,115,1,1,1,143,1,143,27,733,1,115,67,27,115,435,1,1,31,31,143,1]),([w6,w18,w37,w150,w176,w222,w308,w355,w634,w709],[161,1077,1073,293,135,185,75,85,71,163,171,127,211,371,83,265])]
def level1Part24 : List (List ℕ × List ℕ) := [([w6,w18,w37,w150,w222,w308,w355,w634,w709],[1927,1921,511,1073,11,235,169,11,159,85,25,71,111,59,29]),([w6,w18,w37,w176,w222,w237,w308,w355,w634,w709],[221,27,93,27,27,137,165,27,167,129,767,93,3,61,93,3,27,23,93,23,135,1,27,27,75,1617,1513,3,3,27,177,3,3,189,3,115,281,97,71,35,33,27,33,77,109,179,239,3,3]),([w6,w18,w37,w176,w222,w244,w308,w355,w634,w709],[221,93,93,93,3,3,765,93,3,177,23,23,115,143,115,3,1515,3,3,3,1,177,177,3,3,3,33,177,33,239,3,3,3]),([w6,w18,w37,w176,w222,w308,w355,w425,w634,w709],[175,1941,1083,137,131,293,559,125,75,91,1505,141,727,97,417,397,969,121])]
def level1Part25 : List (List ℕ × List ℕ) := [([w6,w18,w37,w176,w222,w308,w355,w634,w709,w828],[243,165,167,129,181,185,477,85,101,613,127,473,611,311,121]),([w6,w18,w37,w176,w222,w308,w355,w634,w709,w1125],[89,175,321,1933,753,19,219,241,125,103,267,753,67,163,187,281,471,435,47,109,315,31,1]),([w6,w18,w37,w176,w222,w308,w355,w709,w828],[17,111,2049,35,1957,111,35,111,1081,107,799,111,111,111,111,111,217,111,35,111,35,111,111,181,1035,35,35,35,1619,35,111,42,35,217,35,35,35,1509,35,111,35,28,973,111,967,967,217,383,111,975,111,217,121,111,111,35,35,79,111,111,217,965]),([w6,w18,w37,w176,w222,w308,w355,w709,w993],[161,37,563,131,591,237,135,37,51,743,891,593,683,141,15,717,27,83])]
def level1Part26 : List (List ℕ × List ℕ) := [([w6,w18,w37,w176,w244,w308,w355,w634,w709],[55,55,55,55,55,3,55,1,55,1,1947,55,55,189,55,55,3,1945,55,17,1,1729,55,55,189,55,3,55,55,189,55,1,55,189,55,3,55,55,189,1,1629,115,1,733,1627,115,1,1,1,55,1,55,3,189,1521,115,177,1,177,3,3,3,1,189,1,189,1,55,3,55,1,1485,189,189,1,1,1483,55,55,55,1,979,55,3,977,55,55,3,55,55,55,55,733,1,189,3,1489,115,189,1,189,1,55,3,55,3]),([w6,w18,w37,w176,w308,w355,w634,w709,w828],[493,1953,79,1951,1949,1709,181,477,85,39,79,613,79,611,1493,79,313,79,79]),([w6,w18,w37,w176,w308,w634,w1024],[5,425,5,37,207,37,5,37,15,5,37,15,15,37,37,5,5,37,76,37,5,79,20,15,15,419,15,15,5,37,5,5,297,297,15,15,15,15,15,15,207,37,37,5,283,207,15,15,15,5,37,15,15,549,15,5,18,15,37,15,15,15,5,37,37,5,339,5,207,79,15,15,15,15,37,5,233,519]),([w6,w18,w37,w176,w355,w709,w993],[5,425,5,37,371,27,5,37,15,37,15,15,5,37,37,5,5,37,487,37,5,79,22,15,15,5,841,15,297,37,5,5,237,735,15,15,15,371,15,15,5,37,37,15,555,371,15,15,15,15,37,15,5,593,15,5,18,15,37,15,15,15,5,37,37,5,339,5,299,27,15,15,15,15,37,5,331,331])]
def level1Part27 : List (List ℕ × List ℕ) := [([w6,w18,w37,w191,w222,w308,w355,w634,w709],[425,637,935,895,591,419,681,885,93,213,887,171,889,679]),([w6,w18,w37,w191,w308,w355,w634,w709],[5,5,79,5,279,5,15,5,15,5,5,277,5,5,79,419,5,15,5,5,297,5,5,249,1,79,15,79,15,79,5,5,79,15,15,5,79,1,22,15,5,15,5,15,5,20,15,5,5,5,79,79,15,15,5,5]),([w6,w18,w37,w222,w244,w308,w355,w634,w709],[95,203,223,11,235,169,621,11,301,687,381,455,26,24]),([w6,w18,w37,w222,w308,w355,w425,w634,w709],[203,1967,161,131,11,19,169,159,11,91,25,105,669,969,111])]
def level1Part28 : List (List ℕ × List ℕ) := [([w6,w18,w37,w222,w308,w355,w634,w709,w828],[203,429,223,225,11,235,181,301,85,11,55,1511,201,317,71]),([w6,w18,w37,w222,w308,w355,w634,w709,w1125],[203,223,1,11,19,169,301,267,2,1,47,119,69,1]),([w6,w18,w37,w244,w308,w355,w634,w709],[25,25,53,1,25,203,25,25,25,25,25,55,223,25,55,25,11,11,1635,25,235,25,25,25,25,55,25,55,1,11,73,25,1525,25,543,25,513,55,11,1523,55,25,25,25,1,55,55,25,32,25,55,25,55,25,55,30,25,55,55,9,25,1631,985,25,25,55,55]),([w6,w18,w115,w139,w176,w222,w308,w355,w634,w709],[293,1095,1977,1975,1973,1723,1719,1715,185,159,1535,111,1533,171,719,211,551,1531,265])]
def level1Part29 : List (List ℕ × List ℕ) := [([w6,w18,w139,w144,w176,w222,w308,w355,w634,w709],[89,69,69,1,69,69,69,69,115,19,69,1,219,69,1,115,1,1609,1,115,1,1,1,1,1011,1011,1,67,115,435,1,1,31,31,437,1]),([w6,w18,w139,w144,w176,w308,w355,w634,w709],[89,279,277,219,507,267,47,715]),([w6,w18,w139,w176,w193,w222,w308,w355,w634,w709],[137,809,165,167,129,135,71,35,1565,1563,281,97,77,109,179]),([w6,w18,w139,w176,w222,w245,w308,w355,w634,w709],[221,571,243,1099,165,167,23,241,1539,143,731,1619,101,1577,1551,1549,103,989,33,77,109,179,239,3])]
def level1Part30 : List (List ℕ × List ℕ) := [([w6,w18,w139,w176,w222,w308,w355,w380,w634,w709],[137,175,1983,131,293,135,1623,111,163,141,1555,97,743,83,121]),([w6,w18,w139,w176,w222,w308,w355,w634,w709,w778],[289,243,165,82,479,71,217,101,171,127,999,77,615,85]),([w6,w18,w139,w176,w222,w308,w355,w634,w709,w1180],[89,137,175,321,443,19,219,135,733,1625,35,1537,67,163,187,281,97,435,47,109,315,31,1]),([w6,w18,w139,w176,w222,w308,w355,w634,w734],[17,5,689,5,1065,1993,5,525,595,523,55,527,171,127,211,551,83])]
def level1Part31 : List (List ℕ × List ℕ) := [([w6,w18,w139,w176,w222,w308,w355,w634,w778],[17,85,2051,85,267,45,49,85,49,85,1097,49,1985,85,91,85,91,85,1731,85,1739,85,91,85,1733,85,85,267,1617,267,91,42,267,85,663,501,1591,43,269,269,91,1541,85,91,127,1545,91,989,1001,269,91,1547,91,85,85,85,85,267,1581,1003,91,91,85,987]),([w6,w18,w139,w176,w222,w308,w355,w709,w993],[809,563,131,699,699,189,579,447,527,141,907,211,83]),([w6,w18,w139,w176,w222,w355,w380,w634,w709],[17,75,2053,75,103,103,92,75,75,75,103,75,75,75,88,75,86,159,75,103,1045,159,1043,159,481,159,481,103,75,439,103,75,103,477,15,75,1007,75,75,75,36,75,34,103,745,103,373,103,373,75,475,741,121,993,1543,75,159,103,75,103,75,995,739,991]),([w6,w18,w139,w176,w228,w308,w355,w634,w709],[909,525,783,685,1993,523,55,527,171,127,211,551,83])]
def level1Part32 : List (List ℕ × List ℕ) := [([w6,w18,w139,w176,w308,w355,w634,w709,w766],[493,279,2005,277,357,1745,39,1597,1559,1557,505,313,85]),([w6,w18,w139,w176,w308,w355,w634,w709,w778],[493,279,1101,357,285,39,173,153,587,587,615]),([w6,w18,w139,w182,w222,w308,w355,w634,w709],[17,5,689,5,525,595,685,51,1065,523,55,595,171,127,211,551,83]),([w6,w18,w139,w193,w222,w308,w355,w634,w709],[17,185,2055,185,125,185,643,125,2017,185,125,185,125,117,2009,185,185,185,1747,185,125,125,1749,847,191,185,185,11,1629,125,125,125,185,1569,125,1561,185,383,125,1571,99,1443,125,185,43,747,125,185,557,185,179,1005,185,185,125,1579,1573,125,125,185,185])]
def level1Part33 : List (List ℕ × List ℕ) := [([w6,w18,w139,w222,w308,w355,w380,w634,w709],[161,1,2025,131,789,19,1755,377,169,25,245,11,111,1,1599,173,29,1,1589,589,1585,29,29,91,751,1235]),([w6,w18,w139,w222,w308,w355,w634,w709,w778],[225,203,489,7,2021,235,751,169,1751,11,55,71,361,11,215,5,999,59,59,515,751,515,751,5,1583,59]),([w6,w18,w139,w222,w308,w634,w1024],[5,5,5,29,11,29,73,29,5,29,29,29,29,11,5,5,29,817,29,29,11,11,5,73,29,29,29,29,5,56,29,11,5,5,29,11,44,11,73,11,11,29,11,5,11,11,11,183,11,29,29,29,73,11,11,5,41,41,5,38,29,11,11,29,29,5,11,29,5,29,5,11,11,73,73,29,29,11,5,389,229]),([w6,w18,w139,w222,w355,w709,w993],[5,5,5,41,11,41,73,41,41,199,41,5,41,11,5,5,41,569,41,41,11,11,5,73,41,5,41,41,11,5,5,41,781,41,11,46,11,73,11,11,199,11,11,11,11,5,333,11,41,41,41,5,11,11,51,1009,73,5,38,199,11,11,51,199,5,11,41,5,41,5,11,11,73,73,199,51,11,5,749,229])]
def level1Part34 : List (List ℕ × List ℕ) := [([w6,w18,w144,w176,w222,w308,w355,w634,w709],[27,104,39,39,39,1,39,27,2031,27,39,143,39,1,2029,27,39,619,39,39,27,2027,39,1,39,39,143,39,39,39,143,39,39,319,39,1,1761,39,619,39,39,1759,39,39,3,1,115,1,1613,143,115,1,1,1,1,1,39,1,39,27,143,143,115,27,1,1015,143,27,1615,39,39,1,143,143,39,39,39,1,1607,319,619,1,1,1605,39,39,39,1,1013,39,39,40,39,39,39,39,27,39,39,1621,1,143,27,143,115,319,1,619,1,39,39,39,39]),([w6,w18,w244,w308,w355,w634,w709],[25,25,11,25,25,25,569,25,25,25,25,25,25,25,11,11,11,102,25,11,11,25,335,25,25,25,25,25,25,11,25,11,11,25,11,11,25,25,25,11,25,25,11,11,11,11,11,11,25,25,11,46,25,11,11,25,11,11,25,11,11,11,44,25,11,11,11,11,25,25,25,25,399,399,25,25,25,25,11,11,11,11]),([w6,w19,w37,w139,w176,w222,w308,w355,w634,w709],[27,5,69,5,27,2041,5,93,5,27,2033,5,51,5,5,5,27,61,5,93,27,219,5,51,39,27,69,27,27,55,69,93,213,27,93,309,27,51,145,5,5,5]),([w6,w37,w115,w139,w176,w222,w308,w355,w634,w709],[137,175,321,443,377,1721,769,1633,35,163,187,281,97,47,109,315])]
def level1Part35 : List (List ℕ × List ℕ) := [([w6,w37,w115,w139,w222,w308,w355,w634,w709],[161,203,223,11,1725,513,769,19,169,1635,245,361,47,119]),([w6,w37,w139,w176,w191,w222,w308,w355,w634,w709],[137,27,27,165,27,167,143,27,115,27,129,27,75,1731,767,115,3,189,115,3,71,35,1671,3,3,27,3,3,61,93,3,27,23,135,281,97,33,27,33,77,109,179,239,3,3]),([w6,w37,w139,w176,w191,w222,w355,w634,w709],[63,167,521,129,553,767,35,867,1669,657,23,241,503]),([w6,w37,w139,w176,w222,w230,w308,w355,w634,w709],[93,221,93,93,143,115,115,3,3,765,115,3,3,1033,3,3,3,3,177,177,3,3,3,177,23,33,177,33,239,3,3,3])]
def level1Part36 : List (List ℕ × List ℕ) := [([w6,w37,w139,w176,w222,w308,w355,w370,w634,w709],[137,175,27,27,27,131,319,1,1,125,1,1,293,91,27,189,1,177,1,1705,111,67,27,177,27,163,27,141,177,97,1645,1,1,1019,1019,219,1,51,83,135,121,31,31,239]),([w6,w37,w139,w176,w222,w308,w355,w372,w634,w709],[51,51,89,51,619,1,1,1,1,23,189,1,23,1,1,67,23,23,1,23,23,23,23,1,1027,1,1,1,23,1,23,31,23,23,1]),([w6,w37,w139,w176,w222,w308,w355,w634,w709,w755],[289,243,165,167,185,481,85,71,181,101,401,127,473,1021,311,121]),([w6,w37,w139,w176,w222,w308,w355,w634,w709,w1194],[2103,2091,2071,2061,499,39,185,159,85,55,561,111,213,1119,171,719,211,309,1025,81,265,145,1])]
def level1Part37 : List (List ℕ × List ℕ) := [([w6,w37,w139,w176,w222,w308,w355,w709,w755],[135,241,135,135,135,241,135,135,135,559,1055,135,479,135,65,65,1759,65,191,135,135,135,241,241,481,135,135,135,479,241,135,241,559,135,135,559,135,1675,241,135,1661,241,479,135,135,1643,947,559,479,121,135,135,241,135,241,135,559,479,1637]),([w6,w37,w139,w176,w222,w308,w372,w634,w709],[69,1,69,5,23,219,23,23,107,1,2073,51,5,219,2065,51,5,5,5,1,1761,219,219,1,1,1749,23,219,23,23,1,1,1,219,23,1,1733,23,219,23,23,1,219,23,23,1,1,219,1,1035,23,23,23,23,23,23,23,1,23,5,1679,23,23,15,1,1117,23,5,23,23,5,23,1,219,1649,51,1,23,23,5,23,1,23,5,1017,23,23,5,219,5,219,1,219,1,23,23,23,23,219,1,1639,51,23,5,23,5]),([w6,w37,w139,w176,w222,w308,w634,w709,w1024],[81,1057,65,365,475,615,81,363,217,81,465,81,81,485,391,1681,207,77,33]),([w6,w37,w139,w176,w222,w355,w360,w634,w709],[125,75,91,189,181,67,141,397])]
def level1Part38 : List (List ℕ × List ℕ) := [([w6,w37,w139,w176,w222,w355,w634,w709,w993],[195,365,341,155,341,363,611,485,625,285,33]),([w6,w37,w139,w176,w222,w355,w634,w709,w1014],[2077,365,1737,1735,363,217,465,485,391,1687,1663,33,77]),([w6,w37,w139,w176,w230,w308,w355,w634,w709],[19,19,5,1079,19,235,3,2093,61,5,61,825,61,5,19,61,19,19,5,3,5,19,19,19,19,3,19,5,19,19,1045,19,19,19,3,1739,19,19,61,19,3,19,19,765,19,1707,19,3,19,19,3,61,763,61,19,19,3,1695,19,3,3,3,3,19,5,19,3,61,3,61,19,19,19,19,3,1655,19,19,19,3,19,3,1651,61,61,3,61,5,19,19,19,19,61,3,1659,93,19,19,19,19,61,3,61,3]),([w6,w37,w139,w176,w308,w355,w634,w709,w755],[279,285,277,195,39,387,1745,85,285,181,285,401,285,1665,285,313,285,81])]
def level1Part39 : List (List ℕ × List ℕ) := [([w6,w37,w139,w176,w308,w355,w634,w709,w912],[623,1061,65,365,373,1743,623,561,217,623,623,79,391,173,33,77,1663,207]),([w6,w37,w139,w176,w355,w634,w709,w993],[61,139,61,15,1063,61,61,61,2089,375,375,375,15,341,375,61,155,375,61,341,375,341,375,15,1,611,375,61,339,61,375,581,15,625,15,61,15,61,15,215,15,61,61,15,61,61,61,61,299,237,15,15,61,61,609]),([w6,w37,w139,w176,w355,w709,w993],[153,47,27,1,47,15,15,153,15,15,27,153,61,1,487,153,1,47,1,1,47,15,47,15,1,1,47,153,47,1,47,341,47,47,15,15,1,1,47,153,47,1,1039,47,1,15,15,153,15,15,1699,15,1,153,15,1,15,15,61,153,153,27,47,1,47,1,15,15,15,1,153,61,609,1657]),([w6,w37,w139,w222,w223,w308,w355,w634,w709],[365,103,1047,363,1041,391,33,77])]
def level1Part40 : List (List ℕ × List ℕ) := [([w6,w37,w139,w222,w308,w355,w370,w634,w709],[161,131,789,125,1755,377,91,751,25,1713,245,111,19,173,879,1685,589,1683,29,29,401,59,437]),([w6,w37,w139,w222,w308,w355,w634,w709,w755],[225,203,223,11,301,251,85,11,55,71,181,173,1689,317]),([w6,w37,w139,w222,w308,w355,w634,w709,w857],[195,467,341,155,251,363,1711,173,33,625,81]),([w6,w37,w139,w222,w308,w355,w634,w709,w868],[2097,467,1049,1191,363,217,465,173,33,77,1687,1681,455])]
def level1Part41 : List (List ℕ × List ℕ) := [([w6,w37,w139,w222,w308,w355,w634,w709,w1194],[2105,203,223,447,159,85,5,25,245,111,5,59,29,51]),([w6,w37,w176,w222,w308,w355,w634,w709,w828],[195,1767,477,155,485,1711,79,33,611,81]),([w6,w37,w176,w222,w308,w355,w709,w828],[17,17,3,35,17,1081,1,181,17,181,3,217,1,195,17,35,17,919,17,181,17,181,58,17,217,17,35,1041,35,181,3,35,35,217,35,52,181,337,181,217,1,459,81,461,181,181,181,217,181,629,3,217,17,81,217,217,17,17,35,1037,181,181,217,237]),([w6,w37,w176,w222,w308,w709,w828],[17,17,17,3,35,17,17,118,17,17,17,17,3,43,17,17,427,17,3,17,35,17,17,421,17,17,17,17,3,60,17,43,17,17,17,3,509,3,35,601,35,35,43,3,3,35,54,35,3,81,3,43,3,3,385,627,529,43,43,3,629,971,3,43,17,17,17,17,35,3,441,3,583,81,43,3,237,531])]
def level1Part42 : List (List ℕ × List ℕ) := [([w6,w139,w176,w222,w308,w355,w634,w709,w778],[17,3,2123,17,1765,17,217,17,17,485,1753,1049,1191,61,1743,33,77,1737,1735,3,615,155]),([w6,w139,w176,w222,w308,w355,w634,w778],[1,17,3,49,17,1097,1,91,17,91,17,155,3,139,17,155,1,17,1763,17,91,17,17,58,17,155,17,17,27,1047,155,1047,155,91,3,155,155,155,155,777,1,91,337,91,459,155,61,403,27,461,91,91,91,155,91,483,91,81,3,561,155,17,17,155,697,91,91,155,773]),([w6,w139,w176,w222,w308,w634,w778],[17,17,17,3,43,17,17,130,17,17,17,17,17,43,17,3,603,17,17,43,17,3,677,17,17,269,17,3,60,17,43,17,17,17,3,509,3,43,269,27,3,43,43,3,3,43,779,43,3,81,385,43,3,3,233,775,3,43,43,17,483,269,3,43,17,17,17,17,43,3,441,3,269,27,43,3,337,337]),([w6,w139,w176,w308,w355,w634,w709,w778],[327,17,327,17,61,17,1101,17,61,17,139,17,61,17,327,61,17,61,17,61,215,61,1049,61,61,1757,327,153,327,61,599,327,61,599,327,599,327,61,1,615,327,61,327,441,61,61,61,17,17,61,327,233,61,61,299])]
def level1Part43 : List (List ℕ × List ℕ) := [([w6,w139,w176,w308,w355,w634,w778],[1,17,17,17,1,91,17,17,91,17,17,155,17,17,2137,17,17,155,17,17,91,1,1,1,1,155,17,1,17,17,155,91,27,1,91,27,155,61,1,777,155,1,91,1,1,91,155,91,1,91,483,91,91,155,91,1,441,91,61,155,17,17,17,1,155,27,91,1,91,1,155,61,299,1741]),([w6,w139,w222,w308,w355,w709,w755],[5,41,11,41,73,41,5,41,191,41,41,191,41,5,138,41,11,5,5,5,11,11,73,11,11,191,11,11,191,11,11,11,11,5,41,11,51,191,73,41,41,41,5,11,11,5,73,41,51,51,191,11,11,5,191,41,41,5,56,191,11,11,5,41,5,5,41,5,11,11,73,73,191,51,191,51,11,5,41,5]),([w18,w19,w37,w139,w176,w222,w308,w355,w634,w709],[5,69,69,93,5,2043,5,93,51,5,2035,5,51,5,5,5,5,5,39,69,69,69,93,55,69,213,93,309,51,145,5,5,5]),([w18,w19,w37,w139,w176,w308,w355,w634,w709],[357,279,277,39,159,85,1053,1051])]
def level1Part44 : List (List ℕ × List ℕ) := [([w18,w37,w139,w150,w176,w222,w308,w355,w634,w709],[2113,241,137,125,103,267,225,793,113,175,163,187,127,471,47,109,315]),([w18,w37,w139,w150,w222,w308,w355,w634,w709],[11,19,169,11,301,267,1,673,69,245,1,113,667,203,223,47,119]),([w18,w37,w139,w176,w182,w222,w308,w355,w634,w709],[129,135,809,75,49,137,71,35,1825,1823,127,97,77,109,179]),([w18,w37,w139,w176,w182,w222,w355,w634,w709],[129,23,241,3,521,553,675,289,35,15,3,659,77,1833,657,167,503])]
def level1Part45 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w222,w228,w308,w355,w634,w709],[771,221,23,241,143,643,1099,103,1097,71,1081,101,1841,1801,1799,165,167,33,77,109,179,239,3]),([w18,w37,w139,w176,w222,w228,w308,w634,w709],[597,221,643,421,901,571,655,243,671,865,385,653,93,167]),([w18,w37,w139,w176,w222,w284,w308,w634,w709],[19,2063,125,307,49,1935,113,1857,141,13,97,1781,231]),([w18,w37,w139,w176,w222,w308,w341,w355,w634,w709],[293,135,125,1983,91,71,111,163,141,405,97,563,83,121])]
def level1Part46 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w222,w308,w355,w366,w634,w709],[293,19,89,559,619,125,75,91,189,1083,137,111,67,1069,175,141,127,97,417,397,1775,131,121,31,1]),([w18,w37,w139,w176,w222,w308,w355,w634,w709,w734],[129,479,185,86,82,71,217,101,171,127,1061,77,1057,167]),([w18,w37,w139,w176,w222,w308,w355,w634,w709,w766],[139,195,499,139,143,323,1995,1989,45,71,797,101,791,323,13,97,13,231,231,109,45,31]),([w18,w37,w139,w176,w222,w308,w355,w634,w709,w1204],[139,61,219,135,499,39,185,75,85,55,71,111,213,163,171,127,211,309,1797,83,265,145,1])]
def level1Part47 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w222,w308,w355,w634,w734],[1973,443,1837,167,1793,131,1055,1055,167,65,65,2027,65,2009,443,167,443,167,131,88,443,131,1843,167,167,1945,131,71,1777,131,1773,167,277,167,1883,43,1861,167,131,167,167,131,127,167,131,167,1803,383,131,1059,131,167,131,1779,167,2061,443,1933,167,167,131,131,167,1771]),([w18,w37,w139,w176,w222,w308,w355,w634,w778],[1,769,19,57,45,49,1,2011,1997,21,1991,369,45,793,35,45,193,187,45,13,97,13,47,45,109]),([w18,w37,w139,w176,w222,w308,w355,w709,w828],[139,19,57,125,103,49,981,415,1937,193,187,13,303,13,47,109]),([w18,w37,w139,w176,w222,w308,w355,w709,w857],[2095,253,23,2013,103,45,1959,71,35,227,1863,13,97,13,77,109])]
def level1Part48 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w222,w308,w355,w709,w993],[19,2075,2067,125,743,49,607,257,113,7,193,7,717,97,231,393]),([w18,w37,w139,w176,w222,w308,w372,w634,w709],[253,469,643,307,84,367,74,123,431,13,303,13,707,449]),([w18,w37,w139,w176,w222,w308,w425,w634,w709],[19,57,125,103,49,1961,1937,651,193,187,13,303,13,47,109]),([w18,w37,w139,w176,w222,w308,w459,w634,w709],[253,23,2015,103,45,1963,71,35,1863,533,13,97,13,77,109])]
def level1Part49 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w222,w308,w634,w709,w950],[19,1,125,307,49,113,137,141,1,13,97,231,0,1]),([w18,w37,w139,w176,w222,w308,w634,w709,w1024],[253,23,323,307,1981,87,711,71,431,451,101,13,207,77,13]),([w18,w37,w139,w176,w222,w341,w355,w634,w709],[1975,321,1839,165,2073,1787,165,1077,321,2029,165,2017,321,165,321,165,165,1985,321,165,321,165,165,1947,321,1941,37,799,321,165,15,165,1885,165,1869,99,1875,165,165,165,1809,321,1811,165,165,13,1785,165,563,121,165,1789,2071,321,321,165,165,1795,1791,165,165]),([w18,w37,w139,w176,w222,w355,w380,w634,w709],[1,2117,19,57,195,103,1,2019,2001,605,1989,1,1991,257,35,797,193,187,791,405,97,13,109,47,231,121])]
def level1Part50 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w222,w355,w634,w709,w993],[139,253,23,3,1021,323,231,231,537,231,45,45,537,231,71,3,1943,101,7,1881,929,303,13,311,13,45]),([w18,w37,w139,w176,w245,w308,w355,w634,w709],[19,57,195,933,2001,1999,605,1995,1997,257,35,797,193,187,791,405,97,231,47,231,109,45,31]),([w18,w37,w139,w176,w308,w355,w504,w634,w709],[1117,19,125,2007,49,257,113,193,141,13,717,535,393,97]),([w18,w37,w139,w176,w308,w355,w634,w709,w731],[357,195,39,387,2005,85,1951,1897,1063,1815,505,313,449])]
def level1Part51 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w308,w355,w634,w709,w734],[357,195,39,387,1101,79,173,153,587,275,1807]),([w18,w37,w139,w176,w308,w355,w634,w709,w912],[23,195,323,307,2003,71,87,101,431,13,77,275,13,207]),([w18,w37,w139,w176,w308,w355,w634,w709,w1061],[23,3,323,103,45,257,87,101,431,469,77,3,109,45]),([w18,w37,w139,w176,w355,w634,w912],[21,21,21,63,21,21,63,21,21,13,63,13,13,3,13,13,3,63,63,21,21,3,21,21,21,21,13,13,21,13,13,3,21,157,21,21,21,21,13,21,13,3,78,21,13,13,3,21,3,21,13,3,72,21,13,3,3,3,13,13,13,3,157,13,3,3,63,63,21,21,21,21,21,3,13,13,13,3,157,3])]
def level1Part52 : List (List ℕ × List ℕ) := [([w18,w37,w139,w182,w222,w308,w355,w634,w709],[1977,175,2093,631,175,1821,243,65,65,2031,175,243,631,92,175,175,65,49,175,243,175,1955,161,71,175,175,37,1957,175,243,1827,175,243,175,243,243,383,175,1835,99,105,175,243,43,1829,175,243,1819,243,179,785,2091,175,175,1845,243,175,175,243,243]),([w18,w37,w139,w193,w222,w308,w355,w634,w709],[1,2119,19,57,195,125,21,2019,369,605,323,1,2011,1,257,35,323,193,187,323,405,97,231,47,231,109,45]),([w18,w37,w139,w222,w237,w308,w355,w634,w709],[139,19,57,103,49,415,1961,981,651,53,1891,471,193,187,469,47,109]),([w18,w37,w139,w222,w308,w341,w355,w634,w709],[377,19,169,125,51,2025,91,489,25,637,161,245,111,1,1899,173,29,1,1877,589,489,1,131,489,29,29,59])]
def level1Part53 : List (List ℕ × List ℕ) := [([w18,w37,w139,w222,w308,w355,w366,w634,w709],[377,19,7,169,125,159,423,91,25,1967,161,111,215,105,669,1855,131]),([w18,w37,w139,w222,w308,w355,w459,w634,w709],[19,1,307,713,125,49,137,257,113,13,97,13,231,705,1,393,141]),([w18,w37,w139,w222,w308,w355,w634,w709,w734],[11,235,789,169,11,301,789,5,2021,55,71,361,1087,225,215,5,1893,59,59,515,789,275,489,5,1865,59]),([w18,w37,w139,w222,w308,w355,w634,w709,w857],[139,253,23,3,401,791,307,791,537,791,45,45,251,323,71,3,1965,13,303,13,3,1881,925,311,101,45])]
def level1Part54 : List (List ℕ × List ℕ) := [([w18,w37,w139,w222,w308,w459,w634,w709],[193,367,139,253,253,101,469,193,1,123,101,449,101,137,193,193,101,193,193,193,713,193,101,101,1,813,193,101,3,101,193,193,137,193,257,3,1969,193,101,193,101,13,13,193,101,101,101,45,101,101,1,13,193,101,193,101,705,101,1,393,101,45,101,1119,193,193,101,157,209,101,101]),([w18,w37,w139,w222,w308,w634,w709,w1024],[7,7,7,110,7,53,7,9,7,7,7,7,7,7,53,1107,7,9,7,7,1,1103,7,7,7,53,53,7,9,291,7,7,183,7,7,183,7,53,9,9,7,7,395,53,7,53,53,633,9,7,9,7,1,7,7,7,7,7,7,53,9,7,7,53]),([w18,w37,w139,w222,w308,w634,w1024],[1,9,7,287,9,7,7,287,123,123,287,9,9,7,287,7,1,209,209,9,1,1,9,123,9,1,9,9,1,9,259,7,1,9,1105,9,1,123,9,9,9,1,1,9,287,7,1,9,183,9,1,9,9,9,9,9,7,395,53,1,68,9,287,9,1,9,7,53,287,7,9,1,9,1,123,53,9,1,287,7,305,53]),([w18,w37,w139,w222,w355,w634,w709,w993],[7,7,7,112,7,53,7,7,433,7,7,7,7,7,53,7,7,53,7,9,259,7,7,573,7,7,259,7,53,53,1093,7,9,1,1089,7,7,7,7,7,53,53,9,9,9,7,7,9,9,7,287,9,7,9,7,7,7,7,7,7,53,9,7,7,53])]
def level1Part55 : List (List ℕ × List ℕ) := [([w18,w37,w139,w222,w355,w709,w857],[21,21,21,63,21,21,3,63,21,13,106,63,13,13,63,13,13,3,157,63,21,21,21,21,21,21,13,13,3,21,13,13,3,21,157,21,3,21,13,21,13,21,13,13,3,21,157,21,21,13,13,3,72,21,13,3,3,3,3,13,13,3,157,13,3,3,63,63,21,21,21,21,21,3,13,13,13,3,157,3]),([w18,w37,w139,w222,w355,w709,w993],[1,9,7,565,9,7,7,114,565,123,123,1,565,9,209,209,7,7,433,565,9,1,1,9,123,9,9,9,1,1,9,633,7,1,9,259,9,1,123,9,1,9,9,1,9,183,7,1,9,333,9,123,9,9,7,395,53,1,9,9,1,68,9,633,9,9,1,9,7,53,565,7,9,1,9,1,123,53,9,1,305,7,709,53]),([w18,w37,w150,w176,w222,w308,w355,w634,w709],[1095,1095,137,1915,137,1079,1911,137,1905,289,137,137,137,137,571,137,137,137,289,1917,137,1907,137,137,43,1923,137,137,99,1919,137,289,571,137,571,289,383,137,1913,63,371,137,289,43,1909,137,289,1903,289,289,1075,2103,137,1931,137,571,137,137,289,289]),([w18,w37,w150,w222,w308,w355,w634,w709],[11,11,161,367,235,1079,235,883,161,5,881,51,169,225,877,225,1,11,161,389,161,161,161,161,161,225,161,225,1,95,673,161,69,245,161,1,361,225,667,225,161,381,161,455,173,225,29,161,1,795,161,225,161,225,161,161,201,5,1925,161,225,59,225,2105,41,9,1929,161,161,225,225])]
def level1Part56 : List (List ℕ × List ℕ) := [([w18,w37,w176,w222,w237,w308,w355,w634,w709],[767,253,23,103,45,227,1963,1959,533,3,405,97,71,35,231,77,109]),([w18,w37,w176,w222,w308,w355,w634,w709,w828],[139,825,23,3,181,323,323,797,477,797,797,45,45,101,7,1965,13,303,13,3,1943,1939,311,71,45]),([w18,w37,w176,w222,w308,w355,w709,w828],[1,35,1085,35,3,635,87,801,113,1,120,74,113,449,87,3,139,1,35,35,35,87,21,35,113,35,113,94,35,87,35,35,35,87,35,7,1,1969,35,113,35,87,7,35,80,3,13,113,87,113,303,87,87,87,13,113,13,113,113,87,3,113,415,113,87,113,407,45,1121,35,35,87,113,113,87,491]),([w18,w37,w176,w222,w355,w709,w828],[21,21,21,63,21,21,3,63,21,13,122,63,13,13,63,13,13,3,157,63,3,21,21,21,21,21,21,21,13,13,3,96,21,13,13,21,21,3,3,3,21,13,21,13,3,3,21,567,21,21,13,13,3,78,21,13,3,3,21,3,13,13,13,407,13,3,13,63,63,21,21,21,3,21,3,13,13,13,3,491,227])]
def level1Part57 : List (List ℕ × List ℕ) := [([w18,w37,w222,w308,w355,w634,w709,w828],[7,126,7,53,7,9,7,7,181,7,7,7,7,7,7,7,53,1111,7,9,7,9,7,7,573,7,7,1,9,53,9,9,7,7,9,9,1,1089,9,7,9,7,9,7,201,9,7,287,9,7,201,9,7,7,7,7,7,7,53,9,9,7,7,7]),([w18,w37,w222,w308,w355,w709,w828],[1,9,7,7,95,291,95,95,9,9,1,95,9,95,209,7,7,335,7,9,291,9,1,9,9,1,9,9,1,1,98,9,291,7,1,7,1,9,9,291,9,9,7,291,53,1,9,9,9,1,1,9,255,9,1,9,1091,9,1,9,291,9,1,9,201,9,7,7,95,7,9,1,291,53,9,1,9,1,291,7,325,7]),([w18,w37,w222,w308,w425,w634,w709],[1,9,7,7,128,95,123,95,95,9,9,1,95,9,7,433,7,95,209,7,9,123,9,1,100,9,9,1,1,1,9,259,7,1,9,1109,7,1,9,9,1,123,9,9,9,9,7,395,53,1,1,1,9,1093,9,9,255,9,1,9,201,9,1,9,183,9,7,7,95,7,9,1,123,53,9,1,9,1,325,7,305,7]),([w18,w139,w176,w193,w222,w308,w355,w634,w709],[2139,253,23,71,35,227,2015,2013,533,103,45,405,97,231,77,109])]
def level1Part58 : List (List ℕ × List ℕ) := [([w18,w139,w176,w222,w308,w355,w366,w634,w709],[921,2121,189,1083,1069,809,141,127,299,211,75,1987,397,899,1979,131]),([w18,w139,w176,w222,w308,w355,w380,w634,w709],[19,2131,2129,257,113,7,193,7,141,2007,97,307,743,535,393,49]),([w18,w139,w176,w222,w308,w355,w634,w709,w778],[825,23,195,71,87,101,2023,451,323,13,2003,13,77,275,275,1981]),([w18,w139,w176,w222,w308,w355,w634,w778],[367,49,445,45,3,641,641,45,639,49,1,132,84,49,3,45,1,195,49,45,45,49,49,49,49,94,49,45,49,45,45,45,7,1,813,45,49,7,45,45,1,45,451,3,13,13,49,45,49,45,45,45,90,13,49,13,49,3,49,45,21,49,275,49,45,49,369,45,45,2125,49,45,45,49,49,45,803])]
def level1Part59 : List (List ℕ × List ℕ) := [([w18,w139,w176,w222,w355,w634,w778],[63,21,21,63,21,21,3,63,21,13,134,63,13,13,3,13,13,21,833,63,21,21,21,3,21,13,21,13,3,96,21,13,13,21,21,3,3,3,21,13,3,21,13,3,3,21,819,21,21,13,13,21,13,3,3,21,807,21,13,13,13,3,369,13,3,13,63,63,21,21,21,3,21,3,13,13,13,3,805,227]),([w18,w139,w222,w308,w355,w634,w709,w778],[7,7,140,7,53,7,9,7,7,209,7,7,7,53,7,9,1109,7,9,291,7,7,7,7,7,9,53,9,9,7,7,821,53,7,53,7,9,633,9,7,255,9,7,255,9,7,9,7,1,1103,9,7,9,7,7,7,7,7,7,53,9,9,7,7,7]),([w18,w139,w222,w308,w355,w634,w734],[41,11,11,5,73,41,41,131,41,5,41,5,138,41,11,5,5,5,11,102,11,73,11,11,131,11,11,131,11,5,11,11,5,41,11,51,131,73,41,41,41,73,11,11,5,41,41,51,51,5,131,11,11,5,131,41,41,131,11,11,5,131,41,41,5,5,41,5,11,11,73,73,131,51,131,51,11,5,41,5]),([w18,w139,w222,w308,w355,w634,w778],[95,9,7,7,142,95,445,95,95,9,9,1,95,9,7,573,7,1,209,7,1,445,9,9,9,1,1,9,9,1,1,98,9,573,7,9,1,7,1,9,9,445,9,9,9,9,9,7,821,445,9,1,1,1,9,573,9,1,9,255,9,9,201,9,1,9,815,9,7,7,95,7,9,1,445,45,9,1,9,1,325,7,811,7])]
def level1Part60 : List (List ℕ × List ℕ) := [([w18,w139,w222,w355,w380,w634,w709],[95,9,7,7,144,95,123,95,1,95,9,1,9,9,7,433,7,95,209,7,1,123,9,1,100,9,9,1,9,1,1,1,9,1111,7,9,183,7,123,9,9,1,9,9,9,9,9,7,395,53,9,1,1,9,201,9,1,9,1107,9,1,9,259,9,1,9,255,9,7,7,95,7,9,1,123,53,9,1,9,1,325,7,305,7]),([w19,w37,w139,w176,w222,w308,w355,w634,w709],[5,69,5,69,5,93,5,2045,221,93,5,51,5,2037,89,51,5,5,5,5,27,104,89,89,69,27,2055,27,89,221,89,27,2053,27,89,89,5,2051,89,89,221,89,69,89,221,89,89,51,89,5,2049,89,89,27,221,221,93,27,27,89,5,1115,221,221,27,89,89,221,5,221,27,89,89,51,5,2039,89,89,89,5,89,5,1113,221,221,5,2059,5,89,27,89,69,221,27,221,93,89,27,89,51,221,5,221,5]),([w37,w115,w139,w176,w222,w308,w355,w634,w709],[2119,2117,2115,139,769,19,57,139,793,35,139,193,187,139,405,97,231,47,139,109,139]),([w37,w139,w176,w191,w222,w308,w355,w634,w709],[2139,103,45,767,71,35,227,2095,533,23,405,97,231,77,109])]
def level1Part61 : List (List ℕ × List ℕ) := [([w37,w139,w176,w222,w228,w308,w355,w634,w709],[365,1099,103,1097,1081,391,337,459,1,33,77]),([w37,w139,w176,w222,w228,w308,w634,w709],[365,17,3,421,17,3,17,81,17,17,3,130,17,3,17,3,3,17,17,81,118,17,3,17,3,3,3,3,81,391,3,3,3,3,81,385,3,3,3,263,81,1,81,1,3,3,81,3,17,17,3,3,81,81,3,3]),([w37,w139,w176,w222,w230,w308,w355,w634,w709],[323,103,45,3,765,257,87,53,1033,101,431,3,2081,45,23,77,109]),([w37,w139,w176,w222,w308,w341,w355,w634,w709],[125,467,91,189,637,181,67,601,141,405,563,529,1])]
def level1Part62 : List (List ℕ × List ℕ) := [([w37,w139,w176,w222,w308,w355,w366,w634,w709],[125,75,701,91,189,181,67,3,141,695,397,853]),([w37,w139,w176,w222,w308,w355,w370,w634,w709],[125,2131,49,607,257,113,7,193,141,19,97,2075,535,1,393]),([w37,w139,w176,w222,w308,w355,w372,w634,w709],[125,307,49,57,113,1,141,13,2085,19,97,13,1027,231,1]),([w37,w139,w176,w222,w308,w355,w634,w709,w734],[17,2141,467,2123,17,2111,17,217,17,2107,17,17,485,2099,2097,1061,33,77,2077,1057])]
def level1Part63 : List (List ℕ × List ℕ) := [([w37,w139,w176,w222,w308,w355,w634,w709,w755],[323,195,195,2133,195,2127,195,45,45,139,71,181,101,401,13,303,285,13,1021,311,23]),([w37,w139,w176,w222,w308,w355,w634,w709,w1194],[643,2135,2125,2109,1121,1119,2101,2087,2083,3,2057,1025,2069,1]),([w37,w139,w176,w222,w308,w372,w634,w709],[57,937,57,23,57,23,57,57,2129,57,57,23,132,57,23,57,23,23,57,607,57,57,120,57,23,57,23,23,23,7,1,23,431,23,23,23,23,23,13,13,1117,23,253,23,23,23,23,1,13,469,13,2067,23,535,23,23,1,23,23,57,57,23,23,2079,823,23,23]),([w37,w139,w176,w222,w372,w634,w709],[57,57,23,939,57,23,23,57,23,23,57,57,57,57,13,13,13,134,57,13,13,57,23,23,23,23,13,57,57,13,122,57,13,13,57,13,13,23,23,13,23,23,13,106,23,13,13,23,13,13,23,827,23,23,13,13,13,23,13,13,13,13,13,13,13,13,13,13,57,57,57,57,23,23,23,23,409,409,13,13,13,13])]
def level1Part64 : List (List ℕ × List ℕ) := [([w37,w139,w230,w308,w355,w634,w709],[19,7,7,7,19,19,7,144,19,19,19,19,19,19,19,259,7,7,142,19,140,7,7,831,19,19,19,19,7,128,19,19,19,7,19,126,7,19,183,7,19,19,19,7,645,19,7,271,271,7,273,273,19,19,19,7,114,19,112,19,19,255,19,19,201,19,7,19,110,19,7,7,19,7,19,7,116,108,19,19,19,19,325,7,305,7]),([w37,w176,w222,w308,w355,w709,w828],[1,35,35,35,35,87,35,1,35,113,1,35,113,1,1,146,35,87,35,1,35,3,87,3,35,113,35,1,35,35,35,87,3,3,35,124,35,1,113,87,87,113,87,3,87,3,1,87,87,113,1,113,1,113,87,87,1,113,647,113,1,87,87,1,575,113,3,87,35,1,35,3,87,3,113,1,113,1,87,3,237,829]),([w139,w176,w222,w308,w355,w634,w778],[49,45,45,1,45,45,49,49,1,1,49,1,1,146,49,45,45,1,49,3,45,3,45,49,45,1,45,45,3,45,45,3,1,45,777,45,1,49,45,45,49,45,45,45,3,3,136,45,49,1,49,1,1,49,45,45,1,49,649,49,49,45,45,1,369,49,3,45,49,1,45,3,45,3,49,1,49,1,45,3,497,497])]
def level1Chunks := [level1Part0,level1Part1,level1Part2,level1Part3,level1Part4,level1Part5,level1Part6,level1Part7,level1Part8,level1Part9,level1Part10,level1Part11,level1Part12,level1Part13,level1Part14,level1Part15,level1Part16,level1Part17,level1Part18,level1Part19,level1Part20,level1Part21,level1Part22,level1Part23,level1Part24,level1Part25,level1Part26,level1Part27,level1Part28,level1Part29,level1Part30,level1Part31,level1Part32,level1Part33,level1Part34,level1Part35,level1Part36,level1Part37,level1Part38,level1Part39,level1Part40,level1Part41,level1Part42,level1Part43,level1Part44,level1Part45,level1Part46,level1Part47,level1Part48,level1Part49,level1Part50,level1Part51,level1Part52,level1Part53,level1Part54,level1Part55,level1Part56,level1Part57,level1Part58,level1Part59,level1Part60,level1Part61,level1Part62,level1Part63,level1Part64]
def level1 := joinChunks level1Chunks
def rows1 := level1.map Prod.fst
def level0Part0 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w222,w355,w634,w709],[21,21,21,63,21,21,63,21,21,3,63,21,13,510,63,13,13,3,13,13,63,13,13,21,21,3,939,21,21,21,21,21,21,21,13,13,21,13,13,3,472,21,13,13,21,21,21,3,21,13,21,13,3,454,21,13,13,21,13,13,3,3,3,21,13,3,440,21,13,3,21,13,3,21,13,13,21,13,3,3,414,21,13,3,13,13,13,3,13,13,3,3,63,63,21,21,21,21,21,3,21,3,13,13,13,3,13,3]),([w6,w18,w37,w139,w308,w355,w634,w709],[5,463,5,247,249,69,1,247,69,1,203,247,247,51,247,517,51,247,133,5,5,223,247,133,5,1,249,69,463,249,69,463,247,51,1,463,51,5,133,5,463,133,5,249,1,249,1,1,301,249,247,1,249,517,1,249,133,133,1,687,249,133,133,249,247,1,1,517,1,1,133,133,249,133,133,1,1,1,186,247,133,133,247,133,133,517,133,133,1,184,517,133,133,5,5,9,5,463,5,41,1,249,1,247,1,233,1,133,5,133,5]),([w6,w18,w139,w222,w308,w355,w634,w709],[5,5,5,41,11,41,73,41,5,569,41,199,41,41,199,41,41,11,5,5,476,41,11,5,41,11,11,5,73,41,41,199,41,5,41,5,346,41,11,5,41,11,5,11,274,11,73,11,11,199,11,11,199,11,5,11,11,11,11,11,51,199,73,41,41,41,73,11,11,5,11,11,51,51,5,270,199,11,11,199,11,11,199,11,11,5,268,199,11,11,5,5,41,5,41,5,11,11,73,73,199,51,199,51,11,5,11,5]),([w18,w37,w139,w222,w308,w355,w634,w709],[1,9,7,95,9,7,7,512,95,123,95,95,9,9,1,95,9,7,433,7,95,209,7,9,1,1,9,123,9,1,480,9,9,1,9,9,1,9,259,7,1,478,9,474,7,1,123,9,9,9,1,1,460,9,9,1,1,458,9,456,7,9,183,7,1,9,9,123,9,9,9,9,9,7,395,53,9,1,1,1,442,9,438,9,9,255,9,9,201,9,1,436,9,434,9,7,7,95,7,9,1,9,1,123,53,9,1,9,1,325,7,305,7])]
def level0Part1 : List (List ℕ × List ℕ) := [([w6,w18,w37,w176,w308,w355,w634,w709],[5,425,5,37,703,27,5,37,15,5,279,37,15,15,37,15,15,37,37,5,5,277,37,37,5,5,79,218,15,15,419,15,15,5,357,15,5,37,5,297,37,5,15,15,15,15,15,15,665,15,15,585,37,37,5,37,37,15,15,15,15,15,15,5,37,15,15,37,15,15,15,5,214,15,37,15,15,37,15,15,37,15,5,212,15,37,15,5,5,37,5,339,5,299,27,15,15,15,15,15,15,37,5,37,5]),([w6,w37,w139,w176,w308,w355,w634,w709],[17,17,17,1,17,15,15,1,15,15,17,15,15,17,1415,17,17,1417,17,1,17,1,1,17,15,1,1353,17,15,1,17,15,1,17,341,17,1,344,17,342,17,17,15,15,17,15,1,1,1,1,1347,17,17,339,17,15,15,15,1,15,15,1343,15,15,1345,15,1,15,1,1,316,15,314,15,15,599,15,15,697,15,1,1337,15,61,61,17,17,17,1,17,1,15,15,15,1,15,1,695,61,773,61]),([w6,w37,w139,w176,w222,w308,w634,w709],[17,17,17,17,17,17,3,43,17,17,490,17,17,17,17,17,43,17,3,43,17,17,17,3,1355,17,43,17,17,421,17,17,17,17,17,43,17,3,340,17,43,17,17,43,17,3,677,17,17,917,17,3,334,17,43,17,17,43,17,3,509,3,43,601,27,3,671,43,43,3,43,43,3,3,81,385,43,3,3,43,3,3,43,43,529,43,43,3,3,17,17,17,17,17,17,43,3,441,3,583,27,43,3,43,3]),([w37,w139,w176,w222,w308,w355,w634,w709],[1,1,1,365,261,261,115,261,541,115,1,307,261,263,1,261,263,1,261,205,205,1,516,261,205,205,539,261,115,1,363,115,539,263,1,1,539,1,1,514,539,205,205,539,205,205,3,541,3,261,263,139,1,261,139,3,391,261,205,3,261,205,3,1,263,139,541,263,139,541,205,3,3,205,3,263,1,263,1,1,707,263,205,139,263,205,139,263,205,139,1,205,139,3,3,261,1,237,1,209,3,541,3,157,1,263,1,205,3,205,3])]
def level0Part2 : List (List ℕ × List ℕ) := [([w6,w18,w37,w139,w176,w308,w355,w634,w709],[17,1413,355,350,355,703,5,355,5,355,5,279,355,15,355,15,355,406,27,277,355,408,1,1319,331,915,118,15,873,15,1,357,357,15,61,310,453,285,27,457,457,234,1,122,15,387,387,15,665,15,585,256,1,663,663,258,170,15,507,15,15,15,5,210,871,79,15,15,1,15,5,178,15,173,15,15,5,112,15,110,15,587,15,505,15,1,108,15,106,121,1219,355,339,299,297,15,15,15,1217,1215]),([w6,w18,w37,w139,w176,w222,w308,w634,w709],[17,941,43,359,43,603,5,427,43,427,5,931,43,43,43,362,43,5,43,43,43,43,27,1371,43,43,17,911,359,561,359,43,3,597,359,597,359,531,3,43,359,43,27,1247,43,875,875,43,233,421,69,1211,1203,43,27,901,62,43,1229,43,3,677,545,857,3,655,655,43,1201,43,43,509,43,381,5,671,43,43,43,43,3,865,385,43,43,653,653,43,3,43,855,43,43,43,43,359,1283,1263,43,505,583,43,43]),([w6,w18,w37,w139,w176,w222,w308,w355,w709],[17,99,99,151,27,1393,99,151,51,1385,99,99,99,151,69,1375,99,99,99,99,27,99,1,893,893,151,1249,151,1225,99,115,151,1205,99,1,99,1185,459,27,151,1,1307,151,99,151,151,47,1291,151,99,151,99,1,151,151,99,93,151,151,99,51,1199,151,99,151,845,99,151,99,99,1,1241,99,99,99,455,77,1221,151,99,151,99,93,151,99,99,99,849,1,99,99,1327,151,151,99,151,99,99,1195]),([w6,w18,w139,w176,w222,w308,w355,w634,w709],[17,909,5,689,5,1411,260,65,254,351,5,525,525,1405,595,464,685,65,51,1409,246,65,753,701,1303,65,3,351,1287,699,177,921,3,523,523,65,1277,65,199,65,3,905,905,351,903,579,51,1313,3,65,843,65,65,351,65,447,51,527,65,527,5,1309,65,65,65,65,3,127,351,907,351,299,351,65,65,1301,351,65,75,1285,3,1299,250,65,1279,65,899,65,51,897,897,65,65,65,537,1351,1315,65,351,1293,1281,65,65])]
def level0Part3 : List (List ℕ × List ℕ) := [([w18,w37,w139,w176,w222,w308,w355,w634,w709],[1,484,367,139,123,486,3,253,253,492,469,498,1,508,386,500,3,504,449,195,137,933,1,937,418,462,402,1403,21,307,398,466,369,713,605,537,372,1,470,378,468,420,448,3,1395,415,607,137,257,388,257,3,452,380,450,651,711,53,1389,227,7,1,432,390,426,7,431,382,430,533,451,3,13,13,404,1369,1381,1367,929,45,303,303,410,13,364,13,1377,3,707,384,400,535,275,705,925,1,393,393,394,45,1365,506,1407,491,209,412,157,392,1363,1361]),([w6,w18,w37,w139,w176,w222,w308,w355,w634],[117,353,117,149,1,1391,117,149,45,1383,117,117,117,149,1,1373,117,117,117,117,117,449,51,1349,353,149,353,149,353,117,51,353,353,117,69,353,51,353,149,149,65,1305,149,117,149,149,51,1289,149,117,149,117,149,843,149,117,1,149,149,117,69,1259,149,117,1,149,15,117,117,117,27,1239,117,117,27,117,1,963,149,117,149,117,149,453,27,117,1,117,117,855,117,353,149,149,117,149,117,117,1197]),([w6,w18,w37,w139,w176,w222,w355,w634,w709],[63,107,107,923,21,63,107,63,3,1387,107,358,107,1359,107,1379,107,107,3,927,107,107,5,129,107,913,107,1321,107,284,5,107,5,693,107,693,69,1333,107,107,107,107,65,1273,3,521,1227,521,661,1275,545,903,1207,107,3,1297,80,107,128,675,69,869,69,863,47,861,861,107,859,107,15,867,3,659,77,1245,82,107,657,107,851,507,1209,107,5,503,503,107,849,107,3,107,77,107,107,107,1295,1267,515,1223,1213,107,107]),([w6,w18,w37,w139,w222,w308,w355,w634,w709],[7,1357,229,53,1,446,192,354,166,95,1,203,156,422,148,424,511,429,7,223,138,428,5,11,11,280,1251,335,5,235,168,235,883,320,5,881,51,169,169,322,877,1339,11,2,11,73,174,389,51,301,158,264,543,423,513,251,5,687,140,266,1,228,172,220,673,333,69,245,245,222,1,361,361,224,667,183,1,176,381,215,455,173,5,180,29,879,1,162,146,160,589,515,134,669,201,5,154,142,152,59,1237,9,328,41,226,182,1243,721,1233,1231])]
def level0Part4 : List (List ℕ × List ℕ) := [([w6,w18,w37,w176,w222,w308,w355,w634,w709],[37,425,37,367,3,1401,37,37,37,349,37,637,37,1397,37,1399,37,37,3,935,37,37,5,895,216,37,5,591,591,349,419,237,5,887,37,681,681,37,885,37,37,37,3,37,519,349,51,1311,857,579,845,37,3,37,15,891,37,349,37,593,3,683,37,683,27,1271,37,37,37,37,15,1269,349,581,349,37,5,37,27,1257,27,889,206,37,1253,37,1255,37,3,679,679,37,37,37,37,465,1317,37,349,1265,1261,37,37]),([w6,w37,w139,w176,w222,w308,w355,w634,w709],[17,17,1,17,3,329,17,488,1,494,17,496,17,195,3,502,17,17,3,365,17,329,17,919,17,467,17,467,17,701,17,341,3,338,17,336,17,329,1,363,17,363,17,917,17,17,1,332,17,330,17,465,17,15,1341,329,318,329,601,3,329,27,391,329,324,329,326,1,1335,337,695,459,285,61,312,27,461,461,302,1,691,691,304,529,306,853,81,3,300,179,1325,17,17,17,329,697,1331,1329,1323,773]),([w6,w18,w37,w139,w176,w222,w308,w355,w634,w709],[17,499,5,482,276,348,5,27,37,1,444,190,352,69,0,3,416,114,356,27,90,360,93,107,1,396,66,366,27,50,368,51,5,117,3,376,28,370,5,17,1,129,230,278,69,69,116,282,93,1193,3,308,92,286,93,70,288,51,359,1,298,52,290,51,847,3,296,38,292,5,5,65,65,1,272,188,232,1,65,1,262,120,236,27,96,238,115,1189,1,252,72,240,1,1,10,65,1,248,30,242,12,126,194,115,349,1,208,94,196,115,1,1187,1,71,54,198,1,37,1,204,40,200,14,16,15,501,3,164,88,124,3,27,43,1,150,56,130,177,99,3,144,42,132,3,3,15,1,127,74,98,177,177,3,149,3,104,32,100,3,383,417,1,86,48,68,1,99,1,84,44,78,18,20,22,43,1,64,34,60,24,8,121,179,3,46,26,36,3,374,5,294,5,244,1,202,1,136,3,102,3,76,1,58,1,6,3,4,3])]
def level0Chunks := [level0Part0,level0Part1,level0Part2,level0Part3,level0Part4]
def level0 := joinChunks level0Chunks
def rows0 := level0.map Prod.fst
def entryCodes : List ℕ := [1169,1171,1179,1161,1163,26,1175,1183,1165,1167,20,1173,201,1159,12,18,1181,1177,0,28,2,8,10,16,4,6,30,1157,425,32,341,22,14,34,24,36]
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
lemma catalogOK : catalog.all (accepts) = true := by
  apply allChunks
  simp only [catalogChunks,List.all_cons,List.all_nil,catalogC0,catalogC1,catalogC2,catalogC3,catalogC4,catalogC5,catalogC6,catalogC7,catalogC8,catalogC9,catalogC10,catalogC11,catalogC12,catalogC13,catalogC14,catalogC15,catalogC16,catalogC17,catalogC18,catalogC19,catalogC20,catalogC21,catalogC22,catalogC23,catalogC24,catalogC25,catalogC26,catalogC27,catalogC28,catalogC29,catalogC30,catalogC31,catalogC32,catalogC33,catalogC34,catalogC35,catalogC36,catalogC37,catalogC38,catalogC39,catalogC40,catalogC41,catalogC42,catalogC43,catalogC44,catalogC45,catalogC46,catalogC47,catalogC48,catalogC49,catalogC50,catalogC51,catalogC52,catalogC53,catalogC54,catalogC55,catalogC56,catalogC57,catalogC58,catalogC59,catalogC60,catalogC61,catalogC62,catalogC63,catalogC64,catalogC65,catalogC66,catalogC67,catalogC68,catalogC69,catalogC70,catalogC71,catalogC72,catalogC73,catalogC74,catalogC75,catalogC76,catalogC77,catalogC78,catalogC79,catalogC80,catalogC81,catalogC82,catalogC83,catalogC84,catalogC85,catalogC86,catalogC87,catalogC88,catalogC89,catalogC90,catalogC91,catalogC92,catalogC93,catalogC94,catalogC95,catalogC96,catalogC97,catalogC98,catalogC99,catalogC100,catalogC101,catalogC102,catalogC103,catalogC104,catalogC105,catalogC106,catalogC107,catalogC108,catalogC109,catalogC110,catalogC111,catalogC112,catalogC113,catalogC114,catalogC115,catalogC116,catalogC117,catalogC118,catalogC119,catalogC120,catalogC121,catalogC122,catalogC123,catalogC124,catalogC125,catalogC126,catalogC127,catalogC128,catalogC129,catalogC130,catalogC131,catalogC132,catalogC133,catalogC134,catalogC135,catalogC136,catalogC137,catalogC138,catalogC139,Bool.and_self]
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
lemma level1C56 : level1Part56.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C57 : level1Part57.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C58 : level1Part58.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C59 : level1Part59.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C60 : level1Part60.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C61 : level1Part61.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C62 : level1Part62.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C63 : level1Part63.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1C64 : level1Part64.all (rowOK catalog rows2 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma level1OK : level1.all (rowOK catalog rows2 8) = true := by
  apply allChunks
  simp only [level1Chunks,List.all_cons,List.all_nil,level1C0,level1C1,level1C2,level1C3,level1C4,level1C5,level1C6,level1C7,level1C8,level1C9,level1C10,level1C11,level1C12,level1C13,level1C14,level1C15,level1C16,level1C17,level1C18,level1C19,level1C20,level1C21,level1C22,level1C23,level1C24,level1C25,level1C26,level1C27,level1C28,level1C29,level1C30,level1C31,level1C32,level1C33,level1C34,level1C35,level1C36,level1C37,level1C38,level1C39,level1C40,level1C41,level1C42,level1C43,level1C44,level1C45,level1C46,level1C47,level1C48,level1C49,level1C50,level1C51,level1C52,level1C53,level1C54,level1C55,level1C56,level1C57,level1C58,level1C59,level1C60,level1C61,level1C62,level1C63,level1C64,Bool.and_self]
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
lemma leaf0 : nopt 8 [w6,w18,w37,w191,w993,w1024] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf1 : nopt 8 [w6,w18,w37,w222,w244,w993,w1024] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf2 : nopt 8 [w6,w18,w37,w244,w993,w1024] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf3 : nopt 8 [w6,w18,w244,w993,w1024] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf4 : nopt 8 [w6,w37,w139,w222,w993,w1024,w1042] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf5 : nopt 8 [w6,w37,w139,w993,w1024,w1042] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf6 : nopt 8 [w18,w37,w139,w222,w993,w1024,w1038] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf7 : nopt 8 [w18,w37,w139,w993,w1024,w1038] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf8 : nopt 8 [w18,w37,w191,w308,w634,w1024,w1038] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf9 : nopt 8 [w18,w176,w222,w308,w372,w778,w828] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf10 : nopt 8 [w18,w176,w308,w355,w778,w828,w941] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf11 : nopt 8 [w18,w222,w308,w355,w778,w828,w930] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf12 : nopt 8 [w37,w139,w308,w634,w709,w1024,w1057] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf13 : nopt 8 [w37,w139,w355,w634,w709,w993,w1057] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf14 : nopt 8 [w37,w222,w228,w308,w709,w828,w930] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf15 : nopt 8 [w37,w308,w355,w634,w709,w828,w1057] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf16 : nopt 8 [w139,w308,w355,w634,w709,w778,w1057] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf17 : nopt 8 [w176,w222,w228,w308,w778,w828] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf18 : nopt 8 [w176,w222,w308,w372,w778,w828] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf19 : nopt 8 [w176,w222,w372,w778,w828] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf20 : nopt 8 [w176,w308,w355,w778,w828,w941] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf21 : nopt 8 [w222,w308,w355,w778,w828,w930] = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf22 : nopt 8 [w230,w380,w425,w634,w709] = false := by decide +kernel
lemma leafProof : ∀ l ∈ endpoint, l.Nodup → ¬ live bopP uopP M60 8 l.toFinset := by
  intro l hl hn h
  have yes := nopt_complete 8 l hn h
  simp only [endpoint,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · simp [leaf10] at yes
  · simp [leaf11] at yes
  · simp [leaf12] at yes
  · simp [leaf13] at yes
  · simp [leaf14] at yes
  · simp [leaf15] at yes
  · simp [leaf16] at yes
  · simp [leaf17] at yes
  · simp [leaf18] at yes
  · simp [leaf19] at yes
  · simp [leaf20] at yes
  · simp [leaf21] at yes
  · simp [leaf22] at yes
lemma proof2 : ∀ l ∈ rows2, l.Nodup → ¬ live bopP uopP M60 9 l.toFinset :=
  descend level2 endpoint soundCatalog leafProof level2OK
lemma proof1 : ∀ l ∈ rows1, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset :=
  descend level1 rows2 soundCatalog proof2 level1OK
lemma proof0 : ∀ l ∈ rows0, l.Nodup → ¬ live bopP uopP M60 11 l.toFinset :=
  descend level0 rows1 soundCatalog proof1 level0OK
theorem roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 11 l.toFinset :=
  grid_sound ROOTS entryCodes rows0 soundCatalog proof0 entryOK
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (29080998 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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

end PEqualNP.Outside.V_meta_124076__k12
namespace PEqualNP.Outside.V_meta_124076__k12.Finish
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds PEqualNP.Represents
theorem lower (D : Circuit) (hf : FanInTwo D) (hrep : Represents (fun (i j : Fin 5) => Nat.testBit 29080998 (5*i.val+j.val)) D) : 12 ≤ D.size := by
  by_contra h
  have hs : D.size ≤ 11 := by omega
  exact refute_core D (fun g hg => ⟨(hf g hg).1, (hf g hg).2, by simp [NT]⟩) hs hrep
end PEqualNP.Outside.V_meta_124076__k12.Finish

namespace PEqualNP.Outside.V_meta_124076__k12.Upper
private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 0]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [17]⟩, ⟨.and, [19, 18]⟩, ⟨.or, [12, 20]⟩], 21⟩

theorem proof :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080998 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro gate used
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl  <;> simp

end PEqualNP.Outside.V_meta_124076__k12.Upper

theorem PEqualNP.Outside.V_meta_124076__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080998 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080998 (5 * i.val + j.val)) C →
  12 ≤ C.size)) :=
  ⟨PEqualNP.Outside.V_meta_124076__k12.Upper.proof, fun C hf _ hr => PEqualNP.Outside.V_meta_124076__k12.Finish.lower C hf hr⟩
