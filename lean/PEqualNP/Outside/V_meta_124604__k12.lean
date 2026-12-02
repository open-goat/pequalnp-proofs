import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124604__k12

namespace PairFloor124604

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def P : ℕ := 0x9a
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def M60 : ℕ := 0x3ffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def P60 : ℕ := 0x400000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def M2 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def NGOAL : ℕ := 0xffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def NT : Bool := true

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def nneg (x : ℕ) : ℕ := Nat.xor M2 x

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def orB (x y : Bool) : Bool := Bool.rec y true x
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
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


set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def oneRow {r c : Nat} (p : Fin r × Fin c) := PEqualNP.Represents.oneEach p.1 p.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem refuteSamples {r c : Nat} (tbl : Fin r → Fin c → Bool) (rows : List (Fin r × Fin c)) (pins : List ℕ)
    (hX2P_len : (rows.map oneRow).length = 2 * P)
    (hX2P_wlen : ∀ w ∈ rows.map oneRow, w.length = 10)
    (hINP2P_nd : pins.Nodup)
    (hINP2P_cov : (List.range 10).all (fun i => let x := beh (rows.map oneRow) i
      Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true)
    (hGOAL_eq : enc (rows.map (fun p => tbl p.1 p.2)) = M60)
    (roots_ok : (pins.sublists.filter okRoot).all (fun l => !nopt 9 l) = true) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 9)
    (hrep : PEqualNP.Represents.Represents tbl C) : False := by
  have hinv : ∀ i, inAvail pins.toFinset (beh (rows.map oneRow) i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates (rows.map oneRow)) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF 10 (rows.map oneRow) pins.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := pins.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ pins.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 9 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 9 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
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
      · cases hlen : Nat.beq l.length (9 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ (pins.sublists.filter okRoot) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have yes := nopt_complete 9 l hl_nd hlive'
  have no := List.all_eq_true.mp roots_ok l hl_root
  rw [yes] at no
  exact Bool.noConfusion no


end CircP
end PairFloor124604
namespace PairFloor365687
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PairFloor124604
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def truth := (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 365687 (5*i.val+j.val))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def rows : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,2),(0,4),(0,4),(0,4),(0,4),(0,4),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(2,0),(2,0),(2,0),(2,0),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(0,4),(0,2),(0,0),(3,3),(0,0),(3,1),(0,1),(2,2),(0,0),(0,4),(0,4),(3,0),(0,4),(3,1),(2,0),(3,0),(1,1),(2,0),(3,3),(0,1),(0,1),(3,0),(1,0),(2,0),(0,2),(0,1),(3,3),(3,0),(0,0),(3,1),(3,0),(3,0),(3,3),(0,2),(3,0),(0,2),(1,0),(0,2),(0,4),(1,0),(0,1),(3,1),(2,0),(2,2),(3,3),(1,0),(1,0),(0,1),(1,0),(0,0),(2,0),(1,0),(3,0),(0,0),(0,0),(0,4),(0,4),(1,1),(3,1),(2,2),(1,1),(0,1),(3,1),(1,1),(2,0),(2,2),(1,0),(3,0),(3,3),(1,1),(0,2),(2,0),(2,2),(1,1),(0,2),(3,1),(0,0),(2,0),(3,0),(0,0),(3,1),(0,4),(0,1),(2,2),(0,2),(0,4),(3,1),(0,0),(2,2),(1,1),(1,0),(0,0),(2,0),(0,1),(0,2),(1,0),(3,0),(1,1),(1,1),(3,3),(2,0),(0,1),(0,2),(0,0),(3,1),(3,3),(2,2),(0,1),(0,3),(4,0),(0,3),(2,1),(4,1),(0,3),(1,2),(3,2),(4,2),(0,3),(1,4),(2,4),(3,4),(4,4),(1,2),(1,3),(1,4),(4,0),(1,2),(1,3),(1,4),(2,1),(4,1),(2,1),(2,3),(2,4),(4,0),(1,2),(2,1),(2,3),(2,4),(3,2),(4,2),(3,2),(3,4),(4,0),(2,1),(3,2),(3,4),(4,1),(0,3),(1,3),(2,3),(3,2),(3,4),(4,3),(4,1),(1,3),(4,2),(2,4),(4,3),(1,3),(4,2),(1,4),(2,3),(2,3),(1,2),(4,2),(4,0),(0,3),(4,2),(4,4),(0,3),(1,4),(4,2),(2,4),(1,4),(2,4),(2,1),(3,2),(1,4),(4,4),(4,4),(4,1),(2,4),(4,0),(1,4),(4,3),(1,4),(4,1),(0,3),(2,1),(0,3),(4,3),(3,2),(4,3),(4,0),(1,4),(3,4),(3,4),(4,1),(2,4),(4,4),(4,3),(3,4),(3,4),(0,3),(3,2),(1,3),(4,4),(3,2),(4,3),(2,1),(2,3),(2,3),(4,1),(4,3),(3,4),(4,4),(4,2),(4,4),(0,3),(2,3),(2,3),(1,2),(3,4),(3,4),(4,1),(4,4),(2,4),(2,4),(2,4),(1,3),(4,3),(1,2),(1,4),(1,2),(4,2),(1,3),(4,0),(4,0),(1,3),(4,3),(1,2),(4,3),(3,2),(4,2),(2,1),(1,2),(1,2),(2,3),(4,1),(2,1),(4,4),(4,0),(4,0),(1,3),(2,3),(4,4),(4,1),(4,2),(2,1),(1,3),(3,2)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def pins : List Nat := [0x20004001400012000040000000896381a2da5100878a05a84c605d5c00000003fff,0xc0018000000000100200010000020100800082467203c23401fd9253638b245000e0783c003,0x4200008f6160236e01573a808841110844f00000000880000060001000000580400000003e00,0x1ce855a2181d8a0d1a2ae04d85582241108844800000000000000000000000000000000000000,0x22148000e0c07002008106803081041ce8020210404420860c2010300002090200001ff800000,0x281880000800900100a0840000102404380006249889142883d8020c00886481800f0007c001c,0x41030a5d01000100201411204a208002077110001a180008924825824001040000000007fc000,0x4304164300e169480b4800123329c0084220894820000000400000400410100023f0000000000,0x80002000060204b0c4000800000619a00004200c240105206110404817b092a0a3ffe00000000,0x900368340108048004000844c44208e2011070110104601508200020a804000208001f80001e0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def roots := pins.sublists.filter okRoot
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def R1 := expand 8 roots
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem lenChecked : (rows.map oneRow).length = 2 * P := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem widthChecked : ∀ w ∈ rows.map oneRow, w.length = 10 := by
  intro w hw
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
  simp [oneRow, PEqualNP.Represents.oneEach]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem pinsDistinct : pins.Nodup := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem pinsCovered : (List.range 10).all (fun i =>
    let x := beh (rows.map oneRow) i
    Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem targetCorrect : enc (rows.map (fun p => truth p.1 p.2)) = M60 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w0 : ℕ := 0xc00180002000401142001300004201008089e3c7f2dbd33487ff97fb6feb7d5c00e0783ffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w1 : ℕ := 0x4200008f6160236e01573a808841110844f00000000880000060001000000580400000003e00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w2 : ℕ := 0x1ce855a2181d8a0d1a2ae04d85582241108844800000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w3 : ℕ := 0x22148000e0c07002008106803081041ce8020210404420860c2010300002090200001ff800000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w4 : ℕ := 0x281880000800900100a0840000102404380006249889142883d8020c00886481800f0007c001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w5 : ℕ := 0x41030a5d01000100201411204a208002077110001a180008924825824001040000000007fc000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w6 : ℕ := 0x4304164300e169480b4800123329c0084220894820000000400000400410100023f0000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w7 : ℕ := 0xc0018000000000100200010000020100800082467203c23401fd9253638b245000e0783c003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w8 : ℕ := 0x281880000820904101e084120010640438008f6799abde7983df8a0da8cc64dddc0f0007c3fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w9 : ℕ := 0x20004001400012000040000000896381a2da5100878a05a84c605d5c00000003fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w10 : ℕ := 0x22d48180e0c07002108306813081061de8820292467623c63c21fdb253638b265000fff83c003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w11 : ℕ := 0x1ce855aafe1f8a3ffa3ff3ed8ddc335194cf44800000880000060001000000580400000003e00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w12 : ℕ := 0x45230a5df7160336e01573a84aa49112877f10001a188808924e25834001045804000007ffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w13 : ℕ := 0x80002000060204b0c4000800000619a00004200c240105206110404817b092a0a3ffe00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w14 : ℕ := 0x84202008f61606b6e4157ba8088619b0844f200c24018d206116404917b092f8a7ffe00003e00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w15 : ℕ := 0x5fec57e318fdeb4d1b6ae05fb779e24952a8cdc820000000400000400410100023f0000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w16 : ℕ := 0x3cf8d5a2181d9a0d1aaae44d85582645388846a49889142883d8020c00886481800f0007c001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w17 : ℕ := 0x43071e5f01e169482b5c11327b29c00a477199483a180008d24825c24411140023f00007fc000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w18 : ℕ := 0x900368340108048004000844c44208e2011070110104601508200020a804000208001f80001e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w19 : ℕ := 0x26348008f6d67236e09577a83885151cec4f02104044a8860c2610310002095a04001ff803e00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w20 : ℕ := 0x9ceb7db6191d8e8d1e2ae84dc55a2ae3119874910104601508200020a804000208001f80001e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w21 : ℕ := 0xd1036a7d0108058024141964ce6288e2077170111b1c601d9a6825a2e805040208001f87fc1e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w22 : ℕ := 0x41c30bdd01000100301611214a20820307f110825e7a03cab649fd9253638f245000e07ffc003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w23 : ℕ := 0x691b8a5d0900910120b495204a30a4063f7116249a99142893d8278e40896481800f0007fc01c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w24 : ℕ := 0x80c02180060204b0d402080100061ba10084208e667307e27511fdda57f39ba4f3ffe0783c003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w25 : ℕ := 0xa818a0000e0294b1c4a08c0000163da43804262cbc891528e3d8424c17b8f6a1a3ffe007c001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w26 : ℕ := 0x2a1c8000e8c0f00300a186803091241cf8020634d8cd34ae8ff8123c008a6d83800f1fffc001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w27 : ℕ := 0x63149643e0e1794a0bc9069233a9c41cea228b58604420864c2010700412190223f01ff800000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w28 : ℕ := 0x90036834070a04b0c4000844c44619e20114701d2505653569304068bfb492a2abffff80001e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w29 : ℕ := 0x22148000e0e0704201c106923081441ce8028b73c1e6fad70ca79a35a84e695f5c001ff803fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w30 : ℕ := 0x3efcd5a2f8ddfa0f1aabe6cdb5d9265df88a4690404420860c2010300002090200001ff800000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w31 : ℕ := 0x20108000000010000080040000000404280002000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w32 : ℕ := 0xb217e834e1c8748204810ec4f4c30cfee9127211414460970c201030a806090208001ff8001e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w33 : ℕ := 0x90036834012804c005400856c44248e20110f97381a6fa5508a78a25a84c605f5c001f8003fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w34 : ℕ := 0x90c369b40108048014020845c4420ae301907093477663d73c21fdb2fb678b265800fff83c1e3
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w35 : ℕ := 0x9423683cf71e06b6e4157becccc619f2855f70110104e81508260021a804005a0c001f8003fe0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w36 : ℕ := 0x4304164300e169480b4800123329c0084220896ba1a2da5140878a45ac5c705d7ff0000003fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w37 : ℕ := 0x43c417c300e169481b4a00133329c20942a089ca667203c27401fdd257739b2473f0e0783c003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w38 : ℕ := 0x6b1c964308e1f9490be884123339e40c7a208f6cb8891428c3d8024c04987481a3ff0007c001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w39 : ℕ := 0xbcfbe9bcff1e96b7f4b7ffedccd63ff7bddf76b7dfffffffbfffffbffbefefffdc0ffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w40 : ℕ := 0x4200008f6360276e15573ba08845110844f896381a2da5100878a05a84c605d5c00000003fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w41 : ℕ := 0x41030a5d01200140215411324a20c002077199639bbada5992cfaf87e84d645d5c000007fffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w42 : ℕ := 0x2c388008fe169237e0b5f7a808943514bc4f062498899c2883de020d008864d9840f0007c3e1c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w43 : ℕ := 0xc1032a5d070205b0e41419204a2699a20775300c3e190528f35865ca57b196a0a3ffe007fc000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w44 : ℕ := 0xc304364306e36df8cf480812332fd9a84224a94c240105206110404817b092a0a3ffe00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w45 : ℕ := 0xffffffffffdfffbffebfffedffffbfffffff769c7e5d25aeff7875fa57b39fa2a3fffffffc000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w46 : ℕ := 0xfbdffff709e9fdc91fea8c57f77beeef7bb0ffffffff77fffff9fffeffffffa7fbfffffffc1ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w47 : ℕ := 0xddeb7fff1f3f8ffdff7ef97fcf7efbe317fdfdefbfbbdf79f3dfefcffffdf6fdffffe007fffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w48 : ℕ := 0xd7e77ffff7ff6ffeff5f7bffffefdbfbc7fff9db6776ebd77c27fdf3ff779b7e7ff0fff83ffe3
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w49 : ℕ := 0xbefcf5a2fefffeffdfebeedfb5df7ffdf88eefffe5e7fff76db7da7dbffefbfffffffff803fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w50 : ℕ := 0x7fffdffff9fdfb4f3bfff7fffff9e65ffffbdff3dbfefadf9eefbfb7e84f6d5f5c001ffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w51 : ℕ := 0x6ffc97cbfef7fb7ffbfff7bb3bbdf71dfeef8feefefb9feaf7dfffdf57fbfffdf7ffe07fffe1f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w52 : ℕ := 0x880000060001000000580400000003e00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w53 : ℕ := 0x4e00188f6160236f01773a90884131184cf008246728bc23407fd9353638b7c5400e0783fe03
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w54 : ℕ := 0x28d881800800900110a2840100102605388006a6defb17eab7d9ff9e53ebefa5d00fe07ffc01f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w55 : ℕ := 0x820000000400000400410100023f0000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w56 : ℕ := 0x9ce875a21e1f8ebdde2ae84d855e3be1108c648c240105206110404817b092a0a3ffe00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w57 : ℕ := 0x1ce855a2181d8a0d1a2ae04d8558224110884482467203c23401fd9253638b245000e0783c003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p0 : List (List ℕ) := [[w0,w1,w2,w3,w4,w5,w6],[w7,w1,w2,w3,w8,w5,w6],[w9,w1,w2,w10,w4,w5,w6],[w9,w7,w11,w3,w4,w5,w6],[w9,w7,w2,w3,w4,w6,w12],[w0,w1,w2,w3,w4,w6,w13],[w7,w1,w2,w3,w8,w6,w13],[w9,w1,w2,w10,w4,w6,w13],[w9,w7,w11,w3,w4,w6,w13],[w9,w7,w2,w3,w4,w6,w14],[w9,w7,w1,w3,w4,w15,w13],[w0,w1,w2,w4,w5,w6,w13],[w9,w7,w11,w4,w5,w6,w13],[w9,w7,w2,w4,w6,w12,w13],[w9,w7,w2,w4,w5,w6,w14],[w9,w7,w1,w16,w5,w6,w13],[w9,w7,w1,w4,w5,w15,w13],[w9,w7,w1,w2,w4,w17,w13],[w9,w7,w3,w4,w6,w12,w13],[w9,w7,w3,w4,w5,w6,w14],[w9,w7,w1,w3,w4,w17,w13],[w1,w2,w10,w4,w5,w6,w13],[w7,w1,w3,w4,w5,w15,w13],[w7,w1,w2,w3,w4,w17,w13],[w9,w7,w11,w3,w4,w5,w18],[w9,w7,w2,w19,w4,w5,w18],[w9,w7,w2,w3,w4,w12,w18],[w9,w7,w1,w3,w4,w5,w20],[w9,w7,w1,w2,w3,w4,w21],[w0,w1,w2,w3,w5,w6,w18],[w9,w1,w2,w3,w22,w6,w18],[w9,w7,w11,w3,w5,w6,w18],[w9,w7,w2,w19,w5,w6,w18],[w9,w7,w1,w3,w5,w6,w20],[w0,w2,w3,w4,w5,w6,w18],[w7,w2,w3,w8,w5,w6,w18],[w9,w7,w3,w4,w5,w6,w20],[w9,w7,w2,w3,w4,w6,w21],[w1,w2,w3,w8,w5,w6,w18],[w9,w11,w3,w4,w5,w6,w18],[w9,w1,w3,w4,w5,w6,w20],[w9,w1,w2,w3,w6,w23,w18],[w9,w1,w2,w3,w4,w24,w18],[w9,w7,w11,w3,w4,w13,w18],[w9,w7,w2,w19,w4,w13,w18],[w9,w7,w1,w3,w4,w13,w20],[w9,w7,w1,w2,w3,w18,w25],[w9,w1,w2,w4,w5,w24,w18],[w9,w7,w11,w4,w5,w13,w18],[w9,w7,w2,w4,w12,w13,w18],[w9,w7,w1,w16,w5,w13,w18],[w9,w7,w19,w4,w5,w13,w18],[w9,w7,w3,w4,w12,w13,w18],[w9,w7,w1,w26,w5,w13,w18],[w9,w7,w1,w3,w4,w13,w21],[w1,w2,w3,w4,w5,w24,w18],[w7,w1,w2,w3,w5,w18,w25],[w0,w1,w2,w3,w6,w13,w18],[w9,w1,w2,w3,w6,w24,w18],[w9,w7,w11,w3,w6,w13,w18],[w9,w7,w2,w19,w6,w13,w18],[w9,w7,w1,w3,w15,w13,w18],[w9,w7,w1,w3,w6,w13,w20],[w9,w7,w1,w2,w27,w13,w18],[w0,w2,w3,w4,w6,w13,w18],[w7,w2,w3,w8,w6,w13,w18],[w9,w7,w3,w4,w15,w13,w18],[w9,w7,w3,w4,w6,w13,w20],[w9,w7,w2,w4,w27,w13,w18],[w9,w7,w2,w3,w4,w6,w28],[w1,w2,w3,w29,w4,w6,w13,w18],[w1,w2,w3,w8,w6,w13,w18],[w9,w11,w3,w4,w6,w13,w18],[w9,w1,w3,w4,w30,w6,w13,w18],[w9,w1,w3,w4,w15,w13,w18],[w9,w1,w3,w4,w6,w13,w20],[w9,w1,w2,w31,w3,w6,w13,w18],[w9,w1,w2,w3,w4,w6,w13,w32],[w9,w1,w2,w3,w6,w18,w25],[w0,w1,w2,w5,w6,w13,w18],[w7,w1,w2,w5,w6,w13,w33],[w9,w1,w2,w22,w6,w13,w18],[w9,w1,w2,w5,w6,w24,w18],[w9,w7,w11,w5,w6,w13,w18],[w9,w7,w1,w5,w15,w13,w18],[w9,w1,w3,w5,w6,w13,w18,w34],[w9,w7,w19,w5,w6,w13,w18],[w9,w7,w3,w5,w6,w13,w18,w35],[w9,w7,w1,w5,w27,w13,w18],[w9,w7,w1,w3,w6,w13,w18,w21],[w9,w7,w1,w3,w5,w6,w18,w28],[w1,w2,w3,w22,w6,w13,w18],[w1,w2,w3,w5,w6,w24,w18],[w7,w1,w3,w5,w15,w13,w18],[w7,w1,w2,w5,w27,w13,w18],[w0,w2,w4,w5,w6,w13,w18],[w7,w2,w4,w5,w6,w13,w33],[w9,w7,w16,w5,w6,w13,w18],[w9,w7,w4,w5,w15,w13,w18],[w9,w7,w2,w4,w17,w13,w18],[w1,w2,w4,w5,w6,w13,w33],[w9,w11,w4,w5,w6,w13,w18],[w9,w1,w16,w5,w6,w13,w18],[w9,w1,w4,w5,w15,w13,w18],[w7,w3,w4,w5,w6,w36,w13,w18],[w9,w3,w4,w5,w6,w37,w13,w18],[w9,w7,w26,w5,w6,w13,w18],[w9,w7,w4,w5,w27,w13,w18],[w9,w7,w4,w5,w6,w27,w13,w18],[w9,w7,w3,w5,w6,w38,w13,w18],[w9,w7,w3,w4,w17,w13,w18],[w9,w7,w3,w4,w6,w17,w13,w18],[w9,w7,w3,w4,w6,w13,w21],[w9,w7,w3,w4,w5,w6,w28],[w9,w7,w3,w4,w5,w6,w13,w18,w39],[w9,w40,w3,w4,w5,w6,w13,w18],[w9,w1,w29,w4,w5,w6,w13,w18],[w1,w3,w29,w4,w5,w6,w13,w18],[w9,w1,w3,w8,w5,w6,w13,w18],[w9,w1,w3,w4,w41,w6,w13,w18],[w1,w3,w4,w5,w41,w6,w13,w18],[w1,w3,w4,w5,w6,w36,w13,w18],[w9,w1,w3,w4,w5,w6,w13,w33],[w9,w1,w19,w4,w5,w6,w13,w18],[w9,w1,w3,w42,w5,w6,w13,w18],[w9,w3,w4,w42,w5,w6,w13,w18],[w9,w1,w3,w4,w6,w12,w13,w18],[w9,w1,w3,w4,w5,w6,w14,w18],[w9,w1,w3,w4,w5,w6,w13,w35],[w9,w3,w4,w5,w6,w13,w18,w35],[w9,w1,w31,w3,w5,w6,w13,w18],[w9,w1,w4,w26,w5,w6,w13,w18],[w9,w1,w4,w5,w6,w27,w13,w18],[w9,w1,w3,w4,w5,w6,w13,w32],[w9,w1,w3,w5,w6,w23,w13,w18],[w9,w1,w3,w4,w5,w38,w13,w18],[w9,w1,w3,w5,w6,w38,w13,w18],[w9,w1,w3,w5,w6,w13,w18,w25],[w9,w1,w3,w4,w6,w17,w13,w18],[w9,w1,w3,w4,w5,w6,w18,w43],[w9,w1,w3,w4,w6,w13,w18,w43],[w9,w1,w3,w4,w6,w13,w18,w21],[w9,w1,w3,w4,w5,w13,w18,w44],[w9,w1,w3,w4,w5,w6,w18,w28],[w1,w3,w4,w5,w6,w13,w18,w45],[w9,w3,w4,w5,w6,w13,w18,w46],[w9,w1,w4,w5,w6,w13,w18,w47],[w9,w1,w3,w5,w6,w13,w18,w48],[w9,w1,w3,w4,w6,w13,w18,w49],[w9,w1,w3,w4,w5,w13,w18,w39],[w9,w1,w3,w4,w5,w6,w50,w18],[w9,w1,w3,w4,w5,w6,w51,w13],[w52,w9,w7,w3,w4,w5,w6,w13,w18],[w9,w7,w1,w29,w4,w5,w6,w13,w18],[w9,w7,w1,w3,w4,w41,w6,w13,w18],[w7,w1,w3,w4,w5,w36,w13,w18],[w9,w7,w1,w3,w4,w5,w36,w13,w18],[w7,w1,w3,w4,w5,w6,w36,w13,w18],[w9,w7,w53,w3,w4,w5,w6,w13,w18],[w9,w7,w1,w3,w54,w5,w6,w13,w18],[w9,w7,w1,w3,w4,w5,w37,w13,w18],[w9,w7,w1,w3,w4,w5,w6,w13,w34],[w9,w7,w19,w4,w5,w6,w13,w18],[w9,w7,w1,w19,w4,w5,w6,w13,w18],[w9,w7,w3,w19,w4,w5,w6,w13,w18],[w9,w7,w3,w4,w42,w5,w6,w13,w18]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p1 : List (List ℕ) := [[w9,w7,w3,w4,w6,w12,w13,w18],[w9,w7,w1,w3,w4,w6,w12,w13,w18],[w9,w7,w3,w4,w5,w6,w12,w13,w18],[w9,w7,w3,w4,w5,w6,w14,w18],[w9,w7,w1,w3,w4,w5,w6,w14,w18],[w9,w7,w3,w4,w5,w6,w13,w14,w18],[w9,w7,w3,w4,w5,w6,w13,w18,w35],[w9,w7,w1,w26,w5,w6,w13,w18],[w9,w7,w1,w3,w26,w5,w6,w13,w18],[w9,w7,w1,w4,w26,w5,w6,w13,w18],[w9,w7,w1,w4,w5,w27,w13,w18],[w9,w7,w1,w3,w4,w5,w27,w13,w18],[w9,w7,w1,w4,w5,w6,w27,w13,w18],[w9,w7,w1,w3,w4,w5,w38,w13,w18],[w9,w7,w1,w3,w4,w17,w13,w18],[w9,w7,w1,w3,w4,w5,w17,w13,w18],[w9,w7,w1,w3,w4,w6,w17,w13,w18],[w9,w7,w1,w3,w4,w6,w13,w18,w43],[w9,w7,w1,w3,w4,w6,w13,w21],[w9,w7,w1,w3,w4,w5,w6,w13,w21],[w9,w7,w1,w3,w4,w6,w13,w18,w21],[w55,w9,w7,w1,w3,w4,w5,w13,w18],[w9,w7,w1,w3,w4,w5,w6,w28],[w9,w7,w1,w3,w4,w5,w6,w13,w28],[w9,w7,w1,w3,w4,w5,w6,w18,w28],[w7,w3,w4,w5,w15,w13,w18],[w7,w2,w4,w5,w27,w13,w18],[w7,w2,w3,w4,w17,w13,w18],[w1,w3,w4,w5,w15,w13,w18],[w1,w3,w4,w5,w6,w13,w18,w56],[w1,w2,w4,w5,w6,w13,w32],[w1,w2,w3,w6,w23,w13,w18],[w1,w2,w3,w5,w6,w18,w25],[w1,w2,w3,w5,w6,w13,w18,w25],[w1,w2,w3,w4,w6,w13,w18,w43],[w1,w2,w3,w4,w5,w13,w18,w44],[w40,w2,w3,w4,w5,w6,w13,w18],[w1,w2,w3,w8,w5,w6,w13,w18],[w1,w2,w3,w4,w5,w6,w13,w33],[w9,w11,w3,w4,w5,w6,w13,w18],[w9,w1,w3,w16,w5,w6,w13,w18],[w9,w1,w3,w4,w5,w15,w13,w18],[w9,w1,w3,w4,w5,w6,w13,w20],[w9,w1,w2,w4,w5,w6,w13,w32],[w9,w1,w2,w3,w6,w23,w13,w18],[w9,w1,w2,w3,w5,w6,w18,w25],[w9,w1,w2,w3,w4,w5,w18,w44],[w7,w1,w2,w3,w4,w5,w36,w13,w18],[w9,w1,w57,w3,w4,w5,w6,w13,w18],[w9,w7,w11,w3,w4,w5,w6,w13,w18],[w9,w7,w2,w19,w4,w5,w6,w13,w18],[w9,w7,w2,w3,w4,w6,w12,w13,w18],[w9,w7,w2,w3,w4,w5,w6,w14,w18],[w9,w7,w1,w3,w16,w5,w6,w13,w18],[w9,w7,w1,w3,w4,w5,w15,w13,w18],[w9,w7,w1,w3,w4,w5,w6,w13,w20],[w9,w7,w1,w2,w26,w5,w6,w13,w18],[w9,w7,w1,w2,w4,w5,w27,w13,w18],[w9,w7,w1,w2,w3,w4,w17,w13,w18]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p2 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w6,w13,w21],[w9,w7,w1,w2,w3,w4,w5,w6,w28]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def literal := (List.append p0 (List.append p1 p2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem coverage : R1 = literal := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c0 : p0.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c1 : p1.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c2 : p2.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem joinPages {a b : List (List ℕ)} (x : a.all (fun s => !nopt 8 s) = true)
    (y : b.all (fun s => !nopt 8 s) = true) : (a++b).all (fun s => !nopt 8 s) = true := by
  simp only [List.all_append, x, y, Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem allPages : literal.all (fun s => !nopt 8 s) = true := (joinPages c0 (joinPages c1 c2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem rootsClosed : roots.all (fun s => !nopt 9 s) = true := by
  apply expand_refute 7 roots
  · decide +kernel
  · change R1.all (fun s => !nopt 8 s) = true
    rw [coverage]; exact allPages
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 365687 (5*i.val+j.val)) C) :
    10 ≤ C.size := by
  by_contra! hs
  exact refuteSamples truth rows pins lenChecked widthChecked pinsDistinct pinsCovered targetCorrect rootsClosed C
    (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
end PairFloor365687

namespace PairFloor2904535
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PairFloor124604
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def truth := (fun (i : Fin 4) (j : Fin 6) => Nat.testBit 2904535 (6*i.val+j.val))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def rows : List (Fin 4 × Fin 6) := [(0,0),(0,0),(0,1),(0,1),(0,1),(0,2),(0,2),(0,2),(0,4),(0,4),(0,4),(0,4),(0,4),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(1,1),(1,0),(1,1),(1,2),(0,0),(0,2),(1,0),(0,0),(0,1),(3,0),(3,1),(3,3),(1,1),(1,1),(3,3),(0,2),(2,0),(0,1),(3,0),(3,0),(1,2),(2,0),(3,3),(1,1),(0,0),(1,0),(3,0),(1,0),(0,4),(0,2),(3,3),(0,4),(3,3),(0,2),(1,0),(2,0),(1,1),(0,2),(3,1),(2,0),(2,0),(3,3),(0,2),(0,0),(1,2),(2,2),(0,1),(0,0),(1,0),(3,1),(3,1),(2,2),(0,1),(3,0),(2,2),(3,0),(1,0),(1,2),(0,2),(0,1),(1,0),(0,4),(3,1),(1,2),(0,4),(2,2),(1,2),(0,2),(3,1),(0,0),(2,2),(2,2),(0,0),(3,1),(1,0),(0,1),(3,0),(0,4),(0,4),(3,1),(0,0),(3,0),(1,2),(1,1),(0,0),(2,0),(0,1),(0,2),(1,1),(3,0),(2,0),(1,2),(2,0),(0,1),(0,4),(0,0),(2,2),(0,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,3),(0,5),(0,3),(0,5),(2,1),(0,3),(0,5),(3,2),(0,3),(0,5),(1,4),(2,4),(3,4),(1,3),(1,4),(1,5),(1,3),(1,4),(1,5),(2,1),(1,3),(1,4),(1,5),(3,2),(2,1),(2,3),(2,4),(2,5),(2,1),(2,3),(2,4),(2,5),(3,2),(3,2),(3,4),(3,5),(2,1),(3,2),(3,4),(3,5),(0,3),(1,3),(2,3),(3,2),(3,4),(3,5),(3,5),(0,5),(0,5),(3,4),(2,3),(1,4),(2,1),(3,5),(1,3),(2,1),(2,3),(1,4),(2,4),(3,4),(2,1),(2,4),(3,2),(3,2),(2,4),(1,4),(0,5),(1,5),(2,5),(2,3),(2,4),(3,4),(0,5),(2,3),(3,2),(2,3),(0,5),(2,1),(2,4),(2,5),(2,4),(0,5),(0,3),(1,3),(1,3),(3,4),(3,5),(1,5),(1,5),(3,2),(0,3),(3,5),(1,4),(2,5),(3,2),(0,5),(1,4),(1,3),(3,5),(2,3),(0,3),(1,5),(3,5),(3,5),(2,1),(2,4),(0,3),(2,3),(2,4),(2,4),(1,3),(1,4),(2,1),(3,5),(1,5),(1,4),(0,5),(3,4),(1,5),(0,3),(2,5),(2,3),(0,3),(1,5),(3,5),(2,5),(1,3),(1,3),(2,3),(3,2),(2,1),(1,3),(1,5),(3,4),(2,5),(2,5),(0,3),(2,5),(1,4),(2,5),(2,5),(3,4),(1,5),(3,4),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3),(0,3)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def pins : List Nat := [0x3ff258cc5480468626303cb40b4800e0f00e003,0x800000001080010030000208c020002000042210033a1920d088804200a0001f0f000e0,0x100004040000008000424000404420004000885222841205901400208d4140f0000f001c,0x6b148c04ec208007a9c4d6501043fc202040004508003080120862000840000001ff000000,0x110632133008c466000280920080001df9000000243010124c0440502a40c13c00000ffe000,0x16b40e5580392a70a4470008782222112092800000000000000000000000000000000000000,0x2808840880311298012032089e3bc02004200000080a48410298090511313803ffe00000000,0x2908000a2c8044085030cb82841111089700000100018004800000024000000000000001f00,0xffc040012401042101844100006040000000dbfffb8345a4a4b043308ac40a06c000000001fff,0xffc04271a0130681070288005101c0088448494000000000000000080501012003f0000000000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def roots := pins.sublists.filter okRoot
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def R1 := expand 8 roots
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem lenChecked : (rows.map oneRow).length = 2 * P := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem widthChecked : ∀ w ∈ rows.map oneRow, w.length = 10 := by
  intro w hw
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
  simp [oneRow, PEqualNP.Represents.oneEach]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem pinsDistinct : pins.Nodup := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem pinsCovered : (List.range 10).all (fun i =>
    let x := beh (rows.map oneRow) i
    Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem targetCorrect : enc (rows.map (fun p => truth p.1 p.2)) = M60 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w0 : ℕ := 0x800000001080010030000208c020002000042210033a1920d088804200a0001f0f000e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w1 : ℕ := 0x100004040000008000424000404420004000885222841205901400208d4140f0000f001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w2 : ℕ := 0x6b148c04ec208007a9c4d6501043fc202040004508003080120862000840000001ff000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w3 : ℕ := 0x110632133008c466000280920080001df9000000243010124c0440502a40c13c00000ffe000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w4 : ℕ := 0x16b40e5580392a70a4470008782222112092800000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w5 : ℕ := 0x2808840880311298012032089e3bc02004203ff258ce5cc1469e2f353db53b4bffe0f00e003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w6 : ℕ := 0x2908000a2c8044085030cb82841111089700000100018004800000024000000000000001f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w7 : ℕ := 0x3ff258cc5480468626303cb40b4800e0f00e003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w8 : ℕ := 0x28098408c07112980920362c9e3fc462042400088d2a684122d909451339fc17ffe000f001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w9 : ℕ := 0x16b54ed5cefb2a70fedf4d6d79263fd322968004508003080120862000840000001ff000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w10 : ℕ := 0x2808840880311298012032089e3bc02004200000080a48410298090511313803ffe00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w11 : ℕ := 0x17b63e57b039ee76a447809a78a2221df9928000243010124c0440502a40c13c00000ffe000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w12 : ℕ := 0xffc040012401042101844100006040000000dbfffb8345a4a4b043308ac40a06c000000001fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w13 : ℕ := 0x2fb948ca6ec24c087abccfe785153fca970400055081830c8120862240840000001ff001f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w14 : ℕ := 0x390e321b3c88c46e5032cb928491111dff00000124319016cc0440526a40c13c00000ffff00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w15 : ℕ := 0xffd6f40f75813d2b71a44700087862221120dbfffb8345a4a4b043308ac40a06c000000001fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w16 : ℕ := 0xffc04271a0130681070288005101c0088448494000000000000000080501012003f0000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w17 : ℕ := 0xffc6f379e05fc689077a9c4d7501c43fc64a4d40045080030801208e2501852003f01ff000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w18 : ℕ := 0xffd14673b3330ec567028a80d301c0089df9494000243010124c0448552b41e13ff0000ffe000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w19 : ℕ := 0x3ebc8e5d80393af8a5673208fe3be23124b28000080a48410298090511313803ffe00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w20 : ℕ := 0x2808840880311298012032089e3bc020042000042a1a4b7b1bb8d98d917338a3ffff0f000e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w21 : ℕ := 0x2908840aacb156985130fb8a9e3bd12897200001080bc8458298090751313803ffe00001f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w22 : ℕ := 0x80501012003f0000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w23 : ℕ := 0x110632133008c466000280920080001df9003ff27cfc54924e8666703ef4cb7c00e0fffe003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w24 : ℕ := 0x1106b2133008d4e60102b0920288c03df92000042630133a5d24d0d8aa42c1bc001f0ffe0e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w25 : ℕ := 0x6b148c04ec208007a9c4d6501043fc202043ff658cc578847a6a6303cb40b4800fff00e003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w26 : ℕ := 0x110732137048c466080284b60084045ff9040008a53238536c5d41502a48d53c0f000ffe01c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w27 : ℕ := 0x6b1c8c04ec218807b9c7d65030cffe2022400047290033a1920d6a880c600a0001fff000e0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w28 : ℕ := 0xffe84af5a89337939f03a832599ffbc8a44c694000080a48410298090511313803ffe00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w29 : ℕ := 0xffc040012401042101844100006040000000dbfffbdbcdf4a4f6c736bafcbe0fc800e0f00ffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w30 : ℕ := 0xffc0410124414421018c4104246044044200dffffb8767ace5b05b31cac60ad6d40f0000f1fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w31 : ℕ := 0xffc040812401043181854130006248c02000fbffffa355a7beb963f08ac44a06e0001f0f01fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w32 : ℕ := 0x100018004800000024000000000000001f00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w33 : ℕ := 0xffc04271a41306a10786c9005161c0088448dbfffb8345a4a4b043388fc50b26c3f0000001fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w34 : ℕ := 0xffd7f77bf77fceed67fedfcdf761c43fdffbdffffff7f5b7befd67f6faeecec7fc001ffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w35 : ℕ := 0x800000001080010030000208c02000203ff67adc57ba5fa6f6b8bcf60be800ffff0e0e3
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w36 : ℕ := 0x1000040400000080004240004044200043ffaddee7cc166df27703ebcdf5c0fe0f0fe01f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w37 : ℕ := 0x2908000a2c8044085030cb828411110897003ff358cdd484c68626327cb40b4800e0f00ff03
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w38 : ℕ := 0xffc04271a0130681070288005101c0088448497ff258cc548046862e353db52b4bf0e0f00e003
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w39 : ℕ := 0x4000003080120800000000000001f0000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w40 : ℕ := 0x2908800a2c8054885130fb828619d128972000052211833e9920d08ac04200a0001f0f01fe0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w41 : ℕ := 0x6b148c04ec208007a9c4d6501043fc20204000cd5a22b4921798760028cd4140f1ff0f001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w42 : ℕ := 0x2909000a6cc044085830cfa68415154a970400098523a845a05901424208d4140f0000f1f1c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w43 : ℕ := 0xffc04371a0534681070a88047501c40cc6484d400885222841205909450309f417ff0000f001c
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w44 : ℕ := 0x17b77ad37ecacc667a9ecdf701843fdffb04000474b0131a4d24c6702ac4c13c001ffffe000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w45 : ℕ := 0xffc6f149e44fc62901fedd4d6561443fc202dfffffd3c5a7acb163b6aac48e06c0001ff001fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w46 : ℕ := 0xffd1463337310ce5678443809260c0001df9dbfffba775b4b6fc4770daee4ac7fc00000ffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w47 : ℕ := 0x800000001080010030000208c0200020000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w48 : ℕ := 0x100004040000008000424000404420004000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w49 : ℕ := 0xffe948012e2d846509d471cb82e451110897dbfffb8345a4a4b043308ac40a06c000000001fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p0 : List (List ℕ) := [[w0,w1,w2,w3,w4,w5,w6],[w7,w0,w2,w3,w4,w8,w6],[w7,w0,w1,w3,w9,w10,w6],[w7,w0,w1,w2,w11,w10,w6],[w7,w0,w1,w3,w9,w6,w12],[w7,w0,w1,w3,w4,w13,w12],[w7,w0,w1,w2,w11,w6,w12],[w7,w0,w1,w2,w4,w14,w12],[w7,w0,w1,w2,w3,w6,w15],[w0,w1,w2,w4,w5,w6,w12],[w7,w0,w2,w4,w8,w6,w12],[w7,w0,w1,w9,w10,w6,w12],[w7,w0,w1,w4,w10,w13,w12],[w7,w0,w1,w2,w10,w6,w15],[w0,w1,w3,w4,w5,w6,w12],[w7,w0,w1,w11,w10,w6,w12],[w7,w0,w1,w4,w10,w14,w12],[w7,w0,w1,w3,w10,w6,w15],[w7,w0,w1,w3,w9,w10,w16],[w7,w0,w1,w3,w4,w10,w17],[w7,w0,w1,w2,w11,w10,w16],[w7,w0,w1,w2,w4,w10,w18],[w7,w0,w1,w2,w3,w19,w16],[w7,w1,w2,w3,w10,w20,w6,w16],[w7,w0,w1,w3,w10,w6,w17],[w7,w0,w1,w2,w10,w6,w18],[w7,w0,w1,w2,w3,w10,w21,w16],[w22,w7,w0,w1,w2,w3,w10,w6],[w0,w2,w23,w4,w10,w6,w16],[w0,w2,w3,w4,w5,w6,w16],[w7,w2,w24,w4,w10,w6,w16],[w7,w0,w3,w9,w10,w6,w16],[w7,w0,w3,w4,w10,w6,w17],[w1,w25,w3,w4,w10,w6,w16],[w1,w2,w23,w4,w10,w6,w16],[w7,w2,w26,w4,w10,w6,w16],[w7,w1,w2,w3,w6,w19,w16],[w1,w27,w3,w4,w10,w6,w16],[w1,w2,w24,w4,w10,w6,w16],[w0,w2,w26,w4,w10,w6,w16],[w0,w2,w3,w4,w8,w6,w16],[w0,w2,w3,w4,w10,w8,w6,w16],[w0,w1,w2,w3,w4,w10,w6,w28],[w0,w1,w2,w3,w4,w29,w16],[w7,w0,w2,w3,w4,w30,w16],[w7,w0,w1,w3,w9,w12,w16],[w7,w0,w1,w2,w11,w12,w16],[w0,w1,w2,w4,w10,w29,w16],[w7,w1,w2,w4,w10,w31,w16],[w7,w0,w2,w4,w10,w30,w16],[w7,w0,w1,w9,w10,w12,w16],[w7,w0,w1,w4,w10,w12,w17],[w7,w0,w1,w2,w19,w12,w16],[w0,w1,w3,w4,w10,w29,w16],[w7,w1,w3,w4,w10,w31,w16],[w7,w0,w1,w11,w10,w12,w16],[w7,w0,w1,w4,w10,w12,w18],[w7,w0,w1,w3,w19,w12,w16],[w7,w0,w1,w3,w13,w12,w16],[w7,w0,w1,w2,w14,w12,w16],[w0,w2,w23,w4,w6,w12,w16],[w0,w2,w3,w4,w6,w29,w16],[w7,w0,w3,w9,w6,w12,w16],[w7,w0,w3,w4,w13,w12,w16],[w1,w25,w3,w4,w6,w12,w16],[w1,w2,w23,w4,w6,w12,w16],[w1,w2,w3,w4,w6,w29,w16],[w7,w2,w26,w4,w6,w12,w16],[w7,w2,w3,w4,w6,w30,w16],[w0,w2,w26,w4,w6,w12,w16],[w0,w2,w3,w4,w6,w30,w16],[w7,w1,w2,w10,w20,w6,w12,w16],[w7,w0,w1,w10,w13,w12,w16],[w7,w0,w1,w10,w6,w12,w17],[w7,w0,w1,w2,w21,w12,w16],[w7,w0,w1,w2,w10,w21,w12,w16],[w22,w7,w0,w1,w2,w10,w6,w12],[w32,w7,w0,w1,w2,w10,w16],[w7,w0,w1,w2,w10,w6,w33],[w7,w1,w3,w10,w20,w6,w12,w16],[w7,w0,w1,w10,w14,w12,w16],[w7,w0,w1,w10,w6,w12,w18],[w7,w0,w1,w3,w21,w12,w16],[w7,w0,w1,w3,w10,w21,w12,w16],[w7,w0,w1,w3,w10,w6,w33],[w7,w0,w1,w3,w10,w6,w12,w16,w34],[w7,w35,w1,w2,w3,w10,w6,w12,w16],[w7,w0,w36,w2,w3,w10,w6,w12,w16],[w7,w0,w1,w25,w3,w10,w6,w12,w16],[w7,w0,w1,w2,w23,w10,w6,w12,w16],[w7,w0,w1,w2,w3,w5,w6,w12,w16],[w7,w0,w1,w2,w3,w10,w37,w12,w16],[w7,w0,w1,w2,w3,w10,w6,w29,w16],[w7,w0,w1,w2,w3,w10,w6,w12,w38],[w39,w7,w0,w1,w3,w10,w6,w12,w16]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p1 : List (List ℕ) := [[w7,w1,w2,w3,w20,w6,w12,w16],[w7,w0,w1,w2,w3,w20,w6,w12,w16],[w7,w1,w2,w3,w10,w20,w6,w12,w16],[w7,w0,w1,w2,w3,w10,w40,w12,w16],[w7,w0,w41,w3,w10,w6,w12,w16],[w7,w0,w1,w41,w3,w10,w6,w12,w16],[w7,w0,w2,w41,w3,w10,w6,w12,w16],[w7,w0,w1,w2,w3,w10,w42,w12,w16],[w7,w0,w1,w2,w3,w10,w6,w12,w43],[w7,w0,w1,w3,w44,w10,w6,w12,w16],[w7,w0,w1,w3,w10,w13,w12,w16],[w7,w0,w1,w2,w3,w10,w13,w12,w16],[w7,w0,w1,w3,w10,w6,w13,w12,w16],[w7,w0,w1,w3,w10,w6,w12,w16,w45],[w7,w0,w1,w3,w10,w6,w12,w17],[w7,w0,w1,w2,w3,w10,w6,w12,w17],[w7,w0,w1,w3,w10,w6,w12,w16,w17],[w7,w0,w1,w2,w10,w14,w12,w16],[w7,w0,w1,w2,w3,w10,w14,w12,w16],[w7,w0,w1,w2,w10,w6,w14,w12,w16],[w7,w0,w1,w2,w10,w6,w12,w16,w46],[w7,w0,w1,w2,w10,w6,w12,w18],[w7,w0,w1,w2,w3,w10,w6,w12,w18]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p2 : List (List ℕ) := [[w7,w0,w1,w2,w10,w6,w12,w16,w18],[w7,w0,w1,w2,w3,w21,w12,w16],[w7,w0,w1,w2,w3,w10,w21,w12,w16],[w7,w0,w1,w2,w3,w6,w21,w12,w16],[w22,w7,w0,w1,w2,w3,w10,w6,w12],[w32,w7,w0,w1,w2,w3,w10,w12,w16],[w7,w0,w1,w2,w3,w10,w6,w33],[w7,w0,w1,w2,w3,w10,w6,w12,w33],[w7,w0,w1,w2,w3,w10,w6,w16,w33],[w0,w2,w4,w5,w6,w12,w16],[w0,w2,w4,w10,w6,w29,w16],[w7,w2,w4,w10,w6,w31,w16],[w7,w0,w9,w10,w6,w12,w16],[w7,w0,w4,w10,w13,w12,w16],[w7,w0,w4,w10,w6,w12,w17],[w1,w25,w4,w10,w6,w12,w16],[w1,w2,w4,w10,w6,w29,w16],[w7,w2,w4,w10,w6,w30,w16],[w7,w1,w2,w6,w19,w12,w16],[w7,w1,w2,w4,w21,w12,w16],[w1,w27,w4,w10,w6,w12,w16],[w47,w1,w2,w4,w10,w6,w12,w16],[w1,w2,w4,w10,w6,w31,w16],[w0,w48,w4,w10,w6,w12,w16],[w0,w2,w4,w8,w6,w12,w16],[w0,w2,w4,w10,w8,w6,w12,w16],[w0,w2,w4,w10,w6,w30,w16],[w0,w1,w2,w4,w10,w6,w12,w28],[w0,w23,w4,w10,w6,w12,w16],[w0,w3,w4,w5,w6,w12,w16],[w0,w3,w4,w10,w6,w29,w16],[w7,w24,w4,w10,w6,w12,w16],[w7,w3,w4,w10,w6,w31,w16],[w1,w23,w4,w10,w6,w12,w16],[w1,w3,w4,w10,w6,w29,w16],[w7,w1,w3,w6,w19,w12,w16],[w7,w1,w3,w4,w21,w12,w16],[w1,w24,w4,w10,w6,w12,w16],[w47,w1,w3,w4,w10,w6,w12,w16],[w1,w3,w4,w10,w6,w31,w16],[w0,w3,w4,w10,w8,w6,w12,w16],[w0,w1,w3,w4,w10,w6,w12,w28],[w1,w27,w3,w4,w10,w6,w12,w16],[w1,w2,w24,w4,w10,w6,w12,w16],[w1,w2,w3,w4,w10,w6,w31,w16],[w0,w2,w26,w4,w10,w6,w12,w16],[w0,w2,w3,w4,w8,w6,w12,w16],[w0,w2,w3,w4,w10,w6,w30,w16],[w0,w1,w2,w3,w4,w6,w12,w28],[w0,w1,w2,w3,w4,w10,w16,w49],[w7,w1,w2,w3,w4,w20,w6,w12,w16],[w7,w0,w41,w3,w4,w10,w6,w12,w16],[w7,w0,w1,w3,w9,w10,w6,w12,w16],[w7,w0,w1,w3,w4,w10,w13,w12,w16],[w7,w0,w1,w3,w4,w10,w6,w12,w17],[w7,w0,w1,w2,w11,w10,w6,w12,w16],[w7,w0,w1,w2,w4,w10,w14,w12,w16],[w7,w0,w1,w2,w4,w10,w6,w12,w18],[w7,w0,w1,w2,w3,w6,w19,w12,w16],[w7,w0,w1,w2,w3,w10,w6,w16,w15],[w7,w0,w1,w2,w3,w4,w21,w12,w16],[w7,w0,w1,w2,w3,w4,w10,w6,w33]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def literal := (List.append p0 (List.append p1 p2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem coverage : R1 = literal := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c0 : p0.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c1 : p1.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c2 : p2.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem joinPages {a b : List (List ℕ)} (x : a.all (fun s => !nopt 8 s) = true)
    (y : b.all (fun s => !nopt 8 s) = true) : (a++b).all (fun s => !nopt 8 s) = true := by
  simp only [List.all_append, x, y, Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem allPages : literal.all (fun s => !nopt 8 s) = true := (joinPages c0 (joinPages c1 c2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem rootsClosed : roots.all (fun s => !nopt 9 s) = true := by
  apply expand_refute 7 roots
  · decide +kernel
  · change R1.all (fun s => !nopt 8 s) = true
    rw [coverage]; exact allPages
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : PEqualNP.Represents.Represents (fun (i : Fin 4) (j : Fin 6) => Nat.testBit 2904535 (6*i.val+j.val)) C) :
    10 ≤ C.size := by
  by_contra! hs
  exact refuteSamples truth rows pins lenChecked widthChecked pinsDistinct pinsCovered targetCorrect rootsClosed C
    (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
end PairFloor2904535

namespace PairFloor365795
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PairFloor124604
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def truth := (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 365795 (5*i.val+j.val))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def rows : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(0,1),(0,1),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,2),(2,2),(2,2),(2,2),(2,2),(2,2),(3,0),(3,0),(3,0),(3,1),(3,1),(3,1),(3,1),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(0,0),(1,1),(1,0),(0,0),(3,3),(0,1),(3,0),(1,0),(1,2),(0,0),(1,1),(1,1),(3,1),(1,1),(1,2),(3,0),(3,1),(1,2),(2,2),(2,2),(0,1),(2,0),(3,1),(3,1),(2,0),(1,0),(1,0),(3,3),(1,2),(0,0),(3,1),(3,0),(2,2),(3,3),(1,0),(3,1),(1,0),(1,1),(1,0),(1,1),(3,1),(0,1),(3,1),(2,2),(3,3),(3,3),(1,2),(1,0),(0,0),(2,0),(1,2),(3,0),(0,1),(0,0),(1,1),(1,1),(2,0),(3,1),(3,0),(0,1),(2,2),(3,0),(0,1),(1,2),(2,2),(1,2),(3,0),(3,3),(2,0),(1,0),(2,2),(3,0),(2,0),(1,0),(3,1),(0,0),(2,2),(3,0),(0,0),(3,1),(1,1),(0,1),(3,0),(1,0),(1,1),(3,3),(0,0),(3,0),(2,0),(1,2),(0,0),(2,0),(0,1),(1,0),(1,2),(3,0),(2,0),(2,0),(2,0),(0,1),(1,1),(0,0),(3,3),(3,3),(2,2),(0,1),(0,0),(0,0),(0,0),(0,0),(0,2),(0,3),(0,4),(4,0),(0,2),(0,3),(0,4),(2,1),(4,1),(1,3),(1,4),(4,0),(1,3),(1,4),(2,1),(4,1),(0,2),(1,3),(1,4),(3,2),(4,2),(2,1),(2,3),(2,4),(4,0),(0,2),(2,1),(2,3),(2,4),(3,2),(4,2),(3,2),(3,4),(4,0),(2,1),(3,2),(3,4),(4,1),(0,3),(1,3),(2,3),(3,2),(3,4),(4,3),(4,4),(4,0),(2,1),(4,3),(2,4),(1,3),(4,4),(0,2),(4,4),(2,4),(2,4),(0,3),(0,2),(3,4),(2,4),(4,1),(0,4),(4,1),(3,4),(4,1),(4,0),(4,2),(4,3),(2,3),(3,4),(2,3),(0,4),(4,4),(4,3),(3,2),(1,3),(2,4),(4,3),(1,4),(4,3),(0,3),(2,4),(4,4),(4,4),(3,2),(4,4),(4,4),(2,4),(0,3),(4,2),(2,1),(2,1),(0,3),(4,1),(3,2),(2,3),(2,3),(1,4),(3,4),(4,3),(2,3),(0,2),(4,0),(0,3),(4,3),(1,3),(0,2),(3,2),(0,3),(0,4),(0,4),(4,2),(4,0),(1,3),(4,1),(1,4),(1,3),(0,3),(3,4),(4,2),(1,4),(4,0),(2,1),(2,1),(1,4),(4,2),(2,4),(0,4),(4,2),(0,4),(0,2),(1,3),(1,4),(0,4),(4,0),(2,3),(4,3),(2,3),(3,2),(3,4),(4,3),(4,1),(1,4),(4,4),(3,4),(0,2),(4,2),(0,4),(4,1),(4,4),(4,2),(0,2),(0,2),(0,2),(0,2)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def pins : List Nat := [0x8004020080000000040000800804002023c27adcc6bb4252b8054a72082cd00381e00e0f,0x50098000023190420a011850410738102001070900115111020801012c00000007fe00000,0x271000642733220354b0020a2700210848880c0002000080000300208000010fc000000000,0x80302234040400009000000802000018d8000106219022280c4c0f416026d86000001ffe00,0x21800008010088020084108001866802000000c080a4a48c2608350ac8c19050fff80000000,0x2040001808000058000002a001009010830600218101384004ad007a840d13c2203c0000f1f0,0x539065a290c00c01dca34159d450444210911000000000000000000000000000000000000000,0xe96282450b029044d9461ea052e0890442242000000000000000000000000000000000000000,0xf14004d0040e9402202010046200100080401dfe28144248004831020020100229000000001ff,0xf8c080a410118408420080804200823886400441004200104390044801100e41000007e1f0000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def roots := pins.sublists.filter okRoot
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def R1 := expand 8 roots
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem lenChecked : (rows.map oneRow).length = 2 * P := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem widthChecked : ∀ w ∈ rows.map oneRow, w.length = 10 := by
  intro w hw
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hw
  simp [oneRow, PEqualNP.Represents.oneEach]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem pinsDistinct : pins.Nodup := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem pinsCovered : (List.range 10).all (fun i =>
    let x := beh (rows.map oneRow) i
    Nat.beq x 0 || Nat.beq x M2 || pins.contains x) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem targetCorrect : enc (rows.map (fun p => truth p.1 p.2)) = M60 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w0 : ℕ := 0x5809c0200a3190420a41185841877812223d27adcc7bf5352b8855a72c82cd003ffe00e0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w1 : ℕ := 0x271000642733220354b0020a2700210848880c0002000080000300208000010fc000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w2 : ℕ := 0x80302234040400009000000802000018d8000106219022280c4c0f416026d86000001ffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w3 : ℕ := 0x21800008010088020084108001866802000000c080a4a48c2608350ac8c19050fff80000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w4 : ℕ := 0x2040001808000058000002a001009010830600218101384004ad007a840d13c2203c0000f1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w5 : ℕ := 0x539065a290c00c01dca34159d450444210911000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w6 : ℕ := 0xe96282450b029044d9461ea052e0890442242000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w7 : ℕ := 0x50098000023190420a011850410738102001070900115111020801012c00000007fe00000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w8 : ℕ := 0x80b02636048400009004000882080418f823c37efdd6bb6a5efc0f4b722efcf00381fffe0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w9 : ℕ := 0x8004020080000000040000800804002023c27adcc6bb4252b8054a72082cd00381e00e0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w10 : ℕ := 0xe96792456f27b366db56bea25ae789254a6ca80c0002000080000300208000010fc000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w11 : ℕ := 0x20c0303a3c040458009002a0090290109bde00218721b8622cad4c7fc56d37da603c001ffff0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w12 : ℕ := 0x539865a290d00c81fcab4159d45866c23091100c080a4a48c2608350ac8c19050fff80000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w13 : ℕ := 0xfbf2e7e79bc29c45dde75ff9d6f0cd4652b53000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w14 : ℕ := 0xf14275d0064ef73220355b0462a2700290c49dfee8146248084831320228100239fc0000001ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w15 : ℕ := 0xf14004d0040e9402202010046200100080401dfe28144248004831020020100229000000001ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w16 : ℕ := 0xf57906da2d0e94c23dea3415ff451444a1491dfe28144248004831020020100229000000001ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w17 : ℕ := 0xe962825d0b02905cd9461ea053e09914c32620218101384004ad007a840d13c2203c0000f1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w18 : ℕ := 0x2710986427333b0774b0138f271073894a881c70920115911023803092c0010fc07fe00000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w19 : ℕ := 0xf8c080a410118408420080804200823886400441004200104390044801100e41000007e1f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w20 : ℕ := 0x8530ba3404271904b0a0118d06107399da001176b19137391c6c8f5172e6d860007ffffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w21 : ℕ := 0x20450098080023590420a2b18504907383060031f191395515bd20fa941fd3c2203c7fe0f1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w22 : ℕ := 0xe96782dd0b02b35ddd66beb1d7e49977c326201070900115111020801012c00000007fe00000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w23 : ℕ := 0xa730227427372203d4b0020a27002118d8880d06239022a80c4f0f61e026d96fc0001ffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w24 : ℕ := 0xc0002000080000300208000010fc000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w25 : ℕ := 0xf8e180a41811848842008490c201867886400441c0c2a4b4cfb60c7d0bd8cfd150ffffe1f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w26 : ℕ := 0xfed6a8a450b1ad0c4f94e1ea472e8ab8c6624641004200104390044801100e41000007e1f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w27 : ℕ := 0x2188004821088802008450800986e84202023ce7adecefbc272bb55eefe192ddfff81e00e0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w28 : ℕ := 0x539565ba90c02f19dca3e159d55454739193101070900115111020801012c00000007fe00000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w29 : ℕ := 0x539075a2b4c40c01dcb34159dc52444218d9100106219022280c4c0f416026d86000001ffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w30 : ℕ := 0x22580018881008d8200843a80118f690a306002d890b7a48c6ed837aac8d1bc72fff8000f1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w31 : ℕ := 0x1800000018000000000100101081020000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w32 : ℕ := 0xf8c0d0ad90118639d2428a815a50c33fbe502441074b00115391064801112e41000007fff0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w33 : ℕ := 0x709000110010200000120000000001e00000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w34 : ℕ := 0x2790046627b3220354b4020aa708250868abce7adec6bbc252bb056af2082ddfc381e00e0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w35 : ℕ := 0x20080220000080540600008400000000e00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w36 : ℕ := 0x80842084240800008000804000380000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w37 : ℕ := 0x2040801c0a008058000006a001809814832623e3fbddfefb46ffb87fce7f1beef03f81e0ffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w38 : ℕ := 0x3c200440480000210000200002090000000000f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w39 : ℕ := 0xf1400cd0442e9c022020104462081080c0421ffe2fbdce6bb46d3b8254a73082ed00381e00fff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w40 : ℕ := 0xf8c088a450318c08420080c0420882b8c642067d27efcc7bf7b52fc855b72ec3cd003ffff0e0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w41 : ℕ := 0x50000000023000000a0000004002100000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w42 : ℕ := 0x21d009880102b992428e119851c76f3a102001c789a4b5dd370a3d0bc9ed9050fffffe00000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w43 : ℕ := 0xf14054d9840e9633b0621a057a505107b8503dff2f1d42595159330a01213c02290007fe001ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w44 : ℕ := 0x1000000104110000801000c00000007e000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w45 : ℕ := 0x100024040000001000000802000008480000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w46 : ℕ := 0x23f1000e4373ba2235cf10a0a3f66a12848880c080a4a48c2608350ac8c19050fff80000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w47 : ℕ := 0x206710186c27337a0354b2a20b2790318b4e882d8103384084ad037aa48d13c32ffc0000f1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w48 : ℕ := 0x40210022020000020001000000008800000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w49 : ℕ := 0xf8c2f1a41653f73a6235cb8062a2f23a96c48cc1c04220104b90047803180e4110fc07e1f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w50 : ℕ := 0x2983022b4140c8020984108081a668038d8000d0e2bda6aea6ccf5fedec3fdd6fff801ffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w51 : ℕ := 0x100011000000c000a000002c020000000f000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w52 : ℕ := 0xf14807d2274ed442202910046280300081cd9dfe38765b4a22c8f5c2f436126faf000001fffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w53 : ℕ := 0x420000028004400010024100000001f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w54 : ℕ := 0xf8c883a63351c448420980804280a23887cd8441106219126390c4c8f5160e6d860007e1ffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w55 : ℕ := 0x84000200050840c1100003c00000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w56 : ℕ := 0xf16184d00c0f948a22209414e201966882401dfee894e6ec8c6e39370ae8d19279fff800001ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w57 : ℕ := 0x8000000100080200800000008228020000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w58 : ℕ := 0x208100200004810020000100020000000001f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w59 : ℕ := 0xf34404d1848e9407a020102e6210190188707dfe381453cc004af107a860d13e2b03c0000f1ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w60 : ℕ := 0xfac480a59091840dc20080aa42108b398e7064431852139443dad44fa950df7d2203c7e1ff1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w61 : ℕ := 0xf0400080000084000000000042000000804004400000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w62 : ℕ := 0xf9c084f4141f940a622090846200923886401dff2856425843d8354a01301e43290007e1f01ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w63 : ℕ := 0xfffff7ffbfdff7ffffffffbffff7ff7fbffdfdc3d85233944bdad47fab58df7d32ffc7e1ff1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w64 : ℕ := 0xffffaff67ffffdce6fbdf5fee7afbef8c7efdffef8f6ffeeaeeefdf7fefed3fffffff801fffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w65 : ℕ := 0xfffd8efff9bd8ccddfcab4ffdf5d8ffdef7b777f3fffdffff7ffffcffdf7ffffef03fffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w66 : ℕ := 0xfff7fcfddcbfbfbffff6ffffff7fdffffe727fffef9de6fddd7f3b3f0be9fd9279fffffe001ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w67 : ℕ := 0xffde7ffff7feff77fdff7bef7ffe7997fdffffff3f7f5b5b73d9f7caf5373e6faf0007fffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w68 : ℕ := 0xfdfbfffe7f7ffffa7fffffd5ffeff6fef7cf9ffde7efec7bffb52ff857bf2ec3ddfc3ffff0e0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w69 : ℕ := 0xebffb2ffbf16bfddfdfeffb9dffefff7fbfe201d7ebbdb7ffb7cefdffdfeffdd6ffffffffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w70 : ℕ := 0x73f7f5befee7bf7bdff7f7fbdff7dc779bffbbeffbdffefbc6ffbb7feeff1befffff81e0ffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w71 : ℕ := 0xfdf986fe391d84c85fcab495df45867ca7491541004200104390044801100e41000007e1f0000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w72 : ℕ := 0x53b775a2f4e73f23dff7f15bde77446318d9980c0002000080000300208000010fc000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w73 : ℕ := 0x73d065ba98c00c59dca343f9d550d452939710218101384004ad007a840d13c2203c0000f1f0
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w74 : ℕ := 0xfac6f9a5d6f3ff3fe235cbea62bafbbbdef6eefffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w75 : ℕ := 0x5390e5a692c08c01dca34559d4d04c4610b133c27adcc6bb4252b8054a72082cd00381e00e0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w76 : ℕ := 0x8000000001042000118400004200000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w77 : ℕ := 0x80202210000400008000000000000010900000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w78 : ℕ := 0x210000080000800000041080010440000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w79 : ℕ := 0x1000450000c00000000100400000000000011000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w80 : ℕ := 0xeb7a82458b1298c4f94e5fa852f8ef846224200c080a4a48c2608350ac8c19050fff80000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w81 : ℕ := 0x800402008000000004000080080400202000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w82 : ℕ := 0xe96282450b029044d9461ea052e08904422423c27adcc6bb4252b8054a72082cd00381e00e0f
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w83 : ℕ := 0x22000000021000014410000220000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w84 : ℕ := 0xe9e2b2673f069444d9d61ea05ae289045afc200106219022280c4c0f416026d86000001ffe00
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w85 : ℕ := 0x2040000008000040000002a00000800002040000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w86 : ℕ := 0xffd62cf454bebd066db471ee672e1890c4625ffe28144248004831020020100229000000001ff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w87 : ℕ := 0x8800024101000004000008000000010040000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w88 : ℕ := 0xf169d7dbaf4fd6fbb26b9e15fad1f76fbbddbdfffffffffffffffffffffffffffffffffffffff
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def w89 : ℕ := 0x4100000000000000d80200005040000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p0 : List (List ℕ) := [[w0,w1,w2,w3,w4,w5,w6],[w7,w1,w8,w3,w4,w5,w6],[w9,w7,w2,w3,w4,w5,w10],[w9,w7,w1,w3,w11,w5,w6],[w9,w7,w1,w2,w4,w12,w6],[w9,w7,w1,w2,w3,w4,w13],[w9,w7,w2,w3,w4,w5,w14],[w9,w7,w1,w2,w4,w12,w15],[w9,w7,w1,w2,w3,w4,w16],[w0,w1,w2,w4,w5,w6,w15],[w7,w1,w8,w4,w5,w6,w15],[w9,w7,w1,w11,w5,w6,w15],[w9,w7,w1,w2,w4,w13,w15],[w9,w7,w1,w2,w4,w6,w16],[w0,w1,w3,w4,w5,w6,w15],[w9,w7,w3,w4,w5,w10,w15],[w9,w7,w3,w4,w5,w6,w14],[w9,w7,w1,w4,w12,w6,w15],[w9,w7,w1,w3,w4,w13,w15],[w9,w7,w1,w3,w4,w6,w16],[w1,w8,w3,w4,w5,w6,w15],[w9,w2,w3,w4,w5,w10,w15],[w9,w2,w3,w4,w5,w6,w14],[w9,w1,w2,w4,w12,w6,w15],[w9,w1,w2,w3,w5,w17,w15],[w9,w1,w2,w3,w4,w13,w15],[w9,w1,w2,w3,w4,w6,w16],[w9,w18,w2,w3,w4,w6,w19],[w9,w7,w18,w2,w3,w4,w6,w19],[w9,w7,w1,w20,w3,w4,w6,w19],[w9,w7,w1,w2,w3,w21,w6,w19],[w9,w7,w1,w2,w3,w4,w22,w19],[w9,w7,w23,w3,w4,w6,w19],[w24,w9,w7,w2,w4,w6,w19],[w9,w7,w2,w3,w4,w10,w19],[w9,w7,w1,w2,w4,w6,w25],[w9,w7,w1,w2,w3,w4,w26],[w7,w1,w8,w3,w5,w6,w19],[w7,w1,w2,w27,w5,w6,w19],[w9,w18,w2,w3,w5,w6,w19],[w9,w1,w2,w3,w28,w6,w19],[w9,w7,w2,w3,w5,w10,w19],[w9,w7,w1,w2,w3,w13,w19],[w9,w7,w1,w2,w3,w5,w26],[w7,w2,w27,w4,w5,w6,w19],[w9,w2,w3,w4,w28,w6,w19],[w9,w7,w3,w4,w29,w6,w19],[w9,w7,w2,w30,w5,w6,w19],[w9,w7,w2,w3,w4,w13,w19],[w9,w7,w2,w3,w4,w5,w26],[w7,w1,w20,w3,w4,w5,w6,w19],[w31,w7,w1,w2,w3,w5,w6,w19],[w7,w1,w2,w3,w4,w5,w22,w19],[w7,w1,w2,w3,w4,w5,w6,w32],[w7,w2,w3,w4,w5,w10,w19],[w7,w1,w3,w11,w5,w6,w19],[w7,w1,w2,w30,w5,w6,w19],[w7,w1,w2,w3,w4,w13,w19],[w7,w1,w2,w3,w4,w5,w26],[w33,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w0,w1,w2,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p1 : List (List ℕ) := [[w9,w7,w34,w2,w3,w4,w15,w19],[w7,w1,w34,w2,w3,w4,w15,w19],[w9,w7,w1,w34,w2,w3,w4,w15,w19],[w35,w9,w7,w1,w2,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p2 : List (List ℕ) := [[w9,w7,w1,w2,w8,w3,w4,w15,w19],[w36,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w27,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p3 : List (List ℕ) := [[w9,w7,w1,w2,w3,w37,w15,w19],[w7,w1,w2,w3,w4,w37,w15,w19],[w9,w7,w1,w2,w3,w4,w37,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p4 : List (List ℕ) := [[w38,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w4,w15,w39,w19],[w9,w7,w1,w2,w3,w4,w15,w40],[w7,w1,w2,w3,w4,w15,w19,w40],[w9,w7,w1,w2,w3,w4,w15,w19,w40],[w9,w41,w7,w1,w2,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p5 : List (List ℕ) := [[w9,w18,w2,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p6 : List (List ℕ) := [[w9,w7,w18,w2,w3,w4,w15,w19],[w9,w1,w18,w2,w3,w4,w15,w19],[w9,w7,w1,w18,w2,w3,w4,w15,w19],[w9,w7,w1,w20,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p7 : List (List ℕ) := [[w9,w1,w2,w20,w3,w4,w15,w19],[w9,w7,w1,w2,w20,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w42,w4,w15,w19],[w31,w9,w7,w1,w2,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p8 : List (List ℕ) := [[w9,w1,w2,w3,w21,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p9 : List (List ℕ) := [[w9,w7,w1,w2,w3,w21,w15,w19],[w9,w1,w2,w3,w4,w21,w15,w19],[w9,w7,w1,w2,w3,w4,w21,w15,w19],[w9,w7,w1,w2,w3,w4,w15,w43,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p10 : List (List ℕ) := [[w44,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w4,w15,w19,w32],[w45,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w23,w3,w4,w15,w19],[w9,w7,w1,w23,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p11 : List (List ℕ) := [[w9,w7,w2,w23,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p12 : List (List ℕ) := [[w9,w7,w1,w2,w23,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p13 : List (List ℕ) := [[w24,w9,w7,w2,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p14 : List (List ℕ) := [[w24,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w46,w4,w15,w19],[w9,w7,w1,w2,w3,w47,w15,w19],[w9,w7,w2,w3,w4,w47,w15,w19],[w9,w7,w1,w2,w3,w4,w47,w15,w19],[w48,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w2,w3,w4,w14,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p15 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w14,w19],[w9,w7,w2,w3,w4,w15,w14,w19],[w9,w7,w1,w2,w3,w4,w15,w14,w19],[w9,w7,w1,w2,w3,w4,w15,w19,w49],[w9,w7,w1,w2,w3,w50,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p16 : List (List ℕ) := [[w51,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w4,w11,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p17 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w52,w19],[w9,w7,w1,w3,w4,w15,w52,w19],[w9,w7,w1,w2,w3,w4,w15,w52,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p18 : List (List ℕ) := [[w53,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w4,w15,w19,w54],[w55,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w4,w30,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p19 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w56,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p20 : List (List ℕ) := [[w9,w7,w1,w2,w4,w15,w56,w19],[w9,w7,w1,w2,w3,w4,w15,w56,w19],[w9,w7,w57,w1,w2,w3,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p21 : List (List ℕ) := [[w9,w7,w1,w2,w4,w15,w25]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p22 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w15,w25]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p23 : List (List ℕ) := [[w9,w7,w1,w2,w4,w15,w19,w25],[w9,w7,w1,w2,w3,w4,w15,w19,w25],[w58,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w7,w1,w2,w3,w4,w15,w59,w19],[w9,w7,w1,w2,w3,w4,w15,w19,w60],[w9,w7,w1,w2,w3,w4,w61,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p24 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w62]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p25 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w15,w62],[w9,w7,w1,w2,w3,w4,w19,w62],[w9,w7,w1,w2,w3,w4,w15,w19,w62],[w7,w1,w2,w3,w4,w15,w19,w63],[w9,w7,w1,w2,w3,w4,w15,w19,w63],[w9,w1,w2,w3,w4,w15,w19,w64],[w9,w7,w1,w2,w3,w4,w15,w19,w64],[w9,w7,w2,w3,w4,w15,w19,w65],[w9,w7,w1,w2,w3,w4,w15,w19,w65],[w9,w7,w1,w3,w4,w15,w19,w66],[w9,w7,w1,w2,w3,w4,w15,w19,w66],[w9,w7,w1,w2,w4,w15,w19,w67]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p26 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w15,w19,w67],[w9,w7,w1,w2,w3,w15,w19,w68],[w9,w7,w1,w2,w3,w4,w15,w19,w68],[w9,w7,w1,w2,w3,w4,w69,w19],[w9,w7,w1,w2,w3,w4,w69,w15,w19],[w9,w7,w1,w2,w3,w4,w70,w15],[w9,w7,w1,w2,w3,w4,w70,w15,w19],[w7,w1,w2,w3,w5,w15,w19,w40],[w9,w18,w2,w3,w5,w15,w19],[w9,w1,w2,w3,w28,w15,w19],[w9,w7,w1,w2,w5,w15,w19,w25],[w9,w7,w1,w2,w3,w15,w19,w71],[w9,w7,w1,w2,w3,w5,w19,w62],[w7,w2,w3,w4,w5,w15,w19,w40],[w9,w2,w3,w21,w5,w15,w19],[w9,w2,w3,w4,w28,w15,w19],[w9,w7,w3,w4,w29,w15,w19],[w9,w7,w2,w4,w5,w15,w19,w25],[w9,w7,w2,w3,w4,w16,w19],[w9,w7,w2,w3,w4,w15,w19,w71],[w9,w7,w2,w3,w4,w5,w62],[w9,w7,w2,w3,w4,w5,w19,w62],[w1,w18,w2,w3,w4,w5,w15,w19],[w7,w1,w20,w3,w4,w5,w15,w19],[w1,w2,w20,w3,w4,w5,w15,w19],[w31,w7,w1,w2,w3,w5,w15,w19],[w1,w2,w3,w4,w21,w5,w15,w19],[w1,w2,w3,w4,w5,w28,w15,w19],[w7,w1,w2,w3,w4,w5,w15,w32],[w7,w1,w23,w3,w4,w5,w15,w19],[w7,w2,w3,w46,w4,w5,w15,w19],[w7,w1,w2,w3,w47,w5,w15,w19],[w7,w2,w3,w4,w47,w5,w15,w19],[w7,w1,w2,w3,w4,w72,w15,w19],[w7,w2,w3,w4,w5,w72,w15,w19],[w7,w1,w2,w3,w4,w5,w14,w19],[w7,w1,w2,w3,w11,w5,w15,w19],[w7,w1,w3,w4,w5,w29,w15,w19],[w7,w1,w2,w3,w4,w5,w52,w19],[w7,w1,w3,w4,w5,w15,w52,w19],[w7,w1,w2,w3,w4,w5,w15,w54],[w7,w1,w2,w3,w30,w5,w15,w19],[w7,w1,w2,w4,w5,w12,w15,w19],[w7,w1,w2,w3,w4,w5,w56,w19],[w7,w1,w2,w4,w5,w15,w56,w19],[w7,w1,w2,w4,w5,w15,w19,w25],[w7,w1,w2,w3,w4,w73,w15,w19],[w7,w1,w2,w3,w5,w73,w15,w19],[w7,w1,w2,w3,w5,w15,w59,w19],[w7,w1,w2,w3,w4,w5,w16,w19],[w7,w1,w2,w3,w4,w5,w15,w71],[w7,w1,w2,w3,w4,w15,w19,w71],[w7,w1,w2,w3,w4,w5,w19,w62],[w1,w2,w3,w4,w5,w15,w19,w64],[w7,w2,w3,w4,w5,w15,w19,w65],[w7,w1,w3,w4,w5,w15,w19,w66],[w7,w1,w2,w4,w5,w15,w19,w67],[w7,w1,w2,w3,w5,w15,w19,w68],[w7,w1,w2,w3,w4,w15,w19,w74],[w7,w1,w2,w3,w4,w5,w69,w19],[w7,w1,w2,w3,w4,w5,w70,w15],[w9,w7,w34,w2,w3,w4,w5,w15,w19],[w9,w7,w1,w2,w3,w37,w5,w15,w19],[w9,w7,w1,w2,w3,w4,w75,w15,w19],[w9,w7,w1,w2,w3,w4,w5,w15,w40],[w9,w18,w2,w3,w4,w5,w15,w19],[w9,w7,w18,w2,w3,w4,w5,w15,w19],[w9,w1,w18,w2,w3,w4,w5,w15,w19],[w9,w1,w2,w20,w3,w4,w5,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p27 : List (List ℕ) := [[w9,w1,w2,w3,w21,w5,w15,w19],[w9,w7,w1,w2,w3,w21,w5,w15,w19],[w9,w1,w2,w3,w4,w21,w5,w15,w19],[w76,w9,w7,w1,w2,w3,w4,w15,w19],[w9,w1,w2,w3,w4,w28,w15,w19],[w9,w7,w1,w2,w3,w4,w28,w15,w19],[w9,w1,w2,w3,w4,w5,w28,w15,w19],[w9,w7,w23,w3,w4,w5,w15,w19],[w9,w7,w1,w23,w3,w4,w5,w15,w19],[w9,w7,w2,w23,w3,w4,w5,w15,w19],[w24,w9,w7,w2,w3,w4,w5,w15,w19],[w9,w7,w2,w3,w4,w47,w5,w15,w19],[w9,w7,w1,w2,w3,w4,w72,w15,w19],[w9,w7,w2,w3,w4,w5,w14,w19],[w9,w7,w1,w2,w3,w4,w5,w14,w19],[w9,w7,w2,w3,w4,w5,w15,w14,w19],[w9,w7,w1,w77,w2,w3,w4,w15,w19],[w9,w7,w1,w3,w4,w29,w15,w19],[w9,w7,w1,w2,w3,w4,w29,w15,w19],[w9,w7,w1,w3,w4,w5,w29,w15,w19],[w9,w7,w1,w2,w3,w4,w5,w52,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p28 : List (List ℕ) := [[w9,w7,w1,w2,w78,w3,w4,w15,w19],[w9,w7,w1,w2,w4,w12,w15,w19],[w9,w7,w1,w2,w3,w4,w12,w15,w19],[w9,w7,w1,w2,w4,w5,w12,w15,w19],[w9,w7,w1,w2,w3,w4,w5,w56,w19],[w9,w7,w1,w2,w4,w5,w15,w25],[w9,w7,w1,w2,w3,w4,w5,w15,w25],[w9,w7,w1,w2,w4,w5,w15,w19,w25],[w9,w7,w1,w2,w3,w4,w73,w15,w19],[w9,w7,w1,w2,w3,w79,w4,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p29 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w16,w19],[w9,w7,w1,w2,w3,w4,w5,w16,w19],[w9,w7,w1,w2,w3,w4,w15,w16,w19],[w9,w7,w1,w2,w3,w4,w15,w19,w71],[w9,w7,w1,w2,w3,w4,w5,w62],[w9,w7,w1,w2,w3,w4,w5,w15,w62],[w9,w7,w1,w2,w3,w4,w5,w19,w62],[w9,w7,w1,w2,w3,w4,w15,w19,w74],[w9,w7,w1,w2,w4,w15,w26],[w9,w7,w1,w2,w4,w6,w62],[w9,w18,w3,w4,w6,w15,w19],[w24,w9,w7,w3,w4,w6,w15,w19],[w9,w7,w3,w4,w10,w15,w19],[w9,w7,w3,w4,w6,w14,w19],[w9,w7,w1,w3,w4,w80,w15,w19],[w9,w7,w1,w3,w4,w6,w56,w19],[w9,w7,w1,w3,w4,w6,w15,w25],[w9,w23,w3,w4,w6,w15,w19],[w9,w2,w3,w4,w10,w15,w19],[w9,w2,w3,w4,w6,w14,w19],[w9,w1,w2,w3,w17,w15,w19],[w9,w7,w34,w2,w3,w4,w6,w15,w19],[w9,w7,w1,w2,w3,w37,w6,w15,w19],[w81,w9,w7,w1,w2,w3,w4,w15,w19],[w7,w1,w2,w3,w4,w82,w15,w19],[w9,w7,w1,w2,w3,w4,w82,w15,w19],[w7,w1,w2,w3,w4,w6,w82,w15,w19],[w9,w7,w1,w2,w3,w4,w6,w15,w40],[w9,w18,w2,w3,w4,w6,w15,w19],[w9,w7,w18,w2,w3,w4,w6,w15,w19],[w9,w1,w18,w2,w3,w4,w6,w15,w19],[w9,w1,w2,w20,w3,w4,w6,w15,w19],[w9,w1,w2,w3,w21,w6,w15,w19],[w9,w7,w1,w2,w3,w21,w6,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p30 : List (List ℕ) := [[w9,w1,w2,w3,w4,w21,w6,w15,w19],[w9,w7,w1,w2,w3,w4,w22,w15,w19],[w9,w7,w23,w3,w4,w6,w15,w19],[w9,w7,w1,w23,w3,w4,w6,w15,w19],[w9,w7,w2,w23,w3,w4,w6,w15,w19],[w24,w9,w7,w2,w3,w4,w6,w15,w19],[w9,w7,w2,w3,w4,w47,w6,w15,w19],[w9,w7,w83,w1,w2,w3,w4,w15,w19],[w9,w7,w2,w3,w4,w10,w15,w19],[w9,w7,w1,w2,w3,w4,w10,w15,w19],[w9,w7,w2,w3,w4,w6,w10,w15,w19],[w9,w7,w2,w3,w4,w6,w14,w19],[w9,w7,w1,w2,w3,w4,w6,w14,w19],[w9,w7,w2,w3,w4,w6,w15,w14,w19],[w9,w7,w1,w2,w3,w4,w84,w15,w19],[w9,w7,w1,w2,w3,w4,w6,w52,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p31 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w80,w15,w19],[w9,w7,w1,w2,w3,w4,w6,w56,w19],[w9,w7,w1,w2,w4,w6,w15,w25],[w9,w7,w1,w2,w3,w4,w6,w15,w25],[w9,w7,w1,w2,w4,w6,w15,w19,w25],[w9,w7,w1,w2,w3,w85,w4,w15,w19],[w9,w7,w1,w2,w3,w17,w15,w19],[w9,w7,w1,w2,w3,w4,w17,w15,w19],[w9,w7,w1,w2,w3,w6,w17,w15,w19],[w9,w7,w1,w2,w3,w4,w15,w19,w86],[w9,w7,w1,w2,w3,w4,w87,w15,w19],[w9,w7,w1,w2,w3,w4,w15,w26],[w9,w7,w1,w2,w3,w4,w6,w15,w26],[w9,w7,w1,w2,w3,w4,w15,w19,w26]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p32 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w6,w62],[w9,w7,w1,w2,w3,w4,w6,w15,w62],[w9,w7,w1,w2,w3,w4,w6,w19,w62],[w9,w7,w1,w2,w3,w4,w15,w88,w19],[w7,w1,w8,w5,w6,w15,w19],[w7,w1,w2,w5,w6,w39,w19],[w9,w1,w2,w28,w6,w15,w19],[w9,w7,w1,w2,w13,w15,w19],[w9,w7,w1,w2,w5,w15,w26],[w7,w1,w27,w5,w6,w15,w19],[w7,w1,w3,w5,w6,w39,w19],[w9,w18,w3,w5,w6,w15,w19],[w9,w1,w3,w28,w6,w15,w19],[w9,w7,w3,w5,w10,w15,w19],[w9,w7,w1,w3,w13,w15,w19],[w1,w8,w3,w5,w6,w15,w19],[w1,w2,w27,w5,w6,w15,w19],[w1,w2,w3,w5,w6,w39,w19],[w9,w2,w3,w5,w10,w15,w19],[w9,w1,w3,w5,w6,w15,w54],[w9,w1,w2,w3,w13,w15,w19],[w9,w2,w4,w28,w6,w15,w19],[w9,w7,w4,w29,w6,w15,w19],[w9,w7,w2,w4,w13,w15,w19],[w9,w7,w2,w4,w6,w16,w19],[w9,w7,w2,w4,w5,w15,w26],[w9,w7,w2,w4,w5,w6,w62],[w7,w1,w11,w5,w6,w15,w19],[w7,w1,w2,w5,w6,w59,w19],[w7,w1,w2,w4,w13,w15,w19],[w7,w1,w2,w4,w5,w15,w26],[w7,w27,w4,w5,w6,w15,w19],[w9,w3,w4,w28,w6,w15,w19],[w9,w7,w30,w5,w6,w15,w19],[w9,w7,w3,w4,w13,w15,w19],[w9,w7,w3,w4,w6,w16,w19],[w31,w1,w3,w5,w6,w15,w19],[w1,w3,w4,w5,w6,w15,w32],[w7,w3,w46,w4,w5,w6,w15,w19],[w7,w3,w4,w5,w10,w15,w19],[w7,w1,w30,w5,w6,w15,w19],[w7,w1,w3,w30,w5,w6,w15,w19],[w7,w1,w3,w4,w5,w80,w15,w19],[w7,w1,w3,w4,w5,w6,w56,w19],[w7,w1,w3,w5,w6,w59,w19],[w7,w1,w3,w4,w13,w15,w19],[w2,w27,w4,w5,w6,w15,w19],[w9,w3,w4,w29,w6,w15,w19],[w9,w2,w3,w5,w17,w15,w19],[w9,w2,w3,w4,w13,w15,w19],[w9,w2,w3,w4,w6,w16,w19],[w2,w3,w4,w5,w10,w15,w19],[w1,w3,w4,w5,w6,w15,w54],[w1,w2,w3,w5,w17,w15,w19],[w1,w2,w3,w4,w13,w15,w19],[w1,w2,w3,w4,w5,w6,w15,w32],[w7,w2,w46,w4,w5,w6,w15,w19],[w7,w2,w3,w4,w5,w10,w15,w19],[w7,w1,w3,w11,w5,w6,w15,w19],[w7,w1,w3,w4,w5,w6,w15,w54],[w7,w1,w2,w30,w5,w6,w15,w19],[w7,w1,w2,w3,w5,w17,w15,w19],[w7,w1,w2,w3,w5,w6,w59,w19],[w7,w1,w2,w3,w4,w13,w15,w19],[w7,w1,w2,w3,w4,w5,w15,w26],[w7,w1,w2,w3,w4,w5,w82,w15,w19],[w9,w18,w2,w3,w4,w5,w6,w15,w19],[w9,w1,w2,w3,w21,w5,w6,w15,w19],[w9,w1,w2,w3,w4,w28,w6,w15,w19],[w9,w7,w23,w3,w4,w5,w6,w15,w19],[w9,w7,w2,w3,w4,w5,w10,w15,w19],[w9,w7,w2,w3,w4,w5,w6,w14,w19],[w9,w7,w1,w3,w4,w29,w6,w15,w19],[w9,w7,w1,w2,w4,w12,w6,w15,w19],[w9,w7,w1,w2,w4,w5,w6,w15,w25],[w9,w7,w1,w2,w3,w5,w17,w15,w19]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def p33 : List (List ℕ) := [[w9,w7,w1,w2,w3,w4,w89,w15,w19],[w9,w7,w1,w2,w3,w4,w13,w15,w19],[w9,w7,w1,w2,w3,w4,w6,w16,w19],[w9,w7,w1,w2,w3,w4,w5,w15,w26],[w9,w7,w1,w2,w3,w4,w5,w6,w62]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private def literal := (List.append (List.append (List.append (List.append (List.append p0 p1) (List.append p2 p3)) (List.append (List.append p4 p5) (List.append p6 p7))) (List.append (List.append (List.append p8 p9) (List.append p10 p11)) (List.append (List.append p12 p13) (List.append p14 (List.append p15 p16))))) (List.append (List.append (List.append (List.append p17 p18) (List.append p19 p20)) (List.append (List.append p21 p22) (List.append p23 p24))) (List.append (List.append (List.append p25 p26) (List.append p27 p28)) (List.append (List.append p29 p30) (List.append p31 (List.append p32 p33))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem coverage : R1 = literal := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c0 : p0.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c1 : p1.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c2 : p2.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c3 : p3.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c4 : p4.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c5 : p5.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c6 : p6.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c7 : p7.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c8 : p8.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c9 : p9.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c10 : p10.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c11 : p11.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c12 : p12.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c13 : p13.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c14 : p14.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c15 : p15.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c16 : p16.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c17 : p17.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c18 : p18.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c19 : p19.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c20 : p20.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c21 : p21.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c22 : p22.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c23 : p23.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c24 : p24.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c25 : p25.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c26 : p26.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c27 : p27.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c28 : p28.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c29 : p29.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c30 : p30.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c31 : p31.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c32 : p32.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem c33 : p33.all (fun s => !nopt 8 s) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem joinPages {a b : List (List ℕ)} (x : a.all (fun s => !nopt 8 s) = true)
    (y : b.all (fun s => !nopt 8 s) = true) : (a++b).all (fun s => !nopt 8 s) = true := by
  simp only [List.all_append, x, y, Bool.and_self]
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem allPages : literal.all (fun s => !nopt 8 s) = true := (joinPages (joinPages (joinPages (joinPages (joinPages c0 c1) (joinPages c2 c3)) (joinPages (joinPages c4 c5) (joinPages c6 c7))) (joinPages (joinPages (joinPages c8 c9) (joinPages c10 c11)) (joinPages (joinPages c12 c13) (joinPages c14 (joinPages c15 c16))))) (joinPages (joinPages (joinPages (joinPages c17 c18) (joinPages c19 c20)) (joinPages (joinPages c21 c22) (joinPages c23 c24))) (joinPages (joinPages (joinPages c25 c26) (joinPages c27 c28)) (joinPages (joinPages c29 c30) (joinPages c31 (joinPages c32 c33))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem rootsClosed : roots.all (fun s => !nopt 9 s) = true := by
  apply expand_refute 7 roots
  · decide +kernel
  · change R1.all (fun s => !nopt 8 s) = true
    rw [coverage]; exact allPages
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem lower (C : Circuit) (fan : FanInTwo C) (rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 365795 (5*i.val+j.val)) C) :
    10 ≤ C.size := by
  by_contra! hs
  exact refuteSamples truth rows pins lenChecked widthChecked pinsDistinct pinsCovered targetCorrect rootsClosed C
    (fun g hg => ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩) (by omega) rep
end PairFloor365795


namespace L_meta_60478_aux

open PEqualNP.Represents
namespace Transfer.Restriction

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : ins.length ≤ 2)
    (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_start r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_count (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (elim n gs acc).2.length + gs.countP (fun g => decide (k ∈ g.inputs))
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c, hc⟩ := hc
        refine ⟨c, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
    rw [h3, List.length_cons, List.countP_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1
        · simpa using hnok.2
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      simp only [hkg, decide_true, ite_true]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [hkg, decide_false, Bool.false_eq_true, ite_false]
      omega

theorem getD_ofFn' {α : Type} (m : ℕ) (f : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD]

end Transfer.Restriction

namespace Transfer.WireEval

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt2 (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt2 gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt2 gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt2 _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma mono_ops {C : Circuit} (hM : Monotone2 C) :
    ∀ k < C.gates.length, (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
  intro k hk
  exact (hM _ (gateAt_mem hk)).1

end Transfer.WireEval

namespace Transfer.DeleteInput

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval

def pull {n m : ℕ} (source : Fin n → Option (Fin m)) (y : Fin m → Bool) (i : Fin n) : Bool :=
  ((source i).map y).getD false

def code {n m : ℕ} (source : Fin n → Option (Fin m)) (i : Fin n) : Stat :=
  match source i with
  | none => Sum.inl false
  | some j => Sum.inr j.val

end Transfer.DeleteInput

namespace Transfer

def tableEntry {n m : ℕ} (t : ℕ) (u : Fin n) (v : Fin m) : Bool :=
  t.testBit (m * u.val + v.val)

def cell {n m : ℕ} (u : Fin n) (v : Fin m) (w : Fin (n + m)) : Bool :=
  (oneEach u v).getD w.val false

theorem cell_toList {n m : ℕ} (u : Fin n) (v : Fin m) :
    List.ofFn (cell u v) = oneEach u v := by
  apply List.ext_getElem
  · simp [oneEach]
  · intro i hi hj
    simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

end Transfer

end L_meta_60478_aux


namespace SignedPinRestriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open L_meta_60478_aux.Transfer
open L_meta_60478_aux.Transfer.Restriction

deriving instance DecidableEq for GateOp

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def active {α : Type} (op : GateOp) (xs : List α) : List α :=
  if op = .not then xs.take 1 else xs

def charged (pins : Finset ℕ) (g : Gate) : Bool :=
  (active g.op g.inputs).any (fun i => decide (i ∈ pins))

private theorem active_map {α β : Type} (op : GateOp) (f : α → β) (xs : List α) :
    active op (xs.map f) = (active op xs).map f := by
  by_cases h : op = .not <;> cases xs <;> simp [active,h]

def foldNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none,Sum.inl true)
  | Sum.inl b :: _ => (none,Sum.inl (!b))
  | Sum.inr j :: _ => (some ⟨.not,[j]⟩,Sum.inr m)

def reduce (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  if op = .not then foldNot m ins else simplify op m ins

private theorem reduce_legal (op : GateOp) (m : ℕ) (ins : List Stat) (g : Gate)
    (hg : g ∈ (reduce op m ins).1) : legal g := by
  by_cases hn : op = .not
  · subst op
    cases ins with
    | nil => simp [reduce,foldNot] at hg
    | cons a xs =>
      cases a with
      | inl b => simp [reduce,foldNot] at hg
      | inr j =>
        simp [reduce,foldNot] at hg
        subst g
        simp [legal]
  · have h := simplify_ok op m ins g (by simpa [reduce,hn] using hg)
    exact ⟨h.1.elim Or.inl (fun a => Or.inr (Or.inl a)),h.2⟩

private theorem reduce_free (op : GateOp) (m : ℕ) (ins : List Stat)
    (ops : op = .and ∨ op = .or ∨ op = .not) (length : ins.length ≤ 2)
    (hasConst : ∃ b : Bool, Sum.inl b ∈ active op ins) : (reduce op m ins).1 = none := by
  rcases ops with rfl|rfl|rfl
  · simpa [reduce] using simplify_count .and m ins (Or.inl rfl) length (by simpa [active] using hasConst)
  · simpa [reduce] using simplify_count .or m ins (Or.inr rfl) length (by simpa [active] using hasConst)
  · cases ins with
    | nil => rfl
    | cons a xs =>
      cases a with
      | inl b => rfl
      | inr j => simp [active] at hasConst

private theorem reduce_sound (op : GateOp) (ops : op = .and ∨ op = .or ∨ op = .not)
    (w : List Bool) (ins : List Stat) (len : ins.length ≤ 2)
    (valid : ∀ s ∈ ins, s.Valid w.length) :
    ((reduce op w.length ins).2).Valid (w.length + (reduce op w.length ins).1.toList.length) ∧
    ((reduce op w.length ins).2).val (wiresFrom (reduce op w.length ins).1.toList w) =
      op.eval (ins.map (Stat.val w)) := by
  rcases ops with rfl|rfl|rfl
  · simpa [reduce] using simplify_sound .and (Or.inl rfl) w ins len valid
  · simpa [reduce] using simplify_sound .or (Or.inr rfl) w ins len valid
  · cases ins with
    | nil => simp [reduce,foldNot,Stat.Valid,Stat.val,GateOp.eval]
    | cons a xs =>
      cases a with
      | inl b => simp [reduce,foldNot,Stat.Valid,Stat.val,GateOp.eval]
      | inr j => simp [reduce,foldNot,Stat.Valid,Stat.val,GateOp.eval,wiresFrom]

def step (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(reduce g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (reduce g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def run (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (step n) acc

theorem run_legal (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, legal g) → ∀ g ∈ (run n gs acc).2, legal g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (step n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact reduce_legal _ _ _ g' (by simpa using h1)

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem run_correct (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, legal g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (run n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (step n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := reduce_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := reduce g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_start r.1.toList w'
    refine ⟨by simp [step, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem run_count (n : ℕ) (pins : Finset ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate, (∀ g ∈ gs, legal g) →
    (∀ i ∈ pins, i < acc.1.length ∧ acc.1.getD i (Sum.inl false) = Sum.inl false) →
    (run n gs acc).2.length + gs.countP (charged pins) ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _; simp [run]
  | cons g t ih =>
    intro acc law known
    have nxt (i) (hi : i ∈ pins) :
        i < (step n acc g).1.length ∧ (step n acc g).1.getD i (Sum.inl false) = Sum.inl false := by
      obtain ⟨inside,off⟩ := known i hi
      constructor
      · simp [step]; omega
      · simp only [step]; rw [getD_snoc_ne _ _ _ _ (by omega)]; exact off
    have bound := ih (step n acc g) (fun h hh => law h (List.mem_cons_of_mem _ hh)) nxt
    change (run n t (step n acc g)).2.length + _ ≤ _
    rw [List.length_cons,List.countP_cons]
    by_cases add : charged pins g
    · obtain ⟨i, use, drop⟩ := List.any_eq_true.mp add
      have off := (known i (of_decide_eq_true drop)).2
      have impact : ∃ b : Bool, Sum.inl b ∈ active g.op
          (g.inputs.map fun k => acc.1.getD k (Sum.inl false)) := by
        rw [active_map]
        exact ⟨false,List.mem_map.mpr ⟨i,use,off⟩⟩
      have lawG := law g List.mem_cons_self
      have none := reduce_free g.op (n+acc.2.length) _ lawG.1 (by simpa using lawG.2) impact
      have exactSize : (step n acc g).2.length = acc.2.length := by
        simp only [step,none]; simp
      simp only [add,ite_true]; omega
    · have maxSize : (step n acc g).2.length ≤ acc.2.length+1 := by
        simp only [step,List.length_append]
        have := toList_length_le (reduce g.op (n+acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [add,Bool.false_eq_true,ite_false]; omega

theorem deleteSignedPins {n m : ℕ} (C : Circuit) (fan : FanInTwo C) (source : Fin n → Option (Fin m))
    (pins : Finset ℕ) (removed : ∀ i ∈ pins, ∃ j : Fin n, j.val=i ∧ source j=none)
    (rejects : ∃ y, circuitFun n C (DeleteInput.pull source y) = false) :
    ∃ D : Circuit, FanInTwo D ∧ circuitFun m D = (fun y => circuitFun n C (DeleteInput.pull source y)) ∧
      D.size + C.gates.countP (charged pins) ≤ C.size := by
  let start : List Stat × List Gate := (List.ofFn (DeleteInput.code source),[])
  let finish := run m C.gates start
  have seed (y : Fin m → Bool) : Inv m (List.ofFn y) (List.ofFn (DeleteInput.pull source y)) start := by
    refine ⟨by simp [start],?_⟩
    intro i
    by_cases inside : i < n
    · let t : Fin n := ⟨i,inside⟩
      change ((List.ofFn (DeleteInput.code source)).getD t.val _).Valid (m+0) ∧
        ((List.ofFn (DeleteInput.code source)).getD t.val _).val (List.ofFn y) = (List.ofFn (DeleteInput.pull source y)).getD t.val _
      rw [getD_ofFn',getD_ofFn']
      cases h : source t with
      | none => simp [DeleteInput.code,h,DeleteInput.pull,Stat.Valid,Stat.val]
      | some u => simp [DeleteInput.code,h,DeleteInput.pull,Stat.Valid,Stat.val,u.isLt]
    · have a : start.1.getD i (Sum.inl false) = Sum.inl false :=
        List.getD_eq_default _ _ (by simp [start]; omega)
      have b : (List.ofFn (DeleteInput.pull source y)).getD i false = false :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [a,b]; exact ⟨trivial,rfl⟩
  have known (i) (hi : i ∈ pins) :
      i < start.1.length ∧ start.1.getD i (Sum.inl false) = Sum.inl false := by
    obtain ⟨j,rfl,dropped⟩ := removed i hi
    constructor
    · simp [start]
    · change (List.ofFn (DeleteInput.code source)).getD j.val _ = _
      rw [getD_ofFn']; simp [DeleteInput.code,dropped]
  have limit := run_count m pins C.gates start fan known
  have cost : finish.2.length + C.gates.countP (charged pins) ≤ C.size := by
    simpa [start,finish,Circuit.size] using limit
  let out := finish.1.getD C.output (Sum.inl false)
  have eval (y : Fin m → Bool) :
      out.val (wiresFrom finish.2 (List.ofFn y)) = circuitFun n C (DeleteInput.pull source y) :=
    ((run_correct m (List.ofFn y) (by simp) C.gates _ start fan (seed y)).2 C.output).2
  have legal : ∀ h ∈ finish.2, legal h := run_legal m C.gates start (by simp [start])
  cases result : out with
  | inr i =>
    refine ⟨⟨finish.2,i⟩,legal,?_,cost⟩
    funext y
    have h := eval y
    rw [result] at h
    exact h
  | inl b =>
    have const (y : Fin m → Bool) : b = circuitFun n C (DeleteInput.pull source y) := by
      have h := eval y
      rw [result] at h
      exact h
    obtain ⟨y,hy⟩ := rejects
    have off : b = false := (const y).trans hy
    refine ⟨⟨[],m⟩,by intro h mem; simp at mem,?_,by change 0 + _ ≤ _; omega⟩
    funext z
    change (List.ofFn z).getD m false = _
    rw [List.getD_eq_default _ _ (by simp)]
    exact off.symm.trans (const z)


end SignedPinRestriction


namespace PairGraph124604

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open SignedPinRestriction

def readPin (C : Circuit) (p : ℕ) : Prop := ∃ g ∈ C.gates, p ∈ active g.op g.inputs

theorem uniqueReader {L : List Gate} (f : Gate → Bool) (h : L.countP f ≤ 1)
    {x y : Gate} (hx : x ∈ L) (hy : y ∈ L) (fx : f x = true) (fy : f y = true) : x = y := by
  induction L with
  | nil => simp at hx
  | cons g gs ih =>
    by_cases hg : f g = true
    · have zero : gs.countP f = 0 := by simpa [List.countP_cons,hg] using h
      have ux : x = g := by
        rcases List.mem_cons.mp hx with a | a
        · exact a
        · exact False.elim (List.countP_eq_zero.mp zero x a fx)
      have uy : y = g := by
        rcases List.mem_cons.mp hy with a | a
        · exact a
        · exact False.elim (List.countP_eq_zero.mp zero y a fy)
      exact ux.trans uy.symm
    · have h' : gs.countP f ≤ 1 := by simpa [List.countP_cons,hg] using h
      apply ih h'
      · exact (List.mem_cons.mp hx).resolve_left (fun e => hg (e ▸ fx))
      · exact (List.mem_cons.mp hy).resolve_left (fun e => hg (e ▸ fy))

theorem noFork (C : Circuit) (fan : FanInTwo C) {a b c : ℕ}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hab : C.gates.countP (charged {a,b}) ≤ 1)
    (hac : C.gates.countP (charged {a,c}) ≤ 1)
    (ra : readPin C a) (rb : readPin C b) (rc : readPin C c) : False := by
  obtain ⟨g,hg,ha⟩ := ra
  obtain ⟨v,hv,hb⟩ := rb
  obtain ⟨w,hw,hc⟩ := rc
  have eq1 : g = v := uniqueReader _ hab hg hv
    (List.any_eq_true.mpr ⟨a,ha,by simp⟩) (List.any_eq_true.mpr ⟨b,hb,by simp⟩)
  have eq2 : g = w := uniqueReader _ hac hg hw
    (List.any_eq_true.mpr ⟨a,ha,by simp⟩) (List.any_eq_true.mpr ⟨c,hc,by simp⟩)
  subst v
  subst w
  let pins := active g.op g.inputs
  have subset : ({a,b,c} : Finset ℕ) ⊆ pins.toFinset := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> apply List.mem_toFinset.mpr <;> assumption
  have three : ({a,b,c} : Finset ℕ).card = 3 := by simp [ab,ac,bc]
  have len : pins.length ≤ 2 := by
    have raw := (fan g hg).2
    by_cases h : g.op = .not
    · simp [pins,active,h]
    · simpa [pins,active,h] using raw
  have hi := Finset.card_le_card subset
  have hj := List.toFinset_card_le pins
  omega

private theorem op_agree (g : Gate) (f h : ℕ → Bool)
    (same : ∀ i ∈ active g.op g.inputs, f i = h i) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,xs⟩
  by_cases hn : op = .not
  · subst op
    cases xs with
    | nil => rfl
    | cons a xs =>
      have eq := same a (by simp [active])
      simp [GateOp.eval,eq]
  · apply congrArg _
    apply List.map_congr_left
    intro i hi
    exact same i (by simpa [active,hn] using hi)


open L_meta_60478_aux.Transfer.WireEval
def maskT (i j : Fin 6) : Bool := (185888983 : ℕ).testBit (6*i.val+j.val)

theorem mustRead (C : Circuit) (rep : Represents maskT C) (a b : ℕ) (la : a < 12) (lb : b < 12)
    (i j i' j' : Fin 6) (different : maskT i j ≠ maskT i' j')
    (outside : ∀ u : ℕ, u < 12 → u ≠ a → u ≠ b →
      (oneEach i j).getD u false = (oneEach i' j').getD u false) :
    readPin C a ∨ readPin C b := by
  classical
  by_contra! absent
  have absent1 (g : Gate) (hg : g ∈ C.gates) : a ∉ active g.op g.inputs :=
    fun h => absent.1 ⟨g,hg,h⟩
  have absent2 (g : Gate) (hg : g ∈ C.gates) : b ∉ active g.op g.inputs :=
    fun h => absent.2 ⟨g,hg,h⟩
  let X := oneEach i j
  let Y := oneEach i' j'
  have xlen : X.length = 12 := by simp [X,oneEach]
  have ylen : Y.length = 12 := by simp [Y,oneEach]
  have wires (u : ℕ) (hp : u ≠ a) (hq : u ≠ b) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < 12
      · rw [val_input xlen raw,val_input ylen raw]
        exact outside u raw hp hq
      by_cases past : 12+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=12+k := ⟨u-12,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      apply op_agree
      intro w hw
      by_cases before : w < 12+k
      · simp only [before,ite_true]
        apply ih w before
        · rintro rfl
          exact absent1 _ here hw
        · rintro rfl
          exact absent2 _ here hw
      · simp [before]

  have notRaw : ¬ C.output < 12 := by
    intro h
    have discr : ∀ v : Fin 12, ∃ x y : Fin 6, (oneEach x y).getD v.val false ≠ maskT x y := by decide +kernel
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = maskT x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = 12) h] at hv
    exact hv
  have eq := wires C.output (by omega) (by omega)
  exact different ((rep i j).symm.trans (eq.trans (rep i' j')))

theorem supported (C : Circuit) (rep : Represents maskT C) :
    ∃ r c : Fin 6, ∀ p : Fin 12, p.val ≠ r.val → p.val ≠ 6+c.val → readPin C p.val := by
  classical
  have oneMissing (P : Fin 6 → Prop) (h : ∀ i j, i ≠ j → P i ∨ P j) : ∃ r, ∀ i, i ≠ r → P i := by
    by_cases all : ∀ i, P i
    · exact ⟨0,fun i _ => all i⟩
    · push_neg at all
      obtain ⟨r,hr⟩ := all
      exact ⟨r,fun i hi => (h i r hi).resolve_right hr⟩
  have row : ∀ i j : Fin 6, i ≠ j → readPin C i.val ∨ readPin C j.val := by
    intro i j ne
    obtain ⟨k,diff⟩ := (by decide +kernel : ∀ a b : Fin 6, a ≠ b → ∃ t : Fin 6, maskT a t ≠ maskT b t) i j ne
    apply mustRead C rep i.val j.val (by omega) (by omega) i k j k diff
    intro u hu ha hb
    exact (by decide +kernel : ∀ (a b k : Fin 6) (v : Fin 12), v.val ≠ a.val → v.val ≠ b.val →
      (oneEach a k).getD v.val false = (oneEach b k).getD v.val false) i j k ⟨u,hu⟩ ha hb
  have col : ∀ i j : Fin 6, i ≠ j → readPin C (6+i.val) ∨ readPin C (6+j.val) := by
    intro i j ne
    obtain ⟨k,diff⟩ := (by decide +kernel : ∀ a b : Fin 6, a ≠ b → ∃ t : Fin 6, maskT t a ≠ maskT t b) i j ne
    apply mustRead C rep (6+i.val) (6+j.val) (by omega) (by omega) k i k j diff
    intro u hu ha hb
    exact (by decide +kernel : ∀ (a b k : Fin 6) (v : Fin 12), v.val ≠ 6+a.val → v.val ≠ 6+b.val →
      (oneEach k a).getD v.val false = (oneEach k b).getD v.val false) i j k ⟨u,hu⟩ ha hb
  obtain ⟨r,rh⟩ := oneMissing _ row
  obtain ⟨c,ch⟩ := oneMissing _ col
  refine ⟨r,c,?_⟩
  intro p rp cp
  by_cases h : p.val < 6
  · exact rh ⟨p.val,h⟩ (fun he => rp (congrArg Fin.val he))
  · let j : Fin 6 := ⟨p.val-6,by omega⟩
    have eq : 6+j.val=p.val := by dsimp [j];omega
    rw [←eq]
    exact ch j (fun he => cp (eq.symm.trans (congrArg (fun x : Fin 6 => 6+x.val) he)))

open L_meta_60478_aux.Transfer

def smallT {m n : ℕ} (mask : ℕ) (i : Fin m) (j : Fin n) : Bool :=
  mask.testBit (n*i.val+j.val)

def smallFloor (m n mask : ℕ) : Prop := ∀ D : Circuit,
  FanInTwo D → Represents (@smallT m n mask) D → 10 ≤ D.size

private theorem chargeFromFloor {m n : ℕ} (mask : ℕ) (a b : Fin 12)
    (src : Fin 12 → Option (Fin (m+n))) (fa : src a = none) (fb : src b = none)
    (rows cols : Fin m → Fin n → Fin 6)
    (inputs : ∀ (i : Fin m) (j : Fin n), List.ofFn (DeleteInput.pull src (cell i j)) = oneEach (rows i j) (cols i j))
    (eqtab : ∀ (i : Fin m) (j : Fin n), maskT (rows i j) (cols i j) = smallT mask i j)
    (zero : ∃ (i : Fin m) (j : Fin n), smallT mask i j = false)
    (floor : smallFloor m n mask) (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C)
    (sz : C.size ≤ 11) : C.gates.countP (charged {a.val,b.val}) ≤ 1 := by
  have restrict (i : Fin m) (j : Fin n) : circuitFun 12 C (DeleteInput.pull src (cell i j)) = smallT mask i j := by
    change C.eval (List.ofFn _) = _
    rw [inputs]
    exact (rep _ _).trans (eqtab i j)
  have removed (p : ℕ) (hp : p ∈ ({a.val,b.val} : Finset ℕ)) : ∃ z : Fin 12, z.val=p ∧ src z=none := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨a,rfl,fa⟩
    · exact ⟨b,rfl,fb⟩
  obtain ⟨i,j,z⟩ := zero
  obtain ⟨D,hd,eqv,cost⟩ := deleteSignedPins C fan src {a.val,b.val} removed ⟨cell i j,(restrict i j).trans z⟩
  have repr : Represents (@smallT m n mask) D := by
    intro x y
    rw [←cell_toList x y]
    change circuitFun (m+n) D (cell x y) = _
    rw [eqv]
    exact restrict x y
  have lo := floor D hd repr
  omega

private theorem charge2_11 (lo : smallFloor 5 5 365687) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 11) : C.gates.countP (charged {2,11}) ≤ 1 := by
  let s : Fin 12 → Option (Fin (5+5)) := ![some 0,some 1,none,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,none]
  let rs : Fin 5 → Fin 6 := ![0,1,3,4,5]
  let cs : Fin 5 → Fin 6 := ![0,1,2,3,4]
  apply chargeFromFloor (m:=5) (n:=5) 365687 2 11 s (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge0_11 (lo : smallFloor 5 5 365795) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 11) : C.gates.countP (charged {0,11}) ≤ 1 := by
  let s : Fin 12 → Option (Fin (5+5)) := ![none,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,some 9,none]
  let rs : Fin 5 → Fin 6 := ![1,2,3,4,5]
  let cs : Fin 5 → Fin 6 := ![0,1,2,3,4]
  apply chargeFromFloor (m:=5) (n:=5) 365795 0 11 s (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge1_5 (lo : smallFloor 4 6 2904535) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 11) : C.gates.countP (charged {1,5}) ≤ 1 := by
  let s : Fin 12 → Option (Fin (4+6)) := ![some 0,none,some 1,some 2,some 3,none,some 4,some 5,some 6,some 7,some 8,some 9]
  let rs : Fin 4 → Fin 6 := ![0,2,3,4]
  let cs : Fin 6 → Fin 6 := ![0,1,2,3,4,5]
  apply chargeFromFloor (m:=4) (n:=6) 2904535 1 5 s (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge2_10 (lo : smallFloor 5 5 365795) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 11) : C.gates.countP (charged {2,10}) ≤ 1 := by
  let s : Fin 12 → Option (Fin (5+5)) := ![some 1,some 0,none,some 2,some 3,some 4,some 5,some 6,some 7,some 8,none,some 9]
  let rs : Fin 5 → Fin 6 := ![1,0,3,4,5]
  let cs : Fin 5 → Fin 6 := ![0,1,2,3,5]
  apply chargeFromFloor (m:=5) (n:=5) 365795 2 10 s (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem charge0_10 (lo : smallFloor 5 5 365795) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents maskT C) (sz : C.size ≤ 11) : C.gates.countP (charged {0,10}) ≤ 1 := by
  let s : Fin 12 → Option (Fin (5+5)) := ![none,some 0,some 1,some 2,some 3,some 4,some 5,some 6,some 7,some 8,none,some 9]
  let rs : Fin 5 → Fin 6 := ![1,2,3,4,5]
  let cs : Fin 5 → Fin 6 := ![0,1,2,3,5]
  apply chargeFromFloor (m:=5) (n:=5) 365795 0 10 s (by decide +kernel) (by decide +kernel)
    (fun i j => rs i) (fun i j => cs j) _ _ _ lo C fan rep sz
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem gate_swap15 (g : Gate) (law : legal g)
    (one : 1 ∈ active g.op g.inputs) (five : 5 ∈ active g.op g.inputs)
    (f h : ℕ → Bool) (f1 : f 1 = true) (f5 : f 5 = false)
    (h1 : h 1 = false) (h5 : h 5 = true) :
    g.op.eval (g.inputs.map f) = g.op.eval (g.inputs.map h) := by
  rcases g with ⟨op,ins⟩
  change legal ⟨op,ins⟩ at law
  obtain ⟨hop,hlen⟩ := law
  change op = .and ∨ op = .or ∨ op = .not at hop
  change ins.length ≤ 2 at hlen
  change 1 ∈ active op ins at one
  change 5 ∈ active op ins at five
  change op.eval (ins.map f) = op.eval (ins.map h)
  cases ins with
  | nil => simp [active] at one
  | cons a xs =>
    cases xs with
    | nil =>
      rcases hop with rfl|rfl|rfl <;> simp [active] at one five <;> omega
    | cons b tl =>
      have empty : tl = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst tl
      rcases hop with rfl|rfl|rfl
      all_goals simp [active] at one five
      all_goals try omega
      all_goals rcases one with h|h <;> rcases five with h'|h' <;> first | omega | (subst_vars; simp [GateOp.eval,f1,f5,h1,h5])

private theorem noSharedRows (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C)
    (limit : C.gates.countP (charged {1,5}) ≤ 1)
    (read1 : readPin C 1) (read5 : readPin C 5) : False := by
  classical
  obtain ⟨g,hg,one⟩ := read1
  obtain ⟨v,hv,five⟩ := read5
  have eq : g = v := uniqueReader _ limit hg hv
    (List.any_eq_true.mpr ⟨1,one,by simp⟩) (List.any_eq_true.mpr ⟨5,five,by simp⟩)
  subst v
  let X := oneEach (1 : Fin 6) (0 : Fin 6)
  let Y := oneEach (5 : Fin 6) (0 : Fin 6)
  have xlen : X.length = 12 := by simp [X,oneEach]
  have ylen : Y.length = 12 := by simp [Y,oneEach]
  have extIn : ∀ p : Fin 12, p.val ≠ 1 → p.val ≠ 5 → X.getD p.val false = Y.getD p.val false := by decide +kernel
  have wires (u : ℕ) (hp : u ≠ 1) (hq : u ≠ 5) : val C X u = val C Y u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases raw : u < 12
      · rw [val_input xlen raw,val_input ylen raw]
        exact extIn ⟨u,raw⟩ hp hq
      by_cases past : 12+C.gates.length ≤ u
      · rw [val_ge xlen past,val_ge ylen past]
      obtain ⟨k,rfl⟩ : ∃ k, u=12+k := ⟨u-12,by omega⟩
      have valid : k < C.gates.length := by omega
      have here := gateAt_mem valid
      rw [val_gate xlen valid,val_gate ylen valid]
      by_cases shared : PEqualNP.MetaComplexity.NestedCover.gateAt C k = g
      · rw [shared]
        apply gate_swap15 g (fan g hg) one five
        all_goals simp only [show 1 < 12+k by omega,show 5 < 12+k by omega,if_true]
        all_goals first | rw [val_input xlen (by decide)] | rw [val_input ylen (by decide)]
        all_goals decide +kernel
      · apply op_agree
        intro w hw
        by_cases before : w < 12+k
        · simp only [before,ite_true]
          apply ih w before
          all_goals rintro rfl
          all_goals apply shared
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨1,hw,by simp⟩) (List.any_eq_true.mpr ⟨1,one,by simp⟩)
          · exact uniqueReader _ limit here hg (List.any_eq_true.mpr ⟨5,hw,by simp⟩) (List.any_eq_true.mpr ⟨1,one,by simp⟩)
        · simp [before]
  have notRaw : ¬ C.output < 12 := by
    intro h
    have discr : ∀ v : Fin 12, ∃ x y : Fin 6, (oneEach x y).getD v.val false ≠ maskT x y := by decide +kernel
    obtain ⟨x,y,hy⟩ := discr ⟨C.output,h⟩
    apply hy
    have hv := rep x y
    change val C (oneEach x y) C.output = maskT x y at hv
    rw [val_input (by simp [oneEach] : (oneEach x y).length = 12) h] at hv
    exact hv
  have same := wires C.output (by omega) (by omega)
  exact (by decide +kernel : maskT 1 0 ≠ maskT 5 0) ((rep 1 0).symm.trans (same.trans (rep 5 0)))

theorem lowerFromThree (h1 : smallFloor 5 5 365687) (h2 : smallFloor 5 5 365795)
    (h3 : smallFloor 4 6 2904535)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents maskT C) : 12 ≤ C.size := by
  by_contra! s
  have limit : C.size ≤ 11 := by omega
  obtain ⟨r,c,used⟩ := supported C rep
  by_cases either : r.val = 1 ∨ r.val = 5
  · have u0 : readPin C 0 := used (0 : Fin 12) (by change 0 ≠ r.val; omega) (by change 0 ≠ 6+c.val; omega)
    have u2 : readPin C 2 := used (2 : Fin 12) (by change 2 ≠ r.val; omega) (by change 2 ≠ 6+c.val; omega)
    by_cases omitted : c.val = 4
    · have u11 : readPin C 11 := used (11 : Fin 12) (by change 11 ≠ r.val; omega) (by change 11 ≠ 6+c.val; omega)
      apply noFork C fan (a:=11) (b:=2) (c:=0) (by decide) (by decide) (by decide) _ _ u11 u2 u0
      · simpa only [Finset.pair_comm 11 2] using charge2_11 h1 C fan rep limit
      · simpa only [Finset.pair_comm 11 0] using charge0_11 h2 C fan rep limit
    · have u10 : readPin C 10 := used (10 : Fin 12) (by change 10 ≠ r.val; omega) (by change 10 ≠ 6+c.val; omega)
      apply noFork C fan (a:=10) (b:=2) (c:=0) (by decide) (by decide) (by decide) _ _ u10 u2 u0
      · simpa only [Finset.pair_comm 10 2] using charge2_10 h2 C fan rep limit
      · simpa only [Finset.pair_comm 10 0] using charge0_10 h2 C fan rep limit
  · exact noSharedRows C fan rep (charge1_5 h3 C fan rep limit)
      (used (1 : Fin 12) (by change 1 ≠ r.val; omega) (by change 1 ≠ 6+c.val; omega))
      (used (5 : Fin 12) (by change 5 ≠ r.val; omega) (by change 5 ≠ 6+c.val; omega))

end PairGraph124604


namespace PNP124604Witness12

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
      ⟨GateOp.or, [0, 6]⟩,
      ⟨GateOp.or, [4, 6]⟩,
      ⟨GateOp.or, [12, 7]⟩,
      ⟨GateOp.or, [13, 8]⟩,
      ⟨GateOp.or, [3, 9]⟩,
      ⟨GateOp.or, [2, 16]⟩,
      ⟨GateOp.and, [15, 17]⟩,
      ⟨GateOp.or, [16, 11]⟩,
      ⟨GateOp.or, [19, 5]⟩,
      ⟨GateOp.not, [20]⟩,
      ⟨GateOp.and, [21, 14]⟩,
      ⟨GateOp.or, [22, 18]⟩], 23⟩

theorem upper :
    ∃ C : Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      C.size ≤ 12 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) =>
        Nat.testBit 185888983 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel

end PNP124604Witness12

end PEqualNP.Outside.V_meta_124604__k12

theorem PEqualNP.Outside.V_meta_124604__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 185888983 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 185888983 (6 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124604__k12.PNP124604Witness12.upper, fun C fan _ _ rep =>
    PEqualNP.Outside.V_meta_124604__k12.PairGraph124604.lowerFromThree PEqualNP.Outside.V_meta_124604__k12.PairFloor365687.lower PEqualNP.Outside.V_meta_124604__k12.PairFloor365795.lower PEqualNP.Outside.V_meta_124604__k12.PairFloor2904535.lower C fan rep⟩
