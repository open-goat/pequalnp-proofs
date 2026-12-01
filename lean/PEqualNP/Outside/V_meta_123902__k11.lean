import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents


namespace PEqualNP.Outside.V_meta_123902__k11.Lower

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

def P : ℕ := 0x9c
def M60 : ℕ := 0xfffffffffffffffffffffffffffffffffffffff
def P60 : ℕ := 0x1000000000000000000000000000000000000000
def M2 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NGOAL : ℕ := 0xfffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000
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

def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,0),(3,1),(3,4),(4,4)]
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

def INP2P : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

set_option maxRecDepth 100000 in
lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
set_option maxRecDepth 100000 in
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
set_option maxRecDepth 100000 in
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma hGOAL_eq : enc (rows2P.map (fun p => (16133345 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

lemma all_join_head {α : Type} {f : α → Bool} {n : ℕ} {xs : List α}
    (h : (xs.take n).all f = true) (t : (xs.drop n).all f = true) : xs.all f = true := by
  calc xs.all f = ((xs.take n) ++ (xs.drop n)).all f := congrArg (fun ys => ys.all f) (List.take_append_drop n xs).symm
       _ = true := by rw [List.all_append, h, t]; rfl

lemma no_of_kids {w : List ℕ} {k : ℕ} (h0 : (!(w == [M60])) = true)
    (h : (kidsL (k+1) w).all (fun c => !nopt (k+1) c) = true) : (!nopt (k+2) w) = true := by
  have h1 : [w].all (fun ws => !(ws == [M60])) = true := by
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using h0
  have h2 : (expand (k+1) [w]).all (fun c => !nopt (k+1) c) = true := by
    simpa [expand] using h
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using expand_refute k [w] h1 h2

def root0 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000]
def t0_0 : List (List Nat) := kidsL 9 root0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_0 : (t0_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_1 : List (List Nat) := t0_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_1 : (t0_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_2 : List (List Nat) := t0_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_2 : (t0_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_3 : List (List Nat) := t0_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_3 : (t0_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_4 : List (List Nat) := t0_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_4 : (t0_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_5 : List (List Nat) := t0_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_5 : (t0_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_6 : List (List Nat) := t0_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_6 : (t0_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_7 : List (List Nat) := t0_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_7 : (t0_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_8 : List (List Nat) := t0_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_8 : (t0_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_9 : List (List Nat) := t0_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_9 : (t0_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_10 : List (List Nat) := t0_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_10 : (t0_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_11 : List (List Nat) := t0_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_11 : (t0_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_12 : List (List Nat) := t0_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_12 : (t0_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_13 : List (List Nat) := t0_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_13 : (t0_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_14 : List (List Nat) := t0_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_14 : (t0_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_15 : List (List Nat) := t0_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_15 : (t0_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_16 : List (List Nat) := t0_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_16 : (t0_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_17 : List (List Nat) := t0_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_17 : (t0_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_18 : List (List Nat) := t0_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_18 : (t0_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_19 : List (List Nat) := t0_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_19 : (t0_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_20 : List (List Nat) := t0_19.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_20 : (t0_20.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_21 : List (List Nat) := t0_20.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_21 : (t0_21.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_22 : List (List Nat) := t0_21.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_22 : (t0_22.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_23 : List (List Nat) := t0_22.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_23 : (t0_23.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_24 : List (List Nat) := t0_23.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_24 : (t0_24.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_25 : List (List Nat) := t0_24.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_25 : (t0_25.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_26 : List (List Nat) := t0_25.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_26 : (t0_26.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_27 : List (List Nat) := t0_26.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_27 : (t0_27.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_28 : List (List Nat) := t0_27.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_28 : (t0_28.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_29 : List (List Nat) := t0_28.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_29 : (t0_29.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_30 : List (List Nat) := t0_29.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_30 : (t0_30.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_31 : List (List Nat) := t0_30.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_31 : (t0_31.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_32 : List (List Nat) := t0_31.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_32 : (t0_32.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t0_33 : List (List Nat) := t0_32.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c0_33 : (t0_33.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root0_no : (!nopt 10 root0) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c0_0 ?_
  refine all_join_head c0_1 ?_
  refine all_join_head c0_2 ?_
  refine all_join_head c0_3 ?_
  refine all_join_head c0_4 ?_
  refine all_join_head c0_5 ?_
  refine all_join_head c0_6 ?_
  refine all_join_head c0_7 ?_
  refine all_join_head c0_8 ?_
  refine all_join_head c0_9 ?_
  refine all_join_head c0_10 ?_
  refine all_join_head c0_11 ?_
  refine all_join_head c0_12 ?_
  refine all_join_head c0_13 ?_
  refine all_join_head c0_14 ?_
  refine all_join_head c0_15 ?_
  refine all_join_head c0_16 ?_
  refine all_join_head c0_17 ?_
  refine all_join_head c0_18 ?_
  refine all_join_head c0_19 ?_
  refine all_join_head c0_20 ?_
  refine all_join_head c0_21 ?_
  refine all_join_head c0_22 ?_
  refine all_join_head c0_23 ?_
  refine all_join_head c0_24 ?_
  refine all_join_head c0_25 ?_
  refine all_join_head c0_26 ?_
  refine all_join_head c0_27 ?_
  refine all_join_head c0_28 ?_
  refine all_join_head c0_29 ?_
  refine all_join_head c0_30 ?_
  refine all_join_head c0_31 ?_
  refine all_join_head c0_32 ?_
  refine all_join_head c0_33 ?_
  decide +kernel
def root1 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000]
def t1_0 : List (List Nat) := kidsL 9 root1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_0 : (t1_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_1 : List (List Nat) := t1_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_1 : (t1_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_2 : List (List Nat) := t1_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_2 : (t1_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_3 : List (List Nat) := t1_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_3 : (t1_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_4 : List (List Nat) := t1_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_4 : (t1_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_5 : List (List Nat) := t1_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_5 : (t1_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_6 : List (List Nat) := t1_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_6 : (t1_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_7 : List (List Nat) := t1_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_7 : (t1_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_8 : List (List Nat) := t1_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_8 : (t1_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_9 : List (List Nat) := t1_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_9 : (t1_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_10 : List (List Nat) := t1_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_10 : (t1_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_11 : List (List Nat) := t1_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_11 : (t1_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_12 : List (List Nat) := t1_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_12 : (t1_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_13 : List (List Nat) := t1_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_13 : (t1_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t1_14 : List (List Nat) := t1_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1_14 : (t1_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root1_no : (!nopt 10 root1) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c1_0 ?_
  refine all_join_head c1_1 ?_
  refine all_join_head c1_2 ?_
  refine all_join_head c1_3 ?_
  refine all_join_head c1_4 ?_
  refine all_join_head c1_5 ?_
  refine all_join_head c1_6 ?_
  refine all_join_head c1_7 ?_
  refine all_join_head c1_8 ?_
  refine all_join_head c1_9 ?_
  refine all_join_head c1_10 ?_
  refine all_join_head c1_11 ?_
  refine all_join_head c1_12 ?_
  refine all_join_head c1_13 ?_
  refine all_join_head c1_14 ?_
  decide +kernel
def root2 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000]
def t2_0 : List (List Nat) := kidsL 9 root2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_0 : (t2_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_1 : List (List Nat) := t2_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_1 : (t2_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_2 : List (List Nat) := t2_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_2 : (t2_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_3 : List (List Nat) := t2_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_3 : (t2_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_4 : List (List Nat) := t2_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_4 : (t2_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_5 : List (List Nat) := t2_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_5 : (t2_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_6 : List (List Nat) := t2_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_6 : (t2_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_7 : List (List Nat) := t2_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_7 : (t2_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_8 : List (List Nat) := t2_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_8 : (t2_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_9 : List (List Nat) := t2_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_9 : (t2_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_10 : List (List Nat) := t2_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_10 : (t2_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_11 : List (List Nat) := t2_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_11 : (t2_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_12 : List (List Nat) := t2_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_12 : (t2_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_13 : List (List Nat) := t2_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_13 : (t2_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_14 : List (List Nat) := t2_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_14 : (t2_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_15 : List (List Nat) := t2_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_15 : (t2_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t2_16 : List (List Nat) := t2_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2_16 : (t2_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root2_no : (!nopt 10 root2) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c2_0 ?_
  refine all_join_head c2_1 ?_
  refine all_join_head c2_2 ?_
  refine all_join_head c2_3 ?_
  refine all_join_head c2_4 ?_
  refine all_join_head c2_5 ?_
  refine all_join_head c2_6 ?_
  refine all_join_head c2_7 ?_
  refine all_join_head c2_8 ?_
  refine all_join_head c2_9 ?_
  refine all_join_head c2_10 ?_
  refine all_join_head c2_11 ?_
  refine all_join_head c2_12 ?_
  refine all_join_head c2_13 ?_
  refine all_join_head c2_14 ?_
  refine all_join_head c2_15 ?_
  refine all_join_head c2_16 ?_
  decide +kernel
def root3 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000]
def t3_0 : List (List Nat) := kidsL 9 root3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_0 : (t3_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_1 : List (List Nat) := t3_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_1 : (t3_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_2 : List (List Nat) := t3_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_2 : (t3_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_3 : List (List Nat) := t3_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_3 : (t3_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_4 : List (List Nat) := t3_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_4 : (t3_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_5 : List (List Nat) := t3_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_5 : (t3_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_6 : List (List Nat) := t3_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_6 : (t3_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_7 : List (List Nat) := t3_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_7 : (t3_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_8 : List (List Nat) := t3_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_8 : (t3_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_9 : List (List Nat) := t3_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_9 : (t3_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_10 : List (List Nat) := t3_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_10 : (t3_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_11 : List (List Nat) := t3_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_11 : (t3_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_12 : List (List Nat) := t3_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_12 : (t3_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_13 : List (List Nat) := t3_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_13 : (t3_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_14 : List (List Nat) := t3_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_14 : (t3_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_15 : List (List Nat) := t3_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_15 : (t3_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t3_16 : List (List Nat) := t3_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3_16 : (t3_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root3_no : (!nopt 10 root3) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c3_0 ?_
  refine all_join_head c3_1 ?_
  refine all_join_head c3_2 ?_
  refine all_join_head c3_3 ?_
  refine all_join_head c3_4 ?_
  refine all_join_head c3_5 ?_
  refine all_join_head c3_6 ?_
  refine all_join_head c3_7 ?_
  refine all_join_head c3_8 ?_
  refine all_join_head c3_9 ?_
  refine all_join_head c3_10 ?_
  refine all_join_head c3_11 ?_
  refine all_join_head c3_12 ?_
  refine all_join_head c3_13 ?_
  refine all_join_head c3_14 ?_
  refine all_join_head c3_15 ?_
  refine all_join_head c3_16 ?_
  decide +kernel
def root4 : List ℕ := [0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000]
def t4_0 : List (List Nat) := kidsL 9 root4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_0 : (t4_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_1 : List (List Nat) := t4_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_1 : (t4_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_2 : List (List Nat) := t4_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_2 : (t4_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_3 : List (List Nat) := t4_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_3 : (t4_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_4 : List (List Nat) := t4_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_4 : (t4_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_5 : List (List Nat) := t4_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_5 : (t4_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_6 : List (List Nat) := t4_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_6 : (t4_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_7 : List (List Nat) := t4_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_7 : (t4_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_8 : List (List Nat) := t4_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_8 : (t4_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_9 : List (List Nat) := t4_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_9 : (t4_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_10 : List (List Nat) := t4_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_10 : (t4_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_11 : List (List Nat) := t4_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_11 : (t4_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_12 : List (List Nat) := t4_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_12 : (t4_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_13 : List (List Nat) := t4_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_13 : (t4_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_14 : List (List Nat) := t4_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_14 : (t4_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_15 : List (List Nat) := t4_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_15 : (t4_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_16 : List (List Nat) := t4_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_16 : (t4_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t4_17 : List (List Nat) := t4_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4_17 : (t4_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root4_no : (!nopt 10 root4) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c4_0 ?_
  refine all_join_head c4_1 ?_
  refine all_join_head c4_2 ?_
  refine all_join_head c4_3 ?_
  refine all_join_head c4_4 ?_
  refine all_join_head c4_5 ?_
  refine all_join_head c4_6 ?_
  refine all_join_head c4_7 ?_
  refine all_join_head c4_8 ?_
  refine all_join_head c4_9 ?_
  refine all_join_head c4_10 ?_
  refine all_join_head c4_11 ?_
  refine all_join_head c4_12 ?_
  refine all_join_head c4_13 ?_
  refine all_join_head c4_14 ?_
  refine all_join_head c4_15 ?_
  refine all_join_head c4_16 ?_
  refine all_join_head c4_17 ?_
  decide +kernel
def root5 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000]
def t5_0 : List (List Nat) := kidsL 9 root5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_0 : (t5_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_1 : List (List Nat) := t5_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_1 : (t5_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_2 : List (List Nat) := t5_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_2 : (t5_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_3 : List (List Nat) := t5_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_3 : (t5_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_4 : List (List Nat) := t5_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_4 : (t5_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_5 : List (List Nat) := t5_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_5 : (t5_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_6 : List (List Nat) := t5_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_6 : (t5_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_7 : List (List Nat) := t5_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_7 : (t5_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_8 : List (List Nat) := t5_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_8 : (t5_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_9 : List (List Nat) := t5_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_9 : (t5_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_10 : List (List Nat) := t5_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_10 : (t5_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_11 : List (List Nat) := t5_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_11 : (t5_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_12 : List (List Nat) := t5_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_12 : (t5_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_13 : List (List Nat) := t5_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_13 : (t5_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_14 : List (List Nat) := t5_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_14 : (t5_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_15 : List (List Nat) := t5_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_15 : (t5_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_16 : List (List Nat) := t5_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_16 : (t5_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_17 : List (List Nat) := t5_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_17 : (t5_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_18 : List (List Nat) := t5_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_18 : (t5_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_19 : List (List Nat) := t5_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_19 : (t5_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_20 : List (List Nat) := t5_19.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_20 : (t5_20.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_21 : List (List Nat) := t5_20.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_21 : (t5_21.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_22 : List (List Nat) := t5_21.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_22 : (t5_22.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_23 : List (List Nat) := t5_22.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_23 : (t5_23.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_24 : List (List Nat) := t5_23.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_24 : (t5_24.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_25 : List (List Nat) := t5_24.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_25 : (t5_25.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_26 : List (List Nat) := t5_25.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_26 : (t5_26.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_27 : List (List Nat) := t5_26.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_27 : (t5_27.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_28 : List (List Nat) := t5_27.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_28 : (t5_28.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_29 : List (List Nat) := t5_28.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_29 : (t5_29.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_30 : List (List Nat) := t5_29.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_30 : (t5_30.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_31 : List (List Nat) := t5_30.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_31 : (t5_31.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_32 : List (List Nat) := t5_31.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_32 : (t5_32.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_33 : List (List Nat) := t5_32.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_33 : (t5_33.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_34 : List (List Nat) := t5_33.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_34 : (t5_34.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_35 : List (List Nat) := t5_34.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_35 : (t5_35.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_36 : List (List Nat) := t5_35.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_36 : (t5_36.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_37 : List (List Nat) := t5_36.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_37 : (t5_37.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_38 : List (List Nat) := t5_37.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_38 : (t5_38.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_39 : List (List Nat) := t5_38.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_39 : (t5_39.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_40 : List (List Nat) := t5_39.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_40 : (t5_40.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_41 : List (List Nat) := t5_40.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_41 : (t5_41.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t5_42 : List (List Nat) := t5_41.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5_42 : (t5_42.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root5_no : (!nopt 10 root5) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c5_0 ?_
  refine all_join_head c5_1 ?_
  refine all_join_head c5_2 ?_
  refine all_join_head c5_3 ?_
  refine all_join_head c5_4 ?_
  refine all_join_head c5_5 ?_
  refine all_join_head c5_6 ?_
  refine all_join_head c5_7 ?_
  refine all_join_head c5_8 ?_
  refine all_join_head c5_9 ?_
  refine all_join_head c5_10 ?_
  refine all_join_head c5_11 ?_
  refine all_join_head c5_12 ?_
  refine all_join_head c5_13 ?_
  refine all_join_head c5_14 ?_
  refine all_join_head c5_15 ?_
  refine all_join_head c5_16 ?_
  refine all_join_head c5_17 ?_
  refine all_join_head c5_18 ?_
  refine all_join_head c5_19 ?_
  refine all_join_head c5_20 ?_
  refine all_join_head c5_21 ?_
  refine all_join_head c5_22 ?_
  refine all_join_head c5_23 ?_
  refine all_join_head c5_24 ?_
  refine all_join_head c5_25 ?_
  refine all_join_head c5_26 ?_
  refine all_join_head c5_27 ?_
  refine all_join_head c5_28 ?_
  refine all_join_head c5_29 ?_
  refine all_join_head c5_30 ?_
  refine all_join_head c5_31 ?_
  refine all_join_head c5_32 ?_
  refine all_join_head c5_33 ?_
  refine all_join_head c5_34 ?_
  refine all_join_head c5_35 ?_
  refine all_join_head c5_36 ?_
  refine all_join_head c5_37 ?_
  refine all_join_head c5_38 ?_
  refine all_join_head c5_39 ?_
  refine all_join_head c5_40 ?_
  refine all_join_head c5_41 ?_
  refine all_join_head c5_42 ?_
  decide +kernel
def root6 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t6_0 : List (List Nat) := kidsL 9 root6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_0 : (t6_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_1 : List (List Nat) := t6_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_1 : (t6_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_2 : List (List Nat) := t6_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_2 : (t6_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_3 : List (List Nat) := t6_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_3 : (t6_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_4 : List (List Nat) := t6_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_4 : (t6_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_5 : List (List Nat) := t6_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_5 : (t6_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_6 : List (List Nat) := t6_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_6 : (t6_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_7 : List (List Nat) := t6_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_7 : (t6_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_8 : List (List Nat) := t6_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_8 : (t6_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_9 : List (List Nat) := t6_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_9 : (t6_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_10 : List (List Nat) := t6_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_10 : (t6_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_11 : List (List Nat) := t6_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_11 : (t6_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_12 : List (List Nat) := t6_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_12 : (t6_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_13 : List (List Nat) := t6_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_13 : (t6_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_14 : List (List Nat) := t6_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_14 : (t6_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_15 : List (List Nat) := t6_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_15 : (t6_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_16 : List (List Nat) := t6_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_16 : (t6_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_17 : List (List Nat) := t6_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_17 : (t6_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t6_18 : List (List Nat) := t6_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6_18 : (t6_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root6_no : (!nopt 10 root6) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c6_0 ?_
  refine all_join_head c6_1 ?_
  refine all_join_head c6_2 ?_
  refine all_join_head c6_3 ?_
  refine all_join_head c6_4 ?_
  refine all_join_head c6_5 ?_
  refine all_join_head c6_6 ?_
  refine all_join_head c6_7 ?_
  refine all_join_head c6_8 ?_
  refine all_join_head c6_9 ?_
  refine all_join_head c6_10 ?_
  refine all_join_head c6_11 ?_
  refine all_join_head c6_12 ?_
  refine all_join_head c6_13 ?_
  refine all_join_head c6_14 ?_
  refine all_join_head c6_15 ?_
  refine all_join_head c6_16 ?_
  refine all_join_head c6_17 ?_
  refine all_join_head c6_18 ?_
  decide +kernel
def root7 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t7_0 : List (List Nat) := kidsL 9 root7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_0 : (t7_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_1 : List (List Nat) := t7_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_1 : (t7_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_2 : List (List Nat) := t7_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_2 : (t7_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_3 : List (List Nat) := t7_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_3 : (t7_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_4 : List (List Nat) := t7_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_4 : (t7_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_5 : List (List Nat) := t7_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_5 : (t7_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_6 : List (List Nat) := t7_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_6 : (t7_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_7 : List (List Nat) := t7_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_7 : (t7_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_8 : List (List Nat) := t7_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_8 : (t7_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_9 : List (List Nat) := t7_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_9 : (t7_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_10 : List (List Nat) := t7_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_10 : (t7_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_11 : List (List Nat) := t7_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_11 : (t7_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_12 : List (List Nat) := t7_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_12 : (t7_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_13 : List (List Nat) := t7_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_13 : (t7_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_14 : List (List Nat) := t7_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_14 : (t7_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_15 : List (List Nat) := t7_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_15 : (t7_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_16 : List (List Nat) := t7_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_16 : (t7_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t7_17 : List (List Nat) := t7_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7_17 : (t7_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root7_no : (!nopt 10 root7) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c7_0 ?_
  refine all_join_head c7_1 ?_
  refine all_join_head c7_2 ?_
  refine all_join_head c7_3 ?_
  refine all_join_head c7_4 ?_
  refine all_join_head c7_5 ?_
  refine all_join_head c7_6 ?_
  refine all_join_head c7_7 ?_
  refine all_join_head c7_8 ?_
  refine all_join_head c7_9 ?_
  refine all_join_head c7_10 ?_
  refine all_join_head c7_11 ?_
  refine all_join_head c7_12 ?_
  refine all_join_head c7_13 ?_
  refine all_join_head c7_14 ?_
  refine all_join_head c7_15 ?_
  refine all_join_head c7_16 ?_
  refine all_join_head c7_17 ?_
  decide +kernel
def root8 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t8_0 : List (List Nat) := kidsL 9 root8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_0 : (t8_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_1 : List (List Nat) := t8_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_1 : (t8_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_2 : List (List Nat) := t8_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_2 : (t8_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_3 : List (List Nat) := t8_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_3 : (t8_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_4 : List (List Nat) := t8_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_4 : (t8_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_5 : List (List Nat) := t8_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_5 : (t8_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_6 : List (List Nat) := t8_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_6 : (t8_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_7 : List (List Nat) := t8_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_7 : (t8_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_8 : List (List Nat) := t8_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_8 : (t8_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_9 : List (List Nat) := t8_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_9 : (t8_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_10 : List (List Nat) := t8_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_10 : (t8_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_11 : List (List Nat) := t8_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_11 : (t8_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_12 : List (List Nat) := t8_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_12 : (t8_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_13 : List (List Nat) := t8_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_13 : (t8_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_14 : List (List Nat) := t8_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_14 : (t8_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_15 : List (List Nat) := t8_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_15 : (t8_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_16 : List (List Nat) := t8_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_16 : (t8_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_17 : List (List Nat) := t8_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_17 : (t8_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t8_18 : List (List Nat) := t8_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8_18 : (t8_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root8_no : (!nopt 10 root8) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c8_0 ?_
  refine all_join_head c8_1 ?_
  refine all_join_head c8_2 ?_
  refine all_join_head c8_3 ?_
  refine all_join_head c8_4 ?_
  refine all_join_head c8_5 ?_
  refine all_join_head c8_6 ?_
  refine all_join_head c8_7 ?_
  refine all_join_head c8_8 ?_
  refine all_join_head c8_9 ?_
  refine all_join_head c8_10 ?_
  refine all_join_head c8_11 ?_
  refine all_join_head c8_12 ?_
  refine all_join_head c8_13 ?_
  refine all_join_head c8_14 ?_
  refine all_join_head c8_15 ?_
  refine all_join_head c8_16 ?_
  refine all_join_head c8_17 ?_
  refine all_join_head c8_18 ?_
  decide +kernel
def root9 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t9_0 : List (List Nat) := kidsL 9 root9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_0 : (t9_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_1 : List (List Nat) := t9_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_1 : (t9_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_2 : List (List Nat) := t9_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_2 : (t9_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_3 : List (List Nat) := t9_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_3 : (t9_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_4 : List (List Nat) := t9_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_4 : (t9_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_5 : List (List Nat) := t9_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_5 : (t9_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_6 : List (List Nat) := t9_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_6 : (t9_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_7 : List (List Nat) := t9_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_7 : (t9_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_8 : List (List Nat) := t9_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_8 : (t9_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_9 : List (List Nat) := t9_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_9 : (t9_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_10 : List (List Nat) := t9_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_10 : (t9_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_11 : List (List Nat) := t9_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_11 : (t9_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_12 : List (List Nat) := t9_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_12 : (t9_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_13 : List (List Nat) := t9_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_13 : (t9_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_14 : List (List Nat) := t9_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_14 : (t9_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_15 : List (List Nat) := t9_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_15 : (t9_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_16 : List (List Nat) := t9_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_16 : (t9_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_17 : List (List Nat) := t9_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_17 : (t9_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_18 : List (List Nat) := t9_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_18 : (t9_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t9_19 : List (List Nat) := t9_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9_19 : (t9_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root9_no : (!nopt 10 root9) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c9_0 ?_
  refine all_join_head c9_1 ?_
  refine all_join_head c9_2 ?_
  refine all_join_head c9_3 ?_
  refine all_join_head c9_4 ?_
  refine all_join_head c9_5 ?_
  refine all_join_head c9_6 ?_
  refine all_join_head c9_7 ?_
  refine all_join_head c9_8 ?_
  refine all_join_head c9_9 ?_
  refine all_join_head c9_10 ?_
  refine all_join_head c9_11 ?_
  refine all_join_head c9_12 ?_
  refine all_join_head c9_13 ?_
  refine all_join_head c9_14 ?_
  refine all_join_head c9_15 ?_
  refine all_join_head c9_16 ?_
  refine all_join_head c9_17 ?_
  refine all_join_head c9_18 ?_
  refine all_join_head c9_19 ?_
  decide +kernel
def root10 : List ℕ := [0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t10_0 : List (List Nat) := kidsL 9 root10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_0 : (t10_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_1 : List (List Nat) := t10_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_1 : (t10_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_2 : List (List Nat) := t10_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_2 : (t10_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_3 : List (List Nat) := t10_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_3 : (t10_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_4 : List (List Nat) := t10_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_4 : (t10_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_5 : List (List Nat) := t10_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_5 : (t10_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_6 : List (List Nat) := t10_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_6 : (t10_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_7 : List (List Nat) := t10_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_7 : (t10_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_8 : List (List Nat) := t10_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_8 : (t10_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_9 : List (List Nat) := t10_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_9 : (t10_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_10 : List (List Nat) := t10_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_10 : (t10_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_11 : List (List Nat) := t10_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_11 : (t10_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_12 : List (List Nat) := t10_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_12 : (t10_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_13 : List (List Nat) := t10_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_13 : (t10_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_14 : List (List Nat) := t10_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_14 : (t10_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_15 : List (List Nat) := t10_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_15 : (t10_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t10_16 : List (List Nat) := t10_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10_16 : (t10_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root10_no : (!nopt 10 root10) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c10_0 ?_
  refine all_join_head c10_1 ?_
  refine all_join_head c10_2 ?_
  refine all_join_head c10_3 ?_
  refine all_join_head c10_4 ?_
  refine all_join_head c10_5 ?_
  refine all_join_head c10_6 ?_
  refine all_join_head c10_7 ?_
  refine all_join_head c10_8 ?_
  refine all_join_head c10_9 ?_
  refine all_join_head c10_10 ?_
  refine all_join_head c10_11 ?_
  refine all_join_head c10_12 ?_
  refine all_join_head c10_13 ?_
  refine all_join_head c10_14 ?_
  refine all_join_head c10_15 ?_
  refine all_join_head c10_16 ?_
  decide +kernel
def root11 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t11_0 : List (List Nat) := kidsL 9 root11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11_0 : (t11_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t11_1 : List (List Nat) := t11_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11_1 : (t11_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t11_2 : List (List Nat) := t11_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11_2 : (t11_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t11_3 : List (List Nat) := t11_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11_3 : (t11_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root11_no : (!nopt 10 root11) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c11_0 ?_
  refine all_join_head c11_1 ?_
  refine all_join_head c11_2 ?_
  refine all_join_head c11_3 ?_
  decide +kernel
def root12 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t12_0 : List (List Nat) := kidsL 9 root12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_0 : (t12_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_1 : List (List Nat) := t12_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_1 : (t12_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_2 : List (List Nat) := t12_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_2 : (t12_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_3 : List (List Nat) := t12_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_3 : (t12_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_4 : List (List Nat) := t12_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_4 : (t12_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_5 : List (List Nat) := t12_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_5 : (t12_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_6 : List (List Nat) := t12_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_6 : (t12_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_7 : List (List Nat) := t12_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_7 : (t12_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_8 : List (List Nat) := t12_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_8 : (t12_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_9 : List (List Nat) := t12_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_9 : (t12_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_10 : List (List Nat) := t12_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_10 : (t12_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_11 : List (List Nat) := t12_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_11 : (t12_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_12 : List (List Nat) := t12_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_12 : (t12_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_13 : List (List Nat) := t12_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_13 : (t12_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_14 : List (List Nat) := t12_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_14 : (t12_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_15 : List (List Nat) := t12_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_15 : (t12_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_16 : List (List Nat) := t12_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_16 : (t12_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_17 : List (List Nat) := t12_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_17 : (t12_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t12_18 : List (List Nat) := t12_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12_18 : (t12_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root12_no : (!nopt 10 root12) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c12_0 ?_
  refine all_join_head c12_1 ?_
  refine all_join_head c12_2 ?_
  refine all_join_head c12_3 ?_
  refine all_join_head c12_4 ?_
  refine all_join_head c12_5 ?_
  refine all_join_head c12_6 ?_
  refine all_join_head c12_7 ?_
  refine all_join_head c12_8 ?_
  refine all_join_head c12_9 ?_
  refine all_join_head c12_10 ?_
  refine all_join_head c12_11 ?_
  refine all_join_head c12_12 ?_
  refine all_join_head c12_13 ?_
  refine all_join_head c12_14 ?_
  refine all_join_head c12_15 ?_
  refine all_join_head c12_16 ?_
  refine all_join_head c12_17 ?_
  refine all_join_head c12_18 ?_
  decide +kernel
def root13 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t13_0 : List (List Nat) := kidsL 9 root13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_0 : (t13_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_1 : List (List Nat) := t13_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_1 : (t13_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_2 : List (List Nat) := t13_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_2 : (t13_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_3 : List (List Nat) := t13_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_3 : (t13_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_4 : List (List Nat) := t13_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_4 : (t13_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_5 : List (List Nat) := t13_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_5 : (t13_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_6 : List (List Nat) := t13_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_6 : (t13_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_7 : List (List Nat) := t13_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_7 : (t13_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_8 : List (List Nat) := t13_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_8 : (t13_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_9 : List (List Nat) := t13_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_9 : (t13_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_10 : List (List Nat) := t13_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_10 : (t13_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_11 : List (List Nat) := t13_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_11 : (t13_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_12 : List (List Nat) := t13_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_12 : (t13_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_13 : List (List Nat) := t13_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_13 : (t13_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_14 : List (List Nat) := t13_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_14 : (t13_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_15 : List (List Nat) := t13_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_15 : (t13_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_16 : List (List Nat) := t13_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_16 : (t13_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t13_17 : List (List Nat) := t13_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13_17 : (t13_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root13_no : (!nopt 10 root13) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c13_0 ?_
  refine all_join_head c13_1 ?_
  refine all_join_head c13_2 ?_
  refine all_join_head c13_3 ?_
  refine all_join_head c13_4 ?_
  refine all_join_head c13_5 ?_
  refine all_join_head c13_6 ?_
  refine all_join_head c13_7 ?_
  refine all_join_head c13_8 ?_
  refine all_join_head c13_9 ?_
  refine all_join_head c13_10 ?_
  refine all_join_head c13_11 ?_
  refine all_join_head c13_12 ?_
  refine all_join_head c13_13 ?_
  refine all_join_head c13_14 ?_
  refine all_join_head c13_15 ?_
  refine all_join_head c13_16 ?_
  refine all_join_head c13_17 ?_
  decide +kernel
def root14 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t14_0 : List (List Nat) := kidsL 9 root14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_0 : (t14_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_1 : List (List Nat) := t14_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_1 : (t14_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_2 : List (List Nat) := t14_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_2 : (t14_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_3 : List (List Nat) := t14_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_3 : (t14_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_4 : List (List Nat) := t14_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_4 : (t14_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_5 : List (List Nat) := t14_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_5 : (t14_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_6 : List (List Nat) := t14_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_6 : (t14_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_7 : List (List Nat) := t14_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_7 : (t14_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_8 : List (List Nat) := t14_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_8 : (t14_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_9 : List (List Nat) := t14_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_9 : (t14_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_10 : List (List Nat) := t14_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_10 : (t14_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_11 : List (List Nat) := t14_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_11 : (t14_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_12 : List (List Nat) := t14_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_12 : (t14_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_13 : List (List Nat) := t14_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_13 : (t14_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_14 : List (List Nat) := t14_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_14 : (t14_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_15 : List (List Nat) := t14_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_15 : (t14_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_16 : List (List Nat) := t14_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_16 : (t14_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_17 : List (List Nat) := t14_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_17 : (t14_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_18 : List (List Nat) := t14_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_18 : (t14_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t14_19 : List (List Nat) := t14_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14_19 : (t14_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root14_no : (!nopt 10 root14) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c14_0 ?_
  refine all_join_head c14_1 ?_
  refine all_join_head c14_2 ?_
  refine all_join_head c14_3 ?_
  refine all_join_head c14_4 ?_
  refine all_join_head c14_5 ?_
  refine all_join_head c14_6 ?_
  refine all_join_head c14_7 ?_
  refine all_join_head c14_8 ?_
  refine all_join_head c14_9 ?_
  refine all_join_head c14_10 ?_
  refine all_join_head c14_11 ?_
  refine all_join_head c14_12 ?_
  refine all_join_head c14_13 ?_
  refine all_join_head c14_14 ?_
  refine all_join_head c14_15 ?_
  refine all_join_head c14_16 ?_
  refine all_join_head c14_17 ?_
  refine all_join_head c14_18 ?_
  refine all_join_head c14_19 ?_
  decide +kernel
def root15 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t15_0 : List (List Nat) := kidsL 9 root15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_0 : (t15_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_1 : List (List Nat) := t15_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_1 : (t15_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_2 : List (List Nat) := t15_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_2 : (t15_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_3 : List (List Nat) := t15_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_3 : (t15_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_4 : List (List Nat) := t15_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_4 : (t15_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_5 : List (List Nat) := t15_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_5 : (t15_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_6 : List (List Nat) := t15_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_6 : (t15_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_7 : List (List Nat) := t15_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_7 : (t15_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_8 : List (List Nat) := t15_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_8 : (t15_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_9 : List (List Nat) := t15_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_9 : (t15_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_10 : List (List Nat) := t15_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_10 : (t15_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_11 : List (List Nat) := t15_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_11 : (t15_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_12 : List (List Nat) := t15_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_12 : (t15_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_13 : List (List Nat) := t15_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_13 : (t15_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_14 : List (List Nat) := t15_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_14 : (t15_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_15 : List (List Nat) := t15_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_15 : (t15_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_16 : List (List Nat) := t15_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_16 : (t15_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_17 : List (List Nat) := t15_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_17 : (t15_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t15_18 : List (List Nat) := t15_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15_18 : (t15_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root15_no : (!nopt 10 root15) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c15_0 ?_
  refine all_join_head c15_1 ?_
  refine all_join_head c15_2 ?_
  refine all_join_head c15_3 ?_
  refine all_join_head c15_4 ?_
  refine all_join_head c15_5 ?_
  refine all_join_head c15_6 ?_
  refine all_join_head c15_7 ?_
  refine all_join_head c15_8 ?_
  refine all_join_head c15_9 ?_
  refine all_join_head c15_10 ?_
  refine all_join_head c15_11 ?_
  refine all_join_head c15_12 ?_
  refine all_join_head c15_13 ?_
  refine all_join_head c15_14 ?_
  refine all_join_head c15_15 ?_
  refine all_join_head c15_16 ?_
  refine all_join_head c15_17 ?_
  refine all_join_head c15_18 ?_
  decide +kernel
def root16 : List ℕ := [0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t16_0 : List (List Nat) := kidsL 9 root16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_0 : (t16_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_1 : List (List Nat) := t16_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_1 : (t16_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_2 : List (List Nat) := t16_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_2 : (t16_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_3 : List (List Nat) := t16_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_3 : (t16_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_4 : List (List Nat) := t16_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_4 : (t16_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_5 : List (List Nat) := t16_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_5 : (t16_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_6 : List (List Nat) := t16_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_6 : (t16_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_7 : List (List Nat) := t16_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_7 : (t16_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_8 : List (List Nat) := t16_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_8 : (t16_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_9 : List (List Nat) := t16_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_9 : (t16_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_10 : List (List Nat) := t16_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_10 : (t16_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_11 : List (List Nat) := t16_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_11 : (t16_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_12 : List (List Nat) := t16_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_12 : (t16_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_13 : List (List Nat) := t16_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_13 : (t16_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_14 : List (List Nat) := t16_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_14 : (t16_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_15 : List (List Nat) := t16_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_15 : (t16_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t16_16 : List (List Nat) := t16_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16_16 : (t16_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root16_no : (!nopt 10 root16) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c16_0 ?_
  refine all_join_head c16_1 ?_
  refine all_join_head c16_2 ?_
  refine all_join_head c16_3 ?_
  refine all_join_head c16_4 ?_
  refine all_join_head c16_5 ?_
  refine all_join_head c16_6 ?_
  refine all_join_head c16_7 ?_
  refine all_join_head c16_8 ?_
  refine all_join_head c16_9 ?_
  refine all_join_head c16_10 ?_
  refine all_join_head c16_11 ?_
  refine all_join_head c16_12 ?_
  refine all_join_head c16_13 ?_
  refine all_join_head c16_14 ?_
  refine all_join_head c16_15 ?_
  refine all_join_head c16_16 ?_
  decide +kernel
def root17 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t17_0 : List (List Nat) := kidsL 9 root17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c17_0 : (t17_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t17_1 : List (List Nat) := t17_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c17_1 : (t17_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t17_2 : List (List Nat) := t17_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c17_2 : (t17_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t17_3 : List (List Nat) := t17_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c17_3 : (t17_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root17_no : (!nopt 10 root17) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c17_0 ?_
  refine all_join_head c17_1 ?_
  refine all_join_head c17_2 ?_
  refine all_join_head c17_3 ?_
  decide +kernel
def root18 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t18_0 : List (List Nat) := kidsL 9 root18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_0 : (t18_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_1 : List (List Nat) := t18_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_1 : (t18_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_2 : List (List Nat) := t18_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_2 : (t18_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_3 : List (List Nat) := t18_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_3 : (t18_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_4 : List (List Nat) := t18_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_4 : (t18_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_5 : List (List Nat) := t18_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_5 : (t18_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_6 : List (List Nat) := t18_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_6 : (t18_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_7 : List (List Nat) := t18_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_7 : (t18_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_8 : List (List Nat) := t18_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_8 : (t18_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_9 : List (List Nat) := t18_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_9 : (t18_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_10 : List (List Nat) := t18_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_10 : (t18_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_11 : List (List Nat) := t18_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_11 : (t18_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_12 : List (List Nat) := t18_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_12 : (t18_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_13 : List (List Nat) := t18_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_13 : (t18_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_14 : List (List Nat) := t18_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_14 : (t18_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_15 : List (List Nat) := t18_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_15 : (t18_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_16 : List (List Nat) := t18_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_16 : (t18_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_17 : List (List Nat) := t18_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_17 : (t18_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_18 : List (List Nat) := t18_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_18 : (t18_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_19 : List (List Nat) := t18_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_19 : (t18_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t18_20 : List (List Nat) := t18_19.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18_20 : (t18_20.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root18_no : (!nopt 10 root18) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c18_0 ?_
  refine all_join_head c18_1 ?_
  refine all_join_head c18_2 ?_
  refine all_join_head c18_3 ?_
  refine all_join_head c18_4 ?_
  refine all_join_head c18_5 ?_
  refine all_join_head c18_6 ?_
  refine all_join_head c18_7 ?_
  refine all_join_head c18_8 ?_
  refine all_join_head c18_9 ?_
  refine all_join_head c18_10 ?_
  refine all_join_head c18_11 ?_
  refine all_join_head c18_12 ?_
  refine all_join_head c18_13 ?_
  refine all_join_head c18_14 ?_
  refine all_join_head c18_15 ?_
  refine all_join_head c18_16 ?_
  refine all_join_head c18_17 ?_
  refine all_join_head c18_18 ?_
  refine all_join_head c18_19 ?_
  refine all_join_head c18_20 ?_
  decide +kernel
def root19 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t19_0 : List (List Nat) := kidsL 9 root19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_0 : (t19_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_1 : List (List Nat) := t19_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_1 : (t19_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_2 : List (List Nat) := t19_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_2 : (t19_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_3 : List (List Nat) := t19_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_3 : (t19_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_4 : List (List Nat) := t19_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_4 : (t19_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_5 : List (List Nat) := t19_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_5 : (t19_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_6 : List (List Nat) := t19_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_6 : (t19_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_7 : List (List Nat) := t19_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_7 : (t19_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_8 : List (List Nat) := t19_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_8 : (t19_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_9 : List (List Nat) := t19_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_9 : (t19_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_10 : List (List Nat) := t19_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_10 : (t19_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_11 : List (List Nat) := t19_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_11 : (t19_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_12 : List (List Nat) := t19_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_12 : (t19_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_13 : List (List Nat) := t19_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_13 : (t19_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_14 : List (List Nat) := t19_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_14 : (t19_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_15 : List (List Nat) := t19_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_15 : (t19_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_16 : List (List Nat) := t19_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_16 : (t19_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_17 : List (List Nat) := t19_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_17 : (t19_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t19_18 : List (List Nat) := t19_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19_18 : (t19_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root19_no : (!nopt 10 root19) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c19_0 ?_
  refine all_join_head c19_1 ?_
  refine all_join_head c19_2 ?_
  refine all_join_head c19_3 ?_
  refine all_join_head c19_4 ?_
  refine all_join_head c19_5 ?_
  refine all_join_head c19_6 ?_
  refine all_join_head c19_7 ?_
  refine all_join_head c19_8 ?_
  refine all_join_head c19_9 ?_
  refine all_join_head c19_10 ?_
  refine all_join_head c19_11 ?_
  refine all_join_head c19_12 ?_
  refine all_join_head c19_13 ?_
  refine all_join_head c19_14 ?_
  refine all_join_head c19_15 ?_
  refine all_join_head c19_16 ?_
  refine all_join_head c19_17 ?_
  refine all_join_head c19_18 ?_
  decide +kernel
def root20 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t20_0 : List (List Nat) := kidsL 9 root20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_0 : (t20_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_1 : List (List Nat) := t20_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_1 : (t20_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_2 : List (List Nat) := t20_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_2 : (t20_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_3 : List (List Nat) := t20_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_3 : (t20_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_4 : List (List Nat) := t20_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_4 : (t20_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_5 : List (List Nat) := t20_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_5 : (t20_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_6 : List (List Nat) := t20_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_6 : (t20_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_7 : List (List Nat) := t20_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_7 : (t20_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_8 : List (List Nat) := t20_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_8 : (t20_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_9 : List (List Nat) := t20_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_9 : (t20_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_10 : List (List Nat) := t20_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_10 : (t20_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_11 : List (List Nat) := t20_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_11 : (t20_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_12 : List (List Nat) := t20_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_12 : (t20_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_13 : List (List Nat) := t20_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_13 : (t20_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_14 : List (List Nat) := t20_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_14 : (t20_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_15 : List (List Nat) := t20_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_15 : (t20_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_16 : List (List Nat) := t20_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_16 : (t20_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_17 : List (List Nat) := t20_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_17 : (t20_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_18 : List (List Nat) := t20_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_18 : (t20_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t20_19 : List (List Nat) := t20_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20_19 : (t20_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root20_no : (!nopt 10 root20) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c20_0 ?_
  refine all_join_head c20_1 ?_
  refine all_join_head c20_2 ?_
  refine all_join_head c20_3 ?_
  refine all_join_head c20_4 ?_
  refine all_join_head c20_5 ?_
  refine all_join_head c20_6 ?_
  refine all_join_head c20_7 ?_
  refine all_join_head c20_8 ?_
  refine all_join_head c20_9 ?_
  refine all_join_head c20_10 ?_
  refine all_join_head c20_11 ?_
  refine all_join_head c20_12 ?_
  refine all_join_head c20_13 ?_
  refine all_join_head c20_14 ?_
  refine all_join_head c20_15 ?_
  refine all_join_head c20_16 ?_
  refine all_join_head c20_17 ?_
  refine all_join_head c20_18 ?_
  refine all_join_head c20_19 ?_
  decide +kernel
def root21 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t21_0 : List (List Nat) := kidsL 9 root21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_0 : (t21_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_1 : List (List Nat) := t21_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_1 : (t21_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_2 : List (List Nat) := t21_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_2 : (t21_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_3 : List (List Nat) := t21_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_3 : (t21_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_4 : List (List Nat) := t21_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_4 : (t21_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_5 : List (List Nat) := t21_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_5 : (t21_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_6 : List (List Nat) := t21_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_6 : (t21_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_7 : List (List Nat) := t21_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_7 : (t21_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_8 : List (List Nat) := t21_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_8 : (t21_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_9 : List (List Nat) := t21_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_9 : (t21_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_10 : List (List Nat) := t21_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_10 : (t21_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_11 : List (List Nat) := t21_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_11 : (t21_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_12 : List (List Nat) := t21_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_12 : (t21_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_13 : List (List Nat) := t21_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_13 : (t21_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_14 : List (List Nat) := t21_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_14 : (t21_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_15 : List (List Nat) := t21_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_15 : (t21_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_16 : List (List Nat) := t21_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_16 : (t21_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_17 : List (List Nat) := t21_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_17 : (t21_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_18 : List (List Nat) := t21_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_18 : (t21_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t21_19 : List (List Nat) := t21_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21_19 : (t21_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root21_no : (!nopt 10 root21) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c21_0 ?_
  refine all_join_head c21_1 ?_
  refine all_join_head c21_2 ?_
  refine all_join_head c21_3 ?_
  refine all_join_head c21_4 ?_
  refine all_join_head c21_5 ?_
  refine all_join_head c21_6 ?_
  refine all_join_head c21_7 ?_
  refine all_join_head c21_8 ?_
  refine all_join_head c21_9 ?_
  refine all_join_head c21_10 ?_
  refine all_join_head c21_11 ?_
  refine all_join_head c21_12 ?_
  refine all_join_head c21_13 ?_
  refine all_join_head c21_14 ?_
  refine all_join_head c21_15 ?_
  refine all_join_head c21_16 ?_
  refine all_join_head c21_17 ?_
  refine all_join_head c21_18 ?_
  refine all_join_head c21_19 ?_
  decide +kernel
def root22 : List ℕ := [0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t22_0 : List (List Nat) := kidsL 9 root22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_0 : (t22_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_1 : List (List Nat) := t22_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_1 : (t22_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_2 : List (List Nat) := t22_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_2 : (t22_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_3 : List (List Nat) := t22_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_3 : (t22_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_4 : List (List Nat) := t22_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_4 : (t22_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_5 : List (List Nat) := t22_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_5 : (t22_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_6 : List (List Nat) := t22_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_6 : (t22_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_7 : List (List Nat) := t22_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_7 : (t22_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_8 : List (List Nat) := t22_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_8 : (t22_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_9 : List (List Nat) := t22_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_9 : (t22_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_10 : List (List Nat) := t22_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_10 : (t22_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_11 : List (List Nat) := t22_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_11 : (t22_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_12 : List (List Nat) := t22_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_12 : (t22_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_13 : List (List Nat) := t22_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_13 : (t22_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_14 : List (List Nat) := t22_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_14 : (t22_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_15 : List (List Nat) := t22_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_15 : (t22_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_16 : List (List Nat) := t22_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_16 : (t22_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t22_17 : List (List Nat) := t22_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22_17 : (t22_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root22_no : (!nopt 10 root22) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c22_0 ?_
  refine all_join_head c22_1 ?_
  refine all_join_head c22_2 ?_
  refine all_join_head c22_3 ?_
  refine all_join_head c22_4 ?_
  refine all_join_head c22_5 ?_
  refine all_join_head c22_6 ?_
  refine all_join_head c22_7 ?_
  refine all_join_head c22_8 ?_
  refine all_join_head c22_9 ?_
  refine all_join_head c22_10 ?_
  refine all_join_head c22_11 ?_
  refine all_join_head c22_12 ?_
  refine all_join_head c22_13 ?_
  refine all_join_head c22_14 ?_
  refine all_join_head c22_15 ?_
  refine all_join_head c22_16 ?_
  refine all_join_head c22_17 ?_
  decide +kernel
def root23 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t23_0 : List (List Nat) := kidsL 9 root23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c23_0 : (t23_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t23_1 : List (List Nat) := t23_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c23_1 : (t23_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t23_2 : List (List Nat) := t23_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c23_2 : (t23_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t23_3 : List (List Nat) := t23_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c23_3 : (t23_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t23_4 : List (List Nat) := t23_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c23_4 : (t23_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root23_no : (!nopt 10 root23) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c23_0 ?_
  refine all_join_head c23_1 ?_
  refine all_join_head c23_2 ?_
  refine all_join_head c23_3 ?_
  refine all_join_head c23_4 ?_
  decide +kernel
def root24 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t24_0 : List (List Nat) := kidsL 9 root24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_0 : (t24_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_1 : List (List Nat) := t24_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_1 : (t24_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_2 : List (List Nat) := t24_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_2 : (t24_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_3 : List (List Nat) := t24_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_3 : (t24_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_4 : List (List Nat) := t24_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_4 : (t24_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_5 : List (List Nat) := t24_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_5 : (t24_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_6 : List (List Nat) := t24_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_6 : (t24_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_7 : List (List Nat) := t24_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_7 : (t24_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_8 : List (List Nat) := t24_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_8 : (t24_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_9 : List (List Nat) := t24_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_9 : (t24_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_10 : List (List Nat) := t24_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_10 : (t24_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_11 : List (List Nat) := t24_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_11 : (t24_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_12 : List (List Nat) := t24_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_12 : (t24_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_13 : List (List Nat) := t24_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_13 : (t24_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_14 : List (List Nat) := t24_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_14 : (t24_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_15 : List (List Nat) := t24_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_15 : (t24_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_16 : List (List Nat) := t24_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_16 : (t24_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_17 : List (List Nat) := t24_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_17 : (t24_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t24_18 : List (List Nat) := t24_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24_18 : (t24_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root24_no : (!nopt 10 root24) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c24_0 ?_
  refine all_join_head c24_1 ?_
  refine all_join_head c24_2 ?_
  refine all_join_head c24_3 ?_
  refine all_join_head c24_4 ?_
  refine all_join_head c24_5 ?_
  refine all_join_head c24_6 ?_
  refine all_join_head c24_7 ?_
  refine all_join_head c24_8 ?_
  refine all_join_head c24_9 ?_
  refine all_join_head c24_10 ?_
  refine all_join_head c24_11 ?_
  refine all_join_head c24_12 ?_
  refine all_join_head c24_13 ?_
  refine all_join_head c24_14 ?_
  refine all_join_head c24_15 ?_
  refine all_join_head c24_16 ?_
  refine all_join_head c24_17 ?_
  refine all_join_head c24_18 ?_
  decide +kernel
def root25 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t25_0 : List (List Nat) := kidsL 9 root25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_0 : (t25_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_1 : List (List Nat) := t25_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_1 : (t25_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_2 : List (List Nat) := t25_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_2 : (t25_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_3 : List (List Nat) := t25_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_3 : (t25_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_4 : List (List Nat) := t25_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_4 : (t25_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_5 : List (List Nat) := t25_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_5 : (t25_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_6 : List (List Nat) := t25_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_6 : (t25_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_7 : List (List Nat) := t25_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_7 : (t25_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_8 : List (List Nat) := t25_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_8 : (t25_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_9 : List (List Nat) := t25_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_9 : (t25_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_10 : List (List Nat) := t25_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_10 : (t25_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_11 : List (List Nat) := t25_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_11 : (t25_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_12 : List (List Nat) := t25_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_12 : (t25_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_13 : List (List Nat) := t25_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_13 : (t25_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_14 : List (List Nat) := t25_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_14 : (t25_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_15 : List (List Nat) := t25_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_15 : (t25_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_16 : List (List Nat) := t25_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_16 : (t25_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t25_17 : List (List Nat) := t25_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25_17 : (t25_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root25_no : (!nopt 10 root25) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c25_0 ?_
  refine all_join_head c25_1 ?_
  refine all_join_head c25_2 ?_
  refine all_join_head c25_3 ?_
  refine all_join_head c25_4 ?_
  refine all_join_head c25_5 ?_
  refine all_join_head c25_6 ?_
  refine all_join_head c25_7 ?_
  refine all_join_head c25_8 ?_
  refine all_join_head c25_9 ?_
  refine all_join_head c25_10 ?_
  refine all_join_head c25_11 ?_
  refine all_join_head c25_12 ?_
  refine all_join_head c25_13 ?_
  refine all_join_head c25_14 ?_
  refine all_join_head c25_15 ?_
  refine all_join_head c25_16 ?_
  refine all_join_head c25_17 ?_
  decide +kernel
def root26 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t26_0 : List (List Nat) := kidsL 9 root26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_0 : (t26_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_1 : List (List Nat) := t26_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_1 : (t26_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_2 : List (List Nat) := t26_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_2 : (t26_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_3 : List (List Nat) := t26_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_3 : (t26_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_4 : List (List Nat) := t26_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_4 : (t26_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_5 : List (List Nat) := t26_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_5 : (t26_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_6 : List (List Nat) := t26_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_6 : (t26_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_7 : List (List Nat) := t26_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_7 : (t26_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_8 : List (List Nat) := t26_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_8 : (t26_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_9 : List (List Nat) := t26_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_9 : (t26_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_10 : List (List Nat) := t26_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_10 : (t26_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_11 : List (List Nat) := t26_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_11 : (t26_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_12 : List (List Nat) := t26_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_12 : (t26_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_13 : List (List Nat) := t26_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_13 : (t26_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_14 : List (List Nat) := t26_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_14 : (t26_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_15 : List (List Nat) := t26_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_15 : (t26_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_16 : List (List Nat) := t26_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_16 : (t26_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t26_17 : List (List Nat) := t26_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26_17 : (t26_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root26_no : (!nopt 10 root26) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c26_0 ?_
  refine all_join_head c26_1 ?_
  refine all_join_head c26_2 ?_
  refine all_join_head c26_3 ?_
  refine all_join_head c26_4 ?_
  refine all_join_head c26_5 ?_
  refine all_join_head c26_6 ?_
  refine all_join_head c26_7 ?_
  refine all_join_head c26_8 ?_
  refine all_join_head c26_9 ?_
  refine all_join_head c26_10 ?_
  refine all_join_head c26_11 ?_
  refine all_join_head c26_12 ?_
  refine all_join_head c26_13 ?_
  refine all_join_head c26_14 ?_
  refine all_join_head c26_15 ?_
  refine all_join_head c26_16 ?_
  refine all_join_head c26_17 ?_
  decide +kernel
def root27 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t27_0 : List (List Nat) := kidsL 9 root27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_0 : (t27_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_1 : List (List Nat) := t27_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_1 : (t27_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_2 : List (List Nat) := t27_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_2 : (t27_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_3 : List (List Nat) := t27_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_3 : (t27_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_4 : List (List Nat) := t27_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_4 : (t27_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_5 : List (List Nat) := t27_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_5 : (t27_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_6 : List (List Nat) := t27_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_6 : (t27_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_7 : List (List Nat) := t27_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_7 : (t27_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_8 : List (List Nat) := t27_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_8 : (t27_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_9 : List (List Nat) := t27_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_9 : (t27_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_10 : List (List Nat) := t27_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_10 : (t27_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_11 : List (List Nat) := t27_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_11 : (t27_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_12 : List (List Nat) := t27_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_12 : (t27_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_13 : List (List Nat) := t27_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_13 : (t27_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_14 : List (List Nat) := t27_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_14 : (t27_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_15 : List (List Nat) := t27_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_15 : (t27_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_16 : List (List Nat) := t27_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_16 : (t27_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t27_17 : List (List Nat) := t27_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27_17 : (t27_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root27_no : (!nopt 10 root27) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c27_0 ?_
  refine all_join_head c27_1 ?_
  refine all_join_head c27_2 ?_
  refine all_join_head c27_3 ?_
  refine all_join_head c27_4 ?_
  refine all_join_head c27_5 ?_
  refine all_join_head c27_6 ?_
  refine all_join_head c27_7 ?_
  refine all_join_head c27_8 ?_
  refine all_join_head c27_9 ?_
  refine all_join_head c27_10 ?_
  refine all_join_head c27_11 ?_
  refine all_join_head c27_12 ?_
  refine all_join_head c27_13 ?_
  refine all_join_head c27_14 ?_
  refine all_join_head c27_15 ?_
  refine all_join_head c27_16 ?_
  refine all_join_head c27_17 ?_
  decide +kernel
def root28 : List ℕ := [0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t28_0 : List (List Nat) := kidsL 9 root28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_0 : (t28_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_1 : List (List Nat) := t28_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_1 : (t28_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_2 : List (List Nat) := t28_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_2 : (t28_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_3 : List (List Nat) := t28_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_3 : (t28_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_4 : List (List Nat) := t28_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_4 : (t28_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_5 : List (List Nat) := t28_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_5 : (t28_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_6 : List (List Nat) := t28_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_6 : (t28_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_7 : List (List Nat) := t28_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_7 : (t28_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_8 : List (List Nat) := t28_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_8 : (t28_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_9 : List (List Nat) := t28_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_9 : (t28_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_10 : List (List Nat) := t28_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_10 : (t28_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_11 : List (List Nat) := t28_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_11 : (t28_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_12 : List (List Nat) := t28_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_12 : (t28_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_13 : List (List Nat) := t28_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_13 : (t28_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_14 : List (List Nat) := t28_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_14 : (t28_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_15 : List (List Nat) := t28_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_15 : (t28_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t28_16 : List (List Nat) := t28_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28_16 : (t28_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root28_no : (!nopt 10 root28) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c28_0 ?_
  refine all_join_head c28_1 ?_
  refine all_join_head c28_2 ?_
  refine all_join_head c28_3 ?_
  refine all_join_head c28_4 ?_
  refine all_join_head c28_5 ?_
  refine all_join_head c28_6 ?_
  refine all_join_head c28_7 ?_
  refine all_join_head c28_8 ?_
  refine all_join_head c28_9 ?_
  refine all_join_head c28_10 ?_
  refine all_join_head c28_11 ?_
  refine all_join_head c28_12 ?_
  refine all_join_head c28_13 ?_
  refine all_join_head c28_14 ?_
  refine all_join_head c28_15 ?_
  refine all_join_head c28_16 ?_
  decide +kernel
def root29 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t29_0 : List (List Nat) := kidsL 9 root29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29_0 : (t29_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t29_1 : List (List Nat) := t29_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29_1 : (t29_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t29_2 : List (List Nat) := t29_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29_2 : (t29_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t29_3 : List (List Nat) := t29_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29_3 : (t29_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root29_no : (!nopt 10 root29) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c29_0 ?_
  refine all_join_head c29_1 ?_
  refine all_join_head c29_2 ?_
  refine all_join_head c29_3 ?_
  decide +kernel
def root30 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t30_0 : List (List Nat) := kidsL 9 root30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_0 : (t30_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_1 : List (List Nat) := t30_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_1 : (t30_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_2 : List (List Nat) := t30_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_2 : (t30_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_3 : List (List Nat) := t30_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_3 : (t30_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_4 : List (List Nat) := t30_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_4 : (t30_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_5 : List (List Nat) := t30_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_5 : (t30_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_6 : List (List Nat) := t30_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_6 : (t30_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_7 : List (List Nat) := t30_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_7 : (t30_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_8 : List (List Nat) := t30_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_8 : (t30_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_9 : List (List Nat) := t30_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_9 : (t30_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_10 : List (List Nat) := t30_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_10 : (t30_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_11 : List (List Nat) := t30_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_11 : (t30_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_12 : List (List Nat) := t30_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_12 : (t30_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_13 : List (List Nat) := t30_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_13 : (t30_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_14 : List (List Nat) := t30_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_14 : (t30_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_15 : List (List Nat) := t30_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_15 : (t30_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_16 : List (List Nat) := t30_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_16 : (t30_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_17 : List (List Nat) := t30_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_17 : (t30_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_18 : List (List Nat) := t30_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_18 : (t30_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_19 : List (List Nat) := t30_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_19 : (t30_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_20 : List (List Nat) := t30_19.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_20 : (t30_20.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_21 : List (List Nat) := t30_20.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_21 : (t30_21.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_22 : List (List Nat) := t30_21.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_22 : (t30_22.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_23 : List (List Nat) := t30_22.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_23 : (t30_23.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_24 : List (List Nat) := t30_23.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_24 : (t30_24.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t30_25 : List (List Nat) := t30_24.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30_25 : (t30_25.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root30_no : (!nopt 10 root30) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c30_0 ?_
  refine all_join_head c30_1 ?_
  refine all_join_head c30_2 ?_
  refine all_join_head c30_3 ?_
  refine all_join_head c30_4 ?_
  refine all_join_head c30_5 ?_
  refine all_join_head c30_6 ?_
  refine all_join_head c30_7 ?_
  refine all_join_head c30_8 ?_
  refine all_join_head c30_9 ?_
  refine all_join_head c30_10 ?_
  refine all_join_head c30_11 ?_
  refine all_join_head c30_12 ?_
  refine all_join_head c30_13 ?_
  refine all_join_head c30_14 ?_
  refine all_join_head c30_15 ?_
  refine all_join_head c30_16 ?_
  refine all_join_head c30_17 ?_
  refine all_join_head c30_18 ?_
  refine all_join_head c30_19 ?_
  refine all_join_head c30_20 ?_
  refine all_join_head c30_21 ?_
  refine all_join_head c30_22 ?_
  refine all_join_head c30_23 ?_
  refine all_join_head c30_24 ?_
  refine all_join_head c30_25 ?_
  decide +kernel
def root31 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t31_0 : List (List Nat) := kidsL 9 root31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c31_0 : (t31_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t31_1 : List (List Nat) := t31_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c31_1 : (t31_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t31_2 : List (List Nat) := t31_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c31_2 : (t31_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root31_no : (!nopt 10 root31) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c31_0 ?_
  refine all_join_head c31_1 ?_
  refine all_join_head c31_2 ?_
  decide +kernel
def root32 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t32_0 : List (List Nat) := kidsL 9 root32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32_0 : (t32_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t32_1 : List (List Nat) := t32_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32_1 : (t32_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t32_2 : List (List Nat) := t32_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32_2 : (t32_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t32_3 : List (List Nat) := t32_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32_3 : (t32_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t32_4 : List (List Nat) := t32_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32_4 : (t32_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root32_no : (!nopt 10 root32) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c32_0 ?_
  refine all_join_head c32_1 ?_
  refine all_join_head c32_2 ?_
  refine all_join_head c32_3 ?_
  refine all_join_head c32_4 ?_
  decide +kernel
def root33 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t33_0 : List (List Nat) := kidsL 9 root33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c33_0 : (t33_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t33_1 : List (List Nat) := t33_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c33_1 : (t33_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t33_2 : List (List Nat) := t33_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c33_2 : (t33_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t33_3 : List (List Nat) := t33_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c33_3 : (t33_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t33_4 : List (List Nat) := t33_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c33_4 : (t33_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root33_no : (!nopt 10 root33) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c33_0 ?_
  refine all_join_head c33_1 ?_
  refine all_join_head c33_2 ?_
  refine all_join_head c33_3 ?_
  refine all_join_head c33_4 ?_
  decide +kernel
def root34 : List ℕ := [0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t34_0 : List (List Nat) := kidsL 9 root34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34_0 : (t34_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t34_1 : List (List Nat) := t34_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34_1 : (t34_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t34_2 : List (List Nat) := t34_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34_2 : (t34_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t34_3 : List (List Nat) := t34_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34_3 : (t34_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t34_4 : List (List Nat) := t34_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34_4 : (t34_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t34_5 : List (List Nat) := t34_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34_5 : (t34_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root34_no : (!nopt 10 root34) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c34_0 ?_
  refine all_join_head c34_1 ?_
  refine all_join_head c34_2 ?_
  refine all_join_head c34_3 ?_
  refine all_join_head c34_4 ?_
  refine all_join_head c34_5 ?_
  decide +kernel
def root35 : List ℕ := [0xf00f00f00f00f00f00f00f00f00f00f00f00f000000000000000000000000000000000000fff,0x30030030030030030030030030030030030030000000000000000000000000000fffffffff000,0xc00c00c00c00c00c00c00c00c00c00c00c00c0000000000000000000fffffffff000000000000,0x700700700700700700700700700700700700700000000000000ffffff000000000000000000000,0x800800800800800800800800800800800800800ffffffffffff000000000000000000000000000,0x100100100100100100100100100100100100100000000000fff000000000000fff000000ffffff,0x201201201201201201201201201201201201201000000fff000000000000fff000000fff000000,0x42042042042042042042042042042042042042000fff000000000fff000000000fff000000000,0x14014014014014014014014014014014014014fff000000000fff000fff000000000000000000,0xca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8ca8000000000000000000000000000000000000000]
def t35_0 : List (List Nat) := kidsL 9 root35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_0 : (t35_0.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_1 : List (List Nat) := t35_0.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_1 : (t35_1.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_2 : List (List Nat) := t35_1.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_2 : (t35_2.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_3 : List (List Nat) := t35_2.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_3 : (t35_3.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_4 : List (List Nat) := t35_3.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_4 : (t35_4.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_5 : List (List Nat) := t35_4.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_5 : (t35_5.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_6 : List (List Nat) := t35_5.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_6 : (t35_6.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_7 : List (List Nat) := t35_6.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_7 : (t35_7.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_8 : List (List Nat) := t35_7.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_8 : (t35_8.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_9 : List (List Nat) := t35_8.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_9 : (t35_9.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_10 : List (List Nat) := t35_9.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_10 : (t35_10.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_11 : List (List Nat) := t35_10.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_11 : (t35_11.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_12 : List (List Nat) := t35_11.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_12 : (t35_12.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_13 : List (List Nat) := t35_12.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_13 : (t35_13.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_14 : List (List Nat) := t35_13.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_14 : (t35_14.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_15 : List (List Nat) := t35_14.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_15 : (t35_15.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_16 : List (List Nat) := t35_15.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_16 : (t35_16.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_17 : List (List Nat) := t35_16.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_17 : (t35_17.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_18 : List (List Nat) := t35_17.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_18 : (t35_18.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_19 : List (List Nat) := t35_18.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_19 : (t35_19.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_20 : List (List Nat) := t35_19.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_20 : (t35_20.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_21 : List (List Nat) := t35_20.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_21 : (t35_21.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
def t35_22 : List (List Nat) := t35_21.drop 3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35_22 : (t35_22.take 3).all (fun w => !nopt 9 w) = true := by decide +kernel
lemma root35_no : (!nopt 10 root35) = true := by
  apply no_of_kids (k := 8) (by decide +kernel)
  refine all_join_head c35_0 ?_
  refine all_join_head c35_1 ?_
  refine all_join_head c35_2 ?_
  refine all_join_head c35_3 ?_
  refine all_join_head c35_4 ?_
  refine all_join_head c35_5 ?_
  refine all_join_head c35_6 ?_
  refine all_join_head c35_7 ?_
  refine all_join_head c35_8 ?_
  refine all_join_head c35_9 ?_
  refine all_join_head c35_10 ?_
  refine all_join_head c35_11 ?_
  refine all_join_head c35_12 ?_
  refine all_join_head c35_13 ?_
  refine all_join_head c35_14 ?_
  refine all_join_head c35_15 ?_
  refine all_join_head c35_16 ?_
  refine all_join_head c35_17 ?_
  refine all_join_head c35_18 ?_
  refine all_join_head c35_19 ?_
  refine all_join_head c35_20 ?_
  refine all_join_head c35_21 ?_
  refine all_join_head c35_22 ?_
  decide +kernel
set_option maxRecDepth 100000 in
lemma root_list : ROOTS = [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12,root13,root14,root15,root16,root17,root18,root19,root20,root21,root22,root23,root24,root25,root26,root27,root28,root29,root30,root31,root32,root33,root34,root35] := by decide +kernel
set_option maxRecDepth 100000 in
lemma roots_ok : ROOTS.all (fun l => !nopt 10 l) = true := by
  rw [root_list]
  simp only [List.all_cons, List.all_nil, root0_no, root1_no, root2_no, root3_no, root4_no, root5_no, root6_no, root7_no, root8_no, root9_no, root10_no, root11_no, root12_no, root13_no, root14_no, root15_no, root16_no, root17_no, root18_no, root19_no, root20_no, root21_no, root22_no, root23_no, root24_no, root25_no, root26_no, root27_no, root28_no, root29_no, root30_no, root31_no, root32_no, root33_no, root34_no, root35_no, Bool.and_self]
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → ¬ live bopP uopP M60 10 l.toFinset := by
  intro l hl hnd hlive; have h1 := nopt_complete 10 l hnd hlive
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (16133345 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_123902__k11.Lower

namespace PEqualNP.Outside.V_meta_123902__k11


theorem lowerProof : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.V_meta_123902__k11.Lower.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.V_meta_123902__k11.Lower.NT]⟩) hs hrep

end PEqualNP.Outside.V_meta_123902__k11


namespace PEqualNP.Outside.V_meta_123902__k11.Upper

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.and, [1, 8]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [3, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.or, [11, 16]⟩,
    ⟨.or, [10, 17]⟩,
    ⟨.or, [9, 18]⟩,
    ⟨.not, [19]⟩], 20⟩

def good (g : Gate) : Bool :=
  (match g.op with
    | .and | .or | .not => true
    | _ => false) && decide (g.inputs.length ≤ 2)

theorem arity : FanInTwo witness := by
  have checked : witness.gates.all good = true := by decide +kernel
  intro g hg
  have h := List.all_eq_true.mp checked g hg
  obtain ⟨op, ins⟩ := g
  cases op <;> simp_all [good, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem earlier : NestedCover.ReadsBack 10 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 10 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

end PEqualNP.Outside.V_meta_123902__k11.Upper

namespace PEqualNP.Outside.V_meta_123902__k11


open PEqualNP.Outside.V_meta_123902__k11.Upper in
theorem upperProof : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_123902__k11

open PEqualNP.Outside.V_meta_123902__k11 in
theorem PEqualNP.Outside.V_meta_123902__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16133345 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  refine ⟨upperProof, ?_⟩
  intro C hfan hback hrep
  by_contra hs
  have small : C.size ≤ 10 := by omega
  exact lowerProof ⟨C, hfan, hback, small, hrep⟩
