import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123940__k11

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

def P : ℕ := 0x1f
def M60 : ℕ := 0x7fffffff
def P60 : ℕ := 0x80000000
def M2 : ℕ := 0x3fffffffffffffff
def NGOAL : ℕ := 0x3fffffff80000000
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
  Nat.land (Nat.land x M60) (Nat.xor M60 (Nat.shiftRight x P))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 x) (Nat.land (Nat.shiftRight x P) M60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.land (Nat.xor x (Nat.shiftRight x P)) M60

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
  simp only [nsep0,land_eq,xor_eq,shr_eq,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight,testBit_M60]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  simp only [nsepA,land_eq,xor_eq,shr_eq,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight,testBit_M60]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  simp only [nsep1,land_eq,xor_eq,shr_eq,Nat.testBit_land,Nat.testBit_xor,Nat.testBit_shiftRight,testBit_M60]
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

def stageOK (k : Nat) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (k + 1)) l) M60 &&
    (if NT && Nat.beq l.length k then disjPair l else true)
theorem noFit (W : List (List Bool)) (A : List ℕ) (k : ℕ)
    (hlength : W.length = 2 * P) (hw : ∀ w ∈ W, w.length = 10)
    (hnd : A.Nodup) (hc : (List.range 10).all (fun i =>
      let x := beh W i
      Nat.beq x 0 || Nat.beq x M2 || A.contains x) = true)
    (cert : (A.sublists.filter (stageOK k)).all (fun l => !nopt k l) = true)
    (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ k)
    (hfin : beh (stepAll C.gates W) C.output = M60) : False := by
  have hinv : ∀ i, inAvail A.toFinset (beh W i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hc i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hw (Nat.le_of_not_lt h))
  have hb := build_mono (to_buildP C.gates hF 10 W A.toFinset hw hlength hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := A.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ A.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hnd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 k l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ k + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : stageOK k l = true := by
    unfold stageOK
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (k + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ A.sublists.filter (stageOK k) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have ht := List.all_eq_true.mp cert l hl_root
  have hn := nopt_complete k l hl_nd hlive'
  rw [hn] at ht
  exact Bool.noConfusion ht

end CircP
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

namespace Elimination

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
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
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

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
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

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

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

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
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Sample := List (List Bool × Bool)
def Fits (C : Circuit) (xs : Sample) := ∀ x ∈ xs, C.eval x.1 = x.2
def stats (n a : Nat) : List Stat :=
  List.ofFn fun i : Fin n => if i.val = a then Sum.inl false else Sum.inr i.val

theorem init_same {n a : Nat} {w : List Bool} (len : w.length = n) (hv : w.getD a false = false) :
    Inv n w w (stats n a, []) := by
  refine ⟨by simp [stats,len], ?_⟩
  intro i
  by_cases hi : i < n
  · by_cases ha : i = a
    · subst i; simp [stats, hi, statValid, statVal]
      exact hv
    · simp [stats, hi, ha, statValid, statVal, wiresFrom]
  · have h : n ≤ i := by omega
    have hs : (stats n a).length ≤ i := by simpa [stats] using h
    have hw : w.length ≤ i := by omega
    simp only [List.length_nil, Nat.add_zero]
    rw [List.getD_eq_default _ _ hs, List.getD_eq_default _ _ hw]
    exact ⟨trivial, rfl⟩

theorem eval_norm (C : Circuit) (w : List Bool) :
    (wiresFrom (C.gates.map normGate) w).getD C.output false = C.eval w := by
  rw [wiresFrom_norm]; rfl

theorem eliminate {C : Circuit} {n a : Nat} {xs : Sample} (hF : FanInTwo C) (ha : a < n)
    (hread : ∃ g ∈ C.gates.map normGate, a ∈ g.inputs)
    (hfit : Fits C xs) (hw : ∀ x ∈ xs, x.1.length = n ∧ x.1.getD a false = false)
    (hnc : ∃ u ∈ xs, ∃ v ∈ xs, u.2 ≠ v.2) :
    ∃ E : Circuit, FanInTwo E ∧ E.size + 1 ≤ C.size ∧ Fits E xs := by
  let gs := C.gates.map normGate
  have hg : ∀ g ∈ gs, NOk g := by
    intro g hm
    obtain ⟨g0, h0, rfl⟩ := List.mem_map.mp hm
    exact normGate_nok _ (hF _ h0)
  let acc := elim n gs (stats n a, [])
  have hinv : ∀ u ∈ xs, Inv n u.1 (wiresFrom gs u.1) acc := by
    intro u hu
    exact inv_elim n _ (hw _ hu).1 gs _ _ (fun g h => (hg g h).1) (init_same (hw _ hu).1 (hw _ hu).2)
  have hval : ∀ u ∈ xs, statVal (wiresFrom acc.2 u.1) (acc.1.getD C.output (Sum.inl false)) = u.2 := by
    intro u hu
    rw [((hinv u hu).2 C.output).2, eval_norm, hfit u hu]
  cases he : acc.1.getD C.output (Sum.inl false) with
  | inl b =>
    obtain ⟨u,hu,v,hv,hne⟩ := hnc
    exact False.elim (hne (by rw [← hval u hu, ← hval v hv, he]; rfl))
  | inr idx =>
    refine ⟨⟨acc.2, idx⟩, elim_ok n gs _ (by simp), ?_, ?_⟩
    · have hs := elim_len_lt n a gs (stats n a, []) hg (by simpa [stats] using ha)
        ⟨false, by simp [stats, ha]⟩ hread
      simpa [Circuit.size, acc, gs] using hs
    · intro u hu
      have h := hval u hu
      rw [he] at h
      exact h

theorem skipped (gs : List Gate) (a b : Nat)
    (hg : ∀ g ∈ gs, a ∉ g.inputs ∧ b ∉ g.inputs) :
    ∀ (w z : List Bool), w.length = z.length →
      (∀ i, i ≠ a → i ≠ b → w.getD i false = z.getD i false) →
      ∀ i, i ≠ a → i ≠ b → (wiresFrom gs w).getD i false = (wiresFrom gs z).getD i false := by
  induction gs with
  | nil => intro w z _ hw; exact hw
  | cons g gs ih =>
    intro w z hl hw
    have hinputs : g.inputs.map (fun i => w.getD i false) = g.inputs.map (fun i => z.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact hw i (fun e => (hg g List.mem_cons_self).1 (e ▸ hi)) (fun e => (hg g List.mem_cons_self).2 (e ▸ hi))
    apply ih (fun g' h => hg g' (List.mem_cons_of_mem _ h)) _ _ (by simp [hl])
    intro i hi hj
    by_cases he : i = w.length
    · subst i; rw [getD_snoc_eq, hl, getD_snoc_eq, hinputs]
    · rw [getD_snoc_ne _ _ _ _ he, getD_snoc_ne _ _ _ _ (by omega)]
      exact hw i hi hj

end Elimination

open Elimination

def testPts : List (Fin 4 × Fin 4) := [(0,0),(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(1,0),(1,0),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,3),(2,3),(2,3),(2,3),(2,3),(3,1),(3,1),(3,1),(3,3),(3,3),(3,3),(3,3),(0,2),(0,3),(2,2),(3,0),(0,2),(0,3),(2,1),(1,3),(3,0),(1,3),(2,1),(0,2),(1,3),(2,2),(3,2),(2,1),(2,2),(3,0),(3,2),(0,3),(1,3),(2,1),(2,2),(3,0),(2,1),(3,0),(3,2),(0,3),(1,3),(3,0),(3,2)]
def rawYY : List ℕ := [0x40404198000007f,0x808094000007f80,0xb0d22200ff8000,0x334320847f000000,0x114100840007818f,0x90422007000670,0x2222b40a80007800,0xc0c095178f80000]
def rawYN : List ℕ := [0x40404198000007f,0x808094000007f80,0xb0d22200ff8000,0x334320847f000000,0x90422007000670,0x2222b40a80007800,0xc0c095178f80000]
def rawNY : List ℕ := [0x40404198000007f,0x808094000007f80,0x334320847f000000,0x114100840007818f,0x90422007000670,0x2222b40a80007800,0xc0c095178f80000]
def rawNN : List ℕ := [0x40404198000007f,0x808094000007f80,0x334320847f000000,0x90422007000670,0x2222b40a80007800,0xc0c095178f80000]
def rowMap (r : Fin 3) (i : Fin 4) : Fin 5 :=
  if i.val = 2 then (if r.val = 0 then 3 else 2) else if i.val = 3 then 4 else ⟨i.val, by omega⟩
def colMap (c : Fin 3) (j : Fin 4) : Fin 5 :=
  if j.val = 0 then (if c.val = 0 then 1 else 0) else ⟨j.val+1,by omega⟩
def rawCell (i j : Fin 5) : List Bool := PEqualNP.Represents.oneEach i j
def tag5 (i j : Fin 5) : Bool := (21614055 : Nat).testBit (5*i.val+j.val)
def tagR (i : Fin 4) (j : Fin 5) : Bool := tag5 (rowMap 0 i) j
def tag4 (p : Fin 4 × Fin 4) : Bool := (43379 : Nat).testBit (4*p.1.val+p.2.val)
def clearTwo (a b : Nat) (w : List Bool) : List Bool :=
  List.ofFn fun i : Fin 10 => if i.val = a || i.val = b then false else w.getD i.val false
def rowCell (r : Fin 3) (i : Fin 4) (j : Fin 5) : List Bool :=
  let w := rawCell (rowMap r i) j
  if r.val = 2 then clearTwo 2 3 w else w
def gridCell (r c : Fin 3) (p : Fin 4 × Fin 4) : List Bool :=
  let w := rowCell r p.1 (colMap c p.2)
  if c.val = 2 then clearTwo 5 6 w else w
def allRows (r : Fin 3) (C : Circuit) := ∀ i j, C.eval (rowCell r i j) = tagR i j
def allGrid (r c : Fin 3) (C : Circuit) := ∀ p, C.eval (gridCell r c p) = tag4 p
def rowCost (r : Fin 3) : Nat := if r.val = 2 then 0 else 1
def bound (r c : Fin 3) : Nat := if r.val = 2 then (if c.val = 2 then 10 else 9) else (if c.val = 2 then 9 else 8)
def givenRaw (r c : Fin 3) : List Nat :=
  if r.val = 2 then (if c.val = 2 then rawNN else rawNY) else (if c.val = 2 then rawYN else rawYY)
def stageData (r c : Fin 3) : List (List Bool) := testPts.map (gridCell r c)

set_option maxRecDepth 100000 in
lemma stageLen : ∀ r c, (stageData r c).length = 2 * P := by decide +kernel
set_option maxRecDepth 100000 in
lemma stageSize : ∀ r c, ∀ w ∈ stageData r c, w.length = 10 := by decide +kernel
lemma stageUnique : ∀ r c, (givenRaw r c).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
lemma stageInputs : ∀ r c, (List.range 10).all (fun i =>
    let y := beh (stageData r c) i
    Nat.beq y 0 || Nat.beq y M2 || (givenRaw r c).contains y) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stageLabel : enc (testPts.map tag4) = M60 := by decide +kernel

theorem applyStageCert (r c : Fin 3) (C : Circuit) (hf : FanInTwo C) (hs : C.size ≤ bound r c)
    (rep : allGrid r c C)
    (cert : ((givenRaw r c).sublists.filter (stageOK (bound r c))).all (fun l => !nopt (bound r c) l) = true) : False := by
  apply noFit (stageData r c) (givenRaw r c) (bound r c) (stageLen r c) (stageSize r c) (stageUnique r c)
    (stageInputs r c) cert C (fun g hg => ⟨(hf g hg).1, (hf g hg).2, by simp [NT]⟩) hs
  rw [← stageLabel, beh, stepAll_eq]
  unfold stageData
  rw [List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact rep p
abbrev Provides (C : Circuit) := PEqualNP.Represents.Represents (fun i j : Fin 5 => tag5 i j) C
def ReadsWire (C : Circuit) (a : ℕ) := ∃ g ∈ C.gates.map normGate, a ∈ g.inputs

lemma notOutput {C : Circuit} {w : List Bool} {a : ℕ} (ha : a < w.length)
    (hbit : w.getD a false = false) (hy : C.eval w = true) : C.output ≠ a := by
  intro he
  have hh := eval_norm C w
  rw [he,getD_wiresFrom _ _ _ ha,hbit,hy] at hh
  contradiction

lemma clearing (C : Circuit) (w : List Bool) (a b : ℕ) (ha : ¬ ReadsWire C a) (hb : ¬ ReadsWire C b)
    (oa : C.output ≠ a) (ob : C.output ≠ b) (hw : w.length = 10) :
    C.eval (clearTwo a b w) = C.eval w := by
  have hg : ∀ g ∈ C.gates.map normGate, a ∉ g.inputs ∧ b ∉ g.inputs :=
    fun g hm => ⟨fun h => ha ⟨g,hm,h⟩,fun h => hb ⟨g,hm,h⟩⟩
  have hl : (clearTwo a b w).length = 10 := by simp [clearTwo]
  have hi : ∀ t, t ≠ a → t ≠ b → (clearTwo a b w).getD t false = w.getD t false := by
    intro t ht hu
    by_cases small : t < 10
    · rw [List.getD_eq_getElem (l := clearTwo a b w) (d := false) (by omega)]
      unfold clearTwo
      rw [List.getElem_ofFn]
      simp [ht,hu]
    · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]
  have hh := skipped _ a b hg _ _ (hl.trans hw.symm) hi C.output oa ob
  simpa only [eval_norm] using hh

def rowCases (r : Fin 3) : Sample :=
  ((List.finRange 4).product (List.finRange 5)).map fun p => (rowCell r p.1 p.2,tagR p.1 p.2)
def gridCases (r c : Fin 3) : Sample :=
  ((List.finRange 4).product (List.finRange 4)).map fun p => (gridCell r c p,tag4 p)

lemma rowsIff (r : Fin 3) (C : Circuit) : Fits C (rowCases r) ↔ allRows r C := by
  constructor
  · intro h i j
    exact h _ (List.mem_map.mpr ⟨(i,j),by simp,rfl⟩)
  · intro h t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact h p.1 p.2

lemma gridIff (r c : Fin 3) (C : Circuit) : Fits C (gridCases r c) ↔ allGrid r c C := by
  constructor
  · intro h ⟨i,j⟩
    exact h _ (List.mem_map.mpr ⟨(i,j),by simp,rfl⟩)
  · intro h t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact h p

def phase (t : Fin 2) : Fin 3 := ⟨t.val,by omega⟩

lemma restrictRow {C : Circuit} (hF : FanInTwo C) (hC : Provides C) (t : Fin 2) (hr : ReadsWire C (2+t.val)) :
    ∃ E : Circuit, FanInTwo E ∧ E.size+1 ≤ C.size ∧ allRows (phase t) E := by
  have eqs : ∀ k : Fin 2, ∀ i j, rowCell (phase k) i j = rawCell (rowMap (phase k) i) j ∧ tag5 (rowMap (phase k) i) j = tagR i j := by decide
  have fit : allRows (phase t) C := by
    intro i j
    rw [(eqs t i j).1, ←(eqs t i j).2]
    exact hC _ _
  have fixed : ∀ k : Fin 2, ∀ x ∈ rowCases (phase k), x.1.length=10 ∧ x.1.getD (2+k.val) false=false := by decide +kernel
  have diff : ∀ k : Fin 2, ∃ u ∈ rowCases (phase k), ∃ v ∈ rowCases (phase k), u.2 ≠ v.2 := by decide +kernel
  obtain ⟨E,he,hs,h⟩ := eliminate (n:=10) hF (by omega) hr ((rowsIff _ _).mpr fit) (fixed t) (diff t)
  exact ⟨E,he,hs,(rowsIff _ _).mp h⟩

lemma rowsFirst (C : Circuit) (hF : FanInTwo C) (hC : Provides C) :
    ∃ (r : Fin 3) (E : Circuit), FanInTwo E ∧ E.size + rowCost r ≤ C.size ∧ allRows r E := by
  by_cases h2 : ReadsWire C 2
  · obtain ⟨E,hf,hs,hw⟩ := restrictRow hF hC 0 h2
    exact ⟨phase 0,E,hf,hs,hw⟩
  by_cases h3 : ReadsWire C 3
  · obtain ⟨E,hf,hs,hw⟩ := restrictRow hF hC 1 h3
    exact ⟨phase 1,E,hf,hs,hw⟩
  have yes : C.eval (rawCell 0 0) = true := hC 0 0
  have o2 : C.output ≠ 2 := notOutput (w:=rawCell 0 0) (by decide) (by decide) yes
  have o3 : C.output ≠ 3 := notOutput (w:=rawCell 0 0) (by decide) (by decide) yes
  refine ⟨2,C,hF,by exact Nat.le_refl _,?_⟩
  intro i j
  have hlen : ∀ i j, (rawCell (rowMap 2 i) j).length = 10 := by decide
  have htag : ∀ i j, tag5 (rowMap 2 i) j = tagR i j := by decide
  exact (clearing C _ 2 3 h2 h3 o2 o3 (hlen i j)).trans ((hC _ _).trans (htag i j))

lemma restrictCol {C : Circuit} (hF : FanInTwo C) (r : Fin 3) (hC : allRows r C) (t : Fin 2) (hr : ReadsWire C (5+t.val)) :
    ∃ E : Circuit, FanInTwo E ∧ E.size+1 ≤ C.size ∧ allGrid r (phase t) E := by
  have eqs : ∀ r' (k : Fin 2) p, gridCell r' (phase k) p = rowCell r' p.1 (colMap (phase k) p.2) ∧ tagR p.1 (colMap (phase k) p.2) = tag4 p := by decide
  have fit : allGrid r (phase t) C := by
    intro p
    rw [(eqs r t p).1, ←(eqs r t p).2]
    exact hC _ _
  have fixed : ∀ r' (k : Fin 2), ∀ x ∈ gridCases r' (phase k), x.1.length=10 ∧ x.1.getD (5+k.val) false=false := by decide +kernel
  have diff : ∀ r' (k : Fin 2), ∃ u ∈ gridCases r' (phase k), ∃ v ∈ gridCases r' (phase k), u.2 ≠ v.2 := by decide +kernel
  obtain ⟨E,he,hs,h⟩ := eliminate (n:=10) hF (by omega) hr ((gridIff _ _ _).mpr fit) (fixed r t) (diff r t)
  exact ⟨E,he,hs,(gridIff _ _ _).mp h⟩

lemma colsSecond (C : Circuit) (hF : FanInTwo C) (r : Fin 3) (hC : allRows r C) :
    ∃ (c : Fin 3) (E : Circuit), FanInTwo E ∧ E.size + rowCost c ≤ C.size ∧ allGrid r c E := by
  by_cases h5 : ReadsWire C 5
  · obtain ⟨E,hf,hs,hw⟩ := restrictCol hF r hC 0 h5
    exact ⟨phase 0,E,hf,hs,hw⟩
  by_cases h6 : ReadsWire C 6
  · obtain ⟨E,hf,hs,hw⟩ := restrictCol hF r hC 1 h6
    exact ⟨phase 1,E,hf,hs,hw⟩
  have yes : C.eval (rowCell r 0 2) = true := hC 0 2
  have ix : ∀ r', 6 < (rowCell r' 0 2).length ∧ (rowCell r' 0 2).getD 5 false = false ∧ (rowCell r' 0 2).getD 6 false = false := by decide
  have o5 : C.output ≠ 5 := notOutput (w:=rowCell r 0 2) (by have := (ix r).1; omega) (ix r).2.1 yes
  have o6 : C.output ≠ 6 := notOutput (w:=rowCell r 0 2) (ix r).1 (ix r).2.2 yes
  refine ⟨2,C,hF,by exact Nat.le_refl _,?_⟩
  intro p
  have hlen : ∀ r' (p' : Fin 4 × Fin 4), (rowCell r' p'.1 (colMap 2 p'.2)).length = 10 := by decide
  have htag : ∀ p' : Fin 4 × Fin 4, tagR p'.1 (colMap 2 p'.2) = tag4 p' := by decide
  exact (clearing C _ 5 6 h5 h6 o5 o6 (hlen r p)).trans ((hC _ _).trans (htag p))

theorem combined
    (no : ∀ (r c : Fin 3) (C : Circuit), FanInTwo C → C.size ≤ bound r c → allGrid r c C → False)
    (C : Circuit) (hF : FanInTwo C) (hC : Provides C) : 11 ≤ C.size := by
  by_contra! hs
  obtain ⟨r,E,hE,hle,hr⟩ := rowsFirst C hF hC
  obtain ⟨c,D,hD,hle',hg⟩ := colsSecond E hE r hr
  apply no r c D hD _ hg
  have boundId : ∀ r' c', rowCost r' + rowCost c' + bound r' c' = 10 := by decide
  have := boundId r c
  omega
def pick (xs : List (List (List (List Nat)))) (width i : Nat) : List Nat :=
  ((xs.getD (i / (20*width)) []).getD ((i/width)%20) []).getD (i%width) []

lemma getGood {α : Type} (f : α → Bool) (l : List α) (i : Nat) (d : α)
    (hl : l.all f = true) (hd : f d = true) : f (l.getD i d) = true := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem (l:=l) (d:=d) hi]
    exact List.all_eq_true.mp hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hd

lemma allTiles (f : List Nat → Bool) (tiles : List (List (List (List Nat)))) (width : Nat) (refs : List Nat)
    (good : tiles.all (fun a => a.all (fun b => b.all f)) = true) (nil : f [] = true) :
    (refs.map (pick tiles width)).all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  unfold pick
  apply getGood f _ _ [] _ nil
  apply getGood (fun b => b.all f) _ _ [] _ rfl
  exact getGood (fun a => a.all (fun b => b.all f)) tiles _ [] good rfl
def w0 : Nat := 0xf
def w1 : Nat := 0x70
def w2 : Nat := 0x180
def w3 : Nat := 0x600
def w4 : Nat := 0x670
def w5 : Nat := 0x7800
def w6 : Nat := 0x7e00
def w7 : Nat := 0x7f80
def w8 : Nat := 0xf80000
def w9 : Nat := 0x7000000
def w10 : Nat := 0x7000070
def w11 : Nat := 0x7000600
def w12 : Nat := 0x78000000
def w13 : Nat := 0x7f000000
def w14 : Nat := 0x40880000000
def w15 : Nat := 0x40880000070
def w16 : Nat := 0x4088000007f
def w17 : Nat := 0x40880007800
def w18 : Nat := 0x20900200000000
def w19 : Nat := 0x20940a80007800
def w20 : Nat := 0x90422000000000
def w21 : Nat := 0x90422000000670
def w22 : Nat := 0x90422007000070
def w23 : Nat := 0x90422007000600
def w24 : Nat := 0x90422007000670
def w25 : Nat := 0x90422007007e70
def w26 : Nat := 0x9042207f000670
def w27 : Nat := 0x90462887000670
def w28 : Nat := 0xb0d22200ff8000
def w29 : Nat := 0xb0d22207ff8670
def w30 : Nat := 0xb0d62a8007ffff
def w31 : Nat := 0x404001100000000
def w32 : Nat := 0x404001100000070
def w33 : Nat := 0x40400110000007f
def w34 : Nat := 0x404001178000000
def w35 : Nat := 0x404001178f80000
def w36 : Nat := 0x404041980000000
def w37 : Nat := 0x40404198000000f
def w38 : Nat := 0x40404198000007f
def w39 : Nat := 0x40404198000067f
def w40 : Nat := 0x40404198000787f
def w41 : Nat := 0x40404198700007f
def w42 : Nat := 0x4040419f800007f
def w43 : Nat := 0x494423107000670
def w44 : Nat := 0x49446398700067f
def w45 : Nat := 0x4b4d63b80ff807f
def w46 : Nat := 0x808094000000000
def w47 : Nat := 0x808094000000600
def w48 : Nat := 0x808094000000780
def w49 : Nat := 0x808094000007800
def w50 : Nat := 0x808094000007980
def w51 : Nat := 0x808094000007f80
def w52 : Nat := 0x808094000007ff0
def w53 : Nat := 0x808094007007f80
def w54 : Nat := 0x808094078000000
def w55 : Nat := 0x808094078007f80
def w56 : Nat := 0x808094078f80000
def w57 : Nat := 0x8080d4880007f80
def w58 : Nat := 0x8984b6007000670
def w59 : Nat := 0x8984b6007007ff0
def w60 : Nat := 0x8b8db6200ffff80
def w61 : Nat := 0xc0c095100000000
def w62 : Nat := 0xc0c095100007f80
def w63 : Nat := 0xc0c095100f80000
def w64 : Nat := 0xc0c095178f80000
def w65 : Nat := 0xc0c095178f80070
def w66 : Nat := 0xc0c095178f80600
def w67 : Nat := 0xc0c095178f87800
def w68 : Nat := 0xc0c095178f87f80
def w69 : Nat := 0xc0c09517ff80000
def w70 : Nat := 0xc0c0d598000007f
def w71 : Nat := 0xc0c0d5980007fff
def w72 : Nat := 0xc0c0d59f8f80000
def w73 : Nat := 0xc0c0d59f8f8007f
def w74 : Nat := 0xc0c0d59f8f87fff
def w75 : Nat := 0xc2c9d5b80fff98f
def w76 : Nat := 0xc9c4b7100ff87ff
def w77 : Nat := 0xc9c4b717ff80670
def w78 : Nat := 0xc9c4b717ff87ff0
def w79 : Nat := 0xc9c4f7987007fff
def w80 : Nat := 0xc9c4f79fff8067f
def w81 : Nat := 0xcbcdb7378ff8000
def w82 : Nat := 0xcbcdf7b80ffffff
def w83 : Nat := 0xcbcdf7b87ffffff
def w84 : Nat := 0xcbcdf7bf8ffffff
def w85 : Nat := 0x1141008400000000
def w86 : Nat := 0x114100840007818f
def w87 : Nat := 0x114100847f000000
def w88 : Nat := 0x11d142a4070787ff
def w89 : Nat := 0x11f1d2a600ff818f
def w90 : Nat := 0x1545049d800781ff
def w91 : Nat := 0x15d542b57fff807f
def w92 : Nat := 0x194909c40007ff8f
def w93 : Nat := 0x19d94be47fff8780
def w94 : Nat := 0x1d4d09d578ff818f
def w95 : Nat := 0x1ddd4bf57fff87ff
def w96 : Nat := 0x1ddd4bf57fffffff
def w97 : Nat := 0x1ddd4ffdffff87ff
def w98 : Nat := 0x1dfddfffffffffff
def w99 : Nat := 0x2202200000000000
def w100 : Nat := 0x2202200000007800
def w101 : Nat := 0x2202200007000000
def w102 : Nat := 0x2202200078000000
def w103 : Nat := 0x2202240880000000
def w104 : Nat := 0x2222b00200007800
def w105 : Nat := 0x2222b40a80000000
def w106 : Nat := 0x2222b40a80007800
def w107 : Nat := 0x2222b40a80007870
def w108 : Nat := 0x2222b40a80007e00
def w109 : Nat := 0x2222b40a87007800
def w110 : Nat := 0x2222b40af8007800
def w111 : Nat := 0x2292622007000670
def w112 : Nat := 0x22b2f62a80fff800
def w113 : Nat := 0x22b2f62a87007e70
def w114 : Nat := 0x260624198000007f
def w115 : Nat := 0x2626b41b80007800
def w116 : Nat := 0x2626b41b8000787f
def w117 : Nat := 0x26b6f63b87007e7f
def w118 : Nat := 0x2a0a294000007f80
def w119 : Nat := 0x2a2abd4a80007800
def w120 : Nat := 0x2a2abd4a80007f80
def w121 : Nat := 0x2abaff6a87007ff0
def w122 : Nat := 0x2e0e295178f80000
def w123 : Nat := 0x2e2ebd5b80007fff
def w124 : Nat := 0x2e2ebd5bf8f87800
def w125 : Nat := 0x2e2ebd5bf8f8787f
def w126 : Nat := 0x2e2ebd5bf8f87f80
def w127 : Nat := 0x2ebeff7b80ffffff
def w128 : Nat := 0x2ebeff7bfff87e70
def w129 : Nat := 0x3343208407000000
def w130 : Nat := 0x3343208478000000
def w131 : Nat := 0x334320847f000000
def w132 : Nat := 0x334320847f000070
def w133 : Nat := 0x334320847f000600
def w134 : Nat := 0x334320847f007800
def w135 : Nat := 0x334320847f07818f
def w136 : Nat := 0x3343248cff000000
def w137 : Nat := 0x3363b48e8007f98f
def w138 : Nat := 0x3363b48eff007800
def w139 : Nat := 0x33d362a47f000670
def w140 : Nat := 0x33f3f2a60707ff80
def w141 : Nat := 0x33f3f2a67fff8000
def w142 : Nat := 0x33f3f6ae8707807f
def w143 : Nat := 0x33f3f6ae8707ffff
def w144 : Nat := 0x33f3f6aeff007e70
def w145 : Nat := 0x33f3f6aeff07ffff
def w146 : Nat := 0x374720957f000000
def w147 : Nat := 0x3747249dff00007f
def w148 : Nat := 0x3767b49ff8ff800f
def w149 : Nat := 0x3767b49fff00787f
def w150 : Nat := 0x37d766bdff00067f
def w151 : Nat := 0x37f7f6bf8707ffff
def w152 : Nat := 0x37f7f6bfffff807f
def w153 : Nat := 0x37f7f6bfffff867f
def w154 : Nat := 0x37f7f6bffffff87f
def w155 : Nat := 0x37f7f6bfffffffff
def w156 : Nat := 0x3b4b29c47f000000
def w157 : Nat := 0x3b4b29c47f007f80
def w158 : Nat := 0x3b6bb9c678fff980
def w159 : Nat := 0x3b6bbdceff007f80
def w160 : Nat := 0x3bdb6be47f007ff0
def w161 : Nat := 0x3bfbfbe67fffff80
def w162 : Nat := 0x3bfbfbe67ffffff0
def w163 : Nat := 0x3bfbffee8707ffff
def w164 : Nat := 0x3bfbffeeffffff80
def w165 : Nat := 0x3bfbffeeffffffff
def w166 : Nat := 0x3f4f29d57ff80000
def w167 : Nat := 0x3f4f29d57ff87f80
def w168 : Nat := 0x3f4f2dddff007fff
def w169 : Nat := 0x3f4f2dddfff8007f
def w170 : Nat := 0x3f6fbddff8fff98f
def w171 : Nat := 0x3f6fbddff8fff9ff
def w172 : Nat := 0x3f6fbddff8ffff8f
def w173 : Nat := 0x3f6fbddffff87800
def w174 : Nat := 0x3f6fbddffffff98f
def w175 : Nat := 0x3fdf6bf57ff80670
def w176 : Nat := 0x3fdf6bf57fff87ff
def w177 : Nat := 0x3ffffbf77fffff80
def w178 : Nat := 0x3ffffbf77fffffff
def w179 : Nat := 0x3fffffff87ffffff
def w180 : Nat := 0x3ffffffff8ffffff
def w181 : Nat := 0x3fffffffffff807f
def w182 : Nat := 0x3fffffffffff87ff
def w183 : Nat := 0x3ffffffffffff9ff
def w184 : Nat := 0x3fffffffffffff8f
namespace CaseYY
def INP2P : List ℕ := [0x40404198000007f,0x808094000007f80,0xb0d22200ff8000,0x334320847f000000,0x114100840007818f,0x90422007000670,0x2222b40a80007800,0xc0c095178f80000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (8 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (8 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 8 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot
def b0 : List (List ℕ) := [[w28,w38,w71,w86,w24,w106],[w28,w51,w71,w86,w24,w106],[w38,w45,w51,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h0 : b0.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b1 : List (List ℕ) := [[w28,w45,w51,w86,w24,w106],[w24,w44,w51,w28,w86,w106],[w51,w28,w86,w24,w116]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h1 : b1.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b2 : List (List ℕ) := [[w38,w51,w28,w86,w24,w116],[w51,w28,w86,w24,w106,w116],[w38,w51,w60,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h2 : b2.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b3 : List (List ℕ) := [[w28,w38,w60,w86,w24,w106],[w24,w38,w28,w59,w86,w106],[w28,w38,w51,w24,w89,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h3 : b3.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b4 : List (List ℕ) := [[w38,w51,w86,w24,w106,w112],[w38,w51,w28,w86,w88,w106],[w24,w38,w51,w28,w88,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4 : b4.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b5 : List (List ℕ) := [[w38,w51,w28,w24,w86,w137],[w38,w51,w28,w24,w106,w137],[w24,w38,w51,w28,w86,w113]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h5 : b5.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b6 : List (List ℕ) := [[w38,w51,w28,w86,w106,w113],[w51,w28,w86,w24,w106,w161],[w38,w28,w86,w24,w106,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h6 : b6.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b7 : List (List ℕ) := [[w38,w51,w86,w24,w106,w168],[w38,w51,w28,w24,w106,w128],[w38,w51,w28,w86,w106,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h7 : b7.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b8 : List (List ℕ) := [[w38,w51,w28,w86,w24,w95],[w38,w71,w131,w86,w24,w106],[w51,w71,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h8 : b8.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b9 : List (List ℕ) := [[w38,w51,w86,w24,w106,w147],[w51,w86,w24,w106,w131,w147],[w51,w86,w90,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h9 : b9.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b10 : List (List ℕ) := [[w51,w116,w131,w86,w24],[w38,w51,w116,w131,w86,w24],[w51,w106,w116,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h10 : b10.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b11 : List (List ℕ) := [[w38,w51,w86,w24,w106,w157],[w38,w86,w24,w106,w131,w157],[w38,w86,w92,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h11 : b11.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b12 : List (List ℕ) := [[w38,w51,w86,w106,w131,w139],[w38,w51,w86,w24,w106,w138],[w38,w51,w86,w88,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h12 : b12.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b13 : List (List ℕ) := [[w24,w38,w51,w88,w131,w106],[w38,w51,w86,w131,w24,w137],[w38,w51,w106,w131,w24,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h13 : b13.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b14 : List (List ℕ) := [[w24,w38,w51,w113,w131,w86],[w38,w51,w106,w113,w131,w86],[w51,w131,w86,w24,w106,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h14 : b14.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b15 : List (List ℕ) := [[w38,w131,w86,w24,w106,w152],[w38,w51,w82,w86,w24,w106],[w38,w51,w128,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h15 : b15.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b16 : List (List ℕ) := [[w38,w51,w131,w86,w106,w170],[w38,w51,w95,w131,w86,w24],[w38,w45,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h16 : b16.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b17 : List (List ℕ) := [[w28,w45,w131,w86,w24,w106],[w28,w38,w86,w24,w106,w147],[w28,w86,w24,w106,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h17 : b17.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b18 : List (List ℕ) := [[w28,w86,w90,w131,w24,w106],[w24,w28,w44,w131,w86,w106],[w14,w28,w106,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h18 : b18.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b19 : List (List ℕ) := [[w28,w38,w116,w131,w86,w24],[w28,w38,w86,w24,w106,w141],[w38,w86,w24,w106,w131,w141]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h19 : b19.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b20 : List (List ℕ) := [[w38,w89,w131,w24,w106],[w28,w38,w89,w131,w24,w106],[w38,w86,w89,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h20 : b20.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b21 : List (List ℕ) := [[w38,w28,w86,w106,w139],[w38,w28,w86,w106,w131,w139],[w24,w38,w28,w86,w106,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h21 : b21.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b22 : List (List ℕ) := [[w38,w28,w86,w88,w131,w106],[w24,w38,w28,w88,w131,w106],[w38,w28,w86,w131,w24,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h22 : b22.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b23 : List (List ℕ) := [[w38,w28,w106,w131,w24,w137],[w24,w38,w28,w113,w131,w86],[w38,w28,w106,w113,w131,w86]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h23 : b23.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b24 : List (List ℕ) := [[w28,w131,w86,w24,w106,w161],[w38,w131,w86,w24,w106,w168],[w38,w28,w82,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h24 : b24.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b25 : List (List ℕ) := [[w38,w28,w128,w131,w24,w106],[w38,w28,w131,w86,w106,w170],[w38,w28,w95,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h25 : b25.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b26 : List (List ℕ) := [[w51,w60,w131,w86,w24,w106],[w28,w60,w131,w86,w24,w106],[w28,w51,w86,w24,w106,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h26 : b26.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b27 : List (List ℕ) := [[w28,w86,w24,w106,w131,w157],[w28,w86,w92,w131,w24,w106],[w24,w28,w59,w131,w86,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h27 : b27.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b28 : List (List ℕ) := [[w5,w28,w106,w131,w86,w24],[w28,w51,w86,w24,w106,w141],[w51,w86,w24,w106,w131,w141]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h28 : b28.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b29 : List (List ℕ) := [[w51,w89,w131,w24,w106],[w28,w51,w89,w131,w24,w106],[w51,w86,w89,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h29 : b29.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b30 : List (List ℕ) := [[w51,w106,w112,w131,w86,w24],[w51,w28,w86,w106,w139],[w51,w28,w86,w106,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h30 : b30.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b31 : List (List ℕ) := [[w24,w51,w28,w86,w106,w139],[w51,w28,w86,w24,w106,w138],[w51,w28,w86,w88,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h31 : b31.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b32 : List (List ℕ) := [[w24,w51,w28,w88,w131,w106],[w51,w28,w86,w131,w24,w137],[w51,w28,w106,w131,w24,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h32 : b32.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b33 : List (List ℕ) := [[w24,w51,w28,w113,w131,w86],[w51,w28,w106,w113,w131,w86],[w28,w131,w86,w24,w106,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h33 : b33.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b34 : List (List ℕ) := [[w51,w131,w86,w24,w106,w168],[w51,w28,w82,w86,w24,w106],[w51,w28,w128,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h34 : b34.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b35 : List (List ℕ) := [[w51,w28,w131,w86,w106,w170],[w51,w28,w95,w131,w86,w24],[w51,w28,w116,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h35 : b35.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b36 : List (List ℕ) := [[w38,w51,w89,w131,w24,w106],[w38,w51,w28,w86,w106,w139],[w28,w38,w71,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h36 : b36.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b37 : List (List ℕ) := [[w28,w51,w71,w86,w24,w64],[w38,w45,w51,w86,w24,w64],[w28,w45,w51,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h37 : b37.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b38 : List (List ℕ) := [[w24,w44,w51,w28,w86,w64],[w38,w51,w28,w73,w86,w24],[w38,w51,w60,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h38 : b38.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b39 : List (List ℕ) := [[w28,w38,w60,w86,w24,w64],[w38,w28,w24,w51,w64,w92],[w38,w28,w59,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h39 : b39.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b40 : List (List ℕ) := [[w38,w28,w51,w59,w86,w64],[w24,w38,w28,w59,w86,w64],[w28,w29,w38,w51,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h40 : b40.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b41 : List (List ℕ) := [[w38,w51,w64,w81,w86,w24],[w38,w51,w28,w64,w86,w88],[w24,w38,w51,w28,w64,w88]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h41 : b41.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b42 : List (List ℕ) := [[w38,w51,w28,w24,w86,w94],[w38,w51,w28,w24,w64,w94],[w24,w38,w51,w28,w77,w86]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h42 : b42.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b43 : List (List ℕ) := [[w38,w51,w28,w64,w77,w86],[w51,w28,w86,w24,w64,w161],[w38,w28,w86,w24,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h43 : b43.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b44 : List (List ℕ) := [[w38,w51,w86,w24,w64,w168],[w38,w51,w28,w24,w64,w128],[w38,w51,w28,w86,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h44 : b44.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b45 : List (List ℕ) := [[w38,w51,w28,w86,w24,w143],[w38,w71,w131,w86,w24,w64],[w51,w71,w131,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h45 : b45.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b46 : List (List ℕ) := [[w38,w51,w86,w24,w64,w147],[w51,w86,w24,w64,w131,w147],[w51,w86,w90,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h46 : b46.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b47 : List (List ℕ) := [[w38,w51,w73,w131,w86,w24],[w38,w51,w86,w24,w64,w157],[w38,w86,w24,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h47 : b47.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b48 : List (List ℕ) := [[w38,w92,w131,w24,w64],[w38,w51,w92,w131,w24,w64],[w38,w86,w92,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h48 : b48.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b49 : List (List ℕ) := [[w38,w51,w59,w131,w86,w64],[w38,w51,w24,w64,w131,w135],[w38,w51,w64,w86,w24,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h49 : b49.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b50 : List (List ℕ) := [[w38,w51,w86,w88,w131,w64],[w24,w38,w51,w88,w131,w64],[w38,w51,w86,w94,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h50 : b50.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b51 : List (List ℕ) := [[w38,w51,w64,w94,w131,w24],[w24,w38,w51,w77,w131,w86],[w38,w51,w64,w77,w131,w86]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h51 : b51.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b52 : List (List ℕ) := [[w51,w131,w86,w24,w64,w161],[w38,w131,w86,w24,w64,w152],[w38,w51,w82,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h52 : b52.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b53 : List (List ℕ) := [[w38,w51,w128,w131,w24,w64],[w38,w51,w131,w86,w64,w170],[w38,w51,w131,w86,w24,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h53 : b53.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b54 : List (List ℕ) := [[w38,w45,w131,w86,w24,w64],[w28,w45,w131,w86,w24,w64],[w28,w38,w86,w24,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h54 : b54.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b55 : List (List ℕ) := [[w28,w86,w24,w64,w131,w147],[w28,w86,w90,w131,w24,w64],[w24,w28,w44,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h55 : b55.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b56 : List (List ℕ) := [[w28,w73,w131,w86,w24],[w28,w38,w73,w131,w86,w24],[w28,w64,w73,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h56 : b56.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b57 : List (List ℕ) := [[w28,w38,w86,w24,w64,w141],[w38,w86,w24,w64,w131,w141],[w38,w86,w89,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h57 : b57.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b58 : List (List ℕ) := [[w28,w29,w38,w131,w86,w64],[w38,w28,w24,w64,w131,w135],[w24,w38,w28,w86,w64,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h58 : b58.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b59 : List (List ℕ) := [[w38,w28,w86,w88,w131,w64],[w24,w38,w28,w88,w131,w64],[w38,w28,w86,w94,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h59 : b59.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b60 : List (List ℕ) := [[w38,w28,w64,w94,w131,w24],[w24,w38,w28,w77,w131,w86],[w38,w28,w64,w77,w131,w86]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h60 : b60.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b61 : List (List ℕ) := [[w28,w131,w86,w24,w64,w161],[w38,w131,w86,w24,w64,w168],[w38,w28,w82,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h61 : b61.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b62 : List (List ℕ) := [[w38,w28,w128,w131,w24,w64],[w38,w28,w131,w86,w64,w170],[w38,w28,w131,w86,w24,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h62 : b62.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b63 : List (List ℕ) := [[w51,w60,w131,w86,w24,w64],[w28,w60,w131,w86,w24,w64],[w28,w51,w86,w24,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h63 : b63.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b64 : List (List ℕ) := [[w28,w86,w24,w64,w131,w157],[w28,w92,w131,w24,w64],[w28,w51,w92,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h64 : b64.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b65 : List (List ℕ) := [[w28,w86,w92,w131,w24,w64],[w28,w59,w131,w86,w64],[w28,w51,w59,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h65 : b65.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b66 : List (List ℕ) := [[w24,w28,w59,w131,w86,w64],[w28,w64,w68,w131,w86,w24],[w28,w51,w86,w24,w64,w141]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h66 : b66.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b67 : List (List ℕ) := [[w51,w86,w24,w64,w131,w141],[w51,w86,w89,w131,w24,w64],[w28,w29,w51,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h67 : b67.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b68 : List (List ℕ) := [[w51,w28,w24,w64,w131,w135],[w24,w51,w28,w86,w64,w139],[w51,w28,w86,w88,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h68 : b68.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b69 : List (List ℕ) := [[w24,w51,w28,w88,w131,w64],[w51,w28,w86,w94,w131,w24],[w51,w28,w64,w94,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h69 : b69.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b70 : List (List ℕ) := [[w24,w51,w28,w77,w131,w86],[w51,w28,w64,w77,w131,w86],[w28,w131,w86,w24,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h70 : b70.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b71 : List (List ℕ) := [[w51,w131,w86,w24,w64,w168],[w51,w28,w82,w86,w24,w64],[w51,w28,w128,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h71 : b71.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b72 : List (List ℕ) := [[w51,w28,w131,w86,w64,w170],[w51,w28,w131,w86,w24,w143],[w51,w28,w73,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h72 : b72.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b73 : List (List ℕ) := [[w51,w28,w64,w73,w131,w86,w24],[w38,w28,w92,w131,w24,w64],[w38,w28,w59,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h73 : b73.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b74 : List (List ℕ) := [[w38,w28,w46,w64,w131,w86,w24],[w38,w28,w64,w68,w131,w86,w24],[w29,w38,w51,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h74 : b74.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b75 : List (List ℕ) := [[w38,w51,w64,w81,w131,w86,w24],[w38,w51,w28,w24,w64,w135],[w38,w51,w28,w64,w86,w24,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h75 : b75.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b76 : List (List ℕ) := [[w38,w51,w28,w64,w131,w86,w24,w143],[w28,w38,w71,w86,w106,w64],[w28,w51,w71,w86,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h76 : b76.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b77 : List (List ℕ) := [[w38,w45,w51,w86,w106,w64],[w28,w45,w51,w86,w106,w64],[w38,w51,w28,w90,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h77 : b77.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b78 : List (List ℕ) := [[w51,w28,w86,w64,w106,w116],[w38,w51,w60,w86,w106,w64],[w28,w38,w60,w86,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h78 : b78.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b79 : List (List ℕ) := [[w38,w28,w51,w92,w106,w64],[w38,w28,w51,w86,w64,w120],[w38,w51,w86,w64,w112]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h79 : b79.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b80 : List (List ℕ) := [[w28,w38,w51,w86,w64,w112],[w38,w51,w86,w64,w106,w112],[w38,w51,w64,w81,w86,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h80 : b80.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b81 : List (List ℕ) := [[w38,w51,w28,w64,w86,w137],[w38,w51,w28,w64,w106,w137],[w38,w51,w28,w86,w94,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h81 : b81.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b82 : List (List ℕ) := [[w38,w51,w28,w64,w94,w106],[w38,w51,w28,w86,w106,w124],[w38,w51,w28,w64,w86,w124]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h82 : b82.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b83 : List (List ℕ) := [[w51,w28,w86,w106,w64,w161],[w38,w28,w86,w106,w64,w152],[w38,w51,w86,w106,w64,w168]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h83 : b83.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b84 : List (List ℕ) := [[w38,w51,w28,w106,w64,w128],[w38,w51,w28,w86,w64,w95],[w38,w51,w28,w86,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h84 : b84.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b85 : List (List ℕ) := [[w38,w71,w131,w86,w106,w64],[w51,w71,w131,w86,w106,w64],[w38,w51,w86,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h85 : b85.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b86 : List (List ℕ) := [[w51,w86,w106,w64,w131,w147],[w51,w90,w131,w106,w64],[w38,w51,w90,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h86 : b86.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b87 : List (List ℕ) := [[w51,w86,w90,w131,w106,w64],[w51,w106,w116,w131,w86,w64],[w38,w51,w86,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h87 : b87.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b88 : List (List ℕ) := [[w38,w86,w106,w64,w131,w157],[w38,w92,w131,w106,w64],[w38,w51,w92,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h88 : b88.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b89 : List (List ℕ) := [[w38,w86,w92,w131,w106,w64],[w38,w51,w120,w131,w86,w64],[w38,w51,w86,w64,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h89 : b89.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b90 : List (List ℕ) := [[w38,w51,w86,w106,w166],[w38,w51,w86,w106,w131,w166],[w38,w51,w64,w86,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h90 : b90.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b91 : List (List ℕ) := [[w38,w51,w86,w131,w64,w137],[w38,w51,w106,w131,w64,w137],[w38,w51,w86,w94,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h91 : b91.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b92 : List (List ℕ) := [[w38,w51,w64,w94,w131,w106],[w38,w51,w106,w124,w131,w86],[w38,w51,w64,w124,w131,w86]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h92 : b92.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b93 : List (List ℕ) := [[w51,w131,w86,w106,w64,w161],[w38,w131,w86,w106,w64,w152],[w38,w51,w82,w86,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h93 : b93.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b94 : List (List ℕ) := [[w38,w51,w128,w131,w106,w64],[w38,w51,w95,w131,w86,w64],[w38,w51,w131,w86,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h94 : b94.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b95 : List (List ℕ) := [[w38,w45,w131,w86,w106,w64],[w28,w45,w131,w86,w106,w64],[w28,w38,w86,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h95 : b95.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b96 : List (List ℕ) := [[w28,w86,w106,w64,w131,w147],[w28,w90,w131,w106,w64],[w28,w38,w90,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h96 : b96.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b97 : List (List ℕ) := [[w28,w86,w90,w131,w106,w64],[w14,w28,w106,w131,w86,w64],[w28,w64,w73,w131,w86,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h97 : b97.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b98 : List (List ℕ) := [[w28,w38,w86,w106,w64,w141],[w38,w86,w106,w64,w131,w141],[w38,w86,w89,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h98 : b98.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b99 : List (List ℕ) := [[w28,w38,w112,w131,w86,w64],[w38,w28,w86,w106,w131,w166],[w38,w28,w86,w131,w64,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h99 : b99.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b100 : List (List ℕ) := [[w38,w28,w106,w131,w64,w137],[w38,w28,w86,w94,w131,w106],[w38,w28,w64,w94,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h100 : b100.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b101 : List (List ℕ) := [[w38,w28,w106,w124,w131,w86],[w38,w28,w64,w124,w131,w86],[w28,w131,w86,w106,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h101 : b101.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b102 : List (List ℕ) := [[w38,w131,w86,w106,w64,w168],[w38,w28,w82,w86,w106,w64],[w38,w28,w128,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h102 : b102.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b103 : List (List ℕ) := [[w38,w28,w95,w131,w86,w64],[w38,w28,w131,w86,w106,w143],[w51,w60,w131,w86,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h103 : b103.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b104 : List (List ℕ) := [[w28,w60,w131,w86,w106,w64],[w28,w51,w86,w106,w64,w157],[w28,w86,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h104 : b104.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b105 : List (List ℕ) := [[w28,w92,w131,w106,w64],[w28,w51,w92,w131,w106,w64],[w28,w86,w92,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h105 : b105.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b106 : List (List ℕ) := [[w5,w28,w106,w131,w86,w64],[w28,w51,w120,w131,w86,w64],[w28,w64,w68,w131,w86,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h106 : b106.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b107 : List (List ℕ) := [[w28,w51,w86,w106,w64,w141],[w51,w86,w106,w64,w131,w141],[w51,w86,w89,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h107 : b107.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b108 : List (List ℕ) := [[w51,w112,w131,w86,w64],[w28,w51,w112,w131,w86,w64],[w51,w106,w112,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h108 : b108.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b109 : List (List ℕ) := [[w51,w28,w86,w64,w106,w138],[w51,w28,w86,w106,w131,w166],[w51,w28,w86,w131,w64,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h109 : b109.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b110 : List (List ℕ) := [[w51,w28,w106,w131,w64,w137],[w51,w28,w86,w94,w131,w106],[w51,w28,w64,w94,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h110 : b110.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b111 : List (List ℕ) := [[w51,w28,w106,w124,w131,w86],[w51,w28,w64,w124,w131,w86],[w28,w131,w86,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h111 : b111.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b112 : List (List ℕ) := [[w51,w131,w86,w106,w64,w168],[w51,w28,w82,w86,w106,w64],[w51,w28,w128,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h112 : b112.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b113 : List (List ℕ) := [[w51,w28,w95,w131,w86,w64],[w51,w28,w131,w86,w106,w143],[w51,w28,w90,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h113 : b113.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b114 : List (List ℕ) := [[w38,w28,w92,w131,w106,w64],[w38,w28,w120,w131,w86,w64],[w38,w51,w112,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h114 : b114.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b115 : List (List ℕ) := [[w38,w51,w28,w86,w106,w166],[w28,w24,w38,w71,w106,w64],[w28,w24,w51,w71,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h115 : b115.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b116 : List (List ℕ) := [[w38,w45,w51,w24,w106,w64],[w28,w45,w51,w24,w106,w64],[w44,w51,w28,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h116 : b116.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b117 : List (List ℕ) := [[w38,w44,w51,w28,w106,w64],[w24,w44,w51,w28,w106,w64],[w51,w28,w24,w64,w106,w116]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h117 : b117.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b118 : List (List ℕ) := [[w38,w24,w51,w60,w106,w64],[w28,w38,w24,w60,w106,w64],[w38,w28,w59,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h118 : b118.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b119 : List (List ℕ) := [[w38,w28,w51,w59,w106,w64],[w24,w38,w28,w59,w106,w64],[w38,w28,w24,w51,w64,w120]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h119 : b119.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b120 : List (List ℕ) := [[w38,w51,w24,w64,w106,w112],[w38,w51,w24,w81,w106],[w28,w38,w51,w24,w81,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h120 : b120.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b121 : List (List ℕ) := [[w38,w51,w24,w64,w81,w106],[w24,w38,w51,w28,w64,w113],[w38,w51,w28,w64,w106,w113]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h121 : b121.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b122 : List (List ℕ) := [[w24,w38,w51,w28,w77,w106],[w38,w51,w28,w64,w77,w106],[w38,w51,w28,w24,w106,w124]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h122 : b122.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b123 : List (List ℕ) := [[w38,w51,w28,w24,w64,w124],[w51,w28,w24,w106,w64,w161],[w38,w28,w24,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h123 : b123.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b124 : List (List ℕ) := [[w38,w51,w24,w106,w64,w168],[w38,w51,w28,w106,w64,w170],[w38,w51,w28,w24,w64,w95]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h124 : b124.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b125 : List (List ℕ) := [[w38,w51,w28,w24,w106,w143],[w38,w71,w131,w24,w106,w64],[w51,w71,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h125 : b125.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b126 : List (List ℕ) := [[w38,w51,w24,w106,w64,w147],[w51,w24,w106,w64,w131,w147],[w38,w44,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h126 : b126.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b127 : List (List ℕ) := [[w51,w106,w116,w131,w24,w64],[w38,w24,w51,w106,w64,w157],[w38,w24,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h127 : b127.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b128 : List (List ℕ) := [[w38,w51,w59,w131,w106,w64],[w38,w51,w120,w131,w24,w64],[w38,w51,w24,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h128 : b128.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b129 : List (List ℕ) := [[w38,w51,w24,w64,w131,w138],[w38,w51,w24,w64,w106,w138],[w38,w51,w24,w64,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h129 : b129.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b130 : List (List ℕ) := [[w24,w38,w51,w113,w131,w64],[w38,w51,w106,w113,w131,w64],[w24,w38,w51,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h130 : b130.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b131 : List (List ℕ) := [[w38,w51,w64,w77,w131,w106],[w38,w51,w106,w124,w131,w24],[w38,w51,w64,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h131 : b131.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b132 : List (List ℕ) := [[w51,w131,w24,w106,w64,w161],[w38,w131,w24,w106,w64,w152],[w38,w51,w24,w82,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h132 : b132.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b133 : List (List ℕ) := [[w38,w51,w131,w106,w64,w170],[w38,w51,w95,w131,w24,w64],[w38,w51,w131,w24,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h133 : b133.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b134 : List (List ℕ) := [[w38,w45,w131,w24,w106,w64],[w28,w45,w131,w24,w106,w64],[w28,w24,w38,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h134 : b134.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b135 : List (List ℕ) := [[w28,w24,w106,w64,w131,w147],[w28,w44,w131,w106,w64],[w28,w38,w44,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h135 : b135.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b136 : List (List ℕ) := [[w24,w28,w44,w131,w106,w64],[w14,w28,w106,w131,w24,w64],[w28,w64,w73,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h136 : b136.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b137 : List (List ℕ) := [[w28,w38,w24,w106,w64,w141],[w38,w24,w106,w64,w131,w141],[w28,w38,w81,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h137 : b137.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b138 : List (List ℕ) := [[w24,w38,w28,w106,w64,w139],[w38,w28,w24,w64,w131,w138],[w24,w38,w28,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h138 : b138.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b139 : List (List ℕ) := [[w38,w28,w106,w113,w131,w64],[w24,w38,w28,w77,w131,w106],[w38,w28,w64,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h139 : b139.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b140 : List (List ℕ) := [[w38,w28,w106,w124,w131,w24],[w38,w28,w64,w124,w131,w24],[w28,w131,w24,w106,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h140 : b140.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b141 : List (List ℕ) := [[w38,w131,w24,w106,w64,w168],[w38,w28,w24,w82,w106,w64],[w38,w28,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h141 : b141.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b142 : List (List ℕ) := [[w38,w28,w95,w131,w24,w64],[w38,w28,w131,w24,w106,w143],[w51,w60,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h142 : b142.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b143 : List (List ℕ) := [[w28,w60,w131,w24,w106,w64],[w28,w24,w51,w106,w64,w157],[w28,w24,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h143 : b143.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b144 : List (List ℕ) := [[w28,w59,w131,w106,w64],[w28,w51,w59,w131,w106,w64],[w24,w28,w59,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h144 : b144.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b145 : List (List ℕ) := [[w5,w28,w106,w131,w24,w64],[w28,w51,w120,w131,w24,w64],[w28,w64,w68,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h145 : b145.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b146 : List (List ℕ) := [[w28,w51,w24,w106,w64,w141],[w51,w24,w106,w64,w131,w141],[w51,w106,w112,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h146 : b146.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b147 : List (List ℕ) := [[w28,w51,w81,w131,w24,w106],[w24,w51,w28,w106,w64,w139],[w51,w28,w24,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h147 : b147.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b148 : List (List ℕ) := [[w51,w28,w24,w64,w131,w138],[w51,w28,w24,w64,w106,w138],[w24,w51,w28,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h148 : b148.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b149 : List (List ℕ) := [[w51,w28,w106,w113,w131,w64],[w24,w51,w28,w77,w131,w106],[w51,w28,w64,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h149 : b149.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b150 : List (List ℕ) := [[w51,w28,w106,w124,w131,w24],[w51,w28,w64,w124,w131,w24],[w28,w131,w24,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h150 : b150.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b151 : List (List ℕ) := [[w51,w131,w24,w106,w64,w168],[w51,w28,w24,w82,w106,w64],[w51,w28,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h151 : b151.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b152 : List (List ℕ) := [[w51,w28,w95,w131,w24,w64],[w51,w28,w131,w24,w106,w143],[w44,w51,w28,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h152 : b152.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b153 : List (List ℕ) := [[w38,w28,w59,w131,w106,w64],[w38,w28,w120,w131,w24,w64],[w38,w51,w81,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h153 : b153.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b154 : List (List ℕ) := [[w38,w51,w28,w24,w64,w138],[w44,w51,w28,w86,w106,w64],[w51,w28,w86,w24,w64,w116]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h154 : b154.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b155 : List (List ℕ) := [[w38,w28,w59,w86,w106,w64],[w38,w51,w86,w24,w64,w112],[w38,w51,w81,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h155 : b155.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b156 : List (List ℕ) := [[w51,w90,w131,w24,w106,w64],[w51,w116,w131,w86,w24,w64],[w38,w92,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h156 : b156.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b157 : List (List ℕ) := [[w38,w51,w86,w24,w64,w138],[w38,w51,w86,w24,w106,w166],[w28,w90,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h157 : b157.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b158 : List (List ℕ) := [[w28,w44,w131,w86,w106,w64],[w14,w28,w131,w86,w24,w64],[w28,w73,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h158 : b158.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b159 : List (List ℕ) := [[w38,w89,w131,w24,w106,w64],[w38,w28,w86,w106,w64,w139],[w28,w92,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h159 : b159.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b160 : List (List ℕ) := [[w28,w59,w131,w86,w106,w64],[w5,w28,w131,w86,w24,w64],[w28,w68,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h160 : b160.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b161 : List (List ℕ) := [[w51,w89,w131,w24,w106,w64],[w51,w112,w131,w86,w24,w64],[w51,w28,w86,w106,w64,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h161 : b161.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b162 : List (List ℕ) := [[w51,w28,w86,w24,w64,w138],[w28,w51,w71,w131,w86,w24,w106,w64],[w51,w28,w90,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h162 : b162.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b163 : List (List ℕ) := [[w44,w51,w28,w131,w86,w106,w64],[w51,w28,w116,w131,w86,w24,w64],[w38,w51,w28,w116,w131,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h163 : b163.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b164 : List (List ℕ) := [[w51,w28,w106,w116,w131,w86,w24,w64],[w51,w28,w73,w131,w86,w24,w106],[w38,w51,w28,w73,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h164 : b164.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b165 : List (List ℕ) := [[w51,w28,w64,w73,w131,w86,w24,w106],[w38,w28,w92,w131,w24,w106,w64],[w38,w28,w59,w131,w86,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h165 : b165.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b166 : List (List ℕ) := [[w5,w38,w28,w51,w131,w86,w24,w64],[w38,w28,w120,w131,w86,w24,w64],[w38,w28,w68,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h166 : b166.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b167 : List (List ℕ) := [[w38,w28,w51,w68,w131,w86,w24,w106],[w38,w28,w64,w68,w131,w86,w24,w106],[w38,w51,w89,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h167 : b167.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b168 : List (List ℕ) := [[w29,w38,w51,w131,w86,w106,w64],[w28,w29,w38,w51,w131,w86,w106,w64],[w24,w29,w38,w51,w131,w86,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h168 : b168.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b169 : List (List ℕ) := [[w38,w51,w112,w131,w86,w24,w64],[w28,w38,w51,w112,w131,w86,w24,w64],[w38,w51,w106,w112,w131,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h169 : b169.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b170 : List (List ℕ) := [[w38,w51,w81,w131,w86,w24,w106],[w38,w51,w28,w24,w106,w64,w135],[w38,w51,w28,w24,w106,w64,w131,w135]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h170 : b170.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b171 : List (List ℕ) := [[w38,w51,w28,w24,w86,w106,w64,w135],[w38,w51,w28,w86,w106,w64,w139],[w38,w51,w28,w86,w24,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h171 : b171.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b172 : List (List ℕ) := [[w38,w51,w28,w86,w24,w64,w131,w138],[w38,w51,w28,w86,w24,w64,w106,w138],[w38,w51,w28,w86,w24,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h172 : b172.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def b173 : List (List ℕ) := [[w38,w51,w28,w86,w131,w24,w64,w137],[w24,w38,w51,w28,w113,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h173 : b173.all (fun ws => !nopt 7 ws) = true := by decide +kernel
def p0 := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19
lemma hp0 : p0.all (fun w => !nopt 7 w) = true := by
  simp only [p0, List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, Bool.and_self]
def p1 := b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39
lemma hp1 : p1.all (fun w => !nopt 7 w) = true := by
  simp only [p1, List.all_append, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, Bool.and_self]
def p2 := b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59
lemma hp2 : p2.all (fun w => !nopt 7 w) = true := by
  simp only [p2, List.all_append, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, Bool.and_self]
def p3 := b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79
lemma hp3 : p3.all (fun w => !nopt 7 w) = true := by
  simp only [p3, List.all_append, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, Bool.and_self]
def p4 := b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95 ++ b96 ++ b97 ++ b98 ++ b99
lemma hp4 : p4.all (fun w => !nopt 7 w) = true := by
  simp only [p4, List.all_append, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, Bool.and_self]
def p5 := b100 ++ b101 ++ b102 ++ b103 ++ b104 ++ b105 ++ b106 ++ b107 ++ b108 ++ b109 ++ b110 ++ b111 ++ b112 ++ b113 ++ b114 ++ b115 ++ b116 ++ b117 ++ b118 ++ b119
lemma hp5 : p5.all (fun w => !nopt 7 w) = true := by
  simp only [p5, List.all_append, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, Bool.and_self]
def p6 := b120 ++ b121 ++ b122 ++ b123 ++ b124 ++ b125 ++ b126 ++ b127 ++ b128 ++ b129 ++ b130 ++ b131 ++ b132 ++ b133 ++ b134 ++ b135 ++ b136 ++ b137 ++ b138 ++ b139
lemma hp6 : p6.all (fun w => !nopt 7 w) = true := by
  simp only [p6, List.all_append, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, Bool.and_self]
def p7 := b140 ++ b141 ++ b142 ++ b143 ++ b144 ++ b145 ++ b146 ++ b147 ++ b148 ++ b149 ++ b150 ++ b151 ++ b152 ++ b153 ++ b154 ++ b155 ++ b156 ++ b157 ++ b158 ++ b159
lemma hp7 : p7.all (fun w => !nopt 7 w) = true := by
  simp only [p7, List.all_append, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, Bool.and_self]
def p8 := b160 ++ b161 ++ b162 ++ b163 ++ b164 ++ b165 ++ b166 ++ b167 ++ b168 ++ b169 ++ b170 ++ b171 ++ b172 ++ b173
lemma hp8 : p8.all (fun w => !nopt 7 w) = true := by
  simp only [p8, List.all_append, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, Bool.and_self]
def pool := p0 ++ p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8
lemma pool_ok : pool.all (fun w => !nopt 7 w) = true := by
  simp only [pool, List.all_append, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma covered : expand 7 ROOTS = pool := by decide +kernel
set_option maxRecDepth 100000 in
lemma roots_ok : ROOTS.all (fun w => !nopt 8 w) = true := by
  apply expand_refute 6 ROOTS (by decide +kernel)
  rw [covered]
  exact pool_ok
end CaseYY

namespace CaseYN
def INP2P : List ℕ := [0x40404198000007f,0x808094000007f80,0xb0d22200ff8000,0x334320847f000000,0x90422007000670,0x2222b40a80007800,0xc0c095178f80000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot
def b0 : List (List ℕ) := [[w28,w24,w38,w71,w106,w64],[w28,w24,w51,w71,w106,w64],[w28,w24,w38,w51,w71,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h0 : b0.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b1 : List (List ℕ) := [[w38,w45,w51,w24,w106,w64],[w28,w45,w51,w24,w106,w64],[w28,w38,w45,w51,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h1 : b1.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b2 : List (List ℕ) := [[w1,w24,w38,w51,w28,w106,w64],[w44,w51,w28,w106,w64],[w38,w44,w51,w28,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h2 : b2.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b3 : List (List ℕ) := [[w24,w44,w51,w28,w106,w64],[w24,w38,w44,w51,w28,w106,w64],[w14,w38,w51,w28,w24,w64,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h3 : b3.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b4 : List (List ℕ) := [[w51,w28,w24,w64,w106,w116],[w38,w51,w28,w24,w64,w106,w116],[w31,w38,w51,w28,w24,w64,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4 : b4.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b5 : List (List ℕ) := [[w38,w51,w28,w24,w64,w73,w106],[w38,w24,w51,w60,w106,w64],[w28,w38,w24,w60,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h5 : b5.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b6 : List (List ℕ) := [[w28,w38,w24,w51,w60,w106,w64],[w3,w24,w38,w28,w51,w106,w64],[w38,w28,w59,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h6 : b6.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b7 : List (List ℕ) := [[w38,w28,w51,w59,w106,w64],[w24,w38,w28,w59,w106,w64],[w24,w38,w28,w51,w59,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h7 : b7.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b8 : List (List ℕ) := [[w5,w38,w28,w24,w51,w64,w106],[w38,w28,w24,w51,w64,w120],[w38,w28,w24,w51,w64,w106,w120]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h8 : b8.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b9 : List (List ℕ) := [[w38,w28,w24,w46,w51,w64,w106],[w38,w28,w24,w51,w64,w68,w106],[w20,w24,w28,w38,w51,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h9 : b9.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b10 : List (List ℕ) := [[w24,w28,w29,w38,w51,w106,w64],[w18,w28,w38,w51,w24,w64,w106],[w38,w51,w24,w64,w106,w112]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h10 : b10.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b11 : List (List ℕ) := [[w28,w38,w51,w24,w64,w106,w112],[w8,w28,w38,w51,w24,w64,w106],[w38,w51,w24,w81,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h11 : b11.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b12 : List (List ℕ) := [[w28,w38,w51,w24,w81,w106],[w38,w51,w24,w64,w81,w106],[w28,w38,w51,w24,w64,w81,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h12 : b12.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b13 : List (List ℕ) := [[w24,w38,w51,w28,w64,w113],[w38,w51,w28,w64,w106,w113],[w24,w38,w51,w28,w64,w106,w113]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h13 : b13.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b14 : List (List ℕ) := [[w24,w38,w51,w28,w77,w106],[w38,w51,w28,w64,w77,w106],[w24,w38,w51,w28,w64,w77,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h14 : b14.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b15 : List (List ℕ) := [[w38,w51,w28,w24,w106,w124],[w38,w51,w28,w24,w64,w124],[w38,w51,w28,w24,w64,w106,w124]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h15 : b15.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b16 : List (List ℕ) := [[w51,w28,w24,w106,w64,w161],[w38,w51,w28,w24,w106,w64,w161],[w38,w28,w24,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h16 : b16.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b17 : List (List ℕ) := [[w38,w28,w24,w51,w106,w64,w152],[w38,w51,w24,w106,w64,w168],[w28,w38,w51,w24,w106,w64,w168]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h17 : b17.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b18 : List (List ℕ) := [[w38,w51,w28,w106,w64,w170],[w24,w38,w51,w28,w106,w64,w170],[w38,w51,w28,w24,w64,w95]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h18 : b18.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b19 : List (List ℕ) := [[w38,w51,w28,w24,w64,w95,w106],[w38,w51,w28,w24,w106,w143],[w38,w51,w28,w24,w64,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h19 : b19.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b20 : List (List ℕ) := [[w38,w71,w131,w24,w106,w64],[w51,w71,w131,w24,w106,w64],[w38,w51,w71,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h20 : b20.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b21 : List (List ℕ) := [[w38,w51,w24,w106,w64,w147],[w51,w24,w106,w64,w131,w147],[w38,w51,w24,w106,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h21 : b21.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b22 : List (List ℕ) := [[w1,w24,w38,w51,w131,w106,w64],[w38,w44,w51,w131,w106,w64],[w24,w38,w44,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h22 : b22.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b23 : List (List ℕ) := [[w14,w38,w51,w106,w131,w24,w64],[w51,w106,w116,w131,w24,w64],[w38,w51,w106,w116,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h23 : b23.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b24 : List (List ℕ) := [[w31,w38,w51,w64,w131,w24,w106],[w38,w51,w64,w73,w131,w24,w106],[w38,w24,w51,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h24 : b24.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b25 : List (List ℕ) := [[w38,w24,w106,w64,w131,w157],[w38,w24,w51,w106,w64,w131,w157],[w3,w24,w38,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h25 : b25.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b26 : List (List ℕ) := [[w38,w51,w59,w131,w106,w64],[w24,w38,w51,w59,w131,w106,w64],[w5,w38,w51,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h26 : b26.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b27 : List (List ℕ) := [[w38,w51,w120,w131,w24,w64],[w38,w51,w106,w120,w131,w24,w64],[w38,w46,w51,w64,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h27 : b27.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b28 : List (List ℕ) := [[w38,w51,w64,w68,w131,w24,w106],[w9,w24,w38,w51,w106,w64,w131],[w24,w38,w51,w106,w64,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h28 : b28.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b29 : List (List ℕ) := [[w38,w51,w24,w64,w99,w106,w131],[w38,w51,w24,w64,w138],[w38,w51,w24,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h29 : b29.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b30 : List (List ℕ) := [[w38,w51,w24,w64,w106,w138],[w38,w51,w24,w64,w106,w131,w138],[w12,w38,w51,w24,w64,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h30 : b30.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b31 : List (List ℕ) := [[w38,w51,w24,w64,w106,w166],[w38,w51,w24,w64,w106,w131,w166],[w24,w38,w51,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h31 : b31.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b32 : List (List ℕ) := [[w38,w51,w106,w113,w131,w64],[w24,w38,w51,w106,w113,w131,w64],[w24,w38,w51,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h32 : b32.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b33 : List (List ℕ) := [[w38,w51,w64,w77,w131,w106],[w24,w38,w51,w64,w77,w131,w106],[w38,w51,w106,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h33 : b33.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b34 : List (List ℕ) := [[w38,w51,w64,w124,w131,w24],[w38,w51,w64,w106,w124,w131,w24],[w51,w131,w24,w106,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h34 : b34.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b35 : List (List ℕ) := [[w38,w51,w131,w24,w106,w64,w161],[w38,w131,w24,w106,w64,w152],[w38,w51,w131,w24,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h35 : b35.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b36 : List (List ℕ) := [[w38,w51,w24,w82,w106,w64],[w38,w51,w24,w82,w106,w64,w131],[w38,w51,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h36 : b36.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b37 : List (List ℕ) := [[w24,w38,w51,w131,w106,w64,w170],[w38,w51,w95,w131,w24,w64],[w38,w51,w95,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h37 : b37.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b38 : List (List ℕ) := [[w38,w51,w131,w24,w106,w143],[w38,w51,w64,w131,w24,w106,w143],[w38,w45,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h38 : b38.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b39 : List (List ℕ) := [[w28,w45,w131,w24,w106,w64],[w28,w38,w45,w131,w24,w106,w64],[w28,w24,w38,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h39 : b39.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b40 : List (List ℕ) := [[w28,w24,w106,w64,w131,w147],[w28,w24,w38,w106,w64,w131,w147],[w1,w24,w28,w38,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h40 : b40.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b41 : List (List ℕ) := [[w28,w44,w131,w106,w64],[w28,w38,w44,w131,w106,w64],[w24,w28,w44,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h41 : b41.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b42 : List (List ℕ) := [[w24,w28,w38,w44,w131,w106,w64],[w14,w28,w106,w131,w24,w64],[w14,w28,w38,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h42 : b42.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b43 : List (List ℕ) := [[w28,w38,w106,w116,w131,w24,w64],[w28,w31,w38,w64,w131,w24,w106],[w28,w64,w73,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h43 : b43.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b44 : List (List ℕ) := [[w28,w38,w64,w73,w131,w24,w106],[w28,w38,w24,w106,w64,w141],[w38,w24,w106,w64,w131,w141]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h44 : b44.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b45 : List (List ℕ) := [[w28,w38,w24,w106,w64,w131,w141],[w20,w24,w28,w38,w131,w106,w64],[w24,w28,w29,w38,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h45 : b45.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b46 : List (List ℕ) := [[w18,w28,w38,w106,w131,w24,w64],[w28,w38,w106,w112,w131,w24,w64],[w8,w28,w38,w64,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h46 : b46.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b47 : List (List ℕ) := [[w28,w38,w81,w131,w24,w106],[w28,w38,w64,w81,w131,w24,w106],[w9,w24,w38,w28,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h47 : b47.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b48 : List (List ℕ) := [[w24,w38,w28,w106,w64,w139],[w24,w38,w28,w106,w64,w131,w139],[w38,w28,w24,w64,w99,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h48 : b48.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b49 : List (List ℕ) := [[w38,w28,w24,w64,w131,w138],[w38,w28,w24,w64,w106,w131,w138],[w12,w38,w28,w24,w64,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h49 : b49.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b50 : List (List ℕ) := [[w38,w28,w24,w64,w106,w131,w166],[w24,w38,w28,w113,w131,w64],[w38,w28,w106,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h50 : b50.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b51 : List (List ℕ) := [[w24,w38,w28,w106,w113,w131,w64],[w24,w38,w28,w77,w131,w106],[w38,w28,w64,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h51 : b51.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b52 : List (List ℕ) := [[w24,w38,w28,w64,w77,w131,w106],[w38,w28,w106,w124,w131,w24],[w38,w28,w64,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h52 : b52.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b53 : List (List ℕ) := [[w38,w28,w64,w106,w124,w131,w24],[w28,w131,w24,w106,w64,w161],[w28,w38,w131,w24,w106,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h53 : b53.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b54 : List (List ℕ) := [[w38,w131,w24,w106,w64,w168],[w28,w38,w131,w24,w106,w64,w168],[w38,w28,w24,w82,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h54 : b54.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b55 : List (List ℕ) := [[w38,w28,w24,w82,w106,w64,w131],[w38,w28,w131,w106,w64,w170],[w24,w38,w28,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h55 : b55.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b56 : List (List ℕ) := [[w38,w28,w95,w131,w24,w64],[w38,w28,w95,w106,w131,w24,w64],[w38,w28,w131,w24,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h56 : b56.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b57 : List (List ℕ) := [[w38,w28,w64,w131,w24,w106,w143],[w51,w60,w131,w24,w106,w64],[w28,w60,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h57 : b57.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b58 : List (List ℕ) := [[w28,w51,w60,w131,w24,w106,w64],[w28,w24,w51,w106,w64,w157],[w28,w24,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h58 : b58.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b59 : List (List ℕ) := [[w28,w24,w51,w106,w64,w131,w157],[w3,w24,w28,w51,w131,w106,w64],[w28,w59,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h59 : b59.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b60 : List (List ℕ) := [[w28,w51,w59,w131,w106,w64],[w24,w28,w59,w131,w106,w64],[w24,w28,w51,w59,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h60 : b60.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b61 : List (List ℕ) := [[w5,w28,w106,w131,w24,w64],[w5,w28,w51,w106,w131,w24,w64],[w28,w51,w120,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h61 : b61.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b62 : List (List ℕ) := [[w28,w51,w106,w120,w131,w24,w64],[w28,w46,w51,w64,w131,w24,w106],[w28,w64,w68,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h62 : b62.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b63 : List (List ℕ) := [[w28,w51,w64,w68,w131,w24,w106],[w28,w51,w24,w106,w64,w141],[w51,w24,w106,w64,w131,w141]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h63 : b63.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b64 : List (List ℕ) := [[w28,w51,w24,w106,w64,w131,w141],[w20,w24,w28,w51,w131,w106,w64],[w24,w28,w29,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h64 : b64.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b65 : List (List ℕ) := [[w18,w28,w51,w106,w131,w24,w64],[w51,w106,w112,w131,w24,w64],[w28,w51,w106,w112,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h65 : b65.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b66 : List (List ℕ) := [[w8,w28,w51,w64,w131,w24,w106],[w28,w51,w81,w131,w24,w106],[w28,w51,w64,w81,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h66 : b66.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b67 : List (List ℕ) := [[w9,w24,w51,w28,w106,w64,w131],[w24,w51,w28,w106,w64,w139],[w24,w51,w28,w106,w64,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h67 : b67.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b68 : List (List ℕ) := [[w51,w28,w24,w64,w99,w106,w131],[w51,w28,w24,w64,w138],[w51,w28,w24,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h68 : b68.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b69 : List (List ℕ) := [[w51,w28,w24,w64,w106,w138],[w51,w28,w24,w64,w106,w131,w138],[w12,w51,w28,w24,w64,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h69 : b69.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b70 : List (List ℕ) := [[w51,w28,w24,w64,w106,w131,w166],[w24,w51,w28,w113,w131,w64],[w51,w28,w106,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h70 : b70.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b71 : List (List ℕ) := [[w24,w51,w28,w106,w113,w131,w64],[w24,w51,w28,w77,w131,w106],[w51,w28,w64,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h71 : b71.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b72 : List (List ℕ) := [[w24,w51,w28,w64,w77,w131,w106],[w51,w28,w106,w124,w131,w24],[w51,w28,w64,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h72 : b72.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b73 : List (List ℕ) := [[w51,w28,w64,w106,w124,w131,w24],[w28,w131,w24,w106,w64,w152],[w28,w51,w131,w24,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h73 : b73.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b74 : List (List ℕ) := [[w51,w131,w24,w106,w64,w168],[w28,w51,w131,w24,w106,w64,w168],[w51,w28,w24,w82,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h74 : b74.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b75 : List (List ℕ) := [[w51,w28,w24,w82,w106,w64,w131],[w51,w28,w131,w106,w64,w170],[w24,w51,w28,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h75 : b75.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b76 : List (List ℕ) := [[w51,w28,w95,w131,w24,w64],[w51,w28,w95,w106,w131,w24,w64],[w51,w28,w131,w24,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h76 : b76.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b77 : List (List ℕ) := [[w51,w28,w64,w131,w24,w106,w143],[w28,w38,w71,w131,w24,w106,w64],[w28,w51,w71,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h77 : b77.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b78 : List (List ℕ) := [[w38,w45,w51,w131,w24,w106,w64],[w28,w45,w51,w131,w24,w106,w64],[w38,w51,w28,w24,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h78 : b78.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b79 : List (List ℕ) := [[w51,w28,w24,w106,w64,w131,w147],[w1,w24,w51,w28,w131,w106,w64],[w44,w51,w28,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h79 : b79.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b80 : List (List ℕ) := [[w38,w44,w51,w28,w131,w106,w64],[w24,w44,w51,w28,w131,w106,w64],[w14,w51,w28,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h80 : b80.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b81 : List (List ℕ) := [[w51,w28,w106,w116,w131,w24,w64],[w31,w51,w28,w64,w131,w24,w106],[w51,w28,w64,w73,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h81 : b81.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b82 : List (List ℕ) := [[w38,w51,w60,w131,w24,w106,w64],[w28,w38,w60,w131,w24,w106,w64],[w38,w28,w24,w51,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h82 : b82.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b83 : List (List ℕ) := [[w38,w28,w24,w106,w64,w131,w157],[w3,w24,w38,w28,w131,w106,w64],[w38,w28,w59,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h83 : b83.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b84 : List (List ℕ) := [[w38,w28,w51,w59,w131,w106,w64],[w24,w38,w28,w59,w131,w106,w64],[w5,w38,w28,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h84 : b84.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b85 : List (List ℕ) := [[w38,w28,w120,w131,w24,w64],[w38,w28,w51,w120,w131,w24,w64],[w38,w28,w106,w120,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h85 : b85.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b86 : List (List ℕ) := [[w38,w28,w46,w64,w131,w24,w106],[w38,w28,w64,w68,w131,w24,w106],[w28,w38,w51,w24,w106,w64,w141]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h86 : b86.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b87 : List (List ℕ) := [[w38,w51,w24,w106,w64,w131,w141],[w20,w24,w38,w51,w131,w106,w64],[w24,w29,w38,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h87 : b87.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b88 : List (List ℕ) := [[w18,w38,w51,w106,w131,w24,w64],[w38,w51,w106,w112,w131,w24,w64],[w8,w38,w51,w64,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h88 : b88.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b89 : List (List ℕ) := [[w38,w51,w81,w131,w24,w106],[w28,w38,w51,w81,w131,w24,w106],[w38,w51,w64,w81,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h89 : b89.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b90 : List (List ℕ) := [[w9,w24,w38,w51,w28,w106,w64],[w24,w38,w51,w28,w106,w64,w139],[w38,w51,w28,w24,w64,w99,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h90 : b90.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b91 : List (List ℕ) := [[w38,w51,w28,w24,w64,w138],[w38,w51,w28,w24,w64,w131,w138],[w38,w51,w28,w24,w64,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h91 : b91.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b92 : List (List ℕ) := [[w12,w38,w51,w28,w24,w64,w106],[w38,w51,w28,w24,w64,w106,w166],[w24,w38,w51,w28,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h92 : b92.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b93 : List (List ℕ) := [[w38,w51,w28,w106,w113,w131,w64],[w24,w38,w51,w28,w77,w131,w106],[w38,w51,w28,w64,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h93 : b93.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b94 : List (List ℕ) := [[w24,w38,w51,w28,w64,w77,w131,w106],[w38,w51,w28,w106,w124,w131,w24],[w38,w51,w28,w64,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h94 : b94.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b95 : List (List ℕ) := [[w51,w28,w131,w24,w106,w64,w161],[w38,w28,w131,w24,w106,w64,w152],[w38,w51,w131,w24,w106,w64,w168]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h95 : b95.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b96 : List (List ℕ) := [[w38,w51,w28,w24,w82,w106,w64],[w38,w51,w28,w131,w106,w64,w170],[w38,w51,w28,w95,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h96 : b96.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b97 : List (List ℕ) := [[w38,w51,w28,w131,w24,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h97 : b97.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def p0 := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19
lemma hp0 : p0.all (fun w => !nopt 8 w) = true := by
  simp only [p0, List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, Bool.and_self]
def p1 := b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39
lemma hp1 : p1.all (fun w => !nopt 8 w) = true := by
  simp only [p1, List.all_append, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, Bool.and_self]
def p2 := b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59
lemma hp2 : p2.all (fun w => !nopt 8 w) = true := by
  simp only [p2, List.all_append, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, Bool.and_self]
def p3 := b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79
lemma hp3 : p3.all (fun w => !nopt 8 w) = true := by
  simp only [p3, List.all_append, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, Bool.and_self]
def p4 := b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95 ++ b96 ++ b97
lemma hp4 : p4.all (fun w => !nopt 8 w) = true := by
  simp only [p4, List.all_append, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, Bool.and_self]
def pool := p0 ++ p1 ++ p2 ++ p3 ++ p4
lemma pool_ok : pool.all (fun w => !nopt 8 w) = true := by
  simp only [pool, List.all_append, hp0, hp1, hp2, hp3, hp4, Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma covered : expand 8 ROOTS = pool := by decide +kernel
set_option maxRecDepth 100000 in
lemma roots_ok : ROOTS.all (fun w => !nopt 9 w) = true := by
  apply expand_refute 7 ROOTS (by decide +kernel)
  rw [covered]
  exact pool_ok
end CaseYN

namespace CaseNY
def INP2P : List ℕ := [0x40404198000007f,0x808094000007f80,0x334320847f000000,0x114100840007818f,0x90422007000670,0x2222b40a80007800,0xc0c095178f80000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (9 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (9 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 9 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot
def b0 : List (List ℕ) := [[w38,w71,w131,w86,w24,w106],[w51,w71,w131,w86,w24,w106],[w38,w51,w71,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h0 : b0.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b1 : List (List ℕ) := [[w38,w51,w86,w24,w106,w147],[w51,w86,w24,w106,w131,w147],[w38,w51,w86,w24,w106,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h1 : b1.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b2 : List (List ℕ) := [[w0,w38,w51,w86,w131,w24,w106],[w51,w86,w90,w131,w24,w106],[w38,w51,w86,w90,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h2 : b2.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b3 : List (List ℕ) := [[w1,w24,w38,w51,w131,w86,w106],[w24,w38,w44,w51,w131,w86,w106],[w14,w38,w51,w106,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h3 : b3.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b4 : List (List ℕ) := [[w51,w116,w131,w86,w24],[w38,w51,w116,w131,w86,w24],[w51,w106,w116,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4 : b4.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b5 : List (List ℕ) := [[w38,w51,w106,w116,w131,w86,w24],[w38,w51,w86,w24,w106,w157],[w38,w86,w24,w106,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h5 : b5.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b6 : List (List ℕ) := [[w38,w51,w86,w24,w106,w131,w157],[w2,w38,w51,w86,w131,w24,w106],[w38,w86,w92,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h6 : b6.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b7 : List (List ℕ) := [[w38,w51,w86,w92,w131,w24,w106],[w3,w24,w38,w51,w131,w86,w106],[w24,w38,w51,w59,w131,w86,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h7 : b7.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b8 : List (List ℕ) := [[w5,w38,w51,w106,w131,w86,w24],[w38,w51,w106,w120,w131,w86,w24],[w38,w51,w24,w85,w86,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h8 : b8.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b9 : List (List ℕ) := [[w38,w51,w24,w86,w106,w131,w135],[w9,w24,w38,w51,w86,w106,w131],[w38,w51,w86,w106,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h9 : b9.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b10 : List (List ℕ) := [[w24,w38,w51,w86,w106,w131,w139],[w38,w51,w86,w24,w99,w106,w131],[w38,w51,w86,w24,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h10 : b10.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b11 : List (List ℕ) := [[w38,w51,w86,w24,w106,w131,w138],[w38,w51,w86,w88,w131,w106],[w24,w38,w51,w88,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h11 : b11.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b12 : List (List ℕ) := [[w24,w38,w51,w86,w88,w131,w106],[w38,w51,w86,w131,w24,w137],[w38,w51,w106,w131,w24,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h12 : b12.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b13 : List (List ℕ) := [[w38,w51,w86,w106,w131,w24,w137],[w24,w38,w51,w113,w131,w86],[w38,w51,w106,w113,w131,w86]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h13 : b13.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b14 : List (List ℕ) := [[w24,w38,w51,w106,w113,w131,w86],[w51,w131,w86,w24,w106,w161],[w38,w51,w131,w86,w24,w106,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h14 : b14.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b15 : List (List ℕ) := [[w38,w131,w86,w24,w106,w152],[w38,w51,w131,w86,w24,w106,w152],[w38,w51,w82,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h15 : b15.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b16 : List (List ℕ) := [[w38,w51,w82,w86,w24,w106,w131],[w38,w51,w128,w131,w24,w106],[w38,w51,w86,w128,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h16 : b16.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b17 : List (List ℕ) := [[w38,w51,w131,w86,w106,w170],[w24,w38,w51,w131,w86,w106,w170],[w38,w51,w95,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h17 : b17.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b18 : List (List ℕ) := [[w38,w51,w95,w106,w131,w86,w24],[w38,w71,w131,w86,w24,w64],[w51,w71,w131,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h18 : b18.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b19 : List (List ℕ) := [[w38,w51,w71,w131,w86,w24,w64],[w38,w51,w86,w24,w64,w147],[w51,w86,w24,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h19 : b19.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b20 : List (List ℕ) := [[w38,w51,w86,w24,w64,w131,w147],[w0,w38,w51,w86,w131,w24,w64],[w51,w86,w90,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h20 : b20.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b21 : List (List ℕ) := [[w38,w51,w86,w90,w131,w24,w64],[w1,w24,w38,w51,w131,w86,w64],[w24,w38,w44,w51,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h21 : b21.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b22 : List (List ℕ) := [[w31,w38,w51,w64,w131,w86,w24],[w38,w51,w73,w131,w86,w24],[w38,w51,w64,w73,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h22 : b22.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b23 : List (List ℕ) := [[w38,w51,w86,w24,w64,w157],[w38,w86,w24,w64,w131,w157],[w38,w51,w86,w24,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h23 : b23.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b24 : List (List ℕ) := [[w2,w38,w51,w86,w131,w24,w64],[w38,w92,w131,w24,w64],[w38,w51,w92,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h24 : b24.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b25 : List (List ℕ) := [[w38,w86,w92,w131,w24,w64],[w38,w51,w86,w92,w131,w24,w64],[w3,w24,w38,w51,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h25 : b25.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b26 : List (List ℕ) := [[w38,w51,w59,w131,w86,w64],[w24,w38,w51,w59,w131,w86,w64],[w38,w46,w51,w64,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h26 : b26.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b27 : List (List ℕ) := [[w38,w51,w64,w68,w131,w86,w24],[w38,w51,w24,w64,w85,w86,w131],[w38,w51,w24,w64,w131,w135]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h27 : b27.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b28 : List (List ℕ) := [[w38,w51,w24,w64,w86,w131,w135],[w9,w24,w38,w51,w86,w64,w131],[w24,w38,w51,w86,w64,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h28 : b28.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b29 : List (List ℕ) := [[w12,w38,w51,w64,w86,w24,w131],[w38,w51,w64,w86,w24,w166],[w38,w51,w64,w86,w24,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h29 : b29.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b30 : List (List ℕ) := [[w38,w51,w86,w88,w131,w64],[w24,w38,w51,w88,w131,w64],[w24,w38,w51,w86,w88,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h30 : b30.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b31 : List (List ℕ) := [[w38,w51,w86,w94,w131,w24],[w38,w51,w64,w94,w131,w24],[w38,w51,w64,w86,w94,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h31 : b31.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b32 : List (List ℕ) := [[w24,w38,w51,w77,w131,w86],[w38,w51,w64,w77,w131,w86],[w24,w38,w51,w64,w77,w131,w86]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h32 : b32.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b33 : List (List ℕ) := [[w51,w131,w86,w24,w64,w161],[w38,w51,w131,w86,w24,w64,w161],[w38,w131,w86,w24,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h33 : b33.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b34 : List (List ℕ) := [[w38,w51,w131,w86,w24,w64,w152],[w38,w51,w82,w86,w24,w64],[w38,w51,w82,w86,w24,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h34 : b34.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b35 : List (List ℕ) := [[w38,w51,w128,w131,w24,w64],[w38,w51,w86,w128,w131,w24,w64],[w38,w51,w131,w86,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h35 : b35.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b36 : List (List ℕ) := [[w24,w38,w51,w131,w86,w64,w170],[w38,w51,w131,w86,w24,w143],[w38,w51,w64,w131,w86,w24,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h36 : b36.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b37 : List (List ℕ) := [[w38,w71,w131,w86,w106,w64],[w51,w71,w131,w86,w106,w64],[w38,w51,w71,w131,w86,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h37 : b37.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b38 : List (List ℕ) := [[w38,w51,w86,w106,w64,w147],[w51,w86,w106,w64,w131,w147],[w38,w51,w86,w106,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h38 : b38.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b39 : List (List ℕ) := [[w0,w38,w51,w86,w131,w106,w64],[w51,w90,w131,w106,w64],[w38,w51,w90,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h39 : b39.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b40 : List (List ℕ) := [[w51,w86,w90,w131,w106,w64],[w38,w51,w86,w90,w131,w106,w64],[w14,w38,w51,w106,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h40 : b40.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b41 : List (List ℕ) := [[w51,w106,w116,w131,w86,w64],[w38,w51,w106,w116,w131,w86,w64],[w31,w38,w51,w64,w131,w86,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h41 : b41.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b42 : List (List ℕ) := [[w38,w51,w64,w73,w131,w86,w106],[w38,w51,w86,w106,w64,w157],[w38,w86,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h42 : b42.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b43 : List (List ℕ) := [[w38,w51,w86,w106,w64,w131,w157],[w2,w38,w51,w86,w131,w106,w64],[w38,w92,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h43 : b43.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b44 : List (List ℕ) := [[w38,w51,w92,w131,w106,w64],[w38,w86,w92,w131,w106,w64],[w38,w51,w86,w92,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h44 : b44.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b45 : List (List ℕ) := [[w5,w38,w51,w106,w131,w86,w64],[w38,w51,w120,w131,w86,w64],[w38,w51,w106,w120,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h45 : b45.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b46 : List (List ℕ) := [[w38,w46,w51,w64,w131,w86,w106],[w38,w51,w64,w68,w131,w86,w106],[w38,w51,w85,w86,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h46 : b46.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b47 : List (List ℕ) := [[w38,w51,w86,w106,w64,w131,w135],[w38,w51,w86,w64,w99,w106,w131],[w38,w51,w86,w64,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h47 : b47.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b48 : List (List ℕ) := [[w38,w51,w86,w64,w106,w131,w138],[w12,w38,w51,w64,w86,w106,w131],[w38,w51,w86,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h48 : b48.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b49 : List (List ℕ) := [[w38,w51,w86,w106,w131,w166],[w38,w51,w64,w86,w106,w166],[w38,w51,w64,w86,w106,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h49 : b49.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b50 : List (List ℕ) := [[w38,w51,w86,w131,w64,w137],[w38,w51,w106,w131,w64,w137],[w38,w51,w86,w106,w131,w64,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h50 : b50.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b51 : List (List ℕ) := [[w38,w51,w86,w94,w131,w106],[w38,w51,w64,w94,w131,w106],[w38,w51,w64,w86,w94,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h51 : b51.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b52 : List (List ℕ) := [[w38,w51,w106,w124,w131,w86],[w38,w51,w64,w124,w131,w86],[w38,w51,w64,w106,w124,w131,w86]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h52 : b52.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b53 : List (List ℕ) := [[w51,w131,w86,w106,w64,w161],[w38,w51,w131,w86,w106,w64,w161],[w38,w131,w86,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h53 : b53.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b54 : List (List ℕ) := [[w38,w51,w131,w86,w106,w64,w152],[w38,w51,w82,w86,w106,w64],[w38,w51,w82,w86,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h54 : b54.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b55 : List (List ℕ) := [[w38,w51,w128,w131,w106,w64],[w38,w51,w86,w128,w131,w106,w64],[w38,w51,w95,w131,w86,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h55 : b55.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b56 : List (List ℕ) := [[w38,w51,w95,w106,w131,w86,w64],[w38,w51,w131,w86,w106,w143],[w38,w51,w64,w131,w86,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h56 : b56.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b57 : List (List ℕ) := [[w38,w71,w131,w24,w106,w64],[w51,w71,w131,w24,w106,w64],[w38,w51,w71,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h57 : b57.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b58 : List (List ℕ) := [[w38,w51,w24,w106,w64,w147],[w51,w24,w106,w64,w131,w147],[w38,w51,w24,w106,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h58 : b58.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b59 : List (List ℕ) := [[w1,w24,w38,w51,w131,w106,w64],[w38,w44,w51,w131,w106,w64],[w24,w38,w44,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h59 : b59.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b60 : List (List ℕ) := [[w14,w38,w51,w106,w131,w24,w64],[w51,w106,w116,w131,w24,w64],[w38,w51,w106,w116,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h60 : b60.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b61 : List (List ℕ) := [[w31,w38,w51,w64,w131,w24,w106],[w38,w51,w64,w73,w131,w24,w106],[w38,w24,w51,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h61 : b61.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b62 : List (List ℕ) := [[w38,w24,w106,w64,w131,w157],[w38,w24,w51,w106,w64,w131,w157],[w3,w24,w38,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h62 : b62.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b63 : List (List ℕ) := [[w38,w51,w59,w131,w106,w64],[w24,w38,w51,w59,w131,w106,w64],[w5,w38,w51,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h63 : b63.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b64 : List (List ℕ) := [[w38,w51,w120,w131,w24,w64],[w38,w51,w106,w120,w131,w24,w64],[w38,w46,w51,w64,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h64 : b64.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b65 : List (List ℕ) := [[w38,w51,w64,w68,w131,w24,w106],[w9,w24,w38,w51,w106,w64,w131],[w24,w38,w51,w106,w64,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h65 : b65.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b66 : List (List ℕ) := [[w38,w51,w24,w64,w99,w106,w131],[w38,w51,w24,w64,w138],[w38,w51,w24,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h66 : b66.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b67 : List (List ℕ) := [[w38,w51,w24,w64,w106,w138],[w38,w51,w24,w64,w106,w131,w138],[w12,w38,w51,w24,w64,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h67 : b67.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b68 : List (List ℕ) := [[w38,w51,w24,w64,w106,w166],[w38,w51,w24,w64,w106,w131,w166],[w24,w38,w51,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h68 : b68.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b69 : List (List ℕ) := [[w38,w51,w106,w113,w131,w64],[w24,w38,w51,w106,w113,w131,w64],[w24,w38,w51,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h69 : b69.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b70 : List (List ℕ) := [[w38,w51,w64,w77,w131,w106],[w24,w38,w51,w64,w77,w131,w106],[w38,w51,w106,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h70 : b70.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b71 : List (List ℕ) := [[w38,w51,w64,w124,w131,w24],[w38,w51,w64,w106,w124,w131,w24],[w51,w131,w24,w106,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h71 : b71.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b72 : List (List ℕ) := [[w38,w51,w131,w24,w106,w64,w161],[w38,w131,w24,w106,w64,w152],[w38,w51,w131,w24,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h72 : b72.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b73 : List (List ℕ) := [[w38,w51,w24,w82,w106,w64],[w38,w51,w24,w82,w106,w64,w131],[w38,w51,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h73 : b73.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b74 : List (List ℕ) := [[w24,w38,w51,w131,w106,w64,w170],[w38,w51,w95,w131,w24,w64],[w38,w51,w95,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h74 : b74.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b75 : List (List ℕ) := [[w38,w51,w131,w24,w106,w143],[w38,w51,w64,w131,w24,w106,w143],[w38,w71,w131,w86,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h75 : b75.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b76 : List (List ℕ) := [[w51,w71,w131,w86,w24,w106,w64],[w38,w51,w86,w24,w106,w64,w147],[w51,w86,w24,w106,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h76 : b76.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b77 : List (List ℕ) := [[w0,w38,w51,w131,w24,w106,w64],[w51,w90,w131,w24,w106,w64],[w38,w51,w90,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h77 : b77.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b78 : List (List ℕ) := [[w51,w86,w90,w131,w24,w106,w64],[w1,w38,w51,w131,w86,w106,w64],[w38,w44,w51,w131,w86,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h78 : b78.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b79 : List (List ℕ) := [[w14,w38,w51,w131,w86,w24,w64],[w51,w116,w131,w86,w24,w64],[w38,w51,w116,w131,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h79 : b79.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b80 : List (List ℕ) := [[w51,w106,w116,w131,w86,w24,w64],[w31,w38,w51,w131,w86,w24,w106],[w38,w51,w73,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h80 : b80.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b81 : List (List ℕ) := [[w38,w51,w86,w24,w106,w64,w157],[w38,w86,w24,w106,w64,w131,w157],[w2,w38,w51,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h81 : b81.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b82 : List (List ℕ) := [[w38,w92,w131,w24,w106,w64],[w38,w51,w92,w131,w24,w106,w64],[w38,w86,w92,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h82 : b82.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b83 : List (List ℕ) := [[w3,w38,w51,w131,w86,w106,w64],[w38,w51,w59,w131,w86,w106,w64],[w5,w38,w51,w131,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h83 : b83.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b84 : List (List ℕ) := [[w38,w51,w120,w131,w86,w24,w64],[w38,w46,w51,w131,w86,w24,w106],[w38,w51,w68,w131,w86,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h84 : b84.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b85 : List (List ℕ) := [[w38,w51,w24,w85,w106,w64,w131],[w38,w51,w24,w106,w64,w131,w135],[w9,w38,w51,w86,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h85 : b85.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b86 : List (List ℕ) := [[w38,w51,w86,w106,w64,w131,w139],[w38,w51,w86,w24,w64,w99,w131],[w38,w51,w86,w24,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h86 : b86.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b87 : List (List ℕ) := [[w38,w51,w86,w24,w64,w131,w138],[w38,w51,w86,w24,w64,w106,w138],[w12,w38,w51,w86,w24,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h87 : b87.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b88 : List (List ℕ) := [[w38,w51,w86,w24,w106,w166],[w38,w51,w86,w24,w106,w131,w166],[w38,w51,w64,w86,w24,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h88 : b88.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b89 : List (List ℕ) := [[w38,w51,w86,w88,w131,w106,w64],[w24,w38,w51,w88,w131,w106,w64],[w38,w51,w86,w131,w24,w64,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h89 : b89.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b90 : List (List ℕ) := [[w38,w51,w106,w131,w24,w64,w137],[w38,w51,w86,w94,w131,w24,w106],[w38,w51,w64,w94,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h90 : b90.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b91 : List (List ℕ) := [[w24,w38,w51,w113,w131,w86,w64],[w38,w51,w106,w113,w131,w86,w64],[w24,w38,w51,w77,w131,w86,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h91 : b91.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b92 : List (List ℕ) := [[w38,w51,w64,w77,w131,w86,w106],[w38,w51,w106,w124,w131,w86,w24],[w38,w51,w64,w124,w131,w86,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h92 : b92.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b93 : List (List ℕ) := [[w51,w131,w86,w24,w106,w64,w161],[w38,w131,w86,w24,w106,w64,w152],[w38,w51,w82,w86,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h93 : b93.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b94 : List (List ℕ) := [[w38,w51,w128,w131,w24,w106,w64],[w38,w51,w131,w86,w106,w64,w170],[w38,w51,w95,w131,w86,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h94 : b94.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b95 : List (List ℕ) := [[w38,w51,w131,w86,w24,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h95 : b95.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def p0 := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19
lemma hp0 : p0.all (fun w => !nopt 8 w) = true := by
  simp only [p0, List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, Bool.and_self]
def p1 := b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27 ++ b28 ++ b29 ++ b30 ++ b31 ++ b32 ++ b33 ++ b34 ++ b35 ++ b36 ++ b37 ++ b38 ++ b39
lemma hp1 : p1.all (fun w => !nopt 8 w) = true := by
  simp only [p1, List.all_append, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, Bool.and_self]
def p2 := b40 ++ b41 ++ b42 ++ b43 ++ b44 ++ b45 ++ b46 ++ b47 ++ b48 ++ b49 ++ b50 ++ b51 ++ b52 ++ b53 ++ b54 ++ b55 ++ b56 ++ b57 ++ b58 ++ b59
lemma hp2 : p2.all (fun w => !nopt 8 w) = true := by
  simp only [p2, List.all_append, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, Bool.and_self]
def p3 := b60 ++ b61 ++ b62 ++ b63 ++ b64 ++ b65 ++ b66 ++ b67 ++ b68 ++ b69 ++ b70 ++ b71 ++ b72 ++ b73 ++ b74 ++ b75 ++ b76 ++ b77 ++ b78 ++ b79
lemma hp3 : p3.all (fun w => !nopt 8 w) = true := by
  simp only [p3, List.all_append, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, Bool.and_self]
def p4 := b80 ++ b81 ++ b82 ++ b83 ++ b84 ++ b85 ++ b86 ++ b87 ++ b88 ++ b89 ++ b90 ++ b91 ++ b92 ++ b93 ++ b94 ++ b95
lemma hp4 : p4.all (fun w => !nopt 8 w) = true := by
  simp only [p4, List.all_append, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, Bool.and_self]
def pool := p0 ++ p1 ++ p2 ++ p3 ++ p4
lemma pool_ok : pool.all (fun w => !nopt 8 w) = true := by
  simp only [pool, List.all_append, hp0, hp1, hp2, hp3, hp4, Bool.and_self]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma covered : expand 8 ROOTS = pool := by decide +kernel
set_option maxRecDepth 100000 in
lemma roots_ok : ROOTS.all (fun w => !nopt 9 w) = true := by
  apply expand_refute 7 ROOTS (by decide +kernel)
  rw [covered]
  exact pool_ok
end CaseNY

namespace CaseNN
def INP2P : List ℕ := [0x40404198000007f,0x808094000007f80,0x334320847f000000,0x90422007000670,0x2222b40a80007800,0xc0c095178f80000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot
def b0 : List (List ℕ) := [[w71,w24,w106,w64,w147],[w38,w71,w24,w106,w64,w147],[w71,w24,w106,w64,w131,w147],[w38,w71,w24,w106,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h0 : b0.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b1 : List (List ℕ) := [[w1,w24,w38,w71,w131,w106,w64],[w44,w71,w131,w106,w64],[w38,w44,w71,w131,w106,w64],[w24,w44,w71,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h1 : b1.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b2 : List (List ℕ) := [[w24,w38,w44,w71,w131,w106,w64],[w14,w71,w106,w131,w24,w64],[w14,w38,w71,w106,w131,w24,w64],[w38,w71,w106,w116,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h2 : b2.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b3 : List (List ℕ) := [[w31,w38,w64,w71,w131,w24,w106],[w64,w71,w73,w131,w24,w106],[w38,w64,w71,w73,w131,w24,w106],[w38,w24,w71,w106,w64,w168]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h3 : b3.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b4 : List (List ℕ) := [[w38,w24,w106,w64,w131,w168],[w38,w24,w71,w106,w64,w131,w168],[w4,w24,w38,w71,w131,w106,w64],[w38,w71,w79,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h4 : b4.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b5 : List (List ℕ) := [[w24,w38,w71,w79,w131,w106,w64],[w17,w38,w71,w106,w131,w24,w64],[w38,w71,w106,w123,w131,w24,w64],[w38,w61,w64,w71,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h5 : b5.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b6 : List (List ℕ) := [[w38,w64,w71,w74,w131,w24,w106],[w9,w24,w38,w71,w106,w64,w131],[w24,w38,w71,w106,w64,w131,w139],[w38,w71,w24,w64,w99,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h6 : b6.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b7 : List (List ℕ) := [[w38,w71,w24,w64,w138],[w38,w71,w24,w64,w131,w138],[w38,w71,w24,w64,w106,w138],[w38,w71,w24,w64,w106,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h7 : b7.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b8 : List (List ℕ) := [[w12,w38,w64,w71,w24,w106,w131],[w38,w64,w71,w24,w106,w166],[w38,w64,w71,w24,w106,w131,w166],[w24,w38,w71,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h8 : b8.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b9 : List (List ℕ) := [[w38,w71,w106,w113,w131,w64],[w24,w38,w71,w106,w113,w131,w64],[w24,w38,w71,w77,w131,w106],[w38,w64,w71,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h9 : b9.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b10 : List (List ℕ) := [[w24,w38,w64,w71,w77,w131,w106],[w38,w71,w106,w124,w131,w24],[w38,w64,w71,w124,w131,w24],[w38,w64,w71,w106,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h10 : b10.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b11 : List (List ℕ) := [[w71,w131,w24,w106,w64,w161],[w38,w71,w131,w24,w106,w64,w161],[w38,w131,w24,w106,w64,w141],[w38,w71,w131,w24,w106,w64,w141]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h11 : b11.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b12 : List (List ℕ) := [[w38,w71,w24,w82,w106,w64],[w38,w71,w24,w82,w106,w64,w131],[w38,w71,w131,w106,w64,w170],[w24,w38,w71,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h12 : b12.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b13 : List (List ℕ) := [[w38,w71,w95,w131,w24,w64],[w38,w71,w95,w106,w131,w24,w64],[w38,w71,w131,w24,w106,w143],[w38,w64,w71,w131,w24,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h13 : b13.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b14 : List (List ℕ) := [[w71,w24,w106,w64,w157],[w51,w71,w24,w106,w64,w157],[w71,w24,w106,w64,w131,w157],[w51,w71,w24,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h14 : b14.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b15 : List (List ℕ) := [[w3,w24,w51,w71,w131,w106,w64],[w59,w71,w131,w106,w64],[w51,w59,w71,w131,w106,w64],[w24,w59,w71,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h15 : b15.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b16 : List (List ℕ) := [[w24,w51,w59,w71,w131,w106,w64],[w5,w71,w106,w131,w24,w64],[w5,w51,w71,w106,w131,w24,w64],[w51,w71,w120,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h16 : b16.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b17 : List (List ℕ) := [[w51,w71,w106,w120,w131,w24,w64],[w46,w51,w64,w71,w131,w24,w106],[w64,w68,w71,w131,w24,w106],[w51,w64,w68,w71,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h17 : b17.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b18 : List (List ℕ) := [[w51,w24,w71,w106,w64,w168],[w51,w24,w106,w64,w131,w168],[w51,w24,w71,w106,w64,w131,w168],[w4,w24,w51,w71,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h18 : b18.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b19 : List (List ℕ) := [[w51,w71,w79,w131,w106,w64],[w24,w51,w71,w79,w131,w106,w64],[w17,w51,w71,w106,w131,w24,w64],[w51,w106,w123,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h19 : b19.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b20 : List (List ℕ) := [[w51,w71,w106,w123,w131,w24,w64],[w51,w61,w64,w71,w131,w24,w106],[w51,w64,w71,w74,w131,w24,w106],[w9,w24,w51,w71,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h20 : b20.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b21 : List (List ℕ) := [[w24,w51,w71,w106,w64,w131,w139],[w51,w71,w24,w64,w99,w106,w131],[w51,w71,w24,w64,w138],[w51,w71,w24,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h21 : b21.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b22 : List (List ℕ) := [[w51,w71,w24,w64,w106,w138],[w51,w71,w24,w64,w106,w131,w138],[w12,w51,w64,w71,w24,w106,w131],[w51,w64,w71,w24,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h22 : b22.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b23 : List (List ℕ) := [[w51,w64,w71,w24,w106,w131,w166],[w24,w51,w71,w113,w131,w64],[w51,w71,w106,w113,w131,w64],[w24,w51,w71,w106,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h23 : b23.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b24 : List (List ℕ) := [[w24,w51,w71,w77,w131,w106],[w51,w64,w71,w77,w131,w106],[w24,w51,w64,w71,w77,w131,w106],[w51,w71,w106,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h24 : b24.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b25 : List (List ℕ) := [[w51,w64,w71,w124,w131,w24],[w51,w64,w71,w106,w124,w131,w24],[w71,w131,w24,w106,w64,w152],[w51,w71,w131,w24,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h25 : b25.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b26 : List (List ℕ) := [[w51,w131,w24,w106,w64,w141],[w51,w71,w131,w24,w106,w64,w141],[w51,w71,w24,w82,w106,w64],[w51,w71,w24,w82,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h26 : b26.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b27 : List (List ℕ) := [[w51,w71,w131,w106,w64,w170],[w24,w51,w71,w131,w106,w64,w170],[w51,w71,w95,w131,w24,w64],[w51,w71,w95,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h27 : b27.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b28 : List (List ℕ) := [[w51,w71,w131,w24,w106,w143],[w51,w64,w71,w131,w24,w106,w143],[w51,w71,w24,w106,w64,w147],[w38,w51,w71,w24,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h28 : b28.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b29 : List (List ℕ) := [[w51,w71,w24,w106,w64,w131,w147],[w1,w24,w51,w71,w131,w106,w64],[w44,w51,w71,w131,w106,w64],[w38,w44,w51,w71,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h29 : b29.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b30 : List (List ℕ) := [[w24,w44,w51,w71,w131,w106,w64],[w14,w51,w71,w106,w131,w24,w64],[w51,w71,w106,w116,w131,w24,w64],[w31,w51,w64,w71,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h30 : b30.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b31 : List (List ℕ) := [[w51,w64,w71,w73,w131,w24,w106],[w38,w71,w24,w106,w64,w157],[w38,w51,w71,w24,w106,w64,w157],[w38,w71,w24,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h31 : b31.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b32 : List (List ℕ) := [[w3,w24,w38,w71,w131,w106,w64],[w38,w59,w71,w131,w106,w64],[w38,w51,w59,w71,w131,w106,w64],[w24,w38,w59,w71,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h32 : b32.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b33 : List (List ℕ) := [[w5,w38,w71,w106,w131,w24,w64],[w38,w71,w120,w131,w24,w64],[w38,w51,w71,w120,w131,w24,w64],[w38,w71,w106,w120,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h33 : b33.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b34 : List (List ℕ) := [[w38,w46,w64,w71,w131,w24,w106],[w38,w64,w68,w71,w131,w24,w106],[w38,w51,w24,w106,w64,w168],[w38,w51,w24,w71,w106,w64,w168]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h34 : b34.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b35 : List (List ℕ) := [[w38,w51,w24,w106,w64,w131,w168],[w4,w24,w38,w51,w131,w106,w64],[w38,w51,w79,w131,w106,w64],[w38,w51,w71,w79,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h35 : b35.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b36 : List (List ℕ) := [[w24,w38,w51,w79,w131,w106,w64],[w17,w38,w51,w106,w131,w24,w64],[w38,w51,w106,w123,w131,w24,w64],[w38,w51,w61,w64,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h36 : b36.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b37 : List (List ℕ) := [[w38,w51,w64,w74,w131,w24,w106],[w38,w51,w71,w24,w64,w138],[w38,w51,w71,w24,w64,w131,w138],[w38,w51,w71,w24,w64,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h37 : b37.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b38 : List (List ℕ) := [[w38,w51,w64,w71,w24,w106,w166],[w24,w38,w51,w71,w113,w131,w64],[w38,w51,w71,w106,w113,w131,w64],[w24,w38,w51,w71,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h38 : b38.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b39 : List (List ℕ) := [[w38,w51,w64,w71,w77,w131,w106],[w38,w51,w71,w106,w124,w131,w24],[w38,w51,w64,w71,w124,w131,w24],[w51,w71,w131,w24,w106,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h39 : b39.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b40 : List (List ℕ) := [[w38,w71,w131,w24,w106,w64,w152],[w38,w51,w131,w24,w106,w64,w141],[w38,w51,w71,w24,w82,w106,w64],[w38,w51,w71,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h40 : b40.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b41 : List (List ℕ) := [[w38,w51,w71,w95,w131,w24,w64],[w38,w51,w71,w131,w24,w106,w143],[w24,w71,w106,w64,w147],[w24,w38,w71,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h41 : b41.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b42 : List (List ℕ) := [[w24,w51,w71,w106,w64,w147],[w24,w38,w51,w71,w106,w64,w147],[w1,w24,w38,w51,w106,w64,w147],[w44,w51,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h42 : b42.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b43 : List (List ℕ) := [[w38,w44,w51,w106,w64,w147],[w24,w44,w51,w106,w64,w147],[w24,w38,w44,w51,w106,w64,w147],[w14,w38,w51,w24,w64,w106,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h43 : b43.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b44 : List (List ℕ) := [[w51,w24,w64,w106,w116,w147],[w38,w51,w24,w64,w106,w116,w147],[w31,w38,w51,w24,w64,w106,w147],[w38,w51,w24,w64,w73,w106,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h44 : b44.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b45 : List (List ℕ) := [[w3,w24,w38,w51,w106,w64,w147],[w38,w51,w59,w106,w64,w147],[w24,w38,w51,w59,w106,w64,w147],[w5,w38,w24,w51,w64,w106,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h45 : b45.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b46 : List (List ℕ) := [[w38,w24,w51,w64,w120,w147],[w38,w24,w51,w64,w106,w120,w147],[w38,w24,w46,w51,w64,w106,w147],[w38,w24,w51,w64,w68,w106,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h46 : b46.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b47 : List (List ℕ) := [[w38,w24,w51,w106,w64,w168],[w38,w24,w106,w64,w147,w168],[w38,w24,w51,w106,w64,w147,w168],[w24,w38,w51,w64,w113,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h47 : b47.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b48 : List (List ℕ) := [[w38,w51,w64,w106,w113,w147],[w24,w38,w51,w64,w106,w113,w147],[w24,w38,w51,w77,w106,w147],[w38,w51,w64,w77,w106,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h48 : b48.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b49 : List (List ℕ) := [[w24,w38,w51,w64,w77,w106,w147],[w10,w24,w38,w51,w106,w64,w147],[w24,w38,w51,w106,w64,w147,w150],[w38,w51,w24,w106,w124,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h49 : b49.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b50 : List (List ℕ) := [[w38,w51,w24,w64,w124,w147],[w38,w51,w24,w64,w106,w124,w147],[w38,w51,w24,w64,w103,w106,w147],[w38,w51,w24,w64,w106,w149]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h50 : b50.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b51 : List (List ℕ) := [[w38,w51,w24,w64,w106,w147,w149],[w34,w38,w51,w24,w64,w106,w147],[w38,w51,w24,w64,w106,w169],[w38,w51,w24,w64,w106,w147,w169]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h51 : b51.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b52 : List (List ℕ) := [[w51,w24,w106,w64,w147,w161],[w38,w51,w24,w106,w64,w147,w161],[w38,w24,w106,w64,w147,w152],[w38,w24,w51,w106,w64,w147,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h52 : b52.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b53 : List (List ℕ) := [[w38,w51,w106,w64,w147,w170],[w24,w38,w51,w106,w64,w147,w170],[w38,w51,w24,w64,w95,w147],[w38,w51,w24,w64,w95,w106,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h53 : b53.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b54 : List (List ℕ) := [[w38,w51,w24,w106,w143,w147],[w38,w51,w24,w64,w106,w143,w147],[w38,w51,w24,w60,w106,w64],[w38,w51,w24,w60,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h54 : b54.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b55 : List (List ℕ) := [[w3,w24,w51,w106,w64,w131,w147],[w51,w59,w106,w64,w131,w147],[w24,w51,w59,w106,w64,w131,w147],[w5,w24,w51,w64,w106,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h55 : b55.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b56 : List (List ℕ) := [[w24,w51,w64,w120,w131,w147],[w24,w51,w64,w106,w120,w131,w147],[w24,w46,w51,w64,w106,w131,w147],[w24,w51,w64,w68,w106,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h56 : b56.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b57 : List (List ℕ) := [[w24,w106,w64,w147,w157],[w24,w51,w106,w64,w147,w157],[w24,w106,w64,w131,w147,w157],[w24,w51,w106,w64,w131,w147,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h57 : b57.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b58 : List (List ℕ) := [[w24,w51,w106,w64,w131,w168],[w24,w106,w64,w131,w147,w168],[w24,w51,w106,w64,w131,w147,w168],[w24,w51,w64,w113,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h58 : b58.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b59 : List (List ℕ) := [[w51,w64,w106,w113,w131,w147],[w24,w51,w64,w106,w113,w131,w147],[w24,w51,w77,w106,w131,w147],[w51,w64,w77,w106,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h59 : b59.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b60 : List (List ℕ) := [[w24,w51,w64,w77,w106,w131,w147],[w9,w24,w51,w106,w64,w131,w147],[w24,w51,w106,w64,w139,w147],[w24,w51,w106,w64,w131,w139,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h60 : b60.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b61 : List (List ℕ) := [[w10,w24,w51,w106,w64,w131,w147],[w24,w51,w106,w64,w131,w147,w150],[w51,w24,w106,w124,w131,w147],[w51,w24,w64,w124,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h61 : b61.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b62 : List (List ℕ) := [[w51,w24,w64,w106,w124,w131,w147],[w51,w24,w64,w99,w106,w131,w147],[w51,w24,w64,w138,w147],[w51,w24,w64,w106,w138,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h62 : b62.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b63 : List (List ℕ) := [[w51,w24,w64,w131,w138,w147],[w51,w24,w64,w106,w131,w138,w147],[w51,w24,w64,w103,w106,w131,w147],[w51,w24,w64,w106,w131,w149]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h63 : b63.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b64 : List (List ℕ) := [[w51,w24,w64,w106,w131,w147,w149],[w12,w51,w24,w64,w106,w131,w147],[w51,w24,w64,w106,w131,w147,w166],[w34,w51,w24,w64,w106,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h64 : b64.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b65 : List (List ℕ) := [[w51,w24,w64,w106,w131,w147,w169],[w24,w106,w64,w131,w147,w152],[w24,w51,w106,w64,w131,w147,w152],[w51,w106,w64,w131,w147,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h65 : b65.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b66 : List (List ℕ) := [[w24,w51,w106,w64,w131,w147,w170],[w51,w24,w64,w95,w131,w147],[w51,w24,w64,w95,w106,w131,w147],[w51,w24,w106,w131,w143,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h66 : b66.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b67 : List (List ℕ) := [[w51,w24,w64,w106,w131,w143,w147],[w51,w24,w82,w106,w64,w147],[w51,w24,w82,w106,w64,w131,w147],[w51,w24,w60,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h67 : b67.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b68 : List (List ℕ) := [[w51,w24,w60,w106,w64,w131,w147],[w24,w71,w106,w64,w131,w147],[w24,w38,w71,w106,w64,w131,w147],[w24,w51,w71,w106,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h68 : b68.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b69 : List (List ℕ) := [[w1,w24,w51,w106,w64,w131,w147],[w44,w51,w106,w64,w131,w147],[w38,w44,w51,w106,w64,w131,w147],[w24,w44,w51,w106,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h69 : b69.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b70 : List (List ℕ) := [[w14,w51,w24,w64,w106,w131,w147],[w51,w24,w64,w106,w116,w131,w147],[w31,w51,w24,w64,w106,w131,w147],[w51,w24,w64,w73,w106,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h70 : b70.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b71 : List (List ℕ) := [[w38,w51,w59,w106,w64,w131,w147],[w38,w24,w51,w64,w120,w131,w147],[w38,w24,w106,w64,w147,w157],[w38,w24,w51,w106,w64,w147,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h71 : b71.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b72 : List (List ℕ) := [[w38,w24,w106,w64,w131,w147,w157],[w38,w24,w51,w106,w64,w131,w168],[w38,w24,w106,w64,w131,w147,w168],[w24,w38,w51,w64,w113,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h72 : b72.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b73 : List (List ℕ) := [[w38,w51,w64,w106,w113,w131,w147],[w24,w38,w51,w77,w106,w131,w147],[w38,w51,w64,w77,w106,w131,w147],[w9,w24,w38,w51,w106,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h73 : b73.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b74 : List (List ℕ) := [[w24,w38,w51,w106,w64,w139,w147],[w10,w24,w38,w51,w106,w64,w131],[w24,w38,w51,w106,w64,w131,w150],[w38,w51,w24,w106,w124,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h74 : b74.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b75 : List (List ℕ) := [[w38,w51,w24,w64,w124,w131,w147],[w38,w51,w24,w64,w99,w106,w147],[w38,w51,w24,w64,w138,w147],[w38,w51,w24,w64,w106,w138,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h75 : b75.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b76 : List (List ℕ) := [[w38,w51,w24,w64,w131,w138,w147],[w38,w51,w24,w64,w103,w106,w131],[w38,w51,w24,w64,w106,w131,w149],[w12,w38,w51,w24,w64,w106,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h76 : b76.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b77 : List (List ℕ) := [[w38,w51,w24,w64,w106,w147,w166],[w34,w38,w51,w24,w64,w106,w131],[w38,w51,w24,w64,w106,w131,w169],[w51,w24,w106,w64,w131,w147,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h77 : b77.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b78 : List (List ℕ) := [[w38,w24,w106,w64,w131,w147,w152],[w38,w51,w106,w64,w131,w147,w170],[w38,w51,w24,w64,w95,w131,w147],[w38,w51,w24,w106,w131,w143,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h78 : b78.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b79 : List (List ℕ) := [[w38,w51,w24,w82,w106,w64,w147],[w38,w51,w24,w60,w106,w64,w131],[w24,w38,w52,w131,w106,w64],[w1,w24,w38,w52,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h79 : b79.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b80 : List (List ℕ) := [[w24,w38,w51,w52,w131,w106,w64],[w24,w38,w51,w106,w64,w132],[w1,w24,w38,w51,w106,w64,w132],[w24,w38,w51,w106,w64,w131,w132]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h80 : b80.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b81 : List (List ℕ) := [[w24,w38,w51,w107,w131,w64],[w1,w24,w38,w51,w107,w131,w64],[w24,w38,w51,w106,w107,w131,w64],[w24,w38,w51,w65,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h81 : b81.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b82 : List (List ℕ) := [[w1,w24,w38,w51,w65,w131,w106],[w24,w38,w51,w64,w65,w131,w106],[w1,w44,w51,w131,w106,w64],[w1,w24,w44,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h82 : b82.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b83 : List (List ℕ) := [[w1,w38,w44,w51,w131,w106,w64],[w1,w38,w51,w59,w131,w106,w64],[w1,w24,w38,w51,w113,w131,w64],[w1,w38,w51,w106,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h83 : b83.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b84 : List (List ℕ) := [[w1,w24,w38,w51,w77,w131,w106],[w1,w38,w51,w64,w77,w131,w106],[w1,w24,w51,w106,w116,w131,w64],[w1,w24,w31,w51,w64,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h84 : b84.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b85 : List (List ℕ) := [[w1,w24,w38,w51,w106,w64,w157],[w1,w24,w38,w106,w64,w131,w157],[w1,w24,w38,w51,w120,w131,w64],[w1,w24,w38,w51,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h85 : b85.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b86 : List (List ℕ) := [[w1,w24,w38,w51,w64,w131,w138],[w1,w24,w38,w51,w64,w106,w138],[w1,w24,w38,w51,w64,w106,w166],[w1,w24,w38,w51,w106,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h86 : b86.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b87 : List (List ℕ) := [[w1,w24,w38,w51,w64,w124,w131],[w24,w38,w51,w131,w106,w64,w184],[w1,w38,w51,w131,w106,w64,w170],[w1,w24,w51,w131,w106,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h87 : b87.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b88 : List (List ℕ) := [[w1,w24,w38,w131,w106,w64,w152],[w1,w24,w38,w51,w82,w106,w64],[w1,w24,w38,w51,w95,w131,w64],[w1,w24,w38,w51,w131,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h88 : b88.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b89 : List (List ℕ) := [[w14,w38,w44,w51,w106,w131,w64],[w44,w51,w106,w116,w131,w64],[w38,w44,w51,w106,w116,w131,w64],[w31,w38,w44,w51,w64,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h89 : b89.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b90 : List (List ℕ) := [[w44,w51,w64,w73,w131,w106],[w38,w44,w51,w64,w73,w131,w106],[w3,w38,w44,w51,w131,w106,w64],[w38,w44,w51,w79,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h90 : b90.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b91 : List (List ℕ) := [[w9,w38,w44,w51,w106,w64,w131],[w38,w44,w51,w106,w64,w131,w150],[w38,w51,w106,w117,w131,w64],[w38,w44,w51,w106,w117,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h91 : b91.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b92 : List (List ℕ) := [[w38,w51,w64,w80,w131,w106],[w38,w44,w51,w64,w80,w131,w106],[w38,w44,w51,w106,w64,w157],[w38,w44,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h92 : b92.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b93 : List (List ℕ) := [[w38,w44,w51,w106,w64,w131,w157],[w5,w38,w44,w51,w106,w131,w64],[w38,w44,w51,w120,w131,w64],[w38,w44,w51,w106,w120,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h93 : b93.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b94 : List (List ℕ) := [[w38,w44,w46,w51,w64,w131,w106],[w38,w44,w51,w64,w68,w131,w106],[w38,w44,w51,w64,w99,w106,w131],[w38,w44,w51,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h94 : b94.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b95 : List (List ℕ) := [[w38,w44,w51,w64,w131,w138],[w38,w44,w51,w64,w106,w138],[w38,w44,w51,w64,w106,w131,w138],[w12,w38,w44,w51,w64,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h95 : b95.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b96 : List (List ℕ) := [[w38,w44,w51,w64,w106,w166],[w38,w44,w51,w64,w106,w131,w166],[w38,w44,w51,w106,w124,w131],[w38,w44,w51,w64,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h96 : b96.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b97 : List (List ℕ) := [[w38,w44,w51,w64,w106,w124,w131],[w44,w51,w131,w106,w64,w161],[w38,w44,w51,w131,w106,w64,w161],[w38,w51,w131,w106,w64,w158]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h97 : b97.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b98 : List (List ℕ) := [[w38,w44,w51,w131,w106,w64,w158],[w38,w44,w131,w106,w64,w152],[w38,w44,w51,w131,w106,w64,w152],[w38,w44,w51,w82,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h98 : b98.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b99 : List (List ℕ) := [[w38,w44,w51,w82,w106,w64,w131],[w38,w44,w51,w95,w131,w64],[w38,w44,w51,w95,w106,w131,w64],[w38,w44,w51,w131,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h99 : b99.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b100 : List (List ℕ) := [[w38,w44,w51,w64,w131,w106,w143],[w38,w44,w51,w59,w131,w106,w64],[w38,w44,w51,w106,w64,w131,w139],[w24,w38,w44,w51,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h100 : b100.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b101 : List (List ℕ) := [[w38,w44,w51,w106,w113,w131,w64],[w24,w38,w44,w51,w77,w131,w106],[w38,w44,w51,w64,w77,w131,w106],[w24,w44,w51,w106,w116,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h101 : b101.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b102 : List (List ℕ) := [[w24,w44,w51,w64,w73,w131,w106],[w3,w24,w38,w51,w131,w106,w64],[w9,w24,w38,w51,w106,w64,w131],[w14,w24,w38,w51,w106,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h102 : b102.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b103 : List (List ℕ) := [[w24,w38,w51,w106,w117,w131,w64],[w24,w31,w38,w51,w64,w131,w106],[w24,w38,w51,w64,w80,w131,w106],[w24,w38,w44,w51,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h103 : b103.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b104 : List (List ℕ) := [[w24,w38,w44,w106,w64,w131,w157],[w24,w38,w44,w51,w120,w131,w64],[w24,w38,w44,w51,w64,w138],[w24,w38,w44,w51,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h104 : b104.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b105 : List (List ℕ) := [[w24,w38,w44,w51,w64,w106,w138],[w24,w38,w44,w51,w64,w106,w166],[w24,w38,w44,w51,w106,w124,w131],[w24,w38,w44,w51,w64,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h105 : b105.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b106 : List (List ℕ) := [[w38,w44,w51,w131,w106,w64,w170],[w24,w44,w51,w131,w106,w64,w161],[w24,w38,w51,w131,w106,w64,w158],[w24,w38,w44,w131,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h106 : b106.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b107 : List (List ℕ) := [[w24,w38,w44,w51,w82,w106,w64],[w24,w38,w44,w51,w95,w131,w64],[w24,w38,w44,w51,w131,w106,w143],[w38,w57,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h107 : b107.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b108 : List (List ℕ) := [[w14,w38,w57,w106,w131,w24,w64],[w38,w51,w57,w106,w131,w24,w64],[w38,w51,w106,w24,w64,w136],[w14,w38,w51,w106,w24,w64,w136]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h108 : b108.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b109 : List (List ℕ) := [[w38,w51,w106,w24,w64,w131,w136],[w27,w38,w51,w106,w131,w64],[w14,w27,w38,w51,w106,w131,w64],[w24,w27,w38,w51,w106,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h109 : b109.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b110 : List (List ℕ) := [[w38,w51,w72,w106,w131,w24],[w14,w38,w51,w72,w106,w131,w24],[w38,w51,w64,w72,w106,w131,w24],[w14,w38,w51,w116,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h110 : b110.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b111 : List (List ℕ) := [[w14,w51,w106,w116,w131,w24,w64],[w14,w38,w51,w106,w24,w64,w147],[w14,w51,w106,w24,w64,w131,w147],[w14,w38,w51,w120,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h111 : b111.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b112 : List (List ℕ) := [[w14,w38,w51,w106,w24,w64,w157],[w14,w38,w106,w24,w64,w131,w157],[w14,w38,w51,w59,w106,w131,w64],[w14,w38,w51,w24,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h112 : b112.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b113 : List (List ℕ) := [[w14,w38,w51,w24,w64,w106,w138],[w14,w38,w51,w24,w64,w131,w138],[w14,w38,w51,w106,w113,w131,w64],[w14,w24,w38,w51,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h113 : b113.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b114 : List (List ℕ) := [[w14,w38,w51,w106,w124,w131,w24],[w14,w38,w51,w64,w124,w131,w24],[w14,w38,w51,w64,w106,w24,w166],[w14,w24,w38,w51,w77,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h114 : b114.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b115 : List (List ℕ) := [[w14,w38,w51,w64,w77,w106,w131],[w38,w51,w106,w131,w24,w64,w178],[w14,w51,w106,w131,w24,w64,w161],[w14,w38,w106,w131,w24,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h115 : b115.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b116 : List (List ℕ) := [[w14,w38,w51,w95,w131,w24,w64],[w14,w38,w51,w82,w106,w24,w64],[w14,w38,w51,w106,w131,w64,w170],[w14,w38,w51,w106,w131,w24,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h116 : b116.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b117 : List (List ℕ) := [[w5,w51,w106,w116,w131,w24,w64],[w51,w116,w120,w131,w24,w64],[w51,w106,w116,w120,w131,w24,w64],[w51,w106,w116,w123,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h117 : b117.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b118 : List (List ℕ) := [[w51,w106,w116,w24,w64,w157],[w106,w116,w24,w64,w131,w157],[w51,w106,w116,w24,w64,w131,w157],[w3,w24,w51,w106,w116,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h118 : b118.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b119 : List (List ℕ) := [[w51,w59,w106,w116,w131,w64],[w24,w51,w59,w106,w116,w131,w64],[w46,w51,w64,w106,w116,w131,w24],[w51,w64,w68,w106,w116,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h119 : b119.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b120 : List (List ℕ) := [[w51,w99,w106,w116,w24,w64,w131],[w51,w116,w24,w64,w138],[w51,w106,w116,w24,w64,w138],[w51,w116,w24,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h120 : b120.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b121 : List (List ℕ) := [[w51,w106,w116,w24,w64,w131,w138],[w51,w106,w113,w116,w131,w64],[w24,w51,w113,w116,w131,w64],[w24,w51,w106,w113,w116,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h121 : b121.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b122 : List (List ℕ) := [[w51,w116,w124,w131,w24],[w51,w106,w116,w124,w131,w24],[w51,w64,w116,w124,w131,w24],[w51,w64,w106,w116,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h122 : b122.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b123 : List (List ℕ) := [[w51,w99,w106,w24,w64,w116,w131],[w51,w106,w24,w64,w116,w149],[w51,w106,w24,w64,w131,w149],[w51,w106,w24,w64,w116,w131,w149]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h123 : b123.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b124 : List (List ℕ) := [[w51,w106,w116,w117,w131,w64],[w24,w51,w106,w116,w117,w131,w64],[w31,w51,w64,w106,w116,w131,w24],[w51,w64,w106,w116,w125,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h124 : b124.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b125 : List (List ℕ) := [[w9,w24,w51,w106,w116,w64,w131],[w24,w51,w106,w116,w64,w131,w139],[w12,w51,w64,w106,w116,w24,w131],[w51,w64,w106,w116,w24,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h125 : b125.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b126 : List (List ℕ) := [[w51,w64,w106,w116,w24,w131,w166],[w24,w51,w77,w106,w116,w131],[w51,w64,w77,w106,w116,w131],[w24,w51,w64,w77,w106,w116,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h126 : b126.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b127 : List (List ℕ) := [[w106,w116,w131,w24,w64,w152],[w51,w106,w116,w131,w24,w64,w152],[w51,w95,w116,w131,w24,w64],[w51,w95,w106,w116,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h127 : b127.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b128 : List (List ℕ) := [[w51,w93,w106,w131,w24,w64],[w51,w93,w106,w116,w131,w24,w64],[w51,w82,w106,w116,w24,w64],[w51,w82,w106,w116,w24,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h128 : b128.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b129 : List (List ℕ) := [[w51,w106,w116,w131,w64,w170],[w24,w51,w106,w116,w131,w64,w170],[w51,w106,w116,w131,w24,w143],[w51,w64,w106,w116,w131,w24,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h129 : b129.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b130 : List (List ℕ) := [[w51,w106,w116,w24,w64,w147],[w38,w51,w106,w116,w24,w64,w147],[w51,w106,w116,w24,w64,w131,w147],[w51,w64,w73,w106,w116,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h130 : b130.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b131 : List (List ℕ) := [[w38,w51,w116,w120,w131,w24,w64],[w5,w38,w51,w106,w131,w24,w64],[w38,w51,w106,w116,w24,w64,w157],[w38,w106,w116,w24,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h131 : b131.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b132 : List (List ℕ) := [[w38,w51,w59,w106,w116,w131,w64],[w38,w51,w116,w24,w64,w138],[w38,w51,w106,w116,w24,w64,w138],[w38,w51,w116,w24,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h132 : b132.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b133 : List (List ℕ) := [[w38,w51,w106,w113,w116,w131,w64],[w24,w38,w51,w113,w116,w131,w64],[w38,w51,w116,w124,w131,w24],[w38,w51,w106,w116,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h133 : b133.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b134 : List (List ℕ) := [[w38,w51,w64,w116,w124,w131,w24],[w38,w51,w99,w106,w24,w64,w131],[w38,w51,w106,w24,w64,w149],[w38,w51,w106,w24,w64,w116,w149]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h134 : b134.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b135 : List (List ℕ) := [[w38,w51,w106,w24,w64,w131,w149],[w1,w24,w38,w51,w106,w131,w64],[w38,w51,w106,w116,w117,w131,w64],[w31,w38,w51,w64,w106,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h135 : b135.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b136 : List (List ℕ) := [[w38,w51,w64,w106,w125,w131,w24],[w38,w51,w64,w106,w116,w24,w166],[w24,w38,w51,w77,w106,w116,w131],[w38,w51,w64,w77,w106,w116,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h136 : b136.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b137 : List (List ℕ) := [[w51,w106,w116,w131,w24,w64,w161],[w38,w106,w116,w131,w24,w64,w152],[w38,w51,w95,w116,w131,w24,w64],[w38,w51,w93,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h137 : b137.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b138 : List (List ℕ) := [[w38,w51,w82,w106,w116,w24,w64],[w38,w51,w106,w116,w131,w64,w170],[w38,w51,w106,w116,w131,w24,w143],[w38,w62,w64,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h138 : b138.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b139 : List (List ℕ) := [[w31,w38,w62,w64,w131,w24,w106],[w38,w51,w62,w64,w131,w24,w106],[w38,w51,w64,w24,w106,w146],[w31,w38,w51,w64,w24,w106,w146]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h139 : b139.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b140 : List (List ℕ) := [[w38,w51,w64,w24,w106,w131,w146],[w38,w43,w51,w64,w131,w106],[w31,w38,w43,w51,w64,w131,w106],[w24,w38,w43,w51,w64,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h140 : b140.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b141 : List (List ℕ) := [[w38,w51,w64,w115,w131,w24],[w31,w38,w51,w64,w115,w131,w24],[w38,w51,w64,w106,w115,w131,w24],[w31,w51,w73,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h141 : b141.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b142 : List (List ℕ) := [[w31,w38,w51,w73,w131,w24,w106],[w31,w51,w64,w73,w131,w24,w106],[w31,w38,w51,w64,w24,w106,w147],[w31,w51,w64,w24,w106,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h142 : b142.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b143 : List (List ℕ) := [[w31,w38,w51,w64,w24,w106,w157],[w31,w38,w64,w24,w106,w131,w157],[w31,w38,w51,w59,w64,w131,w106],[w31,w38,w51,w64,w120,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h143 : b143.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b144 : List (List ℕ) := [[w31,w38,w51,w24,w64,w106,w166],[w31,w38,w51,w64,w77,w131,w106],[w24,w31,w38,w51,w77,w131,w106],[w31,w38,w51,w64,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h144 : b144.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b145 : List (List ℕ) := [[w31,w38,w51,w106,w124,w131,w24],[w31,w38,w51,w64,w24,w138],[w31,w38,w51,w64,w24,w131,w138],[w31,w38,w51,w64,w24,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h145 : b145.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b146 : List (List ℕ) := [[w24,w31,w38,w51,w64,w113,w131],[w31,w38,w51,w64,w106,w113,w131],[w38,w51,w64,w131,w24,w106,w165],[w31,w51,w64,w131,w24,w106,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h146 : b146.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b147 : List (List ℕ) := [[w31,w38,w64,w131,w24,w106,w152],[w31,w38,w51,w131,w24,w106,w143],[w31,w38,w51,w64,w24,w82,w106],[w31,w38,w51,w64,w131,w106,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h147 : b147.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b148 : List (List ℕ) := [[w31,w38,w51,w64,w95,w131,w24],[w38,w51,w64,w73,w24,w106,w147],[w51,w64,w73,w24,w106,w131,w147],[w38,w51,w68,w73,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h148 : b148.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b149 : List (List ℕ) := [[w38,w46,w51,w64,w131,w24,w106],[w38,w51,w64,w73,w24,w106,w157],[w38,w64,w73,w24,w106,w131,w157],[w38,w51,w59,w64,w73,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h149 : b149.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b150 : List (List ℕ) := [[w38,w51,w64,w73,w120,w131,w24],[w38,w51,w73,w24,w106,w166],[w38,w51,w64,w73,w24,w106,w166],[w38,w51,w73,w24,w106,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h150 : b150.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b151 : List (List ℕ) := [[w38,w51,w64,w73,w77,w131,w106],[w24,w38,w51,w73,w77,w131,w106],[w38,w51,w73,w124,w131,w24],[w38,w51,w64,w73,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h151 : b151.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b152 : List (List ℕ) := [[w38,w51,w73,w106,w124,w131,w24],[w12,w38,w51,w64,w24,w106,w131],[w38,w51,w64,w24,w106,w169],[w38,w51,w64,w24,w73,w106,w169]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h152 : b152.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b153 : List (List ℕ) := [[w38,w51,w64,w24,w106,w131,w169],[w1,w24,w38,w51,w64,w131,w106],[w38,w51,w64,w73,w80,w131,w106],[w14,w38,w51,w64,w106,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h153 : b153.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b154 : List (List ℕ) := [[w38,w51,w64,w73,w24,w138],[w38,w51,w64,w73,w24,w131,w138],[w38,w51,w64,w73,w24,w106,w138],[w24,w38,w51,w64,w73,w113,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h154 : b154.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b155 : List (List ℕ) := [[w38,w51,w64,w73,w106,w113,w131],[w51,w64,w73,w131,w24,w106,w161],[w38,w64,w73,w131,w24,w106,w152],[w38,w51,w73,w131,w24,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h155 : b155.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b156 : List (List ℕ) := [[w38,w51,w64,w131,w24,w106,w140],[w38,w51,w64,w73,w24,w82,w106],[w38,w51,w64,w73,w131,w106,w170],[w38,w51,w64,w73,w95,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h156 : b156.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b157 : List (List ℕ) := [[w24,w71,w106,w64,w157],[w24,w38,w71,w106,w64,w157],[w24,w51,w71,w106,w64,w157],[w24,w38,w51,w71,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h157 : b157.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b158 : List (List ℕ) := [[w14,w24,w38,w51,w64,w106,w157],[w24,w51,w64,w106,w116,w157],[w24,w38,w51,w64,w106,w116,w157],[w24,w31,w38,w51,w64,w106,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h158 : b158.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b159 : List (List ℕ) := [[w24,w38,w51,w64,w73,w106,w157],[w24,w38,w51,w106,w64,w168],[w24,w51,w106,w64,w157,w168],[w24,w38,w51,w106,w64,w157,w168]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h159 : b159.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b160 : List (List ℕ) := [[w3,w24,w38,w51,w106,w64,w157],[w38,w59,w106,w64,w157],[w24,w38,w59,w106,w64,w157],[w38,w51,w59,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h160 : b160.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b161 : List (List ℕ) := [[w24,w38,w51,w59,w106,w64,w157],[w24,w38,w51,w64,w113,w157],[w38,w51,w64,w106,w113,w157],[w24,w38,w51,w64,w106,w113,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h161 : b161.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b162 : List (List ℕ) := [[w24,w38,w51,w77,w106,w157],[w38,w51,w64,w77,w106,w157],[w24,w38,w51,w64,w77,w106,w157],[w11,w24,w38,w51,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h162 : b162.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b163 : List (List ℕ) := [[w24,w38,w51,w106,w64,w157,w160],[w5,w38,w24,w51,w64,w106,w157],[w38,w24,w51,w64,w120,w157],[w38,w24,w51,w64,w106,w120,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h163 : b163.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b164 : List (List ℕ) := [[w38,w24,w46,w51,w64,w106,w157],[w38,w24,w51,w64,w68,w106,w157],[w38,w24,w51,w106,w124,w157],[w38,w24,w51,w64,w124,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h164 : b164.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b165 : List (List ℕ) := [[w38,w24,w51,w64,w106,w124,w157],[w38,w24,w51,w64,w100,w106,w157],[w38,w24,w51,w64,w159],[w38,w24,w51,w64,w106,w159]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h165 : b165.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b166 : List (List ℕ) := [[w38,w24,w51,w64,w157,w159],[w38,w24,w51,w64,w106,w157,w159],[w38,w24,w51,w54,w64,w106,w157],[w38,w24,w51,w64,w106,w167]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h166 : b166.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b167 : List (List ℕ) := [[w38,w24,w51,w64,w106,w157,w167],[w24,w51,w106,w64,w157,w161],[w24,w38,w51,w106,w64,w157,w161],[w38,w51,w106,w64,w157,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h167 : b167.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b168 : List (List ℕ) := [[w24,w38,w51,w106,w64,w157,w170],[w38,w24,w106,w64,w152,w157],[w38,w24,w51,w106,w64,w152,w157],[w38,w24,w51,w64,w95,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h168 : b168.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b169 : List (List ℕ) := [[w38,w24,w51,w64,w95,w106,w157],[w38,w24,w51,w106,w143,w157],[w38,w24,w51,w64,w106,w143,w157],[w38,w24,w45,w51,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h169 : b169.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b170 : List (List ℕ) := [[w38,w24,w45,w51,w106,w64,w157],[w14,w24,w38,w64,w106,w131,w157],[w24,w64,w106,w116,w131,w157],[w24,w38,w64,w106,w116,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h170 : b170.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b171 : List (List ℕ) := [[w24,w31,w38,w64,w106,w131,w157],[w24,w38,w64,w73,w106,w131,w157],[w24,w38,w106,w64,w147,w157],[w24,w38,w106,w64,w131,w147,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h171 : b171.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b172 : List (List ℕ) := [[w24,w38,w106,w64,w131,w168],[w24,w106,w64,w131,w157,w168],[w24,w38,w106,w64,w131,w157,w168],[w24,w38,w64,w113,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h172 : b172.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b173 : List (List ℕ) := [[w38,w64,w106,w113,w131,w157],[w24,w38,w64,w106,w113,w131,w157],[w24,w38,w77,w106,w131,w157],[w38,w64,w77,w106,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h173 : b173.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b174 : List (List ℕ) := [[w24,w38,w64,w77,w106,w131,w157],[w9,w24,w38,w106,w64,w131,w157],[w24,w38,w106,w64,w139,w157],[w24,w38,w106,w64,w131,w139,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h174 : b174.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b175 : List (List ℕ) := [[w11,w24,w38,w106,w64,w131,w157],[w24,w38,w106,w64,w131,w157,w160],[w38,w24,w106,w124,w131,w157],[w38,w24,w64,w124,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h175 : b175.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b176 : List (List ℕ) := [[w38,w24,w64,w106,w124,w131,w157],[w38,w24,w64,w99,w106,w131,w157],[w38,w24,w64,w131,w138,w157],[w38,w24,w64,w106,w131,w138,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h176 : b176.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b177 : List (List ℕ) := [[w38,w24,w64,w100,w106,w131,w157],[w38,w24,w64,w131,w157,w159],[w38,w24,w64,w106,w131,w157,w159],[w12,w38,w24,w64,w106,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h177 : b177.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b178 : List (List ℕ) := [[w38,w24,w64,w106,w131,w157,w166],[w38,w24,w54,w64,w106,w131,w157],[w38,w24,w64,w106,w131,w157,w167],[w24,w106,w64,w131,w157,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h178 : b178.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b179 : List (List ℕ) := [[w24,w38,w106,w64,w131,w157,w161],[w38,w106,w64,w131,w157,w170],[w24,w38,w106,w64,w131,w157,w170],[w38,w24,w64,w95,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h179 : b179.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b180 : List (List ℕ) := [[w38,w24,w64,w95,w106,w131,w157],[w38,w24,w106,w131,w143,w157],[w38,w24,w64,w106,w131,w143,w157],[w38,w24,w82,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h180 : b180.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b181 : List (List ℕ) := [[w38,w24,w82,w106,w64,w131,w157],[w38,w24,w45,w106,w64,w131],[w38,w24,w45,w106,w64,w131,w157],[w24,w71,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h181 : b181.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b182 : List (List ℕ) := [[w24,w38,w71,w106,w64,w131,w157],[w24,w51,w71,w106,w64,w131,w157],[w24,w51,w64,w106,w116,w131,w157],[w24,w38,w51,w106,w64,w147,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h182 : b182.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b183 : List (List ℕ) := [[w24,w38,w51,w106,w64,w131,w168],[w24,w51,w106,w64,w131,w157,w168],[w3,w24,w38,w106,w64,w131,w157],[w38,w59,w106,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h183 : b183.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b184 : List (List ℕ) := [[w24,w38,w59,w106,w64,w131,w157],[w38,w51,w59,w106,w64,w131,w157],[w24,w38,w51,w64,w113,w131,w157],[w38,w51,w64,w106,w113,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h184 : b184.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b185 : List (List ℕ) := [[w24,w38,w51,w77,w106,w131,w157],[w38,w51,w64,w77,w106,w131,w157],[w9,w24,w38,w51,w106,w64,w157],[w24,w38,w51,w106,w64,w139,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h185 : b185.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b186 : List (List ℕ) := [[w11,w24,w38,w51,w106,w64,w131],[w24,w38,w51,w106,w64,w131,w160],[w5,w38,w24,w64,w106,w131,w157],[w38,w24,w64,w120,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h186 : b186.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b187 : List (List ℕ) := [[w38,w24,w51,w64,w120,w131,w157],[w38,w24,w64,w106,w120,w131,w157],[w38,w24,w46,w64,w106,w131,w157],[w38,w24,w64,w68,w106,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h187 : b187.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b188 : List (List ℕ) := [[w38,w24,w51,w106,w124,w131,w157],[w38,w24,w51,w64,w124,w131,w157],[w38,w24,w51,w64,w99,w106,w157],[w38,w24,w51,w64,w138,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h188 : b188.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b189 : List (List ℕ) := [[w38,w24,w51,w64,w106,w138,w157],[w38,w24,w51,w64,w131,w138,w157],[w38,w24,w51,w64,w100,w106,w131],[w38,w24,w51,w64,w131,w159]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h189 : b189.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b190 : List (List ℕ) := [[w38,w24,w51,w64,w106,w131,w159],[w38,w24,w51,w64,w131,w157,w159],[w12,w38,w24,w51,w64,w106,w157],[w38,w24,w51,w64,w106,w157,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h190 : b190.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b191 : List (List ℕ) := [[w38,w24,w51,w54,w64,w106,w131],[w38,w24,w51,w64,w106,w131,w167],[w24,w51,w106,w64,w131,w157,w161],[w38,w51,w106,w64,w131,w157,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h191 : b191.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b192 : List (List ℕ) := [[w38,w24,w106,w64,w131,w152,w157],[w38,w24,w51,w64,w95,w131,w157],[w38,w24,w51,w106,w131,w143,w157],[w38,w24,w51,w82,w106,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h192 : b192.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b193 : List (List ℕ) := [[w38,w24,w45,w51,w106,w64,w131],[w24,w39,w51,w131,w106,w64],[w3,w24,w39,w51,w131,w106,w64],[w24,w38,w39,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h193 : b193.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b194 : List (List ℕ) := [[w24,w38,w51,w106,w64,w133],[w3,w24,w38,w51,w106,w64,w133],[w24,w38,w51,w106,w64,w131,w133],[w24,w38,w51,w108,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h194 : b194.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b195 : List (List ℕ) := [[w3,w24,w38,w51,w108,w131,w64],[w24,w38,w51,w106,w108,w131,w64],[w24,w38,w51,w66,w131,w106],[w3,w24,w38,w51,w66,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h195 : b195.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b196 : List (List ℕ) := [[w24,w38,w51,w64,w66,w131,w106],[w3,w38,w59,w131,w106,w64],[w3,w24,w38,w59,w131,w106,w64],[w3,w38,w51,w59,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h196 : b196.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b197 : List (List ℕ) := [[w3,w24,w38,w51,w113,w131,w64],[w3,w38,w51,w106,w113,w131,w64],[w3,w24,w38,w51,w77,w131,w106],[w3,w38,w51,w64,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h197 : b197.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b198 : List (List ℕ) := [[w3,w24,w38,w51,w120,w131,w64],[w3,w24,w38,w51,w64,w138],[w3,w24,w38,w51,w64,w131,w138],[w3,w24,w38,w51,w64,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h198 : b198.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b199 : List (List ℕ) := [[w3,w24,w38,w51,w64,w106,w166],[w3,w24,w38,w51,w106,w124,w131],[w3,w24,w38,w51,w64,w124,w131],[w24,w38,w51,w131,w106,w64,w183]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h199 : b199.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b200 : List (List ℕ) := [[w3,w38,w51,w131,w106,w64,w170],[w3,w24,w51,w131,w106,w64,w161],[w3,w24,w38,w131,w106,w64,w152],[w3,w24,w38,w51,w82,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h200 : b200.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b201 : List (List ℕ) := [[w3,w24,w38,w51,w95,w131,w64],[w3,w24,w38,w51,w131,w106,w143],[w38,w51,w59,w79,w131,w106,w64],[w5,w38,w51,w59,w106,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h201 : b201.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b202 : List (List ℕ) := [[w38,w59,w120,w131,w64],[w38,w51,w59,w120,w131,w64],[w38,w59,w106,w120,w131,w64],[w38,w51,w59,w106,w120,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h202 : b202.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b203 : List (List ℕ) := [[w38,w46,w51,w59,w64,w131,w106],[w38,w59,w64,w68,w131,w106],[w38,w51,w59,w64,w68,w131,w106],[w9,w38,w51,w59,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h203 : b203.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b204 : List (List ℕ) := [[w38,w51,w59,w106,w64,w131,w160],[w38,w51,w59,w121,w131,w64],[w38,w51,w106,w121,w131,w64],[w38,w51,w59,w106,w121,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h204 : b204.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b205 : List (List ℕ) := [[w38,w51,w64,w78,w131,w106],[w38,w51,w59,w64,w78,w131,w106],[w38,w51,w59,w64,w99,w106,w131],[w38,w51,w59,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h205 : b205.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b206 : List (List ℕ) := [[w38,w51,w59,w64,w131,w138],[w38,w51,w59,w64,w106,w138],[w38,w51,w59,w64,w106,w131,w138],[w12,w38,w51,w59,w64,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h206 : b206.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b207 : List (List ℕ) := [[w38,w51,w59,w64,w106,w166],[w38,w51,w59,w64,w106,w131,w166],[w38,w51,w59,w106,w124,w131],[w38,w51,w59,w64,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h207 : b207.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b208 : List (List ℕ) := [[w38,w51,w59,w64,w106,w124,w131],[w51,w59,w131,w106,w64,w161],[w38,w51,w59,w131,w106,w64,w161],[w38,w59,w131,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h208 : b208.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b209 : List (List ℕ) := [[w38,w51,w59,w131,w106,w64,w152],[w38,w51,w131,w106,w64,w148],[w38,w51,w59,w131,w106,w64,w148],[w38,w51,w59,w82,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h209 : b209.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b210 : List (List ℕ) := [[w38,w51,w59,w82,w106,w64,w131],[w38,w51,w59,w95,w131,w64],[w38,w51,w59,w95,w106,w131,w64],[w38,w51,w59,w131,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h210 : b210.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b211 : List (List ℕ) := [[w38,w51,w59,w64,w131,w106,w143],[w38,w51,w59,w106,w64,w131,w139],[w38,w51,w59,w113,w131,w64],[w24,w38,w51,w59,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h211 : b211.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b212 : List (List ℕ) := [[w38,w51,w59,w106,w113,w131,w64],[w24,w38,w51,w59,w77,w131,w106],[w38,w51,w59,w64,w77,w131,w106],[w1,w24,w38,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h212 : b212.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b213 : List (List ℕ) := [[w24,w38,w59,w120,w131,w64],[w24,w38,w51,w59,w120,w131,w64],[w24,w38,w59,w106,w120,w131,w64],[w24,w38,w59,w64,w68,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h213 : b213.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b214 : List (List ℕ) := [[w5,w24,w38,w51,w106,w131,w64],[w24,w38,w51,w121,w131,w64],[w24,w38,w51,w59,w121,w131,w64],[w24,w38,w51,w106,w121,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h214 : b214.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b215 : List (List ℕ) := [[w24,w38,w46,w51,w64,w131,w106],[w24,w38,w51,w64,w78,w131,w106],[w24,w38,w51,w59,w64,w138],[w24,w38,w51,w59,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h215 : b215.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b216 : List (List ℕ) := [[w24,w38,w51,w59,w64,w106,w138],[w24,w38,w51,w59,w64,w106,w166],[w24,w38,w51,w59,w106,w124,w131],[w24,w38,w51,w59,w64,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h216 : b216.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b217 : List (List ℕ) := [[w38,w51,w59,w131,w106,w64,w170],[w24,w51,w59,w131,w106,w64,w161],[w24,w38,w59,w131,w106,w64,w152],[w24,w38,w51,w131,w106,w64,w148]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h217 : b217.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b218 : List (List ℕ) := [[w24,w38,w51,w59,w82,w106,w64],[w24,w38,w51,w59,w95,w131,w64],[w24,w38,w51,w59,w131,w106,w143],[w40,w51,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h218 : b218.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b219 : List (List ℕ) := [[w5,w40,w51,w106,w131,w24,w64],[w38,w40,w51,w106,w131,w24,w64],[w38,w51,w106,w24,w64,w134],[w5,w38,w51,w106,w24,w64,w134]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h219 : b219.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b220 : List (List ℕ) := [[w38,w51,w106,w24,w64,w131,w134],[w25,w38,w51,w106,w131,w64],[w5,w25,w38,w51,w106,w131,w64],[w24,w25,w38,w51,w106,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h220 : b220.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b221 : List (List ℕ) := [[w38,w51,w67,w106,w131,w24],[w5,w38,w51,w67,w106,w131,w24],[w38,w51,w64,w67,w106,w131,w24],[w5,w38,w51,w106,w24,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h221 : b221.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b222 : List (List ℕ) := [[w5,w51,w106,w24,w64,w131,w147],[w5,w38,w120,w131,w24,w64],[w5,w38,w51,w120,w131,w24,w64],[w5,w38,w106,w120,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h222 : b222.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b223 : List (List ℕ) := [[w5,w38,w51,w106,w24,w64,w157],[w5,w38,w106,w24,w64,w131,w157],[w5,w38,w51,w24,w64,w138],[w5,w38,w51,w24,w64,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h223 : b223.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b224 : List (List ℕ) := [[w5,w38,w51,w24,w64,w131,w138],[w5,w38,w51,w106,w113,w131,w64],[w5,w24,w38,w51,w113,w131,w64],[w5,w38,w51,w106,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h224 : b224.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b225 : List (List ℕ) := [[w5,w38,w51,w64,w124,w131,w24],[w5,w38,w51,w64,w106,w24,w166],[w5,w24,w38,w51,w77,w106,w131],[w5,w38,w51,w64,w77,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h225 : b225.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b226 : List (List ℕ) := [[w38,w51,w106,w131,w24,w64,w182],[w5,w51,w106,w131,w24,w64,w161],[w5,w38,w106,w131,w24,w64,w152],[w5,w38,w51,w95,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h226 : b226.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b227 : List (List ℕ) := [[w5,w38,w51,w82,w106,w24,w64],[w5,w38,w51,w106,w131,w64,w170],[w5,w38,w51,w106,w131,w24,w143],[w51,w120,w123,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h227 : b227.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b228 : List (List ℕ) := [[w38,w51,w120,w123,w131,w24,w64],[w38,w51,w120,w24,w64,w147],[w51,w120,w24,w64,w131,w147],[w38,w51,w120,w24,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h228 : b228.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b229 : List (List ℕ) := [[w38,w51,w120,w24,w64,w157],[w38,w120,w24,w64,w131,w157],[w38,w51,w120,w24,w64,w131,w157],[w38,w46,w51,w64,w120,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h229 : b229.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b230 : List (List ℕ) := [[w38,w64,w68,w120,w131,w24],[w38,w51,w64,w68,w120,w131,w24],[w38,w51,w24,w64,w99,w120,w131],[w38,w51,w24,w64,w159]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h230 : b230.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b231 : List (List ℕ) := [[w38,w51,w24,w64,w120,w159],[w38,w51,w24,w64,w131,w159],[w38,w51,w24,w64,w120,w131,w159],[w38,w51,w120,w121,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h231 : b231.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b232 : List (List ℕ) := [[w24,w38,w51,w120,w121,w131,w64],[w38,w51,w64,w126,w131,w24],[w38,w51,w64,w120,w126,w131,w24],[w9,w24,w38,w51,w120,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h232 : b232.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b233 : List (List ℕ) := [[w24,w38,w51,w120,w64,w131,w139],[w12,w38,w51,w64,w120,w24,w131],[w38,w51,w64,w120,w24,w166],[w38,w51,w64,w120,w24,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h233 : b233.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b234 : List (List ℕ) := [[w24,w38,w51,w77,w120,w131],[w38,w51,w64,w77,w120,w131],[w24,w38,w51,w64,w77,w120,w131],[w51,w120,w131,w24,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h234 : b234.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b235 : List (List ℕ) := [[w38,w51,w120,w131,w24,w64,w161],[w38,w120,w131,w24,w64,w152],[w38,w51,w120,w131,w24,w64,w152],[w38,w51,w91,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h235 : b235.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b236 : List (List ℕ) := [[w38,w51,w91,w120,w131,w24,w64],[w38,w51,w82,w120,w24,w64],[w38,w51,w82,w120,w24,w64,w131],[w38,w51,w120,w131,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h236 : b236.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b237 : List (List ℕ) := [[w24,w38,w51,w120,w131,w64,w170],[w38,w51,w120,w131,w24,w143],[w38,w51,w64,w120,w131,w24,w143],[w14,w38,w51,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h237 : b237.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b238 : List (List ℕ) := [[w51,w106,w120,w123,w131,w24,w64],[w38,w51,w106,w120,w24,w64,w147],[w51,w106,w120,w24,w64,w131,w147],[w38,w51,w106,w120,w24,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h238 : b238.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b239 : List (List ℕ) := [[w38,w106,w120,w24,w64,w131,w157],[w38,w64,w68,w106,w120,w131,w24],[w38,w51,w99,w120,w24,w64,w131],[w38,w51,w120,w24,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h239 : b239.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b240 : List (List ℕ) := [[w38,w51,w106,w120,w24,w64,w138],[w38,w51,w120,w24,w64,w131,w138],[w38,w51,w113,w120,w131,w64],[w38,w51,w106,w113,w120,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h240 : b240.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b241 : List (List ℕ) := [[w24,w38,w51,w113,w120,w131,w64],[w38,w51,w106,w120,w124,w131,w24],[w38,w51,w64,w120,w124,w131,w24],[w38,w51,w106,w24,w64,w159]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h241 : b241.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b242 : List (List ℕ) := [[w38,w51,w106,w24,w64,w120,w159],[w38,w51,w106,w24,w64,w131,w159],[w3,w24,w38,w51,w106,w131,w64],[w38,w51,w106,w120,w121,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h242 : b242.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b243 : List (List ℕ) := [[w38,w46,w51,w64,w106,w131,w24],[w38,w51,w64,w106,w126,w131,w24],[w38,w51,w64,w106,w120,w24,w166],[w24,w38,w51,w77,w106,w120,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h243 : b243.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b244 : List (List ℕ) := [[w38,w51,w64,w77,w106,w120,w131],[w51,w106,w120,w131,w24,w64,w161],[w38,w106,w120,w131,w24,w64,w152],[w38,w51,w95,w120,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h244 : b244.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b245 : List (List ℕ) := [[w38,w51,w91,w106,w131,w24,w64],[w38,w51,w82,w106,w120,w24,w64],[w38,w51,w106,w120,w131,w64,w170],[w38,w51,w106,w120,w131,w24,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h245 : b245.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b246 : List (List ℕ) := [[w51,w64,w70,w131,w24,w106],[w38,w51,w64,w70,w131,w24,w106],[w46,w51,w64,w70,w131,w24,w106],[w38,w46,w51,w64,w24,w106,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h246 : b246.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b247 : List (List ℕ) := [[w46,w51,w64,w24,w106,w131,w147],[w38,w51,w64,w24,w106,w156],[w38,w46,w51,w64,w24,w106,w156],[w38,w51,w64,w24,w106,w131,w156]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h247 : b247.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b248 : List (List ℕ) := [[w38,w51,w58,w64,w131,w106],[w38,w46,w51,w58,w64,w131,w106],[w24,w38,w51,w58,w64,w131,w106],[w38,w51,w64,w119,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h248 : b248.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b249 : List (List ℕ) := [[w38,w46,w51,w64,w119,w131,w24],[w38,w51,w64,w106,w119,w131,w24],[w38,w46,w68,w131,w24,w106],[w38,w46,w51,w68,w131,w24,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h249 : b249.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b250 : List (List ℕ) := [[w38,w46,w64,w68,w131,w24,w106],[w38,w46,w51,w64,w24,w106,w157],[w38,w46,w64,w24,w106,w131,w157],[w38,w46,w51,w24,w64,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h250 : b250.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b251 : List (List ℕ) := [[w38,w46,w51,w64,w77,w131,w106],[w24,w38,w46,w51,w77,w131,w106],[w38,w46,w51,w64,w124,w131,w24],[w38,w46,w51,w106,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h251 : b251.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b252 : List (List ℕ) := [[w38,w46,w51,w64,w24,w138],[w38,w46,w51,w64,w24,w131,w138],[w38,w46,w51,w64,w24,w106,w138],[w24,w38,w46,w51,w64,w113,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h252 : b252.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b253 : List (List ℕ) := [[w38,w46,w51,w64,w106,w113,w131],[w46,w51,w64,w131,w24,w106,w161],[w38,w51,w64,w131,w24,w106,w155],[w38,w46,w64,w131,w24,w106,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h253 : b253.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b254 : List (List ℕ) := [[w38,w46,w51,w131,w24,w106,w143],[w38,w46,w51,w64,w24,w82,w106],[w38,w46,w51,w64,w131,w106,w170],[w38,w46,w51,w64,w95,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h254 : b254.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b255 : List (List ℕ) := [[w31,w38,w51,w64,w131,w24,w106],[w38,w51,w64,w68,w24,w106,w147],[w51,w64,w68,w24,w106,w131,w147],[w38,w51,w64,w68,w24,w106,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h255 : b255.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b256 : List (List ℕ) := [[w38,w64,w68,w24,w106,w131,w157],[w38,w51,w68,w24,w106,w166],[w38,w51,w64,w68,w24,w106,w166],[w38,w51,w68,w24,w106,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h256 : b256.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b257 : List (List ℕ) := [[w38,w51,w64,w68,w77,w131,w106],[w24,w38,w51,w68,w77,w131,w106],[w38,w51,w64,w68,w124,w131,w24],[w38,w51,w68,w106,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h257 : b257.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b258 : List (List ℕ) := [[w38,w51,w64,w24,w106,w167],[w38,w51,w64,w24,w68,w106,w167],[w38,w51,w64,w24,w106,w131,w167],[w3,w24,w38,w51,w64,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h258 : b258.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b259 : List (List ℕ) := [[w38,w51,w64,w68,w78,w131,w106],[w5,w38,w51,w64,w106,w131,w24],[w38,w51,w64,w68,w126,w131,w24],[w38,w51,w64,w68,w24,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h259 : b259.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b260 : List (List ℕ) := [[w38,w51,w64,w68,w24,w131,w138],[w38,w51,w64,w68,w24,w106,w138],[w24,w38,w51,w64,w68,w113,w131],[w38,w51,w64,w68,w106,w113,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h260 : b260.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b261 : List (List ℕ) := [[w51,w64,w68,w131,w24,w106,w161],[w38,w64,w68,w131,w24,w106,w152],[w38,w51,w68,w131,w24,w106,w143],[w38,w51,w64,w131,w24,w106,w142]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h261 : b261.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b262 : List (List ℕ) := [[w38,w51,w64,w68,w24,w82,w106],[w38,w51,w64,w68,w131,w106,w170],[w38,w51,w64,w68,w95,w131,w24],[w24,w41,w51,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h262 : b262.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b263 : List (List ℕ) := [[w9,w24,w41,w51,w106,w64,w131],[w24,w38,w41,w51,w106,w64,w131],[w24,w38,w53,w106,w64,w131],[w9,w24,w38,w53,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h263 : b263.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b264 : List (List ℕ) := [[w24,w38,w51,w53,w106,w64,w131],[w24,w38,w51,w64,w109,w131],[w9,w24,w38,w51,w64,w109,w131],[w24,w38,w51,w64,w106,w109,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h264 : b264.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b265 : List (List ℕ) := [[w24,w38,w51,w69,w106,w131],[w9,w24,w38,w51,w69,w106,w131],[w24,w38,w51,w64,w69,w106,w131],[w9,w24,w38,w51,w64,w113,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h265 : b265.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b266 : List (List ℕ) := [[w9,w38,w51,w64,w106,w113,w131],[w9,w24,w38,w51,w77,w106,w131],[w9,w38,w51,w64,w77,w106,w131],[w9,w38,w51,w106,w64,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h266 : b266.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b267 : List (List ℕ) := [[w9,w24,w38,w51,w106,w64,w139],[w9,w38,w51,w106,w64,w131,w139],[w9,w24,w51,w64,w106,w116,w131],[w9,w24,w38,w51,w64,w120,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h267 : b267.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b268 : List (List ℕ) := [[w9,w24,w38,w51,w106,w124,w131],[w9,w24,w38,w51,w64,w124,w131],[w9,w24,w38,w51,w64,w138],[w9,w24,w38,w51,w64,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h268 : b268.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b269 : List (List ℕ) := [[w9,w24,w38,w51,w64,w131,w138],[w9,w24,w38,w51,w64,w106,w166],[w24,w38,w51,w106,w64,w131,w180],[w9,w38,w51,w106,w64,w131,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h269 : b269.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b270 : List (List ℕ) := [[w9,w24,w51,w106,w64,w131,w161],[w9,w24,w38,w106,w64,w131,w152],[w9,w24,w38,w51,w64,w95,w131],[w9,w24,w38,w51,w106,w131,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h270 : b270.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b271 : List (List ℕ) := [[w9,w24,w38,w51,w82,w106,w64],[w24,w38,w51,w64,w113,w131,w139],[w38,w51,w64,w106,w113,w131,w139],[w38,w51,w77,w106,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h271 : b271.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b272 : List (List ℕ) := [[w24,w38,w51,w77,w106,w131,w139],[w38,w51,w64,w77,w106,w131,w139],[w24,w51,w64,w106,w116,w131,w139],[w1,w24,w38,w51,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h272 : b272.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b273 : List (List ℕ) := [[w24,w38,w51,w64,w120,w131,w139],[w3,w24,w38,w51,w106,w64,w131],[w24,w38,w51,w106,w124,w131,w139],[w24,w38,w51,w64,w124,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h273 : b273.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b274 : List (List ℕ) := [[w24,w38,w51,w64,w138,w139],[w24,w38,w51,w64,w106,w138,w139],[w24,w38,w51,w64,w131,w138,w139],[w24,w38,w51,w64,w99,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h274 : b274.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b275 : List (List ℕ) := [[w24,w38,w51,w64,w131,w144],[w24,w38,w51,w64,w106,w131,w144],[w24,w38,w51,w64,w131,w139,w144],[w24,w38,w51,w64,w106,w139,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h275 : b275.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b276 : List (List ℕ) := [[w12,w24,w38,w51,w64,w106,w131],[w24,w38,w51,w64,w106,w131,w175],[w38,w51,w106,w64,w131,w139,w170],[w24,w51,w106,w64,w131,w139,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h276 : b276.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b277 : List (List ℕ) := [[w24,w38,w106,w64,w131,w139,w152],[w24,w38,w51,w64,w95,w131,w139],[w24,w38,w51,w106,w131,w139,w143],[w24,w38,w51,w82,w106,w64,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h277 : b277.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b278 : List (List ℕ) := [[w24,w38,w51,w75,w106,w64,w131],[w24,w38,w64,w71,w99,w106,w131],[w24,w51,w64,w71,w99,w106,w131],[w51,w24,w64,w106,w114,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h278 : b278.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b279 : List (List ℕ) := [[w38,w51,w24,w64,w106,w114,w131],[w51,w24,w64,w99,w106,w114,w131],[w51,w24,w64,w99,w106,w116,w131],[w38,w24,w64,w106,w118,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h279 : b279.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b280 : List (List ℕ) := [[w38,w24,w51,w64,w106,w118,w131],[w38,w24,w64,w99,w106,w118,w131],[w38,w24,w51,w64,w99,w120,w131],[w24,w38,w51,w77,w99,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h280 : b280.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b281 : List (List ℕ) := [[w38,w51,w64,w77,w99,w106,w131],[w38,w51,w64,w106,w111,w131],[w24,w38,w51,w64,w106,w111,w131],[w38,w51,w64,w99,w106,w111,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h281 : b281.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b282 : List (List ℕ) := [[w24,w38,w51,w64,w99,w113,w131],[w38,w51,w64,w99,w106,w113,w131],[w38,w51,w24,w106,w122,w131],[w38,w51,w24,w64,w106,w122,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h282 : b282.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b283 : List (List ℕ) := [[w38,w51,w24,w99,w106,w122,w131],[w38,w51,w24,w64,w99,w124,w131],[w38,w51,w24,w99,w106,w124,w131],[w38,w51,w24,w64,w99,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h283 : b283.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b284 : List (List ℕ) := [[w38,w51,w24,w64,w99,w138],[w38,w51,w24,w64,w99,w106,w138],[w38,w51,w24,w64,w99,w131,w138],[w51,w24,w64,w99,w106,w131,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h284 : b284.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b285 : List (List ℕ) := [[w38,w24,w64,w99,w106,w131,w152],[w38,w51,w64,w99,w106,w131,w170],[w38,w51,w24,w99,w106,w131,w143],[w38,w51,w24,w64,w98,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h285 : b285.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b286 : List (List ℕ) := [[w38,w51,w24,w64,w95,w99,w131],[w38,w51,w24,w64,w82,w99,w106],[w24,w38,w64,w71,w138],[w24,w51,w64,w71,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h286 : b286.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b287 : List (List ℕ) := [[w24,w38,w51,w64,w71,w138],[w31,w38,w51,w24,w64,w138],[w38,w51,w24,w64,w73,w138],[w51,w24,w64,w138,w149]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h287 : b287.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b288 : List (List ℕ) := [[w38,w51,w24,w64,w138,w149],[w38,w24,w46,w51,w64,w138],[w38,w24,w51,w64,w68,w138],[w5,w38,w24,w51,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h288 : b288.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b289 : List (List ℕ) := [[w38,w24,w51,w64,w138,w159],[w24,w38,w51,w77,w138],[w38,w51,w64,w77,w138],[w24,w38,w51,w64,w77,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h289 : b289.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b290 : List (List ℕ) := [[w24,w38,w51,w64,w138,w144],[w12,w38,w51,w24,w64,w138],[w38,w51,w24,w64,w173],[w38,w51,w24,w64,w138,w173]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h290 : b290.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b291 : List (List ℕ) := [[w51,w24,w64,w138,w161],[w38,w51,w24,w64,w138,w161],[w38,w24,w64,w138,w152],[w38,w24,w51,w64,w138,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h291 : b291.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b292 : List (List ℕ) := [[w38,w51,w64,w138,w170],[w24,w38,w51,w64,w138,w170],[w38,w51,w24,w138,w143],[w38,w51,w24,w64,w138,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h292 : b292.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b293 : List (List ℕ) := [[w38,w51,w24,w64,w76],[w38,w51,w24,w64,w76,w138],[w24,w38,w64,w71,w131,w138],[w24,w51,w64,w71,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h293 : b293.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b294 : List (List ℕ) := [[w24,w38,w51,w64,w71,w131,w138],[w31,w38,w51,w24,w64,w131,w138],[w38,w51,w24,w64,w73,w131,w138],[w51,w24,w64,w131,w138,w149]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h294 : b294.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b295 : List (List ℕ) := [[w38,w51,w24,w64,w131,w138,w149],[w38,w24,w46,w51,w64,w131,w138],[w38,w24,w51,w64,w68,w131,w138],[w5,w38,w24,w51,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h295 : b295.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b296 : List (List ℕ) := [[w38,w24,w51,w64,w131,w138,w159],[w24,w38,w51,w77,w131,w138],[w38,w51,w64,w77,w131,w138],[w24,w38,w51,w64,w77,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h296 : b296.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b297 : List (List ℕ) := [[w24,w38,w51,w64,w131,w138,w144],[w12,w38,w51,w24,w64,w131,w138],[w38,w51,w24,w64,w138,w166],[w38,w51,w24,w64,w131,w138,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h297 : b297.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b298 : List (List ℕ) := [[w38,w51,w24,w64,w131,w173],[w38,w51,w24,w64,w131,w138,w173],[w51,w24,w64,w131,w138,w161],[w38,w51,w24,w64,w131,w138,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h298 : b298.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b299 : List (List ℕ) := [[w38,w24,w64,w131,w138,w152],[w38,w24,w51,w64,w131,w138,w152],[w38,w51,w64,w131,w138,w170],[w24,w38,w51,w64,w131,w138,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h299 : b299.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b300 : List (List ℕ) := [[w38,w51,w24,w131,w138,w143],[w38,w51,w24,w64,w131,w138,w143],[w38,w51,w24,w64,w82,w138],[w38,w51,w24,w64,w82,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h300 : b300.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b301 : List (List ℕ) := [[w38,w51,w24,w64,w76,w131],[w38,w51,w24,w64,w76,w131,w138],[w24,w38,w64,w71,w106,w138],[w24,w51,w64,w71,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h301 : b301.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b302 : List (List ℕ) := [[w24,w38,w51,w64,w71,w106,w138],[w31,w38,w51,w24,w64,w106,w138],[w38,w51,w24,w64,w73,w106,w138],[w51,w24,w64,w116,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h302 : b302.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b303 : List (List ℕ) := [[w38,w51,w24,w64,w116,w138],[w51,w24,w64,w106,w116,w138],[w38,w51,w24,w64,w106,w116,w138],[w51,w24,w64,w106,w138,w149]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h303 : b303.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b304 : List (List ℕ) := [[w38,w51,w24,w64,w106,w138,w149],[w38,w24,w46,w51,w64,w106,w138],[w38,w24,w51,w64,w68,w106,w138],[w5,w38,w24,w51,w64,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h304 : b304.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b305 : List (List ℕ) := [[w38,w24,w51,w64,w120,w138],[w38,w24,w51,w64,w106,w120,w138],[w38,w24,w51,w64,w106,w138,w159],[w24,w38,w51,w77,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h305 : b305.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b306 : List (List ℕ) := [[w38,w51,w64,w77,w106,w138],[w24,w38,w51,w64,w77,w106,w138],[w24,w38,w51,w64,w113,w138],[w38,w51,w64,w106,w113,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h306 : b306.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b307 : List (List ℕ) := [[w24,w38,w51,w64,w106,w113,w138],[w24,w38,w51,w64,w106,w138,w144],[w38,w51,w24,w64,w124,w138],[w38,w51,w24,w106,w124,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h307 : b307.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b308 : List (List ℕ) := [[w38,w51,w24,w64,w106,w124,w138],[w12,w38,w51,w24,w64,w106,w138],[w38,w51,w24,w64,w106,w173],[w38,w51,w24,w64,w106,w138,w173]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h308 : b308.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b309 : List (List ℕ) := [[w51,w24,w64,w106,w138,w161],[w38,w51,w24,w64,w106,w138,w161],[w38,w24,w64,w106,w138,w152],[w38,w24,w51,w64,w106,w138,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h309 : b309.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b310 : List (List ℕ) := [[w38,w51,w64,w106,w138,w170],[w24,w38,w51,w64,w106,w138,w170],[w38,w51,w24,w106,w138,w143],[w38,w51,w24,w64,w106,w138,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h310 : b310.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b311 : List (List ℕ) := [[w38,w51,w24,w64,w95,w138],[w38,w51,w24,w64,w95,w106,w138],[w38,w51,w24,w64,w76,w106],[w38,w51,w24,w64,w76,w106,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h311 : b311.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b312 : List (List ℕ) := [[w24,w38,w64,w71,w106,w131,w138],[w24,w51,w64,w71,w106,w131,w138],[w51,w24,w64,w116,w131,w138],[w38,w51,w24,w64,w116,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h312 : b312.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b313 : List (List ℕ) := [[w51,w24,w64,w106,w116,w131,w138],[w14,w38,w51,w24,w64,w106,w131],[w51,w24,w64,w106,w131,w138,w149],[w38,w24,w51,w64,w120,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h313 : b313.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b314 : List (List ℕ) := [[w5,w38,w24,w51,w64,w106,w131],[w24,w38,w51,w77,w106,w131,w138],[w38,w51,w64,w77,w106,w131,w138],[w24,w38,w51,w64,w113,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h314 : b314.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b315 : List (List ℕ) := [[w38,w51,w64,w106,w113,w131,w138],[w9,w24,w38,w51,w64,w106,w131],[w38,w51,w24,w64,w124,w131,w138],[w38,w51,w24,w106,w124,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h315 : b315.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b316 : List (List ℕ) := [[w38,w51,w24,w64,w106,w138,w166],[w12,w38,w51,w24,w64,w106,w131],[w38,w51,w24,w64,w106,w131,w173],[w51,w24,w64,w106,w131,w138,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h316 : b316.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b317 : List (List ℕ) := [[w38,w24,w64,w106,w131,w138,w152],[w38,w51,w64,w106,w131,w138,w170],[w38,w51,w24,w106,w131,w138,w143],[w38,w51,w24,w64,w95,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h317 : b317.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b318 : List (List ℕ) := [[w38,w51,w24,w64,w82,w106,w138],[w38,w51,w24,w64,w76,w106,w131],[w42,w51,w24,w64,w106,w131],[w12,w42,w51,w24,w64,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h318 : b318.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b319 : List (List ℕ) := [[w38,w42,w51,w24,w64,w106,w131],[w38,w24,w55,w64,w106,w131],[w12,w38,w24,w55,w64,w106,w131],[w38,w24,w51,w55,w64,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h319 : b319.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b320 : List (List ℕ) := [[w26,w38,w51,w64,w106,w131],[w12,w26,w38,w51,w64,w106,w131],[w24,w26,w38,w51,w64,w106,w131],[w38,w51,w24,w64,w110,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h320 : b320.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b321 : List (List ℕ) := [[w12,w38,w51,w24,w64,w110,w131],[w38,w51,w24,w64,w106,w110,w131],[w12,w24,w38,w64,w71,w106,w131],[w12,w24,w51,w64,w71,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h321 : b321.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b322 : List (List ℕ) := [[w12,w51,w24,w64,w106,w116,w131],[w12,w38,w24,w51,w64,w120,w131],[w12,w24,w38,w51,w77,w106,w131],[w12,w38,w51,w64,w77,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h322 : b322.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b323 : List (List ℕ) := [[w12,w24,w38,w51,w64,w113,w131],[w12,w38,w51,w64,w106,w113,w131],[w12,w38,w51,w24,w64,w124,w131],[w12,w38,w51,w24,w106,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h323 : b323.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b324 : List (List ℕ) := [[w12,w38,w51,w24,w64,w106,w166],[w12,w38,w51,w24,w106,w131,w166],[w38,w51,w24,w64,w106,w131,w179],[w12,w51,w24,w64,w106,w131,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h324 : b324.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b325 : List (List ℕ) := [[w12,w38,w24,w64,w106,w131,w152],[w12,w38,w51,w64,w106,w131,w170],[w12,w38,w51,w24,w106,w131,w143],[w12,w38,w51,w24,w64,w95,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h325 : b325.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b326 : List (List ℕ) := [[w12,w38,w51,w24,w64,w82,w106],[w24,w38,w64,w71,w106,w166],[w24,w51,w64,w71,w106,w166],[w24,w38,w51,w64,w71,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h326 : b326.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b327 : List (List ℕ) := [[w38,w51,w24,w73,w106,w166],[w38,w51,w24,w64,w73,w106,w166],[w14,w38,w51,w24,w64,w106,w166],[w51,w24,w64,w106,w116,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h327 : b327.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b328 : List (List ℕ) := [[w38,w51,w24,w64,w106,w116,w166],[w38,w51,w24,w64,w106,w166,w169],[w38,w24,w46,w51,w64,w106,w166],[w38,w24,w51,w68,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h328 : b328.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b329 : List (List ℕ) := [[w38,w24,w51,w64,w68,w106,w166],[w5,w38,w24,w51,w64,w106,w166],[w38,w24,w51,w64,w120,w166],[w38,w24,w51,w64,w106,w120,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h329 : b329.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b330 : List (List ℕ) := [[w38,w24,w51,w64,w106,w166,w167],[w38,w51,w77,w106,w166],[w24,w38,w51,w77,w106,w166],[w38,w51,w64,w77,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h330 : b330.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b331 : List (List ℕ) := [[w24,w38,w51,w64,w77,w106,w166],[w24,w38,w51,w64,w113,w166],[w38,w51,w64,w106,w113,w166],[w24,w38,w51,w64,w106,w113,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h331 : b331.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b332 : List (List ℕ) := [[w24,w38,w51,w64,w106,w166,w175],[w38,w51,w24,w64,w124,w166],[w38,w51,w24,w106,w124,w166],[w38,w51,w24,w64,w106,w124,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h332 : b332.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b333 : List (List ℕ) := [[w38,w51,w24,w64,w166,w173],[w38,w51,w24,w64,w106,w166,w173],[w51,w24,w64,w106,w161,w166],[w38,w51,w24,w64,w106,w161,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h333 : b333.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b334 : List (List ℕ) := [[w38,w24,w64,w106,w152,w166],[w38,w24,w51,w64,w106,w152,w166],[w38,w51,w64,w106,w166,w170],[w24,w38,w51,w64,w106,w166,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h334 : b334.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b335 : List (List ℕ) := [[w38,w51,w24,w106,w143,w166],[w38,w51,w24,w64,w106,w143,w166],[w38,w51,w24,w64,w95,w166],[w38,w51,w24,w64,w95,w106,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h335 : b335.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b336 : List (List ℕ) := [[w30,w38,w51,w24,w64,w106],[w30,w38,w51,w24,w64,w106,w166],[w24,w38,w64,w71,w106,w131,w166],[w24,w51,w64,w71,w106,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h336 : b336.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b337 : List (List ℕ) := [[w38,w51,w24,w73,w106,w131,w166],[w51,w24,w64,w106,w116,w131,w166],[w31,w38,w51,w24,w64,w106,w131],[w38,w24,w51,w68,w106,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h337 : b337.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b338 : List (List ℕ) := [[w38,w24,w51,w64,w120,w131,w166],[w38,w24,w46,w51,w64,w106,w131],[w38,w51,w77,w106,w131,w166],[w24,w38,w51,w77,w106,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h338 : b338.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b339 : List (List ℕ) := [[w38,w51,w64,w77,w106,w131,w166],[w24,w38,w51,w64,w113,w131,w166],[w38,w51,w64,w106,w113,w131,w166],[w38,w51,w24,w64,w124,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h339 : b339.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b340 : List (List ℕ) := [[w38,w51,w24,w106,w124,w131,w166],[w38,w51,w24,w64,w99,w106,w131],[w38,w51,w24,w64,w131,w166,w173],[w51,w24,w64,w106,w131,w161,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h340 : b340.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b341 : List (List ℕ) := [[w38,w24,w64,w106,w131,w152,w166],[w38,w51,w64,w106,w131,w166,w170],[w38,w51,w24,w106,w131,w143,w166],[w38,w51,w24,w64,w95,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h341 : b341.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b342 : List (List ℕ) := [[w38,w51,w24,w64,w82,w106,w166],[w30,w38,w51,w24,w64,w106,w131],[w9,w24,w38,w51,w113,w64,w131],[w24,w38,w51,w113,w64,w131,w139]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h342 : b342.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b343 : List (List ℕ) := [[w38,w51,w77,w113,w131],[w24,w38,w51,w77,w113,w131],[w38,w51,w64,w77,w113,w131],[w24,w38,w51,w64,w77,w113,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h343 : b343.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b344 : List (List ℕ) := [[w15,w24,w38,w51,w113,w131,w64],[w24,w38,w51,w113,w117,w131,w64],[w24,w38,w51,w113,w64,w147],[w24,w51,w113,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h344 : b344.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b345 : List (List ℕ) := [[w24,w38,w51,w113,w64,w131,w147],[w6,w24,w38,w51,w113,w131,w64],[w24,w38,w51,w113,w121,w131,w64],[w24,w38,w51,w113,w64,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h345 : b345.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b346 : List (List ℕ) := [[w24,w38,w113,w64,w131,w157],[w24,w38,w51,w113,w64,w131,w157],[w24,w38,w51,w64,w101,w113,w131],[w24,w38,w51,w64,w113,w131,w144]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h346 : b346.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b347 : List (List ℕ) := [[w24,w38,w51,w113,w128,w131],[w24,w38,w51,w64,w128,w131],[w24,w38,w51,w64,w113,w128,w131],[w38,w51,w113,w131,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h347 : b347.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b348 : List (List ℕ) := [[w24,w38,w51,w113,w131,w64,w170],[w24,w51,w113,w131,w64,w161],[w24,w38,w51,w113,w131,w64,w161],[w24,w38,w113,w131,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h348 : b348.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b349 : List (List ℕ) := [[w24,w38,w51,w113,w131,w64,w152],[w24,w38,w51,w94,w131,w64],[w24,w38,w51,w94,w113,w131,w64],[w24,w38,w51,w82,w113,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h349 : b349.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b350 : List (List ℕ) := [[w24,w38,w51,w82,w113,w64,w131],[w24,w38,w51,w113,w131,w143],[w24,w38,w51,w64,w113,w131,w143],[w15,w38,w51,w106,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h350 : b350.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b351 : List (List ℕ) := [[w38,w51,w106,w113,w117,w131,w64],[w38,w51,w106,w113,w64,w147],[w51,w106,w113,w64,w131,w147],[w38,w51,w106,w113,w64,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h351 : b351.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b352 : List (List ℕ) := [[w6,w38,w51,w106,w113,w131,w64],[w38,w51,w106,w113,w121,w131,w64],[w38,w51,w106,w113,w64,w157],[w38,w106,w113,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h352 : b352.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b353 : List (List ℕ) := [[w38,w51,w106,w113,w64,w131,w157],[w38,w51,w99,w106,w113,w64,w131],[w38,w51,w106,w113,w64,w138],[w38,w51,w106,w113,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h353 : b353.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b354 : List (List ℕ) := [[w38,w51,w113,w124,w131],[w38,w51,w106,w113,w124,w131],[w38,w51,w64,w113,w124,w131],[w38,w51,w64,w106,w113,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h354 : b354.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b355 : List (List ℕ) := [[w38,w51,w101,w106,w64,w113,w131],[w38,w51,w106,w64,w113,w131,w144],[w38,w51,w106,w113,w128,w131],[w38,w51,w64,w106,w128,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h355 : b355.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b356 : List (List ℕ) := [[w38,w51,w64,w106,w113,w128,w131],[w51,w106,w113,w131,w64,w161],[w38,w51,w106,w113,w131,w64,w161],[w38,w106,w113,w131,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h356 : b356.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b357 : List (List ℕ) := [[w38,w51,w106,w113,w131,w64,w152],[w38,w51,w95,w113,w131,w64],[w38,w51,w95,w106,w113,w131,w64],[w38,w51,w94,w106,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h357 : b357.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b358 : List (List ℕ) := [[w38,w51,w94,w106,w113,w131,w64],[w38,w51,w82,w106,w113,w64],[w38,w51,w82,w106,w113,w64,w131],[w38,w51,w106,w113,w131,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h358 : b358.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b359 : List (List ℕ) := [[w38,w51,w64,w106,w113,w131,w143],[w9,w38,w51,w106,w113,w64,w131],[w38,w51,w106,w113,w64,w131,w139],[w38,w51,w77,w106,w113,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h359 : b359.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b360 : List (List ℕ) := [[w24,w38,w51,w77,w106,w113,w131],[w38,w51,w64,w77,w106,w113,w131],[w15,w24,w38,w51,w106,w131,w64],[w24,w38,w51,w106,w113,w64,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h360 : b360.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b361 : List (List ℕ) := [[w24,w51,w106,w113,w64,w131,w147],[w6,w24,w38,w51,w106,w131,w64],[w24,w38,w51,w106,w113,w64,w157],[w24,w38,w106,w113,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h361 : b361.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b362 : List (List ℕ) := [[w24,w38,w51,w99,w113,w64,w131],[w24,w38,w51,w113,w64,w138],[w24,w38,w51,w106,w113,w64,w138],[w24,w38,w51,w113,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h362 : b362.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b363 : List (List ℕ) := [[w24,w38,w51,w113,w124,w131],[w24,w38,w51,w106,w113,w124,w131],[w24,w38,w51,w64,w113,w124,w131],[w24,w38,w51,w101,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h363 : b363.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b364 : List (List ℕ) := [[w24,w38,w51,w106,w64,w131,w144],[w24,w38,w51,w106,w128,w131],[w24,w38,w51,w106,w113,w128,w131],[w24,w38,w51,w64,w106,w128,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h364 : b364.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b365 : List (List ℕ) := [[w38,w51,w106,w113,w131,w64,w170],[w24,w51,w106,w113,w131,w64,w161],[w24,w38,w106,w113,w131,w64,w152],[w24,w38,w51,w95,w113,w131,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h365 : b365.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b366 : List (List ℕ) := [[w24,w38,w51,w94,w106,w131,w64],[w24,w38,w51,w82,w106,w113,w64],[w24,w38,w51,w106,w113,w131,w143],[w24,w32,w51,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h366 : b366.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b367 : List (List ℕ) := [[w24,w32,w38,w51,w77,w131,w106],[w24,w38,w51,w77,w80,w131,w106],[w24,w38,w47,w51,w77,w131,w106],[w24,w38,w51,w77,w78,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h367 : b367.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b368 : List (List ℕ) := [[w13,w24,w38,w51,w77,w106,w131],[w24,w38,w51,w77,w106,w131,w175],[w24,w38,w51,w77,w128,w131],[w24,w38,w51,w77,w106,w128,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h368 : b368.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b369 : List (List ℕ) := [[w38,w51,w77,w131,w106,w170],[w24,w38,w51,w77,w131,w106,w170],[w24,w51,w77,w131,w106,w161],[w24,w38,w51,w77,w131,w106,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h369 : b369.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b370 : List (List ℕ) := [[w24,w38,w77,w131,w106,w152],[w24,w38,w51,w77,w131,w106,w152],[w24,w38,w51,w131,w106,w137],[w24,w38,w51,w77,w131,w106,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h370 : b370.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b371 : List (List ℕ) := [[w24,w38,w51,w77,w82,w106],[w24,w38,w51,w77,w82,w106,w131],[w24,w38,w51,w77,w95,w131],[w24,w38,w51,w77,w95,w106,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h371 : b371.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b372 : List (List ℕ) := [[w32,w51,w64,w77,w131,w106],[w32,w38,w51,w64,w77,w131,w106],[w38,w51,w64,w77,w80,w131,w106],[w38,w47,w51,w64,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h372 : b372.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b373 : List (List ℕ) := [[w38,w51,w64,w77,w78,w131,w106],[w38,w51,w77,w124,w131],[w38,w51,w64,w77,w124,w131],[w38,w51,w77,w106,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h373 : b373.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b374 : List (List ℕ) := [[w38,w51,w64,w77,w106,w124,w131],[w13,w38,w51,w64,w77,w106,w131],[w38,w51,w64,w77,w106,w131,w175],[w38,w51,w64,w77,w128,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h374 : b374.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b375 : List (List ℕ) := [[w38,w51,w64,w77,w106,w128,w131],[w51,w64,w77,w131,w106,w161],[w38,w51,w64,w77,w131,w106,w161],[w38,w64,w77,w131,w106,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h375 : b375.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b376 : List (List ℕ) := [[w38,w51,w64,w77,w131,w106,w152],[w38,w51,w77,w131,w106,w143],[w38,w51,w64,w77,w131,w106,w143],[w38,w51,w64,w131,w106,w137]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h376 : b376.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b377 : List (List ℕ) := [[w38,w51,w64,w77,w131,w106,w137],[w38,w51,w64,w77,w82,w106],[w38,w51,w64,w77,w82,w106,w131],[w38,w51,w64,w77,w95,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h377 : b377.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b378 : List (List ℕ) := [[w38,w51,w64,w77,w95,w106,w131],[w24,w32,w51,w64,w131,w106],[w24,w32,w38,w51,w64,w131,w106],[w24,w32,w51,w64,w77,w131,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h378 : b378.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b379 : List (List ℕ) := [[w24,w38,w47,w51,w64,w131,w106],[w24,w38,w51,w77,w124,w131],[w24,w38,w51,w64,w77,w124,w131],[w24,w38,w51,w77,w106,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h379 : b379.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b380 : List (List ℕ) := [[w13,w24,w38,w51,w64,w106,w131],[w24,w38,w51,w64,w77,w128,w131],[w38,w51,w64,w77,w131,w106,w170],[w24,w51,w64,w77,w131,w106,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h380 : b380.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b381 : List (List ℕ) := [[w24,w38,w64,w77,w131,w106,w152],[w24,w38,w51,w77,w131,w106,w143],[w24,w38,w51,w64,w131,w106,w137],[w24,w38,w51,w64,w77,w82,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h381 : b381.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b382 : List (List ℕ) := [[w24,w38,w51,w64,w77,w95,w131],[w36,w38,w51,w106,w124,w131,w24],[w38,w51,w106,w124,w125,w131,w24],[w38,w51,w106,w124,w24,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h382 : b382.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b383 : List (List ℕ) := [[w51,w106,w124,w24,w131,w147],[w38,w51,w106,w124,w24,w131,w147],[w38,w49,w51,w106,w124,w131,w24],[w38,w51,w106,w124,w126,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h383 : b383.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b384 : List (List ℕ) := [[w38,w51,w106,w124,w24,w157],[w38,w106,w124,w24,w131,w157],[w38,w51,w106,w124,w24,w131,w157],[w38,w51,w99,w106,w124,w24,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h384 : b384.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b385 : List (List ℕ) := [[w38,w51,w106,w124,w24,w138],[w38,w51,w106,w124,w24,w131,w138],[w38,w51,w102,w106,w24,w124,w131],[w38,w51,w106,w24,w124,w173]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h385 : b385.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b386 : List (List ℕ) := [[w38,w51,w106,w24,w124,w131,w173],[w38,w51,w106,w124,w128,w131],[w24,w38,w51,w106,w124,w128,w131],[w51,w106,w124,w131,w24,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h386 : b386.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b387 : List (List ℕ) := [[w38,w51,w106,w124,w131,w24,w161],[w38,w106,w124,w131,w24,w152],[w38,w51,w106,w124,w131,w24,w152],[w38,w51,w95,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h387 : b387.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b388 : List (List ℕ) := [[w38,w51,w95,w106,w124,w131,w24],[w38,w51,w88,w106,w131,w24],[w38,w51,w88,w106,w124,w131,w24],[w38,w51,w82,w106,w124,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h388 : b388.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b389 : List (List ℕ) := [[w38,w51,w82,w106,w124,w24,w131],[w38,w51,w106,w124,w131,w170],[w24,w38,w51,w106,w124,w131,w170],[w36,w38,w51,w64,w124,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h389 : b389.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b390 : List (List ℕ) := [[w38,w51,w64,w124,w125,w131,w24],[w38,w51,w64,w124,w24,w147],[w51,w64,w124,w24,w131,w147],[w38,w51,w64,w124,w24,w131,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h390 : b390.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b391 : List (List ℕ) := [[w38,w49,w51,w64,w124,w131,w24],[w38,w51,w64,w124,w126,w131,w24],[w38,w51,w64,w124,w24,w157],[w38,w64,w124,w24,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h391 : b391.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b392 : List (List ℕ) := [[w38,w51,w64,w124,w24,w131,w157],[w12,w38,w51,w64,w124,w24,w131],[w38,w51,w64,w124,w24,w166],[w38,w51,w64,w124,w24,w131,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h392 : b392.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b393 : List (List ℕ) := [[w38,w51,w64,w24,w102,w124,w131],[w38,w51,w64,w24,w173],[w38,w51,w64,w24,w124,w173],[w38,w51,w64,w24,w131,w173]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h393 : b393.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b394 : List (List ℕ) := [[w38,w51,w64,w24,w124,w131,w173],[w38,w51,w64,w124,w128,w131],[w24,w38,w51,w64,w124,w128,w131],[w51,w64,w124,w131,w24,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h394 : b394.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b395 : List (List ℕ) := [[w38,w51,w64,w124,w131,w24,w161],[w38,w64,w124,w131,w24,w152],[w38,w51,w64,w124,w131,w24,w152],[w38,w51,w124,w131,w24,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h395 : b395.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b396 : List (List ℕ) := [[w38,w51,w64,w124,w131,w24,w143],[w38,w51,w64,w88,w131,w24],[w38,w51,w64,w88,w124,w131,w24],[w38,w51,w64,w82,w124,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h396 : b396.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b397 : List (List ℕ) := [[w38,w51,w64,w82,w124,w24,w131],[w38,w51,w64,w124,w131,w170],[w24,w38,w51,w64,w124,w131,w170],[w36,w38,w51,w64,w106,w131,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h397 : b397.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b398 : List (List ℕ) := [[w38,w51,w64,w106,w124,w24,w147],[w51,w64,w106,w124,w24,w131,w147],[w38,w49,w51,w64,w106,w131,w24],[w38,w51,w64,w106,w124,w24,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h398 : b398.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b399 : List (List ℕ) := [[w38,w64,w106,w124,w24,w131,w157],[w12,w38,w51,w106,w124,w24,w131],[w38,w51,w106,w124,w24,w166],[w38,w51,w64,w106,w124,w24,w166]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h399 : b399.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b400 : List (List ℕ) := [[w38,w51,w106,w124,w24,w131,w166],[w38,w51,w64,w99,w124,w24,w131],[w38,w51,w64,w124,w24,w138],[w38,w51,w64,w106,w124,w24,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h400 : b400.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b401 : List (List ℕ) := [[w38,w51,w64,w124,w24,w131,w138],[w38,w51,w64,w102,w106,w24,w131],[w38,w51,w64,w106,w24,w173],[w38,w51,w64,w106,w24,w124,w173]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h401 : b401.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b402 : List (List ℕ) := [[w38,w51,w64,w106,w24,w131,w173],[w38,w51,w64,w106,w124,w128,w131],[w51,w64,w106,w124,w131,w24,w161],[w38,w64,w106,w124,w131,w24,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h402 : b402.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b403 : List (List ℕ) := [[w38,w51,w106,w124,w131,w24,w143],[w38,w51,w64,w95,w124,w131,w24],[w38,w51,w64,w88,w106,w131,w24],[w38,w51,w64,w82,w106,w124,w24]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h403 : b403.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b404 : List (List ℕ) := [[w38,w51,w64,w106,w124,w131,w170],[w23,w51,w131,w106,w64,w161],[w23,w24,w51,w131,w106,w64,w161],[w24,w51,w131,w106,w64,w161,w162]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h404 : b404.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b405 : List (List ℕ) := [[w51,w104,w106,w131,w24,w64,w161],[w51,w106,w131,w24,w64,w164],[w51,w106,w131,w24,w64,w161,w164],[w51,w56,w64,w131,w24,w106,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h405 : b405.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b406 : List (List ℕ) := [[w51,w64,w131,w24,w106,w161,w177],[w131,w24,w106,w64,w152,w161],[w51,w131,w24,w106,w64,w152,w161],[w51,w24,w82,w106,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h406 : b406.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b407 : List (List ℕ) := [[w51,w24,w82,w106,w64,w131,w161],[w51,w131,w106,w64,w161,w170],[w24,w51,w131,w106,w64,w161,w170],[w51,w95,w131,w24,w64,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h407 : b407.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b408 : List (List ℕ) := [[w51,w95,w106,w131,w24,w64,w161],[w51,w131,w24,w106,w143,w161],[w51,w64,w131,w24,w106,w143,w161],[w38,w51,w131,w24,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h408 : b408.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b409 : List (List ℕ) := [[w38,w51,w131,w24,w106,w64,w161],[w38,w24,w51,w106,w64,w157,w161],[w38,w24,w106,w64,w131,w157,w161],[w23,w38,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h409 : b409.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b410 : List (List ℕ) := [[w23,w24,w38,w51,w131,w106,w64],[w23,w38,w51,w131,w106,w64,w161],[w24,w38,w51,w131,w106,w64,w162],[w38,w51,w104,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h410 : b410.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b411 : List (List ℕ) := [[w38,w51,w106,w131,w24,w64,w164],[w38,w51,w56,w64,w131,w24,w106],[w38,w51,w64,w131,w24,w106,w177],[w38,w131,w24,w106,w64,w152,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h411 : b411.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b412 : List (List ℕ) := [[w38,w51,w24,w82,w106,w64,w161],[w38,w51,w131,w106,w64,w161,w170],[w38,w51,w95,w131,w24,w64,w161],[w38,w51,w131,w24,w106,w143,w161]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h412 : b412.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b413 : List (List ℕ) := [[w24,w38,w106,w64,w147,w152],[w24,w38,w106,w64,w131,w147,w152],[w22,w38,w131,w106,w64,w152],[w22,w24,w38,w131,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h413 : b413.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b414 : List (List ℕ) := [[w24,w38,w131,w106,w64,w152,w153],[w38,w105,w131,w24,w64,w152],[w38,w105,w106,w131,w24,w64,w152],[w38,w106,w131,w24,w64,w152,w154]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h414 : b414.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b415 : List (List ℕ) := [[w35,w38,w64,w131,w24,w106,w152],[w38,w64,w131,w24,w106,w152,w181],[w38,w24,w82,w106,w64,w152],[w38,w24,w82,w106,w64,w131,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h415 : b415.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b416 : List (List ℕ) := [[w38,w131,w106,w64,w152,w170],[w24,w38,w131,w106,w64,w152,w170],[w38,w95,w131,w24,w64,w152],[w38,w95,w106,w131,w24,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h416 : b416.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b417 : List (List ℕ) := [[w38,w131,w24,w106,w143,w152],[w38,w64,w131,w24,w106,w143,w152],[w38,w51,w131,w24,w106,w64,w152],[w38,w51,w24,w106,w64,w147,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h417 : b417.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b418 : List (List ℕ) := [[w51,w24,w106,w64,w131,w147,w152],[w38,w51,w24,w64,w138,w152],[w38,w51,w24,w64,w131,w138,w152],[w38,w51,w24,w64,w106,w138,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h418 : b418.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b419 : List (List ℕ) := [[w38,w51,w24,w64,w106,w152,w166],[w22,w38,w51,w131,w106,w64],[w22,w24,w38,w51,w131,w106,w64],[w22,w38,w51,w131,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h419 : b419.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b420 : List (List ℕ) := [[w24,w38,w51,w131,w106,w64,w153],[w38,w51,w105,w131,w24,w64],[w38,w51,w105,w106,w131,w24,w64],[w38,w51,w105,w131,w24,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h420 : b420.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b421 : List (List ℕ) := [[w38,w51,w106,w131,w24,w64,w154],[w35,w38,w51,w64,w131,w24,w106],[w38,w51,w64,w131,w24,w106,w181],[w38,w51,w24,w82,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h421 : b421.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b422 : List (List ℕ) := [[w38,w51,w131,w106,w64,w152,w170],[w38,w51,w95,w131,w24,w64,w152],[w38,w51,w131,w24,w106,w143,w152],[w24,w38,w71,w82,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h422 : b422.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b423 : List (List ℕ) := [[w24,w51,w71,w82,w106,w64],[w24,w38,w51,w71,w82,w106,w64],[w14,w38,w51,w24,w82,w64,w106],[w51,w24,w82,w64,w106,w116]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h423 : b423.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b424 : List (List ℕ) := [[w38,w51,w24,w82,w64,w106,w116],[w31,w38,w51,w24,w64,w82,w106],[w38,w51,w24,w64,w73,w82,w106],[w5,w38,w24,w51,w82,w64,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h424 : b424.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b425 : List (List ℕ) := [[w38,w24,w51,w82,w64,w120],[w38,w24,w51,w82,w64,w106,w120],[w38,w24,w46,w51,w64,w82,w106],[w38,w24,w51,w64,w68,w82,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h425 : b425.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b426 : List (List ℕ) := [[w21,w24,w38,w51,w82,w106,w64],[w24,w38,w51,w82,w83,w106,w64],[w24,w38,w51,w82,w64,w113],[w38,w51,w82,w64,w106,w113]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h426 : b426.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b427 : List (List ℕ) := [[w24,w38,w51,w82,w64,w106,w113],[w19,w38,w51,w24,w64,w82],[w19,w38,w51,w24,w64,w82,w106],[w38,w51,w24,w64,w106,w127]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h427 : b427.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b428 : List (List ℕ) := [[w38,w51,w24,w64,w82,w106,w127],[w38,w51,w24,w63,w64,w82,w106],[w38,w51,w24,w64,w84,w106],[w38,w51,w24,w64,w82,w84,w106]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h428 : b428.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b429 : List (List ℕ) := [[w38,w51,w24,w82,w106,w124],[w38,w51,w24,w64,w82,w124],[w38,w51,w24,w64,w82,w106,w124],[w38,w24,w51,w82,w106,w64,w152]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h429 : b429.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b430 : List (List ℕ) := [[w38,w51,w82,w106,w64,w170],[w24,w38,w51,w82,w106,w64,w170],[w38,w51,w24,w106,w64,w131],[w38,w51,w24,w82,w106,w64,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h430 : b430.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b431 : List (List ℕ) := [[w38,w51,w24,w82,w64,w95],[w38,w51,w24,w82,w64,w95,w106],[w38,w51,w24,w82,w106,w143],[w38,w51,w24,w64,w82,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h431 : b431.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b432 : List (List ℕ) := [[w24,w38,w71,w82,w106,w64,w131],[w24,w51,w71,w82,w106,w64,w131],[w51,w24,w82,w64,w106,w116,w131],[w38,w24,w51,w82,w64,w120,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h432 : b432.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b433 : List (List ℕ) := [[w21,w24,w38,w51,w106,w64,w131],[w24,w38,w51,w83,w106,w64,w131],[w24,w38,w51,w82,w64,w113,w131],[w38,w51,w82,w64,w106,w113,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h433 : b433.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b434 : List (List ℕ) := [[w19,w38,w51,w24,w64,w131],[w19,w38,w51,w24,w64,w82,w131],[w19,w38,w51,w24,w64,w106,w131],[w38,w51,w24,w64,w106,w127,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h434 : b434.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b435 : List (List ℕ) := [[w38,w51,w24,w63,w64,w106,w131],[w38,w51,w24,w64,w84,w106,w131],[w38,w51,w24,w82,w106,w124,w131],[w38,w51,w24,w64,w82,w124,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h435 : b435.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b436 : List (List ℕ) := [[w38,w51,w24,w82,w64,w99,w106],[w38,w51,w24,w82,w64,w138],[w38,w51,w24,w82,w64,w106,w138],[w38,w51,w24,w82,w64,w131,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h436 : b436.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b437 : List (List ℕ) := [[w38,w51,w82,w106,w64,w131,w170],[w38,w51,w24,w82,w64,w95,w131],[w38,w51,w24,w82,w106,w131,w143],[w37,w38,w51,w131,w106,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h437 : b437.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b438 : List (List ℕ) := [[w38,w51,w131,w106,w64,w171],[w38,w51,w131,w106,w64,w170,w171],[w38,w50,w51,w131,w106,w64,w170],[w38,w51,w131,w106,w64,w172]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h438 : b438.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b439 : List (List ℕ) := [[w38,w51,w131,w106,w64,w170,w172],[w38,w51,w106,w64,w130,w131,w170],[w38,w51,w106,w64,w131,w170,w174],[w38,w51,w95,w131,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h439 : b439.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b440 : List (List ℕ) := [[w38,w51,w95,w106,w131,w64,w170],[w38,w51,w131,w106,w143,w170],[w38,w51,w64,w131,w106,w143,w170],[w24,w38,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h440 : b440.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b441 : List (List ℕ) := [[w24,w38,w51,w131,w106,w64,w170],[w24,w37,w38,w51,w131,w106,w64],[w24,w38,w51,w131,w106,w64,w171],[w24,w38,w50,w51,w131,w106,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h441 : b441.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b442 : List (List ℕ) := [[w24,w38,w51,w131,w106,w64,w172],[w24,w38,w51,w106,w64,w130,w131],[w24,w38,w51,w106,w64,w131,w174],[w24,w38,w51,w95,w131,w64,w170]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h442 : b442.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b443 : List (List ℕ) := [[w24,w38,w51,w131,w106,w143,w170],[w33,w51,w95,w131,w24,w64],[w33,w38,w51,w95,w131,w24,w64],[w38,w51,w95,w97,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h443 : b443.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b444 : List (List ℕ) := [[w38,w51,w95,w24,w64,w147],[w51,w95,w24,w64,w131,w147],[w38,w51,w95,w24,w64,w131,w147],[w38,w48,w51,w95,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h444 : b444.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b445 : List (List ℕ) := [[w38,w51,w96,w131,w24,w64],[w38,w51,w95,w96,w131,w24,w64],[w38,w51,w95,w24,w64,w157],[w38,w95,w24,w64,w131,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h445 : b445.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b446 : List (List ℕ) := [[w38,w51,w95,w24,w64,w131,w157],[w38,w51,w24,w64,w87,w95],[w38,w51,w24,w64,w87,w95,w131],[w38,w51,w24,w64,w131,w176]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h446 : b446.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b447 : List (List ℕ) := [[w38,w51,w24,w64,w95,w131,w176],[w9,w24,w38,w51,w95,w64,w131],[w24,w38,w51,w95,w64,w131,w139],[w12,w38,w51,w64,w95,w24,w131]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h447 : b447.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b448 : List (List ℕ) := [[w38,w51,w64,w95,w24,w166],[w38,w51,w64,w95,w24,w131,w166],[w38,w51,w106,w131,w24,w64],[w38,w51,w95,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h448 : b448.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b449 : List (List ℕ) := [[w38,w51,w82,w95,w24,w64],[w38,w51,w82,w95,w24,w64,w131],[w38,w51,w95,w131,w24,w143],[w38,w51,w64,w95,w131,w24,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h449 : b449.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b450 : List (List ℕ) := [[w33,w51,w106,w131,w24,w64],[w33,w38,w51,w106,w131,w24,w64],[w33,w51,w95,w106,w131,w24,w64],[w38,w51,w97,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h450 : b450.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b451 : List (List ℕ) := [[w38,w51,w95,w106,w24,w64,w147],[w51,w95,w106,w24,w64,w131,w147],[w38,w48,w51,w106,w131,w24,w64],[w38,w51,w96,w106,w131,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h451 : b451.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b452 : List (List ℕ) := [[w38,w51,w95,w106,w24,w64,w157],[w38,w95,w106,w24,w64,w131,w157],[w38,w51,w87,w106,w24,w64],[w38,w51,w87,w95,w106,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h452 : b452.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b453 : List (List ℕ) := [[w38,w51,w87,w106,w24,w64,w131],[w38,w51,w106,w24,w64,w131,w176],[w38,w51,w95,w24,w64,w99,w131],[w38,w51,w95,w24,w64,w138]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h453 : b453.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b454 : List (List ℕ) := [[w38,w51,w95,w24,w64,w106,w138],[w38,w51,w95,w24,w64,w131,w138],[w38,w51,w64,w95,w106,w24,w166],[w38,w51,w82,w95,w106,w24,w64]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h454 : b454.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b455 : List (List ℕ) := [[w38,w51,w95,w106,w131,w24,w143],[w16,w38,w51,w131,w24,w106,w143],[w38,w51,w131,w24,w106,w143,w151],[w7,w38,w51,w131,w24,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h455 : b455.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b456 : List (List ℕ) := [[w38,w51,w131,w24,w106,w143,w163],[w38,w51,w24,w106,w129,w143],[w38,w51,w24,w106,w129,w131,w143],[w38,w51,w24,w106,w131,w143,w145]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h456 : b456.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b457 : List (List ℕ) := [[w38,w51,w64,w131,w24,w106],[w38,w51,w64,w131,w24,w106,w143],[w38,w51,w64,w24,w106,w143,w147],[w51,w64,w24,w106,w131,w143,w147]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h457 : b457.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b458 : List (List ℕ) := [[w16,w38,w51,w64,w131,w24,w106],[w38,w51,w64,w131,w24,w106,w151],[w38,w51,w64,w24,w106,w143,w157],[w38,w64,w24,w106,w131,w143,w157]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h458 : b458.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b459 : List (List ℕ) := [[w7,w38,w51,w64,w131,w24,w106],[w38,w51,w64,w131,w24,w106,w163],[w38,w51,w64,w24,w138,w143],[w38,w51,w64,w24,w131,w138,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h459 : b459.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b460 : List (List ℕ) := [[w38,w51,w64,w24,w106,w138,w143],[w38,w51,w64,w24,w106,w129],[w38,w51,w64,w24,w106,w129,w131],[w38,w51,w64,w24,w106,w129,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h460 : b460.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def b461 : List (List ℕ) := [[w38,w51,w64,w24,w106,w131,w145],[w38,w51,w64,w24,w82,w106,w143]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma h461 : b461.all (fun ws => !nopt 8 ws) = true := by decide +kernel
def p0 := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19]
lemma hp0 : p0.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p0, List.all_cons, List.all_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, Bool.and_self]
def p1 := [b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39]
lemma hp1 : p1.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p1, List.all_cons, List.all_nil, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, Bool.and_self]
def p2 := [b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59]
lemma hp2 : p2.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p2, List.all_cons, List.all_nil, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, Bool.and_self]
def p3 := [b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79]
lemma hp3 : p3.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p3, List.all_cons, List.all_nil, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, h73, h74, h75, h76, h77, h78, h79, Bool.and_self]
def p4 := [b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99]
lemma hp4 : p4.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p4, List.all_cons, List.all_nil, h80, h81, h82, h83, h84, h85, h86, h87, h88, h89, h90, h91, h92, h93, h94, h95, h96, h97, h98, h99, Bool.and_self]
def p5 := [b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119]
lemma hp5 : p5.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p5, List.all_cons, List.all_nil, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119, Bool.and_self]
def p6 := [b120, b121, b122, b123, b124, b125, b126, b127, b128, b129, b130, b131, b132, b133, b134, b135, b136, b137, b138, b139]
lemma hp6 : p6.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p6, List.all_cons, List.all_nil, h120, h121, h122, h123, h124, h125, h126, h127, h128, h129, h130, h131, h132, h133, h134, h135, h136, h137, h138, h139, Bool.and_self]
def p7 := [b140, b141, b142, b143, b144, b145, b146, b147, b148, b149, b150, b151, b152, b153, b154, b155, b156, b157, b158, b159]
lemma hp7 : p7.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p7, List.all_cons, List.all_nil, h140, h141, h142, h143, h144, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159, Bool.and_self]
def p8 := [b160, b161, b162, b163, b164, b165, b166, b167, b168, b169, b170, b171, b172, b173, b174, b175, b176, b177, b178, b179]
lemma hp8 : p8.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p8, List.all_cons, List.all_nil, h160, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175, h176, h177, h178, h179, Bool.and_self]
def p9 := [b180, b181, b182, b183, b184, b185, b186, b187, b188, b189, b190, b191, b192, b193, b194, b195, b196, b197, b198, b199]
lemma hp9 : p9.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p9, List.all_cons, List.all_nil, h180, h181, h182, h183, h184, h185, h186, h187, h188, h189, h190, h191, h192, h193, h194, h195, h196, h197, h198, h199, Bool.and_self]
def p10 := [b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219]
lemma hp10 : p10.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p10, List.all_cons, List.all_nil, h200, h201, h202, h203, h204, h205, h206, h207, h208, h209, h210, h211, h212, h213, h214, h215, h216, h217, h218, h219, Bool.and_self]
def p11 := [b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239]
lemma hp11 : p11.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p11, List.all_cons, List.all_nil, h220, h221, h222, h223, h224, h225, h226, h227, h228, h229, h230, h231, h232, h233, h234, h235, h236, h237, h238, h239, Bool.and_self]
def p12 := [b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255, b256, b257, b258, b259]
lemma hp12 : p12.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p12, List.all_cons, List.all_nil, h240, h241, h242, h243, h244, h245, h246, h247, h248, h249, h250, h251, h252, h253, h254, h255, h256, h257, h258, h259, Bool.and_self]
def p13 := [b260, b261, b262, b263, b264, b265, b266, b267, b268, b269, b270, b271, b272, b273, b274, b275, b276, b277, b278, b279]
lemma hp13 : p13.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p13, List.all_cons, List.all_nil, h260, h261, h262, h263, h264, h265, h266, h267, h268, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, Bool.and_self]
def p14 := [b280, b281, b282, b283, b284, b285, b286, b287, b288, b289, b290, b291, b292, b293, b294, b295, b296, b297, b298, b299]
lemma hp14 : p14.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p14, List.all_cons, List.all_nil, h280, h281, h282, h283, h284, h285, h286, h287, h288, h289, h290, h291, h292, h293, h294, h295, h296, h297, h298, h299, Bool.and_self]
def p15 := [b300, b301, b302, b303, b304, b305, b306, b307, b308, b309, b310, b311, b312, b313, b314, b315, b316, b317, b318, b319]
lemma hp15 : p15.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p15, List.all_cons, List.all_nil, h300, h301, h302, h303, h304, h305, h306, h307, h308, h309, h310, h311, h312, h313, h314, h315, h316, h317, h318, h319, Bool.and_self]
def p16 := [b320, b321, b322, b323, b324, b325, b326, b327, b328, b329, b330, b331, b332, b333, b334, b335, b336, b337, b338, b339]
lemma hp16 : p16.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p16, List.all_cons, List.all_nil, h320, h321, h322, h323, h324, h325, h326, h327, h328, h329, h330, h331, h332, h333, h334, h335, h336, h337, h338, h339, Bool.and_self]
def p17 := [b340, b341, b342, b343, b344, b345, b346, b347, b348, b349, b350, b351, b352, b353, b354, b355, b356, b357, b358, b359]
lemma hp17 : p17.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p17, List.all_cons, List.all_nil, h340, h341, h342, h343, h344, h345, h346, h347, h348, h349, h350, h351, h352, h353, h354, h355, h356, h357, h358, h359, Bool.and_self]
def p18 := [b360, b361, b362, b363, b364, b365, b366, b367, b368, b369, b370, b371, b372, b373, b374, b375, b376, b377, b378, b379]
lemma hp18 : p18.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p18, List.all_cons, List.all_nil, h360, h361, h362, h363, h364, h365, h366, h367, h368, h369, h370, h371, h372, h373, h374, h375, h376, h377, h378, h379, Bool.and_self]
def p19 := [b380, b381, b382, b383, b384, b385, b386, b387, b388, b389, b390, b391, b392, b393, b394, b395, b396, b397, b398, b399]
lemma hp19 : p19.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p19, List.all_cons, List.all_nil, h380, h381, h382, h383, h384, h385, h386, h387, h388, h389, h390, h391, h392, h393, h394, h395, h396, h397, h398, h399, Bool.and_self]
def p20 := [b400, b401, b402, b403, b404, b405, b406, b407, b408, b409, b410, b411, b412, b413, b414, b415, b416, b417, b418, b419]
lemma hp20 : p20.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p20, List.all_cons, List.all_nil, h400, h401, h402, h403, h404, h405, h406, h407, h408, h409, h410, h411, h412, h413, h414, h415, h416, h417, h418, h419, Bool.and_self]
def p21 := [b420, b421, b422, b423, b424, b425, b426, b427, b428, b429, b430, b431, b432, b433, b434, b435, b436, b437, b438, b439]
lemma hp21 : p21.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p21, List.all_cons, List.all_nil, h420, h421, h422, h423, h424, h425, h426, h427, h428, h429, h430, h431, h432, h433, h434, h435, h436, h437, h438, h439, Bool.and_self]
def p22 := [b440, b441, b442, b443, b444, b445, b446, b447, b448, b449, b450, b451, b452, b453, b454, b455, b456, b457, b458, b459]
lemma hp22 : p22.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p22, List.all_cons, List.all_nil, h440, h441, h442, h443, h444, h445, h446, h447, h448, h449, h450, h451, h452, h453, h454, h455, h456, h457, h458, h459, Bool.and_self]
def p23 := [b460, b461]
lemma hp23 : p23.all (fun b => b.all (fun w => !nopt 8 w)) = true := by
  simp only [p23, List.all_cons, List.all_nil, h460, h461, Bool.and_self]
def tiles := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23]
lemma tiles_good : tiles.all (fun a => a.all (fun b => b.all (fun w => !nopt 8 w))) = true := by
  simp only [tiles, List.all_cons, List.all_nil, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19, hp20, hp21, hp22, hp23, Bool.and_self]
set_option maxRecDepth 100000 in
def refs : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,16,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,4,117,170,276,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,5,6,118,119,171,172,277,278,356,357,358,359,360,361,362,142,363,364,365,356,366,367,359,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,330,331,332,362,401,364,402,403,404,405,406,7,8,120,173,174,279,407,408,409,144,410,298,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,9,10,121,443,444,445,446,356,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,468,79,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,492,493,494,495,338,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,11,122,443,444,520,521,522,338,357,358,407,498,523,524,525,146,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,366,542,412,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,12,123,567,568,569,570,571,339,359,498,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,13,14,124,567,568,569,593,594,360,361,408,523,595,596,148,597,598,599,600,601,602,603,604,605,606,607,608,609,610,611,612,613,368,614,414,615,544,616,617,618,619,620,621,622,623,624,625,626,627,340,370,415,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,654,655,656,657,658,659,660,661,662,663,664,665,666,667,668,669,670,671,672,673,674,675,676,677,678,679,680,341,371,416,681,682,683,684,685,228,686,230,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,709,710,711,712,713,714,715,716,717,718,719,720,721,722,723,724,725,726,372,727,728,729,730,229,731,231,232,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,749,750,751,752,753,754,755,756,757,758,759,760,761,762,763,764,765,766,767,768,769,770,771,772,773,774,775,776,777,778,779,780,781,782,783,784,362,785,786,787,788,789,790,791,128,60,180,220,475,640,734,792,793,794,795,796,797,798,799,800,801,802,803,804,805,61,129,62,130,333,142,806,181,221,284,450,476,528,574,599,641,643,735,737,807,808,809,810,811,812,813,814,815,816,807,817,818,819,812,820,821,822,823,824,825,826,827,828,829,830,831,832,833,834,835,836,837,838,839,840,841,842,843,844,333,401,785,786,787,815,845,846,847,848,849,850,63,131,64,851,144,182,222,477,642,644,736,852,853,854,855,410,745,856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,65,132,66,468,887,888,373,889,890,891,892,893,807,894,895,896,897,898,899,900,901,902,903,904,905,906,907,908,909,910,133,67,134,447,911,912,913,914,915,342,374,417,575,600,916,917,918,792,808,809,852,853,919,920,921,922,923,924,925,926,792,927,857,928,919,929,930,931,932,933,934,935,936,937,938,939,940,941,942,943,944,945,946,947,948,949,950,135,68,447,469,524,470,951,79,146,952,953,954,375,889,890,891,955,956,810,811,854,957,958,959,960,961,962,963,964,965,966,537,967,968,969,970,818,971,859,972,973,974,975,976,977,978,979,980,981,982,983,984,985,986,136,69,987,988,376,478,989,990,991,992,993,994,995,996,997,998,999,1000,1001,1002,812,919,1003,1004,1005,1006,1007,1008,1009,1010,1011,1012,1013,1014,1015,1016,1017,1018,1019,70,137,71,595,1020,148,1021,1022,377,479,998,999,1000,1023,1024,813,814,855,920,921,957,1025,1026,1027,1028,1029,1030,1031,609,1032,1033,1034,1035,820,1036,861,1037,929,1038,973,1039,1040,1041,1042,1043,1044,1045,1046,1047,1048,1049,1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061,1062,364,815,1063,1064,1065,1066,1067,1068,1069,25,83,1070,295,241,1071,742,697,1072,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,402,845,1085,1086,1087,1088,1089,1067,1068,1069,26,84,1090,242,296,243,1091,298,1092,698,743,699,1093,745,1094,1095,1096,1097,1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109,1110,1111,1112,1113,1114,378,1115,1116,1117,1118,301,249,822,1119,1120,1121,1122,754,705,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145,1146,1147,1148,343,379,418,1149,1150,451,1151,1152,793,823,862,1153,1154,1155,662,1156,1157,1158,1159,1074,1160,1161,1162,1163,1164,1165,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175,1176,344,380,419,1177,1178,250,302,252,304,453,1179,1180,794,824,863,1181,1182,755,706,757,1183,759,1184,1185,1186,1187,1074,1076,1096,1098,1076,1100,1188,1161,1189,1190,1191,1189,1192,1193,1194,1195,1196,1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,345,381,420,1209,1210,451,452,1211,1212,1213,1214,452,203,1215,1216,795,825,864,1217,1218,1155,1219,1220,1221,1219,663,1222,1223,1224,1225,1226,1227,1228,1075,1229,1230,1231,1232,1233,1234,1235,1236,1237,1238,1239,1240,1241,1242,1243,1244,1245,1246,1247,1248,1249,382,453,1250,1251,1252,251,303,253,1253,255,306,1254,826,1183,1255,756,707,1256,760,1257,1258,1259,1260,1075,1097,1261,1101,1262,1263,1233,1264,1265,1266,1136,1137,1138,1267,1268,1269,1270,1271,1272,1273,1274,1275,1276,1277,1278,1279,1280,1281,1282,1283,1284,1285,1286,1287,383,1288,307,257,827,1289,762,711,1290,1291,1292,1293,1294,1295,1296,1297,1161,1233,1189,1298,1299,1300,1301,1302,1303,1304,1305,1306,1307,346,384,421,576,1308,1309,1310,1311,1312,576,206,1313,796,828,865,1314,1315,1316,1317,1318,1319,1314,667,1320,1321,1322,1323,1324,1325,1326,1327,1077,1328,1329,1330,1331,1135,1162,1234,1332,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342,1343,1344,1345,1346,1347,385,1348,1349,308,258,1350,310,829,1351,1352,763,712,1353,765,1354,1355,1356,1357,1358,1077,1103,1261,1105,1359,1360,1296,1297,1135,1190,1264,1191,1361,1192,1266,1362,1363,1364,1365,1366,1367,1368,1369,334,403,788,846,847,1370,1371,1372,1373,1374,1375,35,93,153,1376,1377,1378,1379,1380,584,619,1381,857,1382,1383,1384,1385,1011,1042,1386,1100,1387,1388,1389,1390,1292,1325,1357,1391,1392,1393,1394,1395,1396,1397,1398,1399,1400,1401,1402,36,94,154,454,485,532,1403,366,1404,1405,1406,1407,585,620,897,962,963,1408,818,1409,1410,1411,1412,1012,1043,1413,1414,1415,1416,1417,1418,1419,1420,1421,1422,1423,1424,1293,1326,1358,1425,1426,1427,1428,1429,1430,1431,1432,1433,1434,1435,1436,335,404,789,848,1437,1438,1439,1440,1441,37,95,455,486,533,487,1442,412,1443,1444,898,964,1445,859,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455,1456,1457,1458,1459,1327,1460,1461,1462,1463,1464,1465,1466,336,405,790,849,1065,1087,1088,1372,1373,1439,1440,38,96,155,1467,1468,1469,194,238,293,459,505,546,1470,1471,648,694,740,902,936,975,1472,1473,1474,1457,1475,1123,1157,1185,1223,1257,1476,1477,1478,1479,1480,1481,1482,1483,1484,1485,1486,1487,39,97,156,577,604,1488,1489,368,1490,195,239,294,460,506,547,1004,1028,1491,820,1492,649,695,741,903,937,976,1291,1321,1323,1354,1356,1493,1494,1495,1496,1497,1498,1499,1423,1500,1124,1158,1186,1224,1258,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1511,1512,337,406,791,850,1066,1089,1374,1375,1441,40,98,578,605,1513,1514,1515,414,196,240,507,1005,1029,1516,861,650,696,938,1290,1322,1324,1355,1517,1518,1519,1520,1105,1389,1521,1459,1159,1187,1225,1522,1523,1524,1525,1526,1527,1528,41,99,157,456,488,534,489,535,1529,1530,1531,1532,1533,347,386,422,899,965,1534,1535,1536,1537,1538,797,830,866,1539,1540,1541,1416,1417,1452,1453,1542,1543,1544,1545,1457,1546,1072,1094,1547,1548,1549,1550,1551,1552,1553,1554,1555,1556,1557,1558,42,100,158,579,606,607,1559,1560,1561,1562,1563,348,387,423,1006,1030,1564,929,1565,1566,1567,1568,798,831,867,1569,1570,1571,1493,1494,1517,1518,1572,1573,1574,1575,1576,1577,1389,1578,1073,1095,1579,1580,1581,1582,1583,1584,1585,1586,1587,1588,1589,1590,43,101,580,608,457,490,536,491,1591,544,1592,1593,388,1007,1031,900,966,1594,973,1595,1596,832,1597,1598,1599,1600,1495,1496,1519,1601,1602,1603,1604,1418,1419,1454,1605,1606,1607,1608,1423,1609,1459,1610,1611,1612,1613,1614,1615,1616,669,715,766,801,833,869,905,939,977,1013,1044,1080,1107,1139,1164,1194,1236,1267,1299,1334,1363,1393,1425,1461,1478,1501,1523,1617,1618,1619,1547,1579,1610,1620,1621,1622,1623,1624,1625,1626,1627,1628,1629,1630,1631,1632,1633,1634,1635,1636,44,45,159,208,209,311,351,389,390,425,462,548,587,621,1637,1638,834,940,1165,1195,1237,1335,1394,1426,1479,1502,1639,1640,1641,1642,1548,1580,1643,1644,1645,1646,1647,1648,1649,1650,1651,1652,261,1653,352,393,427,463,508,549,588,622,1081,1108,1140,1166,1196,1238,1268,1300,1336,1364,1395,1427,1462,1480,1503,1524,1654,1655,1656,1549,1581,1611,1657,1658,1659,1660,1661,1625,1647,1662,1663,1664,1665,1666,1667,1668,1669,1635,1670,102,160,103,1671,1672,394,509,673,674,768,802,835,836,870,906,941,942,978,1015,1045,1673,1674,1675,1676,1396,1428,1481,1504,1677,1678,1679,1680,1550,1582,1681,1682,1683,1684,1685,1686,1626,1687,1688,1689,1690,1691,1692,1693,353,395,428,1694,1695,1696,1697,1698,803,839,872,1699,1700,1701,1702,1703,1704,1705,1706,1707,1708,1484,1509,1527,1709,1710,1711,1712,1713,1714,1715,1716,1717,1718,1627,1648,1662,1719,1720,1721,1722,1723,1724,1725,1726,1727,1728,1729,396,1730,269,316,270,840,1731,723,771,724,1732,1733,1734,1735,1485,1510,1084,1111,1736,1737,1738,1739,1740,1741,1742,1743,1744,1745,1746,1747,1304,1368,1628,1663,1748,1749,1750,50,108,163,212,263,313,466,516,553,591,626,1751,1752,1753,671,717,767,909,947,982,1018,1049,1754,1755,1756,1141,1168,1198,1240,1269,1301,1338,1365,1757,1758,1557,1589,1616,1629,1649,1664,1688,1720,1748,1759,1760,1761,1762,1763,1764,350,424,800,868,1079,1106,1391,1392,1460,1476,1477,1522,51,109,213,264,517,1765,1766,672,718,948,1767,1768,1169,1199,1241,1339,1769,1770,1558,1590,1630,1665,1721,1771,1772,52,110,164,1773,1774,1775,1776,1777,1778,354,397,429,592,627,1779,1780,1781,1782,1783,1784,804,841,873,1019,1050,1785,1786,1787,1788,1789,1790,1791,1792,1793,1486,1511,1528,1631,1650,1666,1689,1794,1795,1796,1797,1759,1771,1798,1799,53,111,1800,1801,1802,1803,464,510,550,511,1804,1805,398,1806,1807,907,979,1808,1809,842,1810,1811,1812,1813,1814,1815,1816,1817,1429,1430,1463,1551,1552,1613,1818,1487,1512,1632,1667,1819,1760,1820,54,112,165,216,267,315,355,399,430,467,518,554,1821,1822,677,721,770,805,843,874,910,949,983,1823,1824,1083,1110,1142,1170,1200,1242,1270,1825,1826,1827,1401,1435,1466,1633,1651,1668,1690,1726,1750,1761,1772,1798,1820,1828,1829,55,113,589,623,1830,1831,400,519,1832,1833,1016,1046,1834,1835,844,950,1836,1837,1302,1340,1341,1366,1505,1506,1525,1583,1584,1612,1838,1839,1840,1841,1842,1843,1844,1402,1436,1634,1669,1845,1762,1799]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma covered : expand 8 (expand 9 ROOTS) = refs.map (pick tiles 4) := by decide +kernel
set_option maxRecDepth 100000 in
lemma roots_ok : ROOTS.all (fun w => !nopt 10 w) = true := by
  apply expand_refute 8 ROOTS (by decide +kernel)
  apply expand_refute 7 (expand 9 ROOTS) (by decide +kernel)
  rw [covered]
  exact allTiles _ tiles 4 refs tiles_good (by decide +kernel)
end CaseNN




theorem allStages (r c : Fin 3) (C : Circuit) (hf : FanInTwo C) (hs : C.size ≤ bound r c) (hg : allGrid r c C) : False := by
  apply applyStageCert r c C hf hs hg
  fin_cases r <;> fin_cases c
  · exact CaseYY.roots_ok
  · exact CaseYY.roots_ok
  · exact CaseYN.roots_ok
  · exact CaseYY.roots_ok
  · exact CaseYY.roots_ok
  · exact CaseYN.roots_ok
  · exact CaseNY.roots_ok
  · exact CaseNY.roots_ok
  · exact CaseNN.roots_ok

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [10, 4]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [12, 4]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [16, 14]⟩,
    ⟨.not, [17]⟩,
    ⟨.or, [19, 18]⟩], 20⟩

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

end PEqualNP.Outside.V_meta_123940__k11

open PEqualNP.Outside.V_meta_123940__k11 in
theorem PEqualNP.Outside.V_meta_123940__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21614055 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21614055 (5 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  constructor
  · refine ⟨witness, arity, earlier, ?_, ?_⟩ <;> decide +kernel
  · intro C hF _ hrep
    exact combined allStages C hF hrep
