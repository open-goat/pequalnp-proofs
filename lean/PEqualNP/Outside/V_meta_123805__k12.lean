import PEqualNP.Defs
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_123805__k12_aux
namespace Packed805
def repeatLow (n w : Nat) : Nat :=
  (w * ((2 ^ (n * (156 / n + 1)) - 1) / (2 ^ n - 1))) % (2 ^ 156)
def periodic (a b lo hi : Nat) : Nat :=
  Nat.lor (repeatLow a lo) (Nat.shiftLeft (repeatLow b hi) 156)
end Packed805
open Packed805
namespace SharedWords805
def packed0 : Nat := (periodic 20 4 0xff000 0x8)
def packed1 : Nat := (periodic 30 5 0x3ff00000 0x18)
def packed2 : Nat := (periodic 30 5 0x3e0f8000 0x1)
def packed3 : Nat := (periodic 30 5 0xffc00 0x6)
def packed4 : Nat := (periodic 30 5 0x7c1f 0x10)
def packed5 : Nat := (periodic 18 3 0x3f000 0x4)
def packed6 : Nat := (periodic 28 4 0xfff0000 0x8)
def packed7 : Nat := (periodic 20 4 0xf0f00 0x4)
def packed8 : Nat := (periodic 15 5 0x3e0 0x4)
def packed9 : Nat := (periodic 20 4 0xf0f0 0x2)
def packed10 : Nat := (periodic 20 4 0xf 0x9)
def packed11 : Nat := (periodic 156 12 0xfff 0xf)
def packed12 : Nat := (periodic 144 12 0xfffffffff000 0x30)
def packed13 : Nat := (periodic 48 6 0xffffc0000000 0x20)
def packed14 : Nat := (periodic 30 6 0x3f03f000 0x8)
def packed15 : Nat := (periodic 30 6 0x3ffc0000 0x30)
def packed16 : Nat := (periodic 9 3 0x38 0x1)
def packed17 : Nat := (periodic 9 3 0x1c7 0x2)
def packed18 : Nat := (periodic 9 3 0x1f8 0x4)
def packed19 : Nat := (periodic 20 4 0xfff00 0x8)
def packed20 : Nat := (periodic 10 5 0x3e0 0x8)
def packed21 : Nat := (periodic 30 6 0x3ffc0000 0x38)
def packed22 : Nat := (periodic 28 4 0xf00ff00 0x4)
def packed23 : Nat := (periodic 20 4 0xffff0 0xc)
def packed24 : Nat := (periodic 48 6 0xfffffffc0000 0x20)
def packed25 : Nat := (periodic 35 5 0x7fff00000 0x1c)
def packed26 : Nat := (periodic 20 4 0xf0f 0x2)
def packed27 : Nat := (periodic 1 12 0x0 0xaa8)
def packed28 : Nat := (periodic 18 3 0x3f 0x1)
def packed29 : Nat := (periodic 9 3 0x38 0x2)
def packed30 : Nat := (periodic 20 4 0xf0f00 0x2)
def packed31 : Nat := (periodic 20 4 0xf 0x3)
def packed32 : Nat := (periodic 20 4 0xff0 0x4)
def packed33 : Nat := (periodic 20 2 0xf000 0x1)
def packed34 : Nat := (periodic 48 6 0xfc000003f 0x2)
def packed35 : Nat := (periodic 4 2 0xc 0x2)
def packed36 : Nat := (periodic 30 6 0xfc0fc0 0x4)
def packed37 : Nat := (periodic 20 4 0xf0f0 0x1)
def packed38 : Nat := (periodic 20 4 0xf0f 0x4)
def packed39 : Nat := (periodic 24 6 0xfc0 0x6)
def packed40 : Nat := (periodic 25 5 0x1f07c00 0x1)
def packed41 : Nat := (periodic 25 5 0xf801f 0x4)
def packed42 : Nat := (periodic 25 5 0x7fe0 0x6)
def packed43 : Nat := (periodic 25 5 0x3e0 0x10)
def packed44 : Nat := (periodic 25 5 0x1ff8000 0x18)
def packed45 : Nat := (periodic 36 6 0xfff000000 0x20)
def packed46 : Nat := (periodic 20 4 0xf0f0 0x4)
def packed47 : Nat := (periodic 16 4 0xff00 0x8)
def packed48 : Nat := (periodic 30 5 0x3ff 0x1)
def packed49 : Nat := (periodic 36 6 0xfff000000 0x30)
def packed50 : Nat := (periodic 35 7 0x3fff 0x2)
def packed51 : Nat := (periodic 35 7 0xfe0007f 0x24)
def packed52 : Nat := (periodic 35 7 0x7f0003f80 0x48)
def packed53 : Nat := (periodic 35 7 0x7ffffc000 0x70)
def packed54 : Nat := (periodic 54 6 0x3ffff000000000 0x20)
def packed55 : Nat := (periodic 32 4 0xf00f0f0 0x2)
def packed56 : Nat := (periodic 32 4 0xf000ff00 0x4)
def packed57 : Nat := (periodic 32 4 0xffff0000 0x8)
def packed58 : Nat := (periodic 20 4 0xf00f0 0x2)
def packed59 : Nat := (periodic 20 4 0xfff00 0xc)
def packed60 : Nat := (periodic 20 2 0xf0 0x1)
end SharedWords805
open SharedWords805
namespace Board805
def bigNat_0 : Nat := (periodic 1 1 0x1 0x0)
def bigNat_1 : Nat := (periodic 1 156 0x0 0x1)
def bigNat_2 : Nat := (periodic 1 1 0x1 0x1)
def bigNat_3 : Nat := (periodic 1 1 0x0 0x1)
def bigNat_4 : Nat := packed11
def bigNat_5 : Nat := packed12
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c 64) 0xc00c00c00c00c0) 64) 0xc00c00c00000000) 64) 0xfffff) 64) 0xffff000000000000)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30030030030030 64) 0x300300300300300) 64) 0x3003003000000000) 64) 0xfffffffff00000) 64) 0x0)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00fffffff) 64) 0xff00000000000000) 64) 0x0)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40040040040040 64) 0x400400400400400) 64) 0x4004004000000000) 64) 0xfff00000) 64) 0xfff000000ffffff)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10110110110110 64) 0x1101101101101101) 64) 0x101101101000000f) 64) 0xff000000000000ff) 64) 0xf000000fff000000)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4204204204204 64) 0x2042042042042042) 64) 0x42042042000fff0) 64) 0xfff00000000) 64) 0xfff000000000)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1401401401401 64) 0x4014014014014014) 64) 0x14014014fff0000) 64) 0xfff000000fff00) 64) 0x0)
def bigNat_13 : Nat := packed27
def bigNat_14 : Nat := 0x0
def bigNat_15 : Nat := 0x0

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

def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(1,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,1),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,0),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(3,3),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,1),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,2),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(4,3),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4),(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),(2,2),(2,4),(3,1),(3,4),(4,0),(4,4)]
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
lemma hGOAL_eq : enc (rows2P.map (fun p => (15117537 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel

theorem all_step {α : Type} (l : List α) (p : α → Bool) (i m : ℕ) (h1 : ((l.drop i).take m).all p = true)
    (h2 : (l.drop (i + m)).all p = true) : (l.drop i).all p = true := by
  have h := List.take_append_drop m (l.drop i)
  rw [← h, List.all_append, h1, List.drop_drop, h2]; rfl
theorem all_nil_of {α : Type} (l : List α) (p : α → Bool) (h : l.isEmpty = true) : l.all p = true := by
  cases l with
  | nil => rfl
  | cons a t => cases h

end CircP
end Board805
namespace Board805
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def okBank (k : Nat) (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (k + 1)) l) M60 &&
    (if NT && Nat.beq l.length k then disjPair l else true)
def rootsAt (k : Nat) : List (List ℕ) := INP2P.sublists.filter (okBank k)
theorem refute_of_banks {k : Nat} (roots_no_live : ∀ l ∈ rootsAt k, l.Nodup → ¬ live bopP uopP M60 k l.toFinset) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ k)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (15117537 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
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
  have hlive' : live bopP uopP M60 k l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ k + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okBank k l = true := by
    unfold okBank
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
  have hl_root : l ∈ rootsAt k := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

theorem lower_of_banks {k : Nat}
    (roots : ∀ s ∈ rootsAt k, ¬ live bopP uopP M60 k s.toFinset)
    (C : Circuit) (fan : FanInTwo C)
    (rep : PEqualNP.Represents.Represents (fun i j : Fin 5 => (15117537 : Nat).testBit (5*i.val+j.val)) C) :
    k+1 ≤ C.size := by
  by_contra! h
  apply refute_of_banks (fun s hs _ => roots s hs) C _ (by omega) rep
  intro g hg
  exact ⟨(fan g hg).1, (fan g hg).2, by simp [NT]⟩
end Board805
namespace Sym805
open Board805
def pull (L : List Nat) (i : Nat) := L.getD i i
def relabel (L : List Nat) (w : Nat) :=
  2 ^ L.length * (w >>> L.length) + enc (L.map w.testBit)
private theorem encBound (l : List Bool) : enc l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b l ih => cases b <;> simp [enc,Nat.pow_succ] <;> omega
theorem relabelBit (L : List Nat) (w i : Nat) : (relabel L w).testBit i = w.testBit (pull L i) := by
  have h := encBound (L.map w.testBit)
  rw [List.length_map] at h
  rw [relabel,Nat.testBit_two_pow_mul_add _ h, testBit_enc]
  by_cases hi : i < L.length
  · simp [hi,pull,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]
  · simp [hi,pull,List.getD_eq_default _ _ (Nat.le_of_not_gt hi), Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
theorem acts {L : List Nat} {f : Nat → Nat} (hinj : Function.Injective f)
    (bit : ∀ w i : Nat, (f w).testBit i = w.testBit (pull L i))
    (f0 : f 0 = 0) (f2 : f M2 = M2) (fg : f M60 = M60)
    {k s} (h : live bopP uopP M60 k s) : live bopP uopP M60 k (s.image f) := by
  have mapBin {a b z : Nat} (hz : z ∈ bopP a b) : f z ∈ bopP (f a) (f b) := by
    obtain ⟨op,hz0,hz1⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, fun e => hz0 (hinj (e.trans f0.symm)), fun e => hz1 (hinj (e.trans f2.symm))⟩
    rcases Finset.mem_insert.mp op with rfl|mem
    · apply Finset.mem_insert.mpr; left; apply Nat.eq_of_testBit_eq; intro i
      simp only [bit,Nat.testBit_land]
    · obtain rfl := Finset.mem_singleton.mp mem
      apply Finset.mem_insert.mpr; right; apply Finset.mem_singleton.mpr
      apply Nat.eq_of_testBit_eq; intro i; simp only [bit,Nat.testBit_lor]
  have mapUn {a z : Nat} (hz : z ∈ uopP a) : f z ∈ uopP (f a) := by
    obtain ⟨op,hz0,hz1⟩ := Finset.mem_filter.mp hz
    obtain rfl := Finset.mem_singleton.mp op
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_singleton.mpr ?_, fun e => hz0 (hinj (e.trans f0.symm)), fun e => hz1 (hinj (e.trans f2.symm))⟩
    apply Nat.eq_of_testBit_eq; intro i
    have top := bit M2 i
    rw [f2] at top
    simp only [bit,Nat.testBit_xor,← top]
  induction k generalizing s with
  | zero => change s = {M60} at h; change s.image f = {M60}; simp [h,fg]
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,ne,z,hz,fresh,r,e,tail⟩ | ⟨a,ha,z,hz,fresh,r,e,tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
        fun eq => ne (hinj eq),f z,mapBin hz,?_,r.image f,?_,?_⟩)
      · intro hm; obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hm
        exact fresh (hinj eq ▸ hx)
      · simp [e]
      · simpa using ih tail
    · refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,mapUn hz,?_,r.image f,?_,?_⟩)
      · intro hm; obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hm
        exact fresh (hinj eq ▸ hx)
      · simp [e]
      · simpa using ih tail
theorem permLive (L I : List Nat) (len : L.length = I.length)
    (inv : ∀ i : Fin L.length, pull L (pull I i) = i.val)
    (top : relabel L M2 = M2) (g : relabel L M60 = M60)
    {k s} (h : live bopP uopP M60 k s) :
    live bopP uopP M60 k (s.image (relabel L)) := by
  apply acts (L := L) ?_ (relabelBit L) ?_ top g h
  · apply Function.LeftInverse.injective (g := relabel I)
    intro x
    apply Nat.eq_of_testBit_eq; intro i; rw [relabelBit,relabelBit]
    by_cases hi : i < L.length
    · rw [inv ⟨i,hi⟩]
    · have hn := Nat.le_of_not_gt hi
      have hI : pull I i = i := List.getD_eq_default _ _ (len ▸ hn)
      have hL : pull L i = i := List.getD_eq_default _ _ hn
      rw [hI,hL]
  · apply Nat.eq_of_testBit_eq; intro i; simp [relabelBit]
end Sym805
namespace Orbit805
open Board805 Sym805
def stock (bits : Nat) : Finset Nat :=
  ((List.range 10).filterMap (fun i => if bits.testBit i then some (INP2P[i]?.getD 0) else none)).toFinset
def perm1 : List Nat := [1,0,2,3,4,5,8,9,6,7,10,11,13,12,14,15,16,17,20,21,18,19,22,23,37,36,38,39,40,41,44,45,42,43,46,47,25,24,26,27,28,29,32,33,30,31,34,35,85,84,86,87,88,89,92,93,90,91,94,95,97,96,98,99,100,101,104,105,102,103,106,107,109,108,110,111,112,113,116,117,114,115,118,119,49,48,50,51,52,53,56,57,54,55,58,59,61,60,62,63,64,65,68,69,66,67,70,71,73,72,74,75,76,77,80,81,78,79,82,83,133,132,134,135,136,137,140,141,138,139,142,143,121,120,122,123,124,125,128,129,126,127,130,131,145,144,146,147,148,149,152,153,150,151,154,155,157,156,158,159,160,161,164,165,162,163,166,167,169,168,170,171,172,173,176,177,174,175,178,179,193,192,194,195,196,197,200,201,198,199,202,203,181,180,182,183,184,185,188,189,186,187,190,191,241,240,242,243,244,245,248,249,246,247,250,251,253,252,254,255,256,257,260,261,258,259,262,263,265,264,266,267,268,269,272,273,270,271,274,275,205,204,206,207,208,209,212,213,210,211,214,215,217,216,218,219,220,221,224,225,222,223,226,227,229,228,230,231,232,233,236,237,234,235,238,239,289,288,290,291,292,293,296,297,294,295,298,299,277,276,278,279,280,281,284,285,282,283,286,287,301,300,302,303,304,305,308,309,306,307,310,311]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 {k s} (h : live bopP uopP M60 k s) :
    live bopP uopP M60 k (s.image (relabel perm1)) :=
  permLive perm1 perm1 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) h
def perm2 : List Nat := [0,2,1,3,6,7,4,5,8,9,10,11,48,50,49,51,54,55,52,53,56,57,58,59,60,62,61,63,66,67,64,65,68,69,70,71,72,74,73,75,78,79,76,77,80,81,82,83,12,14,13,15,18,19,16,17,20,21,22,23,24,26,25,27,30,31,28,29,32,33,34,35,36,38,37,39,42,43,40,41,44,45,46,47,84,86,85,87,90,91,88,89,92,93,94,95,108,110,109,111,114,115,112,113,116,117,118,119,96,98,97,99,102,103,100,101,104,105,106,107,120,122,121,123,126,127,124,125,128,129,130,131,144,146,145,147,150,151,148,149,152,153,154,155,132,134,133,135,138,139,136,137,140,141,142,143,156,158,157,159,162,163,160,161,164,165,166,167,204,206,205,207,210,211,208,209,212,213,214,215,216,218,217,219,222,223,220,221,224,225,226,227,228,230,229,231,234,235,232,233,236,237,238,239,168,170,169,171,174,175,172,173,176,177,178,179,180,182,181,183,186,187,184,185,188,189,190,191,192,194,193,195,198,199,196,197,200,201,202,203,240,242,241,243,246,247,244,245,248,249,250,251,264,266,265,267,270,271,268,269,272,273,274,275,252,254,253,255,258,259,256,257,260,261,262,263,276,278,277,279,282,283,280,281,284,285,286,287,300,302,301,303,306,307,304,305,308,309,310,311,288,290,289,291,294,295,292,293,296,297,298,299]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 {k s} (h : live bopP uopP M60 k s) :
    live bopP uopP M60 k (s.image (relabel perm2)) :=
  permLive perm2 perm2 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) h
def perm5 : List Nat := [2,1,0,3,8,9,6,7,4,5,10,11,86,85,84,87,92,93,90,91,88,89,94,95,110,109,108,111,116,117,114,115,112,113,118,119,98,97,96,99,104,105,102,103,100,101,106,107,50,49,48,51,56,57,54,55,52,53,58,59,74,73,72,75,80,81,78,79,76,77,82,83,62,61,60,63,68,69,66,67,64,65,70,71,14,13,12,15,20,21,18,19,16,17,22,23,38,37,36,39,44,45,42,43,40,41,46,47,26,25,24,27,32,33,30,31,28,29,34,35,146,145,144,147,152,153,150,151,148,149,154,155,134,133,132,135,140,141,138,139,136,137,142,143,122,121,120,123,128,129,126,127,124,125,130,131,158,157,156,159,164,165,162,163,160,161,166,167,242,241,240,243,248,249,246,247,244,245,250,251,266,265,264,267,272,273,270,271,268,269,274,275,254,253,252,255,260,261,258,259,256,257,262,263,206,205,204,207,212,213,210,211,208,209,214,215,230,229,228,231,236,237,234,235,232,233,238,239,218,217,216,219,224,225,222,223,220,221,226,227,170,169,168,171,176,177,174,175,172,173,178,179,194,193,192,195,200,201,198,199,196,197,202,203,182,181,180,183,188,189,186,187,184,185,190,191,302,301,300,303,308,309,306,307,304,305,310,311,290,289,288,291,296,297,294,295,292,293,298,299,278,277,276,279,284,285,282,283,280,281,286,287]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step5 {k s} (h : live bopP uopP M60 k s) :
    live bopP uopP M60 k (s.image (relabel perm5)) :=
  permLive perm5 perm5 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) h
def representatives : List Nat := [495,503,510,511,751,759,765,766,767,975,983,990,991,1007,1015,1022,1023]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge507_503 {k} (h : live bopP uopP M60 k (stock 507)) :
    live bopP uopP M60 k (stock 503) := by
  have e : (stock 507).image (relabel perm1) = stock 503 := by decide +kernel
  rw [← e]
  exact step1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge509_503 {k} (h : live bopP uopP M60 k (stock 509)) :
    live bopP uopP M60 k (stock 503) := by
  have e : (stock 509).image (relabel perm5) = stock 503 := by decide +kernel
  rw [← e]
  exact step5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge763_759 {k} (h : live bopP uopP M60 k (stock 763)) :
    live bopP uopP M60 k (stock 759) := by
  have e : (stock 763).image (relabel perm1) = stock 759 := by decide +kernel
  rw [← e]
  exact step1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge879_751 {k} (h : live bopP uopP M60 k (stock 879)) :
    live bopP uopP M60 k (stock 751) := by
  have e : (stock 879).image (relabel perm2) = stock 751 := by decide +kernel
  rw [← e]
  exact step2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge887_759 {k} (h : live bopP uopP M60 k (stock 887)) :
    live bopP uopP M60 k (stock 759) := by
  have e : (stock 887).image (relabel perm2) = stock 759 := by decide +kernel
  rw [← e]
  exact step2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge891_765 {k} (h : live bopP uopP M60 k (stock 891)) :
    live bopP uopP M60 k (stock 765) := by
  have e : (stock 891).image (relabel perm2) = stock 765 := by decide +kernel
  rw [← e]
  exact step2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge893_957 {k} (h : live bopP uopP M60 k (stock 893)) :
    live bopP uopP M60 k (stock 957) := by
  have e : (stock 893).image (relabel perm1) = stock 957 := by decide +kernel
  rw [← e]
  exact step1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge894_766 {k} (h : live bopP uopP M60 k (stock 894)) :
    live bopP uopP M60 k (stock 766) := by
  have e : (stock 894).image (relabel perm2) = stock 766 := by decide +kernel
  rw [← e]
  exact step2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge895_767 {k} (h : live bopP uopP M60 k (stock 895)) :
    live bopP uopP M60 k (stock 767) := by
  have e : (stock 895).image (relabel perm2) = stock 767 := by decide +kernel
  rw [← e]
  exact step2 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge943_751 {k} (h : live bopP uopP M60 k (stock 943)) :
    live bopP uopP M60 k (stock 751) := by
  have e : (stock 943).image (relabel perm5) = stock 751 := by decide +kernel
  rw [← e]
  exact step5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge951_765 {k} (h : live bopP uopP M60 k (stock 951)) :
    live bopP uopP M60 k (stock 765) := by
  have e : (stock 951).image (relabel perm5) = stock 765 := by decide +kernel
  rw [← e]
  exact step5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge955_887 {k} (h : live bopP uopP M60 k (stock 955)) :
    live bopP uopP M60 k (stock 887) := by
  have e : (stock 955).image (relabel perm1) = stock 887 := by decide +kernel
  rw [← e]
  exact step1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge957_759 {k} (h : live bopP uopP M60 k (stock 957)) :
    live bopP uopP M60 k (stock 759) := by
  have e : (stock 957).image (relabel perm5) = stock 759 := by decide +kernel
  rw [← e]
  exact step5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge958_766 {k} (h : live bopP uopP M60 k (stock 958)) :
    live bopP uopP M60 k (stock 766) := by
  have e : (stock 958).image (relabel perm5) = stock 766 := by decide +kernel
  rw [← e]
  exact step5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge959_767 {k} (h : live bopP uopP M60 k (stock 959)) :
    live bopP uopP M60 k (stock 767) := by
  have e : (stock 959).image (relabel perm5) = stock 767 := by decide +kernel
  rw [← e]
  exact step5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge987_983 {k} (h : live bopP uopP M60 k (stock 987)) :
    live bopP uopP M60 k (stock 983) := by
  have e : (stock 987).image (relabel perm1) = stock 983 := by decide +kernel
  rw [← e]
  exact step1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge989_983 {k} (h : live bopP uopP M60 k (stock 989)) :
    live bopP uopP M60 k (stock 983) := by
  have e : (stock 989).image (relabel perm5) = stock 983 := by decide +kernel
  rw [← e]
  exact step5 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge1019_1015 {k} (h : live bopP uopP M60 k (stock 1019)) :
    live bopP uopP M60 k (stock 1015) := by
  have e : (stock 1019).image (relabel perm1) = stock 1015 := by decide +kernel
  rw [← e]
  exact step1 h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem edge1021_1015 {k} (h : live bopP uopP M60 k (stock 1021)) :
    live bopP uopP M60 k (stock 1015) := by
  have e : (stock 1021).image (relabel perm5) = stock 1015 := by decide +kernel
  rw [← e]
  exact step5 h
def allMasks : List Nat := [495,503,507,509,510,511,751,759,763,765,766,767,879,887,891,893,894,895,943,951,955,957,958,959,975,983,987,989,990,991,1007,1015,1019,1021,1022,1023]
theorem coverage {k m : Nat} (hm : m ∈ allMasks)
    (blocked : ∀ r ∈ representatives, ¬ live bopP uopP M60 k (stock r)) :
    ¬ live bopP uopP M60 k (stock m) := by
  intro h
  simp only [allMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked 495 (by decide +kernel) h
  · exact blocked 503 (by decide +kernel) h
  · exact blocked 503 (by decide +kernel) (edge507_503 h)
  · exact blocked 503 (by decide +kernel) (edge509_503 h)
  · exact blocked 510 (by decide +kernel) h
  · exact blocked 511 (by decide +kernel) h
  · exact blocked 751 (by decide +kernel) h
  · exact blocked 759 (by decide +kernel) h
  · exact blocked 759 (by decide +kernel) (edge763_759 h)
  · exact blocked 765 (by decide +kernel) h
  · exact blocked 766 (by decide +kernel) h
  · exact blocked 767 (by decide +kernel) h
  · exact blocked 751 (by decide +kernel) (edge879_751 h)
  · exact blocked 759 (by decide +kernel) (edge887_759 h)
  · exact blocked 765 (by decide +kernel) (edge891_765 h)
  · exact blocked 759 (by decide +kernel) (edge957_759 (edge893_957 h))
  · exact blocked 766 (by decide +kernel) (edge894_766 h)
  · exact blocked 767 (by decide +kernel) (edge895_767 h)
  · exact blocked 751 (by decide +kernel) (edge943_751 h)
  · exact blocked 765 (by decide +kernel) (edge951_765 h)
  · exact blocked 759 (by decide +kernel) (edge887_759 (edge955_887 h))
  · exact blocked 759 (by decide +kernel) (edge957_759 h)
  · exact blocked 766 (by decide +kernel) (edge958_766 h)
  · exact blocked 767 (by decide +kernel) (edge959_767 h)
  · exact blocked 975 (by decide +kernel) h
  · exact blocked 983 (by decide +kernel) h
  · exact blocked 983 (by decide +kernel) (edge987_983 h)
  · exact blocked 983 (by decide +kernel) (edge989_983 h)
  · exact blocked 990 (by decide +kernel) h
  · exact blocked 991 (by decide +kernel) h
  · exact blocked 1007 (by decide +kernel) h
  · exact blocked 1015 (by decide +kernel) h
  · exact blocked 1015 (by decide +kernel) (edge1019_1015 h)
  · exact blocked 1015 (by decide +kernel) (edge1021_1015 h)
  · exact blocked 1022 (by decide +kernel) h
  · exact blocked 1023 (by decide +kernel) h
end Orbit805
namespace Exact805
open Board805 Orbit805
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def orderedBank (bits : Nat) : List Nat :=
  (List.range 10).filterMap (fun i => if bits.testBit i then some (INP2P[i]?.getD 0) else none)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem maskCoverage :
    (rootsAt 11).all (fun w => (allMasks.map orderedBank).contains w) = true := by decide +kernel

theorem lowerByOrbits
    (blocked : ∀ r ∈ representatives, ¬ live bopP uopP M60 11 (stock r))
    (C : Circuit) (fan : FanInTwo C)
    (rep : PEqualNP.Represents.Represents (fun i j : Fin 5 => (15117537 : Nat).testBit (5*i.val+j.val)) C) :
    12 ≤ C.size := by
  apply lower_of_banks (k := 11) _ C fan rep
  intro w hw
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp maskCoverage w hw)
  obtain ⟨m, hin, rfl⟩ := List.mem_map.mp hm
  exact coverage hin blocked
end Exact805
namespace Cut805
open Board805

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {B : α → α → Finset α} {U : α → Finset α} {g : α}
variable {B' : β → β → Finset β} {U' : β → Finset β} {g' : β}

theorem build_weaken {k : Nat} {s t : Finset β}
    (h : Board805.build B' U' g' k s) (hs : s ⊆ t) : Board805.build B' U' g' k t := by
  induction k generalizing s t with
  | zero => exact hs h
  | succ k ih =>
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, h⟩ | ⟨a, ha, z, hz, h⟩
    · exact Or.inl (ih h hs)
    · exact Or.inr (Or.inl ⟨a, hs ha, b, hs hb, hab, z, hz, ih h (Finset.insert_subset_insert _ hs)⟩)
    · exact Or.inr (Or.inr ⟨a, hs ha, z, hz, ih h (Finset.insert_subset_insert _ hs)⟩)

variable (q : α → β) (good : β → Bool)

def bank (s : Finset α) : Finset β := (s.image q).filter (fun v => good v = true)
def flats (s : Finset α) : Finset α := s.filter (fun v => good (q v) = false)

theorem bank_le {s t : Finset α} (h : s ⊆ t) : bank q good s ⊆ bank q good t :=
  Finset.filter_subset_filter _ (Finset.image_mono q h)

theorem bank_ins (x : α) (s : Finset α) :
    bank q good (insert x s) = if good (q x) then insert (q x) (bank q good s) else bank q good s := by
  cases h : good (q x) <;> ext y <;> simp [bank, h] <;> aesop

theorem flat_ins (x : α) (s : Finset α) :
    flats q good (insert x s) = if good (q x) then flats q good s else insert x (flats q good s) := by
  cases h : good (q x) <;> ext y <;> simp [flats, h] <;> aesop

theorem flat_bound (x : α) (s : Finset α) :
    (flats q good (insert x s)).card ≤ (flats q good s).card + 1 := by
  rw [flat_ins]; split <;> first | omega | exact Finset.card_insert_le _ _

theorem project_live
    (hg : good (q g) = true)
    (hbin : ∀ a b z, z ∈ B a b → good (q z) = true →
      (good (q a) = true ∧ q z = q a) ∨ (good (q b) = true ∧ q z = q b) ∨
      (good (q a) = true ∧ good (q b) = true ∧ q a ≠ q b ∧ q z ∈ B' (q a) (q b)))
    (hun : ∀ a z, z ∈ U a → good (q z) = true →
       good (q a) = true ∧ q z ∈ U' (q a))
    {k : Nat} {s : Finset α} (h : Board805.live B U g k s) :
    ∃ n, n + (flats q good s).card ≤ k ∧ Board805.build B' U' (q g) n (bank q good s) := by
  induction k generalizing s with
  | zero =>
    change s = {g} at h
    subst s
    refine ⟨0, ?_, ?_⟩
    · simp [flats, hg]
    · change q g ∈ bank q good {g}
      simp [bank, hg]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, fresh, r, rfl, tail⟩ | ⟨a, ha, z, hz, fresh, r, rfl, tail⟩
    · obtain ⟨n, hn, h⟩ := ih skip
      exact ⟨n, by omega, h⟩
    · obtain ⟨n, hn, h⟩ := ih tail
      have sub : r ⊆ insert a (insert b r) := by intro x hx; simp [hx]
      have zr : z ∉ flats q good r := by intro hx; apply fresh; simp [(Finset.mem_filter.mp hx).1]
      cases ez : good (q z) with
      | false =>
        rw [bank_ins, ez] at h
        rw [flat_ins, ez, if_neg (by decide), Finset.card_insert_of_notMem zr] at hn
        have h₁ := flat_bound q good a (insert b r)
        have h₂ := flat_bound q good b r
        exact ⟨n, by omega, build_weaken h (bank_le q good sub)⟩
      | true =>
        rw [bank_ins, ez, if_pos rfl] at h
        rw [flat_ins, ez, if_pos rfl] at hn
        rcases hbin a b z hz ez with ⟨ea, eq⟩ | ⟨eb, eq⟩ | ⟨ea, eb, ne, mem⟩
        · have h₁ := flat_bound q good b r
          rw [flat_ins, ea, if_pos rfl]
          refine ⟨n, by omega, build_weaken h (Finset.insert_subset ?_ (bank_le q good sub))⟩
          rw [eq, bank_ins, ea]; simp
        · have h₁ := flat_bound q good a (insert b r)
          rw [flat_ins q good b r, eb, if_pos rfl] at h₁
          refine ⟨n, by omega, build_weaken h (Finset.insert_subset ?_ (bank_le q good sub))⟩
          rw [eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, by simp, rfl⟩, eb⟩
        · refine ⟨n + 1, ?_, Or.inr (Or.inl ⟨q a, ?_, q b, ?_, ne, q z, mem, build_weaken h (Finset.insert_subset_insert _ (bank_le q good sub))⟩)⟩
          · rw [flat_ins, ea, if_pos rfl, flat_ins, eb, if_pos rfl]; omega
          · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, by simp, rfl⟩, ea⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, by simp, rfl⟩, eb⟩
    · obtain ⟨n, hn, h⟩ := ih tail
      have sub : r ⊆ insert a r := Finset.subset_insert _ _
      have zr : z ∉ flats q good r := by intro hx; apply fresh; simp [(Finset.mem_filter.mp hx).1]
      cases ez : good (q z) with
      | false =>
        rw [bank_ins, ez] at h
        rw [flat_ins, ez, if_neg (by decide), Finset.card_insert_of_notMem zr] at hn
        have h₁ := flat_bound q good a r
        exact ⟨n, by omega, build_weaken h (bank_le q good sub)⟩
      | true =>
        rw [bank_ins, ez, if_pos rfl] at h
        rw [flat_ins, ez, if_pos rfl] at hn
        obtain ⟨ea, mem⟩ := hun a z hz ez
        refine ⟨n+1, ?_, Or.inr (Or.inr ⟨q a, ?_, q z, mem, build_weaken h (Finset.insert_subset_insert _ (bank_le q good sub))⟩)⟩
        · rw [flat_ins, ea, if_pos rfl]; omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, by simp, rfl⟩, ea⟩
end
end Cut805
namespace Cut805
def bin (top a b : Nat) : Finset Nat :=
  ({a &&& b, a ||| b} : Finset Nat).filter (fun z => z ≠ 0 ∧ z ≠ top)
def un (top a : Nat) : Finset Nat :=
  ({top ^^^ a} : Finset Nat).filter (fun z => z ≠ 0 ∧ z ≠ top)


set_option maxRecDepth 6000 in
def sample (xs : List Nat) (w : Nat) := Board805.enc (xs.map w.testBit)
set_option maxRecDepth 6000 in
def top (xs : List Nat) := 2 ^ xs.length - 1
set_option maxRecDepth 6000 in
def proper (top w : Nat) := decide (w ≠ 0 ∧ w ≠ top)
set_option maxRecDepth 6000 in
theorem sample_bit (xs : List Nat) (w i : Nat) : (sample xs w).testBit i =
    if h : i < xs.length then w.testBit (xs[i]) else false := by
  rw [sample, Board805.testBit_enc]
  split <;> rename_i h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt h)]

set_option maxRecDepth 6000 in
theorem sample_land (xs : List Nat) (a b : Nat) : sample xs (a &&& b) = sample xs a &&& sample xs b := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases h : i < xs.length <;> simp [Nat.testBit_land, sample_bit, h]
set_option maxRecDepth 6000 in
theorem sample_lor (xs : List Nat) (a b : Nat) : sample xs (a ||| b) = sample xs a ||| sample xs b := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases h : i < xs.length <;> simp [Nat.testBit_lor, sample_bit, h]
set_option maxRecDepth 6000 in
theorem sample_xor (xs : List Nat) (a b : Nat) : sample xs (a ^^^ b) = sample xs a ^^^ sample xs b := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases h : i < xs.length <;> simp [Nat.testBit_xor, sample_bit, h]


set_option maxRecDepth 6000 in
theorem top_bit (xs : List Nat) (i : Nat) : (top xs).testBit i = decide (i < xs.length) := by
  rw [top, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 6000 in
theorem sample_top (xs : List Nat) (hv : ∀ j ∈ xs, j < 2 * Board805.P) :
    sample xs Board805.M2 = top xs := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [sample_bit, top_bit]
  by_cases h : i < xs.length
  · simp [h, Board805.testBit_M2, hv _ (List.getElem_mem h)]
  · simp [h]

set_option maxRecDepth 6000 in
theorem sample_and_top (xs : List Nat) (a : Nat) : sample xs a &&& top xs = sample xs a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_land, top_bit]
  by_cases h : i < xs.length <;> simp [sample_bit, h]
set_option maxRecDepth 6000 in
theorem sample_or_top (xs : List Nat) (a : Nat) : sample xs a ||| top xs = top xs := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_lor, top_bit]
  by_cases h : i < xs.length <;> simp [sample_bit, h]
set_option maxRecDepth 6000 in
theorem proper_iff (top w : Nat) : proper top w = true ↔ w ≠ 0 ∧ w ≠ top := by simp [proper]
set_option maxRecDepth 6000 in
theorem improper {top w : Nat} (h : proper top w = false) : w = 0 ∨ w = top := by
  by_cases h0 : w = 0
  · exact Or.inl h0
  · by_cases hM : w = top
    · exact Or.inr hM
    · have := (proper_iff top w).mpr ⟨h0,hM⟩; simp_all

set_option maxRecDepth 6000 in
theorem bin_alias (xs : List Nat) (a b z : Nat) (hz : z ∈ Board805.bopP a b) (ok : proper (top xs) (sample xs z) = true) :
      (proper (top xs) (sample xs a) = true ∧ sample xs z = sample xs a) ∨
      (proper (top xs) (sample xs b) = true ∧ sample xs z = sample xs b) ∨
      (proper (top xs) (sample xs a) = true ∧ proper (top xs) (sample xs b) = true ∧ sample xs a ≠ sample xs b ∧
        sample xs z ∈ bin (top xs) (sample xs a) (sample xs b)) := by
  have op : sample xs z = sample xs a &&& sample xs b ∨ sample xs z = sample xs a ||| sample xs b := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with rfl | h
    · exact Or.inl (sample_land ..)
    · obtain rfl := Finset.mem_singleton.mp h
      exact Or.inr (sample_lor ..)
  have goodz := (proper_iff _ _).mp ok
  by_cases ea : proper (top xs) (sample xs a) = true
  · by_cases eb : proper (top xs) (sample xs b) = true
    · by_cases eq : sample xs a = sample xs b
      · left; refine ⟨ea, ?_⟩
        rcases op with h | h <;> simpa [eq] using h
      · right; right; refine ⟨ea, eb, eq, Finset.mem_filter.mpr ⟨?_, goodz⟩⟩
        simpa using op
    · left; refine ⟨ea, ?_⟩
      rcases improper (Bool.eq_false_iff.mpr eb) with h | h <;>
        rcases op with j | j <;> simp [h, sample_and_top, sample_or_top] at j <;> tauto
  · right; left
    suffices j : sample xs z = sample xs b from ⟨j ▸ ok, j⟩
    rcases improper (Bool.eq_false_iff.mpr ea) with j | j
    · rcases op with op | op
      · rw [j, Nat.zero_and] at op
        exact False.elim (goodz.1 op)
      · simpa [j] using op
    · rcases op with op | op
      · rw [op, j, Nat.and_comm, sample_and_top]
      · rw [j, Nat.or_comm, sample_or_top] at op
        exact False.elim (goodz.2 op)

set_option maxRecDepth 6000 in
theorem un_alias (xs : List Nat) (hv : ∀ i ∈ xs, i < 2 * Board805.P) (a z : Nat) (hz : z ∈ Board805.uopP a) (ok : proper (top xs) (sample xs z) = true) :
    proper (top xs) (sample xs a) = true ∧ sample xs z ∈ un (top xs) (sample xs a) := by
  have zg : z = Board805.M2 ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
  have eq : sample xs z = (top xs) ^^^ sample xs a := by rw [zg, sample_xor, sample_top xs hv]
  refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr eq, (proper_iff _ _).mp ok⟩⟩
  by_contra h
  have gz := (proper_iff _ _).mp ok
  rcases improper (Bool.eq_false_iff.mpr h) with j | j <;> simp [j] at eq <;> tauto


set_option maxRecDepth 6000 in
theorem project {k : Nat} {s : Finset Nat} (xs : List Nat) (hv : ∀ i ∈ xs, i < 2 * Board805.P)
    (hg : proper (top xs) (sample xs Board805.M60) = true)
    (h : Board805.live Board805.bopP Board805.uopP Board805.M60 k s) :
    ∃ n, n + (Cut805.flats (sample xs) (proper (top xs)) s).card ≤ k ∧
      Board805.build (bin (top xs)) (un (top xs)) (sample xs Board805.M60) n
        (Cut805.bank (sample xs) (proper (top xs)) s) :=
  Cut805.project_live (sample xs) (proper (top xs)) hg (bin_alias xs) (un_alias xs hv)
    h

set_option maxRecDepth 6000 in
theorem refute_by {k d g : Nat} {s : Finset Nat} (xs : List Nat)
    (hv : ∀ i ∈ xs, i < 2 * Board805.P)
    (hg : sample xs Board805.M60 = g) (hproper : proper (top xs) g = true)
    (save : k ≤ d + (Cut805.flats (sample xs) (proper (top xs)) s).card)
    (bad : ¬ Board805.build (bin (top xs)) (un (top xs)) g d
      (Cut805.bank (sample xs) (proper (top xs)) s)) :
    ¬ Board805.live Board805.bopP Board805.uopP Board805.M60 k s := by
  intro hl
  obtain ⟨n, hn, hb⟩ := project xs hv (hg ▸ hproper) hl
  rw [hg] at hb
  exact bad (Board805.build_mono hb (by omega))


end Cut805
namespace Sharp805
open Cut805 Board805

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]
variable {B : α → α → Finset α} {U : α → Finset α} {g : α}
variable {B' : β → β → Finset β} {U' : β → Finset β}
variable (q : α → β) (good : β → Bool)
variable (hg : good (q g) = true)
variable (hb : ∀ a b z, z ∈ B a b → good (q z) = true →
      (good (q a) = true ∧ q z = q a) ∨ (good (q b) = true ∧ q z = q b) ∨
      (good (q a) = true ∧ good (q b) = true ∧ q a ≠ q b ∧ q z ∈ B' (q a) (q b)))
variable (hu : ∀ a z, z ∈ U a → good (q z) = true →
       good (q a) = true ∧ q z ∈ U' (q a))

include hg hb hu
theorem budget_project {k : Nat} {s : Finset α} (h : live B U g k s) :
    ∃ n, n + (flats q good s).card ≤ k ∧ build B' U' (q g) n (bank q good s) ∧
       (n + (flats q good s).card = k → live B' U' (q g) n (bank q good s)) := by
  induction k generalizing s with
  | zero =>
    change s = {g} at h; subst s
    refine ⟨0, by simp [flats,hg], ?_, ?_⟩
    · change q g ∈ bank q good {g}; simp [bank,hg]
    · intro; simp [live,bank,hg]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb', ne, z, hz, fresh, r, rfl, tail⟩ | ⟨a, ha, z, hz, fresh, r, rfl, tail⟩
    · obtain ⟨n,hn,build',_⟩ := ih skip
      exact ⟨n, by omega, build', fun eq => False.elim (by omega)⟩
    · have sub : r ⊆ insert a (insert b r) := by intro w hw; simp [hw]
      have zr : z ∉ flats q good r := fun h => fresh (by simp [(Finset.mem_filter.mp h).1])
      have lim₁ := flat_bound q good a (insert b r)
      have lim₂ := flat_bound q good b r
      obtain ⟨n,hn,build',tight⟩ := ih tail
      cases ez : good (q z) with
      | false =>
        rw [bank_ins,ez,if_neg (by decide)] at build' tight
        rw [flat_ins,ez,if_neg (by decide),Finset.card_insert_of_notMem zr] at hn tight
        refine ⟨n,by omega,build_weaken build' (bank_le q good sub),?_⟩
        intro eq
        have hl := tight (by omega)
        cases ea : good (q a)
        · cases eb : good (q b)
          · simpa [bank_ins,ea,eb] using hl
          · rw [flat_ins q good b r,eb,if_pos rfl] at lim₁; omega
        · rw [flat_ins,ea,if_pos rfl] at eq; omega
      | true =>
        rw [bank_ins,ez,if_pos rfl] at build' tight
        rw [flat_ins,ez,if_pos rfl] at hn tight
        rcases hb a b z hz ez with ⟨ea, eq⟩ | ⟨eb, eq⟩ | ⟨ea, eb, ne', op⟩
        · rw [flat_ins,ea,if_pos rfl]
          have sub' : insert (q z) (bank q good r) ⊆ bank q good (insert a (insert b r)) := by
            apply Finset.insert_subset _ (bank_le q good sub)
            rw [eq,bank_ins,ea]; simp
          refine ⟨n, by omega, build_weaken build' sub', ?_⟩
          intro he
          have hl := tight (by omega)
          cases eb : good (q b)
          · simpa [bank_ins,ea,eb,eq] using hl
          · rw [flat_ins,eb,if_pos rfl] at he; omega
        · have lim := lim₁
          rw [flat_ins q good b r, eb, if_pos rfl] at lim
          have sub' : insert (q z) (bank q good r) ⊆ bank q good (insert a (insert b r)) := by
            apply Finset.insert_subset _ (bank_le q good sub)
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, by simp, eq.symm⟩, eq ▸ eb⟩
          refine ⟨n,by omega,build_weaken build' sub',?_⟩
          intro he
          have hl := tight (by omega)
          cases ea : good (q a)
          · simpa [bank_ins,ea,eb,eq] using hl
          · rw [flat_ins,ea,if_pos rfl,flat_ins,eb,if_pos rfl] at he; omega
        · rw [flat_ins,ea,if_pos rfl,flat_ins,eb,if_pos rfl]
          have ap : q a ∈ bank q good (insert a (insert b r)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem q ha,ea⟩
          have bp : q b ∈ bank q good (insert a (insert b r)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem q hb',eb⟩
          by_cases seen : q z ∈ bank q good (insert a (insert b r))
          · exact ⟨n,by omega,build_weaken build' (Finset.insert_subset seen (bank_le q good sub)),fun eq => False.elim (by omega)⟩
          · refine ⟨n+1,by omega,Or.inr (Or.inl ⟨q a,ap,q b,bp,ne',q z,op,build_weaken build' (Finset.insert_subset_insert _ (bank_le q good sub))⟩),?_⟩
            intro eq
            exact Or.inr (Or.inl ⟨q a,ap,q b,bp,ne',q z,op,seen,bank q good r,by simp [bank_ins,ea,eb],tight (by omega)⟩)
    · have sub : r ⊆ insert a r := Finset.subset_insert _ _
      have zr : z ∉ flats q good r := fun h => fresh (by simp [(Finset.mem_filter.mp h).1])
      have lim := flat_bound q good a r
      obtain ⟨n,hn,build',tight⟩ := ih tail
      cases ez : good (q z) with
      | false =>
        rw [bank_ins,ez,if_neg (by decide)] at build'
        rw [flat_ins,ez,if_neg (by decide),Finset.card_insert_of_notMem zr] at hn
        exact ⟨n,by omega,build_weaken build' (bank_le q good sub),fun eq => False.elim (by omega)⟩
      | true =>
        rw [bank_ins,ez,if_pos rfl] at build' tight
        rw [flat_ins,ez,if_pos rfl] at hn tight
        obtain ⟨ea, op⟩ := hu a z hz ez
        rw [flat_ins,ea,if_pos rfl]
        have ap : q a ∈ bank q good (insert a r) := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem q ha,ea⟩
        by_cases seen : q z ∈ bank q good (insert a r)
        · exact ⟨n,by omega,build_weaken build' (Finset.insert_subset seen (bank_le q good sub)),fun eq => False.elim (by omega)⟩
        · refine ⟨n+1,by omega,Or.inr (Or.inr ⟨q a,ap,q z,op,build_weaken build' (Finset.insert_subset_insert _ (bank_le q good sub))⟩),?_⟩
          intro eq
          exact Or.inr (Or.inr ⟨q a,ap,q z,op,seen,bank q good r,by simp [bank_ins,ea],tight (by omega)⟩)
end
end Sharp805
namespace Cut805

structure Rule where
  top : Nat
  goal : Nat
  d : Nat
  bank : List Nat
  deriving DecidableEq, Inhabited

def cutOK (xs : List Nat) (k : Nat) (s : List Nat) (r : Rule) : Bool :=
  (xs.all (fun i => decide (i < 2 * Board805.P))) && (top xs == r.top) &&
  (sample xs Board805.M60 == r.goal) && proper r.top r.goal &&
  decide (k ≤ r.d + (Cut805.flats (sample xs) (proper r.top) s.toFinset).card) &&
  decide (Cut805.bank (sample xs) (proper r.top) s.toFinset ⊆ r.bank.toFinset)

theorem refute_cut {rule : Rule} {k : Nat} {s : List Nat}
    (bad : ¬ Board805.build (bin rule.top) (un rule.top) rule.goal rule.d rule.bank.toFinset)
    (xs : List Nat) (hc : cutOK xs k s rule = true) :
    ¬ Board805.live Board805.bopP Board805.uopP Board805.M60 k s.toFinset := by
  simp only [cutOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hv, ht⟩, hg⟩, hp⟩, hs⟩, sub⟩
  apply refute_by (d := rule.d) xs hv hg
  · rwa [ht]
  · rwa [ht]
  · rw [ht]
    exact fun h => bad (build_weaken h sub)
end Cut805
namespace Pair805
open Cut805 Board805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fbin (xs : List Nat) (T : Nat) (a b z : Nat) (hz : z ∈ bin T a b) (ok : proper (top xs) (sample xs z) = true) :
      (proper (top xs) (sample xs a) = true ∧ sample xs z = sample xs a) ∨
      (proper (top xs) (sample xs b) = true ∧ sample xs z = sample xs b) ∨
      (proper (top xs) (sample xs a) = true ∧ proper (top xs) (sample xs b) = true ∧ sample xs a ≠ sample xs b ∧
        sample xs z ∈ bin (top xs) (sample xs a) (sample xs b)) := by
  have op : sample xs z = sample xs a &&& sample xs b ∨ sample xs z = sample xs a ||| sample xs b := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with rfl | h
    · exact Or.inl (sample_land ..)
    · obtain rfl := Finset.mem_singleton.mp h
      exact Or.inr (sample_lor ..)
  have goodz := (proper_iff _ _).mp ok
  by_cases ea : proper (top xs) (sample xs a) = true
  · by_cases eb : proper (top xs) (sample xs b) = true
    · by_cases eq : sample xs a = sample xs b
      · left; refine ⟨ea, ?_⟩
        rcases op with h | h <;> simpa [eq] using h
      · right; right; refine ⟨ea, eb, eq, Finset.mem_filter.mpr ⟨?_, goodz⟩⟩
        simpa using op
    · left; refine ⟨ea, ?_⟩
      rcases improper (Bool.eq_false_iff.mpr eb) with h | h <;>
        rcases op with j | j <;> simp [h, sample_and_top, sample_or_top] at j <;> tauto
  · right; left
    suffices j : sample xs z = sample xs b from ⟨j ▸ ok, j⟩
    rcases improper (Bool.eq_false_iff.mpr ea) with j | j
    · rcases op with op | op
      · rw [j, Nat.zero_and] at op
        exact False.elim (goodz.1 op)
      · simpa [j] using op
    · rcases op with op | op
      · rw [op, j, Nat.and_comm, sample_and_top]
      · rw [j, Nat.or_comm, sample_or_top] at op
        exact False.elim (goodz.2 op)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem funary (xs : List Nat) (T : Nat) (hv : sample xs T = top xs) (a z : Nat) (hz : z ∈ un T a) (ok : proper (top xs) (sample xs z) = true) :
    proper (top xs) (sample xs a) = true ∧ sample xs z ∈ un (top xs) (sample xs a) := by
  have zg : z = T ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
  have eq : sample xs z = (top xs) ^^^ sample xs a := by rw [zg, sample_xor, hv]
  refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr eq, (proper_iff _ _).mp ok⟩⟩
  by_contra h
  have gz := (proper_iff _ _).mp ok
  rcases improper (Bool.eq_false_iff.mpr h) with j | j <;> simp [j] at eq <;> tauto



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pad (pos neg : Nat) : List Nat :=
  ((List.range P).map (fun i => (i / neg) % pos)) ++ ((List.range P).map (fun i => pos + i % neg))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def failAll (k : Nat) (src : List Nat) : Bool :=
  src.sublists.all (fun l => !(nopt k l))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fromBank {k : Nat} {src : List Nat} (hn : src.Nodup) (h : failAll k src = true) :
    ¬ build bopP uopP M60 k src.toFinset := by
  intro b
  obtain ⟨S, hS, hlive⟩ := compress b
  let l := src.filter (fun x => decide (x ∈ S))
  have hl_sub : l.Sublist src := List.filter_sublist ..
  have hl_fs : l.toFinset = S := by
    ext x
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun z => ⟨List.mem_toFinset.mp (hS z), z⟩⟩
  have h1 := nopt_complete k l (hn.sublist hl_sub) (hl_fs ▸ hlive)
  have h2 := List.all_eq_true.mp h l (List.mem_sublists.mpr hl_sub)
  simp [h1] at h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem liftNo {T g k : Nat} {ws src xs : List Nat}
    (hv : sample xs T = Cut805.top xs) (ht : Cut805.top xs = M2)
    (hg : sample xs g = M60) (hp : proper (Cut805.top xs) (sample xs g) = true)
    (hb : ∀ x ∈ ws, sample xs x ∈ src)
    (hn : src.Nodup) (bad : failAll k src = true) :
    ¬ build (bin T) (un T) g k ws.toFinset := by
  intro H
  obtain ⟨s, sub, liveS⟩ := compress H
  obtain ⟨n, cost, br⟩ := Cut805.project_live (sample xs) (proper (Cut805.top xs)) hp
    (fbin xs T) (funary xs T hv) liveS
  have hs : Cut805.bank (sample xs) (proper (Cut805.top xs)) s ⊆ src.toFinset := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
    exact List.mem_toFinset.mpr (hb _ (List.mem_toFinset.mp (sub hx)))
  have h := Cut805.build_weaken br hs
  rw [ht,hg] at h
  exact fromBank hn bad (build_mono h (by omega))
end Pair805
namespace Compact805
open Cut805
open Board805

def forceList (l : List Nat) (f : List Nat → Bool) : Bool :=
  match l with
  | [] => f []
  | a :: t => frc a fun v => forceList t (fun rest => f (v :: rest))

theorem forceList_eq (l : List Nat) (f : List Nat → Bool) : forceList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a t ih => simp [forceList,frc_eq,ih]

def test (pos neg : Nat) (r : Rule) : Bool :=
  let xs := Pair805.pad pos neg
  (sample xs r.top == Cut805.top xs) && (Cut805.top xs == M2) &&
  (sample xs r.goal == M60) && proper (Cut805.top xs) (sample xs r.goal) &&
  forceList (r.bank.map (sample xs)) (fun s => decide s.Nodup && Pair805.failAll r.d s)

theorem valid {r : Rule} {pos neg : Nat} (h : test pos neg r = true) :
    ¬ build (bin r.top) (un r.top) r.goal r.d r.bank.toFinset := by
  simp only [test,forceList_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ht,hfull⟩,hg⟩,properGoal⟩,hn,hcheck⟩ := h
  apply Pair805.liftNo ht hfull hg properGoal _ hn hcheck
  intro w hw
  exact List.mem_map.mpr ⟨w,hw,rfl⟩
end Compact805
namespace SharpRules805
open Board805 Cut805 Sharp805
theorem smaller {k : Nat} {src : List Nat} (hn : src.Nodup) (h : Pair805.failAll k src = true) :
    ¬ build bopP uopP M60 k src.toFinset := by
  intro b
  obtain ⟨S, hS, hlive⟩ := compress b
  let l := src.filter (fun x => decide (x ∈ S))
  have hl_sub : l.Sublist src := List.filter_sublist ..
  have hl_fs : l.toFinset = S := by
    ext x
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun z => ⟨List.mem_toFinset.mp (hS z), z⟩⟩
  have h1 := nopt_complete k l (hn.sublist hl_sub) (hl_fs ▸ hlive)
  have h2 := List.all_eq_true.mp h l (List.mem_sublists.mpr hl_sub)
  simp [h1] at h2


def check (k : Nat) (src : List Nat) : Bool := Compact805.forceList src (fun ws => decide ws.Nodup && !(nopt k ws) && Pair805.failAll (k-1) ws)

def coords (pos neg : Nat) (xs : List Nat) : List Nat := (Pair805.pad pos neg).map (fun i => xs[i]?.getD 0)

theorem reject {xs src : List Nat} {s : Finset Nat} {k d : Nat}
    (hv : ∀ i ∈ xs, i < 2 * P) (ht : top xs = M2) (hg : sample xs M60 = M60)
    (hb : bank (sample xs) (proper (top xs)) s = src.toFinset)
    (hc : d + (flats (sample xs) (proper (top xs)) s).card = k)
    (rule : check d src = true) : ¬ live bopP uopP M60 k s := by
  intro hl
  have good : proper (top xs) (sample xs M60) = true := by rw [ht,hg]; exact (proper_iff _ _).mpr hM60_proper
  obtain ⟨n,cost,bb,size⟩ := budget_project (sample xs) (proper (top xs)) good (bin_alias xs) (un_alias xs hv) hl
  rw [hg,hb,ht] at bb size
  change build bopP uopP M60 n src.toFinset at bb
  change (n + (flats (sample xs) (proper M2) s).card = k → live bopP uopP M60 n src.toFinset) at size
  rw [ht] at hc cost
  simp only [check,Compact805.forceList_eq,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at rule
  obtain ⟨⟨nd,f⟩,fs⟩ := rule
  by_cases e : n=d
  · subst n
    exact Bool.noConfusion (f.symm.trans (nopt_complete _ _ nd (size hc)))
  · exact smaller nd fs (build_mono bb (by omega))
end SharpRules805
namespace Micro805
open Board805 Cut805 SharpRules805 Orbit805
def src_751 : List Nat := [packed28,(periodic 18 3 0xfc0 0x2),packed29,(periodic 18 3 0x1c7 0x4)]
def xs_751 : List Nat := coords 6 3 [12,24,84,108,120,144,160,164,166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rule_751 : check 7 src_751 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes_751 : ¬ live bopP uopP M60 11 (stock 751) := by
  apply reject (xs := xs_751) (src := src_751) (d := 7)
  · have h : xs_751.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rule_751
end Micro805
namespace Micro805
open Board805 Cut805 SharpRules805 Orbit805
def src_759 : List Nat := [packed28,packed29,(periodic 18 3 0x1c7 0x4),packed5]
def xs_759 : List Nat := coords 6 3 [12,24,84,108,120,144,160,164,166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rule_759 : check 7 src_759 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes_759 : ¬ live bopP uopP M60 11 (stock 759) := by
  apply reject (xs := xs_759) (src := src_759) (d := 7)
  · have h : xs_759.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rule_759
end Micro805
namespace Micro805
open Board805 Cut805 SharpRules805 Orbit805
def src_975 : List Nat := [packed30,packed31,packed32,packed33]
def xs_975 : List Nat := coords 5 4 [0,84,108,120,144,156,158,164,166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rule_975 : check 7 src_975 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes_975 : ¬ live bopP uopP M60 11 (stock 975) := by
  apply reject (xs := xs_975) (src := src_975) (d := 7)
  · have h : xs_975.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rule_975
end Micro805
namespace Micro805
open Board805 Cut805 SharpRules805 Orbit805
def src_983 : List Nat := [packed28,(periodic 18 3 0x38e00 0x1),packed29,packed5]
def xs_983 : List Nat := coords 6 3 [48,60,84,96,120,132,162,164,166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rule_983 : check 7 src_983 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes_983 : ¬ live bopP uopP M60 11 (stock 983) := by
  apply reject (xs := xs_983) (src := src_983) (d := 7)
  · have h : xs_983.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rule_983
end Micro805
namespace Micro805
open Board805 Cut805 SharpRules805 Orbit805
def src_990 : List Nat := [(periodic 24 4 0xff0 0x2),(periodic 24 4 0xf0f000 0x2),(periodic 24 4 0xf000 0x4),(periodic 24 2 0xf0f00 0x1),(periodic 24 4 0xff0000 0x8)]
def xs_990 : List Nat := coords 6 4 [0,48,60,96,120,132,156,162,164,166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rule_990 : check 8 src_990 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes_990 : ¬ live bopP uopP M60 11 (stock 990) := by
  apply reject (xs := xs_990) (src := src_990) (d := 8)
  · have h : xs_990.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rule_990
end Micro805
namespace Micro805
open Board805 Cut805 SharpRules805 Orbit805
def src_991 : List Nat := [packed30,packed31,packed32,packed33,packed0]
def xs_991 : List Nat := coords 5 4 [0,84,96,120,132,156,157,164,166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rule_991 : check 7 src_991 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes_991 : ¬ live bopP uopP M60 11 (stock 991) := by
  apply reject (xs := xs_991) (src := src_991) (d := 7)
  · have h : xs_991.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rule_991
end Micro805
namespace Micro805
open Board805 Cut805 SharpRules805 Orbit805
def src_1007 : List Nat := [packed30,packed31,packed32,packed33,(periodic 20 4 0xff 0x8)]
def xs_1007 : List Nat := coords 5 4 [0,84,108,120,144,156,158,164,166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rule_1007 : check 7 src_1007 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes_1007 : ¬ live bopP uopP M60 11 (stock 1007) := by
  apply reject (xs := xs_1007) (src := src_1007) (d := 7)
  · have h : xs_1007.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rule_1007
end Micro805
namespace Exact805
open Board805 Orbit805
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def remaining : List Nat := [495,503,510,511,765,766,767,1015,1022,1023]
theorem lower12 (blocked : ∀ r ∈ remaining, ¬ live bopP uopP M60 11 (stock r))
    (C : Circuit) (fan : FanInTwo C)
    (rep : PEqualNP.Represents.Represents (fun i j : Fin 5 => (15117537 : Nat).testBit (5*i.val+j.val)) C) :
    12 ≤ C.size := by
  apply lowerByOrbits _ C fan rep
  intro r hr
  simp only [representatives,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact blocked 495 (by decide +kernel)
  · exact blocked 503 (by decide +kernel)
  · exact blocked 510 (by decide +kernel)
  · exact blocked 511 (by decide +kernel)
  · exact Micro805.excludes_751
  · exact Micro805.excludes_759
  · exact blocked 765 (by decide +kernel)
  · exact blocked 766 (by decide +kernel)
  · exact blocked 767 (by decide +kernel)
  · exact Micro805.excludes_975
  · exact Micro805.excludes_983
  · exact Micro805.excludes_990
  · exact Micro805.excludes_991
  · exact Micro805.excludes_1007
  · exact blocked 1015 (by decide +kernel)
  · exact blocked 1022 (by decide +kernel)
  · exact blocked 1023 (by decide +kernel)
end Exact805
namespace Pnp123805

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1,8]⟩, ⟨.or, [10,0]⟩, ⟨.or, [2,7]⟩, ⟨.or, [3,6]⟩, ⟨.and, [13,12]⟩, ⟨.or, [14,10]⟩, ⟨.or, [13,12]⟩, ⟨.and, [16,15]⟩, ⟨.or, [16,11]⟩, ⟨.or, [17,4]⟩, ⟨.or, [19,5]⟩, ⟨.and, [20,18]⟩], 21⟩

private theorem witnessBasis : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witnessCircuit := by
  have h : ∀ j : Fin witnessCircuit.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs,
        i < 10 + j.val := by
    decide +kernel
  intro j hj
  exact h ⟨j,hj⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 12 ∧
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117537 (5 * i.val + j.val)) C := by
  refine ⟨witnessCircuit,witnessBasis,witnessReadsBack,by decide,?_⟩
  decide +kernel

end Pnp123805
namespace Split805
open Board805 Cut805 SharpRules805

def front (k : Nat) (src : List Nat) : List (List Nat) := kidsL (k+1) src ++ src.sublists

def none (k : Nat) (xs : List (List Nat)) : Bool := xs.all fun s => !(nopt k s)

theorem finish {k : Nat} {src : List Nat} (nd : src.Nodup) (ng : src ≠ [M60])
    (h : none (k+1) (front k src) = true) : check (k+2) src = true := by
  simp only [none,front,List.all_append,Bool.and_eq_true] at h
  have all : ([src] : List (List Nat)).all (fun s => !(nopt (k+2) s)) = true := by
    apply expand_refute
    · simpa [ng]
    · simpa [expand] using h.1
  have no : nopt (k+2) src = false := by simpa using all
  simpa [check,Compact805.forceList_eq,nd,no,Pair805.failAll] using h.2

end Split805
namespace Direct805
open Board805 SharpRules805
def src495 : List Nat := [(periodic 63 9 0x1ff000000000 0xe),(periodic 63 9 0xff803fe00 0x28),(periodic 63 9 0x3fe00007fc0000 0x30),(periodic 63 9 0x7fc01ff 0x84),(periodic 63 9 0x7fc0000ff8000000 0xc0),(periodic 63 9 0x7ffffff000000000 0x100)]
def xs495 : List Nat := coords 7 9 [132,120,96,60,0,84,48,167,159,157,156,165,164,163,162,166]
def src767 : List Nat := [(periodic 48 4 0xf0f000f00 0x1),(periodic 48 4 0xf0000ff000 0x1),(periodic 48 4 0xf00f00f0 0x2),(periodic 48 4 0xf000ff00000 0x2),(periodic 48 4 0xf0f00f 0x4),(periodic 48 4 0xf00ff0000000 0x4),(periodic 48 4 0xfff000000000 0x8)]
def xs767 : List Nat := coords 12 4 [72,108,144,48,84,60,120,96,132,12,24,36,166,164,162,160]
def xs1015 : List Nat := coords 12 4 [108,96,84,144,132,72,48,36,12,120,60,24,166,162,160,164]
def src503 : List Nat := [(periodic 42 7 0x7f01fc000 0x1),(periodic 1 7 0x0 0x6),(periodic 42 7 0x3f800003f80 0x14),(periodic 42 7 0xfffc000 0x18),(periodic 21 7 0x7f 0x42),(periodic 42 7 0x3fff0000000 0x60)]
def xs503 : List Nat := coords 6 7 [108,96,60,72,24,36,164,158,157,163,162,161,160]
def xs766 : List Nat := coords 6 7 [72,108,24,60,36,96,160,163,165,156,164,157,162]
def src765 : List Nat := [(periodic 36 4 0xf00f00 0x2),(periodic 36 4 0xf000f000 0x2),(periodic 36 4 0xf 0x4),(periodic 36 4 0xf00ff0000 0x4),(periodic 36 4 0xf0 0x8),(periodic 36 4 0xfff000000 0x8)]
def xs765 : List Nat := coords 9 4 [24,144,36,72,108,96,12,48,84,160,162,164,166]
def src511 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20080200802008 64) 0x200802008020080) 64) 0x2008020080000ffc) 64) 0xffc00003f) 64) 0xf00000ffc0000000),(periodic 100 10 0x3ff 0xf),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80200802008020 64) 0x802008020080200) 64) 0x802008020fc00000) 64) 0x3ff003ff0000) 64) 0xffc0000000003ff),(periodic 100 10 0xfffffffc00 0x30),(periodic 50 5 0x3ff00000 0x4),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0300c0300c0 64) 0x300c0300c0300c03) 64) 0xc0300c0ffff000) 64) 0x3f) 64) 0xffffff0000000000),(periodic 100 10 0x3ff00000ffc00 0x202),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x300c0300c0300 64) 0xc0300c0300c0300c) 64) 0x300c03000000000) 64) 0xfffffffc0) 64) 0x0)]
def xs511 : List Nat := coords 10 10 [0,132,120,144,96,84,108,60,48,72,159,157,156,158,167,166,165,164,163,162]
def src1022 : List Nat := [(periodic 42 6 0x3ffc0 0x1),(periodic 42 6 0x3f 0x2),(periodic 42 6 0x3f03f000000 0x2),(periodic 42 6 0xfc003f000 0x8),(periodic 42 6 0x3ffc0000 0xc),(periodic 42 6 0xfc0fc0 0x20),(periodic 42 6 0x3ffc0000000 0x30)]
def xs1022 : List Nat := coords 7 6 [0,72,108,60,120,96,132,158,166,156,164,157,162]
def src1023 : List Nat := [(periodic 48 6 0x3f000000fc0 0x1),(periodic 48 6 0x3ffc0000 0x2),packed34,(periodic 48 6 0x3f 0xd),(periodic 48 6 0x3ffc0 0x10),(periodic 48 6 0xfc003f000000 0x18),packed13,(periodic 48 3 0xfff000 0x4)]
def xs1023 : List Nat := coords 8 6 [0,108,96,132,120,48,72,60,158,166,157,156,164,162]
end Direct805
namespace MicroSplit495
open Board805 SharpRules805 Split805 Direct805
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t0 : none 8 (((front 7 src495).drop 0).take 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t1 : none 8 (((front 7 src495).drop 4).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t2 : none 8 (((front 7 src495).drop 7).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t3 : none 8 (((front 7 src495).drop 10).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t4 : none 8 (((front 7 src495).drop 15).take 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t5 : none 8 (((front 7 src495).drop 21).take 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t6 : none 8 (((front 7 src495).drop 30).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t7 : none 8 (((front 7 src495).drop 35).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t8 : none 8 (((front 7 src495).drop 38).take 36) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t9 : none 8 (((front 7 src495).drop 74).take 36) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t10 : none 8 (((front 7 src495).drop 110).take 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t11 : none 8 (front 7 src495) = true := (all_step _ _ 0 4 t0 (all_step _ _ 4 3 t1 (all_step _ _ 7 3 t2 (all_step _ _ 10 5 t3 (all_step _ _ 15 6 t4 (all_step _ _ 21 9 t5 (all_step _ _ 30 5 t6 (all_step _ _ 35 3 t7 (all_step _ _ 38 36 t8 (all_step _ _ 74 36 t9 (all_step _ _ 110 8 t10 (all_nil_of _ _ (by decide +kernel : ((front 7 src495).drop 118).isEmpty = true)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : check 9 src495 = true := finish (by decide +kernel) (by decide +kernel) t11
end MicroSplit495
namespace Direct805
open Board805 Cut805 SharpRules805 Orbit805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes495 : ¬ live bopP uopP M60 11 (stock 495) := by
  apply reject (xs := xs495) (src := src495) (d := 9)
  · have h : xs495.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact MicroSplit495.checked
end Direct805
namespace MicroSplit503
open Board805 SharpRules805 Split805 Direct805
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t1 : none 7 (((expand 7 (((front 7 src503).drop 0).take 1)).drop 0).take 13) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t2 : none 7 (((expand 7 (((front 7 src503).drop 0).take 1)).drop 13).take 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t3 : none 7 (((expand 7 (((front 7 src503).drop 0).take 1)).drop 29).take 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t4 : none 7 (expand 7 (((front 7 src503).drop 0).take 1)) = true := (all_step _ _ 0 13 t1 (all_step _ _ 13 16 t2 (all_step _ _ 29 11 t3 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 0).take 1)).drop 40).isEmpty = true)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t0 : none 8 (((front 7 src503).drop 0).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 0).take 1) (by decide +kernel) t4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t6 : none 7 (((expand 7 (((front 7 src503).drop 1).take 1)).drop 0).take 22) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t7 : none 7 (((expand 7 (((front 7 src503).drop 1).take 1)).drop 22).take 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t8 : none 7 (expand 7 (((front 7 src503).drop 1).take 1)) = true := (all_step _ _ 0 22 t6 (all_step _ _ 22 9 t7 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 1).take 1)).drop 31).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t5 : none 8 (((front 7 src503).drop 1).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 1).take 1) (by decide +kernel) t8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t9 : none 8 (((front 7 src503).drop 2).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t10 : none 8 (((front 7 src503).drop 4).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t11 : none 8 (((front 7 src503).drop 5).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t12 : none 8 (((front 7 src503).drop 8).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t13 : none 8 (((front 7 src503).drop 9).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t14 : none 8 (((front 7 src503).drop 10).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t15 : none 8 (((front 7 src503).drop 13).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t16 : none 8 (((front 7 src503).drop 15).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t17 : none 8 (((front 7 src503).drop 17).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t19 : none 7 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 0).take 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t20 : none 7 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 4).take 10) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t21 : none 7 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 14).take 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t23 : none 6 (((expand 6 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 26).take 1)).drop 0).take 15) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t24 : none 6 (((expand 6 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 26).take 1)).drop 15).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t25 : none 6 (expand 6 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 26).take 1)) = true := (all_step _ _ 0 15 t23 (all_step _ _ 15 2 t24 (all_nil_of _ _ (by decide +kernel : ((expand 6 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 26).take 1)).drop 17).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t22 : none 7 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 26).take 1) = true :=
  expand_refute 5 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 26).take 1) (by decide +kernel) t25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t26 : none 7 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 27).take 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t27 : none 7 (((expand 7 (((front 7 src503).drop 18).take 1)).drop 33).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t28 : none 7 (expand 7 (((front 7 src503).drop 18).take 1)) = true := (all_step _ _ 0 4 t19 (all_step _ _ 4 10 t20 (all_step _ _ 14 12 t21 (all_step _ _ 26 1 t22 (all_step _ _ 27 6 t26 (all_step _ _ 33 5 t27 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 18).take 1)).drop 38).isEmpty = true))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t18 : none 8 (((front 7 src503).drop 18).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 18).take 1) (by decide +kernel) t28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t29 : none 8 (((front 7 src503).drop 19).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t30 : none 8 (((front 7 src503).drop 21).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t31 : none 8 (((front 7 src503).drop 23).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t33 : none 7 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 0).take 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t34 : none 7 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 8).take 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t35 : none 7 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 14).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t36 : none 7 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 19).take 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t37 : none 7 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 26).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t39 : none 6 (((expand 6 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 27).take 1)).drop 0).take 15) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t40 : none 6 (((expand 6 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 27).take 1)).drop 15).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t41 : none 6 (expand 6 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 27).take 1)) = true := (all_step _ _ 0 15 t39 (all_step _ _ 15 2 t40 (all_nil_of _ _ (by decide +kernel : ((expand 6 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 27).take 1)).drop 17).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t38 : none 7 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 27).take 1) = true :=
  expand_refute 5 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 27).take 1) (by decide +kernel) t41

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t42 : none 7 (((expand 7 (((front 7 src503).drop 24).take 1)).drop 28).take 10) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t43 : none 7 (expand 7 (((front 7 src503).drop 24).take 1)) = true := (all_step _ _ 0 8 t33 (all_step _ _ 8 6 t34 (all_step _ _ 14 5 t35 (all_step _ _ 19 7 t36 (all_step _ _ 26 1 t37 (all_step _ _ 27 1 t38 (all_step _ _ 28 10 t42 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 24).take 1)).drop 38).isEmpty = true)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t32 : none 8 (((front 7 src503).drop 24).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 24).take 1) (by decide +kernel) t43

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t44 : none 8 (((front 7 src503).drop 25).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t46 : none 7 (((expand 7 (((front 7 src503).drop 27).take 1)).drop 0).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t47 : none 7 (((expand 7 (((front 7 src503).drop 27).take 1)).drop 5).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t48 : none 7 (((expand 7 (((front 7 src503).drop 27).take 1)).drop 8).take 17) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t49 : none 7 (((expand 7 (((front 7 src503).drop 27).take 1)).drop 25).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t50 : none 7 (((expand 7 (((front 7 src503).drop 27).take 1)).drop 28).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t51 : none 7 (((expand 7 (((front 7 src503).drop 27).take 1)).drop 30).take 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t52 : none 7 (expand 7 (((front 7 src503).drop 27).take 1)) = true := (all_step _ _ 0 5 t46 (all_step _ _ 5 3 t47 (all_step _ _ 8 17 t48 (all_step _ _ 25 3 t49 (all_step _ _ 28 2 t50 (all_step _ _ 30 7 t51 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 27).take 1)).drop 37).isEmpty = true))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t45 : none 8 (((front 7 src503).drop 27).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 27).take 1) (by decide +kernel) t52

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t53 : none 8 (((front 7 src503).drop 28).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t54 : none 8 (((front 7 src503).drop 30).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t56 : none 7 (((expand 7 (((front 7 src503).drop 32).take 1)).drop 0).take 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t57 : none 7 (((expand 7 (((front 7 src503).drop 32).take 1)).drop 6).take 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t58 : none 7 (((expand 7 (((front 7 src503).drop 32).take 1)).drop 15).take 10) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t59 : none 7 (((expand 7 (((front 7 src503).drop 32).take 1)).drop 25).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t60 : none 7 (((expand 7 (((front 7 src503).drop 32).take 1)).drop 26).take 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t61 : none 7 (expand 7 (((front 7 src503).drop 32).take 1)) = true := (all_step _ _ 0 6 t56 (all_step _ _ 6 9 t57 (all_step _ _ 15 10 t58 (all_step _ _ 25 1 t59 (all_step _ _ 26 7 t60 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 32).take 1)).drop 33).isEmpty = true)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t55 : none 8 (((front 7 src503).drop 32).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 32).take 1) (by decide +kernel) t61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t62 : none 8 (((front 7 src503).drop 33).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t64 : none 7 (((expand 7 (((front 7 src503).drop 36).take 1)).drop 0).take 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t65 : none 7 (((expand 7 (((front 7 src503).drop 36).take 1)).drop 8).take 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t66 : none 7 (((expand 7 (((front 7 src503).drop 36).take 1)).drop 16).take 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t67 : none 7 (((expand 7 (((front 7 src503).drop 36).take 1)).drop 25).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t68 : none 7 (((expand 7 (((front 7 src503).drop 36).take 1)).drop 26).take 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t69 : none 7 (expand 7 (((front 7 src503).drop 36).take 1)) = true := (all_step _ _ 0 8 t64 (all_step _ _ 8 8 t65 (all_step _ _ 16 9 t66 (all_step _ _ 25 1 t67 (all_step _ _ 26 7 t68 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 36).take 1)).drop 33).isEmpty = true)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t63 : none 8 (((front 7 src503).drop 36).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 36).take 1) (by decide +kernel) t69

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t70 : none 8 (((front 7 src503).drop 37).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t71 : none 8 (((front 7 src503).drop 40).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t72 : none 8 (((front 7 src503).drop 41).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t74 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 0).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t75 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 5).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t76 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 6).take 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t77 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 17).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t78 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 18).take 6) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t80 : none 6 (((expand 6 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 24).take 1)).drop 0).take 15) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t81 : none 6 (((expand 6 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 24).take 1)).drop 15).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t82 : none 6 (expand 6 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 24).take 1)) = true := (all_step _ _ 0 15 t80 (all_step _ _ 15 2 t81 (all_nil_of _ _ (by decide +kernel : ((expand 6 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 24).take 1)).drop 17).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t79 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 24).take 1) = true :=
  expand_refute 5 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 24).take 1) (by decide +kernel) t82

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t83 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 25).take 13) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t84 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 38).take 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t85 : none 7 (((expand 7 (((front 7 src503).drop 42).take 1)).drop 42).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t86 : none 7 (expand 7 (((front 7 src503).drop 42).take 1)) = true := (all_step _ _ 0 5 t74 (all_step _ _ 5 1 t75 (all_step _ _ 6 11 t76 (all_step _ _ 17 1 t77 (all_step _ _ 18 6 t78 (all_step _ _ 24 1 t79 (all_step _ _ 25 13 t83 (all_step _ _ 38 4 t84 (all_step _ _ 42 1 t85 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 42).take 1)).drop 43).isEmpty = true)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t73 : none 8 (((front 7 src503).drop 42).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 42).take 1) (by decide +kernel) t86

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t87 : none 8 (((front 7 src503).drop 43).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t89 : none 7 (((expand 7 (((front 7 src503).drop 44).take 1)).drop 0).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t90 : none 7 (((expand 7 (((front 7 src503).drop 44).take 1)).drop 5).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t91 : none 7 (((expand 7 (((front 7 src503).drop 44).take 1)).drop 8).take 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t92 : none 7 (((expand 7 (((front 7 src503).drop 44).take 1)).drop 19).take 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t93 : none 7 (((expand 7 (((front 7 src503).drop 44).take 1)).drop 23).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t94 : none 7 (((expand 7 (((front 7 src503).drop 44).take 1)).drop 25).take 12) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t95 : none 7 (expand 7 (((front 7 src503).drop 44).take 1)) = true := (all_step _ _ 0 5 t89 (all_step _ _ 5 3 t90 (all_step _ _ 8 11 t91 (all_step _ _ 19 4 t92 (all_step _ _ 23 2 t93 (all_step _ _ 25 12 t94 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 44).take 1)).drop 37).isEmpty = true))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t88 : none 8 (((front 7 src503).drop 44).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 44).take 1) (by decide +kernel) t95

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t96 : none 8 (((front 7 src503).drop 45).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t98 : none 7 (((expand 7 (((front 7 src503).drop 46).take 1)).drop 0).take 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t99 : none 7 (((expand 7 (((front 7 src503).drop 46).take 1)).drop 16).take 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t100 : none 7 (expand 7 (((front 7 src503).drop 46).take 1)) = true := (all_step _ _ 0 16 t98 (all_step _ _ 16 7 t99 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 46).take 1)).drop 23).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t97 : none 8 (((front 7 src503).drop 46).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 46).take 1) (by decide +kernel) t100

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t101 : none 8 (((front 7 src503).drop 47).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t103 : none 7 (((expand 7 (((front 7 src503).drop 50).take 1)).drop 0).take 18) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t104 : none 7 (((expand 7 (((front 7 src503).drop 50).take 1)).drop 18).take 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t105 : none 7 (expand 7 (((front 7 src503).drop 50).take 1)) = true := (all_step _ _ 0 18 t103 (all_step _ _ 18 9 t104 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 50).take 1)).drop 27).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t102 : none 8 (((front 7 src503).drop 50).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 50).take 1) (by decide +kernel) t105

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t106 : none 8 (((front 7 src503).drop 51).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t107 : none 8 (((front 7 src503).drop 53).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t109 : none 7 (((expand 7 (((front 7 src503).drop 54).take 1)).drop 0).take 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t110 : none 7 (((expand 7 (((front 7 src503).drop 54).take 1)).drop 16).take 11) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t111 : none 7 (expand 7 (((front 7 src503).drop 54).take 1)) = true := (all_step _ _ 0 16 t109 (all_step _ _ 16 11 t110 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 54).take 1)).drop 27).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t108 : none 8 (((front 7 src503).drop 54).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 54).take 1) (by decide +kernel) t111

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t112 : none 8 (((front 7 src503).drop 55).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t113 : none 8 (((front 7 src503).drop 57).take 36) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t114 : none 8 (((front 7 src503).drop 93).take 28) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t116 : none 7 (((expand 7 (((front 7 src503).drop 121).take 1)).drop 0).take 23) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t117 : none 7 (((expand 7 (((front 7 src503).drop 121).take 1)).drop 23).take 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t118 : none 7 (expand 7 (((front 7 src503).drop 121).take 1)) = true := (all_step _ _ 0 23 t116 (all_step _ _ 23 7 t117 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src503).drop 121).take 1)).drop 30).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t115 : none 8 (((front 7 src503).drop 121).take 1) = true :=
  expand_refute 6 (((front 7 src503).drop 121).take 1) (by decide +kernel) t118

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t119 : none 8 (front 7 src503) = true := (all_step _ _ 0 1 t0 (all_step _ _ 1 1 t5 (all_step _ _ 2 2 t9 (all_step _ _ 4 1 t10 (all_step _ _ 5 3 t11 (all_step _ _ 8 1 t12 (all_step _ _ 9 1 t13 (all_step _ _ 10 3 t14 (all_step _ _ 13 2 t15 (all_step _ _ 15 2 t16 (all_step _ _ 17 1 t17 (all_step _ _ 18 1 t18 (all_step _ _ 19 2 t29 (all_step _ _ 21 2 t30 (all_step _ _ 23 1 t31 (all_step _ _ 24 1 t32 (all_step _ _ 25 2 t44 (all_step _ _ 27 1 t45 (all_step _ _ 28 2 t53 (all_step _ _ 30 2 t54 (all_step _ _ 32 1 t55 (all_step _ _ 33 3 t62 (all_step _ _ 36 1 t63 (all_step _ _ 37 3 t70 (all_step _ _ 40 1 t71 (all_step _ _ 41 1 t72 (all_step _ _ 42 1 t73 (all_step _ _ 43 1 t87 (all_step _ _ 44 1 t88 (all_step _ _ 45 1 t96 (all_step _ _ 46 1 t97 (all_step _ _ 47 3 t101 (all_step _ _ 50 1 t102 (all_step _ _ 51 2 t106 (all_step _ _ 53 1 t107 (all_step _ _ 54 1 t108 (all_step _ _ 55 2 t112 (all_step _ _ 57 36 t113 (all_step _ _ 93 28 t114 (all_step _ _ 121 1 t115 (all_nil_of _ _ (by decide +kernel : ((front 7 src503).drop 122).isEmpty = true))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : check 9 src503 = true := finish (by decide +kernel) (by decide +kernel) t119
end MicroSplit503
namespace Direct805
open Board805 Cut805 SharpRules805 Orbit805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes503 : ¬ live bopP uopP M60 11 (stock 503) := by
  apply reject (xs := xs503) (src := src503) (d := 9)
  · have h : xs503.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact MicroSplit503.checked
end Direct805
namespace Direct805
open Board805 Cut805 SharpRules805 Orbit805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes766 : ¬ live bopP uopP M60 11 (stock 766) := by
  apply reject (xs := xs766) (src := src503) (d := 9)
  · have h : xs766.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact MicroSplit503.checked
end Direct805
namespace MicroSplit767
open Board805 SharpRules805 Split805 Direct805
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t0 : none 8 (((front 7 src767).drop 0).take 7) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t1 : none 8 (((front 7 src767).drop 7).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t2 : none 8 (((front 7 src767).drop 12).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t3 : none 8 (((front 7 src767).drop 17).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t4 : none 8 (((front 7 src767).drop 22).take 5) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t5 : none 8 (((front 7 src767).drop 27).take 8) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t6 : none 8 (((front 7 src767).drop 35).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t7 : none 8 (((front 7 src767).drop 38).take 4) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t8 : none 8 (((front 7 src767).drop 42).take 9) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t9 : none 8 (((front 7 src767).drop 51).take 36) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t10 : none 8 (((front 7 src767).drop 87).take 36) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t11 : none 8 (((front 7 src767).drop 123).take 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t13 : none 7 (((expand 7 (((front 7 src767).drop 124).take 1)).drop 0).take 16) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t14 : none 7 (((expand 7 (((front 7 src767).drop 124).take 1)).drop 16).take 20) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t15 : none 7 (expand 7 (((front 7 src767).drop 124).take 1)) = true := (all_step _ _ 0 16 t13 (all_step _ _ 16 20 t14 (all_nil_of _ _ (by decide +kernel : ((expand 7 (((front 7 src767).drop 124).take 1)).drop 36).isEmpty = true))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t12 : none 8 (((front 7 src767).drop 124).take 1) = true :=
  expand_refute 6 (((front 7 src767).drop 124).take 1) (by decide +kernel) t15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t16 : none 8 (((front 7 src767).drop 125).take 36) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t17 : none 8 (((front 7 src767).drop 161).take 23) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t18 : none 8 (((front 7 src767).drop 184).take 3) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t19 : none 8 (((front 7 src767).drop 187).take 2) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem t20 : none 8 (front 7 src767) = true := (all_step _ _ 0 7 t0 (all_step _ _ 7 5 t1 (all_step _ _ 12 5 t2 (all_step _ _ 17 5 t3 (all_step _ _ 22 5 t4 (all_step _ _ 27 8 t5 (all_step _ _ 35 3 t6 (all_step _ _ 38 4 t7 (all_step _ _ 42 9 t8 (all_step _ _ 51 36 t9 (all_step _ _ 87 36 t10 (all_step _ _ 123 1 t11 (all_step _ _ 124 1 t12 (all_step _ _ 125 36 t16 (all_step _ _ 161 23 t17 (all_step _ _ 184 3 t18 (all_step _ _ 187 2 t19 (all_nil_of _ _ (by decide +kernel : ((front 7 src767).drop 189).isEmpty = true)))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : check 9 src767 = true := finish (by decide +kernel) (by decide +kernel) t20
end MicroSplit767
namespace Direct805
open Board805 Cut805 SharpRules805 Orbit805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes767 : ¬ live bopP uopP M60 11 (stock 767) := by
  apply reject (xs := xs767) (src := src767) (d := 9)
  · have h : xs767.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact MicroSplit767.checked
end Direct805
namespace Direct805
open Board805 Cut805 SharpRules805 Orbit805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excludes1015 : ¬ live bopP uopP M60 11 (stock 1015) := by
  apply reject (xs := xs1015) (src := src767) (d := 9)
  · have h : xs1015.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact MicroSplit767.checked
end Direct805
namespace Center805
open Board805 Cut805
def layout : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,5,5,5,5,5,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7,7,7,7,10,10,10,10,10,10,10,10,10,10,10,10,11,11,11,11,11,11,11,11,11,11,11,11,13,13,13,13,13,13,13,13,13,13,13,13,15,15,15,15,15,15,15,15,15,15,15,15,17,17,17,17,17,17,17,17,17,17,17,17,18,18,18,18,18,18,18,18,18,18,18,18,21,21,21,21,21,21,21,21,21,21,21,21,22,22,22,22,22,22,22,22,22,22,22,22,23,23,23,23,23,23,23,23,23,23,23,23,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24,1,2,3,4,8,9,12,14,16,19,20,24]
def fromCells (x : Nat) := sample layout x
def cells (x : Nat) := sample [0,156,157,158,159,12,24,36,160,161,48,60,162,72,163,84,164,96,108,165,166,120,132,144,167] x
end Center805
namespace Center805
open Board805 Cut805 Sharp805
abbrev Profile := Nat × Nat × Nat × List Nat
def limit (r : Profile) := r.2.2.1
def base (r : Profile) := r.2.2.2.toFinset
def feasible (r : Profile) : Prop :=
  live (bin r.1) (un r.1) r.2.1 (limit r) (base r) ∨
    ∃ n < limit r, build (bin r.1) (un r.1) r.2.1 n (base r)
def matchProfile (k : Nat) (s : List Nat) (xs : List Nat) (r : Profile) : Bool :=
  let f := sample xs
  let good := proper (top xs)
  xs.all (fun i => decide (i < 2*P)) &&
  decide (top xs = r.1) && decide (f M60 = r.2.1) && good (f M60) &&
  decide (bank f good s.toFinset = base r) &&
  decide (limit r + (flats f good s.toFinset).card = k)
theorem projectCase {k s xs r} (h : matchProfile k s xs r = true)
    (real : live bopP uopP M60 k s.toFinset) : feasible r := by
  simp only [matchProfile,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hi,ht⟩,hg⟩,properGoal⟩,hb⟩,hc⟩ := h
  have hv i (hm : i ∈ xs) : i < 2*P := of_decide_eq_true (List.all_eq_true.mp hi i hm)
  obtain ⟨n,cost,b,tight⟩ := budget_project (sample xs) (proper (top xs)) properGoal (bin_alias xs) (un_alias xs hv) real
  rw [hg,hb,ht] at b tight
  by_cases e : n = limit r
  · left
    subst n
    apply tight
    rwa [← ht]
  · right
    exact ⟨n,by omega,b⟩

abbrev Marker := List Nat × Nat
def fits (profiles : List Profile) (branches : List (List Nat)) (k : Nat) (s : List Nat) (m : Marker) : Bool :=
  if m.1.isEmpty then decide (s.toFinset = (branches[m.2]?.getD []).toFinset) && decide (m.2 < branches.length)
  else match profiles[m.2]? with
    | some r => matchProfile k s m.1 r
    | none => false

theorem owns {profiles branches k s m}
    (checked : fits profiles branches k s m = true)
    (closed : ∀ r ∈ profiles, ¬ feasible r)
    (known : ∀ b ∈ branches, ¬ live bopP uopP M60 k b.toFinset) :
    ¬ live bopP uopP M60 k s.toFinset := by
  intro real
  unfold fits at checked
  split at checked
  · obtain ⟨eq,idx⟩ := Bool.and_eq_true_iff.mp checked
    have hi := of_decide_eq_true idx
    have eq' := of_decide_eq_true eq
    rw [List.getElem?_eq_getElem hi] at eq'
    exact known _ (List.getElem_mem hi) (eq' ▸ real)
  · split at checked
    next r hr => exact closed r (List.mem_of_getElem? hr) (projectCase checked real)
    next => contradiction

def scan (f : List Nat → Marker → Bool) : List (List Nat) → List Marker → Bool
  | [], [] => true
  | c::cs, m::ms => f c m && scan f cs ms
  | _, _ => false

theorem scanMem {f : List Nat → Marker → Bool} {cs ms} (ck : scan f cs ms = true) :
   ∀ c ∈ cs, ∃ m, f c m = true := by
  induction cs generalizing ms with
  | nil => simp
  | cons c cs ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      change (_ && _) = true at ck
      obtain ⟨h,tail⟩ := Bool.and_eq_true_iff.mp ck
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hm
      · exact ⟨m,h⟩
      · exact ih tail d hm

theorem useTable {k : Nat} {s : List Nat} {ps bs ms}
    (hn : s.Nodup) (ng : s ≠ [M60])
    (checked : scan (fits ps bs (k+1)) (kidsL (k+1) s) ms = true)
    (closed : ∀ r ∈ ps, ¬ feasible r)
    (known : ∀ b ∈ bs, ¬ live bopP uopP M60 (k+1) b.toFinset) :
    ¬ live bopP uopP M60 (k+2) s.toFinset := by
  intro real
  obtain ⟨c,hc,_,next⟩ := step_kidsL hn real ng
  obtain ⟨m,hm⟩ := scanMem checked c hc
  exact owns hm closed known next
end Center805
namespace Center805
def profiles : List Profile := [
(1023,15,6,[68,98,138,513,780]),
(16383,255,9,[548,770,1098,2065,2188,8320,12528]),
(32767,127,9,[644,786,1066,4097,6220,16416,24688]),
(1023,31,6,[52,137,198,514,792]),
(65535,127,8,[2055,3152,8740,33034,49248,61560]),
(524287,1023,9,[1076,16395,25376,133190,197248,266392,295232,492480]),
(2047,31,6,[84,265,390,1026,1560]),
(4095,31,7,[67,1161,1552,2322,3612]),
(4095,31,7,[67,1044,1161,2322,3612]),
(2047,31,7,[35,532,585,1170,1288,1820]),
(16383,255,9,[546,788,2058,3140,4248,8193,8416,12536]),
(65535,127,8,[2148,2307,9234,33289,49232,61560]),
(8191,127,9,[129,164,329,2050,4112,4622,7280]),
(2047,31,7,[74,276,387,1057,1560,1820]),
(4095,31,7,[148,521,2114,3096,3870]),
(8191,127,9,[138,144,516,802,1100,4097,6256]),
(8191,511,8,[552,579,1042,1164,2053,2352,4544]),
(8191,255,9,[266,289,517,578,1164,4112,6368,6384]),
(2047,31,7,[276,393,1032,1554,2012]),
(1023,15,7,[36,137,514,780,974]),
(8191,127,9,[204,1034,1552,2052,2082,4208,8062]),
(1023,15,7,[17,132,194,266,540,1006]),
(8191,255,9,[264,546,592,2065,3232,4292,7928]),
(63,7,3,[9,10,21,38]),
(1023,63,7,[71,136,145,298,564,952]),
(4095,63,6,[133,162,529,778,3120,3132]),
(16383,63,6,[649,786,2053,3106,8232,12348]),
(63,7,4,[9,10,21,38,42]),
(255,15,5,[19,69,72,132,170,204]),
(2047,63,6,[67,104,274,396,1029,1584]),
(63,3,4,[17,34,37,58]),
(4095,63,6,[138,148,517,808,2051,3120]),
(8191,127,7,[292,536,1106,4105,6627,7804]),
(8191,63,7,[148,1032,1570,4361,6192,6387,7996]),
(2047,127,6,[138,145,261,290,588,1136]),
(63,3,4,[8,10,33,50]),
(2047,127,8,[195,266,276,517,552,1072,1916]),
(63,7,4,[10,21,38,54]),
(127,15,5,[18,20,42,76,126]),
(63,7,4,[10,20,21,38]),
(511,31,7,[36,37,74,146,284]),
(16383,255,7,[1041,1570,2117,4230,8336,8440]),
(16383,255,7,[1297,1570,2117,4230,8288,8440]),
(1023,15,6,[19,293,392,586,908]),
(16383,255,7,[545,786,1093,2182,12448,12536]),
(4095,63,7,[268,550,1048,1154,2096,2097,3128]),
(15,3,3,[6,10]),
(2047,127,7,[163,326,513,532,1072,1144,1660]),
(1023,15,6,[19,261,554,644,972]),
(16383,255,7,[531,1158,4385,6212,8440,14564]),
(16383,255,7,[531,1158,4417,8384,8440,14564]),
(8191,127,7,[131,586,2321,3112,4176,4212,7288]),
(4095,127,7,[163,326,1041,2128,2168,3708]),
(8191,127,7,[131,582,2321,3108,4176,4216,7292]),
(127,15,5,[41,66,78,108]),
(127,7,5,[37,68,70,118]),
(511,31,6,[68,74,148,280,360]),
(255,15,6,[33,36,73,113,140,142]),
(131071,1023,8,[2216,4878,17474,65557,99008,123888]),
(65535,255,7,[1038,2248,8722,32805,49296,61680]),
(16383,255,7,[270,712,2066,8229,12432,15600]),
(32767,127,7,[646,8203,12384,17476,18292,30840]),
(1023,31,6,[88,130,605,786,926]),
(511,31,6,[66,265,317,402,478]),
(32767,255,7,[526,1224,4370,16421,24720,30960]),
(16383,127,7,[564,2314,8257,9287,12328,14456]),
(8191,127,7,[138,592,4133,6982,7288]),
(4095,127,8,[131,164,273,1098,2112,2380,3696]),
(2047,31,6,[138,196,276,1025,1560]),
(1023,31,6,[36,265,400,530,988]),
(15,3,3,[9,10]),
(511,15,6,[32,33,66,100,138,268]),
(4095,63,7,[134,298,1044,2049,2096,3124,3640]),
(16383,255,7,[294,708,2088,8211,12424,15608]),
(2047,31,7,[70,138,512,513,784,1044,1816]),
(8191,255,7,[275,582,1057,4248,6240,6392,7396]),
(16383,127,7,[275,610,2185,8212,12360,15484]),
(127,7,5,[20,66,100,126]),
(16383,127,7,[612,2066,8201,12368,15480,16248]),
(8191,127,7,[269,616,4116,6210,7410,8060]),
(16383,127,7,[524,2152,5140,8400,12530,16252]),
(16383,255,7,[545,2200,3077,4166,8416,12528]),
(511,15,5,[38,74,257,396]),
(2047,127,8,[150,298,588,1025,1136]),
(1023,31,6,[74,261,402,540]),
(511,31,5,[42,133,210,284]),
(524287,1023,8,[2188,16451,25112,69894,98352,394208,492528]),
(1023,31,6,[153,276,581,798]),
(511,31,6,[89,274,293,414]),
(511,31,6,[89,148,266,293,414]),
(8191,127,7,[533,1126,4168,4355,6264]),
(16383,127,7,[293,3654,4120,4227,8304,12408]),
(32767,127,7,[1638,8458,12368,16405,30840]),
(511,15,6,[37,258,329,398]),
(511,31,6,[37,138,209,284,414]),
(2047,127,6,[130,149,298,588,1136]),
(8191,255,7,[326,652,2083,3096,4336,7416]),
(511,31,6,[42,128,133,210,284]),
(255,15,6,[21,41,130,204,206]),
(1023,31,6,[268,401,538,988]),
(32767,255,7,[2121,3120,4242,24804,32504]),
(511,15,6,[73,260,394,492]),
(511,15,6,[70,138,284,494]),
(511,15,6,[17,70,138,284,494]),
(1023,31,6,[84,265,538,924])
]
end Center805
namespace Center805
open Board805 Orbit805
def initial (s : List Nat) : List Nat := sortL (s.map fromCells)
def w0 : Nat := packed12
def w1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c 64) 0xc00c00c00c00c0) 64) 0xc00c00c00000000) 64) 0xfffff) 64) 0xffff000000000000)
def w2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30030030030030 64) 0x300300300300300) 64) 0x3003003000000000) 64) 0xfffffffff00000) 64) 0x0)
def w3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff3ff3ff3ff3f 64) 0xf3ff3ff3ff3ff3ff) 64) 0x3ff3ff3ff0000000) 64) 0xffffffffffffff) 64) 0xffffffffffffffff)
def w4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40040040040040 64) 0x400400400400400) 64) 0x4004004000000000) 64) 0xfff00000) 64) 0xfff000000ffffff)
def w5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10110110110110 64) 0x1101101101101101) 64) 0x101101101000000f) 64) 0xff000000000000ff) 64) 0xf000000fff000000)
def w6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30130130130130 64) 0x1301301301301301) 64) 0x301301301000000f) 64) 0xfffffffffff000ff) 64) 0xf000000fff000000)
def w7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4204204204204 64) 0x2042042042042042) 64) 0x42042042000fff0) 64) 0xfff00000000) 64) 0xfff000000000)
def w8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc20c20c20c20c 64) 0x20c20c20c20c20c2) 64) 0xc20c20c2000fff0) 64) 0xfff000fffff) 64) 0xfffffff000000000)
def w9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1401401401401 64) 0x4014014014014014) 64) 0x14014014fff0000) 64) 0xfff000000fff00) 64) 0x0)
def w10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3403403403403 64) 0x4034034034034034) 64) 0x34034034fff0000) 64) 0xfff000000fff00) 64) 0xfffffffff000)
def w11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00fffffff) 64) 0xff00000000000000) 64) 0x0)
def w12 : Nat := (periodic 108 6 0xfffffffff000 0x30)
def w13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcc0cc0cc0cc0cc 64) 0xcc0cc0cc0cc0cc0) 64) 0xcc0cc0cc0fffffff) 64) 0xff000000000fffff) 64) 0xffff000000000000)
def w14 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00fffffff) 64) 0xff000000fff00000) 64) 0xfff000000ffffff)
def w15 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00f00f00f00f0 64) 0xf00f00f00f00f00) 64) 0xf00f00f00fffffff) 64) 0xfffffffffff00000) 64) 0x0)
def node0 : List Nat := [w9,w0,w7,w1,w5,w2,w4,w11]
def node1 : List Nat := [w9,w0,w7,w1,w5,w2,w3,w4,w11]
def node2 : List Nat := [w9,w0,w7,w1,w5,w2,w11,w14]
def node3 : List Nat := [w9,w0,w7,w1,w5,w4,w11,w15]
def node4 : List Nat := [w9,w0,w7,w1,w6,w4,w11]
def node5 : List Nat := [w9,w0,w7,w5,w2,w4,w11,w13]
def node6 : List Nat := [w9,w0,w8,w5,w2,w4,w11]
def node7 : List Nat := [w9,w7,w1,w5,w2,w4,w11,w12]
def node8 : List Nat := [w10,w7,w1,w5,w2,w4,w11]
def unfinished : List (List Nat) := [node1,node2,node3,node4,node5,node6,node7,node8]
def markers1 : List Marker := [([60,108,72,164,163,158],23),([132,120,144,60,36,24,167,162,156,158],24),([60,96,24,36,72,108,159,164,157,162,158,160],25),([96,60,108,36,72,24,159,157,163,162,156,164,158,161],26),([120,96,132,164,167,157],27),([60,24,72,36,156,161,162,160],28),([60,36,24,162,156,161],23),([96,24,36,164,157,161],23),([96,36,108,24,157,161,164,160],28),([96,24,36,164,157,161],23),([60,36,24,162,156,161],23),([96,24,36,164,157,161],23),([96,108,36,24,72,60,164,161,160,163,162],29),([72,96,108,162,158,165],23),([96,24,36,164,157,161],23),([60,108,72,164,163,158],23),([0,144,159,167,166,158],30),([60,36,24,162,156,161],23),([24,72,60,160,156,163],23),([108,60,72,164,158,163],23),([120,96,132,164,167,157],27),([36,108,96,160,157,165],23),([72,96,108,162,158,165],23),([132,60,120,162,167,156],27),([60,108,72,164,163,158],23),([36,96,24,108,60,72,159,164,158,160,163,162],31),([60,108,72,164,163,158],23),([144,120,0,72,60,12,24,167,166,163,156,161,160],32),([144,120,0,108,12,24,167,166,158,156,164,161,160],33),([72,108,60,24,96,36,160,156,164,157,162],29),([72,96,108,162,158,165],23),([24,96,36,164,161,157],23),([144,120,132,24,72,60,167,160,156,157],24),([24,108,60,72,36,96,159,164,158,160,157,162],25),([108,24,96,72,36,60,159,158,161,160,156,164,157,163],26),([120,108,144,164,167,158],27),([108,72,96,60,158,163,164,162],28),([108,60,72,164,158,163],23),([24,72,60,160,156,163],23),([108,60,72,164,158,163],23),([108,96,72,60,36,24,164,163,162,161,160],29),([36,108,96,160,157,165],23),([108,60,72,164,158,163],23),([24,96,36,164,161,157],23),([0,132,159,167,166,157],30),([24,72,60,160,156,163],23),([72,96,108,162,158,165],23),([36,108,96,160,157,165],23),([144,24,120,160,167,156],27),([24,96,36,164,161,157],23),([72,108,60,96,24,36,159,164,157,162,161,160],31),([24,96,36,164,161,157],23),([132,120,0,36,24,48,60,167,166,161,156,163,162],32),([132,120,0,96,48,60,167,166,157,156,164,163,162],33),([36,96,24,60,108,72,162,156,164,158,160],29),([36,108,96,160,157,165],23),([36,60,24,162,161,156],23),([144,132,120,36,108,96,167,160,157,156],24),([36,72,96,108,24,60,159,162,158,160,156,164],25),([72,36,60,108,24,96,159,158,161,160,157,162,156,165],26),([132,72,144,162,167,158],27),([72,96,108,162,158,165],23),([72,60,108,96,24,36,162,165,164,161,160],29),([24,72,60,160,156,163],23),([72,96,108,162,158,165],23),([36,60,24,162,161,156],23),([0,120,159,167,166,156],30),([36,108,96,160,157,165],23),([36,60,24,162,161,156],23),([108,72,96,60,36,24,159,162,156,164,161,160],31),([36,60,24,162,161,156],23),([120,132,0,24,36,84,96,167,166,161,157,165,164],32),([120,132,0,60,84,96,167,166,156,157,162,165,164],33),([24,60,36,96,72,108,164,157,162,158,160],29),([24,72,60,160,156,163],23),([24,60,36,96,72,108,120,132,144,164,162,160,167],16),([36,24,96,108,60,72,160,165,164,163,162],29),([36,72,24,60,132,144,120,162,160,156,167],34),([24,96,36,164,161,157],23),([120,0,167,159,156,166],30),([60,108,72,164,163,158],23),([120,0,167,166,159,156],35),([36,60,24,162,161,156],23),([144,132,72,36,60,24,0,167,162,160,156],36),([36,24,96,60,108,72,159,164,163,162,158,160],31),([72,60,108,96,24,36,162,165,164,161,160],29),([24,72,60,160,156,163],23),([72,24,60,160,163,156],37),([24,96,36,164,161,157],23),([24,72,60,160,156,163],37),([72,96,108,162,158,165],23),([36,60,24,162,161,156],37),([60,108,72,164,163,158],23),([60,36,24,162,156,161],37),([36,108,96,160,157,165],23),([24,96,36,164,161,157],37),([96,72,108,162,165,158],23),([96,24,36,164,157,161],37),([24,72,60,160,156,163],23),([0,36,60,24,162,161,156],38),([24,96,36,164,161,157],23)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table1 : scan (fits profiles [] 9) (kidsL 9 node1) markers1 = true := by decide +kernel
theorem exclude1 (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 10 node1.toFinset :=
  useTable (by decide +kernel) (by decide +kernel) table1 h (by simp)
def markers2 : List Marker := [([0,72,144,163,167,158],39),([0,96,144,36,108,167,157,165,158],40),([36,60,24,0,132,48,12,120,159,163,162,161,156,166],41),([108,60,72,0,84,120,144,48,165,156,164,158,163,167],42),([0,60,120,163,166,156],39),([24,60,36,72,156,161,163,158,160,162],43),([60,24,72,36,156,163,161,157,162,160],43),([0,60,120,163,166,156],39),([0,36,132,161,167,157],39),([0,36,132,161,167,157],39),([36,96,24,108,157,161,165,158,160,164],43),([96,36,108,24,157,165,161,156,164,160],43),([0,96,132,165,166,157],39),([0,24,120,161,167,156],39),([0,24,120,161,167,156],39),([0,96,132,165,166,157],39),([24,96,36,0,84,120,12,132,165,164,161,157,166,167],44),([0,24,60,72,144,120,159,161,163,156,160,167],45),([0,96,132,165,166,157],39),([0,144,158,167],46),([24,60,72,0,144,120,48,156,163,160,166],47),([0,72,144,163,167,158],39),([0,72,144,163,167,158],39),([96,108,36,72,165,158,163,161,162,160],48),([108,96,72,36,165,157,161,163,160,162],48),([0,96,132,165,166,157],39),([0,108,144,165,167,158],39),([0,108,144,165,167,158],39),([60,72,24,108,163,158,165,161,164,160],48),([72,60,108,24,163,156,161,165,160,164],48),([0,60,120,163,166,156],39),([72,60,24,0,48,144,12,120,158,163,156,161,160,166],49),([72,60,24,0,48,12,144,120,158,163,156,161,160,167],50),([108,96,0,36,144,12,132,165,158,157,161,160,166],51),([0,96,132,165,166,157],39),([72,60,24,12,144,48,120,163,156,161,160,166],52),([108,96,36,0,144,12,132,165,158,157,161,160,167],53),([0,36,132,161,167,157],39),([0,108,132,72,96,167,158,165,157],40),([72,24,60,0,144,12,48,120,159,161,160,163,156,166],41),([96,24,36,0,84,120,132,12,165,156,164,157,161,167],42),([0,24,120,161,166,156],39),([72,108,60,96,158,163,165,157,162,164],43),([108,72,96,60,158,165,163,156,164,162],43),([0,108,144,165,166,158],39),([0,60,120,163,167,156],39),([0,60,120,163,167,156],39),([0,108,144,165,166,158],39),([60,108,72,0,84,120,48,144,165,164,163,158,166,167],44),([0,60,24,36,132,120,159,163,161,156,162,167],45),([0,108,144,165,166,158],39),([0,132,157,167],46),([60,24,36,0,132,120,12,156,161,162,166],47),([0,96,132,165,167,157],39),([0,96,132,165,167,157],39),([24,36,60,96,161,157,165,163,164,162],48),([36,24,96,60,161,156,163,165,162,164],48),([0,24,120,161,166,156],39),([36,24,60,0,12,132,48,120,157,161,156,163,162,166],49),([36,24,60,0,12,48,132,120,157,161,156,163,162,167],50),([96,108,0,72,132,48,144,165,157,158,163,162,166],51),([0,108,144,165,166,158],39),([36,24,60,48,132,12,120,161,156,163,162,166],52),([96,108,72,0,132,48,144,165,157,158,163,162,167],53),([0,24,120,161,167,156],39),([0,72,120,108,60,167,158,163,156],40),([108,36,96,0,144,12,84,132,159,161,160,165,157,166],41),([60,36,24,0,48,132,120,12,163,157,162,156,161,167],42),([0,36,132,161,166,157],39),([0,72,144,163,166,158],39),([96,72,108,0,48,132,84,144,163,162,165,158,166,167],44),([0,96,36,24,120,132,159,165,161,157,164,167],45),([0,72,144,163,166,158],39),([0,120,156,167],46),([96,36,24,0,120,132,12,157,161,164,166],47),([24,36,96,0,12,120,84,132,156,161,157,165,164,166],49),([24,36,96,0,12,84,120,132,156,161,157,165,164,167],50),([60,72,0,108,120,84,144,163,156,158,165,164,166],51),([0,72,144,163,166,158],39),([24,36,96,84,120,12,132,161,157,165,164,166],52),([60,72,108,0,120,84,144,163,156,158,165,164,167],53),([108,144,0,84,158,165,166],54),([0,24,120,161,167,156],39),([24,0,120,161,159,156,166],55),([0,60,120,163,167,156],39),([96,132,0,84,157,165,166],54),([0,60,120,163,167,156],39),([60,0,120,163,159,156,166],55),([0,24,120,161,167,156],39),([60,120,0,48,156,163,166],54),([0,96,132,165,167,157],39),([96,0,132,165,159,157,166],55),([0,36,132,161,167,157],39),([144,132,72,36,60,24,0,167,162,160,156],36),([72,60,108,96,24,36,162,165,164,161,160],29),([0,48,132,60,120,159,162,166,156],56),([60,0,132,120,159,162,156,166],57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table2 : scan (fits profiles [] 9) (kidsL 9 node2) markers2 = true := by decide +kernel
theorem exclude2 (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 10 node2.toFinset :=
  useTable (by decide +kernel) (by decide +kernel) table2 h (by simp)
def markers3 : List Marker := [([0,24,12,36,84,96,120,132,108,144,156,157,160,165,164,167,166],58),([0,24,12,36,120,84,96,132,159,156,161,157,165,164,167,166],59),([0,60,48,72,120,84,108,144,159,156,163,158,165,164,167,166],59),([0,24,12,36,120,84,96,132,161,157,165,164,167,166],60),([0,60,48,72,120,84,108,144,163,158,165,164,167,166],60),([0,24,12,36,120,84,96,132,161,157,165,164,167,166],60),([0,12,24,84,108,144,120,161,158,160,156,165,167,166,164],61),([0,120,84,108,144,159,158,164,167,166],62),([0,120,108,84,144,158,164,167,166],63),([0,24,12,36,120,84,96,132,161,157,165,164,167,166],60),([0,24,12,36,120,84,96,132,159,156,161,157,165,164,167,166],59),([0,60,48,72,120,84,108,144,156,163,158,165,164,167,166],64),([0,24,12,36,120,84,96,132,156,161,157,165,164,167,166],64),([0,24,36,120,96,132,84,159,156,157,161,164,167,166],65),([0,36,12,96,108,84,144,157,161,160,165,167,166],66),([0,60,48,72,120,84,108,144,156,163,158,165,164,167,166],64),([60,72,96,108,24,36,144,162,164,161,160,167],67),([0,60,48,72,120,84,108,144,156,163,158,165,164,167,166],64),([108,84,120,12,24,165,167,166,164,161,160],68),([12,24,108,84,120,160,165,167,166,164],69),([0,60,48,72,84,108,120,144,96,132,156,158,162,165,164,167,166],58),([0,60,48,72,120,84,108,144,159,156,163,158,165,164,167,166],59),([0,24,12,36,120,84,96,132,159,156,161,157,165,164,167,166],59),([0,60,48,72,120,84,108,144,163,158,165,164,167,166],60),([0,48,60,84,96,132,120,163,157,162,156,165,167,166,164],61),([0,120,84,96,132,159,157,164,167,166],62),([0,120,96,84,132,157,164,167,166],63),([0,60,48,72,120,84,108,144,163,158,165,164,167,166],60),([0,60,48,72,120,84,108,144,159,156,163,158,165,164,167,166],59),([0,60,72,120,108,144,84,159,156,158,163,164,167,166],65),([0,72,48,108,96,84,132,158,163,162,165,167,166],66),([0,24,12,36,120,84,96,132,156,161,157,165,164,167,166],64),([24,36,108,96,60,72,132,160,164,163,162,167],67),([0,24,12,36,120,84,96,132,156,161,157,165,164,167,166],64),([96,84,120,48,60,165,167,166,164,163,162],68),([48,60,96,84,120,162,165,167,166,164],69),([84,120,164,166],46),([84,120,164,166],70),([0,60,108,72,159,166,164,163,158],71),([0,36,24,96,120,132,159,161,157,165,164,166],72),([0,12,36,120,84,24,96,132,161,157,165,156,167,166],73),([0,36,24,96,120,159,161,157,167,166,164],74),([24,36,96,0,12,84,120,132,156,161,157,165,164,167],50),([60,72,108,0,48,120,144,84,163,158,164,167,166],75),([24,36,84,120,12,96,132,156,161,157,165,164,167,166],76),([108,84,120,165,164,167,166],77),([12,24,36,84,120,96,132,161,159,157,165,164,167,166],78),([96,84,120,165,164,167,166],77),([48,60,72,84,120,108,144,163,159,158,165,164,167,166],78),([60,120,48,72,84,108,144,164,163,158,165,167,166],79),([0,84,60,72,120,108,144,166,159,163,156,158,164,167],80),([120,132,0,24,36,84,96,167,166,161,157,165,164],32),([24,60,36,96,72,108,164,157,162,158,160],29),([120,96,132,84,0,24,36,12,165,164,167,166,157,161],81)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table3 : scan (fits profiles [] 9) (kidsL 9 node3) markers3 = true := by decide +kernel
theorem exclude3 (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 10 node3.toFinset :=
  useTable (by decide +kernel) (by decide +kernel) table3 h (by simp)
def markers4 : List Marker := [([0,96,120,132,159,156,157,167,166],82),([0,24,96,36,120,144,132,156,158,157,166],83),([0,132,84,96,120,159,157,167,166,156],84),([0,132,84,96,120,159,157,167,166,165],84),([0,96,132,120,159,157,164,167,166],82),([0,132,84,96,120,159,157,167,166,156],84),([0,144,84,108,120,159,158,167,166,156],84),([0,132,84,96,120,159,157,167,166,156],84),([0,144,84,108,120,158,167,166,156],85),([0,96,132,120,159,157,164,167,166],82),([0,132,84,96,120,157,167,166,164],85),([0,12,36,132,144,108,84,96,24,120,159,157,161,167,166,158,160,164,165],86),([120,0,144,84,108,159,167,156,158,166],87),([120,0,144,108,84,167,165,158,166],88),([120,0,144,84,108,167,156,158,166],89),([0,132,84,96,120,157,167,166,165],85),([0,132,84,96,120,159,157,167,166,165],84),([0,132,84,96,120,157,167,166,156],85),([0,108,144,120,159,158,164,167,166],82),([0,132,84,96,120,159,157,167,166,165],84),([0,144,84,108,120,159,158,167,166,165],84),([0,96,132,120,159,157,164,167,166],82),([0,96,132,120,159,157,165,167,166],82),([0,72,132,144,159,163,162,158,167,166],0),([0,132,84,96,120,157,167,166,164],85),([132,120,96,0,36,24,84,159,167,157,156,161,166],90),([132,120,96,0,12,36,24,167,157,156,164,165,166,161],91),([0,108,84,144,12,120,24,159,158,164,165,167,161,160,166],92),([0,108,84,96,12,36,144,132,24,120,158,157,164,161,160,167,166],58),([0,132,84,96,120,159,157,167,166,165],84),([0,108,120,144,159,156,158,167,166],82),([0,60,108,72,120,132,144,156,157,158,166],83),([0,144,84,108,120,159,158,167,166,156],84),([0,144,84,108,120,159,158,167,166,165],84),([0,108,144,120,159,158,164,167,166],82),([0,144,84,108,120,158,167,166,164],85),([0,48,72,144,132,96,84,108,60,120,159,158,163,167,166,157,162,164,165],86),([120,0,132,84,96,159,167,156,157,166],87),([120,0,132,96,84,167,165,157,166],88),([120,0,132,84,96,167,156,157,166],89),([0,144,84,108,120,158,167,166,165],85),([0,144,84,108,120,159,158,167,166,165],84),([0,108,144,120,159,158,165,167,166],82),([0,36,144,132,159,161,160,157,167,166],0),([0,144,84,108,120,158,167,166,164],85),([144,120,108,0,72,60,84,159,167,158,156,163,166],90),([144,120,108,0,48,72,60,167,158,156,164,165,166,163],91),([0,96,84,132,48,120,60,159,157,164,165,167,163,162,166],92),([0,96,84,108,48,72,132,144,60,120,157,158,164,163,162,167,166],58),([0,144,84,108,120,159,158,167,166,165],84),([0,108,144,120,159,158,156,167,166],82),([132,84,96,120,159,157,167,164,166],93),([132,0,96,84,120,157,167,166,164],94),([0,132,84,96,12,36,24,166,157,156,161],95),([0,12,36,132,120,84,24,96,161,157,167,166,156],96),([0,132,84,96,120,157,167,166,164],97),([0,72,120,108,60,167,158,163,156],40),([108,0,120,144,156,158,167,166],98),([144,108,0,84,120,158,159,167,166,164],99),([0,96,132,120,159,157,164,167,166],82),([12,36,24,0,132,120,84,96,161,159,167,166,157,164,165],100),([0,108,144,120,159,158,165,167,166],82),([132,96,0,84,120,157,159,167,166,164],99),([0,108,144,120,159,158,164,167,166],82),([48,72,60,0,144,120,84,108,163,159,167,166,158,164,165],100),([0,96,132,120,159,157,165,167,166],82),([96,120,0,132,156,159,157,167,166],101),([0,144,132,12,36,157,167,166,161,160],3),([0,96,120,132,166,159,156,157,167],102),([0,96,120,132,166,159,156,157,167],103),([132,120,0,96,84,167,166,159,157,156],104),([144,132,120,36,108,96,167,160,157,156],24)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table4 : scan (fits profiles [] 9) (kidsL 9 node4) markers4 = true := by decide +kernel
theorem exclude4 (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 10 node4.toFinset :=
  useTable (by decide +kernel) (by decide +kernel) table4 h (by simp)
def markers5 : List Marker := [([0,36,12,24,48,60,132,120,72,144,157,156,160,163,162,167,166],58),([0,36,12,24,132,48,60,120,159,157,161,156,163,162,167,166],59),([0,96,84,108,132,48,72,144,159,157,165,158,163,162,167,166],59),([0,36,12,24,132,48,60,120,161,156,163,162,167,166],60),([0,12,36,48,72,144,132,161,158,160,157,163,167,166,162],61),([0,36,12,24,132,48,60,120,161,156,163,162,167,166],60),([0,96,84,108,132,48,72,144,165,158,163,162,167,166],60),([0,132,48,72,144,159,158,162,167,166],62),([0,132,72,48,144,158,162,167,166],63),([0,36,12,24,132,48,60,120,161,156,163,162,167,166],60),([0,36,12,24,132,48,60,120,159,157,161,156,163,162,167,166],59),([0,96,84,108,132,48,72,144,157,165,158,163,162,167,166],64),([0,36,12,24,132,48,60,120,157,161,156,163,162,167,166],64),([0,36,24,132,60,120,48,159,157,156,161,162,167,166],65),([0,24,12,60,72,48,144,156,161,160,163,167,166],66),([0,96,84,108,132,48,72,144,157,165,158,163,162,167,166],64),([96,108,60,72,36,24,144,164,162,161,160,167],67),([0,96,84,108,132,48,72,144,157,165,158,163,162,167,166],64),([72,48,132,12,36,163,167,166,162,161,160],68),([12,36,72,48,132,160,163,167,166,162],69),([0,84,96,48,60,120,132,165,156,164,157,163,167,166,162],61),([0,96,84,108,132,48,72,144,165,158,163,162,167,166],60),([48,132,162,166],46),([48,132,162,166],70),([0,96,72,108,159,166,162,165,158],71),([0,24,36,60,132,120,159,161,156,163,162,166],72),([0,12,24,132,48,36,60,120,161,156,163,157,167,166],73),([0,96,84,108,48,72,132,144,60,120,157,158,164,163,162,167,166],58),([0,96,84,108,132,48,72,144,159,157,165,158,163,162,167,166],59),([0,36,12,24,132,48,60,120,159,157,161,156,163,162,167,166],59),([0,132,48,60,120,159,156,162,167,166],62),([0,132,60,48,120,156,162,167,166],63),([0,96,84,108,132,48,72,144,165,158,163,162,167,166],60),([0,96,84,108,132,48,72,144,159,157,165,158,163,162,167,166],59),([0,96,108,132,72,144,48,159,157,158,165,162,167,166],65),([0,72,48,108,96,84,132,158,163,162,165,167,166],66),([0,36,12,24,132,48,60,120,157,161,156,163,162,167,166],64),([24,36,108,96,60,72,132,160,164,163,162,167],67),([0,36,12,24,132,48,60,120,157,161,156,163,162,167,166],64),([60,48,132,84,96,163,167,166,162,165,164],68),([84,96,60,48,132,164,163,167,166,162],69),([0,24,36,60,132,159,161,156,167,166,162],74),([36,24,60,0,12,48,132,120,157,161,156,163,162,167],50),([96,108,72,0,84,132,144,48,165,158,162,167,166],75),([36,24,48,132,12,60,120,157,161,156,163,162,167,166],76),([72,48,132,163,162,167,166],77),([12,36,24,48,132,60,120,161,159,156,163,162,167,166],78),([96,132,84,108,48,72,144,162,165,158,163,167,166],79),([60,48,132,163,162,167,166],77),([84,96,108,48,132,72,144,165,159,158,163,162,167,166],78),([0,48,96,108,132,72,144,166,159,165,157,158,162,167],80),([132,120,0,36,24,48,60,167,166,161,156,163,162],32),([36,96,24,60,108,72,162,156,164,158,160],29),([132,60,120,48,0,36,24,12,163,162,167,166,156,161],81)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table5 : scan (fits profiles [] 9) (kidsL 9 node5) markers5 = true := by decide +kernel
theorem exclude5 (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 10 node5.toFinset :=
  useTable (by decide +kernel) (by decide +kernel) table5 h (by simp)
def markers6 : List Marker := [([0,60,132,120,159,157,156,167,166],82),([0,36,60,24,132,144,120,157,158,156,166],83),([0,120,48,60,132,159,156,167,166,157],84),([0,120,48,60,132,159,156,167,166,163],84),([0,60,120,132,159,156,162,167,166],82),([0,120,48,60,132,156,167,166,162],85),([0,12,24,120,144,72,48,60,36,132,159,156,161,167,166,158,160,162,163],86),([0,120,48,60,132,159,156,167,166,157],84),([0,144,48,72,132,159,158,167,166,157],84),([0,120,48,60,132,159,156,167,166,157],84),([0,144,48,72,132,158,167,166,157],85),([0,60,120,132,159,156,162,167,166],82),([132,0,144,48,72,159,167,157,158,166],87),([132,0,144,72,48,167,163,158,166],88),([132,0,144,48,72,167,157,158,166],89),([0,120,48,60,132,156,167,166,163],85),([0,120,48,60,132,159,156,167,166,163],84),([0,60,120,132,159,156,163,167,166],82),([0,108,120,144,159,165,164,158,167,166],0),([0,120,48,60,132,156,167,166,157],85),([0,72,144,132,159,158,162,167,166],82),([0,120,48,60,132,159,156,167,166,163],84),([0,144,48,72,132,159,158,167,166,163],84),([0,60,120,132,159,156,162,167,166],82),([0,120,48,60,132,156,167,166,162],85),([120,132,60,0,24,36,48,159,167,156,157,161,166],90),([120,132,60,0,12,24,36,167,156,157,162,163,166,161],91),([0,72,48,144,12,132,36,159,158,162,163,167,161,160,166],92),([0,72,48,60,12,24,144,120,36,132,158,156,162,161,160,167,166],58),([0,120,48,60,132,159,156,167,166,163],84),([0,144,48,72,132,158,167,166,162],85),([0,84,108,144,120,60,48,72,96,132,159,158,165,167,166,156,164,162,163],86),([0,72,144,132,159,158,163,167,166],82),([0,24,144,120,159,161,160,156,167,166],0),([0,72,144,132,159,158,157,167,166],82),([120,48,60,132,159,156,167,162,166],93),([120,0,60,48,132,156,167,166,162],94),([0,120,48,60,12,24,36,166,156,157,161],95),([0,12,24,120,132,48,36,60,161,156,167,166,157],96),([0,72,132,144,159,157,158,167,166],82),([0,60,108,72,120,132,144,156,157,158,166],83),([0,144,48,72,132,159,158,167,166,157],84),([0,144,48,72,132,159,158,167,166,163],84),([0,72,144,132,159,158,162,167,166],82),([132,0,120,48,60,159,167,157,156,166],87),([132,0,120,60,48,167,163,156,166],88),([132,0,120,48,60,167,157,156,166],89),([0,144,48,72,132,158,167,166,163],85),([0,144,48,72,132,159,158,167,166,163],84),([0,144,48,72,132,158,167,166,162],85),([144,132,72,0,108,96,48,159,167,158,157,165,166],90),([144,132,72,0,84,108,96,167,158,157,162,163,166,165],91),([0,60,48,120,84,132,96,159,156,162,163,167,165,164,166],92),([0,60,48,72,84,108,120,144,96,132,156,158,162,165,164,167,166],58),([0,144,48,72,132,159,158,167,166,163],84),([0,120,48,60,132,156,167,166,162],97),([0,108,132,72,96,167,158,165,157],40),([72,0,132,144,157,158,167,166],98),([144,72,0,48,132,158,159,167,166,162],99),([0,60,120,132,159,156,162,167,166],82),([12,24,36,0,120,132,48,60,161,159,167,166,156,162,163],100),([0,72,144,132,159,158,163,167,166],82),([60,132,0,120,157,159,156,167,166],101),([0,144,120,12,24,156,167,166,161,160],3),([120,60,0,48,132,156,159,167,166,162],99),([0,72,144,132,159,158,162,167,166],82),([84,108,96,0,144,132,48,72,165,159,167,166,158,162,163],100),([0,60,120,132,159,156,163,167,166],82),([0,60,132,120,166,159,157,156,167],102),([0,60,132,120,166,159,157,156,167],103),([120,132,0,60,48,167,166,159,156,157],104),([144,120,132,24,72,60,167,160,156,157],24)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table6 : scan (fits profiles [] 9) (kidsL 9 node6) markers6 = true := by decide +kernel
theorem exclude6 (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 10 node6.toFinset :=
  useTable (by decide +kernel) (by decide +kernel) table6 h (by simp)
def markers7 : List Marker := [([0,48,72,12,36,132,144,163,157,162,158,161,167,166,160],61),([0,72,48,60,144,12,24,120,163,156,161,160,167,166],60),([0,84,108,12,24,120,144,165,156,164,158,161,167,166,160],61),([0,108,84,96,144,12,36,132,165,157,161,160,167,166],60),([12,144,160,166],46),([12,144,160,166],70),([0,108,36,96,159,166,160,165,157],71),([0,60,72,24,144,120,159,163,156,161,160,166],72),([0,48,60,144,12,72,24,120,163,156,161,158,167,166],73),([0,72,48,60,12,24,144,120,36,132,158,156,162,161,160,167,166],58),([0,72,48,60,144,12,24,120,159,158,163,156,161,160,167,166],59),([0,108,84,96,144,12,36,132,159,158,165,157,161,160,167,166],59),([0,72,48,60,144,12,24,120,163,156,161,160,167,166],60),([0,108,84,96,144,12,36,132,165,157,161,160,167,166],60),([0,144,12,36,132,159,157,160,167,166],62),([0,144,36,12,132,157,160,167,166],63),([0,72,48,60,144,12,24,120,163,156,161,160,167,166],60),([0,72,48,60,144,12,24,120,159,158,163,156,161,160,167,166],59),([0,108,84,96,144,12,36,132,158,165,157,161,160,167,166],64),([0,72,48,60,144,12,24,120,158,163,156,161,160,167,166],64),([0,72,60,144,24,120,12,159,158,156,163,160,167,166],65),([0,24,12,60,72,48,144,156,161,160,163,167,166],66),([0,108,84,96,144,12,36,132,158,165,157,161,160,167,166],64),([96,108,60,72,36,24,144,164,162,161,160,167],67),([0,108,84,96,144,12,36,132,158,165,157,161,160,167,166],64),([36,12,144,48,72,161,167,166,160,163,162],68),([48,72,36,12,144,162,161,167,166,160],69),([0,108,84,96,12,36,144,132,24,120,158,157,164,161,160,167,166],58),([0,108,84,96,144,12,36,132,159,158,165,157,161,160,167,166],59),([0,72,48,60,144,12,24,120,159,158,163,156,161,160,167,166],59),([0,144,12,24,120,159,156,160,167,166],62),([0,144,24,12,120,156,160,167,166],63),([0,108,84,96,144,12,36,132,165,157,161,160,167,166],60),([0,108,84,96,144,12,36,132,159,158,165,157,161,160,167,166],59),([0,108,96,144,36,132,12,159,158,157,165,160,167,166],65),([0,36,12,96,108,84,144,157,161,160,165,167,166],66),([0,72,48,60,144,12,24,120,158,163,156,161,160,167,166],64),([60,72,96,108,24,36,144,162,164,161,160,167],67),([0,72,48,60,144,12,24,120,158,163,156,161,160,167,166],64),([24,12,144,84,108,161,167,166,160,165,164],68),([84,108,24,12,144,164,161,167,166,160],69),([0,60,72,24,144,159,163,156,167,166,160],74),([72,60,24,0,48,12,144,120,158,163,156,161,160,167],50),([108,96,36,0,84,144,132,12,165,157,160,167,166],75),([72,60,12,144,48,24,120,158,163,156,161,160,167,166],76),([108,144,84,96,12,36,132,160,165,157,161,167,166],79),([36,12,144,161,160,167,166],77),([48,72,60,12,144,24,120,163,159,156,161,160,167,166],78),([24,12,144,161,160,167,166],77),([84,108,96,12,144,36,132,165,159,157,161,160,167,166],78),([0,12,108,96,144,36,132,166,159,165,158,157,160,167],80),([144,120,0,72,60,12,24,167,166,163,156,161,160],32),([72,108,60,24,96,36,160,156,164,157,162],29),([144,24,120,12,0,72,60,48,161,160,167,166,156,163],81)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table7 : scan (fits profiles [] 9) (kidsL 9 node7) markers7 = true := by decide +kernel
theorem exclude7 (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 10 node7.toFinset :=
  useTable (by decide +kernel) (by decide +kernel) table7 h (by simp)
def markers8 : List Marker := [([0,120,12,24,144,156,167,166,160],85),([0,48,60,120,132,36,12,24,72,144,159,156,163,167,166,157,162,160,161],86),([0,24,120,144,159,156,161,167,166],82),([0,96,120,132,159,165,164,157,167,166],0),([0,132,12,36,144,157,167,166,160],85),([0,84,96,132,120,24,12,36,108,144,159,157,165,167,166,156,164,160,161],86),([0,36,132,144,159,157,161,167,166],82),([0,60,132,120,159,163,162,156,167,166],0),([0,36,132,144,159,157,158,167,166],82),([120,12,24,144,159,156,167,160,166],93),([120,0,24,12,144,156,167,166,160],94),([0,120,12,24,48,60,72,166,156,158,163],95),([0,48,60,120,144,12,72,24,163,156,167,166,158],96),([0,24,144,120,159,158,156,167,166],82),([0,36,60,24,132,144,120,157,158,156,166],83),([0,120,12,24,144,159,156,167,166,158],84),([0,120,12,24,144,159,156,167,166,161],84),([0,24,120,144,159,156,160,167,166],82),([0,120,12,24,144,159,156,167,166,158],84),([0,132,12,36,144,159,157,167,166,158],84),([0,120,12,24,144,159,156,167,166,158],84),([0,132,12,36,144,157,167,166,158],85),([0,24,120,144,159,156,160,167,166],82),([144,0,132,12,36,159,167,158,157,166],87),([144,0,132,36,12,167,161,157,166],88),([144,0,132,12,36,167,158,157,166],89),([0,120,12,24,144,156,167,166,161],85),([0,120,12,24,144,159,156,167,166,161],84),([0,120,12,24,144,156,167,166,158],85),([0,36,132,144,159,157,160,167,166],82),([0,120,12,24,144,159,156,167,166,161],84),([0,132,12,36,144,159,157,167,166,161],84),([0,24,120,144,159,156,160,167,166],82),([0,120,12,24,144,156,167,166,160],85),([120,144,24,0,60,72,12,159,167,156,158,163,166],90),([120,144,24,0,48,60,72,167,156,158,160,161,166,163],91),([0,36,12,132,48,144,72,159,157,160,161,167,163,162,166],92),([0,36,12,24,48,60,132,120,72,144,157,156,160,163,162,167,166],58),([0,120,12,24,144,159,156,167,166,161],84),([0,36,144,132,159,158,157,167,166],82),([0,24,96,36,120,144,132,156,158,157,166],83),([0,132,12,36,144,159,157,167,166,158],84),([0,132,12,36,144,159,157,167,166,161],84),([0,36,132,144,159,157,160,167,166],82),([144,0,120,12,24,159,167,158,156,166],87),([144,0,120,24,12,167,161,156,166],88),([144,0,120,12,24,167,158,156,166],89),([0,132,12,36,144,157,167,166,161],85),([0,132,12,36,144,159,157,167,166,161],84),([0,132,12,36,144,157,167,166,160],85),([132,144,36,0,96,108,12,159,167,157,158,165,166],90),([132,144,36,0,84,96,108,167,157,158,160,161,166,165],91),([0,24,12,120,84,144,108,159,156,160,161,167,165,164,166],92),([0,24,12,36,84,96,120,132,108,144,156,157,160,165,164,167,166],58),([0,132,12,36,144,159,157,167,166,161],84),([0,120,12,24,144,156,167,166,160],97),([0,96,144,36,108,167,157,165,158],40),([36,0,144,132,158,157,167,166],98),([24,144,0,120,158,159,156,167,166],101),([0,132,120,48,60,156,167,166,163,162],3),([132,36,0,12,144,157,159,167,166,160],99),([0,24,120,144,159,156,160,167,166],82),([48,60,72,0,120,144,12,24,163,159,167,166,156,160,161],100),([0,36,132,144,159,157,161,167,166],82),([120,24,0,12,144,156,159,167,166,160],99),([0,36,132,144,159,157,160,167,166],82),([84,96,108,0,132,144,12,36,165,159,167,166,157,160,161],100),([0,24,120,144,159,156,161,167,166],82),([0,24,144,120,166,159,158,156,167],102),([0,24,144,120,166,159,158,156,167],103),([120,144,0,24,12,167,166,159,156,158],104),([132,120,144,60,36,24,167,162,156,158],24)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table8 : scan (fits profiles [] 9) (kidsL 9 node8) markers8 = true := by decide +kernel
theorem exclude8 (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 10 node8.toFinset :=
  useTable (by decide +kernel) (by decide +kernel) table8 h (by simp)
def markers0 : List Marker := [([0,60,132,120,159,163,162,156,167,166],0),([],7),([0,96,120,132,12,24,36,144,165,164,157,166,161,158],1),([0,60,132,120,72,24,144,157,163,162,156,167,166,158,161],2),([0,132,120,48,60,156,167,166,163,162],3),([0,12,48,36,132,72,144,159,161,163,167,166,157,162,158,160],4),([0,48,12,72,144,36,132,159,163,161,167,166,158,160,157,162],4),([0,48,60,12,24,120,72,36,144,132,156,163,161,167,166,158,157,162,160],5),([0,120,144,84,108,158,167,166,165,164],3),([0,120,132,84,96,159,157,167,166,165,164],6),([0,12,84,24,120,108,144,159,161,165,167,166,156,164,158,160],4),([0,84,12,108,144,24,120,159,165,161,167,166,158,160,156,164],4),([0,84,96,12,36,132,108,24,144,120,157,165,161,167,166,158,156,164,160],5),([0,132,144,48,72,158,167,166,163,162],3),([0,132,120,48,60,159,156,167,166,163,162],6),([24,120,0,12,144,159,156,161,167,158,160,166],7),([120,24,0,144,12,159,156,167,161,158,166,160],8),([120,24,0,144,12,156,167,161,158,166,160],9),([0,132,120,48,60,156,167,166,163,162],3),([0,96,60,108,72,132,120,144,163,162,156,164,158,166],10),([0,120,132,84,96,157,167,166,165,164],3),([0,120,144,84,108,159,158,167,166,165,164],6),([144,132,0,72,36,48,12,159,167,158,157,166,163,162,161,160],11),([132,144,0,36,72,12,48,159,167,157,158,166,161,160,163,162],11),([0,96,120,132,159,165,164,157,167,166],0),([0,132,120,48,60,156,167,166,163,162],3),([0,132,144,48,72,159,158,167,166,163,162],6),([144,120,0,108,24,84,12,159,167,158,156,166,165,164,161,160],11),([120,144,0,24,108,12,84,159,167,156,158,166,161,160,165,164],11),([0,60,132,120,159,163,162,156,167,166],0),([0,60,132,120,159,163,162,156,167,166],0),([60,144,132,120,12,36,24,162,156,167,161,160,166],12),([144,120,0,24,12,158,156,167,166,161,160],13),([0,144,120,12,24,159,158,156,167,166,161,160],14),([],6),([0,96,72,108,120,132,144,164,157,162,158,167,166],15),([0,24,144,120,159,161,160,156,167,166],0),([],5),([0,108,120,144,48,60,72,132,165,164,158,166,163,157],1),([0,24,144,120,36,60,132,158,161,160,156,167,166,157,163],2),([0,144,120,12,24,156,167,166,161,160],3),([0,48,84,60,120,96,132,159,163,165,167,166,156,164,157,162],4),([0,84,48,96,132,60,120,159,165,163,167,166,157,162,156,164],4),([0,84,108,48,72,144,96,60,132,120,158,165,163,167,166,157,156,164,162],5),([0,144,132,12,36,157,167,166,161,160],3),([0,144,120,12,24,159,156,167,166,161,160],6),([60,120,0,48,132,159,156,163,167,157,162,166],7),([120,60,0,132,48,159,156,167,163,157,166,162],8),([120,60,0,132,48,156,167,163,157,166,162],9),([0,144,120,12,24,156,167,166,161,160],3),([0,108,24,96,36,144,120,132,161,160,156,164,157,166],10),([0,144,120,12,24,156,167,166,161,160],3),([0,144,132,12,36,159,157,167,166,161,160],6),([132,120,0,96,60,84,48,159,167,157,156,166,165,164,163,162],11),([120,132,0,60,96,48,84,159,167,156,157,166,163,162,165,164],11),([0,24,144,120,159,161,160,156,167,166],0),([0,24,144,120,159,161,160,156,167,166],0),([24,132,144,120,48,72,60,160,156,167,163,162,166],12),([132,120,0,60,48,157,156,167,166,163,162],13),([0,132,120,48,60,159,157,156,167,166,163,162],14),([],4),([0,108,36,96,120,144,132,164,158,160,157,167,166],15),([0,36,144,132,159,161,160,157,167,166],0),([],3),([0,72,132,144,84,96,108,120,163,162,158,166,165,156],1),([0,36,144,132,24,96,120,158,161,160,157,167,166,156,165],2),([0,144,132,12,36,157,167,166,161,160],3),([96,132,0,84,120,159,157,165,167,156,164,166],7),([132,96,0,120,84,159,157,167,165,156,166,164],8),([132,96,0,120,84,157,167,165,156,166,164],9),([0,144,132,12,36,157,167,166,161,160],3),([0,72,36,60,24,144,132,120,161,160,157,162,156,166],10),([0,36,144,132,159,161,160,157,167,166],0),([36,120,144,132,84,108,96,160,157,167,165,164,166],12),([120,132,0,96,84,156,157,167,166,165,164],13),([0,120,132,84,96,159,156,157,167,166,165,164],14),([],2),([0,72,24,60,132,144,120,162,158,160,156,167,166],15),([24,60,36,96,72,108,120,132,144,164,162,160,167],16),([],1),([36,72,24,60,0,132,144,120,162,160,156,167,166],17),([144,108,0,120,84,158,159,167,166,165,164],18),([0,132,120,48,60,156,167,166,163,162],3),([24,0,144,120,161,160,159,156,167,166],19),([0,132,144,48,72,158,167,166,163,162],3),([132,96,0,120,84,157,159,167,166,165,164],18),([0,144,120,12,24,156,167,166,161,160],3),([60,0,132,120,163,162,159,156,167,166],19),([0,144,132,12,36,157,167,166,161,160],3),([120,60,0,132,48,156,159,167,166,163,162],18),([0,144,132,12,36,157,167,166,161,160],3),([96,0,120,132,165,164,159,157,167,166],19),([0,144,120,12,24,156,167,166,161,160],3),([0,60,132,120,108,72,144,166,159,165,164,162,158],20),([0,60,132,120,166,159,163,162,156,167],21),([132,144,120,0,36,72,24,60,166,160,163,162,156],22),([],0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table0 : scan (fits profiles unfinished 10) (kidsL 10 node0) markers0 = true := by decide +kernel
theorem center (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 11 (stock 510) := by
  have e : stock 510 = node0.toFinset := by decide +kernel
  rw [e]
  apply useTable (by decide +kernel) (by decide +kernel) table0 h
  intro b hb
  simp only [unfinished,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude1 h
  · exact exclude2 h
  · exact exclude3 h
  · exact exclude4 h
  · exact exclude5 h
  · exact exclude6 h
  · exact exclude7 h
  · exact exclude8 h
end Center805
namespace Center805
open Cut805 Board805 Sharp805 SharpRules805
private theorem fbin (xs : List Nat) (T : Nat) (a b z : Nat) (hz : z ∈ bin T a b) (ok : proper (top xs) (sample xs z) = true) :
      (proper (top xs) (sample xs a) = true ∧ sample xs z = sample xs a) ∨
      (proper (top xs) (sample xs b) = true ∧ sample xs z = sample xs b) ∨
      (proper (top xs) (sample xs a) = true ∧ proper (top xs) (sample xs b) = true ∧ sample xs a ≠ sample xs b ∧
        sample xs z ∈ bin (top xs) (sample xs a) (sample xs b)) := by
  have op : sample xs z = sample xs a &&& sample xs b ∨ sample xs z = sample xs a ||| sample xs b := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with rfl | h
    · exact Or.inl (sample_land ..)
    · obtain rfl := Finset.mem_singleton.mp h
      exact Or.inr (sample_lor ..)
  have goodz := (proper_iff _ _).mp ok
  by_cases ea : proper (top xs) (sample xs a) = true
  · by_cases eb : proper (top xs) (sample xs b) = true
    · by_cases eq : sample xs a = sample xs b
      · left; refine ⟨ea, ?_⟩
        rcases op with h | h <;> simpa [eq] using h
      · right; right; refine ⟨ea, eb, eq, Finset.mem_filter.mpr ⟨?_, goodz⟩⟩
        simpa using op
    · left; refine ⟨ea, ?_⟩
      rcases improper (Bool.eq_false_iff.mpr eb) with h | h <;>
        rcases op with j | j <;> simp [h, sample_and_top, sample_or_top] at j <;> tauto
  · right; left
    suffices j : sample xs z = sample xs b from ⟨j ▸ ok, j⟩
    rcases improper (Bool.eq_false_iff.mpr ea) with j | j
    · rcases op with op | op
      · rw [j, Nat.zero_and] at op
        exact False.elim (goodz.1 op)
      · simpa [j] using op
    · rcases op with op | op
      · rw [op, j, Nat.and_comm, sample_and_top]
      · rw [j, Nat.or_comm, sample_or_top] at op
        exact False.elim (goodz.2 op)

private theorem funary (xs : List Nat) (T : Nat) (hv : sample xs T = top xs) (a z : Nat) (hz : z ∈ un T a) (ok : proper (top xs) (sample xs z) = true) :
    proper (top xs) (sample xs a) = true ∧ sample xs z ∈ un (top xs) (sample xs a) := by
  have zg : z = T ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
  have eq : sample xs z = (top xs) ^^^ sample xs a := by rw [zg, sample_xor, hv]
  refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr eq, (proper_iff _ _).mp ok⟩⟩
  by_contra h
  have gz := (proper_iff _ _).mp ok
  rcases improper (Bool.eq_false_iff.mpr h) with j | j <;> simp [j] at eq <;> tauto



def mapOK (r : Profile) (pos neg : Nat) (src : List Nat) : Bool :=
  let xs := Pair805.pad pos neg
  sample xs r.1 == top xs && top xs == M2 && sample xs r.2.1 == M60 &&
  proper (top xs) (sample xs r.2.1) &&
  decide (bank (sample xs) (proper (top xs)) (base r) = src.toFinset) &&
  decide ((flats (sample xs) (proper (top xs)) (base r)).card = 0) &&
  r.2.2.2.all (fun w => src.contains (sample xs w))

theorem fromCheck {r : Profile} {pos neg : Nat} {src : List Nat}
    (mapping : mapOK r pos neg src = true) (proof : check (limit r) src = true) :
    ¬ feasible r := by
  let xs := Pair805.pad pos neg
  simp only [mapOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at mapping
  obtain ⟨⟨⟨⟨⟨⟨hv,ht⟩,hg⟩,hp⟩,hb⟩,hf⟩,ha⟩ := mapping
  simp only [check,Compact805.forceList_eq,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at proof
  obtain ⟨⟨nd,fail⟩,small⟩ := proof
  intro h
  rcases h with big | ⟨n,c,hbld⟩
  · obtain ⟨n,cost,b,tight⟩ := budget_project (sample xs) (proper (top xs)) hp
        (fbin xs r.1) (funary xs r.1 hv) big
    change (flats (sample xs) (proper (top xs)) (base r)).card = 0 at hf
    rw [hf,Nat.add_zero] at cost tight
    change bank (sample xs) (proper (top xs)) (base r) = src.toFinset at hb
    change sample xs r.2.1 = M60 at hg
    change top xs = M2 at ht
    rw [hb,hg,ht] at b tight
    change build bopP uopP M60 n src.toFinset at b
    change n = limit r → live bopP uopP M60 n src.toFinset at tight
    by_cases e : n = limit r
    · subst n
      exact Bool.noConfusion (fail.symm.trans (nopt_complete _ _ nd (tight rfl)))
    · exact smaller nd small (build_mono b (by omega))
  · apply Pair805.liftNo hv ht hg hp _ nd small
    · exact build_mono hbld (by omega)
    · intro w hw
      exact List.contains_iff_mem.mp (List.all_eq_true.mp ha w hw)
end Center805
namespace Center805
open SharpRules805
def bankl30 : List Nat := [(periodic 8 4 0xf 0x4),(periodic 8 4 0xf0 0x8),(periodic 8 4 0xf 0x9),(periodic 8 4 0xf0 0xe)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl30 : ¬ feasible (profiles[30]!) :=
  fromCheck (pos := 2) (neg := 4) (src := bankl30) (by decide +kernel) (by decide +kernel)
def bankl35 : List Nat := [(periodic 1 4 0x0 0x2),(periodic 8 4 0xf0 0x2),(periodic 8 4 0xf 0x8),(periodic 8 4 0xf0 0xc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl35 : ¬ feasible (profiles[35]!) :=
  fromCheck (pos := 2) (neg := 4) (src := bankl35) (by decide +kernel) (by decide +kernel)
def bankl46 : List Nat := [(periodic 4 2 0xc 0x1),packed35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl46 : ¬ feasible (profiles[46]!) :=
  fromCheck (pos := 2) (neg := 2) (src := bankl46) (by decide +kernel) (by decide +kernel)
def bankl68 : List Nat := [packed36,(periodic 30 6 0x3f000 0x6),packed14,(periodic 30 6 0x3f 0x20),packed15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl68 : ¬ feasible (profiles[68]!) :=
  fromCheck (pos := 5) (neg := 6) (src := bankl68) (by decide +kernel) (by decide +kernel)
def bankl69 : List Nat := [(periodic 25 5 0x7c00 0x1),(periodic 25 5 0xf801f 0x8),(periodic 25 5 0x1f00000 0xc),(periodic 25 5 0x1f003e0 0x10),(periodic 25 5 0x1fffc00 0x1e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl69 : ¬ feasible (profiles[69]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bankl69) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl70 : List Nat := [(periodic 4 2 0x3 0x2),packed35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl70 : ¬ feasible (profiles[70]!) :=
  fromCheck (pos := 2) (neg := 2) (src := bankl70) (by decide +kernel) (by decide +kernel)
def bankl23 : List Nat := [(periodic 9 3 0x7 0x1),packed16,packed17,packed18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl23 : ¬ feasible (profiles[23]!) :=
  fromCheck (pos := 3) (neg := 3) (src := bankl23) (by decide +kernel) (by decide +kernel)
def bankl39 : List Nat := [packed16,(periodic 9 3 0x1c0 0x2),packed17,packed18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl39 : ¬ feasible (profiles[39]!) :=
  fromCheck (pos := 3) (neg := 3) (src := bankl39) (by decide +kernel) (by decide +kernel)
def bankl62 : List Nat := [(periodic 25 5 0x1ff8000 0x2),(periodic 25 5 0x3e0 0x4),(periodic 25 5 0x1fffc1f 0x12),(periodic 25 5 0x1f003e0 0x18),(periodic 25 5 0x1ffffe0 0x1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl62 : ¬ feasible (profiles[62]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bankl62) (by decide +kernel) (by decide +kernel)
def bankl78 : List Nat := [(periodic 49 7 0x1fff8001fc000 0x4),(periodic 49 7 0x7f0003f80 0x10),(periodic 49 7 0xfe0007f 0x40),(periodic 49 7 0x1fc07f0000000 0x60),(periodic 49 7 0x1ffffffe00000 0x78),(periodic 49 7 0x1ffffffe00000 0x7e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl78 : ¬ feasible (profiles[78]!) :=
  fromCheck (pos := 7) (neg := 7) (src := bankl78) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl37 : List Nat := [packed16,packed17,packed18,(periodic 9 3 0x1f8 0x6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl37 : ¬ feasible (profiles[37]!) :=
  fromCheck (pos := 3) (neg := 3) (src := bankl37) (by decide +kernel) (by decide +kernel)
def bankl63 : List Nat := [(periodic 20 4 0xf0 0x2),(periodic 20 4 0xf00f 0x8),(periodic 20 4 0xfff0f 0x9),(periodic 20 4 0xf00f0 0xc),(periodic 20 4 0xffff0 0xe)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl63 : ¬ feasible (profiles[63]!) :=
  fromCheck (pos := 5) (neg := 4) (src := bankl63) (by decide +kernel) (by decide +kernel)
def bankl77 : List Nat := [(periodic 12 4 0xf00 0x2),(periodic 12 4 0xf0 0x8),(periodic 12 4 0xf00 0xc),(periodic 12 1 0xff0 0x1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl77 : ¬ feasible (profiles[77]!) :=
  fromCheck (pos := 3) (neg := 4) (src := bankl77) (by decide +kernel) (by decide +kernel)
def bankl38 : List Nat := [(periodic 12 3 0x38 0x1),(periodic 12 3 0x1c0 0x1),(periodic 6 3 0x38 0x2),(periodic 12 3 0xfc0 0x4),(periodic 12 1 0xff8 0x1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl38 : ¬ feasible (profiles[38]!) :=
  fromCheck (pos := 4) (neg := 3) (src := bankl38) (by decide +kernel) (by decide +kernel)
def bankl79 : List Nat := [(periodic 42 6 0xfff03f 0x2),(periodic 42 6 0x3ffc0fc0000 0x4),(periodic 42 6 0x3f03f000 0x20),(periodic 42 6 0x3f000000fc0 0x30),(periodic 42 6 0x3ffff000fc0 0x39),(periodic 42 6 0x3fffffff000 0x3e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl79 : ¬ feasible (profiles[79]!) :=
  fromCheck (pos := 7) (neg := 6) (src := bankl79) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl81 : List Nat := [packed34,(periodic 48 6 0xfc003ffc0000 0x8),(periodic 48 6 0x3f03f 0xc),(periodic 48 6 0x3f00003ffc0 0x10),packed13,(periodic 48 6 0xffffff000000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl81 : ¬ feasible (profiles[81]!) :=
  fromCheck (pos := 8) (neg := 6) (src := bankl81) (by decide +kernel) (by decide +kernel)
def bankl27 : List Nat := [(periodic 9 3 0x7 0x1),packed16,packed17,packed18,(periodic 9 3 0x38 0x5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl27 : ¬ feasible (profiles[27]!) :=
  fromCheck (pos := 3) (neg := 3) (src := bankl27) (by decide +kernel) (by decide +kernel)
def bankl61 : List Nat := [(periodic 56 8 0xffff00 0x5),(periodic 56 8 0xff00ffff 0x40),(periodic 56 8 0xffff0000000000 0x60),(periodic 56 4 0xff000000ff0000 0x8),(periodic 56 8 0xffffff00ff0000 0x8e),(periodic 56 8 0xffffffff000000 0xf0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl61 : ¬ feasible (profiles[61]!) :=
  fromCheck (pos := 7) (neg := 8) (src := bankl61) (by decide +kernel) (by decide +kernel)
def bankl82 : List Nat := [(periodic 20 5 0x7fe0 0x2),(periodic 10 5 0x3e0 0x4),(periodic 20 5 0x1f 0x10),(periodic 20 5 0xffc00 0x18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl82 : ¬ feasible (profiles[82]!) :=
  fromCheck (pos := 4) (neg := 5) (src := bankl82) (by decide +kernel) (by decide +kernel)
def bankl85 : List Nat := [packed37,packed38,(periodic 20 4 0xf00f0 0x6),packed19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl85 : ¬ feasible (profiles[85]!) :=
  fromCheck (pos := 5) (neg := 4) (src := bankl85) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl71 : List Nat := [(periodic 1 5 0x0 0x2),(periodic 20 5 0x1f 0x2),(periodic 20 5 0x3e0 0x4),(periodic 20 5 0x7c00 0x6),packed20,(periodic 20 5 0xffc00 0x10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl71 : ¬ feasible (profiles[71]!) :=
  fromCheck (pos := 4) (neg := 5) (src := bankl71) (by decide +kernel) (by decide +kernel)
def bankl74 : List Nat := [(periodic 30 6 0x3ffc0 0x2),packed36,(periodic 1 6 0x0 0x10),(periodic 30 6 0x3f 0x10),(periodic 30 6 0x3f000000 0x18),(periodic 30 6 0x3f03f000 0x20),packed21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl74 : ¬ feasible (profiles[74]!) :=
  fromCheck (pos := 5) (neg := 6) (src := bankl74) (by decide +kernel) (by decide +kernel)
def bankl32 : List Nat := [(periodic 42 6 0xfc003f000 0x2),(periodic 42 6 0x3ffc0000 0x4),(periodic 42 6 0x3f03f000fc0 0x8),(periodic 42 6 0xfc003f 0x20),(periodic 42 6 0x3ffc0000fff 0x33),(periodic 42 6 0x3fffffff000 0x3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl32 : ¬ feasible (profiles[32]!) :=
  fromCheck (pos := 7) (neg := 6) (src := bankl32) (by decide +kernel) (by decide +kernel)
def bankl80 : List Nat := [(periodic 49 7 0xfffc000 0x4),(periodic 49 7 0x1fff80fe00000 0x10),(periodic 49 7 0x7f01fc000 0x28),(periodic 49 7 0x1fc07f0000000 0x41),(periodic 49 7 0x1fffff0003f80 0x61),(periodic 49 7 0x1ffffffffc000 0x7e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl80 : ¬ feasible (profiles[80]!) :=
  fromCheck (pos := 7) (neg := 7) (src := bankl80) (by decide +kernel) (by decide +kernel)
def bankl28 : List Nat := [(periodic 16 4 0xff 0x1),(periodic 8 4 0xf 0x4),(periodic 16 4 0xf000 0x4),(periodic 16 4 0xf00 0x8),(periodic 8 2 0xf0 0x2),(periodic 16 4 0xff00 0xc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl28 : ¬ feasible (profiles[28]!) :=
  fromCheck (pos := 4) (neg := 4) (src := bankl28) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl59 : List Nat := [(periodic 64 8 0xffffff00 0x4),(periodic 64 8 0xffff0000ff000000 0x8),(periodic 64 4 0xff0000ff00 0x2),(periodic 64 8 0xff0000ff00ff 0x80),(periodic 64 8 0xff0000ff00000000 0xc0),(periodic 64 8 0xffffffff00000000 0xf0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl59 : ¬ feasible (profiles[59]!) :=
  fromCheck (pos := 8) (neg := 8) (src := bankl59) (by decide +kernel) (by decide +kernel)
def bankl60 : List Nat := [(periodic 48 6 0xffffc0 0x1),(periodic 48 6 0xfff000fc0000 0x2),(periodic 48 6 0x3f000fc0 0x8),(periodic 48 6 0xfc003f03f 0x20),(periodic 48 6 0xfc003f000000 0x30),(periodic 48 6 0xffffff000000 0x3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl60 : ¬ feasible (profiles[60]!) :=
  fromCheck (pos := 8) (neg := 6) (src := bankl60) (by decide +kernel) (by decide +kernel)
def bankl64 : List Nat := [(periodic 56 7 0xfffff80 0x2),(periodic 56 7 0xfffc000fe00000 0x4),(periodic 56 7 0x7f0003f80 0x11),(periodic 56 7 0x3f8001fc07f 0x40),(periodic 56 7 0xfe0007f0000000 0x60),(periodic 56 7 0xfffffff0000000 0x78)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl64 : ¬ feasible (profiles[64]!) :=
  fromCheck (pos := 8) (neg := 7) (src := bankl64) (by decide +kernel) (by decide +kernel)
def bankl55 : List Nat := [(periodic 12 4 0xf0f 0x4),(periodic 12 4 0xf00 0x8),(periodic 12 4 0xff0 0x8),(periodic 12 4 0xff0 0xe)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl55 : ¬ feasible (profiles[55]!) :=
  fromCheck (pos := 3) (neg := 4) (src := bankl55) (by decide +kernel) (by decide +kernel)
def bankl95 : List Nat := [(periodic 28 4 0xf0 0x1),(periodic 28 4 0xf0f0f 0x1),(periodic 28 4 0xf0f0f0 0x2),packed22,packed6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl95 : ¬ feasible (profiles[95]!) :=
  fromCheck (pos := 7) (neg := 4) (src := bankl95) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl0 : List Nat := [(periodic 24 6 0x3f000 0x4),packed39,(periodic 12 6 0xfc0 0x8),(periodic 24 6 0x3f 0x20),(periodic 24 6 0xfff000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl0 : ¬ feasible (profiles[0]!) :=
  fromCheck (pos := 4) (neg := 6) (src := bankl0) (by decide +kernel) (by decide +kernel)
def bankl3 : List Nat := [packed40,packed41,packed42,packed43,packed44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl3 : ¬ feasible (profiles[3]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bankl3) (by decide +kernel) (by decide +kernel)
def bankl6 : List Nat := [(periodic 30 6 0x3f03f000 0x2),(periodic 30 6 0xfc003f 0x8),(periodic 30 6 0x3ffc0 0xc),(periodic 30 6 0xfc0 0x20),packed15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl6 : ¬ feasible (profiles[6]!) :=
  fromCheck (pos := 5) (neg := 6) (src := bankl6) (by decide +kernel) (by decide +kernel)
def bankl87 : List Nat := [(periodic 25 5 0x1ff801f 0x4),(periodic 25 5 0x1f07c00 0x8),(periodic 25 5 0x7c1f 0x12),(periodic 25 5 0x1ffffe0 0x18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl87 : ¬ feasible (profiles[87]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bankl87) (by decide +kernel) (by decide +kernel)
def bankl43 : List Nat := [(periodic 24 6 0xfff 0x1),(periodic 12 3 0x3f 0x2),(periodic 24 6 0xfc0000 0x18),(periodic 12 3 0xfc0 0x4),(periodic 24 6 0xfff000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl43 : ¬ feasible (profiles[43]!) :=
  fromCheck (pos := 4) (neg := 6) (src := bankl43) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl48 : List Nat := [(periodic 24 6 0xfff 0x1),(periodic 12 6 0x3f 0x10),(periodic 12 6 0xfc0 0x22),(periodic 24 6 0x3f000 0x28),(periodic 24 6 0xfff000 0x3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl48 : ¬ feasible (profiles[48]!) :=
  fromCheck (pos := 4) (neg := 6) (src := bankl48) (by decide +kernel) (by decide +kernel)
def bankl92 : List Nat := [(periodic 56 8 0xffff0000ffff00 0xc),(periodic 56 8 0xff00ff00 0x42),(periodic 56 8 0xff00ff00000000 0x60),(periodic 56 8 0xff00ff00ff 0x80),(periodic 56 8 0xffffffff000000 0xf0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl92 : ¬ feasible (profiles[92]!) :=
  fromCheck (pos := 7) (neg := 8) (src := bankl92) (by decide +kernel) (by decide +kernel)
def bankl33 : List Nat := [(periodic 42 7 0x7f01fc000 0x2),(periodic 42 7 0xfe00000 0x10),(periodic 42 7 0x3f800003f80 0x18),(periodic 21 7 0x7f 0x44),(periodic 42 7 0x3fff0000000 0x60),(periodic 42 7 0x3fff0003fff 0x63),(periodic 42 7 0x3ffffffc000 0x7c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl33 : ¬ feasible (profiles[33]!) :=
  fromCheck (pos := 6) (neg := 7) (src := bankl33) (by decide +kernel) (by decide +kernel)
def bankl54 : List Nat := [(periodic 12 3 0xe07 0x2),(periodic 12 3 0x38 0x4),(periodic 12 3 0xff8 0x4),(periodic 12 3 0xfc0 0x6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl54 : ¬ feasible (profiles[54]!) :=
  fromCheck (pos := 4) (neg := 3) (src := bankl54) (by decide +kernel) (by decide +kernel)
def bankl72 : List Nat := [(periodic 36 6 0x3ffc0 0x2),(periodic 12 6 0xfc0 0x4),(periodic 36 6 0x3f03f000 0x10),(periodic 36 6 0x3f 0x20),packed45,(periodic 36 6 0xfff03f000 0x30),(periodic 36 6 0xffffc0000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl72 : ¬ feasible (profiles[72]!) :=
  fromCheck (pos := 6) (neg := 6) (src := bankl72) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl14 : List Nat := [(periodic 35 7 0x7f01fc000 0x4),(periodic 35 7 0xfe0007f 0x10),(periodic 35 7 0x3f80 0x42),(periodic 35 7 0x7ffe00000 0x60),(periodic 35 7 0x7ffffff80 0x78)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl14 : ¬ feasible (profiles[14]!) :=
  fromCheck (pos := 5) (neg := 7) (src := bankl14) (by decide +kernel) (by decide +kernel)
def bankl66 : List Nat := [(periodic 42 6 0xfc0fc0 0x1),(periodic 42 6 0x3f03f000000 0x4),(periodic 42 6 0xfc003f03f 0x20),(periodic 42 3 0x3f00003ffc0 0x6),(periodic 42 6 0x3fffffc0000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl66 : ¬ feasible (profiles[66]!) :=
  fromCheck (pos := 7) (neg := 6) (src := bankl66) (by decide +kernel) (by decide +kernel)
def bankl73 : List Nat := [(periodic 48 6 0xfc003ffc0 0x1),(periodic 48 6 0xfff00003f000 0x2),(periodic 48 6 0xfc0fc0000 0x8),(periodic 48 6 0x3f000fff 0x20),(periodic 24 6 0xfc0000 0x30),(periodic 48 6 0xfffffffc0000 0x3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl73 : ¬ feasible (profiles[73]!) :=
  fromCheck (pos := 8) (neg := 6) (src := bankl73) (by decide +kernel) (by decide +kernel)
def bankl94 : List Nat := [(periodic 20 4 0xf0f 0x1),packed46,(periodic 20 4 0xf000f 0x6),packed19,packed23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl94 : ¬ feasible (profiles[94]!) :=
  fromCheck (pos := 5) (neg := 4) (src := bankl94) (by decide +kernel) (by decide +kernel)
def bankl75 : List Nat := [(periodic 40 5 0x1f003ff 0x1),(periodic 40 5 0x7c0007fe0 0x2),(periodic 40 5 0x3e00001f 0x4),(periodic 40 5 0xf801ff8000 0x10),(periodic 40 5 0x7fe000000 0x18),(periodic 40 5 0xffffff8000 0x18),(periodic 40 5 0xfffe007c00 0x1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl75 : ¬ feasible (profiles[75]!) :=
  fromCheck (pos := 8) (neg := 5) (src := bankl75) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl88 : List Nat := [(periodic 20 4 0xff00f 0x2),(periodic 20 4 0xf00f0 0x8),(periodic 20 4 0xf0f 0x9),packed23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl88 : ¬ feasible (profiles[88]!) :=
  fromCheck (pos := 5) (neg := 4) (src := bankl88) (by decide +kernel) (by decide +kernel)
def bankl93 : List Nat := [(periodic 10 5 0x1f 0x2),(periodic 20 5 0x3e0 0x10),(periodic 20 5 0xf801f 0x14),(periodic 20 5 0xfffe0 0x18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl93 : ¬ feasible (profiles[93]!) :=
  fromCheck (pos := 4) (neg := 5) (src := bankl93) (by decide +kernel) (by decide +kernel)
def bankl51 : List Nat := [(periodic 42 6 0xfff 0x1),(periodic 42 6 0x3f000fc0fc0 0x4),(periodic 42 3 0x3f00003f 0x2),(periodic 42 6 0xfc0fc0000 0x18),(periodic 42 6 0x3f03f000000 0x20),(periodic 42 6 0x3ffff03f000 0x20),(periodic 42 6 0x3fffffc0000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl51 : ¬ feasible (profiles[51]!) :=
  fromCheck (pos := 7) (neg := 6) (src := bankl51) (by decide +kernel) (by decide +kernel)
def bankl65 : List Nat := [(periodic 49 7 0x3fff01fc000 0x4),(periodic 49 7 0xfe03f80 0x12),(periodic 49 7 0x1fc000000007f 0x40),(periodic 49 7 0x1fc00001fffff 0x48),(periodic 49 7 0x3f80fe00000 0x60),(periodic 49 7 0x1ffffffe00000 0x70)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl65 : ¬ feasible (profiles[65]!) :=
  fromCheck (pos := 7) (neg := 7) (src := bankl65) (by decide +kernel) (by decide +kernel)
def bankl76 : List Nat := [(periodic 49 7 0x7f0003fff 0x2),(periodic 49 7 0x1fff800003f80 0x4),(periodic 49 7 0xfe0007f 0x11),(periodic 49 7 0x7f01fc000 0x40),(periodic 49 7 0x1fc000fe00000 0x60),(periodic 49 7 0x1ffffffffc000 0x78)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl76 : ¬ feasible (profiles[76]!) :=
  fromCheck (pos := 7) (neg := 7) (src := bankl76) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl89 : List Nat := [(periodic 20 4 0xff00f 0x2),packed7,(periodic 20 4 0xf0f0 0x8),(periodic 20 4 0xf0f 0x9),packed23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl89 : ¬ feasible (profiles[89]!) :=
  fromCheck (pos := 5) (neg := 4) (src := bankl89) (by decide +kernel) (by decide +kernel)
def bankl34 : List Nat := [(periodic 28 4 0xf0f0 0x1),(periodic 28 4 0xf000f 0x1),(periodic 28 4 0xf0f 0x2),(periodic 28 4 0xf000f0 0x2),packed22,packed6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl34 : ¬ feasible (profiles[34]!) :=
  fromCheck (pos := 7) (neg := 4) (src := bankl34) (by decide +kernel) (by decide +kernel)
def bankl57 : List Nat := [(periodic 16 4 0xf 0x2),(periodic 16 4 0xf00 0x2),(periodic 16 4 0xf00f 0x4),(periodic 16 4 0xf 0x7),packed47,(periodic 16 4 0xfff0 0x8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl57 : ¬ feasible (profiles[57]!) :=
  fromCheck (pos := 4) (neg := 4) (src := bankl57) (by decide +kernel) (by decide +kernel)
def bankl103 : List Nat := [(periodic 20 5 0x1f 0x1),(periodic 20 5 0x7fe0 0x4),packed20,(periodic 20 5 0xffc00 0x11),(periodic 20 5 0xfffe0 0x1e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl103 : ¬ feasible (profiles[103]!) :=
  fromCheck (pos := 4) (neg := 5) (src := bankl103) (by decide +kernel) (by decide +kernel)
def bankl53 : List Nat := [(periodic 42 6 0xfff 0x1),(periodic 42 6 0x3f00003ffc0 0x4),(periodic 42 3 0x3f00003f 0x2),(periodic 42 6 0xfc003f000 0x18),(periodic 42 6 0x3f03f000000 0x20),(periodic 42 6 0x3fffffc0000 0x20),(periodic 42 6 0x3fffffff000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl53 : ¬ feasible (profiles[53]!) :=
  fromCheck (pos := 7) (neg := 6) (src := bankl53) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl99 : List Nat := [(periodic 25 5 0xffc00 0x8),(periodic 25 5 0x1f0001f 0xc),(periodic 25 5 0x1ff83e0 0x10),(periodic 25 5 0x1fffc00 0x1e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl99 : ¬ feasible (profiles[99]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bankl99) (by decide +kernel) (by decide +kernel)
def bankl101 : List Nat := [(periodic 20 5 0xf801f 0x4),(periodic 20 5 0x7c00 0x10),(periodic 10 5 0x3e0 0x18),(periodic 20 5 0xffc00 0x1e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl101 : ¬ feasible (profiles[101]!) :=
  fromCheck (pos := 4) (neg := 5) (src := bankl101) (by decide +kernel) (by decide +kernel)
def bankl102 : List Nat := [(periodic 20 5 0x7fe0 0x4),packed20,(periodic 20 5 0xffc00 0x11),(periodic 20 5 0xfffe0 0x1e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl102 : ¬ feasible (profiles[102]!) :=
  fromCheck (pos := 4) (neg := 5) (src := bankl102) (by decide +kernel) (by decide +kernel)
def bankl47 : List Nat := [(periodic 28 4 0xf000ff 0x1),(periodic 28 4 0xf000ff0 0x2),(periodic 28 4 0xf 0x4),(periodic 28 4 0xf0f00 0x4),(periodic 28 4 0xff0000 0x8),(periodic 28 4 0xffff000 0x8),(periodic 28 4 0xfffff00 0xc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl47 : ¬ feasible (profiles[47]!) :=
  fromCheck (pos := 7) (neg := 4) (src := bankl47) (by decide +kernel) (by decide +kernel)
def bankl45 : List Nat := [(periodic 36 6 0xfff000 0x4),(periodic 36 6 0xfc003ffc0 0x8),(periodic 36 6 0x3ffc0000 0x10),(periodic 36 3 0xfc0 0x2),packed45,(periodic 36 6 0xfff00003f 0x20),(periodic 36 6 0xffffc0000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl45 : ¬ feasible (profiles[45]!) :=
  fromCheck (pos := 6) (neg := 6) (src := bankl45) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl100 : List Nat := [(periodic 56 7 0x1fc000fe0007f 0x8),(periodic 56 7 0x3fff0000000 0xc),(periodic 56 7 0xfe0007f0003f80 0x10),(periodic 56 7 0xfffff8001fc000 0x60),(periodic 56 7 0xffffffffe00000 0x7e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl100 : ¬ feasible (profiles[100]!) :=
  fromCheck (pos := 8) (neg := 7) (src := bankl100) (by decide +kernel) (by decide +kernel)
def bankl29 : List Nat := [packed48,packed2,packed8,packed3,packed4,packed1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl29 : ¬ feasible (profiles[29]!) :=
  fromCheck (pos := 6) (neg := 5) (src := bankl29) (by decide +kernel) (by decide +kernel)
def bankl31 : List Nat := [(periodic 36 6 0xfc0fc0 0x2),(periodic 36 6 0x3f03f000 0x2),(periodic 36 6 0x3f03f 0x8),(periodic 36 6 0xfc0fc0000 0xc),(periodic 36 6 0xfff 0x20),packed49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl31 : ¬ feasible (profiles[31]!) :=
  fromCheck (pos := 6) (neg := 6) (src := bankl31) (by decide +kernel) (by decide +kernel)
def bankl86 : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40201008040201 64) 0x80402010080402) 64) 0x10080402e000000) 64) 0x3ffff000000000ff) 64) 0x8000000ffffc0000),(periodic 90 9 0x7fc000000003ffff 0x10),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180c06030180c 64) 0x6030180c0603018) 64) 0xc0603018000007f) 64) 0xffe0000003fe0000) 64) 0x1ffff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x84422110884422 64) 0x1108844221108844) 64) 0x2211088440000000) 64) 0x1ffff80001ff00) 64) 0x7fffe00),(periodic 90 9 0x3ffff000000000 0x60),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180c06030180c0 64) 0x6030180c06030180) 64) 0xc06030180fffff80) 64) 0x3ffffff) 64) 0xffffe00000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e0f0783c1e0f0 64) 0x783c1e0f0783c1e0) 64) 0xf0783c1e0fffffff) 64) 0xc000000003ffffff) 64) 0xfffffff000000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl86 : ¬ feasible (profiles[86]!) :=
  fromCheck (pos := 10) (neg := 9) (src := bankl86) (by decide +kernel) (by decide +kernel)
def bankl7 : List Nat := [packed50,packed51,(periodic 35 7 0x7f0000000 0x30),packed52,packed53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl7 : ¬ feasible (profiles[7]!) :=
  fromCheck (pos := 5) (neg := 7) (src := bankl7) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl56 : List Nat := [(periodic 20 4 0xf00 0x2),packed9,packed7,packed0,(periodic 20 4 0xf000 0xb)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl56 : ¬ feasible (profiles[56]!) :=
  fromCheck (pos := 5) (neg := 4) (src := bankl56) (by decide +kernel) (by decide +kernel)
def bankl91 : List Nat := [(periodic 49 7 0x3f8001fc07f 0x2),(periodic 49 7 0x1fc00001fff80 0x1c),(periodic 49 7 0x7ffe00000 0x20),(periodic 49 7 0x3fff 0x21),(periodic 49 7 0x1fffff0000000 0x40),(periodic 49 7 0x1ffffffe00000 0x60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl91 : ¬ feasible (profiles[91]!) :=
  fromCheck (pos := 7) (neg := 7) (src := bankl91) (by decide +kernel) (by decide +kernel)
def bankl104 : List Nat := [(periodic 25 5 0x1f07c00 0x2),(periodic 25 5 0xf801f 0x8),(periodic 25 5 0x1ff83e0 0x10),(periodic 25 5 0x1fffc00 0x1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl104 : ¬ feasible (profiles[104]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bankl104) (by decide +kernel) (by decide +kernel)
def bankl84 : List Nat := [(periodic 25 5 0xf83e0 0x2),(periodic 25 5 0x7c1f 0x8),(periodic 25 5 0x1f003e0 0xc),(periodic 25 5 0x1fffc00 0x10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl84 : ¬ feasible (profiles[84]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bankl84) (by decide +kernel) (by decide +kernel)
def bankl13 : List Nat := [(periodic 30 6 0xfc0fc0 0x2),packed14,(periodic 30 6 0xfff 0xc),(periodic 30 6 0x3f 0x21),packed15,(periodic 30 6 0x3ffff000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl13 : ¬ feasible (profiles[13]!) :=
  fromCheck (pos := 5) (neg := 6) (src := bankl13) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl97 : List Nat := [packed37,(periodic 1 4 0x0 0x4),packed38,(periodic 20 4 0xf00f0 0x6),packed19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl97 : ¬ feasible (profiles[97]!) :=
  fromCheck (pos := 5) (neg := 4) (src := bankl97) (by decide +kernel) (by decide +kernel)
def bankl9 : List Nat := [(periodic 30 6 0xfff 0x1),(periodic 30 6 0x3f03f000 0x10),(periodic 30 3 0xfc003f 0x2),(periodic 30 3 0x3f000fc0 0x4),(periodic 30 6 0xfc0000 0x28),(periodic 30 6 0x3ffff000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl9 : ¬ feasible (profiles[9]!) :=
  fromCheck (pos := 5) (neg := 6) (src := bankl9) (by decide +kernel) (by decide +kernel)
def bankl21 : List Nat := [(periodic 24 6 0x3f 0x1),(periodic 24 6 0x3f000 0x8),(periodic 24 6 0xfc0 0xc),(periodic 12 6 0xfc0 0x10),(periodic 24 6 0xfff000 0x21),(periodic 24 6 0xffffc0 0x3e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl21 : ¬ feasible (profiles[21]!) :=
  fromCheck (pos := 4) (neg := 6) (src := bankl21) (by decide +kernel) (by decide +kernel)
def bankl50 : List Nat := [(periodic 48 6 0x3f000fff 0x2),(periodic 48 6 0xfc000003ffc0 0x4),(periodic 48 6 0x3f00000003f 0x11),(periodic 48 6 0xfff000000000 0x20),packed24,(periodic 48 6 0xffffc003f000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl50 : ¬ feasible (profiles[50]!) :=
  fromCheck (pos := 8) (neg := 6) (src := bankl50) (by decide +kernel) (by decide +kernel)
def bankl11 : List Nat := [(periodic 63 9 0x7fffe00007fc0000 0x10),(periodic 63 9 0x3ffff 0x12),(periodic 63 9 0x1ff00003fe00 0x48),(periodic 63 9 0xff80001ff 0x104),(periodic 63 9 0x7fc01ff000000000 0x180),(periodic 63 9 0x7ffffffff8000000 0x1e0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl11 : ¬ feasible (profiles[11]!) :=
  fromCheck (pos := 7) (neg := 9) (src := bankl11) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl19 : List Nat := [(periodic 24 6 0x3f000 0x2),(periodic 24 6 0xfc003f 0x8),(periodic 24 6 0xfc0 0x20),(periodic 24 6 0xfff000 0x30),(periodic 24 6 0xffffc0 0x3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl19 : ¬ feasible (profiles[19]!) :=
  fromCheck (pos := 4) (neg := 6) (src := bankl19) (by decide +kernel) (by decide +kernel)
def bankl25 : List Nat := [(periodic 36 6 0x3f03f 0x2),(periodic 36 6 0xfc0000fc0 0x2),(periodic 36 6 0x3f00003f 0x8),(periodic 36 6 0xfc0fc0 0xc),packed49,(periodic 36 6 0xffffff000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl25 : ¬ feasible (profiles[25]!) :=
  fromCheck (pos := 6) (neg := 6) (src := bankl25) (by decide +kernel) (by decide +kernel)
def bankl98 : List Nat := [(periodic 8 4 0xf 0x1),(periodic 16 4 0xf00f 0x2),(periodic 16 4 0xf0 0x8),(periodic 16 4 0xff00 0xc),(periodic 16 4 0xfff0 0xc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl98 : ¬ feasible (profiles[98]!) :=
  fromCheck (pos := 4) (neg := 4) (src := bankl98) (by decide +kernel) (by decide +kernel)
def bankl8 : List Nat := [packed50,(periodic 35 7 0x7f01fc000 0x20),packed51,packed52,packed53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl8 : ¬ feasible (profiles[8]!) :=
  fromCheck (pos := 5) (neg := 7) (src := bankl8) (by decide +kernel) (by decide +kernel)
def bankl26 : List Nat := [(periodic 24 8 0xff 0xa),(periodic 24 8 0xff00 0xc),(periodic 48 8 0xff00ff 0x20),(periodic 48 8 0xff000000ff00 0x30),(periodic 48 8 0xff00ff000000 0x80),(periodic 48 8 0xffffffff0000 0xc0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl26 : ¬ feasible (profiles[26]!) :=
  fromCheck (pos := 6) (neg := 8) (src := bankl26) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl18 : List Nat := [packed14,(periodic 30 6 0xfc003f 0xc),(periodic 30 6 0xfc0000 0x20),(periodic 30 6 0x3f000fc0 0x30),(periodic 30 6 0x3ffff000 0x3e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl18 : ¬ feasible (profiles[18]!) :=
  fromCheck (pos := 5) (neg := 6) (src := bankl18) (by decide +kernel) (by decide +kernel)
def bankl49 : List Nat := [(periodic 48 6 0x3f000fff 0x2),(periodic 48 6 0xfc000003ffc0 0x4),(periodic 48 6 0xfc000003f 0x11),(periodic 24 6 0x3f000 0x18),packed24,(periodic 48 6 0xffffc003f000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl49 : ¬ feasible (profiles[49]!) :=
  fromCheck (pos := 8) (neg := 6) (src := bankl49) (by decide +kernel) (by decide +kernel)
def bankl41 : List Nat := [(periodic 24 6 0x3f 0x4),packed39,(periodic 48 6 0x3f00003f03f 0x8),(periodic 48 6 0xfc000003ffc0 0x10),(periodic 48 6 0xfc003f000000 0x20),packed24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl41 : ¬ feasible (profiles[41]!) :=
  fromCheck (pos := 8) (neg := 6) (src := bankl41) (by decide +kernel) (by decide +kernel)
def bankl42 : List Nat := [(periodic 24 6 0x3f 0x5),packed39,(periodic 48 6 0x3f00003f03f 0x8),(periodic 48 6 0xfc000003ffc0 0x10),(periodic 48 6 0x3ffc0000000 0x20),packed24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl42 : ¬ feasible (profiles[42]!) :=
  fromCheck (pos := 8) (neg := 6) (src := bankl42) (by decide +kernel) (by decide +kernel)
def bankl44 : List Nat := [packed34,(periodic 48 6 0x3f000fc0 0x3),(periodic 48 6 0x3f00003f03f 0x4),(periodic 48 6 0xfc000003ffc0 0x8),(periodic 48 6 0xfc0fc0000000 0x30),(periodic 48 6 0xfffffffc0000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl44 : ¬ feasible (profiles[44]!) :=
  fromCheck (pos := 8) (neg := 6) (src := bankl44) (by decide +kernel) (by decide +kernel)
end Center805
namespace Fast805
open Board805 Cut805 Sharp805 Center805
lemma viable {k : Nat} (l : List Nat) (hl_nd : l.Nodup)
    (hlive' : live bopP uopP M60 k l.toFinset) : okBank k l = true := by
  have hcard : l.length ≤ k + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okBank k l = true := by
    unfold okBank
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
  exact hok

def negTest (k : Nat) (l : List Nat) : Bool := !okBank k l || !(nopt k l)
def negative (k : Nat) (ws : List Nat) : Bool := ws.sublists.all (negTest k)
theorem contradictionAt {k : Nat} {l : List Nat} (hn : l.Nodup)
    (h : negTest k l = true) (live' : live bopP uopP M60 k l.toFinset) : False := by
  simp [negTest,viable l hn live',nopt_complete k l hn live'] at h
theorem smaller {k : Nat} {src : List Nat} (hn : src.Nodup) (h : negative k src = true) :
    ¬ build bopP uopP M60 k src.toFinset := by
  intro b
  obtain ⟨S, hS, hlive⟩ := compress b
  let l := src.filter (fun x => decide (x ∈ S))
  have hl_sub : l.Sublist src := List.filter_sublist ..
  have hl_fs : l.toFinset = S := by
    ext x
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2, fun z => ⟨List.mem_toFinset.mp (hS z), z⟩⟩
  exact contradictionAt (hn.sublist hl_sub) (List.all_eq_true.mp h l (List.mem_sublists.mpr hl_sub)) (hl_fs ▸ hlive)

def fastCheck (k : Nat) (src : List Nat) : Bool :=
  Compact805.forceList src (fun ws => decide ws.Nodup && negTest k ws && negative (k-1) ws)
private theorem fbin (xs : List Nat) (T : Nat) (a b z : Nat) (hz : z ∈ bin T a b) (ok : proper (top xs) (sample xs z) = true) :
      (proper (top xs) (sample xs a) = true ∧ sample xs z = sample xs a) ∨
      (proper (top xs) (sample xs b) = true ∧ sample xs z = sample xs b) ∨
      (proper (top xs) (sample xs a) = true ∧ proper (top xs) (sample xs b) = true ∧ sample xs a ≠ sample xs b ∧
        sample xs z ∈ bin (top xs) (sample xs a) (sample xs b)) := by
  have op : sample xs z = sample xs a &&& sample xs b ∨ sample xs z = sample xs a ||| sample xs b := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with rfl | h
    · exact Or.inl (sample_land ..)
    · obtain rfl := Finset.mem_singleton.mp h
      exact Or.inr (sample_lor ..)
  have goodz := (proper_iff _ _).mp ok
  by_cases ea : proper (top xs) (sample xs a) = true
  · by_cases eb : proper (top xs) (sample xs b) = true
    · by_cases eq : sample xs a = sample xs b
      · left; refine ⟨ea, ?_⟩
        rcases op with h | h <;> simpa [eq] using h
      · right; right; refine ⟨ea, eb, eq, Finset.mem_filter.mpr ⟨?_, goodz⟩⟩
        simpa using op
    · left; refine ⟨ea, ?_⟩
      rcases improper (Bool.eq_false_iff.mpr eb) with h | h <;>
        rcases op with j | j <;> simp [h, sample_and_top, sample_or_top] at j <;> tauto
  · right; left
    suffices j : sample xs z = sample xs b from ⟨j ▸ ok, j⟩
    rcases improper (Bool.eq_false_iff.mpr ea) with j | j
    · rcases op with op | op
      · rw [j, Nat.zero_and] at op
        exact False.elim (goodz.1 op)
      · simpa [j] using op
    · rcases op with op | op
      · rw [op, j, Nat.and_comm, sample_and_top]
      · rw [j, Nat.or_comm, sample_or_top] at op
        exact False.elim (goodz.2 op)

private theorem funary (xs : List Nat) (T : Nat) (hv : sample xs T = top xs) (a z : Nat) (hz : z ∈ un T a) (ok : proper (top xs) (sample xs z) = true) :
    proper (top xs) (sample xs a) = true ∧ sample xs z ∈ un (top xs) (sample xs a) := by
  have zg : z = T ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
  have eq : sample xs z = (top xs) ^^^ sample xs a := by rw [zg, sample_xor, hv]
  refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr eq, (proper_iff _ _).mp ok⟩⟩
  by_contra h
  have gz := (proper_iff _ _).mp ok
  rcases improper (Bool.eq_false_iff.mpr h) with j | j <;> simp [j] at eq <;> tauto



theorem liftNo {T g k : Nat} {ws src xs : List Nat}
    (hv : sample xs T = Cut805.top xs) (ht : Cut805.top xs = M2)
    (hg : sample xs g = M60) (hp : proper (Cut805.top xs) (sample xs g) = true)
    (hb : ∀ x ∈ ws, sample xs x ∈ src)
    (hn : src.Nodup) (bad : negative k src = true) :
    ¬ build (bin T) (un T) g k ws.toFinset := by
  intro H
  obtain ⟨s, sub, liveS⟩ := compress H
  obtain ⟨n, cost, br⟩ := Cut805.project_live (sample xs) (proper (Cut805.top xs)) hp
    (fbin xs T) (funary xs T hv) liveS
  have hs : Cut805.bank (sample xs) (proper (Cut805.top xs)) s ⊆ src.toFinset := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
    exact List.mem_toFinset.mpr (hb _ (List.mem_toFinset.mp (sub hx)))
  have h := Cut805.build_weaken br hs
  rw [ht,hg] at h
  exact smaller hn bad (build_mono h (by omega))
theorem fromCheck {r : Profile} {pos neg : Nat} {src : List Nat}
    (mapping : mapOK r pos neg src = true) (proof : fastCheck (limit r) src = true) :
    ¬ feasible r := by
  let xs := Pair805.pad pos neg
  simp only [mapOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at mapping
  obtain ⟨⟨⟨⟨⟨⟨hv,ht⟩,hg⟩,hp⟩,hb⟩,hf⟩,ha⟩ := mapping
  simp only [fastCheck,Compact805.forceList_eq,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at proof
  obtain ⟨⟨nd,fail⟩,small⟩ := proof
  intro h
  rcases h with big | ⟨n,c,hbld⟩
  · obtain ⟨n,cost,b,tight⟩ := budget_project (sample xs) (proper (top xs)) hp
        (fbin xs r.1) (funary xs r.1 hv) big
    change (flats (sample xs) (proper (top xs)) (base r)).card = 0 at hf
    rw [hf,Nat.add_zero] at cost tight
    change bank (sample xs) (proper (top xs)) (base r) = src.toFinset at hb
    change sample xs r.2.1 = M60 at hg
    change top xs = M2 at ht
    rw [hb,hg,ht] at b tight
    change build bopP uopP M60 n src.toFinset at b
    change n = limit r → live bopP uopP M60 n src.toFinset at tight
    by_cases e : n = limit r
    · subst n
      exact contradictionAt nd fail (tight rfl)
    · exact smaller nd small (build_mono b (by omega))
  · apply liftNo hv ht hg hp _ nd small
    · exact build_mono hbld (by omega)
    · intro w hw
      exact List.contains_iff_mem.mp (List.all_eq_true.mp ha w hw)
end Fast805
namespace Center805
open SharpRules805
def bankl5 : List Nat := [(periodic 90 9 0x3ffff007fc0000 0x1),(periodic 90 9 0xff803ffff 0x10),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180c06030180c 64) 0x6030180c0603018) 64) 0xc0603018000ff80) 64) 0x3ffff00) 64) 0x3fe00000000000),(periodic 90 9 0x7fc0000007fffe00 0x82),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc06030180c060 64) 0x30180c06030180c0) 64) 0x6030180c0e000000) 64) 0x3fe00ff) 64) 0x8000000000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90482412090482 64) 0x4120904824120904) 64) 0x824120904e00007f) 64) 0xffe00000000000ff) 64) 0x80001ffff8000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12090482412090 64) 0x4824120904824120) 64) 0x9048241201ff0000) 64) 0x1ff00) 64) 0x7fc0000000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e0f0783c1e0f0 64) 0x783c1e0f0783c1e0) 64) 0xf0783c1e0fff0000) 64) 0x3ffffff) 64) 0xffc0000000000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl5 : ¬ feasible (profiles[5]!) :=
  Fast805.fromCheck (pos := 10) (neg := 9) (src := bankl5) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl96 : List Nat := [(periodic 40 5 0x7c0007fe0 0x1),(periodic 40 5 0xf8000ffc00 0x2),(periodic 40 5 0x3e0003ff 0x8),(periodic 40 5 0x1ff8000 0xc),(periodic 40 5 0xfffff00000 0x10),(periodic 40 5 0xffffff8000 0x1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl96 : ¬ feasible (profiles[96]!) :=
  Fast805.fromCheck (pos := 8) (neg := 5) (src := bankl96) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl4 : List Nat := [(periodic 63 9 0x7ffffff 0x10),(periodic 63 9 0x7fc01ff000000000 0x18),(periodic 63 9 0x3fe00007fc0000 0x44),(periodic 63 9 0xff803fe00 0x102),(periodic 63 9 0x7fffe00000000000 0x180),(periodic 63 9 0x7ffffffff8000000 0x1e0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl4 : ¬ feasible (profiles[4]!) :=
  Fast805.fromCheck (pos := 7) (neg := 9) (src := bankl4) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl52 : List Nat := [(periodic 35 5 0x3e0003ff 0x1),(periodic 35 5 0x7c0007fe0 0x2),(periodic 35 5 0x1f0001f 0x8),(periodic 35 5 0x7c1f00000 0x10),(periodic 35 5 0x7ffff8000 0x10),(periodic 35 5 0x7fffffc00 0x1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl52 : ¬ feasible (profiles[52]!) :=
  Fast805.fromCheck (pos := 7) (neg := 5) (src := bankl52) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl58 : List Nat := [(periodic 70 7 0xfe03f80fe00000 0x2),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2040810204081 64) 0x204081020408102) 64) 0x40810204ff80fff) 64) 0xc0000003ffffe03f) 64) 0xff0000000fffff80),(periodic 35 7 0x3f80 0x11),(periodic 70 7 0x7f01fc07f 0x40),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3060c183060c18 64) 0x3060c183060c1830) 64) 0x60c1830600000fe0) 64) 0x3fff00000000003f) 64) 0x80fffc0000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c78f1e3c78f1e 64) 0x3c78f1e3c78f1e3c) 64) 0x78f1e3c780000fff) 64) 0xfffffffc0000003f) 64) 0xfffffffff0000000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl58 : ¬ feasible (profiles[58]!) :=
  Fast805.fromCheck (pos := 10) (neg := 7) (src := bankl58) (by decide +kernel) (by decide +kernel)
end Center805

namespace Center805
open SharpRules805
def bankl90 : List Nat := [(periodic 42 6 0x3f03f03f 0x4),(periodic 42 6 0x3ffc003ffc0 0x8),(periodic 42 6 0x3f000fc0000 0x20),(periodic 42 6 0xfff 0x22),(periodic 42 6 0x3fffffc0000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl90 : ¬ feasible (profiles[90]!) :=
  Fast805.fromCheck (pos := 7) (neg := 6) (src := bankl90) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl40 : List Nat := [(periodic 20 4 0xf00 0x1),(periodic 20 4 0xf0f 0x1),packed9,(periodic 20 4 0xf00f0 0x4),packed19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl40 : ¬ feasible (profiles[40]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := bankl40) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl24 : List Nat := [(periodic 24 4 0xfff 0x1),(periodic 24 4 0xf000 0x2),(periodic 24 4 0xf000f 0x2),(periodic 8 4 0xf0 0x4),(periodic 24 4 0xff0f00 0x8),(periodic 24 4 0xfff000 0xe)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl24 : ¬ feasible (profiles[24]!) :=
  Fast805.fromCheck (pos := 6) (neg := 4) (src := bankl24) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl67 : List Nat := [(periodic 35 5 0x3ff 0x1),(periodic 35 5 0x3e007c00 0x1),(periodic 35 5 0x1f0001f 0x2),(periodic 35 5 0x7c00f83e0 0x8),(periodic 35 5 0x7c0000000 0x10),(periodic 35 5 0x7c00ffc00 0x12),packed25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl67 : ¬ feasible (profiles[67]!) :=
  Fast805.fromCheck (pos := 7) (neg := 5) (src := bankl67) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl83 : List Nat := [(periodic 28 4 0xf0ff0 0x1),(periodic 28 4 0xf0f0f0 0x2),packed22,(periodic 28 4 0xf 0x8),packed6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl83 : ¬ feasible (profiles[83]!) :=
  Fast805.fromCheck (pos := 7) (neg := 4) (src := bankl83) (by decide +kernel) (by decide +kernel)
end Center805

namespace Center805
open SharpRules805
def bankl16 : List Nat := [(periodic 36 4 0xf0f000 0x1),(periodic 36 4 0xf0000ff 0x1),(periodic 36 4 0xf00f0 0x2),(periodic 36 4 0xf000ff00 0x2),(periodic 36 4 0xf0f 0x4),(periodic 36 4 0xf00ff0000 0x4),(periodic 36 4 0xfff000000 0x8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl16 : ¬ feasible (profiles[16]!) :=
  Fast805.fromCheck (pos := 9) (neg := 4) (src := bankl16) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl36 : List Nat := [(periodic 28 4 0xf0000ff 0x1),(periodic 28 4 0xf0f0 0x2),(periodic 28 4 0xf0f00 0x2),(periodic 28 4 0xf0f 0x4),(periodic 28 4 0xf0f000 0x4),(periodic 28 4 0xff0000 0x8),(periodic 28 4 0xfffff00 0xe)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl36 : ¬ feasible (profiles[36]!) :=
  Fast805.fromCheck (pos := 7) (neg := 4) (src := bankl36) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805 Board805 Split805
def bankl22 : List Nat := [(periodic 40 5 0xf8000 0x1),(periodic 20 5 0x3e0 0x2),(periodic 40 5 0x7c1f00000 0x2),(periodic 20 5 0x1f 0x8),(periodic 40 5 0xf83e000000 0xc),(periodic 40 5 0xffc0007c00 0x10),(periodic 40 5 0xffffff8000 0x1e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part0 : none 8 (((front 7 bankl22).drop 0).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part8 : none 8 (((front 7 bankl22).drop 8).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part16 : none 8 (((front 7 bankl22).drop 16).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part24 : none 8 (((front 7 bankl22).drop 24).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part32 : none 8 (((front 7 bankl22).drop 32).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part40 : none 8 (((front 7 bankl22).drop 40).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part48 : none 8 (((front 7 bankl22).drop 48).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part56 : none 8 (((front 7 bankl22).drop 56).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part64 : none 8 (((front 7 bankl22).drop 64).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part72 : none 8 (((front 7 bankl22).drop 72).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part80 : none 8 (((front 7 bankl22).drop 80).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part88 : none 8 (((front 7 bankl22).drop 88).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part96 : none 8 (((front 7 bankl22).drop 96).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part104 : none 8 (((front 7 bankl22).drop 104).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part112 : none 8 (((front 7 bankl22).drop 112).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part120 : none 8 (((front 7 bankl22).drop 120).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part128 : none 8 (((front 7 bankl22).drop 128).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part136 : none 8 (((front 7 bankl22).drop 136).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part144 : none 8 (((front 7 bankl22).drop 144).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part152 : none 8 (((front 7 bankl22).drop 152).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part160 : none 8 (((front 7 bankl22).drop 160).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part168 : none 8 (((front 7 bankl22).drop 168).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part176 : none 8 (((front 7 bankl22).drop 176).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22part184 : none 8 (((front 7 bankl22).drop 184).take 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22tail : none 8 ((front 7 bankl22).drop 192) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cut22ok : check 9 bankl22 = true := finish (by decide +kernel) (by decide +kernel) (all_step _ _ 0 8 cut22part0 (all_step _ _ 8 8 cut22part8 (all_step _ _ 16 8 cut22part16 (all_step _ _ 24 8 cut22part24 (all_step _ _ 32 8 cut22part32 (all_step _ _ 40 8 cut22part40 (all_step _ _ 48 8 cut22part48 (all_step _ _ 56 8 cut22part56 (all_step _ _ 64 8 cut22part64 (all_step _ _ 72 8 cut22part72 (all_step _ _ 80 8 cut22part80 (all_step _ _ 88 8 cut22part88 (all_step _ _ 96 8 cut22part96 (all_step _ _ 104 8 cut22part104 (all_step _ _ 112 8 cut22part112 (all_step _ _ 120 8 cut22part120 (all_step _ _ 128 8 cut22part128 (all_step _ _ 136 8 cut22part136 (all_step _ _ 144 8 cut22part144 (all_step _ _ 152 8 cut22part152 (all_step _ _ 160 8 cut22part160 (all_step _ _ 168 8 cut22part168 (all_step _ _ 176 8 cut22part176 (all_step _ _ 184 8 cut22part184 cut22tail))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl22 : ¬ feasible (profiles[22]!) :=
  Center805.fromCheck (pos := 8) (neg := 5) (src := bankl22) (by decide +kernel) cut22ok
end Center805

namespace Center805
open SharpRules805
def bankl20 : List Nat := [(periodic 42 6 0x3f000fff000 0x1),(periodic 42 6 0xfc0fc0 0x8),(periodic 42 6 0x3f000000 0xc),(periodic 42 6 0x3f000 0x10),(periodic 42 6 0xfc0000fc0 0x10),(periodic 42 6 0x3ffff000000 0x20),(periodic 42 6 0x3ffffffffc0 0x3e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl20 : ¬ feasible (profiles[20]!) :=
  Fast805.fromCheck (pos := 7) (neg := 6) (src := bankl20) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl17 : List Nat := [(periodic 40 5 0xf83e0 0x1),(periodic 40 5 0x3e00001f 0x1),(periodic 40 5 0x7c1f 0x2),(periodic 40 5 0x7c00003e0 0x2),(periodic 40 5 0xf8000ffc00 0x4),(periodic 40 5 0x1f00000 0x10),(periodic 40 5 0xfffe000000 0x18),(periodic 40 5 0xfffff00000 0x18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl17 : ¬ feasible (profiles[17]!) :=
  Fast805.fromCheck (pos := 8) (neg := 5) (src := bankl17) (by decide +kernel) (by decide +kernel)
end Center805

namespace Center805
open SharpRules805
def bankl1 : List Nat := [(periodic 48 6 0xfc003f000 0x2),(periodic 48 6 0xfc0 0x3),(periodic 48 6 0x3f000fc0fc0 0x4),(periodic 24 6 0x3f 0x8),(periodic 48 6 0xfc0000fff000 0x8),(periodic 48 6 0xfc0000000000 0x20),(periodic 48 6 0xffffff000000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl1 : ¬ feasible (profiles[1]!) :=
  Fast805.fromCheck (pos := 8) (neg := 6) (src := bankl1) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl15 : List Nat := [(periodic 42 6 0xfc0fc0 0x1),(periodic 42 6 0x3f000000 0x1),(periodic 42 6 0x3f000 0x4),(periodic 42 6 0xfc0000fc0 0x6),(periodic 42 6 0x3f000fff000 0x8),(periodic 42 6 0x3f 0x20),(periodic 42 6 0x3ffff000000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl15 : ¬ feasible (profiles[15]!) :=
  Fast805.fromCheck (pos := 7) (neg := 6) (src := bankl15) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl10 : List Nat := [(periodic 24 6 0xfc0 0x2),(periodic 48 6 0x3f03f000 0x3),(periodic 48 6 0xfc0fc0 0x8),(periodic 24 6 0x3f000 0xc),(periodic 48 6 0xfc003ffc0000 0x10),(periodic 48 6 0x3f 0x20),packed13,(periodic 48 6 0xfffffffc0000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl10 : ¬ feasible (profiles[10]!) :=
  Fast805.fromCheck (pos := 8) (neg := 6) (src := bankl10) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl2 : List Nat := [(periodic 56 8 0xff0000 0x5),(periodic 56 8 0xff0000ff00 0x6),(periodic 56 8 0xff00ff00ff00 0x8),(periodic 56 8 0xff 0x20),(periodic 56 8 0xff0000ffff0000 0x30),(periodic 56 8 0xff0000000000 0x80),(periodic 56 8 0xffffff00000000 0xc0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl2 : ¬ feasible (profiles[2]!) :=
  Fast805.fromCheck (pos := 7) (neg := 8) (src := bankl2) (by decide +kernel) (by decide +kernel)
end Center805
namespace Center805
open SharpRules805
def bankl12 : List Nat := [(periodic 42 6 0x3f 0x1),(periodic 42 6 0xfc003f000 0x1),(periodic 42 6 0x3f000fc003f 0x2),(periodic 42 6 0xfc0 0x10),(periodic 42 6 0x3f000000 0x20),(periodic 42 3 0xffffc0 0x4),(periodic 42 6 0x3ffff000000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closedl12 : ¬ feasible (profiles[12]!) :=
  Fast805.fromCheck (pos := 7) (neg := 6) (src := bankl12) (by decide +kernel) (by decide +kernel)
end Center805

namespace Center805
open Board805 Orbit805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem centerEmpty : ¬ live bopP uopP M60 11 (stock 510) := by
  apply center
  intro r hr
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closedl0
  · exact closedl1
  · exact closedl2
  · exact closedl3
  · exact closedl4
  · exact closedl5
  · exact closedl6
  · exact closedl7
  · exact closedl8
  · exact closedl9
  · exact closedl10
  · exact closedl11
  · exact closedl12
  · exact closedl13
  · exact closedl14
  · exact closedl15
  · exact closedl16
  · exact closedl17
  · exact closedl18
  · exact closedl19
  · exact closedl20
  · exact closedl21
  · exact closedl22
  · exact closedl23
  · exact closedl24
  · exact closedl25
  · exact closedl26
  · exact closedl27
  · exact closedl28
  · exact closedl29
  · exact closedl30
  · exact closedl31
  · exact closedl32
  · exact closedl33
  · exact closedl34
  · exact closedl35
  · exact closedl36
  · exact closedl37
  · exact closedl38
  · exact closedl39
  · exact closedl40
  · exact closedl41
  · exact closedl42
  · exact closedl43
  · exact closedl44
  · exact closedl45
  · exact closedl46
  · exact closedl47
  · exact closedl48
  · exact closedl49
  · exact closedl50
  · exact closedl51
  · exact closedl52
  · exact closedl53
  · exact closedl54
  · exact closedl55
  · exact closedl56
  · exact closedl57
  · exact closedl58
  · exact closedl59
  · exact closedl60
  · exact closedl61
  · exact closedl62
  · exact closedl63
  · exact closedl64
  · exact closedl65
  · exact closedl66
  · exact closedl67
  · exact closedl68
  · exact closedl69
  · exact closedl70
  · exact closedl71
  · exact closedl72
  · exact closedl73
  · exact closedl74
  · exact closedl75
  · exact closedl76
  · exact closedl77
  · exact closedl78
  · exact closedl79
  · exact closedl80
  · exact closedl81
  · exact closedl82
  · exact closedl83
  · exact closedl84
  · exact closedl85
  · exact closedl86
  · exact closedl87
  · exact closedl88
  · exact closedl89
  · exact closedl90
  · exact closedl91
  · exact closedl92
  · exact closedl93
  · exact closedl94
  · exact closedl95
  · exact closedl96
  · exact closedl97
  · exact closedl98
  · exact closedl99
  · exact closedl100
  · exact closedl101
  · exact closedl102
  · exact closedl103
  · exact closedl104
end Center805
namespace Case511
open Center805
def profiles : List Profile := [
(1023,31,6,[52,137,198,514,792]),
(2047,63,6,[67,104,274,396,1029,1584]),
(32767,511,9,[804,1168,2114,4105,9223,18488,29120]),
(4095,255,8,[259,292,586,1041,1164,2176,2288]),
(4095,255,8,[276,289,521,582,1026,1176,2272]),
(4095,63,6,[168,195,530,780,2053,3120]),
(2047,31,8,[69,145,162,328,1296,1542,1816]),
(4095,31,7,[212,641,1030,2072,2083,3864]),
(65535,255,8,[771,1052,8740,16457,28800,32914,63712]),
(65535,255,8,[771,1052,4644,16457,24736,32914,63712]),
(32767,511,7,[4103,6432,8248,9348,16832,16914]),
(16383,511,8,[1093,1570,2065,2186,4364,8688]),
(4095,255,8,[274,293,513,586,1164,2144,2288]),
(4095,63,7,[515,816,1064,1093,2186,3132]),
(4095,255,8,[263,288,660,1048,1090,2057,2272,3320]),
(2047,63,6,[104,274,396,1029,1584]),
(4095,63,7,[266,420,1029,2096,2115,3640]),
(1023,31,6,[33,52,137,198,514,792]),
(4095,31,7,[67,612,1161,1552,2322,3612]),
(2047,31,6,[138,196,276,1025,1560]),
(4095,31,7,[84,609,1027,2182,2568,3864]),
(2047,63,7,[73,84,296,390,1027,1584,1848]),
(65535,511,8,[1052,2448,2563,16421,24896,32842,61920]),
(2047,127,7,[138,145,261,290,588,1024,1136]),
(1023,63,8,[65,82,132,137,258,292,390,568]),
(4095,255,8,[274,293,513,586,1164,2192,2288]),
(4095,255,8,[273,290,520,581,1158,2144,2296]),
(2047,63,8,[66,104,274,396,1029,1584,2046]),
(4095,63,7,[296,389,1044,1546,2160,4028]),
(65535,511,8,[8217,12608,16482,18576,33156,33832,65016])]
end Case511
namespace Case511
open Board805 Center805 Orbit805
def node : List Nat := [packed11,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1401401401401 64) 0x4014014014014014) 64) 0x14014014fff0000) 64) 0xfff000000fff00) 64) 0x0),packed12,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4204204204204 64) 0x2042042042042042) 64) 0x42042042000fff0) 64) 0xfff00000000) 64) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c 64) 0xc00c00c00c00c0) 64) 0xc00c00c00000000) 64) 0xfffff) 64) 0xffff000000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10110110110110 64) 0x1101101101101101) 64) 0x101101101000000f) 64) 0xff000000000000ff) 64) 0xf000000fff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30030030030030 64) 0x300300300300300) 64) 0x3003003000000000) 64) 0xfffffffff00000) 64) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40040040040040 64) 0x400400400400400) 64) 0x4004004000000000) 64) 0xfff00000) 64) 0xfff000000ffffff),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00fffffff) 64) 0xff00000000000000) 64) 0x0)]
def markers : List Marker := [([0,144,120,12,24,156,167,166,161,160],0),([36,24,96,108,60,72,160,165,164,163,162],1),([24,60,120,36,96,132,72,108,144,167,164,162,160,156,157],2),([120,60,84,48,144,108,72,0,164,163,166,158],3),([48,96,132,60,120,12,36,24,166,162,164,161],4),([132,120,96,84,60,48,167,166,165,164,163,162],5),([48,144,72,36,0,167,162,166,157,160,158],6),([120,0,84,144,108,60,48,72,164,166,158,163],4),([96,84,132,120,48,60,164,167,166,163,162],1),([0,132,120,48,60,156,167,166,163,162],0),([72,60,108,96,24,36,162,165,164,161,160],1),([60,24,120,72,108,144,36,96,132,167,164,160,162,156,158],2),([120,24,84,12,132,96,36,0,164,161,166,157],3),([12,108,144,24,120,48,72,60,166,160,164,163],4),([144,120,108,84,24,12,167,166,165,164,161,160],5),([12,132,36,72,0,167,160,166,158,162,157],6),([120,0,84,132,96,24,12,36,164,166,157,161],4),([108,84,144,120,12,24,164,167,166,161,160],1),([0,120,132,84,96,157,167,166,165,164],0),([108,96,72,60,36,24,164,163,162,161,160],1),([96,36,132,108,72,144,24,60,120,167,162,160,164,157,158],2),([132,36,48,12,120,60,24,0,162,161,166,156],3),([12,72,144,36,132,84,108,96,166,160,162,165],4),([144,132,72,48,36,12,167,166,163,162,161,160],5),([12,120,24,108,0,167,160,166,158,164,156],6),([132,0,48,120,60,36,12,24,162,166,156,161],4),([72,48,144,132,12,36,162,167,166,161,160],1),([36,108,72,24,60,132,144,120,162,160,164,167],4),([72,60,108,96,24,36,162,165,164,161,160],1),([132,120,60,0,48,167,163,162,159,157,156,166],7),([72,60,108,96,24,36,162,165,164,161,160],1),([60,48,36,24,12,132,120,0,163,162,161,167,159,157,156,166],8),([48,60,36,12,24,132,0,120,163,162,161,159,157,167,166,156],9),([36,24,96,108,60,72,160,165,164,163,162],1),([12,48,84,24,60,120,36,96,132,163,165,167,166,164,162],10),([60,48,120,132,84,96,162,167,166,165,164],1),([60,96,120,132,72,108,24,36,144,165,164,162,167,160],11),([132,0,48,120,60,36,12,24,162,166,156,161],4),([0,120,48,60,144,12,24,72,166,156,163,160],12),([60,48,120,132,84,96,162,167,166,165,164],1),([24,60,36,72,96,108,161,163,165,164,160,162],13),([60,24,72,36,108,96,163,161,165,164,162,160],13),([24,60,120,36,132,108,72,144,164,167,162,160],14),([60,48,120,132,84,96,162,167,166,165,164],15),([108,84,144,120,12,24,164,167,166,161,160],1),([36,24,96,60,72,108,161,165,164,163,162,160],16),([0,120,132,84,96,157,167,166,165,164],17),([36,96,24,108,60,72,161,165,163,162,160,164],13),([96,36,108,24,72,60,165,161,163,162,164,160],13),([36,96,132,24,120,72,108,144,162,167,164,160],14),([96,84,132,120,48,60,164,167,166,163,162],15),([72,48,144,132,12,36,162,167,166,161,160],1),([24,36,60,96,108,72,161,163,162,165,164,160],16),([0,132,120,48,60,156,167,166,163,162],17),([24,120,0,12,144,159,156,161,167,158,160,166],18),([120,24,144,12,108,84,167,161,165,164,166,160],13),([72,96,36,60,24,144,132,120,160,162,164,167],4),([132,120,0,60,48,167,159,156,166,163,162],19),([60,72,24,36,108,96,162,161,160,165,164],1),([0,12,24,144,120,159,156,161,167,158,166,160],20),([84,12,24,108,120,144,164,161,160,167,166],21),([24,12,120,144,84,108,160,167,166,165,164],15),([96,84,132,120,48,60,164,167,166,163,162],1),([72,60,108,24,36,96,163,165,164,161,160,162],16),([0,120,144,84,108,158,167,166,165,164],17),([144,132,108,96,84,72,36,48,12,167,165,166,163,161,160,162],22),([132,144,96,108,84,36,72,12,48,167,165,166,161,163,162,160],22),([0,120,132,84,96,157,167,166,165,164],17),([36,12,132,144,48,72,160,167,166,163,162],15),([60,48,120,132,84,96,162,167,166,165,164],1),([108,96,72,36,24,60,165,163,162,161,160,164],16),([0,132,144,48,72,158,167,166,163,162],17),([144,120,72,60,48,108,24,84,12,167,163,166,165,161,160,164],22),([120,144,60,72,48,24,108,12,84,167,163,166,161,165,164,160],22),([0,132,120,48,60,156,167,166,163,162],17),([24,36,72,96,108,161,163,162,160,165,164],19),([72,60,108,96,24,36,162,165,164,161,160],1),([144,120,108,24,12,84,167,165,164,161,160,166],16),([96,60,132,120,108,72,144,164,162,167,158],23),([108,84,72,48,60,144,12,120,24,165,163,164,167,161,160,166],22),([84,108,48,72,60,12,144,24,120,165,163,164,161,167,166,160],22),([48,36,144,84,96,108,162,166,160,165],24),([48,12,84,60,24,120,72,108,144,161,165,167,166,164,160],10),([24,12,120,144,84,108,160,167,166,165,164],1),([24,108,120,144,36,96,60,72,132,165,164,160,167,162],11),([144,0,12,120,24,72,48,60,160,166,156,163],4),([0,120,12,24,132,48,60,36,166,156,161,162],12),([24,12,120,144,84,108,160,167,166,165,164],1),([72,108,60,96,24,36,163,165,161,160,162,164],13),([108,72,96,60,36,24,165,163,161,160,164,162],13),([72,108,144,60,120,36,96,132,160,167,164,162],14),([108,84,144,120,12,24,164,167,166,161,160],15),([36,12,132,144,48,72,160,167,166,163,162],1),([60,72,24,108,96,36,163,161,160,165,164,162],16),([0,144,120,12,24,156,167,166,161,160],17),([60,120,0,48,132,159,156,163,167,157,162,166],18),([120,60,132,48,96,84,167,163,165,164,166,162],13),([36,108,72,24,60,132,144,120,162,160,164,167],4),([144,120,0,24,12,167,159,156,166,161,160],19),([24,36,60,72,96,108,160,163,162,165,164],1),([0,48,60,132,120,159,156,163,167,157,166,162],20),([84,48,60,96,120,132,164,163,162,167,166],21),([72,48,144,132,12,36,162,167,166,161,160],15),([24,12,120,144,84,108,160,167,166,165,164],1),([96,108,36,72,60,24,165,161,160,163,162,164],16),([0,144,132,12,36,157,167,166,161,160],17),([132,120,36,24,12,96,60,84,48,167,161,166,165,163,162,164],22),([120,132,24,36,12,60,96,48,84,167,161,166,163,165,164,162],22),([0,144,120,12,24,156,167,166,161,160],17),([60,72,36,108,96,163,161,160,162,165,164],19),([36,24,96,108,60,72,160,165,164,163,162],1),([132,120,96,60,48,84,167,165,164,163,162,166],16),([108,24,144,120,96,36,132,164,160,167,157],23),([96,84,36,12,24,132,48,120,60,165,161,164,167,163,162,166],22),([84,96,12,36,24,48,132,60,120,165,161,164,163,167,166,162],22),([12,72,132,84,108,96,160,166,162,165],24),([84,12,48,96,36,132,108,72,144,161,163,167,166,162,160],10),([36,12,132,144,48,72,160,167,166,163,162],1),([36,72,132,144,24,60,96,108,120,163,162,160,167,164],11),([144,0,12,132,36,108,84,96,160,166,157,165],4),([0,132,12,36,120,84,96,24,166,157,161,164],12),([36,12,132,144,48,72,160,167,166,163,162],1),([96,132,0,84,120,159,157,165,167,156,164,166],18),([132,96,120,84,60,48,167,165,163,162,166,164],13),([24,72,108,36,96,120,144,132,164,160,162,167],4),([144,132,0,36,12,167,159,157,166,161,160],19),([36,24,96,108,60,72,160,165,164,163,162],1),([0,84,96,120,132,159,157,165,167,156,166,164],20),([48,84,96,60,132,120,162,165,164,167,166],21),([96,108,24,72,60,165,161,160,164,163,162],19),([24,36,60,72,96,108,160,163,162,165,164],1),([120,132,60,96,84,48,167,163,162,165,164,166],16),([72,36,144,132,60,24,120,162,160,167,156],23),([60,48,24,12,36,120,84,132,96,163,161,162,167,165,164,166],22),([48,60,12,24,36,84,120,96,132,163,161,162,165,167,166,164],22),([12,108,120,48,72,60,160,166,164,163],24),([120,24,60,132,36,96,144,72,108,161,163,165,164,162,160],10),([108,96,72,60,36,24,164,163,162,161,160],1),([96,60,36,24,84,48,132,120,12,163,162,164,161,167],11),([108,24,72,60,12,144,120,48,160,164,163,166],25),([60,36,24,0,48,132,120,12,162,156,161,166],26),([72,60,108,96,24,36,162,165,164,161,160],1),([0,24,84,108,120,144,160,165,164,167,166],27),([108,96,72,60,36,24,164,163,162,161,160],1),([108,72,96,60,36,24,160,165,164,163,162,161],28),([132,120,96,84,60,48,166,165,164,163,162],1),([12,24,36,48,84,60,120,96,132,161,163,165,167,166,164,162],29),([60,48,120,132,84,96,162,167,166,165,164],1),([96,36,108,24,72,60,162,165,164,161,160,163],28),([144,120,108,84,24,12,166,165,164,161,160],1),([48,60,72,12,84,24,120,108,144,163,161,165,167,166,164,160],29),([24,12,120,144,84,108,160,167,166,165,164],1),([60,24,72,36,108,96,164,163,162,161,160,165],28),([144,132,72,48,36,12,166,163,162,161,160],1),([84,96,108,12,48,36,132,72,144,165,161,163,167,166,162,160],29),([36,12,132,144,48,72,160,167,166,163,162],1),([84,48,96,60,132,120,166,165,164,163,162,167],28),([72,60,108,96,24,36,162,165,164,161,160],1),([120,132,144,24,60,36,96,72,108,167,161,163,165,164,162,160],29),([108,96,72,60,36,24,164,163,162,161,160],1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem align : scan (fits profiles [] 10) (kidsL 10 node) markers = true := by decide +kernel
theorem source (h : ∀ r ∈ profiles, ¬ feasible r) : ¬ live bopP uopP M60 11 (stock 511) := by
  have e : stock 511 = node.toFinset := by decide +kernel
  rw [e]
  exact useTable (by decide +kernel) (by decide +kernel) align h (by simp)
end Case511
namespace Case511
open Center805 SharpRules805
def bank15 : List Nat := [packed2,packed8,packed3,packed4,packed1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed15 : ¬ feasible (profiles[15]!) :=
  fromCheck (pos := 6) (neg := 5) (src := bank15) (by decide +kernel) (by decide +kernel)
def bank10 : List Nat := [(periodic 54 6 0x3ffff 0x8),(periodic 54 6 0x3f000fc0000000 0xc),(periodic 54 6 0xffffc0000 0x10),(periodic 54 3 0xfc000003f000 0x2),packed54,(periodic 54 6 0x3f000fc0 0x21)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed10 : ¬ feasible (profiles[10]!) :=
  fromCheck (pos := 9) (neg := 6) (src := bank10) (by decide +kernel) (by decide +kernel)
def bank18 : List Nat := [packed50,(periodic 35 7 0x1fc000 0x13),packed51,(periodic 35 7 0x7f0000000 0x30),packed52,packed53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed18 : ¬ feasible (profiles[18]!) :=
  fromCheck (pos := 5) (neg := 7) (src := bank18) (by decide +kernel) (by decide +kernel)
def bank5 : List Nat := [(periodic 36 6 0xfc0fc0000 0x2),(periodic 36 6 0xfff 0x3),(periodic 18 6 0xfc0 0x8),(periodic 36 6 0xfff000 0xc),(periodic 36 6 0x3f03f 0x20),packed49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed5 : ¬ feasible (profiles[5]!) :=
  fromCheck (pos := 6) (neg := 6) (src := bank5) (by decide +kernel) (by decide +kernel)
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank27 : List Nat := [(periodic 30 5 0x3e0 0x1),packed2,packed8,packed3,packed4,packed1,(periodic 30 1 0x3fffffe0 0x1)]
private def stage27 := Board805.expand 7 [bank27]
private def smaller27 := bank27.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_0 : ((stage27.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_4 : ((stage27.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_8 : ((stage27.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_12 : ((stage27.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_16 : ((stage27.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_20 : ((stage27.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_24 : ((stage27.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_28 : ((stage27.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_32 : ((stage27.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_36 : ((stage27.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_40 : ((stage27.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A27_tail : (stage27.drop 44).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A27_full : stage27.all (fun b => !nopt 7 b) = true := (all_step stage27 (fun b => !nopt 7 b) 0 4 A27_0 (all_step stage27 (fun b => !nopt 7 b) 4 4 A27_4 (all_step stage27 (fun b => !nopt 7 b) 8 4 A27_8 (all_step stage27 (fun b => !nopt 7 b) 12 4 A27_12 (all_step stage27 (fun b => !nopt 7 b) 16 4 A27_16 (all_step stage27 (fun b => !nopt 7 b) 20 4 A27_20 (all_step stage27 (fun b => !nopt 7 b) 24 4 A27_24 (all_step stage27 (fun b => !nopt 7 b) 28 4 A27_28 (all_step stage27 (fun b => !nopt 7 b) 32 4 A27_32 (all_step stage27 (fun b => !nopt 7 b) 36 4 A27_36 (all_step stage27 (fun b => !nopt 7 b) 40 4 A27_40 A27_tail)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_0 : ((smaller27.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_8 : ((smaller27.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_16 : ((smaller27.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_24 : ((smaller27.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_32 : ((smaller27.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_40 : ((smaller27.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_48 : ((smaller27.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_56 : ((smaller27.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_64 : ((smaller27.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_72 : ((smaller27.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_80 : ((smaller27.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_88 : ((smaller27.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_96 : ((smaller27.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_104 : ((smaller27.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_112 : ((smaller27.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_120 : ((smaller27.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B27_tail : (smaller27.drop 128).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B27_full : smaller27.all (fun b => !nopt 7 b) = true := (all_step smaller27 (fun b => !nopt 7 b) 0 8 B27_0 (all_step smaller27 (fun b => !nopt 7 b) 8 8 B27_8 (all_step smaller27 (fun b => !nopt 7 b) 16 8 B27_16 (all_step smaller27 (fun b => !nopt 7 b) 24 8 B27_24 (all_step smaller27 (fun b => !nopt 7 b) 32 8 B27_32 (all_step smaller27 (fun b => !nopt 7 b) 40 8 B27_40 (all_step smaller27 (fun b => !nopt 7 b) 48 8 B27_48 (all_step smaller27 (fun b => !nopt 7 b) 56 8 B27_56 (all_step smaller27 (fun b => !nopt 7 b) 64 8 B27_64 (all_step smaller27 (fun b => !nopt 7 b) 72 8 B27_72 (all_step smaller27 (fun b => !nopt 7 b) 80 8 B27_80 (all_step smaller27 (fun b => !nopt 7 b) 88 8 B27_88 (all_step smaller27 (fun b => !nopt 7 b) 96 8 B27_96 (all_step smaller27 (fun b => !nopt 7 b) 104 8 B27_104 (all_step smaller27 (fun b => !nopt 7 b) 112 8 B27_112 (all_step smaller27 (fun b => !nopt 7 b) 120 8 B27_120 B27_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed27 : ¬ feasible (profiles[27]!) := by
  apply fromCheck (pos := 6) (neg := 5) (src := bank27) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank27] (by decide +kernel) A27_full
  have outer : (!nopt 8 bank27) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank27 = true := B27_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank27.Nodup && (!nopt 8 bank27) && Pair805.failAll 7 bank27) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank11 : List Nat := [(periodic 45 5 0x7c0007c1f 0x2),(periodic 45 5 0x3e0003e0 0x3),(periodic 45 5 0x1f0001f 0x4),(periodic 45 5 0xf8000f83e0 0x4),(periodic 45 5 0x1f00000ffc00 0x8),(periodic 45 5 0x1ffffff00000 0x10)]
private def stage11 := Board805.expand 7 [bank11]
private def smaller11 := bank11.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_0 : ((stage11.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_4 : ((stage11.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_8 : ((stage11.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_12 : ((stage11.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_16 : ((stage11.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_20 : ((stage11.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_24 : ((stage11.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_28 : ((stage11.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_32 : ((stage11.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_36 : ((stage11.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_40 : ((stage11.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_44 : ((stage11.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_48 : ((stage11.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_52 : ((stage11.drop 52).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_56 : ((stage11.drop 56).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_60 : ((stage11.drop 60).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A11_tail : (stage11.drop 64).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A11_full : stage11.all (fun b => !nopt 7 b) = true := (all_step stage11 (fun b => !nopt 7 b) 0 4 A11_0 (all_step stage11 (fun b => !nopt 7 b) 4 4 A11_4 (all_step stage11 (fun b => !nopt 7 b) 8 4 A11_8 (all_step stage11 (fun b => !nopt 7 b) 12 4 A11_12 (all_step stage11 (fun b => !nopt 7 b) 16 4 A11_16 (all_step stage11 (fun b => !nopt 7 b) 20 4 A11_20 (all_step stage11 (fun b => !nopt 7 b) 24 4 A11_24 (all_step stage11 (fun b => !nopt 7 b) 28 4 A11_28 (all_step stage11 (fun b => !nopt 7 b) 32 4 A11_32 (all_step stage11 (fun b => !nopt 7 b) 36 4 A11_36 (all_step stage11 (fun b => !nopt 7 b) 40 4 A11_40 (all_step stage11 (fun b => !nopt 7 b) 44 4 A11_44 (all_step stage11 (fun b => !nopt 7 b) 48 4 A11_48 (all_step stage11 (fun b => !nopt 7 b) 52 4 A11_52 (all_step stage11 (fun b => !nopt 7 b) 56 4 A11_56 (all_step stage11 (fun b => !nopt 7 b) 60 4 A11_60 A11_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_0 : ((smaller11.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_8 : ((smaller11.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_16 : ((smaller11.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_24 : ((smaller11.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_32 : ((smaller11.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_40 : ((smaller11.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_48 : ((smaller11.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_56 : ((smaller11.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B11_tail : (smaller11.drop 64).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B11_full : smaller11.all (fun b => !nopt 7 b) = true := (all_step smaller11 (fun b => !nopt 7 b) 0 8 B11_0 (all_step smaller11 (fun b => !nopt 7 b) 8 8 B11_8 (all_step smaller11 (fun b => !nopt 7 b) 16 8 B11_16 (all_step smaller11 (fun b => !nopt 7 b) 24 8 B11_24 (all_step smaller11 (fun b => !nopt 7 b) 32 8 B11_32 (all_step smaller11 (fun b => !nopt 7 b) 40 8 B11_40 (all_step smaller11 (fun b => !nopt 7 b) 48 8 B11_48 (all_step smaller11 (fun b => !nopt 7 b) 56 8 B11_56 B11_tail))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed11 : ¬ feasible (profiles[11]!) := by
  apply fromCheck (pos := 9) (neg := 5) (src := bank11) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank11] (by decide +kernel) A11_full
  have outer : (!nopt 8 bank11) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank11 = true := B11_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank11.Nodup && (!nopt 8 bank11) && Pair805.failAll 7 bank11) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805
def bank23 : List Nat := [(periodic 28 4 0xf0f0 0x1),(periodic 28 4 0xf000f 0x1),(periodic 28 4 0xf0f 0x2),(periodic 28 4 0xf000f0 0x2),packed22,(periodic 1 4 0x0 0x8),packed6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed23 : ¬ feasible (profiles[23]!) :=
  fromCheck (pos := 7) (neg := 4) (src := bank23) (by decide +kernel) (by decide +kernel)
def bank28 : List Nat := [(periodic 36 6 0xfc0fc0000 0x4),(periodic 36 6 0x3f03f 0x6),(periodic 36 6 0x3f03f000 0x10),(periodic 36 6 0xfc0fc0 0x18),(periodic 36 6 0xfff000000 0x21),(periodic 36 6 0xffffff000 0x3e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed28 : ¬ feasible (profiles[28]!) :=
  fromCheck (pos := 6) (neg := 6) (src := bank28) (by decide +kernel) (by decide +kernel)
def bank29 : List Nat := [(periodic 63 7 0x7ffe0007f 0x10),(periodic 63 7 0x7f01fc0000000000 0x18),(periodic 63 7 0x1fff800003f80 0x20),(periodic 63 7 0xfe0007f0000000 0x24),(periodic 63 7 0x7ffe0000001fc000 0x40),(periodic 63 7 0x3f80fe00000 0x42),(periodic 63 7 0x7fffffffffe00000 0x7e)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed29 : ¬ feasible (profiles[29]!) :=
  fromCheck (pos := 9) (neg := 7) (src := bank29) (by decide +kernel) (by decide +kernel)
def bank21 : List Nat := [(periodic 15 5 0x1f 0x1),(periodic 30 5 0x1f07c00 0x1),(periodic 30 5 0x3e0f8000 0x4),(periodic 30 5 0x7fe0 0x6),(periodic 30 5 0x3ff 0x10),packed1,(periodic 30 5 0x3fff8000 0x1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed21 : ¬ feasible (profiles[21]!) :=
  fromCheck (pos := 6) (neg := 5) (src := bank21) (by decide +kernel) (by decide +kernel)
end Case511
namespace Case511
open Center805 SharpRules805
def bank22 : List Nat := [(periodic 63 7 0x7ffffc000 0x2),(periodic 63 7 0x7ffe0007f0000000 0x4),(periodic 63 7 0x3fff 0x5),(periodic 63 7 0x3f8001fc07f 0x20),(periodic 63 7 0x7f01fc0000000000 0x30),(periodic 63 7 0x1fc000fe03f80 0x40),(periodic 63 7 0x7ffffff800000000 0x78)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed22 : ¬ feasible (profiles[22]!) :=
  fromCheck (pos := 9) (neg := 7) (src := bank22) (by decide +kernel) (by decide +kernel)
def bank13 : List Nat := [(periodic 36 6 0xfff 0x8),(periodic 36 6 0xfff000000 0xc),(periodic 36 6 0xfc0fc0000 0x10),(periodic 36 6 0x3f03f 0x11),(periodic 36 6 0xfc0fc0 0x22),(periodic 36 6 0xffffff000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed13 : ¬ feasible (profiles[13]!) :=
  fromCheck (pos := 6) (neg := 6) (src := bank13) (by decide +kernel) (by decide +kernel)
def bank8 : List Nat := [(periodic 64 8 0xffff 0x3),(periodic 64 8 0xffffff0000 0x4),(periodic 64 4 0xff0000ff0000 0x2),(periodic 64 8 0xff0000ff0000ff 0x40),(periodic 64 8 0xff00000000000000 0x70),(periodic 64 8 0xff0000ff0000ff00 0x80),(periodic 64 8 0xffffff0000000000 0xf8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed8 : ¬ feasible (profiles[8]!) :=
  fromCheck (pos := 8) (neg := 8) (src := bank8) (by decide +kernel) (by decide +kernel)
def bank9 : List Nat := [(periodic 64 8 0xffff 0x3),(periodic 64 8 0xffffff0000 0x4),(periodic 64 8 0xff0000ff0000 0x12),(periodic 64 8 0xff0000ff0000ff 0x40),(periodic 64 8 0xff00ff0000000000 0x60),(periodic 64 8 0xff0000ff0000ff00 0x80),(periodic 64 8 0xffffff0000000000 0xf8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed9 : ¬ feasible (profiles[9]!) :=
  fromCheck (pos := 8) (neg := 8) (src := bank9) (by decide +kernel) (by decide +kernel)
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank14 : List Nat := [(periodic 32 4 0xfff 0x1),(periodic 32 4 0xf00000 0x1),(periodic 32 4 0xf00f0f00 0x2),(periodic 32 4 0xff000 0x4),(periodic 32 4 0xf0000f0 0x4),(periodic 32 4 0xf00f 0x8),(periodic 32 4 0xfff00000 0x8),(periodic 32 4 0xfffff000 0xc)]
private def stage14 := Board805.expand 7 [bank14]
private def smaller14 := bank14.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_0 : ((stage14.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_4 : ((stage14.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_8 : ((stage14.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_12 : ((stage14.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_16 : ((stage14.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_20 : ((stage14.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_24 : ((stage14.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_28 : ((stage14.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_32 : ((stage14.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_36 : ((stage14.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_40 : ((stage14.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_44 : ((stage14.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_48 : ((stage14.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A14_tail : (stage14.drop 52).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A14_full : stage14.all (fun b => !nopt 7 b) = true := (all_step stage14 (fun b => !nopt 7 b) 0 4 A14_0 (all_step stage14 (fun b => !nopt 7 b) 4 4 A14_4 (all_step stage14 (fun b => !nopt 7 b) 8 4 A14_8 (all_step stage14 (fun b => !nopt 7 b) 12 4 A14_12 (all_step stage14 (fun b => !nopt 7 b) 16 4 A14_16 (all_step stage14 (fun b => !nopt 7 b) 20 4 A14_20 (all_step stage14 (fun b => !nopt 7 b) 24 4 A14_24 (all_step stage14 (fun b => !nopt 7 b) 28 4 A14_28 (all_step stage14 (fun b => !nopt 7 b) 32 4 A14_32 (all_step stage14 (fun b => !nopt 7 b) 36 4 A14_36 (all_step stage14 (fun b => !nopt 7 b) 40 4 A14_40 (all_step stage14 (fun b => !nopt 7 b) 44 4 A14_44 (all_step stage14 (fun b => !nopt 7 b) 48 4 A14_48 A14_tail)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_0 : ((smaller14.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_8 : ((smaller14.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_16 : ((smaller14.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_24 : ((smaller14.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_32 : ((smaller14.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_40 : ((smaller14.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_48 : ((smaller14.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_56 : ((smaller14.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_64 : ((smaller14.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_72 : ((smaller14.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_80 : ((smaller14.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_88 : ((smaller14.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_96 : ((smaller14.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_104 : ((smaller14.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_112 : ((smaller14.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_120 : ((smaller14.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_128 : ((smaller14.drop 128).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_136 : ((smaller14.drop 136).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_144 : ((smaller14.drop 144).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_152 : ((smaller14.drop 152).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_160 : ((smaller14.drop 160).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_168 : ((smaller14.drop 168).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_176 : ((smaller14.drop 176).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_184 : ((smaller14.drop 184).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_192 : ((smaller14.drop 192).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_200 : ((smaller14.drop 200).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_208 : ((smaller14.drop 208).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_216 : ((smaller14.drop 216).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_224 : ((smaller14.drop 224).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_232 : ((smaller14.drop 232).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_240 : ((smaller14.drop 240).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_248 : ((smaller14.drop 248).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B14_tail : (smaller14.drop 256).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B14_full : smaller14.all (fun b => !nopt 7 b) = true := (all_step smaller14 (fun b => !nopt 7 b) 0 8 B14_0 (all_step smaller14 (fun b => !nopt 7 b) 8 8 B14_8 (all_step smaller14 (fun b => !nopt 7 b) 16 8 B14_16 (all_step smaller14 (fun b => !nopt 7 b) 24 8 B14_24 (all_step smaller14 (fun b => !nopt 7 b) 32 8 B14_32 (all_step smaller14 (fun b => !nopt 7 b) 40 8 B14_40 (all_step smaller14 (fun b => !nopt 7 b) 48 8 B14_48 (all_step smaller14 (fun b => !nopt 7 b) 56 8 B14_56 (all_step smaller14 (fun b => !nopt 7 b) 64 8 B14_64 (all_step smaller14 (fun b => !nopt 7 b) 72 8 B14_72 (all_step smaller14 (fun b => !nopt 7 b) 80 8 B14_80 (all_step smaller14 (fun b => !nopt 7 b) 88 8 B14_88 (all_step smaller14 (fun b => !nopt 7 b) 96 8 B14_96 (all_step smaller14 (fun b => !nopt 7 b) 104 8 B14_104 (all_step smaller14 (fun b => !nopt 7 b) 112 8 B14_112 (all_step smaller14 (fun b => !nopt 7 b) 120 8 B14_120 (all_step smaller14 (fun b => !nopt 7 b) 128 8 B14_128 (all_step smaller14 (fun b => !nopt 7 b) 136 8 B14_136 (all_step smaller14 (fun b => !nopt 7 b) 144 8 B14_144 (all_step smaller14 (fun b => !nopt 7 b) 152 8 B14_152 (all_step smaller14 (fun b => !nopt 7 b) 160 8 B14_160 (all_step smaller14 (fun b => !nopt 7 b) 168 8 B14_168 (all_step smaller14 (fun b => !nopt 7 b) 176 8 B14_176 (all_step smaller14 (fun b => !nopt 7 b) 184 8 B14_184 (all_step smaller14 (fun b => !nopt 7 b) 192 8 B14_192 (all_step smaller14 (fun b => !nopt 7 b) 200 8 B14_200 (all_step smaller14 (fun b => !nopt 7 b) 208 8 B14_208 (all_step smaller14 (fun b => !nopt 7 b) 216 8 B14_216 (all_step smaller14 (fun b => !nopt 7 b) 224 8 B14_224 (all_step smaller14 (fun b => !nopt 7 b) 232 8 B14_232 (all_step smaller14 (fun b => !nopt 7 b) 240 8 B14_240 (all_step smaller14 (fun b => !nopt 7 b) 248 8 B14_248 B14_tail))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed14 : ¬ feasible (profiles[14]!) := by
  apply fromCheck (pos := 8) (neg := 4) (src := bank14) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank14] (by decide +kernel) A14_full
  have outer : (!nopt 8 bank14) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank14 = true := B14_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank14.Nodup && (!nopt 8 bank14) && Pair805.failAll 7 bank14) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank6 : List Nat := [(periodic 30 6 0x3f03f 0x2),(periodic 30 6 0x3f00003f 0x4),(periodic 30 6 0xfc0 0x5),(periodic 30 6 0xfc0000 0xa),(periodic 30 6 0x3f000000 0x28),(periodic 30 6 0x3ffc0 0x30),packed21]
private def stage6 := Board805.expand 7 [bank6]
private def smaller6 := bank6.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_0 : ((stage6.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_4 : ((stage6.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_8 : ((stage6.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_12 : ((stage6.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_16 : ((stage6.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_20 : ((stage6.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_24 : ((stage6.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_28 : ((stage6.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_32 : ((stage6.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_36 : ((stage6.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_40 : ((stage6.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_44 : ((stage6.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_48 : ((stage6.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_52 : ((stage6.drop 52).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_56 : ((stage6.drop 56).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A6_tail : (stage6.drop 60).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A6_full : stage6.all (fun b => !nopt 7 b) = true := (all_step stage6 (fun b => !nopt 7 b) 0 4 A6_0 (all_step stage6 (fun b => !nopt 7 b) 4 4 A6_4 (all_step stage6 (fun b => !nopt 7 b) 8 4 A6_8 (all_step stage6 (fun b => !nopt 7 b) 12 4 A6_12 (all_step stage6 (fun b => !nopt 7 b) 16 4 A6_16 (all_step stage6 (fun b => !nopt 7 b) 20 4 A6_20 (all_step stage6 (fun b => !nopt 7 b) 24 4 A6_24 (all_step stage6 (fun b => !nopt 7 b) 28 4 A6_28 (all_step stage6 (fun b => !nopt 7 b) 32 4 A6_32 (all_step stage6 (fun b => !nopt 7 b) 36 4 A6_36 (all_step stage6 (fun b => !nopt 7 b) 40 4 A6_40 (all_step stage6 (fun b => !nopt 7 b) 44 4 A6_44 (all_step stage6 (fun b => !nopt 7 b) 48 4 A6_48 (all_step stage6 (fun b => !nopt 7 b) 52 4 A6_52 (all_step stage6 (fun b => !nopt 7 b) 56 4 A6_56 A6_tail)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_0 : ((smaller6.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_8 : ((smaller6.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_16 : ((smaller6.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_24 : ((smaller6.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_32 : ((smaller6.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_40 : ((smaller6.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_48 : ((smaller6.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_56 : ((smaller6.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_64 : ((smaller6.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_72 : ((smaller6.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_80 : ((smaller6.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_88 : ((smaller6.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_96 : ((smaller6.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_104 : ((smaller6.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_112 : ((smaller6.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_120 : ((smaller6.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B6_tail : (smaller6.drop 128).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B6_full : smaller6.all (fun b => !nopt 7 b) = true := (all_step smaller6 (fun b => !nopt 7 b) 0 8 B6_0 (all_step smaller6 (fun b => !nopt 7 b) 8 8 B6_8 (all_step smaller6 (fun b => !nopt 7 b) 16 8 B6_16 (all_step smaller6 (fun b => !nopt 7 b) 24 8 B6_24 (all_step smaller6 (fun b => !nopt 7 b) 32 8 B6_32 (all_step smaller6 (fun b => !nopt 7 b) 40 8 B6_40 (all_step smaller6 (fun b => !nopt 7 b) 48 8 B6_48 (all_step smaller6 (fun b => !nopt 7 b) 56 8 B6_56 (all_step smaller6 (fun b => !nopt 7 b) 64 8 B6_64 (all_step smaller6 (fun b => !nopt 7 b) 72 8 B6_72 (all_step smaller6 (fun b => !nopt 7 b) 80 8 B6_80 (all_step smaller6 (fun b => !nopt 7 b) 88 8 B6_88 (all_step smaller6 (fun b => !nopt 7 b) 96 8 B6_96 (all_step smaller6 (fun b => !nopt 7 b) 104 8 B6_104 (all_step smaller6 (fun b => !nopt 7 b) 112 8 B6_112 (all_step smaller6 (fun b => !nopt 7 b) 120 8 B6_120 B6_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed6 : ¬ feasible (profiles[6]!) := by
  apply fromCheck (pos := 5) (neg := 6) (src := bank6) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank6] (by decide +kernel) A6_full
  have outer : (!nopt 8 bank6) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank6 = true := B6_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank6.Nodup && (!nopt 8 bank6) && Pair805.failAll 7 bank6) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank24 : List Nat := [(periodic 24 4 0xf 0x1),(periodic 12 4 0xf0 0x1),(periodic 24 4 0xf00 0x2),(periodic 12 4 0xf 0x2),(periodic 24 4 0xf0 0x4),(periodic 12 4 0xf00 0x4),(periodic 24 4 0xff0 0x6),(periodic 24 4 0xfff000 0x8)]
private def stage24 := Board805.expand 7 [bank24]
private def smaller24 := bank24.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_0 : ((stage24.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_4 : ((stage24.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_8 : ((stage24.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_12 : ((stage24.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_16 : ((stage24.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_20 : ((stage24.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_24 : ((stage24.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_28 : ((stage24.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_32 : ((stage24.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_36 : ((stage24.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_40 : ((stage24.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_44 : ((stage24.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_48 : ((stage24.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A24_tail : (stage24.drop 52).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A24_full : stage24.all (fun b => !nopt 7 b) = true := (all_step stage24 (fun b => !nopt 7 b) 0 4 A24_0 (all_step stage24 (fun b => !nopt 7 b) 4 4 A24_4 (all_step stage24 (fun b => !nopt 7 b) 8 4 A24_8 (all_step stage24 (fun b => !nopt 7 b) 12 4 A24_12 (all_step stage24 (fun b => !nopt 7 b) 16 4 A24_16 (all_step stage24 (fun b => !nopt 7 b) 20 4 A24_20 (all_step stage24 (fun b => !nopt 7 b) 24 4 A24_24 (all_step stage24 (fun b => !nopt 7 b) 28 4 A24_28 (all_step stage24 (fun b => !nopt 7 b) 32 4 A24_32 (all_step stage24 (fun b => !nopt 7 b) 36 4 A24_36 (all_step stage24 (fun b => !nopt 7 b) 40 4 A24_40 (all_step stage24 (fun b => !nopt 7 b) 44 4 A24_44 (all_step stage24 (fun b => !nopt 7 b) 48 4 A24_48 A24_tail)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_0 : ((smaller24.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_8 : ((smaller24.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_16 : ((smaller24.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_24 : ((smaller24.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_32 : ((smaller24.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_40 : ((smaller24.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_48 : ((smaller24.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_56 : ((smaller24.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_64 : ((smaller24.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_72 : ((smaller24.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_80 : ((smaller24.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_88 : ((smaller24.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_96 : ((smaller24.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_104 : ((smaller24.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_112 : ((smaller24.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_120 : ((smaller24.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_128 : ((smaller24.drop 128).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_136 : ((smaller24.drop 136).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_144 : ((smaller24.drop 144).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_152 : ((smaller24.drop 152).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_160 : ((smaller24.drop 160).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_168 : ((smaller24.drop 168).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_176 : ((smaller24.drop 176).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_184 : ((smaller24.drop 184).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_192 : ((smaller24.drop 192).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_200 : ((smaller24.drop 200).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_208 : ((smaller24.drop 208).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_216 : ((smaller24.drop 216).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_224 : ((smaller24.drop 224).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_232 : ((smaller24.drop 232).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_240 : ((smaller24.drop 240).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_248 : ((smaller24.drop 248).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B24_tail : (smaller24.drop 256).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B24_full : smaller24.all (fun b => !nopt 7 b) = true := (all_step smaller24 (fun b => !nopt 7 b) 0 8 B24_0 (all_step smaller24 (fun b => !nopt 7 b) 8 8 B24_8 (all_step smaller24 (fun b => !nopt 7 b) 16 8 B24_16 (all_step smaller24 (fun b => !nopt 7 b) 24 8 B24_24 (all_step smaller24 (fun b => !nopt 7 b) 32 8 B24_32 (all_step smaller24 (fun b => !nopt 7 b) 40 8 B24_40 (all_step smaller24 (fun b => !nopt 7 b) 48 8 B24_48 (all_step smaller24 (fun b => !nopt 7 b) 56 8 B24_56 (all_step smaller24 (fun b => !nopt 7 b) 64 8 B24_64 (all_step smaller24 (fun b => !nopt 7 b) 72 8 B24_72 (all_step smaller24 (fun b => !nopt 7 b) 80 8 B24_80 (all_step smaller24 (fun b => !nopt 7 b) 88 8 B24_88 (all_step smaller24 (fun b => !nopt 7 b) 96 8 B24_96 (all_step smaller24 (fun b => !nopt 7 b) 104 8 B24_104 (all_step smaller24 (fun b => !nopt 7 b) 112 8 B24_112 (all_step smaller24 (fun b => !nopt 7 b) 120 8 B24_120 (all_step smaller24 (fun b => !nopt 7 b) 128 8 B24_128 (all_step smaller24 (fun b => !nopt 7 b) 136 8 B24_136 (all_step smaller24 (fun b => !nopt 7 b) 144 8 B24_144 (all_step smaller24 (fun b => !nopt 7 b) 152 8 B24_152 (all_step smaller24 (fun b => !nopt 7 b) 160 8 B24_160 (all_step smaller24 (fun b => !nopt 7 b) 168 8 B24_168 (all_step smaller24 (fun b => !nopt 7 b) 176 8 B24_176 (all_step smaller24 (fun b => !nopt 7 b) 184 8 B24_184 (all_step smaller24 (fun b => !nopt 7 b) 192 8 B24_192 (all_step smaller24 (fun b => !nopt 7 b) 200 8 B24_200 (all_step smaller24 (fun b => !nopt 7 b) 208 8 B24_208 (all_step smaller24 (fun b => !nopt 7 b) 216 8 B24_216 (all_step smaller24 (fun b => !nopt 7 b) 224 8 B24_224 (all_step smaller24 (fun b => !nopt 7 b) 232 8 B24_232 (all_step smaller24 (fun b => !nopt 7 b) 240 8 B24_240 (all_step smaller24 (fun b => !nopt 7 b) 248 8 B24_248 B24_tail))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed24 : ¬ feasible (profiles[24]!) := by
  apply fromCheck (pos := 6) (neg := 4) (src := bank24) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank24] (by decide +kernel) A24_full
  have outer : (!nopt 8 bank24) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank24 = true := B24_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank24.Nodup && (!nopt 8 bank24) && Pair805.failAll 7 bank24) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank4 : List Nat := [(periodic 32 4 0xf0f00 0x1),(periodic 32 4 0xf0000f 0x1),(periodic 32 4 0xf00f 0x2),(periodic 32 4 0xf000ff0 0x2),(periodic 32 4 0xf0 0x4),(periodic 32 4 0xf00ff000 0x4),(periodic 32 4 0xfff00000 0x8)]
private def stage4 := Board805.expand 7 [bank4]
private def smaller4 := bank4.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_0 : ((stage4.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_4 : ((stage4.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_8 : ((stage4.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_12 : ((stage4.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_16 : ((stage4.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_20 : ((stage4.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_24 : ((stage4.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_28 : ((stage4.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_32 : ((stage4.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_36 : ((stage4.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_40 : ((stage4.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_44 : ((stage4.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_48 : ((stage4.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_52 : ((stage4.drop 52).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_56 : ((stage4.drop 56).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_60 : ((stage4.drop 60).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_64 : ((stage4.drop 64).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_68 : ((stage4.drop 68).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_72 : ((stage4.drop 72).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_76 : ((stage4.drop 76).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_80 : ((stage4.drop 80).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_84 : ((stage4.drop 84).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A4_tail : (stage4.drop 88).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A4_full : stage4.all (fun b => !nopt 7 b) = true := (all_step stage4 (fun b => !nopt 7 b) 0 4 A4_0 (all_step stage4 (fun b => !nopt 7 b) 4 4 A4_4 (all_step stage4 (fun b => !nopt 7 b) 8 4 A4_8 (all_step stage4 (fun b => !nopt 7 b) 12 4 A4_12 (all_step stage4 (fun b => !nopt 7 b) 16 4 A4_16 (all_step stage4 (fun b => !nopt 7 b) 20 4 A4_20 (all_step stage4 (fun b => !nopt 7 b) 24 4 A4_24 (all_step stage4 (fun b => !nopt 7 b) 28 4 A4_28 (all_step stage4 (fun b => !nopt 7 b) 32 4 A4_32 (all_step stage4 (fun b => !nopt 7 b) 36 4 A4_36 (all_step stage4 (fun b => !nopt 7 b) 40 4 A4_40 (all_step stage4 (fun b => !nopt 7 b) 44 4 A4_44 (all_step stage4 (fun b => !nopt 7 b) 48 4 A4_48 (all_step stage4 (fun b => !nopt 7 b) 52 4 A4_52 (all_step stage4 (fun b => !nopt 7 b) 56 4 A4_56 (all_step stage4 (fun b => !nopt 7 b) 60 4 A4_60 (all_step stage4 (fun b => !nopt 7 b) 64 4 A4_64 (all_step stage4 (fun b => !nopt 7 b) 68 4 A4_68 (all_step stage4 (fun b => !nopt 7 b) 72 4 A4_72 (all_step stage4 (fun b => !nopt 7 b) 76 4 A4_76 (all_step stage4 (fun b => !nopt 7 b) 80 4 A4_80 (all_step stage4 (fun b => !nopt 7 b) 84 4 A4_84 A4_tail))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_0 : ((smaller4.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_8 : ((smaller4.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_16 : ((smaller4.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_24 : ((smaller4.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_32 : ((smaller4.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_40 : ((smaller4.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_48 : ((smaller4.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_56 : ((smaller4.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_64 : ((smaller4.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_72 : ((smaller4.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_80 : ((smaller4.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_88 : ((smaller4.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_96 : ((smaller4.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_104 : ((smaller4.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_112 : ((smaller4.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_120 : ((smaller4.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B4_tail : (smaller4.drop 128).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B4_full : smaller4.all (fun b => !nopt 7 b) = true := (all_step smaller4 (fun b => !nopt 7 b) 0 8 B4_0 (all_step smaller4 (fun b => !nopt 7 b) 8 8 B4_8 (all_step smaller4 (fun b => !nopt 7 b) 16 8 B4_16 (all_step smaller4 (fun b => !nopt 7 b) 24 8 B4_24 (all_step smaller4 (fun b => !nopt 7 b) 32 8 B4_32 (all_step smaller4 (fun b => !nopt 7 b) 40 8 B4_40 (all_step smaller4 (fun b => !nopt 7 b) 48 8 B4_48 (all_step smaller4 (fun b => !nopt 7 b) 56 8 B4_56 (all_step smaller4 (fun b => !nopt 7 b) 64 8 B4_64 (all_step smaller4 (fun b => !nopt 7 b) 72 8 B4_72 (all_step smaller4 (fun b => !nopt 7 b) 80 8 B4_80 (all_step smaller4 (fun b => !nopt 7 b) 88 8 B4_88 (all_step smaller4 (fun b => !nopt 7 b) 96 8 B4_96 (all_step smaller4 (fun b => !nopt 7 b) 104 8 B4_104 (all_step smaller4 (fun b => !nopt 7 b) 112 8 B4_112 (all_step smaller4 (fun b => !nopt 7 b) 120 8 B4_120 B4_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed4 : ¬ feasible (profiles[4]!) := by
  apply fromCheck (pos := 8) (neg := 4) (src := bank4) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank4] (by decide +kernel) A4_full
  have outer : (!nopt 8 bank4) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank4 = true := B4_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank4.Nodup && (!nopt 8 bank4) && Pair805.failAll 7 bank4) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank3 : List Nat := [(periodic 32 4 0xff 0x1),(periodic 32 4 0xf00f00 0x1),packed55,(periodic 16 4 0xf 0x4),packed56,(periodic 32 4 0xf0000000 0x8),packed57]
private def stage3 := Board805.expand 7 [bank3]
private def smaller3 := bank3.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_0 : ((stage3.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_4 : ((stage3.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_8 : ((stage3.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_12 : ((stage3.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_16 : ((stage3.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_20 : ((stage3.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_24 : ((stage3.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_28 : ((stage3.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_32 : ((stage3.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_36 : ((stage3.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_40 : ((stage3.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_44 : ((stage3.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_48 : ((stage3.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_52 : ((stage3.drop 52).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_56 : ((stage3.drop 56).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_60 : ((stage3.drop 60).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_64 : ((stage3.drop 64).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_68 : ((stage3.drop 68).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_72 : ((stage3.drop 72).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_76 : ((stage3.drop 76).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_80 : ((stage3.drop 80).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_84 : ((stage3.drop 84).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A3_tail : (stage3.drop 88).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A3_full : stage3.all (fun b => !nopt 7 b) = true := (all_step stage3 (fun b => !nopt 7 b) 0 4 A3_0 (all_step stage3 (fun b => !nopt 7 b) 4 4 A3_4 (all_step stage3 (fun b => !nopt 7 b) 8 4 A3_8 (all_step stage3 (fun b => !nopt 7 b) 12 4 A3_12 (all_step stage3 (fun b => !nopt 7 b) 16 4 A3_16 (all_step stage3 (fun b => !nopt 7 b) 20 4 A3_20 (all_step stage3 (fun b => !nopt 7 b) 24 4 A3_24 (all_step stage3 (fun b => !nopt 7 b) 28 4 A3_28 (all_step stage3 (fun b => !nopt 7 b) 32 4 A3_32 (all_step stage3 (fun b => !nopt 7 b) 36 4 A3_36 (all_step stage3 (fun b => !nopt 7 b) 40 4 A3_40 (all_step stage3 (fun b => !nopt 7 b) 44 4 A3_44 (all_step stage3 (fun b => !nopt 7 b) 48 4 A3_48 (all_step stage3 (fun b => !nopt 7 b) 52 4 A3_52 (all_step stage3 (fun b => !nopt 7 b) 56 4 A3_56 (all_step stage3 (fun b => !nopt 7 b) 60 4 A3_60 (all_step stage3 (fun b => !nopt 7 b) 64 4 A3_64 (all_step stage3 (fun b => !nopt 7 b) 68 4 A3_68 (all_step stage3 (fun b => !nopt 7 b) 72 4 A3_72 (all_step stage3 (fun b => !nopt 7 b) 76 4 A3_76 (all_step stage3 (fun b => !nopt 7 b) 80 4 A3_80 (all_step stage3 (fun b => !nopt 7 b) 84 4 A3_84 A3_tail))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_0 : ((smaller3.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_8 : ((smaller3.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_16 : ((smaller3.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_24 : ((smaller3.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_32 : ((smaller3.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_40 : ((smaller3.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_48 : ((smaller3.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_56 : ((smaller3.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_64 : ((smaller3.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_72 : ((smaller3.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_80 : ((smaller3.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_88 : ((smaller3.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_96 : ((smaller3.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_104 : ((smaller3.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_112 : ((smaller3.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_120 : ((smaller3.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B3_tail : (smaller3.drop 128).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B3_full : smaller3.all (fun b => !nopt 7 b) = true := (all_step smaller3 (fun b => !nopt 7 b) 0 8 B3_0 (all_step smaller3 (fun b => !nopt 7 b) 8 8 B3_8 (all_step smaller3 (fun b => !nopt 7 b) 16 8 B3_16 (all_step smaller3 (fun b => !nopt 7 b) 24 8 B3_24 (all_step smaller3 (fun b => !nopt 7 b) 32 8 B3_32 (all_step smaller3 (fun b => !nopt 7 b) 40 8 B3_40 (all_step smaller3 (fun b => !nopt 7 b) 48 8 B3_48 (all_step smaller3 (fun b => !nopt 7 b) 56 8 B3_56 (all_step smaller3 (fun b => !nopt 7 b) 64 8 B3_64 (all_step smaller3 (fun b => !nopt 7 b) 72 8 B3_72 (all_step smaller3 (fun b => !nopt 7 b) 80 8 B3_80 (all_step smaller3 (fun b => !nopt 7 b) 88 8 B3_88 (all_step smaller3 (fun b => !nopt 7 b) 96 8 B3_96 (all_step smaller3 (fun b => !nopt 7 b) 104 8 B3_104 (all_step smaller3 (fun b => !nopt 7 b) 112 8 B3_112 (all_step smaller3 (fun b => !nopt 7 b) 120 8 B3_120 B3_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed3 : ¬ feasible (profiles[3]!) := by
  apply fromCheck (pos := 8) (neg := 4) (src := bank3) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank3] (by decide +kernel) A3_full
  have outer : (!nopt 8 bank3) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank3 = true := B3_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank3.Nodup && (!nopt 8 bank3) && Pair805.failAll 7 bank3) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank25 : List Nat := [(periodic 32 4 0xf00f0 0x1),(periodic 32 4 0xf00f0f 0x1),(periodic 32 4 0xf 0x2),packed55,packed56,(periodic 32 4 0xf00f0000 0x8),packed57]
private def stage25 := Board805.expand 7 [bank25]
private def smaller25 := bank25.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_0 : ((stage25.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_4 : ((stage25.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_8 : ((stage25.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_12 : ((stage25.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_16 : ((stage25.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_20 : ((stage25.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_24 : ((stage25.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_28 : ((stage25.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_32 : ((stage25.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_36 : ((stage25.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_40 : ((stage25.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_44 : ((stage25.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_48 : ((stage25.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_52 : ((stage25.drop 52).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_56 : ((stage25.drop 56).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_60 : ((stage25.drop 60).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_64 : ((stage25.drop 64).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_68 : ((stage25.drop 68).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_72 : ((stage25.drop 72).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_76 : ((stage25.drop 76).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_80 : ((stage25.drop 80).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A25_tail : (stage25.drop 84).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A25_full : stage25.all (fun b => !nopt 7 b) = true := (all_step stage25 (fun b => !nopt 7 b) 0 4 A25_0 (all_step stage25 (fun b => !nopt 7 b) 4 4 A25_4 (all_step stage25 (fun b => !nopt 7 b) 8 4 A25_8 (all_step stage25 (fun b => !nopt 7 b) 12 4 A25_12 (all_step stage25 (fun b => !nopt 7 b) 16 4 A25_16 (all_step stage25 (fun b => !nopt 7 b) 20 4 A25_20 (all_step stage25 (fun b => !nopt 7 b) 24 4 A25_24 (all_step stage25 (fun b => !nopt 7 b) 28 4 A25_28 (all_step stage25 (fun b => !nopt 7 b) 32 4 A25_32 (all_step stage25 (fun b => !nopt 7 b) 36 4 A25_36 (all_step stage25 (fun b => !nopt 7 b) 40 4 A25_40 (all_step stage25 (fun b => !nopt 7 b) 44 4 A25_44 (all_step stage25 (fun b => !nopt 7 b) 48 4 A25_48 (all_step stage25 (fun b => !nopt 7 b) 52 4 A25_52 (all_step stage25 (fun b => !nopt 7 b) 56 4 A25_56 (all_step stage25 (fun b => !nopt 7 b) 60 4 A25_60 (all_step stage25 (fun b => !nopt 7 b) 64 4 A25_64 (all_step stage25 (fun b => !nopt 7 b) 68 4 A25_68 (all_step stage25 (fun b => !nopt 7 b) 72 4 A25_72 (all_step stage25 (fun b => !nopt 7 b) 76 4 A25_76 (all_step stage25 (fun b => !nopt 7 b) 80 4 A25_80 A25_tail)))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_0 : ((smaller25.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_8 : ((smaller25.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_16 : ((smaller25.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_24 : ((smaller25.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_32 : ((smaller25.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_40 : ((smaller25.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_48 : ((smaller25.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_56 : ((smaller25.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_64 : ((smaller25.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_72 : ((smaller25.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_80 : ((smaller25.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_88 : ((smaller25.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_96 : ((smaller25.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_104 : ((smaller25.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_112 : ((smaller25.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_120 : ((smaller25.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B25_tail : (smaller25.drop 128).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B25_full : smaller25.all (fun b => !nopt 7 b) = true := (all_step smaller25 (fun b => !nopt 7 b) 0 8 B25_0 (all_step smaller25 (fun b => !nopt 7 b) 8 8 B25_8 (all_step smaller25 (fun b => !nopt 7 b) 16 8 B25_16 (all_step smaller25 (fun b => !nopt 7 b) 24 8 B25_24 (all_step smaller25 (fun b => !nopt 7 b) 32 8 B25_32 (all_step smaller25 (fun b => !nopt 7 b) 40 8 B25_40 (all_step smaller25 (fun b => !nopt 7 b) 48 8 B25_48 (all_step smaller25 (fun b => !nopt 7 b) 56 8 B25_56 (all_step smaller25 (fun b => !nopt 7 b) 64 8 B25_64 (all_step smaller25 (fun b => !nopt 7 b) 72 8 B25_72 (all_step smaller25 (fun b => !nopt 7 b) 80 8 B25_80 (all_step smaller25 (fun b => !nopt 7 b) 88 8 B25_88 (all_step smaller25 (fun b => !nopt 7 b) 96 8 B25_96 (all_step smaller25 (fun b => !nopt 7 b) 104 8 B25_104 (all_step smaller25 (fun b => !nopt 7 b) 112 8 B25_112 (all_step smaller25 (fun b => !nopt 7 b) 120 8 B25_120 B25_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed25 : ¬ feasible (profiles[25]!) := by
  apply fromCheck (pos := 8) (neg := 4) (src := bank25) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank25] (by decide +kernel) A25_full
  have outer : (!nopt 8 bank25) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank25 = true := B25_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank25.Nodup && (!nopt 8 bank25) && Pair805.failAll 7 bank25) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank12 : List Nat := [(periodic 32 4 0xf00f0 0x1),(periodic 32 4 0xf00f0f 0x1),(periodic 32 4 0xf 0x2),packed55,packed56,(periodic 32 4 0xff00000 0x8),packed57]
private def stage12 := Board805.expand 7 [bank12]
private def smaller12 := bank12.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_0 : ((stage12.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_4 : ((stage12.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_8 : ((stage12.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_12 : ((stage12.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_16 : ((stage12.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_20 : ((stage12.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_24 : ((stage12.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_28 : ((stage12.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_32 : ((stage12.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_36 : ((stage12.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_40 : ((stage12.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_44 : ((stage12.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_48 : ((stage12.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_52 : ((stage12.drop 52).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_56 : ((stage12.drop 56).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_60 : ((stage12.drop 60).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_64 : ((stage12.drop 64).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_68 : ((stage12.drop 68).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_72 : ((stage12.drop 72).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_76 : ((stage12.drop 76).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_80 : ((stage12.drop 80).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_84 : ((stage12.drop 84).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A12_tail : (stage12.drop 88).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A12_full : stage12.all (fun b => !nopt 7 b) = true := (all_step stage12 (fun b => !nopt 7 b) 0 4 A12_0 (all_step stage12 (fun b => !nopt 7 b) 4 4 A12_4 (all_step stage12 (fun b => !nopt 7 b) 8 4 A12_8 (all_step stage12 (fun b => !nopt 7 b) 12 4 A12_12 (all_step stage12 (fun b => !nopt 7 b) 16 4 A12_16 (all_step stage12 (fun b => !nopt 7 b) 20 4 A12_20 (all_step stage12 (fun b => !nopt 7 b) 24 4 A12_24 (all_step stage12 (fun b => !nopt 7 b) 28 4 A12_28 (all_step stage12 (fun b => !nopt 7 b) 32 4 A12_32 (all_step stage12 (fun b => !nopt 7 b) 36 4 A12_36 (all_step stage12 (fun b => !nopt 7 b) 40 4 A12_40 (all_step stage12 (fun b => !nopt 7 b) 44 4 A12_44 (all_step stage12 (fun b => !nopt 7 b) 48 4 A12_48 (all_step stage12 (fun b => !nopt 7 b) 52 4 A12_52 (all_step stage12 (fun b => !nopt 7 b) 56 4 A12_56 (all_step stage12 (fun b => !nopt 7 b) 60 4 A12_60 (all_step stage12 (fun b => !nopt 7 b) 64 4 A12_64 (all_step stage12 (fun b => !nopt 7 b) 68 4 A12_68 (all_step stage12 (fun b => !nopt 7 b) 72 4 A12_72 (all_step stage12 (fun b => !nopt 7 b) 76 4 A12_76 (all_step stage12 (fun b => !nopt 7 b) 80 4 A12_80 (all_step stage12 (fun b => !nopt 7 b) 84 4 A12_84 A12_tail))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_0 : ((smaller12.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_8 : ((smaller12.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_16 : ((smaller12.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_24 : ((smaller12.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_32 : ((smaller12.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_40 : ((smaller12.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_48 : ((smaller12.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_56 : ((smaller12.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_64 : ((smaller12.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_72 : ((smaller12.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_80 : ((smaller12.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_88 : ((smaller12.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_96 : ((smaller12.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_104 : ((smaller12.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_112 : ((smaller12.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_120 : ((smaller12.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B12_tail : (smaller12.drop 128).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B12_full : smaller12.all (fun b => !nopt 7 b) = true := (all_step smaller12 (fun b => !nopt 7 b) 0 8 B12_0 (all_step smaller12 (fun b => !nopt 7 b) 8 8 B12_8 (all_step smaller12 (fun b => !nopt 7 b) 16 8 B12_16 (all_step smaller12 (fun b => !nopt 7 b) 24 8 B12_24 (all_step smaller12 (fun b => !nopt 7 b) 32 8 B12_32 (all_step smaller12 (fun b => !nopt 7 b) 40 8 B12_40 (all_step smaller12 (fun b => !nopt 7 b) 48 8 B12_48 (all_step smaller12 (fun b => !nopt 7 b) 56 8 B12_56 (all_step smaller12 (fun b => !nopt 7 b) 64 8 B12_64 (all_step smaller12 (fun b => !nopt 7 b) 72 8 B12_72 (all_step smaller12 (fun b => !nopt 7 b) 80 8 B12_80 (all_step smaller12 (fun b => !nopt 7 b) 88 8 B12_88 (all_step smaller12 (fun b => !nopt 7 b) 96 8 B12_96 (all_step smaller12 (fun b => !nopt 7 b) 104 8 B12_104 (all_step smaller12 (fun b => !nopt 7 b) 112 8 B12_112 (all_step smaller12 (fun b => !nopt 7 b) 120 8 B12_120 B12_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed12 : ¬ feasible (profiles[12]!) := by
  apply fromCheck (pos := 8) (neg := 4) (src := bank12) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank12] (by decide +kernel) A12_full
  have outer : (!nopt 8 bank12) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank12 = true := B12_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank12.Nodup && (!nopt 8 bank12) && Pair805.failAll 7 bank12) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank26 : List Nat := [(periodic 16 4 0xf 0x1),(periodic 16 4 0xf0 0x1),(periodic 32 4 0xf000 0x2),(periodic 32 4 0xf000f0f 0x2),(periodic 32 4 0xf0000ff0 0x4),(periodic 32 4 0xff00000 0x8),(periodic 32 4 0xfffff000 0x8)]
private def stage26 := Board805.expand 7 [bank26]
private def smaller26 := bank26.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_0 : ((stage26.drop 0).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_4 : ((stage26.drop 4).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_8 : ((stage26.drop 8).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_12 : ((stage26.drop 12).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_16 : ((stage26.drop 16).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_20 : ((stage26.drop 20).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_24 : ((stage26.drop 24).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_28 : ((stage26.drop 28).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_32 : ((stage26.drop 32).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_36 : ((stage26.drop 36).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_40 : ((stage26.drop 40).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_44 : ((stage26.drop 44).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_48 : ((stage26.drop 48).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_52 : ((stage26.drop 52).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_56 : ((stage26.drop 56).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_60 : ((stage26.drop 60).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_64 : ((stage26.drop 64).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_68 : ((stage26.drop 68).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_72 : ((stage26.drop 72).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_76 : ((stage26.drop 76).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_80 : ((stage26.drop 80).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_84 : ((stage26.drop 84).take 4).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A26_tail : (stage26.drop 88).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem A26_full : stage26.all (fun b => !nopt 7 b) = true := (all_step stage26 (fun b => !nopt 7 b) 0 4 A26_0 (all_step stage26 (fun b => !nopt 7 b) 4 4 A26_4 (all_step stage26 (fun b => !nopt 7 b) 8 4 A26_8 (all_step stage26 (fun b => !nopt 7 b) 12 4 A26_12 (all_step stage26 (fun b => !nopt 7 b) 16 4 A26_16 (all_step stage26 (fun b => !nopt 7 b) 20 4 A26_20 (all_step stage26 (fun b => !nopt 7 b) 24 4 A26_24 (all_step stage26 (fun b => !nopt 7 b) 28 4 A26_28 (all_step stage26 (fun b => !nopt 7 b) 32 4 A26_32 (all_step stage26 (fun b => !nopt 7 b) 36 4 A26_36 (all_step stage26 (fun b => !nopt 7 b) 40 4 A26_40 (all_step stage26 (fun b => !nopt 7 b) 44 4 A26_44 (all_step stage26 (fun b => !nopt 7 b) 48 4 A26_48 (all_step stage26 (fun b => !nopt 7 b) 52 4 A26_52 (all_step stage26 (fun b => !nopt 7 b) 56 4 A26_56 (all_step stage26 (fun b => !nopt 7 b) 60 4 A26_60 (all_step stage26 (fun b => !nopt 7 b) 64 4 A26_64 (all_step stage26 (fun b => !nopt 7 b) 68 4 A26_68 (all_step stage26 (fun b => !nopt 7 b) 72 4 A26_72 (all_step stage26 (fun b => !nopt 7 b) 76 4 A26_76 (all_step stage26 (fun b => !nopt 7 b) 80 4 A26_80 (all_step stage26 (fun b => !nopt 7 b) 84 4 A26_84 A26_tail))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_0 : ((smaller26.drop 0).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_8 : ((smaller26.drop 8).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_16 : ((smaller26.drop 16).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_24 : ((smaller26.drop 24).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_32 : ((smaller26.drop 32).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_40 : ((smaller26.drop 40).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_48 : ((smaller26.drop 48).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_56 : ((smaller26.drop 56).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_64 : ((smaller26.drop 64).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_72 : ((smaller26.drop 72).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_80 : ((smaller26.drop 80).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_88 : ((smaller26.drop 88).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_96 : ((smaller26.drop 96).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_104 : ((smaller26.drop 104).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_112 : ((smaller26.drop 112).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_120 : ((smaller26.drop 120).take 8).all (fun b => !nopt 7 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B26_tail : (smaller26.drop 128).all (fun b => !nopt 7 b) = true := by decide +kernel
private theorem B26_full : smaller26.all (fun b => !nopt 7 b) = true := (all_step smaller26 (fun b => !nopt 7 b) 0 8 B26_0 (all_step smaller26 (fun b => !nopt 7 b) 8 8 B26_8 (all_step smaller26 (fun b => !nopt 7 b) 16 8 B26_16 (all_step smaller26 (fun b => !nopt 7 b) 24 8 B26_24 (all_step smaller26 (fun b => !nopt 7 b) 32 8 B26_32 (all_step smaller26 (fun b => !nopt 7 b) 40 8 B26_40 (all_step smaller26 (fun b => !nopt 7 b) 48 8 B26_48 (all_step smaller26 (fun b => !nopt 7 b) 56 8 B26_56 (all_step smaller26 (fun b => !nopt 7 b) 64 8 B26_64 (all_step smaller26 (fun b => !nopt 7 b) 72 8 B26_72 (all_step smaller26 (fun b => !nopt 7 b) 80 8 B26_80 (all_step smaller26 (fun b => !nopt 7 b) 88 8 B26_88 (all_step smaller26 (fun b => !nopt 7 b) 96 8 B26_96 (all_step smaller26 (fun b => !nopt 7 b) 104 8 B26_104 (all_step smaller26 (fun b => !nopt 7 b) 112 8 B26_112 (all_step smaller26 (fun b => !nopt 7 b) 120 8 B26_120 B26_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed26 : ¬ feasible (profiles[26]!) := by
  apply fromCheck (pos := 8) (neg := 4) (src := bank26) (by decide +kernel)
  have all := Board805.expand_refute 6 [bank26] (by decide +kernel) A26_full
  have outer : (!nopt 8 bank26) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 7 bank26 = true := B26_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank26.Nodup && (!nopt 8 bank26) && Pair805.failAll 7 bank26) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805 Board805
def bank2 : List Nat := [(periodic 18 6 0x3f000 0x1),(periodic 54 6 0xfc003f000000 0x2),(periodic 54 6 0x3f000000fc0 0x4),(periodic 54 6 0xfc003f 0x8),(periodic 54 3 0x3ffff 0x2),(periodic 54 3 0xffffc0000 0x4),(periodic 54 6 0x3ffff000000000 0x38)]
private def stage2 := Board805.expand 8 [bank2]
private def smaller2 := bank2.sublists
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_0 : ((stage2.drop 0).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_4 : ((stage2.drop 4).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_8 : ((stage2.drop 8).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_12 : ((stage2.drop 12).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_16 : ((stage2.drop 16).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_20 : ((stage2.drop 20).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_24 : ((stage2.drop 24).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_28 : ((stage2.drop 28).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_32 : ((stage2.drop 32).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_36 : ((stage2.drop 36).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_40 : ((stage2.drop 40).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_44 : ((stage2.drop 44).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_48 : ((stage2.drop 48).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_52 : ((stage2.drop 52).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_56 : ((stage2.drop 56).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_60 : ((stage2.drop 60).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_64 : ((stage2.drop 64).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_68 : ((stage2.drop 68).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_72 : ((stage2.drop 72).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_76 : ((stage2.drop 76).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_80 : ((stage2.drop 80).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_84 : ((stage2.drop 84).take 4).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem A2_tail : (stage2.drop 88).all (fun b => !nopt 8 b) = true := by decide +kernel
private theorem A2_full : stage2.all (fun b => !nopt 8 b) = true := (all_step stage2 (fun b => !nopt 8 b) 0 4 A2_0 (all_step stage2 (fun b => !nopt 8 b) 4 4 A2_4 (all_step stage2 (fun b => !nopt 8 b) 8 4 A2_8 (all_step stage2 (fun b => !nopt 8 b) 12 4 A2_12 (all_step stage2 (fun b => !nopt 8 b) 16 4 A2_16 (all_step stage2 (fun b => !nopt 8 b) 20 4 A2_20 (all_step stage2 (fun b => !nopt 8 b) 24 4 A2_24 (all_step stage2 (fun b => !nopt 8 b) 28 4 A2_28 (all_step stage2 (fun b => !nopt 8 b) 32 4 A2_32 (all_step stage2 (fun b => !nopt 8 b) 36 4 A2_36 (all_step stage2 (fun b => !nopt 8 b) 40 4 A2_40 (all_step stage2 (fun b => !nopt 8 b) 44 4 A2_44 (all_step stage2 (fun b => !nopt 8 b) 48 4 A2_48 (all_step stage2 (fun b => !nopt 8 b) 52 4 A2_52 (all_step stage2 (fun b => !nopt 8 b) 56 4 A2_56 (all_step stage2 (fun b => !nopt 8 b) 60 4 A2_60 (all_step stage2 (fun b => !nopt 8 b) 64 4 A2_64 (all_step stage2 (fun b => !nopt 8 b) 68 4 A2_68 (all_step stage2 (fun b => !nopt 8 b) 72 4 A2_72 (all_step stage2 (fun b => !nopt 8 b) 76 4 A2_76 (all_step stage2 (fun b => !nopt 8 b) 80 4 A2_80 (all_step stage2 (fun b => !nopt 8 b) 84 4 A2_84 A2_tail))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_0 : ((smaller2.drop 0).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_8 : ((smaller2.drop 8).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_16 : ((smaller2.drop 16).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_24 : ((smaller2.drop 24).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_32 : ((smaller2.drop 32).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_40 : ((smaller2.drop 40).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_48 : ((smaller2.drop 48).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_56 : ((smaller2.drop 56).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_64 : ((smaller2.drop 64).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_72 : ((smaller2.drop 72).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_80 : ((smaller2.drop 80).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_88 : ((smaller2.drop 88).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_96 : ((smaller2.drop 96).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_104 : ((smaller2.drop 104).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_112 : ((smaller2.drop 112).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_120 : ((smaller2.drop 120).take 8).all (fun b => !nopt 8 b) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem B2_tail : (smaller2.drop 128).all (fun b => !nopt 8 b) = true := by decide +kernel
private theorem B2_full : smaller2.all (fun b => !nopt 8 b) = true := (all_step smaller2 (fun b => !nopt 8 b) 0 8 B2_0 (all_step smaller2 (fun b => !nopt 8 b) 8 8 B2_8 (all_step smaller2 (fun b => !nopt 8 b) 16 8 B2_16 (all_step smaller2 (fun b => !nopt 8 b) 24 8 B2_24 (all_step smaller2 (fun b => !nopt 8 b) 32 8 B2_32 (all_step smaller2 (fun b => !nopt 8 b) 40 8 B2_40 (all_step smaller2 (fun b => !nopt 8 b) 48 8 B2_48 (all_step smaller2 (fun b => !nopt 8 b) 56 8 B2_56 (all_step smaller2 (fun b => !nopt 8 b) 64 8 B2_64 (all_step smaller2 (fun b => !nopt 8 b) 72 8 B2_72 (all_step smaller2 (fun b => !nopt 8 b) 80 8 B2_80 (all_step smaller2 (fun b => !nopt 8 b) 88 8 B2_88 (all_step smaller2 (fun b => !nopt 8 b) 96 8 B2_96 (all_step smaller2 (fun b => !nopt 8 b) 104 8 B2_104 (all_step smaller2 (fun b => !nopt 8 b) 112 8 B2_112 (all_step smaller2 (fun b => !nopt 8 b) 120 8 B2_120 B2_tail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed2 : ¬ feasible (profiles[2]!) := by
  apply fromCheck (pos := 9) (neg := 6) (src := bank2) (by decide +kernel)
  have all := Board805.expand_refute 7 [bank2] (by decide +kernel) A2_full
  have outer : (!nopt 9 bank2) = true := List.all_eq_true.mp all _ (by simp)
  have smaller : Pair805.failAll 8 bank2 = true := B2_full
  rw [SharpRules805.check, Compact805.forceList_eq]
  change (decide bank2.Nodup && (!nopt 9 bank2) && Pair805.failAll 8 bank2) = true
  rw [outer,smaller]
  decide +kernel
end Case511
namespace Case511
open Center805 SharpRules805
def bank20 : List Nat := [(periodic 35 7 0x7f01fc000 0x2),(periodic 35 7 0x7f 0x13),(periodic 35 7 0x3fff 0x20),(periodic 35 7 0x1fff80 0x44),(periodic 35 7 0xfe00000 0x50),(periodic 35 7 0x7ffe00000 0x78)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed20 : ¬ feasible (profiles[20]!) :=
  fromCheck (pos := 5) (neg := 7) (src := bank20) (by decide +kernel) (by decide +kernel)
def bank16 : List Nat := [(periodic 36 6 0xfc0fc0 0x4),(periodic 18 6 0x3f000 0x6),(periodic 36 6 0x3f03f 0x10),packed45,(periodic 36 6 0xfff 0x21),(periodic 36 6 0xffffc0000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed16 : ¬ feasible (profiles[16]!) :=
  fromCheck (pos := 6) (neg := 6) (src := bank16) (by decide +kernel) (by decide +kernel)
def bank7 : List Nat := [(periodic 35 7 0x7f01fc000 0x6),(periodic 35 7 0x7f 0x14),(periodic 35 7 0x1fff80 0x20),(periodic 35 7 0x7ffe00000 0x40),(periodic 35 7 0x3fff 0x41),(periodic 35 7 0x7ffe00000 0x78)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed7 : ¬ feasible (profiles[7]!) :=
  fromCheck (pos := 5) (neg := 7) (src := bank7) (by decide +kernel) (by decide +kernel)
def bank17 : List Nat := [(periodic 25 5 0x1f 0x1),packed40,packed41,packed42,packed43,packed44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed17 : ¬ feasible (profiles[17]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bank17) (by decide +kernel) (by decide +kernel)
end Case511
namespace Case511
open Board805 Center805 Orbit805 SharpRules805
def bank0 : List Nat := [packed40,packed41,packed42,packed43,packed44]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed0 : ¬ feasible (profiles[0]!) :=
  fromCheck (pos := 5) (neg := 5) (src := bank0) (by decide +kernel) (by decide +kernel)
def bank1 : List Nat := [packed48,packed2,packed8,packed3,packed4,packed1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed1 : ¬ feasible (profiles[1]!) :=
  fromCheck (pos := 6) (neg := 5) (src := bank1) (by decide +kernel) (by decide +kernel)
def bank19 : List Nat := [packed36,(periodic 30 6 0x3f000 0x6),packed14,(periodic 30 6 0x3f 0x20),packed15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed19 : ¬ feasible (profiles[19]!) :=
  fromCheck (pos := 5) (neg := 6) (src := bank19) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed : ¬ live bopP uopP M60 11 (stock 511) := by
  apply source
  intro r hr
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed0
  · exact closed1
  · exact closed2
  · exact closed3
  · exact closed4
  · exact closed5
  · exact closed6
  · exact closed7
  · exact closed8
  · exact closed9
  · exact closed10
  · exact closed11
  · exact closed12
  · exact closed13
  · exact closed14
  · exact closed15
  · exact closed16
  · exact closed17
  · exact closed18
  · exact closed19
  · exact closed20
  · exact closed21
  · exact closed22
  · exact closed23
  · exact closed24
  · exact closed25
  · exact closed26
  · exact closed27
  · exact closed28
  · exact closed29
end Case511
namespace Bank765
open Center805 Board805 Orbit805
def rules : List Profile := [
(15,3,3,[9,10]),
(255,31,6,[73,82,144,156]),
(255,31,6,[65,90,144,156]),
(2047,31,7,[65,536,770,1108,1944]),
(16383,255,8,[2066,2116,4248,7748,8416,9217]),
(1023,15,8,[33,40,322,580,904]),
(1023,63,8,[129,144,292,400,514,568]),
(32767,511,8,[4132,6280,8496,11266,16387,16832]),
(63,7,5,[20,37,54]),
(255,15,6,[73,130,140,238]),
(511,63,6,[162,265,304,444]),
(1023,127,7,[290,332,521,624]),
(32767,511,8,[4230,4376,8512,11268,18449,25056]),
(32767,511,8,[4356,6184,8195,16832,19458,25072]),
(32767,511,8,[4376,6273,11268,16406,16576,25056]),
(511,31,8,[72,82,129,256,264,412]),
(1023,63,8,[136,148,257,296,514,560]),
(31,3,5,[16,22,26]),
(31,7,5,[18,20,30])]
end Bank765
namespace Bank765
open Center805 SharpRules805
def s0 : List Nat := [(periodic 4 2 0x3 0x2),packed35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed0 : ¬ feasible (rules[0]!) :=
  fromCheck (pos := 2) (neg := 2) (src := s0) (by decide +kernel) (by decide +kernel)
def s8 : List Nat := [(periodic 9 3 0x1c0 0x2),(periodic 9 3 0x1c7 0x4),(periodic 9 3 0x1f8 0x6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed8 : ¬ feasible (rules[8]!) :=
  fromCheck (pos := 3) (neg := 3) (src := s8) (by decide +kernel) (by decide +kernel)
def s10 : List Nat := [(periodic 18 3 0x38038 0x2),(periodic 9 3 0x7 0x4),packed5,(periodic 18 3 0x3ffc0 0x6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed10 : ¬ feasible (rules[10]!) :=
  fromCheck (pos := 6) (neg := 3) (src := s10) (by decide +kernel) (by decide +kernel)
def s17 : List Nat := [(periodic 1 3 0x0 0x4),(periodic 6 3 0x38 0x5),(periodic 6 3 0x38 0x6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed17 : ¬ feasible (rules[17]!) :=
  fromCheck (pos := 2) (neg := 3) (src := s17) (by decide +kernel) (by decide +kernel)
def s18 : List Nat := [(periodic 6 2 0xc 0x2),(periodic 6 2 0x30 0x2),(periodic 6 1 0x3c 0x1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed18 : ¬ feasible (rules[18]!) :=
  fromCheck (pos := 3) (neg := 2) (src := s18) (by decide +kernel) (by decide +kernel)
def s9 : List Nat := [(periodic 16 4 0xf00f 0x4),(periodic 16 4 0xf0 0x8),packed47,(periodic 16 4 0xfff0 0xe)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed9 : ¬ feasible (rules[9]!) :=
  fromCheck (pos := 4) (neg := 4) (src := s9) (by decide +kernel) (by decide +kernel)
def s2 : List Nat := [(periodic 15 3 0x7 0x2),(periodic 15 3 0x7e38 0x2),(periodic 15 3 0x7000 0x4),(periodic 15 3 0x7fc0 0x4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed2 : ¬ feasible (rules[2]!) :=
  fromCheck (pos := 5) (neg := 3) (src := s2) (by decide +kernel) (by decide +kernel)
def s1 : List Nat := [(periodic 15 3 0xe07 0x2),(periodic 15 3 0x7038 0x2),(periodic 15 3 0x7000 0x4),(periodic 15 3 0x7fc0 0x4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed1 : ¬ feasible (rules[1]!) :=
  fromCheck (pos := 5) (neg := 3) (src := s1) (by decide +kernel) (by decide +kernel)
def s3 : List Nat := [(periodic 30 6 0x3f 0x2),(periodic 30 6 0x3ffc0000 0x10),(periodic 30 6 0xfc0 0x18),(periodic 30 6 0x3f03f000 0x22),(periodic 30 6 0x3ffc0000 0x3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed3 : ¬ feasible (rules[3]!) :=
  fromCheck (pos := 5) (neg := 6) (src := s3) (by decide +kernel) (by decide +kernel)
def s11 : List Nat := [(periodic 21 3 0x38038 0x2),(periodic 21 3 0x1c0fc0 0x2),(periodic 21 3 0xe07 0x4),(periodic 21 3 0x1ff000 0x4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed11 : ¬ feasible (rules[11]!) :=
  fromCheck (pos := 7) (neg := 3) (src := s11) (by decide +kernel) (by decide +kernel)
end Bank765
namespace Bank765
open Center805 SharpRules805
def s12 : List Nat := [(periodic 54 6 0xfc000003ffc0 0x8),(periodic 54 6 0x3f00003ffc0000 0x8),(periodic 54 6 0x3f03f000000000 0x10),(periodic 54 6 0x3f000 0x16),(periodic 54 3 0x3f00003f 0x4),(periodic 54 6 0x3fffffc0000000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed12 : ¬ feasible (rules[12]!) :=
  fromCheck (pos := 9) (neg := 6) (src := s12) (by decide +kernel) (by decide +kernel)
def s7 : List Nat := [(periodic 54 6 0xfc003f000 0x8),(periodic 54 6 0xfc0000fc0000 0xc),(periodic 54 6 0x3f000fff000000 0x10),(periodic 54 6 0xfc0 0x16),(periodic 54 6 0xfff 0x20),packed54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed7 : ¬ feasible (rules[7]!) :=
  fromCheck (pos := 9) (neg := 6) (src := s7) (by decide +kernel) (by decide +kernel)
def s4 : List Nat := [(periodic 48 6 0x3f000fc0 0x8),(periodic 24 6 0x3f000 0x8),(periodic 48 6 0xfc003ffc0000 0x10),(periodic 24 6 0x3f000 0x1e),packed13,(periodic 48 3 0x3f 0x4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed4 : ¬ feasible (rules[4]!) :=
  fromCheck (pos := 8) (neg := 6) (src := s4) (by decide +kernel) (by decide +kernel)
end Bank765
namespace Bank765
open Center805 SharpRules805
def s14 : List Nat := [(periodic 54 6 0x3f00003ffc0000 0x8),(periodic 54 6 0xfc000000003f 0xc),(periodic 54 6 0x3f000 0x16),(periodic 54 6 0x3f03ffc0 0x20),(periodic 54 6 0xfff000000000 0x20),(periodic 54 6 0x3fffffc0000000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed14 : ¬ feasible (rules[14]!) :=
  fromCheck (pos := 9) (neg := 6) (src := s14) (by decide +kernel) (by decide +kernel)
def s13 : List Nat := [(periodic 54 6 0x3f00000003f000 0x8),(periodic 54 6 0xfc0fc0000 0xc),(periodic 54 6 0xfff 0x10),packed54,(periodic 54 6 0xfc0 0x26),(periodic 54 6 0x3fffffff000000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed13 : ¬ feasible (rules[13]!) :=
  fromCheck (pos := 9) (neg := 6) (src := s13) (by decide +kernel) (by decide +kernel)
end Bank765
namespace Bank765
open Center805 SharpRules805
def s15 : List Nat := [(periodic 20 4 0xf000 0x2),packed58,(periodic 20 4 0xf 0x4),(periodic 1 4 0x0 0x8),(periodic 20 4 0xf000 0x8),packed59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed15 : ¬ feasible (rules[15]!) :=
  fromCheck (pos := 5) (neg := 4) (src := s15) (by decide +kernel) (by decide +kernel)
end Bank765
namespace Bank765
open Center805 SharpRules805
def s16 : List Nat := [(periodic 24 4 0xf000 0x2),(periodic 24 4 0xf0f00 0x2),(periodic 24 4 0xf 0x4),(periodic 24 4 0xf0f000 0x4),(periodic 24 4 0xf0 0x8),(periodic 24 4 0xff0000 0x8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed16 : ¬ feasible (rules[16]!) :=
  fromCheck (pos := 6) (neg := 4) (src := s16) (by decide +kernel) (by decide +kernel)
end Bank765
namespace Bank765
open Center805 SharpRules805
def s5 : List Nat := [(periodic 24 6 0x3f 0x2),(periodic 24 6 0xfc0000 0x2),(periodic 24 6 0xfc0 0x14),(periodic 24 3 0x3f000 0x4),(periodic 24 6 0xfc0000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed5 : ¬ feasible (rules[5]!) :=
  fromCheck (pos := 4) (neg := 6) (src := s5) (by decide +kernel) (by decide +kernel)
end Bank765
namespace Bank765
open Center805 SharpRules805
def s6 : List Nat := [(periodic 24 4 0xf 0x2),(periodic 24 4 0xf0000 0x2),(periodic 12 4 0xf00 0x4),(periodic 24 4 0xf0000 0x6),(periodic 24 4 0xf0 0x8),(periodic 24 4 0xfff000 0x8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed6 : ¬ feasible (rules[6]!) :=
  fromCheck (pos := 6) (neg := 4) (src := s6) (by decide +kernel) (by decide +kernel)
end Bank765
namespace Bank765
open Center805 Board805 Orbit805
def node : List Nat := [packed11,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4204204204204 64) 0x2042042042042042) 64) 0x42042042000fff0) 64) 0xfff00000000) 64) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c 64) 0xc00c00c00c00c0) 64) 0xc00c00c00000000) 64) 0xfffff) 64) 0xffff000000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10110110110110 64) 0x1101101101101101) 64) 0x101101101000000f) 64) 0xff000000000000ff) 64) 0xf000000fff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30030030030030 64) 0x300300300300300) 64) 0x3003003000000000) 64) 0xfffffffff00000) 64) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40040040040040 64) 0x400400400400400) 64) 0x4004004000000000) 64) 0xfff00000) 64) 0xfff000000ffffff),packed27,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00fffffff) 64) 0xff00000000000000) 64) 0x0)]
def markers : List Marker := [([36,72,160,162],0),([144,12,36,132,0,160,166,158],1),([108,24,160,164],0),([144,12,72,48,0,160,166,158],2),([108,36,24,72,60,160,164,158,157,162,156],3),([12,144,160,166],0),([24,108,160,164],0),([144,12,24,120,0,160,166,158],1),([72,36,160,162],0),([144,12,108,84,0,160,166,158],2),([72,24,36,108,96,160,162,158,156,164,157],3),([12,144,160,166],0),([12,144,160,166],0),([36,144,0,24,120,72,48,60,160,158,157,166,156,162],4),([72,36,160,162],0),([108,24,160,164],0),([144,36,72,0,160,166,162,159,157,163],5),([36,144,108,12,0,84,160,157,165,166],6),([12,0,72,36,24,60,144,132,120,160,158,157,162,156,166],7),([108,24,160,164],0),([12,144,0,160,158,166],8),([24,0,144,120,160,158,156,166],9),([72,36,160,162],0),([108,24,160,164],0),([12,144,160,166],0),([72,108,24,60,36,96,160,164,162],10),([108,72,36,96,24,60,160,162,164],10),([12,144,160,166],0),([36,72,160,162],0),([72,144,12,48,108,132,84,160,166,162],11),([24,12,0,144,120,108,96,84,132,160,158,156,166,157,164],12),([12,0,72,36,24,60,144,132,120,160,158,157,162,156,166],7),([12,144,160,166],0),([72,144,12,48,36,132,160,166,162],10),([144,72,36,132,12,48,160,162,166],10),([108,24,160,164],0),([24,72,108,36,96,160,164,161,163,162,165],3),([12,0,72,36,24,60,144,132,120,160,158,157,162,156,166],7),([108,24,160,164],0),([12,144,160,166],0),([72,108,24,60,36,96,120,160,164,162],11),([12,0,108,24,144,120,36,132,96,160,158,156,164,166,157],13),([24,12,0,108,84,36,144,120,96,160,158,156,164,157,166],14),([108,24,160,164],0),([24,108,160,164],0),([108,144,12,84,72,120,48,160,166,164],11),([12,0,108,24,36,96,144,120,132,160,158,156,164,157,166],7),([36,12,0,144,132,72,60,48,120,160,158,157,166,156,162],12),([12,144,160,166],0),([36,24,108,96,72,60,160,164,162],10),([24,36,72,60,108,96,160,162,164],10),([12,144,160,166],0),([72,36,160,162],0),([24,36,72,60,108,96,84,160,162,164],11),([12,0,108,24,36,96,144,120,132,160,158,156,164,157,166],7),([36,24,72,84,60,160,164,162,166],15),([108,24,160,164],0),([12,144,160,166],0),([12,0,72,36,24,60,144,132,120,160,158,157,162,156,166],7),([108,24,160,164],0),([36,12,144,132,72,48,160,166,162],10),([12,36,72,48,144,132,160,162,166],10),([108,24,160,164],0),([72,36,160,162],0),([12,144,160,166],0),([108,144,12,84,24,120,160,166,164],10),([144,108,24,120,12,84,160,164,166],10),([72,36,160,162],0),([36,108,72,24,60,160,162,161,165,164,163],3),([12,0,108,24,36,96,144,120,132,160,158,156,164,157,166],7),([72,36,160,162],0),([12,144,160,166],0),([108,72,36,96,24,60,132,160,162,164],11),([12,0,72,36,144,132,24,120,60,160,158,157,162,166,156],13),([36,12,0,72,48,24,144,132,60,160,158,157,162,156,166],14),([72,36,160,162],0),([108,24,160,164],0),([36,24,108,96,72,60,48,160,164,162],11),([12,0,72,36,24,60,144,132,120,160,158,157,162,156,166],7),([24,36,108,48,96,160,162,164,166],15),([72,36,160,162],0),([12,144,160,166],0),([12,0,108,24,36,96,144,120,132,160,158,156,164,157,166],7),([72,36,160,162],0),([24,12,144,120,108,84,160,166,164],10),([12,24,108,84,144,120,160,164,166],10),([72,36,160,162],0),([36,144,72,12,48,160,162,161,167,166,163],3),([12,0,108,24,36,96,144,120,132,160,158,156,164,157,166],7),([72,36,160,162],0),([108,24,160,164],0),([108,24,160,164],0),([72,36,160,162],0),([12,0,108,24,36,96,144,120,132,160,158,156,164,157,166],7),([72,36,160,162],0),([108,12,36,60,132,120,160,162,164,166],16),([72,36,160,162],0),([36,72,162,160,163],17),([12,144,160,166],0),([72,108,24,160,164],18),([12,144,160,166],0),([24,108,164,160,165],17),([12,144,160,166],0),([108,72,36,160,162],18),([12,144,160,166],0),([12,108,24,160,164],18),([108,24,160,164],0),([12,0,72,36,24,60,144,132,120,160,158,157,162,156,166],7),([108,24,160,164],0),([144,72,36,160,162],18),([72,36,160,162],0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table : scan (fits rules [] 10) (kidsL 10 node) markers = true := by decide +kernel
theorem branch (h : ∀ r ∈ rules, ¬ feasible r) : ¬ live bopP uopP M60 11 (stock 765) := by
  have e : stock 765 = node.toFinset := by decide +kernel
  rw [e]
  exact useTable (by decide +kernel) (by decide +kernel) table h (by simp)
end Bank765
namespace Bank765
open Center805 Board805 Orbit805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : ¬ live bopP uopP M60 11 (stock 765) := by
  apply branch
  intro r hr
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed0
  · exact closed1
  · exact closed2
  · exact closed3
  · exact closed4
  · exact closed5
  · exact closed6
  · exact closed7
  · exact closed8
  · exact closed9
  · exact closed10
  · exact closed11
  · exact closed12
  · exact closed13
  · exact closed14
  · exact closed15
  · exact closed16
  · exact closed17
  · exact closed18
end Bank765
namespace RootFast805
open Split805 Board805 Cut805 SharpRules805 Orbit805
def src_1022 : List Nat := [(periodic 60 6 0xfc003f000fc0000 0x4),(periodic 60 6 0xffffc0 0x8),(periodic 60 6 0x3f000fc0000000 0xa),(periodic 60 6 0x3ffff000000 0x10),(periodic 30 6 0x3f000 0x11),(periodic 60 6 0x3f000fff 0x20),(periodic 60 6 0xffffc0000000000 0x20)]
def xs_1022 : List Nat := coords 10 6 [0,48,60,72,84,96,108,120,132,144,156,157,158,162,164,166]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part0 : none 8 (((front 7 src_1022).drop 0).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part6 : none 8 (((front 7 src_1022).drop 6).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part12 : none 8 (((front 7 src_1022).drop 12).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part18 : none 8 (((front 7 src_1022).drop 18).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part24 : none 8 (((front 7 src_1022).drop 24).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part30 : none 8 (((front 7 src_1022).drop 30).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part36 : none 8 (((front 7 src_1022).drop 36).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part42 : none 8 (((front 7 src_1022).drop 42).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part48 : none 8 (((front 7 src_1022).drop 48).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part54 : none 8 (((front 7 src_1022).drop 54).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part60 : none 8 (((front 7 src_1022).drop 60).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part66 : none 8 (((front 7 src_1022).drop 66).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part72 : none 8 (((front 7 src_1022).drop 72).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part78 : none 8 (((front 7 src_1022).drop 78).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part84 : none 8 (((front 7 src_1022).drop 84).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part90 : none 8 (((front 7 src_1022).drop 90).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part96 : none 8 (((front 7 src_1022).drop 96).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part102 : none 8 (((front 7 src_1022).drop 102).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part108 : none 8 (((front 7 src_1022).drop 108).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part114 : none 8 (((front 7 src_1022).drop 114).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part120 : none 8 (((front 7 src_1022).drop 120).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part126 : none 8 (((front 7 src_1022).drop 126).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part132 : none 8 (((front 7 src_1022).drop 132).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part138 : none 8 (((front 7 src_1022).drop 138).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part144 : none 8 (((front 7 src_1022).drop 144).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part150 : none 8 (((front 7 src_1022).drop 150).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part156 : none 8 (((front 7 src_1022).drop 156).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part162 : none 8 (((front 7 src_1022).drop 162).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part168 : none 8 (((front 7 src_1022).drop 168).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part174 : none 8 (((front 7 src_1022).drop 174).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part180 : none 8 (((front 7 src_1022).drop 180).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part186 : none 8 (((front 7 src_1022).drop 186).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022part192 : none 8 (((front 7 src_1022).drop 192).take 6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022tail : none 8 ((front 7 src_1022).drop 198) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r1022ok : check 9 src_1022 = true := finish (by decide +kernel) (by decide +kernel) (all_step _ _ 0 6 r1022part0 (all_step _ _ 6 6 r1022part6 (all_step _ _ 12 6 r1022part12 (all_step _ _ 18 6 r1022part18 (all_step _ _ 24 6 r1022part24 (all_step _ _ 30 6 r1022part30 (all_step _ _ 36 6 r1022part36 (all_step _ _ 42 6 r1022part42 (all_step _ _ 48 6 r1022part48 (all_step _ _ 54 6 r1022part54 (all_step _ _ 60 6 r1022part60 (all_step _ _ 66 6 r1022part66 (all_step _ _ 72 6 r1022part72 (all_step _ _ 78 6 r1022part78 (all_step _ _ 84 6 r1022part84 (all_step _ _ 90 6 r1022part90 (all_step _ _ 96 6 r1022part96 (all_step _ _ 102 6 r1022part102 (all_step _ _ 108 6 r1022part108 (all_step _ _ 114 6 r1022part114 (all_step _ _ 120 6 r1022part120 (all_step _ _ 126 6 r1022part126 (all_step _ _ 132 6 r1022part132 (all_step _ _ 138 6 r1022part138 (all_step _ _ 144 6 r1022part144 (all_step _ _ 150 6 r1022part150 (all_step _ _ 156 6 r1022part156 (all_step _ _ 162 6 r1022part162 (all_step _ _ 168 6 r1022part168 (all_step _ _ 174 6 r1022part174 (all_step _ _ 180 6 r1022part180 (all_step _ _ 186 6 r1022part186 (all_step _ _ 192 6 r1022part192 r1022tail)))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded1022 : ¬ live bopP uopP M60 11 (stock 1022) := by
  apply reject (xs := xs_1022) (src := src_1022) (d := 9)
  · have h : xs_1022.all (fun i => decide (i < 2*P)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact r1022ok
end RootFast805
namespace Bank1023
open Center805 Board805 Orbit805
def rules : List Profile := [
(2047,63,6,[104,274,396,1029,1584]),
(511,63,5,[74,84,133,168,259,304]),
(4095,63,7,[104,146,517,1091,2188,3888]),
(511,31,6,[42,69,82,289,400,412]),
(511,31,6,[69,74,148,162,280,289]),
(65535,1023,8,[1076,2059,2848,12293,17474,32920,57856,62400]),
(2047,63,6,[67,104,274,396,1029,1584]),
(65535,1023,8,[1155,2316,4656,12293,18450,33832,58304]),
(4095,127,7,[163,332,769,1156,2058,3600,3696]),
(4095,127,7,[200,290,643,1292,2053,2160,3696]),
(1023,31,6,[52,137,198,514,792]),
(65535,127,8,[5130,6180,12176,16901,24648,32880,33027]),
(32767,63,8,[1290,1556,4101,6184,8258,16769,19393,24624]),
(31,7,4,[12,17,22]),
(2047,127,6,[131,416,578,780,1033,1136]),
(511,31,5,[69,74,148,162,280,289]),
(8191,255,8,[276,289,521,582,1176,5122,6368]),
(511,63,6,[74,81,133,162,304,316]),
(511,15,5,[69,98,138,145,268,304]),
(4095,127,7,[290,332,644,1033,2179,3696]),
(511,31,6,[69,82,162,280,289,412]),
(2047,31,7,[69,162,289,586,1172,1536,1816]),
(255,15,5,[52,74,97,140]),
(4095,63,8,[70,130,424,513,1345,2060,3632]),
(65535,1023,8,[4134,6664,8280,9474,19457,32789,33664,50144]),
(8191,127,8,[268,385,1696,2051,3144,4208,4614]),
(4095,127,8,[129,138,274,832,1029,1120,2572,3184]),
(2047,63,7,[76,81,131,560,774,1192,1840]),
(2047,31,7,[70,161,360,515,1172,1280,1816]),
(4095,127,7,[134,580,792,1409,2066,3168]),
(511,31,6,[74,100,128,148,280,289]),
(127,7,5,[12,26,34,81,100]),
(8191,511,8,[552,579,1042,1164,2053,2352,4544]),
(2047,63,7,[67,104,146,396,1029,1584,1840]),
(511,31,6,[88,133,138,276,290,414]),
(511,31,6,[104,146,196,261,280,476]),
(511,31,6,[52,138,196,280,321,476])]
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s0 : List Nat := [packed2,packed8,packed3,packed4,packed1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed0 : ¬ feasible (rules[0]!) :=
  Fast805.fromCheck (pos := 6) (neg := 5) (src := s0) (by decide +kernel) (by decide +kernel)
def s22 : List Nat := [(periodic 16 4 0xf00 0x3),(periodic 8 4 0xf0 0x4),(periodic 16 4 0xf 0x6),packed47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed22 : ¬ feasible (rules[22]!) :=
  Fast805.fromCheck (pos := 4) (neg := 4) (src := s22) (by decide +kernel) (by decide +kernel)
def s13 : List Nat := [(periodic 6 2 0x30 0x1),(periodic 6 2 0x3 0x2),(periodic 6 2 0x3c 0x2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed13 : ¬ feasible (rules[13]!) :=
  Fast805.fromCheck (pos := 3) (neg := 2) (src := s13) (by decide +kernel) (by decide +kernel)
def s31 : List Nat := [(periodic 12 4 0xf00 0x1),(periodic 12 4 0xf0 0x3),(periodic 12 4 0xf0 0x4),(periodic 12 2 0xf 0x2),(periodic 12 4 0xf00 0xc)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed31 : ¬ feasible (rules[31]!) :=
  Fast805.fromCheck (pos := 3) (neg := 4) (src := s31) (by decide +kernel) (by decide +kernel)
def s1 : List Nat := [(periodic 18 3 0xe38 0x1),(periodic 18 3 0x71c0 0x1),(periodic 18 3 0x1c7 0x2),(periodic 18 3 0x38e00 0x2),(periodic 18 3 0x3f 0x4),packed5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed1 : ¬ feasible (rules[1]!) :=
  Fast805.fromCheck (pos := 6) (neg := 3) (src := s1) (by decide +kernel) (by decide +kernel)
def s15 : List Nat := [packed26,packed9,packed7,packed60,packed0,packed10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed15 : ¬ feasible (rules[15]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := s15) (by decide +kernel) (by decide +kernel)
def s14 : List Nat := [(periodic 28 4 0xff 0x1),(periodic 28 4 0xf00000 0x3),(periodic 28 4 0xf0000f0 0x4),(periodic 28 4 0xff00 0x6),(periodic 28 4 0xf00f 0x8),packed6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed14 : ¬ feasible (rules[14]!) :=
  Fast805.fromCheck (pos := 7) (neg := 4) (src := s14) (by decide +kernel) (by decide +kernel)
def s18 : List Nat := [(periodic 10 5 0x1f 0x4),(periodic 20 5 0x3e0 0x6),packed20,(periodic 20 5 0x1f 0x9),(periodic 20 5 0xffc00 0x10),(periodic 1 5 0x0 0x13)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed18 : ¬ feasible (rules[18]!) :=
  Fast805.fromCheck (pos := 4) (neg := 5) (src := s18) (by decide +kernel) (by decide +kernel)
def s20 : List Nat := [packed26,packed58,packed60,packed0,packed10,packed59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed20 : ¬ feasible (rules[20]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := s20) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s30 : List Nat := [packed9,(periodic 20 4 0xf00 0x3),(periodic 1 4 0x0 0x4),packed7,packed0,packed10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed30 : ¬ feasible (rules[30]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := s30) (by decide +kernel) (by decide +kernel)
def s36 : List Nat := [(periodic 20 4 0xf0f00 0x1),packed46,(periodic 20 4 0xf00 0x6),packed0,(periodic 20 2 0xf 0x2),(periodic 20 4 0xfff00 0xe)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed36 : ¬ feasible (rules[36]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := s36) (by decide +kernel) (by decide +kernel)
def s34 : List Nat := [(periodic 20 4 0xff000 0x2),packed38,packed46,(periodic 20 4 0xf0f00 0x8),(periodic 20 4 0xf0 0x9),packed23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed34 : ¬ feasible (rules[34]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := s34) (by decide +kernel) (by decide +kernel)
def s35 : List Nat := [(periodic 20 4 0xf000 0x3),(periodic 20 4 0xf00f0 0x4),(periodic 20 4 0xf00 0x6),(periodic 20 4 0xf0f 0x8),packed0,(periodic 20 4 0xfff00 0xe)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed35 : ¬ feasible (rules[35]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := s35) (by decide +kernel) (by decide +kernel)
def s9 : List Nat := [(periodic 35 5 0x7c00f8000 0x1),(periodic 35 5 0x3e0003e0 0x2),(periodic 35 5 0x3ff 0x5),(periodic 35 5 0xffc00 0xa),(periodic 35 5 0x7c1f 0x10),(periodic 35 5 0x7fff00000 0x10),packed25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed9 : ¬ feasible (rules[9]!) :=
  Fast805.fromCheck (pos := 7) (neg := 5) (src := s9) (by decide +kernel) (by decide +kernel)
def s8 : List Nat := [(periodic 35 5 0x3e0003ff 0x1),(periodic 35 5 0x7c00ffc00 0x2),(periodic 35 5 0x1f 0x6),(periodic 35 5 0x7c00 0x9),(periodic 35 5 0xf83e0 0x10),(periodic 35 5 0x1f00000 0x1c),packed25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed8 : ¬ feasible (rules[8]!) :=
  Fast805.fromCheck (pos := 7) (neg := 5) (src := s8) (by decide +kernel) (by decide +kernel)
def s17 : List Nat := [(periodic 18 3 0xe38 0x1),(periodic 18 3 0x7007 0x1),(periodic 18 3 0x1c7 0x2),(periodic 18 3 0x38038 0x2),packed5,(periodic 18 3 0x3ffc0 0x4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed17 : ¬ feasible (rules[17]!) :=
  Fast805.fromCheck (pos := 6) (neg := 3) (src := s17) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s12 : List Nat := [(periodic 54 9 0xff803fe00 0x14),(periodic 54 9 0x1ff007fc0000 0x18),(periodic 54 9 0x7fc01ff 0x40),(periodic 54 9 0x3fe00ff8000000 0x60),(periodic 54 9 0x3fe00 0x81),(periodic 54 9 0x1ff 0x106),(periodic 54 9 0x1ff 0x12f),(periodic 54 9 0x3ffff000000000 0x180)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed12 : ¬ feasible (rules[12]!) :=
  Fast805.fromCheck (pos := 6) (neg := 9) (src := s12) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s11 : List Nat := [(periodic 63 9 0xff803fe00 0x28),(periodic 63 9 0x3fe00007fc0000 0x30),(periodic 63 9 0x1ff000000000 0x5f),(periodic 63 9 0x7fc01ff 0x84),(periodic 63 9 0x7fc0000ff8000000 0xc0),(periodic 63 9 0x7ffffff000000000 0x100),(periodic 63 9 0x3ffff 0x102)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed11 : ¬ feasible (rules[11]!) :=
  Fast805.fromCheck (pos := 7) (neg := 9) (src := s11) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s21 : List Nat := [(periodic 30 6 0x3f03f 0x2),(periodic 30 6 0xfc0 0x5),(periodic 30 3 0x3f 0x1),(periodic 30 3 0xfc0fc0 0x2),(periodic 30 3 0x3f03f000 0x4),(periodic 1 6 0x0 0x30),packed21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed21 : ¬ feasible (rules[21]!) :=
  Fast805.fromCheck (pos := 5) (neg := 6) (src := s21) (by decide +kernel) (by decide +kernel)
def s3 : List Nat := [packed37,packed26,packed58,packed10,(periodic 20 4 0xf0000 0xc),packed59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed3 : ¬ feasible (rules[3]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := s3) (by decide +kernel) (by decide +kernel)
def s28 : List Nat := [(periodic 30 6 0x3ffc0 0x2),(periodic 30 6 0x3f 0x5),(periodic 30 6 0xfc0000 0xb),(periodic 30 6 0xfff 0x10),(periodic 30 3 0x3f03f000 0x4),(periodic 1 6 0x0 0x28),packed21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed28 : ¬ feasible (rules[28]!) :=
  Fast805.fromCheck (pos := 5) (neg := 6) (src := s28) (by decide +kernel) (by decide +kernel)
def s7 : List Nat := [(periodic 60 6 0xfc0000000fff 0x1),(periodic 60 6 0x3f000000fff000 0x2),(periodic 60 6 0xfc0000fff000000 0x4),(periodic 60 6 0x3f03f 0xc),(periodic 60 3 0x3f000fc0 0x2),(periodic 60 6 0xfc0fc0000 0x21),(periodic 60 6 0xffffff000000000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed7 : ¬ feasible (rules[7]!) :=
  Fast805.fromCheck (pos := 10) (neg := 6) (src := s7) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s19 : List Nat := [(periodic 35 5 0x3e0003e0 0x2),(periodic 35 5 0x7c00ffc00 0x2),(periodic 35 5 0x7c00 0x5),(periodic 35 5 0xf801f 0x8),(periodic 35 5 0x3ff 0x11),packed25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed19 : ¬ feasible (rules[19]!) :=
  Fast805.fromCheck (pos := 7) (neg := 5) (src := s19) (by decide +kernel) (by decide +kernel)
def s5 : List Nat := [(periodic 60 6 0xfff03f000 0x1),(periodic 60 6 0xfc0fff 0x2),(periodic 60 6 0xfff000fc0000000 0x2),(periodic 60 6 0x3f03f 0xc),(periodic 30 6 0xfc0 0x11),(periodic 60 6 0xfc003ffc0000 0x20),(periodic 60 6 0xfc0000000000000 0x38),(periodic 60 6 0xffffff000000000 0x3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed5 : ¬ feasible (rules[5]!) :=
  Fast805.fromCheck (pos := 10) (neg := 6) (src := s5) (by decide +kernel) (by decide +kernel)
def s4 : List Nat := [packed26,packed9,packed7,packed60,packed0,packed10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed4 : ¬ feasible (rules[4]!) :=
  Fast805.fromCheck (pos := 5) (neg := 4) (src := s4) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s29 : List Nat := [(periodic 35 5 0x7fe0 0x1),(periodic 35 5 0x7c0007c00 0x4),(periodic 35 5 0x1ff8000 0x6),(periodic 35 5 0x1f 0xb),(periodic 35 5 0x1f003e0 0x10),(periodic 35 5 0x7fe000000 0x18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed29 : ¬ feasible (rules[29]!) :=
  Fast805.fromCheck (pos := 7) (neg := 5) (src := s29) (by decide +kernel) (by decide +kernel)
def s24 : List Nat := [(periodic 60 6 0xfc003ffc0 0x4),(periodic 60 6 0xfc0000000fc0000 0x6),(periodic 60 6 0x3f03ffc0000 0x8),(periodic 60 3 0x3f000000000fc0 0x1),(periodic 60 6 0x3f 0x13),(periodic 60 6 0x3f03f03f 0x20),(periodic 60 6 0xffffc0000000000 0x20),(periodic 60 6 0xfffffffc0000000 0x30)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed24 : ¬ feasible (rules[24]!) :=
  Fast805.fromCheck (pos := 10) (neg := 6) (src := s24) (by decide +kernel) (by decide +kernel)
def s2 : List Nat := [(periodic 36 6 0xfc0fc0000 0x1),(periodic 18 6 0xfc0 0x2),(periodic 36 6 0x3f03f 0x8),(periodic 36 6 0xfff 0x11),(periodic 36 6 0xfff000 0x22),(periodic 36 6 0xfff000000 0x3c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed2 : ¬ feasible (rules[2]!) :=
  Fast805.fromCheck (pos := 6) (neg := 6) (src := s2) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s27 : List Nat := [(periodic 30 5 0xffc00 0x1),(periodic 30 5 0x1f0001f 0x1),(periodic 30 5 0x3ff 0x2),(periodic 30 5 0x3ff00000 0x8),(periodic 30 5 0x7fe0 0xc),(periodic 30 5 0x3e0f8000 0x12),(periodic 30 5 0x3ff00000 0x1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed27 : ¬ feasible (rules[27]!) :=
  Fast805.fromCheck (pos := 6) (neg := 5) (src := s27) (by decide +kernel) (by decide +kernel)
def s33 : List Nat := [packed48,packed2,(periodic 15 5 0x3e0 0x2),packed3,packed4,packed1,(periodic 30 5 0x3ff00000 0x1c)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed33 : ¬ feasible (rules[33]!) :=
  Fast805.fromCheck (pos := 6) (neg := 5) (src := s33) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s26 : List Nat := [(periodic 35 5 0x1f 0x1),(periodic 35 5 0xf83e0 0x1),(periodic 35 5 0x1f003e0 0x2),(periodic 35 5 0x7c0000000 0x6),(periodic 35 5 0x7c1f 0x8),(periodic 35 5 0x7fe000000 0x8),(periodic 35 5 0xffc00 0x14),(periodic 35 5 0x7fff00000 0x18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed26 : ¬ feasible (rules[26]!) :=
  Fast805.fromCheck (pos := 7) (neg := 5) (src := s26) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s23 : List Nat := [(periodic 36 6 0x3ffc0 0x1),(periodic 36 6 0xfc0 0x2),(periodic 36 6 0xfc0fc0000 0x6),(periodic 36 6 0x3f 0x8),(periodic 36 2 0x3f 0x1),(periodic 36 6 0xfff000 0x20),(periodic 36 6 0xfff000000 0x38)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed23 : ¬ feasible (rules[23]!) :=
  Fast805.fromCheck (pos := 6) (neg := 6) (src := s23) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s25 : List Nat := [(periodic 42 6 0xfff000 0x2),(periodic 42 6 0x3f 0x3),(periodic 42 6 0xfc0000000 0xd),(periodic 42 6 0xfff 0x10),(periodic 42 6 0x3f000fc0000 0x18),(periodic 42 6 0x3ffff000000 0x20),(periodic 42 3 0x3ffc0 0x4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed25 : ¬ feasible (rules[25]!) :=
  Fast805.fromCheck (pos := 7) (neg := 6) (src := s25) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 SharpRules805
def s16 : List Nat := [(periodic 40 5 0x1f07c00 0x1),(periodic 40 5 0x3e00001f 0x1),(periodic 40 5 0xf801f 0x2),(periodic 40 5 0x7c0007fe0 0x2),(periodic 40 5 0xf801ff8000 0x4),(periodic 40 5 0x3e0 0x14),(periodic 40 5 0xfffe000000 0x18)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed16 : ¬ feasible (rules[16]!) :=
  Fast805.fromCheck (pos := 8) (neg := 5) (src := s16) (by decide +kernel) (by decide +kernel)
end Bank1023
namespace Bank1023
open Center805 Board805 Orbit805
def node : List Nat := [packed11,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1401401401401 64) 0x4014014014014014) 64) 0x14014014fff0000) 64) 0xfff000000fff00) 64) 0x0),packed12,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4204204204204 64) 0x2042042042042042) 64) 0x42042042000fff0) 64) 0xfff00000000) 64) 0xfff000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c 64) 0xc00c00c00c00c0) 64) 0xc00c00c00000000) 64) 0xfffff) 64) 0xffff000000000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10110110110110 64) 0x1101101101101101) 64) 0x101101101000000f) 64) 0xff000000000000ff) 64) 0xf000000fff000000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30030030030030 64) 0x300300300300300) 64) 0x3003003000000000) 64) 0xfffffffff00000) 64) 0x0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40040040040040 64) 0x400400400400400) 64) 0x4004004000000000) 64) 0xfff00000) 64) 0xfff000000ffffff),packed27,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c00c0 64) 0xc00c00c00c00c00) 64) 0xc00c00c00fffffff) 64) 0xff00000000000000) 64) 0x0)]
def markers : List Marker := [([72,108,60,24,96,36,160,156,164,157,162],0),([60,72,24,108,36,96,160,164,162],1),([24,60,36,96,72,108,164,162,158,160,156,157],2),([120,84,144,108,0,164,166,158,156],3),([0,120,84,132,96,156,166,164,157],4),([60,48,120,84,132,96,166,164,162],1),([144,132,72,120,60,48,36,24,12,0,162,166,160,158,157,156],5),([0,120,84,132,96,156,166,164,157],4),([60,48,120,84,132,96,166,164,162],1),([36,96,24,60,108,72,162,156,164,158,160],0),([24,36,60,96,72,108,162,164,160],1),([60,24,72,108,36,96,164,160,157,162,156,158],2),([120,84,132,96,0,164,166,157,156],3),([0,120,84,144,108,156,166,164,158],4),([24,12,120,84,144,108,166,164,160],1),([132,144,36,120,24,12,72,60,48,0,160,166,162,157,158,156],5),([0,120,84,144,108,156,166,164,158],4),([24,12,120,84,144,108,166,164,160],1),([24,60,36,96,72,108,164,157,162,158,160],0),([36,24,96,60,108,72,164,162,160],1),([96,36,108,72,24,60,162,160,156,164,157,158],2),([132,48,120,60,0,162,166,156,157],3),([0,132,48,144,72,157,166,162,158],4),([36,12,132,48,144,72,166,162,160],1),([120,144,24,132,36,12,108,96,84,0,160,166,164,156,158,157],5),([0,132,48,144,72,157,166,162,158],4),([36,12,132,48,144,72,166,162,160],1),([48,84,60,120,96,132,166,156,164,157,162],0),([24,60,36,96,72,108,164,157,162,158,160],6),([36,24,96,60,108,72,164,162,160],1),([108,96,72,60,36,24,0,84,48,12,164,162,160,158,157,156],7),([72,60,36,24,0,48,12,162,160,158,157,156],8),([120,60,132,96,0,48,84,164,162,156,157,166],9),([36,24,96,60,108,72,164,162,160],1),([0,132,120,48,60,156,167,166,163,162],10),([108,96,72,60,36,24,164,163,162,161,160],6),([36,24,96,60,108,72,164,162,160],1),([144,132,72,36,0,48,12,159,167,158,157,163,162,161,160,166],11),([0,36,48,132,72,144,161,159,157,163,162,167,166,160,158],12),([0,132,48,120,60,157,166,162,156],4),([36,24,96,60,108,72,164,162,160],1),([36,24,96,60,108,72,164,162,160],1),([144,12,0,158,166],13),([120,60,36,132,12,0,48,156,157,162,166],14),([0,132,48,120,60,157,166,162,156],15),([132,0,48,120,60,36,12,24,162,166,156,160,158],16),([96,60,36,24,108,72,164,162,160],17),([60,96,72,108,24,36,164,162,160],17),([0,132,48,120,60,157,166,162,156],15),([0,120,12,24,159,167,166,156,161],18),([60,108,96,162,164],13),([0,120,84,144,108,156,166,164,158],15),([36,132,0,12,72,144,48,157,166,158,160,162],19),([0,132,48,72,144,157,166,162,158],20),([132,0,144,72,48,157,166,158,162],20),([0,120,84,132,96,156,166,164,157],15),([0,132,12,36,159,167,166,157,161],18),([96,72,60,164,162],13),([0,132,48,144,72,157,166,162,158],15),([24,120,0,12,108,144,84,156,166,158,160,164],19),([0,120,84,108,144,156,166,164,158],20),([120,0,144,108,84,156,166,158,164],20),([0,132,48,120,60,157,166,162,156],15),([60,96,24,36,163,165,164,162,161],18),([0,132,48,120,60,157,166,162,156],4),([0,120,84,144,108,156,166,164,158,167,165],21),([0,132,48,120,60,157,166,162,156],15),([120,108,0,84,158,156,164,166],22),([60,72,24,108,36,96,160,164,162],1),([0,60,24,36,144,132,156,162,157,166,158,160],23),([0,120,84,132,96,156,166,164,157],4),([0,96,84,60,48,108,72,144,132,120,157,156,164,162,158,166],24),([60,96,24,36,163,165,164,162,161],18),([24,96,108,160,164],13),([0,120,84,132,96,156,166,164,157],15),([72,144,0,48,36,132,12,158,166,157,162,160],19),([144,0,132,36,12,158,166,157,160],20),([0,144,12,36,132,158,166,160,157],20),([0,120,84,144,108,156,166,164,158],15),([0,120,84,132,96,156,166,164,157],15),([36,60,72,160,162],13),([0,132,48,120,60,157,166,162,156],15),([108,144,0,84,24,120,12,158,166,156,164,160],19),([144,0,120,24,12,158,166,156,160],20),([0,144,12,24,120,158,166,160,156],20),([0,132,48,144,72,157,166,162,158],15),([0,132,48,120,60,157,166,162,156],15),([0,24,144,120,160,158,156,166],22),([36,24,96,60,108,72,164,162,160],1),([60,72,108,96,12,0,36,156,164,158,157,162,160],25),([0,132,48,144,72,157,166,162,158],4),([120,96,144,108,36,12,0,164,157,158,166,160],26),([96,60,108,72,157,156,164,162,158],18),([24,12,120,144,84,108,160,167,166,165,164],0),([132,120,96,84,60,48,166,165,164,163,162],6),([36,24,96,60,108,72,164,162,160],1),([108,96,72,60,36,24,164,162,161,160,165,163],2),([0,120,84,144,108,156,166,164,158],4),([0,132,48,144,72,157,166,162,158],4),([0,132,48,120,60,157,166,162,156],15),([96,60,108,72,157,156,164,162,158],18),([132,48,0,157,166],13),([120,24,72,144,48,0,12,156,158,160,166],14),([0,144,12,120,24,158,166,160,156],15),([144,0,12,120,24,72,48,60,160,166,156,162,157],16),([108,24,72,60,96,36,164,160,162],17),([24,108,36,96,60,72,164,160,162],17),([0,144,12,120,24,158,166,160,156],15),([0,144,48,72,159,167,166,158,163],18),([108,36,24,164,160],13),([0,144,12,132,36,158,166,160,157],15),([60,120,0,48,96,132,84,156,166,157,162,164],19),([0,120,84,96,132,156,166,164,157],20),([120,0,132,96,84,156,166,157,164],20),([0,144,12,120,24,158,166,160,156],15),([24,108,60,72,161,165,164,160,163],18),([0,144,12,120,24,158,166,160,156],4),([0,120,84,132,96,156,166,164,157,167,165],21),([0,144,12,120,24,158,166,160,156],15),([120,96,0,84,157,156,164,166],22),([24,36,60,96,72,108,162,164,160],1),([0,24,60,72,132,144,156,160,158,166,157,162],23),([0,120,84,144,108,156,166,164,158],4),([0,108,84,24,12,96,36,132,144,120,158,156,164,160,157,166],24),([24,108,60,72,161,165,164,160,163],18),([72,24,36,162,160],13),([0,144,12,120,24,158,166,160,156],15),([96,132,0,84,60,120,48,157,166,156,164,162],19),([132,0,120,60,48,157,166,156,162],20),([0,132,48,60,120,157,166,162,156],20),([0,144,12,132,36,158,166,160,157],15),([0,144,12,120,24,158,166,160,156],15),([0,60,132,120,162,157,156,166],22),([72,60,108,24,96,36,164,160,162],1),([24,36,96,108,48,0,72,156,164,157,158,160,162],25),([0,144,12,132,36,158,166,160,157],4),([120,108,132,96,72,48,0,164,158,157,166,162],26),([108,24,96,36,158,156,164,160,157],18),([60,48,120,132,84,96,162,167,166,165,164],0),([144,120,108,84,24,12,166,165,164,161,160],6),([72,60,108,24,96,36,164,160,162],1),([96,108,36,24,72,60,164,160,163,162,165,161],2),([0,120,84,132,96,156,166,164,157],4),([0,144,12,132,36,158,166,160,157],4),([0,144,12,120,24,158,166,160,156],15),([108,24,96,36,158,156,164,160,157],18),([120,84,0,156,166],13),([132,36,108,144,84,0,12,157,158,160,166],14),([0,144,12,132,36,158,166,160,157],15),([144,0,12,132,36,108,84,96,160,166,157,164,156],16),([72,36,108,96,60,24,162,160,164],17),([36,72,24,60,96,108,162,160,164],17),([0,144,12,132,36,158,166,160,157],15),([36,72,96,108,161,163,162,160,165],18),([0,144,12,132,36,158,166,160,157],4),([0,132,48,120,60,157,166,162,156,167,163],21),([0,144,12,132,36,158,166,160,157],15),([132,60,0,48,156,157,162,166],22),([36,24,96,60,108,72,164,162,160],1),([0,36,96,108,120,144,157,160,158,166,156,164],23),([0,132,48,144,72,157,166,162,158],4),([0,72,48,36,12,60,24,120,144,132,158,157,162,160,156,166],24),([36,72,96,108,161,163,162,160,165],18),([0,96,120,132,164,156,157,166],22),([108,96,72,36,60,24,162,160,164],1),([36,24,60,72,84,0,108,157,162,156,158,160,164],25),([0,144,12,120,24,158,166,160,156],4),([132,72,120,60,108,84,0,162,158,156,166,164],26),([72,36,60,24,158,157,162,160,156],18),([96,84,132,120,48,60,164,167,166,163,162],0),([144,132,72,48,36,12,166,163,162,161,160],6),([108,96,72,36,60,24,162,160,164],1),([60,72,24,36,108,96,162,160,165,164,163,161],2),([0,132,48,120,60,157,166,162,156],4),([0,144,12,120,24,158,166,160,156],4),([0,144,12,132,36,158,166,160,157],15),([72,36,60,24,158,157,162,160,156],18),([96,132,120,60,84,48,164,162,167,166,163],27),([132,120,60,0,48,157,156,162,159,166,163],28),([36,24,96,60,108,72,164,162,160],1),([0,72,108,120,60,132,96,158,156,164,157,162],29),([132,120,0,60,48,157,156,166,162],30),([0,36,72,162,157,160,158],31),([36,24,96,60,108,72,164,162,160],1),([24,60,36,96,72,108,120,132,144,164,162,160,166],32),([96,60,132,120,84,48,164,162,166],17),([60,96,48,84,120,132,164,162,166],17),([36,24,96,60,108,72,164,162,160],1),([132,120,96,84,60,48,166,165,164,163,162],0),([36,24,96,108,60,72,160,165,164,163,162],6),([36,24,96,60,108,72,164,162,160],1),([84,96,48,60,132,120,164,162,167,166,165,163],2),([0,132,48,120,60,157,166,162,156],4),([12,36,48,72,132,144,160,162,163,167,166],33),([36,24,96,60,108,72,164,162,160],1),([0,132,48,120,60,157,156,166,162],34),([36,24,96,60,108,72,164,162,160],1),([144,0,120,12,24,158,160,166,156],34),([0,132,48,120,60,157,166,162,156],15),([12,24,0,144,120,160,158,156,166],35),([0,120,84,144,108,156,166,164,158],15),([132,0,120,48,60,157,162,166,156],34),([0,144,12,120,24,158,166,160,156],15),([48,60,0,132,120,162,157,156,166],35),([0,120,84,132,96,156,166,164,157],15),([120,0,132,84,96,156,164,166,157],34),([0,144,12,132,36,158,166,160,157],15),([84,96,0,120,132,164,156,157,166],35),([0,132,48,120,60,157,166,162,156],15),([0,48,132,60,120,166,157,162,156],36),([36,24,96,60,108,72,164,162,160],1),([0,132,48,144,72,157,166,162,158],4),([36,24,96,60,108,72,164,162,160],1),([132,120,0,60,48,166,157,156,162],36),([36,24,96,60,108,72,164,162,160],1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table : scan (fits rules [] 10) (kidsL 10 node) markers = true := by decide +kernel
theorem branch (h : ∀ r ∈ rules, ¬ feasible r) : ¬ live bopP uopP M60 11 (stock 1023) := by
  have e : stock 1023 = node.toFinset := by decide +kernel
  rw [e]
  exact useTable (by decide +kernel) (by decide +kernel) table h (by simp)
end Bank1023
namespace Bank1023
open Center805 Board805 Orbit805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem excluded : ¬ live bopP uopP M60 11 (stock 1023) := by
  apply branch
  intro r hr
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed0
  · exact closed1
  · exact closed2
  · exact closed3
  · exact closed4
  · exact closed5
  · exact Center805.closedl29
  · exact closed7
  · exact closed8
  · exact closed9
  · exact Center805.closedl3
  · exact closed11
  · exact closed12
  · exact closed13
  · exact closed14
  · exact closed15
  · exact closed16
  · exact closed17
  · exact closed18
  · exact closed19
  · exact closed20
  · exact closed21
  · exact closed22
  · exact closed23
  · exact closed24
  · exact closed25
  · exact closed26
  · exact closed27
  · exact closed28
  · exact closed29
  · exact closed30
  · exact closed31
  · exact Center805.closedl16
  · exact closed33
  · exact closed34
  · exact closed35
  · exact closed36
end Bank1023
end PEqualNP.Outside.V_meta_123805__k12_aux
open PEqualNP.Outside.V_meta_123805__k12_aux
theorem PEqualNP.Outside.V_meta_123805__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117537 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15117537 (5 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  refine ⟨Pnp123805.upper, ?_⟩
  intro C hF _ hRep
  apply Exact805.lower12 _ C hF hRep
  intro r hr
  simp only [Exact805.remaining, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Direct805.excludes495
  · exact Direct805.excludes503
  · exact Center805.centerEmpty
  · exact Case511.closed
  · exact Bank765.excluded
  · exact Direct805.excludes766
  · exact Direct805.excludes767
  · exact Direct805.excludes1015
  · exact RootFast805.excluded1022
  · exact Bank1023.excluded
