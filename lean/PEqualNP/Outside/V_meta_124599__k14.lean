import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124599__k14

noncomputable section

abbrev Word := Nat

def fullMask (n : Nat) : Nat := 2 ^ n - 1

def Masked (mask w : Word) : Prop := w &&& mask = w

theorem masked_zero (mask : Nat) : Masked mask 0 := by simp [Masked]
theorem masked_self (mask : Nat) : Masked mask mask := by simp [Masked]

theorem masked_and {mask a b : Word} (hb : Masked mask b) : Masked mask (a &&& b) := by
  unfold Masked at hb ⊢
  rw [Nat.land_assoc, hb]

theorem masked_or {mask a b : Word} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ||| b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  have ea := congrArg (fun n : Nat => n.testBit i) ha
  have eb := congrArg (fun n : Nat => n.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_or] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem masked_xor {mask a : Word} (ha : Masked mask a) : Masked mask (mask ^^^ a) := by
  unfold Masked at ha ⊢
  apply Nat.eq_of_testBit_eq
  intro i
  have ea := congrArg (fun n : Nat => n.testBit i) ha
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea ⊢
  cases hm : mask.testBit i <;> simp_all


def AvailableWord (mask : Nat) (bank : List Word) (w : Word) : Prop :=
  w = 0 ∨ w = mask ∨ w ∈ bank

def GateWord (mask : Nat) (bank : List Word) (isNot : Bool) (out : Word) : Prop :=
  if isNot then
    ∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a
  else
    ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
      (out = a &&& b ∨ out = a ||| b)

def WordBuilds (mask : Nat) (roots : List Word) : List (Word × Bool) → Prop
  | [] => True
  | (w, b) :: rest => GateWord mask roots b w ∧ WordBuilds mask (w :: roots) rest

def notsOf : List (Word × Bool) → Nat
  | [] => 0
  | (_, b) :: rest => (if b then 1 else 0) + notsOf rest

def Lower (mask : Nat) (roots : List Word) (goal : Word) (maxNot minimum : Nat) : Prop :=
  ∀ vs, WordBuilds mask roots vs → notsOf vs ≤ maxNot →
    AvailableWord mask (vs.map Prod.fst ++ roots) goal → minimum ≤ vs.length

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {b : Bool} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (g : GateWord mask small b out) : GateWord mask big b out := by
  cases b
  · rcases g with ⟨a, b', ha, hb, eq⟩
    exact ⟨a, b', availableWeaken sub ha, availableWeaken sub hb, eq⟩
  · rcases g with ⟨a, ha, eq⟩
    exact ⟨a, availableWeaken sub ha, eq⟩

theorem buildsWeaken {mask : Nat} {small big : List Word} {vs : List (Word × Bool)}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (h : WordBuilds mask small vs) : WordBuilds mask big vs := by
  induction vs generalizing small big with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨w, b⟩ := p
    refine ⟨gateWeaken sub h.1, ih ?_ h.2⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun y hy => Or.inr (Or.inr (List.mem_cons_of_mem _ hy))) (sub x hx)

theorem buildsAppend {mask : Nat} {roots : List Word} {v1 v2 : List (Word × Bool)}
    (h1 : WordBuilds mask roots v1)
    (h2 : WordBuilds mask (v1.map Prod.fst ++ roots) v2) :
    WordBuilds mask roots (v1 ++ v2) := by
  induction v1 generalizing roots with
  | nil => exact h2
  | cons p rest ih =>
    obtain ⟨w, b⟩ := p
    refine ⟨h1.1, ih h1.2 ?_⟩
    apply buildsWeaken _ h2
    intro x hx
    exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm, or_comm] using hx))

theorem notsOf_append (v1 v2 : List (Word × Bool)) :
    notsOf (v1 ++ v2) = notsOf v1 + notsOf v2 := by
  induction v1 with
  | nil => simp [notsOf]
  | cons p rest ih =>
    obtain ⟨w, b⟩ := p
    simp only [List.cons_append, notsOf, ih]
    omega

theorem buildsMap {m n : Nat} (f : Word → Word)
    (hz : f 0 = 0) (hm : f m = n)
    (hxor : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (hand : ∀ a b, f (a &&& b) = f a &&& f b)
    (hor : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word}
    (sup : ∀ v ∈ roots, AvailableWord n bank (f v))
    {vs : List (Word × Bool)} (h : WordBuilds m roots vs) :
    WordBuilds n bank (vs.map fun p => (f p.1, p.2)) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ x ∈ roots, AvailableWord n bank (f x))
      (ha : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases ha with rfl | rfl | hv
    · exact Or.inl hz
    · exact Or.inr (Or.inl hm)
    · exact src v hv
  induction vs generalizing roots bank with
  | nil => trivial
  | cons p rest ih =>
    obtain ⟨w, b⟩ := p
    refine ⟨?_, ih ?_ h.2⟩
    · cases b
      · rcases h.1 with ⟨a, c, ha, hc, rfl | rfl⟩
        · exact ⟨f a, f c, av sup ha, av sup hc, Or.inl (hand a c)⟩
        · exact ⟨f a, f c, av sup ha, av sup hc, Or.inr (hor a c)⟩
      · rcases h.1 with ⟨a, ha, rfl⟩
        exact ⟨f a, av sup ha, hxor a⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun y hy => Or.inr (Or.inr (List.mem_cons_of_mem _ hy))) (sup x hx)

theorem notsOf_map (f : Word → Word) (vs : List (Word × Bool)) :
    notsOf (vs.map fun p => (f p.1, p.2)) = notsOf vs := by
  induction vs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨w, b⟩ := p
    simp [notsOf, ih]

theorem lowerMap {m n : Nat} (f : Word → Word)
    (hz : f 0 = 0) (hm : f m = n)
    (hxor : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (hand : ∀ a b, f (a &&& b) = f a &&& f b)
    (hor : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {maxNot min : Nat}
    (sup : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bnd : Lower n bank (f goal) maxNot min) :
    Lower m roots goal maxNot min := by
  intro vs hbuild hnots hhit
  have hmap := buildsMap f hz hm hxor hand hor sup hbuild
  have hn' : notsOf (vs.map fun p => (f p.1, p.2)) ≤ maxNot := by rw [notsOf_map]; exact hnots
  have hav : AvailableWord n ((vs.map fun p => (f p.1, p.2)).map Prod.fst ++ bank) (f goal) := by
    rcases hhit with rfl | rfl | mem
    · exact Or.inl hz
    · exact Or.inr (Or.inl hm)
    · rcases List.mem_append.mp mem with hv | hr
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        refine Or.inr (Or.inr (List.mem_append_left _ ?_))
        exact List.mem_map.mpr ⟨(f p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
      · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (sup _ hr)
  have res := bnd _ hmap hn' hav
  simpa using res

def swapC01Mask0 : Nat :=
  1 ||| (1 <<< 6) ||| (1 <<< 12) ||| (1 <<< 18) ||| (1 <<< 24) ||| (1 <<< 30)

def swapC01 (w : Word) : Word :=
  let m0 := swapC01Mask0
  let m1 := m0 <<< 1
  let keep := w &&& (fullMask 36 ^^^ (m0 ||| m1))
  keep ||| ((w &&& m0) <<< 1) ||| ((w &&& m1) >>> 1)

theorem swapC01_bit (w i : Nat) :
    (swapC01 w).testBit i =
      if i < 36 then
        if i % 6 == 0 then w.testBit (i + 1)
        else if i % 6 == 1 then w.testBit (i - 1)
        else w.testBit i
      else false := by
  have hk : ∀ j < 36,
      (fullMask 36 ^^^ (swapC01Mask0 ||| (swapC01Mask0 <<< 1))).testBit j =
        (j % 6 != 0 && j % 6 != 1) := by decide +kernel
  have hm0 : ∀ j < 36, swapC01Mask0.testBit j = (j % 6 == 0) := by decide +kernel
  have hlt_k : fullMask 36 ^^^ (swapC01Mask0 ||| (swapC01Mask0 <<< 1)) < 2 ^ 36 := by decide +kernel
  have hlt_0 : swapC01Mask0 < 2 ^ 35 := by decide +kernel
  unfold swapC01
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : i < 36
  · simp only [hi, ↓reduceIte, hk i hi]
    have h1 : (decide (1 ≤ i) && (w.testBit (i - 1) && swapC01Mask0.testBit (i - 1))) =
        (if i % 6 == 1 then w.testBit (i - 1) else false) := by
      by_cases h1 : 1 ≤ i
      · rw [hm0 (i - 1) (by omega)]
        have eqm : ((i - 1) % 6 == 0) = (i % 6 == 1) := by
          cases h : i % 6 == 1 <;> simp_all <;> omega
        rw [eqm]
        cases i % 6 == 1 <;> simp [h1]
      · have iz : i = 0 := by omega
        subst iz; simp
    have h2 : (w.testBit (1 + i) && (decide (1 ≤ 1 + i) && swapC01Mask0.testBit (1 + i - 1))) =
        (if i % 6 == 0 then w.testBit (i + 1) else false) := by
      have eq1 : 1 + i - 1 = i := by omega
      have eq2 : 1 + i = i + 1 := by omega
      rw [eq1, eq2, hm0 i hi]
      cases i % 6 == 0 <;> simp
    rw [h1, h2]
    cases ha : (i % 6 == 0) <;> cases hb : (i % 6 == 1)
    · simp_all
    · simp_all
    · simp_all
    · exfalso; simp at ha hb; omega
  · simp only [hi, ↓reduceIte]
    have e1 : (fullMask 36 ^^^ (swapC01Mask0 ||| (swapC01Mask0 <<< 1))).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_k (Nat.pow_le_pow_right (by decide) (by omega)))
    have e2 : swapC01Mask0.testBit (i - 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_0 (Nat.pow_le_pow_right (by decide) (by omega)))
    have e3 : swapC01Mask0.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_0 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 35 ≤ i)))
    simp [e1, e2, e3]

theorem swapC01_zero : swapC01 0 = 0 := by decide +kernel

theorem swapC01_and (a b : Word) : swapC01 (a &&& b) = swapC01 a &&& swapC01 b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, swapC01_bit, swapC01_bit, swapC01_bit]
  by_cases hi : i < 36
  · simp only [hi, ↓reduceIte]
    by_cases h0 : (i % 6 == 0) = true
    · simp [h0, Nat.testBit_and]
    · by_cases h1 : (i % 6 == 1) = true
      · simp [h0, h1, Nat.testBit_and]
      · simp [h0, h1, Nat.testBit_and]
  · simp [hi]

theorem swapC01_or (a b : Word) : swapC01 (a ||| b) = swapC01 a ||| swapC01 b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, swapC01_bit, swapC01_bit, swapC01_bit]
  by_cases hi : i < 36
  · simp only [hi, ↓reduceIte]
    by_cases h0 : (i % 6 == 0) = true
    · simp [h0, Nat.testBit_or]
    · by_cases h1 : (i % 6 == 1) = true
      · simp [h0, h1, Nat.testBit_or]
      · simp [h0, h1, Nat.testBit_or]
  · simp [hi]

theorem swapC01_xor (a b : Word) : swapC01 (a ^^^ b) = swapC01 a ^^^ swapC01 b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, swapC01_bit, swapC01_bit, swapC01_bit]
  by_cases hi : i < 36
  · simp only [hi, ↓reduceIte]
    by_cases h0 : (i % 6 == 0) = true
    · simp [h0, Nat.testBit_xor]
    · by_cases h1 : (i % 6 == 1) = true
      · simp [h0, h1, Nat.testBit_xor]
      · simp [h0, h1, Nat.testBit_xor]
  · simp [hi]

theorem lowerSwapC01 {m1 m2 g1 g2 : Word} {s1 s2 : List Word} {maxNot min : Nat}
    (old : Lower m1 s1 g1 maxNot min)
    (hm : swapC01 m2 = m1) (hg : swapC01 g2 = g1)
    (hs : ∀ w ∈ s2, AvailableWord m1 s1 (swapC01 w)) :
    Lower m2 s2 g2 maxNot min := by
  apply lowerMap swapC01 swapC01_zero hm (fun a => by rw [swapC01_xor, hm]) swapC01_and swapC01_or hs
  rw [hg]; exact old


inductive Step where
  | un (a z : Nat) : Step
  | bi (a b z : Nat) : Step
  deriving DecidableEq

def Step.out : Step → Nat
  | .un _ z => z
  | .bi _ _ z => z

def Step.uses (g : Step) (v : Nat) : Prop :=
  match g with
  | .un a _ => v = a
  | .bi a b _ => v = a ∨ v = b

def Step.isNot : Step → Nat
  | .un _ _ => 1
  | .bi _ _ _ => 0

def Step.ok (mask : Nat) (av : Finset Nat) : Step → Prop
  | .un a z => a ∈ av ∧ z = mask ^^^ a ∧ z ≠ 0 ∧ z ≠ mask
  | .bi a b z => a ∈ av ∧ b ∈ av ∧ a ≠ b ∧ (z = a &&& b ∨ z = a ||| b) ∧ z ≠ 0 ∧ z ≠ mask

def stepNots : List Step → Nat
  | [] => 0
  | g :: L => g.isNot + stepNots L

def runS (mask goal : Nat) : Finset Nat → List Step → Prop
  | av, [] => goal ∈ av
  | av, g :: L => g.ok mask av ∧ runS mask goal (insert g.out av) L

def usedS (goal : Nat) : List Step → Nat → Prop
  | [], v => v = goal
  | g :: L, v => g.uses v ∨ usedS goal L v

def tightS (mask goal : Nat) : Finset Nat → List Step → Prop
  | av, [] => goal ∈ av
  | av, g :: L => g.ok mask av ∧ g.out ∉ av ∧ usedS goal L g.out ∧ tightS mask goal (insert g.out av) L

def normalS (mask : Nat) : Finset Nat → List Step → Prop
  | _, [] => True
  | av, g :: L =>
    (∀ g2 ∈ L.head?, ¬ (g2.ok mask av ∧ g2.out < g.out)) ∧ normalS mask (insert g.out av) L

theorem step_ok_mono {mask : Nat} {av av' : Finset Nat} {g : Step} (hsub : av ⊆ av') (h : g.ok mask av) :
    g.ok mask av' := by
  cases g with
  | un a z => exact ⟨hsub h.1, h.2⟩
  | bi a b z => exact ⟨hsub h.1, hsub h.2.1, h.2.2⟩

theorem runS_used_drop {mask goal : Nat} : ∀ (L : List Step) (av : Finset Nat) (w : Nat),
    ¬ usedS goal L w → runS mask goal (insert w av) L → runS mask goal av L
  | [], av, w, hu, ht => (Finset.mem_insert.mp ht).resolve_left (fun e => hu e.symm)
  | .un a z :: L, av, w, hu, ⟨⟨ha, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl e.symm)
    have hu' : ¬ usedS goal L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact runS_used_drop L (insert z av) w hu' hr
  | .bi a b z :: L, av, w, hu, ⟨⟨ha, hb, hab, hz, h0, h1⟩, hr⟩ => by
    have ha' : a ≠ w := fun e => hu (Or.inl (Or.inl e.symm))
    have hb' : b ≠ w := fun e => hu (Or.inl (Or.inr e.symm))
    have hu' : ¬ usedS goal L w := fun h => hu (Or.inr h)
    refine ⟨⟨(Finset.mem_insert.mp ha).resolve_left ha', (Finset.mem_insert.mp hb).resolve_left hb', hab, hz, h0, h1⟩, ?_⟩
    rw [Finset.insert_comm] at hr
    exact runS_used_drop L (insert z av) w hu' hr

theorem runS_of_tightS {mask goal : Nat} : ∀ (L : List Step) (av : Finset Nat),
    tightS mask goal av L → runS mask goal av L
  | [], _, h => h
  | _ :: L, _, ⟨hok, _, _, ht⟩ => ⟨hok, runS_of_tightS L _ ht⟩

theorem tightenS {mask goal : Nat} : ∀ (L : List Step) (av : Finset Nat), runS mask goal av L →
    ∃ L', L'.length ≤ L.length ∧ stepNots L' ≤ stepNots L ∧ tightS mask goal av L' := by
  have aux : ∀ n (M : List Step) (av0 : Finset Nat), M.length ≤ n → runS mask goal av0 M →
      ∃ M', M'.length ≤ M.length ∧ stepNots M' ≤ stepNots M ∧ tightS mask goal av0 M' := by
    intro n; induction n with
    | zero =>
      intro M av0 hM hr0
      cases M with
      | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
      | cons _ _ => simp at hM
    | succ n ihn =>
      intro M av0 hM hr0
      cases M with
      | nil => exact ⟨[], Nat.le_refl _, Nat.le_refl _, hr0⟩
      | cons g0 M0 =>
        obtain ⟨hok0, hr1⟩ := hr0
        obtain ⟨M1, hM1, hn1, ht1⟩ := ihn M0 (insert g0.out av0) (by simp at hM; omega) hr1
        by_cases hm0 : g0.out ∈ av0
        · rw [Finset.insert_eq_of_mem hm0] at ht1
          exact ⟨M1, by simp; omega, by simp [stepNots]; omega, ht1⟩
        · by_cases hu0 : usedS goal M1 g0.out
          · exact ⟨g0 :: M1, by simp; omega, by simp [stepNots]; omega, hok0, hm0, hu0, ht1⟩
          · obtain ⟨M2, hM2, hn2, ht2⟩ := ihn M1 av0 (by simp at hM; omega)
              (runS_used_drop M1 av0 g0.out hu0 (runS_of_tightS M1 _ ht1))
            exact ⟨M2, by simp; omega, by simp [stepNots]; omega, ht2⟩
  intro L av hr
  exact aux L.length L av (Nat.le_refl _) hr

def invsS : List Step → Nat
  | [] => 0
  | g :: L => (L.filter (fun g2 => decide (g2.out < g.out))).length + invsS L

theorem swap_invsS (g1 g2 : Step) (L : List Step) (h : g2.out < g1.out) :
    invsS (g2 :: g1 :: L) < invsS (g1 :: g2 :: L) := by
  have h1 : decide (g2.out < g1.out) = true := decide_eq_true h
  have h2 : decide (g1.out < g2.out) = false := decide_eq_false (Nat.not_lt_of_gt h)
  simp only [invsS, List.filter_cons, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
  omega

theorem not_uses_of_ok_fresh {mask : Nat} {av : Finset Nat} {g1 g2 : Step}
    (hfresh : g1.out ∉ av) (hok : g2.ok mask av) : ¬ g2.uses g1.out := by
  cases g2 with
  | un a z => intro h; exact hfresh (h ▸ hok.1)
  | bi a b z => rintro (h | h); exact hfresh (h ▸ hok.1); exact hfresh (h ▸ hok.2.1)

theorem usedS_iff (goal : Nat) (L : List Step) (v : Nat) :
    usedS goal L v ↔ v = goal ∨ ∃ g ∈ L, g.uses v := by
  induction L with
  | nil => simp [usedS]
  | cons g L ih => simp [usedS, ih]; tauto

theorem usedS_perm {goal : Nat} {L1 L2 : List Step} (hp : L1.Perm L2) (v : Nat) :
    usedS goal L1 v ↔ usedS goal L2 v := by
  simp only [usedS_iff]
  constructor
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mp hg, hu⟩
  · rintro (h | ⟨g, hg, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hp.mem_iff.mpr hg, hu⟩

theorem stepNots_perm {L1 L2 : List Step} (hp : L1.Perm L2) : stepNots L1 = stepNots L2 := by
  induction hp with
  | nil => rfl
  | cons g _ ih => simp [stepNots, ih]
  | swap g1 g2 _ => simp [stepNots]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sort_normal_tightS {mask goal : Nat} : ∀ (L : List Step) (av : Finset Nat),
    tightS mask goal av L →
    ∃ L', L'.length = L.length ∧ stepNots L' = stepNots L ∧ tightS mask goal av L' ∧ normalS mask av L' := by
  have aux : ∀ (m : Nat) (L : List Step) (av : Finset Nat),
      invsS L ≤ m → tightS mask goal av L →
      ∃ L', L'.Perm L ∧ tightS mask goal av L' ∧ normalS mask av L' := by
    intro m; induction m with
    | zero =>
      intro L av hm ht
      refine ⟨L, List.Perm.refl _, ht, ?_⟩
      clear ht
      induction L generalizing av with
      | nil => trivial
      | cons g1 L ih =>
        simp only [invsS, Nat.le_zero, Nat.add_eq_zero_iff] at hm
        refine ⟨?_, ih (insert g1.out av) (by omega)⟩
        cases L with
        | nil => simp
        | cons g2 L' =>
          intro g hg hbad
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
          subst hg
          have hc := hm.1
          simp only [List.filter_cons, decide_eq_true hbad.2, ite_true, List.length_cons] at hc
          omega
    | succ m ih =>
      have step : ∀ (L : List Step) (av : Finset Nat), tightS mask goal av L →
          (∃ L', L'.Perm L ∧ tightS mask goal av L' ∧ invsS L' < invsS L) ∨ normalS mask av L := by
        intro L; induction L with
        | nil => intro _ _; exact Or.inr trivial
        | cons g1 L ihL =>
          intro av ht
          cases L with
          | nil => exact Or.inr ⟨by simp, trivial⟩
          | cons g2 L' =>
            by_cases hbad : g2.ok mask av ∧ g2.out < g1.out
            · left
              obtain ⟨hok1, hf1, hu1, hok2, hf2, hu2, ht'⟩ := ht
              have hnu : ¬ g2.uses g1.out := not_uses_of_ok_fresh hf1 hbad.1
              have hu1' : usedS goal L' g1.out := hu1.resolve_left hnu
              have hne : g2.out ≠ g1.out := fun e => hf2 (e ▸ Finset.mem_insert_self _ _)
              have hf2' : g2.out ∉ av := fun hm => hf2 (Finset.mem_insert_of_mem hm)
              have hf1' : g1.out ∉ insert g2.out av := by
                intro hm; rcases Finset.mem_insert.mp hm with e | hm
                · exact hne e.symm
                · exact hf1 hm
              refine ⟨g2 :: g1 :: L', List.Perm.swap g1 g2 L', ?_, swap_invsS g1 g2 L' hbad.2⟩
              refine ⟨hbad.1, hf2', Or.inr hu2, step_ok_mono (Finset.subset_insert _ _) hok1, hf1', hu1', ?_⟩
              simpa [Finset.insert_comm] using ht'
            · rcases ihL (insert g1.out av) ht.2.2.2 with ⟨L2, hp2, ht2, hi2⟩ | hno
              · left
                have hfl : (L2.filter (fun g => decide (g.out < g1.out))).length =
                    ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length :=
                  (hp2.filter _).length_eq
                refine ⟨g1 :: L2, hp2.cons g1, ⟨ht.1, ht.2.1, (usedS_perm hp2 g1.out).mpr ht.2.2.1, ht2⟩, ?_⟩
                show (L2.filter (fun g => decide (g.out < g1.out))).length + invsS L2 <
                  ((g2 :: L').filter (fun g => decide (g.out < g1.out))).length + invsS (g2 :: L')
                rw [hfl]; omega
              · exact Or.inr ⟨by intro g hg; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg; subst hg; exact hbad, hno⟩
      intro L av hm ht
      rcases step L av ht with ⟨L1, hp1, ht1, hi1⟩ | hno
      · obtain ⟨L2, hp2, ht2, hn2⟩ := ih L1 av (by omega) ht1
        exact ⟨L2, hp2.trans hp1, ht2, hn2⟩
      · exact ⟨L, List.Perm.refl _, ht, hno⟩
  intro L av ht
  obtain ⟨L', hp, ht', hn⟩ := aux (invsS L) L av (Nat.le_refl _) ht
  exact ⟨L', hp.length_eq, stepNots_perm hp, ht', hn⟩

theorem runS_from_wordBuilds_aux {mask goal : Nat} {roots : List Word} {vs : List (Word × Bool)}
    {av : Finset Word}
    (hav_mask : ∀ w ∈ av, Masked mask w)
    (hsub : ∀ w ∈ roots, w = 0 ∨ w = mask ∨ w ∈ av)
    (hprop : goal ≠ 0 ∧ goal ≠ mask)
    (hb : WordBuilds mask roots vs)
    (hhit : AvailableWord mask (vs.map Prod.fst ++ roots) goal) :
    ∃ L : List Step, L.length ≤ vs.length ∧ stepNots L ≤ notsOf vs ∧ runS mask goal av L := by
  have hmem : goal ∈ vs.map Prod.fst ++ roots := (hhit.resolve_left hprop.1).resolve_left hprop.2
  induction vs generalizing roots av with
  | nil =>
    have hg : goal ∈ roots := by simpa using hmem
    rcases hsub goal hg with h0 | hm | ha
    · exact absurd h0 hprop.1
    · exact absurd hm hprop.2
    · exact ⟨[], Nat.le_refl _, Nat.le_refl _, ha⟩
  | cons p rest ih =>
    obtain ⟨w, b⟩ := p
    have cl {x : Word} (hx : AvailableWord mask roots x) : x = 0 ∨ x = mask ∨ x ∈ av := by
      rcases hx with rfl | rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact hsub x hm
    have hmem' : goal ∈ rest.map Prod.fst ++ w :: roots := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem
    by_cases hw_av : w = 0 ∨ w = mask ∨ w ∈ av
    · have hsub' : ∀ x ∈ w :: roots, x = 0 ∨ x = mask ∨ x ∈ av := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hw_av
        · exact hsub x hx
      obtain ⟨L, hlen, hnots, hrun⟩ := ih hav_mask hsub' hb.2 (Or.inr (Or.inr hmem')) hmem'
      exact ⟨L, by simp; omega, by simp [notsOf]; omega, hrun⟩
    · have hw0 : w ≠ 0 := fun h => hw_av (Or.inl h)
      have hwm : w ≠ mask := fun h => hw_av (Or.inr (Or.inl h))
      have hwa : w ∉ av := fun h => hw_av (Or.inr (Or.inr h))
      have hm_w : Masked mask w := by
        cases b
        · rcases hb.1 with ⟨a, c, ha, hc, rfl | rfl⟩
          · have mC : Masked mask c := by
              rcases cl hc with h0 | hm | ha'
              · rw [h0]; exact masked_zero mask
              · rw [hm]; exact masked_self mask
              · exact hav_mask c ha'
            exact masked_and mC
          · have mA : Masked mask a := by
              rcases cl ha with h0 | hm | ha'
              · rw [h0]; exact masked_zero mask
              · rw [hm]; exact masked_self mask
              · exact hav_mask a ha'
            have mC : Masked mask c := by
              rcases cl hc with h0 | hm | ha'
              · rw [h0]; exact masked_zero mask
              · rw [hm]; exact masked_self mask
              · exact hav_mask c ha'
            exact masked_or mA mC
        · rcases hb.1 with ⟨a, ha, rfl⟩
          have mA : Masked mask a := by
            rcases cl ha with h0 | hm | ha'
            · rw [h0]; exact masked_zero mask
            · rw [hm]; exact masked_self mask
            · exact hav_mask a ha'
          exact masked_xor mA
      have hav_mask' : ∀ x ∈ insert w av, Masked mask x := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hm_w
        · exact hav_mask x hx
      have hsub' : ∀ x ∈ w :: roots, x = 0 ∨ x = mask ∨ x ∈ insert w av := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rcases hsub x hx with h0 | hm | ha
          · exact Or.inl h0
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem ha))
      obtain ⟨L, hlen, hnots, hrun⟩ := ih hav_mask' hsub' hb.2 (Or.inr (Or.inr hmem')) hmem'
      cases b
      · rcases hb.1 with ⟨a, c, ha, hc, hzc⟩
        have absorb : ∀ x, Masked mask x → x ||| mask = mask := by
          intro x hx; apply Nat.eq_of_testBit_eq; intro i
          have e := congrArg (fun n : Nat => n.testBit i) hx
          simp only [Nat.testBit_and, Nat.testBit_or] at e ⊢
          cases hm : mask.testBit i <;> simp_all
        rcases cl ha with ha0 | ham | ha'
        · rw [ha0] at hzc
          rcases hzc with rfl | rfl
          · exact absurd (by simp) hw0
          · rcases cl hc with hc0 | hcm | hc'
            · rw [hc0] at hw0; exact absurd (by simp) hw0
            · rw [hcm] at hwm; exact absurd (by simp) hwm
            · exact absurd (by simpa using hc') hwa
        · rw [ham] at hzc
          rcases hzc with rfl | rfl
          · rcases cl hc with hc0 | hcm | hc'
            · rw [hc0] at hw0; exact absurd (by simp) hw0
            · rw [hcm] at hwm; exact absurd (by simp) hwm
            · have mc := hav_mask c hc'
              have eqc : mask &&& c = c := by rw [Nat.land_comm]; exact mc
              exact absurd (by simpa [eqc] using hc') hwa
          · rcases cl hc with hc0 | hcm | hc'
            · rw [hc0] at hwm; exact absurd (by simp) hwm
            · rw [hcm] at hwm; exact absurd (by simp) hwm
            · have mc := hav_mask c hc'
              exact absurd (by rw [Nat.lor_comm, absorb c mc]) hwm
        · rcases cl hc with hc0 | hcm | hc'
          · rw [hc0] at hzc
            rcases hzc with rfl | rfl
            · exact absurd (by simp) hw0
            · exact absurd (by simpa using ha') hwa
          · rw [hcm] at hzc
            rcases hzc with rfl | rfl
            · have ma : a &&& mask = a := hav_mask a ha'
              rw [ma] at hwa; exact absurd ha' hwa
            · have ma := hav_mask a ha'
              exact absurd (absorb a ma) hwm
          · by_cases hac : a = c
            · subst hac
              rcases hzc with rfl | rfl <;> exact absurd (by simpa using ha') hwa
            · exact ⟨.bi a c w :: L, by simp; omega, by simp [stepNots, Step.isNot, notsOf]; omega,
                ⟨ha', hc', hac, hzc, hw0, hwm⟩, hrun⟩
      · rcases hb.1 with ⟨a, ha, rfl⟩
        rcases cl ha with ha0 | ham | ha'
        · rw [ha0] at hwm; exact absurd (by simp) hwm
        · rw [ham] at hw0; exact absurd (by simp) hw0
        · exact ⟨.un a (mask ^^^ a) :: L, by simp; omega, by simp [stepNots, Step.isNot, notsOf]; omega,
            ⟨ha', rfl, hw0, hwm⟩, hrun⟩

def usedB (goal : Nat) : List Step → Nat → Bool
  | [], v => v == goal
  | .un a _ :: L, v => (v == a) || usedB goal L v
  | .bi a b _ :: L, v => (v == a) || (v == b) || usedB goal L v

theorem usedB_iff (goal : Nat) (L : List Step) (v : Nat) :
    usedB goal L v = true ↔ usedS goal L v := by
  induction L with
  | nil => simp [usedB, usedS]
  | cons g L ih =>
    cases g <;> simp [usedB, usedS, Step.uses, ih, or_assoc]

def liveSet (goal : Nat) (av : Finset Nat) (L : List Step) : Finset Nat :=
  av.filter fun v => usedB goal L v = true

theorem mem_liveSet {goal : Nat} {av : Finset Nat} {L : List Step} {x : Nat} :
    x ∈ liveSet goal av L ↔ x ∈ av ∧ usedS goal L x := by
  simp [liveSet, usedB_iff]

theorem tightS_live {mask goal : Nat} : ∀ (L : List Step) (av : Finset Nat),
    tightS mask goal av L →
    tightS mask goal (liveSet goal av L) L ∧
    (liveSet goal av L).card + stepNots L ≤ L.length + 1 := by
  intro L
  induction L with
  | nil =>
    intro av ht
    have hmem : goal ∈ liveSet goal av [] := mem_liveSet.mpr ⟨ht, rfl⟩
    have hsub : liveSet goal av [] ⊆ {goal} := by
      intro x hx; exact Finset.mem_singleton.mpr (mem_liveSet.mp hx).2
    have hcard : (liveSet goal av []).card ≤ 1 := by
      have := Finset.card_le_card hsub; simpa using this
    exact ⟨hmem, by simp [stepNots]; omega⟩
  | cons g L ih =>
    intro av ⟨hok, hfr, hu, ht⟩
    obtain ⟨htL, hcardL⟩ := ih (insert g.out av) ht
    have hsub_back : liveSet goal (insert g.out av) L ⊆ insert g.out (liveSet goal av (g :: L)) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_liveSet.mp hx
      rcases Finset.mem_insert.mp hx1 with rfl | hxa
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mem_liveSet.mpr ⟨hxa, Or.inr hx2⟩)
    have hok_live : g.ok mask (liveSet goal av (g :: L)) := by
      cases g with
      | un a z => exact ⟨mem_liveSet.mpr ⟨hok.1, Or.inl rfl⟩, hok.2⟩
      | bi a b z => exact ⟨mem_liveSet.mpr ⟨hok.1, Or.inl (Or.inl rfl)⟩,
                           mem_liveSet.mpr ⟨hok.2.1, Or.inl (Or.inr rfl)⟩, hok.2.2⟩
    have hfr_live : g.out ∉ liveSet goal av (g :: L) := fun hm => hfr (mem_liveSet.mp hm).1
    have ht_ins : tightS mask goal (insert g.out (liveSet goal av (g :: L))) L := by
      have mono : ∀ (M : List Step) (s1 s2 s3 : Finset Nat),
          s1 ⊆ s2 → s2 ⊆ s3 → tightS mask goal s1 M → tightS mask goal s3 M →
          tightS mask goal s2 M := by
        intro M; induction M with
        | nil => intro s1 s2 _ h12 _ h1 _; exact h12 h1
        | cons m M ihM =>
          intro s1 s2 s3 h12 h23 h1 h3
          refine ⟨step_ok_mono h12 h1.1, fun hm => h3.2.1 (h23 hm), h1.2.2.1,
            ihM _ _ _ (Finset.insert_subset_insert _ h12) (Finset.insert_subset_insert _ h23) h1.2.2.2 h3.2.2.2⟩
      have h23 : insert g.out (liveSet goal av (g :: L)) ⊆ insert g.out av := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (mem_liveSet.mp hx).1
      exact mono L _ _ _ hsub_back h23 htL ht
    have hgo_mem : g.out ∈ liveSet goal (insert g.out av) L :=
      mem_liveSet.mpr ⟨Finset.mem_insert_self _ _, hu⟩
    have hcard_live : (liveSet goal av (g :: L)).card + g.isNot ≤
        (liveSet goal (insert g.out av) L).card + 1 := by
      cases g with
      | un a z =>
        have hsub : liveSet goal av (.un a z :: L) ⊆
            insert a ((liveSet goal (insert z av) L).erase z) := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_liveSet.mp hx
          rcases hx2 with rfl | huL
          · exact Finset.mem_insert_self _ _
          · have hxz : x ≠ z := fun e => hfr (e ▸ hx1)
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨hxz, mem_liveSet.mpr ⟨Finset.mem_insert_of_mem hx1, huL⟩⟩)
        have c1 := Finset.card_le_card hsub
        have c2 := Finset.card_insert_le a ((liveSet goal (insert z av) L).erase z)
        have c3 : ((liveSet goal (insert z av) L).erase z).card + 1 = (liveSet goal (insert z av) L).card :=
          Finset.card_erase_add_one hgo_mem
        change (liveSet goal av (.un a z :: L)).card + 1 ≤ (liveSet goal (insert z av) L).card + 1
        omega
      | bi a b z =>
        have hsub : liveSet goal av (.bi a b z :: L) ⊆
            insert a (insert b ((liveSet goal (insert z av) L).erase z)) := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_liveSet.mp hx
          rcases hx2 with (rfl | rfl) | huL
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · have hxz : x ≠ z := fun e => hfr (e ▸ hx1)
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨hxz, mem_liveSet.mpr ⟨Finset.mem_insert_of_mem hx1, huL⟩⟩))
        have c1 := Finset.card_le_card hsub
        have c2 := Finset.card_insert_le a (insert b ((liveSet goal (insert z av) L).erase z))
        have c2b := Finset.card_insert_le b ((liveSet goal (insert z av) L).erase z)
        have c3 : ((liveSet goal (insert z av) L).erase z).card + 1 = (liveSet goal (insert z av) L).card :=
          Finset.card_erase_add_one hgo_mem
        change (liveSet goal av (.bi a b z :: L)).card + 0 ≤ (liveSet goal (insert z av) L).card + 1
        omega
    refine ⟨⟨hok_live, hfr_live, hu, ht_ins⟩, ?_⟩
    simp only [stepNots, List.length_cons] at *
    omega

theorem normalS_sub {mask : Nat} : ∀ (L : List Step) (s1 s2 : Finset Nat),
    s1 ⊆ s2 → normalS mask s2 L → normalS mask s1 L
  | [], _, _, _, _ => trivial
  | g :: L, s1, s2, h12, ⟨hhead, hrest⟩ =>
    ⟨fun g2 hg ⟨hok, hlt⟩ => hhead g2 hg ⟨step_ok_mono h12 hok, hlt⟩,
     normalS_sub L (insert g.out s1) (insert g.out s2) (Finset.insert_subset_insert _ h12) hrest⟩


def mask16 : Nat := 65535
def full256 : Nat := fullMask 256
def rowMult16 : Nat :=
  let a := 1 ||| (1 <<< 16)
  let b := a ||| (a <<< 32)
  let c := b ||| (b <<< 64)
  c ||| (c <<< 128)

def forceN {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

theorem forceN_eq {α : Type} (x : Nat) (f : Nat → α) : forceN x f = f x := by
  cases x <;> rfl

def rowSpread16 (r : Nat) : Nat := r * rowMult16

def colSpread16 (c : Nat) : Nat := c * mask16

def rowOr16 (p : Nat) : Nat :=
  let a := Nat.lor p (Nat.shiftRight p 128)
  let b := Nat.lor a (Nat.shiftRight a 64)
  let c := Nat.lor b (Nat.shiftRight b 32)
  let d := Nat.lor c (Nat.shiftRight c 16)
  Nat.land d mask16

def colOr16 (p : Nat) : Nat :=
  let a := Nat.lor p (Nat.shiftRight p 8)
  let b := Nat.lor a (Nat.shiftRight a 4)
  let c := Nat.lor b (Nat.shiftRight b 2)
  let d := Nat.lor c (Nat.shiftRight c 1)
  Nat.land d rowMult16

def hull16 (p : Nat) : Nat :=
  forceN (rowOr16 p) fun r =>
  forceN (colOr16 p) fun c =>
    Nat.land (c * mask16) (r * rowMult16)

theorem rowMult16_bit (k : Nat) :
    rowMult16.testBit k = (decide (k < 256) && decide (k % 16 = 0)) := by
  by_cases hk : k < 256
  · revert k
    have : ∀ k : Fin 256, rowMult16.testBit k.val = (decide (k.val < 256) && decide (k.val % 16 = 0)) := by
      decide +kernel
    intro k hk; exact this ⟨k, hk⟩
  · have hlt : rowMult16 < 2 ^ 256 := by decide +kernel
    have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 ≤ k)))
    simp [hk, hf]

theorem mask16_bit (k : Nat) : mask16.testBit k = decide (k < 16) := by
  change (2 ^ 16 - 1).testBit k = _
  exact Nat.testBit_two_pow_sub_one 16 k

theorem doubleRowL {s : Nat} {x : Nat} {f : Nat → Bool}
    (hs : 16 ∣ s) (hx : ∀ k, x.testBit k = (decide (k < s) && f (k % 16))) (k : Nat) :
    (Nat.lor x (Nat.shiftLeft x s)).testBit k = (decide (k < 2 * s) && f (k % 16)) := by
  change (x ||| (x <<< s)).testBit k = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, hx k, hx (k - s)]
  by_cases h1 : k < s
  · have h2 : ¬ (s ≤ k) := by omega
    have h3 : k < 2 * s := by omega
    simp [h1, h2, h3]
  · have h2 : s ≤ k := by omega
    have hmod : (k - s) % 16 = k % 16 := by
      obtain ⟨q, rfl⟩ := hs
      omega
    by_cases h3 : k < 2 * s
    · have h4 : k - s < s := by omega
      simp [h1, h2, h3, h4, hmod]
    · have h4 : ¬ (k - s < s) := by omega
      simp [h1, h2, h3, h4]

theorem add_eq_or_of_and_zero : ∀ x y : Nat, x &&& y = 0 → x + y = x ||| y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y h
    by_cases hx : x = 0
    · subst hx; simp
    · have hdiv : (x / 2) &&& (y / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n : Nat => n.testBit (k + 1)) h
        simpa [Nat.testBit_and, Nat.testBit_div_two] using hk
      have hsub := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2) hdiv
      have h0 : (x &&& y).testBit 0 = false := by rw [h]; rfl
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
      have hmod : (x % 2) + (y % 2) = (x ||| y) % 2 := by
        have hlor0 : (x ||| y).testBit 0 = (x.testBit 0 || y.testBit 0) := Nat.testBit_or x y 0
        simp only [Nat.testBit_zero] at hlor0
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        have hxy2 : (x ||| y) % 2 = 0 ∨ (x ||| y) % 2 = 1 := by omega
        rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2 <;> rcases hxy2 with hxy2 | hxy2
        · rw [hx2, hy2, hxy2]
        · rw [hx2, hy2, hxy2] at hlor0; simp at hlor0
        · rw [hx2, hy2, hxy2] at hlor0; simp at hlor0
        · rw [hx2, hy2, hxy2]
        · rw [hx2, hy2, hxy2] at hlor0; simp at hlor0
        · rw [hx2, hy2, hxy2]
        · rw [hx2, hy2] at h0; simp at h0
        · rw [hx2, hy2] at h0; simp at h0
      have hdiv_or : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp [Nat.testBit_div_two, Nat.testBit_or]
      omega

theorem mul_one_add_two_pow_eq_or {x s : Nat} (h : ∀ k, (x.testBit k && (x <<< s).testBit k) = false) :
    x * (1 + 2 ^ s) = Nat.lor x (Nat.shiftLeft x s) := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.shiftLeft_eq]
  change x + (x <<< s) = x ||| (x <<< s)
  apply add_eq_or_of_and_zero
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.zero_testBit]; exact h k

theorem doubleRowMul {s : Nat} {x : Nat} {f : Nat → Bool}
    (hx : ∀ k, x.testBit k = (decide (k < s) && f (k % 16))) :
    x * (1 + 2 ^ s) = Nat.lor x (Nat.shiftLeft x s) := by
  apply mul_one_add_two_pow_eq_or; intro k
  rw [Nat.testBit_shiftLeft, hx k]
  by_cases hk : k < s
  · have : ¬ (s ≤ k) := by omega
    simp [hk, this]
  · simp [hk]

theorem rowSpread16_bit (r : Nat) (hr : ∀ k ≥ 16, r.testBit k = false) (k : Nat) :
    (rowSpread16 r).testBit k = (decide (k < 256) && r.testBit (k % 16)) := by
  have h0 : ∀ j, r.testBit j = (decide (j < 16) && r.testBit (j % 16)) := by
    intro j; by_cases hj : j < 16
    · simp [hj, Nat.mod_eq_of_lt hj]
    · simp [hj, hr j (by omega)]
  have h1 := doubleRowL (s := 16) (by decide) h0
  have h2 := doubleRowL (s := 32) (by decide) h1
  have h3 := doubleRowL (s := 64) (by decide) h2
  have h4 := doubleRowL (s := 128) (by decide) h3
  have hrm : rowMult16 = (((1 + 2 ^ 16) * (1 + 2 ^ 32)) * (1 + 2 ^ 64)) * (1 + 2 ^ 128) := by
    decide +kernel
  unfold rowSpread16
  rw [hrm, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
      doubleRowMul h0, doubleRowMul h1, doubleRowMul h2, doubleRowMul h3]
  exact h4 k

theorem doubleColL {s : Nat} {x : Nat} {f : Nat → Bool}
    (hs : s ≤ 8) (hx : ∀ k, x.testBit k = (decide (k < 256) && decide (k % 16 < s) && f (k / 16))) (k : Nat) :
    (Nat.lor x (Nat.shiftLeft x s)).testBit k =
      (decide (k < 256) && decide (k % 16 < 2 * s) && f (k / 16)) := by
  change (x ||| (x <<< s)).testBit k = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, hx k, hx (k - s)]
  by_cases hk : k < 256
  · by_cases hm : k % 16 < s
    · by_cases hsk : s ≤ k
      · have hmod : ¬ ((k - s) % 16 < s) := by omega
        simp [hk, hm, hsk, hmod, show k % 16 < 2 * s by omega]
      · simp [hk, hm, hsk, show k % 16 < 2 * s by omega]
    · have hsk : s ≤ k := by omega
      have hdiv : (k - s) / 16 = k / 16 := by omega
      have hlt : k - s < 256 := by omega
      by_cases hm2 : k % 16 < 2 * s
      · have hmod : (k - s) % 16 < s := by omega
        simp [hk, hm, hsk, hdiv, hlt, hm2, hmod]
      · have hmod : ¬ ((k - s) % 16 < s) := by omega
        simp [hk, hm, hsk, hlt, hm2, hmod]
  · by_cases hsk : s ≤ k
    · by_cases hlt : k - s < 256
      · have hmod : ¬ ((k - s) % 16 < s) := by omega
        simp [hk, hsk, hlt, hmod]
      · simp [hk, hsk, hlt]
    · simp [hk, hsk]

theorem doubleColMul {s : Nat} {x : Nat} {f : Nat → Bool}
    (hs : s ≤ 8) (hx : ∀ k, x.testBit k = (decide (k < 256) && decide (k % 16 < s) && f (k / 16))) :
    x * (1 + 2 ^ s) = Nat.lor x (Nat.shiftLeft x s) := by
  apply mul_one_add_two_pow_eq_or; intro k
  rw [Nat.testBit_shiftLeft, hx k, hx (k - s)]
  by_cases h1 : k < 256 <;> by_cases h2 : k % 16 < s <;> by_cases h3 : s ≤ k
  · have : ¬ ((k - s) % 16 < s) := by omega
    simp [h1, h2, h3, this]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

theorem colSpread16_bit (c : Nat) (hc : ∀ k, (k ≥ 256 ∨ k % 16 ≠ 0) → c.testBit k = false) (k : Nat) :
    (colSpread16 c).testBit k = (decide (k < 256) && c.testBit (16 * (k / 16))) := by
  have h0 : ∀ j, c.testBit j = (decide (j < 256) && decide (j % 16 < 1) && c.testBit (16 * (j / 16))) := by
    intro j
    by_cases h1 : j < 256
    · by_cases h2 : j % 16 = 0
      · have eqj : 16 * (j / 16) = j := by omega
        simp [h1, h2, eqj]
      · have hlt : ¬ (j % 16 < 1) := by omega
        simp [h1, hlt, hc j (Or.inr h2)]
    · simp [h1, hc j (Or.inl (by omega))]
  have h1 := doubleColL (f := fun q => c.testBit (16 * q)) (s := 1) (by decide) h0
  have h2 := doubleColL (f := fun q => c.testBit (16 * q)) (s := 2) (by decide) h1
  have h3 := doubleColL (f := fun q => c.testBit (16 * q)) (s := 4) (by decide) h2
  have h4 := doubleColL (f := fun q => c.testBit (16 * q)) (s := 8) (by decide) h3
  have hk := h4 k
  have hm : k % 16 < 2 * 8 := Nat.mod_lt _ (by decide)
  have hcm : mask16 = (((1 + 2 ^ 1) * (1 + 2 ^ 2)) * (1 + 2 ^ 4)) * (1 + 2 ^ 8) := by
    decide +kernel
  unfold colSpread16
  rw [hcm, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
      doubleColMul (f := fun q => c.testBit (16 * q)) (s := 1) (by decide) h0,
      doubleColMul (f := fun q => c.testBit (16 * q)) (s := 2) (by decide) h1,
      doubleColMul (f := fun q => c.testBit (16 * q)) (s := 4) (by decide) h2,
      doubleColMul (f := fun q => c.testBit (16 * q)) (s := 8) (by decide) h3]
  rw [hk, decide_eq_true hm, Bool.and_true]

theorem doubleOrR {s m n : Nat} {x p : Nat}
    (hx : ∀ k, x.testBit k = true ↔ ∃ t < n, p.testBit (k + m * t) = true) (hsm : s = m * n) (k : Nat) :
    (Nat.lor x (Nat.shiftRight x s)).testBit k = true ↔ ∃ t < 2 * n, p.testBit (k + m * t) = true := by
  change (x ||| (x >>> s)).testBit k = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, hx k, hx (s + k)]
  constructor
  · rintro (⟨t, ht, hp⟩ | ⟨t, ht, hp⟩)
    · exact ⟨t, by omega, hp⟩
    · refine ⟨n + t, by omega, ?_⟩
      rwa [show k + m * (n + t) = s + k + m * t by rw [hsm, Nat.mul_add]; omega]
  · rintro ⟨t, ht, hp⟩
    by_cases h : t < n
    · exact Or.inl ⟨t, h, hp⟩
    · refine Or.inr ⟨t - n, by omega, ?_⟩
      rwa [show s + k + m * (t - n) = k + m * t by
        rw [hsm]; have : m * n + m * (t - n) = m * t := by rw [← Nat.mul_add]; congr 1; omega
        omega]

theorem rowOr16_bit (p : Nat) (j : Nat) :
    (rowOr16 p).testBit j = true ↔ j < 16 ∧ ∃ i < 16, p.testBit (16 * i + j) = true := by
  have stepR (s : Nat) (x : Nat) (k : Nat) :
      (Nat.lor x (Nat.shiftRight x s)).testBit k = true ↔ x.testBit k = true ∨ x.testBit (s + k) = true := by
    change (x ||| (x >>> s)).testBit k = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  have d1 : ∀ k, (Nat.lor p (Nat.shiftRight p 128)).testBit k = true ↔
      ∃ t < 2, p.testBit (k + 128 * t) = true := by
    intro k; rw [stepR]; constructor
    · rintro (h | h)
      · exact ⟨0, by decide, by simpa using h⟩
      · exact ⟨1, by decide, by rwa [show k + 128 * 1 = 128 + k by omega]⟩
    · rintro ⟨t, ht, h⟩
      by_cases h0 : t = 0
      · rw [h0] at h; exact Or.inl (by simpa using h)
      · have h1 : t = 1 := by omega
        rw [h1] at h; exact Or.inr (by rwa [show 128 + k = k + 128 * 1 by omega])
  have d2 : ∀ k, (Nat.lor (Nat.lor p (Nat.shiftRight p 128)) (Nat.shiftRight (Nat.lor p (Nat.shiftRight p 128)) 64)).testBit k = true ↔
      ∃ t < 4, p.testBit (k + 64 * t) = true := by
    intro k; rw [stepR, d1, d1]; constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨2 * t, by omega, by rwa [show k + 64 * (2 * t) = k + 128 * t by omega]⟩
      · exact ⟨2 * t + 1, by omega, by rwa [show k + 64 * (2 * t + 1) = 64 + k + 128 * t by omega]⟩
    · rintro ⟨t, ht, h⟩
      by_cases he : t % 2 = 0
      · exact Or.inl ⟨t / 2, by omega, by rwa [show k + 128 * (t / 2) = k + 64 * t by omega]⟩
      · exact Or.inr ⟨t / 2, by omega, by rwa [show 64 + k + 128 * (t / 2) = k + 64 * t by omega]⟩
  have d3 : ∀ k, (let a := Nat.lor p (Nat.shiftRight p 128); let b := Nat.lor a (Nat.shiftRight a 64); Nat.lor b (Nat.shiftRight b 32)).testBit k = true ↔
      ∃ t < 8, p.testBit (k + 32 * t) = true := by
    intro k; dsimp only; rw [stepR, d2, d2]; constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨2 * t, by omega, by rwa [show k + 32 * (2 * t) = k + 64 * t by omega]⟩
      · exact ⟨2 * t + 1, by omega, by rwa [show k + 32 * (2 * t + 1) = 32 + k + 64 * t by omega]⟩
    · rintro ⟨t, ht, h⟩
      by_cases he : t % 2 = 0
      · exact Or.inl ⟨t / 2, by omega, by rwa [show k + 64 * (t / 2) = k + 32 * t by omega]⟩
      · exact Or.inr ⟨t / 2, by omega, by rwa [show 32 + k + 64 * (t / 2) = k + 32 * t by omega]⟩
  have d4 : ∀ k, (let a := Nat.lor p (Nat.shiftRight p 128); let b := Nat.lor a (Nat.shiftRight a 64); let c := Nat.lor b (Nat.shiftRight b 32); Nat.lor c (Nat.shiftRight c 16)).testBit k = true ↔
      ∃ t < 16, p.testBit (k + 16 * t) = true := by
    intro k; dsimp only; rw [stepR, d3, d3]; constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨2 * t, by omega, by rwa [show k + 16 * (2 * t) = k + 32 * t by omega]⟩
      · exact ⟨2 * t + 1, by omega, by rwa [show k + 16 * (2 * t + 1) = 16 + k + 32 * t by omega]⟩
    · rintro ⟨t, ht, h⟩
      by_cases he : t % 2 = 0
      · exact Or.inl ⟨t / 2, by omega, by rwa [show k + 32 * (t / 2) = k + 16 * t by omega]⟩
      · exact Or.inr ⟨t / 2, by omega, by rwa [show 16 + k + 32 * (t / 2) = k + 16 * t by omega]⟩
  unfold rowOr16
  change ((_ &&& mask16).testBit j = true) ↔ _
  rw [Nat.testBit_and, mask16_bit, Bool.and_eq_true, decide_eq_true_eq, d4 j]
  constructor
  · rintro ⟨⟨t, ht, h⟩, hj⟩; exact ⟨hj, t, ht, by rwa [Nat.add_comm]⟩
  · rintro ⟨hj, t, ht, h⟩; exact ⟨⟨t, ht, by rwa [Nat.add_comm]⟩, hj⟩

theorem colOr16_bit (p : Nat) (i : Nat) (hi : i < 16) :
    (colOr16 p).testBit (16 * i) = true ↔ ∃ j < 16, p.testBit (16 * i + j) = true := by
  have stepR (s : Nat) (x : Nat) (k : Nat) :
      (Nat.lor x (Nat.shiftRight x s)).testBit k = true ↔ x.testBit k = true ∨ x.testBit (s + k) = true := by
    change (x ||| (x >>> s)).testBit k = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
  have d1 : ∀ k, (Nat.lor p (Nat.shiftRight p 8)).testBit k = true ↔
      ∃ t < 2, p.testBit (k + 8 * t) = true := by
    intro k; rw [stepR]; constructor
    · rintro (h | h)
      · exact ⟨0, by decide, by simpa using h⟩
      · exact ⟨1, by decide, by rwa [show k + 8 * 1 = 8 + k by omega]⟩
    · rintro ⟨t, ht, h⟩
      by_cases h0 : t = 0
      · rw [h0] at h; exact Or.inl (by simpa using h)
      · have h1 : t = 1 := by omega
        rw [h1] at h; exact Or.inr (by rwa [show 8 + k = k + 8 * 1 by omega])
  have d2 : ∀ k, (let a := Nat.lor p (Nat.shiftRight p 8); Nat.lor a (Nat.shiftRight a 4)).testBit k = true ↔
      ∃ t < 4, p.testBit (k + 4 * t) = true := by
    intro k; dsimp only; rw [stepR, d1, d1]; constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨2 * t, by omega, by rwa [show k + 4 * (2 * t) = k + 8 * t by omega]⟩
      · exact ⟨2 * t + 1, by omega, by rwa [show k + 4 * (2 * t + 1) = 4 + k + 8 * t by omega]⟩
    · rintro ⟨t, ht, h⟩
      by_cases he : t % 2 = 0
      · exact Or.inl ⟨t / 2, by omega, by rwa [show k + 8 * (t / 2) = k + 4 * t by omega]⟩
      · exact Or.inr ⟨t / 2, by omega, by rwa [show 4 + k + 8 * (t / 2) = k + 4 * t by omega]⟩
  have d3 : ∀ k, (let a := Nat.lor p (Nat.shiftRight p 8); let b := Nat.lor a (Nat.shiftRight a 4); Nat.lor b (Nat.shiftRight b 2)).testBit k = true ↔
      ∃ t < 8, p.testBit (k + 2 * t) = true := by
    intro k; dsimp only; rw [stepR, d2, d2]; constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨2 * t, by omega, by rwa [show k + 2 * (2 * t) = k + 4 * t by omega]⟩
      · exact ⟨2 * t + 1, by omega, by rwa [show k + 2 * (2 * t + 1) = 2 + k + 4 * t by omega]⟩
    · rintro ⟨t, ht, h⟩
      by_cases he : t % 2 = 0
      · exact Or.inl ⟨t / 2, by omega, by rwa [show k + 4 * (t / 2) = k + 2 * t by omega]⟩
      · exact Or.inr ⟨t / 2, by omega, by rwa [show 2 + k + 4 * (t / 2) = k + 2 * t by omega]⟩
  have d4 : ∀ k, (let a := Nat.lor p (Nat.shiftRight p 8); let b := Nat.lor a (Nat.shiftRight a 4); let c := Nat.lor b (Nat.shiftRight b 2); Nat.lor c (Nat.shiftRight c 1)).testBit k = true ↔
      ∃ t < 16, p.testBit (k + t) = true := by
    intro k; dsimp only; rw [stepR, d3, d3]; constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨2 * t, by omega, by rwa [show k + 2 * t = k + 2 * t by rfl]⟩
      · exact ⟨2 * t + 1, by omega, by rwa [show k + (2 * t + 1) = 1 + k + 2 * t by omega]⟩
    · rintro ⟨t, ht, h⟩
      by_cases he : t % 2 = 0
      · exact Or.inl ⟨t / 2, by omega, by rwa [show k + 2 * (t / 2) = k + t by omega]⟩
      · exact Or.inr ⟨t / 2, by omega, by rwa [show 1 + k + 2 * (t / 2) = k + t by omega]⟩
  unfold colOr16
  change ((_ &&& rowMult16).testBit (16 * i) = true) ↔ _
  rw [Nat.testBit_and, rowMult16_bit]
  have hm : (decide (16 * i < 256) && decide (16 * i % 16 = 0)) = true := by
    simp [show 16 * i < 256 by omega]
  rw [hm, Bool.and_true, d4 (16 * i)]

theorem hull16_bit (p : Nat) (k : Nat) :
    (hull16 p).testBit k = true ↔
      k < 256 ∧ (∃ j < 16, p.testBit (16 * (k / 16) + j) = true) ∧
      (∃ i < 16, p.testBit (16 * i + k % 16) = true) := by
  unfold hull16
  rw [forceN_eq, forceN_eq]
  change ((colSpread16 (colOr16 p) &&& rowSpread16 (rowOr16 p)).testBit k = true) ↔ _
  have hc : ∀ m, (m ≥ 256 ∨ m % 16 ≠ 0) → (colOr16 p).testBit m = false := by
    intro m hm
    unfold colOr16
    change (_ &&& rowMult16).testBit m = false
    rw [Nat.testBit_and, rowMult16_bit]
    rcases hm with h1 | h2
    · simp [show ¬ (m < 256) by omega]
    · simp [h2]
  have hr : ∀ m ≥ 16, (rowOr16 p).testBit m = false := by
    intro m hm
    unfold rowOr16
    change (_ &&& mask16).testBit m = false
    rw [Nat.testBit_and, mask16_bit]
    simp [show ¬ (m < 16) by omega]
  rw [Nat.testBit_and, colSpread16_bit _ hc, rowSpread16_bit _ hr]
  by_cases hk : k < 256
  · simp only [hk, decide_true, Bool.true_and, Bool.and_eq_true, true_and]
    rw [colOr16_bit p (k / 16) (by omega), rowOr16_bit p (k % 16)]
    have hm : k % 16 < 16 := Nat.mod_lt _ (by decide)
    simp [hm]
  · simp [hk]


structure Grid where
  mask : Nat
  goal : Nat
  ones : List Nat
  zeros : List Nat
  oAll : Nat
  zAll : Nat
  fullG : Nat

structure Wire where
  w : Nat
  oS : Nat
  zM : Nat
  pR : Nat
  nR : Nat

def GridOK (G : Grid) : Prop :=
  G.ones.length ≤ 16 ∧ G.zeros.length ≤ 16 ∧
  G.goal ≠ 0 ∧ G.goal ≠ G.mask ∧ Masked G.mask G.goal ∧
  (∀ p ∈ G.ones, G.mask.testBit p = true ∧ G.goal.testBit p = true) ∧
  (∀ q ∈ G.zeros, G.mask.testBit q = true ∧ G.goal.testBit q = false) ∧
  (∀ k, G.oAll.testBit k = (decide (k < 256) && decide (k % 16 = 0) && decide (k / 16 < G.ones.length))) ∧
  (∀ k, G.zAll.testBit k = decide (k < G.zeros.length)) ∧
  (∀ k, G.fullG.testBit k = (decide (k < 256) && decide (k / 16 < G.ones.length) && decide (k % 16 < G.zeros.length)))

def WireOK (G : Grid) (x : Wire) : Prop :=
  Masked G.mask x.w ∧
  (∀ k, x.oS.testBit k = (decide (k < 256) && decide (k % 16 = 0) && decide (k / 16 < G.ones.length) && x.w.testBit (G.ones.getD (k / 16) 0))) ∧
  (∀ k, x.zM.testBit k = (decide (k < G.zeros.length) && x.w.testBit (G.zeros.getD k 0))) ∧
  (∀ k, x.pR.testBit k = (decide (k < 256) && decide (k / 16 < G.ones.length) && decide (k % 16 < G.zeros.length) &&
    x.w.testBit (G.ones.getD (k / 16) 0) && !x.w.testBit (G.zeros.getD (k % 16) 0))) ∧
  (∀ k, x.nR.testBit k = (decide (k < 256) && decide (k / 16 < G.ones.length) && decide (k % 16 < G.zeros.length) &&
    !x.w.testBit (G.ones.getD (k / 16) 0) && x.w.testBit (G.zeros.getD (k % 16) 0)))

def mkWire (G : Grid) (w oS zM : Nat) : Wire :=
  forceN (Nat.land (colSpread16 oS) (rowSpread16 (Nat.xor zM G.zAll))) fun pR =>
  forceN (Nat.land (colSpread16 (Nat.xor oS G.oAll)) (rowSpread16 zM)) fun nR =>
    ⟨w, oS, zM, pR, nR⟩

def andW (G : Grid) (a b : Wire) : Wire :=
  forceN (Nat.land a.w b.w) fun w =>
  forceN (Nat.land a.oS b.oS) fun oS =>
  forceN (Nat.land a.zM b.zM) fun zM =>
    mkWire G w oS zM

def orW (G : Grid) (a b : Wire) : Wire :=
  forceN (Nat.lor a.w b.w) fun w =>
  forceN (Nat.lor a.oS b.oS) fun oS =>
  forceN (Nat.lor a.zM b.zM) fun zM =>
    mkWire G w oS zM

def notW (G : Grid) (a : Wire) : Wire :=
  forceN (Nat.xor G.mask a.w) fun w =>
  forceN (Nat.xor G.oAll a.oS) fun oS =>
  forceN (Nat.xor G.zAll a.zM) fun zM =>
    ⟨w, oS, zM, a.nR, a.pR⟩

theorem wireOK_mkWire {G : Grid} (hG : GridOK G) {w oS zM : Nat}
    (hm : Masked G.mask w)
    (ho : ∀ k, oS.testBit k = (decide (k < 256) && decide (k % 16 = 0) && decide (k / 16 < G.ones.length) && w.testBit (G.ones.getD (k / 16) 0)))
    (hz : ∀ k, zM.testBit k = (decide (k < G.zeros.length) && w.testBit (G.zeros.getD k 0))) :
    WireOK G (mkWire G w oS zM) ∧ (mkWire G w oS zM).w = w := by
  unfold mkWire; rw [forceN_eq, forceN_eq]
  obtain ⟨_, hZ16, _, _, _, _, _, hoAll, hzAll, _⟩ := hG
  have ho_nil : ∀ k, (k ≥ 256 ∨ k % 16 ≠ 0) → oS.testBit k = false := by
    intro k hk; rw [ho k]
    rcases hk with h1 | h2
    · simp [show ¬ (k < 256) by omega]
    · simp [h2]
  have hox_nil : ∀ k, (k ≥ 256 ∨ k % 16 ≠ 0) → (oS ^^^ G.oAll).testBit k = false := by
    intro k hk
    rw [Nat.testBit_xor, ho k, hoAll k]
    rcases hk with h1 | h2
    · simp [show ¬ (k < 256) by omega]
    · simp [h2]
  have hz_nil : ∀ k ≥ 16, zM.testBit k = false := by
    intro k hk; rw [hz k]; simp [show ¬ (k < G.zeros.length) by omega]
  have hzx_nil : ∀ k ≥ 16, (zM ^^^ G.zAll).testBit k = false := by
    intro k hk
    rw [Nat.testBit_xor, hz k, hzAll k]; simp [show ¬ (k < G.zeros.length) by omega]
  refine ⟨⟨hm, ho, hz, ?_, ?_⟩, rfl⟩
  · intro k
    change (colSpread16 oS &&& rowSpread16 (zM ^^^ G.zAll)).testBit k = _
    rw [Nat.testBit_and, colSpread16_bit _ ho_nil, rowSpread16_bit _ hzx_nil,
        ho (16 * (k / 16)), Nat.testBit_xor, hz (k % 16), hzAll (k % 16)]
    by_cases hk : k < 256
    · have h1 : 16 * (k / 16) < 256 := by omega
      have h2 : 16 * (k / 16) / 16 = k / 16 := by omega
      have h3 : 16 * (k / 16) % 16 = 0 := by omega
      simp only [hk, h1, h2, h3, decide_true, Bool.true_and]
      cases decide (k / 16 < G.ones.length) <;> cases decide (k % 16 < G.zeros.length) <;>
        cases w.testBit (G.ones.getD (k / 16) 0) <;> cases w.testBit (G.zeros.getD (k % 16) 0) <;> rfl
    · simp [hk]
  · intro k
    change (colSpread16 (oS ^^^ G.oAll) &&& rowSpread16 zM).testBit k = _
    rw [Nat.testBit_and, colSpread16_bit _ hox_nil, rowSpread16_bit _ hz_nil,
        Nat.testBit_xor, ho (16 * (k / 16)), hoAll (16 * (k / 16)), hz (k % 16)]
    by_cases hk : k < 256
    · have h1 : 16 * (k / 16) < 256 := by omega
      have h2 : 16 * (k / 16) / 16 = k / 16 := by omega
      have h3 : 16 * (k / 16) % 16 = 0 := by omega
      simp only [hk, h1, h2, h3, decide_true, Bool.true_and]
      cases decide (k / 16 < G.ones.length) <;> cases decide (k % 16 < G.zeros.length) <;>
        cases w.testBit (G.ones.getD (k / 16) 0) <;> cases w.testBit (G.zeros.getD (k % 16) 0) <;> rfl
    · simp [hk]

theorem wireOK_andW {G : Grid} (hG : GridOK G) {a b : Wire} (ha : WireOK G a) (hb : WireOK G b) :
    WireOK G (andW G a b) ∧ (andW G a b).w = a.w &&& b.w := by
  unfold andW; rw [forceN_eq, forceN_eq, forceN_eq]
  apply wireOK_mkWire hG (masked_and hb.1)
  · intro k; change (a.oS &&& b.oS).testBit k = _
    rw [Nat.testBit_and, ha.2.1 k, hb.2.1 k]
    change _ = (_ && (a.w &&& b.w).testBit _)
    rw [Nat.testBit_and]
    cases decide (k < 256) <;> cases decide (k % 16 = 0) <;> cases decide (k / 16 < G.ones.length) <;>
      cases a.w.testBit (G.ones.getD (k / 16) 0) <;> cases b.w.testBit (G.ones.getD (k / 16) 0) <;> rfl
  · intro k; change (a.zM &&& b.zM).testBit k = _
    rw [Nat.testBit_and, ha.2.2.1 k, hb.2.2.1 k]
    change _ = (_ && (a.w &&& b.w).testBit _)
    rw [Nat.testBit_and]
    cases decide (k < G.zeros.length) <;> cases a.w.testBit (G.zeros.getD k 0) <;>
      cases b.w.testBit (G.zeros.getD k 0) <;> rfl

theorem wireOK_orW {G : Grid} (hG : GridOK G) {a b : Wire} (ha : WireOK G a) (hb : WireOK G b) :
    WireOK G (orW G a b) ∧ (orW G a b).w = a.w ||| b.w := by
  unfold orW; rw [forceN_eq, forceN_eq, forceN_eq]
  apply wireOK_mkWire hG (masked_or ha.1 hb.1)
  · intro k; change (a.oS ||| b.oS).testBit k = _
    rw [Nat.testBit_or, ha.2.1 k, hb.2.1 k]
    change _ = (_ && (a.w ||| b.w).testBit _)
    rw [Nat.testBit_or]
    cases decide (k < 256) <;> cases decide (k % 16 = 0) <;> cases decide (k / 16 < G.ones.length) <;>
      cases a.w.testBit (G.ones.getD (k / 16) 0) <;> cases b.w.testBit (G.ones.getD (k / 16) 0) <;> rfl
  · intro k; change (a.zM ||| b.zM).testBit k = _
    rw [Nat.testBit_or, ha.2.2.1 k, hb.2.2.1 k]
    change _ = (_ && (a.w ||| b.w).testBit _)
    rw [Nat.testBit_or]
    cases decide (k < G.zeros.length) <;> cases a.w.testBit (G.zeros.getD k 0) <;>
      cases b.w.testBit (G.zeros.getD k 0) <;> rfl

theorem wireOK_notW {G : Grid} (hG : GridOK G) {a : Wire} (ha : WireOK G a) :
    WireOK G (notW G a) ∧ (notW G a).w = G.mask ^^^ a.w := by
  unfold notW; rw [forceN_eq, forceN_eq, forceN_eq]
  obtain ⟨_, _, _, _, _, hO, hZ, hoAll, hzAll, _⟩ := hG
  have hmO : ∀ i < G.ones.length, G.mask.testBit (G.ones.getD i 0) = true := by
    intro i hi
    have hmem : G.ones.getD i 0 ∈ G.ones := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact (hO _ hmem).1
  have hmZ : ∀ j < G.zeros.length, G.mask.testBit (G.zeros.getD j 0) = true := by
    intro j hj
    have hmem : G.zeros.getD j 0 ∈ G.zeros := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    exact (hZ _ hmem).1
  refine ⟨⟨masked_xor ha.1, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro k; change (G.oAll ^^^ a.oS).testBit k = _
    rw [Nat.testBit_xor, ha.2.1 k, hoAll k]
    change _ = (_ && (G.mask ^^^ a.w).testBit _)
    rw [Nat.testBit_xor]
    by_cases hi : k / 16 < G.ones.length
    · rw [hmO _ hi]
      cases decide (k < 256) <;> cases decide (k % 16 = 0) <;> simp [hi]
    · simp [hi]
  · intro k; change (G.zAll ^^^ a.zM).testBit k = _
    rw [Nat.testBit_xor, ha.2.2.1 k, hzAll k]
    change _ = (_ && (G.mask ^^^ a.w).testBit _)
    rw [Nat.testBit_xor]
    by_cases hj : k < G.zeros.length
    · rw [hmZ _ hj]; simp [hj]
    · simp [hj]
  · intro k; rw [ha.2.2.2.2 k]
    change _ = (_ && (G.mask ^^^ a.w).testBit _ && !(G.mask ^^^ a.w).testBit _)
    rw [Nat.testBit_xor, Nat.testBit_xor]
    by_cases hi : k / 16 < G.ones.length
    · by_cases hj : k % 16 < G.zeros.length
      · rw [hmO _ hi, hmZ _ hj]
        cases decide (k < 256) <;> cases a.w.testBit (G.ones.getD (k / 16) 0) <;>
          cases a.w.testBit (G.zeros.getD (k % 16) 0) <;> simp [hi, hj]
      · simp [hj]
    · simp [hi]
  · intro k; rw [ha.2.2.2.1 k]
    change _ = (_ && !(G.mask ^^^ a.w).testBit _ && (G.mask ^^^ a.w).testBit _)
    rw [Nat.testBit_xor, Nat.testBit_xor]
    by_cases hi : k / 16 < G.ones.length
    · by_cases hj : k % 16 < G.zeros.length
      · rw [hmO _ hi, hmZ _ hj]
        cases decide (k < 256) <;> cases a.w.testBit (G.ones.getD (k / 16) 0) <;>
          cases a.w.testBit (G.zeros.getD (k % 16) 0) <;> simp [hi, hj]
      · simp [hj]
    · simp [hi]


def unionPN : List Wire → Nat × Nat
  | [] => (0, 0)
  | x :: xs =>
    let r := unionPN xs
    (Nat.lor x.pR r.1, Nat.lor x.nR r.2)

theorem unionPN_bit (ws : List Wire) (k : Nat) :
    ((unionPN ws).1.testBit k = true ↔ ∃ x ∈ ws, x.pR.testBit k = true) ∧
    ((unionPN ws).2.testBit k = true ↔ ∃ x ∈ ws, x.nR.testBit k = true) := by
  induction ws with
  | nil => simp [unionPN]
  | cons x xs ih =>
    constructor
    · change (x.pR ||| (unionPN xs).1).testBit k = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih.1]; simp
    · change (x.nR ||| (unionPN xs).2).testBit k = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih.2]; simp

def cut0OK (fullG pU : Nat) : Bool := Nat.beq pU fullG

def cut1OK (fullG pU nU : Nat) : Bool :=
  forceN (Nat.xor pU fullG) fun bad =>
    Bool.rec
      (forceN (hull16 bad) fun h => Nat.beq (Nat.land h nU) h)
      true (Nat.beq bad 0)

def cutOK (fullG : Nat) (hasNot : Bool) (pU nU : Nat) : Bool :=
  Bool.rec (cut0OK fullG pU) (cut1OK fullG pU nU) hasNot

theorem runS_mono {mask goal : Nat} : ∀ (L : List Step) (av : Finset Nat) (p n : Nat),
    stepNots L = 0 → runS mask goal av L →
    (∀ w ∈ av, w.testBit p = true → w.testBit n = true) →
    goal.testBit p = true → goal.testBit n = true
  | [], av, p, n, _, hmem, hall, hp => hall goal hmem hp
  | .un a z :: L, av, p, n, hn, _, _, _ => by simp [stepNots, Step.isNot] at hn
  | .bi a b z :: L, av, p, n, hn, ⟨⟨ha, hb, _, hz, _, _⟩, hr⟩, hall, hp => by
    have hn' : stepNots L = 0 := by simpa [stepNots, Step.isNot] using hn
    apply runS_mono L (insert z av) p n hn' hr _ hp
    intro w hw hwp
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · rcases hz with rfl | rfl
      · rw [Nat.testBit_and, Bool.and_eq_true] at hwp ⊢
        exact ⟨hall a ha hwp.1, hall b hb hwp.2⟩
      · rw [Nat.testBit_or, Bool.or_eq_true] at hwp ⊢
        rcases hwp with h1 | h2
        · exact Or.inl (hall a ha h1)
        · exact Or.inr (hall b hb h2)
    · exact hall w hw' hwp

theorem runS_sep0 {mask goal : Nat} {L : List Step} {av : Finset Nat} {p n : Nat}
    (hn : stepNots L = 0) (hr : runS mask goal av L)
    (hp : goal.testBit p = true) (hq : goal.testBit n = false) :
    ∃ w ∈ av, w.testBit p = true ∧ w.testBit n = false := by
  by_contra h
  push Not at h
  have hall : ∀ w ∈ av, w.testBit p = true → w.testBit n = true := by
    intro w hw hwp
    cases hwn : w.testBit n
    · exact absurd hwn (h w hw hwp)
    · rfl
  have := runS_mono L av p n hn hr hall hp
  rw [hq] at this; cases this

theorem runS_split_not {mask goal : Nat} : ∀ (L : List Step) (av : Finset Nat),
    stepNots L = 1 → runS mask goal av L →
    ∃ (L1 L2 : List Step) (a z : Nat) (av1 : Finset Nat),
      stepNots L1 = 0 ∧ stepNots L2 = 0 ∧
      runS mask a av L1 ∧ (∀ w ∈ av1, w = z ∨ runS mask w av L1) ∧
      z = mask ^^^ a ∧ runS mask goal av1 L2 := by
  intro L
  induction L with
  | nil => intro av hn; simp [stepNots] at hn
  | cons g L ih =>
    intro av hn ⟨hok, hr⟩
    cases g with
    | un a z =>
      have hnL : stepNots L = 0 := by simpa [stepNots, Step.isNot] using hn
      refine ⟨[], L, a, z, insert z av, rfl, hnL, hok.1, ?_, hok.2.1, hr⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Or.inl rfl
      · exact Or.inr hw'
    | bi a b z =>
      have hnL : stepNots L = 1 := by simpa [stepNots, Step.isNot] using hn
      obtain ⟨L1, L2, u, v, av1, hn1, hn2, hru, hav1, hv, hr2⟩ := ih (insert z av) hnL hr
      refine ⟨.bi a b z :: L1, L2, u, v, av1, by simpa [stepNots, Step.isNot] using hn1, hn2,
        ⟨hok, hru⟩, ?_, hv, hr2⟩
      intro w hw
      rcases hav1 w hw with rfl | hrw
      · exact Or.inl rfl
      · exact Or.inr ⟨hok, hrw⟩

theorem cut0OK_of_runS {G : Grid} (hG : GridOK G) {ws : List Wire}
    (hW : ∀ x ∈ ws, WireOK G x) {L : List Step}
    (hn : stepNots L = 0) (hr : runS G.mask G.goal (ws.map Wire.w).toFinset L) :
    cut0OK G.fullG (unionPN ws).1 = true := by
  unfold cut0OK; rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq; intro k
  apply Bool.eq_iff_iff.mpr
  rw [(unionPN_bit ws k).1, hG.2.2.2.2.2.2.2.2.2 k]
  constructor
  · rintro ⟨x, hx, hbit⟩
    rw [(hW x hx).2.2.2.1 k] at hbit
    simp only [Bool.and_eq_true] at hbit
    simp [hbit.1.1]
  · intro hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨hk, hi⟩, hj⟩ := hf
    have hp : G.goal.testBit (G.ones.getD (k / 16) 0) = true := by
      have hm : G.ones.getD (k / 16) 0 ∈ G.ones := by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
      exact (hG.2.2.2.2.2.1 _ hm).2
    have hq : G.goal.testBit (G.zeros.getD (k % 16) 0) = false := by
      have hm : G.zeros.getD (k % 16) 0 ∈ G.zeros := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      exact (hG.2.2.2.2.2.2.1 _ hm).2
    obtain ⟨w, hw, hwp, hwq⟩ := runS_sep0 hn hr hp hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    refine ⟨x, hx, ?_⟩
    rw [(hW x hx).2.2.2.1 k]
    simp only [hk, hi, hj, decide_true, Bool.true_and, hwp, hwq, Bool.not_false]

theorem cut1OK_of_runS {G : Grid} (hG : GridOK G) {ws : List Wire}
    (hW : ∀ x ∈ ws, WireOK G x) {L : List Step}
    (hn : stepNots L ≤ 1) (hr : runS G.mask G.goal (ws.map Wire.w).toFinset L) :
    cut1OK G.fullG (unionPN ws).1 (unionPN ws).2 = true := by
  unfold cut1OK; rw [forceN_eq]
  set bad := Nat.xor (unionPN ws).1 G.fullG
  by_cases hbad0 : bad = 0
  · rw [Nat.beq_eq.mpr hbad0]
  · have hbf : Nat.beq bad 0 = false := by
      cases h : Nat.beq bad 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hbad0
    rw [hbf]; dsimp only; rw [forceN_eq, Nat.beq_eq]
    have hn1 : stepNots L = 1 := by
      by_cases h0 : stepNots L = 0
      · exfalso; apply hbad0
        have eq := Nat.beq_eq.mp (cut0OK_of_runS hG hW h0 hr)
        change (unionPN ws).1 ^^^ G.fullG = 0
        rw [eq, Nat.xor_self]
      · omega
    obtain ⟨L1, L2, a, z, av1, hnL1, hnL2, hra, hav1, hz, hr2⟩ := runS_split_not L _ hn1 hr
    have hbad_char : ∀ i j, i < 16 → j < 16 → bad.testBit (16 * i + j) = true →
        i < G.ones.length ∧ j < G.zeros.length ∧
        a.testBit (G.ones.getD i 0) = false ∧ a.testBit (G.zeros.getD j 0) = true := by
      intro i j hi16 hj16 hb
      change ((unionPN ws).1 ^^^ G.fullG).testBit (16 * i + j) = true at hb
      rw [Nat.testBit_xor] at hb
      have hk : 16 * i + j < 256 := by omega
      have hdiv : (16 * i + j) / 16 = i := by omega
      have hmod : (16 * i + j) % 16 = j := by omega
      have hsub : ∀ k, (unionPN ws).1.testBit k = true → G.fullG.testBit k = true := by
        intro k hk1
        obtain ⟨x, hx, hxp⟩ := (unionPN_bit ws k).1.mp hk1
        rw [(hW x hx).2.2.2.1 k] at hxp
        rw [hG.2.2.2.2.2.2.2.2.2 k]
        simp only [Bool.and_eq_true] at hxp ⊢
        exact hxp.1.1
      have hfg : G.fullG.testBit (16 * i + j) = true := by
        cases h1 : (unionPN ws).1.testBit (16 * i + j)
        · simpa [h1] using hb
        · exact hsub _ h1
      have hpu : (unionPN ws).1.testBit (16 * i + j) = false := by
        cases h1 : (unionPN ws).1.testBit (16 * i + j)
        · rfl
        · simp [h1, hfg] at hb
      rw [hG.2.2.2.2.2.2.2.2.2 (16 * i + j), hdiv, hmod] at hfg
      simp only [hk, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hfg
      obtain ⟨hiO, hjZ⟩ := hfg
      refine ⟨hiO, hjZ, ?_⟩
      let p := G.ones.getD i 0
      let q := G.zeros.getD j 0
      have hp_mem : p ∈ G.ones := by rw [show p = G.ones[i] from List.getD_eq_getElem _ _ hiO]; exact List.getElem_mem hiO
      have hq_mem : q ∈ G.zeros := by rw [show q = G.zeros[j] from List.getD_eq_getElem _ _ hjZ]; exact List.getElem_mem hjZ
      have hmP : G.mask.testBit p = true := (hG.2.2.2.2.2.1 p hp_mem).1
      have hgP : G.goal.testBit p = true := (hG.2.2.2.2.2.1 p hp_mem).2
      have hmQ : G.mask.testBit q = true := (hG.2.2.2.2.2.2.1 q hq_mem).1
      have hgQ : G.goal.testBit q = false := (hG.2.2.2.2.2.2.1 q hq_mem).2
      have hall_ws : ∀ w ∈ (ws.map Wire.w).toFinset, w.testBit p = true → w.testBit q = true := by
        intro w hw hwp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
        cases hwq : x.w.testBit q
        · exfalso
          have hxp : x.pR.testBit (16 * i + j) = true := by
            rw [(hW x hx).2.2.2.1 (16 * i + j), hdiv, hmod]
            simp only [hk, hiO, hjZ, decide_true, Bool.true_and]
            change x.w.testBit p && !x.w.testBit q = true
            rw [hwp, hwq]; rfl
          have h1 := (unionPN_bit ws (16 * i + j)).1.mpr ⟨x, hx, hxp⟩
          rw [hpu] at h1; cases h1
        · rfl
      have hmono_a : a.testBit p = true → a.testBit q = true :=
        runS_mono L1 _ p q hnL1 hra hall_ws
      have hz_bad : ¬ (z.testBit p = true → z.testBit q = true) := by
        intro hzm
        have hall1 : ∀ w ∈ av1, w.testBit p = true → w.testBit q = true := by
          intro w hw hwp
          rcases hav1 w hw with rfl | hrw
          · exact hzm hwp
          · exact runS_mono L1 _ p q hnL1 hrw hall_ws hwp
        have := runS_mono L2 av1 p q hnL2 hr2 hall1 hgP
        rw [hgQ] at this; cases this
      rw [hz, Nat.testBit_xor, Nat.testBit_xor, hmP, hmQ] at hz_bad
      cases hap : a.testBit p <;> cases haq : a.testBit q <;> simp_all
    apply Nat.eq_of_testBit_eq; intro k
    change ((hull16 bad &&& (unionPN ws).2).testBit k) = (hull16 bad).testBit k
    rw [Nat.testBit_and]
    cases hh : (hull16 bad).testBit k
    · rfl
    · simp only [Bool.true_and]
      obtain ⟨hk, ⟨j', hj', h1⟩, ⟨i', hi', h2⟩⟩ := (hull16_bit bad k).mp hh
      have hdiv : k / 16 < 16 := by omega
      have hmod : k % 16 < 16 := Nat.mod_lt _ (by decide)
      obtain ⟨hiO, _, hap, _⟩ := hbad_char (k / 16) j' hdiv hj' h1
      obtain ⟨_, hjZ, _, haq⟩ := hbad_char i' (k % 16) hi' hmod h2
      obtain ⟨w, hw, hwq, hwp⟩ := runS_sep0 hnL1 hra haq hap
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      apply (unionPN_bit ws k).2.mpr
      refine ⟨x, hx, ?_⟩
      rw [(hW x hx).2.2.2.2 k]
      simp only [hk, hiO, hjZ, decide_true, Bool.true_and, hwp, hwq, Bool.not_false]


def SignedKW (mask goal : Word) (S : Finset Word) (mono : Bool) : Prop :=
  ∃ (f : Nat → Nat → Word) (s : Word → Bool),
    (mono = true → ∀ w ∈ S, s w = true) ∧
    (∀ e i, mask.testBit e = true → mask.testBit i = true →
      goal.testBit e = true → goal.testBit i = false →
      f e i ∈ S ∧
      (if s (f e i) then (f e i).testBit e = true ∧ (f e i).testBit i = false
       else (f e i).testBit e = false ∧ (f e i).testBit i = true)) ∧
    (∀ e i e' i', mask.testBit e = true → mask.testBit e' = true →
      mask.testBit i = true → mask.testBit i' = true →
      goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)

theorem skw_step_bin (mask goal : Word) (D D' : Finset Word) (u v w : Word)
    (su : Bool) (c : Nat → Nat → Bool) (f : Nat → Nat → Word) (s : Word → Bool)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧
      (if s (f e i) then (f e i).testBit e = true ∧ (f e i).testBit i = false
       else (f e i).testBit e = false ∧ (f e i).testBit i = true))
    (hr : ∀ e i e' i', mask.testBit e = true → mask.testBit e' = true →
      mask.testBit i = true → mask.testBit i' = true →
      goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, (if s w then w.testBit e = true ∧ w.testBit i = false else w.testBit e = false ∧ w.testBit i = true) →
      c e i = true → (if su then u.testBit e = true ∧ u.testBit i = false else u.testBit e = false ∧ u.testBit i = true))
    (hcv : ∀ e i, (if s w then w.testBit e = true ∧ w.testBit i = false else w.testBit e = false ∧ w.testBit i = true) →
      c e i = false → (if su then v.testBit e = true ∧ v.testBit i = false else v.testBit e = false ∧ v.testBit i = true))
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ (g : Nat → Nat → Word) (s' : Word → Bool),
      (∀ x ∈ D, s' x = if x = u ∨ x = v then su else s x) ∧
      (∀ e i, mask.testBit e = true → mask.testBit i = true →
        goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧
        (if s' (g e i) then (g e i).testBit e = true ∧ (g e i).testBit i = false
         else (g e i).testBit e = false ∧ (g e i).testBit i = true)) ∧
      (∀ e i e' i', mask.testBit e = true → mask.testBit e' = true →
        mask.testBit i = true → mask.testBit i' = true →
        goal.testBit e = true → goal.testBit e' = true →
        goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  let g : Nat → Nat → Word := fun e i => if f e i = w then cond (c e i) u v else f e i
  let s' : Word → Bool := fun x => if x = u ∨ x = v then su else s x
  have hg : ∀ e i, f e i = w →
      (g e i = u ∧ c e i = true) ∨ (g e i = v ∧ c e i = false) := by
    intro e i h; dsimp only [g]; rw [ite_eq_left h]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨g, s', fun _ _ => rfl, ?_, ?_⟩
  · intro e i hme hmi he hi
    obtain ⟨h1, h2⟩ := hf e i hme hmi he hi
    by_cases hw : f e i = w
    · rw [hw] at h2
      rcases hg e i hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, by simpa [s'] using hcu e i h2 hcc⟩
      · rw [hx]; exact ⟨hv, by simpa [s'] using hcv e i h2 hcc⟩
    · have hge : g e i = f e i := ite_eq_right hw
      have hne_u : f e i ≠ u := fun e => huD (e ▸ h1)
      have hne_v : f e i ≠ v := fun e => hvD (e ▸ h1)
      rw [hge]
      refine ⟨hsub _ h1 hw, ?_⟩
      simpa [s', hne_u, hne_v] using h2
  · intro e i e' i' hme hme' hmi hmi' he he' hi hi' heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' hme hme' hmi hmi' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq.trans hy)) huv
          · exact absurd (hy.symm.trans (heq.symm.trans hx)) huv
          · rw [hx', hy']
        dsimp only [g]; rw [ite_eq_left h3, ite_eq_left h1, hc e i e' i' hcc]
      · exfalso
        have h2n : g e' i' = f e' i' := ite_eq_right h2
        rw [h2n] at heq
        have hm := (hf e' i' hme' hmi' he' hi').1
        rcases hg e i h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq]; exact hm)
        · exact hvD (by rw [← hx, heq]; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        have h1n : g e i = f e i := ite_eq_right h1
        rw [h1n] at heq
        have hm := (hf e i hme hmi he hi).1
        rcases hg e' i' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq]; exact hm)
        · exact hvD (by rw [← hx, ← heq]; exact hm)
      · have h1n : g e i = f e i := ite_eq_right h1
        have h2n : g e' i' = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq
        have h3 := hr e i e' i' hme hme' hmi hmi' he he' hi hi' heq
        have h3n : f e i' ≠ w := by rw [h3]; exact h1
        dsimp only [g]; rw [ite_eq_right h3n, ite_eq_right h1]; exact h3

theorem signedKW_of_tightS {mask goal : Word} :
    ∀ (L : List Step) (S : Finset Word),
      tightS mask goal S L → (∀ x ∈ S, usedS goal L x) → S.card + stepNots L = L.length + 1 →
      SignedKW mask goal S (decide (stepNots L = 0)) := by
  intro L
  induction L with
  | nil =>
    intro S ht _ hcard
    have hmem : goal ∈ S := ht
    have h1 : S.card = 1 := by simp [stepNots] at hcard; omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
    have rflw : goal = w := Finset.mem_singleton.mp hmem
    subst rflw
    exact ⟨fun _ _ => goal, fun _ => true, fun _ _ _ => rfl,
      fun _ _ _ _ hp hn => ⟨Finset.mem_singleton_self _, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons g L ih =>
    intro S ⟨hok, hfr, hu, ht⟩ hused hcard
    obtain ⟨htL, hcardL⟩ := tightS_live L (insert g.out S) ht
    set S' := liveSet goal (insert g.out S) L
    have hused' : ∀ x ∈ S', usedS goal L x := fun x hx => (mem_liveSet.mp hx).2
    have hg_in_S' : g.out ∈ S' := mem_liveSet.mpr ⟨Finset.mem_insert_self _ _, hu⟩
    have hS'_sub : ∀ x ∈ S', x ≠ g.out → x ∈ S := by
      intro x hx hne
      exact (Finset.mem_insert.mp (mem_liveSet.mp hx).1).resolve_left hne
    have hlive_eq : S = liveSet goal S (g :: L) := by
      ext x; rw [mem_liveSet]; exact ⟨fun h => ⟨h, hused x h⟩, And.left⟩
    cases g with
    | un a z =>
      have ha : a ∈ S := hok.1
      have hz : z = mask ^^^ a := hok.2.1
      have hcard_S : S.card ≤ (insert a (S'.erase z)).card := by
        apply Finset.card_le_card
        intro x hx
        have hxl := mem_liveSet.mp (hlive_eq ▸ hx)
        rcases hxl.2 with rfl | huL
        · exact Finset.mem_insert_self _ _
        · have hxz : x ≠ z := fun e => hfr (e ▸ hx)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨hxz, mem_liveSet.mpr ⟨Finset.mem_insert_of_mem hx, huL⟩⟩)
      have c2 := Finset.card_insert_le a (S'.erase z)
      have c3 : (S'.erase z).card + 1 = S'.card := Finset.card_erase_add_one hg_in_S'
      simp only [stepNots, Step.isNot, List.length_cons] at hcard
      have hcardL' : S'.card + stepNots L ≤ L.length + 1 := hcardL
      have ha_notin : a ∉ S'.erase z := by
        intro hm
        rw [Finset.insert_eq_of_mem hm] at hcard_S
        omega
      have ha_notin_S' : a ∉ S' := by
        intro hm
        have haz : a ≠ z := fun e => hfr (e ▸ ha)
        exact ha_notin (Finset.mem_erase.mpr ⟨haz, hm⟩)
      have hcard_S' : S'.card + stepNots L = L.length + 1 := by omega
      obtain ⟨f, s, _, hf, hr⟩ := ih S' htL hused' hcard_S'
      let g' : Nat → Nat → Word := fun e i => if f e i = z then a else f e i
      let s' : Word → Bool := fun x => if x = a then !s z else s x
      have hmono_false : decide (stepNots (.un a z :: L) = 0) = false := by simp [stepNots, Step.isNot]
      refine ⟨g', s', by simp [hmono_false], ?_, ?_⟩
      · intro e i hme hmi he hi
        obtain ⟨h1, h2⟩ := hf e i hme hmi he hi
        by_cases hfz : f e i = z
        · have hge : g' e i = a := ite_eq_left hfz
          rw [hge]; refine ⟨ha, ?_⟩
          rw [hfz] at h2
          have hse : s' a = !s z := ite_eq_left rfl
          rw [hse]
          cases hsz : s z
          · rw [hsz] at h2; rw [hz, Nat.testBit_xor, Nat.testBit_xor, hme, hmi] at h2
            cases hae : a.testBit e <;> cases hai : a.testBit i <;>
              (rw [hae, hai] at h2; simp at h2 ⊢)
          · rw [hsz] at h2; rw [hz, Nat.testBit_xor, Nat.testBit_xor, hme, hmi] at h2
            cases hae : a.testBit e <;> cases hai : a.testBit i <;>
              (rw [hae, hai] at h2; simp at h2 ⊢)
        · have hge : g' e i = f e i := ite_eq_right hfz
          have hne_a : f e i ≠ a := fun e => ha_notin_S' (e ▸ h1)
          rw [hge]; refine ⟨hS'_sub _ h1 hfz, ?_⟩
          simpa [s', hne_a] using h2
      · intro e i e' i' hme hme' hmi hmi' he he' hi hi' heq
        by_cases h1 : f e i = z
        · by_cases h2 : f e' i' = z
          · have h3 : f e i' = z := (hr e i e' i' hme hme' hmi hmi' he he' hi hi' (h1.trans h2.symm)).trans h1
            simp [g', h1, h3]
          · exfalso
            have h1' : g' e i = a := ite_eq_left h1
            have h2' : g' e' i' = f e' i' := ite_eq_right h2
            rw [h1', h2'] at heq
            exact ha_notin_S' (heq ▸ (hf e' i' hme' hmi' he' hi').1)
        · by_cases h2 : f e' i' = z
          · exfalso
            have h1' : g' e i = f e i := ite_eq_right h1
            have h2' : g' e' i' = a := ite_eq_left h2
            rw [h1', h2'] at heq
            exact ha_notin_S' (heq.symm ▸ (hf e i hme hmi he hi).1)
          · have h1' : g' e i = f e i := ite_eq_right h1
            have h2' : g' e' i' = f e' i' := ite_eq_right h2
            rw [h1', h2'] at heq
            have h3 := hr e i e' i' hme hme' hmi hmi' he he' hi hi' heq
            have h3n : f e i' ≠ z := by rw [h3]; exact h1
            simp [g', h1, h3n, h3]
    | bi a b z =>
      have ha : a ∈ S := hok.1
      have hb : b ∈ S := hok.2.1
      have hab : a ≠ b := hok.2.2.1
      have hzab : z = a &&& b ∨ z = a ||| b := hok.2.2.2.1
      have hcard_S : S.card ≤ (insert a (insert b (S'.erase z))).card := by
        apply Finset.card_le_card
        intro x hx
        have hxl := mem_liveSet.mp (hlive_eq ▸ hx)
        rcases hxl.2 with (rfl | rfl) | huL
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have hxz : x ≠ z := fun e => hfr (e ▸ hx)
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨hxz, mem_liveSet.mpr ⟨Finset.mem_insert_of_mem hx, huL⟩⟩))
      have c2a := Finset.card_insert_le a (insert b (S'.erase z))
      have c2b := Finset.card_insert_le b (S'.erase z)
      have c3 : (S'.erase z).card + 1 = S'.card := Finset.card_erase_add_one hg_in_S'
      simp only [stepNots, Step.isNot, List.length_cons] at hcard
      have hcardL' : S'.card + stepNots L ≤ L.length + 1 := hcardL
      have ha_notin_S' : a ∉ S' := by
        intro hm
        have haz : a ≠ z := fun e => hfr (e ▸ ha)
        have h1 : a ∈ insert b (S'.erase z) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haz, hm⟩)
        rw [Finset.insert_eq_of_mem h1] at hcard_S
        omega
      have hb_notin_S' : b ∉ S' := by
        intro hm
        have hbz : b ≠ z := fun e => hfr (e ▸ hb)
        have h1 : b ∈ S'.erase z := Finset.mem_erase.mpr ⟨hbz, hm⟩
        rw [Finset.insert_eq_of_mem h1] at hcard_S
        have := Finset.card_insert_le a (S'.erase z)
        omega
      have hcard_S' : S'.card + stepNots L = L.length + 1 := by omega
      obtain ⟨f, s, hmono, hf, hr⟩ := ih S' htL hused' hcard_S'
      have hmono_eq : decide (stepNots (.bi a b z :: L) = 0) = decide (stepNots L = 0) := by
        simp [stepNots, Step.isNot]
      rcases hzab with rfl | rfl
      · cases hsz : s (a &&& b)
        · obtain ⟨g', s', hs', hgf, hgr⟩ := skw_step_bin mask goal S S' a b (a &&& b) false
            (fun e _ => !a.testBit e) f s ha hb hab ha_notin_S' hb_notin_S' hS'_sub hf hr
            (fun e i h hcc => by
              rw [hsz] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and] at h ⊢
              cases hae : a.testBit e <;> cases hai : a.testBit i <;>
                (rw [hae, hai] at h; rw [hae] at hcc; simp at h hcc ⊢))
            (fun e i h hcc => by
              rw [hsz] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_and] at h ⊢
              cases hae : a.testBit e <;> cases hai : a.testBit i <;>
                cases hbe : b.testBit e <;> cases hbi : b.testBit i <;>
                (rw [hae, hai, hbe, hbi] at h; rw [hae] at hcc; simp at h hcc ⊢))
            (fun _ _ _ _ _ => rfl)
          refine ⟨g', s', ?_, hgf, hgr⟩
          intro hm
          rw [hmono_eq] at hm
          have := hmono hm (a &&& b) hg_in_S'
          rw [hsz] at this; cases this
        · obtain ⟨g', s', hs', hgf, hgr⟩ := skw_step_bin mask goal S S' a b (a &&& b) true
            (fun _ i => !a.testBit i) f s ha hb hab ha_notin_S' hb_notin_S' hS'_sub hf hr
            (fun e i h hcc => by
              rw [hsz] at h; simp only [↓reduceIte, Nat.testBit_and] at h ⊢
              cases hae : a.testBit e <;> cases hai : a.testBit i <;>
                (rw [hae, hai] at h; rw [hai] at hcc; simp at h hcc ⊢))
            (fun e i h hcc => by
              rw [hsz] at h; simp only [↓reduceIte, Nat.testBit_and] at h ⊢
              cases hae : a.testBit e <;> cases hai : a.testBit i <;>
                cases hbe : b.testBit e <;> cases hbi : b.testBit i <;>
                (rw [hae, hai, hbe, hbi] at h; rw [hai] at hcc; simp at h hcc ⊢))
            (fun _ _ _ _ h => h.symm)
          refine ⟨g', s', ?_, hgf, hgr⟩
          intro hm x hx
          rw [hmono_eq] at hm
          rw [hs' x hx]
          split
          · rfl
          · rename_i hnab
            push Not at hnab
            have hxS' : x ∈ S' := by
              have hxl := mem_liveSet.mp (hlive_eq ▸ hx)
              rcases hxl.2 with (rfl | rfl) | huL
              · exact absurd rfl hnab.1
              · exact absurd rfl hnab.2
              · exact mem_liveSet.mpr ⟨Finset.mem_insert_of_mem hx, huL⟩
            exact hmono hm x hxS'
      · cases hsz : s (a ||| b)
        · obtain ⟨g', s', hs', hgf, hgr⟩ := skw_step_bin mask goal S S' a b (a ||| b) false
            (fun _ i => a.testBit i) f s ha hb hab ha_notin_S' hb_notin_S' hS'_sub hf hr
            (fun e i h hcc => by
              rw [hsz] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or] at h ⊢
              cases hae : a.testBit e <;> cases hai : a.testBit i <;>
                (rw [hae, hai] at h; rw [hai] at hcc; simp at h hcc ⊢))
            (fun e i h hcc => by
              rw [hsz] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_or] at h ⊢
              cases hae : a.testBit e <;> cases hai : a.testBit i <;>
                cases hbe : b.testBit e <;> cases hbi : b.testBit i <;>
                (rw [hae, hai, hbe, hbi] at h; rw [hai] at hcc; simp at h hcc ⊢))
            (fun _ _ _ _ h => h.symm)
          refine ⟨g', s', ?_, hgf, hgr⟩
          intro hm
          rw [hmono_eq] at hm
          have := hmono hm (a ||| b) hg_in_S'
          rw [hsz] at this; cases this
        · obtain ⟨g', s', hs', hgf, hgr⟩ := skw_step_bin mask goal S S' a b (a ||| b) true
            (fun e _ => a.testBit e) f s ha hb hab ha_notin_S' hb_notin_S' hS'_sub hf hr
            (fun e i h hcc => by
              rw [hsz] at h; simp only [↓reduceIte, Nat.testBit_or] at h ⊢
              cases hae : a.testBit e <;> cases hai : a.testBit i <;>
                (rw [hae, hai] at h; rw [hae] at hcc; simp at h hcc ⊢))
            (fun e i h hcc => by
              rw [hsz] at h; simp only [↓reduceIte, Nat.testBit_or] at h ⊢
              cases hae : a.testBit e <;> cases hai : a.testBit i <;>
                cases hbe : b.testBit e <;> cases hbi : b.testBit i <;>
                (rw [hae, hai, hbe, hbi] at h; rw [hae] at hcc; simp at h hcc ⊢))
            (fun _ _ _ _ _ => rfl)
          refine ⟨g', s', ?_, hgf, hgr⟩
          intro hm x hx
          rw [hmono_eq] at hm
          rw [hs' x hx]
          split
          · rfl
          · rename_i hnab
            push Not at hnab
            have hxS' : x ∈ S' := by
              have hxl := mem_liveSet.mp (hlive_eq ▸ hx)
              rcases hxl.2 with (rfl | rfl) | huL
              · exact absurd rfl hnab.1
              · exact absurd rfl hnab.2
              · exact mem_liveSet.mpr ⟨Finset.mem_insert_of_mem hx, huL⟩
            exact hmono hm x hxS'

def tw0 : List Wire → Nat → Nat → Nat × Nat
  | [], o, t => (o, t)
  | x :: xs, o, t => tw0 xs (Nat.lor o x.pR) (Nat.lor t (Nat.land o x.pR))

def hulls0 (fullG notTw : Nat) : List Wire → Nat → Bool
  | [], _ => true
  | x :: xs, acc =>
    forceN (Nat.land x.pR notTw) fun pr =>
      Bool.rec
        (forceN (hull16 pr) fun hp =>
          Bool.rec false (hulls0 fullG notTw xs (Nat.lor acc hp))
            (Nat.beq (Nat.land acc hp) 0))
        (hulls0 fullG notTw xs acc) (Nat.beq pr 0)

def kw0OK (fullG : Nat) (ws : List Wire) : Bool :=
  let r := tw0 ws 0 0
  Bool.rec false (forceN (Nat.xor r.2 fullG) fun notTw => hulls0 fullG notTw ws 0) (Nat.beq r.1 fullG)

def tw1 : List Wire → Nat → Nat → Nat × Nat
  | [], o, t => (o, t)
  | x :: xs, o, t =>
    forceN (Nat.lor x.pR x.nR) fun u =>
      tw1 xs (Nat.lor o u) (Nat.lor t (Nat.land o u))

def hulls1 (fullG notTw : Nat) : List Wire → Nat → Bool
  | [], _ => true
  | x :: xs, acc =>
    forceN (Nat.land x.pR notTw) fun pp =>
    forceN (Nat.land x.nR notTw) fun np =>
      Bool.rec
        (Bool.rec false
          (forceN (hull16 pp) fun hp =>
            Bool.rec false (hulls1 fullG notTw xs (Nat.lor acc hp))
              (Nat.beq (Nat.land acc hp) 0))
          (Nat.beq np 0))
        (Bool.rec
          (forceN (hull16 np) fun hp =>
            Bool.rec false (hulls1 fullG notTw xs (Nat.lor acc hp))
              (Nat.beq (Nat.land acc hp) 0))
          (hulls1 fullG notTw xs acc)
          (Nat.beq np 0))
        (Nat.beq pp 0)

def kw1OK (fullG : Nat) (ws : List Wire) : Bool :=
  let r := tw1 ws 0 0
  Bool.rec false (forceN (Nat.xor r.2 fullG) fun notTw => hulls1 fullG notTw ws 0) (Nat.beq r.1 fullG)

theorem tw_gen_spec (proj : Wire → Nat) (k : Nat) :
    ∀ (ws : List Wire) (o t : Nat),
      let r := (ws.foldl (fun (ot : Nat × Nat) x => (Nat.lor ot.1 (proj x), Nat.lor ot.2 (Nat.land ot.1 (proj x)))) (o, t))
      (r.1.testBit k = true ↔ o.testBit k = true ∨ ∃ x ∈ ws, (proj x).testBit k = true) ∧
      (r.2.testBit k = false →
        t.testBit k = false ∧
        (o.testBit k = true → ∀ x ∈ ws, (proj x).testBit k = false) ∧
        ws.Pairwise (fun a b => ¬ ((proj a).testBit k = true ∧ (proj b).testBit k = true))) := by
  intro ws
  induction ws with
  | nil =>
    intro o t; simp only [List.foldl_nil]
    exact ⟨by simp, fun h => ⟨h, fun _ _ hx => by simp at hx, List.Pairwise.nil⟩⟩
  | cons x xs ih =>
    intro o t
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (Nat.lor o (proj x)) (Nat.lor t (Nat.land o (proj x)))
    refine ⟨?_, ?_⟩
    · rw [h1]; change (o ||| proj x).testBit k = true ∨ _ ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true]; simp [or_assoc]
    · intro hf
      obtain ⟨ht, ho, hpw⟩ := h2 hf
      change (t ||| (o &&& proj x)).testBit k = false at ht
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_and] at ht
      refine ⟨ht.1, ?_, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      · intro hok y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · have := ht.2; rw [hok, Bool.true_and] at this; exact this
        · exact ho (by change (o ||| proj x).testBit k = true; rw [Nat.testBit_or, hok]; rfl) y hy
      · intro y hy ⟨hxk, hyk⟩
        have := ho (by change (o ||| proj x).testBit k = true; rw [Nat.testBit_or, hxk]; simp) y hy
        rw [this] at hyk; cases hyk

theorem tw0_eq_foldl (ws : List Wire) (o t : Nat) :
    tw0 ws o t = ws.foldl (fun ot x => (Nat.lor ot.1 x.pR, Nat.lor ot.2 (Nat.land ot.1 x.pR))) (o, t) := by
  induction ws generalizing o t with
  | nil => rfl
  | cons x xs ih =>
    unfold tw0; exact ih _ _

theorem tw1_eq_foldl (ws : List Wire) (o t : Nat) :
    tw1 ws o t = ws.foldl (fun ot x => (Nat.lor ot.1 (Nat.lor x.pR x.nR), Nat.lor ot.2 (Nat.land ot.1 (Nat.lor x.pR x.nR)))) (o, t) := by
  induction ws generalizing o t with
  | nil => rfl
  | cons x xs ih =>
    unfold tw1; rw [forceN_eq]; exact ih _ _

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact h.1 b hb'
    · exact hs _ _ (h.1 a ha')
    · exact ih h.2 a ha' b hb' hab

theorem kw0OK_of_signedKW {G : Grid} (hG : GridOK G) {ws : List Wire}
    (hW : ∀ x ∈ ws, WireOK G x) (hnd : (ws.map Wire.w).Nodup)
    (hkw : SignedKW G.mask G.goal (ws.map Wire.w).toFinset true) :
    kw0OK G.fullG ws = true := by
  obtain ⟨f, s, hmono, hf, hr⟩ := hkw
  have hf_cell : ∀ k, G.fullG.testBit k = true →
      let p := G.ones.getD (k / 16) 0
      let q := G.zeros.getD (k % 16) 0
      ∃ x ∈ ws, f p q = x.w ∧ x.pR.testBit k = true := by
    intro k hk
    rw [hG.2.2.2.2.2.2.2.2.2 k] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hk256, hi⟩, hj⟩ := hk
    let p := G.ones.getD (k / 16) 0
    let q := G.zeros.getD (k % 16) 0
    have hp_m : p ∈ G.ones := by rw [show p = G.ones[k / 16] from List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hq_m : q ∈ G.zeros := by rw [show q = G.zeros[k % 16] from List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    obtain ⟨hmem, hsep⟩ := hf p q (hG.2.2.2.2.2.1 p hp_m).1 (hG.2.2.2.2.2.2.1 q hq_m).1
      (hG.2.2.2.2.2.1 p hp_m).2 (hG.2.2.2.2.2.2.1 q hq_m).2
    have hst : s (f p q) = true := hmono rfl _ hmem
    rw [hst] at hsep; simp only [↓reduceIte] at hsep
    obtain ⟨x, hx, hxw⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    refine ⟨x, hx, hxw.symm, ?_⟩
    rw [(hW x hx).2.2.2.1 k]
    simp only [hk256, hi, hj, decide_true, Bool.true_and]
    change x.w.testBit p && !x.w.testBit q = true
    rw [hxw]; rw [hsep.1, hsep.2]; rfl
  unfold kw0OK; dsimp only
  have hr1 : (tw0 ws 0 0).1 = G.fullG := by
    rw [tw0_eq_foldl]
    apply Nat.eq_of_testBit_eq; intro k
    apply Bool.eq_iff_iff.mpr
    rw [(tw_gen_spec Wire.pR k ws 0 0).1]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨x, hx, hbit⟩
      rw [(hW x hx).2.2.2.1 k] at hbit
      rw [hG.2.2.2.2.2.2.2.2.2 k]
      simp only [Bool.and_eq_true] at hbit ⊢
      exact hbit.1.1
    · intro hk; obtain ⟨x, hx, _, hbit⟩ := hf_cell k hk; exact ⟨x, hx, hbit⟩
  rw [Nat.beq_eq.mpr hr1]; dsimp only; rw [forceN_eq]
  set notTw := Nat.xor (tw0 ws 0 0).2 G.fullG
  have hpriv_f : ∀ x ∈ ws, ∀ k, (Nat.land x.pR notTw).testBit k = true →
      G.fullG.testBit k = true ∧ f (G.ones.getD (k / 16) 0) (G.zeros.getD (k % 16) 0) = x.w := by
    intro x hx k hk
    change (x.pR &&& ((tw0 ws 0 0).2 ^^^ G.fullG)).testBit k = true at hk
    rw [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hk
    obtain ⟨hxp, hxor⟩ := hk
    have hfg : G.fullG.testBit k = true := by
      rw [(hW x hx).2.2.2.1 k] at hxp
      rw [hG.2.2.2.2.2.2.2.2.2 k]
      simp only [Bool.and_eq_true] at hxp ⊢; exact hxp.1.1
    have htwf : (tw0 ws 0 0).2.testBit k = false := by
      cases h : (tw0 ws 0 0).2.testBit k
      · rfl
      · simp [h, hfg] at hxor
    rw [tw0_eq_foldl] at htwf
    have hpw := ((tw_gen_spec Wire.pR k ws 0 0).2 htwf).2.2
    obtain ⟨y, hy, hfy, hyp⟩ := hf_cell k hfg
    refine ⟨hfg, ?_⟩
    by_cases hxy : y.w = x.w
    · exact hfy.trans hxy
    · exfalso
      have hne : x ≠ y := fun e => hxy (e ▸ rfl)
      exact pw_forall (fun _ _ h h' => h ⟨h'.2, h'.1⟩) ws hpw x hx y hy hne ⟨hxp, hyp⟩
  have hhull_f : ∀ x ∈ ws, ∀ k, (hull16 (Nat.land x.pR notTw)).testBit k = true →
      G.fullG.testBit k = true ∧ f (G.ones.getD (k / 16) 0) (G.zeros.getD (k % 16) 0) = x.w := by
    intro x hx k hk
    obtain ⟨hk256, ⟨j', hj', h1⟩, ⟨i', hi', h2⟩⟩ := (hull16_bit _ k).mp hk
    obtain ⟨hfg1, hf1⟩ := hpriv_f x hx _ h1
    obtain ⟨hfg2, hf2⟩ := hpriv_f x hx _ h2
    have hdiv1 : (16 * (k / 16) + j') / 16 = k / 16 := by omega
    have hmod1 : (16 * (k / 16) + j') % 16 = j' := by omega
    have hdiv2 : (16 * i' + k % 16) / 16 = i' := by omega
    have hmod2 : (16 * i' + k % 16) % 16 = k % 16 := by omega
    rw [hdiv1, hmod1] at hf1; rw [hdiv2, hmod2] at hf2
    rw [hG.2.2.2.2.2.2.2.2.2, hdiv1, hmod1] at hfg1
    rw [hG.2.2.2.2.2.2.2.2.2, hdiv2, hmod2] at hfg2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfg1 hfg2
    have hfg : G.fullG.testBit k = true := by
      rw [hG.2.2.2.2.2.2.2.2.2 k]; simp [hk256, hfg1.1.2, hfg2.2]
    refine ⟨hfg, ?_⟩
    have hm_i : G.ones.getD (k / 16) 0 ∈ G.ones := by
      rw [List.getD_eq_getElem _ _ hfg1.1.2]; exact List.getElem_mem hfg1.1.2
    have hm_i' : G.ones.getD i' 0 ∈ G.ones := by
      rw [List.getD_eq_getElem _ _ hfg2.1.2]; exact List.getElem_mem hfg2.1.2
    have hm_j' : G.zeros.getD j' 0 ∈ G.zeros := by
      rw [List.getD_eq_getElem _ _ hfg1.2]; exact List.getElem_mem hfg1.2
    have hm_j : G.zeros.getD (k % 16) 0 ∈ G.zeros := by
      rw [List.getD_eq_getElem _ _ hfg2.2]; exact List.getElem_mem hfg2.2
    have hrect := hr _ _ _ _
      (hG.2.2.2.2.2.1 _ hm_i).1 (hG.2.2.2.2.2.1 _ hm_i').1
      (hG.2.2.2.2.2.2.1 _ hm_j').1 (hG.2.2.2.2.2.2.1 _ hm_j).1
      (hG.2.2.2.2.2.1 _ hm_i).2 (hG.2.2.2.2.2.1 _ hm_i').2
      (hG.2.2.2.2.2.2.1 _ hm_j').2 (hG.2.2.2.2.2.2.1 _ hm_j).2
      (hf1.trans hf2.symm)
    exact hrect.trans hf1
  have hgo : ∀ (l : List Wire) (acc : Nat),
      (∀ x ∈ l, x ∈ ws) → (l.map Wire.w).Nodup →
      (∀ k, acc.testBit k = true → ∀ x ∈ l, (hull16 (Nat.land x.pR notTw)).testBit k = false) →
      hulls0 G.fullG notTw l acc = true := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x xs ih =>
      intro acc hsub hnd_l hacc
      rw [List.map_cons, List.nodup_cons] at hnd_l
      unfold hulls0; rw [forceN_eq]
      cases hpr0 : Nat.beq (Nat.land x.pR notTw) 0
      · dsimp only; rw [forceN_eq]
        have hdisj : Nat.land acc (hull16 (Nat.land x.pR notTw)) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit]
          change (acc &&& hull16 (Nat.land x.pR notTw)).testBit k = false
          rw [Nat.testBit_and]
          cases ha : acc.testBit k
          · rfl
          · rw [hacc k ha x List.mem_cons_self]; rfl
        rw [Nat.beq_eq.mpr hdisj]; dsimp only
        apply ih (Nat.lor acc (hull16 (Nat.land x.pR notTw)))
          (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd_l.2
        intro k hk y hy
        change (acc ||| hull16 (Nat.land x.pR notTw)).testBit k = true at hk
        rw [Nat.testBit_or, Bool.or_eq_true] at hk
        rcases hk with h1 | h2
        · exact hacc k h1 y (List.mem_cons_of_mem _ hy)
        · cases hyh : (hull16 (Nat.land y.pR notTw)).testBit k
          · rfl
          · exfalso
            have hx_f := (hhull_f x (hsub x List.mem_cons_self) k h2).2
            have hy_f := (hhull_f y (hsub y (List.mem_cons_of_mem _ hy)) k hyh).2
            exact hnd_l.1 (List.mem_map.mpr ⟨y, hy, (hx_f.symm.trans hy_f).symm⟩)
      · dsimp only
        exact ih acc (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd_l.2
          (fun k hk y hy => hacc k hk y (List.mem_cons_of_mem _ hy))
  exact hgo ws 0 (fun _ h => h) hnd (fun k hk => by simp at hk)

theorem kw1OK_of_signedKW {G : Grid} (hG : GridOK G) {ws : List Wire}
    (hW : ∀ x ∈ ws, WireOK G x) (hnd : (ws.map Wire.w).Nodup)
    (hkw : SignedKW G.mask G.goal (ws.map Wire.w).toFinset false) :
    kw1OK G.fullG ws = true := by
  obtain ⟨f, s, _, hf, hr⟩ := hkw
  have hf_cell : ∀ k, G.fullG.testBit k = true →
      let p := G.ones.getD (k / 16) 0
      let q := G.zeros.getD (k % 16) 0
      ∃ x ∈ ws, f p q = x.w ∧ (if s x.w then x.pR.testBit k = true else x.nR.testBit k = true) := by
    intro k hk
    rw [hG.2.2.2.2.2.2.2.2.2 k] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨hk256, hi⟩, hj⟩ := hk
    let p := G.ones.getD (k / 16) 0
    let q := G.zeros.getD (k % 16) 0
    have hp_m : p ∈ G.ones := by rw [show p = G.ones[k / 16] from List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hq_m : q ∈ G.zeros := by rw [show q = G.zeros[k % 16] from List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    obtain ⟨hmem, hsep⟩ := hf p q (hG.2.2.2.2.2.1 p hp_m).1 (hG.2.2.2.2.2.2.1 q hq_m).1
      (hG.2.2.2.2.2.1 p hp_m).2 (hG.2.2.2.2.2.2.1 q hq_m).2
    obtain ⟨x, hx, hxw⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    refine ⟨x, hx, hxw.symm, ?_⟩
    rw [← hxw] at hsep
    cases hsx : s x.w
    · rw [hsx] at hsep; simp only [Bool.false_eq_true, ↓reduceIte] at hsep ⊢
      rw [(hW x hx).2.2.2.2 k]
      simp only [hk256, hi, hj, decide_true, Bool.true_and]
      change !x.w.testBit p && x.w.testBit q = true
      rw [hsep.1, hsep.2]; rfl
    · rw [hsx] at hsep; simp only [↓reduceIte] at hsep ⊢
      rw [(hW x hx).2.2.2.1 k]
      simp only [hk256, hi, hj, decide_true, Bool.true_and]
      change x.w.testBit p && !x.w.testBit q = true
      rw [hsep.1, hsep.2]; rfl
  unfold kw1OK; dsimp only
  have hr1 : (tw1 ws 0 0).1 = G.fullG := by
    rw [tw1_eq_foldl]
    apply Nat.eq_of_testBit_eq; intro k
    apply Bool.eq_iff_iff.mpr
    rw [(tw_gen_spec (fun x => Nat.lor x.pR x.nR) k ws 0 0).1]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨x, hx, hbit⟩
      change (x.pR ||| x.nR).testBit k = true at hbit
      rw [Nat.testBit_or, Bool.or_eq_true] at hbit
      rw [hG.2.2.2.2.2.2.2.2.2 k]
      rcases hbit with h1 | h2
      · rw [(hW x hx).2.2.2.1 k] at h1; simp only [Bool.and_eq_true] at h1 ⊢; exact h1.1.1
      · rw [(hW x hx).2.2.2.2 k] at h2; simp only [Bool.and_eq_true] at h2 ⊢; exact h2.1.1
    · intro hk
      obtain ⟨x, hx, _, hbit⟩ := hf_cell k hk
      refine ⟨x, hx, ?_⟩
      change (x.pR ||| x.nR).testBit k = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      cases hsx : s x.w <;> simp [hsx] at hbit
      · exact Or.inr hbit
      · exact Or.inl hbit
  rw [Nat.beq_eq.mpr hr1]; dsimp only; rw [forceN_eq]
  set notTw := Nat.xor (tw1 ws 0 0).2 G.fullG
  have hpn_disj : ∀ x ∈ ws, ∀ k, ¬ (x.pR.testBit k = true ∧ x.nR.testBit k = true) := by
    intro x hx k ⟨h1, h2⟩
    rw [(hW x hx).2.2.2.1 k] at h1; rw [(hW x hx).2.2.2.2 k] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    rw [h1.1.2] at h2; cases h2.1.2
  have hpriv_f : ∀ x ∈ ws, ∀ (b : Bool) (k : Nat),
      (Nat.land (if b then x.pR else x.nR) notTw).testBit k = true →
      G.fullG.testBit k = true ∧ f (G.ones.getD (k / 16) 0) (G.zeros.getD (k % 16) 0) = x.w ∧ s x.w = b := by
    intro x hx b k hk
    change ((if b then x.pR else x.nR) &&& ((tw1 ws 0 0).2 ^^^ G.fullG)).testBit k = true at hk
    rw [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hk
    obtain ⟨hxb, hxor⟩ := hk
    have hxu : (Nat.lor x.pR x.nR).testBit k = true := by
      change (x.pR ||| x.nR).testBit k = true; rw [Nat.testBit_or, Bool.or_eq_true]
      cases b <;> simp at hxb
      · exact Or.inr hxb
      · exact Or.inl hxb
    have hfg : G.fullG.testBit k = true := by
      rw [hG.2.2.2.2.2.2.2.2.2 k]
      cases b <;> simp at hxb
      · rw [(hW x hx).2.2.2.2 k] at hxb; simp only [Bool.and_eq_true] at hxb ⊢; exact hxb.1.1
      · rw [(hW x hx).2.2.2.1 k] at hxb; simp only [Bool.and_eq_true] at hxb ⊢; exact hxb.1.1
    have htwf : (tw1 ws 0 0).2.testBit k = false := by
      cases h : (tw1 ws 0 0).2.testBit k
      · rfl
      · simp [h, hfg] at hxor
    rw [tw1_eq_foldl] at htwf
    have hpw := ((tw_gen_spec (fun x => Nat.lor x.pR x.nR) k ws 0 0).2 htwf).2.2
    obtain ⟨y, hy, hfy, hyb⟩ := hf_cell k hfg
    have hyu : (Nat.lor y.pR y.nR).testBit k = true := by
      change (y.pR ||| y.nR).testBit k = true; rw [Nat.testBit_or, Bool.or_eq_true]
      cases hsy : s y.w <;> simp [hsy] at hyb
      · exact Or.inr hyb
      · exact Or.inl hyb
    have hxy_eq : x = y := by
      by_contra hne
      exact pw_forall (fun _ _ h h' => h ⟨h'.2, h'.1⟩) ws hpw x hx y hy hne ⟨hxu, hyu⟩
    subst hxy_eq
    refine ⟨hfg, hfy, ?_⟩
    cases hsx : s x.w <;> cases b <;> simp [hsx] at hyb hxb ⊢
    · exact absurd ⟨hxb, hyb⟩ (hpn_disj x hx k)
    · exact absurd ⟨hyb, hxb⟩ (hpn_disj x hx k)
  have hhull_f : ∀ x ∈ ws, ∀ (b : Bool) (k : Nat),
      (hull16 (Nat.land (if b then x.pR else x.nR) notTw)).testBit k = true →
      G.fullG.testBit k = true ∧ f (G.ones.getD (k / 16) 0) (G.zeros.getD (k % 16) 0) = x.w := by
    intro x hx b k hk
    obtain ⟨hk256, ⟨j', hj', h1⟩, ⟨i', hi', h2⟩⟩ := (hull16_bit _ k).mp hk
    obtain ⟨hfg1, hf1, _⟩ := hpriv_f x hx b _ h1
    obtain ⟨hfg2, hf2, _⟩ := hpriv_f x hx b _ h2
    have hdiv1 : (16 * (k / 16) + j') / 16 = k / 16 := by omega
    have hmod1 : (16 * (k / 16) + j') % 16 = j' := by omega
    have hdiv2 : (16 * i' + k % 16) / 16 = i' := by omega
    have hmod2 : (16 * i' + k % 16) % 16 = k % 16 := by omega
    rw [hdiv1, hmod1] at hf1; rw [hdiv2, hmod2] at hf2
    rw [hG.2.2.2.2.2.2.2.2.2, hdiv1, hmod1] at hfg1
    rw [hG.2.2.2.2.2.2.2.2.2, hdiv2, hmod2] at hfg2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfg1 hfg2
    have hfg : G.fullG.testBit k = true := by
      rw [hG.2.2.2.2.2.2.2.2.2 k]; simp [hk256, hfg1.1.2, hfg2.2]
    refine ⟨hfg, ?_⟩
    have hm_i : G.ones.getD (k / 16) 0 ∈ G.ones := by
      rw [List.getD_eq_getElem _ _ hfg1.1.2]; exact List.getElem_mem hfg1.1.2
    have hm_i' : G.ones.getD i' 0 ∈ G.ones := by
      rw [List.getD_eq_getElem _ _ hfg2.1.2]; exact List.getElem_mem hfg2.1.2
    have hm_j' : G.zeros.getD j' 0 ∈ G.zeros := by
      rw [List.getD_eq_getElem _ _ hfg1.2]; exact List.getElem_mem hfg1.2
    have hm_j : G.zeros.getD (k % 16) 0 ∈ G.zeros := by
      rw [List.getD_eq_getElem _ _ hfg2.2]; exact List.getElem_mem hfg2.2
    have hrect := hr _ _ _ _
      (hG.2.2.2.2.2.1 _ hm_i).1 (hG.2.2.2.2.2.1 _ hm_i').1
      (hG.2.2.2.2.2.2.1 _ hm_j').1 (hG.2.2.2.2.2.2.1 _ hm_j).1
      (hG.2.2.2.2.2.1 _ hm_i).2 (hG.2.2.2.2.2.1 _ hm_i').2
      (hG.2.2.2.2.2.2.1 _ hm_j').2 (hG.2.2.2.2.2.2.1 _ hm_j).2
      (hf1.trans hf2.symm)
    exact hrect.trans hf1
  have hnonzero : ∀ n : Nat, n ≠ 0 → ∃ k, n.testBit k = true := by
    intro n hn; by_contra! h; apply hn; apply Nat.eq_of_testBit_eq; intro k; simp [h k]
  have hgo : ∀ (l : List Wire) (acc : Nat),
      (∀ x ∈ l, x ∈ ws) → (l.map Wire.w).Nodup →
      (∀ k, acc.testBit k = true → ∀ x ∈ l,
        (hull16 (Nat.land x.pR notTw)).testBit k = false ∧
        (hull16 (Nat.land x.nR notTw)).testBit k = false) →
      hulls1 G.fullG notTw l acc = true := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x xs ih =>
      intro acc hsub hnd_l hacc
      rw [List.map_cons, List.nodup_cons] at hnd_l
      unfold hulls1; rw [forceN_eq, forceN_eq]
      cases hpp0 : Nat.beq (Nat.land x.pR notTw) 0
      ·
        have hpp_ne : Nat.land x.pR notTw ≠ 0 := fun e => by rw [Nat.beq_eq.mpr e] at hpp0; cases hpp0
        obtain ⟨kp, hkp⟩ := hnonzero _ hpp_ne
        have hsx_t : s x.w = true := (hpriv_f x (hsub x List.mem_cons_self) true kp (by simpa using hkp)).2.2
        have hnp_eq : Nat.land x.nR notTw = 0 := by
          apply Nat.eq_of_testBit_eq; intro kn
          rw [Nat.zero_testBit]
          cases hkn : (Nat.land x.nR notTw).testBit kn
          · rfl
          · exfalso
            have hsx_f := (hpriv_f x (hsub x List.mem_cons_self) false kn (by simpa using hkn)).2.2
            rw [hsx_t] at hsx_f; cases hsx_f
        dsimp only; rw [Nat.beq_eq.mpr hnp_eq]; dsimp only; rw [forceN_eq]
        have hdisj : Nat.land acc (hull16 (Nat.land x.pR notTw)) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit]
          change (acc &&& hull16 (Nat.land x.pR notTw)).testBit k = false
          rw [Nat.testBit_and]
          cases ha : acc.testBit k
          · rfl
          · rw [(hacc k ha x List.mem_cons_self).1]; rfl
        rw [Nat.beq_eq.mpr hdisj]; dsimp only
        apply ih (Nat.lor acc (hull16 (Nat.land x.pR notTw)))
          (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd_l.2
        intro k hk y hy
        change (acc ||| hull16 (Nat.land x.pR notTw)).testBit k = true at hk
        rw [Nat.testBit_or, Bool.or_eq_true] at hk
        rcases hk with h1 | h2
        · exact hacc k h1 y (List.mem_cons_of_mem _ hy)
        · have hx_f := (hhull_f x (hsub x List.mem_cons_self) true k (by simpa using h2)).2
          constructor
          · cases hyh : (hull16 (Nat.land y.pR notTw)).testBit k
            · rfl
            · exfalso
              have hy_f := (hhull_f y (hsub y (List.mem_cons_of_mem _ hy)) true k (by simpa using hyh)).2
              exact hnd_l.1 (List.mem_map.mpr ⟨y, hy, (hx_f.symm.trans hy_f).symm⟩)
          · cases hyh : (hull16 (Nat.land y.nR notTw)).testBit k
            · rfl
            · exfalso
              have hy_f := (hhull_f y (hsub y (List.mem_cons_of_mem _ hy)) false k (by simpa using hyh)).2
              exact hnd_l.1 (List.mem_map.mpr ⟨y, hy, (hx_f.symm.trans hy_f).symm⟩)
      ·
        dsimp only
        cases hnp0 : Nat.beq (Nat.land x.nR notTw) 0
        · dsimp only; rw [forceN_eq]
          have hdisj : Nat.land acc (hull16 (Nat.land x.nR notTw)) = 0 := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.zero_testBit]
            change (acc &&& hull16 (Nat.land x.nR notTw)).testBit k = false
            rw [Nat.testBit_and]
            cases ha : acc.testBit k
            · rfl
            · rw [(hacc k ha x List.mem_cons_self).2]; rfl
          rw [Nat.beq_eq.mpr hdisj]; dsimp only
          apply ih (Nat.lor acc (hull16 (Nat.land x.nR notTw)))
            (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd_l.2
          intro k hk y hy
          change (acc ||| hull16 (Nat.land x.nR notTw)).testBit k = true at hk
          rw [Nat.testBit_or, Bool.or_eq_true] at hk
          rcases hk with h1 | h2
          · exact hacc k h1 y (List.mem_cons_of_mem _ hy)
          · have hx_f := (hhull_f x (hsub x List.mem_cons_self) false k (by simpa using h2)).2
            constructor
            · cases hyh : (hull16 (Nat.land y.pR notTw)).testBit k
              · rfl
              · exfalso
                have hy_f := (hhull_f y (hsub y (List.mem_cons_of_mem _ hy)) true k (by simpa using hyh)).2
                exact hnd_l.1 (List.mem_map.mpr ⟨y, hy, (hx_f.symm.trans hy_f).symm⟩)
            · cases hyh : (hull16 (Nat.land y.nR notTw)).testBit k
              · rfl
              · exfalso
                have hy_f := (hhull_f y (hsub y (List.mem_cons_of_mem _ hy)) false k (by simpa using hyh)).2
                exact hnd_l.1 (List.mem_map.mpr ⟨y, hy, (hx_f.symm.trans hy_f).symm⟩)
        · dsimp only
          exact ih acc (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd_l.2
            (fun k hk y hy => hacc k hk y (List.mem_cons_of_mem _ hy))
  exact hgo ws 0 (fun _ h => h) hnd (fun k hk => by simp at hk)


abbrev Bound := Word × List Word × Nat × Nat × Word
abbrev HistEntry := Word × Word × Word × Bool

def Known (bounds : List Bound) : Prop :=
  ∀ b ∈ bounds, Lower b.1 b.2.1 b.2.2.2.2 b.2.2.1 b.2.2.2.1

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Bool.rec (memNat x ys) true (Nat.beq x y)

theorem memNat_eq (x : Nat) : ∀ xs : List Nat, memNat x xs = true ↔ x ∈ xs
  | [] => by simp [memNat]
  | y :: ys => by
    unfold memNat
    cases h : Nat.beq x y
    · have hne : x ≠ y := fun e => by subst e; simp at h
      simp [hne, memNat_eq x ys]
    · have he : x = y := Nat.eq_of_beq_eq_true h
      simp [he]

def maskFlatB (cut w : Word) : Bool :=
  let v := Nat.land w cut
  Bool.rec (Nat.beq v cut) true (Nat.beq v 0)

def flatCountL (cut : Word) : List Word → Nat
  | [] => 0
  | w :: ws =>
    let c := flatCountL cut ws
    Bool.rec c (Nat.succ c) (maskFlatB cut w)

def flatCountW (cut : Word) : List Wire → Nat
  | [] => 0
  | x :: xs =>
    let c := flatCountW cut xs
    Bool.rec c (Nat.succ c) (maskFlatB cut x.w)

theorem flatCountW_eq (cut : Word) (ws : List Wire) :
    flatCountW cut ws = flatCountL cut (ws.map Wire.w) := by
  induction ws with
  | nil => rfl
  | cons x xs ih => simp [flatCountW, flatCountL, ih]

def stockWord (cut : Word) (stock needed : List Word) (w : Word) : List Word :=
  let v := Nat.land w cut
  Bool.rec
    (Bool.rec
      (Bool.rec
        (Bool.rec (v :: needed) needed (memNat v needed))
        needed (memNat v stock))
      needed (Nat.beq v cut))
    needed (Nat.beq v 0)

def recipeStartLoop (cut : Word) (stock : List Word) : List Word → List Word → List Word
  | [], acc => acc
  | w :: ws, acc => recipeStartLoop cut stock ws (stockWord cut stock acc w)

def recipeStart (cut : Word) (stock words : List Word) : List Word :=
  recipeStartLoop cut stock words []

theorem stockWord_ne_nil {cut : Word} {stock : List Word} {acc : List Word} {w : Word}
    (h : acc ≠ []) : stockWord cut stock acc w ≠ [] := by
  unfold stockWord; dsimp only
  cases Nat.beq (Nat.land w cut) 0
  · cases Nat.beq (Nat.land w cut) cut
    · cases memNat (Nat.land w cut) stock
      · cases memNat (Nat.land w cut) acc
        · exact List.cons_ne_nil _ _
        · exact h
      · exact h
    · exact h
  · exact h

theorem recipeStartLoop_ne_nil {cut : Word} {stock : List Word} :
    ∀ (ws acc : List Word), acc ≠ [] → recipeStartLoop cut stock ws acc ≠ []
  | [], _, h => h
  | w :: ws, acc, h => recipeStartLoop_ne_nil ws (stockWord cut stock acc w) (stockWord_ne_nil h)

theorem stockWord_nil_avail {cut : Word} {stock : List Word} {w : Word}
    (h : stockWord cut stock [] w = []) : AvailableWord cut stock (w &&& cut) := by
  unfold stockWord at h; dsimp only at h
  cases h0 : Nat.beq (Nat.land w cut) 0
  · rw [h0] at h
    cases hc : Nat.beq (Nat.land w cut) cut
    · rw [hc] at h
      cases hs : memNat (Nat.land w cut) stock
      · rw [hs] at h; cases h
      · exact Or.inr (Or.inr ((memNat_eq _ _).mp hs))
    · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true hc))
  · exact Or.inl (Nat.eq_of_beq_eq_true h0)

theorem recipeStartLoop_nil_avail {cut : Word} {stock : List Word} :
    ∀ (ws : List Word), recipeStartLoop cut stock ws [] = [] →
      ∀ w ∈ ws, AvailableWord cut stock (w &&& cut)
  | [], _, _, hw => by cases hw
  | w :: ws, h, x, hx => by
    unfold recipeStartLoop at h
    have hsw : stockWord cut stock [] w = [] := by
      cases hs : stockWord cut stock [] w
      · rfl
      · exfalso; exact recipeStartLoop_ne_nil ws _ (List.cons_ne_nil _ _) (hs ▸ h)
    rw [hsw] at h
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact stockWord_nil_avail hsw
    · exact recipeStartLoop_nil_avail ws h x hxs

def recipeClosure (cut : Word) (stock : List Word) : List HistEntry → List Word → List Word
  | [], seen => seen
  | e :: rest, seen =>
    let seen' :=
      Bool.rec seen
        (let s1 := stockWord cut stock seen e.2.1
         Bool.rec (stockWord cut stock s1 e.2.2.1) s1 e.2.2.2)
        (memNat (Nat.land e.1 cut) seen)
    recipeClosure cut stock rest seen'

def availableB (cut : Word) (bank : List Word) (v : Word) : Bool :=
  Bool.rec (Bool.rec (memNat v bank) true (Nat.beq v cut)) true (Nat.beq v 0)

theorem availableB_spec {cut : Word} {bank : List Word} {v : Word} :
    availableB cut bank v = true ↔ AvailableWord cut bank v := by
  unfold availableB AvailableWord
  cases h0 : Nat.beq v 0
  · have h0' : v ≠ 0 := fun e => by subst e; simp at h0
    cases hc : Nat.beq v cut
    · have hc' : v ≠ cut := fun e => by subst e; simp at hc
      simp [h0', hc', memNat_eq]
    · have hc' : v = cut := Nat.eq_of_beq_eq_true hc
      simp [hc']
  · have h0' : v = 0 := Nat.eq_of_beq_eq_true h0
    simp [h0']

def allAvail (cut : Word) (bank : List Word) : List Word → Bool
  | [] => true
  | w :: ws =>
    Bool.rec false (allAvail cut bank ws) (availableB cut bank (Nat.land w cut))

theorem allAvail_spec {cut : Word} {bank : List Word} :
    ∀ ws : List Word, allAvail cut bank ws = true ↔ ∀ w ∈ ws, AvailableWord cut bank (w &&& cut)
  | [] => by simp [allAvail]
  | w :: ws => by
    unfold allAvail
    cases ha : availableB cut bank (Nat.land w cut)
    · have hna : ¬ AvailableWord cut bank (w &&& cut) := fun h => by
        change availableB cut bank (w &&& cut) = false at ha
        rw [availableB_spec.mpr h] at ha; cases ha
      simp [hna]
    · have hwa : AvailableWord cut bank (w &&& cut) := availableB_spec.mp ha
      simp [hwa, allAvail_spec ws]

def replayRecipes (cut : Word) (needed : List Word) :
    List HistEntry → List Word → List (Word × Bool)
  | [], _ => []
  | (w, a, b, isNot) :: rest, bank =>
    let v := Nat.land w cut
    Bool.rec (replayRecipes cut needed rest bank)
      (Bool.rec
        (let ac := Nat.land a cut
         Bool.rec
           (let bc := Nat.land b cut
            Bool.rec (replayRecipes cut needed rest bank)
              (Bool.rec (replayRecipes cut needed rest bank)
                (Bool.rec (replayRecipes cut needed rest bank)
                  ((v, false) :: replayRecipes cut needed rest (v :: bank))
                  (Bool.rec (Nat.beq (Nat.lor ac bc) v) true (Nat.beq (Nat.land ac bc) v)))
                (availableB cut bank bc))
              (availableB cut bank ac))
           (Bool.rec (replayRecipes cut needed rest bank)
             (Bool.rec (replayRecipes cut needed rest bank)
               ((v, true) :: replayRecipes cut needed rest (v :: bank))
               (Nat.beq (Nat.xor cut ac) v))
             (availableB cut bank ac))
           isNot)
        (replayRecipes cut needed rest bank)
        (availableB cut bank v))
      (memNat v needed)

theorem replayRecipes_builds (cut : Word) (needed : List Word) (hist : List HistEntry) (bank : List Word) :
    WordBuilds cut bank (replayRecipes cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨w, a, b, isNot⟩ := e
    unfold replayRecipes; dsimp only
    cases memNat (Nat.land w cut) needed
    · exact ih bank
    · cases availableB cut bank (Nat.land w cut)
      · cases isNot
        · cases ha : availableB cut bank (Nat.land a cut)
          · exact ih bank
          · cases hb : availableB cut bank (Nat.land b cut)
            · exact ih bank
            · cases ho1 : Nat.beq (Nat.land (Nat.land a cut) (Nat.land b cut)) (Nat.land w cut)
              · cases ho2 : Nat.beq (Nat.lor (Nat.land a cut) (Nat.land b cut)) (Nat.land w cut)
                · exact ih bank
                · exact ⟨⟨Nat.land a cut, Nat.land b cut, availableB_spec.mp ha, availableB_spec.mp hb,
                    Or.inr (Nat.eq_of_beq_eq_true ho2).symm⟩, ih _⟩
              · exact ⟨⟨Nat.land a cut, Nat.land b cut, availableB_spec.mp ha, availableB_spec.mp hb,
                  Or.inl (Nat.eq_of_beq_eq_true ho1).symm⟩, ih _⟩
        · cases ha : availableB cut bank (Nat.land a cut)
          · exact ih bank
          · cases hn : Nat.beq (Nat.xor cut (Nat.land a cut)) (Nat.land w cut)
            · exact ih bank
            · exact ⟨⟨Nat.land a cut, availableB_spec.mp ha, (Nat.eq_of_beq_eq_true hn).symm⟩, ih _⟩
      · exact ih bank

def revK {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: l, acc => revK l (a :: acc)

theorem revK_eq {α : Type} : ∀ (pre post : List α), revK pre post = pre.reverse ++ post
  | [], post => by simp [revK]
  | a :: pre, post => by simp [revK, revK_eq pre (a :: post)]

def forceList {α : Type} : List α → (List α → Bool) → Bool
  | [], f => f []
  | x :: xs, f => forceList xs fun xs' => f (x :: xs')

theorem forceList_eq {α : Type} : ∀ (xs : List α) (f : List α → Bool), forceList xs f = f xs
  | [], _ => rfl
  | x :: xs, f => by unfold forceList; exact forceList_eq xs (fun xs' => f (x :: xs'))

def boundClosesCore (target cut : Word) (stock : List Word) (maxNot lower goal : Nat)
    (remaining remNot : Nat) (ws : List Word) (hist : List HistEntry) : Bool :=
  Bool.rec false
    (Bool.rec
      (Bool.rec
        (forceList (recipeStart cut stock ws) fun start =>
          match start with
          | [] => true
          | _ =>
            Bool.rec false
              (forceList (recipeClosure cut stock hist start) fun needed =>
                Bool.rec false
                  (forceList (replayRecipes cut needed (revK hist []) stock) fun replay =>
                    Bool.rec false
                      (Bool.rec false
                        (allAvail cut (replay.map Prod.fst ++ stock) ws)
                        (Nat.blt (replay.length + remaining) lower))
                      (Nat.ble (notsOf replay + remNot) maxNot))
                  (Nat.blt (needed.length + remaining) lower))
              (Nat.blt (start.length + remaining) lower))
        false (Nat.beq goal cut))
      false (Nat.beq goal 0))
    (Nat.beq (Nat.land target cut) goal)

def boundClosesW (target : Word) (fuel : Nat) (t : Bool) (ws : List Wire) (hist : List HistEntry)
    (b : Bound) : Bool :=
  let (cut, stock, maxNot, lower, goal) := b
  let remNot := Bool.rec 0 1 t
  Bool.rec false
    (forceN (Nat.sub fuel (flatCountW cut ws)) fun remaining =>
      Bool.rec false
        (forceList (ws.map Wire.w) fun ww =>
          boundClosesCore target cut stock maxNot lower goal remaining remNot ww hist)
        (Nat.blt remaining lower))
    (Nat.ble remNot maxNot)

def knownClosesW (target : Word) : List Bound → Nat → Bool → List Wire → List HistEntry → Bool
  | [], _, _, _, _ => false
  | b :: bs, fuel, t, ws, hist =>
    Bool.rec (knownClosesW target bs fuel t ws hist) true (boundClosesW target fuel t ws hist b)

def maskedFlat (cut w : Word) : Prop := w &&& cut = 0 ∨ w &&& cut = cut
def flatSet (cut : Word) (S : Finset Word) : Finset Word :=
  S.filter fun w => maskFlatB cut w = true

theorem mem_flatSet {cut w : Word} {S : Finset Word} :
    w ∈ flatSet cut S ↔ w ∈ S ∧ maskedFlat cut w := by
  rw [flatSet, Finset.mem_filter]
  simp only [maskFlatB, maskedFlat]
  constructor
  · rintro ⟨hw, hf⟩; refine ⟨hw, ?_⟩
    cases h0 : Nat.beq (Nat.land w cut) 0
    · rw [h0] at hf; exact Or.inr (Nat.eq_of_beq_eq_true hf)
    · exact Or.inl (Nat.eq_of_beq_eq_true h0)
  · rintro ⟨hw, h0 | hc⟩
    · exact ⟨hw, by change Bool.rec _ _ (Nat.beq (w &&& cut) 0) = true; rw [h0]; rfl⟩
    · exact ⟨hw, by change Bool.rec _ _ (Nat.beq (w &&& cut) 0) = true; cases Nat.beq (w &&& cut) 0; exact Nat.beq_eq.mpr hc; rfl⟩

theorem flatCountL_card (cut : Word) {ws : List Word} (hnd : ws.Nodup) :
    flatCountL cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => simp [flatCountL, flatSet]
  | cons w ws ih =>
    obtain ⟨hnw, hnd'⟩ := List.nodup_cons.mp hnd
    have hfresh : w ∉ ws.toFinset := by simpa using hnw
    unfold flatCountL; dsimp only; rw [List.toFinset_cons]
    cases hf : maskFlatB cut w
    · have hfs : flatSet cut (insert w ws.toFinset) = flatSet cut ws.toFinset := by
        ext x; simp only [flatSet, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hfx⟩
          · rw [hf] at hfx; cases hfx
          · exact ⟨hx, hfx⟩
        · rintro ⟨hx, hfx⟩; exact ⟨Or.inr hx, hfx⟩
      rw [hfs, ih hnd']
    · have hfs : flatSet cut (insert w ws.toFinset) = insert w (flatSet cut ws.toFinset) := by
        ext x; simp only [flatSet, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hfx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hfx⟩
        · rintro (rfl | ⟨hx, hfx⟩)
          · exact ⟨Or.inl rfl, hf⟩
          · exact ⟨Or.inr hx, hfx⟩
      have hnf : w ∉ flatSet cut ws.toFinset := fun hm => hfresh (Finset.mem_filter.mp hm).1
      rw [hfs, Finset.card_insert_of_notMem hnf, ih hnd']

theorem cof_not {mask cut : Word} (hsub : mask &&& cut = cut) (a : Word) :
    (mask ^^^ a) &&& cut = cut ^^^ (a &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hm := congrArg (fun n : Nat => n.testBit i) hsub
  simp only [Nat.testBit_and, Nat.testBit_xor] at hm ⊢
  cases hc : cut.testBit i <;> simp_all

theorem cof_and (cut a b : Word) : (a &&& b) &&& cut = (a &&& cut) &&& (b &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and]
  cases cut.testBit i <;> simp

theorem cof_or (cut a b : Word) : (a ||| b) &&& cut = (a &&& cut) ||| (b &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases cut.testBit i <;> simp

theorem maskedFlat_not {mask cut : Word} (hsub : mask &&& cut = cut) (a : Word) :
    maskedFlat cut (mask ^^^ a) ↔ maskedFlat cut a := by
  unfold maskedFlat; rw [cof_not hsub]
  constructor <;> rintro (h | h)
  · right; have := congrArg (fun v => cut ^^^ v) h; simpa [← Nat.xor_assoc] using this
  · left; have := congrArg (fun v => cut ^^^ v) h; simpa [← Nat.xor_assoc] using this
  · right; simp [h]
  · left; simp [h]

theorem maskedBuildS {mask goal cut : Word} (hsub : mask &&& cut = cut)
    (hprop : ¬ maskedFlat cut goal) :
    ∀ (L : List Step) (S : Finset Word) (bank : List Word),
      tightS mask goal S L → (∀ x ∈ S, usedS goal L x) →
      (∀ x ∈ S, AvailableWord cut bank (x &&& cut)) →
      ∃ vs : List (Word × Bool),
        vs.length + (flatSet cut S).card ≤ L.length ∧
        notsOf vs ≤ stepNots L ∧
        WordBuilds cut bank vs ∧
        AvailableWord cut (vs.map Prod.fst ++ bank) (goal &&& cut) := by
  intro L
  induction L with
  | nil =>
    intro S bank ht hused hsup
    have hS : S = {goal} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => hused x hx, fun h => h ▸ ht⟩
    have hf0 : (flatSet cut S).card = 0 := by
      rw [hS, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxg, hfx⟩ := mem_flatSet.mp hx
      rw [Finset.mem_singleton.mp hxg] at hfx
      exact hprop hfx
    exact ⟨[], by omega, by simp [notsOf], trivial, by simpa using hsup goal ht⟩
  | cons g L ih =>
    intro S bank ⟨hok, hfr, hu, ht⟩ hused hsup
    obtain ⟨htL, _⟩ := tightS_live L (insert g.out S) ht
    set S' := liveSet goal (insert g.out S) L
    have hused' : ∀ x ∈ S', usedS goal L x := fun x hx => (mem_liveSet.mp hx).2
    have hg_in_S' : g.out ∈ S' := mem_liveSet.mpr ⟨Finset.mem_insert_self _ _, hu⟩
    have hS_in : ∀ x ∈ S, x ∈ S' ∨ g.uses x := by
      intro x hx
      rcases hused x hx with hgu | huL
      · exact Or.inr hgu
      · exact Or.inl (mem_liveSet.mpr ⟨Finset.mem_insert_of_mem hx, huL⟩)
    cases g with
    | un a z =>
      have ha : a ∈ S := hok.1
      have hz : z = mask ^^^ a := hok.2.1
      have hfs_sub : flatSet cut S ⊆ insert a ((flatSet cut S').erase z) := by
        intro x hx
        obtain ⟨hxS, hfx⟩ := mem_flatSet.mp hx
        rcases hS_in x hxS with hx' | hgu
        · have hxz : x ≠ z := fun e => hfr (e ▸ hxS)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxz, mem_flatSet.mpr ⟨hx', hfx⟩⟩)
        · rw [show x = a from hgu]; exact Finset.mem_insert_self _ _
      by_cases hfa : maskedFlat cut a
      · have hfz : maskedFlat cut z := hz ▸ (maskedFlat_not hsub a).mpr hfa
        have hz_fs : z ∈ flatSet cut S' := mem_flatSet.mpr ⟨hg_in_S', hfz⟩
        have hsup' : ∀ x ∈ S', AvailableWord cut bank (x &&& cut) := by
          intro x hx
          rcases Finset.mem_insert.mp (mem_liveSet.mp hx).1 with rfl | hxS
          · rcases hfz with h0 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl hm)
          · exact hsup x hxS
        obtain ⟨vs, hlen, hnots, hb, hav⟩ := ih S' bank htL hused' hsup'
        have c1 := Finset.card_le_card hfs_sub
        have c2 := Finset.card_insert_le a ((flatSet cut S').erase z)
        have c3 : ((flatSet cut S').erase z).card + 1 = (flatSet cut S').card :=
          Finset.card_erase_add_one hz_fs
        refine ⟨vs, by simp only [List.length_cons]; omega, by simp only [stepNots, Step.isNot]; omega, hb, hav⟩
      · have hfs_sub2 : flatSet cut S ⊆ flatSet cut S' := by
          intro x hx
          obtain ⟨hxS, hfx⟩ := mem_flatSet.mp hx
          rcases hS_in x hxS with hx' | hgu
          · exact mem_flatSet.mpr ⟨hx', hfx⟩
          · exact absurd (hgu ▸ hfx) hfa
        have hsup' : ∀ x ∈ S', AvailableWord cut ((z &&& cut) :: bank) (x &&& cut) := by
          intro x hx
          rcases Finset.mem_insert.mp (mem_liveSet.mp hx).1 with rfl | hxS
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact availableWeaken (fun y hy => Or.inr (Or.inr (List.mem_cons_of_mem _ hy))) (hsup x hxS)
        obtain ⟨vs, hlen, hnots, hb, hav⟩ := ih S' ((z &&& cut) :: bank) htL hused' hsup'
        have hg_word : GateWord cut bank true (z &&& cut) :=
          ⟨a &&& cut, hsup a ha, by rw [hz, cof_not hsub]⟩
        have c1 := Finset.card_le_card hfs_sub2
        refine ⟨(z &&& cut, true) :: vs, by simp only [List.length_cons]; omega,
          by change (1 + notsOf vs) ≤ 1 + stepNots L; omega, ⟨hg_word, hb⟩, ?_⟩
        exact availableWeaken (fun y hy => Or.inr (Or.inr (by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hy ⊢
          tauto))) hav
    | bi a b z =>
      have ha : a ∈ S := hok.1
      have hbS : b ∈ S := hok.2.1
      have hzab : z = a &&& b ∨ z = a ||| b := hok.2.2.2.1
      by_cases hfab : maskedFlat cut a ∨ maskedFlat cut b
      · have hz_avail : AvailableWord cut bank (z &&& cut) := by
          have top_and (x : Word) : cut &&& (x &&& cut) = x &&& cut := by
            rw [Nat.land_comm x cut, ← Nat.land_assoc]; simp
          have top_or (x : Word) : cut ||| (x &&& cut) = cut := by
            apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_or, Nat.testBit_and]
            cases x.testBit i <;> cases cut.testBit i <;> rfl
          have r_and (x : Word) : (x &&& cut) &&& cut = x &&& cut := by rw [Nat.land_assoc]; simp
          have r_or (x : Word) : (x &&& cut) ||| cut = cut := by rw [Nat.lor_comm, top_or]
          rcases hzab with rfl | rfl
          · rw [cof_and]
            rcases hfab with (h0 | hm) | (h0 | hm)
            · rw [h0]; exact Or.inl (by simp)
            · rw [hm, top_and]; exact hsup b hbS
            · rw [h0]; exact Or.inl (by simp)
            · rw [hm, r_and]; exact hsup a ha
          · rw [cof_or]
            rcases hfab with (h0 | hm) | (h0 | hm)
            · rw [h0]; simpa using hsup b hbS
            · rw [hm, top_or]; exact Or.inr (Or.inl rfl)
            · rw [h0]; simpa using hsup a ha
            · rw [hm, r_or]; exact Or.inr (Or.inl rfl)
        have hsup' : ∀ x ∈ S', AvailableWord cut bank (x &&& cut) := by
          intro x hx
          rcases Finset.mem_insert.mp (mem_liveSet.mp hx).1 with rfl | hxS
          · exact hz_avail
          · exact hsup x hxS
        obtain ⟨vs, hlen, hnots, hb, hav⟩ := ih S' bank htL hused' hsup'
        have hcard_fs : (flatSet cut S).card ≤ (flatSet cut S').card + 1 := by
          by_cases hfa : maskedFlat cut a <;> by_cases hfb : maskedFlat cut b
          · have hfz : maskedFlat cut z := by
              unfold maskedFlat at hfa hfb ⊢
              rcases hzab with rfl | rfl
              · rw [cof_and]; rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
              · rw [cof_or]; rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
            have hz_fs : z ∈ flatSet cut S' := mem_flatSet.mpr ⟨hg_in_S', hfz⟩
            have hsub2 : flatSet cut S ⊆ insert a (insert b ((flatSet cut S').erase z)) := by
              intro x hx
              obtain ⟨hxS, hfx⟩ := mem_flatSet.mp hx
              rcases hS_in x hxS with hx' | (rfl | rfl)
              · have hxz : x ≠ z := fun e => hfr (e ▸ hxS)
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hxz, mem_flatSet.mpr ⟨hx', hfx⟩⟩))
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have c1 := Finset.card_le_card hsub2
            have c2 := Finset.card_insert_le a (insert b ((flatSet cut S').erase z))
            have c3 := Finset.card_insert_le b ((flatSet cut S').erase z)
            have c4 : ((flatSet cut S').erase z).card + 1 = (flatSet cut S').card :=
              Finset.card_erase_add_one hz_fs
            omega
          · have hsub2 : flatSet cut S ⊆ insert a (flatSet cut S') := by
              intro x hx
              obtain ⟨hxS, hfx⟩ := mem_flatSet.mp hx
              rcases hS_in x hxS with hx' | (rfl | rfl)
              · exact Finset.mem_insert_of_mem (mem_flatSet.mpr ⟨hx', hfx⟩)
              · exact Finset.mem_insert_self _ _
              · exact absurd hfx hfb
            have c1 := Finset.card_le_card hsub2
            have c2 := Finset.card_insert_le a (flatSet cut S')
            omega
          · have hsub2 : flatSet cut S ⊆ insert b (flatSet cut S') := by
              intro x hx
              obtain ⟨hxS, hfx⟩ := mem_flatSet.mp hx
              rcases hS_in x hxS with hx' | (rfl | rfl)
              · exact Finset.mem_insert_of_mem (mem_flatSet.mpr ⟨hx', hfx⟩)
              · exact absurd hfx hfa
              · exact Finset.mem_insert_self _ _
            have c1 := Finset.card_le_card hsub2
            have c2 := Finset.card_insert_le b (flatSet cut S')
            omega
          · exact absurd hfab (by tauto)
        exact ⟨vs, by simp only [List.length_cons]; omega, by simp only [stepNots, Step.isNot]; omega, hb, hav⟩
      · have hfa : ¬ maskedFlat cut a := fun h => hfab (Or.inl h)
        have hfb : ¬ maskedFlat cut b := fun h => hfab (Or.inr h)
        have hfs_sub : flatSet cut S ⊆ flatSet cut S' := by
          intro x hx
          obtain ⟨hxS, hfx⟩ := mem_flatSet.mp hx
          rcases hS_in x hxS with hx' | (rfl | rfl)
          · exact mem_flatSet.mpr ⟨hx', hfx⟩
          · exact absurd hfx hfa
          · exact absurd hfx hfb
        have hsup' : ∀ x ∈ S', AvailableWord cut ((z &&& cut) :: bank) (x &&& cut) := by
          intro x hx
          rcases Finset.mem_insert.mp (mem_liveSet.mp hx).1 with rfl | hxS
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact availableWeaken (fun y hy => Or.inr (Or.inr (List.mem_cons_of_mem _ hy))) (hsup x hxS)
        obtain ⟨vs, hlen, hnots, hb, hav⟩ := ih S' ((z &&& cut) :: bank) htL hused' hsup'
        have hg_word : GateWord cut bank false (z &&& cut) := by
          refine ⟨a &&& cut, b &&& cut, hsup a ha, hsup b hbS, ?_⟩
          rcases hzab with rfl | rfl
          · exact Or.inl (cof_and cut a b)
          · exact Or.inr (cof_or cut a b)
        have c1 := Finset.card_le_card hfs_sub
        refine ⟨(z &&& cut, false) :: vs, by simp only [List.length_cons]; omega,
          by change (0 + notsOf vs) ≤ 0 + stepNots L; omega, ⟨hg_word, hb⟩, ?_⟩
        exact availableWeaken (fun y hy => Or.inr (Or.inr (by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hy ⊢
          tauto))) hav

theorem boundClosesW_sound {mask goal : Word} {b : Bound}
    (hb : Lower b.1 b.2.1 b.2.2.2.2 b.2.2.1 b.2.2.2.1)
    (hsub : mask &&& b.1 = b.1)
    {fuel : Nat} {t : Bool} {ws : List Wire} {hist : List HistEntry}
    (hnd : (ws.map Wire.w).Nodup) {L : List Step}
    (hlen : L.length ≤ fuel) (hnots : stepNots L = if t then 1 else 0)
    (ht : tightS mask goal (ws.map Wire.w).toFinset L) (hused : ∀ x ∈ (ws.map Wire.w).toFinset, usedS goal L x) :
    boundClosesW goal fuel t ws hist b = false := by
  obtain ⟨cut, stock, maxNot, lower, bgoal⟩ := b
  dsimp only at hb hsub
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundClosesW at hc
  dsimp only at hc
  cases hrmB : Nat.ble (Bool.rec 0 1 t) maxNot
  · rw [hrmB] at hc; cases hc
  · rw [hrmB] at hc; dsimp only at hc; rw [forceN_eq, flatCountW_eq] at hc
    cases hremB : Nat.blt (Nat.sub fuel (flatCountL cut (ws.map Wire.w))) lower
    · rw [hremB] at hc; cases hc
    · rw [hremB] at hc; dsimp only at hc; rw [forceList_eq] at hc
      unfold boundClosesCore at hc
      cases hbgB : Nat.beq (Nat.land goal cut) bgoal
      · rw [hbgB] at hc; cases hc
      · rw [hbgB] at hc; dsimp only at hc
        cases hgzB : Nat.beq bgoal 0
        · rw [hgzB] at hc; dsimp only at hc
          cases hgcB : Nat.beq bgoal cut
          · rw [hgcB] at hc; dsimp only at hc; rw [forceList_eq] at hc
            have hbg' : goal &&& cut = bgoal := Nat.eq_of_beq_eq_true hbgB
            have hgz' : bgoal ≠ 0 := fun e => by subst e; simp at hgzB
            have hgc' : bgoal ≠ cut := fun e => by subst e; simp at hgcB
            have hpn : ¬ maskedFlat cut goal := by
              unfold maskedFlat; rw [hbg']; exact fun h => h.elim hgz' hgc'
            have hrm : (if t then 1 else 0) ≤ maxNot := by
              have h := Nat.ble_eq.mp hrmB; cases t <;> simp [h]
            have hrem : fuel - flatCountL cut (ws.map Wire.w) < lower := Nat.blt_eq.mp hremB
            cases hst : recipeStart cut stock (ws.map Wire.w) with
            | nil =>
              have hws := recipeStartLoop_nil_avail (ws.map Wire.w) hst
              have hsup : ∀ x ∈ (ws.map Wire.w).toFinset, AvailableWord cut stock (x &&& cut) := by
                intro x hx; exact hws x (List.mem_toFinset.mp hx)
              obtain ⟨vs, hvs_len, hvs_nots, hvs_b, hvs_av⟩ := maskedBuildS hsub hpn L (ws.map Wire.w).toFinset stock ht hused hsup
              rw [← flatCountL_card cut hnd] at hvs_len
              rw [hbg'] at hvs_av
              have hmin := hb vs hvs_b (by omega) hvs_av
              omega
            | cons s0 ss =>
              rw [hst] at hc; dsimp only at hc
              cases hsB : Nat.blt ((s0 :: ss).length + Nat.sub fuel (flatCountL cut (ws.map Wire.w))) lower
              · rw [hsB] at hc; cases hc
              · rw [hsB] at hc; dsimp only at hc; rw [forceList_eq] at hc
                cases hnB : Nat.blt ((recipeClosure cut stock hist (s0 :: ss)).length + Nat.sub fuel (flatCountL cut (ws.map Wire.w))) lower
                · rw [hnB] at hc; cases hc
                · rw [hnB] at hc; dsimp only at hc; rw [forceList_eq] at hc
                  set replay := replayRecipes cut (recipeClosure cut stock hist (s0 :: ss)) (revK hist []) stock
                  cases hrnB : Nat.ble (notsOf replay + Bool.rec 0 1 t) maxNot
                  · rw [hrnB] at hc; cases hc
                  · rw [hrnB] at hc; dsimp only at hc
                    cases hrlB : Nat.blt (replay.length + Nat.sub fuel (flatCountL cut (ws.map Wire.w))) lower
                    · rw [hrlB] at hc; cases hc
                    · rw [hrlB] at hc; dsimp only at hc
                      have hrn : notsOf replay + (if t then 1 else 0) ≤ maxNot := by
                        have h := Nat.ble_eq.mp hrnB; cases t <;> simpa using h
                      have hrl : replay.length + (fuel - flatCountL cut (ws.map Wire.w)) < lower := Nat.blt_eq.mp hrlB
                      have hws := (allAvail_spec (ws.map Wire.w)).mp hc
                      have hsup : ∀ x ∈ (ws.map Wire.w).toFinset, AvailableWord cut (replay.map Prod.fst ++ stock) (x &&& cut) := by
                        intro x hx; exact hws x (List.mem_toFinset.mp hx)
                      obtain ⟨vs, hvs_len, hvs_nots, hvs_b, hvs_av⟩ := maskedBuildS hsub hpn L (ws.map Wire.w).toFinset _ ht hused hsup
                      rw [← flatCountL_card cut hnd] at hvs_len
                      have hrb := replayRecipes_builds cut (recipeClosure cut stock hist (s0 :: ss)) (revK hist []) stock
                      have hboth := buildsAppend hrb hvs_b
                      have hbnots : notsOf (replay ++ vs) ≤ maxNot := by
                        rw [notsOf_append]; omega
                      have hhit : AvailableWord cut ((replay ++ vs).map Prod.fst ++ stock) bgoal := by
                        rw [← hbg']
                        exact availableWeaken (fun v hv => Or.inr (Or.inr (by
                          simpa [List.map_append, List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) hvs_av
                      have hmin := hb (replay ++ vs) hboth hbnots hhit
                      simp only [List.length_append] at hmin
                      omega
          · rw [hgcB] at hc; cases hc
        · rw [hgzB] at hc; cases hc

theorem knownClosesW_sound {mask goal : Word} {bounds : List Bound}
    (hK : Known bounds) (hSub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    {fuel : Nat} {t : Bool} {ws : List Wire} {hist : List HistEntry}
    (hnd : (ws.map Wire.w).Nodup) {L : List Step}
    (hlen : L.length ≤ fuel) (hnots : stepNots L = if t then 1 else 0)
    (ht : tightS mask goal (ws.map Wire.w).toFinset L) (hused : ∀ x ∈ (ws.map Wire.w).toFinset, usedS goal L x) :
    knownClosesW goal bounds fuel t ws hist = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    unfold knownClosesW
    have hb := boundClosesW_sound (hist := hist) (hK b List.mem_cons_self) (hSub b List.mem_cons_self) hnd hlen hnots ht hused
    rw [hb]
    exact ih (fun b' h => hK b' (List.mem_cons_of_mem _ h)) (fun b' h => hSub b' (List.mem_cons_of_mem _ h))


def chk2p (T a b c : Nat) : Bool :=
  let u := Nat.land a b
  let v := Nat.lor a b
  Nat.beq u T || Nat.beq v T || Nat.beq (Nat.land u c) T ||
  Nat.beq (Nat.lor u c) T || Nat.beq (Nat.land v c) T || Nat.beq (Nat.lor v c) T

def srch2 (m T : Nat) : Bool → List Wire → Bool
  | false, [a, b, c] => chk2p T a.w b.w c.w || chk2p T a.w c.w b.w || chk2p T b.w c.w a.w
  | false, [a, b] => Nat.beq (Nat.land a.w b.w) T || Nat.beq (Nat.lor a.w b.w) T
  | false, [a] => Nat.beq a.w T
  | true, [a, b] =>
    let na := Nat.xor m a.w
    let nb := Nat.xor m b.w
    Nat.beq (Nat.land na b.w) T || Nat.beq (Nat.lor na b.w) T ||
    Nat.beq (Nat.land a.w nb) T || Nat.beq (Nat.lor a.w nb) T ||
    Nat.beq (Nat.xor m (Nat.land a.w b.w)) T || Nat.beq (Nat.xor m (Nat.lor a.w b.w)) T
  | true, [a] => Nat.beq (Nat.xor m a.w) T
  | _, _ => false

theorem land_absorb_or (a b : Nat) : a &&& (a ||| b) = a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem lor_absorb_and (a b : Nat) : a ||| (a &&& b) = a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem srch2_sound {mask goal : Word} {t : Bool} {ws : List Wire} {L : List Step}
    (hmask : ∀ x ∈ ws, Masked mask x.w)
    (hnd : (ws.map Wire.w).Nodup)
    (hlen : L.length ≤ 2) (hnots : stepNots L = if t then 1 else 0)
    (ht : tightS mask goal (ws.map Wire.w).toFinset L)
    (hused : ∀ x ∈ (ws.map Wire.w).toFinset, usedS goal L x) :
    srch2 mask goal t ws = true := by
  have hlive := (tightS_live L (ws.map Wire.w).toFinset ht).2
  have hlive_eq : (ws.map Wire.w).toFinset = liveSet goal (ws.map Wire.w).toFinset L := by
    ext x; rw [mem_liveSet]; exact ⟨fun h => ⟨h, hused x h⟩, And.left⟩
  rw [← hlive_eq, List.toFinset_card_of_nodup hnd, List.length_map] at hlive
  cases t
  ·
    simp only [Bool.false_eq_true, ↓reduceIte] at hnots hlive
    cases L with
    | nil =>
      have h1 : ws.length ≤ 1 := by simp at hlive; omega
      match ws, ht, h1 with
      | [a], ht, _ =>
        have hmem : goal = a.w := by simpa [tightS] using ht
        simp [srch2, hmem]
      | [], ht, _ => simp [tightS] at ht
    | cons g1 L1 =>
      cases g1 with
      | un _ _ => simp [stepNots, Step.isNot] at hnots
      | bi x y z1 =>
        obtain ⟨⟨hx, hy, hxy, hz1, _, _⟩, hfr1, hu1, ht1⟩ := ht
        cases L1 with
        | nil =>
          have hgz1 : z1 = goal := hu1
          subst hgz1
          have hlen2 : ws.length ≤ 2 := by simp at hlive; omega
          have hxy_ne : x ≠ y := hxy
          match ws, hnd, hx, hy, hlen2 with
          | [a, b], hnd, hx, hy, _ =>
            simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
              Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact absurd rfl hxy_ne
            · rcases hz1 with rfl | rfl <;> simp [srch2]
            · rcases hz1 with rfl | rfl
              · simp [srch2, Nat.land_comm]
              · simp [srch2, Nat.lor_comm]
            · exact absurd rfl hxy_ne
          | [a], _, hx, hy, _ =>
            simp at hx hy; rw [hx, hy] at hxy_ne; exact absurd rfl hxy_ne
          | [], _, hx, _, _ => simp at hx
        | cons g2 L2 =>
          cases L2 with
          | cons _ _ => simp at hlen
          | nil =>
            cases g2 with
            | un _ _ => simp [stepNots, Step.isNot] at hnots
            | bi u v z2 =>
              obtain ⟨⟨hu2, hv2, huv, hz2, h0, hm⟩, hfr2, hu_end, _⟩ := ht1
              have hgz2 : z2 = goal := hu_end
              subst hgz2
              have hu1' : z1 = u ∨ z1 = v := by
                rcases hu1 with h | h
                · exact h
                · exact absurd (h ▸ Finset.mem_insert_self _ _) hfr2
              match ws, hnd, hx, hy, hlive with
              | [], _, hx, _, _ => simp at hx
              | [a], _, hx, hy, _ =>
                simp at hx hy; rw [hx, hy] at hxy; exact absurd rfl hxy
              | [a, b], hnd, hx, hy, _ =>
                exfalso
                simp only [Step.out, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                  Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy hu2 hv2 hfr1 hfr2
                have hz1_ab : z1 = a.w &&& b.w ∨ z1 = a.w ||| b.w := by
                  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                  · exact absurd rfl hxy
                  · exact hz1
                  · rcases hz1 with rfl | rfl
                    · exact Or.inl (Nat.land_comm _ _)
                    · exact Or.inr (Nat.lor_comm _ _)
                  · exact absurd rfl hxy
                have check_abs (w : Word) (hw : w = a.w ∨ w = b.w) (hzw : z2 = z1 &&& w ∨ z2 = z1 ||| w) : False := by
                  rcases hz1_ab with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases hzw with rfl | rfl
                  · exact hfr2 (Or.inl (by rw [Nat.land_assoc, Nat.land_comm b.w a.w, ← Nat.land_assoc]; simp))
                  · exact hfr2 (Or.inr (Or.inl (by rw [Nat.lor_comm, lor_absorb_and])))
                  · exact hfr2 (Or.inl (by rw [Nat.land_assoc]; simp))
                  · exact hfr2 (Or.inr (Or.inr (by rw [Nat.lor_comm, Nat.land_comm, lor_absorb_and])))
                  · exact hfr2 (Or.inr (Or.inl (by rw [Nat.land_comm, land_absorb_or])))
                  · exact hfr2 (Or.inl (by rw [Nat.lor_assoc, Nat.lor_comm b.w a.w, ← Nat.lor_assoc]; simp))
                  · exact hfr2 (Or.inr (Or.inr (by rw [Nat.land_comm, Nat.lor_comm, land_absorb_or])))
                  · exact hfr2 (Or.inl (by rw [Nat.lor_assoc]; simp))
                rcases hu1' with rfl | rfl
                · rcases hv2 with rfl | hvb
                  · exact absurd rfl huv
                  · exact check_abs v hvb hz2
                · rcases hu2 with rfl | hua
                  · exact absurd rfl huv
                  · exact check_abs u hua (by rcases hz2 with rfl | rfl; exact Or.inl (Nat.land_comm _ _); exact Or.inr (Nat.lor_comm _ _))
              | [a, b, c], hnd, hx, hy, _ =>
                simp only [srch2, Bool.or_eq_true]
                have hchk : ∀ p q r : Word,
                    (z1 = p &&& q ∨ z1 = p ||| q) →
                    (z2 = z1 &&& r ∨ z2 = z1 ||| r) → chk2p z2 p q r = true := by
                  intro p q r h1 h2
                  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [chk2p]
                have hchk_s : ∀ p q r : Word,
                    (z1 = p &&& q ∨ z1 = p ||| q) →
                    (z2 = r &&& z1 ∨ z2 = r ||| z1) → chk2p z2 p q r = true := by
                  intro p q r h1 h2
                  apply hchk p q r h1
                  rcases h2 with rfl | rfl
                  · exact Or.inl (Nat.land_comm _ _)
                  · exact Or.inr (Nat.lor_comm _ _)
                have hne_z2 : ∀ w ∈ ([a.w, b.w, c.w] : List Word), w ≠ z2 := fun w hw e =>
                  hfr2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simpa [Step.out, e] using hw)))
                have hne_z1 : ∀ w ∈ ([a.w, b.w, c.w] : List Word), w ≠ z1 := fun w hw e =>
                  hfr1 (List.mem_toFinset.mpr (by simpa [Step.out, e] using hw))
                simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                  Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy hu2 hv2
                have h3rd : ∀ (p q r : Wire), p.w ≠ q.w → p.w ≠ r.w → q.w ≠ r.w →
                    (x = p.w ∧ y = q.w ∨ x = q.w ∧ y = p.w) →
                    usedS z2 [.bi x y z1, .bi u v z2] r.w → r.w ≠ z2 → r.w ≠ z1 →
                    chk2p z2 p.w q.w r.w = true := by
                  intro p q r hpq hpr hqr hpair hru hrz2 hrz1
                  have hz1_pq : z1 = p.w &&& q.w ∨ z1 = p.w ||| q.w := by
                    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hz1
                    · rcases hz1 with rfl | rfl
                      · exact Or.inl (Nat.land_comm _ _)
                      · exact Or.inr (Nat.lor_comm _ _)
                  have hr_uv : r.w = u ∨ r.w = v := by
                    simp only [usedS, Step.uses] at hru
                    rcases hru with (h1 | h1) | (h2 | h2) | h3
                    · rcases hpair with ⟨e1, _⟩ | ⟨e1, _⟩ <;> [exact absurd (h1.trans e1) hpr.symm; exact absurd (h1.trans e1) hqr.symm]
                    · rcases hpair with ⟨_, e2⟩ | ⟨_, e2⟩ <;> [exact absurd (h1.trans e2) hqr.symm; exact absurd (h1.trans e2) hpr.symm]
                    · exact Or.inl h2
                    · exact Or.inr h2
                    · exact absurd h3 hrz2
                  rcases hu1' with rfl | rfl
                  · rcases hr_uv with hru' | hrv'
                    · exact absurd hru' hrz1
                    · rw [← hrv'] at hz2; exact hchk p.w q.w r.w hz1_pq hz2
                  · rcases hr_uv with hru' | hrv'
                    · rw [← hru'] at hz2; exact hchk_s p.w q.w r.w hz1_pq hz2
                    · exact absurd hrv' hrz1
                simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
                obtain ⟨⟨hab, hac⟩, hbc, _⟩ := hnd
                have hab' : a.w ≠ b.w := hab
                have hac' : a.w ≠ c.w := hac
                have hbc' : b.w ≠ c.w := hbc
                rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                · exact absurd rfl hxy
                · exact Or.inl (Or.inl (h3rd a b c hab' hac' hbc' (Or.inl ⟨rfl, rfl⟩) (hused c.w (by simp)) (hne_z2 c.w (by simp)) (hne_z1 c.w (by simp))))
                · exact Or.inl (Or.inr (h3rd a c b hac' hab' hbc'.symm (Or.inl ⟨rfl, rfl⟩) (hused b.w (by simp)) (hne_z2 b.w (by simp)) (hne_z1 b.w (by simp))))
                · exact Or.inl (Or.inl (h3rd a b c hab' hac' hbc' (Or.inr ⟨rfl, rfl⟩) (hused c.w (by simp)) (hne_z2 c.w (by simp)) (hne_z1 c.w (by simp))))
                · exact absurd rfl hxy
                · exact Or.inr (h3rd b c a hbc' hab'.symm hac'.symm (Or.inl ⟨rfl, rfl⟩) (hused a.w (by simp)) (hne_z2 a.w (by simp)) (hne_z1 a.w (by simp)))
                · exact Or.inl (Or.inr (h3rd a c b hac' hab' hbc'.symm (Or.inr ⟨rfl, rfl⟩) (hused b.w (by simp)) (hne_z2 b.w (by simp)) (hne_z1 b.w (by simp))))
                · exact Or.inr (h3rd b c a hbc' hab'.symm hac'.symm (Or.inr ⟨rfl, rfl⟩) (hused a.w (by simp)) (hne_z2 a.w (by simp)) (hne_z1 a.w (by simp)))
                · exact absurd rfl hxy
  · simp only [↓reduceIte] at hnots hlive
    cases L with
    | nil => simp [stepNots] at hnots
    | cons g1 L1 =>
      cases L1 with
      | nil =>
        cases g1 with
        | bi _ _ _ => simp [stepNots, Step.isNot] at hnots
        | un x z1 =>
          obtain ⟨⟨hx, hz1, _, _⟩, hfr1, hu1, _⟩ := ht
          have hgz1 : z1 = goal := hu1; subst hgz1
          have h1 : ws.length ≤ 1 := by simp at hlive; omega
          match ws, hx, h1 with
          | [a], hx, _ =>
            have hxa : x = a.w := by simpa using hx
            rw [hxa] at hz1; simp [srch2, hz1]
          | [], hx, _ => simp at hx
      | cons g2 L2 =>
        cases L2 with
        | cons _ _ => simp at hlen
        | nil =>
          have h2 : ws.length ≤ 2 := by omega
          cases g1 with
          | un x z1 =>
            cases g2 with
            | un _ _ => simp [stepNots, Step.isNot] at hnots
            | bi u v z2 =>
              obtain ⟨⟨hx, hz1, _, _⟩, hfr1, hu1, ⟨hu2, hv2, huv, hz2, h0, hm⟩, hfr2, hu_end, _⟩ := ht
              have hgz2 : z2 = goal := hu_end; subst hgz2
              have hu1' : z1 = u ∨ z1 = v := by
                rcases hu1 with h | h
                · exact h
                · exact absurd (h ▸ Finset.mem_insert_self _ _) hfr2
              match ws, hnd, hx, h2 with
              | [], _, hx, _ => simp at hx
              | [a], _, hx, _ =>
                exfalso
                have hxa : x = a.w := by simpa using hx
                rw [hxa] at hz1
                have hma : Masked mask a.w := hmask a List.mem_cons_self
                simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                  Finset.mem_insert, Finset.notMem_empty, or_false] at hu2 hv2
                have h_zero : (mask ^^^ a.w) &&& a.w = 0 := by
                  apply Nat.eq_of_testBit_eq; intro i
                  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
                  have ea := congrArg (fun n : Nat => n.testBit i) hma
                  simp only [Nat.testBit_and] at ea
                  cases hmi : mask.testBit i <;> cases hai : a.w.testBit i <;> (rw [hmi, hai] at ea; simp at ea ⊢)
                have h_mask : (mask ^^^ a.w) ||| a.w = mask := by
                  apply Nat.eq_of_testBit_eq; intro i
                  simp only [Nat.testBit_or, Nat.testBit_xor]
                  have ea := congrArg (fun n : Nat => n.testBit i) hma
                  simp only [Nat.testBit_and] at ea
                  cases hmi : mask.testBit i <;> cases hai : a.w.testBit i <;> (rw [hmi, hai] at ea; simp at ea ⊢)
                rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
                · exact absurd rfl huv
                · rw [hz1] at hz2; rcases hz2 with rfl | rfl
                  · exact h0 h_zero
                  · exact hm h_mask
                · rw [hz1] at hz2; rcases hz2 with rfl | rfl
                  · exact h0 (by rw [Nat.land_comm]; exact h_zero)
                  · exact hm (by rw [Nat.lor_comm]; exact h_mask)
                · exact absurd rfl huv
              | [a, b], hnd, hx, _ =>
                have hne_z2 : a.w ≠ z2 ∧ b.w ≠ z2 :=
                  ⟨fun e => hfr2 (Finset.mem_insert_of_mem (by simp [Step.out, e])),
                   fun e => hfr2 (Finset.mem_insert_of_mem (by simp [Step.out, e]))⟩
                have hne_z1 : a.w ≠ z1 ∧ b.w ≠ z1 :=
                  ⟨fun e => hfr1 (by simp [Step.out, e]), fun e => hfr1 (by simp [Step.out, e])⟩
                simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                  Finset.mem_insert, Finset.notMem_empty, or_false,
                  List.nodup_cons, List.mem_cons, List.not_mem_nil] at hx hu2 hv2 hnd
                rcases hx with rfl | rfl
                · have hbu : b.w = u ∨ b.w = v := by
                    have hbu' := hused b.w (by simp)
                    simp only [usedS, Step.uses] at hbu'
                    rcases hbu' with e | (e | e) | e
                    · exact absurd e.symm hnd.1
                    · exact Or.inl e
                    · exact Or.inr e
                    · exact absurd e hne_z2.2
                  rcases hu1' with rfl | rfl
                  · rcases hbu with h1 | h1
                    · exact absurd h1 hne_z1.2
                    · rw [← h1, hz1] at hz2
                      rcases hz2 with rfl | rfl <;> simp [srch2]
                  · rcases hbu with h1 | h1
                    · rw [← h1, hz1] at hz2
                      rcases hz2 with rfl | rfl
                      · simp [srch2, Nat.land_comm]
                      · simp [srch2, Nat.lor_comm]
                    · exact absurd h1 hne_z1.2
                · have hau : a.w = u ∨ a.w = v := by
                    have hau' := hused a.w (by simp)
                    simp only [usedS, Step.uses] at hau'
                    rcases hau' with e | (e | e) | e
                    · exact absurd e hnd.1
                    · exact Or.inl e
                    · exact Or.inr e
                    · exact absurd e hne_z2.1
                  rcases hu1' with rfl | rfl
                  · rcases hau with h1 | h1
                    · exact absurd h1 hne_z1.1
                    · rw [← h1, hz1] at hz2
                      rcases hz2 with rfl | rfl
                      · simp [srch2, Nat.land_comm]
                      · simp [srch2, Nat.lor_comm]
                  · rcases hau with h1 | h1
                    · rw [← h1, hz1] at hz2
                      rcases hz2 with rfl | rfl <;> simp [srch2]
                    · exact absurd h1 hne_z1.1
          | bi x y z1 =>
            cases g2 with
            | bi _ _ _ => simp [stepNots, Step.isNot] at hnots
            | un u z2 =>
              obtain ⟨⟨hx, hy, hxy, hz1, _, _⟩, hfr1, hu1, ⟨hu2, hz2, _, _⟩, hfr2, hu_end, _⟩ := ht
              have hgz2 : z2 = goal := hu_end; subst hgz2
              have hu1' : z1 = u := by
                rcases hu1 with h | h
                · exact h
                · exact absurd (h ▸ Finset.mem_insert_self _ _) hfr2
              subst hu1'
              match ws, hnd, hx, hy, h2 with
              | [], _, hx, _, _ => simp at hx
              | [a], _, hx, hy, _ => simp at hx hy; rw [hx, hy] at hxy; exact absurd rfl hxy
              | [a, b], _, hx, hy, _ =>
                simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
                  Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact absurd rfl hxy
                · rcases hz1 with rfl | rfl <;> simp [srch2, hz2]
                · rcases hz1 with rfl | rfl
                  · simp [srch2, hz2, Nat.land_comm]
                  · simp [srch2, hz2, Nat.lor_comm]
                · exact absurd rfl hxy


def memW (x : Nat) : List Wire → Bool
  | [] => false
  | y :: ys => Bool.rec (memW x ys) true (Nat.beq x y.w)

def isProperW (mask z : Nat) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq z mask)) false (Nat.beq z 0)

def unionP : List Wire → Nat
  | [] => 0
  | w :: ws => Nat.lor w.pR (unionP ws)

def unionN : List Wire → Nat
  | [] => 0
  | w :: ws => Nat.lor w.nR (unionN ws)

def kwOK (G : Grid) (t : Bool) (ws : List Wire) : Bool :=
  Bool.rec (kw0OK G.fullG ws) (kw1OK G.fullG ws) t

theorem memW_eq (x : Nat) : ∀ ws : List Wire, memW x ws = true ↔ x ∈ ws.map Wire.w
  | [] => by simp [memW]
  | y :: ys => by
    unfold memW
    cases h : Nat.beq x y.w
    · have hne : x ≠ y.w := fun e => by subst e; simp at h
      simp [hne, memW_eq x ys]
    · have he : x = y.w := Nat.eq_of_beq_eq_true h
      simp [he]

theorem memW_false_of_not_mem {x : Nat} {ws : List Wire} (h : x ∉ ws.map Wire.w) :
    memW x ws = false := by
  cases hm : memW x ws
  · rfl
  · exact absurd ((memW_eq x ws).mp hm) h

theorem isProperW_of {mask z : Nat} (h0 : z ≠ 0) (hm : z ≠ mask) : isProperW mask z = true := by
  unfold isProperW
  have b0 : Nat.beq z 0 = false := by cases h : Nat.beq z 0; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h0
  have bm : Nat.beq z mask = false := by cases h : Nat.beq z mask; rfl; exact absurd (Nat.eq_of_beq_eq_true h) hm
  rw [b0, bm]

theorem unionPN_eq : ∀ ws : List Wire, unionPN ws = (unionP ws, unionN ws)
  | [] => rfl
  | w :: ws => by simp [unionPN, unionP, unionN, unionPN_eq ws]

theorem unionP_append : ∀ l1 l2 : List Wire, unionP (l1 ++ l2) = Nat.lor (unionP l1) (unionP l2)
  | [], l2 => by simp [unionP]
  | a :: l1, l2 => by
    simp only [List.cons_append, unionP, unionP_append l1 l2]
    exact (Nat.lor_assoc _ _ _).symm

theorem unionN_append : ∀ l1 l2 : List Wire, unionN (l1 ++ l2) = Nat.lor (unionN l1) (unionN l2)
  | [], l2 => by simp [unionN]
  | a :: l1, l2 => by
    simp only [List.cons_append, unionN, unionN_append l1 l2]
    exact (Nat.lor_assoc _ _ _).symm

theorem unionP_reverse : ∀ l : List Wire, unionP l.reverse = unionP l
  | [] => rfl
  | a :: l => by
    simp only [List.reverse_cons, unionP_append, unionP, unionP_reverse l]
    change (unionP l ||| (a.pR ||| 0)) = (a.pR ||| unionP l)
    rw [Nat.or_zero, Nat.lor_comm]

theorem unionN_reverse : ∀ l : List Wire, unionN l.reverse = unionN l
  | [] => rfl
  | a :: l => by
    simp only [List.reverse_cons, unionN_append, unionN, unionN_reverse l]
    change (unionN l ||| (a.nR ||| 0)) = (a.nR ||| unionN l)
    rw [Nat.or_zero, Nat.lor_comm]

theorem unionP_cons_comm (a b : Wire) (rest : List Wire) :
    Nat.lor (Nat.lor a.pR (unionP rest)) b.pR = unionP (a :: b :: rest) := by
  simp only [unionP]
  change (a.pR ||| unionP rest) ||| b.pR = a.pR ||| (b.pR ||| unionP rest)
  rw [Nat.lor_assoc, Nat.lor_comm (unionP rest) b.pR]

theorem unionN_cons_comm (a b : Wire) (rest : List Wire) :
    Nat.lor (Nat.lor a.nR (unionN rest)) b.nR = unionN (a :: b :: rest) := by
  simp only [unionN]
  change (a.nR ||| unionN rest) ||| b.nR = a.nR ||| (b.nR ||| unionN rest)
  rw [Nat.lor_assoc, Nat.lor_comm (unionN rest) b.nR]

theorem unionP_cons2_comm (z a b : Wire) (rest : List Wire) :
    Nat.lor (Nat.lor (Nat.lor z.pR (unionP rest)) a.pR) b.pR = unionP (z :: a :: b :: rest) := by
  rw [unionP_cons_comm z a rest]
  simp only [unionP]
  change (z.pR ||| (a.pR ||| unionP rest)) ||| b.pR = z.pR ||| (a.pR ||| (b.pR ||| unionP rest))
  rw [Nat.lor_assoc, Nat.lor_assoc, Nat.lor_comm (unionP rest) b.pR]

theorem unionN_cons2_comm (z a b : Wire) (rest : List Wire) :
    Nat.lor (Nat.lor (Nat.lor z.nR (unionN rest)) a.nR) b.nR = unionN (z :: a :: b :: rest) := by
  rw [unionN_cons_comm z a rest]
  simp only [unionN]
  change (z.nR ||| (a.nR ||| unionN rest)) ||| b.nR = z.nR ||| (a.nR ||| (b.nR ||| unionN rest))
  rw [Nat.lor_assoc, Nat.lor_assoc, Nat.lor_comm (unionN rest) b.nR]

def forceGrid {α : Type} (G : Grid) (f : Grid → α) : α :=
  forceN G.mask fun m => forceN G.goal fun g => forceN G.oAll fun oA =>
  forceN G.zAll fun zA => forceN G.fullG fun fG =>
    f ⟨m, g, G.ones, G.zeros, oA, zA, fG⟩

def forceWire {α : Type} (x : Wire) (f : Wire → α) : α :=
  forceN x.w fun w => forceN x.oS fun oS => forceN x.zM fun zM =>
  forceN x.pR fun pR => forceN x.nR fun nR => f ⟨w, oS, zM, pR, nR⟩

def forceWires {α : Type} : List Wire → (List Wire → α) → α
  | [], f => f []
  | x :: xs, f => forceWire x fun x' => forceWires xs fun xs' => f (x' :: xs')

theorem forceGrid_eq {α : Type} (G : Grid) (f : Grid → α) : forceGrid G f = f G := by
  cases G; simp [forceGrid, forceN_eq]

theorem forceWire_eq {α : Type} (x : Wire) (f : Wire → α) : forceWire x f = f x := by
  cases x; simp [forceWire, forceN_eq]

theorem forceWires_eq {α : Type} : ∀ (xs : List Wire) (f : List Wire → α), forceWires xs f = f xs
  | [], f => rfl
  | x :: xs, f => by simp [forceWires, forceWire_eq, forceWires_eq xs]

def withWire {α : Type} (x : Wire) (f : Wire → α) : α :=
  Wire.rec (fun w oS zM pR nR => f ⟨w, oS, zM, pR, nR⟩) x

theorem withWire_eq {α : Type} (x : Wire) (f : Wire → α) : withWire x f = f x := by
  cases x; rfl

def candPair (G : Grid) (t : Bool) (e thr : Nat) (ws : List Wire) (a b : Wire)
    (bp bn : Nat) (rest : List Wire) (hist : List HistEntry)
    (rec : Bool → Nat → List Wire → List HistEntry → Bool)
    (zw : Nat) (mkZ : Unit → Wire) : Bool :=
  Bool.rec true
    (Bool.rec true
      (Bool.rec
        (withWire (mkZ ()) fun z =>
         let h' : HistEntry := (z.w, a.w, b.w, false)
         let p0 := Nat.lor z.pR bp
         let n0 := Nat.lor z.nR bn
         let ok0 := Bool.rec true (rec t e (z :: rest) (h' :: hist)) (cutOK G.fullG t p0 n0)
         Bool.rec false
           (Bool.rec
             (let e1 := Nat.pred e
              let pa := Nat.lor p0 a.pR
              let na := Nat.lor n0 a.nR
              let ok1 := Bool.rec true (rec t e1 (z :: a :: rest) (h' :: hist)) (cutOK G.fullG t pa na)
              Bool.rec false
                (let pb := Nat.lor p0 b.pR
                 let nb := Nat.lor n0 b.nR
                 let ok2 := Bool.rec true (rec t e1 (z :: b :: rest) (h' :: hist)) (cutOK G.fullG t pb nb)
                 Bool.rec false
                   (Bool.rec
                     (let pab := Nat.lor pa b.pR
                      let nab := Nat.lor na b.nR
                      Bool.rec true (rec t (Nat.pred e1) (z :: a :: b :: rest) (h' :: hist)) (cutOK G.fullG t pab nab))
                     true (Nat.beq e1 0))
                   ok2)
                ok1)
             true (Nat.beq e 0))
           ok0)
        true (memW zw ws))
      (isProperW G.mask zw))
    (Nat.ble thr zw)

def candNot (G : Grid) (e thr : Nat) (ws : List Wire) (a : Wire)
    (bp : Nat) (rest : List Wire) (hist : List HistEntry)
    (rec : Bool → Nat → List Wire → List HistEntry → Bool) : Bool :=
  let zw := Nat.xor G.mask a.w
  Bool.rec true
    (Bool.rec true
      (Bool.rec
        (withWire (notW G a) fun z =>
         let h' : HistEntry := (z.w, a.w, 0, true)
         let p0 := Nat.lor z.pR bp
         let ok0 := Bool.rec true (rec false e (z :: rest) (h' :: hist)) (cut0OK G.fullG p0)
         Bool.rec false
           (Bool.rec
             (let pa := Nat.lor p0 a.pR
              Bool.rec true (rec false (Nat.pred e) (z :: a :: rest) (h' :: hist)) (cut0OK G.fullG pa))
             true (Nat.beq e 0))
           ok0)
        true (memW zw ws))
      (isProperW G.mask zw))
    (Nat.ble thr zw)

def innerK (G : Grid) (t : Bool) (e thr : Nat) (ws : List Wire) (a : Wire)
    (hist : List HistEntry) (rec : Bool → Nat → List Wire → List HistEntry → Bool) :
    List Wire → Nat → Nat → List Wire → Bool
  | [], _, _, _ => true
  | b :: post, accP, accN, pre =>
    let rest := revK pre post
    let bp := Nat.lor accP (unionP post)
    let bn := Nat.lor accN (unionN post)
    let r1 := candPair G t e thr ws a b bp bn rest hist rec (Nat.land a.w b.w) (fun _ => andW G a b)
    Bool.rec false
      (let r2 := candPair G t e thr ws a b bp bn rest hist rec (Nat.lor a.w b.w) (fun _ => orW G a b)
       Bool.rec false
         (innerK G t e thr ws a hist rec post (Nat.lor accP b.pR) (Nat.lor accN b.nR) (b :: pre))
         r2)
      r1

def outerK (G : Grid) (t : Bool) (e thr : Nat) (ws : List Wire)
    (hist : List HistEntry) (rec : Bool → Nat → List Wire → List HistEntry → Bool) :
    List Wire → Nat → Nat → List Wire → Bool
  | [], _, _, _ => true
  | a :: post, accP, accN, pre =>
    let r1 := innerK G t e thr ws a hist rec post accP accN pre
    Bool.rec false
      (outerK G t e thr ws hist rec post (Nat.lor accP a.pR) (Nat.lor accN a.nR) (a :: pre))
      r1

def notLoop (G : Grid) (e thr : Nat) (ws : List Wire)
    (hist : List HistEntry) (rec : Bool → Nat → List Wire → List HistEntry → Bool) :
    List Wire → Nat → List Wire → Bool
  | [], _, _ => true
  | a :: post, accP, pre =>
    let rest := revK pre post
    let bp := Nat.lor accP (unionP post)
    let r1 := candNot G e thr ws a bp rest hist rec
    Bool.rec false
      (notLoop G e thr ws hist rec post (Nat.lor accP a.pR) (a :: pre))
      r1

def binRun (G : Grid) (isRoot t : Bool) (e : Nat) (ws : List Wire) (hist : List HistEntry)
    (go : Bool → Nat → List Wire → List HistEntry → Bool) : Bool :=
  Bool.rec
    (match ws with
     | [] => true
     | h :: tl =>
       let r1 := innerK G t e 0 (h :: tl) h hist go tl 0 0 []
       Bool.rec false (outerK G t e h.w (h :: tl) hist go tl h.pR h.nR [h]) r1)
    (outerK G t e 0 ws hist go ws 0 0 [])
    isRoot

def unRun (G : Grid) (isRoot : Bool) (e : Nat) (ws : List Wire) (hist : List HistEntry)
    (go : Bool → Nat → List Wire → List HistEntry → Bool) : Bool :=
  Bool.rec
    (match ws with
     | [] => true
     | h :: tl =>
       let r1 := candNot G e 0 (h :: tl) h (unionP tl) tl hist go
       Bool.rec false (notLoop G e h.w (h :: tl) hist go tl h.pR [h]) r1)
    (notLoop G e 0 ws hist go ws 0 [])
    isRoot

def nodeBody (G : Grid) (goal : Word) (bounds : List Bound) (k : Nat) (isRoot t : Bool)
    (e : Nat) (ws : List Wire) (hist : List HistEntry)
    (go : Bool → Nat → List Wire → List HistEntry → Bool) : Bool :=
  Bool.rec true
    (Bool.rec
      (Bool.rec false
        (Bool.rec true (unRun G isRoot e ws hist go) t)
        (binRun G isRoot t e ws hist go))
      true (knownClosesW goal bounds k t ws hist))
    (Bool.rec true (kwOK G t ws) (Nat.beq e 0))

def node (G : Grid) (goal : Word) (bounds : List Bound) :
    Nat → Bool → Bool → Nat → List Wire → List HistEntry → Bool
  | 0, _, t, _, ws, _ => !srch2 G.mask goal t ws
  | 1, _, t, _, ws, _ => !srch2 G.mask goal t ws
  | 2, _, t, _, ws, _ => !srch2 G.mask goal t ws
  | k + 3, isRoot, t, e, ws, hist =>
    match t, ws with
    | false, [w] => !Nat.beq w.w goal
    | _, _ => nodeBody G goal bounds (k + 3) isRoot t e ws hist (node G goal bounds (k + 2) false)

theorem candPair_sound {G : Grid} {t : Bool} {e thr : Nat} {ws : List Wire} {a b : Wire}
    {rest : List Wire} {hist : List HistEntry}
    {rec : Bool → Nat → List Wire → List HistEntry → Bool}
    {zw : Nat} {mkZ : Unit → Wire}
    (hcp : candPair G t e thr ws a b (unionP rest) (unionN rest) rest hist rec zw mkZ = true)
    (hthr : thr ≤ zw) (h0 : zw ≠ 0) (hm : zw ≠ G.mask) (hfr : zw ∉ ws.map Wire.w) :
    let z := mkZ ()
    let h' : HistEntry := (z.w, a.w, b.w, false)
    (cutOK G.fullG t (unionP (z :: rest)) (unionN (z :: rest)) = true →
      rec t e (z :: rest) (h' :: hist) = true) ∧
    (1 ≤ e → cutOK G.fullG t (unionP (z :: a :: rest)) (unionN (z :: a :: rest)) = true →
      rec t (e - 1) (z :: a :: rest) (h' :: hist) = true) ∧
    (1 ≤ e → cutOK G.fullG t (unionP (z :: b :: rest)) (unionN (z :: b :: rest)) = true →
      rec t (e - 1) (z :: b :: rest) (h' :: hist) = true) ∧
    (2 ≤ e → cutOK G.fullG t (unionP (z :: a :: b :: rest)) (unionN (z :: a :: b :: rest)) = true →
      rec t (e - 2) (z :: a :: b :: rest) (h' :: hist) = true) := by
  unfold candPair at hcp
  rw [Nat.ble_eq.mpr hthr, isProperW_of h0 hm, memW_false_of_not_mem hfr] at hcp
  dsimp only at hcp
  rw [withWire_eq] at hcp
  set z := mkZ ()
  set h' : HistEntry := (z.w, a.w, b.w, false)
  have hok0_eq : ∀ b0 : Bool, (Bool.rec true (rec t e (z :: rest) (h' :: hist)) b0) = true →
      b0 = true → rec t e (z :: rest) (h' :: hist) = true := by
    intro b0 h1 h2; subst h2; exact h1
  have h01 : (Bool.rec (motive := fun _ => Bool) true (rec t e (z :: rest) (h' :: hist))
      (cutOK G.fullG t (Nat.lor z.pR (unionP rest)) (Nat.lor z.nR (unionN rest)))) = true ∧
      (Bool.rec (motive := fun _ => Bool)
        (let e1 := Nat.pred e
         let pa := Nat.lor (Nat.lor z.pR (unionP rest)) a.pR
         let na := Nat.lor (Nat.lor z.nR (unionN rest)) a.nR
         let ok1 := Bool.rec (motive := fun _ => Bool) true (rec t e1 (z :: a :: rest) (h' :: hist)) (cutOK G.fullG t pa na)
         Bool.rec (motive := fun _ => Bool) false
           (let pb := Nat.lor (Nat.lor z.pR (unionP rest)) b.pR
            let nb := Nat.lor (Nat.lor z.nR (unionN rest)) b.nR
            let ok2 := Bool.rec (motive := fun _ => Bool) true (rec t e1 (z :: b :: rest) (h' :: hist)) (cutOK G.fullG t pb nb)
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool)
                (let pab := Nat.lor pa b.pR
                 let nab := Nat.lor na b.nR
                 Bool.rec (motive := fun _ => Bool) true (rec t (Nat.pred e1) (z :: a :: b :: rest) (h' :: hist)) (cutOK G.fullG t pab nab))
                true (Nat.beq e1 0))
              ok2)
           ok1)
        true (Nat.beq e 0)) = true := by
    cases h_ok0 : (Bool.rec (motive := fun _ => Bool) true (rec t e (z :: rest) (h' :: hist))
        (cutOK G.fullG t (Nat.lor z.pR (unionP rest)) (Nat.lor z.nR (unionN rest))))
    · rw [h_ok0] at hcp; cases hcp
    · rw [h_ok0] at hcp; exact ⟨rfl, hcp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc; exact hok0_eq _ h01.1 (by simpa [unionP, unionN] using hc)
  · intro he1 hc
    have hne : Nat.beq e 0 = false := by cases h : Nat.beq e 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
    have hrest := h01.2; rw [hne] at hrest; dsimp only at hrest
    cases h_ok1 : (Bool.rec (motive := fun _ => Bool) true (rec t (Nat.pred e) (z :: a :: rest) (h' :: hist))
        (cutOK G.fullG t (Nat.lor (Nat.lor z.pR (unionP rest)) a.pR) (Nat.lor (Nat.lor z.nR (unionN rest)) a.nR)))
    · rw [h_ok1] at hrest; cases hrest
    · rw [unionP_cons_comm, unionN_cons_comm] at h_ok1
      rw [hc] at h_ok1; simpa using h_ok1
  · intro he1 hc
    have hne : Nat.beq e 0 = false := by cases h : Nat.beq e 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
    have hrest := h01.2; rw [hne] at hrest; dsimp only at hrest
    cases h_ok1 : (Bool.rec (motive := fun _ => Bool) true (rec t (Nat.pred e) (z :: a :: rest) (h' :: hist))
        (cutOK G.fullG t (Nat.lor (Nat.lor z.pR (unionP rest)) a.pR) (Nat.lor (Nat.lor z.nR (unionN rest)) a.nR)))
    · rw [h_ok1] at hrest; cases hrest
    · rw [h_ok1] at hrest; dsimp only at hrest
      cases h_ok2 : (Bool.rec (motive := fun _ => Bool) true (rec t (Nat.pred e) (z :: b :: rest) (h' :: hist))
          (cutOK G.fullG t (Nat.lor (Nat.lor z.pR (unionP rest)) b.pR) (Nat.lor (Nat.lor z.nR (unionN rest)) b.nR)))
      · rw [h_ok2] at hrest; cases hrest
      · rw [unionP_cons_comm, unionN_cons_comm] at h_ok2
        rw [hc] at h_ok2; simpa using h_ok2
  · intro he2 hc
    have hne : Nat.beq e 0 = false := by cases h : Nat.beq e 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
    have hne1 : Nat.beq (Nat.pred e) 0 = false := by
      cases h : Nat.beq (Nat.pred e) 0
      · rfl
      · have h0 := Nat.eq_of_beq_eq_true h; rw [Nat.pred_eq_sub_one] at h0; omega
    have hrest := h01.2; rw [hne] at hrest; dsimp only at hrest
    cases h_ok1 : (Bool.rec (motive := fun _ => Bool) true (rec t (Nat.pred e) (z :: a :: rest) (h' :: hist))
        (cutOK G.fullG t (Nat.lor (Nat.lor z.pR (unionP rest)) a.pR) (Nat.lor (Nat.lor z.nR (unionN rest)) a.nR)))
    · rw [h_ok1] at hrest; cases hrest
    · rw [h_ok1] at hrest; dsimp only at hrest
      cases h_ok2 : (Bool.rec (motive := fun _ => Bool) true (rec t (Nat.pred e) (z :: b :: rest) (h' :: hist))
          (cutOK G.fullG t (Nat.lor (Nat.lor z.pR (unionP rest)) b.pR) (Nat.lor (Nat.lor z.nR (unionN rest)) b.nR)))
      · rw [h_ok2] at hrest; cases hrest
      · rw [h_ok2, hne1] at hrest; dsimp only at hrest
        rw [unionP_cons2_comm, unionN_cons2_comm] at hrest
        rw [hc] at hrest
        have hp2 : Nat.pred (Nat.pred e) = e - 2 := by rw [Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega
        rw [hp2] at hrest; exact hrest

theorem candNot_sound {G : Grid} {e thr : Nat} {ws : List Wire} {a : Wire}
    {rest : List Wire} {hist : List HistEntry}
    {rec : Bool → Nat → List Wire → List HistEntry → Bool}
    (hcn : candNot G e thr ws a (unionP rest) rest hist rec = true)
    (hthr : thr ≤ Nat.xor G.mask a.w) (h0 : Nat.xor G.mask a.w ≠ 0)
    (hm : Nat.xor G.mask a.w ≠ G.mask) (hfr : Nat.xor G.mask a.w ∉ ws.map Wire.w) :
    let z := notW G a
    let h' : HistEntry := (z.w, a.w, 0, true)
    (cut0OK G.fullG (unionP (z :: rest)) = true →
      rec false e (z :: rest) (h' :: hist) = true) ∧
    (1 ≤ e → cut0OK G.fullG (unionP (z :: a :: rest)) = true →
      rec false (e - 1) (z :: a :: rest) (h' :: hist) = true) := by
  unfold candNot at hcn
  dsimp only at hcn
  rw [Nat.ble_eq.mpr hthr, isProperW_of h0 hm, memW_false_of_not_mem hfr] at hcn
  dsimp only at hcn
  rw [withWire_eq] at hcn
  set z := notW G a
  set h' : HistEntry := (z.w, a.w, 0, true)
  cases h_ok0 : (Bool.rec (motive := fun _ => Bool) true (rec false e (z :: rest) (h' :: hist))
      (cut0OK G.fullG (Nat.lor z.pR (unionP rest))))
  · rw [h_ok0] at hcn; cases hcn
  · rw [h_ok0] at hcn; dsimp only at hcn
    refine ⟨?_, ?_⟩
    · intro hc; have hc' : cut0OK G.fullG (Nat.lor z.pR (unionP rest)) = true := by simpa [unionP] using hc
      rw [hc'] at h_ok0; exact h_ok0
    · intro he1 hc
      have hne : Nat.beq e 0 = false := by cases h : Nat.beq e 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
      rw [hne] at hcn; dsimp only at hcn
      rw [unionP_cons_comm, hc] at hcn
      simpa using hcn

theorem innerK_sound {G : Grid} {t : Bool} {e thr : Nat} {ws : List Wire} {a : Wire}
    {hist : List HistEntry} {rec : Bool → Nat → List Wire → List HistEntry → Bool} :
    ∀ (post pre : List Wire),
      innerK G t e thr ws a hist rec post (unionP pre) (unionN pre) pre = true →
      ∀ b ∈ post, ∃ rest : List Wire,
        List.Perm (b :: rest) (pre ++ post) ∧
        candPair G t e thr ws a b (unionP rest) (unionN rest) rest hist rec (Nat.land a.w b.w) (fun _ => andW G a b) = true ∧
        candPair G t e thr ws a b (unionP rest) (unionN rest) rest hist rec (Nat.lor a.w b.w) (fun _ => orW G a b) = true
  | [], _, _, _, hb => by cases hb
  | b' :: post, pre, h, b, hb => by
    unfold innerK at h; dsimp only at h
    cases hr1 : candPair G t e thr ws a b' (Nat.lor (unionP pre) (unionP post))
        (Nat.lor (unionN pre) (unionN post)) (revK pre post) hist rec (Nat.land a.w b'.w) (fun _ => andW G a b')
    · rw [hr1] at h; cases h
    · rw [hr1] at h; dsimp only at h
      cases hr2 : candPair G t e thr ws a b' (Nat.lor (unionP pre) (unionP post))
          (Nat.lor (unionN pre) (unionN post)) (revK pre post) hist rec (Nat.lor a.w b'.w) (fun _ => orW G a b')
      · rw [hr2] at h; cases h
      · rw [hr2] at h; dsimp only at h
        rcases List.mem_cons.mp hb with rfl | hbp
        · refine ⟨revK pre post, ?_, ?_, ?_⟩
          · rw [revK_eq]
            exact (List.Perm.cons b (List.Perm.append_right post (List.reverse_perm pre))).trans List.perm_middle.symm
          · have hup : unionP (revK pre post) = Nat.lor (unionP pre) (unionP post) := by
              rw [revK_eq, unionP_append, unionP_reverse]
            have hun : unionN (revK pre post) = Nat.lor (unionN pre) (unionN post) := by
              rw [revK_eq, unionN_append, unionN_reverse]
            rw [hup, hun]; exact hr1
          · have hup : unionP (revK pre post) = Nat.lor (unionP pre) (unionP post) := by
              rw [revK_eq, unionP_append, unionP_reverse]
            have hun : unionN (revK pre post) = Nat.lor (unionN pre) (unionN post) := by
              rw [revK_eq, unionN_append, unionN_reverse]
            rw [hup, hun]; exact hr2
        · have hup' : Nat.lor (unionP pre) b'.pR = unionP (b' :: pre) := by
            simp only [unionP]; exact Nat.lor_comm _ _
          have hun' : Nat.lor (unionN pre) b'.nR = unionN (b' :: pre) := by
            simp only [unionN]; exact Nat.lor_comm _ _
          rw [hup', hun'] at h
          obtain ⟨rest, hp, h1, h2⟩ := innerK_sound post (b' :: pre) h b hbp
          exact ⟨rest, hp.trans (List.perm_middle.symm), h1, h2⟩

theorem outerK_sound {G : Grid} {t : Bool} {e thr : Nat} {ws : List Wire}
    {hist : List HistEntry} {rec : Bool → Nat → List Wire → List HistEntry → Bool} :
    ∀ (post pre : List Wire),
      outerK G t e thr ws hist rec post (unionP pre) (unionN pre) pre = true →
      ∀ {x y : Nat}, x ∈ post.map Wire.w → y ∈ post.map Wire.w → x ≠ y →
      ∃ (a b : Wire) (rest : List Wire),
        List.Perm (a :: b :: rest) (pre ++ post) ∧
        ((a.w = x ∧ b.w = y) ∨ (a.w = y ∧ b.w = x)) ∧
        candPair G t e thr ws a b (unionP rest) (unionN rest) rest hist rec (Nat.land a.w b.w) (fun _ => andW G a b) = true ∧
        candPair G t e thr ws a b (unionP rest) (unionN rest) rest hist rec (Nat.lor a.w b.w) (fun _ => orW G a b) = true
  | [], _, _, _, _, hx, _, _ => by cases hx
  | a :: post, pre, h, x, y, hx, hy, hxy => by
    unfold outerK at h; dsimp only at h
    cases hr1 : innerK G t e thr ws a hist rec post (unionP pre) (unionN pre) pre
    · rw [hr1] at h; cases h
    · rw [hr1] at h; dsimp only at h
      simp only [List.map_cons, List.mem_cons] at hx hy
      rcases hx with rfl | hxp
      · rcases hy with he | hyp
        · exact absurd he.symm hxy
        · obtain ⟨b, hbm, hbw⟩ := List.mem_map.mp hyp
          obtain ⟨rest, hp, h1, h2⟩ := innerK_sound post pre hr1 b hbm
          refine ⟨a, b, rest, (List.Perm.cons a hp).trans List.perm_middle.symm, Or.inl ⟨rfl, hbw⟩, h1, h2⟩
      · rcases hy with rfl | hyp
        · obtain ⟨b, hbm, hbw⟩ := List.mem_map.mp hxp
          obtain ⟨rest, hp, h1, h2⟩ := innerK_sound post pre hr1 b hbm
          refine ⟨a, b, rest, (List.Perm.cons a hp).trans List.perm_middle.symm, Or.inr ⟨rfl, hbw⟩, h1, h2⟩
        · have hup' : Nat.lor (unionP pre) a.pR = unionP (a :: pre) := by
            simp only [unionP]; exact Nat.lor_comm _ _
          have hun' : Nat.lor (unionN pre) a.nR = unionN (a :: pre) := by
            simp only [unionN]; exact Nat.lor_comm _ _
          rw [hup', hun'] at h
          obtain ⟨a', b', rest, hp, hab, h1, h2⟩ := outerK_sound post (a :: pre) h hxp hyp hxy
          exact ⟨a', b', rest, hp.trans List.perm_middle.symm, hab, h1, h2⟩

theorem notLoop_sound {G : Grid} {e thr : Nat} {ws : List Wire}
    {hist : List HistEntry} {rec : Bool → Nat → List Wire → List HistEntry → Bool} :
    ∀ (post pre : List Wire),
      notLoop G e thr ws hist rec post (unionP pre) pre = true →
      ∀ a ∈ post, ∃ rest : List Wire,
        List.Perm (a :: rest) (pre ++ post) ∧
        candNot G e thr ws a (unionP rest) rest hist rec = true
  | [], _, _, _, ha => by cases ha
  | a' :: post, pre, h, a, ha => by
    unfold notLoop at h; dsimp only at h
    cases hr1 : candNot G e thr ws a' (Nat.lor (unionP pre) (unionP post)) (revK pre post) hist rec
    · rw [hr1] at h; cases h
    · rw [hr1] at h; dsimp only at h
      rcases List.mem_cons.mp ha with rfl | hap
      · refine ⟨revK pre post, ?_, ?_⟩
        · rw [revK_eq]
          exact (List.Perm.cons a (List.Perm.append_right post (List.reverse_perm pre))).trans List.perm_middle.symm
        · have hup : unionP (revK pre post) = Nat.lor (unionP pre) (unionP post) := by
            rw [revK_eq, unionP_append, unionP_reverse]
          rw [hup]; exact hr1
      · have hup' : Nat.lor (unionP pre) a'.pR = unionP (a' :: pre) := by
          simp only [unionP]; exact Nat.lor_comm _ _
        rw [hup'] at h
        obtain ⟨rest, hp, h1⟩ := notLoop_sound post (a' :: pre) h a hap
        exact ⟨rest, hp.trans List.perm_middle.symm, h1⟩

theorem liveSet_bi_eq {goal : Word} {S : Finset Word} {a b z : Word} {L' : List Step}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hfr : z ∉ S)
    (huz : usedS goal L' z)
    (hused : ∀ x ∈ S, usedS goal (.bi a b z :: L') x)
    (R : Finset Word) (hR : insert a (insert b R) = S) (haR : a ∉ R) (hbR : b ∉ R) :
    (∀ x ∈ R, usedS goal L' x) ∧
    (∀ (kA kB : Bool),
      (kA = true ↔ usedS goal L' a) →
      (kB = true ↔ usedS goal L' b) →
      liveSet goal (insert z S) L' =
        insert z ((if kA then {a} else ∅) ∪ (if kB then {b} else ∅) ∪ R)) := by
  have hRu : ∀ x ∈ R, usedS goal L' x := by
    intro x hx
    have hxS : x ∈ S := hR ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
    have hxneA : x ≠ a := fun e => haR (e ▸ hx)
    have hxneB : x ≠ b := fun e => hbR (e ▸ hx)
    rcases hused x hxS with (e | e) | hu
    · exact absurd e hxneA
    · exact absurd e hxneB
    · exact hu
  refine ⟨hRu, ?_⟩
  intro kA kB hka hkb
  ext u
  simp only [liveSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, ← hR,
    usedB_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | huR, hu⟩
    · exact Or.inl rfl
    · right; left; left; simp [hka.mpr hu]
    · right; left; right; simp [hkb.mpr hu]
    · exact Or.inr (Or.inr huR)
  · rintro (rfl | (huA | huB) | huR)
    · exact ⟨Or.inl rfl, huz⟩
    · cases kA <;> simp at huA
      subst huA; exact ⟨Or.inr (Or.inl rfl), hka.mp rfl⟩
    · cases kB <;> simp at huB
      subst huB; exact ⟨Or.inr (Or.inr (Or.inl rfl)), hkb.mp rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inr huR)), hRu u huR⟩

theorem liveSet_un_eq {goal : Word} {S : Finset Word} {a z : Word} {L' : List Step}
    (huz : usedS goal L' z)
    (hused : ∀ x ∈ S, usedS goal (.un a z :: L') x)
    (R : Finset Word) (hR : insert a R = S) (haR : a ∉ R) :
    (∀ x ∈ R, usedS goal L' x) ∧
    (∀ (kA : Bool),
      (kA = true ↔ usedS goal L' a) →
      liveSet goal (insert z S) L' =
        insert z ((if kA then {a} else ∅) ∪ R)) := by
  have hRu : ∀ x ∈ R, usedS goal L' x := by
    intro x hx
    have hxS : x ∈ S := hR ▸ Finset.mem_insert_of_mem hx
    have hxneA : x ≠ a := fun e => haR (e ▸ hx)
    rcases hused x hxS with e | hu
    · exact absurd e hxneA
    · exact hu
  refine ⟨hRu, ?_⟩
  intro kA hka
  ext u
  simp only [liveSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, ← hR,
    usedB_iff]
  constructor
  · rintro ⟨rfl | rfl | huR, hu⟩
    · exact Or.inl rfl
    · right; left; simp [hka.mpr hu]
    · exact Or.inr (Or.inr huR)
  · rintro (rfl | huA | huR)
    · exact ⟨Or.inl rfl, huz⟩
    · cases kA <;> simp at huA
      subst huA; exact ⟨Or.inr (Or.inl rfl), hka.mp rfl⟩
    · exact ⟨Or.inr (Or.inr huR), hRu u huR⟩

theorem liveSet_used {goal : Word} {S : Finset Word} {L : List Step} {x : Word}
    (hx : x ∈ liveSet goal S L) : usedS goal L x :=
  (usedB_iff goal L x).mp (Finset.mem_filter.mp hx).2

def HeadOK (mask : Word) (isRoot : Bool) (ws : List Wire) (L : List Step) : Prop :=
  isRoot = false → match ws with
    | [] => True
    | h :: tl => ∀ g2 ∈ L.head?, g2.ok mask (tl.map Wire.w).toFinset → h.w ≤ g2.out

set_option maxHeartbeats 800000 in
theorem node_sound {G : Grid} (hG : GridOK G) {bounds : List Bound}
    (hK : Known bounds) (hSub : ∀ b ∈ bounds, G.mask &&& b.1 = b.1) :
    ∀ (k : Nat) (isRoot t : Bool) (e : Nat) (ws : List Wire) (hist : List HistEntry),
      node G G.goal bounds k isRoot t e ws hist = true →
      (∀ x ∈ ws, WireOK G x) →
      (ws.map Wire.w).Nodup →
      ws.length + (if t then 1 else 0) + e = k + 1 →
      ∀ L : List Step,
        L.length ≤ k →
        stepNots L = (if t then 1 else 0) →
        tightS G.mask G.goal (ws.map Wire.w).toFinset L →
        normalS G.mask (ws.map Wire.w).toFinset L →
        (∀ x ∈ (ws.map Wire.w).toFinset, usedS G.goal L x) →
        HeadOK G.mask isRoot ws L →
        False := by
  intro k
  induction k with
  | zero =>
    intro isRoot t e ws hist hnode hW hnd _ L hlen hnots ht _ hused _
    unfold node at hnode
    have hs := srch2_sound (fun x hx => (hW x hx).1) hnd (by omega) hnots ht hused
    rw [hs] at hnode; cases hnode
  | succ k1 ih =>
    cases k1 with
    | zero =>
      intro isRoot t e ws hist hnode hW hnd _ L hlen hnots ht _ hused _
      unfold node at hnode
      have hs := srch2_sound (fun x hx => (hW x hx).1) hnd (by omega) hnots ht hused
      rw [hs] at hnode; cases hnode
    | succ k2 =>
      cases k2 with
      | zero =>
        intro isRoot t e ws hist hnode hW hnd _ L hlen hnots ht _ hused _
        unfold node at hnode
        have hs := srch2_sound (fun x hx => (hW x hx).1) hnd (by omega) hnots ht hused
        rw [hs] at hnode; cases hnode
      | succ k3 =>
        intro isRoot t e ws hist hnode hW hnd hsum L hlen hnots ht hnorm hused hhead
        cases L with
        | nil =>
          have htF : t = false := by
            cases t
            · rfl
            · simp [stepNots] at hnots
          subst htF
          have hmem : G.goal ∈ (ws.map Wire.w).toFinset := ht
          have hsub : ∀ x ∈ (ws.map Wire.w).toFinset, x = G.goal := hused
          match ws, hnd, hmem, hsub, hnode with
          | [], _, hmem, _, _ => simp at hmem
          | [w], _, _, hsub, hnode =>
            have hw : w.w = G.goal := hsub w.w (by simp)
            unfold node at hnode; simp [hw] at hnode
          | w1 :: w2 :: rest, hnd, _, hsub, _ =>
            have h1 : w1.w = G.goal := hsub w1.w (by simp)
            have h2 : w2.w = G.goal := hsub w2.w (by simp)
            simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.1 (Or.inl (h1.trans h2.symm))
        | cons g L' =>
          have hnot_sing : ¬ (t = false ∧ ∃ w, ws = [w]) := by
            rintro ⟨rfl, w, rfl⟩
            cases g with
            | un _ _ => simp [stepNots, Step.isNot] at hnots
            | bi x y _ =>
              obtain ⟨⟨hx, hy, hxy, _, _, _⟩, _⟩ := ht
              simp at hx hy; exact hxy (hx.trans hy.symm)
          unfold node at hnode
          have hnode' : nodeBody G G.goal bounds (k3 + 3) isRoot t e ws hist (node G G.goal bounds (k3 + 2) false) = true := by
            cases t
            · cases ws with
              | nil => exact hnode
              | cons w ws' =>
                cases ws' with
                | nil => exact absurd ⟨rfl, w, rfl⟩ hnot_sing
                | cons w2 ws'' => exact hnode
            · exact hnode
          unfold nodeBody at hnode'
          have hkw_true : Bool.rec true (kwOK G t ws) (Nat.beq e 0) = true := by
            cases he0 : Nat.beq e 0
            · rfl
            · have he : e = 0 := Nat.eq_of_beq_eq_true he0
              have hcard_eq : (ws.map Wire.w).toFinset.card = ws.length := by
                rw [List.toFinset_card_of_nodup hnd, List.length_map]
              have hlive_eq : (ws.map Wire.w).toFinset = liveSet G.goal (ws.map Wire.w).toFinset (g :: L') := by
                ext x; simp only [liveSet, Finset.mem_filter, usedB_iff]
                exact ⟨fun hx => ⟨hx, hused x hx⟩, And.left⟩
              have hlive_le := (tightS_live (g :: L') (ws.map Wire.w).toFinset ht).2
              rw [← hlive_eq, hcard_eq] at hlive_le
              have heq_kw : (ws.map Wire.w).toFinset.card + stepNots (g :: L') = (g :: L').length + 1 := by
                rw [hcard_eq]; omega
              have hskw := signedKW_of_tightS (g :: L') (ws.map Wire.w).toFinset ht hused heq_kw
              cases t
              · have h0 : stepNots (g :: L') = 0 := by simpa using hnots
                have hskw0 : SignedKW G.mask G.goal (ws.map Wire.w).toFinset true := by
                  simpa [h0] using hskw
                exact kw0OK_of_signedKW hG hW hnd hskw0
              · have h1 : stepNots (g :: L') = 1 := by simpa using hnots
                have hskw1 : SignedKW G.mask G.goal (ws.map Wire.w).toFinset false := by
                  simpa [h1] using hskw
                exact kw1OK_of_signedKW hG hW hnd hskw1
          rw [hkw_true] at hnode'
          dsimp only at hnode'
          have hclosed_false := knownClosesW_sound (hist := hist) hK hSub hnd hlen hnots ht hused
          rw [hclosed_false] at hnode'
          dsimp only at hnode'
          set rec := node G G.goal bounds (k3 + 2) false
          have hbin_un : binRun G isRoot t e ws hist rec = true ∧
              (t = true → unRun G isRoot e ws hist rec = true) := by
            cases hbin : binRun G isRoot t e ws hist rec
            · rw [hbin] at hnode'; cases hnode'
            · rw [hbin] at hnode'; dsimp only at hnode'
              refine ⟨rfl, fun htT => by subst htT; exact hnode'⟩
          set S := (ws.map Wire.w).toFinset
          have hstep_rec : ∀ (ws' : List Wire) (t' : Bool) (e' : Nat) (hist' : List HistEntry),
              rec t' e' ws' hist' = true →
              (∀ x ∈ ws', WireOK G x) →
              (ws'.map Wire.w).Nodup →
              (ws'.map Wire.w).toFinset = liveSet G.goal (insert g.out S) L' →
              (match ws' with | [] => True | h :: tl => h.w = g.out ∧ (tl.map Wire.w).toFinset ⊆ S) →
              ws'.length + (if t' then 1 else 0) + e' = k3 + 3 →
              stepNots L' = (if t' then 1 else 0) →
              False := by
            intro ws' t' e' hist' hrec' hW' hnd' hS' htop hsum' hnots'
            have ht_sub := (tightS_live L' (insert g.out S) ht.2.2.2).1
            rw [← hS'] at ht_sub
            have hsub_live : liveSet G.goal (insert g.out S) L' ⊆ insert g.out S := Finset.filter_subset _ _
            have hnorm' := normalS_sub L' _ _ hsub_live hnorm.2
            rw [← hS'] at hnorm'
            have hused' : ∀ x ∈ (ws'.map Wire.w).toFinset, usedS G.goal L' x := by
              intro x hx; rw [hS'] at hx; exact liveSet_used hx
            have hhead' : HeadOK G.mask false ws' L' := by
              intro _
              cases ws' with
              | nil => trivial
              | cons h tl =>
                intro g2 hg2 hok2
                have hokS : g2.ok G.mask S := step_ok_mono htop.2 hok2
                have hnotlt := hnorm.1 g2 hg2
                exact Nat.le_of_not_lt (fun hlt => hnotlt ⟨hokS, htop.1 ▸ hlt⟩)
            exact ih false t' e' ws' hist' hrec' hW' hnd' hsum' L' (by simp at hlen; omega)
              hnots' ht_sub hnorm' hused' hhead'
          cases g with
          | bi x y z =>
            obtain ⟨⟨hxS, hyS, hxy, hz, hz0, hzm⟩, hfrS, huz, ht'⟩ := ht
            simp only [Step.out] at hfrS huz ht'
            have hxM : x ∈ ws.map Wire.w := List.mem_toFinset.mp hxS
            have hyM : y ∈ ws.map Wire.w := List.mem_toFinset.mp hyS
            have hfrM : z ∉ ws.map Wire.w := fun hm => hfrS (List.mem_toFinset.mpr hm)
            have hnots' : stepNots L' = if t then 1 else 0 := by
              simpa [stepNots, Step.isNot] using hnots
            have hfind : ∃ (a b : Wire) (rest : List Wire) (thr : Nat),
                List.Perm (a :: b :: rest) ws ∧
                ((a.w = x ∧ b.w = y) ∨ (a.w = y ∧ b.w = x)) ∧
                thr ≤ z ∧
                candPair G t e thr ws a b (unionP rest) (unionN rest) rest hist rec (Nat.land a.w b.w) (fun _ => andW G a b) = true ∧
                candPair G t e thr ws a b (unionP rest) (unionN rest) rest hist rec (Nat.lor a.w b.w) (fun _ => orW G a b) = true := by
              cases isRoot
              · cases ws with
                | nil => simp at hxM
                | cons h tl =>
                  have hbin := hbin_un.1; unfold binRun at hbin; dsimp only at hbin
                  cases hr1 : innerK G t e 0 (h :: tl) h hist rec tl 0 0 []
                  · rw [hr1] at hbin; cases hbin
                  · rw [hr1] at hbin; dsimp only at hbin
                    simp only [List.map_cons, List.mem_cons] at hxM hyM
                    rcases hxM with rfl | hxt
                    · rcases hyM with he | hyt
                      · exact absurd he.symm hxy
                      · obtain ⟨b, hbm, hbw⟩ := List.mem_map.mp hyt
                        obtain ⟨rest, hp, h1, h2⟩ := innerK_sound tl [] hr1 b hbm
                        exact ⟨h, b, rest, 0, List.Perm.cons h hp, Or.inl ⟨rfl, hbw⟩, Nat.zero_le _, h1, h2⟩
                    · rcases hyM with rfl | hyt
                      · obtain ⟨b, hbm, hbw⟩ := List.mem_map.mp hxt
                        obtain ⟨rest, hp, h1, h2⟩ := innerK_sound tl [] hr1 b hbm
                        exact ⟨h, b, rest, 0, List.Perm.cons h hp, Or.inr ⟨rfl, hbw⟩, Nat.zero_le _, h1, h2⟩
                      · have hok_tl : (Step.bi x y z).ok G.mask (tl.map Wire.w).toFinset :=
                          ⟨List.mem_toFinset.mpr hxt, List.mem_toFinset.mpr hyt, hxy, hz, hz0, hzm⟩
                        have hle : h.w ≤ z := hhead rfl (.bi x y z) (by simp) hok_tl
                        have hup1 : h.pR = unionP [h] := by simp [unionP]
                        have hun1 : h.nR = unionN [h] := by simp [unionN]
                        rw [hup1, hun1] at hbin
                        obtain ⟨a, b, rest, hp, hab, h1, h2⟩ := outerK_sound tl [h] hbin hxt hyt hxy
                        exact ⟨a, b, rest, h.w, hp, hab, hle, h1, h2⟩
              · have hbin := hbin_un.1; unfold binRun at hbin; dsimp only at hbin
                obtain ⟨a, b, rest, hp, hab, h1, h2⟩ := outerK_sound ws [] hbin hxM hyM hxy
                exact ⟨a, b, rest, 0, hp, hab, Nat.zero_le _, h1, h2⟩
            obtain ⟨a, b, rest, thr, hperm, hab_xy, hthr, hcpA, hcpO⟩ := hfind
            have hWa : WireOK G a := hW a (hperm.subset (by simp))
            have hWb : WireOK G b := hW b (hperm.subset (by simp))
            have hWrest : ∀ w ∈ rest, WireOK G w := fun w hw => hW w (hperm.subset (by simp [hw]))
            have hndP : (List.map Wire.w (a :: b :: rest)).Nodup :=
              (hperm.map Wire.w).nodup_iff.mpr hnd
            simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hndP
            obtain ⟨⟨hab_ne, ha_rest⟩, hb_rest, hnd_rest⟩ := hndP
            have hS_eq : insert a.w (insert b.w (rest.map Wire.w).toFinset) = S := by
              ext u
              have hp_mem := (hperm.map Wire.w).mem_iff (a := u)
              simp only [S, List.mem_toFinset, Finset.mem_insert, List.map_cons, List.mem_cons] at hp_mem ⊢
              exact hp_mem
            have hlen_ws : ws.length = rest.length + 2 := by
              have := hperm.length_eq; simp at this; omega
            have hchoose : ∃ (zW : Wire) (zw : Nat) (mkZ : Unit → Wire),
                zW = mkZ () ∧ zW.w = z ∧ zw = z ∧ WireOK G zW ∧
                candPair G t e thr ws a b (unionP rest) (unionN rest) rest hist rec zw mkZ = true := by
              rcases hz with rfl | rfl
              · have eab : Nat.land a.w b.w = x &&& y := by
                  rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact Nat.land_comm _ _
                obtain ⟨hokZ, hwZ⟩ := wireOK_andW hG hWa hWb
                exact ⟨andW G a b, Nat.land a.w b.w, fun _ => andW G a b, rfl, hwZ.trans eab, eab, hokZ, hcpA⟩
              · have eab : Nat.lor a.w b.w = x ||| y := by
                  rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rfl
                  · exact Nat.lor_comm _ _
                obtain ⟨hokZ, hwZ⟩ := wireOK_orW hG hWa hWb
                exact ⟨orW G a b, Nat.lor a.w b.w, fun _ => orW G a b, rfl, hwZ.trans eab, eab, hokZ, hcpO⟩
            obtain ⟨zW, zw, mkZ, hzW_def, hzW_w, hzw_eq, hWz, hcp⟩ := hchoose
            rw [hzw_eq] at hcp
            have hcpS := candPair_sound hcp hthr hz0 hzm hfrM
            rw [← hzW_def] at hcpS
            have haS : a.w ∈ S := hS_eq ▸ Finset.mem_insert_self _ _
            have hbS : b.w ∈ S := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have hused_ab : ∀ u ∈ S, usedS G.goal (.bi a.w b.w z :: L') u := by
              intro u hu
              rcases hab_xy with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · simpa [e1, e2] using hused u hu
              · have hu' := hused u hu
                simp only [usedS, Step.uses] at hu' ⊢
                rw [← e1, ← e2] at hu'; tauto
            have hlive := liveSet_bi_eq haS hbS hab_ne hfrS huz hused_ab (rest.map Wire.w).toFinset hS_eq
              (by simpa using ha_rest) (by simpa using hb_rest)
            have hcut_of : ∀ (ws' : List Wire), (∀ w ∈ ws', WireOK G w) →
                (ws'.map Wire.w).toFinset = liveSet G.goal (insert z S) L' →
                cutOK G.fullG t (unionP ws') (unionN ws') = true := by
              intro ws' hW' hS'
              have hr' : runS G.mask G.goal (ws'.map Wire.w).toFinset L' := by
                rw [hS']; exact runS_of_tightS L' _ (tightS_live L' (insert z S) ht').1
              cases t
              · have hc0 := cut0OK_of_runS hG hW' (by simpa using hnots') hr'
                rw [unionPN_eq] at hc0; exact hc0
              · have hc1 := cut1OK_of_runS hG hW' (by simp at hnots'; omega) hr'
                rw [unionPN_eq] at hc1; exact hc1
            have hcard_live_le : (liveSet G.goal (insert z S) L').card + (if t then 1 else 0) ≤ k3 + 3 := by
              have hl := (tightS_live L' (insert z S) ht').2; simp at hlen; omega
            have hrest_sub : (rest.map Wire.w).toFinset ⊆ S := by
              rw [← hS_eq]; intro u hu; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
            have hz_not_rest : z ∉ rest.map Wire.w := fun hm => hfrS (hrest_sub (List.mem_toFinset.mpr hm))
            have hz_ne_a : z ≠ a.w := fun e => hfrS (e ▸ haS)
            have hz_ne_b : z ≠ b.w := fun e => hfrS (e ▸ hbS)
            by_cases huA : usedS G.goal L' a.w <;> by_cases huB : usedS G.goal L' b.w
            ·
              set ws' := zW :: a :: b :: rest
              have hS' : (ws'.map Wire.w).toFinset = liveSet G.goal (insert z S) L' := by
                rw [hlive.2 true true (by simp [huA]) (by simp [huB])]
                ext u; simp [ws', hzW_w]
              have hnd' : (ws'.map Wire.w).Nodup := by
                simp only [ws', List.map_cons, List.nodup_cons, List.mem_cons, not_or, hzW_w]
                exact ⟨⟨hz_ne_a, hz_ne_b, hz_not_rest⟩, ⟨hab_ne, ha_rest⟩, hb_rest, hnd_rest⟩
              have hW' : ∀ w ∈ ws', WireOK G w := by
                intro w hw; simp only [ws', List.mem_cons] at hw
                rcases hw with rfl | rfl | rfl | hr; exact hWz; exact hWa; exact hWb; exact hWrest w hr
              have hcard' : ws'.length = (liveSet G.goal (insert z S) L').card := by
                rw [← hS', List.toFinset_card_of_nodup hnd', List.length_map]
              have hlen' : ws'.length = rest.length + 3 := by simp [ws']
              have he2 : 2 ≤ e := by omega
              have hrec' := hcpS.2.2.2 he2 (hcut_of ws' hW' hS')
              have htop' : zW.w = (Step.bi x y z).out ∧ ((a :: b :: rest).map Wire.w).toFinset ⊆ S :=
                ⟨hzW_w, by rw [← hS_eq]; simp⟩
              exact hstep_rec ws' t (e - 2) _ hrec' hW' hnd' hS' htop' (by omega) hnots'
            ·
              set ws' := zW :: a :: rest
              have hS' : (ws'.map Wire.w).toFinset = liveSet G.goal (insert z S) L' := by
                rw [hlive.2 true false (by simp [huA]) (by simp [huB])]
                ext u; simp [ws', hzW_w]
              have hnd' : (ws'.map Wire.w).Nodup := by
                simp only [ws', List.map_cons, List.nodup_cons, List.mem_cons, not_or, hzW_w]
                exact ⟨⟨hz_ne_a, hz_not_rest⟩, ha_rest, hnd_rest⟩
              have hW' : ∀ w ∈ ws', WireOK G w := by
                intro w hw; simp only [ws', List.mem_cons] at hw
                rcases hw with rfl | rfl | hr; exact hWz; exact hWa; exact hWrest w hr
              have hcard' : ws'.length = (liveSet G.goal (insert z S) L').card := by
                rw [← hS', List.toFinset_card_of_nodup hnd', List.length_map]
              have hlen' : ws'.length = rest.length + 2 := by simp [ws']
              have he1 : 1 ≤ e := by omega
              have hrec' := hcpS.2.1 he1 (hcut_of ws' hW' hS')
              have htop' : zW.w = (Step.bi x y z).out ∧ ((a :: rest).map Wire.w).toFinset ⊆ S := by
                refine ⟨hzW_w, ?_⟩
                intro u hu; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hu
                rcases hu with rfl | hr; exact haS; exact hrest_sub hr
              exact hstep_rec ws' t (e - 1) _ hrec' hW' hnd' hS' htop' (by omega) hnots'
            ·
              set ws' := zW :: b :: rest
              have hS' : (ws'.map Wire.w).toFinset = liveSet G.goal (insert z S) L' := by
                rw [hlive.2 false true (by simp [huA]) (by simp [huB])]
                ext u; simp [ws', hzW_w]
              have hnd' : (ws'.map Wire.w).Nodup := by
                simp only [ws', List.map_cons, List.nodup_cons, List.mem_cons, not_or, hzW_w]
                exact ⟨⟨hz_ne_b, hz_not_rest⟩, hb_rest, hnd_rest⟩
              have hW' : ∀ w ∈ ws', WireOK G w := by
                intro w hw; simp only [ws', List.mem_cons] at hw
                rcases hw with rfl | rfl | hr; exact hWz; exact hWb; exact hWrest w hr
              have hcard' : ws'.length = (liveSet G.goal (insert z S) L').card := by
                rw [← hS', List.toFinset_card_of_nodup hnd', List.length_map]
              have hlen' : ws'.length = rest.length + 2 := by simp [ws']
              have he1 : 1 ≤ e := by omega
              have hrec' := hcpS.2.2.1 he1 (hcut_of ws' hW' hS')
              have htop' : zW.w = (Step.bi x y z).out ∧ ((b :: rest).map Wire.w).toFinset ⊆ S := by
                refine ⟨hzW_w, ?_⟩
                intro u hu; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hu
                rcases hu with rfl | hr; exact hbS; exact hrest_sub hr
              exact hstep_rec ws' t (e - 1) _ hrec' hW' hnd' hS' htop' (by omega) hnots'
            ·
              set ws' := zW :: rest
              have hS' : (ws'.map Wire.w).toFinset = liveSet G.goal (insert z S) L' := by
                rw [hlive.2 false false (by simp [huA]) (by simp [huB])]
                ext u; simp [ws', hzW_w]
              have hnd' : (ws'.map Wire.w).Nodup := by
                simp only [ws', List.map_cons, List.nodup_cons, hzW_w]
                exact ⟨hz_not_rest, hnd_rest⟩
              have hW' : ∀ w ∈ ws', WireOK G w := by
                intro w hw; simp only [ws', List.mem_cons] at hw
                rcases hw with rfl | hr; exact hWz; exact hWrest w hr
              have hlen' : ws'.length = rest.length + 1 := by simp [ws']
              have hrec' := hcpS.1 (hcut_of ws' hW' hS')
              have htop' : zW.w = (Step.bi x y z).out ∧ (rest.map Wire.w).toFinset ⊆ S :=
                ⟨hzW_w, hrest_sub⟩
              exact hstep_rec ws' t e _ hrec' hW' hnd' hS' htop' (by omega) hnots'
          | un x z =>
            have htT : t = true := by
              cases t
              · simp [stepNots, Step.isNot] at hnots
              · rfl
            subst htT
            have hnots' : stepNots L' = 0 := by simp [stepNots, Step.isNot] at hnots; omega
            obtain ⟨⟨hxS, hz, hz0, hzm⟩, hfrS, huz, ht'⟩ := ht
            simp only [Step.out] at hfrS huz ht'
            have hxM : x ∈ ws.map Wire.w := List.mem_toFinset.mp hxS
            have hfrM : z ∉ ws.map Wire.w := fun hm => hfrS (List.mem_toFinset.mpr hm)
            have hun_ok := hbin_un.2 rfl
            unfold unRun at hun_ok
            have hfind : ∃ (a : Wire) (rest : List Wire) (thr : Nat),
                List.Perm (a :: rest) ws ∧ a.w = x ∧ thr ≤ z ∧
                candNot G e thr ws a (unionP rest) rest hist rec = true := by
              cases isRoot
              · cases ws with
                | nil => simp at hxM
                | cons h tl =>
                  dsimp only at hun_ok
                  cases hr1 : candNot G e 0 (h :: tl) h (unionP tl) tl hist rec
                  · rw [hr1] at hun_ok; cases hun_ok
                  · rw [hr1] at hun_ok; dsimp only at hun_ok
                    simp only [List.map_cons, List.mem_cons] at hxM
                    rcases hxM with rfl | hxt
                    · exact ⟨h, tl, 0, List.Perm.refl _, rfl, Nat.zero_le _, hr1⟩
                    · obtain ⟨a, ham, haw⟩ := List.mem_map.mp hxt
                      have hok_tl : (Step.un x z).ok G.mask (tl.map Wire.w).toFinset :=
                        ⟨List.mem_toFinset.mpr hxt, hz, hz0, hzm⟩
                      have hle : h.w ≤ z := hhead rfl (.un x z) (by simp) hok_tl
                      have hup1 : h.pR = unionP [h] := by simp [unionP]
                      rw [hup1] at hun_ok
                      obtain ⟨rest, hp, h1⟩ := notLoop_sound tl [h] hun_ok a ham
                      exact ⟨a, rest, h.w, hp, haw, hle, h1⟩
              · dsimp only at hun_ok
                obtain ⟨a, ham, haw⟩ := List.mem_map.mp hxM
                obtain ⟨rest, hp, h1⟩ := notLoop_sound ws [] hun_ok a ham
                exact ⟨a, rest, 0, hp, haw, Nat.zero_le _, h1⟩
            obtain ⟨a, rest, thr, hperm, haw, hthr, hcn⟩ := hfind
            have hWa : WireOK G a := hW a (hperm.subset (by simp))
            have hWrest : ∀ w ∈ rest, WireOK G w := fun w hw => hW w (hperm.subset (by simp [hw]))
            have hndP : (List.map Wire.w (a :: rest)).Nodup :=
              (hperm.map Wire.w).nodup_iff.mpr hnd
            simp only [List.map_cons, List.nodup_cons] at hndP
            obtain ⟨ha_rest, hnd_rest⟩ := hndP
            have hS_eq : insert a.w (rest.map Wire.w).toFinset = S := by
              ext u
              have hp_mem := (hperm.map Wire.w).mem_iff (a := u)
              simp only [S, List.mem_toFinset, Finset.mem_insert, List.map_cons, List.mem_cons] at hp_mem ⊢
              exact hp_mem
            have hlen_ws : ws.length = rest.length + 1 := by
              have := hperm.length_eq; simp at this; omega
            have hzx : Nat.xor G.mask a.w = z := by rw [haw]; exact hz.symm
            have hcnS := candNot_sound hcn (hzx.symm ▸ hthr) (hzx.symm ▸ hz0) (hzx.symm ▸ hzm) (hzx.symm ▸ hfrM)
            obtain ⟨hWz, hzW_w'⟩ := wireOK_notW hG hWa
            have hzW_w : (notW G a).w = z := hzW_w'.trans hzx
            set zW := notW G a
            have haS : a.w ∈ S := hS_eq ▸ Finset.mem_insert_self _ _
            have hrest_sub : (rest.map Wire.w).toFinset ⊆ S := by
              rw [← hS_eq]; intro u hu; exact Finset.mem_insert_of_mem hu
            have hz_not_rest : z ∉ rest.map Wire.w := fun hm => hfrS (hrest_sub (List.mem_toFinset.mpr hm))
            have hz_ne_a : z ≠ a.w := fun e => hfrS (e ▸ haS)
            have hused_a : ∀ u ∈ S, usedS G.goal (.un a.w z :: L') u := by
              intro u hu; simpa [haw] using hused u hu
            have hlive := liveSet_un_eq huz hused_a (rest.map Wire.w).toFinset hS_eq (by simpa using ha_rest)
            have hcut0_of : ∀ (ws' : List Wire), (∀ w ∈ ws', WireOK G w) →
                (ws'.map Wire.w).toFinset = liveSet G.goal (insert z S) L' →
                cut0OK G.fullG (unionP ws') = true := by
              intro ws' hW' hS'
              have hr' : runS G.mask G.goal (ws'.map Wire.w).toFinset L' := by
                rw [hS']; exact runS_of_tightS L' _ (tightS_live L' (insert z S) ht').1
              have hc0 := cut0OK_of_runS hG hW' hnots' hr'
              rw [unionPN_eq] at hc0; exact hc0
            have hcard_live_le : (liveSet G.goal (insert z S) L').card ≤ k3 + 3 := by
              have hl := (tightS_live L' (insert z S) ht').2; simp at hlen; omega
            by_cases huA : usedS G.goal L' a.w
            ·
              set ws' := zW :: a :: rest
              have hS' : (ws'.map Wire.w).toFinset = liveSet G.goal (insert z S) L' := by
                rw [hlive.2 true (by simp [huA])]
                ext u; simp [ws', hzW_w]
              have hnd' : (ws'.map Wire.w).Nodup := by
                simp only [ws', List.map_cons, List.nodup_cons, List.mem_cons, not_or, hzW_w]
                exact ⟨⟨hz_ne_a, hz_not_rest⟩, ha_rest, hnd_rest⟩
              have hW' : ∀ w ∈ ws', WireOK G w := by
                intro w hw; simp only [ws', List.mem_cons] at hw
                rcases hw with rfl | rfl | hr; exact hWz; exact hWa; exact hWrest w hr
              have hcard' : ws'.length = (liveSet G.goal (insert z S) L').card := by
                rw [← hS', List.toFinset_card_of_nodup hnd', List.length_map]
              have hlen' : ws'.length = rest.length + 2 := by simp [ws']
              have hsum' : ws.length + 1 + e = k3 + 4 := by simpa using hsum
              have he1 : 1 ≤ e := by omega
              have hrec' := hcnS.2 he1 (hcut0_of ws' hW' hS')
              have htop' : zW.w = (Step.un x z).out ∧ ((a :: rest).map Wire.w).toFinset ⊆ S :=
                ⟨hzW_w, by rw [← hS_eq]; simp⟩
              exact hstep_rec ws' false (e - 1) _ hrec' hW' hnd' hS' htop' (by simp at hsum ⊢; omega) (by simpa using hnots')
            ·
              set ws' := zW :: rest
              have hS' : (ws'.map Wire.w).toFinset = liveSet G.goal (insert z S) L' := by
                rw [hlive.2 false (by simp [huA])]
                ext u; simp [ws', hzW_w]
              have hnd' : (ws'.map Wire.w).Nodup := by
                simp only [ws', List.map_cons, List.nodup_cons, hzW_w]
                exact ⟨hz_not_rest, hnd_rest⟩
              have hW' : ∀ w ∈ ws', WireOK G w := by
                intro w hw; simp only [ws', List.mem_cons] at hw
                rcases hw with rfl | hr; exact hWz; exact hWrest w hr
              have hlen' : ws'.length = rest.length + 1 := by simp [ws']
              have hrec' := hcnS.1 (hcut0_of ws' hW' hS')
              have htop' : zW.w = (Step.un x z).out ∧ (rest.map Wire.w).toFinset ⊆ S :=
                ⟨hzW_w, hrest_sub⟩
              exact hstep_rec ws' false e _ hrec' hW' hnd' hS' htop' (by simp at hsum ⊢; omega) (by simpa using hnots')


def checkRootOne (G : Grid) (goal : Word) (bounds : List Bound) (K : Nat) (maxNot : Nat)
    (ws : List Wire) : Bool :=
  let n := ws.length
  let ok0 :=
    Bool.rec true
      (Bool.rec true (node G goal bounds K true false (K + 1 - n) ws [])
        (cut0OK G.fullG (unionP ws)))
      (Nat.ble n (K + 1))
  Bool.rec false
    (Bool.rec true
      (Bool.rec true
        (Bool.rec true (node G goal bounds K true true (K - n) ws [])
          (cut1OK G.fullG (unionP ws) (unionN ws)))
        (Nat.ble (n + 1) (K + 1)))
      (Nat.ble 1 maxNot))
    ok0

def checkRoots (G : Grid) (goal : Word) (bounds : List Bound) (K : Nat) (maxNot : Nat) :
    List Wire → List Wire → Nat → Bool
  | [], acc, _ => checkRootOne G goal bounds K maxNot acc
  | w :: rest, acc, n =>
    let rSkip := checkRoots G goal bounds K maxNot rest acc n
    Bool.rec false
      (Bool.rec true
        (checkRoots G goal bounds K maxNot rest (w :: acc) (n + 1))
        (Nat.ble (n + 1) (K + 1)))
      rSkip

theorem checkRoots_sound {G : Grid} {goal : Word} {bounds : List Bound} {K maxNot : Nat} :
    ∀ (rem acc : List Wire),
      checkRoots G goal bounds K maxNot rem acc acc.length = true →
      ∀ sub : List Wire, sub.Sublist rem → (sub.reverse ++ acc).length ≤ K + 1 →
        checkRootOne G goal bounds K maxNot (sub.reverse ++ acc) = true
  | [], acc, h, sub, hsub, _ => by
    have hs : sub = [] := List.sublist_nil.mp hsub
    subst hs; simpa [checkRoots] using h
  | w :: rest, acc, h, sub, hsub, hlen => by
    unfold checkRoots at h; dsimp only at h
    cases hrS : checkRoots G goal bounds K maxNot rest acc acc.length
    · rw [hrS] at h; cases h
    · rw [hrS] at h; dsimp only at h
      cases hsub with
      | cons _ hsub' =>
        exact checkRoots_sound rest acc hrS sub hsub' hlen
      | cons_cons _ hsub' =>
        rename_i sub'
        have hlen' : (sub'.reverse ++ (w :: acc)).length ≤ K + 1 := by
          simpa [List.reverse_cons, List.append_assoc] using hlen
        have hacc1 : (w :: acc).length ≤ K + 1 := by simp at hlen' ⊢; omega
        have hble : Nat.ble (acc.length + 1) (K + 1) = true := Nat.ble_eq.mpr (by simpa using hacc1)
        rw [hble] at h; dsimp only at h
        have hr := checkRoots_sound rest (w :: acc) (by simpa [List.length_cons] using h) sub' hsub' hlen'
        simpa [List.reverse_cons, List.append_assoc] using hr

def buildOAll : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.lor (buildOAll n) (1 <<< (16 * n))

def buildOS : List Nat → Nat → Word → Nat
  | [], _, _ => 0
  | p :: ps, r, w =>
    Nat.lor (if w.testBit p then 1 <<< (16 * r) else 0) (buildOS ps (r + 1) w)

def buildZM : List Nat → Nat → Word → Nat
  | [], _, _ => 0
  | q :: qs, c, w =>
    Nat.lor (if w.testBit q then 1 <<< c else 0) (buildZM qs (c + 1) w)

def mkGrid (mask goal : Word) (ones zeros : List Nat) : Grid :=
  let oAll := buildOAll ones.length
  let zAll := fullMask zeros.length
  let fullG := Nat.land (colSpread16 oAll) (rowSpread16 zAll)
  ⟨mask, goal, ones, zeros, oAll, zAll, fullG⟩

def mkInitWire (G : Grid) (w : Word) : Wire :=
  mkWire G w (buildOS G.ones 0 w) (buildZM G.zeros 0 w)

theorem buildOAll_bit (n : Nat) (hn : n ≤ 16) (k : Nat) :
    (buildOAll n).testBit k = (decide (k < 256) && decide (k % 16 = 0) && decide (k / 16 < n)) := by
  induction n with
  | zero => simp [buildOAll]
  | succ m ih =>
    unfold buildOAll
    change ((buildOAll m) ||| (1 <<< (16 * m))).testBit k = _
    rw [Nat.testBit_or, ih (by omega), Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h1 : k < 256 <;> by_cases h2 : k % 16 = 0 <;> by_cases h3 : k / 16 < m <;>
      by_cases h4 : 16 * m = k <;> simp [h1, h2, h3, h4] <;> omega

theorem buildOS_bit (ps : List Nat) (w : Word) :
    ∀ (r : Nat), r + ps.length ≤ 16 → ∀ k,
      (buildOS ps r w).testBit k =
        (decide (k < 256) && decide (k % 16 = 0) && decide (r ≤ k / 16) &&
         decide (k / 16 < r + ps.length) && w.testBit (ps.getD (k / 16 - r) 0)) := by
  induction ps with
  | nil =>
    intro r _ k; simp only [buildOS, Nat.zero_testBit, List.length_nil, Nat.add_zero]
    by_cases h1 : r ≤ k / 16 <;> by_cases h2 : k / 16 < r <;> simp [h1, h2]; omega
  | cons p ps ih =>
    intro r hr k
    unfold buildOS
    change ((if w.testBit p then 1 <<< (16 * r) else 0) ||| buildOS ps (r + 1) w).testBit k = _
    rw [Nat.testBit_or, ih (r + 1) (by simp at hr; omega) k]
    by_cases he : k = 16 * r
    · subst he
      have h1 : 16 * r < 256 := by simp at hr; omega
      have h2 : (16 * r) % 16 = 0 := by omega
      have h3 : (16 * r) / 16 = r := by omega
      have h4 : ¬ (r + 1 ≤ r) := by omega
      have h5 : r < r + (p :: ps).length := by simp
      simp [h1, h2, h3, h4]
      cases hw : w.testBit p <;> simp [Nat.shiftLeft_eq]
    · have hbit0 : (if w.testBit p then 1 <<< (16 * r) else 0).testBit k = false := by
        cases w.testBit p
        · simp
        · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]; omega
      rw [hbit0, Bool.false_or]
      by_cases h1 : k < 256 <;> by_cases h2 : k % 16 = 0
      · by_cases h3 : r + 1 ≤ k / 16
        · have h3' : r ≤ k / 16 := by omega
          have hidx : k / 16 - r = (k / 16 - (r + 1)) + 1 := by omega
          have hget : (p :: ps).getD (k / 16 - r) 0 = ps.getD (k / 16 - (r + 1)) 0 := by
            rw [hidx]; rfl
          have hlen_eq : r + 1 + ps.length = r + (p :: ps).length := by simp; omega
          rw [hget, hlen_eq]; simp [h1, h2, h3, h3']
        · have h3' : ¬ (r ≤ k / 16) := by omega
          simp [h1, h2, h3, h3']
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]

theorem buildZM_bit (qs : List Nat) (w : Word) :
    ∀ (c : Nat), ∀ k,
      (buildZM qs c w).testBit k =
        (decide (c ≤ k) && decide (k < c + qs.length) && w.testBit (qs.getD (k - c) 0)) := by
  induction qs with
  | nil =>
    intro c k; simp only [buildZM, Nat.zero_testBit, List.length_nil, Nat.add_zero]
    by_cases h1 : c ≤ k <;> by_cases h2 : k < c <;> simp [h1, h2]; omega
  | cons q qs ih =>
    intro c k
    unfold buildZM
    change ((if w.testBit q then 1 <<< c else 0) ||| buildZM qs (c + 1) w).testBit k = _
    rw [Nat.testBit_or, ih (c + 1) k]
    by_cases he : k = c
    · rw [he]
      have h1 : ¬ (c + 1 ≤ c) := by omega
      have h2 : c < c + (q :: qs).length := by simp
      simp [h1]
      cases hw : w.testBit q <;> simp [Nat.shiftLeft_eq]
    · have hbit0 : (if w.testBit q then 1 <<< c else 0).testBit k = false := by
        cases w.testBit q
        · simp
        · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]; omega
      rw [hbit0, Bool.false_or]
      by_cases h1 : c + 1 ≤ k
      · have h1' : c ≤ k := by omega
        have hidx : k - c = (k - (c + 1)) + 1 := by omega
        have hget : (q :: qs).getD (k - c) 0 = qs.getD (k - (c + 1)) 0 := by rw [hidx]; rfl
        have hlen_eq : c + 1 + qs.length = c + (q :: qs).length := by simp; omega
        rw [hget, hlen_eq]; simp [h1, h1']
      · have h1' : ¬ (c ≤ k) := by omega
        simp [h1, h1']

theorem gridOK_mkGrid {mask goal : Word} {ones zeros : List Nat}
    (hO : ones.length ≤ 16) (hZ : zeros.length ≤ 16)
    (h0 : goal ≠ 0) (hm : goal ≠ mask) (hM : Masked mask goal)
    (hOnes : ones.all (fun p => mask.testBit p && goal.testBit p) = true)
    (hZeros : zeros.all (fun q => mask.testBit q && !goal.testBit q) = true) :
    GridOK (mkGrid mask goal ones zeros) := by
  have ho_all : ∀ k, (buildOAll ones.length).testBit k =
      (decide (k < 256) && decide (k % 16 = 0) && decide (k / 16 < ones.length)) :=
    buildOAll_bit ones.length hO
  have hz_all : ∀ k, (fullMask zeros.length).testBit k = decide (k < zeros.length) := fun k => by
    simp [fullMask, Nat.testBit_two_pow_sub_one]
  refine ⟨hO, hZ, h0, hm, hM, ?_, ?_, ho_all, hz_all, ?_⟩
  · intro p hp
    have h := List.all_eq_true.mp hOnes p hp
    simpa [mkGrid, Bool.and_eq_true] using h
  · intro q hq
    have h := List.all_eq_true.mp hZeros q hq
    simpa [mkGrid, Bool.and_eq_true] using h
  · intro k
    change (colSpread16 (buildOAll ones.length) &&& rowSpread16 (fullMask zeros.length)).testBit k = _
    have ho_nil : ∀ i, (i ≥ 256 ∨ i % 16 ≠ 0) → (buildOAll ones.length).testBit i = false := by
      intro i hi; rw [ho_all i]
      rcases hi with h1 | h2
      · have hlt : ¬ (i < 256) := by omega
        simp [hlt]
      · simp [h2]
    have hz_nil : ∀ i, i ≥ 16 → (fullMask zeros.length).testBit i = false := by
      intro i hi; rw [hz_all i]
      have hlt : ¬ (i < zeros.length) := by omega
      simp [hlt]
    rw [Nat.testBit_and, colSpread16_bit _ ho_nil, rowSpread16_bit _ hz_nil]
    rw [ho_all (16 * (k / 16)), hz_all (k % 16)]
    by_cases hk : k < 256
    · have h1 : 16 * (k / 16) < 256 := by omega
      have h2 : (16 * (k / 16)) % 16 = 0 := by omega
      have h3 : (16 * (k / 16)) / 16 = k / 16 := by omega
      simp [mkGrid, hk, h1, h2, h3]
      rfl
    · simp [mkGrid, hk]

theorem wireOK_mkInitWire {G : Grid} (hG : GridOK G) {w : Word} (hm : Masked G.mask w) :
    WireOK G (mkInitWire G w) ∧ (mkInitWire G w).w = w := by
  unfold mkInitWire
  apply wireOK_mkWire hG hm
  · intro k; rw [buildOS_bit G.ones w 0 (by simpa using hG.1) k]; simp
  · intro k; rw [buildZM_bit G.zeros w 0 k]; simp

def checkRootsTop (G : Grid) (goal : Word) (bounds : List Bound) (K : Nat) (maxNot : Nat)
    (initW : List Wire) : Bool :=
  forceGrid G fun G' => forceWires initW fun ws' => checkRoots G' goal bounds K maxNot ws' [] 0

theorem checkRootsTop_eq (G : Grid) (goal : Word) (bounds : List Bound) (K : Nat) (maxNot : Nat)
    (initW : List Wire) :
    checkRootsTop G goal bounds K maxNot initW = checkRoots G goal bounds K maxNot initW [] 0 := by
  unfold checkRootsTop; rw [forceGrid_eq, forceWires_eq]

def runW (G : Grid) (W : List Wire) (f : Grid → List Wire → Bool) : Bool :=
  forceGrid G fun G' => forceWires W fun W' => f G' W'

theorem unforce {G : Grid} {W : List Wire} {f : Grid → List Wire → Bool}
    (h : PLift (runW G W f = true)) : f G W = true := by
  have h' := h.down; unfold runW at h'; rwa [forceGrid_eq, forceWires_eq] at h'

theorem boolRec_true_of {b r : Bool} (h : r = true) : Bool.rec true r b = true := by
  cases b <;> simp [h]

theorem checkRootOne_t0_of {G : Grid} {goal : Word} {bounds : List Bound} {K : Nat} {ws : List Wire}
    (h : node G goal bounds K true false (K + 1 - ws.length) ws [] = true) :
    (Bool.rec true
      (Bool.rec true (node G goal bounds K true false (K + 1 - ws.length) ws [])
        (cut0OK G.fullG (unionP ws)))
      (Nat.ble ws.length (K + 1))) = true := by
  exact boolRec_true_of (boolRec_true_of h)

theorem checkRootOne_t1_of {G : Grid} {goal : Word} {bounds : List Bound} {K maxNot : Nat} {ws : List Wire}
    (h : node G goal bounds K true true (K - ws.length) ws [] = true) :
    (Bool.rec true
      (Bool.rec true
        (Bool.rec true (node G goal bounds K true true (K - ws.length) ws [])
          (cut1OK G.fullG (unionP ws) (unionN ws)))
        (Nat.ble (ws.length + 1) (K + 1)))
      (Nat.ble 1 maxNot)) = true := by
  exact boolRec_true_of (boolRec_true_of (boolRec_true_of h))

theorem checkRoots_split {G : Grid} {goal : Word} {bounds : List Bound} {K maxNot : Nat}
    {w : Wire} {rest acc : List Wire} {n : Nat}
    (h0 : checkRoots G goal bounds K maxNot rest acc n = true)
    (h1 : Nat.ble (n + 1) (K + 1) = true → checkRoots G goal bounds K maxNot rest (w :: acc) (n + 1) = true) :
    checkRoots G goal bounds K maxNot (w :: rest) acc n = true := by
  unfold checkRoots; rw [h0]; cases hb : Nat.ble (n + 1) (K + 1); rfl; exact h1 hb

theorem checkRootOne_split {G : Grid} {goal : Word} {bounds : List Bound} {K maxNot : Nat}
    {ws : List Wire}
    (h0 : (Bool.rec true
      (Bool.rec true (node G goal bounds K true false (K + 1 - ws.length) ws [])
        (cut0OK G.fullG (unionP ws)))
      (Nat.ble ws.length (K + 1))) = true)
    (h1 : (Bool.rec true
      (Bool.rec true
        (Bool.rec true (node G goal bounds K true true (K - ws.length) ws [])
          (cut1OK G.fullG (unionP ws) (unionN ws)))
        (Nat.ble (ws.length + 1) (K + 1)))
      (Nat.ble 1 maxNot)) = true) :
    checkRootOne G goal bounds K maxNot ws = true := by
  unfold checkRootOne; dsimp only; rw [h0]; exact h1

theorem node_top_split {G : Grid} {goal : Word} {bounds : List Bound} {k e : Nat}
    {t : Bool} {ws : List Wire}
    (hns : ¬ (t = false ∧ ∃ w, ws = [w]))
    (hbin : outerK G t e 0 ws [] (node G goal bounds (k + 2) false) ws 0 0 [] = true)
    (hun : t = true → notLoop G e 0 ws [] (node G goal bounds (k + 2) false) ws 0 [] = true) :
    node G goal bounds (k + 3) true t e ws [] = true := by
  unfold node
  have hnb : nodeBody G goal bounds (k + 3) true t e ws [] (node G goal bounds (k + 2) false) = true := by
    unfold nodeBody
    cases Bool.rec (motive := fun _ => Bool) true (kwOK G t ws) (Nat.beq e 0)
    · rfl
    · cases knownClosesW goal bounds (k + 3) t ws []
      · simp only [binRun, hbin]
        cases t
        · rfl
        · simp only [unRun]; exact hun rfl
      · rfl
  cases t
  · cases ws with
    | nil => exact hnb
    | cons w ws' =>
      cases ws' with
      | nil => exact absurd ⟨rfl, w, rfl⟩ hns
      | cons _ _ => exact hnb
  · exact hnb

theorem outerK_split {G : Grid} {t : Bool} {e thr : Nat} {ws : List Wire}
    {hist : List HistEntry} {rec : Bool → Nat → List Wire → List HistEntry → Bool}
    {a : Wire} {post pre : List Wire} {accP accN : Nat}
    (h1 : innerK G t e thr ws a hist rec post accP accN pre = true)
    (h2 : outerK G t e thr ws hist rec post (Nat.lor accP a.pR) (Nat.lor accN a.nR) (a :: pre) = true) :
    outerK G t e thr ws hist rec (a :: post) accP accN pre = true := by
  unfold outerK; rw [h1]; exact h2

theorem innerK_split {G : Grid} {t : Bool} {e thr : Nat} {ws : List Wire} {a : Wire}
    {hist : List HistEntry} {rec : Bool → Nat → List Wire → List HistEntry → Bool}
    {b : Wire} {post pre : List Wire} {accP accN : Nat}
    (h1 : candPair G t e thr ws a b (Nat.lor accP (unionP post)) (Nat.lor accN (unionN post)) (revK pre post) hist rec (Nat.land a.w b.w) (fun _ => andW G a b) = true)
    (h2 : candPair G t e thr ws a b (Nat.lor accP (unionP post)) (Nat.lor accN (unionN post)) (revK pre post) hist rec (Nat.lor a.w b.w) (fun _ => orW G a b) = true)
    (h3 : innerK G t e thr ws a hist rec post (Nat.lor accP b.pR) (Nat.lor accN b.nR) (b :: pre) = true) :
    innerK G t e thr ws a hist rec (b :: post) accP accN pre = true := by
  unfold innerK; dsimp only; rw [h1, h2]; exact h3

theorem notLoop_split {G : Grid} {e thr : Nat} {ws : List Wire}
    {hist : List HistEntry} {rec : Bool → Nat → List Wire → List HistEntry → Bool}
    {a : Wire} {post pre : List Wire} {accP : Nat}
    (h1 : candNot G e thr ws a (Nat.lor accP (unionP post)) (revK pre post) hist rec = true)
    (h2 : notLoop G e thr ws hist rec post (Nat.lor accP a.pR) (a :: pre) = true) :
    notLoop G e thr ws hist rec (a :: post) accP pre = true := by
  unfold notLoop; dsimp only; rw [h1]; exact h2

theorem lowerSearch {mask goal : Word} {stock : List Word} {ones zeros : List Nat}
    {bounds : List Bound} {maxNot minK : Nat}
    (hmin : 1 ≤ minK) (hMaxNot : maxNot ≤ 1)
    (hG : GridOK (mkGrid mask goal ones zeros))
    (hK : Known bounds)
    (hSub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hStockMask : stock.all (fun w => Nat.beq (Nat.land w mask) w) = true)
    (hStockNodup : stock.Nodup)
    (hRoots : checkRootsTop (mkGrid mask goal ones zeros) goal bounds (minK - 1) maxNot
      (stock.map (mkInitWire (mkGrid mask goal ones zeros))) = true) :
    Lower mask stock goal maxNot minK := by
  rw [checkRootsTop_eq] at hRoots
  intro vs hbuilds hnots hav
  by_contra hlt
  have hle : vs.length ≤ minK - 1 := by omega
  set G := mkGrid mask goal ones zeros
  have hStockM : ∀ w ∈ stock, Masked mask w := by
    intro w hw
    have h := List.all_eq_true.mp hStockMask w hw
    exact Nat.eq_of_beq_eq_true h
  have hStockM' : ∀ w ∈ stock.toFinset, Masked mask w := fun w hw => hStockM w (List.mem_toFinset.mp hw)
  obtain ⟨L0, hlen0, hnots0, hrun0⟩ := runS_from_wordBuilds_aux hStockM'
    (fun w hw => Or.inr (Or.inr (List.mem_toFinset.mpr hw))) ⟨hG.2.2.1, hG.2.2.2.1⟩ hbuilds hav
  obtain ⟨L1, hlen1, hnots1, ht1⟩ := tightenS L0 stock.toFinset hrun0
  obtain ⟨L, hlen2, hnots2, ht2, hnorm2⟩ := sort_normal_tightS L1 stock.toFinset ht1
  have hLlen : L.length ≤ minK - 1 := by omega
  have hLnots : stepNots L ≤ maxNot := by omega
  set S := liveSet G.goal stock.toFinset L
  have hS_sub : S ⊆ stock.toFinset := Finset.filter_subset _ _
  have htS : tightS mask G.goal S L := (tightS_live L stock.toFinset ht2).1
  have hS_card : S.card + stepNots L ≤ L.length + 1 := (tightS_live L stock.toFinset ht2).2
  have hnormS := normalS_sub L _ _ hS_sub hnorm2
  have husedS : ∀ x ∈ S, usedS G.goal L x := fun _ hx => liveSet_used hx
  set initW := stock.map (mkInitWire G)
  have hinitW_w : initW.map Wire.w = stock := by
    simp only [initW, List.map_map]
    have hcomp : ∀ w ∈ stock, (mkInitWire G w).w = w := fun w hw => (wireOK_mkInitWire hG (hStockM w hw)).2
    have := List.map_congr_left (f := Wire.w ∘ mkInitWire G) (g := id) (fun w hw => hcomp w hw)
    simpa using this
  have hinitW_ok : ∀ x ∈ initW, WireOK G x := by
    intro x hx
    obtain ⟨w, hws, rfl⟩ := List.mem_map.mp hx
    exact (wireOK_mkInitWire hG (hStockM w hws)).1
  set sub := initW.filter (fun x => decide (x.w ∈ S))
  have hsub_sl : sub.Sublist initW := List.filter_sublist
  set ws := sub.reverse
  have hws_ok : ∀ x ∈ ws, WireOK G x := fun x hx =>
    hinitW_ok x (hsub_sl.subset (List.mem_reverse.mp hx))
  have hws_nd : (ws.map Wire.w).Nodup := by
    have hnd_init : (initW.map Wire.w).Nodup := by rwa [hinitW_w]
    have hnd_sub : (sub.map Wire.w).Nodup := (hsub_sl.map Wire.w).nodup hnd_init
    simpa [ws, List.map_reverse] using hnd_sub
  have hws_S : (ws.map Wire.w).toFinset = S := by
    ext u
    simp only [ws, List.map_reverse, List.toFinset_reverse, List.mem_toFinset, List.mem_map,
      sub, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ⟨_, hxS⟩, rfl⟩; exact hxS
    · intro hu
      have hu_st : u ∈ stock := List.mem_toFinset.mp (hS_sub hu)
      have hu_init : u ∈ initW.map Wire.w := by rwa [hinitW_w]
      obtain ⟨x, hx, hxw⟩ := List.mem_map.mp hu_init
      exact ⟨x, ⟨hx, hxw.symm ▸ hu⟩, hxw⟩
  have hws_len : ws.length = S.card := by
    rw [← hws_S, List.toFinset_card_of_nodup hws_nd, List.length_map]
  have hws_le : (sub.reverse ++ []).length ≤ (minK - 1) + 1 := by
    simp only [List.append_nil]; change ws.length ≤ (minK - 1) + 1; omega
  have hroot := checkRoots_sound initW [] hRoots sub hsub_sl hws_le
  simp only [List.append_nil] at hroot
  unfold checkRootOne at hroot; dsimp only at hroot
  have hble0 : Nat.ble ws.length ((minK - 1) + 1) = true := Nat.ble_eq.mpr (by omega)
  rw [hble0] at hroot; dsimp only at hroot
  have hok0_1 :
      (Bool.rec (motive := fun _ => Bool) true (node G goal bounds (minK - 1) true false ((minK - 1) + 1 - ws.length) ws [])
        (cut0OK G.fullG (unionP ws))) = true ∧
      (1 ≤ maxNot → ws.length + 1 ≤ (minK - 1) + 1 →
        (Bool.rec (motive := fun _ => Bool) true (node G goal bounds (minK - 1) true true ((minK - 1) - ws.length) ws [])
          (cut1OK G.fullG (unionP ws) (unionN ws))) = true) := by
    cases h0 : (Bool.rec (motive := fun _ => Bool) true (node G goal bounds (minK - 1) true false ((minK - 1) + 1 - ws.length) ws [])
        (cut0OK G.fullG (unionP ws)))
    · rw [h0] at hroot; cases hroot
    · rw [h0] at hroot; dsimp only at hroot
      refine ⟨rfl, fun h1 h2 => ?_⟩
      rw [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2] at hroot
      exact hroot
  by_cases hn0 : stepNots L = 0
  · have hc0 := cut0OK_of_runS hG hws_ok hn0 (runS_of_tightS L _ (hws_S.symm ▸ htS))
    rw [unionPN_eq] at hc0
    have hnd0 := hok0_1.1; rw [hc0] at hnd0
    exact node_sound hG hK hSub (minK - 1) true false ((minK - 1) + 1 - ws.length) ws [] hnd0
      hws_ok hws_nd (by simp; omega) L hLlen (by simpa using hn0)
      (hws_S.symm ▸ htS) (hws_S.symm ▸ hnormS) (hws_S.symm ▸ husedS) (fun h => by cases h)
  · have hn1 : stepNots L = 1 := by omega
    have hc1 := cut1OK_of_runS hG hws_ok (by omega) (runS_of_tightS L _ (hws_S.symm ▸ htS))
    rw [unionPN_eq] at hc1
    have hnd1 := hok0_1.2 (by omega) (by omega); rw [hc1] at hnd1
    exact node_sound hG hK hSub (minK - 1) true true ((minK - 1) - ws.length) ws [] hnd1
      hws_ok hws_nd (by simp; omega) L hLlen (by simpa using hn1)
      (hws_S.symm ▸ htS) (hws_S.symm ▸ hnormS) (hws_S.symm ▸ husedS) (fun h => by cases h)


theorem lowerRestrictFromTight {mask cut goal bgoal : Word} {stock : List Word} {maxNot lb : Nat}
    (hb : Lower cut stock bgoal maxNot lb)
    (hsub : mask &&& cut = cut)
    (hbg : goal &&& cut = bgoal)
    (hgz : bgoal ≠ 0) (hgc : bgoal ≠ cut)
    {S : Finset Word} {L : List Step}
    (hnots : stepNots L ≤ maxNot)
    (ht : tightS mask goal S L)
    (hused : ∀ x ∈ S, usedS goal L x)
    (hsup : ∀ x ∈ S, AvailableWord cut stock (x &&& cut)) :
    lb + (flatSet cut S).card ≤ L.length := by
  have hpn : ¬ maskedFlat cut goal := by
    unfold maskedFlat; rw [hbg]; exact fun h => h.elim hgz hgc
  obtain ⟨vs, hlen, hn, hbd, hav⟩ := maskedBuildS hsub hpn L S stock ht hused hsup
  rw [hbg] at hav
  have hmin := hb vs hbd (by omega) hav
  omega

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  match g.op with
  | .and => (g.inputs.map fun k => bank.getD k 0).foldr (· &&& ·) (BitVec.allOnes rows)
  | .or => (g.inputs.map fun k => bank.getD k 0).foldr (· ||| ·) 0
  | .not => match g.inputs with
    | [] => BitVec.allOnes rows
    | k :: _ => ~~~ (bank.getD k 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact hcsGetDBit bank i.val k
  · cases ins with
    | nil => simp [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, i.isLt]
    | cons k _ =>
      simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
        decide_true, Bool.true_and, List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem bitVec_toNat_not_eq {rows : Nat} (x : BitVec rows) :
    (~~~ x).toNat = fullMask rows ^^^ x.toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_not, Nat.testBit_xor, fullMask, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rows
  · rw [BitVec.testBit_toNat]
    simp only [hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> rfl
  · have hge : x.toNat.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hge]

theorem toNatAvailable {rows : Nat} (bank : List (BitVec rows)) (k : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD k 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[k]? with
  | none => exact Or.inl rfl
  | some v => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

theorem gateOfAvailable {mask : Word} {bank : List Word} {w : Word}
    (h : AvailableWord mask bank w) : GateWord mask bank false w :=
  ⟨w, w, h, h, Or.inl (Nat.and_self w).symm⟩

def isNotOp : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | .not => true
  | _ => false

theorem isNotOp_eq_decide (op : PEqualNP.CircuitLowerBounds.GateOp)
    (inst : Decidable (op = PEqualNP.CircuitLowerBounds.GateOp.not)) :
    isNotOp op = @decide (op = PEqualNP.CircuitLowerBounds.GateOp.not) inst := by
  cases op <;> cases inst <;> simp [isNotOp] at *

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (isNotOp g.op) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil =>
      refine ⟨0, zeroAv, ?_⟩
      simp [hcsGateVal, fullMask]
    | cons k _ =>
      exact ⟨(bank.getD k 0).toNat, toNatAvailable bank k,
        by simpa [hcsGateVal] using bitVec_toNat_not_eq (bank.getD k 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs : List (Word × Bool),
      vs.length = gs.length ∧
      notsOf vs = (gs.filter fun g => isNotOp g.op).length ∧
      WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs.map Prod.fst ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, hn, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨(v.toNat, isNotOp g.op) :: xs, by simp [len], ?_,
      ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · simp only [notsOf, List.filter_cons]
      cases isNotOp g.op <;> simp [hn]
      omega
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem promLower (raw : List (BitVec 36)) (goal : BitVec 36) (maxNot minK : Nat) (A : Fin 6 → Fin 6 → Bool)
    (hRaw : ∀ u v : Fin 6, raw.map (fun w => w.getLsbD (6 * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ u v : Fin 6, goal.getLsbD (6 * u.val + v.val) = A u v)
    (claim : Lower (fullMask 36) (raw.map BitVec.toNat) goal.toNat maxNot minK)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hnot : PEqualNP.NotBracket.notCount C ≤ maxNot)
    (hrep : PEqualNP.Represents.Represents A C) : minK ≤ C.size := by
  obtain ⟨vs, len, hn, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let u : Fin 6 := ⟨j / 6, by omega⟩
    let v : Fin 6 := ⟨j % 6, by omega⟩
    have e : 6 * u.val + v.val = j := by show 6 * (j / 6) + j % 6 = j; omega
    have hbank := hRaw u v; rw [e] at hbank
    have hfg := hGoal u v; rw [e] at hfg
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj : (C.wires (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v := hrep u v
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask 36) (vs.map Prod.fst ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have hn' : notsOf vs ≤ maxNot := by
    rw [hn]
    have hfl : (C.gates.filter fun g => isNotOp g.op).length = PEqualNP.NotBracket.notCount C := by
      unfold PEqualNP.NotBracket.notCount
      congr 1; apply List.filter_congr; intro g _; exact isNotOp_eq_decide g.op _
    rw [hfl]; exact hnot
  have lb := claim vs built hn' av
  have hs : C.gates.length = C.size := rfl
  omega

def witC : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [14, 12]⟩,
    ⟨.or, [2, 9]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [18, 15]⟩,
    ⟨.or, [3, 4]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [20, 19]⟩, ⟨.or, [22, 5]⟩,
    ⟨.not, [23]⟩, ⟨.or, [24, 21]⟩], 25⟩

def b01_3x4_r134_mask : Word := 494143296
def b01_3x4_r134_goal : Word := 86246912
def b01_3x4_r134_stock : List Word := [1856, 7602176, 486539264, 17039424, 68157696, 136315392, 272630784]
def b01_3x4_r134_ones : List Nat := [9, 10, 18, 21, 24, 26]
def b01_3x4_r134_zeros : List Nat := [6, 8, 20, 22, 27, 28]
def b01_3x4_r134_B : Bound := (b01_3x4_r134_mask, b01_3x4_r134_stock, 1, 8, b01_3x4_r134_goal)
def b01_3x4_r134_deps : List Bound := []
def b01_3x4_r134_G : Grid := mkGrid b01_3x4_r134_mask b01_3x4_r134_goal b01_3x4_r134_ones b01_3x4_r134_zeros
def b01_3x4_r134_W : List Wire := b01_3x4_r134_stock.map (mkInitWire b01_3x4_r134_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b01_3x4_r134_c0 : PLift (checkRootsTop b01_3x4_r134_G b01_3x4_r134_goal b01_3x4_r134_deps 7 1 b01_3x4_r134_W = true) :=
  ⟨by decide +kernel⟩
theorem b01_3x4_r134_L : Lower b01_3x4_r134_mask b01_3x4_r134_stock b01_3x4_r134_goal 1 8 := by
  apply lowerSearch (ones := b01_3x4_r134_ones) (zeros := b01_3x4_r134_zeros) (bounds := b01_3x4_r134_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b01_3x4_r134_c0.down

def b02_3x4_r124_mask : Word := 486659904
def b02_3x4_r124_goal : Word := 83936768
def b02_3x4_r124_stock : List Word := [1856, 118784, 486539264, 16781376, 67125504, 134251008, 268502016]
def b02_3x4_r124_ones : List Nat := [9, 10, 14, 15, 24, 26]
def b02_3x4_r124_zeros : List Nat := [6, 8, 12, 16, 27, 28]
def b02_3x4_r124_B : Bound := (b02_3x4_r124_mask, b02_3x4_r124_stock, 1, 8, b02_3x4_r124_goal)
def b02_3x4_r124_deps : List Bound := []
def b02_3x4_r124_G : Grid := mkGrid b02_3x4_r124_mask b02_3x4_r124_goal b02_3x4_r124_ones b02_3x4_r124_zeros
def b02_3x4_r124_W : List Wire := b02_3x4_r124_stock.map (mkInitWire b02_3x4_r124_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b02_3x4_r124_c0 : PLift (checkRootsTop b02_3x4_r124_G b02_3x4_r124_goal b02_3x4_r124_deps 7 1 b02_3x4_r124_W = true) :=
  ⟨by decide +kernel⟩
theorem b02_3x4_r124_L : Lower b02_3x4_r124_mask b02_3x4_r124_stock b02_3x4_r124_goal 1 8 := by
  apply lowerSearch (ones := b02_3x4_r124_ones) (zeros := b02_3x4_r124_zeros) (bounds := b02_3x4_r124_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b02_3x4_r124_c0.down

def b03_4x3_c023_mask : Word := 221565760
def b03_4x3_c023_goal : Word := 86295040
def b03_4x3_c023_stock : List Word := [832, 53248, 3407872, 218103808, 17043520, 68174080, 136348160]
def b03_4x3_c023_ones : List Nat := [9, 14, 15, 18, 21, 24, 26]
def b03_4x3_c023_zeros : List Nat := [6, 8, 12, 20, 27]
def b03_4x3_c023_B : Bound := (b03_4x3_c023_mask, b03_4x3_c023_stock, 1, 7, b03_4x3_c023_goal)
def b03_4x3_c023_deps : List Bound := []
def b03_4x3_c023_G : Grid := mkGrid b03_4x3_c023_mask b03_4x3_c023_goal b03_4x3_c023_ones b03_4x3_c023_zeros
def b03_4x3_c023_W : List Wire := b03_4x3_c023_stock.map (mkInitWire b03_4x3_c023_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b03_4x3_c023_c0 : PLift (checkRootsTop b03_4x3_c023_G b03_4x3_c023_goal b03_4x3_c023_deps 6 1 b03_4x3_c023_W = true) :=
  ⟨by decide +kernel⟩
theorem b03_4x3_c023_L : Lower b03_4x3_c023_mask b03_4x3_c023_stock b03_4x3_c023_goal 1 7 := by
  apply lowerSearch (ones := b03_4x3_c023_ones) (zeros := b03_4x3_c023_zeros) (bounds := b03_4x3_c023_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b03_4x3_c023_c0.down

def b04_4x3_c024_mask : Word := 357913920
def b04_4x3_c024_goal : Word := 84165632
def b04_4x3_c024_stock : List Word := [1344, 86016, 5505024, 352321536, 17043520, 68174080, 272696320]
def b04_4x3_c024_ones : List Nat := [10, 14, 18, 24, 26]
def b04_4x3_c024_zeros : List Nat := [6, 8, 12, 16, 20, 22, 28]
def b04_4x3_c024_B : Bound := (b04_4x3_c024_mask, b04_4x3_c024_stock, 1, 7, b04_4x3_c024_goal)
def b04_4x3_c024_deps : List Bound := []
def b04_4x3_c024_G : Grid := mkGrid b04_4x3_c024_mask b04_4x3_c024_goal b04_4x3_c024_ones b04_4x3_c024_zeros
def b04_4x3_c024_W : List Wire := b04_4x3_c024_stock.map (mkInitWire b04_4x3_c024_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b04_4x3_c024_c0 : PLift (checkRootsTop b04_4x3_c024_G b04_4x3_c024_goal b04_4x3_c024_deps 6 1 b04_4x3_c024_W = true) :=
  ⟨by decide +kernel⟩
theorem b04_4x3_c024_L : Lower b04_4x3_c024_mask b04_4x3_c024_stock b04_4x3_c024_goal 1 7 := by
  apply lowerSearch (ones := b04_4x3_c024_ones) (zeros := b04_4x3_c024_zeros) (bounds := b04_4x3_c024_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b04_4x3_c024_c0.down

def b05_3x4_s6_mask : Word := 903086133
def b05_3x4_s6_goal : Word := 84148276
def b05_3x4_s6_stock : List Word := [13893632, 889192448, 68157444, 272629776, 545259552]
def b05_3x4_s6_ones : List Nat := [2, 4, 5, 18, 24, 26]
def b05_3x4_s6_zeros : List Nat := [0, 20, 22, 23, 28, 29]
def b05_3x4_s6_B : Bound := (b05_3x4_s6_mask, b05_3x4_s6_stock, 1, 9, b05_3x4_s6_goal)
def b05_3x4_s6_deps : List Bound := []
def b05_3x4_s6_G : Grid := mkGrid b05_3x4_s6_mask b05_3x4_s6_goal b05_3x4_s6_ones b05_3x4_s6_zeros
def b05_3x4_s6_W : List Wire := b05_3x4_s6_stock.map (mkInitWire b05_3x4_s6_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b05_3x4_s6_c0 : PLift (checkRootsTop b05_3x4_s6_G b05_3x4_s6_goal b05_3x4_s6_deps 8 1 b05_3x4_s6_W = true) :=
  ⟨by decide +kernel⟩
theorem b05_3x4_s6_L : Lower b05_3x4_s6_mask b05_3x4_s6_stock b05_3x4_s6_goal 1 9 := by
  apply lowerSearch (ones := b05_3x4_s6_ones) (zeros := b05_3x4_s6_zeros) (bounds := b05_3x4_s6_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b05_3x4_s6_c0.down

def b06_4x3_s6_mask : Word := 357912597
def b06_4x3_s6_goal : Word := 84164628
def b06_4x3_s6_stock : List Word := [86016, 5505024, 352321536, 68173828, 272695312]
def b06_4x3_s6_ones : List Nat := [2, 4, 14, 18, 24, 26]
def b06_4x3_s6_zeros : List Nat := [0, 12, 16, 20, 22, 28]
def b06_4x3_s6_B : Bound := (b06_4x3_s6_mask, b06_4x3_s6_stock, 1, 9, b06_4x3_s6_goal)
def b06_4x3_s6_deps : List Bound := []
def b06_4x3_s6_G : Grid := mkGrid b06_4x3_s6_mask b06_4x3_s6_goal b06_4x3_s6_ones b06_4x3_s6_zeros
def b06_4x3_s6_W : List Wire := b06_4x3_s6_stock.map (mkInitWire b06_4x3_s6_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b06_4x3_s6_c0 : PLift (checkRootsTop b06_4x3_s6_G b06_4x3_s6_goal b06_4x3_s6_deps 8 1 b06_4x3_s6_W = true) :=
  ⟨by decide +kernel⟩
theorem b06_4x3_s6_L : Lower b06_4x3_s6_mask b06_4x3_s6_stock b06_4x3_s6_goal 1 9 := by
  apply lowerSearch (ones := b06_4x3_s6_ones) (zeros := b06_4x3_s6_zeros) (bounds := b06_4x3_s6_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b06_4x3_s6_c0.down

def b07_3x4_c_mask : Word := 494141469
def b07_3x4_c_goal : Word := 86245404
def b07_3x4_c_stock : List Word := [7602176, 486539264, 17039361, 68157444, 272629776]
def b07_3x4_c_ones : List Nat := [2, 3, 4, 18, 21, 24, 26]
def b07_3x4_c_zeros : List Nat := [0, 20, 22, 27, 28]
def b07_3x4_c_B : Bound := (b07_3x4_c_mask, b07_3x4_c_stock, 1, 9, b07_3x4_c_goal)
def b07_3x4_c_deps : List Bound := []
def b07_3x4_c_G : Grid := mkGrid b07_3x4_c_mask b07_3x4_c_goal b07_3x4_c_ones b07_3x4_c_zeros
def b07_3x4_c_W : List Wire := b07_3x4_c_stock.map (mkInitWire b07_3x4_c_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b07_3x4_c_c0 : PLift (checkRootsTop b07_3x4_c_G b07_3x4_c_goal b07_3x4_c_deps 8 1 b07_3x4_c_W = true) :=
  ⟨by decide +kernel⟩
theorem b07_3x4_c_L : Lower b07_3x4_c_mask b07_3x4_c_stock b07_3x4_c_goal 1 9 := by
  apply lowerSearch (ones := b07_3x4_c_ones) (zeros := b07_3x4_c_zeros) (bounds := b07_3x4_c_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b07_3x4_c_c0.down

def b08_3x4_d_mask : Word := 494141469
def b08_3x4_d_goal : Word := 86245404
def b08_3x4_d_stock : List Word := [7602176, 486539264, 17039361, 136314888, 272629776]
def b08_3x4_d_ones : List Nat := [2, 3, 4, 18, 21, 24, 26]
def b08_3x4_d_zeros : List Nat := [0, 20, 22, 27, 28]
def b08_3x4_d_B : Bound := (b08_3x4_d_mask, b08_3x4_d_stock, 1, 9, b08_3x4_d_goal)
def b08_3x4_d_deps : List Bound := []
def b08_3x4_d_G : Grid := mkGrid b08_3x4_d_mask b08_3x4_d_goal b08_3x4_d_ones b08_3x4_d_zeros
def b08_3x4_d_W : List Wire := b08_3x4_d_stock.map (mkInitWire b08_3x4_d_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b08_3x4_d_c0 : PLift (checkRootsTop b08_3x4_d_G b08_3x4_d_goal b08_3x4_d_deps 8 1 b08_3x4_d_W = true) :=
  ⟨by decide +kernel⟩
theorem b08_3x4_d_L : Lower b08_3x4_d_mask b08_3x4_d_stock b08_3x4_d_goal 1 9 := by
  apply lowerSearch (ones := b08_3x4_d_ones) (zeros := b08_3x4_d_zeros) (bounds := b08_3x4_d_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b08_3x4_d_c0.down

def b09_4x3_c_mask : Word := 357912597
def b09_4x3_c_goal : Word := 84164628
def b09_4x3_c_stock : List Word := [86016, 5505024, 352321536, 17043457, 68173828]
def b09_4x3_c_ones : List Nat := [2, 4, 14, 18, 24, 26]
def b09_4x3_c_zeros : List Nat := [0, 12, 16, 20, 22, 28]
def b09_4x3_c_B : Bound := (b09_4x3_c_mask, b09_4x3_c_stock, 1, 9, b09_4x3_c_goal)
def b09_4x3_c_deps : List Bound := []
def b09_4x3_c_G : Grid := mkGrid b09_4x3_c_mask b09_4x3_c_goal b09_4x3_c_ones b09_4x3_c_zeros
def b09_4x3_c_W : List Wire := b09_4x3_c_stock.map (mkInitWire b09_4x3_c_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b09_4x3_c_c0 : PLift (checkRootsTop b09_4x3_c_G b09_4x3_c_goal b09_4x3_c_deps 8 1 b09_4x3_c_W = true) :=
  ⟨by decide +kernel⟩
theorem b09_4x3_c_L : Lower b09_4x3_c_mask b09_4x3_c_stock b09_4x3_c_goal 1 9 := by
  apply lowerSearch (ones := b09_4x3_c_ones) (zeros := b09_4x3_c_zeros) (bounds := b09_4x3_c_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b09_4x3_c_c0.down

def b10_4x4_r1234_m_mask : Word := 494262080
def b10_4x4_r1234_m_goal : Word := 86296064
def b10_4x4_r1234_m_stock : List Word := [1856, 118784, 7602176, 486539264, 17043520, 68174080, 136348160, 272696320]
def b10_4x4_r1234_m_ones : List Nat := [9, 10, 14, 15, 18, 21, 24, 26]
def b10_4x4_r1234_m_zeros : List Nat := [6, 8, 12, 16, 20, 22, 27, 28]
def b10_4x4_r1234_m_B : Bound := (b10_4x4_r1234_m_mask, b10_4x4_r1234_m_stock, 0, 10, b10_4x4_r1234_m_goal)
def b10_4x4_r1234_m_deps : List Bound := [b01_3x4_r134_B, b02_3x4_r124_B]
def b10_4x4_r1234_m_G : Grid := mkGrid b10_4x4_r1234_m_mask b10_4x4_r1234_m_goal b10_4x4_r1234_m_ones b10_4x4_r1234_m_zeros
def b10_4x4_r1234_m_W : List Wire := b10_4x4_r1234_m_stock.map (mkInitWire b10_4x4_r1234_m_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b10_4x4_r1234_m_c0 : PLift (checkRootsTop b10_4x4_r1234_m_G b10_4x4_r1234_m_goal b10_4x4_r1234_m_deps 9 0 b10_4x4_r1234_m_W = true) :=
  ⟨by decide +kernel⟩
theorem b10_4x4_r1234_m_L : Lower b10_4x4_r1234_m_mask b10_4x4_r1234_m_stock b10_4x4_r1234_m_goal 0 10 := by
  apply lowerSearch (ones := b10_4x4_r1234_m_ones) (zeros := b10_4x4_r1234_m_zeros) (bounds := b10_4x4_r1234_m_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b10_4x4_r1234_m_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact b01_3x4_r134_L
    · exact b02_3x4_r124_L
  · intro b hb; simp only [b10_4x4_r1234_m_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · decide
  · decide
  · exact b10_4x4_r1234_m_c0.down

def b11_4x4_r0124_m_mask : Word := 486659933
def b11_4x4_r0124_m_goal : Word := 83936796
def b11_4x4_r0124_m_stock : List Word := [29, 1856, 118784, 486539264, 16781377, 67125508, 134251016, 268502032]
def b11_4x4_r0124_m_ones : List Nat := [2, 3, 4, 9, 10, 14, 15, 24, 26]
def b11_4x4_r0124_m_zeros : List Nat := [0, 6, 8, 12, 16, 27, 28]
def b11_4x4_r0124_m_B : Bound := (b11_4x4_r0124_m_mask, b11_4x4_r0124_m_stock, 0, 10, b11_4x4_r0124_m_goal)
def b11_4x4_r0124_m_deps : List Bound := [b02_3x4_r124_B]
def b11_4x4_r0124_m_G : Grid := mkGrid b11_4x4_r0124_m_mask b11_4x4_r0124_m_goal b11_4x4_r0124_m_ones b11_4x4_r0124_m_zeros
def b11_4x4_r0124_m_W : List Wire := b11_4x4_r0124_m_stock.map (mkInitWire b11_4x4_r0124_m_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b11_4x4_r0124_m_c0 : PLift (checkRootsTop b11_4x4_r0124_m_G b11_4x4_r0124_m_goal b11_4x4_r0124_m_deps 9 0 b11_4x4_r0124_m_W = true) :=
  ⟨by decide +kernel⟩
theorem b11_4x4_r0124_m_L : Lower b11_4x4_r0124_m_mask b11_4x4_r0124_m_stock b11_4x4_r0124_m_goal 0 10 := by
  apply lowerSearch (ones := b11_4x4_r0124_m_ones) (zeros := b11_4x4_r0124_m_zeros) (bounds := b11_4x4_r0124_m_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b11_4x4_r0124_m_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b02_3x4_r124_L
  · intro b hb; simp only [b11_4x4_r0124_m_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact b11_4x4_r0124_m_c0.down

def b12_4x4_r0234_m_mask : Word := 494260253
def b12_4x4_r0234_m_goal : Word := 86294556
def b12_4x4_r0234_m_stock : List Word := [29, 118784, 7602176, 486539264, 17043457, 68173828, 136347656, 272695312]
def b12_4x4_r0234_m_ones : List Nat := [2, 3, 4, 14, 15, 18, 21, 24, 26]
def b12_4x4_r0234_m_zeros : List Nat := [0, 12, 16, 20, 22, 27, 28]
def b12_4x4_r0234_m_B : Bound := (b12_4x4_r0234_m_mask, b12_4x4_r0234_m_stock, 0, 10, b12_4x4_r0234_m_goal)
def b12_4x4_r0234_m_deps : List Bound := []
def b12_4x4_r0234_m_G : Grid := mkGrid b12_4x4_r0234_m_mask b12_4x4_r0234_m_goal b12_4x4_r0234_m_ones b12_4x4_r0234_m_zeros
def b12_4x4_r0234_m_W : List Wire := b12_4x4_r0234_m_stock.map (mkInitWire b12_4x4_r0234_m_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b12_4x4_r0234_m_c0 : PLift (checkRootsTop b12_4x4_r0234_m_G b12_4x4_r0234_m_goal b12_4x4_r0234_m_deps 9 0 b12_4x4_r0234_m_W = true) :=
  ⟨by decide +kernel⟩
theorem b12_4x4_r0234_m_L : Lower b12_4x4_r0234_m_mask b12_4x4_r0234_m_stock b12_4x4_r0234_m_goal 0 10 := by
  apply lowerSearch (ones := b12_4x4_r0234_m_ones) (zeros := b12_4x4_r0234_m_zeros) (bounds := b12_4x4_r0234_m_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b12_4x4_r0234_m_c0.down

def b13_5x4_m_mask : Word := 494262109
def b13_5x4_m_goal : Word := 86296092
def b13_5x4_m_stock : List Word := [29, 1856, 118784, 7602176, 486539264, 17043521, 68174084, 136348168, 272696336]
def b13_5x4_m_ones : List Nat := [2, 3, 4, 9, 10, 14, 15, 18, 21, 24, 26]
def b13_5x4_m_zeros : List Nat := [0, 6, 8, 12, 16, 20, 22, 27, 28]
def b13_5x4_m_B : Bound := (b13_5x4_m_mask, b13_5x4_m_stock, 0, 12, b13_5x4_m_goal)
def b13_5x4_m_deps : List Bound := [b01_3x4_r134_B, b02_3x4_r124_B, b10_4x4_r1234_m_B, b11_4x4_r0124_m_B, b12_4x4_r0234_m_B]
def b13_5x4_m_G : Grid := mkGrid b13_5x4_m_mask b13_5x4_m_goal b13_5x4_m_ones b13_5x4_m_zeros
def b13_5x4_m_W : List Wire := b13_5x4_m_stock.map (mkInitWire b13_5x4_m_G)
def b13_5x4_m_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6, w7, w8] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w1, w2, w3, w4, w5, w6, w7, w8] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c0 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p0 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6, w7, w8] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w2, w3, w4, w5, w6, w7, w8] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c1 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p1 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7, w8] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w3, w4, w5, w6, w7, w8] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c2 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p2 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7, w8] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w4, w5, w6, w7, w8] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c3 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p3 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5, w6, w7, w8] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w5, w6, w7, w8] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c4 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p4 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _, w6, w7, w8] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w6, w7, w8] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c5 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p5 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, _, w7, w8] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w7, w8] [w5, w4, w3, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c6 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p6 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, _, w8] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w8] [w6, w5, w4, w3, w2, w1, w0] 7 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c7 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p7 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [] [w7, w6, w5, w4, w3, w2, w1, w0] 8 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c8 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p8 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => innerK G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w8 [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) [w7, w6, w5, w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c9 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p9 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => innerK G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w7 [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) [w6, w5, w4, w3, w2, w1, w0] (Nat.lor 0 w8.pR) (Nat.lor 0 w8.nR) [w8] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c10 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p10 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p11 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => innerK G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w6 [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) [w5, w4, w3, w2, w1, w0] (Nat.lor (Nat.lor 0 w8.pR) w7.pR) (Nat.lor (Nat.lor 0 w8.nR) w7.nR) [w7, w8] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c11 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p11 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p12 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w4 (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) (unionP [w3, w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) (unionN [w3, w2, w1, w0])) (revK [w6, w7, w8] [w3, w2, w1, w0]) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.land w5.w w4.w) (fun _ => andW G w5 w4) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c12 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p12 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p13 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w4 (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) (unionP [w3, w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) (unionN [w3, w2, w1, w0])) (revK [w6, w7, w8] [w3, w2, w1, w0]) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.lor w5.w w4.w) (fun _ => orW G w5 w4) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c13 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p13 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p14 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w3 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) (unionP [w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) (unionN [w2, w1, w0])) (revK [w4, w6, w7, w8] [w2, w1, w0]) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.land w5.w w3.w) (fun _ => andW G w5 w3) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c14 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p14 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p15 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w3 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) (unionP [w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) (unionN [w2, w1, w0])) (revK [w4, w6, w7, w8] [w2, w1, w0]) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.lor w5.w w3.w) (fun _ => orW G w5 w3) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c15 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p15 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p16 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w2 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) (unionN [w1, w0])) (revK [w3, w4, w6, w7, w8] [w1, w0]) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.land w5.w w2.w) (fun _ => andW G w5 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c16 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p16 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p17 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w2 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) (unionN [w1, w0])) (revK [w3, w4, w6, w7, w8] [w1, w0]) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.lor w5.w w2.w) (fun _ => orW G w5 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c17 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p17 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p18 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w1 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) w2.pR) (unionP [w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) w2.nR) (unionN [w0])) (revK [w2, w3, w4, w6, w7, w8] [w0]) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.land w5.w w1.w) (fun _ => andW G w5 w1) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c18 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p18 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p19 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w1 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) w2.pR) (unionP [w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) w2.nR) (unionN [w0])) (revK [w2, w3, w4, w6, w7, w8] [w0]) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.lor w5.w w1.w) (fun _ => orW G w5 w1) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c19 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p19 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p20 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w0 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) w2.pR) w1.pR) (unionP [])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) w2.nR) w1.nR) (unionN [])) (revK [w1, w2, w3, w4, w6, w7, w8] []) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.land w5.w w0.w) (fun _ => andW G w5 w0) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c20 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p20 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p21 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w0 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) w2.pR) w1.pR) (unionP [])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) w2.nR) w1.nR) (unionN [])) (revK [w1, w2, w3, w4, w6, w7, w8] []) [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) (Nat.lor w5.w w0.w) (fun _ => orW G w5 w0) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c21 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p21 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p22 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => outerK G false 3 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] [] (node G b13_5x4_m_goal b13_5x4_m_deps 10 false) [w4, w3, w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w5.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w5.nR) [w5, w6, w7, w8] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c22 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p22 = true) := ⟨by decide +kernel⟩
def b13_5x4_m_p23 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => Bool.rec true (Bool.rec true (Bool.rec true (node G b13_5x4_m_goal b13_5x4_m_deps 11 true true 2 [w8, w7, w6, w5, w4, w3, w2, w1, w0] []) (cut1OK G.fullG (unionP [w8, w7, w6, w5, w4, w3, w2, w1, w0]) (unionN [w8, w7, w6, w5, w4, w3, w2, w1, w0]))) (Nat.ble 10 12)) (Nat.ble 1 0) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b13_5x4_m_c23 : PLift (runW b13_5x4_m_G b13_5x4_m_W b13_5x4_m_p23 = true) := ⟨by decide +kernel⟩
theorem b13_5x4_m_ok : checkRootsTop b13_5x4_m_G b13_5x4_m_goal b13_5x4_m_deps 11 0 b13_5x4_m_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Wire) (hc0 : b13_5x4_m_p0 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc1 : b13_5x4_m_p1 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc2 : b13_5x4_m_p2 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc3 : b13_5x4_m_p3 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc4 : b13_5x4_m_p4 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc5 : b13_5x4_m_p5 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc6 : b13_5x4_m_p6 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc7 : b13_5x4_m_p7 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc8 : b13_5x4_m_p8 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc9 : b13_5x4_m_p9 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc10 : b13_5x4_m_p10 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc11 : b13_5x4_m_p11 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc12 : b13_5x4_m_p12 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc13 : b13_5x4_m_p13 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc14 : b13_5x4_m_p14 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc15 : b13_5x4_m_p15 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc16 : b13_5x4_m_p16 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc17 : b13_5x4_m_p17 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc18 : b13_5x4_m_p18 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc19 : b13_5x4_m_p19 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc20 : b13_5x4_m_p20 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc21 : b13_5x4_m_p21 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc22 : b13_5x4_m_p22 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc23 : b13_5x4_m_p23 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true), checkRoots G b13_5x4_m_goal b13_5x4_m_deps 11 0 [w0, w1, w2, w3, w4, w5, w6, w7, w8] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 w7 w8 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22 hc23; dsimp only [b13_5x4_m_p0, b13_5x4_m_p1, b13_5x4_m_p2, b13_5x4_m_p3, b13_5x4_m_p4, b13_5x4_m_p5, b13_5x4_m_p6, b13_5x4_m_p7, b13_5x4_m_p8, b13_5x4_m_p9, b13_5x4_m_p10, b13_5x4_m_p11, b13_5x4_m_p12, b13_5x4_m_p13, b13_5x4_m_p14, b13_5x4_m_p15, b13_5x4_m_p16, b13_5x4_m_p17, b13_5x4_m_p18, b13_5x4_m_p19, b13_5x4_m_p20, b13_5x4_m_p21, b13_5x4_m_p22, b13_5x4_m_p23] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22 hc23; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRoots_split; (exact hc7); intro _; apply checkRoots_split; (exact hc8); intro _; apply checkRootOne_split; (repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc9); apply outerK_split; (exact hc10); apply outerK_split; (exact hc11); apply outerK_split; (apply innerK_split; (exact hc12); (exact hc13); apply innerK_split; (exact hc14); (exact hc15); apply innerK_split; (exact hc16); (exact hc17); apply innerK_split; (exact hc18); (exact hc19); apply innerK_split; (exact hc20); (exact hc21); rfl); exact hc22); intro h; cases h); exact hc23
  exact h b13_5x4_m_G _ _ _ _ _ _ _ _ _ (unforce b13_5x4_m_c0) (unforce b13_5x4_m_c1) (unforce b13_5x4_m_c2) (unforce b13_5x4_m_c3) (unforce b13_5x4_m_c4) (unforce b13_5x4_m_c5) (unforce b13_5x4_m_c6) (unforce b13_5x4_m_c7) (unforce b13_5x4_m_c8) (unforce b13_5x4_m_c9) (unforce b13_5x4_m_c10) (unforce b13_5x4_m_c11) (unforce b13_5x4_m_c12) (unforce b13_5x4_m_c13) (unforce b13_5x4_m_c14) (unforce b13_5x4_m_c15) (unforce b13_5x4_m_c16) (unforce b13_5x4_m_c17) (unforce b13_5x4_m_c18) (unforce b13_5x4_m_c19) (unforce b13_5x4_m_c20) (unforce b13_5x4_m_c21) (unforce b13_5x4_m_c22) (unforce b13_5x4_m_c23)
theorem b13_5x4_m_L : Lower b13_5x4_m_mask b13_5x4_m_stock b13_5x4_m_goal 0 12 := by
  apply lowerSearch (ones := b13_5x4_m_ones) (zeros := b13_5x4_m_zeros) (bounds := b13_5x4_m_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b13_5x4_m_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact b01_3x4_r134_L
    · exact b02_3x4_r124_L
    · exact b10_4x4_r1234_m_L
    · exact b11_4x4_r0124_m_L
    · exact b12_4x4_r0234_m_L
  · intro b hb; simp only [b13_5x4_m_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b13_5x4_m_ok

def b15_4x4_s6_mask : Word := 903303221
def b15_4x4_s6_goal : Word := 84295732
def b15_4x4_s6_stock : List Word := [217088, 13893632, 889192448, 68173828, 272695312, 545390624]
def b15_4x4_s6_ones : List Nat := [2, 4, 5, 14, 17, 18, 24, 26]
def b15_4x4_s6_zeros : List Nat := [0, 12, 16, 20, 22, 23, 28, 29]
def b15_4x4_s6_B : Bound := (b15_4x4_s6_mask, b15_4x4_s6_stock, 1, 11, b15_4x4_s6_goal)
def b15_4x4_s6_deps : List Bound := [b05_3x4_s6_B, b06_4x3_s6_B]
def b15_4x4_s6_G : Grid := mkGrid b15_4x4_s6_mask b15_4x4_s6_goal b15_4x4_s6_ones b15_4x4_s6_zeros
def b15_4x4_s6_W : List Wire := b15_4x4_s6_stock.map (mkInitWire b15_4x4_s6_G)
def b15_4x4_s6_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5] => checkRoots G b15_4x4_s6_goal b15_4x4_s6_deps 10 1 [w1, w2, w3, w4, w5] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c0 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p0 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5] => checkRoots G b15_4x4_s6_goal b15_4x4_s6_deps 10 1 [w2, w3, w4, w5] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c1 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p1 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5] => checkRoots G b15_4x4_s6_goal b15_4x4_s6_deps 10 1 [w3, w4, w5] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c2 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p2 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5] => checkRoots G b15_4x4_s6_goal b15_4x4_s6_deps 10 1 [w4, w5] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c3 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p3 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5] => checkRoots G b15_4x4_s6_goal b15_4x4_s6_deps 10 1 [w5] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c4 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p4 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _] => checkRoots G b15_4x4_s6_goal b15_4x4_s6_deps 10 1 [] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c5 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p5 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => Bool.rec true (Bool.rec true (node G b15_4x4_s6_goal b15_4x4_s6_deps 10 true false 5 [w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w5, w4, w3, w2, w1, w0]))) (Nat.ble 6 11) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c6 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p6 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => innerK G true 4 0 [w5, w4, w3, w2, w1, w0] w5 [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) [w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c7 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p7 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => candPair G true 4 0 [w5, w4, w3, w2, w1, w0] w4 w3 (Nat.lor (Nat.lor 0 w5.pR) (unionP [w2, w1, w0])) (Nat.lor (Nat.lor 0 w5.nR) (unionN [w2, w1, w0])) (revK [w5] [w2, w1, w0]) [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) (Nat.land w4.w w3.w) (fun _ => andW G w4 w3) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c8 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p8 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => candPair G true 4 0 [w5, w4, w3, w2, w1, w0] w4 w3 (Nat.lor (Nat.lor 0 w5.pR) (unionP [w2, w1, w0])) (Nat.lor (Nat.lor 0 w5.nR) (unionN [w2, w1, w0])) (revK [w5] [w2, w1, w0]) [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) (Nat.lor w4.w w3.w) (fun _ => orW G w4 w3) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c9 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p9 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => innerK G true 4 0 [w5, w4, w3, w2, w1, w0] w4 [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) [w2, w1, w0] (Nat.lor (Nat.lor 0 w5.pR) w3.pR) (Nat.lor (Nat.lor 0 w5.nR) w3.nR) [w3, w5] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c10 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p10 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p11 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => candPair G true 4 0 [w5, w4, w3, w2, w1, w0] w3 w2 (Nat.lor (Nat.lor (Nat.lor 0 w5.pR) w4.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor 0 w5.nR) w4.nR) (unionN [w1, w0])) (revK [w4, w5] [w1, w0]) [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) (Nat.land w3.w w2.w) (fun _ => andW G w3 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c11 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p11 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p12 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => candPair G true 4 0 [w5, w4, w3, w2, w1, w0] w3 w2 (Nat.lor (Nat.lor (Nat.lor 0 w5.pR) w4.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor 0 w5.nR) w4.nR) (unionN [w1, w0])) (revK [w4, w5] [w1, w0]) [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) (Nat.lor w3.w w2.w) (fun _ => orW G w3 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c12 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p12 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p13 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => innerK G true 4 0 [w5, w4, w3, w2, w1, w0] w3 [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) [w1, w0] (Nat.lor (Nat.lor (Nat.lor 0 w5.pR) w4.pR) w2.pR) (Nat.lor (Nat.lor (Nat.lor 0 w5.nR) w4.nR) w2.nR) [w2, w4, w5] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c13 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p13 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p14 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => innerK G true 4 0 [w5, w4, w3, w2, w1, w0] w2 [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) [w1, w0] (Nat.lor (Nat.lor (Nat.lor 0 w5.pR) w4.pR) w3.pR) (Nat.lor (Nat.lor (Nat.lor 0 w5.nR) w4.nR) w3.nR) [w3, w4, w5] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c14 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p14 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p15 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => outerK G true 4 0 [w5, w4, w3, w2, w1, w0] [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) [w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w5.pR) w4.pR) w3.pR) w2.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w5.nR) w4.nR) w3.nR) w2.nR) [w2, w3, w4, w5] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c15 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p15 = true) := ⟨by decide +kernel⟩
def b15_4x4_s6_p16 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => notLoop G 4 0 [w5, w4, w3, w2, w1, w0] [] (node G b15_4x4_s6_goal b15_4x4_s6_deps 9 false) [w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b15_4x4_s6_c16 : PLift (runW b15_4x4_s6_G b15_4x4_s6_W b15_4x4_s6_p16 = true) := ⟨by decide +kernel⟩
theorem b15_4x4_s6_ok : checkRootsTop b15_4x4_s6_G b15_4x4_s6_goal b15_4x4_s6_deps 10 1 b15_4x4_s6_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 : Wire) (hc0 : b15_4x4_s6_p0 G [w0, w1, w2, w3, w4, w5] = true) (hc1 : b15_4x4_s6_p1 G [w0, w1, w2, w3, w4, w5] = true) (hc2 : b15_4x4_s6_p2 G [w0, w1, w2, w3, w4, w5] = true) (hc3 : b15_4x4_s6_p3 G [w0, w1, w2, w3, w4, w5] = true) (hc4 : b15_4x4_s6_p4 G [w0, w1, w2, w3, w4, w5] = true) (hc5 : b15_4x4_s6_p5 G [w0, w1, w2, w3, w4, w5] = true) (hc6 : b15_4x4_s6_p6 G [w0, w1, w2, w3, w4, w5] = true) (hc7 : b15_4x4_s6_p7 G [w0, w1, w2, w3, w4, w5] = true) (hc8 : b15_4x4_s6_p8 G [w0, w1, w2, w3, w4, w5] = true) (hc9 : b15_4x4_s6_p9 G [w0, w1, w2, w3, w4, w5] = true) (hc10 : b15_4x4_s6_p10 G [w0, w1, w2, w3, w4, w5] = true) (hc11 : b15_4x4_s6_p11 G [w0, w1, w2, w3, w4, w5] = true) (hc12 : b15_4x4_s6_p12 G [w0, w1, w2, w3, w4, w5] = true) (hc13 : b15_4x4_s6_p13 G [w0, w1, w2, w3, w4, w5] = true) (hc14 : b15_4x4_s6_p14 G [w0, w1, w2, w3, w4, w5] = true) (hc15 : b15_4x4_s6_p15 G [w0, w1, w2, w3, w4, w5] = true) (hc16 : b15_4x4_s6_p16 G [w0, w1, w2, w3, w4, w5] = true), checkRoots G b15_4x4_s6_goal b15_4x4_s6_deps 10 1 [w0, w1, w2, w3, w4, w5] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16; dsimp only [b15_4x4_s6_p0, b15_4x4_s6_p1, b15_4x4_s6_p2, b15_4x4_s6_p3, b15_4x4_s6_p4, b15_4x4_s6_p5, b15_4x4_s6_p6, b15_4x4_s6_p7, b15_4x4_s6_p8, b15_4x4_s6_p9, b15_4x4_s6_p10, b15_4x4_s6_p11, b15_4x4_s6_p12, b15_4x4_s6_p13, b15_4x4_s6_p14, b15_4x4_s6_p15, b15_4x4_s6_p16] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRootOne_split; (exact hc6); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc7); apply outerK_split; (apply innerK_split; (exact hc8); (exact hc9); exact hc10); apply outerK_split; (apply innerK_split; (exact hc11); (exact hc12); exact hc13); apply outerK_split; (exact hc14); exact hc15); intro _; exact hc16
  exact h b15_4x4_s6_G _ _ _ _ _ _ (unforce b15_4x4_s6_c0) (unforce b15_4x4_s6_c1) (unforce b15_4x4_s6_c2) (unforce b15_4x4_s6_c3) (unforce b15_4x4_s6_c4) (unforce b15_4x4_s6_c5) (unforce b15_4x4_s6_c6) (unforce b15_4x4_s6_c7) (unforce b15_4x4_s6_c8) (unforce b15_4x4_s6_c9) (unforce b15_4x4_s6_c10) (unforce b15_4x4_s6_c11) (unforce b15_4x4_s6_c12) (unforce b15_4x4_s6_c13) (unforce b15_4x4_s6_c14) (unforce b15_4x4_s6_c15) (unforce b15_4x4_s6_c16)
theorem b15_4x4_s6_L : Lower b15_4x4_s6_mask b15_4x4_s6_stock b15_4x4_s6_goal 1 11 := by
  apply lowerSearch (ones := b15_4x4_s6_ones) (zeros := b15_4x4_s6_zeros) (bounds := b15_4x4_s6_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b15_4x4_s6_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact b05_3x4_s6_L
    · exact b06_4x3_s6_L
  · intro b hb; simp only [b15_4x4_s6_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · decide
  · decide
  · exact b15_4x4_s6_ok

def b16_4x4_r2345_s_mask : Word := 49085337600
def b16_4x4_r2345_s_goal : Word := 86425600
def b16_4x4_r2345_s_stock : List Word := [184320, 11796480, 754974720, 4363141120, 8726282240, 34905128960]
def b16_4x4_r2345_s_ones : List Nat := [14, 15, 17, 18, 21, 24, 26]
def b16_4x4_r2345_s_zeros : List Nat := [12, 20, 23, 27, 29, 30, 32, 33, 35]
def b16_4x4_r2345_s_B : Bound := (b16_4x4_r2345_s_mask, b16_4x4_r2345_s_stock, 1, 10, b16_4x4_r2345_s_goal)
def b16_4x4_r2345_s_deps : List Bound := []
def b16_4x4_r2345_s_G : Grid := mkGrid b16_4x4_r2345_s_mask b16_4x4_r2345_s_goal b16_4x4_r2345_s_ones b16_4x4_r2345_s_zeros
def b16_4x4_r2345_s_W : List Wire := b16_4x4_r2345_s_stock.map (mkInitWire b16_4x4_r2345_s_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b16_4x4_r2345_s_c0 : PLift (checkRootsTop b16_4x4_r2345_s_G b16_4x4_r2345_s_goal b16_4x4_r2345_s_deps 9 1 b16_4x4_r2345_s_W = true) :=
  ⟨by decide +kernel⟩
theorem b16_4x4_r2345_s_L : Lower b16_4x4_r2345_s_mask b16_4x4_r2345_s_stock b16_4x4_r2345_s_goal 1 10 := by
  apply lowerSearch (ones := b16_4x4_r2345_s_ones) (zeros := b16_4x4_r2345_s_zeros) (bounds := b16_4x4_r2345_s_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b16_4x4_r2345_s_c0.down

def b17_4x4_r1345_s_mask : Word := 49085156160
def b17_4x4_r1345_s_goal : Word := 86247936
def b17_4x4_r1345_s_stock : List Word := [2880, 11796480, 754974720, 4363124992, 8726249984, 34904999936]
def b17_4x4_r1345_s_ones : List Nat := [9, 11, 18, 21, 24, 26]
def b17_4x4_r1345_s_zeros : List Nat := [6, 8, 20, 23, 27, 29, 30, 32, 33, 35]
def b17_4x4_r1345_s_B : Bound := (b17_4x4_r1345_s_mask, b17_4x4_r1345_s_stock, 1, 10, b17_4x4_r1345_s_goal)
def b17_4x4_r1345_s_deps : List Bound := []
def b17_4x4_r1345_s_G : Grid := mkGrid b17_4x4_r1345_s_mask b17_4x4_r1345_s_goal b17_4x4_r1345_s_ones b17_4x4_r1345_s_zeros
def b17_4x4_r1345_s_W : List Wire := b17_4x4_r1345_s_stock.map (mkInitWire b17_4x4_r1345_s_G)
def b17_4x4_r1345_s_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5] => checkRoots G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 1 [w1, w2, w3, w4, w5] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c0 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p0 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5] => checkRoots G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 1 [w2, w3, w4, w5] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c1 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p1 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5] => checkRoots G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 1 [w3, w4, w5] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c2 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p2 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5] => checkRoots G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 1 [w4, w5] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c3 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p3 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5] => checkRoots G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 1 [w5] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c4 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p4 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _] => checkRoots G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 1 [] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c5 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p5 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => Bool.rec true (Bool.rec true (node G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 true false 4 [w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w5, w4, w3, w2, w1, w0]))) (Nat.ble 6 10) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c6 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p6 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => innerK G true 3 0 [w5, w4, w3, w2, w1, w0] w5 [] (node G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 8 false) [w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c7 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p7 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => innerK G true 3 0 [w5, w4, w3, w2, w1, w0] w4 [] (node G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 8 false) [w3, w2, w1, w0] (Nat.lor 0 w5.pR) (Nat.lor 0 w5.nR) [w5] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c8 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p8 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => outerK G true 3 0 [w5, w4, w3, w2, w1, w0] [] (node G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 8 false) [w3, w2, w1, w0] (Nat.lor (Nat.lor 0 w5.pR) w4.pR) (Nat.lor (Nat.lor 0 w5.nR) w4.nR) [w4, w5] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c9 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p9 = true) := ⟨by decide +kernel⟩
def b17_4x4_r1345_s_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => notLoop G 3 0 [w5, w4, w3, w2, w1, w0] [] (node G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 8 false) [w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b17_4x4_r1345_s_c10 : PLift (runW b17_4x4_r1345_s_G b17_4x4_r1345_s_W b17_4x4_r1345_s_p10 = true) := ⟨by decide +kernel⟩
theorem b17_4x4_r1345_s_ok : checkRootsTop b17_4x4_r1345_s_G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 1 b17_4x4_r1345_s_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 : Wire) (hc0 : b17_4x4_r1345_s_p0 G [w0, w1, w2, w3, w4, w5] = true) (hc1 : b17_4x4_r1345_s_p1 G [w0, w1, w2, w3, w4, w5] = true) (hc2 : b17_4x4_r1345_s_p2 G [w0, w1, w2, w3, w4, w5] = true) (hc3 : b17_4x4_r1345_s_p3 G [w0, w1, w2, w3, w4, w5] = true) (hc4 : b17_4x4_r1345_s_p4 G [w0, w1, w2, w3, w4, w5] = true) (hc5 : b17_4x4_r1345_s_p5 G [w0, w1, w2, w3, w4, w5] = true) (hc6 : b17_4x4_r1345_s_p6 G [w0, w1, w2, w3, w4, w5] = true) (hc7 : b17_4x4_r1345_s_p7 G [w0, w1, w2, w3, w4, w5] = true) (hc8 : b17_4x4_r1345_s_p8 G [w0, w1, w2, w3, w4, w5] = true) (hc9 : b17_4x4_r1345_s_p9 G [w0, w1, w2, w3, w4, w5] = true) (hc10 : b17_4x4_r1345_s_p10 G [w0, w1, w2, w3, w4, w5] = true), checkRoots G b17_4x4_r1345_s_goal b17_4x4_r1345_s_deps 9 1 [w0, w1, w2, w3, w4, w5] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10; dsimp only [b17_4x4_r1345_s_p0, b17_4x4_r1345_s_p1, b17_4x4_r1345_s_p2, b17_4x4_r1345_s_p3, b17_4x4_r1345_s_p4, b17_4x4_r1345_s_p5, b17_4x4_r1345_s_p6, b17_4x4_r1345_s_p7, b17_4x4_r1345_s_p8, b17_4x4_r1345_s_p9, b17_4x4_r1345_s_p10] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRootOne_split; (exact hc6); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc7); apply outerK_split; (exact hc8); exact hc9); intro _; exact hc10
  exact h b17_4x4_r1345_s_G _ _ _ _ _ _ (unforce b17_4x4_r1345_s_c0) (unforce b17_4x4_r1345_s_c1) (unforce b17_4x4_r1345_s_c2) (unforce b17_4x4_r1345_s_c3) (unforce b17_4x4_r1345_s_c4) (unforce b17_4x4_r1345_s_c5) (unforce b17_4x4_r1345_s_c6) (unforce b17_4x4_r1345_s_c7) (unforce b17_4x4_r1345_s_c8) (unforce b17_4x4_r1345_s_c9) (unforce b17_4x4_r1345_s_c10)
theorem b17_4x4_r1345_s_L : Lower b17_4x4_r1345_s_mask b17_4x4_r1345_s_stock b17_4x4_r1345_s_goal 1 10 := by
  apply lowerSearch (ones := b17_4x4_r1345_s_ones) (zeros := b17_4x4_r1345_s_zeros) (bounds := b17_4x4_r1345_s_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b17_4x4_r1345_s_ok

def b18_5x3_s_mask : Word := 14180209472
def b18_5x3_s_goal : Word := 86295040
def b18_5x3_s_stock : List Word := [832, 53248, 3407872, 218103808, 4363141376, 8726282752]
def b18_5x3_s_ones : List Nat := [9, 14, 15, 18, 21, 24, 26]
def b18_5x3_s_zeros : List Nat := [6, 8, 12, 20, 27, 30, 32, 33]
def b18_5x3_s_B : Bound := (b18_5x3_s_mask, b18_5x3_s_stock, 1, 10, b18_5x3_s_goal)
def b18_5x3_s_deps : List Bound := []
def b18_5x3_s_G : Grid := mkGrid b18_5x3_s_mask b18_5x3_s_goal b18_5x3_s_ones b18_5x3_s_zeros
def b18_5x3_s_W : List Wire := b18_5x3_s_stock.map (mkInitWire b18_5x3_s_G)
def b18_5x3_s_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5] => checkRoots G b18_5x3_s_goal b18_5x3_s_deps 9 1 [w1, w2, w3, w4, w5] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c0 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p0 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5] => checkRoots G b18_5x3_s_goal b18_5x3_s_deps 9 1 [w2, w3, w4, w5] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c1 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p1 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5] => checkRoots G b18_5x3_s_goal b18_5x3_s_deps 9 1 [w3, w4, w5] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c2 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p2 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5] => checkRoots G b18_5x3_s_goal b18_5x3_s_deps 9 1 [w4, w5] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c3 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p3 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5] => checkRoots G b18_5x3_s_goal b18_5x3_s_deps 9 1 [w5] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c4 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p4 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _] => checkRoots G b18_5x3_s_goal b18_5x3_s_deps 9 1 [] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c5 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p5 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => Bool.rec true (Bool.rec true (node G b18_5x3_s_goal b18_5x3_s_deps 9 true false 4 [w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w5, w4, w3, w2, w1, w0]))) (Nat.ble 6 10) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c6 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p6 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => innerK G true 3 0 [w5, w4, w3, w2, w1, w0] w5 [] (node G b18_5x3_s_goal b18_5x3_s_deps 8 false) [w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c7 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p7 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => innerK G true 3 0 [w5, w4, w3, w2, w1, w0] w4 [] (node G b18_5x3_s_goal b18_5x3_s_deps 8 false) [w3, w2, w1, w0] (Nat.lor 0 w5.pR) (Nat.lor 0 w5.nR) [w5] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c8 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p8 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => outerK G true 3 0 [w5, w4, w3, w2, w1, w0] [] (node G b18_5x3_s_goal b18_5x3_s_deps 8 false) [w3, w2, w1, w0] (Nat.lor (Nat.lor 0 w5.pR) w4.pR) (Nat.lor (Nat.lor 0 w5.nR) w4.nR) [w4, w5] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c9 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p9 = true) := ⟨by decide +kernel⟩
def b18_5x3_s_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5] => notLoop G 3 0 [w5, w4, w3, w2, w1, w0] [] (node G b18_5x3_s_goal b18_5x3_s_deps 8 false) [w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b18_5x3_s_c10 : PLift (runW b18_5x3_s_G b18_5x3_s_W b18_5x3_s_p10 = true) := ⟨by decide +kernel⟩
theorem b18_5x3_s_ok : checkRootsTop b18_5x3_s_G b18_5x3_s_goal b18_5x3_s_deps 9 1 b18_5x3_s_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 : Wire) (hc0 : b18_5x3_s_p0 G [w0, w1, w2, w3, w4, w5] = true) (hc1 : b18_5x3_s_p1 G [w0, w1, w2, w3, w4, w5] = true) (hc2 : b18_5x3_s_p2 G [w0, w1, w2, w3, w4, w5] = true) (hc3 : b18_5x3_s_p3 G [w0, w1, w2, w3, w4, w5] = true) (hc4 : b18_5x3_s_p4 G [w0, w1, w2, w3, w4, w5] = true) (hc5 : b18_5x3_s_p5 G [w0, w1, w2, w3, w4, w5] = true) (hc6 : b18_5x3_s_p6 G [w0, w1, w2, w3, w4, w5] = true) (hc7 : b18_5x3_s_p7 G [w0, w1, w2, w3, w4, w5] = true) (hc8 : b18_5x3_s_p8 G [w0, w1, w2, w3, w4, w5] = true) (hc9 : b18_5x3_s_p9 G [w0, w1, w2, w3, w4, w5] = true) (hc10 : b18_5x3_s_p10 G [w0, w1, w2, w3, w4, w5] = true), checkRoots G b18_5x3_s_goal b18_5x3_s_deps 9 1 [w0, w1, w2, w3, w4, w5] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10; dsimp only [b18_5x3_s_p0, b18_5x3_s_p1, b18_5x3_s_p2, b18_5x3_s_p3, b18_5x3_s_p4, b18_5x3_s_p5, b18_5x3_s_p6, b18_5x3_s_p7, b18_5x3_s_p8, b18_5x3_s_p9, b18_5x3_s_p10] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRootOne_split; (exact hc6); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc7); apply outerK_split; (exact hc8); exact hc9); intro _; exact hc10
  exact h b18_5x3_s_G _ _ _ _ _ _ (unforce b18_5x3_s_c0) (unforce b18_5x3_s_c1) (unforce b18_5x3_s_c2) (unforce b18_5x3_s_c3) (unforce b18_5x3_s_c4) (unforce b18_5x3_s_c5) (unforce b18_5x3_s_c6) (unforce b18_5x3_s_c7) (unforce b18_5x3_s_c8) (unforce b18_5x3_s_c9) (unforce b18_5x3_s_c10)
theorem b18_5x3_s_L : Lower b18_5x3_s_mask b18_5x3_s_stock b18_5x3_s_goal 1 10 := by
  apply lowerSearch (ones := b18_5x3_s_ones) (zeros := b18_5x3_s_zeros) (bounds := b18_5x3_s_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b18_5x3_s_ok

def e19b_4x4_r1235_s_mask : Word := 48330365760
def e19b_4x4_r1235_s_goal : Word := 2542080
def e19b_4x4_r1235_s_stock : List Word := [2880, 184320, 11796480, 4296032512, 8592065024, 34368260096]
def e19b_4x4_r1235_s_ones : List Nat := [9, 11, 14, 15, 17, 18, 21]
def e19b_4x4_r1235_s_zeros : List Nat := [6, 8, 12, 20, 23, 30, 32, 33, 35]
def e19b_4x4_r1235_s_B : Bound := (e19b_4x4_r1235_s_mask, e19b_4x4_r1235_s_stock, 1, 9, e19b_4x4_r1235_s_goal)
def e19b_4x4_r1235_s_deps : List Bound := []
def e19b_4x4_r1235_s_G : Grid := mkGrid e19b_4x4_r1235_s_mask e19b_4x4_r1235_s_goal e19b_4x4_r1235_s_ones e19b_4x4_r1235_s_zeros
def e19b_4x4_r1235_s_W : List Wire := e19b_4x4_r1235_s_stock.map (mkInitWire e19b_4x4_r1235_s_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e19b_4x4_r1235_s_c0 : PLift (checkRootsTop e19b_4x4_r1235_s_G e19b_4x4_r1235_s_goal e19b_4x4_r1235_s_deps 8 1 e19b_4x4_r1235_s_W = true) :=
  ⟨by decide +kernel⟩
theorem e19b_4x4_r1235_s_L : Lower e19b_4x4_r1235_s_mask e19b_4x4_r1235_s_stock e19b_4x4_r1235_s_goal 1 9 := by
  apply lowerSearch (ones := e19b_4x4_r1235_s_ones) (zeros := e19b_4x4_r1235_s_zeros) (bounds := e19b_4x4_r1235_s_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e19b_4x4_r1235_s_c0.down

def e19c_5x3_c025_s_mask : Word := 40359057728
def e19c_5x3_c025_s_goal : Word := 84297728
def e19c_5x3_c025_s_stock : List Word := [2368, 151552, 9699328, 620756992, 4363141376, 34905131008]
def e19c_5x3_c025_s_ones : List Nat := [11, 14, 17, 18, 24, 26]
def e19c_5x3_c025_s_zeros : List Nat := [6, 8, 12, 20, 23, 29, 30, 32, 35]
def e19c_5x3_c025_s_B : Bound := (e19c_5x3_c025_s_mask, e19c_5x3_c025_s_stock, 1, 9, e19c_5x3_c025_s_goal)
def e19c_5x3_c025_s_deps : List Bound := []
def e19c_5x3_c025_s_G : Grid := mkGrid e19c_5x3_c025_s_mask e19c_5x3_c025_s_goal e19c_5x3_c025_s_ones e19c_5x3_c025_s_zeros
def e19c_5x3_c025_s_W : List Wire := e19c_5x3_c025_s_stock.map (mkInitWire e19c_5x3_c025_s_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e19c_5x3_c025_s_c0 : PLift (checkRootsTop e19c_5x3_c025_s_G e19c_5x3_c025_s_goal e19c_5x3_c025_s_deps 8 1 e19c_5x3_c025_s_W = true) :=
  ⟨by decide +kernel⟩
theorem e19c_5x3_c025_s_L : Lower e19c_5x3_c025_s_mask e19c_5x3_c025_s_stock e19c_5x3_c025_s_goal 1 9 := by
  apply lowerSearch (ones := e19c_5x3_c025_s_ones) (zeros := e19c_5x3_c025_s_zeros) (bounds := e19c_5x3_c025_s_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e19c_5x3_c025_s_c0.down

def e19d_5x3_c035_s_mask : Word := 44722199104
def e19d_5x3_c035_s_goal : Word := 19302912
def e19d_5x3_c035_s_stock : List Word := [2624, 167936, 10747904, 687865856, 8726282752, 34905131008]
def e19d_5x3_c035_s_ones : List Nat := [9, 11, 15, 17, 18, 21, 24]
def e19d_5x3_c035_s_zeros : List Nat := [6, 12, 23, 27, 29, 30, 33, 35]
def e19d_5x3_c035_s_B : Bound := (e19d_5x3_c035_s_mask, e19d_5x3_c035_s_stock, 1, 9, e19d_5x3_c035_s_goal)
def e19d_5x3_c035_s_deps : List Bound := []
def e19d_5x3_c035_s_G : Grid := mkGrid e19d_5x3_c035_s_mask e19d_5x3_c035_s_goal e19d_5x3_c035_s_ones e19d_5x3_c035_s_zeros
def e19d_5x3_c035_s_W : List Wire := e19d_5x3_c035_s_stock.map (mkInitWire e19d_5x3_c035_s_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e19d_5x3_c035_s_c0 : PLift (checkRootsTop e19d_5x3_c035_s_G e19d_5x3_c035_s_goal e19d_5x3_c035_s_deps 8 1 e19d_5x3_c035_s_W = true) :=
  ⟨by decide +kernel⟩
theorem e19d_5x3_c035_s_L : Lower e19d_5x3_c035_s_mask e19d_5x3_c035_s_stock e19d_5x3_c035_s_goal 1 9 := by
  apply lowerSearch (ones := e19d_5x3_c035_s_ones) (zeros := e19d_5x3_c035_s_zeros) (bounds := e19d_5x3_c035_s_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e19d_5x3_c035_s_c0.down

def b19_5x4_s_mask : Word := 49085340480
def b19_5x4_s_goal : Word := 86428160
def b19_5x4_s_stock : List Word := [2880, 184320, 11796480, 754974720, 4363141376, 8726282752, 34905131008]
def b19_5x4_s_ones : List Nat := [9, 11, 14, 15, 17, 18, 21, 24, 26]
def b19_5x4_s_zeros : List Nat := [6, 8, 12, 20, 23, 27, 29, 30, 32, 33, 35]
def b19_5x4_s_B : Bound := (b19_5x4_s_mask, b19_5x4_s_stock, 1, 12, b19_5x4_s_goal)
def b19_5x4_s_deps : List Bound := [b03_4x3_c023_B, b16_4x4_r2345_s_B, b17_4x4_r1345_s_B, b18_5x3_s_B, e19b_4x4_r1235_s_B, e19c_5x3_c025_s_B, e19d_5x3_c035_s_B]
def b19_5x4_s_G : Grid := mkGrid b19_5x4_s_mask b19_5x4_s_goal b19_5x4_s_ones b19_5x4_s_zeros
def b19_5x4_s_W : List Wire := b19_5x4_s_stock.map (mkInitWire b19_5x4_s_G)
def b19_5x4_s_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => checkRoots G b19_5x4_s_goal b19_5x4_s_deps 11 1 [w1, w2, w3, w4, w5, w6] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c0 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p0 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => checkRoots G b19_5x4_s_goal b19_5x4_s_deps 11 1 [w2, w3, w4, w5, w6] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c1 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p1 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6] => checkRoots G b19_5x4_s_goal b19_5x4_s_deps 11 1 [w3, w4, w5, w6] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c2 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p2 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6] => checkRoots G b19_5x4_s_goal b19_5x4_s_deps 11 1 [w4, w5, w6] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c3 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p3 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5, w6] => checkRoots G b19_5x4_s_goal b19_5x4_s_deps 11 1 [w5, w6] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c4 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p4 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _, w6] => checkRoots G b19_5x4_s_goal b19_5x4_s_deps 11 1 [w6] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c5 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p5 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, _] => checkRoots G b19_5x4_s_goal b19_5x4_s_deps 11 1 [] [w5, w4, w3, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c6 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p6 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => Bool.rec true (Bool.rec true (node G b19_5x4_s_goal b19_5x4_s_deps 11 true false 5 [w6, w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w6, w5, w4, w3, w2, w1, w0]))) (Nat.ble 7 12) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c7 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p7 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w6 [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) [w5, w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c8 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p8 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w5 [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) [w4, w3, w2, w1, w0] (Nat.lor 0 w6.pR) (Nat.lor 0 w6.nR) [w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c9 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p9 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w4 [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) [w3, w2, w1, w0] (Nat.lor (Nat.lor 0 w6.pR) w5.pR) (Nat.lor (Nat.lor 0 w6.nR) w5.nR) [w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c10 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p10 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p11 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => candPair G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w3 w2 (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) (unionN [w1, w0])) (revK [w4, w5, w6] [w1, w0]) [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) (Nat.land w3.w w2.w) (fun _ => andW G w3 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c11 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p11 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p12 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => candPair G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w3 w2 (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) (unionN [w1, w0])) (revK [w4, w5, w6] [w1, w0]) [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) (Nat.lor w3.w w2.w) (fun _ => orW G w3 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c12 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p12 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p13 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w3 [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) [w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w2.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w2.nR) [w2, w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c13 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p13 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p14 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => candPair G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w2 w1 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w3.pR) (unionP [w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w3.nR) (unionN [w0])) (revK [w3, w4, w5, w6] [w0]) [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) (Nat.land w2.w w1.w) (fun _ => andW G w2 w1) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c14 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p14 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p15 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => candPair G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w2 w1 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w3.pR) (unionP [w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w3.nR) (unionN [w0])) (revK [w3, w4, w5, w6] [w0]) [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) (Nat.lor w2.w w1.w) (fun _ => orW G w2 w1) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c15 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p15 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p16 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 4 0 [w6, w5, w4, w3, w2, w1, w0] w2 [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) [w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w3.pR) w1.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w3.nR) w1.nR) [w1, w3, w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c16 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p16 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p17 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => outerK G true 4 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) [w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w3.pR) w2.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w3.nR) w2.nR) [w2, w3, w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c17 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p17 = true) := ⟨by decide +kernel⟩
def b19_5x4_s_p18 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => notLoop G 4 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G b19_5x4_s_goal b19_5x4_s_deps 10 false) [w6, w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b19_5x4_s_c18 : PLift (runW b19_5x4_s_G b19_5x4_s_W b19_5x4_s_p18 = true) := ⟨by decide +kernel⟩
theorem b19_5x4_s_ok : checkRootsTop b19_5x4_s_G b19_5x4_s_goal b19_5x4_s_deps 11 1 b19_5x4_s_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 : Wire) (hc0 : b19_5x4_s_p0 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc1 : b19_5x4_s_p1 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc2 : b19_5x4_s_p2 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc3 : b19_5x4_s_p3 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc4 : b19_5x4_s_p4 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc5 : b19_5x4_s_p5 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc6 : b19_5x4_s_p6 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc7 : b19_5x4_s_p7 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc8 : b19_5x4_s_p8 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc9 : b19_5x4_s_p9 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc10 : b19_5x4_s_p10 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc11 : b19_5x4_s_p11 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc12 : b19_5x4_s_p12 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc13 : b19_5x4_s_p13 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc14 : b19_5x4_s_p14 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc15 : b19_5x4_s_p15 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc16 : b19_5x4_s_p16 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc17 : b19_5x4_s_p17 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc18 : b19_5x4_s_p18 G [w0, w1, w2, w3, w4, w5, w6] = true), checkRoots G b19_5x4_s_goal b19_5x4_s_deps 11 1 [w0, w1, w2, w3, w4, w5, w6] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18; dsimp only [b19_5x4_s_p0, b19_5x4_s_p1, b19_5x4_s_p2, b19_5x4_s_p3, b19_5x4_s_p4, b19_5x4_s_p5, b19_5x4_s_p6, b19_5x4_s_p7, b19_5x4_s_p8, b19_5x4_s_p9, b19_5x4_s_p10, b19_5x4_s_p11, b19_5x4_s_p12, b19_5x4_s_p13, b19_5x4_s_p14, b19_5x4_s_p15, b19_5x4_s_p16, b19_5x4_s_p17, b19_5x4_s_p18] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRootOne_split; (exact hc7); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc8); apply outerK_split; (exact hc9); apply outerK_split; (exact hc10); apply outerK_split; (apply innerK_split; (exact hc11); (exact hc12); exact hc13); apply outerK_split; (apply innerK_split; (exact hc14); (exact hc15); exact hc16); exact hc17); intro _; exact hc18
  exact h b19_5x4_s_G _ _ _ _ _ _ _ (unforce b19_5x4_s_c0) (unforce b19_5x4_s_c1) (unforce b19_5x4_s_c2) (unforce b19_5x4_s_c3) (unforce b19_5x4_s_c4) (unforce b19_5x4_s_c5) (unforce b19_5x4_s_c6) (unforce b19_5x4_s_c7) (unforce b19_5x4_s_c8) (unforce b19_5x4_s_c9) (unforce b19_5x4_s_c10) (unforce b19_5x4_s_c11) (unforce b19_5x4_s_c12) (unforce b19_5x4_s_c13) (unforce b19_5x4_s_c14) (unforce b19_5x4_s_c15) (unforce b19_5x4_s_c16) (unforce b19_5x4_s_c17) (unforce b19_5x4_s_c18)
theorem b19_5x4_s_L : Lower b19_5x4_s_mask b19_5x4_s_stock b19_5x4_s_goal 1 12 := by
  apply lowerSearch (ones := b19_5x4_s_ones) (zeros := b19_5x4_s_zeros) (bounds := b19_5x4_s_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b19_5x4_s_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b03_4x3_c023_L
    · exact b16_4x4_r2345_s_L
    · exact b17_4x4_r1345_s_L
    · exact b18_5x3_s_L
    · exact e19b_4x4_r1235_s_L
    · exact e19c_5x3_c025_s_L
    · exact e19d_5x3_c035_s_L
  · intro b hb; simp only [b19_5x4_s_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b19_5x4_s_ok

def b20_6x5_nor5_noc0_mask : Word := 66537906045
def b20_6x5_nor5_noc0_goal : Word := 86429244
def b20_6x5_nor5_noc0_stock : List Word := [61, 3904, 249856, 15990784, 1023410176, 4363141380, 8726282760, 17452565520, 34905131040]
def b20_6x5_nor5_noc0_ones : List Nat := [2, 3, 4, 5, 9, 10, 11, 14, 15, 17, 18, 21, 24, 26]
def b20_6x5_nor5_noc0_zeros : List Nat := [0, 6, 8, 12, 16, 20, 22, 23, 27, 28, 29, 30, 32, 33, 34, 35]
def b20_6x5_nor5_noc0_B : Bound := (b20_6x5_nor5_noc0_mask, b20_6x5_nor5_noc0_stock, 1, 14, b20_6x5_nor5_noc0_goal)
def b20_6x5_nor5_noc0_deps : List Bound := [b19_5x4_s_B]
def b20_6x5_nor5_noc0_G : Grid := mkGrid b20_6x5_nor5_noc0_mask b20_6x5_nor5_noc0_goal b20_6x5_nor5_noc0_ones b20_6x5_nor5_noc0_zeros
def b20_6x5_nor5_noc0_W : List Wire := b20_6x5_nor5_noc0_stock.map (mkInitWire b20_6x5_nor5_noc0_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b20_6x5_nor5_noc0_c0 : PLift (checkRootsTop b20_6x5_nor5_noc0_G b20_6x5_nor5_noc0_goal b20_6x5_nor5_noc0_deps 13 1 b20_6x5_nor5_noc0_W = true) :=
  ⟨by decide +kernel⟩
theorem b20_6x5_nor5_noc0_L : Lower b20_6x5_nor5_noc0_mask b20_6x5_nor5_noc0_stock b20_6x5_nor5_noc0_goal 1 14 := by
  apply lowerSearch (ones := b20_6x5_nor5_noc0_ones) (zeros := b20_6x5_nor5_noc0_zeros) (bounds := b20_6x5_nor5_noc0_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b20_6x5_nor5_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b19_5x4_s_L
  · intro b hb; simp only [b20_6x5_nor5_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact b20_6x5_nor5_noc0_c0.down

def b21_4x4_r1234_1_mask : Word := 494262080
def b21_4x4_r1234_1_goal : Word := 86296064
def b21_4x4_r1234_1_stock : List Word := [1856, 118784, 7602176, 486539264, 17043520, 68174080, 136348160, 272696320]
def b21_4x4_r1234_1_ones : List Nat := [9, 10, 14, 15, 18, 21, 24, 26]
def b21_4x4_r1234_1_zeros : List Nat := [6, 8, 12, 16, 20, 22, 27, 28]
def b21_4x4_r1234_1_B : Bound := (b21_4x4_r1234_1_mask, b21_4x4_r1234_1_stock, 1, 10, b21_4x4_r1234_1_goal)
def b21_4x4_r1234_1_deps : List Bound := [b01_3x4_r134_B, b02_3x4_r124_B, b03_4x3_c023_B, b04_4x3_c024_B, b10_4x4_r1234_m_B]
def b21_4x4_r1234_1_G : Grid := mkGrid b21_4x4_r1234_1_mask b21_4x4_r1234_1_goal b21_4x4_r1234_1_ones b21_4x4_r1234_1_zeros
def b21_4x4_r1234_1_W : List Wire := b21_4x4_r1234_1_stock.map (mkInitWire b21_4x4_r1234_1_G)
def b21_4x4_r1234_1_p0 (G : Grid) : List Wire → Bool | [_, _, w2, w3, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w2, w3, w4, w5, w6, w7] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c0 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p0 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p1 (G : Grid) : List Wire → Bool | [_, w1, _, w3, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w3, w4, w5, w6, w7] [w1] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c1 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p1 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p2 (G : Grid) : List Wire → Bool | [_, w1, w2, _, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w4, w5, w6, w7] [w2, w1] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c2 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p2 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p3 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, _, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w5, w6, w7] [w3, w2, w1] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c3 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p3 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p4 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w5, w6, w7] [w4, w3, w2, w1] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c4 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p4 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p5 (G : Grid) : List Wire → Bool | [w0, _, _, w3, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w3, w4, w5, w6, w7] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c5 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p5 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p6 (G : Grid) : List Wire → Bool | [w0, _, w2, _, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w4, w5, w6, w7] [w2, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c6 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p6 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p7 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, _, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w5, w6, w7] [w3, w2, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c7 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p7 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p8 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, _, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w6, w7] [w4, w3, w2, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c8 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p8 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p9 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, _, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w7] [w5, w4, w3, w2, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c9 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p9 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p10 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6, _] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [] [w6, w5, w4, w3, w2, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c10 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p10 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p11 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [] [w7, w6, w5, w4, w3, w2, w0] 7 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c11 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p11 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p12 (G : Grid) : List Wire → Bool | [w0, w1, _, _, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w4, w5, w6, w7] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c12 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p12 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p13 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, _, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w5, w6, w7] [w3, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c13 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p13 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p14 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, _, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w6, w7] [w4, w3, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c14 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p14 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p15 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, _, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w7] [w5, w4, w3, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c15 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p15 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p16 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, _] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [] [w6, w5, w4, w3, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c16 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p16 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p17 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [] [w7, w6, w5, w4, w3, w1, w0] 7 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c17 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p17 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p18 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, _, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w5, w6, w7] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c18 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p18 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p19 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w5, w6, w7] [w4, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c19 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p19 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p20 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w5, w6, w7] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c20 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p20 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p21 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w6, w7] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c21 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p21 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p22 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, _, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w7] [w5, w4, w3, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c22 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p22 = true) := ⟨by decide +kernel⟩
def b21_4x4_r1234_1_p23 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7] => checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w7] [w6, w5, w4, w3, w2, w1, w0] 7 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b21_4x4_r1234_1_c23 : PLift (runW b21_4x4_r1234_1_G b21_4x4_r1234_1_W b21_4x4_r1234_1_p23 = true) := ⟨by decide +kernel⟩
theorem b21_4x4_r1234_1_ok : checkRootsTop b21_4x4_r1234_1_G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 b21_4x4_r1234_1_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 w7 : Wire) (hc0 : b21_4x4_r1234_1_p0 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc1 : b21_4x4_r1234_1_p1 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc2 : b21_4x4_r1234_1_p2 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc3 : b21_4x4_r1234_1_p3 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc4 : b21_4x4_r1234_1_p4 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc5 : b21_4x4_r1234_1_p5 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc6 : b21_4x4_r1234_1_p6 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc7 : b21_4x4_r1234_1_p7 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc8 : b21_4x4_r1234_1_p8 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc9 : b21_4x4_r1234_1_p9 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc10 : b21_4x4_r1234_1_p10 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc11 : b21_4x4_r1234_1_p11 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc12 : b21_4x4_r1234_1_p12 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc13 : b21_4x4_r1234_1_p13 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc14 : b21_4x4_r1234_1_p14 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc15 : b21_4x4_r1234_1_p15 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc16 : b21_4x4_r1234_1_p16 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc17 : b21_4x4_r1234_1_p17 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc18 : b21_4x4_r1234_1_p18 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc19 : b21_4x4_r1234_1_p19 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc20 : b21_4x4_r1234_1_p20 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc21 : b21_4x4_r1234_1_p21 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc22 : b21_4x4_r1234_1_p22 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc23 : b21_4x4_r1234_1_p23 G [w0, w1, w2, w3, w4, w5, w6, w7] = true), checkRoots G b21_4x4_r1234_1_goal b21_4x4_r1234_1_deps 9 1 [w0, w1, w2, w3, w4, w5, w6, w7] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 w7 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22 hc23; dsimp only [b21_4x4_r1234_1_p0, b21_4x4_r1234_1_p1, b21_4x4_r1234_1_p2, b21_4x4_r1234_1_p3, b21_4x4_r1234_1_p4, b21_4x4_r1234_1_p5, b21_4x4_r1234_1_p6, b21_4x4_r1234_1_p7, b21_4x4_r1234_1_p8, b21_4x4_r1234_1_p9, b21_4x4_r1234_1_p10, b21_4x4_r1234_1_p11, b21_4x4_r1234_1_p12, b21_4x4_r1234_1_p13, b21_4x4_r1234_1_p14, b21_4x4_r1234_1_p15, b21_4x4_r1234_1_p16, b21_4x4_r1234_1_p17, b21_4x4_r1234_1_p18, b21_4x4_r1234_1_p19, b21_4x4_r1234_1_p20, b21_4x4_r1234_1_p21, b21_4x4_r1234_1_p22, b21_4x4_r1234_1_p23] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22 hc23; apply checkRoots_split; (apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; exact hc4); intro _; apply checkRoots_split; (apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRoots_split; (exact hc7); intro _; apply checkRoots_split; (exact hc8); intro _; apply checkRoots_split; (exact hc9); intro _; apply checkRoots_split; (exact hc10); intro _; exact hc11); intro _; apply checkRoots_split; (apply checkRoots_split; (exact hc12); intro _; apply checkRoots_split; (exact hc13); intro _; apply checkRoots_split; (exact hc14); intro _; apply checkRoots_split; (exact hc15); intro _; apply checkRoots_split; (exact hc16); intro _; exact hc17); intro _; apply checkRoots_split; (apply checkRoots_split; (exact hc18); intro _; exact hc19); intro _; apply checkRoots_split; (exact hc20); intro _; apply checkRoots_split; (exact hc21); intro _; apply checkRoots_split; (exact hc22); intro _; exact hc23
  exact h b21_4x4_r1234_1_G _ _ _ _ _ _ _ _ (unforce b21_4x4_r1234_1_c0) (unforce b21_4x4_r1234_1_c1) (unforce b21_4x4_r1234_1_c2) (unforce b21_4x4_r1234_1_c3) (unforce b21_4x4_r1234_1_c4) (unforce b21_4x4_r1234_1_c5) (unforce b21_4x4_r1234_1_c6) (unforce b21_4x4_r1234_1_c7) (unforce b21_4x4_r1234_1_c8) (unforce b21_4x4_r1234_1_c9) (unforce b21_4x4_r1234_1_c10) (unforce b21_4x4_r1234_1_c11) (unforce b21_4x4_r1234_1_c12) (unforce b21_4x4_r1234_1_c13) (unforce b21_4x4_r1234_1_c14) (unforce b21_4x4_r1234_1_c15) (unforce b21_4x4_r1234_1_c16) (unforce b21_4x4_r1234_1_c17) (unforce b21_4x4_r1234_1_c18) (unforce b21_4x4_r1234_1_c19) (unforce b21_4x4_r1234_1_c20) (unforce b21_4x4_r1234_1_c21) (unforce b21_4x4_r1234_1_c22) (unforce b21_4x4_r1234_1_c23)
theorem b21_4x4_r1234_1_L : Lower b21_4x4_r1234_1_mask b21_4x4_r1234_1_stock b21_4x4_r1234_1_goal 1 10 := by
  apply lowerSearch (ones := b21_4x4_r1234_1_ones) (zeros := b21_4x4_r1234_1_zeros) (bounds := b21_4x4_r1234_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b21_4x4_r1234_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact b01_3x4_r134_L
    · exact b02_3x4_r124_L
    · exact b03_4x3_c023_L
    · exact b04_4x3_c024_L
    · exact b10_4x4_r1234_m_L
  · intro b hb; simp only [b21_4x4_r1234_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b21_4x4_r1234_1_ok

def b22_4x4_c0345_noc0_mask : Word := 971480640
def b22_4x4_c0345_noc0_goal : Word := 19303936
def b22_4x4_c0345_noc0_stock : List Word := [3648, 233472, 14942208, 956301312, 136348160, 272696320, 545392640]
def b22_4x4_c0345_noc0_ones : List Nat := [9, 10, 11, 15, 17, 18, 21, 24]
def b22_4x4_c0345_noc0_zeros : List Nat := [6, 12, 16, 22, 23, 27, 28, 29]
def b22_4x4_c0345_noc0_B : Bound := (b22_4x4_c0345_noc0_mask, b22_4x4_c0345_noc0_stock, 1, 10, b22_4x4_c0345_noc0_goal)
def b22_4x4_c0345_noc0_deps : List Bound := []
def b22_4x4_c0345_noc0_G : Grid := mkGrid b22_4x4_c0345_noc0_mask b22_4x4_c0345_noc0_goal b22_4x4_c0345_noc0_ones b22_4x4_c0345_noc0_zeros
def b22_4x4_c0345_noc0_W : List Wire := b22_4x4_c0345_noc0_stock.map (mkInitWire b22_4x4_c0345_noc0_G)
def b22_4x4_c0345_noc0_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => checkRoots G b22_4x4_c0345_noc0_goal b22_4x4_c0345_noc0_deps 9 1 [w1, w2, w3, w4, w5, w6] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b22_4x4_c0345_noc0_c0 : PLift (runW b22_4x4_c0345_noc0_G b22_4x4_c0345_noc0_W b22_4x4_c0345_noc0_p0 = true) := ⟨by decide +kernel⟩
def b22_4x4_c0345_noc0_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => checkRoots G b22_4x4_c0345_noc0_goal b22_4x4_c0345_noc0_deps 9 1 [w2, w3, w4, w5, w6] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b22_4x4_c0345_noc0_c1 : PLift (runW b22_4x4_c0345_noc0_G b22_4x4_c0345_noc0_W b22_4x4_c0345_noc0_p1 = true) := ⟨by decide +kernel⟩
def b22_4x4_c0345_noc0_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6] => checkRoots G b22_4x4_c0345_noc0_goal b22_4x4_c0345_noc0_deps 9 1 [w3, w4, w5, w6] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b22_4x4_c0345_noc0_c2 : PLift (runW b22_4x4_c0345_noc0_G b22_4x4_c0345_noc0_W b22_4x4_c0345_noc0_p2 = true) := ⟨by decide +kernel⟩
def b22_4x4_c0345_noc0_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6] => checkRoots G b22_4x4_c0345_noc0_goal b22_4x4_c0345_noc0_deps 9 1 [w4, w5, w6] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b22_4x4_c0345_noc0_c3 : PLift (runW b22_4x4_c0345_noc0_G b22_4x4_c0345_noc0_W b22_4x4_c0345_noc0_p3 = true) := ⟨by decide +kernel⟩
def b22_4x4_c0345_noc0_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => checkRoots G b22_4x4_c0345_noc0_goal b22_4x4_c0345_noc0_deps 9 1 [w4, w5, w6] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b22_4x4_c0345_noc0_c4 : PLift (runW b22_4x4_c0345_noc0_G b22_4x4_c0345_noc0_W b22_4x4_c0345_noc0_p4 = true) := ⟨by decide +kernel⟩
theorem b22_4x4_c0345_noc0_ok : checkRootsTop b22_4x4_c0345_noc0_G b22_4x4_c0345_noc0_goal b22_4x4_c0345_noc0_deps 9 1 b22_4x4_c0345_noc0_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 : Wire) (hc0 : b22_4x4_c0345_noc0_p0 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc1 : b22_4x4_c0345_noc0_p1 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc2 : b22_4x4_c0345_noc0_p2 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc3 : b22_4x4_c0345_noc0_p3 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc4 : b22_4x4_c0345_noc0_p4 G [w0, w1, w2, w3, w4, w5, w6] = true), checkRoots G b22_4x4_c0345_noc0_goal b22_4x4_c0345_noc0_deps 9 1 [w0, w1, w2, w3, w4, w5, w6] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 hc0 hc1 hc2 hc3 hc4; dsimp only [b22_4x4_c0345_noc0_p0, b22_4x4_c0345_noc0_p1, b22_4x4_c0345_noc0_p2, b22_4x4_c0345_noc0_p3, b22_4x4_c0345_noc0_p4] at hc0 hc1 hc2 hc3 hc4; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; exact hc4
  exact h b22_4x4_c0345_noc0_G _ _ _ _ _ _ _ (unforce b22_4x4_c0345_noc0_c0) (unforce b22_4x4_c0345_noc0_c1) (unforce b22_4x4_c0345_noc0_c2) (unforce b22_4x4_c0345_noc0_c3) (unforce b22_4x4_c0345_noc0_c4)
theorem b22_4x4_c0345_noc0_L : Lower b22_4x4_c0345_noc0_mask b22_4x4_c0345_noc0_stock b22_4x4_c0345_noc0_goal 1 10 := by
  apply lowerSearch (ones := b22_4x4_c0345_noc0_ones) (zeros := b22_4x4_c0345_noc0_zeros) (bounds := b22_4x4_c0345_noc0_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact b22_4x4_c0345_noc0_ok

def b23_4x4_c0245_noc0_mask : Word := 903306560
def b23_4x4_c0245_noc0_goal : Word := 84298752
def b23_4x4_c0245_noc0_stock : List Word := [3392, 217088, 13893632, 889192448, 68174080, 272696320, 545392640]
def b23_4x4_c0245_noc0_ones : List Nat := [10, 11, 14, 17, 18, 24, 26]
def b23_4x4_c0245_noc0_zeros : List Nat := [6, 8, 12, 16, 20, 22, 23, 28, 29]
def b23_4x4_c0245_noc0_B : Bound := (b23_4x4_c0245_noc0_mask, b23_4x4_c0245_noc0_stock, 1, 10, b23_4x4_c0245_noc0_goal)
def b23_4x4_c0245_noc0_deps : List Bound := [b04_4x3_c024_B]
def b23_4x4_c0245_noc0_G : Grid := mkGrid b23_4x4_c0245_noc0_mask b23_4x4_c0245_noc0_goal b23_4x4_c0245_noc0_ones b23_4x4_c0245_noc0_zeros
def b23_4x4_c0245_noc0_W : List Wire := b23_4x4_c0245_noc0_stock.map (mkInitWire b23_4x4_c0245_noc0_G)
def b23_4x4_c0245_noc0_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => checkRoots G b23_4x4_c0245_noc0_goal b23_4x4_c0245_noc0_deps 9 1 [w1, w2, w3, w4, w5, w6] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b23_4x4_c0245_noc0_c0 : PLift (runW b23_4x4_c0245_noc0_G b23_4x4_c0245_noc0_W b23_4x4_c0245_noc0_p0 = true) := ⟨by decide +kernel⟩
def b23_4x4_c0245_noc0_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => checkRoots G b23_4x4_c0245_noc0_goal b23_4x4_c0245_noc0_deps 9 1 [w2, w3, w4, w5, w6] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b23_4x4_c0245_noc0_c1 : PLift (runW b23_4x4_c0245_noc0_G b23_4x4_c0245_noc0_W b23_4x4_c0245_noc0_p1 = true) := ⟨by decide +kernel⟩
def b23_4x4_c0245_noc0_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6] => checkRoots G b23_4x4_c0245_noc0_goal b23_4x4_c0245_noc0_deps 9 1 [w3, w4, w5, w6] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b23_4x4_c0245_noc0_c2 : PLift (runW b23_4x4_c0245_noc0_G b23_4x4_c0245_noc0_W b23_4x4_c0245_noc0_p2 = true) := ⟨by decide +kernel⟩
def b23_4x4_c0245_noc0_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6] => checkRoots G b23_4x4_c0245_noc0_goal b23_4x4_c0245_noc0_deps 9 1 [w4, w5, w6] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b23_4x4_c0245_noc0_c3 : PLift (runW b23_4x4_c0245_noc0_G b23_4x4_c0245_noc0_W b23_4x4_c0245_noc0_p3 = true) := ⟨by decide +kernel⟩
def b23_4x4_c0245_noc0_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => checkRoots G b23_4x4_c0245_noc0_goal b23_4x4_c0245_noc0_deps 9 1 [w4, w5, w6] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b23_4x4_c0245_noc0_c4 : PLift (runW b23_4x4_c0245_noc0_G b23_4x4_c0245_noc0_W b23_4x4_c0245_noc0_p4 = true) := ⟨by decide +kernel⟩
theorem b23_4x4_c0245_noc0_ok : checkRootsTop b23_4x4_c0245_noc0_G b23_4x4_c0245_noc0_goal b23_4x4_c0245_noc0_deps 9 1 b23_4x4_c0245_noc0_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 : Wire) (hc0 : b23_4x4_c0245_noc0_p0 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc1 : b23_4x4_c0245_noc0_p1 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc2 : b23_4x4_c0245_noc0_p2 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc3 : b23_4x4_c0245_noc0_p3 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc4 : b23_4x4_c0245_noc0_p4 G [w0, w1, w2, w3, w4, w5, w6] = true), checkRoots G b23_4x4_c0245_noc0_goal b23_4x4_c0245_noc0_deps 9 1 [w0, w1, w2, w3, w4, w5, w6] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 hc0 hc1 hc2 hc3 hc4; dsimp only [b23_4x4_c0245_noc0_p0, b23_4x4_c0245_noc0_p1, b23_4x4_c0245_noc0_p2, b23_4x4_c0245_noc0_p3, b23_4x4_c0245_noc0_p4] at hc0 hc1 hc2 hc3 hc4; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; exact hc4
  exact h b23_4x4_c0245_noc0_G _ _ _ _ _ _ _ (unforce b23_4x4_c0245_noc0_c0) (unforce b23_4x4_c0245_noc0_c1) (unforce b23_4x4_c0245_noc0_c2) (unforce b23_4x4_c0245_noc0_c3) (unforce b23_4x4_c0245_noc0_c4)
theorem b23_4x4_c0245_noc0_L : Lower b23_4x4_c0245_noc0_mask b23_4x4_c0245_noc0_stock b23_4x4_c0245_noc0_goal 1 10 := by
  apply lowerSearch (ones := b23_4x4_c0245_noc0_ones) (zeros := b23_4x4_c0245_noc0_zeros) (bounds := b23_4x4_c0245_noc0_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b23_4x4_c0245_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b04_4x3_c024_L
  · intro b hb; simp only [b23_4x4_c0245_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact b23_4x4_c0245_noc0_ok

def b24_4x4_c0235_noc0_mask : Word := 766958400
def b24_4x4_c0235_noc0_goal : Word := 86428160
def b24_4x4_c0235_noc0_stock : List Word := [2880, 184320, 11796480, 754974720, 68174080, 136348160, 545392640]
def b24_4x4_c0235_noc0_ones : List Nat := [9, 11, 14, 15, 17, 18, 21, 24, 26]
def b24_4x4_c0235_noc0_zeros : List Nat := [6, 8, 12, 20, 23, 27, 29]
def b24_4x4_c0235_noc0_B : Bound := (b24_4x4_c0235_noc0_mask, b24_4x4_c0235_noc0_stock, 1, 10, b24_4x4_c0235_noc0_goal)
def b24_4x4_c0235_noc0_deps : List Bound := [b03_4x3_c023_B]
def b24_4x4_c0235_noc0_G : Grid := mkGrid b24_4x4_c0235_noc0_mask b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_ones b24_4x4_c0235_noc0_zeros
def b24_4x4_c0235_noc0_W : List Wire := b24_4x4_c0235_noc0_stock.map (mkInitWire b24_4x4_c0235_noc0_G)
def b24_4x4_c0235_noc0_p0 (G : Grid) : List Wire → Bool | [_, _, w2, w3, w4, w5, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w2, w3, w4, w5, w6] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c0 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p0 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p1 (G : Grid) : List Wire → Bool | [_, w1, _, w3, w4, w5, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w3, w4, w5, w6] [w1] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c1 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p1 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p2 (G : Grid) : List Wire → Bool | [_, w1, w2, _, w4, w5, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w4, w5, w6] [w2, w1] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c2 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p2 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p3 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, _, w5, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w5, w6] [w3, w2, w1] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c3 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p3 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p4 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, _, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w6] [w4, w3, w2, w1] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c4 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p4 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p5 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, _] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [] [w5, w4, w3, w2, w1] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c5 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p5 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p6 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => Bool.rec true (Bool.rec true (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 true false 4 [w6, w5, w4, w3, w2, w1] []) (cut0OK G.fullG (unionP [w6, w5, w4, w3, w2, w1]))) (Nat.ble 6 10) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c6 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p6 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p7 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1] w6 [] (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 8 false) [w5, w4, w3, w2, w1] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c7 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p7 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p8 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => outerK G true 3 0 [w6, w5, w4, w3, w2, w1] [] (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 8 false) [w5, w4, w3, w2, w1] (Nat.lor 0 w6.pR) (Nat.lor 0 w6.nR) [w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c8 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p8 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p9 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => notLoop G 3 0 [w6, w5, w4, w3, w2, w1] [] (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 8 false) [w6, w5, w4, w3, w2, w1] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c9 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p9 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p10 (G : Grid) : List Wire → Bool | [w0, _, _, w3, w4, w5, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w3, w4, w5, w6] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c10 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p10 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p11 (G : Grid) : List Wire → Bool | [w0, _, w2, _, w4, w5, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w4, w5, w6] [w2, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c11 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p11 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p12 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, _, w5, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w5, w6] [w3, w2, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c12 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p12 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p13 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, _, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w6] [w4, w3, w2, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c13 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p13 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p14 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, _] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [] [w5, w4, w3, w2, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c14 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p14 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p15 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => Bool.rec true (Bool.rec true (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 true false 4 [w6, w5, w4, w3, w2, w0] []) (cut0OK G.fullG (unionP [w6, w5, w4, w3, w2, w0]))) (Nat.ble 6 10) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c15 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p15 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p16 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w0] w6 [] (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 8 false) [w5, w4, w3, w2, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c16 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p16 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p17 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w0] w5 [] (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 8 false) [w4, w3, w2, w0] (Nat.lor 0 w6.pR) (Nat.lor 0 w6.nR) [w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c17 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p17 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p18 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => outerK G true 3 0 [w6, w5, w4, w3, w2, w0] [] (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 8 false) [w4, w3, w2, w0] (Nat.lor (Nat.lor 0 w6.pR) w5.pR) (Nat.lor (Nat.lor 0 w6.nR) w5.nR) [w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c18 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p18 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p19 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => notLoop G 3 0 [w6, w5, w4, w3, w2, w0] [] (node G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 8 false) [w6, w5, w4, w3, w2, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c19 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p19 = true) := ⟨by decide +kernel⟩
def b24_4x4_c0235_noc0_p20 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w2, w3, w4, w5, w6] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b24_4x4_c0235_noc0_c20 : PLift (runW b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_W b24_4x4_c0235_noc0_p20 = true) := ⟨by decide +kernel⟩
theorem b24_4x4_c0235_noc0_ok : checkRootsTop b24_4x4_c0235_noc0_G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 b24_4x4_c0235_noc0_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 : Wire) (hc0 : b24_4x4_c0235_noc0_p0 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc1 : b24_4x4_c0235_noc0_p1 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc2 : b24_4x4_c0235_noc0_p2 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc3 : b24_4x4_c0235_noc0_p3 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc4 : b24_4x4_c0235_noc0_p4 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc5 : b24_4x4_c0235_noc0_p5 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc6 : b24_4x4_c0235_noc0_p6 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc7 : b24_4x4_c0235_noc0_p7 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc8 : b24_4x4_c0235_noc0_p8 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc9 : b24_4x4_c0235_noc0_p9 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc10 : b24_4x4_c0235_noc0_p10 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc11 : b24_4x4_c0235_noc0_p11 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc12 : b24_4x4_c0235_noc0_p12 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc13 : b24_4x4_c0235_noc0_p13 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc14 : b24_4x4_c0235_noc0_p14 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc15 : b24_4x4_c0235_noc0_p15 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc16 : b24_4x4_c0235_noc0_p16 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc17 : b24_4x4_c0235_noc0_p17 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc18 : b24_4x4_c0235_noc0_p18 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc19 : b24_4x4_c0235_noc0_p19 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc20 : b24_4x4_c0235_noc0_p20 G [w0, w1, w2, w3, w4, w5, w6] = true), checkRoots G b24_4x4_c0235_noc0_goal b24_4x4_c0235_noc0_deps 9 1 [w0, w1, w2, w3, w4, w5, w6] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20; dsimp only [b24_4x4_c0235_noc0_p0, b24_4x4_c0235_noc0_p1, b24_4x4_c0235_noc0_p2, b24_4x4_c0235_noc0_p3, b24_4x4_c0235_noc0_p4, b24_4x4_c0235_noc0_p5, b24_4x4_c0235_noc0_p6, b24_4x4_c0235_noc0_p7, b24_4x4_c0235_noc0_p8, b24_4x4_c0235_noc0_p9, b24_4x4_c0235_noc0_p10, b24_4x4_c0235_noc0_p11, b24_4x4_c0235_noc0_p12, b24_4x4_c0235_noc0_p13, b24_4x4_c0235_noc0_p14, b24_4x4_c0235_noc0_p15, b24_4x4_c0235_noc0_p16, b24_4x4_c0235_noc0_p17, b24_4x4_c0235_noc0_p18, b24_4x4_c0235_noc0_p19, b24_4x4_c0235_noc0_p20] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20; apply checkRoots_split; (apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRootOne_split; (exact hc6); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc7); exact hc8); intro _; exact hc9); intro _; apply checkRoots_split; (apply checkRoots_split; (exact hc10); intro _; apply checkRoots_split; (exact hc11); intro _; apply checkRoots_split; (exact hc12); intro _; apply checkRoots_split; (exact hc13); intro _; apply checkRoots_split; (exact hc14); intro _; apply checkRootOne_split; (exact hc15); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc16); apply outerK_split; (exact hc17); exact hc18); intro _; exact hc19); intro _; exact hc20
  exact h b24_4x4_c0235_noc0_G _ _ _ _ _ _ _ (unforce b24_4x4_c0235_noc0_c0) (unforce b24_4x4_c0235_noc0_c1) (unforce b24_4x4_c0235_noc0_c2) (unforce b24_4x4_c0235_noc0_c3) (unforce b24_4x4_c0235_noc0_c4) (unforce b24_4x4_c0235_noc0_c5) (unforce b24_4x4_c0235_noc0_c6) (unforce b24_4x4_c0235_noc0_c7) (unforce b24_4x4_c0235_noc0_c8) (unforce b24_4x4_c0235_noc0_c9) (unforce b24_4x4_c0235_noc0_c10) (unforce b24_4x4_c0235_noc0_c11) (unforce b24_4x4_c0235_noc0_c12) (unforce b24_4x4_c0235_noc0_c13) (unforce b24_4x4_c0235_noc0_c14) (unforce b24_4x4_c0235_noc0_c15) (unforce b24_4x4_c0235_noc0_c16) (unforce b24_4x4_c0235_noc0_c17) (unforce b24_4x4_c0235_noc0_c18) (unforce b24_4x4_c0235_noc0_c19) (unforce b24_4x4_c0235_noc0_c20)
theorem b24_4x4_c0235_noc0_L : Lower b24_4x4_c0235_noc0_mask b24_4x4_c0235_noc0_stock b24_4x4_c0235_noc0_goal 1 10 := by
  apply lowerSearch (ones := b24_4x4_c0235_noc0_ones) (zeros := b24_4x4_c0235_noc0_zeros) (bounds := b24_4x4_c0235_noc0_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b24_4x4_c0235_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b03_4x3_c023_L
  · intro b hb; simp only [b24_4x4_c0235_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact b24_4x4_c0235_noc0_ok

def b25_4x5_noc0_mask : Word := 1039654720
def b25_4x5_noc0_goal : Word := 86429184
def b25_4x5_noc0_stock : List Word := [3904, 249856, 15990784, 1023410176, 68174080, 136348160, 272696320, 545392640]
def b25_4x5_noc0_ones : List Nat := [9, 10, 11, 14, 15, 17, 18, 21, 24, 26]
def b25_4x5_noc0_zeros : List Nat := [6, 8, 12, 16, 20, 22, 23, 27, 28, 29]
def b25_4x5_noc0_B : Bound := (b25_4x5_noc0_mask, b25_4x5_noc0_stock, 1, 12, b25_4x5_noc0_goal)
def b25_4x5_noc0_deps : List Bound := [b01_3x4_r134_B, b02_3x4_r124_B, b03_4x3_c023_B, b04_4x3_c024_B, b21_4x4_r1234_1_B, b22_4x4_c0345_noc0_B, b23_4x4_c0245_noc0_B, b24_4x4_c0235_noc0_B]
def b25_4x5_noc0_G : Grid := mkGrid b25_4x5_noc0_mask b25_4x5_noc0_goal b25_4x5_noc0_ones b25_4x5_noc0_zeros
def b25_4x5_noc0_W : List Wire := b25_4x5_noc0_stock.map (mkInitWire b25_4x5_noc0_G)
def b25_4x5_noc0_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6, w7] => checkRoots G b25_4x5_noc0_goal b25_4x5_noc0_deps 11 1 [w1, w2, w3, w4, w5, w6, w7] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b25_4x5_noc0_c0 : PLift (runW b25_4x5_noc0_G b25_4x5_noc0_W b25_4x5_noc0_p0 = true) := ⟨by decide +kernel⟩
def b25_4x5_noc0_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6, w7] => checkRoots G b25_4x5_noc0_goal b25_4x5_noc0_deps 11 1 [w2, w3, w4, w5, w6, w7] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b25_4x5_noc0_c1 : PLift (runW b25_4x5_noc0_G b25_4x5_noc0_W b25_4x5_noc0_p1 = true) := ⟨by decide +kernel⟩
def b25_4x5_noc0_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7] => checkRoots G b25_4x5_noc0_goal b25_4x5_noc0_deps 11 1 [w3, w4, w5, w6, w7] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b25_4x5_noc0_c2 : PLift (runW b25_4x5_noc0_G b25_4x5_noc0_W b25_4x5_noc0_p2 = true) := ⟨by decide +kernel⟩
def b25_4x5_noc0_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7] => checkRoots G b25_4x5_noc0_goal b25_4x5_noc0_deps 11 1 [w4, w5, w6, w7] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b25_4x5_noc0_c3 : PLift (runW b25_4x5_noc0_G b25_4x5_noc0_W b25_4x5_noc0_p3 = true) := ⟨by decide +kernel⟩
def b25_4x5_noc0_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7] => checkRoots G b25_4x5_noc0_goal b25_4x5_noc0_deps 11 1 [w4, w5, w6, w7] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b25_4x5_noc0_c4 : PLift (runW b25_4x5_noc0_G b25_4x5_noc0_W b25_4x5_noc0_p4 = true) := ⟨by decide +kernel⟩
theorem b25_4x5_noc0_ok : checkRootsTop b25_4x5_noc0_G b25_4x5_noc0_goal b25_4x5_noc0_deps 11 1 b25_4x5_noc0_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 w7 : Wire) (hc0 : b25_4x5_noc0_p0 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc1 : b25_4x5_noc0_p1 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc2 : b25_4x5_noc0_p2 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc3 : b25_4x5_noc0_p3 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc4 : b25_4x5_noc0_p4 G [w0, w1, w2, w3, w4, w5, w6, w7] = true), checkRoots G b25_4x5_noc0_goal b25_4x5_noc0_deps 11 1 [w0, w1, w2, w3, w4, w5, w6, w7] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 w7 hc0 hc1 hc2 hc3 hc4; dsimp only [b25_4x5_noc0_p0, b25_4x5_noc0_p1, b25_4x5_noc0_p2, b25_4x5_noc0_p3, b25_4x5_noc0_p4] at hc0 hc1 hc2 hc3 hc4; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; exact hc4
  exact h b25_4x5_noc0_G _ _ _ _ _ _ _ _ (unforce b25_4x5_noc0_c0) (unforce b25_4x5_noc0_c1) (unforce b25_4x5_noc0_c2) (unforce b25_4x5_noc0_c3) (unforce b25_4x5_noc0_c4)
theorem b25_4x5_noc0_L : Lower b25_4x5_noc0_mask b25_4x5_noc0_stock b25_4x5_noc0_goal 1 12 := by
  apply lowerSearch (ones := b25_4x5_noc0_ones) (zeros := b25_4x5_noc0_zeros) (bounds := b25_4x5_noc0_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b25_4x5_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b01_3x4_r134_L
    · exact b02_3x4_r124_L
    · exact b03_4x3_c023_L
    · exact b04_4x3_c024_L
    · exact b21_4x4_r1234_1_L
    · exact b22_4x4_c0345_noc0_L
    · exact b23_4x4_c0245_noc0_L
    · exact b24_4x4_c0235_noc0_L
  · intro b hb; simp only [b25_4x5_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b25_4x5_noc0_ok

def b26_5x5_noc0_mask : Word := 1039654781
def b26_5x5_noc0_goal : Word := 86429244
def b26_5x5_noc0_stock : List Word := [61, 3904, 249856, 15990784, 1023410176, 68174084, 136348168, 272696336, 545392672]
def b26_5x5_noc0_ones : List Nat := [2, 3, 4, 5, 9, 10, 11, 14, 15, 17, 18, 21, 24, 26]
def b26_5x5_noc0_zeros : List Nat := [0, 6, 8, 12, 16, 20, 22, 23, 27, 28, 29]
def b26_5x5_noc0_B : Bound := (b26_5x5_noc0_mask, b26_5x5_noc0_stock, 1, 13, b26_5x5_noc0_goal)
def b26_5x5_noc0_deps : List Bound := [b15_4x4_s6_B, b25_4x5_noc0_B]
def b26_5x5_noc0_G : Grid := mkGrid b26_5x5_noc0_mask b26_5x5_noc0_goal b26_5x5_noc0_ones b26_5x5_noc0_zeros
def b26_5x5_noc0_W : List Wire := b26_5x5_noc0_stock.map (mkInitWire b26_5x5_noc0_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b26_5x5_noc0_c0 : PLift (checkRootsTop b26_5x5_noc0_G b26_5x5_noc0_goal b26_5x5_noc0_deps 12 1 b26_5x5_noc0_W = true) :=
  ⟨by decide +kernel⟩
theorem b26_5x5_noc0_L : Lower b26_5x5_noc0_mask b26_5x5_noc0_stock b26_5x5_noc0_goal 1 13 := by
  apply lowerSearch (ones := b26_5x5_noc0_ones) (zeros := b26_5x5_noc0_zeros) (bounds := b26_5x5_noc0_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b26_5x5_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact b15_4x4_s6_L
    · exact b25_4x5_noc0_L
  · intro b hb; simp only [b26_5x5_noc0_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · decide
  · decide
  · exact b26_5x5_noc0_c0.down

def b27_4x4_c0345_1_mask : Word := 971480640
def b27_4x4_c0345_1_goal : Word := 19303936
def b27_4x4_c0345_1_stock : List Word := [3648, 233472, 14942208, 956301312, 17043520, 136348160, 272696320, 545392640]
def b27_4x4_c0345_1_ones : List Nat := [9, 10, 11, 15, 17, 18, 21, 24]
def b27_4x4_c0345_1_zeros : List Nat := [6, 12, 16, 22, 23, 27, 28, 29]
def b27_4x4_c0345_1_B : Bound := (b27_4x4_c0345_1_mask, b27_4x4_c0345_1_stock, 1, 9, b27_4x4_c0345_1_goal)
def b27_4x4_c0345_1_deps : List Bound := [b22_4x4_c0345_noc0_B]
def b27_4x4_c0345_1_G : Grid := mkGrid b27_4x4_c0345_1_mask b27_4x4_c0345_1_goal b27_4x4_c0345_1_ones b27_4x4_c0345_1_zeros
def b27_4x4_c0345_1_W : List Wire := b27_4x4_c0345_1_stock.map (mkInitWire b27_4x4_c0345_1_G)
def b27_4x4_c0345_1_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6, w7] => checkRoots G b27_4x4_c0345_1_goal b27_4x4_c0345_1_deps 8 1 [w1, w2, w3, w4, w5, w6, w7] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b27_4x4_c0345_1_c0 : PLift (runW b27_4x4_c0345_1_G b27_4x4_c0345_1_W b27_4x4_c0345_1_p0 = true) := ⟨by decide +kernel⟩
def b27_4x4_c0345_1_p1 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7] => checkRoots G b27_4x4_c0345_1_goal b27_4x4_c0345_1_deps 8 1 [w1, w2, w3, w4, w5, w6, w7] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b27_4x4_c0345_1_c1 : PLift (runW b27_4x4_c0345_1_G b27_4x4_c0345_1_W b27_4x4_c0345_1_p1 = true) := ⟨by decide +kernel⟩
theorem b27_4x4_c0345_1_ok : checkRootsTop b27_4x4_c0345_1_G b27_4x4_c0345_1_goal b27_4x4_c0345_1_deps 8 1 b27_4x4_c0345_1_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 w7 : Wire) (hc0 : b27_4x4_c0345_1_p0 G [w0, w1, w2, w3, w4, w5, w6, w7] = true) (hc1 : b27_4x4_c0345_1_p1 G [w0, w1, w2, w3, w4, w5, w6, w7] = true), checkRoots G b27_4x4_c0345_1_goal b27_4x4_c0345_1_deps 8 1 [w0, w1, w2, w3, w4, w5, w6, w7] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 w7 hc0 hc1; dsimp only [b27_4x4_c0345_1_p0, b27_4x4_c0345_1_p1] at hc0 hc1; apply checkRoots_split; (exact hc0); intro _; exact hc1
  exact h b27_4x4_c0345_1_G _ _ _ _ _ _ _ _ (unforce b27_4x4_c0345_1_c0) (unforce b27_4x4_c0345_1_c1)
theorem b27_4x4_c0345_1_L : Lower b27_4x4_c0345_1_mask b27_4x4_c0345_1_stock b27_4x4_c0345_1_goal 1 9 := by
  apply lowerSearch (ones := b27_4x4_c0345_1_ones) (zeros := b27_4x4_c0345_1_zeros) (bounds := b27_4x4_c0345_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b27_4x4_c0345_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b22_4x4_c0345_noc0_L
  · intro b hb; simp only [b27_4x4_c0345_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact b27_4x4_c0345_1_ok

def b28_4x4_c0245_1_mask : Word := 903306560
def b28_4x4_c0245_1_goal : Word := 84298752
def b28_4x4_c0245_1_stock : List Word := [3392, 217088, 13893632, 889192448, 17043520, 68174080, 272696320, 545392640]
def b28_4x4_c0245_1_ones : List Nat := [10, 11, 14, 17, 18, 24, 26]
def b28_4x4_c0245_1_zeros : List Nat := [6, 8, 12, 16, 20, 22, 23, 28, 29]
def b28_4x4_c0245_1_B : Bound := (b28_4x4_c0245_1_mask, b28_4x4_c0245_1_stock, 1, 9, b28_4x4_c0245_1_goal)
def b28_4x4_c0245_1_deps : List Bound := [b04_4x3_c024_B, b23_4x4_c0245_noc0_B]
def b28_4x4_c0245_1_G : Grid := mkGrid b28_4x4_c0245_1_mask b28_4x4_c0245_1_goal b28_4x4_c0245_1_ones b28_4x4_c0245_1_zeros
def b28_4x4_c0245_1_W : List Wire := b28_4x4_c0245_1_stock.map (mkInitWire b28_4x4_c0245_1_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b28_4x4_c0245_1_c0 : PLift (checkRootsTop b28_4x4_c0245_1_G b28_4x4_c0245_1_goal b28_4x4_c0245_1_deps 8 1 b28_4x4_c0245_1_W = true) :=
  ⟨by decide +kernel⟩
theorem b28_4x4_c0245_1_L : Lower b28_4x4_c0245_1_mask b28_4x4_c0245_1_stock b28_4x4_c0245_1_goal 1 9 := by
  apply lowerSearch (ones := b28_4x4_c0245_1_ones) (zeros := b28_4x4_c0245_1_zeros) (bounds := b28_4x4_c0245_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b28_4x4_c0245_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact b04_4x3_c024_L
    · exact b23_4x4_c0245_noc0_L
  · intro b hb; simp only [b28_4x4_c0245_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · decide
  · decide
  · exact b28_4x4_c0245_1_c0.down

def b29_4x4_c0235_1_mask : Word := 766958400
def b29_4x4_c0235_1_goal : Word := 86428160
def b29_4x4_c0235_1_stock : List Word := [2880, 184320, 11796480, 754974720, 17043520, 68174080, 136348160, 545392640]
def b29_4x4_c0235_1_ones : List Nat := [9, 11, 14, 15, 17, 18, 21, 24, 26]
def b29_4x4_c0235_1_zeros : List Nat := [6, 8, 12, 20, 23, 27, 29]
def b29_4x4_c0235_1_B : Bound := (b29_4x4_c0235_1_mask, b29_4x4_c0235_1_stock, 1, 9, b29_4x4_c0235_1_goal)
def b29_4x4_c0235_1_deps : List Bound := [b03_4x3_c023_B, b24_4x4_c0235_noc0_B]
def b29_4x4_c0235_1_G : Grid := mkGrid b29_4x4_c0235_1_mask b29_4x4_c0235_1_goal b29_4x4_c0235_1_ones b29_4x4_c0235_1_zeros
def b29_4x4_c0235_1_W : List Wire := b29_4x4_c0235_1_stock.map (mkInitWire b29_4x4_c0235_1_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b29_4x4_c0235_1_c0 : PLift (checkRootsTop b29_4x4_c0235_1_G b29_4x4_c0235_1_goal b29_4x4_c0235_1_deps 8 1 b29_4x4_c0235_1_W = true) :=
  ⟨by decide +kernel⟩
theorem b29_4x4_c0235_1_L : Lower b29_4x4_c0235_1_mask b29_4x4_c0235_1_stock b29_4x4_c0235_1_goal 1 9 := by
  apply lowerSearch (ones := b29_4x4_c0235_1_ones) (zeros := b29_4x4_c0235_1_zeros) (bounds := b29_4x4_c0235_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b29_4x4_c0235_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact b03_4x3_c023_L
    · exact b24_4x4_c0235_noc0_L
  · intro b hb; simp only [b29_4x4_c0235_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · decide
  · decide
  · exact b29_4x4_c0235_1_c0.down

def b30_4x4_r0234_1_mask : Word := 494260253
def b30_4x4_r0234_1_goal : Word := 86294556
def b30_4x4_r0234_1_stock : List Word := [29, 118784, 7602176, 486539264, 17043457, 68173828, 136347656, 272695312]
def b30_4x4_r0234_1_ones : List Nat := [2, 3, 4, 14, 15, 18, 21, 24, 26]
def b30_4x4_r0234_1_zeros : List Nat := [0, 12, 16, 20, 22, 27, 28]
def b30_4x4_r0234_1_B : Bound := (b30_4x4_r0234_1_mask, b30_4x4_r0234_1_stock, 1, 9, b30_4x4_r0234_1_goal)
def b30_4x4_r0234_1_deps : List Bound := [b06_4x3_s6_B, b07_3x4_c_B, b08_3x4_d_B, b09_4x3_c_B, b12_4x4_r0234_m_B]
def b30_4x4_r0234_1_G : Grid := mkGrid b30_4x4_r0234_1_mask b30_4x4_r0234_1_goal b30_4x4_r0234_1_ones b30_4x4_r0234_1_zeros
def b30_4x4_r0234_1_W : List Wire := b30_4x4_r0234_1_stock.map (mkInitWire b30_4x4_r0234_1_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b30_4x4_r0234_1_c0 : PLift (checkRootsTop b30_4x4_r0234_1_G b30_4x4_r0234_1_goal b30_4x4_r0234_1_deps 8 1 b30_4x4_r0234_1_W = true) :=
  ⟨by decide +kernel⟩
theorem b30_4x4_r0234_1_L : Lower b30_4x4_r0234_1_mask b30_4x4_r0234_1_stock b30_4x4_r0234_1_goal 1 9 := by
  apply lowerSearch (ones := b30_4x4_r0234_1_ones) (zeros := b30_4x4_r0234_1_zeros) (bounds := b30_4x4_r0234_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b30_4x4_r0234_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact b06_4x3_s6_L
    · exact b07_3x4_c_L
    · exact b08_3x4_d_L
    · exact b09_4x3_c_L
    · exact b12_4x4_r0234_m_L
  · intro b hb; simp only [b30_4x4_r0234_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b30_4x4_r0234_1_c0.down

def b31_4x4_r0134_1_mask : Word := 494143325
def b31_4x4_r0134_1_goal : Word := 86246940
def b31_4x4_r0134_1_stock : List Word := [29, 1856, 7602176, 486539264, 17039425, 68157700, 136315400, 272630800]
def b31_4x4_r0134_1_ones : List Nat := [2, 3, 4, 9, 10, 18, 21, 24, 26]
def b31_4x4_r0134_1_zeros : List Nat := [0, 6, 8, 20, 22, 27, 28]
def b31_4x4_r0134_1_B : Bound := (b31_4x4_r0134_1_mask, b31_4x4_r0134_1_stock, 1, 9, b31_4x4_r0134_1_goal)
def b31_4x4_r0134_1_deps : List Bound := [b01_3x4_r134_B, b07_3x4_c_B, b08_3x4_d_B]
def b31_4x4_r0134_1_G : Grid := mkGrid b31_4x4_r0134_1_mask b31_4x4_r0134_1_goal b31_4x4_r0134_1_ones b31_4x4_r0134_1_zeros
def b31_4x4_r0134_1_W : List Wire := b31_4x4_r0134_1_stock.map (mkInitWire b31_4x4_r0134_1_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b31_4x4_r0134_1_c0 : PLift (checkRootsTop b31_4x4_r0134_1_G b31_4x4_r0134_1_goal b31_4x4_r0134_1_deps 8 1 b31_4x4_r0134_1_W = true) :=
  ⟨by decide +kernel⟩
theorem b31_4x4_r0134_1_L : Lower b31_4x4_r0134_1_mask b31_4x4_r0134_1_stock b31_4x4_r0134_1_goal 1 9 := by
  apply lowerSearch (ones := b31_4x4_r0134_1_ones) (zeros := b31_4x4_r0134_1_zeros) (bounds := b31_4x4_r0134_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b31_4x4_r0134_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact b01_3x4_r134_L
    · exact b07_3x4_c_L
    · exact b08_3x4_d_L
  · intro b hb; simp only [b31_4x4_r0134_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b31_4x4_r0134_1_c0.down

def b32_4x4_r0124_1_mask : Word := 486659933
def b32_4x4_r0124_1_goal : Word := 83936796
def b32_4x4_r0124_1_stock : List Word := [29, 1856, 118784, 486539264, 16781377, 67125508, 134251016, 268502032]
def b32_4x4_r0124_1_ones : List Nat := [2, 3, 4, 9, 10, 14, 15, 24, 26]
def b32_4x4_r0124_1_zeros : List Nat := [0, 6, 8, 12, 16, 27, 28]
def b32_4x4_r0124_1_B : Bound := (b32_4x4_r0124_1_mask, b32_4x4_r0124_1_stock, 1, 9, b32_4x4_r0124_1_goal)
def b32_4x4_r0124_1_deps : List Bound := [b02_3x4_r124_B]
def b32_4x4_r0124_1_G : Grid := mkGrid b32_4x4_r0124_1_mask b32_4x4_r0124_1_goal b32_4x4_r0124_1_ones b32_4x4_r0124_1_zeros
def b32_4x4_r0124_1_W : List Wire := b32_4x4_r0124_1_stock.map (mkInitWire b32_4x4_r0124_1_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b32_4x4_r0124_1_c0 : PLift (checkRootsTop b32_4x4_r0124_1_G b32_4x4_r0124_1_goal b32_4x4_r0124_1_deps 8 1 b32_4x4_r0124_1_W = true) :=
  ⟨by decide +kernel⟩
theorem b32_4x4_r0124_1_L : Lower b32_4x4_r0124_1_mask b32_4x4_r0124_1_stock b32_4x4_r0124_1_goal 1 9 := by
  apply lowerSearch (ones := b32_4x4_r0124_1_ones) (zeros := b32_4x4_r0124_1_zeros) (bounds := b32_4x4_r0124_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b32_4x4_r0124_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b02_3x4_r124_L
  · intro b hb; simp only [b32_4x4_r0124_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact b32_4x4_r0124_1_c0.down

def b33_4x5_r1234_1_mask : Word := 1039654720
def b33_4x5_r1234_1_goal : Word := 86429184
def b33_4x5_r1234_1_stock : List Word := [3904, 249856, 15990784, 1023410176, 17043520, 68174080, 136348160, 272696320, 545392640]
def b33_4x5_r1234_1_ones : List Nat := [9, 10, 11, 14, 15, 17, 18, 21, 24, 26]
def b33_4x5_r1234_1_zeros : List Nat := [6, 8, 12, 16, 20, 22, 23, 27, 28, 29]
def b33_4x5_r1234_1_B : Bound := (b33_4x5_r1234_1_mask, b33_4x5_r1234_1_stock, 1, 11, b33_4x5_r1234_1_goal)
def b33_4x5_r1234_1_deps : List Bound := [b01_3x4_r134_B, b02_3x4_r124_B, b03_4x3_c023_B, b04_4x3_c024_B, b10_4x4_r1234_m_B, b21_4x4_r1234_1_B, b27_4x4_c0345_1_B, b28_4x4_c0245_1_B, b29_4x4_c0235_1_B]
def b33_4x5_r1234_1_G : Grid := mkGrid b33_4x5_r1234_1_mask b33_4x5_r1234_1_goal b33_4x5_r1234_1_ones b33_4x5_r1234_1_zeros
def b33_4x5_r1234_1_W : List Wire := b33_4x5_r1234_1_stock.map (mkInitWire b33_4x5_r1234_1_G)
def b33_4x5_r1234_1_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w1, w2, w3, w4, w5, w6, w7, w8] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c0 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p0 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w2, w3, w4, w5, w6, w7, w8] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c1 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p1 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, _, w4, w5, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w4, w5, w6, w7, w8] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c2 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p2 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p3 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, _, w5, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w5, w6, w7, w8] [w3, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c3 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p3 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p4 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, _, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w6, w7, w8] [w4, w3, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c4 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p4 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p5 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, _, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w7, w8] [w5, w4, w3, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c5 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p5 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p6 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, _, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w8] [w6, w5, w4, w3, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c6 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p6 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p7 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7, _] => Bool.rec true (Bool.rec true (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 true false 4 [w7, w6, w5, w4, w3, w1, w0] []) (cut0OK G.fullG (unionP [w7, w6, w5, w4, w3, w1, w0]))) (Nat.ble 7 11) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c7 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p7 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p8 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7, _] => innerK G true 3 0 [w7, w6, w5, w4, w3, w1, w0] w7 [] (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 9 false) [w6, w5, w4, w3, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c8 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p8 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p9 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7, _] => outerK G true 3 0 [w7, w6, w5, w4, w3, w1, w0] [] (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 9 false) [w6, w5, w4, w3, w1, w0] (Nat.lor 0 w7.pR) (Nat.lor 0 w7.nR) [w7] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c9 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p9 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p10 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7, _] => notLoop G 3 0 [w7, w6, w5, w4, w3, w1, w0] [] (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 9 false) [w7, w6, w5, w4, w3, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c10 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p10 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p11 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [] [w8, w7, w6, w5, w4, w3, w1, w0] 8 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c11 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p11 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p12 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, _, w5, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w5, w6, w7, w8] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c12 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p12 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p13 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, _, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w6, w7, w8] [w4, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c13 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p13 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p14 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, _, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w7, w8] [w5, w4, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c14 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p14 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p15 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, _, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w8] [w6, w5, w4, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c15 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p15 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p16 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7, _] => Bool.rec true (Bool.rec true (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 true false 4 [w7, w6, w5, w4, w2, w1, w0] []) (cut0OK G.fullG (unionP [w7, w6, w5, w4, w2, w1, w0]))) (Nat.ble 7 11) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c16 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p16 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p17 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7, _] => innerK G true 3 0 [w7, w6, w5, w4, w2, w1, w0] w7 [] (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 9 false) [w6, w5, w4, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c17 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p17 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p18 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7, _] => innerK G true 3 0 [w7, w6, w5, w4, w2, w1, w0] w6 [] (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 9 false) [w5, w4, w2, w1, w0] (Nat.lor 0 w7.pR) (Nat.lor 0 w7.nR) [w7] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c18 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p18 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p19 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7, _] => outerK G true 3 0 [w7, w6, w5, w4, w2, w1, w0] [] (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 9 false) [w5, w4, w2, w1, w0] (Nat.lor (Nat.lor 0 w7.pR) w6.pR) (Nat.lor (Nat.lor 0 w7.nR) w6.nR) [w6, w7] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c19 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p19 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p20 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7, _] => notLoop G 3 0 [w7, w6, w5, w4, w2, w1, w0] [] (node G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 9 false) [w7, w6, w5, w4, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c20 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p20 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p21 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [] [w8, w7, w6, w5, w4, w2, w1, w0] 8 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c21 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p21 = true) := ⟨by decide +kernel⟩
def b33_4x5_r1234_1_p22 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w4, w5, w6, w7, w8] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b33_4x5_r1234_1_c22 : PLift (runW b33_4x5_r1234_1_G b33_4x5_r1234_1_W b33_4x5_r1234_1_p22 = true) := ⟨by decide +kernel⟩
theorem b33_4x5_r1234_1_ok : checkRootsTop b33_4x5_r1234_1_G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 b33_4x5_r1234_1_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Wire) (hc0 : b33_4x5_r1234_1_p0 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc1 : b33_4x5_r1234_1_p1 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc2 : b33_4x5_r1234_1_p2 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc3 : b33_4x5_r1234_1_p3 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc4 : b33_4x5_r1234_1_p4 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc5 : b33_4x5_r1234_1_p5 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc6 : b33_4x5_r1234_1_p6 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc7 : b33_4x5_r1234_1_p7 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc8 : b33_4x5_r1234_1_p8 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc9 : b33_4x5_r1234_1_p9 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc10 : b33_4x5_r1234_1_p10 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc11 : b33_4x5_r1234_1_p11 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc12 : b33_4x5_r1234_1_p12 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc13 : b33_4x5_r1234_1_p13 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc14 : b33_4x5_r1234_1_p14 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc15 : b33_4x5_r1234_1_p15 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc16 : b33_4x5_r1234_1_p16 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc17 : b33_4x5_r1234_1_p17 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc18 : b33_4x5_r1234_1_p18 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc19 : b33_4x5_r1234_1_p19 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc20 : b33_4x5_r1234_1_p20 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc21 : b33_4x5_r1234_1_p21 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc22 : b33_4x5_r1234_1_p22 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true), checkRoots G b33_4x5_r1234_1_goal b33_4x5_r1234_1_deps 10 1 [w0, w1, w2, w3, w4, w5, w6, w7, w8] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 w7 w8 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22; dsimp only [b33_4x5_r1234_1_p0, b33_4x5_r1234_1_p1, b33_4x5_r1234_1_p2, b33_4x5_r1234_1_p3, b33_4x5_r1234_1_p4, b33_4x5_r1234_1_p5, b33_4x5_r1234_1_p6, b33_4x5_r1234_1_p7, b33_4x5_r1234_1_p8, b33_4x5_r1234_1_p9, b33_4x5_r1234_1_p10, b33_4x5_r1234_1_p11, b33_4x5_r1234_1_p12, b33_4x5_r1234_1_p13, b33_4x5_r1234_1_p14, b33_4x5_r1234_1_p15, b33_4x5_r1234_1_p16, b33_4x5_r1234_1_p17, b33_4x5_r1234_1_p18, b33_4x5_r1234_1_p19, b33_4x5_r1234_1_p20, b33_4x5_r1234_1_p21, b33_4x5_r1234_1_p22] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRoots_split; (apply checkRootOne_split; (exact hc7); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc8); exact hc9); intro _; exact hc10); intro _; exact hc11); intro _; apply checkRoots_split; (apply checkRoots_split; (exact hc12); intro _; apply checkRoots_split; (exact hc13); intro _; apply checkRoots_split; (exact hc14); intro _; apply checkRoots_split; (exact hc15); intro _; apply checkRoots_split; (apply checkRootOne_split; (exact hc16); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc17); apply outerK_split; (exact hc18); exact hc19); intro _; exact hc20); intro _; exact hc21); intro _; exact hc22
  exact h b33_4x5_r1234_1_G _ _ _ _ _ _ _ _ _ (unforce b33_4x5_r1234_1_c0) (unforce b33_4x5_r1234_1_c1) (unforce b33_4x5_r1234_1_c2) (unforce b33_4x5_r1234_1_c3) (unforce b33_4x5_r1234_1_c4) (unforce b33_4x5_r1234_1_c5) (unforce b33_4x5_r1234_1_c6) (unforce b33_4x5_r1234_1_c7) (unforce b33_4x5_r1234_1_c8) (unforce b33_4x5_r1234_1_c9) (unforce b33_4x5_r1234_1_c10) (unforce b33_4x5_r1234_1_c11) (unforce b33_4x5_r1234_1_c12) (unforce b33_4x5_r1234_1_c13) (unforce b33_4x5_r1234_1_c14) (unforce b33_4x5_r1234_1_c15) (unforce b33_4x5_r1234_1_c16) (unforce b33_4x5_r1234_1_c17) (unforce b33_4x5_r1234_1_c18) (unforce b33_4x5_r1234_1_c19) (unforce b33_4x5_r1234_1_c20) (unforce b33_4x5_r1234_1_c21) (unforce b33_4x5_r1234_1_c22)
theorem b33_4x5_r1234_1_L : Lower b33_4x5_r1234_1_mask b33_4x5_r1234_1_stock b33_4x5_r1234_1_goal 1 11 := by
  apply lowerSearch (ones := b33_4x5_r1234_1_ones) (zeros := b33_4x5_r1234_1_zeros) (bounds := b33_4x5_r1234_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b33_4x5_r1234_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b01_3x4_r134_L
    · exact b02_3x4_r124_L
    · exact b03_4x3_c023_L
    · exact b04_4x3_c024_L
    · exact b10_4x4_r1234_m_L
    · exact b21_4x4_r1234_1_L
    · exact b27_4x4_c0345_1_L
    · exact b28_4x4_c0245_1_L
    · exact b29_4x4_c0235_1_L
  · intro b hb; simp only [b33_4x5_r1234_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b33_4x5_r1234_1_ok

def b34_5x4_1_mask : Word := 494262109
def b34_5x4_1_goal : Word := 86296092
def b34_5x4_1_stock : List Word := [29, 1856, 118784, 7602176, 486539264, 17043521, 68174084, 136348168, 272696336]
def b34_5x4_1_ones : List Nat := [2, 3, 4, 9, 10, 14, 15, 18, 21, 24, 26]
def b34_5x4_1_zeros : List Nat := [0, 6, 8, 12, 16, 20, 22, 27, 28]
def b34_5x4_1_B : Bound := (b34_5x4_1_mask, b34_5x4_1_stock, 1, 11, b34_5x4_1_goal)
def b34_5x4_1_deps : List Bound := [b01_3x4_r134_B, b02_3x4_r124_B, b06_4x3_s6_B, b07_3x4_c_B, b08_3x4_d_B, b09_4x3_c_B, b10_4x4_r1234_m_B, b21_4x4_r1234_1_B, b30_4x4_r0234_1_B, b31_4x4_r0134_1_B, b32_4x4_r0124_1_B]
def b34_5x4_1_G : Grid := mkGrid b34_5x4_1_mask b34_5x4_1_goal b34_5x4_1_ones b34_5x4_1_zeros
def b34_5x4_1_W : List Wire := b34_5x4_1_stock.map (mkInitWire b34_5x4_1_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b34_5x4_1_c0 : PLift (checkRootsTop b34_5x4_1_G b34_5x4_1_goal b34_5x4_1_deps 10 1 b34_5x4_1_W = true) :=
  ⟨by decide +kernel⟩
theorem b34_5x4_1_L : Lower b34_5x4_1_mask b34_5x4_1_stock b34_5x4_1_goal 1 11 := by
  apply lowerSearch (ones := b34_5x4_1_ones) (zeros := b34_5x4_1_zeros) (bounds := b34_5x4_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b34_5x4_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b01_3x4_r134_L
    · exact b02_3x4_r124_L
    · exact b06_4x3_s6_L
    · exact b07_3x4_c_L
    · exact b08_3x4_d_L
    · exact b09_4x3_c_L
    · exact b10_4x4_r1234_m_L
    · exact b21_4x4_r1234_1_L
    · exact b30_4x4_r0234_1_L
    · exact b31_4x4_r0134_1_L
    · exact b32_4x4_r0124_1_L
  · intro b hb; simp only [b34_5x4_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b34_5x4_1_c0.down

def e35a_4x4_c0345_nor0c5_mask : Word := 971477049
def e35a_4x4_c0345_nor0c5_goal : Word := 19300408
def e35a_4x4_c0345_nor0c5_stock : List Word := [233472, 14942208, 956301312, 17043457, 136347656, 272695312]
def e35a_4x4_c0345_nor0c5_ones : List Nat := [3, 4, 5, 15, 17, 18, 21, 24]
def e35a_4x4_c0345_nor0c5_zeros : List Nat := [0, 12, 16, 22, 23, 27, 28, 29]
def e35a_4x4_c0345_nor0c5_B : Bound := (e35a_4x4_c0345_nor0c5_mask, e35a_4x4_c0345_nor0c5_stock, 1, 9, e35a_4x4_c0345_nor0c5_goal)
def e35a_4x4_c0345_nor0c5_deps : List Bound := []
def e35a_4x4_c0345_nor0c5_G : Grid := mkGrid e35a_4x4_c0345_nor0c5_mask e35a_4x4_c0345_nor0c5_goal e35a_4x4_c0345_nor0c5_ones e35a_4x4_c0345_nor0c5_zeros
def e35a_4x4_c0345_nor0c5_W : List Wire := e35a_4x4_c0345_nor0c5_stock.map (mkInitWire e35a_4x4_c0345_nor0c5_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e35a_4x4_c0345_nor0c5_c0 : PLift (checkRootsTop e35a_4x4_c0345_nor0c5_G e35a_4x4_c0345_nor0c5_goal e35a_4x4_c0345_nor0c5_deps 8 1 e35a_4x4_c0345_nor0c5_W = true) :=
  ⟨by decide +kernel⟩
theorem e35a_4x4_c0345_nor0c5_L : Lower e35a_4x4_c0345_nor0c5_mask e35a_4x4_c0345_nor0c5_stock e35a_4x4_c0345_nor0c5_goal 1 9 := by
  apply lowerSearch (ones := e35a_4x4_c0345_nor0c5_ones) (zeros := e35a_4x4_c0345_nor0c5_zeros) (bounds := e35a_4x4_c0345_nor0c5_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e35a_4x4_c0345_nor0c5_c0.down

def e35b_4x4_c0245_nor0c5_mask : Word := 903303221
def e35b_4x4_c0245_nor0c5_goal : Word := 84295732
def e35b_4x4_c0245_nor0c5_stock : List Word := [217088, 13893632, 889192448, 17043457, 68173828, 272695312]
def e35b_4x4_c0245_nor0c5_ones : List Nat := [2, 4, 5, 14, 17, 18, 24, 26]
def e35b_4x4_c0245_nor0c5_zeros : List Nat := [0, 12, 16, 20, 22, 23, 28, 29]
def e35b_4x4_c0245_nor0c5_B : Bound := (e35b_4x4_c0245_nor0c5_mask, e35b_4x4_c0245_nor0c5_stock, 1, 9, e35b_4x4_c0245_nor0c5_goal)
def e35b_4x4_c0245_nor0c5_deps : List Bound := []
def e35b_4x4_c0245_nor0c5_G : Grid := mkGrid e35b_4x4_c0245_nor0c5_mask e35b_4x4_c0245_nor0c5_goal e35b_4x4_c0245_nor0c5_ones e35b_4x4_c0245_nor0c5_zeros
def e35b_4x4_c0245_nor0c5_W : List Wire := e35b_4x4_c0245_nor0c5_stock.map (mkInitWire e35b_4x4_c0245_nor0c5_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e35b_4x4_c0245_nor0c5_c0 : PLift (checkRootsTop e35b_4x4_c0245_nor0c5_G e35b_4x4_c0245_nor0c5_goal e35b_4x4_c0245_nor0c5_deps 8 1 e35b_4x4_c0245_nor0c5_W = true) :=
  ⟨by decide +kernel⟩
theorem e35b_4x4_c0245_nor0c5_L : Lower e35b_4x4_c0245_nor0c5_mask e35b_4x4_c0245_nor0c5_stock e35b_4x4_c0245_nor0c5_goal 1 9 := by
  apply lowerSearch (ones := e35b_4x4_c0245_nor0c5_ones) (zeros := e35b_4x4_c0245_nor0c5_zeros) (bounds := e35b_4x4_c0245_nor0c5_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e35b_4x4_c0245_nor0c5_c0.down

def e35c_4x4_c0235_nor0c5_mask : Word := 766955565
def e35c_4x4_c0235_nor0c5_goal : Word := 86425644
def e35c_4x4_c0235_nor0c5_stock : List Word := [184320, 11796480, 754974720, 17043457, 68173828, 136347656]
def e35c_4x4_c0235_nor0c5_ones : List Nat := [2, 3, 5, 14, 15, 17, 18, 21, 24, 26]
def e35c_4x4_c0235_nor0c5_zeros : List Nat := [0, 12, 20, 23, 27, 29]
def e35c_4x4_c0235_nor0c5_B : Bound := (e35c_4x4_c0235_nor0c5_mask, e35c_4x4_c0235_nor0c5_stock, 1, 9, e35c_4x4_c0235_nor0c5_goal)
def e35c_4x4_c0235_nor0c5_deps : List Bound := []
def e35c_4x4_c0235_nor0c5_G : Grid := mkGrid e35c_4x4_c0235_nor0c5_mask e35c_4x4_c0235_nor0c5_goal e35c_4x4_c0235_nor0c5_ones e35c_4x4_c0235_nor0c5_zeros
def e35c_4x4_c0235_nor0c5_W : List Wire := e35c_4x4_c0235_nor0c5_stock.map (mkInitWire e35c_4x4_c0235_nor0c5_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e35c_4x4_c0235_nor0c5_c0 : PLift (checkRootsTop e35c_4x4_c0235_nor0c5_G e35c_4x4_c0235_nor0c5_goal e35c_4x4_c0235_nor0c5_deps 8 1 e35c_4x4_c0235_nor0c5_W = true) :=
  ⟨by decide +kernel⟩
theorem e35c_4x4_c0235_nor0c5_L : Lower e35c_4x4_c0235_nor0c5_mask e35c_4x4_c0235_nor0c5_stock e35c_4x4_c0235_nor0c5_goal 1 9 := by
  apply lowerSearch (ones := e35c_4x4_c0235_nor0c5_ones) (zeros := e35c_4x4_c0235_nor0c5_zeros) (bounds := e35c_4x4_c0235_nor0c5_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e35c_4x4_c0235_nor0c5_c0.down

def b35_4x5_nor0c5_mask : Word := 1039650877
def b35_4x5_nor0c5_goal : Word := 86425660
def b35_4x5_nor0c5_stock : List Word := [249856, 15990784, 1023410176, 17043457, 68173828, 136347656, 272695312]
def b35_4x5_nor0c5_ones : List Nat := [2, 3, 4, 5, 14, 15, 17, 18, 21, 24, 26]
def b35_4x5_nor0c5_zeros : List Nat := [0, 12, 16, 20, 22, 23, 27, 28, 29]
def b35_4x5_nor0c5_B : Bound := (b35_4x5_nor0c5_mask, b35_4x5_nor0c5_stock, 1, 11, b35_4x5_nor0c5_goal)
def b35_4x5_nor0c5_deps : List Bound := [b09_4x3_c_B, e35a_4x4_c0345_nor0c5_B, e35b_4x4_c0245_nor0c5_B, e35c_4x4_c0235_nor0c5_B]
def b35_4x5_nor0c5_G : Grid := mkGrid b35_4x5_nor0c5_mask b35_4x5_nor0c5_goal b35_4x5_nor0c5_ones b35_4x5_nor0c5_zeros
def b35_4x5_nor0c5_W : List Wire := b35_4x5_nor0c5_stock.map (mkInitWire b35_4x5_nor0c5_G)
def b35_4x5_nor0c5_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => checkRoots G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 [w1, w2, w3, w4, w5, w6] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c0 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p0 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => checkRoots G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 [w2, w3, w4, w5, w6] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c1 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p1 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6] => checkRoots G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 [w3, w4, w5, w6] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c2 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p2 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6] => checkRoots G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 [w4, w5, w6] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c3 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p3 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5, w6] => checkRoots G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 [w5, w6] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c4 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p4 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _, w6] => checkRoots G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 [w6] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c5 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p5 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, _] => checkRoots G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 [] [w5, w4, w3, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c6 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p6 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => Bool.rec true (Bool.rec true (node G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 true false 4 [w6, w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w6, w5, w4, w3, w2, w1, w0]))) (Nat.ble 7 11) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c7 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p7 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w6 [] (node G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 9 false) [w5, w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c8 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p8 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => outerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 9 false) [w5, w4, w3, w2, w1, w0] (Nat.lor 0 w6.pR) (Nat.lor 0 w6.nR) [w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c9 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p9 = true) := ⟨by decide +kernel⟩
def b35_4x5_nor0c5_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => notLoop G 3 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 9 false) [w6, w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b35_4x5_nor0c5_c10 : PLift (runW b35_4x5_nor0c5_G b35_4x5_nor0c5_W b35_4x5_nor0c5_p10 = true) := ⟨by decide +kernel⟩
theorem b35_4x5_nor0c5_ok : checkRootsTop b35_4x5_nor0c5_G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 b35_4x5_nor0c5_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 : Wire) (hc0 : b35_4x5_nor0c5_p0 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc1 : b35_4x5_nor0c5_p1 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc2 : b35_4x5_nor0c5_p2 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc3 : b35_4x5_nor0c5_p3 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc4 : b35_4x5_nor0c5_p4 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc5 : b35_4x5_nor0c5_p5 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc6 : b35_4x5_nor0c5_p6 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc7 : b35_4x5_nor0c5_p7 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc8 : b35_4x5_nor0c5_p8 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc9 : b35_4x5_nor0c5_p9 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc10 : b35_4x5_nor0c5_p10 G [w0, w1, w2, w3, w4, w5, w6] = true), checkRoots G b35_4x5_nor0c5_goal b35_4x5_nor0c5_deps 10 1 [w0, w1, w2, w3, w4, w5, w6] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10; dsimp only [b35_4x5_nor0c5_p0, b35_4x5_nor0c5_p1, b35_4x5_nor0c5_p2, b35_4x5_nor0c5_p3, b35_4x5_nor0c5_p4, b35_4x5_nor0c5_p5, b35_4x5_nor0c5_p6, b35_4x5_nor0c5_p7, b35_4x5_nor0c5_p8, b35_4x5_nor0c5_p9, b35_4x5_nor0c5_p10] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRootOne_split; (exact hc7); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc8); exact hc9); intro _; exact hc10
  exact h b35_4x5_nor0c5_G _ _ _ _ _ _ _ (unforce b35_4x5_nor0c5_c0) (unforce b35_4x5_nor0c5_c1) (unforce b35_4x5_nor0c5_c2) (unforce b35_4x5_nor0c5_c3) (unforce b35_4x5_nor0c5_c4) (unforce b35_4x5_nor0c5_c5) (unforce b35_4x5_nor0c5_c6) (unforce b35_4x5_nor0c5_c7) (unforce b35_4x5_nor0c5_c8) (unforce b35_4x5_nor0c5_c9) (unforce b35_4x5_nor0c5_c10)
theorem b35_4x5_nor0c5_L : Lower b35_4x5_nor0c5_mask b35_4x5_nor0c5_stock b35_4x5_nor0c5_goal 1 11 := by
  apply lowerSearch (ones := b35_4x5_nor0c5_ones) (zeros := b35_4x5_nor0c5_zeros) (bounds := b35_4x5_nor0c5_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b35_4x5_nor0c5_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact b09_4x3_c_L
    · exact e35a_4x4_c0345_nor0c5_L
    · exact e35b_4x4_c0245_nor0c5_L
    · exact e35c_4x4_c0235_nor0c5_L
  · intro b hb; simp only [b35_4x5_nor0c5_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b35_4x5_nor0c5_ok

def b36_5x5_1_mask : Word := 1039654781
def b36_5x5_1_goal : Word := 86429244
def b36_5x5_1_stock : List Word := [61, 3904, 249856, 15990784, 1023410176, 17043521, 68174084, 136348168, 272696336, 545392672]
def b36_5x5_1_ones : List Nat := [2, 3, 4, 5, 9, 10, 11, 14, 15, 17, 18, 21, 24, 26]
def b36_5x5_1_zeros : List Nat := [0, 6, 8, 12, 16, 20, 22, 23, 27, 28, 29]
def b36_5x5_1_B : Bound := (b36_5x5_1_mask, b36_5x5_1_stock, 1, 12, b36_5x5_1_goal)
def b36_5x5_1_deps : List Bound := [b05_3x4_s6_B, b07_3x4_c_B, b08_3x4_d_B, b09_4x3_c_B, b10_4x4_r1234_m_B, b21_4x4_r1234_1_B, b33_4x5_r1234_1_B, b34_5x4_1_B, b35_4x5_nor0c5_B]
def b36_5x5_1_G : Grid := mkGrid b36_5x5_1_mask b36_5x5_1_goal b36_5x5_1_ones b36_5x5_1_zeros
def b36_5x5_1_W : List Wire := b36_5x5_1_stock.map (mkInitWire b36_5x5_1_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b36_5x5_1_c0 : PLift (checkRootsTop b36_5x5_1_G b36_5x5_1_goal b36_5x5_1_deps 11 1 b36_5x5_1_W = true) :=
  ⟨by decide +kernel⟩
theorem b36_5x5_1_L : Lower b36_5x5_1_mask b36_5x5_1_stock b36_5x5_1_goal 1 12 := by
  apply lowerSearch (ones := b36_5x5_1_ones) (zeros := b36_5x5_1_zeros) (bounds := b36_5x5_1_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b36_5x5_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b05_3x4_s6_L
    · exact b07_3x4_c_L
    · exact b08_3x4_d_L
    · exact b09_4x3_c_L
    · exact b10_4x4_r1234_m_L
    · exact b21_4x4_r1234_1_L
    · exact b33_4x5_r1234_1_L
    · exact b34_5x4_1_L
    · exact b35_4x5_nor0c5_L
  · intro b hb; simp only [b36_5x5_1_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b36_5x5_1_c0.down

def e02_5x4_r02345_10_mask : Word := 31632773149
def e02_5x4_r02345_10_goal : Word := 86294556
def e02_5x4_r02345_10_stock : List Word := [29, 118784, 7602176, 486539264, 1090785281, 4363141124, 8726282248, 17452564496]
def e02_5x4_r02345_10_ones : List Nat := [2, 3, 4, 14, 15, 18, 21, 24, 26]
def e02_5x4_r02345_10_zeros : List Nat := [0, 12, 16, 20, 22, 27, 28, 30, 32, 33, 34]
def e02_5x4_r02345_10_B : Bound := (e02_5x4_r02345_10_mask, e02_5x4_r02345_10_stock, 1, 10, e02_5x4_r02345_10_goal)
def e02_5x4_r02345_10_deps : List Bound := [b12_4x4_r0234_m_B]
def e02_5x4_r02345_10_G : Grid := mkGrid e02_5x4_r02345_10_mask e02_5x4_r02345_10_goal e02_5x4_r02345_10_ones e02_5x4_r02345_10_zeros
def e02_5x4_r02345_10_W : List Wire := e02_5x4_r02345_10_stock.map (mkInitWire e02_5x4_r02345_10_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e02_5x4_r02345_10_c0 : PLift (checkRootsTop e02_5x4_r02345_10_G e02_5x4_r02345_10_goal e02_5x4_r02345_10_deps 9 1 e02_5x4_r02345_10_W = true) :=
  ⟨by decide +kernel⟩
theorem e02_5x4_r02345_10_L : Lower e02_5x4_r02345_10_mask e02_5x4_r02345_10_stock e02_5x4_r02345_10_goal 1 10 := by
  apply lowerSearch (ones := e02_5x4_r02345_10_ones) (zeros := e02_5x4_r02345_10_zeros) (bounds := e02_5x4_r02345_10_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [e02_5x4_r02345_10_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b12_4x4_r0234_m_L
  · intro b hb; simp only [e02_5x4_r02345_10_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact e02_5x4_r02345_10_c0.down

def e04_5x4_r01245_10_mask : Word := 31625172829
def e04_5x4_r01245_10_goal : Word := 83936796
def e04_5x4_r01245_10_stock : List Word := [29, 1856, 118784, 486539264, 1090523201, 4362092804, 8724185608, 17448371216]
def e04_5x4_r01245_10_ones : List Nat := [2, 3, 4, 9, 10, 14, 15, 24, 26]
def e04_5x4_r01245_10_zeros : List Nat := [0, 6, 8, 12, 16, 27, 28, 30, 32, 33, 34]
def e04_5x4_r01245_10_B : Bound := (e04_5x4_r01245_10_mask, e04_5x4_r01245_10_stock, 1, 10, e04_5x4_r01245_10_goal)
def e04_5x4_r01245_10_deps : List Bound := [b02_3x4_r124_B, b11_4x4_r0124_m_B]
def e04_5x4_r01245_10_G : Grid := mkGrid e04_5x4_r01245_10_mask e04_5x4_r01245_10_goal e04_5x4_r01245_10_ones e04_5x4_r01245_10_zeros
def e04_5x4_r01245_10_W : List Wire := e04_5x4_r01245_10_stock.map (mkInitWire e04_5x4_r01245_10_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e04_5x4_r01245_10_c0 : PLift (checkRootsTop e04_5x4_r01245_10_G e04_5x4_r01245_10_goal e04_5x4_r01245_10_deps 9 1 e04_5x4_r01245_10_W = true) :=
  ⟨by decide +kernel⟩
theorem e04_5x4_r01245_10_L : Lower e04_5x4_r01245_10_mask e04_5x4_r01245_10_stock e04_5x4_r01245_10_goal 1 10 := by
  apply lowerSearch (ones := e04_5x4_r01245_10_ones) (zeros := e04_5x4_r01245_10_zeros) (bounds := e04_5x4_r01245_10_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [e04_5x4_r01245_10_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact b02_3x4_r124_L
    · exact b11_4x4_r0124_m_L
  · intro b hb; simp only [e04_5x4_r01245_10_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · decide
  · decide
  · exact e04_5x4_r01245_10_c0.down

def e37b_6x3_c023_9_mask : Word := 14180209485
def e37b_6x3_c023_9_goal : Word := 86295052
def e37b_6x3_c023_9_stock : List Word := [13, 832, 53248, 3407872, 218103808, 1090785345, 4363141380, 8726282760]
def e37b_6x3_c023_9_ones : List Nat := [2, 3, 9, 14, 15, 18, 21, 24, 26]
def e37b_6x3_c023_9_zeros : List Nat := [0, 6, 8, 12, 20, 27, 30, 32, 33]
def e37b_6x3_c023_9_B : Bound := (e37b_6x3_c023_9_mask, e37b_6x3_c023_9_stock, 1, 9, e37b_6x3_c023_9_goal)
def e37b_6x3_c023_9_deps : List Bound := [b18_5x3_s_B]
def e37b_6x3_c023_9_G : Grid := mkGrid e37b_6x3_c023_9_mask e37b_6x3_c023_9_goal e37b_6x3_c023_9_ones e37b_6x3_c023_9_zeros
def e37b_6x3_c023_9_W : List Wire := e37b_6x3_c023_9_stock.map (mkInitWire e37b_6x3_c023_9_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e37b_6x3_c023_9_c0 : PLift (checkRootsTop e37b_6x3_c023_9_G e37b_6x3_c023_9_goal e37b_6x3_c023_9_deps 8 1 e37b_6x3_c023_9_W = true) :=
  ⟨by decide +kernel⟩
theorem e37b_6x3_c023_9_L : Lower e37b_6x3_c023_9_mask e37b_6x3_c023_9_stock e37b_6x3_c023_9_goal 1 9 := by
  apply lowerSearch (ones := e37b_6x3_c023_9_ones) (zeros := e37b_6x3_c023_9_zeros) (bounds := e37b_6x3_c023_9_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [e37b_6x3_c023_9_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b18_5x3_s_L
  · intro b hb; simp only [e37b_6x3_c023_9_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact e37b_6x3_c023_9_c0.down

def e37c_6x3_c024_9_mask : Word := 22906492245
def e37c_6x3_c024_9_goal : Word := 84165652
def e37c_6x3_c024_9_stock : List Word := [21, 1344, 86016, 5505024, 352321536, 1090785345, 4363141380, 17452565520]
def e37c_6x3_c024_9_ones : List Nat := [2, 4, 10, 14, 18, 24, 26]
def e37c_6x3_c024_9_zeros : List Nat := [0, 6, 8, 12, 16, 20, 22, 28, 30, 32, 34]
def e37c_6x3_c024_9_B : Bound := (e37c_6x3_c024_9_mask, e37c_6x3_c024_9_stock, 1, 9, e37c_6x3_c024_9_goal)
def e37c_6x3_c024_9_deps : List Bound := []
def e37c_6x3_c024_9_G : Grid := mkGrid e37c_6x3_c024_9_mask e37c_6x3_c024_9_goal e37c_6x3_c024_9_ones e37c_6x3_c024_9_zeros
def e37c_6x3_c024_9_W : List Wire := e37c_6x3_c024_9_stock.map (mkInitWire e37c_6x3_c024_9_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e37c_6x3_c024_9_c0 : PLift (checkRootsTop e37c_6x3_c024_9_G e37c_6x3_c024_9_goal e37c_6x3_c024_9_deps 8 1 e37c_6x3_c024_9_W = true) :=
  ⟨by decide +kernel⟩
theorem e37c_6x3_c024_9_L : Lower e37c_6x3_c024_9_mask e37c_6x3_c024_9_stock e37c_6x3_c024_9_goal 1 9 := by
  apply lowerSearch (ones := e37c_6x3_c024_9_ones) (zeros := e37c_6x3_c024_9_zeros) (bounds := e37c_6x3_c024_9_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e37c_6x3_c024_9_c0.down

def e37d_6x3_c034_9_mask : Word := 27269633625
def e37d_6x3_c034_9_goal : Word := 19170840
def e37d_6x3_c034_9_stock : List Word := [25, 1600, 102400, 6553600, 419430400, 1090785345, 8726282760, 17452565520]
def e37d_6x3_c034_9_ones : List Nat := [3, 4, 9, 10, 15, 18, 21, 24]
def e37d_6x3_c034_9_zeros : List Nat := [0, 6, 12, 16, 22, 27, 28, 30, 33, 34]
def e37d_6x3_c034_9_B : Bound := (e37d_6x3_c034_9_mask, e37d_6x3_c034_9_stock, 1, 9, e37d_6x3_c034_9_goal)
def e37d_6x3_c034_9_deps : List Bound := []
def e37d_6x3_c034_9_G : Grid := mkGrid e37d_6x3_c034_9_mask e37d_6x3_c034_9_goal e37d_6x3_c034_9_ones e37d_6x3_c034_9_zeros
def e37d_6x3_c034_9_W : List Wire := e37d_6x3_c034_9_stock.map (mkInitWire e37d_6x3_c034_9_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e37d_6x3_c034_9_c0 : PLift (checkRootsTop e37d_6x3_c034_9_G e37d_6x3_c034_9_goal e37d_6x3_c034_9_deps 8 1 e37d_6x3_c034_9_W = true) :=
  ⟨by decide +kernel⟩
theorem e37d_6x3_c034_9_L : Lower e37d_6x3_c034_9_mask e37d_6x3_c034_9_stock e37d_6x3_c034_9_goal 1 9 := by
  apply lowerSearch (ones := e37d_6x3_c034_9_ones) (zeros := e37d_6x3_c034_9_zeros) (bounds := e37d_6x3_c034_9_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e37d_6x3_c034_9_c0.down

def e37e_5x4_r02345_11_noc2_mask : Word := 31632773149
def e37e_5x4_r02345_11_noc2_goal : Word := 86294556
def e37e_5x4_r02345_11_noc2_stock : List Word := [29, 118784, 7602176, 486539264, 1090785281, 8726282248, 17452564496]
def e37e_5x4_r02345_11_noc2_ones : List Nat := [2, 3, 4, 14, 15, 18, 21, 24, 26]
def e37e_5x4_r02345_11_noc2_zeros : List Nat := [0, 12, 16, 20, 22, 27, 28, 30, 32, 33, 34]
def e37e_5x4_r02345_11_noc2_B : Bound := (e37e_5x4_r02345_11_noc2_mask, e37e_5x4_r02345_11_noc2_stock, 1, 11, e37e_5x4_r02345_11_noc2_goal)
def e37e_5x4_r02345_11_noc2_deps : List Bound := [b08_3x4_d_B]
def e37e_5x4_r02345_11_noc2_G : Grid := mkGrid e37e_5x4_r02345_11_noc2_mask e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_ones e37e_5x4_r02345_11_noc2_zeros
def e37e_5x4_r02345_11_noc2_W : List Wire := e37e_5x4_r02345_11_noc2_stock.map (mkInitWire e37e_5x4_r02345_11_noc2_G)
def e37e_5x4_r02345_11_noc2_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => checkRoots G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 [w1, w2, w3, w4, w5, w6] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c0 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p0 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => checkRoots G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 [w2, w3, w4, w5, w6] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c1 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p1 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6] => checkRoots G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 [w3, w4, w5, w6] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c2 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p2 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6] => checkRoots G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 [w4, w5, w6] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c3 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p3 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5, w6] => checkRoots G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 [w5, w6] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c4 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p4 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _, w6] => checkRoots G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 [w6] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c5 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p5 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, _] => checkRoots G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 [] [w5, w4, w3, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c6 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p6 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => Bool.rec true (Bool.rec true (node G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 true false 4 [w6, w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w6, w5, w4, w3, w2, w1, w0]))) (Nat.ble 7 11) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c7 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p7 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w6 [] (node G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 9 false) [w5, w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c8 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p8 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w5 [] (node G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 9 false) [w4, w3, w2, w1, w0] (Nat.lor 0 w6.pR) (Nat.lor 0 w6.nR) [w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c9 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p9 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w4 [] (node G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 9 false) [w3, w2, w1, w0] (Nat.lor (Nat.lor 0 w6.pR) w5.pR) (Nat.lor (Nat.lor 0 w6.nR) w5.nR) [w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c10 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p10 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p11 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w3 [] (node G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 9 false) [w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) [w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c11 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p11 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p12 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => outerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 9 false) [w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w3.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w3.nR) [w3, w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c12 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p12 = true) := ⟨by decide +kernel⟩
def e37e_5x4_r02345_11_noc2_p13 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => notLoop G 3 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 9 false) [w6, w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37e_5x4_r02345_11_noc2_c13 : PLift (runW e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_W e37e_5x4_r02345_11_noc2_p13 = true) := ⟨by decide +kernel⟩
theorem e37e_5x4_r02345_11_noc2_ok : checkRootsTop e37e_5x4_r02345_11_noc2_G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 e37e_5x4_r02345_11_noc2_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 : Wire) (hc0 : e37e_5x4_r02345_11_noc2_p0 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc1 : e37e_5x4_r02345_11_noc2_p1 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc2 : e37e_5x4_r02345_11_noc2_p2 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc3 : e37e_5x4_r02345_11_noc2_p3 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc4 : e37e_5x4_r02345_11_noc2_p4 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc5 : e37e_5x4_r02345_11_noc2_p5 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc6 : e37e_5x4_r02345_11_noc2_p6 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc7 : e37e_5x4_r02345_11_noc2_p7 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc8 : e37e_5x4_r02345_11_noc2_p8 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc9 : e37e_5x4_r02345_11_noc2_p9 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc10 : e37e_5x4_r02345_11_noc2_p10 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc11 : e37e_5x4_r02345_11_noc2_p11 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc12 : e37e_5x4_r02345_11_noc2_p12 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc13 : e37e_5x4_r02345_11_noc2_p13 G [w0, w1, w2, w3, w4, w5, w6] = true), checkRoots G e37e_5x4_r02345_11_noc2_goal e37e_5x4_r02345_11_noc2_deps 10 1 [w0, w1, w2, w3, w4, w5, w6] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13; dsimp only [e37e_5x4_r02345_11_noc2_p0, e37e_5x4_r02345_11_noc2_p1, e37e_5x4_r02345_11_noc2_p2, e37e_5x4_r02345_11_noc2_p3, e37e_5x4_r02345_11_noc2_p4, e37e_5x4_r02345_11_noc2_p5, e37e_5x4_r02345_11_noc2_p6, e37e_5x4_r02345_11_noc2_p7, e37e_5x4_r02345_11_noc2_p8, e37e_5x4_r02345_11_noc2_p9, e37e_5x4_r02345_11_noc2_p10, e37e_5x4_r02345_11_noc2_p11, e37e_5x4_r02345_11_noc2_p12, e37e_5x4_r02345_11_noc2_p13] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRootOne_split; (exact hc7); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc8); apply outerK_split; (exact hc9); apply outerK_split; (exact hc10); apply outerK_split; (exact hc11); exact hc12); intro _; exact hc13
  exact h e37e_5x4_r02345_11_noc2_G _ _ _ _ _ _ _ (unforce e37e_5x4_r02345_11_noc2_c0) (unforce e37e_5x4_r02345_11_noc2_c1) (unforce e37e_5x4_r02345_11_noc2_c2) (unforce e37e_5x4_r02345_11_noc2_c3) (unforce e37e_5x4_r02345_11_noc2_c4) (unforce e37e_5x4_r02345_11_noc2_c5) (unforce e37e_5x4_r02345_11_noc2_c6) (unforce e37e_5x4_r02345_11_noc2_c7) (unforce e37e_5x4_r02345_11_noc2_c8) (unforce e37e_5x4_r02345_11_noc2_c9) (unforce e37e_5x4_r02345_11_noc2_c10) (unforce e37e_5x4_r02345_11_noc2_c11) (unforce e37e_5x4_r02345_11_noc2_c12) (unforce e37e_5x4_r02345_11_noc2_c13)
theorem e37e_5x4_r02345_11_noc2_L : Lower e37e_5x4_r02345_11_noc2_mask e37e_5x4_r02345_11_noc2_stock e37e_5x4_r02345_11_noc2_goal 1 11 := by
  apply lowerSearch (ones := e37e_5x4_r02345_11_noc2_ones) (zeros := e37e_5x4_r02345_11_noc2_zeros) (bounds := e37e_5x4_r02345_11_noc2_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [e37e_5x4_r02345_11_noc2_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b08_3x4_d_L
  · intro b hb; simp only [e37e_5x4_r02345_11_noc2_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact e37e_5x4_r02345_11_noc2_ok

def e37f_5x4_r02345_11_noc3_mask : Word := 31632773149
def e37f_5x4_r02345_11_noc3_goal : Word := 86294556
def e37f_5x4_r02345_11_noc3_stock : List Word := [29, 118784, 7602176, 486539264, 1090785281, 4363141124, 17452564496]
def e37f_5x4_r02345_11_noc3_ones : List Nat := [2, 3, 4, 14, 15, 18, 21, 24, 26]
def e37f_5x4_r02345_11_noc3_zeros : List Nat := [0, 12, 16, 20, 22, 27, 28, 30, 32, 33, 34]
def e37f_5x4_r02345_11_noc3_B : Bound := (e37f_5x4_r02345_11_noc3_mask, e37f_5x4_r02345_11_noc3_stock, 1, 11, e37f_5x4_r02345_11_noc3_goal)
def e37f_5x4_r02345_11_noc3_deps : List Bound := [b07_3x4_c_B]
def e37f_5x4_r02345_11_noc3_G : Grid := mkGrid e37f_5x4_r02345_11_noc3_mask e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_ones e37f_5x4_r02345_11_noc3_zeros
def e37f_5x4_r02345_11_noc3_W : List Wire := e37f_5x4_r02345_11_noc3_stock.map (mkInitWire e37f_5x4_r02345_11_noc3_G)
def e37f_5x4_r02345_11_noc3_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => checkRoots G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 [w1, w2, w3, w4, w5, w6] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c0 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p0 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => checkRoots G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 [w2, w3, w4, w5, w6] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c1 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p1 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6] => checkRoots G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 [w3, w4, w5, w6] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c2 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p2 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6] => checkRoots G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 [w4, w5, w6] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c3 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p3 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5, w6] => checkRoots G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 [w5, w6] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c4 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p4 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _, w6] => checkRoots G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 [w6] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c5 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p5 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, _] => checkRoots G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 [] [w5, w4, w3, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c6 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p6 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => Bool.rec true (Bool.rec true (node G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 true false 4 [w6, w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w6, w5, w4, w3, w2, w1, w0]))) (Nat.ble 7 11) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c7 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p7 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w6 [] (node G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 9 false) [w5, w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c8 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p8 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w5 [] (node G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 9 false) [w4, w3, w2, w1, w0] (Nat.lor 0 w6.pR) (Nat.lor 0 w6.nR) [w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c9 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p9 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w4 [] (node G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 9 false) [w3, w2, w1, w0] (Nat.lor (Nat.lor 0 w6.pR) w5.pR) (Nat.lor (Nat.lor 0 w6.nR) w5.nR) [w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c10 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p10 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p11 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w3 [] (node G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 9 false) [w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) [w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c11 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p11 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p12 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => outerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 9 false) [w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w3.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w3.nR) [w3, w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c12 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p12 = true) := ⟨by decide +kernel⟩
def e37f_5x4_r02345_11_noc3_p13 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => notLoop G 3 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 9 false) [w6, w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def e37f_5x4_r02345_11_noc3_c13 : PLift (runW e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_W e37f_5x4_r02345_11_noc3_p13 = true) := ⟨by decide +kernel⟩
theorem e37f_5x4_r02345_11_noc3_ok : checkRootsTop e37f_5x4_r02345_11_noc3_G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 e37f_5x4_r02345_11_noc3_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 : Wire) (hc0 : e37f_5x4_r02345_11_noc3_p0 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc1 : e37f_5x4_r02345_11_noc3_p1 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc2 : e37f_5x4_r02345_11_noc3_p2 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc3 : e37f_5x4_r02345_11_noc3_p3 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc4 : e37f_5x4_r02345_11_noc3_p4 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc5 : e37f_5x4_r02345_11_noc3_p5 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc6 : e37f_5x4_r02345_11_noc3_p6 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc7 : e37f_5x4_r02345_11_noc3_p7 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc8 : e37f_5x4_r02345_11_noc3_p8 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc9 : e37f_5x4_r02345_11_noc3_p9 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc10 : e37f_5x4_r02345_11_noc3_p10 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc11 : e37f_5x4_r02345_11_noc3_p11 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc12 : e37f_5x4_r02345_11_noc3_p12 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc13 : e37f_5x4_r02345_11_noc3_p13 G [w0, w1, w2, w3, w4, w5, w6] = true), checkRoots G e37f_5x4_r02345_11_noc3_goal e37f_5x4_r02345_11_noc3_deps 10 1 [w0, w1, w2, w3, w4, w5, w6] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13; dsimp only [e37f_5x4_r02345_11_noc3_p0, e37f_5x4_r02345_11_noc3_p1, e37f_5x4_r02345_11_noc3_p2, e37f_5x4_r02345_11_noc3_p3, e37f_5x4_r02345_11_noc3_p4, e37f_5x4_r02345_11_noc3_p5, e37f_5x4_r02345_11_noc3_p6, e37f_5x4_r02345_11_noc3_p7, e37f_5x4_r02345_11_noc3_p8, e37f_5x4_r02345_11_noc3_p9, e37f_5x4_r02345_11_noc3_p10, e37f_5x4_r02345_11_noc3_p11, e37f_5x4_r02345_11_noc3_p12, e37f_5x4_r02345_11_noc3_p13] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRootOne_split; (exact hc7); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc8); apply outerK_split; (exact hc9); apply outerK_split; (exact hc10); apply outerK_split; (exact hc11); exact hc12); intro _; exact hc13
  exact h e37f_5x4_r02345_11_noc3_G _ _ _ _ _ _ _ (unforce e37f_5x4_r02345_11_noc3_c0) (unforce e37f_5x4_r02345_11_noc3_c1) (unforce e37f_5x4_r02345_11_noc3_c2) (unforce e37f_5x4_r02345_11_noc3_c3) (unforce e37f_5x4_r02345_11_noc3_c4) (unforce e37f_5x4_r02345_11_noc3_c5) (unforce e37f_5x4_r02345_11_noc3_c6) (unforce e37f_5x4_r02345_11_noc3_c7) (unforce e37f_5x4_r02345_11_noc3_c8) (unforce e37f_5x4_r02345_11_noc3_c9) (unforce e37f_5x4_r02345_11_noc3_c10) (unforce e37f_5x4_r02345_11_noc3_c11) (unforce e37f_5x4_r02345_11_noc3_c12) (unforce e37f_5x4_r02345_11_noc3_c13)
theorem e37f_5x4_r02345_11_noc3_L : Lower e37f_5x4_r02345_11_noc3_mask e37f_5x4_r02345_11_noc3_stock e37f_5x4_r02345_11_noc3_goal 1 11 := by
  apply lowerSearch (ones := e37f_5x4_r02345_11_noc3_ones) (zeros := e37f_5x4_r02345_11_noc3_zeros) (bounds := e37f_5x4_r02345_11_noc3_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [e37f_5x4_r02345_11_noc3_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; exact b07_3x4_c_L
  · intro b hb; simp only [e37f_5x4_r02345_11_noc3_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb; decide
  · decide
  · decide
  · exact e37f_5x4_r02345_11_noc3_ok

def b37_6x4_nor5_mask : Word := 31632775005
def b37_6x4_nor5_goal : Word := 86296092
def b37_6x4_nor5_stock : List Word := [29, 1856, 118784, 7602176, 486539264, 1090785345, 4363141380, 8726282760, 17452565520]
def b37_6x4_nor5_ones : List Nat := [2, 3, 4, 9, 10, 14, 15, 18, 21, 24, 26]
def b37_6x4_nor5_zeros : List Nat := [0, 6, 8, 12, 16, 20, 22, 27, 28, 30, 32, 33, 34]
def b37_6x4_nor5_B : Bound := (b37_6x4_nor5_mask, b37_6x4_nor5_stock, 1, 12, b37_6x4_nor5_goal)
def b37_6x4_nor5_deps : List Bound := [b01_3x4_r134_B, b02_3x4_r124_B, b12_4x4_r0234_m_B, b13_5x4_m_B, b18_5x3_s_B, b21_4x4_r1234_1_B, b30_4x4_r0234_1_B, e02_5x4_r02345_10_B, e04_5x4_r01245_10_B, e37b_6x3_c023_9_B, e37c_6x3_c024_9_B, e37d_6x3_c034_9_B, e37e_5x4_r02345_11_noc2_B, e37f_5x4_r02345_11_noc3_B]
def b37_6x4_nor5_G : Grid := mkGrid b37_6x4_nor5_mask b37_6x4_nor5_goal b37_6x4_nor5_ones b37_6x4_nor5_zeros
def b37_6x4_nor5_W : List Wire := b37_6x4_nor5_stock.map (mkInitWire b37_6x4_nor5_G)
def b37_6x4_nor5_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6, w7, w8] => checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w1, w2, w3, w4, w5, w6, w7, w8] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c0 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p0 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6, w7, w8] => checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w2, w3, w4, w5, w6, w7, w8] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c1 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p1 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6, w7, w8] => checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w3, w4, w5, w6, w7, w8] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c2 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p2 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6, w7, w8] => checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w4, w5, w6, w7, w8] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c3 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p3 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5, w6, w7, w8] => checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w5, w6, w7, w8] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c4 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p4 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _, w6, w7, w8] => checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w6, w7, w8] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c5 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p5 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, _, w7, w8] => checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w7, w8] [w5, w4, w3, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c6 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p6 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, _, w8] => checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w8] [w6, w5, w4, w3, w2, w1, w0] 7 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c7 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p7 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => Bool.rec true (Bool.rec true (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 true false 4 [w7, w6, w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w7, w6, w5, w4, w3, w2, w1, w0]))) (Nat.ble 8 12) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c8 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p8 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => innerK G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w7 [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w6, w5, w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c9 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p9 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => innerK G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w6 [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w5, w4, w3, w2, w1, w0] (Nat.lor 0 w7.pR) (Nat.lor 0 w7.nR) [w7] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c10 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p10 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p11 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => candPair G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w5 w4 (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) (unionP [w3, w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) (unionN [w3, w2, w1, w0])) (revK [w6, w7] [w3, w2, w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.land w5.w w4.w) (fun _ => andW G w5 w4) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c11 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p11 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p12 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => candPair G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w5 w4 (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) (unionP [w3, w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) (unionN [w3, w2, w1, w0])) (revK [w6, w7] [w3, w2, w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.lor w5.w w4.w) (fun _ => orW G w5 w4) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c12 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p12 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p13 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => candPair G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w5 w3 (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) w4.pR) (unionP [w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) w4.nR) (unionN [w2, w1, w0])) (revK [w4, w6, w7] [w2, w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.land w5.w w3.w) (fun _ => andW G w5 w3) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c13 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p13 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p14 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => candPair G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w5 w3 (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) w4.pR) (unionP [w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) w4.nR) (unionN [w2, w1, w0])) (revK [w4, w6, w7] [w2, w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.lor w5.w w3.w) (fun _ => orW G w5 w3) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c14 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p14 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p15 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => candPair G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w5 w2 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) w4.pR) w3.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) w4.nR) w3.nR) (unionN [w1, w0])) (revK [w3, w4, w6, w7] [w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.land w5.w w2.w) (fun _ => andW G w5 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c15 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p15 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p16 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => candPair G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w5 w2 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) w4.pR) w3.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) w4.nR) w3.nR) (unionN [w1, w0])) (revK [w3, w4, w6, w7] [w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.lor w5.w w2.w) (fun _ => orW G w5 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c16 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p16 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p17 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => innerK G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w5 [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) w4.pR) w3.pR) w2.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) w4.nR) w3.nR) w2.nR) [w2, w3, w4, w6, w7] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c17 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p17 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p18 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => innerK G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] w4 [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w3, w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) w5.pR) (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) w5.nR) [w5, w6, w7] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c18 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p18 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p19 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => outerK G true 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w3, w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.pR) w6.pR) w5.pR) w4.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w7.nR) w6.nR) w5.nR) w4.nR) [w4, w5, w6, w7] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c19 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p19 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p20 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, _] => notLoop G 3 0 [w7, w6, w5, w4, w3, w2, w1, w0] [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w7, w6, w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c20 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p20 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p21 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => Bool.rec true (Bool.rec true (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 true false 3 [w8, w7, w6, w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w8, w7, w6, w5, w4, w3, w2, w1, w0]))) (Nat.ble 9 12) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c21 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p21 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p22 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => innerK G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w8 [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w7, w6, w5, w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c22 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p22 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p23 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => innerK G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w7 [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w6, w5, w4, w3, w2, w1, w0] (Nat.lor 0 w8.pR) (Nat.lor 0 w8.nR) [w8] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c23 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p23 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p24 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => innerK G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w6 [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w5, w4, w3, w2, w1, w0] (Nat.lor (Nat.lor 0 w8.pR) w7.pR) (Nat.lor (Nat.lor 0 w8.nR) w7.nR) [w7, w8] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c24 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p24 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p25 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w4 (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) (unionP [w3, w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) (unionN [w3, w2, w1, w0])) (revK [w6, w7, w8] [w3, w2, w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.land w5.w w4.w) (fun _ => andW G w5 w4) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c25 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p25 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p26 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w4 (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) (unionP [w3, w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) (unionN [w3, w2, w1, w0])) (revK [w6, w7, w8] [w3, w2, w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.lor w5.w w4.w) (fun _ => orW G w5 w4) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c26 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p26 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p27 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w3 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) (unionP [w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) (unionN [w2, w1, w0])) (revK [w4, w6, w7, w8] [w2, w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.land w5.w w3.w) (fun _ => andW G w5 w3) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c27 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p27 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p28 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w3 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) (unionP [w2, w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) (unionN [w2, w1, w0])) (revK [w4, w6, w7, w8] [w2, w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.lor w5.w w3.w) (fun _ => orW G w5 w3) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c28 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p28 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p29 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w2 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) (unionN [w1, w0])) (revK [w3, w4, w6, w7, w8] [w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.land w5.w w2.w) (fun _ => andW G w5 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c29 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p29 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p30 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w2 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) (unionP [w1, w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) (unionN [w1, w0])) (revK [w3, w4, w6, w7, w8] [w1, w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.lor w5.w w2.w) (fun _ => orW G w5 w2) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c30 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p30 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p31 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w1 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) w2.pR) (unionP [w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) w2.nR) (unionN [w0])) (revK [w2, w3, w4, w6, w7, w8] [w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.land w5.w w1.w) (fun _ => andW G w5 w1) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c31 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p31 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p32 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => candPair G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 w1 (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) w2.pR) (unionP [w0])) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) w2.nR) (unionN [w0])) (revK [w2, w3, w4, w6, w7, w8] [w0]) [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) (Nat.lor w5.w w1.w) (fun _ => orW G w5 w1) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c32 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p32 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p33 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => innerK G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] w5 [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w4.pR) w3.pR) w2.pR) w1.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w4.nR) w3.nR) w2.nR) w1.nR) [w1, w2, w3, w4, w6, w7, w8] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c33 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p33 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p34 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => outerK G true 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w4, w3, w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.pR) w7.pR) w6.pR) w5.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w8.nR) w7.nR) w6.nR) w5.nR) [w5, w6, w7, w8] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c34 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p34 = true) := ⟨by decide +kernel⟩
def b37_6x4_nor5_p35 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => notLoop G 2 0 [w8, w7, w6, w5, w4, w3, w2, w1, w0] [] (node G b37_6x4_nor5_goal b37_6x4_nor5_deps 10 false) [w8, w7, w6, w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b37_6x4_nor5_c35 : PLift (runW b37_6x4_nor5_G b37_6x4_nor5_W b37_6x4_nor5_p35 = true) := ⟨by decide +kernel⟩
theorem b37_6x4_nor5_ok : checkRootsTop b37_6x4_nor5_G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 b37_6x4_nor5_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : Wire) (hc0 : b37_6x4_nor5_p0 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc1 : b37_6x4_nor5_p1 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc2 : b37_6x4_nor5_p2 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc3 : b37_6x4_nor5_p3 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc4 : b37_6x4_nor5_p4 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc5 : b37_6x4_nor5_p5 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc6 : b37_6x4_nor5_p6 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc7 : b37_6x4_nor5_p7 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc8 : b37_6x4_nor5_p8 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc9 : b37_6x4_nor5_p9 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc10 : b37_6x4_nor5_p10 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc11 : b37_6x4_nor5_p11 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc12 : b37_6x4_nor5_p12 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc13 : b37_6x4_nor5_p13 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc14 : b37_6x4_nor5_p14 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc15 : b37_6x4_nor5_p15 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc16 : b37_6x4_nor5_p16 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc17 : b37_6x4_nor5_p17 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc18 : b37_6x4_nor5_p18 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc19 : b37_6x4_nor5_p19 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc20 : b37_6x4_nor5_p20 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc21 : b37_6x4_nor5_p21 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc22 : b37_6x4_nor5_p22 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc23 : b37_6x4_nor5_p23 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc24 : b37_6x4_nor5_p24 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc25 : b37_6x4_nor5_p25 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc26 : b37_6x4_nor5_p26 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc27 : b37_6x4_nor5_p27 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc28 : b37_6x4_nor5_p28 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc29 : b37_6x4_nor5_p29 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc30 : b37_6x4_nor5_p30 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc31 : b37_6x4_nor5_p31 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc32 : b37_6x4_nor5_p32 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc33 : b37_6x4_nor5_p33 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc34 : b37_6x4_nor5_p34 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true) (hc35 : b37_6x4_nor5_p35 G [w0, w1, w2, w3, w4, w5, w6, w7, w8] = true), checkRoots G b37_6x4_nor5_goal b37_6x4_nor5_deps 11 1 [w0, w1, w2, w3, w4, w5, w6, w7, w8] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 w7 w8 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22 hc23 hc24 hc25 hc26 hc27 hc28 hc29 hc30 hc31 hc32 hc33 hc34 hc35; dsimp only [b37_6x4_nor5_p0, b37_6x4_nor5_p1, b37_6x4_nor5_p2, b37_6x4_nor5_p3, b37_6x4_nor5_p4, b37_6x4_nor5_p5, b37_6x4_nor5_p6, b37_6x4_nor5_p7, b37_6x4_nor5_p8, b37_6x4_nor5_p9, b37_6x4_nor5_p10, b37_6x4_nor5_p11, b37_6x4_nor5_p12, b37_6x4_nor5_p13, b37_6x4_nor5_p14, b37_6x4_nor5_p15, b37_6x4_nor5_p16, b37_6x4_nor5_p17, b37_6x4_nor5_p18, b37_6x4_nor5_p19, b37_6x4_nor5_p20, b37_6x4_nor5_p21, b37_6x4_nor5_p22, b37_6x4_nor5_p23, b37_6x4_nor5_p24, b37_6x4_nor5_p25, b37_6x4_nor5_p26, b37_6x4_nor5_p27, b37_6x4_nor5_p28, b37_6x4_nor5_p29, b37_6x4_nor5_p30, b37_6x4_nor5_p31, b37_6x4_nor5_p32, b37_6x4_nor5_p33, b37_6x4_nor5_p34, b37_6x4_nor5_p35] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14 hc15 hc16 hc17 hc18 hc19 hc20 hc21 hc22 hc23 hc24 hc25 hc26 hc27 hc28 hc29 hc30 hc31 hc32 hc33 hc34 hc35; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRoots_split; (exact hc7); intro _; apply checkRoots_split; (apply checkRootOne_split; (exact hc8); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc9); apply outerK_split; (exact hc10); apply outerK_split; (apply innerK_split; (exact hc11); (exact hc12); apply innerK_split; (exact hc13); (exact hc14); apply innerK_split; (exact hc15); (exact hc16); exact hc17); apply outerK_split; (exact hc18); exact hc19); intro _; exact hc20); intro _; apply checkRootOne_split; (exact hc21); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc22); apply outerK_split; (exact hc23); apply outerK_split; (exact hc24); apply outerK_split; (apply innerK_split; (exact hc25); (exact hc26); apply innerK_split; (exact hc27); (exact hc28); apply innerK_split; (exact hc29); (exact hc30); apply innerK_split; (exact hc31); (exact hc32); exact hc33); exact hc34); intro _; exact hc35
  exact h b37_6x4_nor5_G _ _ _ _ _ _ _ _ _ (unforce b37_6x4_nor5_c0) (unforce b37_6x4_nor5_c1) (unforce b37_6x4_nor5_c2) (unforce b37_6x4_nor5_c3) (unforce b37_6x4_nor5_c4) (unforce b37_6x4_nor5_c5) (unforce b37_6x4_nor5_c6) (unforce b37_6x4_nor5_c7) (unforce b37_6x4_nor5_c8) (unforce b37_6x4_nor5_c9) (unforce b37_6x4_nor5_c10) (unforce b37_6x4_nor5_c11) (unforce b37_6x4_nor5_c12) (unforce b37_6x4_nor5_c13) (unforce b37_6x4_nor5_c14) (unforce b37_6x4_nor5_c15) (unforce b37_6x4_nor5_c16) (unforce b37_6x4_nor5_c17) (unforce b37_6x4_nor5_c18) (unforce b37_6x4_nor5_c19) (unforce b37_6x4_nor5_c20) (unforce b37_6x4_nor5_c21) (unforce b37_6x4_nor5_c22) (unforce b37_6x4_nor5_c23) (unforce b37_6x4_nor5_c24) (unforce b37_6x4_nor5_c25) (unforce b37_6x4_nor5_c26) (unforce b37_6x4_nor5_c27) (unforce b37_6x4_nor5_c28) (unforce b37_6x4_nor5_c29) (unforce b37_6x4_nor5_c30) (unforce b37_6x4_nor5_c31) (unforce b37_6x4_nor5_c32) (unforce b37_6x4_nor5_c33) (unforce b37_6x4_nor5_c34) (unforce b37_6x4_nor5_c35)
theorem b37_6x4_nor5_L : Lower b37_6x4_nor5_mask b37_6x4_nor5_stock b37_6x4_nor5_goal 1 12 := by
  apply lowerSearch (ones := b37_6x4_nor5_ones) (zeros := b37_6x4_nor5_zeros) (bounds := b37_6x4_nor5_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b37_6x4_nor5_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b01_3x4_r134_L
    · exact b02_3x4_r124_L
    · exact b12_4x4_r0234_m_L
    · exact b13_5x4_m_L
    · exact b18_5x3_s_L
    · exact b21_4x4_r1234_1_L
    · exact b30_4x4_r0234_1_L
    · exact e02_5x4_r02345_10_L
    · exact e04_5x4_r01245_10_L
    · exact e37b_6x3_c023_9_L
    · exact e37c_6x3_c024_9_L
    · exact e37d_6x3_c034_9_L
    · exact e37e_5x4_r02345_11_noc2_L
    · exact e37f_5x4_r02345_11_noc3_L
  · intro b hb; simp only [b37_6x4_nor5_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b37_6x4_nor5_ok

def e38e_5x3_c025_p_mask : Word := 40359057728
def e38e_5x3_c025_p_goal : Word := 84297728
def e38e_5x3_c025_p_stock : List Word := [2368, 151552, 9699328, 620756992, 1090785344, 4363141376]
def e38e_5x3_c025_p_ones : List Nat := [11, 14, 17, 18, 24, 26]
def e38e_5x3_c025_p_zeros : List Nat := [6, 8, 12, 20, 23, 29, 30, 32, 35]
def e38e_5x3_c025_p_B : Bound := (e38e_5x3_c025_p_mask, e38e_5x3_c025_p_stock, 1, 9, e38e_5x3_c025_p_goal)
def e38e_5x3_c025_p_deps : List Bound := []
def e38e_5x3_c025_p_G : Grid := mkGrid e38e_5x3_c025_p_mask e38e_5x3_c025_p_goal e38e_5x3_c025_p_ones e38e_5x3_c025_p_zeros
def e38e_5x3_c025_p_W : List Wire := e38e_5x3_c025_p_stock.map (mkInitWire e38e_5x3_c025_p_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def e38e_5x3_c025_p_c0 : PLift (checkRootsTop e38e_5x3_c025_p_G e38e_5x3_c025_p_goal e38e_5x3_c025_p_deps 8 1 e38e_5x3_c025_p_W = true) :=
  ⟨by decide +kernel⟩
theorem e38e_5x3_c025_p_L : Lower e38e_5x3_c025_p_mask e38e_5x3_c025_p_stock e38e_5x3_c025_p_goal 1 9 := by
  apply lowerSearch (ones := e38e_5x3_c025_p_ones) (zeros := e38e_5x3_c025_p_zeros) (bounds := e38e_5x3_c025_p_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; cases hb
  · intro b hb; cases hb
  · decide
  · decide
  · exact e38e_5x3_c025_p_c0.down

def b38_5x4_p_mask : Word := 49085340480
def b38_5x4_p_goal : Word := 86428160
def b38_5x4_p_stock : List Word := [2880, 184320, 11796480, 754974720, 1090785344, 4363141376, 8726282752]
def b38_5x4_p_ones : List Nat := [9, 11, 14, 15, 17, 18, 21, 24, 26]
def b38_5x4_p_zeros : List Nat := [6, 8, 12, 20, 23, 27, 29, 30, 32, 33, 35]
def b38_5x4_p_B : Bound := (b38_5x4_p_mask, b38_5x4_p_stock, 1, 11, b38_5x4_p_goal)
def b38_5x4_p_deps : List Bound := [b18_5x3_s_B, e38e_5x3_c025_p_B]
def b38_5x4_p_G : Grid := mkGrid b38_5x4_p_mask b38_5x4_p_goal b38_5x4_p_ones b38_5x4_p_zeros
def b38_5x4_p_W : List Wire := b38_5x4_p_stock.map (mkInitWire b38_5x4_p_G)
def b38_5x4_p_p0 (G : Grid) : List Wire → Bool | [_, w1, w2, w3, w4, w5, w6] => checkRoots G b38_5x4_p_goal b38_5x4_p_deps 10 1 [w1, w2, w3, w4, w5, w6] [] 0 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c0 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p0 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p1 (G : Grid) : List Wire → Bool | [w0, _, w2, w3, w4, w5, w6] => checkRoots G b38_5x4_p_goal b38_5x4_p_deps 10 1 [w2, w3, w4, w5, w6] [w0] 1 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c1 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p1 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p2 (G : Grid) : List Wire → Bool | [w0, w1, _, w3, w4, w5, w6] => checkRoots G b38_5x4_p_goal b38_5x4_p_deps 10 1 [w3, w4, w5, w6] [w1, w0] 2 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c2 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p2 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p3 (G : Grid) : List Wire → Bool | [w0, w1, w2, _, w4, w5, w6] => checkRoots G b38_5x4_p_goal b38_5x4_p_deps 10 1 [w4, w5, w6] [w2, w1, w0] 3 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c3 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p3 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p4 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, _, w5, w6] => checkRoots G b38_5x4_p_goal b38_5x4_p_deps 10 1 [w5, w6] [w3, w2, w1, w0] 4 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c4 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p4 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p5 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, _, w6] => checkRoots G b38_5x4_p_goal b38_5x4_p_deps 10 1 [w6] [w4, w3, w2, w1, w0] 5 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c5 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p5 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p6 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, _] => checkRoots G b38_5x4_p_goal b38_5x4_p_deps 10 1 [] [w5, w4, w3, w2, w1, w0] 6 | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c6 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p6 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p7 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => Bool.rec true (Bool.rec true (node G b38_5x4_p_goal b38_5x4_p_deps 10 true false 4 [w6, w5, w4, w3, w2, w1, w0] []) (cut0OK G.fullG (unionP [w6, w5, w4, w3, w2, w1, w0]))) (Nat.ble 7 11) | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c7 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p7 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p8 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w6 [] (node G b38_5x4_p_goal b38_5x4_p_deps 9 false) [w5, w4, w3, w2, w1, w0] 0 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c8 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p8 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p9 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w5 [] (node G b38_5x4_p_goal b38_5x4_p_deps 9 false) [w4, w3, w2, w1, w0] (Nat.lor 0 w6.pR) (Nat.lor 0 w6.nR) [w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c9 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p9 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p10 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w4 [] (node G b38_5x4_p_goal b38_5x4_p_deps 9 false) [w3, w2, w1, w0] (Nat.lor (Nat.lor 0 w6.pR) w5.pR) (Nat.lor (Nat.lor 0 w6.nR) w5.nR) [w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c10 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p10 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p11 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w3 [] (node G b38_5x4_p_goal b38_5x4_p_deps 9 false) [w2, w1, w0] (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) [w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c11 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p11 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p12 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => innerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] w2 [] (node G b38_5x4_p_goal b38_5x4_p_deps 9 false) [w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w3.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w3.nR) [w3, w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c12 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p12 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p13 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => outerK G true 3 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G b38_5x4_p_goal b38_5x4_p_deps 9 false) [w1, w0] (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.pR) w5.pR) w4.pR) w3.pR) w2.pR) (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 w6.nR) w5.nR) w4.nR) w3.nR) w2.nR) [w2, w3, w4, w5, w6] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c13 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p13 = true) := ⟨by decide +kernel⟩
def b38_5x4_p_p14 (G : Grid) : List Wire → Bool | [w0, w1, w2, w3, w4, w5, w6] => notLoop G 3 0 [w6, w5, w4, w3, w2, w1, w0] [] (node G b38_5x4_p_goal b38_5x4_p_deps 9 false) [w6, w5, w4, w3, w2, w1, w0] 0 [] | _ => true
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def b38_5x4_p_c14 : PLift (runW b38_5x4_p_G b38_5x4_p_W b38_5x4_p_p14 = true) := ⟨by decide +kernel⟩
theorem b38_5x4_p_ok : checkRootsTop b38_5x4_p_G b38_5x4_p_goal b38_5x4_p_deps 10 1 b38_5x4_p_W = true := by
  rw [checkRootsTop_eq]
  have h : ∀ (G : Grid) (w0 w1 w2 w3 w4 w5 w6 : Wire) (hc0 : b38_5x4_p_p0 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc1 : b38_5x4_p_p1 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc2 : b38_5x4_p_p2 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc3 : b38_5x4_p_p3 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc4 : b38_5x4_p_p4 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc5 : b38_5x4_p_p5 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc6 : b38_5x4_p_p6 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc7 : b38_5x4_p_p7 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc8 : b38_5x4_p_p8 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc9 : b38_5x4_p_p9 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc10 : b38_5x4_p_p10 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc11 : b38_5x4_p_p11 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc12 : b38_5x4_p_p12 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc13 : b38_5x4_p_p13 G [w0, w1, w2, w3, w4, w5, w6] = true) (hc14 : b38_5x4_p_p14 G [w0, w1, w2, w3, w4, w5, w6] = true), checkRoots G b38_5x4_p_goal b38_5x4_p_deps 10 1 [w0, w1, w2, w3, w4, w5, w6] [] 0 = true := by intro G w0 w1 w2 w3 w4 w5 w6 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14; dsimp only [b38_5x4_p_p0, b38_5x4_p_p1, b38_5x4_p_p2, b38_5x4_p_p3, b38_5x4_p_p4, b38_5x4_p_p5, b38_5x4_p_p6, b38_5x4_p_p7, b38_5x4_p_p8, b38_5x4_p_p9, b38_5x4_p_p10, b38_5x4_p_p11, b38_5x4_p_p12, b38_5x4_p_p13, b38_5x4_p_p14] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14; apply checkRoots_split; (exact hc0); intro _; apply checkRoots_split; (exact hc1); intro _; apply checkRoots_split; (exact hc2); intro _; apply checkRoots_split; (exact hc3); intro _; apply checkRoots_split; (exact hc4); intro _; apply checkRoots_split; (exact hc5); intro _; apply checkRoots_split; (exact hc6); intro _; apply checkRootOne_split; (exact hc7); repeat apply boolRec_true_of; apply node_top_split; simp; (apply outerK_split; (exact hc8); apply outerK_split; (exact hc9); apply outerK_split; (exact hc10); apply outerK_split; (exact hc11); apply outerK_split; (exact hc12); exact hc13); intro _; exact hc14
  exact h b38_5x4_p_G _ _ _ _ _ _ _ (unforce b38_5x4_p_c0) (unforce b38_5x4_p_c1) (unforce b38_5x4_p_c2) (unforce b38_5x4_p_c3) (unforce b38_5x4_p_c4) (unforce b38_5x4_p_c5) (unforce b38_5x4_p_c6) (unforce b38_5x4_p_c7) (unforce b38_5x4_p_c8) (unforce b38_5x4_p_c9) (unforce b38_5x4_p_c10) (unforce b38_5x4_p_c11) (unforce b38_5x4_p_c12) (unforce b38_5x4_p_c13) (unforce b38_5x4_p_c14)
theorem b38_5x4_p_L : Lower b38_5x4_p_mask b38_5x4_p_stock b38_5x4_p_goal 1 11 := by
  apply lowerSearch (ones := b38_5x4_p_ones) (zeros := b38_5x4_p_zeros) (bounds := b38_5x4_p_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b38_5x4_p_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact b18_5x3_s_L
    · exact e38e_5x3_c025_p_L
  · intro b hb; simp only [b38_5x4_p_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  · decide
  · decide
  · exact b38_5x4_p_ok

def b39_6x5_nor5_mask : Word := 66537906045
def b39_6x5_nor5_goal : Word := 86429244
def b39_6x5_nor5_stock : List Word := [61, 3904, 249856, 15990784, 1023410176, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
def b39_6x5_nor5_ones : List Nat := [2, 3, 4, 5, 9, 10, 11, 14, 15, 17, 18, 21, 24, 26]
def b39_6x5_nor5_zeros : List Nat := [0, 6, 8, 12, 16, 20, 22, 23, 27, 28, 29, 30, 32, 33, 34, 35]
def b39_6x5_nor5_B : Bound := (b39_6x5_nor5_mask, b39_6x5_nor5_stock, 1, 13, b39_6x5_nor5_goal)
def b39_6x5_nor5_deps : List Bound := [b13_5x4_m_B, b16_4x4_r2345_s_B, e37e_5x4_r02345_11_noc2_B, e37f_5x4_r02345_11_noc3_B, b37_6x4_nor5_B, b38_5x4_p_B]
def b39_6x5_nor5_G : Grid := mkGrid b39_6x5_nor5_mask b39_6x5_nor5_goal b39_6x5_nor5_ones b39_6x5_nor5_zeros
def b39_6x5_nor5_W : List Wire := b39_6x5_nor5_stock.map (mkInitWire b39_6x5_nor5_G)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def b39_6x5_nor5_c0 : PLift (checkRootsTop b39_6x5_nor5_G b39_6x5_nor5_goal b39_6x5_nor5_deps 12 1 b39_6x5_nor5_W = true) :=
  ⟨by decide +kernel⟩
theorem b39_6x5_nor5_L : Lower b39_6x5_nor5_mask b39_6x5_nor5_stock b39_6x5_nor5_goal 1 13 := by
  apply lowerSearch (ones := b39_6x5_nor5_ones) (zeros := b39_6x5_nor5_zeros) (bounds := b39_6x5_nor5_deps) (by omega) (by omega)
  · exact gridOK_mkGrid (by decide) (by decide) (by decide) (by decide) (by unfold Masked; decide) (by decide) (by decide)
  · intro b hb; simp only [b39_6x5_nor5_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact b13_5x4_m_L
    · exact b16_4x4_r2345_s_L
    · exact e37e_5x4_r02345_11_noc2_L
    · exact e37f_5x4_r02345_11_noc3_L
    · exact b37_6x4_nor5_L
    · exact b38_5x4_p_L
  · intro b hb; simp only [b39_6x5_nor5_deps, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · exact b39_6x5_nor5_c0.down

def b20_6x5_nor5_noc0_c1_mask : Word := 67628691390
def b20_6x5_nor5_noc0_c1_goal : Word := 103468604
def b20_6x5_nor5_noc0_c1_stock : List Word := [62, 3968, 253952, 16252928, 1040187392, 4363141380, 8726282760, 17452565520, 34905131040]
theorem b20_6x5_nor5_noc0_c1_L : Lower b20_6x5_nor5_noc0_c1_mask b20_6x5_nor5_noc0_c1_stock b20_6x5_nor5_noc0_c1_goal 1 14 := by
  apply lowerSwapC01 b20_6x5_nor5_noc0_L (by decide) (by decide)
  intro w hw; exact availableB_spec.mp (List.all_eq_true.mp (by decide : b20_6x5_nor5_noc0_c1_stock.all (fun x => availableB b20_6x5_nor5_noc0_mask b20_6x5_nor5_noc0_stock (swapC01 x)) = true) w hw)

def b26_5x5_noc0_c1_mask : Word := 1056698302
def b26_5x5_noc0_c1_goal : Word := 103468604
def b26_5x5_noc0_c1_stock : List Word := [62, 3968, 253952, 16252928, 1040187392, 68174084, 136348168, 272696336, 545392672]
theorem b26_5x5_noc0_c1_L : Lower b26_5x5_noc0_c1_mask b26_5x5_noc0_c1_stock b26_5x5_noc0_c1_goal 1 13 := by
  apply lowerSwapC01 b26_5x5_noc0_L (by decide) (by decide)
  intro w hw; exact availableB_spec.mp (List.all_eq_true.mp (by decide : b26_5x5_noc0_c1_stock.all (fun x => availableB b26_5x5_noc0_mask b26_5x5_noc0_stock (swapC01 x)) = true) w hw)


def raw36BV : List (BitVec 36) :=
  [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000,
   0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]

def target36BV : BitVec 36 := 120507964

def raw36 : List Word := raw36BV.map BitVec.toNat

def target36 : Word := target36BV.toNat

theorem avail_of_check {cut : Word} {stock ws : List Word} {S : Finset Word}
    (hS : ∀ x ∈ S, x ∈ ws)
    (hchk : ws.all (fun x => availableB cut stock (x &&& cut)) = true) :
    ∀ x ∈ S, AvailableWord cut stock (x &&& cut) := by
  intro x hx
  exact availableB_spec.mp (List.all_eq_true.mp hchk x (hS x hx))

theorem card_ge_one_of_mem {S : Finset Word} {a : Word} (ha : a ∈ S) : 1 ≤ S.card :=
  Finset.one_le_card.mpr ⟨a, ha⟩

theorem card_ge_two_of_mem {S : Finset Word} {a b : Word} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    2 ≤ S.card := by
  have hsub : ({a, b} : Finset Word) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact ha; exact hb
  have hcard : ({a, b} : Finset Word).card = 2 := Finset.card_pair hne
  have := Finset.card_le_card hsub
  omega

theorem b40_FULL_6x6_L : Lower (fullMask 36) raw36 target36 1 14 := by
  intro vs hbuilds hnots hav
  by_contra hlt
  have hle : vs.length ≤ 13 := by omega
  have hStockM : ∀ w ∈ raw36.toFinset, Masked (fullMask 36) w := by
    intro w hw
    have hm : raw36.all (fun x => Nat.beq (Nat.land x (fullMask 36)) x) = true := by decide
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp hm w (List.mem_toFinset.mp hw))
  have hprop : target36 ≠ 0 ∧ target36 ≠ fullMask 36 := by decide
  obtain ⟨L0, hlen0, hnots0, hrun0⟩ := runS_from_wordBuilds_aux hStockM
    (fun w hw => Or.inr (Or.inr (List.mem_toFinset.mpr hw))) hprop hbuilds hav
  obtain ⟨L, hlen1, hnots1, ht⟩ := tightenS L0 raw36.toFinset hrun0
  have hLlen : L.length ≤ 13 := by omega
  have hLnots : stepNots L ≤ 1 := by omega
  set S := liveSet target36 raw36.toFinset L
  have hS_sub : S ⊆ raw36.toFinset := Finset.filter_subset _ _
  have htS : tightS (fullMask 36) target36 S L := (tightS_live L raw36.toFinset ht).1
  have husedS : ∀ x ∈ S, usedS target36 L x := fun _ hx => liveSet_used hx
  have hS_raw : ∀ x ∈ S, x ∈ raw36 := fun x hx => List.mem_toFinset.mp (hS_sub hx)
  set r5 : Word := 0xfc0000000
  set c0 : Word := 0x41041041
  set c1 : Word := 0x82082082
  by_cases hr5 : r5 ∈ S
  · by_cases hc0 : c0 ∈ S
    · by_cases hc1 : c1 ∈ S
      ·
        have hsup := avail_of_check hS_raw (cut := b36_5x5_1_mask) (stock := b36_5x5_1_stock) (by decide)
        have hlb := lowerRestrictFromTight b36_5x5_1_L (by decide) (by decide) (by decide) (by decide) hLnots htS husedS hsup
        have hfr5 : r5 ∈ flatSet b36_5x5_1_mask S := Finset.mem_filter.mpr ⟨hr5, by decide⟩
        have hfc1 : c1 ∈ flatSet b36_5x5_1_mask S := Finset.mem_filter.mpr ⟨hc1, by decide⟩
        have hne : r5 ≠ c1 := by decide
        have hc2 := card_ge_two_of_mem hfr5 hfc1 hne
        omega
      ·
        have hS' : ∀ x ∈ S, x ∈ raw36.filter (fun w => !Nat.beq w c1) := fun x hx =>
          List.mem_filter.mpr ⟨hS_raw x hx, by cases h : Nat.beq x c1; rfl; exact absurd (Nat.eq_of_beq_eq_true h ▸ hx) hc1⟩
        have hsup := avail_of_check hS' (cut := b26_5x5_noc0_c1_mask) (stock := b26_5x5_noc0_c1_stock) (by decide)
        have hlb := lowerRestrictFromTight b26_5x5_noc0_c1_L (by decide) (by decide) (by decide) (by decide) hLnots htS husedS hsup
        have hfr5 : r5 ∈ flatSet b26_5x5_noc0_c1_mask S := Finset.mem_filter.mpr ⟨hr5, by decide⟩
        have hc1' := card_ge_one_of_mem hfr5
        omega
    ·
      have hS' : ∀ x ∈ S, x ∈ raw36.filter (fun w => !Nat.beq w c0) := fun x hx =>
        List.mem_filter.mpr ⟨hS_raw x hx, by cases h : Nat.beq x c0; rfl; exact absurd (Nat.eq_of_beq_eq_true h ▸ hx) hc0⟩
      have hsup := avail_of_check hS' (cut := b26_5x5_noc0_mask) (stock := b26_5x5_noc0_stock) (by decide)
      have hlb := lowerRestrictFromTight b26_5x5_noc0_L (by decide) (by decide) (by decide) (by decide) hLnots htS husedS hsup
      have hfr5 : r5 ∈ flatSet b26_5x5_noc0_mask S := Finset.mem_filter.mpr ⟨hr5, by decide⟩
      have hc1' := card_ge_one_of_mem hfr5
      omega
  · by_cases hc0 : c0 ∈ S
    · by_cases hc1 : c1 ∈ S
      ·
        have hS' : ∀ x ∈ S, x ∈ raw36.filter (fun w => !Nat.beq w r5) := fun x hx =>
          List.mem_filter.mpr ⟨hS_raw x hx, by cases h : Nat.beq x r5; rfl; exact absurd (Nat.eq_of_beq_eq_true h ▸ hx) hr5⟩
        have hsup := avail_of_check hS' (cut := b39_6x5_nor5_mask) (stock := b39_6x5_nor5_stock) (by decide)
        have hlb := lowerRestrictFromTight b39_6x5_nor5_L (by decide) (by decide) (by decide) (by decide) hLnots htS husedS hsup
        have hfc1 : c1 ∈ flatSet b39_6x5_nor5_mask S := Finset.mem_filter.mpr ⟨hc1, by decide⟩
        have hc1' := card_ge_one_of_mem hfc1
        omega
      ·
        have hS' : ∀ x ∈ S, x ∈ raw36.filter (fun w => !Nat.beq w r5 && !Nat.beq w c1) := fun x hx =>
          List.mem_filter.mpr ⟨hS_raw x hx, by
            cases h1 : Nat.beq x r5
            · cases h2 : Nat.beq x c1
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true h2 ▸ hx) hc1
            · exact absurd (Nat.eq_of_beq_eq_true h1 ▸ hx) hr5⟩
        have hsup := avail_of_check hS' (cut := b20_6x5_nor5_noc0_c1_mask) (stock := b20_6x5_nor5_noc0_c1_stock) (by decide)
        have hlb := lowerRestrictFromTight b20_6x5_nor5_noc0_c1_L (by decide) (by decide) (by decide) (by decide) hLnots htS husedS hsup
        omega
    ·
      have hS' : ∀ x ∈ S, x ∈ raw36.filter (fun w => !Nat.beq w r5 && !Nat.beq w c0) := fun x hx =>
        List.mem_filter.mpr ⟨hS_raw x hx, by
          cases h1 : Nat.beq x r5
          · cases h2 : Nat.beq x c0
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true h2 ▸ hx) hc0
          · exact absurd (Nat.eq_of_beq_eq_true h1 ▸ hx) hr5⟩
      have hsup := avail_of_check hS' (cut := b20_6x5_nor5_noc0_mask) (stock := b20_6x5_nor5_noc0_stock) (by decide)
      have hlb := lowerRestrictFromTight b20_6x5_nor5_noc0_L (by decide) (by decide) (by decide) (by decide) hLnots htS husedS hsup
      omega

theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hnot : PEqualNP.NotBracket.notCount C ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 120507964 (6 * i.val + j.val)) C) :
    14 ≤ C.size :=
  promLower raw36BV target36BV 1 14 _ (by decide +kernel) (by decide +kernel) b40_FULL_6x6_L C hfan hnot hrep

end
end PEqualNP.Outside.V_meta_124599__k14

open PEqualNP.Outside.V_meta_124599__k14 in
theorem PEqualNP.Outside.V_meta_124599__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 120507964 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 120507964 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨witC, ?_, ?_, ?_, ?_, ?_⟩, fun C hfan _ hnot hrep => exactLower C hfan hnot hrep⟩
  · simp [witC, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents; decide +kernel
