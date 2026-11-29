import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3348.Rank

open Finset
abbrev Color := Fin 3
abbrev Bit := Fin 2
abbrev K := ZMod 2

def leftEntry (c : Color) (b : Bit) : K :=
  if c.val = b.val ∨ c.val = 2 then 1 else 0

def rightEntry (c : Color) (b : Bit) : K :=
  if c.val ≠ b.val then 1 else 0

theorem entry_pair : ∀ c d : Color,
    ∑ b : Bit, leftEntry c b * rightEntry d b = (if c ≠ d then 1 else 0) := by
  decide

def leftWord {w : Nat} (x : Fin w → Color) (z : Fin w → Bit) : K :=
  ∏ a, leftEntry (x a) (z a)

def rightWord {w : Nat} (y : Fin w → Color) (z : Fin w → Bit) : K :=
  ∏ a, rightEntry (y a) (z a)

theorem word_pair {w : Nat} (x y : Fin w → Color) :
    ∑ z, leftWord x z * rightWord y z = (if ∀ a, x a ≠ y a then 1 else 0) := by
  classical
  simp only [leftWord, rightWord, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (a : Fin w) (b : Bit) => leftEntry (x a) b * rightEntry (y a) b)]
  simp_rw [entry_pair]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨a,ha⟩ := h
    exact Finset.prod_eq_zero (mem_univ a) (by simp [ha])

end PEqualNP.Outside.L_lib_3348.Rank

namespace PEqualNP.Outside.L_lib_3348.Rank

open Finset
abbrev Palette := Equiv.Perm (Fin 3)

def perm : Fin 6 → Palette :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

theorem perms_different : ∀ p q : Fin 6, p ≠ q → ∃ c : Fin 3, perm p c ≠ perm q c := by
  decide

theorem perm_inj : Function.Injective perm := by
  intro p q h
  by_contra ne
  obtain ⟨c,hc⟩ := perms_different p q ne
  exact hc (congrArg (fun f : Palette => f c) h)

theorem perm_onto : Function.Surjective perm := by
  apply ((Fintype.bijective_iff_injective_and_card perm).2 ⟨perm_inj, ?_⟩).2
  simp [Fintype.card_perm]
  decide

def avoid (x y : Fin 3) : Finset (Fin 6) := univ.filter fun p => perm p x ≠ y

theorem four_choices : ∀ x y, (avoid x y).card = 4 := by decide

theorem one_forbidden : ∀ a b c d : Fin 3,
    avoid a b ⊆ avoid c d → a = c ∧ b = d := by decide

def localSet {w : Nat} (x y : Fin w → Fin 3) : Finset (Fin 6) :=
  univ.filter fun p => ∀ a, perm p (x a) ≠ y a

theorem local_subset {w : Nat} (x y : Fin w → Fin 3) (a : Fin w) :
    localSet x y ⊆ avoid (x a) (y a) := by
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2 a⟩

theorem local_card {w : Nat} (hw : 0 < w) (x y : Fin w → Fin 3) :
    (localSet x y).card ≤ 4 := by
  simpa [four_choices] using card_le_card (local_subset x y ⟨0,hw⟩)

theorem constant_of_four {w : Nat} (hw : 0 < w) (x y : Fin w → Fin 3)
    (h : (localSet x y).card = 4) :
    ∀ a, x ⟨0,hw⟩ = x a ∧ y ⟨0,hw⟩ = y a := by
  have he := eq_of_subset_of_card_le (local_subset x y ⟨0,hw⟩) (by rw [h,four_choices])
  intro a
  exact one_forbidden _ _ _ _ (he ▸ local_subset x y a)

theorem agree_to_avoid : ∀ c d : Fin 3, ∃ p : Fin 6, perm p c ≠ d := by decide

theorem unique_four {w t : Nat} (hw : 0 < w) (x y : Fin t → Fin w → Fin 3)
    (sep : ∀ i j, (localSet (x i) (y j)).Nonempty → i = j) :
    (univ.filter (fun i => (localSet (x i) (y i)).card = 4)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  have u := constant_of_four hw _ _ (mem_filter.mp hi).2
  have v := constant_of_four hw _ _ (mem_filter.mp hj).2
  obtain ⟨p,hp⟩ := agree_to_avoid (x i ⟨0,hw⟩) (y j ⟨0,hw⟩)
  apply sep i j
  exact ⟨p, mem_filter.mpr ⟨mem_univ _, fun a => by
    rw [← (u a).1, ← (v a).2]
    exact hp⟩⟩

end PEqualNP.Outside.L_lib_3348.Rank

namespace PEqualNP.Outside.L_lib_3348.Rank

open Finset

def relative : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 5, 4],
    ![1, 0, 4, 5, 3, 2],
    ![2, 5, 0, 4, 1, 3],
    ![3, 4, 5, 0, 2, 1],
    ![4, 3, 1, 2, 0, 5],
    ![5, 2, 3, 1, 4, 0]]

theorem relative_action : ∀ p q : Fin 6, ∀ c : Fin 3,
    perm q (perm (relative p q) c) = perm p c := by decide

def block (S : Finset (Fin 6)) (p q : Fin 6) : ZMod 2 :=
  if relative p q ∈ S then 1 else 0

def weight (S : Finset (Fin 6)) : Nat :=
  if S.card = 1 then 6 else if S.card = 2 then
    (if ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ c, perm p c = perm q c then 3 else 4)
  else if S.card = 3 then 4 else 2

def selectionCode : Nat → Nat
  | 63 => 1
  | 14 | 27 | 29 | 39 | 45 | 49 | 54 | 58 => 3
  | 23 | 43 | 60 => 5
  | 9 | 18 | 36 => 7
  | 5 | 24 | 34 => 11
  | 3 | 20 | 40 => 13
  | 7 | 11 | 13 | 19 | 21 | 22 | 25 | 26 | 28 | 35 | 37 | 38 | 41 | 42 | 44 | 50 | 52 | 56 => 15
  | 6 | 10 | 12 | 17 | 33 | 48 => 23
  | 15 | 30 | 46 | 51 | 53 | 57 => 31
  | 1 | 2 | 4 | 8 | 16 | 31 | 32 | 47 | 55 | 59 | 61 | 62 => 63
  | _ => 0

def selected (S : Finset (Fin 6)) : Finset (Fin 6) :=
  let key := S.sum fun p => 2^p.val
  univ.filter fun p => (selectionCode key).testBit p.val

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem selected_card : ∀ S : Finset (Fin 6), S.Nonempty →
    (∃ a b, S ⊆ avoid a b) → (selected S).card = weight S := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem separating_column : ∀ S U : Finset (Fin 6), U.Nonempty → U ⊆ selected S →
    ∃ q : Fin 6, ∑ p ∈ U, block S p q = 1 := by decide

end PEqualNP.Outside.L_lib_3348.Rank

namespace PEqualNP.Outside.L_lib_3348.Rank

open Finset

theorem block_pair {w : Nat} (x y : Fin w → Color) (p q : Fin 6) :
    ∑ z, leftWord (fun a => perm p (x a)) z * rightWord (fun a => perm q (y a)) z =
    block (localSet x y) p q := by
  classical
  rw [word_pair]
  unfold block localSet
  simp only [mem_filter, mem_univ, true_and]
  have he : (∀ a, perm p (x a) ≠ perm q (y a)) ↔
      (∀ a, perm (relative p q) (x a) ≠ y a) := by
    apply forall_congr'
    intro a
    rw [← relative_action p q, (perm q).injective.ne_iff]
  simp only [he]

theorem nonzero_bit : ∀ z : K, z ≠ 0 → z = 1 := by decide

theorem independent_budget {t w : Nat}
    (S : Fin t → Finset (Fin 6))
    (A B : Fin t → Fin 6 → (Fin w → Bit) → K)
    (pairs : ∀ i j p q, ∑ z, A i p z * B j q z =
      if i = j then block (S j) p q else 0) :
    (∑ i, (selected (S i)).card) ≤ 2^w := by
  classical
  let Rows := (i : Fin t) × ↥(selected (S i))
  let row : Rows → (Fin w → Bit) → K := fun s => A s.1 s.2.val
  have hli : LinearIndependent K row := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf s
    obtain ⟨j,p₀⟩ := s
    by_contra nz
    let T := (univ : Finset ↥(selected (S j))).filter (fun p => f ⟨j,p⟩ ≠ 0)
    let U := T.image Subtype.val
    have hi : p₀ ∈ T := mem_filter.mpr ⟨mem_univ _, nz⟩
    have hu : U.Nonempty := ⟨_,mem_image_of_mem _ hi⟩
    have hsub : U ⊆ selected (S j) := by
      intro p hp
      obtain ⟨v,_,rfl⟩ := mem_image.mp hp
      exact v.property
    obtain ⟨q,hq⟩ := separating_column (S j) U hu hsub
    have van (z : Fin w → Bit) : ∑ s : Rows, f s * A s.1 s.2 z = 0 := by
      simpa [row,Finset.sum_apply] using congrFun hf z
    have eq : (0 : K) = ∑ p ∈ U, block (S j) p q := calc
      0 = ∑ z, (∑ s : Rows, f s * A s.1 s.2 z) * B j q z := by simp [van]
      _ = ∑ s : Rows, f s * (∑ z, A s.1 s.2 z * B j q z) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = ∑ p : ↥(selected (S j)), f ⟨j,p⟩ * block (S j) p q := by
        simp_rw [pairs]
        change (∑ s : (i : Fin t) × ↥(selected (S i)), _) = _
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij]
        · simp
      _ = ∑ p ∈ U, block (S j) p q := by
        rw [show U = T.image Subtype.val from rfl, Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
        unfold T
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : f ⟨j,p⟩ = 0
        · simp [hp]
        · simp [nonzero_bit _ hp]
    exact zero_ne_one (eq.trans hq)
  have H := hli.fintype_card_le_finrank
  simpa [Rows,Module.finrank_fintype_fun_eq_card,Fintype.card_fun] using H

theorem rank_budget {t w : Nat} (hw : 0 < w) (x y : Fin t → Fin w → Color)
    (sep : ∀ i j, (localSet (x i) (y j)).Nonempty ↔ i = j) :
    (∑ i, weight (localSet (x i) (y i))) ≤ 2^w := by
  classical
  let S := fun i => localSet (x i) (y i)
  let A := fun i p => leftWord (fun a => perm p (x i a))
  let B := fun i p => rightWord (fun a => perm p (y i a))
  have hp : ∀ i j p q, ∑ z, A i p z * B j q z = if i = j then block (S j) p q else 0 := by
    intro i j p q
    change (∑ z, leftWord _ z * rightWord _ z) = _
    rw [block_pair]
    by_cases h : i = j
    · subst j
      simp [S]
    · have empty : localSet (x i) (y j) = ∅ := not_nonempty_iff_eq_empty.mp (fun hn => h ((sep i j).mp hn))
      simp [h,empty,block]
  have cards (i : Fin t) : (selected (S i)).card = weight (S i) :=
    selected_card _ ((sep i i).mpr rfl) ⟨_,_,local_subset _ _ ⟨0,hw⟩⟩
  simpa only [cards,S] using independent_budget S A B hp

end PEqualNP.Outside.L_lib_3348.Rank

namespace PEqualNP.Outside.L_lib_3348.Rank

open Finset

noncomputable def goodPerm {w : Nat} (x y : Fin w → Color) : Finset Palette := by
  classical
  exact univ.filter fun p => ∀ a, p (x a) ≠ y a

theorem good_image {w : Nat} (x y : Fin w → Color) :
    (localSet x y).image perm = goodPerm x y := by
  classical
  ext p
  obtain ⟨v,rfl⟩ := perm_onto p
  simp [goodPerm,localSet,perm_inj.eq_iff]

theorem good_card {w : Nat} (x y : Fin w → Color) :
    (goodPerm x y).card = (localSet x y).card := by
  rw [← good_image,card_image_of_injective _ perm_inj]

noncomputable def goodWeight (S : Finset Palette) : Nat := by
  classical
  exact if S.card = 1 then 6 else if S.card = 2 then
    (if ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∃ c, p c = q c then 3 else 4)
  else if S.card = 3 then 4 else 2

theorem good_weight {w : Nat} (x y : Fin w → Color) :
    goodWeight (goodPerm x y) = weight (localSet x y) := by
  classical
  rw [← good_image]
  simp only [goodWeight,weight,card_image_of_injective _ perm_inj,Finset.exists_mem_image,
    perm_inj.ne_iff]

theorem three_per_index {w t : Nat} (hw : 0 < w) (x y : Fin t → Fin w → Color)
    (sep : ∀ i j, (localSet (x i) (y j)).Nonempty ↔ i = j) : 3*t ≤ 2^w+1 := by
  classical
  let S := fun i => localSet (x i) (y i)
  have each (i : Fin t) : 3 ≤ weight (S i) + (if (S i).card = 4 then 1 else 0) := by
    have hp : 0 < (S i).card := card_pos.mpr ((sep i i).mpr rfl)
    have hc : (S i).card ≤ 4 := local_card hw _ _
    unfold weight
    split_ifs <;> omega
  have sum := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin t))) => each i)
  have one := unique_four hw x y (fun i j => (sep i j).mp)
  have budget := rank_budget hw x y sep
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
    Finset.sum_boole] at sum
  dsimp only [S] at sum
  simp only [Nat.cast_id] at sum
  change t * 3 ≤ (∑ i, weight (localSet (x i) (y i))) +
    (univ.filter (fun i => (localSet (x i) (y i)).card = 4)).card at sum
  omega

end PEqualNP.Outside.L_lib_3348.Rank

namespace PEqualNP.Outside.L_lib_3348.Address

open Finset PEqualNP.Outside.L_lib_3348.Rank

abbrev Cell (k : Nat) := Fin k × Fin k
def proper {n : Nat} (G : SimpleGraph (Fin n)) (f : Fin n → Color) :=
  ∀ u v, G.Adj u v → f u ≠ f v
def bank {n k : Nat} (G : SimpleGraph (Fin n)) (a b : Fin k → Fin n) :=
  Function.Injective a ∧ Function.Injective b ∧ ∀ i j, a i ≠ b j ∧ ¬ G.Adj (a i) (b j)
def data {n k : Nat} (a b : Fin k → Fin n) (X : Finset (Cell k)) (f : Fin n → Color) :=
  ∀ i j, (i,j) ∉ X → f (a i) ≠ f (b j)
def Host (k n w : Nat) (unique : Bool) :=
  ∃ (G H : SimpleGraph (Fin n)) (a b c d : Fin k → Fin n) (l r : Fin w → Fin n),
    bank G a b ∧ bank H c d ∧ Function.Injective l ∧ Function.Injective r ∧
    (unique = true → ∀ f g : Fin n → Color, proper G f → proper H g →
      (goodPerm (fun v => f (l v)) (fun v => g (r v))).card ≤ 1) ∧
    ∀ X Y : Finset (Cell k), (∃ f g : Fin n → Color,
      proper G f ∧ proper H g ∧ data a b X f ∧ data c d Y g ∧
      ∀ z, f (l z) ≠ g (r z)) ↔ ∃ u ∈ X, u ∈ Y

theorem host_lower {h n w : Nat} {unique : Bool} (hh : 0 < h) (H : Host (2^h) n w unique) :
    (unique = true → 2*h+3 ≤ w) ∧ 2*h+2 ≤ w := by
  classical
  let k := 2^h
  let e : Fin (k*k) ≃ Cell k := finProdFinEquiv.symm
  obtain ⟨G,H,a,b,c,d,l,r,_,_,_,_,alone,detect⟩ := H
  have lift (i : Fin (k*k)) := (detect {e i} {e i}).mpr ⟨e i, by simp, by simp⟩
  choose f g fg gg fd gd cross using lift
  let x := fun (i : Fin (k*k)) z => f i (l z)
  let y := fun (i : Fin (k*k)) z => g i (r z)
  have sep (i j : Fin (k*k)) : (localSet (x i) (y j)).Nonempty ↔ i = j := by
    constructor
    · rintro ⟨p,hp⟩
      have hcross : ∀ z, perm p (f i (l z)) ≠ g j (r z) := (mem_filter.mp hp).2
      have found := (detect {e i} {e j}).mp
        ⟨fun u => perm p (f i u),g j,fun u v huv => (perm p).injective.ne (fg i u v huv),
          gg j,fun u v huv => (perm p).injective.ne (fd i u v huv),gd j,hcross⟩
      obtain ⟨z,hi,hj⟩ := found
      exact e.injective ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj))
    · rintro rfl
      refine ⟨0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro z
      exact cross i z
  have hk : 1 < k := Nat.one_lt_pow (by omega) (by decide)
  have hk2 : 1 < k*k := by nlinarith
  have hw : 0 < w := by
    by_contra hn
    let i : Fin (k*k) := ⟨0,by omega⟩
    let j : Fin (k*k) := ⟨1,hk2⟩
    have hit : (localSet (x i) (y j)).Nonempty := by
      refine ⟨0,mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩⟩
      have := z.isLt
      omega
    have := congrArg Fin.val ((sep i j).mp hit)
    contradiction
  have kp : k*k = 2^(2*h) := by dsimp [k]; rw [← pow_add]; congr 1; omega
  have mk : 1 < 2^(2*h) := kp ▸ hk2
  constructor
  · intro unique_eq
    have costs (i : Fin (k*k)) : weight (localSet (x i) (y i)) = 6 := by
      have ht := alone unique_eq (f i) (g i) (fg i) (gg i)
      have hl : 0 < (localSet (x i) (y i)).card := card_pos.mpr ((sep i i).mpr rfl)
      have hu : (localSet (x i) (y i)).card ≤ 1 := (good_card (x i) (y i)) ▸ ht
      have sz : (localSet (x i) (y i)).card = 1 := by omega
      simp [weight,sz]
    have bound := rank_budget hw x y sep
    simp only [costs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,kp] at bound
    by_contra hn
    have le : 2^w ≤ 2^(2*h+2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at le
    norm_num at le
    omega
  · have bound := three_per_index hw x y sep
    rw [kp] at bound
    by_contra hn
    have le : 2^w ≤ 2^(2*h+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at le
    omega

end PEqualNP.Outside.L_lib_3348.Address

namespace PEqualNP.Outside.L_lib_3348.Address

open PEqualNP.Outside.L_lib_3348.Rank

inductive Node (h k : Nat)
  | anchor (c : Color)
  | guard (g : Fin 3)
  | bit (s : Bool) (z : Fin h) (b : Bool)
  | flag (s : Bool) (i : Fin k)
  | mid (s : Bool) (i : Fin k)
  | path (s : Bool) (j : Fin (k+1))
  deriving DecidableEq, Fintype

def base : Bool → Color
  | false => 0
  | true => 1
def guardValue (side : Bool) : Fin 3 → Color :=
  if side then ![1,2,2] else ![0,0,1]

theorem base_ne_other : ∀ s, base s ≠ base (!s) := by decide
theorem base_ne_two : ∀ s, base s ≠ 2 := by decide
theorem three_colors : ∀ s (z : Color), z = base s ∨ z = base (!s) ∨ z = 2 := by decide

inductive Edge {h k : Nat} (code : Fin k → Fin h → Bool) (side : Bool) :
    Node h k → Node h k → Prop
  | triangle (a b : Color) (ne : a ≠ b) : Edge code side (.anchor a) (.anchor b)
  | guardPin (g : Fin 3) (c : Color) (ne : c ≠ guardValue side g) :
      Edge code side (.guard g) (.anchor c)
  | flagPin (s i) : Edge code side (.flag s i) (.anchor (base (!s)))
  | bitPin (s z b) : Edge code side (.bit s z b) (.anchor (base s))
  | bitFlip (s z) : Edge code side (.bit s z false) (.bit s z true)
  | address (s i z) : Edge code side (.flag s i) (.bit s z (code i z))
  | pathPin (s j) : Edge code side (.path s j) (.anchor (base s))
  | firstPin (s c) (ne : c ≠ base (!s)) : Edge code side (.path s 0) (.anchor c)
  | lastPin (s c) (ne : c ≠ 2) : Edge code side (.path s (Fin.last k)) (.anchor c)
  | midLeft (s i) : Edge code side (.mid s i) (.path s i.castSucc)
  | midRight (s i) : Edge code side (.mid s i) (.path s i.succ)
  | midFlag (s i) : Edge code side (.mid s i) (.flag s i)

def graph {h k : Nat} (code : Fin k → Fin h → Bool) (side : Bool) :=
  SimpleGraph.fromRel (Edge code side)

theorem distinct_ends {h k} {code : Fin k → Fin h → Bool} {side} {u v : Node h k}
    (e : Edge code side u v) : u ≠ v := by
  cases e <;> simp_all

def respects {h k : Nat} (code : Fin k → Fin h → Bool) (side : Bool) (f : Node h k → Color) :=
  ∀ ⦃u v⦄, Edge code side u v → f u ≠ f v

theorem respects_iff {h k : Nat} (code : Fin k → Fin h → Bool) (side : Bool) (f : Node h k → Color) :
    respects code side f ↔ ∀ u v, (graph code side).Adj u v → f u ≠ f v := by
  constructor
  · intro H _ _ adj
    rcases adj.2 with e | e
    · exact H e
    · exact (H e).symm
  · intro H _ _ e
    exact H _ _ ⟨distinct_ends e,Or.inl e⟩

def pattern (s : Bool) (i : Fin k) (j : Fin (k+1)) : Color :=
  if j.val ≤ i.val then base (!s) else 2

def witness {h k : Nat} (code : Fin k → Fin h → Bool) (side : Bool) (pick : Bool → Fin k) :
    Node h k → Color
  | .anchor c => c
  | .guard g => guardValue side g
  | .bit s z b => if b = code (pick s) z then base (!s) else 2
  | .flag s i => if i = pick s then 2 else base s
  | .mid s i => if i = pick s then base s else if i.val < (pick s).val then 2 else base (!s)
  | .path s j => pattern s (pick s) j

theorem witness_respects {h k : Nat} (code : Fin k → Fin h → Bool) (side : Bool) (pick : Bool → Fin k) :
    respects code side (witness code side pick) := by
  intro u v edge
  cases edge with
  | triangle a b ne => exact ne
  | guardPin g c ne => exact ne.symm
  | flagPin s i =>
    simp only [witness]
    split_ifs
    · exact (base_ne_two _).symm
    · exact base_ne_other _
  | bitPin s z b =>
    simp only [witness]
    split_ifs
    · exact (base_ne_other _).symm
    · exact (base_ne_two _).symm
  | bitFlip s z =>
    cases hbit : code (pick s) z <;> simp [witness,hbit,base_ne_two,Ne.symm (base_ne_two _)]
  | address s i z =>
    by_cases hi : i = pick s
    · subst i
      simp [witness,Ne.symm (base_ne_two _)]
    · simp only [witness,ite_eq_right hi]
      split_ifs
      · exact base_ne_other _
      · exact base_ne_two _
  | pathPin s j =>
    simp only [witness,pattern]
    split_ifs
    · exact (base_ne_other _).symm
    · exact (base_ne_two _).symm
  | firstPin s c ne => simpa [witness,pattern] using ne.symm
  | lastPin s c ne =>
    have hn : ¬ k ≤ (pick s).val := by omega
    simpa [witness,pattern,hn] using ne.symm
  | midLeft s i =>
    simp only [witness,pattern,Fin.val_castSucc]
    split_ifs <;> first | exact base_ne_other _ | exact base_ne_two _ | exact (base_ne_two _).symm |
      (exfalso; apply ‹i ≠ pick s›; apply Fin.ext; omega)
  | midRight s i =>
    simp only [witness,pattern,Fin.val_succ]
    split_ifs <;> first | exact base_ne_other _ | exact base_ne_two _ | exact (base_ne_two _).symm |
      (exfalso; apply ‹i ≠ pick s›; apply Fin.ext; omega)
  | midFlag s i =>
    simp only [witness]
    split_ifs <;> first | exact base_ne_two _ | exact (base_ne_two _).symm | exact (base_ne_other _).symm

end PEqualNP.Outside.L_lib_3348.Address

namespace PEqualNP.Outside.L_lib_3348.Address
open PEqualNP.Outside.L_lib_3348.Rank

theorem palette_of {h k : Nat} {code : Fin k → Fin h → Bool} {side : Bool} {f : Node h k → Color}
    (hf : respects code side f) : ∃ p : Palette, ∀ c, f (.anchor c) = p c := by
  have inj : Function.Injective (fun c => f (.anchor c)) := by
    intro a b eq
    by_contra ne
    exact hf (.triangle a b ne) eq
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩),fun _ => rfl⟩

theorem recolor {h k : Nat} {code : Fin k → Fin h → Bool} {side : Bool} {f : Node h k → Color}
    (hf : respects code side f) (p : Palette) : respects code side (fun v => p (f v)) :=
  fun _ _ edge => p.injective.ne (hf edge)

theorem pinned {h k : Nat} {code : Fin k → Fin h → Bool} {side : Bool} {f : Node h k → Color}
    (hf : respects code side f) (fixed : ∀ c, f (.anchor c) = c)
    {v : Node h k} {c : Color} (pin : ∀ c' ≠ c, Edge code side v (.anchor c')) : f v = c := by
  by_contra ne
  exact hf (pin (f v) ne) (fixed _).symm

theorem two_left : ∀ s (a b m : Color), a ≠ base s → b ≠ base s → m ≠ base s →
    m ≠ a → m ≠ b → a = b := by decide

theorem active {h k : Nat} {code : Fin k → Fin h → Bool} {side : Bool} {f : Node h k → Color}
    (hf : respects code side f) (fixed : ∀ c, f (.anchor c) = c) (s : Bool) :
    ∃ i, f (.flag s i) = 2 := by
  by_contra! hn
  have inactive (i : Fin k) : f (.flag s i) = base s := by
    rcases three_colors s (f (.flag s i)) with ok | other | selected
    · exact ok
    · exact False.elim (hf (.flagPin s i) (other.trans (fixed _).symm))
    · exact False.elim (hn i selected)
  have pathOut (j : Fin (k+1)) : f (.path s j) ≠ base s := by
    rw [← fixed (base s)]
    exact hf (.pathPin s j)
  have step (i : Fin k) : f (.path s i.castSucc) = f (.path s i.succ) := by
    apply two_left s _ _ (f (.mid s i)) (pathOut _) (pathOut _)
    · rw [← inactive i]
      exact hf (.midFlag s i)
    · exact hf (.midLeft s i)
    · exact hf (.midRight s i)
  have same (j : Fin (k+1)) : f (.path s 0) = f (.path s j) :=
    Fin.induction rfl (fun i ih => ih.trans (step i)) j
  have start := pinned hf fixed (fun c hc => Edge.firstPin s c hc)
  have finish := pinned hf fixed (fun c hc => Edge.lastPin s c hc)
  exact base_ne_two (!s) (start.symm.trans ((same _).trans finish))

theorem decoded {h k : Nat} {code : Fin k → Fin h → Bool} {side : Bool} {f : Node h k → Color}
    (hf : respects code side f) (fixed : ∀ c, f (.anchor c) = c) (s : Bool)
    (i : Fin k) (sel : f (.flag s i) = 2) (z : Fin h) (b : Bool) :
    f (.bit s z b) = if b = code i z then base (!s) else 2 := by
  have excl (b : Bool) : f (.bit s z b) ≠ base s := by
    rw [← fixed (base s)]
    exact hf (.bitPin s z b)
  have own : f (.bit s z (code i z)) = base (!s) := by
    rcases three_colors s (f (.bit s z (code i z))) with h | h | h
    · exact False.elim (excl _ h)
    · exact h
    · exact False.elim (hf (.address s i z) (sel.trans h.symm))
  have flip := hf (.bitFlip s z)
  by_cases hb : b = code i z
  · simpa [hb] using own
  · rw [ite_eq_right hb]
    rcases three_colors s (f (.bit s z b)) with h | h | h
    · exact False.elim (excl _ h)
    · cases b <;> cases hv : code i z <;> simp_all
    · exact h

theorem guard_values_align : ∀ p : Fin 6, (∀ g,
    perm p (guardValue false g) ≠ guardValue true g) → ∀ c, perm p c = c := by decide

theorem palette_rigid (p q : Palette) (h : ∀ g, p (guardValue false g) ≠ q (guardValue true g)) :
    p = q := by
  obtain ⟨v,hv⟩ := perm_onto (q.symm * p)
  have Hg (g : Fin 3) : perm v (guardValue false g) ≠ guardValue true g := by
    rw [hv]
    intro eq
    exact h g (q.symm_apply_eq.mp eq)
  apply Equiv.ext
  intro c
  have eq := guard_values_align v Hg c
  rw [hv] at eq
  exact q.symm_apply_eq.mp eq

theorem bits_align : ∀ (s p q : Bool),
    ((if false = p then base (!s) else (2 : Color)) ≠
      (if true = q then base (!s) else (2 : Color))) ↔ p = q := by decide

end PEqualNP.Outside.L_lib_3348.Address

namespace PEqualNP.Outside.L_lib_3348.Address
open PEqualNP.Outside.L_lib_3348.Rank Finset

abbrev Port (h : Nat) := (Bool × Fin h) ⊕ Fin 3

def terminal {k : Nat} (side : Bool) : Port h → Node h k
  | .inl (s,z) => .bit s z side
  | .inr g => .guard g

theorem terminal_injective {h k : Nat} (side : Bool) :
    Function.Injective (terminal (h := h) (k := k) side) := by
  rintro (⟨s,z⟩ | g) (⟨s',z'⟩ | g') <;> simp [terminal]

theorem normal_form {h k : Nat} {code : Fin k → Fin h → Bool} {side : Bool} {f : Node h k → Color}
    (hf : respects code side f) :
    ∃ (p : Palette) (F : Node h k → Color), respects code side F ∧
      (∀ c, F (.anchor c) = c) ∧ ∀ v, f v = p (F v) := by
  obtain ⟨p,hp⟩ := palette_of hf
  exact ⟨p,fun v => p.symm (f v),recolor hf p.symm,fun c => by simp [hp],fun _ => by simp⟩

theorem crossing_palettes {h k : Nat} {code : Fin k → Fin h → Bool} {F G : Node h k → Color}
    (hf : respects code false F) (hg : respects code true G)
    (fa : ∀ c, F (.anchor c) = c) (ga : ∀ c, G (.anchor c) = c) (p q : Palette)
    (cross : ∀ v : Port h, p (F (terminal false v)) ≠ q (G (terminal true v))) : p = q := by
  apply palette_rigid
  intro g
  have a := pinned hf fa (fun c hc => Edge.guardPin g c hc)
  have b := pinned hg ga (fun c hc => Edge.guardPin g c hc)
  simpa only [terminal,a,b] using cross (.inr g)

theorem unique_alignment {h k : Nat} {code : Fin k → Fin h → Bool} {f g : Node h k → Color}
    (hf : respects code false f) (hg : respects code true g) :
    ∀ p q : Palette, (∀ v : Port h, p (f (terminal false v)) ≠ g (terminal true v)) →
      (∀ v : Port h, q (f (terminal false v)) ≠ g (terminal true v)) → p = q := by
  obtain ⟨a,F,hF,fa,fe⟩ := normal_form hf
  obtain ⟨b,G,hG,ga,ge⟩ := normal_form hg
  have align (p : Palette) (work : ∀ v : Port h, p (f (terminal false v)) ≠ g (terminal true v)) :
      p * a = b := by
    apply crossing_palettes hF hG fa ga
    intro v
    simpa only [fe,ge,Equiv.Perm.mul_apply] using work v
  intro p q hp hq
  exact mul_right_cancel ((align p hp).trans (align q hq).symm)

def permits {h k : Nat} (X : Finset (Cell k)) (f : Node h k → Color) :=
  ∀ i j, (i,j) ∉ X → f (.flag false i) ≠ f (.flag true j)

theorem guard_different : ∀ g, guardValue false g ≠ guardValue true g := by decide

theorem node_detect {h k : Nat} (code : Fin k → Fin h → Bool) (inj : Function.Injective code)
    (X Y : Finset (Cell k)) :
    (∃ f g : Node h k → Color, respects code false f ∧ respects code true g ∧ permits X f ∧ permits Y g ∧
      ∀ v : Port h, f (terminal false v) ≠ g (terminal true v)) ↔ ∃ u ∈ X, u ∈ Y := by
  constructor
  · rintro ⟨f,g,hf,hg,fx,gy,cross⟩
    obtain ⟨p,F,hF,fa,fe⟩ := normal_form hf
    obtain ⟨q,G,hG,ga,ge⟩ := normal_form hg
    have align := crossing_palettes hF hG fa ga p q (fun v => by simpa only [← fe,← ge] using cross v)
    subst q
    have cN (v : Port h) : F (terminal false v) ≠ G (terminal true v) := by
      have hc := cross v
      rw [fe,ge] at hc
      exact fun e => hc (congrArg p e)
    choose u hu using active hF fa
    choose v hv using active hG ga
    have same (s : Bool) : u s = v s := by
      apply inj
      funext z
      apply (bits_align s _ _).mp
      simpa only [terminal,decoded hF fa s (u s) (hu s),decoded hG ga s (v s) (hv s)]
        using cN (.inl (s,z))
    refine ⟨(u false,u true),?_,?_⟩
    · by_contra hx
      have neq := fx _ _ hx
      exact neq (by rw [fe,fe,hu,hu])
    · rw [same false,same true]
      by_contra hy
      have neq := gy _ _ hy
      exact neq (by rw [ge,ge,hv,hv])
  · rintro ⟨⟨i,j⟩,hx,hy⟩
    let pick : Bool → Fin k := fun s => if s then j else i
    have allow (Z : Finset (Cell k)) (hz : (i,j) ∈ Z) (side : Bool) : permits Z (witness code side pick) := by
      intro a b absent
      by_cases ha : a = i <;> by_cases hb : b = j <;> simp_all [witness,pick,base]
    refine ⟨witness code false pick,witness code true pick,witness_respects _ _ _,witness_respects _ _ _,
      allow X hx false,allow Y hy true,?_⟩
    rintro (⟨s,z⟩ | g)
    · exact (bits_align s _ _).mpr rfl
    · exact guard_different g

end PEqualNP.Outside.L_lib_3348.Address

namespace PEqualNP.Outside.L_lib_3348.Address
open PEqualNP.Outside.L_lib_3348.Rank Finset

abbrev NodeCode (h k : Nat) :=
  Color ⊕ Fin 3 ⊕ (Bool × Fin h × Bool) ⊕ (Bool × Fin k) ⊕ (Bool × Fin k) ⊕ (Bool × Fin (k+1))

def encodeNode {h k : Nat} : Node h k → NodeCode h k
  | .anchor c => .inl c
  | .guard g => .inr (.inl g)
  | .bit s z b => .inr (.inr (.inl (s,z,b)))
  | .flag s i => .inr (.inr (.inr (.inl (s,i))))
  | .mid s i => .inr (.inr (.inr (.inr (.inl (s,i)))))
  | .path s j => .inr (.inr (.inr (.inr (.inr (s,j)))))

theorem encode_inj {h k : Nat} : Function.Injective (@encodeNode h k) := by
  intro a b
  cases a <;> cases b <;> simp [encodeNode]

theorem vertex_count (h : Nat) : Fintype.card (Node h (2^h)) ≤ 18*2^h := by
  have hb := Fintype.card_le_of_injective _ (@encode_inj h (2^h))
  have hp := Nat.lt_two_pow_self (n := h)
  simp [NodeCode] at hb
  omega

theorem reindex_proper {h k n : Nat} (v : Node h k ≃ Fin n) (code : Fin k → Fin h → Bool)
    (s : Bool) (f : Fin n → Color) :
    proper ((graph code s).comap v.symm) f ↔ respects code s (fun u => f (v u)) := by
  rw [respects_iff]
  constructor
  · intro hp a b hab
    apply hp
    simpa using hab
  · intro hp a b hab
    simpa using hp (v.symm a) (v.symm b) hab

theorem make_host (h : Nat) : ∃ n, n ≤ 18*2^h ∧ Host (2^h) n (2*h+3) true := by
  classical
  let k := 2^h
  let code : Fin k ≃ (Fin h → Bool) := Fintype.equivOfCardEq (by simp [k])
  let n := Fintype.card (Node h k)
  let v : Node h k ≃ Fin n := Fintype.equivFin _
  let port : Fin (2*h+3) ≃ Port h := Fintype.equivOfCardEq (by simp [Port])
  let shore := fun (s : Bool) => (graph code s).comap v.symm
  let flags := fun (s : Bool) (i : Fin k) => v (.flag s i)
  let wire := fun (s : Bool) (i : Fin (2*h+3)) => v (terminal s (port i))
  have banked (s : Bool) : bank (shore s) (flags false) (flags true) := by
    have inj (b : Bool) : Function.Injective (flags b) := fun i j eq => by
      have := v.injective eq
      simpa using this
    refine ⟨inj _,inj _,fun i j => ⟨fun eq => ?_,?_⟩⟩
    · have impossible : Node.flag (h := h) false i = Node.flag true j := v.injective eq
      cases impossible
    · intro adj
      have e : (graph code s).Adj (.flag false i) (.flag true j) := by simpa [shore,flags] using adj
      rcases e.2 with H | H <;> cases H
  have wires (s : Bool) : Function.Injective (wire s) :=
    v.injective.comp ((terminal_injective s).comp port.injective)
  refine ⟨n,vertex_count h,shore false,shore true,flags false,flags true,flags false,flags true,
    wire false,wire true,banked false,banked true,wires false,wires true,?_,?_⟩
  · intro _ f g hf hg
    apply card_le_one.mpr
    intro p hp q hq
    apply unique_alignment ((reindex_proper v code false f).mp hf) ((reindex_proper v code true g).mp hg) p q
    · intro u
      obtain ⟨i,rfl⟩ := port.surjective u
      exact (mem_filter.mp hp).2 i
    · intro u
      obtain ⟨i,rfl⟩ := port.surjective u
      exact (mem_filter.mp hq).2 i
  · intro X Y
    constructor
    · rintro ⟨f,g,hf,hg,fx,gy,cross⟩
      apply (node_detect code code.injective X Y).mp
      refine ⟨_,_,(reindex_proper v code false f).mp hf,(reindex_proper v code true g).mp hg,fx,gy,?_⟩
      intro u
      obtain ⟨i,rfl⟩ := port.surjective u
      exact cross i
    · intro ok
      obtain ⟨F,G,hF,hG,fX,gY,ports⟩ := (node_detect code code.injective X Y).mpr ok
      refine ⟨fun a => F (v.symm a),fun a => G (v.symm a),
        (reindex_proper v code false _).mpr (by simpa using hF),
        (reindex_proper v code true _).mpr (by simpa using hG),?_,?_,?_⟩
      · simpa [data,flags,permits] using fX
      · simpa [data,flags,permits] using gY
      · intro i
        simpa [wire] using ports (port i)

end PEqualNP.Outside.L_lib_3348.Address

set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_lib_3348 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ C : Nat, ∀ h : Nat, 0 < h →
  let K := 2^h
  let I := Fin K × Fin K
  let host := fun (n w : Nat) (unique : Bool) =>
    let V := Fin n
    let proper := fun (G : SimpleGraph V) (f : V → Fin 3) => ∀ u v, G.Adj u v → f u ≠ f v
    let bank := fun (G : SimpleGraph V) (a b : Fin K → V) =>
      Function.Injective a ∧ Function.Injective b ∧ ∀ i j, a i ≠ b j ∧ ¬ G.Adj (a i) (b j)
    let data := fun (a b : Fin K → V) (X : Finset I) (f : V → Fin 3) =>
      ∀ i j, (i,j) ∉ X → f (a i) ≠ f (b j)
    ∃ (G H : SimpleGraph V) (a b c d : Fin K → V) (l r : Fin w → V),
      bank G a b ∧ bank H c d ∧ Function.Injective l ∧ Function.Injective r ∧
      (unique = true → ∀ f g : V → Fin 3, proper G f → proper H g →
        ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter
          (fun p => ∀ i, p (f (l i)) ≠ g (r i))).card ≤ 1) ∧
      ∀ X Y : Finset I, (∃ f g : V → Fin 3,
        proper G f ∧ proper H g ∧ data a b X f ∧ data c d Y g ∧
        ∀ i, f (l i) ≠ g (r i)) ↔ ∃ u ∈ X, u ∈ Y
  (∃ n, n ≤ C*K ∧ host n (2*h+3) true) ∧
    (∀ n w, host n w true → 2*h+3 ≤ w) ∧
    (∀ n w, host n w false → 2*h+2 ≤ w)) := by
  classical
  refine ⟨18,?_⟩
  intro h hh k I raw
  have equiv (n w : Nat) (u : Bool) : raw n w u ↔ PEqualNP.Outside.L_lib_3348.Address.Host k n w u := by
    constructor
    · rintro ⟨G,H,a,b,c,d,l,r,ab,cd,li,ri,unique,tests⟩
      refine ⟨G,H,a,b,c,d,l,r,ab,cd,li,ri,?_,tests⟩
      intro e f g hf hg
      have one := unique e f g hf hg
      convert one using 1
      apply congrArg Finset.card
      ext p
      simp only [PEqualNP.Outside.L_lib_3348.Rank.goodPerm,Finset.mem_filter,Finset.mem_univ,true_and]
    · rintro ⟨G,H,a,b,c,d,l,r,ab,cd,li,ri,unique,tests⟩
      refine ⟨G,H,a,b,c,d,l,r,ab,cd,li,ri,?_,tests⟩
      intro e f g hf hg
      have one := unique e f g hf hg
      convert one using 1
      apply congrArg Finset.card
      ext p
      simp only [PEqualNP.Outside.L_lib_3348.Rank.goodPerm,Finset.mem_filter,Finset.mem_univ,true_and]
  obtain ⟨n,size,made⟩ := PEqualNP.Outside.L_lib_3348.Address.make_host h
  exact ⟨⟨n,size,(equiv _ _ _).mpr made⟩,
    fun n w instance' => (PEqualNP.Outside.L_lib_3348.Address.host_lower hh ((equiv n w true).mp instance')).1 rfl,
    fun n w instance' => (PEqualNP.Outside.L_lib_3348.Address.host_lower hh ((equiv n w false).mp instance')).2⟩
