import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28559_aux

abbrev Cl := Finset (ℕ × Bool)
abbrev Rows := Finset (Fin 98)

def graph := (List.range (7*14)).map fun (v : ℕ) =>
  ((v / 14) * 14 + (v % 14 + 1) % 14) ::
    ((if (v % 14) % 2 = 0 ∧ v / 14 + 1 < 7 then [v + 14] else []) ++
     (if (v % 14) % 2 = 1 ∧ 1 ≤ v / 14 then [v - 14] else []))

def tail (i : Fin 98) : Finset ℕ := (graph.getD i []).toFinset
def supp (i : Fin 98) : Finset ℕ := insert (i:ℕ) (tail i)
def units (a : ℕ → Bool) := a 0 = true ∧ a 7 = false
def rowOK (a : ℕ → Bool) (i : Fin 98) := ∃ y ∈ tail i, a y = a i
def models (a : ℕ → Bool) (S : Rows) := units a ∧ ∀ i ∈ S, rowOK a i
def satCl (a : ℕ → Bool) (C : Cl) := ∃ p ∈ C, a p.1 = p.2
def entails (S : Rows) (C : Cl) := ∀ a, models a S → satCl a C

def Viol (S : Rows) := (S.biUnion supp \ {0,7}).card < S.card + 5

def Gap (S : Rows) := ∃ e : Fin 7, ∀ i ∈ S, i.val / 14 ≠ e.val
def small (C : Cl) := ∃ S : Rows, Viol S ∧ Gap S ∧ entails S C

def masks : List ℕ := [316912650057057350374175801215, 316912650057057350374171606655, 316912650057057350282899389953, 316912650057033345837928914951, 316912650056949257385529548831, 316912648286061826309412593695, 316883634066391075209219645471]
def model (e : Fin 7) (x : ℕ) : Bool := (masks.getD e.val 0).testBit x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem modelCheck : ∀ e : Fin 7, units (model e) ∧
    ∀ i : Fin 98, i.val / 14 ≠ e.val → rowOK (model e) i := by
  unfold units rowOK
  have htail (i : Fin 98) : tail i =
      (((i.val / 14 * 14 + (i.val % 14 + 1) % 14) ::
      ((if i.val % 14 % 2 = 0 ∧ i.val / 14 + 1 < 7 then [i.val + 14] else []) ++
       (if i.val % 14 % 2 = 1 ∧ 1 ≤ i.val / 14 then [i.val - 14] else [])))).toFinset := by
    simp [tail, graph, List.getD_eq_getElem?_getD, i.isLt]
  simp_rw [htail]
  decide +kernel

theorem sourceModel (S : Rows) (hg : Gap S) : ∃ a, models a S := by
  obtain ⟨e, he⟩ := hg
  exact ⟨model e, (modelCheck e).1, fun i hi => (modelCheck e).2 i (he i hi)⟩

theorem consequence (S T : Rows) (A B : Cl) (x : ℕ)
    (ha : entails S A) (hb : entails T B) :
    entails (S ∪ T) (A.erase (x,true) ∪ B.erase (x,false)) := by
  intro a h
  have l := ha a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩
  have r := hb a ⟨h.1, fun i hi => h.2 i (Finset.mem_union_right _ hi)⟩
  cases hx : a x with
  | false =>
    obtain ⟨p,hp,he⟩ := l
    exact ⟨p, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩
  | true =>
    obtain ⟨p,hp,he⟩ := r
    exact ⟨p, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by rintro rfl; simp_all, hp⟩), he⟩

def Peel := ∀ (S : Rows) (P : Finset ℕ), S.Nonempty → S.card ≤ (S.biUnion supp \ P).card →
    ∃ T : Rows, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → ℕ, Function.Injective m ∧
      ∀ i : T, m i ∈ supp i ∧ m i ∉ P ∧ ∀ j ∈ S \ T, m i ∉ supp j

def Repair := ∀ (T : Rows) (m : T → ℕ), Function.Injective m → (∀ i : T, m i ∈ supp i) →
  ∀ a : ℕ → Bool, ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range m → b x = a x) ∧ ∀ i ∈ T, rowOK b i

def Star := ∀ S T U : Rows, Viol S → Gap S → Viol T → Gap T → Viol U → U ⊆ S ∪ T → Gap U

theorem compress (peel : Peel) (repair : Repair) (star : Star)
    (S T : Rows) (C : Cl) (hwidth : C.card ≤ 5) (hS : Viol S ∧ Gap S) (hT : Viol T ∧ Gap T)
    (h : entails (S ∪ T) C) : small C := by
  classical
  let pool := (S ∪ T).powerset.filter (fun X => entails X C)
  have hST : S ∪ T ∈ pool := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, h⟩
  obtain ⟨U,hU,hmin⟩ := Finset.exists_min_image pool Finset.card ⟨_,hST⟩
  have hu := (Finset.mem_filter.mp hU).2
  have sub : U ⊆ S ∪ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  have viol : Viol U := by
    by_contra hv
    have hv' : U.card + 5 ≤ (U.biUnion supp \ {0,7}).card := by
      unfold Viol at hv
      omega
    have ne : U.Nonempty := by
      rcases U.eq_empty_or_nonempty with h0 | h0
      · rw [h0] at hv'
        simp at hv'
      · exact h0
    let V := C.image Prod.fst
    let P : Finset ℕ := {0,7} ∪ V
    have hvc : V.card ≤ 5 := Finset.card_image_le.trans hwidth
    have bound : U.card ≤ (U.biUnion supp \ P).card := by
      have eqn : U.biUnion supp \ P = (U.biUnion supp \ {0,7}) \ V := by ext; simp [P]; tauto
      rw [eqn]
      have := Finset.le_card_sdiff V (U.biUnion supp \ {0,7})
      omega
    obtain ⟨T',ht,htU,m,hm,hmate⟩ := peel U P ne bound
    have keep : entails (U \ T') C := by
      intro a ha
      obtain ⟨b,hfix,hgood⟩ := repair T' m hm (fun i => (hmate i).1) a
      have fixed (x : ℕ) (hx : x ∈ P) : b x = a x := hfix _ (by
        rintro ⟨i,rfl⟩
        exact (hmate i).2.1 hx)
      have keepRow (j : Fin 98) (hj : j ∈ U \ T') (y : ℕ) (hy : y ∈ supp j) : b y = a y := by
        apply hfix
        rintro ⟨i,rfl⟩
        exact (hmate i).2.2 j hj hy
      have modB : models b U := by
        refine ⟨⟨(fixed 0 (by simp [P])).trans ha.1.1, (fixed 7 (by simp [P])).trans ha.1.2⟩,?_⟩
        intro j hj
        by_cases jt : j ∈ T'
        · exact hgood j jt
        · have hj' := Finset.mem_sdiff.mpr ⟨hj,jt⟩
          obtain ⟨y,hy,hey⟩ := ha.2 j hj'
          exact ⟨y,hy,(keepRow j hj' y (Finset.mem_insert_of_mem hy)).trans
            (hey.trans (keepRow j hj' j (Finset.mem_insert_self ..)).symm)⟩
      obtain ⟨p,hp,he⟩ := hu b modB
      exact ⟨p,hp,(fixed p.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))).symm.trans he⟩
    have hp : U \ T' ∈ pool := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans sub), keep⟩
    have hle := hmin _ hp
    have hlt : (U \ T').card < U.card := by
      rw [Finset.card_sdiff_of_subset htU]
      have := Finset.card_pos.mpr ht
      have := Finset.card_le_card htU
      omega
    omega
  exact ⟨U, viol, star S T U hS.1 hS.2 hT.1 hT.2 viol sub, hu⟩

def inputList : List Cl :=
  ([{(0,true)}, {(7,false)}] : List Cl) ++
    (List.range graph.length).map (fun w =>
      insert (w,false) ((graph.getD w []).toFinset.image (fun y => (y,true)))) ++
    (List.range graph.length).map (fun w =>
      insert (w,true) ((graph.getD w []).toFinset.image (fun y => (y,false))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem suppCard : ∀ i : Fin 98, (supp i).card ≤ 3 := by
  decide +kernel

theorem smallSingle (i : Fin 98) : Viol {i} ∧ Gap {i} := by
  constructor
  · have h := suppCard i
    have h2 : (({i} : Rows).biUnion supp \ {0,7}).card ≤ (supp i).card := by
      rw [Finset.singleton_biUnion]
      exact Finset.card_le_card Finset.sdiff_subset
    simp only [Viol, Finset.card_singleton]
    omega
  · by_cases h : i.val / 14 = 0
    · refine ⟨1, fun j hj => ?_⟩
      rw [Finset.mem_singleton.mp hj]
      change i.val / 14 ≠ 1
      omega
    · refine ⟨0, fun j hj => ?_⟩
      rw [Finset.mem_singleton.mp hj]
      exact h

theorem smallEmpty : Viol ∅ ∧ Gap ∅ :=
  ⟨by simp [Viol], ⟨0, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩

theorem small_inputs : ∀ D ∈ inputList, small D := by
  intro D hd
  simp only [inputList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hd
  have gl : graph.length = 98 := by simp [graph]
  rcases hd with ((rfl | rfl) | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
  · exact ⟨∅, smallEmpty.1, smallEmpty.2, fun a h => ⟨(0,true), by simp, h.1.1⟩⟩
  · exact ⟨∅, smallEmpty.1, smallEmpty.2, fun a h => ⟨(7,false), by simp, h.1.2⟩⟩
  · let i : Fin 98 := ⟨w, by omega⟩
    refine ⟨{i}, (smallSingle i).1, (smallSingle i).2, ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | false => exact ⟨(w,false), Finset.mem_insert_self .., hw'⟩
    | true => exact ⟨(y,true), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩
  · let i : Fin 98 := ⟨w, by omega⟩
    refine ⟨{i}, (smallSingle i).1, (smallSingle i).2, ?_⟩
    intro a h
    obtain ⟨y, hy, ey⟩ := h.2 i (by simp)
    cases hw' : a w with
    | true => exact ⟨(w,true), Finset.mem_insert_self .., hw'⟩
    | false => exact ⟨(y,false), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), ey.trans hw'⟩

theorem finish (peel : Peel) (repair : Repair) (star : Star) :
    ¬ (∀ R : Cl → Prop, (∀ D ∈ inputList, R D) →
      (∀ (C1 C2 : Cl) (x : ℕ), R C1 → R C2 → (x,true) ∈ C1 → (x,false) ∈ C2 →
        (¬ ∃ y : ℕ, (y,true) ∈ C1.erase (x,true) ∪ C2.erase (x,false) ∧
          (y,false) ∈ C1.erase (x,true) ∪ C2.erase (x,false)) →
        (C1.erase (x,true) ∪ C2.erase (x,false)).card ≤ 5 →
        R (C1.erase (x,true) ∪ C2.erase (x,false))) → R ∅) := by
  intro der
  have h := der small small_inputs (by
    rintro A B x ⟨S,hs,gs,ha⟩ ⟨T,ht,gt,hb⟩ _ _ _ hw
    exact compress peel repair star S T _ hw ⟨hs,gs⟩ ⟨ht,gt⟩ (consequence S T A B x ha hb))
  obtain ⟨S,_,gs,he⟩ := h
  obtain ⟨a,ha⟩ := sourceModel S gs
  obtain ⟨p,hp,_⟩ := he a ha
  exact Finset.notMem_empty p hp

theorem peelRows {ι V : Type*} [DecidableEq ι] [DecidableEq V]
    (S : Finset ι) (N : ι → Finset V) (P : Finset V)
    (hne : S.Nonempty) (hs : S.card ≤ (S.biUnion N \ P).card) :
    ∃ T : Finset ι, T.Nonempty ∧ T ⊆ S ∧ ∃ m : T → V,
      Function.Injective m ∧ ∀ i : T, m i ∈ N i ∧ m i ∉ P ∧
        ∀ j ∈ S \ T, m i ∉ N j := by
  classical
  let U (A : Finset ι) := A.biUnion N \ P
  let deficit (A : Finset ι) : ℤ := (A.card : ℤ) - ((U A).card : ℤ)
  let proper := S.powerset.filter (· ≠ S)
  have he : ∅ ∈ proper := by simp [proper, hne.ne_empty.symm]
  obtain ⟨A, ha, hmax⟩ := proper.exists_max_image deficit ⟨∅, he⟩
  obtain ⟨haS', hne'⟩ := Finset.mem_filter.mp ha
  have haS := Finset.mem_powerset.mp haS'
  have hmax' (B : Finset ι) (hB : B ⊆ S) : deficit B ≤ deficit A := by
    by_cases e : B = S
    · subst B
      have h0 := hmax ∅ he
      have : deficit ∅ = 0 := by simp [deficit, U]
      have : deficit S ≤ 0 := by dsimp [deficit, U]; omega
      omega
    · exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, e⟩)
  let T := S \ A
  have ht : T.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    exact fun h => hne' (Finset.Subset.antisymm haS h)
  let Q (i : T) := (N i \ P) \ U A
  have hall (X : Finset T) : X.card ≤ (X.biUnion Q).card := by
    let B := X.image Subtype.val
    have hb : B ⊆ T := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ hi h => (Finset.mem_sdiff.mp (hb h)).2 hi
    have hsB : A ∪ B ⊆ S := Finset.union_subset haS (fun _ h => (Finset.mem_sdiff.mp (hb h)).1)
    have hr := hmax' (A ∪ B) hsB
    have hc := Finset.card_union_of_disjoint hdisj
    have hcb : B.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hu : U A ⊆ U (A ∪ B) := by
      intro v hv
      obtain ⟨hh,hp⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hh
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_union_left _ hj,hv⟩,hp⟩
    have hdiff : U (A ∪ B) \ U A = X.biUnion Q := by
      ext v
      simp only [U, Q, B, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image]
      aesop
    have hadd := Finset.card_sdiff_add_card_eq_card hu
    rw [hdiff] at hadd
    dsimp only [deficit] at hr
    omega
  obtain ⟨m,hm,hq⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' Q).mp hall
  refine ⟨T, ht, Finset.sdiff_subset, m, hm, ?_⟩
  intro i
  obtain ⟨hp, ha⟩ := Finset.mem_sdiff.mp (hq i)
  obtain ⟨hn,hp⟩ := Finset.mem_sdiff.mp hp
  refine ⟨hn,hp,?_⟩
  intro j hj hv
  have hjA : j ∈ A := by
    obtain ⟨hjS,hjt⟩ := Finset.mem_sdiff.mp hj
    by_contra h
    exact hjt (Finset.mem_sdiff.mpr ⟨hjS,h⟩)
  exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j,hjA,hv⟩,hp⟩)

theorem repair {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (head : ι → ℕ) (tail : ι → Finset ℕ)
    (nonempty : ∀ i ∈ T, (tail i).Nonempty)
    (f : T → ℕ) (inj : Function.Injective f)
    (incident : ∀ i : T, f i ∈ insert (head i) (tail i)) (a : ℕ → Bool) :
    ∃ b : ℕ → Bool, (∀ x, x ∉ Set.range f → b x = a x) ∧
      ∀ i ∈ T, ∃ y ∈ tail i, b y = b (head i) := by
  classical
  let neighbor (i : T) := (nonempty i i.property).choose
  let dest (i : T) := if f i = head i then neighbor i else head i
  let step (x : ℕ) := if h : x ∈ Set.range f then dest h.choose else x
  have atMate (i : T) : step (f i) = dest i := by
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    simp only [step, dite_eq_left h]
    rw [inj h.choose_spec]
  let good (x : ℕ) := ∃ n : ℕ, step^[n] x ∉ Set.range f ∧ a (step^[n] x) = true
  let b (x : ℕ) := decide (good x)
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    have eqstep : step x = x := dite_eq_right hx
    have eqiter (n : ℕ) : step^[n] x = x := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, eqstep, ih]
    have hgood : good x ↔ a x = true := by
      constructor
      · rintro ⟨n, _, h⟩
        simpa only [eqiter] using h
      · exact fun h => ⟨0, hx, h⟩
    simp [b, hgood]
  · have same (i : T) : b (f i) = b (dest i) := by
      rw [← atMate]
      suffices good (f i) ↔ good (step (f i)) by simp only [b, this]
      constructor
      · rintro ⟨n, hn, ha⟩
        cases n with
        | zero => exact False.elim (hn ⟨i, rfl⟩)
        | succ n => exact ⟨n, hn, ha⟩
      · rintro ⟨n, hn, ha⟩
        exact ⟨n+1, hn, ha⟩
    intro row hr
    let i : T := ⟨row, hr⟩
    rcases eq_or_ne (f i) (head i) with h | h
    · refine ⟨neighbor i, (nonempty i i.property).choose_spec, ?_⟩
      simpa only [dest, ite_eq_left h, h] using (same i).symm
    · refine ⟨f i, (Finset.mem_insert.mp (incident i)).resolve_left h, ?_⟩
      simpa only [dest, ite_eq_right h] using same i

def east (c : Fin 14) : Fin 14 := ⟨(c.val+1) % 14, by omega⟩

theorem eastInj : Function.Injective east := by
  intro x y h
  apply Fin.ext
  have := congrArg Fin.val h
  simp [east] at this
  omega

theorem rowUniform (S B : Finset (Fin 14)) (f : Fin 14 → Fin 14)
    (reach : ∀ c d, ∃ n : Fin 14, f^[n.val] c = d)
    (closed : ∀ c ∈ S, f c ∈ S ∪ B) (hB : B.card = 0) :
    S = ∅ ∨ S = Finset.univ := by
  rcases S.eq_empty_or_nonempty with h | ⟨c, hc⟩
  · exact Or.inl h
  right
  have step (x : Fin 14) (hx : x ∈ S) : f x ∈ S := by
    simpa only [Finset.card_eq_zero.mp hB, Finset.union_empty] using closed x hx
  have steps (n : ℕ) : f^[n] c ∈ S := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  apply Finset.eq_univ_of_forall
  intro d
  obtain ⟨n, rfl⟩ := reach c d
  exact steps n.val

def atCell (r : Fin 7) (c : Fin 14) : Fin 98 := finProdFinEquiv (r,c)

def rowSlice (S : Rows) (r : Fin 7) : Finset (Fin 14) :=
  Finset.univ.filter (fun c => atCell r c ∈ S)

set_option maxRecDepth 10000 in
theorem rowSliceSum (S : Rows) : (∑ r, (rowSlice S r).card) = S.card := by
  let f (i : Fin 98) := if i ∈ S then 1 else 0
  have h : (∑ x : Fin 7 × Fin 14, f (finProdFinEquiv x)) = ∑ i, f i :=
    Equiv.sum_comp (finProdFinEquiv (m := 7) (n := 14)) f
  rw [Fintype.sum_prod_type] at h
  simp [f] at h
  exact h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cellIncidence :
    (∀ r c, (atCell r (east c)).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 7) (c : Fin 14), s.val = r.val+1 → c.val % 2=0 →
      (atCell s c).val ∈ supp (atCell r c)) ∧
    (∀ (r s : Fin 7) (c : Fin 14), s.val = r.val+1 → c.val % 2=1 →
      (atCell r c).val ∈ supp (atCell s c)) := by
  decide

def Ev : Finset (Fin 14) := Finset.univ.filter (fun c => c.val % 2 = 0)
def Od : Finset (Fin 14) := Finset.univ.filter (fun c => c.val % 2 = 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem eastFacts : (∀ c : Fin 14, c ∈ Od → east c ∈ Ev) ∧ (∀ c : Fin 14, c ∈ Ev → east c ∈ Od) ∧
    (∀ c d : Fin 14, ∃ n : Fin 14, east^[n.val] c = d) ∧ Ev.card = 7 ∧ Od.card = 7 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cellFacts :
    (∀ (r : Fin 7) (c : Fin 14), (atCell r c).val / 14 = r.val) ∧
    (∀ (i : Fin 98) (r : Fin 7), i.val / 14 = r.val → ∃ c, atCell r c = i) ∧
    (∀ j : Fin 98, 0 ∈ supp j → ∃ c, j = atCell 0 c) ∧
    (∀ j : Fin 98, 7 ∈ supp j → (∃ c, j = atCell 0 c) ∨ (∃ c, c ∈ Od ∧ j = atCell 1 c)) := by
  decide +kernel

def nb (X : Rows) : Rows := Finset.univ.filter (fun i => i.val ∈ X.biUnion supp)
def bd (X : Rows) : Rows := nb X \ X
def pOf (X : Rows) (r : Fin 7) : ℕ := (rowSlice X r ∩ Ev).card
def qOf (X : Rows) (r : Fin 7) : ℕ := (rowSlice X r ∩ Od).card
def sOf (X : Rows) (v : ℕ) : ℕ := if v ∈ X.biUnion supp then 1 else 0

theorem subNb (X : Rows) : X ⊆ nb X := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨i, hi, Finset.mem_insert_self ..⟩⟩

theorem stepIn (X : Rows) {v w : Fin 98} (hv : v ∈ X) (hw : w.val ∈ supp v) :
    w ∈ X ∨ w ∈ bd X := by
  by_cases h : w ∈ X
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨v,hv,hw⟩⟩, h⟩)

theorem memSlice (X : Rows) (r : Fin 7) (c : Fin 14) : c ∈ rowSlice X r ↔ atCell r c ∈ X := by
  simp [rowSlice]

theorem sliceSplit (A : Finset (Fin 14)) : (A ∩ Ev).card + (A ∩ Od).card = A.card := by
  have h : A ∩ Od = A \ Ev := by
    ext c
    simp only [Od, Ev, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  rw [h, Nat.add_comm, Finset.card_sdiff_add_card_inter]

theorem mapCount (S S' B' P P' : Finset (Fin 14)) (f : Fin 14 → Fin 14)
    (inj : Function.Injective f)
    (h : ∀ c ∈ P, c ∈ S → f c ∈ P' ∧ (f c ∈ S' ∨ f c ∈ B')) :
    (S ∩ P).card ≤ (S' ∩ P').card + (B' ∩ P').card := by
  have sub : (S ∩ P).image f ⊆ (S' ∩ P') ∪ (B' ∩ P') := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hs, hp⟩ := Finset.mem_inter.mp hc
    obtain ⟨h1, h2⟩ := h c hp hs
    rcases h2 with h2 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, h1⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rwa [Finset.card_image_of_injective _ inj] at bound

theorem splitTwo (X : Rows) :
    (X.biUnion supp).card ≤ (X.biUnion supp \ {0,7}).card + sOf X 0 + sOf X 7 := by
  have h : X.biUnion supp ⊆ (X.biUnion supp \ {0,7}) ∪
      ((if 0 ∈ X.biUnion supp then {0} else ∅) ∪ (if 7 ∈ X.biUnion supp then {7} else ∅)) := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0
      simp [hx]
    · by_cases h7 : x = 7
      · subst h7
        simp [hx]
      · simp [hx, h0, h7]
  have c0 : (if 0 ∈ X.biUnion supp then ({0} : Finset ℕ) else ∅).card = sOf X 0 := by
    unfold sOf
    split_ifs <;> simp
  have c7 : (if 7 ∈ X.biUnion supp then ({7} : Finset ℕ) else ∅).card = sOf X 7 := by
    unfold sOf
    split_ifs <;> simp
  have h1 := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (if 0 ∈ X.biUnion supp then ({0} : Finset ℕ) else ∅)
    (if 7 ∈ X.biUnion supp then ({7} : Finset ℕ) else ∅)
  omega

structure Prof (p q a c : Fin 7 → ℕ) (ss st : ℕ) : Prop where
  h1 : ∀ i, q i ≤ p i + a i
  h2 : ∀ i, p i ≤ q i + c i
  capP : ∀ i, p i + a i ≤ 7
  capQ : ∀ i, q i + c i ≤ 7
  v1 : ∀ i j : Fin 7, j.val = i.val + 1 → p i ≤ p j + a j
  v2 : ∀ i j : Fin 7, j.val = i.val + 1 → q j ≤ q i + c i
  ring : ∀ i, a i + c i = 0 → p i + q i = 0 ∨ p i + q i = 14
  ss1 : ss ≤ 1
  st1 : st ≤ 1
  ssR : ss ≤ p 0 + q 0
  stR : st ≤ p 0 + q 0 + q 1
  viol : ∑ i, (a i + c i) ≤ 4 + ss + st

theorem profOf (X : Rows) (hv : Viol X) :
    Prof (pOf X) (qOf X) (pOf (bd X)) (qOf (bd X)) (sOf X 0) (sOf X 7) := by
  have hor (r : Fin 7) (c : Fin 14) (hc : c ∈ rowSlice X r) :
      east c ∈ rowSlice X r ∨ east c ∈ rowSlice (bd X) r := by
    simp only [memSlice] at hc ⊢
    exact stepIn X hc (cellIncidence.1 r c)
  have up (r s : Fin 7) (hrs : s.val = r.val + 1) (c : Fin 14) (hp : c ∈ Ev)
      (hc : c ∈ rowSlice X r) : c ∈ rowSlice X s ∨ c ∈ rowSlice (bd X) s := by
    simp only [memSlice] at hc ⊢
    exact stepIn X hc (cellIncidence.2.1 r s c hrs (by simpa [Ev] using hp))
  have down (r s : Fin 7) (hrs : s.val = r.val + 1) (c : Fin 14) (hp : c ∈ Od)
      (hc : c ∈ rowSlice X s) : c ∈ rowSlice X r ∨ c ∈ rowSlice (bd X) r := by
    simp only [memSlice] at hc ⊢
    exact stepIn X hc (cellIncidence.2.2 r s c hrs (by simpa [Od] using hp))
  have disj (r : Fin 7) : Disjoint (rowSlice X r) (rowSlice (bd X) r) := by
    apply Finset.disjoint_left.mpr
    intro c hc hb
    simp only [memSlice] at hc hb
    exact (Finset.mem_sdiff.mp hb).2 hc
  have cap (r : Fin 7) (P : Finset (Fin 14)) (hP : P.card = 7) :
      (rowSlice X r ∩ P).card + (rowSlice (bd X) r ∩ P).card ≤ 7 := by
    have hd : Disjoint (rowSlice X r ∩ P) (rowSlice (bd X) r ∩ P) :=
      (disj r).mono Finset.inter_subset_left Finset.inter_subset_left
    have hsub : (rowSlice X r ∩ P) ∪ (rowSlice (bd X) r ∩ P) ⊆ P :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hP] at hcard
    exact hcard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mapCount _ _ _ Od Ev east eastInj (fun c hp hc => ⟨eastFacts.1 c hp, hor i c hc⟩)
  · intro i
    exact mapCount _ _ _ Ev Od east eastInj (fun c hp hc => ⟨eastFacts.2.1 c hp, hor i c hc⟩)
  · intro i
    exact cap i Ev eastFacts.2.2.2.1
  · intro i
    exact cap i Od eastFacts.2.2.2.2
  · intro i j hij
    exact mapCount _ _ _ Ev Ev id Function.injective_id
      (fun c hp hc => ⟨hp, up i j hij c hp hc⟩)
  · intro i j hij
    exact mapCount _ _ _ Od Od id Function.injective_id
      (fun c hp hc => ⟨hp, down i j hij c hp hc⟩)
  · intro i hb
    have hB : (rowSlice (bd X) i).card = 0 := by
      have := sliceSplit (rowSlice (bd X) i)
      unfold pOf qOf at hb
      omega
    have hsp := sliceSplit (rowSlice X i)
    rcases rowUniform (rowSlice X i) (rowSlice (bd X) i) east eastFacts.2.2.1
        (fun c hc => Finset.mem_union.mpr (hor i c hc)) hB with he | he
    · have hc : (rowSlice X i).card = 0 := by rw [he]; rfl
      left
      unfold pOf qOf
      omega
    · have hc : (rowSlice X i).card = 14 := by rw [he]; simp
      right
      unfold pOf qOf
      omega
  · unfold sOf
    split_ifs <;> omega
  · unfold sOf
    split_ifs <;> omega
  · unfold sOf
    split_ifs with h
    · obtain ⟨j, hj, h0⟩ := Finset.mem_biUnion.mp h
      obtain ⟨c, rfl⟩ := cellFacts.2.2.1 j h0
      have hc : c ∈ rowSlice X 0 := (memSlice X 0 c).mpr hj
      have := sliceSplit (rowSlice X 0)
      have := Finset.card_pos.mpr ⟨c, hc⟩
      unfold pOf qOf
      omega
    · omega
  · unfold sOf
    split_ifs with h
    · obtain ⟨j, hj, h0⟩ := Finset.mem_biUnion.mp h
      rcases cellFacts.2.2.2 j h0 with ⟨c, rfl⟩ | ⟨c, hodd, rfl⟩
      · have hc : c ∈ rowSlice X 0 := (memSlice X 0 c).mpr hj
        have := sliceSplit (rowSlice X 0)
        have := Finset.card_pos.mpr ⟨c, hc⟩
        unfold pOf qOf
        omega
      · have hc : c ∈ rowSlice X 1 ∩ Od :=
          Finset.mem_inter.mpr ⟨(memSlice X 1 c).mpr hj, hodd⟩
        have := Finset.card_pos.mpr ⟨c, hc⟩
        unfold pOf qOf
        omega
    · omega
  · have hsum : (∑ i, (pOf (bd X) i + qOf (bd X) i)) = (bd X).card := by
      rw [← rowSliceSum (bd X)]
      exact Finset.sum_congr rfl (fun i _ => sliceSplit _)
    rw [hsum]
    have hB : (bd X).card + X.card = (nb X).card := Finset.card_sdiff_add_card_eq_card (subNb X)
    have bound : (nb X).card ≤ (X.biUnion supp).card := by
      rw [← Finset.card_image_of_injective (nb X) Fin.val_injective]
      apply Finset.card_le_card
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hj).2
    have hw := splitTwo X
    unfold Viol at hv
    omega

theorem gapProf (X : Rows) (hg : Gap X) : ∃ e, pOf X e + qOf X e = 0 := by
  obtain ⟨e, he⟩ := hg
  refine ⟨e, ?_⟩
  have hempty : rowSlice X e = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact he _ ((memSlice X e c).mp hc) (cellFacts.1 e c)
  unfold pOf qOf
  rw [hempty]
  simp

theorem noGap (X : Rows) (hg : ¬ Gap X) : ∀ r, 1 ≤ pOf X r + qOf X r := by
  intro r
  by_contra h
  apply hg
  refine ⟨r, fun i hi hr => ?_⟩
  obtain ⟨c, rfl⟩ := cellFacts.2.1 i r hr
  have hc : c ∈ rowSlice X r := (memSlice X r c).mpr hi
  have := sliceSplit (rowSlice X r)
  have := Finset.card_pos.mpr ⟨c, hc⟩
  unfold pOf qOf at h
  omega

theorem cover (S T U : Rows) (sub : U ⊆ S ∪ T) (P : Finset (Fin 14)) (r : Fin 7) :
    (rowSlice U r ∩ P).card ≤ (rowSlice S r ∩ P).card + (rowSlice T r ∩ P).card := by
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro c hc
  obtain ⟨hu, hp⟩ := Finset.mem_inter.mp hc
  rcases Finset.mem_union.mp (sub ((memSlice U r c).mp hu)) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(memSlice S r c).mpr h, hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(memSlice T r c).mpr h, hp⟩)

set_option maxHeartbeats 4000000 in
theorem case_0_0 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 0 + Sq 0 = 0) (gapT : Tp 0 + Tq 0 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have covP0 := covP 0
  have covQ0 := covQ 0
  have ne0 := ne 0
  linarith only [covP0, covQ0, gapS, gapT, ne0]

set_option maxHeartbeats 4000000 in
theorem case_0_1 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 0 + Sq 0 = 0) (gapT : Tp 1 + Tq 1 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U4 := hU.h1 4
  have H1U5 := hU.h1 5
  have H2S1 := hS.h2 1
  have H2S2 := hS.h2 2
  have H2S3 := hS.h2 3
  have H2S4 := hS.h2 4
  have H2T2 := hT.h2 2
  have H2T3 := hT.h2 3
  have H2T4 := hT.h2 4
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S3 := hS.v1 3 4 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T1 := hT.v2 1 2 (by decide)
  have V2T2 := hT.v2 2 3 (by decide)
  have V2T3 := hT.v2 3 4 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS1 := hS.capP 1
  have capPS2 := hS.capP 2
  have capPS3 := hS.capP 3
  have capPS4 := hS.capP 4
  have capPS5 := hS.capP 5
  have capPT0 := hT.capP 0
  have capPU1 := hU.capP 1
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS4 := hS.capQ 4
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP3 := covP 3
  have covP4 := covP 4
  have covQ0 := covQ 0
  have covQ1 := covQ 1
  have covQ2 := covQ 2
  have covQ3 := covQ 3
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS1 := hS.ring 1
  have ringS2 := hS.ring 2
  have ringS3 := hS.ring 3
  have ringS4 := hS.ring 4
  have ringT0 := hT.ring 0
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb0 | hb0
  · rcases ringU0 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne0]
    · linarith only [hb0, hr0, H1T0, V1T0, V1U0, capPU1, covQ0, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb1 | hb1
    · rcases ringU1 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne1]
      · linarith only [hb1, hr1, H1S0, H2S1, V2S0, capQU1, covP1, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 1 + Sc 1) with hb2 | hb2
      · rcases ringS1 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP1, covQ1, gapS, gapT, ne1]
        · linarith only [hb2, hr2, H1S0, V2S0, capPS1, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb3 | hb3
        · rcases ringT0 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP0, covQ0, gapS, gapT, ne0]
          · linarith only [hb3, hr3, H1T0, V1T0, capPT0, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb4 | hb4
          · rcases ringU3 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne3]
            · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb5 | hb5
              · rcases ringS3 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hb3, hr4, hr5, H1U0, H2T3, V1T0, V2T1, V2T2, V2U0, V2U1, V2U2, covP0, covP3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                · linarith only [hb4, hb5, hr4, hr5, H1S0, V1S3, V1U3, V2S0, V2S1, V2S2, capPS4, capPU4, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
              · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb6 | hb6
                · rcases ringS4 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb3, hr4, hr6, H1U0, H2T3, V1S3, V1T0, V2T1, V2T2, V2U0, V2U1, V2U2, covP0, covP3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb4, hb6, hr4, hr6, H1S0, V1S4, V1U3, V2S0, V2S1, V2S2, V2S3, capPS5, capPU4, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb7 | hb7
                  · rcases ringS2 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb0, hb3, hr4, hr7, H1U1, H2U3, V1S1, V2S2, V2T1, V2T2, V2U1, V2U2, covP1, covQ3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                    · linarith only [hb4, hb7, hb5, hb6, hr4, hr7, H1S0, V2S0, V2S1, capPS2, capPU3, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb4, hb0, hb2, hb5, hb6, hb7, hr4, H1S0, V2S0, V2U1, V2U2, capPU3, capQU3, covQ1, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb6 | hb6
                · rcases ringS2 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb0, hb3, hb4, hr5, hr6, H1U1, H2U2, V1S1, V2T1, V2U1, covP1, covQ2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb5, hb6, hr5, hr6, H1S0, H2S2, H2U2, V2S0, V2S1, capQU2, gapS, gapT, ss1S, ssRS, st1S, violS]
                · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb7 | hb7
                  · rcases ringS3 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb3, hb4, hr5, hr7, H1U0, H2T2, V1S2, V1T0, V2T1, V2U0, V2U1, covP0, covP2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                    · linarith only [hb5, hb7, hr7, H1S0, H2S3, V2S0, V2S1, V2S2, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb5, hb0, hb2, hb4, hb6, hb7, hr5, H1S0, H2U2, V2S0, V2U1, covQ1, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
            · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
              · rcases ringU4 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne4]
                · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb7 | hb7
                  · rcases ringS2 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb0, hr6, hr7, H1U1, V1S1, V2U1, V2U2, V2U3, capPU4, covP1, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hr6, hr7, H1S0, H2U4, V2S0, V2S1, V2U3, capPS2, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb8 | hb8
                    · rcases ringS4 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hb3, hr6, hr8, H1U0, H2T4, V1T0, V2T1, V2T2, V2T3, V2U0, V2U1, V2U2, V2U3, covP0, covP4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                      · linarith only [hb6, hb8, hr6, hr8, H1S0, H1U4, H2S4, V2S0, V2S1, V2S2, V2S3, capPU4, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb9 | hb9
                      · rcases ringS3 hb9 with hr9 | hr9
                        · linarith only [hb6, hb9, hb3, hr6, hr9, H1U0, H2U4, V1T0, V2S3, V2T1, V2T2, V2T3, V2U0, V2U1, V2U2, V2U3, covP0, covQ4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                        · linarith only [hb6, hb9, hb8, hr6, hr9, H1S0, H2S3, V2S0, V2S1, V2S2, capPU4, capQU4, gapS, gapT, ss1S, ssRS, st1S, violS]
                      · linarith only [hb6, hb0, hb2, hb7, hb8, hb9, hr6, H1S0, V2S0, V2U1, V2U2, V2U3, capPU4, capQU4, covQ1, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb8 | hb8
                    · rcases ringS2 hb8 with hr8 | hr8
                      · linarith only [hb7, hb8, hb0, hr7, hr8, H1U1, H2U5, V1S1, V2U1, V2U2, V2U3, V2U4, covP1, gapS, gapT, ss1U, st1U, violU]
                      · linarith only [hb7, hb8, hr7, hr8, H1S0, H1U5, V2S0, V2S1, capPS2, capPU5, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb9 | hb9
                      · rcases ringS3 hb9 with hr9 | hr9
                        · linarith only [hb7, hb9, hb0, hb2, hb3, hr7, hr9, H1U0, H1U1, H2U5, V1S1, V1S2, V1T0, V2S0, V2S3, V2S4, V2T1, V2T2, V2T3, V2T4, V2U0, V2U1, V2U2, V2U3, V2U4, capPU5, covP0, covP1, covQ1, covQ5, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                        · linarith only [hb7, hb9, hr9, H1S0, H2S3, V2S0, V2S1, V2S2, gapS, gapT, ss1S, ssRS, st1S, violS]
                      · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb10 | hb10
                        · rcases ringS4 hb10 with hr10 | hr10
                          · linarith only [hb10, hb7, hb3, hr10, hr7, H1U0, H2U5, V1T0, V2S4, V2T1, V2T2, V2T3, V2T4, V2U0, V2U1, V2U2, V2U3, V2U4, covP0, covQ5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                          · linarith only [hb10, hb7, hr10, hr7, H1S0, H2S4, V1U5, V2S0, V2S1, V2S2, V2S3, V2U4, capPU6, capQU4, gapS, gapT, ss1S, ssRS, st1S, violS]
                        · linarith only [hb7, hb0, hb10, hb2, hb8, hb9, hr7, H1S0, V1U5, V2S0, V2U1, V2U2, V2U3, V2U4, capPU6, capQU4, covQ1, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb9 | hb9
                      · rcases ringS2 hb9 with hr9 | hr9
                        · linarith only [hb8, hb9, hb0, hr8, hr9, H1U1, H2U6, V1S1, V2U1, V2U2, V2U3, V2U4, V2U5, capQU6, covP1, gapS, gapT, ss1U, st1U, violU]
                        · linarith only [hb8, hb9, hb0, hb1, hb4, hb5, hb6, hb7, hr8, hr9, H1S0, V1S2, V2S0, V2S1, V2U5, capPS3, capPU6, capQU5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                      · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb10 | hb10
                        · rcases ringS4 hb10 with hr10 | hr10
                          · linarith only [hb10, hb8, hb0, hb1, hb3, hb4, hb5, hb6, hr10, hr8, V2S4, V2T1, V2T2, V2T3, V2T4, V2U5, capPU6, covQ5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                          · linarith only [hb10, hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr10, hr8, H1S0, H2S4, V2S0, V2S1, V2S2, V2S3, V2U5, capPU6, capQS4, capQU5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                        · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb11 | hb11
                          · rcases ringS3 hb11 with hr11 | hr11
                            · linarith only [hb11, hb8, hb0, hb2, hb3, hr11, hr8, H1U0, H1U1, H2U6, V1S1, V1S2, V1T0, V2S0, V2S3, V2S4, V2S5, V2T1, V2T2, V2T3, V2T4, V2T5, V2U0, V2U1, V2U2, V2U3, V2U4, V2U5, capPU6, covP0, covP1, covQ1, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                            · linarith only [hb11, hb8, hb0, hb1, hb10, hb4, hb5, hb6, hb7, hr11, H1S0, V1S3, V2S0, V2S1, V2S2, capPS4, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                          · linarith only [hb8, hb0, hb1, hb10, hb11, hb2, hb4, hb5, hb6, hb7, hb9, hr8, H1S0, H2U6, V2S0, V2U1, V2U2, V2U3, V2U4, V2U5, covQ1, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_0_2 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 0 + Sq 0 = 0) (gapT : Tp 2 + Tq 2 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1U0 := hU.h1 0
  have H1U2 := hU.h1 2
  have H1U4 := hU.h1 4
  have H1U5 := hU.h1 5
  have H2S2 := hS.h2 2
  have H2S3 := hS.h2 3
  have H2S4 := hS.h2 4
  have H2U1 := hU.h2 1
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S3 := hS.v1 3 4 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T2 := hT.v2 2 3 (by decide)
  have V2T3 := hT.v2 3 4 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS3 := hS.capP 3
  have capPS5 := hS.capP 5
  have capPU1 := hU.capP 1
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS2 := hS.capQ 2
  have capQS3 := hS.capQ 3
  have capQS4 := hS.capQ 4
  have capQU1 := hU.capQ 1
  have capQU3 := hU.capQ 3
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP2 := covP 2
  have covQ0 := covQ 0
  have covQ2 := covQ 2
  have covQ3 := covQ 3
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS2 := hS.ring 2
  have ringS3 := hS.ring 3
  have ringS4 := hS.ring 4
  have ringT0 := hT.ring 0
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb0 | hb0
  · rcases ringU0 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne0]
    · linarith only [hb0, hr0, H1T0, V1T0, V1T1, V1U0, capPU1, covQ0, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb1 | hb1
    · rcases ringU2 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne2]
      · linarith only [hb1, hr1, H1S0, H2S2, V2S0, V2S1, covP2, covQ2, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb2 | hb2
      · rcases ringT0 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP0, covQ0, gapS, gapT, ne0]
        · linarith only [hb2, hr2, H1T0, V1T0, V1T1, gapS, gapT, ss1T, st1T, violT]
      · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb3 | hb3
        · rcases ringU6 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, gapS, gapT, ne6]
          · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb4 | hb4
            · rcases ringU1 hb4 with hr4 | hr4
              · linarith only [hb3, hb4, hb0, hr3, hr4, H2U6, V2U1, V2U2, V2U3, V2U4, V2U5, capQU6, gapS, gapT, ss1U, st1U, violU]
              · linarith only [hb3, hb4, hb2, hr3, hr4, H1S0, H1U0, H2S2, H2U1, V1T0, V1T1, V1U1, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, V2T2, V2T3, V2T4, V2T5, V2U0, V2U2, V2U3, V2U4, V2U5, capPU6, capQU1, capQU6, covP0, covP2, covQ2, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb5 | hb5
              · rcases ringS2 hb5 with hr5 | hr5
                · linarith only [hb3, hb5, hb0, hb4, hr3, hr5, V2U2, V2U3, V2U4, V2U5, capPU6, covP2, covQ2, gapS, gapT, ss1U, st1U, violU]
                · linarith only [hb3, hb5, hr3, hr5, H1S0, H2S2, V2S0, V2S1, V2U5, capPU6, capQS2, capQU5, gapS, gapT, ss1S, ssRS, st1S, violS]
              · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb6 | hb6
                · rcases ringS3 hb6 with hr6 | hr6
                  · linarith only [hb3, hb6, hb0, hb4, hr3, hr6, H1U2, V1S2, V2U2, V2U3, V2U4, V2U5, capPU6, covP2, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb3, hb6, hr3, hr6, H1S0, H2U6, V2S0, V2S1, V2S2, V2U5, capPS3, capQU5, capQU6, gapS, gapT, ss1S, ssRS, st1S, violS]
                · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb7 | hb7
                  · rcases ringS4 hb7 with hr7 | hr7
                    · linarith only [hb3, hb7, hb0, hb2, hb4, hb5, hr3, hr7, H1U2, H2U6, V1S2, V1S3, V2S0, V2S1, V2S4, V2S5, V2T2, V2T3, V2T4, V2T5, V2U2, V2U3, V2U4, V2U5, capQU6, covP2, covQ2, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                    · linarith only [hb3, hb7, hr3, hr7, H1S0, H2U6, V1S4, V2S0, V2S1, V2S2, V2S3, capPS5, capQU6, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb3, hb0, hb4, hb5, hb6, hb7, hr3, H1S0, H2U6, V2S0, V2S1, V2U2, V2U3, V2U4, V2U5, capQU6, covQ2, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
        · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb4 | hb4
          · rcases ringS2 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, covP2, covQ2, gapS, gapT, ne2]
            · linarith only [hb4, hr4, H1S0, H2S4, V1S2, V1S3, V2S0, V2S1, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
          · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb5 | hb5
            · rcases ringU1 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne1]
              · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
                · rcases ringU3 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb2, hb3, hr5, hr6, H1U0, V1T0, V1T1, V1U1, V1U2, V2U0, covP0, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hb4, hr5, hr6, H1S0, H1U0, H2S2, H2U3, V1T0, V1T1, V1U1, V2S0, V2S1, V2S2, V2T2, V2U0, V2U2, capQU3, covP0, covP2, covQ2, covQ3, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · linarith only [hb5, hb2, hb3, hb4, hb6, hr5, H1U0, H2U2, V1T0, V1T1, V1U1, V2S0, V2S1, V2U0, covP0, covQ2, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
              · rcases ringU3 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne3]
                · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb7 | hb7
                  · rcases ringS3 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb0, hb2, hb3, hb5, hr6, hr7, H1U2, H2U3, V1S2, V2T2, V2U2, covP2, covQ3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                    · linarith only [hb6, hb7, hr6, hr7, H1S0, H2S3, V2S0, V2S1, V2S2, capPU3, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb6, hb0, hb3, hb4, hb5, hb7, hr6, H1S0, V2S0, V2S1, V2U2, capPU3, capQU3, covQ2, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb8 | hb8
                    · rcases ringS3 hb8 with hr8 | hr8
                      · linarith only [hb7, hb8, hb0, hb3, hb5, hr7, hr8, H1U2, H2U5, V1S2, V2U2, V2U3, V2U4, covP2, gapS, gapT, ss1U, st1U, violU]
                      · linarith only [hb7, hb8, hr7, hr8, H1S0, H1U5, H2S3, V2S0, V2S1, V2S2, capPU5, capQS3, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · linarith only [hb7, hb0, hb3, hb4, hb5, hb8, hr7, H1S0, H1U5, V2S0, V2S1, V2U2, V2U3, V2U4, capPU5, covQ2, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb8 | hb8
                  · rcases ringU4 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb3, hb5, hb6, hb7, hr8, gapS, gapT, ne4, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb1, hb3, hb4, hb5, hb6, hb7, hr8, H1S0, H1U4, V1U4, V2S0, V2S1, V2U2, V2U3, capPU4, capPU5, covQ2, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb3, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_0_3 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 0 + Sq 0 = 0) (gapT : Tp 3 + Tq 3 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1U0 := hU.h1 0
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U5 := hU.h1 5
  have H2S3 := hS.h2 3
  have H2S4 := hS.h2 4
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S3 := hS.v1 3 4 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2T3 := hT.v2 3 4 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS5 := hS.capP 5
  have capPU1 := hU.capP 1
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS4 := hS.capQ 4
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP3 := covP 3
  have covQ0 := covQ 0
  have covQ3 := covQ 3
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS3 := hS.ring 3
  have ringS4 := hS.ring 4
  have ringT0 := hT.ring 0
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb0 | hb0
  · rcases ringU0 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne0]
    · linarith only [hb0, hr0, H1T0, V1T0, V1T1, V1T2, V1U0, capPU1, covQ0, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb1 | hb1
    · rcases ringU3 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne3]
      · linarith only [hb1, hr1, H1S0, H2U3, V2S0, V2S1, V2S2, capQU3, covQ3, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb2 | hb2
      · rcases ringT0 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP0, covQ0, gapS, gapT, ne0]
        · linarith only [hb2, hr2, H1T0, V1T0, V1T1, V1T2, gapS, gapT, ss1T, st1T, violT]
      · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb3 | hb3
        · rcases ringS3 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP3, covQ3, gapS, gapT, ne3]
          · linarith only [hb3, hr3, H1S0, V1S3, V1S4, V2S0, V2S1, V2S2, capPS5, gapS, gapT, ss1S, ssRS, st1S, violS]
        · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb4 | hb4
          · rcases ringU1 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne1]
            · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb5 | hb5
              · rcases ringU4 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hb2, hr4, hr5, H1U0, V1T0, V1T1, V1T2, V1U1, V1U2, V1U3, V2U0, covP0, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                · linarith only [hb4, hb5, hb2, hb3, hr4, hr5, H1S0, H1U0, H2S3, V1T0, V1T1, V1T2, V1U1, V1U2, V2S0, V2S1, V2S2, V2S3, V2T3, V2U0, V2U3, capPU1, capPU4, capQU1, capQU4, covP0, covP3, covQ3, covQ4, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb6 | hb6
                · rcases ringU5 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb2, hr4, hr6, H1U0, V1T0, V1T1, V1T2, V1U1, V1U2, V1U3, V1U4, V2U0, covP0, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hr4, hr6, H1S0, H1U0, H2S3, H2U5, V1T0, V1T1, V1T2, V1U1, V1U2, V2S0, V2S1, V2S2, V2S3, V2S4, V2T3, V2T4, V2U0, V2U3, V2U4, capPU1, capQU1, covP0, covP3, covQ3, covQ5, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · linarith only [hb4, hb2, hb3, hb5, hb6, hr4, H1U0, H2U3, V1T0, V1T1, V1T2, V1U1, V1U2, V2S0, V2S1, V2S2, V2U0, capPU1, capQU1, covP0, covQ3, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
                · rcases ringU4 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb0, hb4, hr5, hr6, V1U2, V1U3, V2U1, capQU1, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hr5, hr6, H1S0, H1U0, H2S3, H2U2, V1T0, V1T1, V1T2, V1U2, V2S0, V2S1, V2S2, V2S3, V2T3, V2U0, V2U1, V2U3, capPU4, capQU2, capQU3, covP0, covP3, covQ3, covQ4, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb0, hb4, hr5, hr7, V1U2, V1U3, V1U4, capQU2, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hb2, hb3, hr5, hr7, H1S0, H1U0, H2S3, H2U5, V1T0, V1T1, V1T2, V1U2, V2S0, V2S1, V2S2, V2S3, V2S4, V2T3, V2T4, V2U0, V2U1, V2U3, V2U4, covP0, covP3, covQ3, covQ5, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                  · linarith only [hb5, hb0, hb3, hb4, hb6, hb7, hr5, H1S0, H1U2, H2U3, V1U2, V2S0, V2S1, V2S2, covQ3, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
            · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
              · rcases ringU4 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne4]
                · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb7 | hb7
                  · rcases ringS4 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb0, hb2, hb4, hb5, hr6, hr7, H1U3, H2U4, V1S3, V2T3, V2U3, covP3, covQ4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                    · linarith only [hb6, hb7, hr6, hr7, H1S0, H2S4, H2U4, V2S0, V2S1, V2S2, V2S3, V2U3, capQS4, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb6, hb0, hb3, hb4, hb5, hb7, hr6, H1S0, H2U4, V2S0, V2S1, V2S2, V2U3, capQU3, covQ3, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb8 | hb8
                    · rcases ringS4 hb8 with hr8 | hr8
                      · linarith only [hb7, hb8, hb0, hb2, hb4, hb5, hr7, hr8, H1U3, H2U5, V1S3, V2S4, V2T3, V2T4, V2U3, V2U4, covP3, covQ5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                      · linarith only [hb7, hb8, hr7, hr8, H1S0, H1U5, H2S4, V2S0, V2S1, V2S2, V2S3, capPU5, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · linarith only [hb7, hb0, hb3, hb4, hb5, hb8, hr7, H1S0, H1U5, H2U6, V1U5, V2S0, V2S1, V2S2, V2U3, V2U4, capPU5, capQU6, covQ3, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb9 | hb9
                      · rcases ringS4 hb9 with hr9 | hr9
                        · linarith only [hb8, hb9, hb0, hb4, hb5, hr8, hr9, H1U3, H2U6, V1S3, V2U3, V2U4, V2U5, capQU6, covP3, gapS, gapT, ss1U, st1U, violU]
                        · linarith only [hb8, hb9, hb0, hb1, hb4, hb5, hb6, hb7, hr8, hr9, H1S0, V1S4, V2S0, V2S1, V2S2, V2S3, V2U5, capPS5, capPU6, capQU5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                      · linarith only [hb8, hb0, hb1, hb3, hb4, hb5, hb6, hb7, hb9, hr8, H1S0, V2S0, V2S1, V2S2, V2U3, V2U4, V2U5, capPU6, capQU5, covQ3, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_0_4 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 0 + Sq 0 = 0) (gapT : Tp 4 + Tq 4 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1U0 := hU.h1 0
  have H1U2 := hU.h1 2
  have H2S4 := hS.h2 4
  have H2U2 := hU.h2 2
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPT0 := hT.capP 0
  have capPU1 := hU.capP 1
  have capPU3 := hU.capP 3
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS4 := hS.capQ 4
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP4 := covP 4
  have covQ0 := covQ 0
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS4 := hS.ring 4
  have ringT0 := hT.ring 0
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb0 | hb0
  · rcases ringU0 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne0]
    · linarith only [hb0, hr0, H1T0, V1T0, V1T1, V1T2, V1T3, V1U0, capPU1, covQ0, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb1 | hb1
    · rcases ringU4 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne4]
      · linarith only [hb1, hr1, H1S0, V1U4, V2S0, V2S1, V2S2, V2S3, capPU5, covQ4, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb2 | hb2
      · rcases ringS4 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP4, covQ4, gapS, gapT, ne4]
        · linarith only [hb2, hr2, H1S0, H2S4, V2S0, V2S1, V2S2, V2S3, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb3 | hb3
        · rcases ringT0 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP0, covQ0, gapS, gapT, ne0]
          · linarith only [hb3, hr3, H1T0, V1T0, V1T1, V1T2, V1T3, capPT0, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb4 | hb4
          · rcases ringU1 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne1]
            · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb5 | hb5
              · rcases ringU5 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hb3, hr4, hr5, H1U0, V1T0, V1T1, V1T2, V1T3, V1U1, V1U2, V1U3, V1U4, V2U0, covP0, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                · linarith only [hb4, hb5, hb2, hb3, hr4, hr5, H1S0, H1U0, H2S4, V1T0, V1T1, V1T2, V1T3, V1U1, V1U2, V1U3, V2S0, V2S1, V2S2, V2S3, V2S4, V2T4, V2U0, V2U4, capPU1, capPU5, capQU1, capQU5, covP0, covP4, covQ4, covQ5, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb6 | hb6
                · rcases ringU6 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb3, hr4, hr6, H1U0, V1T0, V1T1, V1T2, V1T3, V1U1, V1U2, V1U3, V1U4, V1U5, V2U0, covP0, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hr4, hr6, H1S0, H1U0, H2S4, H2U6, V1T0, V1T1, V1T2, V1T3, V1U1, V1U2, V1U3, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, V2T4, V2T5, V2U0, V2U4, V2U5, capQU6, covP0, covP4, covQ4, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · linarith only [hb4, hb2, hb3, hb5, hb6, hr4, H1U0, H2U4, V1T0, V1T1, V1T2, V1T3, V1U1, V1U2, V1U3, V2S0, V2S1, V2S2, V2S3, V2U0, capPU1, capQU1, covP0, covQ4, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb6 | hb6
                · rcases ringU5 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb0, hb4, hr5, hr6, V1U2, V1U3, V1U4, V2U1, capQU1, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hr5, hr6, H1S0, H1U0, H2S4, H2U2, H2U5, V1T0, V1T1, V1T2, V1T3, V1U2, V1U3, V2S0, V2S1, V2S2, V2S3, V2S4, V2T4, V2U0, V2U1, V2U4, capQU2, covP0, covP4, covQ4, covQ5, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                  · rcases ringU6 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb0, hb4, hr5, hr7, H1U2, H2U6, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hb2, hb3, hr5, hr7, H1S0, H1U0, H2S4, H2U6, V1T0, V1T1, V1T2, V1T3, V1U2, V1U3, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, V2T4, V2T5, V2U0, V2U1, V2U4, V2U5, capPU6, capQU6, covP0, covP4, covQ4, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                  · linarith only [hb5, hb0, hb2, hb4, hb6, hb7, hr5, H1S0, H1U2, H2U4, V1U2, V1U3, V2S0, V2S1, V2S2, V2S3, covQ4, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
            · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
              · rcases ringU3 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne3]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb0, hb4, hb5, hr6, hr7, V1U3, V1U4, capQU3, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hb0, hb2, hb4, hb5, hr6, hr7, H1S0, H2S4, H2U5, V1U3, V2S0, V2S1, V2S2, V2S3, V2U4, capPU3, capQU3, covP4, covQ4, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb6, hb0, hb2, hb4, hb5, hb7, hr6, H1S0, H2U4, V1U3, V2S0, V2S1, V2S2, V2S3, capPU3, capQU3, covQ4, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · linarith only [hb7, hb0, hb2, hb4, hb5, hb6, hr7, H1S0, H2U5, V2S0, V2S1, V2S2, V2S3, V2U4, covQ4, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb1, hb2, hb4, hb5, hb6, hb7, hr8, H1S0, H2U6, V2S0, V2S1, V2S2, V2S3, V2U4, V2U5, capPU6, capQU6, covQ4, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_0_5 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 0 + Sq 0 = 0) (gapT : Tp 5 + Tq 5 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1U0 := hU.h1 0
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H2S5 := hS.h2 5
  have H2S6 := hS.h2 6
  have H2T5 := hT.h2 5
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S5 := hS.v1 5 6 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS5 := hS.capP 5
  have capPS6 := hS.capP 6
  have capPT0 := hT.capP 0
  have capPU1 := hU.capP 1
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP5 := covP 5
  have covQ0 := covQ 0
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS5 := hS.ring 5
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb0 | hb0
  · rcases ringU0 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne0]
    · linarith only [hb0, hr0, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, capPU1, covQ0, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb1 | hb1
    · rcases ringU5 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne5]
      · linarith only [hb1, hr1, H1S0, V2S0, V2S1, V2S2, V2S3, V2S4, capPU5, covQ5, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb2 | hb2
      · rcases ringS5 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP5, covQ5, gapS, gapT, ne5]
        · linarith only [hb2, hr2, H1S0, V2S0, V2S1, V2S2, V2S3, V2S4, capPS5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb3 | hb3
        · rcases ringT0 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP0, covQ0, gapS, gapT, ne0]
          · linarith only [hb3, hr3, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, capPT0, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb4 | hb4
          · rcases ringU1 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne1]
            · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb5 | hb5
              · rcases ringU6 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hb3, hr4, hr5, H1U0, V1T0, V1T1, V1T2, V1T3, V1T4, V1U1, V1U2, V1U3, V1U4, V1U5, V2U0, covP0, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                · linarith only [hb4, hb5, hb2, hb3, hr4, hr5, H1S0, H1U0, H2S5, V1T0, V1T1, V1T2, V1T3, V1T4, V1U1, V1U2, V1U3, V1U4, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, V2T5, V2U0, V2U5, capPU1, capPU6, capQU1, capQU5, covP0, covP5, covQ5, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb6 | hb6
                · rcases ringS6 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb3, hb5, hr4, hr6, H1U0, H2T5, V1S5, V1T0, V1T1, V1T2, V1T3, V1T4, V1U1, V1U2, V1U3, V1U4, V2U0, covP0, covP5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb4, hb6, hr6, H1S0, H2S6, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, gapS, gapT, ss1S, ssRS, st1S, violS]
                · linarith only [hb4, hb2, hb3, hb5, hb6, hr4, H1U0, H2U5, V1T0, V1T1, V1T2, V1T3, V1T4, V1U1, V1U2, V1U3, V1U4, V2S0, V2S1, V2S2, V2S3, V2S4, V2U0, capPU1, capQU1, covP0, covQ5, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb6 | hb6
                · rcases ringU6 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb0, hb4, hr5, hr6, V1U2, V1U3, V1U4, V1U5, capQU2, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hr5, hr6, H1S0, H1U0, H2S5, H2U6, V1T0, V1T1, V1T2, V1T3, V1T4, V1U2, V1U3, V1U4, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, V2T5, V2U0, V2U1, V2U5, capQU6, covP0, covP5, covQ5, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb7 | hb7
                  · rcases ringS6 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb0, hb4, hb6, hr5, hr7, H1U2, V1S5, V1U2, V1U3, V1U4, covP5, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hr7, H1S0, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, capPS6, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb5, hb0, hb2, hb4, hb6, hb7, hr5, H1S0, H1U2, H2U5, V1U2, V1U3, V1U4, V2S0, V2S1, V2S2, V2S3, V2S4, covQ5, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
            · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
              · rcases ringU3 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne3]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                  · rcases ringU6 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb0, hb4, hb5, hr6, hr7, H1U3, V1U3, V1U4, V1U5, capPU3, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hb0, hb2, hb4, hb5, hr6, hr7, H1S0, H1U3, H2S5, H2U6, V1U3, V1U4, V2S0, V2S1, V2S2, V2S3, V2S4, V2U5, capPU6, capQU6, covP5, covQ5, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb6, hb0, hb2, hb4, hb5, hb7, hr6, H1S0, H2U5, V1U3, V1U4, V2S0, V2S1, V2S2, V2S3, V2S4, capPU3, capQU3, covQ5, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                · rcases ringU6 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne6]
                  · linarith only [hb7, hb0, hb2, hb4, hb5, hb6, hr7, H1S0, H2U6, V2S0, V2S1, V2S2, V2S3, V2S4, V2U5, capPU6, capQU6, covQ5, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb8 | hb8
                  · rcases ringU4 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne4, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb2, hb4, hb5, hb6, hb7, hr8, H1S0, H1U4, H2U5, V1U4, V2S0, V2S1, V2S2, V2S3, V2S4, capPU4, covQ5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_0_6 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 0 + Sq 0 = 0) (gapT : Tp 6 + Tq 6 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1S1 := hS.h1 1
  have H1T0 := hT.h1 0
  have H1T1 := hT.h1 1
  have H1T2 := hT.h1 2
  have H1T3 := hT.h1 3
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H1U5 := hU.h1 5
  have H2S2 := hS.h2 2
  have H2S3 := hS.h2 3
  have H2S4 := hS.h2 4
  have H2S6 := hS.h2 6
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U6 := hU.h2 6
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S3 := hS.v1 3 4 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1T5 := hT.v1 5 6 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T1 := hT.v2 1 2 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have capPS1 := hS.capP 1
  have capPU1 := hU.capP 1
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capQS3 := hS.capQ 3
  have capQS4 := hS.capQ 4
  have capQS6 := hS.capQ 6
  have capQT1 := hT.capQ 1
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP3 := covP 3
  have covP6 := covP 6
  have covQ0 := covQ 0
  have covQ1 := covQ 1
  have covQ2 := covQ 2
  have covQ3 := covQ 3
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS1 := hS.ring 1
  have ringS2 := hS.ring 2
  have ringS3 := hS.ring 3
  have ringS4 := hS.ring 4
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have stRS := hS.stR
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb0 | hb0
  · rcases ringU0 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne0]
    · linarith only [hb0, hr0, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, capPU1, covQ0, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb1 | hb1
    · rcases ringU6 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne6]
      · linarith only [hb1, hr1, H1S0, H2U6, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, covQ6, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb2 | hb2
      · rcases ringT0 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP0, covQ0, gapS, gapT, ne0]
        · linarith only [hb2, hr2, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, gapS, gapT, ss1T, st1T, violT]
      · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb3 | hb3
        · rcases ringS6 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP6, covQ6, gapS, gapT, ne6]
          · linarith only [hb3, hr3, H1S0, H2S6, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, capQS6, gapS, gapT, ss1S, ssRS, st1S, violS]
        · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb4 | hb4
          · rcases ringU1 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne1]
            · rcases Nat.eq_zero_or_pos (Sa 1 + Sc 1) with hb5 | hb5
              · rcases ringS1 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hb2, hr4, hr5, V1T1, V1T2, V1T3, V1T4, V1T5, capQU1, covP1, gapS, gapT, ss1T, st1T, violT]
                · linarith only [hb4, hb5, hb3, hr4, hr5, H1S0, V2S0, capPS1, capPU1, capQU1, gapS, gapT, ss1S, ssRS, st1S, violS]
              · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb6 | hb6
                · rcases ringS2 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb2, hr4, hr6, V1S1, V1T1, V1T2, V1T3, V1T4, V1T5, capQU1, covP1, gapS, gapT, ss1T, st1T, violT]
                  · linarith only [hb4, hb6, hb3, hr4, hr6, H1S0, H2S2, V2S0, V2S1, capPU1, capQU1, gapS, gapT, ss1S, ssRS, st1S, violS]
                · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb7 | hb7
                  · rcases ringS3 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb0, hb2, hb3, hb5, hb6, hr4, hr7, H1S0, H1T1, H2U6, V1S1, V1S2, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U2, V1U3, V1U4, V1U5, V2S0, V2S3, V2S4, V2S5, capQU1, covP1, covQ1, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                    · linarith only [hb4, hb7, hb3, hr4, hr7, H1S0, H2S3, V2S0, V2S1, V2S2, V2U0, capPU1, capQU0, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb4, hb2, hb3, hb5, hb6, hb7, hr4, H1S0, H1T1, V1T1, V1T2, V1T3, V1T4, V1T5, V2S0, V2U0, capPU1, capQU0, covQ1, gapS, gapT, ss1T, ssRS, st1S, st1T, violS, violT]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb6 | hb6
                · rcases ringS2 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb2, hr5, hr6, V1T2, V1T3, V1T4, V1T5, V2T1, capQT1, covP2, covQ2, gapS, gapT, ss1T, st1T, violT]
                  · linarith only [hb5, hb6, hb3, hr5, hr6, H1S0, H2S2, H2U2, V2S0, V2S1, capQU2, gapS, gapT, ss1S, ssRS, st1S, violS]
                · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb7 | hb7
                  · rcases ringS4 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb0, hb2, hb3, hb4, hb6, hr5, hr7, H1S0, H1T2, H2U6, V1S2, V1S3, V1T2, V1T3, V1T4, V1T5, V1U2, V1U3, V1U4, V1U5, V2S0, V2S1, V2S4, V2S5, capQU2, covP2, covQ2, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                    · linarith only [hb5, hb7, hb3, hr7, H1S0, H2S4, V2S0, V2S1, V2S2, V2S3, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb8 | hb8
                    · rcases ringS3 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hb0, hb2, hb3, hb4, hb6, hr5, hr8, H1S0, H1U2, H2U6, V1S2, V1T2, V1T3, V1T4, V1T5, V1U2, V1U3, V1U4, V1U5, V2S0, V2S3, V2S4, V2S5, covP2, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1T, st1U, stRS, violS, violT, violU]
                      · linarith only [hb5, hb8, hb3, hb7, hr5, hr8, H1S0, H2S3, V1U2, V2S0, V2S1, V2S2, capPU3, capQS3, capQU2, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · linarith only [hb5, hb2, hb3, hb6, hb7, hb8, hr5, H1S0, H1T2, V1T2, V1T3, V1T4, V1T5, V1U2, V2S0, V2S1, capPU3, capQU2, covQ2, gapS, gapT, ss1T, ssRS, st1S, st1T, violS, violT]
            · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
              · rcases ringU3 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne3]
                · rcases Nat.eq_zero_or_pos (Sa 1 + Sc 1) with hb7 | hb7
                  · rcases ringS1 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb0, hb2, hb3, hb4, hr6, hr7, H1S1, H1T2, H2U3, H2U6, V1T2, V1T3, V1T4, V1T5, V1U3, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, V2U2, capQU3, covQ2, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1T, st1U, stRS, violS, violT, violU]
                    · linarith only [hb6, hb7, hb3, hr6, hr7, H1S0, V2S0, capPS1, capPU3, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb8 | hb8
                    · rcases ringS3 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hb0, hb2, hb3, hb4, hb5, hb7, hr6, hr8, H1U3, H2U6, V1T3, V1T4, V1T5, V1U3, V1U4, V1U5, V2S3, V2S4, V2S5, covP3, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                      · linarith only [hb6, hb8, hb3, hr6, hr8, H1S0, H2S3, V2S0, V2S1, V2S2, V2U2, capPU3, capQS3, capQU2, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb9 | hb9
                      · rcases ringS4 hb9 with hr9 | hr9
                        · linarith only [hb6, hb9, hb0, hb2, hb3, hb4, hb5, hb7, hb8, hr6, hr9, H1U3, H2U6, V1S3, V1T3, V1T4, V1T5, V1U3, V1U4, V1U5, V2S4, V2S5, covP3, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                        · linarith only [hb6, hb9, hb3, hr6, hr9, H1S0, H2S4, H2U3, V2S0, V2S1, V2S2, V2S3, V2U2, capQU2, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                      · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb10 | hb10
                        · rcases ringS2 hb10 with hr10 | hr10
                          · linarith only [hb10, hb6, hb2, hr10, hr6, H1T3, H2U3, V1T3, V1T4, V1T5, V2S2, capQU3, covQ3, gapS, gapT, ss1T, st1T, violT]
                          · linarith only [hb10, hb6, hb3, hb8, hb9, hr10, hr6, H1S0, H2S2, V1U3, V2S0, V2S1, capPU4, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                        · linarith only [hb6, hb10, hb3, hb7, hb8, hb9, hr6, H1S0, V1U3, V2S0, capPU4, capQU3, gapS, gapT, ssRS, stRS, violS]
              · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb7 | hb7
                · rcases ringU4 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne4]
                  · linarith only [hb7, hb0, hb3, hb4, hb5, hb6, hr7, H1S0, H1U4, H2U6, V1U4, V1U5, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, covQ6, gapS, gapT, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb8 | hb8
                  · rcases ringU5 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne5, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb3, hb4, hb5, hb6, hb7, hr8, H1S0, H1U5, H2U6, V1U5, V2S0, V2S1, V2S2, V2S3, V2S4, V2S5, capPU5, covQ6, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_1_1 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 1 + Sq 1 = 0) (gapT : Tp 1 + Tq 1 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have covP1 := covP 1
  have covQ1 := covQ 1
  have ne1 := ne 1
  linarith only [covP1, covQ1, gapS, gapT, ne1]

set_option maxHeartbeats 4000000 in
theorem case_1_2 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 1 + Sq 1 = 0) (gapT : Tp 2 + Tq 2 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H2S2 := hS.h2 2
  have H2S3 := hS.h2 3
  have H2S4 := hS.h2 4
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S5 := hS.v1 5 6 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T2 := hT.v2 2 3 (by decide)
  have V2T3 := hT.v2 3 4 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS3 := hS.capP 3
  have capPS5 := hS.capP 5
  have capPS6 := hS.capP 6
  have capPT0 := hT.capP 0
  have capPU0 := hU.capP 0
  have capPU2 := hU.capP 2
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS2 := hS.capQ 2
  have capQS4 := hS.capQ 4
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covQ1 := covQ 1
  have covQ2 := covQ 2
  have covQ3 := covQ 3
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS2 := hS.ring 2
  have ringS3 := hS.ring 3
  have ringS4 := hS.ring 4
  have ringS5 := hS.ring 5
  have ringT1 := hT.ring 1
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb0 | hb0
  · rcases ringU1 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne1]
    · linarith only [hb0, hr0, V1T1, capQU1, covP1, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb1 | hb1
    · rcases ringS2 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, covP2, covQ2, gapS, gapT, ne2]
      · linarith only [hb1, hr1, H1S0, H2S2, V1S0, V2S1, capQS2, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb2 | hb2
      · rcases ringU2 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, gapS, gapT, ne2]
        · linarith only [hb2, hb1, hr2, H1S0, V1S0, V2S1, capPU2, covQ2, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 1 + Tc 1) with hb3 | hb3
        · rcases ringT1 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP1, covQ1, gapS, gapT, ne1]
          · linarith only [hb3, hr3, H1T0, V1T1, V2T0, capPT0, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb4 | hb4
          · rcases ringU4 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne4]
            · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb5 | hb5
              · rcases ringU0 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, V2U0, V2U1, V2U2, V2U3, capPU4, gapS, gapT, ss1U, st1U, violU]
                · linarith only [hb4, hb5, hr4, hr5, H1U0, H2U4, V1S0, V1T0, V1T1, V2S1, V2S2, V2S3, V2T2, V2T3, V2U3, capPU0, capQU3, covP0, covQ4, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
              · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb6 | hb6
                · rcases ringS3 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb0, hb3, hb5, hr4, hr6, H1U2, H2U4, V1S2, V2S3, V2T2, V2T3, V2U2, V2U3, covP2, covQ4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb4, hb6, hr4, hr6, H1S0, H2S3, V1S0, V2S1, V2S2, V2U3, capPU4, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb7 | hb7
                  · rcases ringS4 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb3, hb5, hr4, hr7, H1U1, H2U4, V1T1, V2T2, V2T3, V2U1, V2U2, V2U3, covP1, covQ4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                    · linarith only [hb4, hb7, hr4, hr7, H1S0, H2S4, H2U4, V1S0, V2S1, V2S2, V2S3, V2U3, capQS4, capQU3, capQU4, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb4, hb0, hb1, hb5, hb6, hb7, hr4, H1S0, H2U4, V1S0, V2S1, V2U2, V2U3, capQU4, covQ2, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
          · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb5 | hb5
            · rcases ringU0 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne0]
              · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
                · rcases ringU3 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb4, hr5, hr6, H1U0, V1U0, V1U1, V1U2, capPU0, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hr5, hr6, H1U0, V1S0, V1T0, V1T1, V2S1, V2S2, V2T2, capPU3, covP0, covQ3, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hr5, hr7, H1U0, H2U5, V1U0, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hr5, hr7, H1U0, H2U5, V1S0, V1T0, V1T1, V2S1, V2S2, V2S3, V2S4, V2T2, V2T3, V2T4, V2U4, capQU4, covP0, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                    · rcases ringU6 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hr5, hr8, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, capQU0, gapS, gapT, ss1U, st1U, violU]
                      · linarith only [hb5, hb8, hr5, hr8, V1S0, V1T0, V1T1, V2S1, V2S2, V2S3, V2S4, V2S5, V2T2, V2T3, V2T4, V2T5, capPU6, capQU0, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                    · linarith only [hb5, hb2, hb3, hb4, hb6, hb7, hb8, hr5, H1U0, V1T1, V1U0, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb6 | hb6
              · rcases ringU5 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne5]
                · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb7 | hb7
                  · rcases ringS3 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb0, hb5, hr6, hr7, H1U2, H2U5, V1S2, V2U2, V2U3, V2U4, covP2, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hr7, H1S0, H2S3, V1S0, V2S1, V2S2, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb8 | hb8
                    · rcases ringS5 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hb3, hb5, hr6, hr8, H1U1, H2U5, V1T1, V2T2, V2T3, V2T4, V2U1, V2U2, V2U3, V2U4, covP1, covQ5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                      · linarith only [hb6, hb8, hr8, H1S0, V1S0, V1S5, V2S1, V2S2, V2S3, V2S4, capPS6, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · linarith only [hb6, hb0, hb1, hb5, hb7, hb8, hr6, H1S0, V1S0, V2S1, V2U2, V2U3, V2U4, capPU5, covQ2, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb7 | hb7
                · rcases ringU3 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne3]
                  · linarith only [hb7, hb0, hb1, hb4, hb5, hb6, hr7, H1S0, V1S0, V2S1, V2U2, capPU3, covQ2, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb2, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb9 | hb9
                      · rcases ringS3 hb9 with hr9 | hr9
                        · linarith only [hb8, hb9, hb0, hb5, hr8, hr9, H1U2, H2U6, V1S2, V2U2, V2U3, V2U4, V2U5, capQU6, covP2, gapS, gapT, ss1U, st1U, violU]
                        · linarith only [hb8, hb9, hb0, hb2, hb4, hb5, hb6, hb7, hr8, hr9, H1S0, V1S0, V2S1, V2S2, V2U5, capPS3, capPU6, capQU5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                      · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb10 | hb10
                        · rcases ringS5 hb10 with hr10 | hr10
                          · linarith only [hb10, hb8, hb3, hb5, hr10, hr8, H1U1, H2U6, V1T1, V2S5, V2T2, V2T3, V2T4, V2T5, V2U1, V2U2, V2U3, V2U4, V2U5, covP1, covQ6, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                          · linarith only [hb10, hb8, hb0, hb2, hb4, hb5, hb6, hb7, hr10, hr8, H1S0, V1S0, V2S1, V2S2, V2S3, V2S4, V2U5, capPS5, capPU6, capQU5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                        · linarith only [hb8, hb0, hb1, hb10, hb5, hb9, hr8, H1S0, V1S0, V2S1, V2U2, V2U3, V2U4, V2U5, capPU6, covQ2, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb2, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_1_3 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 1 + Sq 1 = 0) (gapT : Tp 3 + Tq 3 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T1 := hT.h1 1
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U3 := hU.h1 3
  have H1U5 := hU.h1 5
  have H2S4 := hS.h2 4
  have H2T4 := hT.h2 4
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S3 := hS.v1 3 4 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T3 := hT.v2 3 4 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS3 := hS.capP 3
  have capPS4 := hS.capP 4
  have capPS5 := hS.capP 5
  have capPU0 := hU.capP 0
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS4 := hS.capQ 4
  have capQT1 := hT.capQ 1
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP3 := covP 3
  have covP4 := covP 4
  have covQ1 := covQ 1
  have covQ3 := covQ 3
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS3 := hS.ring 3
  have ringS4 := hS.ring 4
  have ringS5 := hS.ring 5
  have ringT1 := hT.ring 1
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have stRS := hS.stR
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb0 | hb0
  · rcases ringU1 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne1]
    · linarith only [hb0, hr0, V1T1, V1T2, capQU1, covP1, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb1 | hb1
    · rcases ringU3 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne3]
      · linarith only [hb1, hr1, H1S0, H2U3, V1S0, V2S1, V2S2, capQU3, covQ3, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb2 | hb2
      · rcases ringS3 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP3, covQ3, gapS, gapT, ne3]
        · linarith only [hb2, hr2, H1S0, V1S0, V2S1, V2S2, capPS3, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb3 | hb3
        · rcases ringU4 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, gapS, gapT, ne4]
          · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
            · rcases ringU0 hb4 with hr4 | hr4
              · linarith only [hb3, hb4, hr3, hr4, V2U0, V2U1, V2U2, V2U3, capPU4, gapS, gapT, ss1U, st1U, violU]
              · linarith only [hb3, hb4, hr3, hr4, H1U0, V1S0, V1T0, V1T1, V1T2, V2S1, V2S2, V2S3, V2T3, capPU4, covP0, covQ4, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
            · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb5 | hb5
              · rcases ringS4 hb5 with hr5 | hr5
                · linarith only [hb3, hb5, hb0, hb4, hr3, hr5, H1U3, H2U4, V1S3, V2T3, V2U3, covP3, covQ4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                · linarith only [hb3, hb5, hr3, hr5, H1S0, V1S0, V2S1, V2S2, V2S3, capPS4, capPU4, capQU4, gapS, gapT, ss1S, ssRS, st1S, violS]
              · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb6 | hb6
                · rcases ringS5 hb6 with hr6 | hr6
                  · linarith only [hb3, hb6, hb4, hr3, hr6, H1T1, H2T4, V1S4, V1T1, V1T2, V2T3, V2U1, V2U2, V2U3, covP4, covQ1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb3, hb6, hr3, hr6, H1S0, V1S0, V2S1, V2S2, V2S3, V2S4, V2U3, capPS5, capPU4, capQU3, gapS, gapT, ss1S, ssRS, st1S, violS]
                · linarith only [hb3, hb0, hb2, hb4, hb5, hb6, hr3, H1S0, V1S0, V2S1, V2S2, V2U3, capPU4, covQ3, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
        · rcases Nat.eq_zero_or_pos (Ta 1 + Tc 1) with hb4 | hb4
          · rcases ringT1 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, covP1, covQ1, gapS, gapT, ne1]
            · linarith only [hb4, hr4, V1T1, V1T2, capQT1, gapS, gapT, ss1T, st1T, violT]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb6 | hb6
                · rcases ringU0 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb2, hb3, hr5, hr6, H1S0, H1U0, H2U3, V1S0, V1U2, V2S1, V2S2, V2U0, V2U1, covQ3, gapS, gapT, ne0, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hb4, hr5, hr6, H1T1, H1U0, H2U3, V1S0, V1T0, V1T1, V1T2, V1U0, V1U2, V2S1, V2S2, V2U1, capPU0, covP0, covP1, covQ1, covQ3, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · linarith only [hb5, hb2, hb3, hb4, hb6, hr5, H1S0, H1U1, H2U2, H2U3, V1S0, V1T1, V1T2, V1U2, V2S1, V2S2, V2U1, capQU2, covP1, covQ3, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, stRS, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb6 | hb6
              · rcases ringU0 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne0]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hr6, hr7, H1U0, V1U0, V1U1, V1U2, V1U3, V1U4, capPU0, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hr6, hr7, H1U0, H2U5, V1S0, V1T0, V1T1, V1T2, V2S1, V2S2, V2S3, V2S4, V2T3, V2T4, V2U4, capQU4, covP0, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                    · rcases ringU6 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hr6, hr8, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, capQU0, gapS, gapT, ss1U, st1U, violU]
                      · linarith only [hb6, hb8, hr6, hr8, V1S0, V1T0, V1T1, V1T2, V2S1, V2S2, V2S3, V2S4, V2S5, V2T3, V2T4, V2T5, capPU6, capQU0, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                    · linarith only [hb6, hb1, hb3, hb4, hb5, hb7, hb8, hr6, V1T1, V1T2, V1U0, capQU0, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb8 | hb8
                    · rcases ringS4 hb8 with hr8 | hr8
                      · linarith only [hb7, hb8, hb0, hb4, hb5, hb6, hr7, hr8, H1U3, H2U5, V1S3, V2S4, V2T3, V2T4, V2U3, V2U4, covP3, covQ5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                      · linarith only [hb7, hb8, hr7, hr8, H1S0, H1U5, H2S4, V1S0, V2S1, V2S2, V2S3, capPU5, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · linarith only [hb7, hb0, hb2, hb5, hb6, hb8, hr7, H1S0, V1S0, V2S1, V2S2, V2U3, V2U4, capPU5, covQ3, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb3, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb9 | hb9
                      · rcases ringS4 hb9 with hr9 | hr9
                        · linarith only [hb8, hb9, hb0, hb5, hb6, hr8, hr9, H1U3, H2U6, V1S3, V2U3, V2U4, V2U5, capQU6, covP3, gapS, gapT, ss1U, st1U, violU]
                        · linarith only [hb8, hb9, hb0, hb1, hb3, hb5, hb6, hb7, hr8, hr9, H1S0, V1S0, V1S4, V2S1, V2S2, V2S3, V2U5, capPS5, capPU6, capQU5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                      · linarith only [hb8, hb0, hb2, hb5, hb6, hb9, hr8, H1S0, V1S0, V2S1, V2S2, V2U3, V2U4, V2U5, capPU6, covQ3, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb3, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_1_4 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 1 + Sq 1 = 0) (gapT : Tp 4 + Tq 4 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1T1 := hT.h1 1
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U4 := hU.h1 4
  have H2S4 := hS.h2 4
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS5 := hS.capP 5
  have capPT0 := hT.capP 0
  have capPU0 := hU.capP 0
  have capPU3 := hU.capP 3
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS4 := hS.capQ 4
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP4 := covP 4
  have covQ1 := covQ 1
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS4 := hS.ring 4
  have ringS5 := hS.ring 5
  have ringT1 := hT.ring 1
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have stRS := hS.stR
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb0 | hb0
  · rcases ringU1 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne1]
    · linarith only [hb0, hr0, V1T1, V1T2, V1T3, capQU1, covP1, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb1 | hb1
    · rcases ringU4 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne4]
      · linarith only [hb1, hr1, H1S0, V1S0, V1U4, V2S1, V2S2, V2S3, capPU5, covQ4, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb2 | hb2
      · rcases ringS4 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP4, covQ4, gapS, gapT, ne4]
        · linarith only [hb2, hr2, H1S0, H2S4, V1S0, V2S1, V2S2, V2S3, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 1 + Tc 1) with hb3 | hb3
        · rcases ringT1 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP1, covQ1, gapS, gapT, ne1]
          · linarith only [hb3, hr3, H1T0, V1T1, V1T2, V1T3, V2T0, capPT0, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb4 | hb4
          · rcases ringU5 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne5]
            · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb5 | hb5
              · rcases ringU0 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, V1U5, V2U0, V2U1, V2U2, V2U3, V2U4, capPU6, gapS, gapT, ss1U, st1U, violU]
                · linarith only [hb4, hb5, hr4, hr5, H1U0, V1S0, V1T0, V1T1, V1T2, V1T3, V1U5, V2S1, V2S2, V2S3, V2S4, V2T4, capPU0, capPU6, covP0, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
              · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb6 | hb6
                · rcases ringU2 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb0, hb5, hr4, hr6, V2U2, V2U3, V2U4, capPU5, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hb5, hr4, hr6, H1S0, H1U1, H2S4, V1S0, V1T1, V1T2, V1T3, V1U2, V1U3, V2S1, V2S2, V2S3, V2S4, V2T4, V2U1, V2U4, capPU5, capQU4, covP1, covP4, covQ4, covQ5, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb7 | hb7
                  · rcases ringS5 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb0, hb3, hb5, hb6, hr4, hr7, H1U4, H2U5, V1S4, V2T4, V2U4, covP4, covQ5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                    · linarith only [hb4, hb7, hr7, H1S0, V1S0, V2S1, V2S2, V2S3, V2S4, capPS5, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb4, hb0, hb2, hb5, hb6, hb7, hr4, H1S0, H2U6, V1S0, V1U5, V2S1, V2S2, V2S3, V2U4, capQU6, covQ4, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
          · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb5 | hb5
            · rcases ringU0 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne0]
              · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb6 | hb6
                · rcases ringU2 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb1, hb4, hr5, hr6, H1U0, V1U0, V1U1, capPU0, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hb4, hr5, hr6, H1T1, H1U0, H2U4, V1S0, V1T0, V1T1, V1T2, V1T3, V1U0, V1U2, V1U3, V2S1, V2S2, V2S3, V2U1, covP0, covP1, covQ1, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb7 | hb7
                  · rcases ringU3 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb1, hb4, hr5, hr7, H1U0, H2U3, V1U0, V1U1, V1U2, gapS, gapT, ne3, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hb2, hb3, hb4, hb6, hr5, hr7, H1U0, H2U4, V1S0, V1T0, V1T1, V1T2, V1T3, V1U0, V1U3, V2S1, V2S2, V2S3, capPU3, capQU3, covP0, covP1, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                    · rcases ringU6 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hr5, hr8, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, capQU0, gapS, gapT, ss1U, st1U, violU]
                      · linarith only [hb5, hb8, hr5, hr8, V1S0, V1T0, V1T1, V1T2, V1T3, V2S1, V2S2, V2S3, V2S4, V2S5, V2T4, V2T5, capPU6, capQU0, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                    · linarith only [hb5, hb1, hb3, hb4, hb6, hb7, hb8, hr5, H1U0, V1T1, V1T2, V1T3, V1U0, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
              · rcases ringU3 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne3]
                · linarith only [hb6, hb2, hb3, hb4, hb5, hr6, H1S0, H1U1, H2U3, H2U4, V1S0, V1T1, V1T2, V1T3, V1U3, V2S1, V2S2, V2S3, V2U1, V2U2, capQU3, covP1, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, stRS, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb7 | hb7
                · rcases ringU2 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne2]
                  · linarith only [hb7, hb2, hb3, hb4, hb5, hr7, H1S0, H1U1, H2U4, V1S0, V1T1, V1T2, V1T3, V1U2, V1U3, V2S1, V2S2, V2S3, V2U1, covP1, covQ4, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb2, hb5, hb6, hb7, hr8, H1S0, H2U6, V1S0, V2S1, V2S2, V2S3, V2U4, V2U5, capQU6, covQ4, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_1_5 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 1 + Sq 1 = 0) (gapT : Tp 5 + Tq 5 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1T1 := hT.h1 1
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H2S5 := hS.h2 5
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS5 := hS.capP 5
  have capPT0 := hT.capP 0
  have capPU0 := hU.capP 0
  have capPU2 := hU.capP 2
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP5 := covP 5
  have covQ1 := covQ 1
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS5 := hS.ring 5
  have ringT1 := hT.ring 1
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have stRS := hS.stR
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb0 | hb0
  · rcases ringU1 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne1]
    · linarith only [hb0, hr0, V1T1, V1T2, V1T3, V1T4, capQU1, covP1, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb1 | hb1
    · rcases ringU5 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne5]
      · linarith only [hb1, hr1, H1S0, V1S0, V2S1, V2S2, V2S3, V2S4, capPU5, covQ5, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb2 | hb2
      · rcases ringS5 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP5, covQ5, gapS, gapT, ne5]
        · linarith only [hb2, hr2, H1S0, V1S0, V2S1, V2S2, V2S3, V2S4, capPS5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 1 + Tc 1) with hb3 | hb3
        · rcases ringT1 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP1, covQ1, gapS, gapT, ne1]
          · linarith only [hb3, hr3, H1T0, V1T1, V1T2, V1T3, V1T4, V2T0, capPT0, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb4 | hb4
          · rcases ringU4 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne4]
            · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb5 | hb5
              · rcases ringU6 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hb3, hr4, hr5, H1U1, V1T1, V1T2, V1T3, V1T4, V1U4, V1U5, V2U1, V2U2, V2U3, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                · linarith only [hb4, hb5, hb2, hb3, hr4, hr5, H1S0, H1U1, H2S5, H2U4, V1S0, V1T1, V1T2, V1T3, V1T4, V1U4, V2S1, V2S2, V2S3, V2S4, V2S5, V2T5, V2U1, V2U2, V2U3, V2U5, capPU6, capQU3, capQU5, covP1, covP5, covQ5, covQ6, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, stRS, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb6 | hb6
                · rcases ringU0 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb2, hb5, hr4, hr6, H1S0, H1U0, H2U5, V1S0, V1U4, V2S1, V2S2, V2S3, V2S4, V2U0, V2U1, V2U2, V2U3, covQ5, gapS, gapT, ne0, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hb5, hr4, hr6, H1T1, H1U0, H1U4, H2U5, V1S0, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V1U4, V2S1, V2S2, V2S3, V2S4, V2U1, V2U2, V2U3, capPU0, capPU4, covP0, covP1, covQ1, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · linarith only [hb4, hb2, hb3, hb5, hb6, hr4, H1S0, H1U1, H2U5, V1S0, V1T1, V1T2, V1T3, V1T4, V1U4, V2S1, V2S2, V2S3, V2S4, V2U1, V2U2, V2U3, capPU4, capQU3, covP1, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, stRS, violS, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb5 | hb5
            · rcases ringU0 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne0]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb6 | hb6
                · rcases ringU6 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hr5, hr6, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, capQU0, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hr5, hr6, H1U0, V1S0, V1T0, V1T1, V1T2, V1T3, V1T4, V2S1, V2S2, V2S3, V2S4, V2S5, V2T5, capPU0, capPU6, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb7 | hb7
                  · rcases ringU2 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb1, hb4, hb6, hr5, hr7, H1U0, H2U2, V1U0, V1U1, gapS, gapT, ne2, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hb2, hb3, hb6, hr5, hr7, H1T1, H1U0, H2U2, H2U5, V1S0, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V1U2, V1U3, V1U4, V2S1, V2S2, V2S3, V2S4, V2U1, capPU2, capQU2, covP0, covP1, covQ1, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb8 | hb8
                    · rcases ringU3 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hb1, hb4, hb6, hr5, hr8, H1U0, H2U3, V1U0, V1U1, V1U2, gapS, gapT, ne3, ss1U, st1U, violU]
                      · linarith only [hb5, hb8, hb2, hb3, hb6, hb7, hr5, hr8, H1U0, H1U3, H2U5, V1S0, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V1U3, V1U4, V2S1, V2S2, V2S3, V2S4, covP0, covP1, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                    · linarith only [hb5, hb1, hb3, hb4, hb6, hb7, hb8, hr5, H1U0, V1T1, V1T2, V1T3, V1T4, V1U0, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
              · rcases ringU3 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne3]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                  · rcases ringU6 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb3, hb5, hr6, hr7, H1U1, V1T1, V1T2, V1T3, V1T4, V1U3, V1U4, V1U5, V2U1, V2U2, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                    · linarith only [hb6, hb7, hb2, hb3, hb4, hb5, hr6, hr7, H1S0, H1U1, H2U3, H2U6, V1S0, V1T1, V1T2, V1T3, V1T4, V2S1, V2S2, V2S3, V2S4, V2S5, V2T5, V2U1, V2U2, V2U5, capQU6, covP1, covQ5, covQ6, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                  · linarith only [hb6, hb2, hb3, hb5, hb7, hr6, H1S0, H1U1, H2U5, V1S0, V1T1, V1T2, V1T3, V1T4, V1U3, V1U4, V2S1, V2S2, V2S3, V2S4, V2U1, V2U2, capPU3, capQU3, covP1, covQ5, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                · rcases ringU6 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne6]
                  · linarith only [hb7, hb0, hb2, hb4, hb5, hb6, hr7, H1S0, H2U6, V1S0, V2S1, V2S2, V2S3, V2S4, V2U5, capQU6, covQ5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb8 | hb8
                  · rcases ringU2 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne2, ss1U, st1U, violU]
                    · linarith only [hb8, hb1, hb3, hb4, hb5, hb6, hb7, hr8, H1U1, V1T1, V1T2, V1T3, V1T4, V1U2, V2U1, capPU3, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_1_6 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 1 + Sq 1 = 0) (gapT : Tp 6 + Tq 6 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1S1 := hS.h1 1
  have H1T0 := hT.h1 0
  have H1T1 := hT.h1 1
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U5 := hU.h1 5
  have H2S6 := hS.h2 6
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1T5 := hT.v1 5 6 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have capPT0 := hT.capP 0
  have capPU1 := hU.capP 1
  have capPU2 := hU.capP 2
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capQS0 := hS.capQ 0
  have capQT0 := hT.capQ 0
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have capQU5 := hU.capQ 5
  have covP0 := covP 0
  have covP1 := covP 1
  have covP6 := covP 6
  have covQ0 := covQ 0
  have covQ1 := covQ 1
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringT1 := hT.ring 1
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have stRS := hS.stR
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb0 | hb0
  · rcases ringU1 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne1]
    · linarith only [hb0, hr0, V1T1, V1T2, V1T3, V1T4, V1T5, capQU1, covP1, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb1 | hb1
    · rcases ringU6 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne6]
      · linarith only [hb1, hr1, H1S0, H2U6, V1S0, V2S1, V2S2, V2S3, V2S4, V2S5, covQ6, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb2 | hb2
      · rcases ringS6 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP6, covQ6, gapS, gapT, ne6]
        · linarith only [hb2, hr2, H1S0, H2S6, V1S0, V2S1, V2S2, V2S3, V2S4, V2S5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 1 + Tc 1) with hb3 | hb3
        · rcases ringT1 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP1, covQ1, gapS, gapT, ne1]
          · linarith only [hb3, hr3, H1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V2T0, capPT0, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb5 | hb5
              · rcases ringS0 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT0, covP0, covQ0, gapS, gapT, ss1T, st1T, violT]
                · linarith only [hb4, hb5, hb2, hr4, hr5, H2U6, V1S0, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, capQS0, capQU0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
                · rcases ringU3 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb1, hr4, hr6, H1U0, H2U3, V1U0, V1U1, V1U2, gapS, gapT, ne3, ss1U, st1U, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hb5, hr4, hr6, H1T1, H1U0, H1U3, H2U6, V1S0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U3, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, V2U1, V2U2, capPU3, covP0, covP1, covQ1, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb7 | hb7
                  · rcases ringU4 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb1, hr4, hr7, H1U0, H2U4, V1U0, V1U1, V1U2, V1U3, gapS, gapT, ne4, ss1U, st1U, violU]
                    · linarith only [hb4, hb7, hb2, hb3, hb5, hb6, hr4, hr7, H1U0, H2U6, V1S0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, capPU4, capQU4, covP0, covP1, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb8 | hb8
                    · rcases ringU2 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hb1, hb6, hb7, hr4, hr8, H1U0, H2U2, V1U0, V1U1, gapS, gapT, ne2, ss1U, st1U, violU]
                      · linarith only [hb4, hb8, hb2, hb3, hb5, hr4, hr8, H1T1, H1U2, H2U6, V1S0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U2, V1U3, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, V2U1, capPU1, capPU2, capQU0, covP0, covP1, covQ1, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                    · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb9 | hb9
                      · rcases ringU5 hb9 with hr9 | hr9
                        · linarith only [hb4, hb9, hb1, hr4, hr9, V1U0, V1U1, V1U2, V1U3, V1U4, capQU0, gapS, gapT, ss1U, st1U, violU]
                        · linarith only [hb4, hb9, hb2, hb3, hb5, hb6, hb7, hb8, hr4, hr9, H2U6, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, capQU0, capQU5, covP1, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                      · linarith only [hb4, hb1, hb3, hb6, hb7, hb8, hb9, hr4, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, capQU0, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb6 | hb6
                · rcases ringT0 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb2, hb4, hr5, hr6, H1S1, H2U6, V1U2, V1U3, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, V2T0, V2U1, covQ1, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                  · linarith only [hb5, hb6, hr6, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capPT0, gapS, gapT, ss1T, st1T, violT]
                · linarith only [hb5, hb2, hb3, hb4, hb6, hr5, H1S0, H1U1, H2U2, H2U6, V1S0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U2, V1U3, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, V2U1, capQU2, covP1, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, stRS, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
              · rcases ringU4 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne4]
                · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb7 | hb7
                  · rcases ringT0 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb2, hb4, hr6, hr7, H1S1, H2U6, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, V2T0, V2U1, V2U2, V2U3, covQ1, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · linarith only [hb6, hb7, hr7, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capPT0, gapS, gapT, ss1T, st1T, violT]
                  · linarith only [hb6, hb2, hb3, hb4, hb7, hr6, H1S0, H1U1, H2U4, H2U6, V1S0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U4, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, V2U1, V2U2, V2U3, capQU3, covP1, covQ6, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · linarith only [hb7, hb0, hb2, hb4, hb5, hb6, hr7, H1S0, H1U5, H2U6, V1S0, V1U5, V2S1, V2S2, V2S3, V2S4, V2S5, covQ6, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb8 | hb8
                  · rcases ringU3 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne3, ss1U, st1U, violU]
                    · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb9 | hb9
                      · rcases ringT0 hb9 with hr9 | hr9
                        · linarith only [hb8, hb9, hb1, hb4, hb6, hb7, hr8, hr9, V2T0, V2U1, V2U2, capPU3, covQ1, gapS, gapT, ss1U, st1U, violU]
                        · linarith only [hb8, hb9, hb0, hb1, hb4, hb5, hb6, hb7, hr9, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT0, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                      · linarith only [hb8, hb1, hb3, hb4, hb6, hb7, hb9, hr8, H1U1, H2U3, V1T1, V1T2, V1T3, V1T4, V1T5, V2U1, V2U2, capQU3, covP1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_2_2 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 2 + Sq 2 = 0) (gapT : Tp 2 + Tq 2 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have covP2 := covP 2
  have covQ2 := covQ 2
  have ne2 := ne 2
  linarith only [covP2, covQ2, gapS, gapT, ne2]

set_option maxHeartbeats 4000000 in
theorem case_2_3 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 2 + Sq 2 = 0) (gapT : Tp 3 + Tq 3 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1T2 := hT.h1 2
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U5 := hU.h1 5
  have H2S4 := hS.h2 4
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S3 := hS.v1 3 4 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1S5 := hS.v1 5 6 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T3 := hT.v2 3 4 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS3 := hS.capP 3
  have capPS5 := hS.capP 5
  have capPS6 := hS.capP 6
  have capPT2 := hT.capP 2
  have capPU0 := hU.capP 0
  have capPU1 := hU.capP 1
  have capPU2 := hU.capP 2
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS0 := hS.capQ 0
  have capQS4 := hS.capQ 4
  have capQU0 := hU.capQ 0
  have capQU3 := hU.capQ 3
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP3 := covP 3
  have covQ0 := covQ 0
  have covQ2 := covQ 2
  have covQ3 := covQ 3
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS3 := hS.ring 3
  have ringS4 := hS.ring 4
  have ringS5 := hS.ring 5
  have ringT2 := hT.ring 2
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb0 | hb0
  · rcases ringU2 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne2]
    · linarith only [hb0, hr0, H1T2, V1T2, covP2, covQ2, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Sa 3 + Sc 3) with hb1 | hb1
    · rcases ringS3 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, covP3, covQ3, gapS, gapT, ne3]
      · linarith only [hb1, hr1, H1S0, V1S0, V1S1, V2S2, capPS3, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb2 | hb2
      · rcases ringU3 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, gapS, gapT, ne3]
        · linarith only [hb2, hb1, hr2, H1S0, V1S0, V1S1, V2S2, capPU3, covQ3, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 2 + Tc 2) with hb3 | hb3
        · rcases ringT2 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP2, covQ2, gapS, gapT, ne2]
          · linarith only [hb3, hr3, H1T2, V1T2, capPT2, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb5 | hb5
              · rcases ringU4 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, H1U0, H2U4, V1U0, V1U1, V1U2, V1U3, gapS, gapT, ne4, ss1U, st1U, violU]
                · linarith only [hb4, hb5, hr4, hr5, H1U0, H2U4, V1S0, V1S1, V1T0, V1T1, V1T2, V2S2, V2S3, V2T3, V2U3, capQU3, covP0, covQ4, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb6 | hb6
                · rcases ringU5 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hr4, hr6, H1U0, H2U5, V1U0, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                  · linarith only [hb4, hb6, hr4, hr6, H1U0, V1S0, V1S1, V1T0, V1T1, V1T2, V2S2, V2S3, V2S4, V2T3, V2T4, capPU5, covP0, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                  · rcases ringU6 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hr4, hr7, H1U0, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, capPU0, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb4, hb7, hr4, hr7, H1U0, H2U6, V1S0, V1S1, V1T0, V1T1, V1T2, V2S2, V2S3, V2S4, V2S5, V2T3, V2T4, V2T5, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb8 | hb8
                    · rcases ringS0 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hr4, hr8, H1T0, V1T0, V1T1, V1T2, covP0, covQ0, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb4, hb8, hb1, hb5, hb6, hb7, hr4, hr8, H1U0, H2U3, V1S0, V1S1, V1U0, V1U1, V1U2, V2S2, capQS0, covQ3, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · linarith only [hb4, hb1, hb5, hb6, hb7, hb8, hr4, H1U0, H2U3, V1S0, V1S1, V1T0, V1T1, V1T2, V1U0, V1U1, V1U2, V2S2, covP0, covQ3, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb5 | hb5
            · rcases ringU4 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne4]
              · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb6 | hb6
                · rcases ringU1 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb4, hr5, hr6, V2U1, V2U2, V2U3, capPU4, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hr5, hr6, H1U1, V1S1, V1T1, V1T2, V2S2, V2S3, V2T3, capPU4, covP1, covQ4, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb7 | hb7
                  · rcases ringS4 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb0, hb3, hb4, hb6, hr5, hr7, H1U3, H2U4, V1S3, V2T3, V2U3, covP3, covQ4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                    · linarith only [hb5, hb7, hr7, H1S0, H2S4, V1S0, V1S1, V2S2, V2S3, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
                  · linarith only [hb5, hb0, hb1, hb4, hb6, hb7, hr5, H1S0, H2U4, V1S0, V1S1, V2S2, V2U3, covQ3, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
            · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb6 | hb6
              · rcases ringU1 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne1]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb4, hr6, hr7, H1U1, H2U5, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hr6, hr7, H1U1, H2U5, V1S1, V1T1, V1T2, V2S2, V2S3, V2S4, V2T3, V2T4, capPU1, covP1, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                    · rcases ringU6 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hb4, hr6, hr8, H1U1, H2U6, V1U1, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                      · linarith only [hb6, hb8, hr6, hr8, H1U1, H2U6, V1S1, V1T1, V1T2, V1U1, V2S2, V2S3, V2S4, V2S5, V2T3, V2T4, V2T5, capPU2, capQU6, covP1, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                    · linarith only [hb6, hb2, hb3, hb4, hb5, hb7, hb8, hr6, V1T2, V1U1, V2U0, capQU0, covP2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb8 | hb8
                    · rcases ringS5 hb8 with hr8 | hr8
                      · linarith only [hb7, hb8, hb3, hb4, hb6, hr7, hr8, H1U2, H2U5, V1T2, V2T3, V2T4, V2U2, V2U3, V2U4, covP2, covQ5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                      · linarith only [hb7, hb8, hr7, hr8, H1S0, H1U5, V1S0, V1S1, V1S5, V2S2, V2S3, V2S4, capPS6, capPU5, gapS, gapT, ss1S, ssRS, st1S, violS]
                    · linarith only [hb7, hb0, hb1, hb4, hb6, hb8, hr7, H1S0, V1S0, V1S1, V2S2, V2U3, V2U4, capPU5, covQ3, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb2, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb9 | hb9
                      · rcases ringS4 hb9 with hr9 | hr9
                        · linarith only [hb8, hb9, hb0, hb4, hb6, hr8, hr9, H1U3, H2U6, V1S3, V2U3, V2U4, V2U5, capQU6, covP3, gapS, gapT, ss1U, st1U, violU]
                        · linarith only [hb8, hb9, hb0, hb2, hb4, hb5, hb6, hb7, hr8, hr9, H1S0, V1S0, V1S1, V1S4, V2S2, V2S3, V2U5, capPS5, capPU6, capQU5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                      · linarith only [hb8, hb0, hb1, hb4, hb6, hb9, hr8, H1S0, V1S0, V1S1, V2S2, V2U3, V2U4, V2U5, capPU6, covQ3, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb2, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_2_4 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 2 + Sq 2 = 0) (gapT : Tp 4 + Tq 4 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1T2 := hT.h1 2
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H2S4 := hS.h2 4
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPT0 := hT.capP 0
  have capPT2 := hT.capP 2
  have capPU0 := hU.capP 0
  have capPU1 := hU.capP 1
  have capPU2 := hU.capP 2
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS4 := hS.capQ 4
  have capQU0 := hU.capQ 0
  have capQU3 := hU.capQ 3
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP4 := covP 4
  have covQ2 := covQ 2
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS4 := hS.ring 4
  have ringT0 := hT.ring 0
  have ringT2 := hT.ring 2
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb0 | hb0
  · rcases ringU2 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne2]
    · linarith only [hb0, hr0, H1T2, V1T2, V1T3, covP2, covQ2, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb1 | hb1
    · rcases ringU4 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne4]
      · linarith only [hb1, hr1, H1S0, V1S0, V1S1, V1U4, V2S2, V2S3, capPU5, covQ4, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb2 | hb2
      · rcases ringS4 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP4, covQ4, gapS, gapT, ne4]
        · linarith only [hb2, hr2, H1S0, H2S4, V1S0, V1S1, V2S2, V2S3, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 2 + Tc 2) with hb3 | hb3
        · rcases ringT2 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP2, covQ2, gapS, gapT, ne2]
          · linarith only [hb3, hr3, H1T2, V1T2, V1T3, capPT2, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb5 | hb5
              · rcases ringU5 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, H1U0, H2U5, V1U0, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                · linarith only [hb4, hb5, hr4, hr5, H1U0, V1S0, V1S1, V1T0, V1T1, V1T2, V1T3, V1U5, V2S2, V2S3, V2S4, V2T4, capPU6, covP0, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb6 | hb6
                · rcases ringU6 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hr4, hr6, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, capQU0, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb4, hb6, hr4, hr6, H1U0, V1S0, V1S1, V1T0, V1T1, V1T2, V1T3, V2S2, V2S3, V2S4, V2S5, V2T4, V2T5, capPU0, capPU6, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb7 | hb7
                  · rcases ringU3 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb1, hb5, hb6, hr4, hr7, H1U0, H2U3, V1U0, V1U1, V1U2, gapS, gapT, ne3, ss1U, st1U, violU]
                    · linarith only [hb4, hb7, hb2, hb3, hb5, hb6, hr4, hr7, H1S0, H1T2, H1U0, H2U3, H2U4, V1S0, V1S1, V1T2, V1T3, V1U0, V1U1, V1U3, V2S2, V2S3, V2U2, capQU3, covP2, covQ2, covQ4, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb8 | hb8
                    · rcases ringT0 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hb2, hb5, hb6, hr4, hr8, H1U0, H2U4, V1S0, V1S1, V1U0, V1U1, V1U2, V1U3, V2S2, V2S3, covP0, covQ4, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                      · linarith only [hb4, hb8, hr8, H1T0, V1T0, V1T1, V1T2, V1T3, capPT0, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb4, hb1, hb3, hb5, hb6, hb7, hb8, hr4, V1T2, V1T3, V1U0, V1U1, capQU0, covP2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb5 | hb5
            · rcases ringU3 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne3]
              · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb6 | hb6
                · rcases ringU1 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb2, hb4, hr5, hr6, H1S0, H1U1, H2U4, V1S0, V1S1, V1U3, V2S2, V2S3, V2U1, V2U2, covQ4, gapS, gapT, ne1, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hb4, hr5, hr6, H1T2, H1U1, H2U3, H2U4, V1S1, V1T1, V1T2, V1T3, V1U1, V1U3, V2S2, V2S3, V2U2, capPU4, capQU3, covP1, covP2, covQ2, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · linarith only [hb5, hb2, hb3, hb4, hb6, hr5, H1S0, H1U2, H2U3, H2U4, V1S0, V1S1, V1T2, V1T3, V1U3, V2S2, V2S3, V2U2, capQU3, covP2, covQ4, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb6 | hb6
              · rcases ringU1 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne1]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb4, hr6, hr7, H1U1, H2U5, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hr6, hr7, H1U1, H2U5, V1S1, V1T1, V1T2, V1T3, V2S2, V2S3, V2S4, V2T4, capPU1, covP1, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                    · rcases ringU6 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hb4, hr6, hr8, H1U1, H2U6, V1U1, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                      · linarith only [hb6, hb8, hr6, hr8, H1U1, H2U6, V1S1, V1T1, V1T2, V1T3, V1U1, V2S2, V2S3, V2S4, V2S5, V2T4, V2T5, capPU2, capQU6, covP1, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                    · linarith only [hb6, hb1, hb3, hb4, hb5, hb7, hb8, hr6, V1T2, V1T3, V1U1, V2U0, capQU0, covP2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · linarith only [hb7, hb0, hb2, hb4, hb5, hb6, hr7, H1S0, H2U5, V1S0, V1S1, V2S2, V2S3, V2U4, covQ4, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb2, hb4, hb5, hb6, hr8, H1S0, H2U6, V1S0, V1S1, V2S2, V2S3, V2U4, V2U5, capQU6, covQ4, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_2_5 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 2 + Sq 2 = 0) (gapT : Tp 5 + Tq 5 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1T2 := hT.h1 2
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H2S2 := hS.h2 2
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T1 := hT.v2 1 2 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS5 := hS.capP 5
  have capPT0 := hT.capP 0
  have capPT2 := hT.capP 2
  have capPU1 := hU.capP 1
  have capPU2 := hU.capP 2
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQU0 := hU.capQ 0
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP5 := covP 5
  have covQ0 := covQ 0
  have covQ2 := covQ 2
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS5 := hS.ring 5
  have ringT0 := hT.ring 0
  have ringT2 := hT.ring 2
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have ssRT := hT.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb0 | hb0
  · rcases ringU2 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne2]
    · linarith only [hb0, hr0, H1T2, V1T2, V1T3, V1T4, covP2, covQ2, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb1 | hb1
    · rcases ringU5 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne5]
      · linarith only [hb1, hr1, H1S0, V1S0, V1S1, V2S2, V2S3, V2S4, capPU5, covQ5, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb2 | hb2
      · rcases ringS5 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP5, covQ5, gapS, gapT, ne5]
        · linarith only [hb2, hr2, H1S0, V1S0, V1S1, V2S2, V2S3, V2S4, capPS5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 2 + Tc 2) with hb3 | hb3
        · rcases ringT2 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP2, covQ2, gapS, gapT, ne2]
          · linarith only [hb3, hr3, H1T2, V1T2, V1T3, V1T4, capPT2, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb5 | hb5
              · rcases ringU6 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, H1U0, H2U6, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                · linarith only [hb4, hb5, hr4, hr5, V1S0, V1S1, V1T0, V1T1, V1T2, V1T3, V1T4, V2S2, V2S3, V2S4, V2S5, V2T5, capPU6, capQU0, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
              · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
                · rcases ringU3 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb1, hb5, hr4, hr6, H1U0, H2U3, V1U0, V1U1, V1U2, gapS, gapT, ne3, ss1U, st1U, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hb5, hr4, hr6, H1T2, H1U0, H1U3, H2U5, V1S0, V1S1, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V1U1, V1U3, V1U4, V2S2, V2S3, V2S4, V2U2, capPU3, covP0, covP2, covQ2, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb7 | hb7
                  · rcases ringU4 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb1, hb5, hr4, hr7, H1U0, H2U4, V1U0, V1U1, V1U2, V1U3, gapS, gapT, ne4, ss1U, st1U, violU]
                    · linarith only [hb4, hb7, hb2, hb3, hb5, hb6, hr4, hr7, H1U0, H2U5, V1S0, V1S1, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V1U1, V1U4, V2S2, V2S3, V2S4, capPU4, capQU4, covP0, covP2, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb8 | hb8
                    · rcases ringT0 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hb1, hb2, hb3, hb5, hb6, hb7, hr4, hr8, H1S0, H1U0, H2S2, H2U2, V1S0, V1S1, V1T2, V1T3, V1T4, V1U0, V1U1, V2T0, V2T1, covP0, covP2, covQ0, covQ2, gapS, gapT, ss1S, ss1T, ss1U, ssRT, st1S, st1T, st1U, violS, violT, violU]
                      · linarith only [hb4, hb8, hr8, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, capPT0, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb4, hb1, hb3, hb5, hb6, hb7, hb8, hr4, V1T2, V1T3, V1T4, V1U0, V1U1, capQU0, covP2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb5 | hb5
            · rcases ringU3 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne3]
              · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb6 | hb6
                · rcases ringU1 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb2, hb4, hr5, hr6, H1S0, H1U1, H2U5, V1S0, V1S1, V1U3, V1U4, V2S2, V2S3, V2S4, V2U1, V2U2, covQ5, gapS, gapT, ne1, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hb4, hr5, hr6, H1T2, H1U1, H2U3, H2U5, V1S1, V1T1, V1T2, V1T3, V1T4, V1U1, V1U3, V1U4, V2S2, V2S3, V2S4, V2U2, capPU4, capQU3, covP1, covP2, covQ2, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · linarith only [hb5, hb2, hb3, hb4, hb6, hr5, H1S0, H1U2, H2U3, H2U5, V1S0, V1S1, V1T2, V1T3, V1T4, V1U3, V1U4, V2S2, V2S3, V2S4, V2U2, capQU3, covP2, covQ5, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb6 | hb6
              · rcases ringU1 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne1]
                · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb7 | hb7
                  · rcases ringU4 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb1, hb4, hr6, hr7, H1U1, H2U4, V1U1, V1U2, V1U3, gapS, gapT, ne4, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hb2, hb3, hb4, hb5, hr6, hr7, H1U1, H1U4, H2U5, V1S1, V1T1, V1T2, V1T3, V1T4, V1U1, V1U4, V2S2, V2S3, V2S4, capPU1, covP1, covP2, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                    · rcases ringU6 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hb4, hr6, hr8, H1U1, H2U6, V1U1, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                      · linarith only [hb6, hb8, hr6, hr8, H1U1, H2U6, V1S1, V1T1, V1T2, V1T3, V1T4, V1U1, V2S2, V2S3, V2S4, V2S5, V2T5, capPU2, capQU6, covP1, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                    · linarith only [hb6, hb1, hb3, hb4, hb5, hb7, hb8, hr6, V1T2, V1T3, V1T4, V1U1, V2U0, capQU0, covP2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb7 | hb7
                · rcases ringU4 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne4]
                  · linarith only [hb7, hb0, hb2, hb4, hb5, hb6, hr7, H1S0, H1U4, H2U5, V1S0, V1S1, V1U4, V2S2, V2S3, V2S4, covQ5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb2, hb4, hb5, hb6, hb7, hr8, H1S0, H2U6, V1S0, V1S1, V2S2, V2S3, V2S4, V2U5, capQU6, covQ5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_2_6 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 2 + Sq 2 = 0) (gapT : Tp 6 + Tq 6 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T2 := hT.h1 2
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H1U5 := hU.h1 5
  have H2S2 := hS.h2 2
  have H2S6 := hS.h2 6
  have H2T0 := hT.h2 0
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1T5 := hT.v1 5 6 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T1 := hT.v2 1 2 (by decide)
  have V2U2 := hU.v2 2 3 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have capPT2 := hT.capP 2
  have capPU1 := hU.capP 1
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS0 := hS.capQ 0
  have capQT0 := hT.capQ 0
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have capQU5 := hU.capQ 5
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP6 := covP 6
  have covQ0 := covQ 0
  have covQ2 := covQ 2
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringT2 := hT.ring 2
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have ssRT := hT.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb0 | hb0
  · rcases ringU2 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne2]
    · linarith only [hb0, hr0, H1T2, V1T2, V1T3, V1T4, V1T5, covP2, covQ2, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb1 | hb1
    · rcases ringU6 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne6]
      · linarith only [hb1, hr1, H1S0, H2U6, V1S0, V1S1, V2S2, V2S3, V2S4, V2S5, covQ6, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb2 | hb2
      · rcases ringS6 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP6, covQ6, gapS, gapT, ne6]
        · linarith only [hb2, hr2, H1S0, H2S6, V1S0, V1S1, V2S2, V2S3, V2S4, V2S5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 2 + Tc 2) with hb3 | hb3
        · rcases ringT2 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP2, covQ2, gapS, gapT, ne2]
          · linarith only [hb3, hr3, H1T2, V1T2, V1T3, V1T4, V1T5, capPT2, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb5 | hb5
              · rcases ringS0 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT0, covP0, covQ0, gapS, gapT, ss1T, st1T, violT]
                · linarith only [hb4, hb5, hb2, hr4, hr5, H2U6, V1S0, V1S1, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, V2S2, V2S3, V2S4, V2S5, capQS0, capQU0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb6 | hb6
                · rcases ringU3 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb1, hr4, hr6, H1U0, H2U3, V1U0, V1U1, V1U2, gapS, gapT, ne3, ss1U, st1U, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hb5, hr4, hr6, H1T2, H1U0, H1U3, H2U6, V1S0, V1S1, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U1, V1U3, V1U4, V1U5, V2S2, V2S3, V2S4, V2S5, V2U2, capPU3, covP0, covP2, covQ2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb1, hr4, hr7, H1U0, H2U5, V1U0, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                    · linarith only [hb4, hb7, hb2, hb3, hb5, hb6, hr4, hr7, H1U0, H2U6, V1S0, V1S1, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U1, V1U5, V2S2, V2S3, V2S4, V2S5, V2U4, capPU6, capQU4, covP0, covP2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb8 | hb8
                    · rcases ringU4 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hb1, hb7, hr4, hr8, H1U0, H2U4, V1U0, V1U1, V1U2, V1U3, gapS, gapT, ne4, ss1U, st1U, violU]
                      · linarith only [hb4, hb8, hb2, hb3, hb5, hb6, hr4, hr8, H1U4, H2U6, V1S0, V1S1, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U1, V1U4, V1U5, V2S2, V2S3, V2S4, V2S5, capQU0, covP0, covP2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                    · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb9 | hb9
                      · rcases ringT0 hb9 with hr9 | hr9
                        · linarith only [hb4, hb9, hb1, hb2, hb3, hb5, hb6, hb7, hb8, hr4, hr9, H1U0, H2S2, H2T0, H2U2, V1S0, V1S1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U1, V2T0, V2T1, covP0, covP2, covQ2, gapS, gapT, ss1S, ss1T, ss1U, ssRT, st1S, st1T, st1U, violS, violT, violU]
                        · linarith only [hb4, hb9, hr4, hr9, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, capPU1, capQT0, capQU0, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb4, hb1, hb3, hb6, hb7, hb8, hb9, hr4, V1T2, V1T3, V1T4, V1T5, V1U0, V1U1, capQU0, covP2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb5 | hb5
            · rcases ringU1 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne1]
              · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
                · rcases ringU4 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb1, hb4, hr5, hr6, V1U1, V1U2, V1U3, capQU1, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hb4, hr5, hr6, H1T2, H2U6, V1S1, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U4, V1U5, V2S2, V2S3, V2S4, V2S5, V2U2, V2U3, capPU4, capQU1, capQU3, covP1, covP2, covQ2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb7 | hb7
                  · rcases ringU3 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb1, hb4, hb6, hr5, hr7, V1U1, V1U2, capQU1, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hb2, hb3, hb4, hr5, hr7, H1T2, H1U1, H2U6, V1S1, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U3, V1U4, V1U5, V2S2, V2S3, V2S4, V2S5, V2U2, capPU3, capQU3, covP1, covP2, covQ2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb8 | hb8
                    · rcases ringU5 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hb1, hb4, hr5, hr8, H1U1, H2U5, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                      · linarith only [hb5, hb8, hb2, hb3, hb4, hb6, hb7, hr5, hr8, H1U1, H1U5, H2U6, V1S1, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U5, V2S2, V2S3, V2S4, V2S5, capPU5, capQU5, covP1, covP2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                    · linarith only [hb5, hb1, hb3, hb4, hb6, hb7, hb8, hr5, H1U1, V1T2, V1T3, V1T4, V1T5, V1U1, covP2, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
              · rcases ringU4 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne4]
                · linarith only [hb6, hb2, hb3, hb4, hb5, hr6, H1S0, H1U2, H2U6, V1S0, V1S1, V1T2, V1T3, V1T4, V1T5, V1U4, V1U5, V2S2, V2S3, V2S4, V2S5, V2U2, V2U3, capPU4, capQU3, covP2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb7 | hb7
                · rcases ringU3 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne3]
                  · linarith only [hb7, hb2, hb3, hb4, hb5, hr7, H1S0, H1U2, H2U6, V1S0, V1S1, V1T2, V1T3, V1T4, V1T5, V1U3, V1U4, V1U5, V2S2, V2S3, V2S4, V2S5, V2U2, capPU3, capQU3, covP2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb8 | hb8
                  · rcases ringU5 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne5, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb2, hb4, hb5, hb6, hb7, hr8, H1S0, H1U5, H2U6, V1S0, V1S1, V1U5, V2S2, V2S3, V2S4, V2S5, capPU5, covQ6, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_3_3 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 3 + Sq 3 = 0) (gapT : Tp 3 + Tq 3 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have covP3 := covP 3
  have covQ3 := covQ 3
  have ne3 := ne 3
  linarith only [covP3, covQ3, gapS, gapT, ne3]

set_option maxHeartbeats 4000000 in
theorem case_3_4 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 3 + Sq 3 = 0) (gapT : Tp 4 + Tq 4 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T1 := hT.h1 1
  have H1T2 := hT.h1 2
  have H1T3 := hT.h1 3
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H2S4 := hS.h2 4
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS0 := hS.capP 0
  have capPS5 := hS.capP 5
  have capPU0 := hU.capP 0
  have capPU1 := hU.capP 1
  have capPU2 := hU.capP 2
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS4 := hS.capQ 4
  have capQT3 := hT.capQ 3
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP3 := covP 3
  have covP4 := covP 4
  have covQ1 := covQ 1
  have covQ2 := covQ 2
  have covQ3 := covQ 3
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS4 := hS.ring 4
  have ringS5 := hS.ring 5
  have ringT3 := hT.ring 3
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have stRS := hS.stR
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb0 | hb0
  · rcases ringU3 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne3]
    · linarith only [hb0, hr0, H1T3, V1T3, covP3, covQ3, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb1 | hb1
    · rcases ringU4 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne4]
      · linarith only [hb1, hr1, H1S0, V1S0, V1S1, V1S2, V1U4, V2S3, capPU5, covQ4, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb2 | hb2
      · rcases ringS4 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP4, covQ4, gapS, gapT, ne4]
        · linarith only [hb2, hr2, H1S0, H2S4, V1S0, V1S1, V1S2, V2S3, capQS4, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb3 | hb3
        · rcases ringU0 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, gapS, gapT, ne0]
          · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb4 | hb4
            · rcases ringU5 hb4 with hr4 | hr4
              · linarith only [hb3, hb4, hr3, hr4, H1U0, V1U0, V1U1, V1U2, V1U3, V1U4, capPU0, gapS, gapT, ss1U, st1U, violU]
              · linarith only [hb3, hb4, hr3, hr4, H1U0, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V1U5, V2S3, V2S4, V2T4, capPU6, covP0, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
            · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb5 | hb5
              · rcases ringU6 hb5 with hr5 | hr5
                · linarith only [hb3, hb5, hr3, hr5, H1U0, H2U6, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                · linarith only [hb3, hb5, hr3, hr5, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V2S3, V2S4, V2S5, V2T4, V2T5, capPU6, capQU0, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
              · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb6 | hb6
                · rcases ringS0 hb6 with hr6 | hr6
                  · linarith only [hb3, hb6, hr3, hr6, V1T0, V1T1, V1T2, V1T3, capQU0, covP0, gapS, gapT, ss1T, st1T, violT]
                  · linarith only [hb3, hb6, hb2, hb4, hb5, hr3, hr6, H1S0, H1U0, H2U4, V1S0, V1S1, V1S2, V1U0, V1U1, V1U2, V1U3, V2S3, capPS0, capPU0, covQ4, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb7 | hb7
                  · rcases ringS5 hb7 with hr7 | hr7
                    · linarith only [hb3, hb7, hb4, hb5, hr3, hr7, H1U0, V1S4, V1U0, V1U1, V1U2, V1U3, capPU0, covP4, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb3, hb7, hb6, hr3, hr7, H1U0, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V2S3, V2S4, capPS5, capPU0, covP0, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · linarith only [hb3, hb2, hb4, hb5, hb6, hb7, hr3, H1U0, H2U4, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V1U0, V1U1, V1U2, V1U3, V2S3, covP0, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
        · rcases Nat.eq_zero_or_pos (Ta 3 + Tc 3) with hb4 | hb4
          · rcases ringT3 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, covP3, covQ3, gapS, gapT, ne3]
            · linarith only [hb4, hr4, V1T3, capQT3, gapS, gapT, ss1T, st1T, violT]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb6 | hb6
                · rcases ringU5 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb3, hr5, hr6, V1U2, V1U3, V1U4, V2U1, capQU1, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hr5, hr6, H2U5, V1S2, V1T2, V1T3, V2S3, V2S4, V2T4, capQU2, covP2, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                  · rcases ringU6 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb3, hr5, hr7, H1U2, H2U6, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hr5, hr7, H2U6, V1S2, V1T2, V1T3, V2S3, V2S4, V2S5, V2T4, V2T5, capQU2, capQU6, covP2, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb8 | hb8
                    · rcases ringS0 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hb2, hb3, hb6, hb7, hr5, hr8, H1S0, H1T1, H1T2, H2U4, V1S2, V1T1, V1T2, V1T3, V1U2, V1U3, V2S0, V2S1, V2S3, V2U1, covP2, covQ1, covQ2, covQ4, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, stRS, violS, violT, violU]
                      · linarith only [hb5, hb8, hb2, hb3, hb6, hb7, hr5, hr8, H1S0, H1U2, H2U4, V1S0, V1S1, V1S2, V1U2, V1U3, V2S3, capPU2, covQ4, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · linarith only [hb5, hb2, hb3, hb6, hb7, hb8, hr5, H1U2, H2U4, V1S2, V1T2, V1T3, V1U2, V1U3, V2S3, covP2, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb6 | hb6
              · rcases ringU1 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne1]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb3, hr6, hr7, H1U1, H2U5, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hr6, hr7, H1U1, H2U5, V1S1, V1S2, V1T1, V1T2, V1T3, V2S3, V2S4, V2T4, capPU1, covP1, covQ5, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                    · rcases ringU6 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hb3, hr6, hr8, H1U1, H2U6, V1U1, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                      · linarith only [hb6, hb8, hr6, hr8, H1U1, H2U6, V1S1, V1S2, V1T1, V1T2, V1T3, V1U1, V2S3, V2S4, V2S5, V2T4, V2T5, capPU2, capQU6, covP1, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                    · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb9 | hb9
                      · rcases ringS0 hb9 with hr9 | hr9
                        · linarith only [hb6, hb9, hb0, hb1, hb3, hb5, hb7, hb8, hr6, hr9, H1T1, V1T1, V1T2, V1T3, V1U1, V2S0, capPU2, covQ1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                        · linarith only [hb6, hb9, hb2, hb3, hb7, hb8, hr6, hr9, H1S0, H2U4, V1S0, V1S1, V1S2, V1U1, V1U2, V1U3, V2S3, capPS0, capQU1, covQ4, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                      · linarith only [hb6, hb2, hb3, hb7, hb8, hb9, hr6, H1U1, H2U4, V1S1, V1S2, V1T1, V1T2, V1T3, V1U1, V1U2, V1U3, V2S3, covP1, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · linarith only [hb7, hb0, hb2, hb3, hb5, hb6, hr7, H1S0, H2U5, V1S0, V1S1, V1S2, V2S3, V2U4, covQ4, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb8 | hb8
                  · rcases ringU6 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb3, hb5, hb6, hb7, hr8, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb8, hb0, hb2, hb3, hb5, hb6, hr8, H1S0, H2U6, V1S0, V1S1, V1S2, V2S3, V2U4, V2U5, capQU6, covQ4, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                  · linarith only [hb0, hb1, hb3, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_3_5 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 3 + Sq 3 = 0) (gapT : Tp 5 + Tq 5 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1S1 := hS.h1 1
  have H1T0 := hT.h1 0
  have H1T3 := hT.h1 3
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H2S3 := hS.h2 3
  have H2T0 := hT.h2 0
  have H2U1 := hU.h2 1
  have H2U2 := hU.h2 2
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1S5 := hS.v1 5 6 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T1 := hT.v2 1 2 (by decide)
  have V2T2 := hT.v2 2 3 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS5 := hS.capP 5
  have capPS6 := hS.capP 6
  have capPU0 := hU.capP 0
  have capPU1 := hU.capP 1
  have capPU2 := hU.capP 2
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capQS0 := hS.capQ 0
  have capQT0 := hT.capQ 0
  have capQT3 := hT.capQ 3
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU5 := hU.capQ 5
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP2 := covP 2
  have covP3 := covP 3
  have covP5 := covP 5
  have covQ0 := covQ 0
  have covQ1 := covQ 1
  have covQ3 := covQ 3
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS4 := hS.ring 4
  have ringS5 := hS.ring 5
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringT3 := hT.ring 3
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have ssRT := hT.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb0 | hb0
  · rcases ringU3 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne3]
    · linarith only [hb0, hr0, H1T3, V1T3, V1T4, covP3, covQ3, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb1 | hb1
    · rcases ringS5 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, covP5, covQ5, gapS, gapT, ne5]
      · linarith only [hb1, hr1, H1S0, V1S0, V1S1, V1S2, V2S3, V2S4, capPS5, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb2 | hb2
      · rcases ringU5 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, gapS, gapT, ne5]
        · linarith only [hb2, hb1, hr2, H1S0, H2U5, V1S0, V1S1, V1S2, V2S3, V2S4, capQU5, covQ5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb3 | hb3
        · rcases ringU0 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, gapS, gapT, ne0]
          · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb4 | hb4
            · rcases ringU6 hb4 with hr4 | hr4
              · linarith only [hb3, hb4, hr3, hr4, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, capQU0, gapS, gapT, ss1U, st1U, violU]
              · linarith only [hb3, hb4, hr3, hr4, H1U0, H2U6, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V2S3, V2S4, V2S5, V2T5, capPU1, capQU6, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
            · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb5 | hb5
              · rcases ringS0 hb5 with hr5 | hr5
                · linarith only [hb3, hb5, hr3, hr5, V1T0, V1T1, V1T2, V1T3, V1T4, capQT0, covP0, covQ0, gapS, gapT, ss1T, st1T, violT]
                · linarith only [hb3, hb5, hb1, hb4, hr3, hr5, H2U5, V1S0, V1S1, V1S2, V1U0, V1U1, V1U2, V1U3, V1U4, V2S3, V2S4, capQS0, capQU0, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
                · rcases ringU4 hb6 with hr6 | hr6
                  · linarith only [hb3, hb6, hb2, hb4, hr3, hr6, H1U0, H2U4, V1U0, V1U1, V1U2, V1U3, gapS, gapT, ne4, ss1U, st1U, violU]
                  · linarith only [hb3, hb6, hb1, hb4, hb5, hr3, hr6, H1T3, H1U0, H1U4, H2U5, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V1U1, V1U2, V1U4, V2S3, V2S4, V2U3, capPU0, capPU4, capPU5, capQU0, covP0, covP3, covQ3, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Sa 4 + Sc 4) with hb7 | hb7
                  · rcases ringS4 hb7 with hr7 | hr7
                    · linarith only [hb3, hb7, hb4, hr3, hr7, H1U0, H2U5, V1U0, V1U1, V1U2, V1U3, V1U4, V2S4, capPU0, covQ5, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb3, hb7, hb1, hb5, hr3, hr7, H1U0, V1S0, V1S1, V1S2, V1S4, V1T0, V1T1, V1T2, V1T3, V1T4, V2S3, capPS5, capPU0, covP0, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb8 | hb8
                    · rcases ringS6 hb8 with hr8 | hr8
                      · linarith only [hb3, hb8, hb4, hr3, hr8, H1U0, V1S5, V1U0, V1U1, V1U2, V1U3, V1U4, covP5, gapS, gapT, ss1U, st1U, violU]
                      · linarith only [hb3, hb8, hb5, hr3, hr8, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V1T4, V2S3, V2S4, V2S5, capPS6, capQU0, covP0, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                    · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb9 | hb9
                      · rcases ringT0 hb9 with hr9 | hr9
                        · linarith only [hb3, hb9, hb1, hb2, hb4, hb5, hb6, hb7, hb8, hr3, hr9, H1U0, H2S3, H2T0, H2U3, H2U5, V1S0, V1S1, V1S2, V1T3, V1T4, V1U0, V1U1, V1U2, V1U3, V1U4, V2S3, V2S4, V2T0, V2T1, V2T2, covP0, covP3, covQ3, covQ5, gapS, gapT, ss1S, ss1U, ssRT, st1S, st1T, st1U, violS, violT, violU]
                        · linarith only [hb3, hb9, hr9, V1T0, V1T1, V1T2, V1T3, V1T4, capQT0, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb3, hb1, hb4, hb5, hb8, hb9, hr3, H1U0, H2U5, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V1U1, V1U2, V1U3, V1U4, V2S3, V2S4, covP0, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
        · rcases Nat.eq_zero_or_pos (Ta 3 + Tc 3) with hb4 | hb4
          · rcases ringT3 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, covP3, covQ3, gapS, gapT, ne3]
            · linarith only [hb4, hr4, V1T3, V1T4, capQT3, gapS, gapT, ss1T, st1T, violT]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
                · rcases ringU4 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb2, hb3, hr5, hr6, V1U2, V1U3, V2U1, capQU1, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hb1, hb3, hb4, hr5, hr6, H1T3, H2U2, H2U5, V1S2, V1T2, V1T3, V1T4, V1U2, V1U4, V2S3, V2S4, V2U3, capPU4, capQU2, capQU3, covP2, covP3, covQ3, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                  · rcases ringU6 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb3, hr5, hr7, H1U2, H2U6, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hr5, hr7, H2U6, V1S2, V1T2, V1T3, V1T4, V2S3, V2S4, V2S5, V2T5, capQU2, capQU6, covP2, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb8 | hb8
                    · rcases ringT0 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hb1, hb3, hb7, hr5, hr8, H1S1, H2U5, V1S1, V1S2, V1U2, V1U3, V1U4, V2S3, V2S4, V2T0, V2U1, covQ1, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                      · linarith only [hb5, hb8, hr5, hr8, H1T0, H1U2, V1T0, V1T1, V1T2, V1T3, V1T4, capPU2, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb5, hb2, hb3, hb4, hb6, hb7, hb8, hr5, V1T3, V1T4, V1U2, capQU2, covP3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
              · rcases ringU4 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne4]
                · linarith only [hb6, hb1, hb3, hb4, hb5, hr6, H1S0, H1U3, H2U5, V1S0, V1S1, V1S2, V1T3, V1T4, V1U4, V2S3, V2S4, V2U3, capPU4, capQU3, covP3, covQ5, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                · rcases ringU6 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne6]
                  · linarith only [hb7, hb0, hb1, hb3, hb5, hb6, hr7, H1S0, H2U6, V1S0, V1S1, V1S2, V2S3, V2S4, V2U5, capQU6, covQ5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb8 | hb8
                  · rcases ringU1 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb2, hb3, hb5, hb6, hb7, hr8, gapS, gapT, ne1, ss1U, st1U, violU]
                    · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb9 | hb9
                      · rcases ringT0 hb9 with hr9 | hr9
                        · linarith only [hb8, hb9, hb1, hb3, hb7, hr8, hr9, H1S1, H2U5, V1S1, V1S2, V1U1, V1U2, V1U3, V1U4, V2S3, V2S4, V2T0, covQ1, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                        · linarith only [hb8, hb9, hb0, hb2, hb3, hb5, hb6, hb7, hr8, hr9, H2U1, V1T0, V1T1, V1T2, V1T3, V1T4, capQT0, capQU1, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                      · linarith only [hb8, hb2, hb3, hb4, hb6, hb7, hb9, hr8, H1U1, V1T3, V1T4, V1U1, V1U2, capPU1, covP3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb0, hb2, hb3, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_3_6 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 3 + Sq 3 = 0) (gapT : Tp 6 + Tq 6 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1S1 := hS.h1 1
  have H1T0 := hT.h1 0
  have H1T3 := hT.h1 3
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H1U5 := hU.h1 5
  have H2S3 := hS.h2 3
  have H2S6 := hS.h2 6
  have H2T0 := hT.h2 0
  have H2U0 := hU.h2 0
  have H2U3 := hU.h2 3
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1T5 := hT.v1 5 6 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S3 := hS.v2 3 4 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T1 := hT.v2 1 2 (by decide)
  have V2T2 := hT.v2 2 3 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U3 := hU.v2 3 4 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have capPT0 := hT.capP 0
  have capPU2 := hU.capP 2
  have capPU4 := hU.capP 4
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS0 := hS.capQ 0
  have capQT0 := hT.capQ 0
  have capQT1 := hT.capQ 1
  have capQT3 := hT.capQ 3
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have capQU4 := hU.capQ 4
  have covP0 := covP 0
  have covP1 := covP 1
  have covP3 := covP 3
  have covP6 := covP 6
  have covQ0 := covQ 0
  have covQ1 := covQ 1
  have covQ3 := covQ 3
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringT1 := hT.ring 1
  have ringT3 := hT.ring 3
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have ssRT := hT.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb0 | hb0
  · rcases ringU3 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne3]
    · linarith only [hb0, hr0, H1T3, V1T3, V1T4, V1T5, covP3, covQ3, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb1 | hb1
    · rcases ringU6 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne6]
      · linarith only [hb1, hr1, H1S0, H2U6, V1S0, V1S1, V1S2, V2S3, V2S4, V2S5, covQ6, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb2 | hb2
      · rcases ringS6 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP6, covQ6, gapS, gapT, ne6]
        · linarith only [hb2, hr2, H1S0, H2S6, V1S0, V1S1, V1S2, V2S3, V2S4, V2S5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 3 + Tc 3) with hb3 | hb3
        · rcases ringT3 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP3, covQ3, gapS, gapT, ne3]
          · linarith only [hb3, hr3, V1T3, V1T4, V1T5, capQT3, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb5 | hb5
              · rcases ringS0 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT0, covP0, covQ0, gapS, gapT, ss1T, st1T, violT]
                · linarith only [hb4, hb5, hb2, hr4, hr5, H2U6, V1S0, V1S1, V1S2, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, V2S3, V2S4, V2S5, capQS0, capQU0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
                · rcases ringU4 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb1, hr4, hr6, H1U0, H2U4, V1U0, V1U1, V1U2, V1U3, gapS, gapT, ne4, ss1U, st1U, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hb5, hr4, hr6, H1T3, H1U0, H1U4, H2U6, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U1, V1U2, V1U4, V1U5, V2S3, V2S4, V2S5, V2U3, capPU4, capPU5, covP0, covP3, covQ3, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb1, hr4, hr7, H1U0, H2U5, V1U0, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                    · linarith only [hb4, hb7, hb2, hb3, hb5, hb6, hr4, hr7, H1U0, H2U6, V1S0, V1S1, V1S2, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U1, V1U2, V1U5, V2S3, V2S4, V2S5, V2U4, capPU6, capQU4, covP0, covP3, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb8 | hb8
                    · rcases ringT0 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hb1, hb2, hb3, hb5, hb6, hb7, hr4, hr8, H1U0, H2S3, H2T0, H2U3, V1S0, V1S1, V1S2, V1T3, V1T4, V1T5, V1U0, V1U1, V1U2, V2T0, V2T1, V2T2, covP0, covP3, covQ3, gapS, gapT, ss1S, ss1T, ss1U, ssRT, st1S, st1T, st1U, violS, violT, violU]
                      · linarith only [hb4, hb8, hr8, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capPT0, gapS, gapT, ss1T, st1T, violT]
                    · rcases Nat.eq_zero_or_pos (Ta 1 + Tc 1) with hb9 | hb9
                      · rcases ringT1 hb9 with hr9 | hr9
                        · linarith only [hb4, hb9, hb1, hb2, hb3, hb5, hb6, hb7, hb8, hr4, hr9, H1U0, H2S3, H2U3, V1S0, V1S1, V1S2, V1T0, V1T3, V1T4, V1T5, V1U0, V1U1, V1U2, V2T1, V2T2, covP0, covP3, covQ3, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                        · linarith only [hb4, hb9, hb8, hr4, hr9, H2U0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT1, capQU0, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb4, hb1, hb3, hb6, hb7, hb8, hb9, hr4, V1T3, V1T4, V1T5, V1U0, V1U1, V1U2, capQU0, covP3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb5 | hb5
            · rcases ringU1 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne1]
              · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
                · rcases ringU4 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb1, hb4, hr5, hr6, V1U1, V1U2, V1U3, capQU1, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hb4, hr5, hr6, H1T3, H2U6, V1S1, V1S2, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U2, V1U4, V1U5, V2S3, V2S4, V2S5, V2U3, capPU4, capQU1, capQU3, covP1, covP3, covQ3, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                  · rcases ringU5 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb1, hb4, hr5, hr7, V1U1, V1U2, V1U3, V1U4, capQU1, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb5, hb7, hb2, hb3, hb4, hb6, hr5, hr7, H1U1, H1U5, H2U6, V1S1, V1S2, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U2, V1U5, V2S3, V2S4, V2S5, covP1, covP3, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                  · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb8 | hb8
                    · rcases ringT0 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hb1, hb2, hb3, hb4, hb6, hb7, hr5, hr8, H1S1, H1T0, H1U0, H2S3, H2U3, H2U6, V1S0, V1S1, V1S2, V1T3, V1T4, V1T5, V1U1, V1U2, V1U3, V1U4, V1U5, V2S3, V2S4, V2S5, V2T0, V2T1, V2T2, V2U0, covP0, covP3, covQ1, covQ3, covQ6, gapS, gapT, ss1S, ss1U, ssRT, st1S, st1T, st1U, violS, violT, violU]
                      · linarith only [hb5, hb8, hr5, hr8, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, capPU2, capQU1, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb5, hb1, hb3, hb4, hb6, hb7, hb8, hr5, H1U1, V1T3, V1T4, V1T5, V1U1, V1U2, covP3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb6 | hb6
              · rcases ringU4 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne4]
                · linarith only [hb6, hb2, hb3, hb4, hb5, hr6, H1S0, H1U3, H2U6, V1S0, V1S1, V1S2, V1T3, V1T4, V1T5, V1U4, V1U5, V2S3, V2S4, V2S5, V2U3, capPU4, capQU3, covP3, covQ6, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb7 | hb7
                · rcases ringU5 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne5]
                  · linarith only [hb7, hb0, hb2, hb4, hb5, hb6, hr7, H1S0, H1U5, H2U6, V1S0, V1S1, V1S2, V1U5, V2S3, V2S4, V2S5, covQ6, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb8 | hb8
                  · rcases ringU2 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne2, ss1U, st1U, violU]
                    · linarith only [hb8, hb1, hb3, hb4, hb5, hb6, hb7, hr8, V1T3, V1T4, V1T5, V1U2, capQU2, covP3, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_4_4 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 4 + Sq 4 = 0) (gapT : Tp 4 + Tq 4 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have covP4 := covP 4
  have covQ4 := covQ 4
  have ne4 := ne 4
  linarith only [covP4, covQ4, gapS, gapT, ne4]

set_option maxHeartbeats 4000000 in
theorem case_4_5 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 4 + Sq 4 = 0) (gapT : Tp 5 + Tq 5 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1T0 := hT.h1 0
  have H1T1 := hT.h1 1
  have H1T2 := hT.h1 2
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H2U1 := hU.h2 1
  have H2U2 := hU.h2 2
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S3 := hS.v1 3 4 (by decide)
  have V1S5 := hS.v1 5 6 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T5 := hT.v2 5 6 (by decide)
  have V2U0 := hU.v2 0 1 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U5 := hU.v2 5 6 (by decide)
  have capPS0 := hS.capP 0
  have capPS5 := hS.capP 5
  have capPS6 := hS.capP 6
  have capPT0 := hT.capP 0
  have capPU0 := hU.capP 0
  have capPU1 := hU.capP 1
  have capPU3 := hU.capP 3
  have capPU5 := hU.capP 5
  have capPU6 := hU.capP 6
  have capQS0 := hS.capQ 0
  have capQS1 := hS.capQ 1
  have capQT4 := hT.capQ 4
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU6 := hU.capQ 6
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP4 := covP 4
  have covP5 := covP 5
  have covQ1 := covQ 1
  have covQ2 := covQ 2
  have covQ4 := covQ 4
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS1 := hS.ring 1
  have ringS5 := hS.ring 5
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringT4 := hT.ring 4
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have stRS := hS.stR
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb0 | hb0
  · rcases ringU4 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne4]
    · linarith only [hb0, hr0, H1U4, V1T4, covP4, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb1 | hb1
    · rcases ringU5 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne5]
      · linarith only [hb1, hr1, H1S0, V1S0, V1S1, V1S2, V1S3, V2S4, capPU5, covQ5, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 5 + Sc 5) with hb2 | hb2
      · rcases ringS5 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP5, covQ5, gapS, gapT, ne5]
        · linarith only [hb2, hr2, H1S0, V1S0, V1S1, V1S2, V1S3, V2S4, capPS5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 4 + Tc 4) with hb3 | hb3
        · rcases ringT4 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP4, covQ4, gapS, gapT, ne4]
          · linarith only [hb3, hr3, V1T4, capQT4, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb5 | hb5
              · rcases ringU6 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, H1U0, H2U6, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                · linarith only [hb4, hb5, hr4, hr5, V1S0, V1S1, V1S2, V1S3, V1T0, V1T1, V1T2, V1T3, V1T4, V2S4, V2S5, V2T5, capPU6, capQU0, covP0, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
              · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb6 | hb6
                · rcases ringS0 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hr4, hr6, V1T0, V1T1, V1T2, V1T3, V1T4, capQU0, covP0, gapS, gapT, ss1T, st1T, violT]
                  · linarith only [hb4, hb6, hb2, hb5, hr4, hr6, H1S0, H1U0, H2U5, V1S0, V1S1, V1S2, V1S3, V1U0, V1U1, V1U2, V1U3, V1U4, V2S4, capPS0, capPU0, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb7 | hb7
                  · rcases ringS6 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb5, hr4, hr7, H1U0, V1S5, V1U0, V1U1, V1U2, V1U3, V1U4, capPU0, covP5, gapS, gapT, ss1U, st1U, violU]
                    · linarith only [hb4, hb7, hb6, hr4, hr7, H1U0, V1S0, V1S1, V1S2, V1S3, V1T0, V1T1, V1T2, V1T3, V1T4, V2S4, V2S5, capPS6, covP0, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb8 | hb8
                    · rcases ringT0 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hb2, hb5, hb6, hb7, hr4, hr8, H1U0, H2U5, V1S0, V1S1, V1S2, V1S3, V1U0, V1U1, V1U2, V1U3, V1U4, V2S4, covP0, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                      · linarith only [hb4, hb8, hr8, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, capPT0, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb4, hb2, hb5, hb6, hb7, hb8, hr4, H1U0, H2U5, V1S0, V1S1, V1S2, V1S3, V1T0, V1T1, V1T2, V1T3, V1T4, V1U0, V1U1, V1U2, V1U3, V1U4, V2S4, covP0, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb5 | hb5
            · rcases ringU2 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne2]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb6 | hb6
                · rcases ringU6 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb4, hr5, hr6, V1U2, V1U3, V1U4, V1U5, capQU2, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hr5, hr6, H1U2, H2U6, V1S2, V1S3, V1T2, V1T3, V1T4, V2S4, V2S5, V2T5, capQU6, covP2, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb7 | hb7
                  · rcases ringS0 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hb2, hb4, hb6, hr5, hr7, H1S0, H1T1, H1T2, H2U5, V1S2, V1S3, V1T1, V1T2, V1T3, V1T4, V1U2, V1U3, V1U4, V2S0, V2S1, V2S4, V2U1, covP2, covQ1, covQ2, covQ5, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, stRS, violS, violT, violU]
                    · linarith only [hb5, hb7, hb2, hb4, hb6, hr5, hr7, H1S0, H2U5, V1S0, V1S1, V1S2, V1S3, V1U2, V1U3, V1U4, V2S4, capQU2, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                  · rcases Nat.eq_zero_or_pos (Sa 1 + Sc 1) with hb8 | hb8
                    · rcases ringS1 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hr5, hr8, H1T2, H2U2, V1T2, V1T3, V1T4, V2S1, covQ2, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb5, hb8, hb2, hb4, hb6, hb7, hr5, hr8, H2U5, V1S1, V1S2, V1S3, V1U2, V1U3, V1U4, V2S4, capQS1, capQU2, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · linarith only [hb5, hb2, hb4, hb6, hb7, hb8, hr5, H1U2, H2U5, V1S2, V1S3, V1T2, V1T3, V1T4, V1U2, V1U3, V1U4, V2S4, covP2, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb6 | hb6
              · rcases ringU1 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne1]
                · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                  · rcases ringU6 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb4, hr6, hr7, H1U1, H2U6, V1U1, V1U2, V1U3, V1U4, V1U5, gapS, gapT, ne6, ss1U, st1U, violU]
                    · linarith only [hb6, hb7, hr6, hr7, H1U1, H2U6, V1S1, V1S2, V1S3, V1T1, V1T2, V1T3, V1T4, V2S4, V2S5, V2T5, capQU6, covP1, covQ6, gapS, gapT, ss1S, ss1T, st1S, st1T, violS, violT]
                  · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb8 | hb8
                    · rcases ringS0 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hr6, hr8, H1T1, H2U1, V1T1, V1T2, V1T3, V1T4, V2S0, covQ1, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb6, hb8, hb2, hb4, hb7, hr6, hr8, H1S0, H2U5, V1S0, V1S1, V1S2, V1S3, V1U1, V1U2, V1U3, V1U4, V2S4, capQU1, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · rcases Nat.eq_zero_or_pos (Sa 1 + Sc 1) with hb9 | hb9
                      · rcases ringS1 hb9 with hr9 | hr9
                        · linarith only [hb6, hb9, hr6, hr9, V1T1, V1T2, V1T3, V1T4, V2U0, capQU0, covP1, gapS, gapT, ss1T, st1T, violT]
                        · linarith only [hb6, hb9, hb2, hb4, hb7, hb8, hr6, hr9, H1U1, H2U5, V1S1, V1S2, V1S3, V1U1, V1U2, V1U3, V1U4, V2S0, V2S4, capPU1, capQS0, covQ5, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                      · linarith only [hb6, hb2, hb4, hb7, hb8, hb9, hr6, H1U1, H2U5, V1S1, V1S2, V1S3, V1T1, V1T2, V1T3, V1T4, V1U1, V1U2, V1U3, V1U4, V2S4, covP1, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb7 | hb7
                · rcases ringU6 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne6]
                  · linarith only [hb7, hb0, hb2, hb4, hb5, hb6, hr7, H1S0, H2U6, V1S0, V1S1, V1S2, V1S3, V2S4, V2U5, capQU6, covQ5, gapS, gapT, ss1S, ss1U, ssRS, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb8 | hb8
                  · rcases ringU3 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne3, ss1U, st1U, violU]
                    · linarith only [hb8, hb1, hb3, hb4, hb5, hb6, hb7, hr8, H1U3, V1T4, V1U3, capPU3, covP4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_4_6 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 4 + Sq 4 = 0) (gapT : Tp 6 + Tq 6 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1S1 := hS.h1 1
  have H1T0 := hT.h1 0
  have H1T1 := hT.h1 1
  have H1T4 := hT.h1 4
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H2S4 := hS.h2 4
  have H2S6 := hS.h2 6
  have H2U0 := hU.h2 0
  have H2U4 := hU.h2 4
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S3 := hS.v1 3 4 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1T5 := hT.v1 5 6 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S4 := hS.v2 4 5 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T1 := hT.v2 1 2 (by decide)
  have V2T2 := hT.v2 2 3 (by decide)
  have V2T3 := hT.v2 3 4 (by decide)
  have V2U1 := hU.v2 1 2 (by decide)
  have V2U4 := hU.v2 4 5 (by decide)
  have capPS0 := hS.capP 0
  have capPT0 := hT.capP 0
  have capPU1 := hU.capP 1
  have capPU2 := hU.capP 2
  have capPU3 := hU.capP 3
  have capPU5 := hU.capP 5
  have capQS0 := hS.capQ 0
  have capQS1 := hS.capQ 1
  have capQT0 := hT.capQ 0
  have capQT1 := hT.capQ 1
  have capQT2 := hT.capQ 2
  have capQT4 := hT.capQ 4
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU5 := hU.capQ 5
  have covP0 := covP 0
  have covP1 := covP 1
  have covP4 := covP 4
  have covP6 := covP 6
  have covQ0 := covQ 0
  have covQ1 := covQ 1
  have covQ4 := covQ 4
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS1 := hS.ring 1
  have ringS2 := hS.ring 2
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringT1 := hT.ring 1
  have ringT2 := hT.ring 2
  have ringT4 := hT.ring 4
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb0 | hb0
  · rcases ringU4 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne4]
    · linarith only [hb0, hr0, H1U4, V1T4, V1T5, covP4, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb1 | hb1
    · rcases ringU6 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne6]
      · linarith only [hb1, hr1, H1S0, H2U6, V1S0, V1S1, V1S2, V1S3, V2S4, V2S5, covQ6, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb2 | hb2
      · rcases ringS6 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP6, covQ6, gapS, gapT, ne6]
        · linarith only [hb2, hr2, H1S0, H2S6, V1S0, V1S1, V1S2, V1S3, V2S4, V2S5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 4 + Tc 4) with hb3 | hb3
        · rcases ringT4 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP4, covQ4, gapS, gapT, ne4]
          · linarith only [hb3, hr3, V1T4, V1T5, capQT4, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb5 | hb5
              · rcases ringS0 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT0, covP0, covQ0, gapS, gapT, ss1T, st1T, violT]
                · linarith only [hb4, hb5, hb2, hr4, hr5, H2U6, V1S0, V1S1, V1S2, V1S3, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, V2S4, V2S5, capQS0, capQU0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb6 | hb6
                · rcases ringU5 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb1, hr4, hr6, H1U0, H2U5, V1U0, V1U1, V1U2, V1U3, V1U4, gapS, gapT, ne5, ss1U, st1U, violU]
                  · linarith only [hb4, hb6, hb2, hb3, hb5, hr4, hr6, H1T4, H1U0, H2U6, V1S0, V1S1, V1S2, V1S3, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U0, V1U1, V1U2, V1U3, V1U5, V2S4, V2S5, V2U4, capPU5, capQU5, covP0, covP4, covQ4, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb7 | hb7
                  · rcases ringT0 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb2, hb5, hr4, hr7, H1U0, H2U6, V1S0, V1S1, V1S2, V1S3, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, V2S4, V2S5, covP0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · linarith only [hb4, hb7, hr7, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capPT0, gapS, gapT, ss1T, st1T, violT]
                  · rcases Nat.eq_zero_or_pos (Ta 2 + Tc 2) with hb8 | hb8
                    · rcases ringT2 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hb1, hb2, hb3, hb5, hb6, hb7, hr4, hr8, H1U0, H2U4, V1S0, V1S1, V1S2, V1S3, V1T0, V1T1, V1T4, V1T5, V1U0, V1U1, V1U2, V1U3, V2T2, V2T3, covP0, covP4, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                      · linarith only [hb4, hb8, hb7, hr4, hr8, V1T2, V1T3, V1T4, V1T5, V1U0, capPU1, capQT2, capQU0, gapS, gapT, ss1T, st1T, violT]
                    · rcases Nat.eq_zero_or_pos (Ta 1 + Tc 1) with hb9 | hb9
                      · rcases ringT1 hb9 with hr9 | hr9
                        · linarith only [hb4, hb9, hb1, hb2, hb3, hb5, hb6, hb7, hr4, hr9, H1U0, H2S4, H2U4, V1S0, V1S1, V1S2, V1S3, V1T0, V1T4, V1T5, V1U0, V1U1, V1U2, V1U3, V2T1, V2T2, V2T3, covP0, covP4, covQ4, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                        · linarith only [hb4, hb9, hb7, hr4, hr9, H2U0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT1, capQU0, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb4, hb1, hb3, hb6, hb7, hb8, hb9, hr4, V1T4, V1T5, V1U0, V1U1, V1U2, V1U3, capQU0, covP4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb5 | hb5
            · rcases ringU1 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne1]
              · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb6 | hb6
                · rcases ringU5 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hb1, hb4, hr5, hr6, V1U1, V1U2, V1U3, V1U4, capQU1, gapS, gapT, ss1U, st1U, violU]
                  · linarith only [hb5, hb6, hb2, hb3, hb4, hr5, hr6, H1T4, H2U6, V1S1, V1S2, V1S3, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U2, V1U3, V1U5, V2S4, V2S5, V2U4, capQU1, covP1, covP4, covQ4, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Sa 1 + Sc 1) with hb7 | hb7
                  · rcases ringS1 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hr5, hr7, H1T1, V1T1, V1T2, V1T3, V1T4, V1T5, capPU1, covQ1, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb5, hb7, hb2, hb4, hr5, hr7, H1S1, H1U1, H2U6, V1S1, V1S2, V1S3, V1U1, V1U2, V1U3, V1U4, V1U5, V2S4, V2S5, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                  · rcases Nat.eq_zero_or_pos (Sa 2 + Sc 2) with hb8 | hb8
                    · rcases ringS2 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hr5, hr8, H1U1, V1S1, V1T1, V1T2, V1T3, V1T4, V1T5, covP1, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb5, hb8, hb2, hb4, hb7, hr5, hr8, H1U1, H2U6, V1S2, V1S3, V1U1, V1U2, V1U3, V1U4, V1U5, V2S1, V2S4, V2S5, capQS1, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb9 | hb9
                      · rcases ringS0 hb9 with hr9 | hr9
                        · linarith only [hb5, hb9, hr5, hr9, H1T1, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V2S0, capPU2, covQ1, gapS, gapT, ss1T, st1T, violT]
                        · linarith only [hb5, hb9, hb2, hb4, hr5, hr9, H1S0, H2U6, V1S0, V1S1, V1S2, V1S3, V1U1, V1U2, V1U3, V1U4, V1U5, V2S4, V2S5, capPS0, capQU1, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                      · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb10 | hb10
                        · rcases ringT0 hb10 with hr10 | hr10
                          · linarith only [hb10, hb5, hb2, hb4, hb9, hr10, hr5, H1S1, H2U6, V1S1, V1S2, V1S3, V1U1, V1U2, V1U3, V1U4, V1U5, V2S4, V2S5, V2T0, covQ1, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                          · linarith only [hb10, hb5, hr10, hr5, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capPU1, capQT0, capQU1, gapS, gapT, ss1T, st1T, violT]
                        · linarith only [hb5, hb10, hb2, hb4, hb7, hb9, hr5, H1U1, H2U6, V1S1, V1S2, V1S3, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U2, V1U3, V1U4, V1U5, V2S4, V2S5, covP1, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb6 | hb6
              · rcases ringU5 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne5]
                · linarith only [hb6, hb2, hb3, hb4, hb5, hr6, H1S0, H1U4, H2U6, V1S0, V1S1, V1S2, V1S3, V1T4, V1T5, V1U5, V2S4, V2S5, V2U4, covP4, covQ6, gapS, gapT, ss1S, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb7 | hb7
                · rcases ringU2 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne2]
                  · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb8 | hb8
                    · rcases ringT0 hb8 with hr8 | hr8
                      · linarith only [hb7, hb8, hb2, hb4, hr7, hr8, H1S1, H2U6, V1S1, V1S2, V1S3, V1U2, V1U3, V1U4, V1U5, V2S4, V2S5, V2T0, V2U1, covQ1, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                      · linarith only [hb7, hb8, hr7, hr8, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capPU2, capQU2, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb7, hb1, hb3, hb4, hb5, hb6, hb8, hr7, V1T4, V1T5, V1U2, V1U3, capQU2, covP4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb8 | hb8
                  · rcases ringU3 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne3, ss1U, st1U, violU]
                    · linarith only [hb8, hb1, hb3, hb4, hb5, hb6, hb7, hr8, H1U3, V1T4, V1T5, V1U3, capPU3, covP4, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_5_5 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 5 + Sq 5 = 0) (gapT : Tp 5 + Tq 5 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have covP5 := covP 5
  have covQ5 := covQ 5
  have ne5 := ne 5
  linarith only [covP5, covQ5, gapS, gapT, ne5]

set_option maxHeartbeats 4000000 in
theorem case_5_6 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 5 + Sq 5 = 0) (gapT : Tp 6 + Tq 6 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have H1S0 := hS.h1 0
  have H1S1 := hS.h1 1
  have H1T0 := hT.h1 0
  have H1T1 := hT.h1 1
  have H1T2 := hT.h1 2
  have H1T3 := hT.h1 3
  have H1T5 := hT.h1 5
  have H1U0 := hU.h1 0
  have H1U1 := hU.h1 1
  have H1U2 := hU.h1 2
  have H1U3 := hU.h1 3
  have H1U4 := hU.h1 4
  have H1U5 := hU.h1 5
  have H2S6 := hS.h2 6
  have H2U0 := hU.h2 0
  have H2U5 := hU.h2 5
  have H2U6 := hU.h2 6
  have V1S0 := hS.v1 0 1 (by decide)
  have V1S1 := hS.v1 1 2 (by decide)
  have V1S2 := hS.v1 2 3 (by decide)
  have V1S3 := hS.v1 3 4 (by decide)
  have V1S4 := hS.v1 4 5 (by decide)
  have V1T0 := hT.v1 0 1 (by decide)
  have V1T1 := hT.v1 1 2 (by decide)
  have V1T2 := hT.v1 2 3 (by decide)
  have V1T3 := hT.v1 3 4 (by decide)
  have V1T4 := hT.v1 4 5 (by decide)
  have V1T5 := hT.v1 5 6 (by decide)
  have V1U0 := hU.v1 0 1 (by decide)
  have V1U1 := hU.v1 1 2 (by decide)
  have V1U2 := hU.v1 2 3 (by decide)
  have V1U3 := hU.v1 3 4 (by decide)
  have V1U4 := hU.v1 4 5 (by decide)
  have V1U5 := hU.v1 5 6 (by decide)
  have V2S0 := hS.v2 0 1 (by decide)
  have V2S1 := hS.v2 1 2 (by decide)
  have V2S2 := hS.v2 2 3 (by decide)
  have V2S5 := hS.v2 5 6 (by decide)
  have V2T0 := hT.v2 0 1 (by decide)
  have V2T2 := hT.v2 2 3 (by decide)
  have V2T3 := hT.v2 3 4 (by decide)
  have V2T4 := hT.v2 4 5 (by decide)
  have capPT5 := hT.capP 5
  have capPU0 := hU.capP 0
  have capPU1 := hU.capP 1
  have capPU2 := hU.capP 2
  have capPU3 := hU.capP 3
  have capPU4 := hU.capP 4
  have capQS0 := hS.capQ 0
  have capQS1 := hS.capQ 1
  have capQT0 := hT.capQ 0
  have capQT1 := hT.capQ 1
  have capQT2 := hT.capQ 2
  have capQU0 := hU.capQ 0
  have capQU1 := hU.capQ 1
  have capQU2 := hU.capQ 2
  have capQU3 := hU.capQ 3
  have covP0 := covP 0
  have covP1 := covP 1
  have covP2 := covP 2
  have covP3 := covP 3
  have covP5 := covP 5
  have covP6 := covP 6
  have covQ0 := covQ 0
  have covQ1 := covQ 1
  have covQ2 := covQ 2
  have covQ3 := covQ 3
  have covQ5 := covQ 5
  have covQ6 := covQ 6
  have ne0 := ne 0
  have ne1 := ne 1
  have ne2 := ne 2
  have ne3 := ne 3
  have ne4 := ne 4
  have ne5 := ne 5
  have ne6 := ne 6
  have ringS0 := hS.ring 0
  have ringS1 := hS.ring 1
  have ringS6 := hS.ring 6
  have ringT0 := hT.ring 0
  have ringT1 := hT.ring 1
  have ringT2 := hT.ring 2
  have ringT3 := hT.ring 3
  have ringT5 := hT.ring 5
  have ringU0 := hU.ring 0
  have ringU1 := hU.ring 1
  have ringU2 := hU.ring 2
  have ringU3 := hU.ring 3
  have ringU4 := hU.ring 4
  have ringU5 := hU.ring 5
  have ringU6 := hU.ring 6
  have ss1S := hS.ss1
  have ss1T := hT.ss1
  have ss1U := hU.ss1
  have ssRS := hS.ssR
  have st1S := hS.st1
  have st1T := hT.st1
  have st1U := hU.st1
  have stRS := hS.stR
  have violS := hS.viol
  rw [Fin.sum_univ_seven] at violS
  have violT := hT.viol
  rw [Fin.sum_univ_seven] at violT
  have violU := hU.viol
  rw [Fin.sum_univ_seven] at violU
  rcases Nat.eq_zero_or_pos (Ua 5 + Uc 5) with hb0 | hb0
  · rcases ringU5 hb0 with hr0 | hr0
    · linarith only [hb0, hr0, gapS, gapT, ne5]
    · linarith only [hb0, hr0, H1U5, V1T5, covP5, gapS, gapT, ss1T, st1T, violT]
  · rcases Nat.eq_zero_or_pos (Ua 6 + Uc 6) with hb1 | hb1
    · rcases ringU6 hb1 with hr1 | hr1
      · linarith only [hb1, hr1, gapS, gapT, ne6]
      · linarith only [hb1, hr1, H1S0, H2U6, V1S0, V1S1, V1S2, V1S3, V1S4, V2S5, covQ6, gapS, gapT, ss1S, ssRS, st1S, violS]
    · rcases Nat.eq_zero_or_pos (Sa 6 + Sc 6) with hb2 | hb2
      · rcases ringS6 hb2 with hr2 | hr2
        · linarith only [hb2, hr2, covP6, covQ6, gapS, gapT, ne6]
        · linarith only [hb2, hr2, H1S0, H2S6, V1S0, V1S1, V1S2, V1S3, V1S4, V2S5, gapS, gapT, ss1S, ssRS, st1S, violS]
      · rcases Nat.eq_zero_or_pos (Ta 5 + Tc 5) with hb3 | hb3
        · rcases ringT5 hb3 with hr3 | hr3
          · linarith only [hb3, hr3, covP5, covQ5, gapS, gapT, ne5]
          · linarith only [hb3, hr3, H1T5, V1T5, capPT5, gapS, gapT, ss1T, st1T, violT]
        · rcases Nat.eq_zero_or_pos (Ua 0 + Uc 0) with hb4 | hb4
          · rcases ringU0 hb4 with hr4 | hr4
            · linarith only [hb4, hr4, gapS, gapT, ne0]
            · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb5 | hb5
              · rcases ringS0 hb5 with hr5 | hr5
                · linarith only [hb4, hb5, hr4, hr5, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT0, covP0, covQ0, gapS, gapT, ss1T, st1T, violT]
                · linarith only [hb4, hb5, hb2, hr4, hr5, H2U6, V1S0, V1S1, V1S2, V1S3, V1S4, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, V2S5, capQS0, capQU0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
              · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb6 | hb6
                · rcases ringT0 hb6 with hr6 | hr6
                  · linarith only [hb4, hb6, hb2, hb5, hr4, hr6, H1U0, H2U6, V1S0, V1S1, V1S2, V1S3, V1S4, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, V2S5, covP0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                  · linarith only [hb4, hb6, hr4, hr6, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, capPU0, capQT0, capQU0, gapS, gapT, ss1T, st1T, violT]
                · rcases Nat.eq_zero_or_pos (Ta 2 + Tc 2) with hb7 | hb7
                  · rcases ringT2 hb7 with hr7 | hr7
                    · linarith only [hb4, hb7, hb1, hb2, hb3, hb5, hb6, hr4, hr7, H1U0, H2U5, V1S0, V1S1, V1S2, V1S3, V1S4, V1T0, V1T1, V1T5, V1U0, V1U1, V1U2, V1U3, V1U4, V2T2, V2T3, V2T4, covP0, covP5, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                    · linarith only [hb4, hb7, hb6, hr7, V1T2, V1T3, V1T4, V1T5, capQT2, gapS, gapT, ss1T, st1T, violT]
                  · rcases Nat.eq_zero_or_pos (Ta 3 + Tc 3) with hb8 | hb8
                    · rcases ringT3 hb8 with hr8 | hr8
                      · linarith only [hb4, hb8, hb1, hb2, hb3, hb5, hb6, hr4, hr8, H1U0, H2U5, V1S0, V1S1, V1S2, V1S3, V1S4, V1T0, V1T1, V1T2, V1T5, V1U0, V1U1, V1U2, V1U3, V1U4, V2T3, V2T4, covP0, covP5, covQ5, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                      · linarith only [hb4, hb8, hb6, hb7, hr4, hr8, V1T3, V1T4, V1T5, V1U0, V2T2, capPU1, capQT2, capQU0, gapS, gapT, ss1T, st1T, violT]
                    · rcases Nat.eq_zero_or_pos (Ta 1 + Tc 1) with hb9 | hb9
                      · rcases ringT1 hb9 with hr9 | hr9
                        · linarith only [hb4, hb9, hb2, hb5, hr4, hr9, H1U0, H2U6, V1S0, V1S1, V1S2, V1S3, V1S4, V1T0, V1U0, V1U1, V1U2, V1U3, V1U4, V1U5, V2S5, covP0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                        · linarith only [hb4, hb9, hb6, hr4, hr9, H2U0, V1T1, V1T2, V1T3, V1T4, V1T5, capQT1, capQU0, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb4, hb1, hb3, hb6, hb7, hb8, hb9, hr4, V1T5, V1U0, V1U1, V1U2, V1U3, V1U4, capQU0, covP5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
          · rcases Nat.eq_zero_or_pos (Ua 1 + Uc 1) with hb5 | hb5
            · rcases ringU1 hb5 with hr5 | hr5
              · linarith only [hb5, hr5, gapS, gapT, ne1]
              · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb6 | hb6
                · rcases ringS0 hb6 with hr6 | hr6
                  · linarith only [hb5, hb6, hr5, hr6, H1T1, V1T1, V1T2, V1T3, V1T4, V1T5, V2S0, capPU1, covQ1, gapS, gapT, ss1T, st1T, violT]
                  · linarith only [hb5, hb6, hb2, hb4, hr5, hr6, H1U1, H2U6, V1S0, V1S1, V1S2, V1S3, V1S4, V1U1, V1U2, V1U3, V1U4, V1U5, V2S5, capQS0, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                · rcases Nat.eq_zero_or_pos (Sa 1 + Sc 1) with hb7 | hb7
                  · rcases ringS1 hb7 with hr7 | hr7
                    · linarith only [hb5, hb7, hr5, hr7, H1T1, V1T1, V1T2, V1T3, V1T4, V1T5, capPU1, covQ1, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb5, hb7, hb2, hb4, hb6, hr5, hr7, H1S1, H1U1, H2U6, V1S1, V1S2, V1S3, V1S4, V1U1, V1U2, V1U3, V1U4, V1U5, V2S5, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                  · rcases Nat.eq_zero_or_pos (Ta 0 + Tc 0) with hb8 | hb8
                    · rcases ringT0 hb8 with hr8 | hr8
                      · linarith only [hb5, hb8, hb2, hb4, hb6, hr5, hr8, H1S1, H2U6, V1S1, V1S2, V1S3, V1S4, V1U1, V1U2, V1U3, V1U4, V1U5, V2S5, V2T0, covQ1, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                      · linarith only [hb5, hb8, hr5, hr8, H1T0, V1T0, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, capPU2, capQU1, gapS, gapT, ss1T, st1T, violT]
                    · linarith only [hb5, hb2, hb4, hb6, hb7, hb8, hr5, H1U1, H2U6, V1S1, V1S2, V1S3, V1S4, V1T1, V1T2, V1T3, V1T4, V1T5, V1U1, V1U2, V1U3, V1U4, V1U5, V2S5, covP1, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
            · rcases Nat.eq_zero_or_pos (Ua 2 + Uc 2) with hb6 | hb6
              · rcases ringU2 hb6 with hr6 | hr6
                · linarith only [hb6, hr6, gapS, gapT, ne2]
                · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb7 | hb7
                  · rcases ringS0 hb7 with hr7 | hr7
                    · linarith only [hb6, hb7, hb2, hb4, hb5, hr6, hr7, H1S0, H1T2, H1U2, H2U6, V1S2, V1S3, V1S4, V1T2, V1T3, V1T4, V1T5, V1U2, V1U3, V1U4, V1U5, V2S0, V2S1, V2S5, covP2, covQ2, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1T, st1U, stRS, violS, violT, violU]
                    · linarith only [hb6, hb7, hb2, hb4, hb5, hr6, hr7, H1S0, H1U2, H2U6, V1S0, V1S1, V1S2, V1S3, V1S4, V1U2, V1U3, V1U4, V1U5, V2S5, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                  · rcases Nat.eq_zero_or_pos (Sa 1 + Sc 1) with hb8 | hb8
                    · rcases ringS1 hb8 with hr8 | hr8
                      · linarith only [hb6, hb8, hr6, hr8, H1T2, V1T2, V1T3, V1T4, V1T5, V1U2, V2S1, capPU3, covQ2, gapS, gapT, ss1T, st1T, violT]
                      · linarith only [hb6, hb8, hb2, hb4, hb5, hb7, hr6, hr8, H2U6, V1S1, V1S2, V1S3, V1S4, V1U2, V1U3, V1U4, V1U5, V2S5, capQS1, capQU2, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · linarith only [hb6, hb2, hb4, hb5, hb7, hb8, hr6, H1U2, H2U6, V1S2, V1S3, V1S4, V1T2, V1T3, V1T4, V1T5, V1U2, V1U3, V1U4, V1U5, V2S5, covP2, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
              · rcases Nat.eq_zero_or_pos (Ua 3 + Uc 3) with hb7 | hb7
                · rcases ringU3 hb7 with hr7 | hr7
                  · linarith only [hb7, hr7, gapS, gapT, ne3]
                  · rcases Nat.eq_zero_or_pos (Sa 0 + Sc 0) with hb8 | hb8
                    · rcases ringS0 hb8 with hr8 | hr8
                      · linarith only [hb7, hb8, hb2, hb4, hb5, hb6, hr7, hr8, H1S0, H1T3, H2U6, V1S3, V1S4, V1T3, V1T4, V1T5, V1U3, V1U4, V1U5, V2S0, V2S1, V2S2, V2S5, capQU3, covP3, covQ3, covQ6, gapS, gapT, ss1T, ss1U, ssRS, st1S, st1T, st1U, violS, violT, violU]
                      · linarith only [hb7, hb8, hb2, hb4, hb5, hb6, hr7, hr8, H1S0, H1U3, H2U6, V1S0, V1S1, V1S2, V1S3, V1S4, V1U3, V1U4, V1U5, V2S5, capPU3, covQ6, gapS, gapT, ss1S, ss1U, st1S, st1U, violS, violU]
                    · linarith only [hb7, hb2, hb4, hb5, hb6, hb8, hr7, H1U3, H2U6, V1S3, V1S4, V1T3, V1T4, V1T5, V1U3, V1U4, V1U5, V2S5, covP3, covQ6, gapS, gapT, ss1S, ss1T, ss1U, st1S, st1T, st1U, violS, violT, violU]
                · rcases Nat.eq_zero_or_pos (Ua 4 + Uc 4) with hb8 | hb8
                  · rcases ringU4 hb8 with hr8 | hr8
                    · linarith only [hb8, hb0, hb1, hb4, hb5, hb6, hb7, hr8, gapS, gapT, ne4, ss1U, st1U, violU]
                    · linarith only [hb8, hb1, hb3, hb4, hb5, hb6, hb7, hr8, H1U4, V1T5, V1U4, capPU4, covP5, gapS, gapT, ss1T, ss1U, st1T, st1U, violT, violU]
                  · linarith only [hb0, hb1, hb4, hb5, hb6, hb7, hb8, gapS, gapT, ss1U, st1U, violU]

set_option maxHeartbeats 4000000 in
theorem case_6_6 (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gapS : Sp 6 + Sq 6 = 0) (gapT : Tp 6 + Tq 6 = 0) : False := by
  have _used := And.intro (And.intro hS hT) (And.intro hU (And.intro covP (And.intro covQ ne)))
  have covP6 := covP 6
  have covQ6 := covQ 6
  have ne6 := ne 6
  linarith only [covP6, covQ6, gapS, gapT, ne6]

theorem core (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (eS eT : Fin 7) (hle : eS ≤ eT) (gS : Sp eS + Sq eS = 0) (gT : Tp eT + Tq eT = 0) : False := by
  fin_cases eS <;> fin_cases eT
  · exact case_0_0 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_0_1 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_0_2 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_0_3 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_0_4 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_0_5 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_0_6 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact absurd hle (by decide)
  · exact case_1_1 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_1_2 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_1_3 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_1_4 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_1_5 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_1_6 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact case_2_2 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_2_3 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_2_4 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_2_5 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_2_6 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact case_3_3 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_3_4 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_3_5 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_3_6 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact case_4_4 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_4_5 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_4_6 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact case_5_5 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact case_5_6 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact absurd hle (by decide)
  · exact case_6_6 Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne gS gT

theorem arith (Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc : Fin 7 → ℕ) (Sss Sst Tss Tst Uss Ust : ℕ)
    (hS : Prof Sp Sq Sa Sc Sss Sst) (hT : Prof Tp Tq Ta Tc Tss Tst) (hU : Prof Up Uq Ua Uc Uss Ust)
    (covP : ∀ i, Up i ≤ Sp i + Tp i) (covQ : ∀ i, Uq i ≤ Sq i + Tq i) (ne : ∀ i, 1 ≤ Up i + Uq i)
    (gS : ∃ e, Sp e + Sq e = 0) (gT : ∃ e, Tp e + Tq e = 0) : False := by
  obtain ⟨eS, gS⟩ := gS
  obtain ⟨eT, gT⟩ := gT
  rcases le_total eS eT with h | h
  · exact core Sp Sq Sa Sc Tp Tq Ta Tc Up Uq Ua Uc Sss Sst Tss Tst Uss Ust hS hT hU covP covQ ne eS eT h gS gT
  · exact core Tp Tq Ta Tc Sp Sq Sa Sc Up Uq Ua Uc Tss Tst Sss Sst Uss Ust hT hS hU
      (fun i => by have := covP i; omega) (fun i => by have := covQ i; omega) ne eT eS h gT gS

theorem starThm : Star := by
  intro S T U vS gS vT gT vU sub
  by_contra gU
  exact arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (profOf S vS) (profOf T vT) (profOf U vU)
    (fun i => cover S T U sub Ev i) (fun i => cover S T U sub Od i) (noGap U gU)
    (gapProf S gS) (gapProf T gT)

theorem peeling : Peel := fun S P ne bound => peelRows S supp P ne bound

theorem repairing : Repair := by
  intro T m inj inc a
  apply repair T (fun i : Fin 98 => i.val) tail _ m inj inc a
  intro i _
  have hi : i.val < 7 * 14 := i.isLt
  simp [tail, graph, List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_lib_28559_aux

theorem PEqualNP.Outside.L_lib_28559 : (
  let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 7 14) 0 7) 5 ∅
  ) := by
  exact PEqualNP.Outside.L_lib_28559_aux.finish PEqualNP.Outside.L_lib_28559_aux.peeling PEqualNP.Outside.L_lib_28559_aux.repairing PEqualNP.Outside.L_lib_28559_aux.starThm
