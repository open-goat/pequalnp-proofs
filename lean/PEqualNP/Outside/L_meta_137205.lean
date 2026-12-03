import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_137205
open PEqualNP.AndCount PEqualNP.AndCount.AndCountCircuit

theorem sideTrue_congr {n k : ℕ} (U B : Finset (Fin n)) (F : Finset (Fin k)) (i : Fin k)
    (v1 v2 : Fin k → Bool) (h : ∀ j, j < i → v1 j = v2 j) :
    sideTrue U B F i v1 = sideTrue U B F i v2 := by
  unfold sideTrue
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro (hv | ⟨j, hjF, hji, hvj⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, hjF, hji, by rwa [← h j hji]⟩
  · rintro (hv | ⟨j, hjF, hji, hvj⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨j, hjF, hji, by rwa [h j hji]⟩

theorem gateValFuel_indep {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n)) :
    ∀ (m : ℕ) (i : Fin C.size), i.val < m →
      ∀ (d1 d2 : ℕ), i.val < d1 → i.val < d2 →
        C.gateValFuel U d1 i = C.gateValFuel U d2 i := by
  intro m
  induction m with
  | zero =>
    intro i hi
    exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro i hi d1 d2 hd1 hd2
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d1 ≠ 0) with ⟨k1, rfl⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d2 ≠ 0) with ⟨k2, rfl⟩
    simp only [gateValFuel]
    have hlt : ∀ j : Fin C.size, j < i → C.gateValFuel U k1 j = C.gateValFuel U k2 j := by
      intro j hji
      exact ih j (by omega) k1 k2 (by omega) (by omega)
    rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ hlt,
        sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ hlt]

theorem gateVal_unfold {n : ℕ} (C : AndCountCircuit n) (U : Finset (Fin n))
    (i : Fin C.size) :
    C.gateVal U i =
      (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) &&
       sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) := by
  have heq : C.gateVal U i = C.gateValFuel U (i.val + 1) i :=
    gateValFuel_indep C U C.size i i.isLt C.size (i.val + 1) i.isLt (Nat.lt_succ_self _)
  rw [heq]
  simp only [gateValFuel]
  have hlt : ∀ j : Fin C.size, j < i → C.gateValFuel U i.val j = C.gateVal U j := by
    intro j hji
    exact gateValFuel_indep C U C.size j j.isLt i.val C.size hji j.isLt
  rw [sideTrue_congr U (C.leftVars i) (C.leftGates i) i _ _ hlt,
      sideTrue_congr U (C.rightVars i) (C.rightGates i) i _ _ hlt]

def sideL (C : AndCountCircuit 8) (I : Finset (Fin 8)) (i : Fin C.size) : Bool :=
  sideTrue I (C.leftVars i) (C.leftGates i) i (C.gateVal I)

def sideR (C : AndCountCircuit 8) (I : Finset (Fin 8)) (i : Fin C.size) : Bool :=
  sideTrue I (C.rightVars i) (C.rightGates i) i (C.gateVal I)

theorem unionSide (C : AndCountCircuit 8) (U I J B : Finset (Fin 8))
    (F : Finset (Fin C.size)) (i : Fin C.size) (hU : U ⊆ I ∪ J)
    (ih : ∀ j < i, C.gateVal U j = true → C.gateVal I j = true ∨ C.gateVal J j = true) :
    sideTrue U B F i (C.gateVal U) = true →
    sideTrue I B F i (C.gateVal I) = true ∨ sideTrue J B F i (C.gateVal J) = true := by
  simp only [sideTrue, decide_eq_true_eq]
  rintro (⟨v, hv, hu⟩ | ⟨j, hj, hji, ht⟩)
  · rcases Finset.mem_union.mp (hU hu) with h | h
    · exact Or.inl (Or.inl ⟨v, hv, h⟩)
    · exact Or.inr (Or.inl ⟨v, hv, h⟩)
  · rcases ih j hji ht with h | h
    · exact Or.inl (Or.inr ⟨j, hj, hji, h⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hji, h⟩)

def inputSide (C : AndCountCircuit 8) (left : Bool) : Finset (Fin 8) :=
  if h : 0 < C.size then if left then C.leftVars ⟨0,h⟩ else C.rightVars ⟨0,h⟩ else ∅

def hit (I B : Finset (Fin 8)) : Bool := decide (∃ v ∈ I, v ∈ B)

theorem sideZero (C : AndCountCircuit 8) (I : Finset (Fin 8)) (i : Fin C.size) (h : i.val = 0) :
    sideL C I i = hit I (inputSide C true) ∧ sideR C I i = hit I (inputSide C false) := by
  have hp : 0 < C.size := by omega
  have he : i = ⟨0,hp⟩ := Fin.ext h
  subst i
  simp [sideL, sideR, sideTrue, inputSide, hp, hit, Fin.lt_def, and_comm]

def later (C : AndCountCircuit 8) (I : Finset (Fin 8)) (k : Nat) : Bool :=
  if h : k < C.size then sideL C I ⟨k,h⟩ else false

def cross (a b c d : Bool) : Bool :=
  (a && !b && !c && d) || (!a && b && c && !d)

theorem separating (C : AndCountCircuit 8) (hs : C.size ≤ 3) (I J U : Finset (Fin 8))
    (hU : U ⊆ I ∪ J) (hI : C.eval I = false) (hJ : C.eval J = false) (ht : C.eval U = true) :
    later C I 1 ≠ later C J 1 ∨ later C I 2 ≠ later C J 2 ∨
      cross (hit I (inputSide C true)) (hit I (inputSide C false))
        (hit J (inputSide C true)) (hit J (inputSide C false)) = true := by
  by_contra! h
  obtain ⟨h1,h2,h0⟩ := h
  have gate (i : Fin C.size) : C.gateVal U i = true →
      C.gateVal I i = true ∨ C.gateVal J i = true := by
    induction i using ((wellFounded_lt : WellFounded ((· < ·) : Fin C.size → Fin C.size → Prop)).induction) with
    | h i ih =>
      intro hi
      rw [gateVal_unfold, Bool.and_eq_true] at hi
      rw [gateVal_unfold C I, gateVal_unfold C J]
      change (sideL C I i && sideR C I i) = true ∨ (sideL C J i && sideR C J i) = true
      have hl := unionSide C U I J _ _ i hU ih hi.1
      have hr := unionSide C U I J _ _ i hU ih hi.2
      change sideL C I i = true ∨ sideL C J i = true at hl
      change sideR C I i = true ∨ sideR C J i = true at hr
      by_cases hz : i.val = 0
      · obtain ⟨il,ir⟩ := sideZero C I i hz
        obtain ⟨jl,jr⟩ := sideZero C J i hz
        rw [← il, ← ir, ← jl, ← jr] at h0
        unfold cross at h0
        revert h0 hl hr
        generalize sideL C I i = a, sideR C I i = b, sideL C J i = c, sideR C J i = d
        decide +revert
      · have hv : i.val = 1 ∨ i.val = 2 := by omega
        have eqn : sideL C I i = sideL C J i := by
          rcases hv with hi | hi
          · have lt : 1 < C.size := by omega
            simpa [later, lt, ← hi] using h1
          · have lt : 2 < C.size := by omega
            simpa [later, lt, ← hi] using h2
        rw [eqn] at hl ⊢
        simp only [Bool.and_eq_true] at *
        tauto
  simp only [eval, decide_eq_true_eq] at ht
  have pos : C.eval I = true ∨ C.eval J = true := by
    simp only [eval, decide_eq_true_eq]
    rcases ht with ⟨v,hv,hm⟩ | ⟨i,hi,hg⟩
    · rcases Finset.mem_union.mp (hU hm) with ha | hb
      · exact Or.inl (Or.inl ⟨v,hv,ha⟩)
      · exact Or.inr (Or.inl ⟨v,hv,hb⟩)
    · rcases gate i hg with ha | hb
      · exact Or.inl (Or.inr ⟨i,hi,ha⟩)
      · exact Or.inr (Or.inr ⟨i,hi,hb⟩)
  simp [hI,hJ] at pos

def row : Fin 8 → Finset (Fin 8) := ![{2, 4}, {0, 1, 5}, {1, 3, 5}, {1, 4, 5}, {0, 2, 6}, {2, 3, 6}, {0, 1, 7}, {1, 4, 7}]

def adjacent : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6)

set_option synthInstance.maxSize 8192 in
theorem good : ∀ i : Fin 8, (∀ a ∈ row i, ∀ b ∈ row i, ¬ adjacent a b) ∧
    (∀ u : Fin 8, u ∉ row i → ∃ a ∈ row i, adjacent u a) := by
  let (a b : Fin 8) : Decidable (adjacent a b) := by
    unfold adjacent
    infer_instance
  decide

theorem diff : ∀ i j : Fin 8, i ≠ j → ∃ w ∈ row i, w ∉ row j := by decide

def profile (A : Finset (Fin 8)) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => hit (row i) A)

def catalog : List (Finset (Fin 8)) := [{1, 2, 3, 5}, {0, 2, 4, 5}, {1, 4, 5, 6}, {0, 3, 6, 7}, {1, 4, 6, 7}, {2, 5, 6, 7}, {4, 5, 6, 7}]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem catalog_ok : ∀ A : Finset (Fin 8), (profile A).card = 4 → profile A ∈ catalog := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem collision : ∀ a ∈ catalog, ∀ b ∈ catalog,
    4 < (Finset.univ \ (a \ b)).card ∨ 4 < (Finset.univ \ (b \ a)).card := by decide +kernel

theorem impossible (A B : Finset (Fin 8)) (b c : Fin 8 → Bool)
    (pair : ∀ i j, i ≠ j → b i ≠ b j ∨ c i ≠ c j ∨
      cross (hit (row i) A) (hit (row i) B) (hit (row j) A) (hit (row j) B) = true) : False := by
  have bound (Z : Finset (Fin 8)) (hz : ∀ i ∈ Z, ∀ j ∈ Z,
      cross (hit (row i) A) (hit (row i) B) (hit (row j) A) (hit (row j) B) = false) : Z.card ≤ 4 := by
    let enc (i : ↥Z) : Bool × Bool := (b i.val, c i.val)
    have inj : Function.Injective enc := by
      intro i j eqn
      apply Subtype.ext
      by_contra ne
      have hb := congrArg Prod.fst eqn
      have hc := congrArg Prod.snd eqn
      change b i.val = b j.val at hb
      change c i.val = c j.val at hc
      simpa [hb,hc,hz _ i.property _ j.property] using pair _ _ ne
    simpa using Fintype.card_le_of_injective enc inj
  have ban (x y : Finset (Fin 8)) :
      ∀ i ∈ Finset.univ \ (profile x \ profile y), ∀ j ∈ Finset.univ \ (profile x \ profile y), cross (hit (row i) x) (hit (row i) y) (hit (row j) x) (hit (row j) y) = false := by
    intro i hi j hj
    change i ∈ Finset.univ \ (profile x \ profile y) at hi
    change j ∈ Finset.univ \ (profile x \ profile y) at hj
    simp [profile] at hi hj
    unfold cross
    revert hi hj
    generalize hit (row i) x = a, hit (row i) y = b', hit (row j) x = c', hit (row j) y = d
    decide +revert
  have easy (a b' : Finset (Fin 8)) (ha : a.card ≠ 4) :
      4 < (Finset.univ \ (a \ b')).card ∨ 4 < (Finset.univ \ (b' \ a)).card := by
    rcases lt_or_gt_of_ne ha with h | h
    · left
      have sub : (a \ b').card ≤ a.card := Finset.card_le_card Finset.sdiff_subset
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    · right
      have sub : a ⊆ Finset.univ \ (b' \ a) := by
        intro u hu
        simp [hu]
      exact lt_of_lt_of_le h (Finset.card_le_card sub)
  have obstacle : 4 < (Finset.univ \ (profile A \ profile B)).card ∨ 4 < (Finset.univ \ (profile B \ profile A)).card := by
    by_cases hA : (profile A).card = 4
    · by_cases hB : (profile B).card = 4
      · exact collision _ (catalog_ok A hA) _ (catalog_ok B hB)
      · exact (easy _ _ hB).symm
    · exact easy _ _ hA
  rcases obstacle with h | h
  · exact (Nat.not_lt_of_ge (bound _ (ban A B))) h
  · apply (Nat.not_lt_of_ge (bound _ ?_)) h
    intro i hi j hj
    have swapped := ban B A i hi j hj
    unfold cross at *
    revert swapped
    generalize hit (row i) A = a, hit (row i) B = b', hit (row j) A = c', hit (row j) B = d
    decide +revert

end PEqualNP.Outside.L_meta_137205

open PEqualNP.Outside.L_meta_137205 in
theorem PEqualNP.Outside.L_meta_137205 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  intro hex
  obtain ⟨C, _, hs, fit⟩ := hex
  have pair (i j : Fin 8) (hne : i ≠ j) : later C (row i) 1 ≠ later C (row j) 1 ∨ later C (row i) 2 ≠ later C (row j) 2 ∨ cross (hit (row i) (inputSide C true)) (hit (row i) (inputSide C false)) (hit (row j) (inputSide C true)) (hit (row j) (inputSide C false)) = true := by
    obtain ⟨w,hi,hj⟩ := diff i j hne
    exact separating C hs (row i) (row j) (insert w (row j))
      (Finset.insert_subset (Finset.mem_union_left _ hi) Finset.subset_union_right)
      (fit _ (good i)).1 (fit _ (good j)).1 ((fit _ (good j)).2 w hj)
  apply impossible (inputSide C true) (inputSide C false) (fun i => later C (row i) 1) (fun i => later C (row i) 2)
  exact pair
