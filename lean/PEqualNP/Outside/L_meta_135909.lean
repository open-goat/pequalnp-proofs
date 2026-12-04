import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135909_aux
namespace N0
def N7 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def X8 : Bool → Nat
 | true => 1
 | false => 0
theorem B5 (c u v : Bool) : N7 c u v = N7 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem T88 {c u L8 v : Bool} (h : N7 c u v ≠ N7 c L8 v) :
  N7 c u v = u ∧ N7 c L8 v = L8 ∧ v = !c := by
 cases c <;> cases u <;> cases L8 <;> cases v <;> simp_all [N7]
theorem K21 {c u v L8 Z5 : Bool} (h1 : N7 c u v = true) (h2 : N7 c L8 Z5 = false) :
  (u = true ∧ L8 = false) ∨ (v = true ∧ Z5 = false) := by
 cases c <;> cases u <;> cases v <;> cases L8 <;> cases Z5 <;> simp_all [N7]
theorem r5 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def U2 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem h8 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ U2 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [U2, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [U2]
theorem N3 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (U2 k w X).card + 1 = X.card + X8 k := by
 cases k
 ·simp only [U2, Bool.cond_false, X8, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [U2, Bool.cond_true, X8]
theorem J3 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section C90
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (k4 : P → Bool)
def b5 (S : Finset W) (w : W) (x q : P) : Prop :=
 k4 x ≠ k4 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def L6 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, b5 ev k4 S w x q
def P3 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, L6 ev k4 S i x ∧ L6 ev k4 S j x ∧ L6 ev k4 S i y ∧ L6 ev k4 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def j0 (S : Finset W) (w : W) : Prop :=
 ∃ x y, L6 ev k4 S w x ∧ L6 ev k4 S w y ∧ k4 x = k4 y ∧ ev w x ≠ ev w y
def i4 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → P3 ev k4 S i j) ∧ (β = true → ∀ i ∈ C, j0 ev k4 S i)
def Sep (S : Finset W) : Prop := ∀ x q, k4 x ≠ k4 q → ∃ w ∈ S, ev w x ≠ ev w q
def k6 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (U2 k a S)
def Q5 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c x5 O1, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = N7 c (ev a x) (ev d x)) ∧
    S' = insert g (U2 O1 d (U2 x5 a S))
def Closed (ok : W → Prop) (O7 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {O7} b t) ∧ (∀ S S' b t, k6 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, Q5 ev ok S S' → Q S' b t → Q S (b + 1) t)
def Y4 (ok : W → Prop) (O7 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok O7 Q → Q S b t
def r7 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, L6 ev k4 S w x → L6 ev k4 S' w' x) ∧
    (∀ x y, L6 ev k4 S w x → L6 ev k4 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem e7 {S S' : Finset W} {i j i' F4 : W} (h : P3 ev k4 S i j) (hi : r7 ev k4 S S' i i')
  (hj : r7 ev k4 S S' j F4) (P6 : i' ≠ F4) : P3 ev k4 S' i' F4 := by
 obtain ⟨-, x, y, h1, h2, R4, S0, h5⟩ := h
 refine ⟨P6, x, y, hi.1 x h1, hj.1 x h2, hi.1 y R4, hj.1 y S0, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 R4 h5)
 ·exact Or.inr (hj.2 x y h2 S0 h5)
theorem J99 {S : Finset W} {i j : W} (h : P3 ev k4 S i j) : P3 ev k4 S j i := by
 obtain ⟨P6, x, y, h1, h2, R4, S0, h5⟩ := h
 exact ⟨Ne.symm P6, x, y, h2, h1, S0, R4, h5.symm⟩
theorem C8 {S S' : Finset W} {w w' : W} (h : j0 ev k4 S w) (hw : r7 ev k4 S S' w w') :
  j0 ev k4 S' w' := by
 obtain ⟨x, y, h1, h2, R4, S0⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, R4, hw.2 x y h1 h2 S0⟩
theorem u9 {S S' C D : Finset W} {β : Bool} (h : i4 ev k4 S C β) (hD : D ⊆ C)
  (d9 : ∀ w ∈ D, w ∈ S' ∧ r7 ev k4 S S' w w) : i4 ev k4 S' D β := by
 refine ⟨fun w hw => (d9 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact e7 ev k4 (h.2.1 i (hD hi) j (hD hj) hij) (d9 i hi).2 (d9 j hj).2 hij
 ·exact C8 ev k4 (h.2.2 hb i (hD hi)) (d9 i hi).2
theorem E9 {S S' C D : Finset W} {β : Bool} {e g : W} (h : i4 ev k4 S C β) (hD : D ⊆ C)
  (d9 : ∀ w ∈ D, w ∈ S' ∧ r7 ev k4 S S' w w) (he : e ∈ C) (n14 : e ∉ D) (hg : g ∈ S')
  (U5 : g ∉ D) (I1 : r7 ev k4 S S' e g) : i4 ev k4 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (d9 w hw).1
 ·intro i I35 j M81 hij
  rcases Finset.mem_insert.1 I35 with h1 | hi <;> rcases Finset.mem_insert.1 M81 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact e7 ev k4 (h.2.1 e he j (hD hj) (fun R4 => n14 (R4 ▸ hj))) I1 (d9 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact e7 ev k4 (h.2.1 i (hD hi) e he (fun R4 => n14 (R4 ▸ hi))) (d9 i hi).2 I1 hij
  ·exact e7 ev k4 (h.2.1 i (hD hi) j (hD hj) hij) (d9 i hi).2 (d9 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact C8 ev k4 (h.2.2 hb e he) I1
  ·exact C8 ev k4 (h.2.2 hb i (hD hi)) (d9 i hi).2
theorem c79 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = N7 c (ev a x) (ev d x)) (p7 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (X6 : u ≠ a) (E29 : u ≠ d) : r7 ev k4 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, R4⟩ => ⟨q, h1, h2, fun v hv S5 => ?_⟩, fun x y _ _ h => h⟩
 by_cases i8 : v = g
 ·subst i8
  rw [hg, hg, R4 a ha (Ne.symm X6), R4 d hd (Ne.symm E29)]
 ·exact R4 v (p7 v hv i8) S5
theorem L5 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = N7 c (ev a x) (ev d x)) (hd : d ∈ S) (s5 : d ≠ a)
  (p7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (G9 : Sep ev k4 S') :
  ∀ x q, b5 ev k4 S a x q → b5 ev k4 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, R4⟩
 have h9 : ev d x = ev d q := R4 d hd s5
 have e8 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, P6⟩ := G9 x q h1
  by_cases J4 : w = g
  ·exact J4 ▸ P6
  ·exact absurd (R4 w (p7 w hw J4).1 (p7 w hw J4).2) P6
 rw [hg, hg, h9] at e8
 obtain ⟨e1, e2, Y6⟩ := T88 e8
 refine ⟨⟨h1, ?_, fun v hv i8 => R4 v (p7 v hv i8).1 (p7 v hv i8).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, h9]; exact e8
 ·rw [hg, h9]; exact e1
 ·rw [hg]; exact e2
 ·rw [h9]; exact Y6
theorem B4 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = N7 c (ev a x) (ev d x)) (hd : d ∈ S) (s5 : d ≠ a)
  (p7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (G9 : Sep ev k4 S') : r7 ev k4 S S' a g := by
 have H := L5 ev k4 hg hd s5 p7 G9
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, U8⟩ P6 => ?_⟩
 rw [(H x q hq).2.1, (H y r U8).2.1]
 exact P6
theorem s89 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = N7 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (j6 : a ≠ d)
  (p7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (G9 : Sep ev k4 S') : ¬ P3 ev k4 S a d := by
 have A65 := L5 ev k4 hg hd (Ne.symm j6) (fun v hv i8 => ⟨(p7 v hv i8).1, (p7 v hv i8).2.1⟩) G9
 have hg' : ∀ x, ev g x = N7 c (ev d x) (ev a x) := fun x => by rw [hg, B5]
 have u67 := L5 ev k4 hg' ha j6 (fun v hv i8 => ⟨(p7 v hv i8).1, (p7 v hv i8).2.2⟩) G9
 rintro ⟨-, x, y, ⟨I2, s1⟩, ⟨d4, s2⟩, ⟨K8, m0⟩, ⟨N28, y3⟩, h5⟩
 have e1 := (A65 x I2 s1).2.2.2
 have e2 := (u67 x d4 s2).2.2.2
 have Y6 := (A65 y K8 m0).2.2.2
 have Z4 := (u67 y N28 y3).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans Z4.symm)
 ·exact h5 (e1.trans Y6.symm)
theorem U22 {S S' : Finset W} {a z u : W} (H5 : ∀ x, ev z x = !ev a x)
  (p7 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (X6 : u ≠ a) : r7 ev k4 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, R4⟩ => ⟨q, h1, h2, fun v hv S5 => ?_⟩, fun x y _ _ h => h⟩
 by_cases I7 : v = z
 ·subst I7
  rw [H5, H5, R4 a ha (Ne.symm X6)]
 ·exact R4 v (p7 v hv I7) S5
theorem h14 {S S' : Finset W} {a z : W} (H5 : ∀ x, ev z x = !ev a x)
  (p7 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : r7 ev k4 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, R4⟩ => ⟨q, h1, ?_, fun v hv I7 => R4 v (p7 v hv I7).1 (p7 v hv I7).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [H5, H5]; exact r5 h2
 ·rw [H5, H5]; exact r5 h
theorem m74 {S S' C : Finset W} {a d g : W} {c x5 O1 β : Bool}
  (hg : ∀ x, ev g x = N7 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (j6 : a ≠ d) (V2 : g ∉ S)
  (F9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → x5 = true) ∧ (v = d → O1 = true))
  (o1 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (m3 : g ∈ S')
  (G9 : Sep ev k4 S') (hC : i4 ev k4 S C β) :
  ∃ C', i4 ev k4 S' C' β ∧ C.card ≤ C'.card + X8 x5 + X8 O1 := by
 have q8 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have U5 : g ∉ (C.erase a).erase d := fun h => V2 (hC.1 (q8 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ r7 ev k4 S S' w w := by
  intro w hw
  obtain ⟨i59, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨s8, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨o1 w (hC.1 hw) s8 i59, c79 ev k4 hg (fun v hv i8 => (F9 v hv i8).1) ha hd s8 i59⟩
 have hg' : ∀ x, ev g x = N7 c (ev d x) (ev a x) := fun x => by rw [hg, B5]
 have x24 := J3 (C.erase a) d
 have L93 := J3 C a
 have A1 := Finset.card_insert_of_notMem U5
 have M65 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have S11 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases x5 <;> cases O1
 ·have D5 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv i8 =>
   ⟨(F9 v hv i8).1, fun h => Bool.false_ne_true ((F9 v hv i8).2.1 h)⟩
  have w7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv i8 =>
   ⟨(F9 v hv i8).1, fun h => Bool.false_ne_true ((F9 v hv i8).2.2 h)⟩
  have S7 := B4 ev k4 hg hd (Ne.symm j6) D5 G9
  have TD := B4 ev k4 hg' ha j6 w7 G9
  by_cases B9 : a ∈ C
  ·have Z7 : d ∉ C := fun Z7 => s89 ev k4 hg ha hd j6
    (fun v hv i8 => ⟨(D5 v hv i8).1, (D5 v hv i8).2, (w7 v hv i8).2⟩) G9 (hC.2.1 a B9 d Z7 j6)
   refine ⟨_, E9 ev k4 hC q8 tail B9 M65 m3 U5 S7, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => Z7 (Finset.mem_of_mem_erase h))] at A1 ⊢
   simp only [X8]
   omega
  ·by_cases Z7 : d ∈ C
   ·refine ⟨_, E9 ev k4 hC q8 tail Z7 S11 m3 U5 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem B9] at A1 x24 ⊢
    simp only [X8]
    omega
   ·refine ⟨_, u9 ev k4 hC q8 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem B9, Finset.erase_eq_of_notMem Z7]
    simp only [X8]
    omega
 ·have D5 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv i8 =>
   ⟨(F9 v hv i8).1, fun h => Bool.false_ne_true ((F9 v hv i8).2.1 h)⟩
  have S7 := B4 ev k4 hg hd (Ne.symm j6) D5 G9
  by_cases B9 : a ∈ C
  ·refine ⟨_, E9 ev k4 hC q8 tail B9 M65 m3 U5 S7, ?_⟩
   simp only [X8]
   omega
  ·refine ⟨_, u9 ev k4 hC q8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem B9] at x24 ⊢
   simp only [X8]
   omega
 ·have w7 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv i8 =>
   ⟨(F9 v hv i8).1, fun h => Bool.false_ne_true ((F9 v hv i8).2.2 h)⟩
  have TD := B4 ev k4 hg' ha j6 w7 G9
  by_cases Z7 : d ∈ C
  ·refine ⟨_, E9 ev k4 hC q8 tail Z7 S11 m3 U5 TD, ?_⟩
   simp only [X8]
   omega
  ·refine ⟨_, u9 ev k4 hC q8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => Z7 (Finset.mem_of_mem_erase h))]
   simp only [X8]
   omega
 ·refine ⟨_, u9 ev k4 hC q8 tail, ?_⟩
  simp only [X8]
  omega
theorem a13 {S S' C : Finset W} {a z : W} {k β : Bool}
  (H5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (y4 : z ∉ S)
  (F9 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (o1 : ∀ v ∈ S, v ≠ a → v ∈ S') (f89 : z ∈ S') (hC : i4 ev k4 S C β) :
  ∃ C', i4 ev k4 S' C' β ∧ C.card ≤ C'.card + X8 k := by
 have q8 : C.erase a ⊆ C := Finset.erase_subset _ _
 have e66 : z ∉ C.erase a := fun h => y4 (hC.1 (q8 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ r7 ev k4 S S' w w := by
  intro w hw
  obtain ⟨s8, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨o1 w (hC.1 hw) s8, U22 ev k4 H5 (fun v hv I7 => (F9 v hv I7).1) ha s8⟩
 have L93 := J3 C a
 have A1 := Finset.card_insert_of_notMem e66
 cases k
 ·have D5 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv I7 =>
   ⟨(F9 v hv I7).1, fun h => Bool.false_ne_true ((F9 v hv I7).2 h)⟩
  by_cases B9 : a ∈ C
  ·refine ⟨_, E9 ev k4 hC q8 tail B9 (Finset.notMem_erase a C) f89 e66
    (h14 ev k4 H5 D5), ?_⟩
   simp only [X8]
   omega
  ·refine ⟨_, u9 ev k4 hC q8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem B9]
   simp only [X8]
   omega
 ·refine ⟨_, u9 ev k4 hC q8 tail, ?_⟩
  simp only [X8]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev k4 S ∧ ∀ C β, i4 ev k4 S C β → S.card + C.card + X8 β ≤ b + 2
theorem m39 (O7 : W) (W3 : ∀ x, ev O7 x = k4 x) (b : Nat) : Bound ev k4 {O7} b := by
 refine ⟨fun x q W2 => ⟨O7, Finset.mem_singleton_self _, by rw [W3, W3]; exact W2⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [X8]
  omega
 ·have O9 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have C87 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, X7, P6⟩ := hC.2.2 rfl i hi
   rw [C87, W3, W3] at P6
   exact P6 X7
  subst O9
  simp only [X8, Finset.card_empty]
  omega
theorem z54 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : k6 ev ok S S')
    (h : Bound ev k4 S' b) : Bound ev k4 S b := by
  obtain ⟨a, z, k, ha, y4, -, H5, rfl⟩ := hs
  obtain ⟨G9, z3⟩ := h
  have P10 : z ∉ U2 k a S := fun h => y4 (h8.1 h).1
  have C7 := Finset.card_insert_of_notMem P10
  have Y8 := N3 k ha
  refine ⟨fun x q W2 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, P6⟩ := G9 x q W2
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => P6 (by rw [H5, H5, h2])⟩
    · exact ⟨w, (h8.1 hw).1, P6⟩
  · obtain ⟨C', D0, hle⟩ := a13 ev k4 H5 ha y4
      (fun v hv I7 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 I7
        · exact h8.1 hv)
      (fun v hv j1 => Finset.mem_insert_of_mem (h8.2 ⟨hv, fun h => absurd h j1⟩))
      (Finset.mem_insert_self _ _) hC
    have := z3 C' β D0
    omega
theorem K40 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : Q5 ev ok S S')
    (h : Bound ev k4 S' b) : Bound ev k4 S (b + 1) := by
  obtain ⟨a, d, g, c, x5, O1, ha, hd, j6, V2, -, hg, rfl⟩ := hs
  obtain ⟨G9, z3⟩ := h
  have hd' : d ∈ U2 x5 a S := h8.2 ⟨hd, fun h => absurd h (Ne.symm j6)⟩
  have D94 : g ∉ U2 O1 d (U2 x5 a S) := fun h => V2 (h8.1 (h8.1 h).1).1
  have C7 := Finset.card_insert_of_notMem D94
  have Y8 := N3 O1 hd'
  have g30 := N3 x5 ha
  refine ⟨fun x q W2 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, P6⟩ := G9 x q W2
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (P6 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (h8.1 (h8.1 hw).1).1, P6⟩
  · obtain ⟨C', D0, hle⟩ := m74 ev k4 hg ha hd j6 V2
      (fun v hv i8 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 i8
        · have h2 := h8.1 hv
          have R4 := h8.1 h2.1
          exact ⟨R4.1, R4.2, h2.2⟩)
      (fun v hv j1 Q84 => Finset.mem_insert_of_mem
        (h8.2 ⟨h8.2 ⟨hv, fun h => absurd h j1⟩, fun h => absurd h Q84⟩))
      (Finset.mem_insert_self _ _) G9 hC
    have := z3 C' β D0
    omega
theorem S4 (ok : W → Prop) (O7 : W) (W3 : ∀ x, ev O7 x = k4 x) {S : Finset W} {b t : Nat}
    (h : Y4 ev ok O7 S b t) : Bound ev k4 S b :=
  h (fun S b _ => Bound ev k4 S b)
    ⟨fun b _ => m39 ev k4 O7 W3 b, fun _ _ _ _ hs h => z54 ev k4 ok hs h,
      fun _ _ _ _ hs h => K40 ev k4 ok hs h⟩
def k22 (S : Finset W) : Prop := ∀ x q, k4 x = true → k4 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem o39 (ok : W → Prop) (O7 : W) (W3 : ∀ x, ev O7 x = k4 x) {S : Finset W} {b : Nat}
  (h : Y4 ev ok O7 S b 0) : k22 ev k4 S := by
 refine h (fun S _ t => t = 0 → k22 ev k4 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨O7, Finset.mem_singleton_self _, by rw [W3]; exact hx, by rw [W3]; exact hq⟩
 ·intro _ _ _ t _ _ O9
  exact absurd O9 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs F7 O9 x q hx hq
  obtain ⟨a, d, g, c, x5, O1, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := F7 O9 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases K21 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (h8.1 (h8.1 hw).1).1, h1, h2⟩
end C90
end N0
namespace N0
def S8 : Nat := 18446744073709551615
theorem X1 : S8 = 2 ^ 64 - 1 := by decide
theorem n0 (i : Nat) : S8.testBit i = decide (i < 64) := by
 rw [X1]
 exact Nat.testBit_two_pow_sub_one 64 i
def Y7 (v r : Nat) : Nat := if v.testBit r then v ^^^ S8 else v
theorem K4 {v r q : Nat} (hq : q < 64) : (Y7 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold Y7
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, n0, hq]
 ·simp [h]
def notM (c : Nat) : Nat := S8 ^^^ (c &&& S8)
theorem N34 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, n0, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, n0, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, i7 => i7
 | v :: l, T3, i7 => cc r l (T3 ||| Y7 v r) (i7 ||| (T3 &&& Y7 v r))
theorem E56 (r q : Nat) : ∀ (l : List Nat) (T3 i7 : Nat), i7.testBit q = true → (cc r l T3 i7).testBit q = true
  | [], _, _, h => h
  | v :: l, T3, i7, h => by
    simp only [cc]
    exact E56 r q l _ _ (by simp [Nat.testBit_or, h])
theorem z8 (r q : Nat) : ∀ (l : List Nat) (T3 i7 u : Nat), T3.testBit q = true → u ∈ l →
    (Y7 u r).testBit q = true → (cc r l T3 i7).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, T3, i7, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact E56 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact z8 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem u25 (r q : Nat) : ∀ (l : List Nat) (T3 i7 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (Y7 u r).testBit q = true → (Y7 v r).testBit q = true → (cc r l T3 i7).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, T3, i7, u, v, hu, hv, R5, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl R5
      · exact z8 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact z8 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact u25 r q l _ _ u v hu' hv' R5 h1 h2
def Z8 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: Z8 S (r + 1) n
def z5 (T k c r : Nat) : Bool := (Y7 T r &&& Y7 k r &&& notM c) != 0
def H7 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if z5 T k c r then 2 ^ r else 0) ||| H7 T k (r + 1) cs
theorem D53 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (H7 T k r (Z8 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ z5 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [Z8, H7] at h
  | succ n T2 =>
    intro r h
    simp only [Z8, H7, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, R4⟩ := T2 (r + 1) h
      exact ⟨by omega, by omega, R4⟩
def b4 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def A8 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem K9 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : z5 T k (cc p S 0 0) p = true) : L6 b4 (A8 T) S.toFinset k ⟨p, hp⟩ := by
 unfold z5 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, R4⟩ := hq
 obtain ⟨l5, hc⟩ := (N34 _ _).1 R4
 refine ⟨⟨q, l5⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((K4 l5).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((K4 l5).1 h2) e.symm
 ·intro v hv F65
  show v.testBit p = v.testBit q
  by_contra P6
  have S0 : (Y7 v p).testBit q = true := (K4 l5).2 (fun e => P6 e.symm)
  have h5 := u25 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm F65) h2 S0
  rw [hc] at h5
  exact Bool.false_ne_true h5
def P8 (s w : Nat) : Bool := (s &&& S8 &&& w) != 0 && (s &&& notM w) != 0
theorem P62 {s w : Nat} (h : P8 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [P8, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, n0, decide_eq_true_eq] at hx hy
 obtain ⟨⟨x17, J5⟩, v79⟩ := hx
 obtain ⟨z42, I38⟩ := hy
 obtain ⟨J90, O30⟩ := (N34 _ _).1 I38
 exact ⟨x, y, J5, J90, x17, z42, by rw [v79, O30]; decide⟩
def A7 (T : Nat) (S : List Nat) (k : Nat) : Nat := H7 T k 0 (Z8 S 0 64)
theorem G7 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (A7 T S k).testBit p = true) :
  ∃ hp : p < 64, L6 b4 (A8 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, R4⟩ := D53 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, K9 hk hp R4⟩
def N40 (w s w' s' : Nat) : Bool := P8 (s &&& s') w || P8 (s &&& s') w'
theorem i5 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : N40 i (A7 T S i) j (A7 T S j) = true) : P3 b4 (A8 T) S.toFinset i j := by
 have key : ∀ w, P8 (A7 T S i &&& A7 T S j) w = true → ∃ x y : Fin 64,
   L6 b4 (A8 T) S.toFinset i x ∧ L6 b4 (A8 T) S.toFinset j x ∧
   L6 b4 (A8 T) S.toFinset i y ∧ L6 b4 (A8 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, l4, q6, P6⟩ := P62 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at l4 q6
  obtain ⟨_, s1⟩ := G7 hi l4.1
  obtain ⟨_, s2⟩ := G7 hj l4.2
  obtain ⟨_, m0⟩ := G7 hi q6.1
  obtain ⟨_, y3⟩ := G7 hj q6.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, m0, y3, P6⟩
 simp only [N40, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, m0, y3, P6⟩ := key i h
  exact ⟨hij, x, y, s1, s2, m0, y3, Or.inl P6⟩
 ·obtain ⟨x, y, s1, s2, m0, y3, P6⟩ := key j h
  exact ⟨hij, x, y, s1, s2, m0, y3, Or.inr P6⟩
def a4 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && a4 l
theorem D14 : ∀ l : List Nat, a4 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [a4, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, D14 l h.2⟩
end N0
namespace T4
open N0
section s44
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (k4 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def A9 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, A9 S n p ∧ k4 p = true ∧ Le ev S p q ∧ k4 q = false ∧ Le ev S q r
theorem K58 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem i78 {S : Finset W} (n : Nat) : ∀ {p r : P}, A9 ev k4 S n p → Le ev S p r → A9 ev k4 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h U26
    obtain ⟨y2, q, h1, h2, R4, S0, h5⟩ := h
    exact ⟨y2, q, h1, h2, R4, S0, K58 ev h5 U26⟩
theorem O5 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → A9 ev k4 S n r → A9 ev k4 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, R4, S0, h5⟩ := h
      exact O5 n m (by omega) (i78 ev k4 n h1 (K58 ev R4 h5))
theorem a44 {S S' : Finset W} (Z9 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, A9 ev k4 S n r → A9 ev k4 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, R4, S0, h5⟩ := h
    exact ⟨p, q, a44 Z9 n h1, h2, Z9 _ _ R4, S0, Z9 _ _ h5⟩
theorem t4 {S : Finset W} {a z : W} {k : Bool} (H5 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (U2 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [H5] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (h8.1 hw).1 hp
theorem B1 {S : Finset W} {a z : W} {k : Bool} (H5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, A9 ev k4 S n r → ev a r = false → A9 ev k4 (insert z (U2 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, U8 => by
    obtain ⟨p, q, h1, h2, R4, S0, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at U8; exact absurd U8 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [R4 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, B1 H5 ha n h1 hp, h2, t4 ev H5 R4 (hp.trans hq.symm),
      S0, t4 ev H5 h5 (hq.trans U8.symm)⟩
theorem R26 {S : Finset W} {a z : W} {k : Bool} (H5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, A9 ev k4 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, A9 ev k4 (insert z (U2 k a S)) i s) ∧ A9 ev k4 (insert z (U2 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, U8 => by
    obtain ⟨p, q, h1, h2, R4, S0, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, B1 ev k4 H5 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := R4 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := R26 H5 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, t4 ev H5 R4 (e.trans eq.symm), S0,
        t4 ev H5 h5 (eq.trans U8.symm)⟩⟩
theorem R38 {c u v L8 Z5 : Bool} (h1 : u = true → L8 = true) (h2 : v = true → Z5 = true)
  (h : N7 c u v = true) : N7 c L8 Z5 = true := by
 cases c <;> cases u <;> cases v <;> cases L8 <;> cases Z5 <;> simp_all [N7]
theorem t87 (ok : W → Prop) (O7 : W) (W3 : ∀ x, ev O7 x = k4 x) {S : Finset W} {b t : Nat}
  (h : Y4 ev ok O7 S b t) : ∀ r, ¬ A9 ev k4 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ A9 ev k4 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := O5 ev k4 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, R4, S0, -⟩ := h1
  have := R4 O7 (Finset.mem_singleton_self _) (by rw [W3]; exact h2)
  rw [W3, S0] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs F7 r hd
  obtain ⟨a, z, k, ha, -, -, H5, rfl⟩ := hs
  cases e : ev a r
  ·exact F7 r (O5 ev k4 _ _ (by rw [Nat.pow_succ]; omega) (B1 ev k4 H5 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := R26 ev k4 H5 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact F7 s (O5 ev k4 _ _ hi hs)
   ·exact F7 r (O5 ev k4 _ _ (by omega) hj)
 ·intro S S' _ t hs F7 r hd
  obtain ⟨a, d, g, c, x5, O1, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine F7 r (a44 ev k4 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact R38 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (h8.1 (h8.1 hw).1).1 hp
end s44
abbrev z0 := Nat × Nat × Nat × Nat × Nat
theorem I3 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem d7 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem r6 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem f3 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem G23 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def s6 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def v8 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def G3 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => s6 (G3 s k X) (s * 2 ^ k)
def M3 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => v8 (M3 s k X) (s * 2 ^ k)
def o3 (X : Nat) : Nat := s6 (s6 (s6 (s6 (s6 (s6 X 1) 2) 4) 8) 16) 32
def T0 (X : Nat) : Nat := s6 (s6 (s6 (s6 (s6 (s6 X 64) 128) 256) 512) 1024) 2048
def t9 (X : Nat) : Nat := v8 (v8 (v8 (v8 (v8 (v8 X 1) 2) 4) 8) 16) 32
def W58 (X : Nat) : Nat := v8 (v8 (v8 (v8 (v8 (v8 X 64) 128) 256) 512) 1024) 2048
theorem u97 (s X : Nat) (k : Nat) : ∀ i, (G3 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [G3, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k T2 =>
    intro i
    simp only [G3, s6, I3, f3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, T2]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨O9, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases W8 : j < 2 ^ k
      · exact Or.inl ⟨j, W8, h1, h2⟩
      · obtain ⟨F4, rfl⟩ : ∃ F4, j = F4 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, F4, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * F4 = i - (s * F4 + s * 2 ^ k) by omega]; exact h2
theorem I23 (s X : Nat) (k : Nat) : ∀ i, (M3 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [M3, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k T2 =>
    intro i
    simp only [M3, v8, I3, G23, Bool.or_eq_true, T2]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases W8 : j < 2 ^ k
      · exact Or.inl ⟨j, W8, h⟩
      · obtain ⟨F4, rfl⟩ : ∃ F4, j = F4 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨F4, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * F4 + s * 2 ^ k) = s * 2 ^ k + i + s * F4 by omega] at h; exact h
theorem M12 (X i : Nat) : (o3 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := u97 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem F99 (X i : Nat) : (T0 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := u97 64 X 6 i
theorem g4 (X i : Nat) : (t9 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := I23 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem t71 (X i : Nat) : (W58 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 I23 64 X 6 i
def r8 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (r8 w (x + 1) n)
def f2 (w : Nat) : Nat := r8 w 0 64
theorem k60 (w : Nat) : ∀ (n x i : Nat), (r8 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [r8] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [r8, I3, Bool.or_eq_true, k60 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, R4, S0⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, R4, S0⟩
    · rintro ⟨y, h1, h2, R4, S0⟩
      by_cases e : y = x
      · subst e
        left
        rw [S0]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact R4.symm
      · exact Or.inr ⟨y, by omega, by omega, R4, S0⟩
theorem n6 (w i : Nat) : (f2 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [f2, k60]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, S0⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, R4⟩
  exact ⟨i / 64, by omega, by omega, by omega, R4⟩
def L39 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem Y87 (n i : Nat) : (L39 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def W5 : Nat := L39 4096
theorem l1 (i : Nat) : W5.testBit i = decide (i < 4096) := Y87 4096 i
def o7 : Nat := W5 / S8
theorem Y45 : o7 = f2 S8 := by decide +kernel
theorem q7 (i : Nat) : o7.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [Y45, n6, n0]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : z0) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def J2 (w r c s : Nat) : z0 := (w, r, c, s, Nat.xor r c)
def f4 (w s : Nat) : z0 := J2 w (o3 s) (T0 w) s
def mkD (w : Nat) : z0 := f4 w (f2 w)
theorem d1 {w r c s : Nat}
  (U8 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (J2 w r c s) := by
 intro i
 refine ⟨U8 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [r6, U8, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem p18 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem S3 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply d1
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [M12]
  simp only [n6, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, g35, ⟨h1, h2⟩, R4⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at R4
   exact ⟨by omega, R4⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [F99]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, g35, h⟩
   have Z9 : i - 64 * j < 64 := by
    by_contra hc
    rw [p18 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact n6 w
def z7 (a : z0) : z0 := J2 (Nat.xor a.1 S8) (Nat.xor a.2.1 W5) (Nat.xor a.2.2.1 W5) (Nat.xor a.2.2.2.1 o7)
def B7 (c : Bool) (a d : z0) : z0 :=
 cond c (J2 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (J2 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem F29 {a : z0} (h : Good a) : Good (z7 a) := by
 apply d1
 ·intro i
  simp only [r6, (h i).1, l1, n0]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [r6, (h i).2.1, l1, n0]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [r6, (h i).2.2.1, q7, n0]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem P41 (c : Bool) {a d : z0} (ha : Good a) (hd : Good d) : Good (B7 c a d) := by
 cases c
 ·apply d1
  ·intro i; simp only [d7, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [d7, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [d7, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply d1
  ·intro i; simp only [I3, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [I3, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [I3, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem x8 {e : z0} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem w9 {e : z0} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [d7, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem t19 {e : z0} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [d7, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List z0 → Nat → Nat → Nat × Nat
 | [], T3, i7 => (T3, i7)
 | e :: l, T3, i7 => acc l (Nat.lor T3 e.2.2.2.2) (Nat.lor i7 (Nat.land T3 e.2.2.2.2))
theorem h50 (i : Nat) : ∀ (l : List z0) (T3 i7 : Nat), i7.testBit i = true → (acc l T3 i7).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => h50 i l _ _ (by rw [I3, h]; rfl)
theorem m2 (i : Nat) : ∀ (l : List z0) (T3 i7 : Nat) (u : z0), T3.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l T3 i7).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, T3, i7, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h50 i l _ _ (by rw [I3, d7, h1, h2]; simp)
    · exact m2 i l _ _ u (by rw [I3, h1]; rfl) hu h2
theorem Q2 (i : Nat) : ∀ (l : List z0) (T3 i7 : Nat) (u v : z0), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l T3 i7).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, T3, i7, u, v, hu, hv, R5, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl R5
      · exact m2 i l _ _ v (by rw [I3, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact m2 i l _ _ u (by rw [I3, h2, Bool.or_true]) hu' h1
      · exact Q2 i l _ _ u v hu' hv' R5 h1 h2
def nl : List z0 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def R1 : List z0 → Nat → Nat
 | [], a => a
 | e :: l, a => R1 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem g60 (i : Nat) : ∀ (l : List z0) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => g60 i l _ (by rw [I3, h]; rfl)
theorem x6 (i : Nat) : ∀ (l : List z0) (a : Nat) (u : z0), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact g60 i l _ (by rw [I3, h, Bool.or_true])
    · exact x6 i l _ u hu h
theorem z65 (i : Nat) : ∀ (l : List z0) (a : Nat), a.testBit i = true → (R1 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => z65 i l _ (by rw [I3, h]; rfl)
theorem b77 (i : Nat) : ∀ (l : List z0) (a : Nat) (u : z0), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (R1 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact z65 i l _ (by rw [I3, h, Bool.or_true])
    · exact b77 i l _ u hu h
theorem I99 (i : Nat) (l : List z0) (h : (nl l 0).testBit i = false) (u : z0) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [x6 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem r73 (i : Nat) (l : List z0) (h : (R1 l 0).testBit i = false) (u : z0) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [b77 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem m4 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [d7] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def x21 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def x3 (sh a : Nat) : Bool := x21 sh (Nat.land sh a)
theorem s0 {sh a : Nat} (h : x3 sh a = true) : ∃ p y2, sh.testBit p = true ∧ sh.testBit y2 = true ∧
  a.testBit p = true ∧ a.testBit y2 = false := by
 simp only [x3, x21, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨y2, Y5⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [d7] at hp Y5
 refine ⟨p, y2, ?_⟩
 revert hp Y5
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit y2 <;> cases a.testBit y2 <;> simp
def V7 (u i7 : Nat) : Nat := Nat.land (t9 (Nat.xor u (Nat.land u i7))) o7
def y9 (TD e : z0) (i7 : Nat) : Nat := V7 (Nat.land TD.2.2.2.2 e.2.2.2.2) i7
def b9 (sh a b : Nat) : Bool := x3 sh a || x3 sh b
def pr (p y2 : z0 × Nat) : Bool := b9 (Nat.land p.2 y2.2) p.1.2.2.2.1 y2.1.2.2.2.1
def H6 (TD : z0) (p : z0 × Nat) : Bool :=
 x3 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || x3 (Nat.land p.2 (Nat.xor TD.2.2.2.1 o7)) p.1.2.2.2.1
def J0 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: J0 l (Nat.shiftRight m 1)) (J0 l (Nat.shiftRight m 1))
theorem k8 {α : Type} : ∀ (l : List α) (m : Nat), (J0 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [J0]
    cases Nat.beq (Nat.land m 1) 1
    · exact (k8 l _).cons w
    · exact (k8 l _).cons_cons w
def U1 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && U1 f l
theorem S9 {α : Type} (f : α → α → Bool) : ∀ (L : List α), U1 f L = true → ∀ p ∈ L, ∀ y2 ∈ L, p ≠ y2 →
    f p y2 = true ∨ f y2 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, y2, Y5, P6 => by
    simp only [U1, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 Y5 with e2 | hp2
    · exact (P6 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 y2 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact S9 f l h2 p hp1 y2 hp2 P6
def h32 (TD : z0) (L : List z0) (b : Nat) (β : Bool) (C : List (z0 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + X8 β) && U1 pr C && (!β || C.all (H6 TD))
def E3 (TD : z0) (L : List z0) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 h32 TD L b β ((J0 L m).map (fun e => (e, y9 TD e (acc L 0 0).2)))
def B2 (TD : z0) (T3 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 T3) TD.2.2.2.2)
def O0 (l0 i73 : Nat) : Bool := !(Nat.beq (Nat.land l0 i73) l0)
def V1 (TD : z0) (L : List z0) (t : Nat) : Bool :=
 Nat.beq t 0 && O0 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def j50 (GE X : Nat) : Nat := Nat.land (t9 (Nat.land GE (T0 X))) o7
def D7 (LE Y : Nat) : Nat := Nat.land (W58 (Nat.land LE (o3 Y))) S8
def Q1 (LE GE j2 NT E : Nat) : Nat := D7 LE (Nat.land (j50 GE (Nat.land E j2)) NT)
def C6 (LE GE j2 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => C6 LE GE j2 NT n (Q1 LE GE j2 NT E)
def K55 (LE GE j2 NT t : Nat) : Bool := !(Nat.beq (C6 LE GE j2 NT (2 ^ t) S8) 0)
def S6 (TD : z0) (L : List z0) (t : Nat) : Bool :=
 K55 (Nat.xor W5 (nl L 0)) (Nat.xor W5 (R1 L 0)) TD.1 (Nat.xor TD.2.2.2.1 o7) t
def Z3 (L : List z0) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section U11
variable {T : Nat} {TD : z0} {L : List z0}
theorem t8 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem K9 (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e) {e : z0} (he : e ∈ L) {p : Nat}
  (h : (y9 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, L6 b4 (A8 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold y9 V7 at h
 simp only [d7, q7, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, k7⟩ := (g4 _ _).1 h1
 simp only [r6, d7] at k7
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert k7
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨W1, W4, x1⟩ := hu
 rw [x8 t5, e1, e2, d9] at W1
 have K3 := (x8 (hL e he) _).1 W4
 rw [e1, e2] at K3
 refine ⟨⟨j, hj⟩, W1.2, K3.2, fun v hv V9 => ?_⟩
 obtain ⟨e', z4, rfl⟩ := t8 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra P6
 have R4 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [x8 (hL e' z4), e1, e2]; exact ⟨W1.1, P6⟩
 have y8 : e' ≠ e := fun O9 => V9 (by rw [O9])
 rw [Q2 (p + j) L 0 0 e' e z4 he y8 R4 W4] at x1
 exact Bool.noConfusion x1
theorem i5 (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : z0} (he : e ∈ L) (z4 : e' ∈ L)
    (P6 : e.1 ≠ e'.1) (h : pr (e, y9 TD e (acc L 0 0).2) (e', y9 TD e' (acc L 0 0).2) = true) :
    P3 b4 (A8 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : z0, Good f → x3 (Nat.land (y9 TD e (acc L 0 0).2) (y9 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, L6 b4 (A8 T) (L.map Prod.fst).toFinset e.1 x ∧
        L6 b4 (A8 T) (L.map Prod.fst).toFinset e'.1 x ∧
        L6 b4 (A8 T) (L.map Prod.fst).toFinset e.1 y ∧
        L6 b4 (A8 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, y2, h1, h2, R4, S0⟩ := s0 hv
    rw [d7, Bool.and_eq_true] at h1 h2
    obtain ⟨X9, q5, U9⟩ := K9 d9 t5 hL he h1.1
    obtain ⟨-, -, N9⟩ := K9 d9 t5 hL z4 h1.2
    obtain ⟨T3, i7, K5⟩ := K9 d9 t5 hL he h2.1
    obtain ⟨-, -, F6⟩ := K9 d9 t5 hL z4 h2.2
    have I2 : p / 64 < 64 := by omega
    have d4 : y2 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at R4
    rw [(hf y2).2.2.1] at S0
    simp only [X9, q5, T3, i7, decide_true, Bool.true_and] at R4 S0
    refine ⟨⟨p / 64, I2⟩, ⟨y2 / 64, d4⟩, U9 I2, N9 I2, K5 d4, F6 d4, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (y2 / 64)
    rw [R4, S0]; exact Bool.noConfusion
  unfold pr b9 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, m0, y3, hd⟩ := key e (hL e he) h
    exact ⟨P6, x, y, s1, s2, m0, y3, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, m0, y3, hd⟩ := key e' (hL e' z4) h
    exact ⟨P6, x, y, s1, s2, m0, y3, Or.inr hd⟩
theorem J83 (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e) {e : z0} (he : e ∈ L)
  (h : H6 TD (e, y9 TD e (acc L 0 0).2) = true) : j0 b4 (A8 T) (L.map Prod.fst).toFinset e.1 := by
 unfold H6 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, y2, h1, h2, R4, S0⟩ := s0 h
  rw [d7, Bool.and_eq_true] at h1 h2
  obtain ⟨X9, q5, U9⟩ := K9 d9 t5 hL he h1.1
  obtain ⟨T3, i7, K5⟩ := K9 d9 t5 hL he h2.1
  have I2 : p / 64 < 64 := by omega
  have d4 : y2 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(t5 p).2.2.1] at t1
  rw [(t5 y2).2.2.1] at t2
  rw [(hL e he p).2.2.1] at R4
  rw [(hL e he y2).2.2.1] at S0
  simp only [X9, q5, T3, i7, decide_true, Bool.true_and, d9] at R4 S0 t1 t2
  refine ⟨⟨p / 64, I2⟩, ⟨y2 / 64, d4⟩, U9 I2, K5 d4, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (y2 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (y2 / 64)
   rw [R4, S0]; exact Bool.noConfusion
 ·obtain ⟨p, y2, h1, h2, R4, S0⟩ := s0 h
  rw [d7, Bool.and_eq_true] at h1 h2
  obtain ⟨X9, q5, U9⟩ := K9 d9 t5 hL he h1.1
  obtain ⟨T3, i7, K5⟩ := K9 d9 t5 hL he h2.1
  have I2 : p / 64 < 64 := by omega
  have d4 : y2 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [r6, (t5 p).2.2.1, q7] at t1
  rw [r6, (t5 y2).2.2.1, q7] at t2
  rw [(hL e he p).2.2.1] at R4
  rw [(hL e he y2).2.2.1] at S0
  simp only [X9, q5, T3, i7, decide_true, Bool.true_and, d9, Bool.xor_true, Bool.not_eq_true'] at R4 S0 t1 t2
  refine ⟨⟨p / 64, I2⟩, ⟨y2 / 64, d4⟩, U9 I2, K5 d4, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (y2 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (y2 / 64)
   rw [R4, S0]; exact Bool.noConfusion
theorem v5 (ok : Nat → Prop) (t : Nat) (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e)
  (P7 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : E3 TD L b β m = true) :
  ¬ Y4 b4 ok T (L.map Prod.fst).toFinset b t := by
 intro U8
 have d6 := S4 b4 (A8 T) ok T (fun _ => rfl) U8
 unfold E3 h32 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨N6, e6⟩, a6⟩ := h
 have g3 := k8 L m
 have O4 : ((J0 L m).map Prod.fst).Nodup := P7.sublist (g3.map Prod.fst)
 have b8 : ∀ i ∈ ((J0 L m).map Prod.fst).toFinset, ∃ e ∈ J0 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have z3 : i4 b4 (A8 T) (L.map Prod.fst).toFinset ((J0 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := b8 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (g3.subset he))
  ·intro i hi j hj hij
   obtain ⟨u5, U3, rfl⟩ := b8 i hi
   obtain ⟨n5, H9, rfl⟩ := b8 j hj
   have P6 : (u5, y9 TD u5 (acc L 0 0).2) ≠ (n5, y9 TD n5 (acc L 0 0).2) :=
    fun O9 => hij (by rw [(Prod.mk.inj O9).1])
   rcases S9 pr _ e6 _ (List.mem_map_of_mem (f := fun e => (e, y9 TD e (acc L 0 0).2)) U3)
    _ (List.mem_map_of_mem (f := fun e => (e, y9 TD e (acc L 0 0).2)) H9) P6 with h1 | h1
   ·exact i5 d9 t5 hL (g3.subset U3) (g3.subset H9) hij h1
   ·exact J99 b4 (A8 T) (i5 d9 t5 hL (g3.subset H9) (g3.subset U3) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨u5, U3, rfl⟩ := b8 i hi
   rw [hb] at a6
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at a6
   exact J83 d9 t5 hL (g3.subset U3)
    (a6 _ (List.mem_map_of_mem (f := fun e => (e, y9 TD e (acc L 0 0).2)) U3))
 have h1 := d6.2 _ β z3
 rw [List.toFinset_card_of_nodup P7, List.toFinset_card_of_nodup O4, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((J0 L m).map (fun e => (e, y9 TD e (acc L 0 0).2))).length + X8 β := by
  rw [← Nat.blt_eq]; exact N6
 rw [List.length_map] at h2
 omega
theorem l3 (ok : Nat → Prop) (b t : Nat) (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : V1 TD L t = true) : ¬ Y4 b4 ok T (L.map Prod.fst).toFinset b t := by
 intro U8
 unfold V1 O0 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨j5, h⟩ := h
 have p84 : t = 0 := Nat.eq_of_beq_eq_true j5
 subst p84
 have hm := o39 b4 (A8 T) ok T (fun _ => rfl) U8
 obtain ⟨i, h1, h2⟩ := m4 h
 obtain ⟨P4, G4, V72⟩ := (w9 t5 i).1 h1
 rw [d9] at G4 V72
 obtain ⟨w, hw, G0, g77⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ G4 V72
 obtain ⟨e, he, rfl⟩ := t8 hw
 have R4 := (w9 (hL e he) i).2 ⟨P4, G0, g77⟩
 rw [x6 i L 0 e he R4] at h2
 exact Bool.noConfusion h2
theorem d18 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (l9 : x < 64) (w0 : y < 64) (h : (Nat.xor W5 (nl L 0)).testBit i = true) :
  Le b4 (L.map Prod.fst).toFinset ⟨x, l9⟩ ⟨y, w0⟩ := by
 subst hx hy
 rw [r6, l1] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := t8 hw
 have O9 := I99 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(w9 (hL e he) i).2 ⟨hi, h1, e2⟩] at O9; exact absurd O9 Bool.noConfusion
 ·rfl
theorem j63 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (l9 : x < 64) (w0 : y < 64) (h : (Nat.xor W5 (R1 L 0)).testBit i = true) :
  Le b4 (L.map Prod.fst).toFinset ⟨y, w0⟩ ⟨x, l9⟩ := by
 subst hx hy
 rw [r6, l1] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := t8 hw
 have O9 := r73 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(t19 (hL e he) i).2 ⟨hi, h1, e2⟩] at O9; exact absurd O9 Bool.noConfusion
 ·rfl
def Inv (L : List z0) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (U8 : r < 64), E.testBit r = true → A9 b4 (A8 T) (L.map Prod.fst).toFinset j ⟨r, U8⟩
theorem O29 (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (m85 : Inv L T E j) :
  Inv L T (Q1 (Nat.xor W5 (nl L 0)) (Nat.xor W5 (R1 L 0)) TD.1 (Nat.xor TD.2.2.2.1 o7) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r U8 h => ?_⟩
 ·unfold Q1 D7
  rw [d7, n0]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold Q1 D7 at h
 rw [d7, Bool.and_eq_true] at h
 obtain ⟨X3, Z1, N10⟩ := (t71 _ _).1 h.1
 rw [d7, Bool.and_eq_true] at N10
 obtain ⟨R33, c61⟩ := N10
 have a10 : r + 64 * X3 < 4096 := by omega
 have i57 := d18 hL a10 (show (r + 64 * X3) / 64 = X3 by omega) (show (r + 64 * X3) % 64 = r by omega) Z1 U8 R33
 obtain ⟨F4, E50, J73, T35⟩ := (M12 _ _).1 c61
 rw [d7, Bool.and_eq_true] at T35
 obtain ⟨I0, s32⟩ := T35
 rw [r6, (t5 _).2.2.1, q7] at s32
 have Q63 : decide (r + 64 * X3 - F4 < 4096) = true ∧ decide ((r + 64 * X3 - F4) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * X3 - F4) / 64) = false := by
  revert s32
  cases decide (r + 64 * X3 - F4 < 4096) <;> cases decide ((r + 64 * X3 - F4) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * X3 - F4) / 64) <;> simp
 obtain ⟨o73, J24, w4⟩ := Q63
 have Q46 := of_decide_eq_true o73
 have Q15 := of_decide_eq_true J24
 have u5 : r + 64 * X3 - F4 = 64 * X3 := by omega
 rw [u5] at I0 w4
 rw [show 64 * X3 / 64 = X3 by omega, d9] at w4
 unfold j50 at I0
 rw [d7, Bool.and_eq_true] at I0
 obtain ⟨H79, -⟩ := I0
 obtain ⟨p, hp, hP⟩ := (g4 _ _).1 H79
 rw [d7, Bool.and_eq_true] at hP
 obtain ⟨A10, k7⟩ := hP
 have f17 : 64 * X3 + p < 4096 := by omega
 have L68 := j63 hL f17 (show (64 * X3 + p) / 64 = X3 by omega) (show (64 * X3 + p) % 64 = p by omega) Z1 hp A10
 obtain ⟨k, hk, g70, v38⟩ := (F99 _ _).1 k7
 rw [d7, Bool.and_eq_true] at v38
 obtain ⟨A3, b1⟩ := v38
 have N6 : 64 * X3 + p - 64 * k < 64 := by
  by_contra hc
  rw [m85.1 _ (by omega)] at A3
  exact Bool.noConfusion A3
 rw [show 64 * X3 + p - 64 * k = p by omega] at A3 b1
 rw [d9] at b1
 exact ⟨⟨p, hp⟩, ⟨X3, Z1⟩, m85.2 p hp A3, b1, L68, w4, i57⟩
theorem D40 (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (C6 (Nat.xor W5 (nl L 0)) (Nat.xor W5 (R1 L 0)) TD.1 (Nat.xor TD.2.2.2.1 o7) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := D40 d9 t5 hL n (O29 d9 t5 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem i35 (ok : Nat → Prop) (b t : Nat) (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : S6 TD L t = true) : ¬ Y4 b4 ok T (L.map Prod.fst).toFinset b t := by
 intro P5
 have hI : Inv L T S8 0 := ⟨fun i hi => by rw [n0]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have V5 := D40 d9 t5 hL (2 ^ t) hI
 rw [Nat.zero_add] at V5
 unfold S6 K55 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, D4⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have U8 : r < 64 := by
  by_contra hc
  rw [V5.1 r (by omega)] at D4
  exact Bool.noConfusion D4
 exact t87 b4 (A8 T) ok T (fun _ => rfl) P5 ⟨r, U8⟩ (V5.2 r U8 D4)
theorem f8 (ok : Nat → Prop) (b t : Nat) (P7 : (L.map Prod.fst).Nodup)
    (h : Z3 L b = true) : ¬ Y4 b4 ok T (L.map Prod.fst).toFinset b t := by
  intro U8
  have d6 := S4 b4 (A8 T) ok T (fun _ => rfl) U8
  have z3 : i4 b4 (A8 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := d6.2 ∅ true z3
  rw [List.toFinset_card_of_nodup P7, List.length_map, Finset.card_empty] at h1
  unfold Z3 at h
  rw [Nat.blt_eq] at h
  simp only [X8] at h1
  omega
end U11
end T4
namespace f9
def Y1 : Nat := 2 ^ 64 - 1
theorem r4 (p : Nat) : Y1.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem M1 : Y1 < 2 ^ 64 := by unfold Y1; omega
theorem g83 (a : Nat) (ha : a < 2 ^ 64) : Y1 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow M1 ha
theorem o8 (y : Nat) (hy : y < 2 ^ 64) : y &&& Y1 = y := by
 unfold Y1; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem D65 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, D65 l n]
theorem l94 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := l94 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def R9 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def s7 : List Nat := (List.range 6).map R9
theorem X31 : ∀ i < 6, R9 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem d45 (i : Nat) (hi : i < 6) : R9 i < 2 ^ 64 := by
 rw [X31 i hi]
 have := l94 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem i70 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (R9 i).testBit p = p.testBit i := by
 rw [X31 i hi, D65, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem A5 : ∀ v ∈ s7, v < 2 ^ 64 := by
 intro v hv
 simp only [s7, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact d45 i hi
open PEqualNP.CircuitLowerBounds in
def r3 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) Y1
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => Y1 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def L7 (w : List Nat) (g : Gate) : List Nat := w ++ [r3 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def t6 (t3 : List Gate) : List Nat := t3.foldl L7 s7
open PEqualNP.CircuitLowerBounds in
def v7 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def x4 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem M79 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem r98 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) Y1).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [r4, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, r98 p hp xs]; simp
theorem R67 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, R67 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem I61 (op : GateOp) (j9 : v7 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (r3 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases j9 with rfl | rfl | rfl
 ·exact r98 p hp xs
 ·exact R67 p xs
 ·show (Y1 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, r4, decide_eq_true hp]
  cases xs <;> simp
theorem K57 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) Y1 < 2 ^ 64
 | [] => M1
 | x :: xs => Nat.and_lt_two_pow x (K57 xs)
theorem K68 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (K68 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem k5 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : r3 op xs < 2 ^ 64 := by
  cases op with
  | and => exact K57 xs
  | or => exact K68 xs h
  | not =>
    apply g83
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem E0 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem G8 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem d0 (p : Nat) (hp : p < 64) : ∀ (t3 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ t3, v7 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (t3.foldl L7 w).map (fun v => v.testBit p) =
      t3.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ t3.foldl L7 w, v < 2 ^ 64
  | [], w, w', _, h, Z9 => ⟨h, Z9⟩
  | g :: t3, w, w', j9, h, Z9 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply d0 p hp t3
      · exact fun g' hg' => j9 g' (by simp [hg'])
      · rw [L7, List.map_append, h, List.map_cons, List.map_nil,
          I61 g.op (j9 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, E0, h]
      · intro v hv
        rw [L7, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact Z9 v hv
        · apply k5
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact G8 w Z9 i
theorem E88 (p : Nat) (hp : p < 64) : s7.map (fun v => v.testBit p) = x4 p := by
 simp only [s7, List.map_map, x4]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ R9) i = p.testBit i := by
  intro i hi; exact i70 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem d8 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem N91 (T s : Nat) (d9 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (t3 : List Gate) (o : Nat), (∀ g ∈ t3, v7 g.op ∧ g.inputs.length ≤ 2) ∧ t3.length ≤ s ∧
      (t6 t3).getD o 0 = T ∧ ∀ v ∈ t6 t3, v < 2 ^ 64 := by
  obtain ⟨C, D9, W7, B0⟩ := h
  have j9 : ∀ g ∈ C.gates, v7 g.op := by
    intro g hg
    have := (D9 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have N6 := (d0 0 (by decide) C.gates s7 _ j9 rfl A5).2
  refine ⟨C.gates, C.output, fun g hg => ⟨j9 g hg, (D9 g hg).2⟩, W7, ?_, N6⟩
  apply d8 _ _ (G8 _ N6 _) d9
  intro p hp
  have hw := (d0 p hp C.gates s7 (x4 p) j9 (E88 p hp) A5).1
  have he : C.eval (x4 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    B0 (fun i : Fin 6 => p.testBit i)
  rw [M79 p hp] at he
  rw [← he, E0]
  show _ = (C.wires (x4 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev w3 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def d5 (g : w3) : Nat := r3 g.1 g.2
def k3 (L : List w3) : List Nat := L.map d5
def n9 : List Nat → List w3 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = Y1) ∧ n9 (A ++ [d5 g]) L
open PEqualNP.CircuitLowerBounds in
def u4 : List Nat → List Gate → List w3
 | _, [] => []
 | w, g :: t3 => (g.op, g.inputs.map fun i => w.getD i 0) :: u4 (L7 w g) t3
open PEqualNP.CircuitLowerBounds in
theorem X2 : ∀ (t3 : List Gate) (w : List Nat),
    n9 w (u4 w t3) ∧ w ++ k3 (u4 w t3) = t3.foldl L7 w ∧ (u4 w t3).length = t3.length ∧
    ∀ g ∈ u4 w t3, ∃ p8 ∈ t3, g.1 = p8.op ∧ g.2.length = p8.inputs.length
  | [], w => ⟨trivial, by simp [k3, u4], rfl, by simp [u4]⟩
  | g :: t3, w => by
      obtain ⟨h1, h2, R4, S0⟩ := X2 t3 (L7 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [u4, R4], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, u4, k3, List.map_cons, L7]
        simp [k3, d5]
      · intro g' hg'
        simp only [u4, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨p8, g8, e1, e2⟩ := S0 g' hg'
          exact ⟨p8, by simp [g8], e1, e2⟩
theorem g71 (T : Nat) (i2 : T ≠ 0)
    (t3 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ t3, v7 g.op ∧ g.inputs.length ≤ 2) (I4 : (t6 t3).getD o 0 = T) :
    ∃ L : List w3, n9 s7 L ∧ L.length = t3.length ∧ (∀ g ∈ L, v7 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ s7 ++ k3 L := by
  obtain ⟨h1, h2, R4, S0⟩ := X2 t3 s7
  refine ⟨u4 s7 t3, h1, R4, ?_, ?_⟩
  · intro g hg'
    obtain ⟨p8, g8, e1, e2⟩ := S0 g hg'
    rw [e1, e2]; exact hg p8 g8
  · rw [h2]
    rw [t6, List.getD_eq_getElem?_getD] at I4
    cases h : (t3.foldl L7 s7)[o]? with
    | none => rw [h] at I4; exact absurd I4.symm i2
    | some v => rw [h] at I4; subst I4; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def B8 : List Nat → List w3 → Prop
  | _, [] => True
  | A, g :: L => d5 g ∉ A ∧ (d5 g ≠ 0 ∧ d5 g ≠ Y1) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ Y1 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, d5 g ∈ g'.2) ∧ B8 (A ++ [d5 g]) L
def L4 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = Y1
open PEqualNP.CircuitLowerBounds in
def P9 : w3 → w3
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def V3 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == Y1
def y0 (T u : Nat) (R : List w3) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def N5 (T : Nat) : List Nat → List w3 → List w3
  | _, [] => []
  | C, g :: L =>
    if V3 C (d5 g) then N5 T C L
    else if y0 T (d5 g) (N5 T (C ++ [d5 g]) L) then P9 g :: N5 T (C ++ [d5 g]) L
    else N5 T (C ++ [d5 g]) L
theorem l7 (T : Nat) (C : List Nat) (g : w3) (L : List w3) : N5 T C (g :: L) =
  if V3 C (d5 g) then N5 T C L
  else if y0 T (d5 g) (N5 T (C ++ [d5 g]) L) then P9 g :: N5 T (C ++ [d5 g]) L
  else N5 T (C ++ [d5 g]) L := rfl
theorem M5 (C : List Nat) (u : Nat) : V3 C u = true ↔ L4 C u := by
 simp [V3, L4, or_assoc]
theorem n7 (T u : Nat) (R : List w3) : y0 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [y0, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem Q4 (g : w3) : d5 (P9 g) = d5 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem M8 (T : Nat) : ∀ (L : List w3) (C : List Nat), (N5 T C L).length ≤ L.length
  | [], _ => by simp [N5]
  | g :: L, C => by
      rw [l7]
      have h1 := M8 T L C
      have h2 := M8 T L (C ++ [d5 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem T7 (T : Nat) : ∀ (L : List w3) (C : List Nat), N5 T C L ≠ [] →
    (k3 (N5 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [l7] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact T7 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [n7] at hk
          cases P5 : N5 T (C ++ [d5 g]) L with
          | nil =>
            rw [P5] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [k3, Q4, hu]
            · simp at hg'
          | cons C28 R =>
            have := T7 T L (C ++ [d5 g]) (by rw [P5]; simp)
            rw [P5] at this
            simpa [k3, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact T7 T L _ h
theorem k46 {C : List Nat} {x : Nat} (u : Nat) (h : L4 C x) : L4 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem M9 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : L4 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact M1
theorem u6 (T : Nat) (z2 : T ≠ 0) (Q6 : T ≠ Y1) : ∀ (L : List w3) (C D : List Nat), n9 D L →
    (∀ x ∈ D, L4 C x) → T ∈ D ++ k3 L → N5 T C L = [] → T ∈ C
  | [], C, D, _, hD, d9, _ => by
      simp [k3] at d9
      rcases hD T d9 with h | h | h
      · exact h
      · exact absurd h z2
      · exact absurd h Q6
  | g :: L, C, D, ⟨_, hw⟩, hD, d9, h => by
      have W67 : T ∈ (D ++ [d5 g]) ++ k3 L := by simpa [k3] using d9
      rw [l7] at h
      split at h
      · rename_i hd
        rw [M5] at hd
        apply u6 T z2 Q6 L C _ hw _ W67 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := u6 T z2 Q6 L (C ++ [d5 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact k46 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) W67 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((n7 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem m9 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem d41 (y : Nat) (hy : y < 2 ^ 64) : Y1 &&& y = y := by
 rw [Nat.and_comm]; exact o8 y hy
theorem L85 (y : Nat) (hy : y < 2 ^ 64) : Y1 ||| y = Y1 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, r4]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, m9 y hy p h]
theorem M86 (y : Nat) (hy : y < 2 ^ 64) : (Y1 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, r4, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, m9 y hy p h]
theorem e96 (y : Nat) (hy : y < 2 ^ 64) : (Y1 ^^^ y) ||| y = Y1 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, r4]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, m9 y hy p h]
theorem s90 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : L4 C x) (hy : L4 C y)
  (hu : ¬ L4 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ Y1 ^^^ y := by
 have H4 := M9 hC hx
 have L3 := M9 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [d41 y L3]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [o8 x H4]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (M86 y L3)))
theorem t94 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : L4 C x) (hy : L4 C y)
  (hu : ¬ L4 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ Y1 ^^^ y := by
 have H4 := M9 hC hx
 have L3 := M9 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (L85 y L3))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact L85 x H4))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (e96 y L3)))
theorem w53 {C : List Nat} (x : Nat) (hx : L4 C x) (hu : ¬ L4 C (Y1 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero Y1))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self Y1))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : w3) (j9 : v7 g.1) (Z9 : g.2.length ≤ 2)
    (o1 : ∀ x ∈ g.2, L4 C x) (hu : ¬ L4 C (d5 g)) :
    (∃ x y, ((P9 g).1 = GateOp.and ∨ (P9 g).1 = GateOp.or) ∧ (P9 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ Y1 ^^^ y) ∨ (∃ x, (P9 g).1 = GateOp.not ∧ (P9 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at j9 Z9 o1
  rcases j9 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show L4 C (x &&& Y1)
      rw [o8 x (M9 hC (o1 x (by simp)))]; exact o1 x (by simp)
    · left
      have e : d5 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& Y1) = x &&& y
        rw [o8 y (M9 hC (o1 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, s90 hC x y (o1 x (by simp)) (o1 y (by simp)) hu⟩
    · simp at Z9
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show L4 C (x ||| 0)
      rw [Nat.or_zero]; exact o1 x (by simp)
    · left
      have e : d5 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, t94 hC x y (o1 x (by simp)) (o1 y (by simp)) hu⟩
    · simp at Z9
  · right
    refine ⟨l.headD 0, rfl, rfl, w53 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact o1 x (by simp)
theorem G6 (T : Nat) : ∀ (L : List w3) (C D B : List Nat), n9 D L → (∀ x ∈ D, L4 C x) →
    (∀ g ∈ L, v7 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ N5 T C L, x ∈ g.2) → x ∈ B) → B8 B (N5 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨G0, hw⟩, hD, hg, hC, K6, d6 => by
      have o1 : ∀ x ∈ g.2, L4 C x := by
        intro x hx
        rcases G0 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have w5 : ∀ g' ∈ L, v7 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [l7] at d6 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at d6
        rw [M5] at hd
        apply G6 T L C _ B hw _ w5 hC K6 d6
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at d6
        have y5 : ¬ L4 C (d5 g) := fun h => hd ((M5 _ _).mpr h)
        have y32 : ∀ x ∈ D ++ [d5 g], L4 (C ++ [d5 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact k46 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have D0 : ∀ v ∈ C ++ [d5 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact k5 _ _ (fun x hx => M9 hC (o1 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at d6
          rw [n7] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [Q4]; exact fun h => y5 (Or.inl (K6 _ h))
          · rw [Q4]; exact ⟨fun h => y5 (Or.inr (Or.inl h)), fun h => y5 (Or.inr (Or.inr h))⟩
          · have N4 : ∀ x ∈ (P9 g).2, x ∈ C → x ∈ B := fun x hx D85 =>
              d6 x D85 ⟨P9 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 o1 y5 with
              ⟨x, y, j9, h2, hx, hy, X7, hc⟩ | ⟨x, j9, h2, hx⟩
            · exact Or.inl ⟨x, y, j9, h2, N4 x (by simp [h2]) hx, N4 y (by simp [h2]) hy, X7, hc⟩
            · exact Or.inr ⟨x, j9, h2, N4 x (by simp [h2]) hx⟩
          · rw [Q4]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [Q4]
            apply G6 T L (C ++ [d5 g]) _ (B ++ [d5 g]) hw y32 w5 D0
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (K6 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx U8
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', u26⟩ := U8
                exact List.mem_append_left _ (d6 x hx ⟨g', List.mem_cons_of_mem _ hg', u26⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at d6
          apply G6 T L (C ++ [d5 g]) _ B hw y32 w5 D0
          · intro x hx; exact List.mem_append_left _ (K6 x hx)
          · intro x hx U8
            rcases List.mem_append.mp hx with hx | hx
            · exact d6 x hx U8
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((n7 _ _ _).mpr (Or.inr U8)) hk
theorem normalize (T : Nat) (i2 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List w3) (X0 : n9 s7 L)
    (hg : ∀ g ∈ L, v7 g.1 ∧ g.2.length ≤ 2) (d9 : T ∈ s7 ++ k3 L) :
    ∃ o9 : List w3, B8 s7 o9 ∧ o9.length ≤ L.length ∧
      ((o9 = [] ∧ T ∈ s7) ∨ (k3 o9).getLast? = some T) := by
  have B6 : ∀ x ∈ s7, L4 s7 x := fun x hx => Or.inl hx
  refine ⟨N5 T s7 L, G6 T L s7 s7 s7 X0 B6 hg A5 (fun x hx => hx) (fun x hx _ => hx),
    M8 T L s7, ?_⟩
  by_cases he : N5 T s7 L = []
  · exact Or.inl ⟨he, u6 T i2.1 i2.2 L s7 s7 X0 B6 d9 he⟩
  · exact Or.inr (T7 T L s7 he)
end f9
namespace f9
open N0
def J7 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ S8
abbrev o6 (T : Nat) (S : List Nat) (b t : Nat) : Prop := Y4 b4 J7 T S.toFinset b t
section b41
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (O7 : W)
theorem g6 (b t : Nat) : Y4 ev ok O7 {O7} b t := fun _ F7 => F7.1 b t
theorem R8 {S S' : Finset W} {b t : Nat} (hs : k6 ev ok S S') (h : Y4 ev ok O7 S' b t) :
  Y4 ev ok O7 S b (t + 1) := fun Q F7 => F7.2.1 S S' b t hs (h Q F7)
theorem R0 {S S' : Finset W} {b t : Nat} (hs : Q5 ev ok S S') (h : Y4 ev ok O7 S' b t) :
  Y4 ev ok O7 S (b + 1) t := fun Q F7 => F7.2.2 S S' b t hs (h Q F7)
theorem e11 {S : Finset W} {b t : Nat} (h : Y4 ev ok O7 S b t) :
  ∀ b', b ≤ b' → Y4 ev ok O7 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → Y4 ev ok O7 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact g6 ev ok O7 b' t
 ·intro S S' b t hs F7 b' hb
  exact R8 ev ok O7 hs (F7 b' hb)
 ·intro S S' b t hs F7 b' hb
  obtain ⟨e5, rfl⟩ : ∃ e5, b' = e5 + 1 := ⟨b' - 1, by omega⟩
  exact R0 ev ok O7 hs (F7 e5 (by omega))
theorem D71 {S : Finset W} {b t : Nat} (h : Y4 ev ok O7 S b t) :
    S = {O7} ∨ (∃ t' S', t = t' + 1 ∧ k6 ev ok S S' ∧ Y4 ev ok O7 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ Q5 ev ok S S' ∧ Y4 ev ok O7 S' b' t) := by
  refine (h (fun S b t => (S = {O7} ∨ (∃ t' S', t = t' + 1 ∧ k6 ev ok S S' ∧ Y4 ev ok O7 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ Q5 ev ok S S' ∧ Y4 ev ok O7 S' b' t)) ∧ Y4 ev ok O7 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, g6 ev ok O7 b t⟩
  · intro S S' b t hs F7
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, F7.2⟩), R8 ev ok O7 hs F7.2⟩
  · intro S S' b t hs F7
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, F7.2⟩), R0 ev ok O7 hs F7.2⟩
end b41
def B3 (T : Nat) (L : List w3) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def C3 (g : w3) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def N1 : List w3 → Nat
 | [] => 0
 | g :: L => cond (C3 g) 1 0 + N1 L
def M0 : List w3 → Nat
 | [] => 0
 | g :: L => cond (C3 g) 0 1 + M0 L
theorem i9 : ∀ L : List w3, M0 L + N1 L = L.length
  | [] => rfl
  | g :: L => by
      have := i9 L
      simp only [M0, N1, List.length_cons]
      cases C3 g <;> simp only [cond] <;> omega
theorem O2 (T : Nat) (g : w3) (L : List w3) (v : Nat) :
  B3 T (g :: L) v = (decide (v ∈ g.2) || B3 T L v) := by
 simp only [B3, List.any_cons, Bool.or_assoc]
theorem P92 : S8 = Y1 := by rw [X1]; rfl
theorem b22 (T : Nat) (L : List w3) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : B3 T L u = true) :
    ((A ++ [u]).filter (B3 T L)).toFinset =
      insert u (U2 (B3 T L y) y (U2 (B3 T L x) x (A.filter (B3 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, h8, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [O2]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, R4⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases N23 : v = y
        · subst N23; exact R4 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, N23]
          rw [e, Bool.false_or] at h1
          exact h1
theorem H87 (T : Nat) (L : List w3) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : B3 T L u = true) :
    ((A ++ [u]).filter (B3 T L)).toFinset =
      insert u (U2 (B3 T L x) x (A.filter (B3 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, h8, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [O2]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨hv, h1⟩, h2⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · have e : decide (v ∈ [x]) = false := by simp [ex]
        rw [e, Bool.false_or] at h1
        exact h1
theorem p9 (T : Nat) (L : List w3) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (H4 : x ∈ l) : x ∈ (A.filter (B3 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, O2]
 exact ⟨hx, by simp [H4]⟩
theorem last_cons (T : Nat) (g : w3) (L : List w3) (h : (k3 (g :: L)).getLast? = some T) :
  (L = [] ∧ d5 g = T) ∨ (k3 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [k3] using h
 | cons g' L => right; simpa [k3, List.getLast?_cons_cons] using h
theorem C9 (T : Nat) : ∀ (L : List w3) (A : List Nat), B8 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (k3 L).getLast? = some T) →
    Y4 b4 J7 T (A.filter (B3 T L)).toFinset (M0 L) (N1 L)
  | [], A, _, _, Z9 => by
      have d9 : T ∈ A := by
        rcases Z9 with ⟨_, h⟩ | h
        · exact h
        · simp [k3] at h
      have e : (A.filter (B3 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, B3, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨d9, rfl⟩
      rw [e]
      exact g6 b4 J7 T _ _
  | g :: L, A, ⟨D33, ⟨O9, hm⟩, s51, D68, s94⟩, B6, Z9 => by
      have R94 : (L = [] ∧ d5 g = T) ∨ (k3 L).getLast? = some T := by
        rcases Z9 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : B3 T L (d5 g) = true := by
        rcases D68 with h | ⟨g', hg', hv⟩
        · rcases R94 with ⟨_, e⟩ | h'
          · simp [B3, e]
          · subst h; simp [k3] at h'
        · simp only [B3, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [d5 g]) ∨ (k3 L).getLast? = some T := by
        rcases R94 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have X5 : ∀ (N6 : d5 (o, l) < 2 ^ 64), J7 (d5 (o, l)) := fun N6 =>
        ⟨N6, O9, by rw [P92]; exact hm⟩
      rcases s51 with ⟨x, y, f0, B17, hx, hy, X7, _⟩ | ⟨x, f0, a72, hx⟩
      · simp only at f0 B17
        subst B17
        have N6 : d5 (o, [x, y]) < 2 ^ 64 := k5 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact B6 _ hx
          · exact B6 _ hy)
        have O6 : ∀ v ∈ A ++ [d5 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact B6 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact N6
        have k2 := C9 T L (A ++ [d5 (o, [x, y])]) s94 O6 hlast
        rw [b22 T L A x y _ o hu] at k2
        have m8 : M0 ((o, [x, y]) :: L) = M0 L + 1 := by
          rcases f0 with rfl | rfl <;> simp only [M0, C3, cond] <;> omega
        have f7 : N1 ((o, [x, y]) :: L) = N1 L := by
          rcases f0 with rfl | rfl <;> simp only [N1, C3, cond] <;> omega
        rw [m8, f7]
        have V2 : d5 (o, [x, y]) ∉ (A.filter (B3 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => D33 h.1
        rcases f0 with rfl | rfl
        · refine R0 b4 J7 T ⟨x, y, _, false, _, _, p9 T L A _ _ x hx (by simp),
            p9 T L A _ _ y hy (by simp), X7, V2, X5 N6, ?_, rfl⟩ k2
          intro i
          show (x &&& (y &&& Y1)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, r4, decide_eq_true i.isLt, Bool.and_true]
        · refine R0 b4 J7 T ⟨x, y, _, true, _, _, p9 T L A _ _ x hx (by simp),
            p9 T L A _ _ y hy (by simp), X7, V2, X5 N6, ?_, rfl⟩ k2
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at f0 a72
        subst a72
        subst f0
        have N6 : d5 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := g83 x (B6 x hx)
        have O6 : ∀ v ∈ A ++ [d5 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact B6 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact N6
        have k2 := C9 T L _ s94 O6 hlast
        rw [H87 T L A x _ _ hu] at k2
        have m8 : M0 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = M0 L := by
          simp only [M0, C3, cond]; omega
        have f7 : N1 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = N1 L + 1 := by
          simp only [N1, C3, cond]; omega
        rw [m8, f7]
        have V2 : d5 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (B3 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => D33 h.1
        refine R8 b4 J7 T ⟨x, _, _, p9 T L A _ _ x hx (by simp), V2, X5 N6, ?_, rfl⟩ k2
        intro i
        show (Y1 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, r4, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end f9
namespace f9
open N0
def b6 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == S8
def Q9 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def i3 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def p3 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (b6 S (a ^^^ S8)) [] [Q9 false a S ++ [a ^^^ S8], S ++ [a ^^^ S8]]
def W6 (S : List Nat) : List (List Nat) := S.flatMap (p3 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def E5 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun O1 => [false, true].map (fun x5 => Q9 O1 d (Q9 x5 a S) ++ [g]))
def w1 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (b6 S (i3 c a d)) [] (E5 S a d (i3 c a d))
def U7 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => w1 S p.1 p.2 false ++ w1 S p.1 p.2 true)
def Q8 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (W6 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (U7 S).map (fun c => (c, b', t)))
theorem P80 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := d8 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem g95 : S8 < 2 ^ 64 := by rw [P92]; exact M1
theorem I75 {S : List Nat} {g : Nat} (hg : g ∉ S) (O9 : g ≠ 0) (hm : g ≠ S8) : b6 S g = false := by
 cases hb : b6 S g
 ·rfl
 ·exfalso
  simp only [b6, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact O9 h
  ·exact hm h
theorem P1 (k : Bool) (w : Nat) (S : List Nat) : (Q9 k w S).toFinset = U2 k w S.toFinset := by
 cases k
 ·ext v
  simp only [Q9, U2, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem R6 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem B26 (x5 O1 : Bool) (a d : Nat) (X : Finset Nat) : U2 x5 a (U2 O1 d X) = U2 O1 d (U2 x5 a X) := by
 ext v
 simp only [h8]
 constructor <;> rintro ⟨⟨h1, h2⟩, R4⟩ <;> exact ⟨⟨h1, R4⟩, h2⟩
theorem W75 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, j6 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl j6
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases W75 l a d ha' hd' j6 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem b92 (c : Bool) (a d i : Nat) : (i3 c a d).testBit i = N7 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [i3, N7, cond, Nat.testBit_and]
 ·simp only [i3, N7, cond, Nat.testBit_or]
theorem F47 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : i3 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem j84 (c : Bool) (a d : Nat) : i3 c a d = i3 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem S59 (S : List Nat) (a d g : Nat) (x5 O1 : Bool) : Q9 O1 d (Q9 x5 a S) ++ [g] ∈ E5 S a d g := by
 cases x5 <;> cases O1 <;> simp [E5]
theorem f69 {S : List Nat} (K1 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : k6 b4 J7 S.toFinset S') : ∃ c ∈ W6 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, H5, X5, B0, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have W51 := K1 a ha'
 have A15 : z = a ^^^ S8 := by
  apply P80 X5.1 (Nat.xor_lt_two_pow W51 g95)
  intro i
  have := B0 i
  simp only [b4] at this
  rw [this, Nat.testBit_xor, n0, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst A15
 have hb := I75 (S := S) (fun h => H5 (List.mem_toFinset.2 h)) X5.2.1 X5.2.2
 refine ⟨Q9 k a S ++ [a ^^^ S8], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold p3
  rw [hb]
  cases k <;> simp [Q9]
 ·rw [R6, P1]
theorem j90 {S : List Nat} (K1 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : Q5 b4 J7 S.toFinset S') : ∃ c ∈ U7 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, x5, O1, ha, hd, j6, hg, X5, B0, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have z93 : g = i3 c a d := by
  apply P80 X5.1 (F47 c (K1 a ha') (K1 d hd'))
  intro i
  have := B0 i
  simp only [b4] at this
  rw [this, b92]
 subst z93
 have hb := I75 (S := S) (fun h => hg (List.mem_toFinset.2 h)) X5.2.1 X5.2.2
 have hc : ∀ (x y : Nat), i3 c x y = i3 c a d → b6 S (i3 c x y) = false →
   ∀ x5 O1, Q9 O1 y (Q9 x5 x S) ++ [i3 c a d] ∈ w1 S x y false ++ w1 S x y true := by
  intro x y e h19 x5 O1
  cases c
  ·apply List.mem_append_left
   unfold w1
   rw [h19, ← e]
   exact S59 S x y _ x5 O1
  ·apply List.mem_append_right
   unfold w1
   rw [h19, ← e]
   exact S59 S x y _ x5 O1
 rcases W75 S a d ha' hd' j6 with hp | hp
 ·refine ⟨Q9 O1 d (Q9 x5 a S) ++ [i3 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb x5 O1⟩, ?_⟩
  rw [R6, P1, P1]
 ·have e := j84 c d a
  refine ⟨Q9 x5 a (Q9 O1 d S) ++ [i3 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) O1 x5⟩, ?_⟩
  rw [R6, P1, P1, B26]
def Z2 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: Z2 x l)
def f1 : List Nat → List Nat
 | [] => []
 | x :: l => Z2 x (f1 l)
theorem F36 (x v : Nat) : ∀ l : List Nat, v ∈ Z2 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [Z2]
  | y :: l => by
      unfold Z2
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, F36 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem L94 (v : Nat) : ∀ l : List Nat, v ∈ f1 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [f1, F36, L94 v l, List.mem_cons]
theorem h98 (l : List Nat) : (f1 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, L94]
abbrev G5 := List Nat × Nat × Nat
def nth : List G5 → Nat → Option G5
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List G5) (n : Nat) (e : G5), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def x9 (D : List G5) (i : Nat) (k : G5) : Bool :=
 match nth D i with
 | some e => decide (e = (f1 k.1, k.2.1, k.2.2))
 | none => false
def K0 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => K0 l ++ (K0 l).map (fun s => a :: s)
theorem a5 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ K0 l
  | [] => by simp [K0]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (a5 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, a5 p l, rfl⟩)
def C5 (B : Nat) : List G5 := (K0 s7).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end f9
namespace o5
open N0 T4 f9
def g7 (k : Bool) (w : Nat) (L : List z0) : List z0 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem k1 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem F3 (k : Bool) (w : Nat) (L : List z0) : (g7 k w L).map Prod.fst = Q9 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => k1 e.1 w))
 ·rfl
def I5 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g S8
theorem V67 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem I8 (S : List Nat) (g : Nat) : I5 S g = b6 S g := by
 simp only [I5, b6, V67]
theorem d2 {k : Bool} {w : Nat} {L : List z0} {e : z0} (h : e ∈ g7 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem n4 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, n4 F G f F' h l]
def j3 (L : List z0) (a : z0) : List (List z0) :=
 cond (I5 (L.map Prod.fst) (a.1 ^^^ S8)) [] [g7 false a.1 L ++ [z7 a], L ++ [z7 a]]
def N8 (L : List z0) : List (List z0) := L.flatMap (j3 L)
theorem x51 (L : List z0) (a : z0) : (j3 L a).map (List.map Prod.fst) = p3 (L.map Prod.fst) a.1 := by
 unfold j3 p3
 rw [I8]
 cases b6 (L.map Prod.fst) (a.1 ^^^ S8)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, F3]
  rfl
 ·rfl
theorem K28 (L : List z0) : (N8 L).map (List.map Prod.fst) = W6 (L.map Prod.fst) :=
 n4 _ _ _ _ (x51 L) L
def G1 : List z0 → List (z0 × z0)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ G1 l
theorem G18 : ∀ L : List z0, (G1 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [G1, pairs, List.map_append, List.map_map, List.map_cons, G18 l]
    rfl
theorem P2 : ∀ (L : List z0) (p : z0 × z0), p ∈ G1 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [G1] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := P2 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def F5 (L : List z0) (a d g : z0) : List (List z0) :=
 [false, true].flatMap (fun O1 => [false, true].map (fun x5 => g7 O1 d.1 (g7 x5 a.1 L) ++ [g]))
def r9 (L : List z0) (a d : z0) (c : Bool) : List (List z0) :=
 cond (I5 (L.map Prod.fst) (i3 c a.1 d.1)) [] (F5 L a d (B7 c a d))
def W0 (L : List z0) : List (List z0) :=
 (G1 L).flatMap (fun p => r9 L p.1 p.2 false ++ r9 L p.1 p.2 true)
theorem x2 (c : Bool) (a d : z0) : (B7 c a d).1 = i3 c a.1 d.1 := by
 cases c <;> rfl
theorem f95 (L : List z0) (a d g : z0) : (F5 L a d g).map (List.map Prod.fst) = E5 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [F5, E5, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, F3]
theorem o87 (L : List z0) (a d : z0) (c : Bool) :
  (r9 L a d c).map (List.map Prod.fst) = w1 (L.map Prod.fst) a.1 d.1 c := by
 unfold r9 w1
 rw [I8]
 cases b6 (L.map Prod.fst) (i3 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [f95, x2]
 ·rfl
theorem B74 (L : List z0) : (W0 L).map (List.map Prod.fst) = U7 (L.map Prod.fst) := by
 unfold W0 U7
 rw [← G18]
 exact n4 (fun p : z0 × z0 => r9 L p.1 p.2 false ++ r9 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : z0 × z0 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => w1 (L.map Prod.fst) p.1 p.2 false ++ w1 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, o87, o87]) _
def V6 (L : List z0) (b t : Nat) : List (List z0 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (N8 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (W0 L).map (fun c => (c, b', t)))
theorem y69 (L : List z0) (b t : Nat) :
    (V6 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = Q8 (L.map Prod.fst) b t := by
  unfold V6 Q8
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (N8 L)) =
        List.map (fun c => (c, b, t')) (W6 (L.map Prod.fst))
      rw [← K28, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (W0 L)) =
        List.map (fun c => (c, b', t)) (U7 (L.map Prod.fst))
      rw [← B74, List.map_map, List.map_map]
      rfl
theorem V46 {L : List z0} (hL : ∀ e ∈ L, Good e) {c : List z0} (hc : c ∈ N8 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold j3 at hc
 rw [I8] at hc
 cases hb : b6 (L.map Prod.fst) (a.1 ^^^ S8)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (d2 he)
  ·rw [List.mem_singleton.1 he]; exact F29 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact F29 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem C88 {L : List z0} (hL : ∀ e ∈ L, Good e) {a d g : z0} (hg : Good g) {c : List z0}
  (hc : c ∈ F5 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨O1, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨x5, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (d2 (d2 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem I13 {L : List z0} (hL : ∀ e ∈ L, Good e) {a d : z0} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List z0} (hc : c ∈ r9 L a d cc) : ∀ e ∈ c, Good e := by
 unfold r9 at hc
 rw [I8] at hc
 cases hb : b6 (L.map Prod.fst) (i3 cc a.1 d.1)
 ·rw [hb] at hc
  exact C88 hL (P41 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem x47 {L : List z0} (hL : ∀ e ∈ L, Good e) {c : List z0} (hc : c ∈ W0 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := P2 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact I13 hL h2.1 h2.2 false hc
 ·exact I13 hL h2.1 h2.2 true hc
theorem z23 {L : List z0} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List z0 × Nat × Nat}
    (hk : k ∈ V6 L b t) : ∀ e ∈ k.1, Good e := by
  unfold V6 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact V46 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact x47 hL hc
theorem z33 {S : List Nat} {g : Nat} (h : b6 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [b6, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem V8 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, V8 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem k9 (k : Bool) (w : Nat) (S : List Nat) : (Q9 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem i30 {L : List z0} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List z0 × Nat × Nat}
    (hk : k ∈ V6 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold V6 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold j3 at hc
      rw [I8] at hc
      cases hb : b6 (L.map Prod.fst) (a.1 ^^^ S8)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := z33 hb
        rcases hc with rfl | rfl
        · show ((g7 false a.1 L ++ [z7 a]).map Prod.fst).Nodup
          rw [List.map_append, F3]
          exact V8 _ _ (hL.sublist (k9 _ _ _)) (fun h => hg ((k9 _ _ _).subset h))
        · show ((L ++ [z7 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact V8 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ r9 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold r9 at hc
        rw [I8] at hc
        cases hb : b6 (L.map Prod.fst) (i3 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := z33 hb
          obtain ⟨O1, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨x5, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, F3, F3]
          have hs := (k9 O1 p.2.1 _).trans (k9 x5 p.1.1 (L.map Prod.fst))
          refine V8 _ (B7 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [x2]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def L9 : List z0 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (L9 l)
theorem H43 (i : Nat) : ∀ (l : List z0) (u : z0), u ∈ l → u.2.2.2.2.testBit i = true → (L9 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [L9, I3]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [H43 i l u hu h, Bool.or_true]
theorem C4 {T : Nat} {TD : z0} {L : List z0} (ok : Nat → Prop) (b t : Nat) (d9 : TD.1 = T) (t5 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : B2 TD (L9 L) = true) : ¬ Y4 b4 ok T (L.map Prod.fst).toFinset b t := by
 intro U8
 have G9 := (S4 b4 (A8 T) ok T (fun _ => rfl) U8).1
 unfold B2 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := m4 h
 obtain ⟨P4, G4⟩ := (x8 t5 i).1 h1
 rw [d9] at G4
 obtain ⟨w, hw, P6⟩ := G9 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ G4
 obtain ⟨e, he, rfl⟩ := t8 hw
 have R4 : e.2.2.2.2.testBit i = true := (x8 (hL e he) i).2 ⟨P4, P6⟩
 rw [H43 i L e he R4] at h2
 exact Bool.noConfusion h2
def B98 (TD : z0) (D : List G5) (L : List z0) (b t c x : Nat) : Bool :=
 match c with
 | 0 => B2 TD (L9 L)
 | 1 => Z3 L b
 | 2 => V1 TD L t
 | 3 => S6 TD L t
 | 4 => E3 TD L b false x
 | 5 => E3 TD L b true x
 | _ => x9 D x (L.map Prod.fst, b, t)
def Z6 (TD : z0) (D : List G5) (L : List z0) (b t H : Nat) : Bool := B98 TD D L b t (H % 8) (H / 8 % 65536)
theorem I93 {T : Nat} {TD : z0} {D : List G5} {L : List z0} {b t H : Nat} (d9 : TD.1 = T)
    (t5 : Good TD) (hL : ∀ e ∈ L, Good e) (P7 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (f1 (L.map Prod.fst), b, t) → ¬ o6 T e.1 e.2.1 e.2.2)
    (h : Z6 TD D L b t H = true) : ¬ o6 T (L.map Prod.fst) b t := by
  unfold Z6 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact C4 J7 b t d9 t5 hL h
  | 1, h => exact f8 J7 b t P7 h
  | 2, h => exact l3 J7 b t d9 t5 hL h
  | 3, h => exact i35 J7 b t d9 t5 hL h
  | 4, h => exact v5 J7 t d9 t5 hL P7 h
  | 5, h => exact v5 J7 t d9 t5 hL P7 h
  | n + 6, h =>
    change x9 D x (L.map Prod.fst, b, t) = true at h
    intro U8
    unfold x9 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show Y4 b4 J7 T (f1 (L.map Prod.fst)).toFinset b t
      rw [h98]
      exact U8
def p40 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def K2 (TD : z0) (D : List G5) : List (List z0 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: w6, H => Z6 TD D k.1 k.2.1 k.2.2 H && K2 TD D w6 (p40 H)
theorem w2 (TD : z0) (D : List G5) : ∀ (w6 : List (List z0 × Nat × Nat)) (H : Nat), K2 TD D w6 H = true →
    ∀ k ∈ w6, ∃ H', Z6 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: w6, H, h, k, hk => by
    simp only [K2, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact w2 TD D w6 _ h.2 k hk
theorem K7 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (K7 l)
def x7 : List z0 → List (List z0)
 | [] => [[]]
 | a :: l => x7 l ++ (x7 l).map (fun s => a :: s)
theorem V59 : ∀ L : List z0, (x7 L).map (List.map Prod.fst) = K0 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold x7 K0
    rw [← V59 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem f6 : ∀ (L R : List z0), R ∈ x7 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [x7, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (f6 l R h e he)
    · obtain ⟨i0, U0, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (f6 l i0 U0 e he)
def b7 : List z0 := s7.map mkD
def L0 (B : Nat) : List (List z0 × Nat × Nat) :=
 (x7 b7).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem i55 (B : Nat) : (L0 B).map (fun k => (k.1.map Prod.fst, k.2)) = C5 B := by
 unfold L0 C5
 rw [n4 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), V59, b7, K7]
theorem Q30 {B : Nat} {k : List z0 × Nat × Nat} (hk : k ∈ L0 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, P5, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (f6 _ R P5 e he)
 exact S3 (A5 w hw)
theorem H8 : ∀ (L R : List z0), R ∈ x7 L → R.Sublist L
  | [], R, h => by
    simp only [x7, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (H8 l R h).cons a
    · obtain ⟨i0, U0, rfl⟩ := List.mem_map.1 h
      exact (H8 l i0 U0).cons_cons a
theorem k71 : s7.Nodup := by decide +kernel
theorem h20 {B : Nat} {k : List z0 × Nat × Nat} (hk : k ∈ L0 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, P5, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (H8 _ R P5).map Prod.fst
 rw [b7, K7] at this
 exact k71.sublist this
end o5
namespace z9
open N0 T4 f9 o5
def V4 (X4 i7 : Nat) (e : z0) : Nat := Nat.land X4 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 i7))
def p6 (n b' v32 b31 d65 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - v32) || !(Nat.beq (Nat.land b31 d65) b31)
def J8 (L : List z0) (n b' A6 sd : Nat) (a d g : z0) : List (List z0 × Bool) :=
  [false, true].flatMap (fun O1 => [false, true].map (fun x5 =>
    (g7 O1 d.1 (g7 x5 a.1 L) ++ [g],
      p6 n b' (X8 (!x5) + X8 (!O1)) (Nat.lor (cond x5 0 A6) (cond O1 0 sd)) g.2.2.2.2)))
def l6 (L : List z0) (n b' A6 sd : Nat) (a d : z0) (c : Bool) : List (List z0 × Bool) :=
 cond (I5 (L.map Prod.fst) (i3 c a.1 d.1)) [] (J8 L n b' A6 sd a d (B7 c a d))
def E1 (L : List z0) (n b' A6 sd : Nat) (a d : z0) : List (List z0 × Bool) :=
 l6 L n b' A6 sd a d false ++ l6 L n b' A6 sd a d true
def F8 (L : List z0) (n b' X4 i7 : Nat) : List (List z0 × Bool) :=
 (G1 L).flatMap (fun p => E1 L n b' (V4 X4 i7 p.1) (V4 X4 i7 p.2) p.1 p.2)
def i1 (t' l0 F2 : Nat) (z : z0) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land l0 (Nat.lor F2 (Nat.land z.2.1 z.2.2.2.2))) l0)
def O8 (L : List z0) (n b t' l0 F2 : Nat) (a : z0) : List (List z0 × Bool) :=
  cond (I5 (L.map Prod.fst) (a.1 ^^^ S8)) []
    [(g7 false a.1 L ++ [z7 a], Nat.blt (b + 1) n || i1 t' l0 F2 (z7 a)),
     (L ++ [z7 a], Nat.blt (b + 1) (n + 1) || i1 t' l0 F2 (z7 a))]
def M4 (L : List z0) (n b t' l0 F2 : Nat) : List (List z0 × Bool) := L.flatMap (O8 L n b t' l0 F2)
def N2 (L : List z0) (n b t X4 i7 l0 F2 : Nat) : List (List z0 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (M4 L n b t' l0 F2).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (F8 L n b' X4 i7).map (fun c => (c.1, b', t, c.2)))
theorem s9 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, s9 F G F' h l]
theorem v92 (L : List z0) (n b' A6 sd : Nat) (a d g : z0) :
  (J8 L n b' A6 sd a d g).map Prod.fst = F5 L a d g := rfl
theorem q91 (L : List z0) (n b' A6 sd : Nat) (a d : z0) (c : Bool) :
  (l6 L n b' A6 sd a d c).map Prod.fst = r9 L a d c := by
 unfold l6 r9
 cases I5 (L.map Prod.fst) (i3 c a.1 d.1)
 ·exact v92 L n b' A6 sd a d _
 ·rfl
theorem c82 (L : List z0) (n b' X4 i7 : Nat) : (F8 L n b' X4 i7).map Prod.fst = W0 L := by
 unfold F8 W0
 exact s9 _ _ _ (fun p => by rw [E1, List.map_append, q91, q91]) _
theorem I39 (L : List z0) (n b t' l0 F2 : Nat) (a : z0) :
  (O8 L n b t' l0 F2 a).map Prod.fst = j3 L a := by
 unfold O8 j3
 cases I5 (L.map Prod.fst) (a.1 ^^^ S8) <;> rfl
theorem T10 (L : List z0) (n b t' l0 F2 : Nat) : (M4 L n b t' l0 F2).map Prod.fst = N8 L :=
 s9 _ _ _ (I39 L n b t' l0 F2) L
theorem m83 (L : List z0) (n b t X4 i7 l0 F2 : Nat) :
    (N2 L n b t X4 i7 l0 F2).map (fun k => (k.1, k.2.1, k.2.2.1)) = V6 L b t := by
  unfold N2 V6
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (M4 L n b t' l0 F2)) =
        List.map (fun c => (c, b, t')) (N8 L)
      rw [← T10 L n b t' l0 F2, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (F8 L n b' X4 i7)) =
        List.map (fun c => (c, b', t)) (W0 L)
      rw [← c82 L n b' X4 i7, List.map_map, List.map_map]
      rfl
theorem S98 (w : Nat) : ∀ L : List z0, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have T2 := S98 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have V0 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [k1]
        simp only [bne_iff_ne, ne_eq]
        intro J5
        exact h.1 (by rw [hw, ← J5]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [k1, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 V0, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [k1]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem Y9 (k : Bool) (w : Nat) (L : List z0) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (g7 k w L).length + X8 (!k) := by
 cases k
 ·exact S98 w L h
 ·simp [g7, X8]
theorem o76 (k : Bool) (w : Nat) (L : List z0) (h : (L.map Prod.fst).Nodup) : ((g7 k w L).map Prod.fst).Nodup := by
 rw [F3]
 exact h.sublist (k9 _ _ _)
theorem v14 {w : Nat} {L : List z0} {e : z0} (h : e ∈ g7 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [k1] at h2
 simpa using h2
theorem z10 (i : Nat) : ∀ l : List z0, (L9 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [L9] at h
  | v :: l, h => by
    rw [L9, I3] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := z10 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem N47 {TD : z0} {L o9 : List z0} {a g : z0} {i : Nat} (P7 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (V4 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (J6 : ∀ e ∈ o9, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : B2 TD (L9 o9) = true := by
 unfold V4 at hs
 rw [d7, r6, d7] at hs
 have d9 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have B6 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [B6]; cases (acc L 0 0).2.testBit i <;> simp
 have T8 : (L9 o9).testBit i = false := by
  cases f0 : (L9 o9).testBit i
  ·rfl
  ·obtain ⟨u, hu, T9⟩ := z10 i o9 f0
   rcases J6 u hu with rfl | ⟨g5, P6⟩
   ·rw [hg] at T9; exact absurd T9 Bool.noConfusion
   ·have H81 : u ≠ a := fun h => P6 (by rw [h])
    rw [Q2 i L 0 0 u a g5 ha H81 T9 B6] at hC
    exact absurd hC Bool.noConfusion
 unfold B2
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (L9 o9)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have R4 : (Nat.land TD.2.2.2.2 (L9 o9)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [d7, d9, T8] at R4
  exact absurd R4 (by decide)
theorem P48 {TD : z0} {L : List z0} {a d g : z0} {b' : Nat} (P7 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List z0 × Bool}
  (hc : c ∈ J8 L L.length b' (V4 TD.2.2.2.2 (acc L 0 0).2 a) (V4 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : Z3 c.1 b' = true ∨ B2 TD (L9 c.1) = true := by
 obtain ⟨O1, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨x5, -, rfl⟩ := List.mem_map.1 hc
 simp only [p6, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (g7 O1 d.1 (g7 x5 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := Y9 x5 a.1 L P7
  have h2 := Y9 O1 d.1 (g7 x5 a.1 L) (o76 x5 a.1 L P7)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := m4 hf
  rw [I3] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases x5
   ·refine N47 P7 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (v14 (d2 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases O1
   ·refine N47 P7 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := v14 he
     exact Or.inr ⟨d2 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem v15 {TD : z0} {L : List z0} {b' : Nat} (P7 : (L.map Prod.fst).Nodup) {c : List z0 × Bool}
  (hc : c ∈ F8 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  Z3 c.1 b' = true ∨ B2 TD (L9 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := P2 L p hp
 have key : ∀ cc, c ∈ l6 L L.length b' (V4 TD.2.2.2.2 (acc L 0 0).2 p.1) (V4 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → Z3 c.1 b' = true ∨ B2 TD (L9 c.1) = true := by
  intro cc hc
  unfold l6 at hc
  cases hb : I5 (L.map Prod.fst) (i3 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact P48 P7 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem a57 (i : Nat) : ∀ (l : List z0) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases a57 i l _ h with h | ⟨u, hu, h⟩
    · rw [I3] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem m56 {TD : z0} {L o9 : List z0} {z : z0} {t' : Nat}
  (J6 : ∀ e ∈ o9, e ∈ L ∨ e = z)
  (h : i1 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : V1 TD o9 t' = true := by
 unfold i1 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨j5, h⟩ := h
 obtain ⟨i, h1, h2⟩ := m4 h
 rw [I3, Bool.or_eq_false_iff] at h2
 have T8 : (nl o9 0).testBit i = false := by
  cases f0 : (nl o9 0).testBit i
  ·rfl
  ·rcases a57 i o9 0 f0 with O9 | ⟨u, hu, T9⟩
   ·simp at O9
   ·rcases J6 u hu with g5 | rfl
    ·rw [x6 i L 0 u g5 T9] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [T9] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold V1 O0
 rw [j5, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl o9 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have R4 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl o9 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [d7 (Nat.land TD.2.1 TD.2.2.2.2), h1, T8] at R4
  exact absurd R4 (by decide)
theorem L64 {TD : z0} {L : List z0} {b t' : Nat} (P7 : (L.map Prod.fst).Nodup) {c : List z0 × Bool}
  (hc : c ∈ M4 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  Z3 c.1 b = true ∨ V1 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold O8 at hc
 cases hb : I5 (L.map Prod.fst) (a.1 ^^^ S8)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || i1 t' _ (nl L 0) (z7 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (g7 false a.1 L ++ [z7 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := Y9 false a.1 L P7
    simp only [X8, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine m56 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (d2 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || i1 t' _ (nl L 0) (z7 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [z7 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine m56 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem H59 {TD : z0} {L : List z0} {b t : Nat} (P7 : (L.map Prod.fst).Nodup)
    {k : List z0 × Nat × Nat × Bool}
    (hk : k ∈ N2 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    Z3 k.1 k.2.1 = true ∨ B2 TD (L9 k.1) = true ∨ V1 TD k.1 k.2.2.1 = true := by
  unfold N2 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases L64 P7 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases v15 P7 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def p5 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => p5 l n
theorem v9 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), p5 l n = some e → e ∈ l
  | [], _, _, h => by simp [p5] at h
  | x :: l, 0, e, h => by
      simp only [p5, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (v9 l n e h)
def g9 (R3 : List (List (List G5))) (x : Nat) : Option G5 :=
  match p5 R3 (x / 128) with
  | some D2 =>
    match p5 D2 (x / 8 % 16) with
    | some o0 => p5 o0 (x % 8)
    | none => none
  | none => none
theorem J91 (R3 : List (List (List G5))) (x : Nat) (e : G5) (h : g9 R3 x = some e) :
  ∃ D2 ∈ R3, ∃ o0 ∈ D2, e ∈ o0 := by
 unfold g9 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i o0 h1
   exact ⟨D2, v9 _ _ _ h2, o0, v9 _ _ _ h1, v9 _ _ _ h⟩
  ·cases h
 ·cases h
def Q7 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && Q7 l m
 | _, _ => false
theorem H89 : ∀ (l m : List Nat), Q7 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Q7] at h
  | _ :: _, [], h => by simp [Q7] at h
  | a :: l, b :: m, h => by
    simp only [Q7, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, H89 l m h.2]
def Y2 (e k : G5) : Bool := Q7 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem e88 {e k : G5} (h : Y2 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [Y2, Bool.and_eq_true] at h
 rw [H89 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def p4 (R3 : List (List (List G5))) (i : Nat) (k : G5) : Bool :=
 match g9 R3 i with
 | some e => Y2 e (f1 k.1, k.2.1, k.2.2)
 | none => false
def e9 (TD : z0) (R3 : List (List (List G5))) (L : List z0) (b t c x : Nat) : Bool :=
 match c with
 | 0 => B2 TD (L9 L)
 | 1 => Z3 L b
 | 2 => V1 TD L t
 | 3 => S6 TD L t
 | 4 => E3 TD L b false x
 | 5 => E3 TD L b true x
 | _ => p4 R3 x (L.map Prod.fst, b, t)
def M6 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def l8 (X : List (List (List (G5 × Nat)))) : List (List (List G5)) := X.map (List.map (List.map Prod.fst))
theorem W72 {α : Type} {X : List (List (List α))} {e : α} : e ∈ M6 X ↔ ∃ i7 ∈ X, ∃ T3 ∈ i7, e ∈ T3 := by
 unfold M6
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, Z9, he⟩
  obtain ⟨i7, Y8, rfl⟩ := List.mem_map.1 Z9
  obtain ⟨T3, C7, g31⟩ := List.mem_flatten.1 he
  exact ⟨i7, Y8, T3, C7, g31⟩
 ·rintro ⟨i7, Y8, T3, C7, he⟩
  exact ⟨i7.flatten, List.mem_map.2 ⟨i7, Y8, rfl⟩, List.mem_flatten.2 ⟨T3, C7, he⟩⟩
theorem T96 {X : List (List (List (G5 × Nat)))} {e : G5} (h : ∃ D2 ∈ l8 X, ∃ o0 ∈ D2, e ∈ o0) :
  e ∈ (M6 X).map Prod.fst := by
 obtain ⟨D2, Q65, o0, I89, he⟩ := h
 obtain ⟨i7, Y8, rfl⟩ := List.mem_map.1 Q65
 obtain ⟨T3, C7, rfl⟩ := List.mem_map.1 I89
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, W72.2 ⟨i7, Y8, T3, C7, hp⟩, rfl⟩
theorem C12 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun i7 => i7.all (fun T3 => T3.all p)) = true) : (M6 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨i7, Y8, T3, C7, he⟩ := W72.1 he
 have h2 := List.all_eq_true.1 (h i7 Y8) T3 C7
 exact List.all_eq_true.1 h2 e he
def P29 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match p5 W (i / 64) with
  | some a =>
    match p5 a (i / 8 % 8) with
    | some b => (p5 b (i % 8)).getD 0
    | none => 0
  | none => 0
def R2 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => P29 W (v % 2 ^ w) :: R2 W w n (v / 2 ^ w)
def V69 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (G5 × Nat) :=
 l.map (fun e => ((R2 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem m47 {T : Nat} {TD : z0} {R3 : List (List (List G5))} {L : List z0} {b t c x : Nat} (d9 : TD.1 = T)
    (t5 : Good TD) (hL : ∀ e ∈ L, Good e) (P7 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ R3, ∃ o0 ∈ D2, e ∈ o0) → e = (f1 (L.map Prod.fst), b, t) → ¬ o6 T e.1 e.2.1 e.2.2)
    (h : e9 TD R3 L b t c x = true) : ¬ o6 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact C4 J7 b t d9 t5 hL h
  | 1, h => exact f8 J7 b t P7 h
  | 2, h => exact l3 J7 b t d9 t5 hL h
  | 3, h => exact i35 J7 b t d9 t5 hL h
  | 4, h => exact v5 J7 t d9 t5 hL P7 h
  | 5, h => exact v5 J7 t d9 t5 hL P7 h
  | n + 6, h =>
    change p4 R3 x (L.map Prod.fst, b, t) = true at h
    intro U8
    unfold p4 at h
    cases he : g9 R3 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := e88 h
      apply hD e (J91 R3 _ e he) e1
      rw [e1]
      show Y4 b4 J7 T (f1 (L.map Prod.fst)).toFinset b t
      rw [h98]
      exact U8
def D31 (Q0 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + Q0)))
end z9
namespace J9
open N0 T4 f9 o5 z9
def Q3 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (G5 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((R2 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: Q3 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def R7 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem u0 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : R7 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def j8 (TD : z0) (R3 : List (List (List G5))) (Q0 m : Nat) (L : List z0) (b t H : Nat) : Bool :=
 e9 TD R3 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ Q0))
def O3 (TD : z0) (R3 : List (List (List G5))) (Q0 : Nat) (S : List Nat) (g : Nat) (L : List z0) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (I5 S g) (some H) (cond (j8 TD R3 Q0 m L b t H) (some (D31 Q0 m H)) none))
theorem E86 {TD : z0} {R3 : List (List (List G5))} {Q0 : Nat} {S : List Nat} {g : Nat} {L : List z0}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : O3 TD R3 Q0 S g L m b t f H = some r) :
  f = true ∨ I5 S g = true ∨ ∃ c x, e9 TD R3 L b t c x = true := by
 cases f
 ·cases hb : I5 S g
  ·cases hk : j8 TD R3 Q0 m L b t H
   ·unfold O3 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem U21 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def U4 (L : List z0) (a d g : z0) (x5 O1 : Bool) : List z0 := g7 O1 d.1 (g7 x5 a.1 L) ++ [g]
def g2 (n b' A6 sd : Nat) (g : z0) (x5 O1 : Bool) : Bool :=
 p6 n b' (X8 (!x5) + X8 (!O1)) (Nat.lor (cond x5 0 A6) (cond O1 0 sd)) g.2.2.2.2
def j7 (TD : z0) (R3 : List (List (List G5))) (Q0 : Nat) (L : List z0) (n b t' l0 F2 : Nat) :
    List z0 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    R7 (O3 TD R3 Q0 (L.map Prod.fst) (a.1 ^^^ S8) (g7 false a.1 L ++ [z7 a]) n b t'
        (Nat.blt (b + 1) n || i1 t' l0 F2 (z7 a)) H) fun H1 =>
    R7 (O3 TD R3 Q0 (L.map Prod.fst) (a.1 ^^^ S8) (L ++ [z7 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || i1 t' l0 F2 (z7 a)) H1) fun H2 =>
    j7 TD R3 Q0 L n b t' l0 F2 l H2
theorem N71 {TD : z0} {R3 : List (List (List G5))} {Q0 : Nat} {L : List z0} {n b t' l0 F2 : Nat} :
    ∀ (l : List z0) (H r : Nat), j7 TD R3 Q0 L n b t' l0 F2 l H = some r →
    ∀ a ∈ l, ∀ k ∈ O8 L n b t' l0 F2 a, k.2 = true ∨ ∃ cc x, e9 TD R3 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold j7 at h
    obtain ⟨H1, h1, h⟩ := u0 h
    obtain ⟨H2, h2, R4⟩ := u0 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold O8 at hk
      cases hb : I5 (L.map Prod.fst) (a.1 ^^^ S8)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact U21 hb (E86 h1)
        · exact U21 hb (E86 h2)
      · rw [hb] at hk
        simp at hk
    · exact N71 l H2 r R4 a ha k hk
theorem z55 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def y7 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem x76 (x k m p : Nat) : (y7 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold y7
 rw [I3, d7, f3, r6, d7]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def o4 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem W9 {g h w x m : Nat} (hx : o4 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (L24 : h < g)
    (F62 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (W87 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (r15 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    o4 h w (y7 x (63 * h) m) := by
  intro p
  have M97 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [x76, hx p, hx (p - 63 * h), hm p, M97]
  constructor
  · rintro (⟨⟨h1, -, R4⟩, -, h5⟩ | ⟨O9, ⟨h1, h2, R4⟩, S0⟩)
    · obtain ⟨e1, e2⟩ := F62 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact R4⟩
    · have f5 : ¬ (p - 63 * h) % (64 * g) < h := fun n8 => S0 ⟨h1, n8⟩
      obtain ⟨e1, e2, Y6⟩ := r15 p O9 h1 h2 f5
      exact ⟨e1, e2, by rw [← Y6]; exact R4⟩
  · rintro ⟨h1, h2, R4⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := F62 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact R4⟩, h1, c⟩
    · obtain ⟨e1, e2, Y6, Z4⟩ := W87 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [Z4]; exact R4⟩, fun n8 => absurd n8.2 (by omega)⟩
def y6 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (y6 G h n) G)
theorem w8 (G h : Nat) (n8 : h ≤ G) : ∀ n p, (y6 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [y6]
  | n + 1, p => by
    rw [y6, I3, f3, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
    by_cases hp : p < G
    · rw [Nat.mod_eq_of_lt hp]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
      constructor
      · rintro (h1 | ⟨h1, -⟩)
        · exact ⟨by omega, h1⟩
        · omega
      · rintro ⟨-, h2⟩; exact Or.inl h2
    · have e : p % G = (p - G) % G := Nat.mod_eq_sub_mod (by omega)
      rw [e]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, w8 G h n8 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, R4⟩)
        · omega
        · exact ⟨by omega, R4⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem Z32 : ∀ p, (y6 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 w8 4096 32 (by decide) 1
theorem H61 : ∀ p, (y6 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 w8 2048 16 (by decide) 2
theorem D92 : ∀ p, (y6 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 w8 1024 8 (by decide) 4
theorem Y97 : ∀ p, (y6 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 w8 512 4 (by decide) 8
theorem a56 : ∀ p, (y6 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 w8 256 2 (by decide) 16
theorem O19 : ∀ p, (y6 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 w8 128 1 (by decide) 32
def u7 (w : Nat) : Nat :=
 y7 (y7 (y7 (y7 (y7 (y7 w (63 * 32) (y6 4096 32 1)) (63 * 16) (y6 2048 16 2)) (63 * 8) (y6 1024 8 4))
  (63 * 4) (y6 512 4 8)) (63 * 2) (y6 256 2 16)) (63 * 1) (y6 128 1 32)
theorem b91 {w : Nat} (hw : w < 2 ^ 64) : u7 w = f2 w := by
 have O9 : o4 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [p18 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := W9 O9 Z32 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := W9 h1 H61 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have R4 := W9 h2 D92 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have S0 := W9 R4 Y97 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := W9 S0 a56 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have f5 := W9 h5 O19 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold u7
 rw [f5 p, n6]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨X9, q5, U9⟩
  exact ⟨⟨X9, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact U9⟩
 ·rintro ⟨⟨X9, q5⟩, U9⟩
  exact ⟨X9, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact U9⟩
def B33 (w : Nat) : z0 := f4 w (u7 w)
theorem A33 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map B33 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, A33 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show f4 w (u7 w) :: _ = f4 w (f2 w) :: _
    rw [b91 (h w (List.mem_cons_self ..))]
end J9
namespace J9
open N0 T4 f9 o5 z9
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section S27
variable {T : Nat} {TD : z0} {L : List z0}
theorem m7 (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e) {i7 : Nat} (Y8 : Sub (acc L 0 0).2 i7)
  {e : z0} (he : e ∈ L) {p : Nat} (h : (y9 TD e i7).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, L6 b4 (A8 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold y9 V7 at h
 simp only [d7, q7, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, k7⟩ := (g4 _ _).1 h1
 simp only [r6, d7] at k7
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   i7.testBit (p + j) = false := by
  revert k7
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases i7.testBit (p + j) <;> simp
 obtain ⟨W1, W4, x1⟩ := hu
 rw [x8 t5, e1, e2, d9] at W1
 have K3 := (x8 (hL e he) _).1 W4
 rw [e1, e2] at K3
 refine ⟨⟨j, hj⟩, W1.2, K3.2, fun v hv V9 => ?_⟩
 obtain ⟨e', z4, rfl⟩ := t8 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra P6
 have R4 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [x8 (hL e' z4), e1, e2]; exact ⟨W1.1, P6⟩
 have y8 : e' ≠ e := fun O9 => V9 (by rw [O9])
 have S0 := Y8 _ (Q2 (p + j) L 0 0 e' e z4 he y8 R4 W4)
 rw [x1] at S0
 exact Bool.noConfusion S0
theorem V23 (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e) {i7 : Nat} (Y8 : Sub (acc L 0 0).2 i7)
    {e e' : z0} (he : e ∈ L) (z4 : e' ∈ L)
    (P6 : e.1 ≠ e'.1) (h : pr (e, y9 TD e i7) (e', y9 TD e' i7) = true) :
    P3 b4 (A8 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : z0, Good f → x3 (Nat.land (y9 TD e i7) (y9 TD e' i7)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, L6 b4 (A8 T) (L.map Prod.fst).toFinset e.1 x ∧
        L6 b4 (A8 T) (L.map Prod.fst).toFinset e'.1 x ∧
        L6 b4 (A8 T) (L.map Prod.fst).toFinset e.1 y ∧
        L6 b4 (A8 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, y2, h1, h2, R4, S0⟩ := s0 hv
    rw [d7, Bool.and_eq_true] at h1 h2
    obtain ⟨X9, q5, U9⟩ := m7 d9 t5 hL Y8 he h1.1
    obtain ⟨-, -, N9⟩ := m7 d9 t5 hL Y8 z4 h1.2
    obtain ⟨I2, d4, K8⟩ := m7 d9 t5 hL Y8 he h2.1
    obtain ⟨-, -, F6⟩ := m7 d9 t5 hL Y8 z4 h2.2
    have r1 : p / 64 < 64 := by omega
    have D8 : y2 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at R4
    rw [(hf y2).2.2.1] at S0
    simp only [X9, q5, I2, d4, decide_true, Bool.true_and] at R4 S0
    refine ⟨⟨p / 64, r1⟩, ⟨y2 / 64, D8⟩, U9 r1, N9 r1, K8 D8, F6 D8, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (y2 / 64)
    rw [R4, S0]; exact Bool.noConfusion
  unfold pr b9 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, m0, y3, hd⟩ := key e (hL e he) h
    exact ⟨P6, x, y, s1, s2, m0, y3, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, m0, y3, hd⟩ := key e' (hL e' z4) h
    exact ⟨P6, x, y, s1, s2, m0, y3, Or.inr hd⟩
theorem B44 (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e) {i7 : Nat} (Y8 : Sub (acc L 0 0).2 i7)
  {e : z0} (he : e ∈ L)
  (h : H6 TD (e, y9 TD e i7) = true) : j0 b4 (A8 T) (L.map Prod.fst).toFinset e.1 := by
 unfold H6 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, y2, h1, h2, R4, S0⟩ := s0 h
  rw [d7, Bool.and_eq_true] at h1 h2
  obtain ⟨X9, q5, U9⟩ := m7 d9 t5 hL Y8 he h1.1
  obtain ⟨I2, d4, K8⟩ := m7 d9 t5 hL Y8 he h2.1
  have r1 : p / 64 < 64 := by omega
  have D8 : y2 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(t5 p).2.2.1] at t1
  rw [(t5 y2).2.2.1] at t2
  rw [(hL e he p).2.2.1] at R4
  rw [(hL e he y2).2.2.1] at S0
  simp only [X9, q5, I2, d4, decide_true, Bool.true_and, d9] at R4 S0 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨y2 / 64, D8⟩, U9 r1, K8 D8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (y2 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (y2 / 64)
   rw [R4, S0]; exact Bool.noConfusion
 ·obtain ⟨p, y2, h1, h2, R4, S0⟩ := s0 h
  rw [d7, Bool.and_eq_true] at h1 h2
  obtain ⟨X9, q5, U9⟩ := m7 d9 t5 hL Y8 he h1.1
  obtain ⟨I2, d4, K8⟩ := m7 d9 t5 hL Y8 he h2.1
  have r1 : p / 64 < 64 := by omega
  have D8 : y2 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [r6, (t5 p).2.2.1, q7] at t1
  rw [r6, (t5 y2).2.2.1, q7] at t2
  rw [(hL e he p).2.2.1] at R4
  rw [(hL e he y2).2.2.1] at S0
  simp only [X9, q5, I2, d4, decide_true, Bool.true_and, d9, Bool.xor_true, Bool.not_eq_true'] at R4 S0 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨y2 / 64, D8⟩, U9 r1, K8 D8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (y2 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (y2 / 64)
   rw [R4, S0]; exact Bool.noConfusion
def T6 (TD : z0) (C : List z0) (i7 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + X8 β) && U1 pr (C.map (fun e => (e, y9 TD e i7))) &&
  (!β || (C.map (fun e => (e, y9 TD e i7))).all (H6 TD))
theorem G89 (ok : Nat → Prop) (t : Nat) (d9 : TD.1 = T) (t5 : Good TD) (hL : ∀ e ∈ L, Good e)
  (P7 : (L.map Prod.fst).Nodup) {C : List z0} (g3 : ∀ e ∈ C, e ∈ L) (O4 : (C.map Prod.fst).Nodup)
  {i7 len b : Nat} (Y8 : Sub (acc L 0 0).2 i7) (hlen : len ≤ L.length) {β : Bool}
  (h : T6 TD C i7 len b β = true) : ¬ Y4 b4 ok T (L.map Prod.fst).toFinset b t := by
 intro U8
 have d6 := S4 b4 (A8 T) ok T (fun _ => rfl) U8
 unfold T6 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨N6, e6⟩, a6⟩ := h
 have b8 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have z3 : i4 b4 (A8 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := b8 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (g3 e he))
  ·intro i hi j hj hij
   obtain ⟨u5, U3, rfl⟩ := b8 i hi
   obtain ⟨n5, H9, rfl⟩ := b8 j hj
   have P6 : (u5, y9 TD u5 i7) ≠ (n5, y9 TD n5 i7) :=
    fun O9 => hij (by rw [(Prod.mk.inj O9).1])
   rcases S9 pr _ e6 _ (List.mem_map_of_mem (f := fun e => (e, y9 TD e i7)) U3)
    _ (List.mem_map_of_mem (f := fun e => (e, y9 TD e i7)) H9) P6 with h1 | h1
   ·exact V23 d9 t5 hL Y8 (g3 _ U3) (g3 _ H9) hij h1
   ·exact J99 b4 (A8 T) (V23 d9 t5 hL Y8 (g3 _ H9) (g3 _ U3) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨u5, U3, rfl⟩ := b8 i hi
   rw [hb] at a6
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at a6
   exact B44 d9 t5 hL Y8 (g3 _ U3)
    (a6 _ (List.mem_map_of_mem (f := fun e => (e, y9 TD e i7)) U3))
 have h1 := d6.2 _ β z3
 rw [List.toFinset_card_of_nodup P7, List.toFinset_card_of_nodup O4] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + X8 β := by rw [← Nat.blt_eq]; exact N6
 omega
end S27
theorem E17 (i : Nat) {l₁ l₂ : List z0} (hs : l₁.Sublist l₂) : ∀ (T3 i7 F0 M2 : Nat),
    (T3.testBit i = true → F0.testBit i = true) → (i7.testBit i = true → M2.testBit i = true) →
    ((acc l₁ T3 i7).1.testBit i = true → (acc l₂ F0 M2).1.testBit i = true) ∧
    ((acc l₁ T3 i7).2.testBit i = true → (acc l₂ F0 M2).2.testBit i = true) := by
  induction hs with
  | slnil => intro T3 i7 F0 M2 h1 h2; exact ⟨h1, h2⟩
  | cons a _ T2 =>
    intro T3 i7 F0 M2 h1 h2
    simp only [acc]
    apply T2
    · intro h; rw [I3, h1 h]; rfl
    · intro h; rw [I3, h2 h]; rfl
  | cons_cons a _ T2 =>
    intro T3 i7 F0 M2 h1 h2
    simp only [acc]
    apply T2
    · intro h
      rw [I3] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [I3, d7] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem J92 (g : z0) : ∀ (l : List z0) (T3 i7 : Nat), acc (l ++ [g]) T3 i7 =
    (Nat.lor (acc l T3 i7).1 g.2.2.2.2, Nat.lor (acc l T3 i7).2 (Nat.land (acc l T3 i7).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, T3, i7 => by
    rw [List.cons_append]
    simp only [acc]
    exact J92 g l _ _
theorem c75 (k : Bool) (w : Nat) (L : List z0) : (g7 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem R34 {k : Bool} {w : Nat} {L : List z0} {e : z0} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ g7 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem b84 {S : List Nat} {x : Nat} (h : I5 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold I5 at h
 rw [h1] at h
 simp at h
def m5 (TD : z0) (L : List z0) (n T3 i7 b' x : Nat) (a d g : z0) (x5 O1 : Bool) : Bool :=
  (fun C : List z0 => C.all (fun e => (x5 || !(Nat.beq e.1 a.1)) && (O1 || !(Nat.beq e.1 d.1))) &&
    T6 TD C (Nat.lor i7 (Nat.land T3 g.2.2.2.2)) (n + 1 - (X8 (!x5) + X8 (!O1))) b' (Nat.beq (x % 2) 1))
  (J0 (g :: L) (x / 2))
theorem p62 {T : Nat} {TD : z0} {L : List z0} {a d g : z0} {x5 O1 : Bool} {b' t x : Nat}
  (d9 : TD.1 = T) (t5 : Good TD) (P7 : (L.map Prod.fst).Nodup) (t7 : g.1 ∉ L.map Prod.fst)
  (j4 : ∀ e ∈ U4 L a d g x5 O1, Good e) (x69 : ((U4 L a d g x5 O1).map Prod.fst).Nodup)
  (h : m5 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g x5 O1 = true) :
  ¬ Y4 b4 J7 T ((U4 L a d g x5 O1).map Prod.fst).toFinset b' t := by
 unfold m5 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine G89 J7 t d9 t5 j4 x69 (C := J0 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have z4 := (k8 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 z4 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (R34 (R34 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨t7, P7⟩).sublist ((k8 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (U4 L a d g x5 O1).Sublist (L ++ [g]) :=
   ((c75 O1 d.1 _).trans (c75 x5 a.1 L)).append_right [g]
  have h2 := (E17 i hs 0 0 0 0 id id).2 hi
  rw [J92] at h2
  exact h2
 ·have h1 := Y9 x5 a.1 L P7
  have h2 := Y9 O1 d.1 (g7 x5 a.1 L) (o76 x5 a.1 L P7)
  show L.length + 1 - (X8 (!x5) + X8 (!O1)) ≤ (g7 O1 d.1 (g7 x5 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def U6 (TD : z0) (R3 : List (List (List G5))) (Q0 : Nat) (L : List z0) (n T3 i7 : Nat) (a d g : z0) (G : Nat)
    (x5 O1 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (I5 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (m5 TD L n T3 i7 b' (H / 8 % 2 ^ (n + 2)) a d g x5 O1) (some (H / 2 ^ (n + 5))) none)
      (cond (j8 TD R3 Q0 m (U4 L a d g x5 O1) b' t H) (some (D31 Q0 m H)) none)))
theorem a7 {TD : z0} {R3 : List (List (List G5))} {Q0 : Nat} {L : List z0} {n T3 i7 : Nat} {a d g : z0}
    {G : Nat} {x5 O1 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : U6 TD R3 Q0 L n T3 i7 a d g G x5 O1 m b' t f H = some r) (hb : I5 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, e9 TD R3 (U4 L a d g x5 O1) b' t c x = true) ∨
      ∃ x, m5 TD L n T3 i7 b' x a d g x5 O1 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : j8 TD R3 Q0 m (U4 L a d g x5 O1) b' t H
      · unfold U6 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : m5 TD L n T3 i7 b' (H / 8 % 2 ^ (n + 2)) a d g x5 O1
      · unfold U6 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def b0 (TD : z0) (R3 : List (List (List G5))) (Q0 : Nat) (L : List z0) (n T3 i7 b' t A6 sd : Nat) (a d : z0)
    (c : Bool) (H : Nat) : Option Nat :=
  R7 (U6 TD R3 Q0 L n T3 i7 a d (B7 c a d) (i3 c a.1 d.1) false false (n - 1) b' t
      (g2 n b' A6 sd (B7 c a d) false false) H) fun H1 =>
  R7 (U6 TD R3 Q0 L n T3 i7 a d (B7 c a d) (i3 c a.1 d.1) true false n b' t
      (g2 n b' A6 sd (B7 c a d) true false) H1) fun H2 =>
  R7 (U6 TD R3 Q0 L n T3 i7 a d (B7 c a d) (i3 c a.1 d.1) false true n b' t
      (g2 n b' A6 sd (B7 c a d) false true) H2) fun E28 =>
  U6 TD R3 Q0 L n T3 i7 a d (B7 c a d) (i3 c a.1 d.1) true true (n + 1) b' t
      (g2 n b' A6 sd (B7 c a d) true true) E28
def v3 (T : Nat) (TD : z0) (R3 : List (List (List G5))) (k : List z0 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, e9 TD R3 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ Y4 b4 J7 T (k.1.map Prod.fst).toFinset b t)
theorem q9 {T : Nat} {TD : z0} {R3 : List (List (List G5))} {L : List z0} {a d g : z0} {x5 O1 : Bool}
    {b' t : Nat} {f : Bool} (d9 : TD.1 = T) (t5 : Good TD) (P7 : (L.map Prod.fst).Nodup)
    (t7 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, e9 TD R3 (U4 L a d g x5 O1) b' t c x = true) ∨
      ∃ x, m5 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g x5 O1 = true) :
    v3 T TD R3 (U4 L a d g x5 O1, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg a8 => p62 d9 t5 P7 t7 hg a8 e))
theorem k97 {T : Nat} {TD : z0} {R3 : List (List (List G5))} {Q0 : Nat} {L : List z0} {b' t A6 sd : Nat}
  {a d : z0} {c : Bool} {H r : Nat} (d9 : TD.1 = T) (t5 : Good TD) (P7 : (L.map Prod.fst).Nodup)
  (h : b0 TD R3 Q0 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t A6 sd a d c H = some r) :
  ∀ k ∈ l6 L L.length b' A6 sd a d c, v3 T TD R3 k b' t := by
 intro k hk
 unfold l6 at hk
 cases hb : I5 (L.map Prod.fst) (i3 c a.1 d.1)
 ·rw [hb] at hk
  have t7 : (B7 c a d).1 ∉ L.map Prod.fst := by rw [x2]; exact b84 hb
  unfold b0 at h
  obtain ⟨H1, h1, h⟩ := u0 h
  obtain ⟨H2, h2, h⟩ := u0 h
  obtain ⟨E28, R4, S0⟩ := u0 h
  have e1 := q9 d9 t5 P7 t7 (a7 h1 hb)
  have e2 := q9 d9 t5 P7 t7 (a7 h2 hb)
  have Y6 := q9 d9 t5 P7 t7 (a7 R4 hb)
  have Z4 := q9 d9 t5 P7 t7 (a7 S0 hb)
  obtain ⟨O1, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨x5, -, rfl⟩ := List.mem_map.1 hk
  cases O1 <;> cases x5
  ·exact e1
  ·exact e2
  ·exact Y6
  ·exact Z4
 ·rw [hb] at hk
  simp at hk
def E4 (TD : z0) (R3 : List (List (List G5))) (Q0 : Nat) (L : List z0) (n T3 i7 b' t X4 : Nat) :
    List (z0 × z0) → Nat → Option Nat
  | [], H => some H
  | p :: A4, H =>
    R7 (b0 TD R3 Q0 L n T3 i7 b' t (V4 X4 i7 p.1) (V4 X4 i7 p.2) p.1 p.2 false H) fun H1 =>
    R7 (b0 TD R3 Q0 L n T3 i7 b' t (V4 X4 i7 p.1) (V4 X4 i7 p.2) p.1 p.2 true H1) fun H2 =>
    E4 TD R3 Q0 L n T3 i7 b' t X4 A4 H2
theorem T33 {T : Nat} {TD : z0} {R3 : List (List (List G5))} {Q0 : Nat} {L : List z0} {b' t X4 : Nat}
    (d9 : TD.1 = T) (t5 : Good TD) (P7 : (L.map Prod.fst).Nodup) :
    ∀ (A4 : List (z0 × z0)) (H r : Nat),
    E4 TD R3 Q0 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t X4 A4 H = some r →
    ∀ p ∈ A4, ∀ k ∈ E1 L L.length b' (V4 X4 (acc L 0 0).2 p.1) (V4 X4 (acc L 0 0).2 p.2) p.1 p.2,
      v3 T TD R3 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: A4, H, r, h, p, hp, k, hk => by
    unfold E4 at h
    obtain ⟨H1, h1, h⟩ := u0 h
    obtain ⟨H2, h2, R4⟩ := u0 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold E1 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact k97 d9 t5 P7 h1 k hk
      · exact k97 d9 t5 P7 h2 k hk
    · exact T33 d9 t5 P7 A4 H2 r R4 p hp k hk
def D6 (TD : z0) (R3 : List (List (List G5))) (Q0 : Nat) (L : List z0) (n b t X4 T3 i7 l0 F2 H : Nat) :
    Option Nat :=
  R7 (match t with
      | 0 => some H
      | t' + 1 => j7 TD R3 Q0 L n b t' l0 F2 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => E4 TD R3 Q0 L n T3 i7 b' t X4 (G1 L) H1
theorem L58 {T : Nat} {TD : z0} {R3 : List (List (List G5))} {Q0 : Nat} {L : List z0} {b t X4 l0 F2 H r : Nat}
    (d9 : TD.1 = T) (t5 : Good TD) (P7 : (L.map Prod.fst).Nodup)
    (h : D6 TD R3 Q0 L L.length b t X4 (acc L 0 0).1 (acc L 0 0).2 l0 F2 H = some r) :
    ∀ k ∈ N2 L L.length b t X4 (acc L 0 0).2 l0 F2, v3 T TD R3 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold D6 at h
  obtain ⟨H1, h1, h2⟩ := u0 h
  unfold N2 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold M4 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases N71 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold F8 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact T33 d9 t5 P7 (G1 L) H1 r h2 p hp c hc
def Y0 (T : Nat) (R3 : List (List (List G5))) (Q0 : Nat) (e : G5 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w S8) && e.1.1.any (fun w => w != T) && a4 e.1.1 &&
    (fun L : List z0 => (D6 (mkD T) R3 Q0 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map B33)
theorem r13 (T : Nat) (d9 : T < 2 ^ 64) (X : List (List (List (G5 × Nat)))) (Q0 : Nat)
    (V0 : (M6 X).all (Y0 T (l8 X) Q0) = true) :
    ∀ e ∈ (M6 X).map Prod.fst, ¬ o6 T e.1 e.2.1 e.2.2 := by
  have t5 : Good (mkD T) := S3 d9
  suffices H : ∀ n, ∀ e ∈ (M6 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ o6 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n T2 =>
    intro e he N6 U8
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, F9, rfl⟩ := List.mem_map.1 he
    have a8 := List.all_eq_true.1 V0 _ F9
    simp only [Y0, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at a8
    obtain ⟨⟨⟨hb, ⟨w, hw, P89⟩⟩, P7⟩, hk⟩ := a8
    have A2 : ((S.map mkD).map Prod.fst).Nodup := by rw [K7]; exact D14 S P7
    have K1 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [X1] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [A33 S K1] at hk
    obtain ⟨b68, hk⟩ := z55 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact S3 (K1 w hw)
    have a93 : ∀ c b' t', (c, b', t') ∈ Q8 S b t → b' + t' < b + t → o6 T c b' t' → False := by
      intro c b' t' hc V17 i6
      have Y8 : (c, b', t') ∈ (V6 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [y69, K7]; exact hc
      obtain ⟨⟨o9, e5, t''⟩, l2, Y3⟩ := List.mem_map.1 Y8
      simp only [Prod.mk.injEq] at Y3
      obtain ⟨rfl, rfl, rfl⟩ := Y3
      have j4 := z23 hL l2
      have m6 := i30 A2 l2
      rw [← m83 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at l2
      obtain ⟨⟨L2, m82, t2, f⟩, t24, w22⟩ := List.mem_map.1 l2
      simp only [Prod.mk.injEq] at w22
      obtain ⟨rfl, rfl, rfl⟩ := w22
      rcases L58 rfl t5 A2 hk _ t24 with hf | ⟨K99, x0, X5⟩ | hfast
      · rcases H59 (TD := mkD T) A2 t24 hf with hc | hc | hc
        · exact f8 J7 _ _ m6 hc i6
        · exact C4 J7 _ _ rfl t5 j4 hc i6
        · exact l3 J7 _ _ rfl t5 j4 hc i6
      · refine m47 (T := T) rfl t5 j4 m6 (fun e2 g25 U67 => T2 e2 (T96 g25) ?_) X5 i6
        rw [U67]
        simp only at N6 ⊢
        omega
      · exact hfast j4 m6 i6
    rcases D71 b4 J7 T U8 with h1 | ⟨t', S', rfl, F1, z6⟩ | ⟨b', S', rfl, F1, z6⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact P89 this
    · obtain ⟨c, hc, u8⟩ := f69 K1 F1
      refine a93 c b t' ?_ (by omega) (by show Y4 b4 J7 T c.toFinset b t'; rw [u8]; exact z6)
      unfold Q8
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, u8⟩ := j90 K1 F1
      refine a93 c b' t ?_ (by omega) (by show Y4 b4 J7 T c.toFinset b' t; rw [u8]; exact z6)
      unfold Q8
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem H67 (T B : Nat) (d9 : T < 2 ^ 64) (i2 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (M7 : T ∉ s7)
    (X : List (List (List (G5 × Nat)))) (R3 : List (List (List G5))) (a9 : R3 = l8 X) (Q0 : Nat)
    (V0 : X.all (fun i7 => i7.all (fun T3 => T3.all (Y0 T R3 Q0))) = true) (y1 : Nat)
    (q0 : K2 (mkD T) ((M6 X).map Prod.fst) (L0 B) y1 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst a9
  have I9 := C12 _ X V0
  intro s hs
  by_contra N6
  obtain ⟨t3, o, hg, I45, I4, V17⟩ := N91 T s d9 hs
  obtain ⟨L, X0, s98, w5, z1⟩ := g71 T i2.1 t3 o hg I4
  obtain ⟨o9, a8, hle, hlast⟩ := normalize T i2 L X0 w5 z1
  rcases hlast with ⟨_, i99⟩ | hlast
  · exact M7 i99
  have U8 := C9 T o9 s7 a8 A5 (Or.inr hlast)
  have hsum := i9 o9
  have S2 := e11 b4 J7 T U8 (B - N1 o9) (by omega)
  have F9 : ((s7.filter (B3 T o9)), B - N1 o9, N1 o9) ∈ C5 B :=
    List.mem_flatMap.2 ⟨_, a5 _ s7, List.mem_map.2 ⟨N1 o9, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← i55] at F9
  obtain ⟨⟨R, b', t'⟩, hk, Y3⟩ := List.mem_map.1 F9
  simp only [Prod.mk.injEq] at Y3
  obtain ⟨e1, rfl, rfl⟩ := Y3
  obtain ⟨H, X5⟩ := w2 _ _ _ _ q0 _ hk
  have C2 := I93 (T := T) rfl (S3 d9) (Q30 hk) (h20 hk)
    (fun e he _ => r13 T d9 X Q0 I9 e he) X5
  rw [e1] at C2
  exact C2 S2
end J9
namespace W42
open N0 T4 f9 o5 z9 J9
open PEqualNP.CircuitLowerBounds in
theorem W18 (g : w3) : (P9 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem J28 (g : w3) : C3 (P9 g) = C3 g := by
 unfold C3
 rw [W18]
theorem o2 (T : Nat) : ∀ (L : List w3) (C : List Nat), N1 (N5 T C L) ≤ N1 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [l7]
      have h1 := o2 T L C
      have h2 := o2 T L (C ++ [d5 g])
      split
      · show _ ≤ cond (C3 g) 1 0 + N1 L
        cases C3 g <;> simp only [cond] <;> omega
      · split
        · show cond (C3 (P9 g)) 1 0 + N1 _ ≤ cond (C3 g) 1 0 + N1 L
          rw [J28]
          omega
        · show _ ≤ cond (C3 g) 1 0 + N1 L
          cases C3 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem u87 : ∀ (t3 : List Gate) (w : List Nat) (o : Nat),
    N1 (u4 w t3) = PEqualNP.NotBracket.notCount ⟨t3, o⟩
  | [], _, _ => rfl
  | g :: t3, w, o => by
      have T2 := u87 t3 (L7 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at T2 ⊢
      show cond (C3 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + N1 (u4 (L7 w g) t3) = _
      rw [T2]
      obtain ⟨op, Z2⟩ := g
      cases op <;> simp [C3] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem v76 (T : Nat) (d9 : T < 2 ^ 64) (C : Circuit) (D9 : PEqualNP.MetaComplexity.FanInTwo C)
    (B0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, v7 g.op ∧ g.inputs.length ≤ 2) ∧ (t6 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ t6 C.gates, v < 2 ^ 64 := by
  have j9 : ∀ g ∈ C.gates, v7 g.op := by
    intro g hg
    have := (D9 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have N6 := (d0 0 (by decide) C.gates s7 _ j9 rfl A5).2
  refine ⟨fun g hg => ⟨j9 g hg, (D9 g hg).2⟩, ?_, N6⟩
  apply d8 _ _ (G8 _ N6 _) d9
  intro p hp
  have hw := (d0 p hp C.gates s7 (x4 p) j9 (E88 p hp) A5).1
  have he : C.eval (x4 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    B0 (fun i : Fin 6 => p.testBit i)
  rw [M79 p hp] at he
  rw [← he, E0]
  show _ = (C.wires (x4 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem C17 (T B I6 : Nat) (d9 : T < 2 ^ 64) (i2 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (M7 : T ∉ s7)
  (X : List (List (List (G5 × Nat)))) (R3 : List (List (List G5))) (a9 : R3 = l8 X) (Q0 : Nat)
  (V0 : X.all (fun i7 => i7.all (fun T3 => T3.all (Y0 T R3 Q0))) = true) (y1 : Nat)
  (q0 : K2 (mkD T) ((M6 X).map Prod.fst) ((L0 B).filter (fun k => Nat.ble k.2.2 I6)) y1 = true)
  (C : Circuit) (D9 : PEqualNP.MetaComplexity.FanInTwo C) (W7 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ I6)
  (B0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst a9
 have I9 := C12 _ X V0
 obtain ⟨hg, I4, _⟩ := v76 T d9 C D9 B0
 obtain ⟨h1, h2, R4, S0⟩ := X2 C.gates s7
 have w5 : ∀ g ∈ u4 s7 C.gates, v7 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨p8, g8, e1, e2⟩ := S0 g hg'
  rw [e1, e2]; exact hg p8 g8
 have z1 : T ∈ s7 ++ k3 (u4 s7 C.gates) := by
  rw [h2]
  rw [t6, List.getD_eq_getElem?_getD] at I4
  cases h : (C.gates.foldl L7 s7)[C.output]? with
  | none => rw [h] at I4; exact absurd I4.symm i2.1
  | some v => rw [h] at I4; subst I4; exact List.mem_of_getElem? h
 have B6 : ∀ x ∈ s7, L4 s7 x := fun x hx => Or.inl hx
 have a8 := G6 T (u4 s7 C.gates) s7 s7 s7 h1 B6 w5 A5 (fun x hx => hx) (fun x hx _ => hx)
 have hle := M8 T (u4 s7 C.gates) s7
 have f7 := o2 T (u4 s7 C.gates) s7
 rw [u87 C.gates s7 C.output] at f7
 have hlast : (k3 (N5 T s7 (u4 s7 C.gates))).getLast? = some T := by
  by_cases he : N5 T s7 (u4 s7 C.gates) = []
  ·exact absurd (u6 T i2.1 i2.2 _ s7 s7 h1 B6 z1 he) M7
  ·exact T7 T _ s7 he
 have t49 : C.size = C.gates.length := rfl
 have d53 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ I6 := hnot
 generalize N5 T s7 (u4 s7 C.gates) = o9 at a8 hle f7 hlast
 have U8 := C9 T o9 s7 a8 A5 (Or.inr hlast)
 have hsum := i9 o9
 have S2 := e11 b4 J7 T U8 (B - N1 o9) (by omega)
 have F9 : ((s7.filter (B3 T o9)), B - N1 o9, N1 o9) ∈ C5 B :=
  List.mem_flatMap.2 ⟨_, a5 _ s7, List.mem_map.2 ⟨N1 o9, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← i55] at F9
 obtain ⟨⟨R, b', t'⟩, hk, Y3⟩ := List.mem_map.1 F9
 simp only [Prod.mk.injEq] at Y3
 obtain ⟨e1, rfl, rfl⟩ := Y3
 have j27 : (R, B - N1 o9, N1 o9) ∈ (L0 B).filter (fun k => Nat.ble k.2.2 I6) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (N1 o9) I6 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, X5⟩ := w2 _ _ _ _ q0 _ j27
 have C2 := I93 (T := T) rfl (S3 d9) (Q30 hk) (h20 hk)
  (fun e he _ => r13 T d9 X Q0 I9 e he) X5
 rw [e1] at C2
 exact C2 S2
end W42
namespace U
open N0 T4 f9 o5 z9 J9 W42
def T : Nat := 4557377015949495871
def B : Nat := 12
def I6 : Nat := 2
def Q0 : Nat := 11
def W : List (List (List Nat)) := [[[0xf3f0f3f0f3f0f3f, 0x1f3f1f3f1f3f1f3f, 0x8800880088008800, 0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00, 0xaa88aa00aa88aa00, 0xaa88aa88aa88aa88], [0xaaa0aaa0aaa0aaa0, 0xaaaa0000aaaa0000, 0xaaaaaa00aaaaaa00, 0xaaaaaaaa00000000, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000, 0xc0c0c0c0c0c0c0c0], [0xcc000000cc000000, 0xcc008800cc008800, 0xcc00cc0000000000, 0xcc00cc00cc00cc00, 0xcc88cc88cc00cc00, 0xcc88cc88cc88cc88, 0xccc0ccc0cc00cc00, 0xccc0ccc0ccc0ccc0], [0xcccc000000000000, 0xcccc0000cccc0000, 0xcccc888800000000, 0xcccc8888cccc8888, 0xccccc0c0ccccc0c0, 0xcccccc0000000000, 0xcccccc00cc00cc00, 0xcccccc00cccccc00], [0xcccccccc00000000, 0xcccccccccc00cc00, 0xcccccccccccc0000, 0xcccccccccccccc00, 0xcccccccccccccccc, 0xe000e000e000e000, 0xe0c0e0c0e0c0e0c0, 0xe0e0e0e0e0e0e0e0], [0xeaaaeaaaeaaaeaaa, 0xeaeaeaeaeaeaeaea, 0xec00ec00ec00ec00, 0xecececececececec, 0xee000000ee000000, 0xee00aa00ee00aa00, 0xee00cc00ee00cc00, 0xee00ee0000000000], [0xee00ee00cc00cc00, 0xee00ee00ee00ee00, 0xeeaaaaaaeeaaaaaa, 0xeeaaeeaaaaaaaaaa, 0xeeaaeeaacc00cc00, 0xeeaaeeaaee00ee00, 0xeeaaeeaaeeaaeeaa, 0xeeccaa00eeccaa00], [0xeecceecc00000000, 0xeecceeccee00ee00, 0xeecceecceecceecc, 0xeee0eee0ee00ee00, 0xeee0eee0eee0eee0, 0xeeeaeeeaeeeaeeea, 0xeeeceeeceeeceeec, 0xeeee000000000000]],
 [[0xeeee0000eeee0000, 0xeeeeaaaaeeeeaaaa, 0xeeeecccceeeecccc, 0xeeeeee00ee00ee00, 0xeeeeee00eeeeee00, 0xeeeeeeaaeeeeeeaa, 0xeeeeeecceeeeeecc, 0xeeeeeeee00000000], [0xeeeeeeeeaaaaaaaa, 0xeeeeeeeecccccccc, 0xeeeeeeeeee00ee00, 0xeeeeeeeeeeaaeeaa, 0xeeeeeeeeeecceecc, 0xeeeeeeeeeeeeee00, 0xeeeeeeeeeeeeeeee, 0xf000f000f000f000], [0xf0c0f0c0f0c0f0c0, 0xf0e0f0e0f0e0f0e0, 0xf0f00000f0f00000, 0xf0f0e0e0f0f0e0e0, 0xf0f0f0f000000000, 0xf0f0f0f0e0e0e0e0, 0xf0f0f0f0f0f0f0f0, 0xfa00fa00fa00fa00], [0xfaaafaaafaaafaaa, 0xfaf0faf0faf0faf0, 0xfafaaaaafafaaaaa, 0xfafafafaaaaaaaaa, 0xfafafafafafafafa, 0xfc00cc00fc00cc00, 0xfc00fc00cc00cc00, 0xfc00fc00fc00fc00], [0xfcccfcccfcccfccc, 0xfcf0fcf0cc00cc00, 0xfcf0fcf0fcf0fcf0, 0xfcfc0000fcfc0000, 0xfcfcccccfcfccccc, 0xfcfcf0f0fcfcf0f0, 0xfcfcfcfc00000000, 0xfcfcfcfccccccccc], [0xfcfcfcfcfc00fc00, 0xfcfcfcfcfcfcfcfc, 0xfe00ee00fe00ee00, 0xfe00fe00ee00ee00, 0xfe00fe00fe00fe00, 0xfeaafeaafeaafeaa, 0xfeccfeccfeccfecc, 0xfeeefeeefeeefeee], [0xfef0fef0ee00ee00, 0xfef0fef0fef0fef0, 0xfefafefafefafefa, 0xfefcfefcfefcfefc, 0xfefeeeeefefeeeee, 0xfefefefe00000000, 0xfefefefeeeeeeeee, 0xfefefefefe00fe00], [0xfefefefefefefefe, 0xff00000000000000, 0xff000000ff000000, 0xff00aa00ff00aa00, 0xff00cc00cc00cc00, 0xff00cc00ff000000, 0xff00cc00ff00cc00, 0xff00ee00ee00ee00]],
 [[0xff00ee00ff00aa00, 0xff00ee00ff00ee00, 0xff00f000ff00f000, 0xff00fa00ff00fa00, 0xff00fc00ff00fc00, 0xff00fe00ff00fe00, 0xff00ff0000000000, 0xff00ff00cc00cc00], [0xff00ff00ee00ee00, 0xff00ff00ff000000, 0xff00ff00ff00ff00, 0xff88ff88ff88ff88, 0xffaaaaaaffaaaaaa, 0xffaaeeaaffaaeeaa, 0xffaaff00ffaaff00, 0xffaaffaaff00ff00], [0xffaaffaaffaaffaa, 0xffc0ffc0ffc0ffc0, 0xffcc000000000000, 0xffcc0000ff000000, 0xffcc0000ffcc0000, 0xffccaa88ff00aa00, 0xffccaa88ffccaa88, 0xffccccccff000000], [0xffccccccffcccccc, 0xffcceeccff00aa00, 0xffcceeccffcceecc, 0xffccff0000000000, 0xffccff00ffccff00, 0xffccff88ffccff88, 0xffccffc0ffccffc0, 0xffccffcc00000000], [0xffccffcccccccccc, 0xffccffccff00ff00, 0xffccffccffccff00, 0xffccffccffccffcc, 0xffee0000ff000000, 0xffee0000ffee0000, 0xffeeaaaaffeeaaaa, 0xffeeeeeeffeeeeee], [0xffeeff00ffeeff00, 0xffeeffee00000000, 0xffeeffeeff00ff00, 0xffeeffeeffeeffee, 0xfff00000fff00000, 0xfff0ccc0fff0ccc0, 0xfff0ff00fff0ff00, 0xfff0fff0ff00ff00], [0xfff0fff0fff0fff0, 0xfffcff00fffcff00, 0xffff000000000000, 0xffff0000cccc0000, 0xffff0000ff000000, 0xffff0000ffff0000, 0xffffaa00ff00aa00, 0xffffaa00ffffaa00], [0xffffaa88ffffaa88, 0xffffaaaa00000000, 0xffffaaaaaaaaaaaa, 0xffffaaaaff00aa00, 0xffffaaaaffaaaaaa, 0xffffaaaaffffaa00, 0xffffaaaaffffaaaa, 0xffffcc0000000000]],
 [[0xffffcc00cc00cc00, 0xffffcc00ffff0000, 0xffffcc00ffffcc00, 0xffffcccc00000000, 0xffffcccccccccccc, 0xffffccccff00cc00, 0xffffccccffcccccc, 0xffffccccffff0000], [0xffffccccffffcc00, 0xffffccccffffcccc, 0xffffee0000000000, 0xffffee00ee00ee00, 0xffffee00ffffee00, 0xffffeeaaffffeeaa, 0xffffeeccffffeecc, 0xffffeeee00000000], [0xffffeeeeeeeeeeee, 0xffffeeeeff00ee00, 0xffffeeeeffeeeeee, 0xffffeeeeffffaaaa, 0xffffeeeeffffee00, 0xffffeeeeffffeeee, 0xfffff0f000000000, 0xfffff0f0fffff0f0], [0xfffffafafffffafa, 0xfffffcfcfffffcfc, 0xfffffefefffffefe, 0xffffff0000000000, 0xffffff00ff00ff00, 0xffffff00ffccff00, 0xffffff00ffffff00, 0xffffffccffccffcc], [0xffffffccffffff00, 0xffffffccffffffcc, 0xffffffff00000000, 0xffffffffaaaaaaaa, 0xffffffffcc00cc00, 0xffffffffcccc0000, 0xffffffffcccccccc, 0xffffffffee00ee00], [0xffffffffeeeeeeee, 0xfffffffff0f0f0f0, 0xffffffffff000000, 0xffffffffff00ff00, 0xffffffffffff0000, 0xffffffffffffff00]]]
def Z0 : Nat := 8
def h29 := Q3 W Z0 8 0x207a13a13c13c13a13c13a13a13a1399509d09c213a13a13a13a1399509d09c03642742740f80f40f40f6db6db6db6df15ac8c52b271213b80dfc4f09d13a2744f03d23b6db6db6df15ac8ab189213300564c3ac3b47ac3ac3cc3cc3b43ac3d43b43b43b43ac3ac3b47b07947ac3804cc1ed0eb0eb0f30f51eb0eb0eb0ed1ed0ed1eb0ec1e00f30b0ed1eb0ed1f30f51eb0ed1eb0e0072c3b47b43b47ac3b47b6db6db6db7c56b14ac481a0652e05bd40ed40ea076140ea07903a81d01ea07503a81d40ea075038503a81cc5503a81d40ea07503a81db503a81d40ea0750398aa07503968db6db6db6db7c56b14ac48261a06510044923923b07a23923c23c23923923923923923a23923923b23923b23923923a23802c48ec8e48ec8ea0e48ec1f08f20ea0ea0e48ec0e48ec8e48ec8e48f48e48ec8e88e003123b23923b23923b23b6db6db6db7c56b14ac9c480650e05a941e11e11d11d41d41d41d11d11e11d11d11d11cb888e88e88e88e88e654476db6db6db6f8ad62958c4900c9dc058f1c31d31c31d31c31d31c31d31c31e31c31d31c31c31c31e31c31c31e11c31c31d31d11d13c31d11c31c31d31e11c31c31d31d21cc50c7487690e88e18e18e18f18e18e18e98e18e98e98e6d0c70c74c76111d13c31d21c0060c76db6db6db6f8ad62e29589034a1c0d0243a13a13c13c13a13c13a13a13a13a13a13a13a1399509d09cb884e84e90e90e90edb6db6db6dbe2b58b8a564e24277017e
def t89 := Q3 W Z0 8 0x90f04e84e84f04f04e84e84e84e84e84e84e84e84e84e6c4274274274874874874876db6db6db6df15ac52fab271213b80c0c8788748748748701b921e21d21d21e21d21d21cca90e81e90e90e81ec243b6db6db6db7c56b14d2ac62484ee02c52790e49e1392730f21cc3b6db6db6ddac5332b1892133005b49c93b0f44e49e13c2724e49d9392764e49c93a2701789392724e49c93a2748e49d87c2788e91d2392760edb6db6db7c56b14f0ac484ec036d23c2784e89d13a4748e91db6db6db6f8ad629b1589099802de81d81d83d03d81e81e03d81d81d81e83d81d81d81d83d81d81d83d81d83e81d81d03c04e60760f60760f60760f60760f607a07a0f607011903d81d83d860760f60760fa07a0f60760f40f00f981d83db6db6db6dbe2b58a564e240f28702ea81f01f01e81f01e81e81e81e81f01e81e81e103d840f40fb2207a07c07a07a07a07806c81e81e81e6540f6db6db6db6f8ad62958c4903c9dc070a83a83a83c83c83b1503e03e41d41d41d03d41d41d41d41ec881e81e141d41d41e41d03db6db6db6dbe2b5a38a564e0f277018a
def j96 := Q3 W Z0 8 0x121da43a43a43a43a43b090e90f10e90e81e90edb6db6db6df15ac53c2b120993b8083487690e90e90e90e90ec243a43c43a43a07a43b6db6db6db7c56b149c4e48264ee020d923923923827923b048f40f40e48e48e09f40f40f40edb6db6db6ddac52b2712100993b808f4874878876a0e90e90e90e90f544876121d41d21d21d21db6db6db6dbe2b5a38a564e1327701279850e50e44e44e44ec89c89c89c89c89c89c89c89c89c89ca1ca1ca1db6db6db6db7c9c56b14ac9c484ee02a741da83a83a83a83a07a83a83b0a0ea0e81ea0edb6db6db6df15ac52b27120813b808344e44ec1e90e44f10f10e44ec1e44ec1ec1e043113b07913d07913b07a4380fc44e44e44e44e44ec0e44e44ec1e44ec1e44e44e90e03b113b07b0780cc44ec1e44ec1e44ec1e90e44ec1e90f10e90e90ec0ec1ec36db6db6db7c56b14d2ac9c4850e061d2724e49d13e0f84e89c9392724e49d13a2724ec9c9392724e03712764e89f1392764e49d9392730e61cc398744f83d13b076db6db6dbb58a66564e2427601ed
def j33 := Q3 W Z0 8 0x8922488788703da21e21d5920f20ea589221e21e21d4b10f10e221e41c948900ee8876241db6db6db6dbe2b5a38a564e192770194b002a36db6faf8ad68d59386499c01ba9c5392714e29c53ea0a714e05392790edb6db6db76b4714ac9c304cc01c320ea0e06f283a83c83b90740f50790740f40f40f507507035941c0ce907507507031941c0be40f02d941d41c0ae5079075070299850740f507027941cc590753141c09640f33141cc56db6db6db6f8ad6295938904ca1c0adf90750750790750750740f9075076141d41e41e41d03e41db6db6db6dbb5b28a564e2413277012aca1ca1ca1c23e81ca1d8a0728728708fa07a07a076db6db6db6ed62959391c904c9dc044a87287287650e41e50e50ec143943c43943907943b6db6db6db7c5ab6b14ac48264ee022341e41e41d03d41d41d41c283a83d5141d41e41d41d03d41db6db6db6dbe2b58a56312413277012d
def y24 := Q3 W Z0 8 0x19c33aab0ce19c33f20676033c2784eca38651ddad1c52710000b3006b670ce5a19c33867019c338a714e19d23a476db6db6dbd5b5a38a562026600eba714e29d34538a724e49dd0538a714e05392714f21e43b6db6db6ddad1c52b1d10133008ae70ce19c33867d40ce19c1270cf11e23b6db6db6ddad1c53c2b101330070670ce19c33867d40ce19c1270cf11e23b6db6db6ddad1c52713901330070538a724e29c538a7d414e29c0a724f21db6db6db6f1e8e2959388099803864808350790f21e43ea48790e243d079248790edb6db6db76b4742ac9c404cc01f3b6dbb5a393564e20256004d
def C33 := Q3 W Z0 8 0xdb6ddada51ab271012b0026ca36db6f8ad68de959388099c01864e24e24e8d1271272272272689389389389393449c49f2824e44e24e24e24ec093913893c83c83b6db6db6db76b4714ac9c48404ee03534e29c15e14e29c15614e49c5392705181782f14e09b0a714e29c12e26f28a714ea56a014e093127047853822d21c0ee90e087487a0f21db6db6db6ed68e295938809d8085e9c939272d14e29cb4538a714e05392714ea1d43b6db6db6dd1ca452b2710133007fd38a724e29c538a714e29c5392714f140539b6db6db6ed68de959388099803b76db76b472eac9c404ac009b4e29d34538a714e29f90538a7029c938a790f21db6db13013e6dbb5a38a504e202660111
def Q32 := Q3 W Z0 8 0x143c2744f09d13a8790ea1d43b6db646036cdb7c56b14a062484cc01a913b84e89e13b44ed23f15ac51892000b300434474474478474474474474474e223c23a23a2384474474474472e283c83a23a23b5211d11db0db6db6db6df15ad1ab27189213b80ce670ce99c338674ce19d338678ce19c338670ce19c33a6714e19c538a744e19c538674cf09e23a470ce91c53b6db6db6df15ad1ab189213b00de44744744744766223c23c23b1511e11d11d11d11d11d11cca88e88e5c44750750732a23a23824d08e88ec283b6db6db6db7c56b4714f0ac484ee039d11d11d11d11d9888f08f08ec544784744744744744744732a23a2397111d41d41cca88e88e08f423a23b0a0edb6db6db6df15ad1c527139213b80e75890e90e90e121e24487487061921c176507487507487487487487487aa243a43848750789121d21d21d21db6db6db6dbe2b5a38a564e2027701c7bf2879230750ea1c28750ea1d83c9143a876db6db6dbebb5a3564e2026600ec
def F63 := Q3 W Z0 8 0x14e29c938a714e29f50538a7029c938a790f21db6db6db6ed68e2959388099803de472472472472473612392392399491e11e11d4a48e48e48e5c8472472872472872871a923923826d08e48ec143b6db6db6db7c5ab6b4714ac484ee03b321d21d21d21d8a90f10f10ec548788748750750732a43a43a43a4397121d41d21d21c12e8874876141db6db6db6dbe2b5a38a563a2427701b990ea1d87a8750f21e43b0750f21d83b0760ea1d43b0f50ec3e43a8750e0ef28761ec1d87a8750ec3d87b6a8790f43d43a872e28760ec3db6db6db6f8ad62958e8909d8085a8784f09d13a8750ea1db6db6db6f8ad62958c49099802b243a43a43a43839c90f10f10e0e3243a43c43c43a43a07a07837c81e81f10e81e90e90ea5887487487081e90e90edb6db6db6df15ad1c52b189213b80edc8744f09d13a2790ea1d43b6db6db6ddacfc52b1892133005c50f21e43a0f50ea1d07a876db6db6dbe2948a56312426600b7
def L88 := Q3 W Z0 8 0x11b143943943d319438287890a1e81ca1ca1cb850e50e50e50f40e50ec143943830c07b503b6db6db6db7d7c56b46ac9c484ee03297e8a06db6df15ada51ab27121338037443c4912388729221e41e2488788788788788788790705da24055a21e21f28d89076db6db6db6f8ad68de95938909dc05e643a43a43a43b1521e21e21d8a90f10e90e90e90e90e90e654874872e243a83a43a43828d10e90ec283b6db6d9440879b6f8ad68e294138909dc073213a13a13a13b1509e09e09d8a84ed09d09d09d09d09cca84eda13a13827d04e84ec35076d41da13f15ad1c52712000bb80c1c2750ec3d13a2784f09d13a2784f09d13a2744e89d87a2761f09d13a2706f913b0f44ec3d43a8761f09e43d0f50ea1d43b076db6cc50839b6f8ad6294138909d8080613a2761e89d13c2784e89d13b0f44ec3e13a2744e0db22744ec3d13c27a1e89d13a4744f09e23a4748e89d23b61ed13b07e2b58a4e240017601c6a38a38a3a5451c51c91c91caa28e28e28e28e551471471e0a3923c838a3c83c83b3241c51c51d824790790707f9b6db6db6dbb5a38a564e472427701d8
def x54 := Q3 W Z0 8 0x48e91e13c2748f09db6db6db6f8ad67158c490998028621d21c26e48731521ccc099825e487095a21d45093824648708f921e21e21c22e50748788790748731541c22631421640f40f487487081921c1f688748733121c1ee3141e648748707581ae069921c19e507065921d21c18e05b816648788703f921c0a66121d41c0466db6db6db6f8ad68e29593890a1c0ef243a43a43b1521e21e21e9890f10e90ea0ea0e6548748788748748748732a43a4397121d41d21e21e21c0ee4876141db6db6db6dbb5b2a38a564e2427701e6a1ca1ca1d8b10e50f10e50e60e60e6528728728728732c439439438f0a1cc1ca1e21e21c1fe28760c1db6db6db6dbb5a39f8a564e2427701b893927a1e89d13c27c612724e49c9392724e89c93b2724e49c93d2724e89c1ce24ec9c93b2744ea1d43927a1ea1d4392760edb6db6db76b3f14ac9c484ec03d713913913b30a1c89d91391391399489c89c89c89cca44e44e44e3c2272272878876db6db6db6df170dac52b271213b80bd50e50e50ec528728788728730730732943943943943994a1ca1ca1c7850e60e50e50e0af443943b060edb6db6db6df151ca452b271213b80dc48750ec3d43a8790f21d83a8790ec1d83b0750ea1d87a8761f21d43a87071943b0f60ec3d43a8761ea1e43a8750ea1d83b0f6db6db6dbe2948a564e2427601ef
def T48 := Q3 W Z0 8 0x1629036db6f8ad2295938906499c01ae90a8946db6df15ac52b25120c9338039c8920f20f20f01f22483c83ab241d880f90791241e41c483c83b1641db6db6db6dbe28a7a564e2419277014f91241e41e41e03e449076241e41c407c83c83a9641ca491029690790709fa41e41e03e41e41d4b20edb6db6db6df15ac52b18920c93b80d8c9c9392744e91f0392745e49c939270a5893a2f44e8bc9392724e07712724e89e83e1523a4748edb6db6db76b14ac9c48304ec032d2724e0bc93927049c93ea507a0edb6db6db76b14ac6248304cc0199124438991233221e21e21d8a143443c43888790789221e21e21e21d4b10f10e13f443c83c4910f10ee41db6db6db6dbe2b59c8a564e2427701c198288db6dbebe2b59c564e24267006c
def s88 := Q3 W Z0 8 0x93d2724ec3d43d1493c2784e49c9392724e49e13927a4e49d87927a4e49c93c270b5893d2724f49d4392761f09e43a8750e49d83b6db6db6de1dac52b271213b0100c13a43b48748782782782782748782782782782782736413c13c13a43b4874874876db6db6db6f8ad629f95938909dc05e69c539a714e29cc792714e29c9385cd09e138a714e29cd38a734e29c538a724e51c5398f84f11ca394714e61db6db6db6f8b56d62958909d807024784f09d13a4748e91db6db6db6f8ad62a05589099802b209ca1ca1c2d68272878278272e413c13c13c13c13c1399609e09e09ca1e21d82872876db6db6db6f8b26d62958c4909dc061213a8750f09d43c2784ea1d43a876db6db6dbc3b58a56312426600ce90720fa142c620f9079070ab883c83e41e81c83c83e41c83e85907a0f9079079070a9a41e83e81e83e41c83e85907a0f6241c0fe907907a07a0f907a0f20f316850a7a41c28e907025a41e83e81e83db6db6db6dbe2b58a564e241928702e8af8056c00f6490a42902866db6dbebe2b58a564e241927800bc
def V47 := Q3 W Z0 8 0x2a0b1481b6db76b42f4ac9c48404ce00eb482ca0f41e07d07a0e283d07d4a2507a0f41e83b6db6db6ddac52b1c9210133007f585481f41e838a0f41f528941e83d07a0edb6db6db76b42ac6248404cc01cd8f062c91d23a47c0e91f07a4748f41c30e48f83d23e0fa0e83e83821d41d23e0748f8548f83d23a47c1edb6db6db76b42ac9c48404ec03615288db6dbe0b5a1564e24202670069a808329098db6dbb5a193564e24202670080a42a40fa0f41c507a0fa944a0f41db6db6db6ed68558e49080998034a09cc3ca1cc3cc3c2fe82790f28730f287287827095a09c2f682782730728782730f82730f82782782782782728730f82730f30f0bba09cc3e09cc3e09e43e09e09c2de82730f82730f28728730f88790f60a1ca1ca1cc1db6db6db6dbe2c9b58a564e24287032a
def Z86 := Q3 W Z0 8 0x29c5382f05e29c53814e29f5053c8790f21db6db6db6ed629b158908099803b29c538a745e29c538a70db853a2748f81c538a714e08f0a714e89c53a2f48f83e43e1523a4748edb6db6db76b149c4e48404ec032b4e29c1782f14e29c0a714fa829e43c8790edb6db6db76b14624e48404cc01d92724e49d13a47c0e49d1792724e49c35e24e8bd13a2f24e49c93822c49c93a27a0f8548e91d23b6db6db6de3c52b27121013b00cb49c9382f24e49c12724fa941e83b6db6db6de3c52b18921013300664c0d383460cfa03e03e03e03e41e41e41e41c3369079079070cba41e03e41e41c1fe907907907043a41e44907907907120edb6db6db6ddad0c52b27121013b80fc450582c041898db6dbb5938a564e2420267008b8a02a51098db6dbdeb5a1564e24202670080
def B51 := Q3 W Z0 8 0x130450582c0539b6db76b2f14ac9c48404ce01194e29c3ae14e29c5392f24e4bc5392728e0bc538a714e09b0a714e49c5392f28ec3d43d14a394728edb6db6db7ab6b14ac48404ec03414e29c178a714e0538a72d14f21e43c876db6db6dbb58a8156242026600e189c89c89c89c89c11381781786dc44e44e05e05e44e44fa422722726913913d03d03d03d03b6db6db6db76b14ac9c6248404ee032f270e589392705e0bc179272692705ec505e49c9392762ad012724e0bc93871c4de524e49c35ea0e14b5070cba83c0fa0f41c336a0edb6db6db76b14ac6248404ec04114e29c53a8714ea1e88db6db6db7bd6aac6248404cc01512724e49c02f24e49c1782f24f41e83d07a0edb6db6db76b14ac7462404cc01e14e29c53a2f14e29c5386fc29d13a47c0e29c538a70498538a744e29d17a47c1f21f0a91d23a476db6db6dbb58a785624202760195
def r43 := Q3 W Z0 8 0x50e89ca889d138b113a2744ea1d43a876db6db6dbe2b58a56392426600df9392761e89c93b270fb83e624e49d9392724e49d1392724ec9c93b2724e49d1387bc49d9392764ea1c93b0f50e43d43a8724ec1db6db6db6f8ad6855938909d807fa6016491b6db7c5c16b42ac9c484ce00eb3058db6dbe2b5a193564e242670069a1d1395113a271622750ea1d43b6db6db6df15ad0ab1c921330064f9c1e322f45f83f07a2f0ed917a2f0e9839e45e1c322f0dd917a2f05b816602b917a2f45e1b360f0a783560c9b07e0fc1edb6db6db76b14ac9c484050c03cd893812722712712712726893893893872c24e44e24e24e24ec49e242518a24f12068cdb6db6db6def5ac52b27121013b80c1624e049c0bc0bc49c49c49c49c49c9a24e24e05e24e24e24e0ab09389393449c49e240cf83be251b6db6db6dbb58a7a564e242027701a7
def k42 := Q3 W Z0 8 0x4c260260b1b6db7c56b2f14ac9c484ce00fd3141d41d41ca440f50750750715103d41d41c283a838507507aa21922084ca0ea0ea0e6c50740f5075075070ff941db6db6db6dbe2b58a5631242027701e59392761e89c93c2784e49c9392724e49d1392724ec9c93b2724e49d13884c49d9392764ea1c93b0f84f21d43a8724ec1db6db6db6f8b1e295938909d8078a8784f09d13a8750ea1db6db6db6f8b1e2958c49099802b243a13a13a13b310c105909d09d09c081c203213a13a13a13a13a13a13a13a13a1387fc84e84e84e5c4274274874874874874876db6db6db6f8ad686295938909dc082260260b1b6db7c56b2714ac9c484ce00eb3098039246db6df16f5ad0ab2712133803f58db6dbe2b5a17a564e24267005f
def R53 := Q3 W Z0 8 0x143a43943943943a43943907943943a43907943943828720f2876db6db6db6f9b8ad62958c4909dc04ee4723491d83d41c46e24760f115844624760f24760f24724724760724760f24760f24760f24724750710d891d83c91d83d41d83d83c283907a83831ca0e48ec0e48ea650a217123b07a83883d4287ec48ec1e48ec1e48ec1edb6db6db6df15ac52b2712101438197cc119844e40f40f507507507117941d41d41d03d41d41c283a83a83830d22283a83a83a83b6db6db6db7d76b14ac9c48404ee03251416005f898db6dbb5b48a564e24202670085a41650781f41e838a0f41c51283d07a0f41db6db6db6ed6295928908099803ba612822701524408609886081cdb6db7c5bd6b14ac9c48404f00193141446db6df5ef5aab27121013380374c0a21282a005d8a443040610f84c6db6dbe2b58a7a564e242027800d7
def t37 := Q3 W Z0 8 0x91e13c2744e89d23a4748edb6db6db7c56b15024e484cc016f11e09d09d09d09c4ae427827427427084e84f04f04e84e84e84e88e88e88e88edb6db6db6df15ac52718939213b80b749e23c2724f09c9392728f11ca3b6db6db6ddac523989392133006642748e24f22744f09c49684e89d13c2752c2744e89e13c2744e3c44e89cd889d23a470dba13c4748e5c48e91cca91d23a0f6db6db6dbe2b58a31272427601eb89e23a2788e89d13c4748e91db6db6db6ed6ca28c49c90998030b0e61e1398784edb6db6db7c5bd6a624e484cc012b43987a43a87a43943987943987943890c50e50e90e90e50e61e60e61e60e50e90e60e60e60e50e61e50e61e50e50e61e50e61e90e50e50e23f143987983987943987987828748728728728730730f6db6db6db6f9b8ad629593890a1c0b8e43b684e84f04f04e84e84e84e84e84e84e84e84e84e90ed21d21db6db6db6dbe2b58a87564e242770142
def G14 := Q3 W Z0 8 0x4c13d891d9138137889c89c89c4ee2272272272272272272472472472476db6db6db6faf8ad629389c909dc056660260b1b6db7c56b69149c4e484ce00eb23a27322271622744e89d23a4748edb6db6db7c56b14944e484cc01a904e26418cc8304de704e20c82782782752c13c13c13892d04f04f0a413c23b6db6db6db6f8b7ad629389c909dc059e601246db6df5f16f5aa713921338037c13c18e09c1182641904f04f04f04f04e6c82782782782785211e11e11e11db6db6db6dbe2b58a7a4e27242770163a714e29d538a714e29c4ae14e89f07c2744e29c538a714e89d138a718e31c638c744f83d13a876db6db6dbb58a4e4727242760194a714e69c538a731e49c538a724e25f42784e29c538a714e29c9394714e63e13c4728e51c539876db6db6dbe2d5b58a27242760194
def G46 := Q3 W Z0 8 0x49e23c2724f09c9392728f11ca3b6db6db6ddac53ab62b12133006642748e29722744f09c52684e89d13c2752c2744e89e13c2744e3c44e89cd889d23a470dfa13c4748e5c48e91cca91d23a0f6db6db6dbe2b58a6c562427601eb89e23a2788e89d13c4748e91db6db6db6ed6ca29b15890998030b0e61e1398784edb6db6db7c5bd6ad8ac484cc012b13913b07a13913c13c13913b13913b13913d13913d13913b13a13b07913913b13913b13913913a138a2c44ec4ec4e089d89c89d89c89e89c89e89c89d89d09d83d81c89d83e09e81d81d03c89d83d81d83c89d83d81d83db6db6db6dbe2b58a564e2724287032981f04e84e84f04f04e84e84f04e84e84e109d09d09e09e09d09d09c213a13a139b109d03d03d03d03d03d03d03db6db6db6dbe2b58a5631272427701d8a4ec3c50613f99389cc26b32764e267327131a93b2712d84a664ec9e93d2764ec3d87b0f0dd987d0f06580b661ec3db6db6db6f8ad629389c90a18075a2744f11f0a49c93b2724e49d93927a1e49d13893c49c9392724e49d13a2748e91c93d0f48e91c93b076db6db6dbb5b28a4e272427601aa
def U27 := Q3 W Z0 8 0x24744e6444e2c44e89d13a4748e91db6db6db6f8ad629dd5890998035209c4c83199060adce09c41904f04f04ea5827827827149a09e09e148278476db6db6db6df16f5ac53c2b1213b80b3cc0248db6dbebe2deb5785624267006f827831c1382304c83209e09e09e09e09cd904f04f04f04f0a423c23c23c23b6db6db6db7c56b14f4f0ac484ee02c74e29c53aa714e29c538a7c29d13e0f84e89c538a714e29d13a2714e31c638c718e89f07a2750edb6db6db76b14f0eaac484ec03294e29cd38a714e63c938a714e49c54e84f09c538a714e29c5392728e29cc7c2788e51ca38a730edb6db6db7c5b56b14ac484ec032923c2784e89d13a4748e91db6db6db6f8ad62a15589099802de23c13a13a13a138a7c84f04e84e84e109d09e09e09d09d09d09d11d11d11d11db6db6db6dbe2b58a786c5624277016e
def L75 := Q3 W Z0 8 0xce19c33a670ce19c338b6c19c338670ce19d13e0f84e89d13a270ce31c638c744e91c63a27c1edb6db6db76b14f0ac8e484ec03279c338670cf21e13c2718e31e43b6db6db6ddac5362b23921330065487827427427427169909e09d09d09d09d09e09e09d09d09d21d21d21d21db6db6db6dbe2b58a78563124277015f93c8724f09c9398790e61db6db6db6ed629d558c49099802da93b0f165858e64e2bb0accc9d938abcc9c556a4ec9c54614d993b27a4f49d93b0f61ec3c38661f43c19e02f987b0f6db6db6dbe2b58a78562428601d689d13c47c292724ec9c9392764e49e8792744e29712724e49c9392744e89d23a4724f43d23a4724ec1db6db6db6ed6ca29e158909d806aa60b0c48ec89c0adc44e44e44e2bf113913913913913913923923923923b6db6db6db7d7c56b14f0ac484ee02b33013058db6dbe2b5b48a7856242670075
def V30 := Q3 W Z0 8 0x40f827427827427427084e84f04f04e81e81e81e81e81e81edb6db6db6df15ac52b18929213b809850790750750750717b941e41d41d41cb8a0e81e81e2f3283a83c83c83a07a07a83a83871d20ea0ea0e81ea0ea0e5c6db6db6db6f8ad62958e8c4909dc07869e83c2714e29e13987a0e61db6db6db6ed62958e0c49099803024784f09d13a2748f11d23a476db6db2305de6f8ad628c49890998035227709d13c27689d23a47e2b58a312401166008e89c89d83d09c89e09e09c89d89c89d89d89c5ce227627227a27227627427171889c89c89c89c89d09c89d89c89d89d89c5be227627227a2722762742716b889d89d89c243913b07c13c43a43a43913b03b6db6db6db7c56b14f0ac9c4850e05e72724e49d13e0f84e89c9392724e49d13a2724ec9c9392724e2d312764e89f1392764e49d9392730e61cc398744f83d13b076db6db6dbb58a75564e2427601ed90f04e84e84f04f04e84e84e84e84e84e84e2db213c13a13a13842742742736213a1383bc84e84e84e121d21d21d21db6db6db6dbe2b58a6c564e2427701e8
def Q52 := Q3 W Z0 8 0xa1d13c2744f09d13a8750ea1db6db6db6f2ad62958c490998030a8e51ca3c276db6db6dbe2deb5563124266008a98036db6f9f8b32d629589099c019a9c53cb0538a7960c3c29e13c270b9a13c273a0a714e29e538a714e29e538a784f11c53c9613c8f88f09e23c4788e29e43b6db6db6df1665ac52b1213b00f3cc1606db6df5f1665ac52b12133803640f827827827104e81e81f04f04e81f20f20f20f20edb6db6db6df15ac52b18961213b808c40f827427427827827427427427427427827827427427081e81e81e81e81e81edb6db6db6df15ac538ab189213b80b649c93b0f44e49e13c2724e49c93ab09392744e02f12724e49c9392744e3560e49d87c2721e83d0792761ec1c93b076db6db6dbe2b58a71562427601d3
def E24 := Q3 W Z0 8 0x103e09e09e09c207a07c13c138ced04f04f04ecc82782782736413a07a07a07a07a07b6db6db6db7c56b14aca462484ee030113c2744e91db6db6db6f8ad6b958c490998022e07a13a13c13c13c13a13a13882742742740f40f40f40f40f6db6db6db6f8ad6c22958c4909dc04c207c13a13a13842742782782782742742792a13a1380bc84e81e81e81e81e81e81edb6db6db6df15ac52b27989213b80bbc3083ca1c89c89c89c656227227227644e062e2272872872872872876db6db6db6f9f8ad62958c4909dc05376db6f9f8b7ad558c49099c016283a1394884ed09c09884e86283a13a13a83a83a83a83a83b6db6db6db7c56b14ac625e484ee025b04e4641831f41904f04e31b413c13c13c13c13c138c5c16413c13882782789209e21e21e21e21db6db6db6dbe2ccb58a56312427701a5
def P66 := Q3 W Z0 8 0x82783209e09c11852413c13c13c13c13d5209e09c2e682782789221e21e21e21e21db6db6db6dbe2b58a7a563124277017c861079079139139138a8c89c11391391385844e41e41e41e41e41edb6db6db6df4f15ac52b189213b80a2d07427251a1381a390c50742742742713109d09d09c6a64275075075075075076db6db6db6f8ad6295950c4909dc05b64784f09d13a2748e91d23b6db6db6df15ac5382b12133005bc13919060d2d06413c13c13c138d1d04f04e209e09d5904f04f04f12413c43c438d0d10f01f10edb6db6db6df16bdac52b189213b80d250f09d13c2744ea1d43a876db6db6dbd6b58a56312426600b7db6dbe2d7b58a54312426700588642784f09e13c9243c876db6db6dbe2b58a56311c26600b4
def U54 := Q3 W Z0 8 0x430130584c6db6df15ada452b18921338040487684e09443121d09d09d09d09c4c4274274274874874874874876db6db6db6f8ad62a1958c4909dc051609c8c8306e68306de15209e09c413c13c13c13c13c13c4904f10f10f10f10edb6db6db6df16f5ac52b189213b80b3d0e89e13c2744ea1d43a876db6db6dbdbb58a56312426600b798036db6faf8b7ad558c49099c019a139471b3a139471b18a394784f09e13c271958a3c2784f09e1394728e1cb4272e14784f11ca394788f21db6db6db6f8b7ad558c4909d806d28e89ca3b6db6db6def6ddaab1892133003fd1093a476db6db6dbdeb5b2563124266007f
def s83 := Q3 W Z0 8 0x1c18109d09d09d09d09d09d09d09d09d09d09d21e244274874876db6db6db6fb38ad62958c4909dc04ef230243a4392890e90e397243a07a43a07a43a43a4385890e90e393243a07a43a43a43a43a43a43b6db6db6db7c56b6514ac62484ee03532730e8c24e49c9849cc398730edb6db6db7c5b96aac62484cc01912728e2c24e49c939909392728e51ca3b6db6db6df165dac52b12133006f44e36322790e38b48744e89e07c8744e89d139b113c871c3a43a2752a2744ea1d43c870a594397143a8741ea1ccaa1db6db6db6ed6ca2958c4909d8076662874628750e83d43a8750edb6db6db7b96b64ac62484cc017b624748ec448e91d07a4748e91d23b6db6db6de5dad9452b1213300694306fe287644e06de227227227227187889ca1ca1ca1ca1ca1db6db6db6dbebe2b58a5631242770137
def f44 := Q3 W Z0 8 0x143c2784e89d43a8750edb6db6db7c54b14ac62484cc015943c2784e89d43a8750edb6db6db7c56b14a262484cc01593083ca1c89c89c89c7662272272272272272271d7991382272272272272872872872876db6db6db6f9f8ad6295938909dc061e481b6db7cfc5bd6aac9c484ce00cb43a272a22744e2c44e89d43a8750edb6db6db7c56b14ac94484cc01a903da07c13c13c13c13a07a07c13c13a07c83c83c83b6db6db6db7c56b14ac9c58484ee023141da83a83a83a83a07a83a83b0a0ea0f20ea0e81ea0edb6db6db6df15ac52b27120993b808f73e1cd871e1c186f61bb86d61af86b61ab869e19f866e199865e19386461898616183860617f847e10d839e0b782a607581a6031807601385f607980c66db6db6dbe2b58a5631242860247
def e21 := Q3 W Z0 8 0x89c89c89c7b6287227227044f04e44e44e44e3d7113913c13c13913913943943943943b6db6db6db7c5ab6b14ac62484ee030f43a2784e89e13a2750ea1d43b6db6db6de7dac52b1892133006150f09d13c2744ea1d43a876db6db6dbe2b58a53312426600b783209e09e09ca483079e8278271e5a09e09e09e09e09c413c13c13ab209e448279078279079076db6db6db6f8ad6295900c4909dc068a9e838a714f41cc3d0730edb6db6db76b14ac7e62484cc016b23a4784f09d23c276db6db6dbe2b5a856312426600a190e84e84e84e3c3213c13c138efd04e84e84e84e3bb413a13a43a43a43b6db6db6db7c56b5714ac62484ee02af21d13a2744f21d43a876db6db6dbb5a98a56312426600ad
def Z18 := Q3 W Z0 8 0x44e84e50e44e44e84e44e44e44e3fb34272272872872876db6db6db6fa38ad62958c4909dc04968784f09d13a8750ea1db6db6db6f8ad62954c49099802b2c50742742725109d09d0c507427427084e84e84ed09c21389884e84e84e3af213a83a83a83a83a83a83b6db6db6db7c56b14ac8e62484ee037b4e14e14e14e14e029c29c29c4aea078270a70a70a70a7827827287a072872876db6db6db6ed62959391cc4909dc05ae9c7d614e29c538a714e29e838f3d09d5909e13c2714e5c14e29d9829e138f9d09c5398730e3c30e61c47987a0e3e31872a9876db6db6dbb58a5647312427601f6a748e91e8829d23b6db6db6def5aab239892133004ed207213c27a0f09e13d07a0f41db6db6db6ed62959291c9099803264e49c1792724e093927d424f41e83d076db6db6dbb58a5631242026600e2
def v83 := Q3 W Z0 8 0x260a236db6faf8ad6a159389099c01b24e24ea1e24ea4e24ea4ea4e417093a93893c93c93904c84e24f04f04e24e24e24e24e24ea4e24ea4ea4e40f093a13893893a93893a93893a138f1d46012752712752748712750f8278874874871275076db6db6db6f8ad6ae29593890a1c0bc24e49e87a2744f09c9392724e49c9392744e49d9392724e49e9392744e3c312764e49d93a2750ea1c93d0f50ea1c93b076db6db6dbb5a98a564e2427601e29392761e89c93c2784e49c9392724e49d1392724ec9c93b2724e49d138efc49d9392764ea1c93b0f84f21d43a8724ec1db6db6db6f8a96295938909d8078a4e49d87a2724f09e1392724e49c9392744e49c93b2724ec9c9392744e3bb12764e49d93a8724ec3e13c8750ea1c93b076db6db6dbe2b58a514e2427601e2827507203909d09e09c8068274274278278274274274271ff909c7ee1f987de4271efa09c7a64271e389c084e2d72138a2c25b094c84e3b721399904ea2c138eac84e6621398aa0ea0e1d3413c83a83835ca0ea0e81ea0e62a838e9cdb6db6db6df15ac52b27189214381a6c279074274274279079071e7909d09c213a13a13893c84e84f20f20e84e84f20ea0ea0ea0edb6db6db6ddad9452b27189213b80ca419064138a9060fad04f04e209e09e09e09e09e09c4961d99c2904edb6db6db6dbe2deb5564e3124277014b
def X68 := Q3 W Z0 8 0x89c43c89c89c89c89c89c1139139139139b089e09e09c43c43c43c43db6db6db6dbe2d5b58a564f24277015089c89e8c21b889e09e09c856227227227227227827227227a3089e89e89c113c138f4c44f44e44f44e44f44e44e62d18427413908d04e3ab113d13913d13c83913d0b04f41f20f20f20e44f40f04f41f20f41edb6db6db6df15ac52b2720121438182c33021780984294841f36db6df5f15ac52b27201213c00584c0db6dbe2b48a564e40242670063a42a0b1b6db7c56b14ac9480484ce00e706413c13c13882782782783209d882782766413c8920f20f20edb6db6db6df1453d2b27201213b809d670ce19c338670ce19d338670ce19c79e0ce99c33a67a0f8544e89d1386728e51ca3a2748e51d13e0f6db6db6dbb58a564e3f2427601a783209c4c8319904f04f04ecc20f9c13882782783209e09e09e09d5904f04e3cb413c13c4904f10edb6db6db6dbe2b5a88a564e2427701ac
def a69 := Q3 W Z0 8 0x109d23916c89d13c27227a13a2744f09d5909d13a2784f09d13a2744e6c44e91d23875d09e23a472e24748e6548e91d07b6db6db6df15ac540ab1213b00f144f11d13c4744f11d23a476db6db6dbb5b28a81562426600b78270b20c3641904f04f04eac8308a68278272279c13882782782782782785209e11db6db6db6db7c5bdab6b14ac484ee02ff609206db6df5f16f6adaab12133803761cc398784edb6db6db7c5bd6b02ac484cc011506413c1904ee09c09816413c13c13c13c13c2908f08f08f08edb6db6db6df16adac53d2b1213b809b538a734e29c5398f24e29c53927221a13c2714e29c538a714e49ca38a731f09e2394728e29cc3b6db6db6df16adac5299213b00ca48f09e13a2744e91d23a476db6db6dbe2b58a81532426600b7
def v13 := Q3 W Z0 8 0x69cd391ed29cc791dc4731a734e467117c457112c69cd39a71558d3911d29e539a721f8c798f0ed8c7c8f07d80ce31e63db6db6db6f8b56d6295890a1807969c5398f14e49c8c624e29d13a2714e69c539a714e29c538a714e49ca38a731e89d2394728e29cc3b6db6db6deae7dac52b1213b00cfd392722d89392748f4514e29cd38a734e29c538a714e29c9392728e51c53a8f28e51c539876db6db6dbd5b5b28a562427601879389389391bc24e1611ac28ec49c093914c24e24e24e24e24e28e28e28e28edb6db6db6df5f16adac52b1213b80b2c9ca38b0939273212724e51ca39476db6db6dbe2d1b58a562426600d3b00b1b6db7c5ab6b6914ac484ce00d713913913918c48e44e44e209c89c89e09e09c89c89c89c8862272272472472472476db6db6db6f8b56d62a0558909dc05ee4744f09d13c2744e91d23a476db6db6dbcfb58a81562426600c2
def v64 := Q3 W Z0 8 0x4600e51036db6f7ad6a959391c9099c01e64e49c93a2748f81c93a2f24e49c938f8c49d17a2745e49c9392707f89392744e49d17a47c1f41f0a91d23a476db6db6dbb58a564e242027601c293993893993993924c24e24e61e44e24e24e64e44e48f413c13893893893993893993993922c24e24e24e44e24e64e24e64e64e487093c93c9381273272271ef849cc9c49cc9cc9c4c628712730f8278872872871273076db6db6db6f8b56d629593890a1c0c9a4e49d87a2724f09e1392724e49c9392744e49d9392764e49d9392724e89c7b624ec9c93b2750e49d87c2790ea1d4392760edb6db6db79f6b14ac9c484ec03db21e09d09d09e09e09d09d09d09d09d09c906427827827084e84e109d09d09cd884e84e0ef213a13a13897c90e90e90e90edb6db6db6df15ac540ab271213b80fb49c93b0f44e49e13c2724e49c9392724e89c9392764e49d9392724e89c7ae24ec9c93b2750e49d87c2790ea1d4392760edb6db6db7c56b14a69c484ec03c59c33920c19c338672ce19cb38670ce19c3386724ec3d1392724e49c338c718e31c9394718e49d87b6db6db6deadac52b239213b00cf670ce19e43c2784e31c63c876db6db6dbb58a8156472426600bf
def w89 := Q3 W Z0 8 0x90e84e84e84ecc130976684e096e4274274274274274274274274271d7909d09c213a13a43a43a43a43b6db6db6db7c56b5514ac9c484ee03773013058db6dbe2b5a48a564e242670075980491b6db7c5bd6b54ac9c484ce00df2bc4ab2674cf89f07a67243933a671f987de4ce2df267133933e0f213894ec4f89f13a4f49e10301ac93d27a4fc1e49b36db6db6ddac52b27239214300f160ce019c19c19c19c19cb80ce0ce0ce3eb033833833c18463320c24f819c51dc48db6db6db6def5ac52b27239213b80ba60ce019c19c19c19c19c19c19c19cb80ce0ce0ce0cf06218460a38a38a38a3c48db6db6db6ddac53d2b27239213b80b87094624fa09e09e09e09e09e09e09c7ce8278274e413c13c83c13b104f20f20f20f20edb6db6db6ddad5452b27239213b80c24607098db6dbb5a48a564e47242670073
def Q11 := Q3 W Z0 8 0x487704e84e84f04f04e84e84ed09c213a13a13a13a13a1383bc84e84e90e90e90e90edb6db6db6df15ac5442b271213b80c049c93b0f44e49e13c2724e49c9392724e89c9392764e49d9392724e89c7f624ec9c93b2750e49d87c2790ea1d4392760edb6db6db7c56b14aa9c484ec03c51393844ec1e84e4d3113b13932c4c3113b13913b13913913913a13913b627044ec4e44e44e84e3f7113b13913b13913a9844ec1e84e4bf113b13913b13913b13a83b07913b07a83907a83a83913b03a83b07913b07b6db6db6db7c56b14ac9c8e4850e0631c267898e4274274274274271f3909d09d09d09d41d09d09d41d41d41d41db6db6db6dbebb58a564e4724277015d8c0e131b6db76b6914ac9c8e484ce00e7c23098e004c9104c13096e6db6dbe2deb58a564e472427800bd8c1446db6df5ef5aab2723921338036f02184601310c2304c6db6dbe2b58a7a564e472427800ab
def z28 := Q3 W Z0 8 0x48f09e13a2748e91d23b6db6db6df15ac5352b12133005649c49d43c49d49c49d49c49d4c12727b909c49e09e09c49c49c49c49d09c9d6a30093893a93893a93893893a93893a93a9393cc24e84e337093a93893a93a83893a87c13887893a87a83a87a07a07893a83b6db6db6db7c56b6114ac9c4850e05f52712712712782782782712712712712712712712712736093c13893893893887887887b6db6db6db7c56b5914ac9c484ee03112724ec3d1392784f09c9392724e49c93a271a92724e49d5849c93a27077893b2724ec9d8392761f09c87a0f41e49d8392761ec1db6db6db6f8ad62958f0909d807fe09d81d83d09d09e09e09d09d09e09e09d09c9d62b0213b07a13b07c13a8b04ec1e84e84ec1e84e43f413a13a138ccc84ec1e84ec1e84ec1ec1e4e7213b07b03b03b07c13907a07a07b03b03b07b03b07b03b07b6db6db6db7c56b14ac9e9c4850e06130f42742742742792a13a13a13887887b6db6db6db7c56b61149e9c484ee01d92724ec3d1392784f09c9392764e49d9392724e89c05e24e49c9392724e89c93b2724ec9d2392761f09e23a4748e49d83b6db6db6df15ac537ab1213b00f149cc9c49d49c49c49cc3c49cc9c89c9be22712742742712732712732732726d849c49c49c49c49c89c49d99381273271271272271ff849cc9c49cc9ca1c49cc3d09d21ca1ca1c49cc1db6db6db6dbe8e2b58a564e2428702b7
def K70 := Q3 W Z0 8 0x93927a6146c49e13c2728789392724e49c93c2724e49e9849e9392724f09c68624f49c93d2790e49e8b09e43c8790e49d83b6db6db6df15ac52b270e13b00f6d17016144cdb6dbebe2b58a564e1c267007fdb6df15a452b270e12b0026edb6f8ad62959287095801361909e13c2784f2490edb6db6db7c514f4ac9c384cc015313913b07a07913c13c13913913913d13d13822782722760f22760f827283889d83c89c89d83c89e89c89c89e09c67e227a27227a27227a27a27281889e89d81c89d83e09e81e81d03c89d81d81d83c89d83db6db6db6dbe2b58a56524e2428702fd90e84e84f04f04e84ed09d09d09d09d09d09d09d09cd884e84e33b213a13a43a43a43b6db6db6db6f8ad6ba295938909dc061a4e49d87a2724f09e1392724ec9c93b2724e49d1393fc49c9392724e49d1392764e49d93a4724ec3e13c4748e91c93b076db6db6dbe2b58a74562427601e2
def k90 := Q3 W Z0 8 0x4c051736db6f8b5ed22959389099c01c630a4e02c2899b6db7c5af6b14ac94484ce011303e09d09d09e09e09d09d09d09d09d09d09d09d09d09cd884e84e84e81f10f10f10e81edb6db6db6df15ac5412b271213b80c5413c1904e523413c1904f04f04f04f04f04f12443c43943d10f01edb6db6db6df16bc53d2b271213b80a2624e24e52b148c24e24e24e24e24e347093893893983893b6db6db6db7c5af6b14a89c484ee02550c2939b6db7d7af6b14a89c484ce00e1b6dbd7b58a544a24256004ddb6dbe2d78a7a544e242670058
def G67 := Q3 W Z0 8 0x430148c262184609826218db6db7c56b14f4aca89c484f0017521d09d09e09e09dc13a13a13a13a13a13a13a13a13955c84e84e84e90e90e90e90edb6db6db6df15ad7c52b271213b80bd50f09e13a2744ea1d43a876db6db6dbe2b58a563b2426600b79392761e89c93c2784e49c93b2724ec9c9392744e54f12724e49c9392744e49d9392764e91c93b0f84f11d23a4724ec1db6db6db6f8ad629d958909d8078a4784f09d13a4748e91db6db6db6f8ad629ad589099802b24f24e24e66498547093893c98543093893c93c1394dd04f04e53309389394bc24f24f24e049e09c49c49e4c127927927155849e49c49e49c49c49e09c69e12792712792788712791449e49e21e43e43ca3e82788788788712730790f6db6db6db6f8b5ed629593890a1c0d424e49d87a2724f09e1392724e49c9392744e49d9392764e49d9392724e89c69624ec9c93b2750e49d87c2790ea1d4392760edb6db6db7ad6b14ac9c484ec03db308c230a7e01614ac0a76130a366db6dbebe2d7b58a564e2427800d1
def r21 := Q3 W Z0 8 0x4c2304c002c891b6db6fa78b7ad6295938909e002661804c1304c01636db6df4f15ac53d2b271213c004dc4e44ec1e84e573113959c55f113b627044e52f113913a13913a9844ec1e84e55b113b13913913b13913b13913913a138d5c44ec4e44ec4e44ec4ec4e553113b13a83913b07a83907a83a83913b03a83b07913b07b6db6db6db7c56b14aca89c4850e06255bc56321394aca0e84e84e84e56b213a13a13a13a13a13a83a83a83b6db6db6db7d76b14aca89c484ee0299188c0db6dbb5b48a56544e24267006d94293a23c2784f09e13c4788edb6db6db76b14aca894484cc01871856300260988609922218db6db7c5bd6b14aca89c484f0017918288db6dbebdeb556544e24267006d
def b50 := Q3 W Z0 8 0x113913913913913913d5209c89c89c89c89ca1db6db6db6dbe2de8a7a564e2427701058601304c6db6dbeae2b58a7a564e2427800849859314844e44e44ec89c89c89c89c89c89c89c89c89c89ca1ca1ca1ca1db6db6db6dbeae2b58a564e24277015c980982c6db6df15ada452b2712133803ac60988636db6df15ac53d3cab271213c0040413c1906413c13b827104e4605904f04f04f04f04f0a423c23c23c23b6db6db6db7c56b4f14f4ac484ee029d4e29d478a714ea9c53aa714f29d138a784f09c53a270b98538a714e29c53aa714ea9c53a2748e29d47c2788e91d238a750edb6db6db7c56b4f14ac484ec03d92753049cc3c49c49cc3c49cc9c89cc3c89c49cc9cafe2bd849d99381271271272271273271273271271273271273271271272271ad849cc9c49cc9c49cc3cc1cc3cc1c49cc3cc1c43cc1c83c49cc1db6db6db6dbe9e2b58a564e2428702e5
def p43 := Q3 W Z0 8 0x109da13a13c1884e84e84e84e90f12243a43b6db6db6db7d9c514f4ac9c484ee01f9189209859309886058db6db7c56b6514f4ac9c484f00159a1382d98b5e13109d09d09d09d09d09e0c42742742736213a13a13a43c4890e90e90edb6db6db6ddad9453d2b271213b80c14636db6f72d6c9e959389099c0186182c6db6ddada59452b27121338035c60026169c2636db6df5f15ac53d2b271213c004a4c26131b6db7c56b14f4ac94484ce00e50c2308c1304c6db6dbe2b58a867a564e242780095
def X20 := Q3 W Z0 8 0x15068db6dbe2deb5564e4a242670069a394728e51e4851ca3b6db6db6df16f5aab25121330054c60026488db6db7c5bd6b150cac9c484f0010d04e264194c830b9e704e209e09e0c82782782718da09e24827887704edb6db6db6df16f5ac52b221213b80a943009236db6faf8b7ad559109099c01c64e49e985c712784f09ce849c9392724e49e1392724f4c24f49c93c2784e0ef127a4e49e43927a2c2790f21e4392760f09e87c876db6db6dbe2b58a56442427601fe98098db6dbebe2b58a564424267006c8272df8b762db8b562d1a09d967c0b362cb8b1e314af62afa09ca6682782782782733209cc58272618956827225a09c8568278271afa09cb16330b0e8271d5a09c566827135a21c4460f1a09e21c2ae88708ba21e21cc5887025a21e03db6db6db6dbe2b58a7a564e242870358
def t14 := Q3 W Z0 8 0x8ca236db6f7b72d6c959389099c01aa611846098017dc5c70dbcdb6db7d7c5bd6b14ac9c484f0017318013118db6dbe2deb58a564a242670079985ef53197ac04c60bce2b18bc62ef8bb62638b9e229856e1379889c2636db6db6db7d7c5bd6aac9c484ee02af3013248db6dbe2dedcb5564e24267007598248db6dbebdedbb5564e24267006c860a236db6faf7ad6c959389099c01ba600db6dbebe2deb5564a242670066
def j14 := Q3 W Z0 8 0x22722760f4276c602eb8b4622753089d83c89d89c89c89c89c89d09c89d89c89d89c89c89d89c89d89c89c89d09c6f622762722762722762722762748722760f48720f48748748760f22760f2276076db6db6db6f8ad62a19593890a1c0b9209d4c30b8cc3098c168273038c062fd8be62eba09d967c0afe2b3a09d4c82731609e09e09e09e09c996257a09ccc8272e99452e5a09c8ae8278278271bb88061b5a09c576827139a21c4560f3a09c25688751609e21e21e21dc43c83b6db6db6db7c5bd6b14ac9c4850e06a330bd62f780591236db6df16f6ddac52b271213c004f41860f3427084e84e84e84e84eac83109d09d09c6ce427427427487891b6db6db6db7bdb76b14ac9c484ee02ad19246db6def6e6ddaab2712133803549c93b0f44f4c24f09e1392724e49c9392744e49c93b2724ec9c9392744e37312764e49d93a8724ec3e13c8750ea1c93b076db6db6dbdbb58a564e2427601eb982602f3817bc162192236db6df16f5ad9452b271213c005ae44e0bfe22722722722722736113913c1844e44e363113913913943c48db6db6db6dbdeb5b28a564e242770157
def w83 := Q3 W Z0 8 0xa404c16131b6db7c56b6914ac94484ce00ff30581b6db7d7c5a96b14ac484ce00d941d09cbbe4274274274271f3909c85e42742742742742713b909d09d09d9826207a13a13a13a13a83a83a83a83b6db6db6db7c56b14ac9c94484ee03b18bca1cc5644e89d985f7176c5a722744e56b14ec83d13a2744e89c7ce31395883d13a270779139b113a8750e22f2870ad94397143a8741ea1ccaa1db6db6db6f8ad6295928909d808ef6db6fb38ad62959289099c01625243c8790e2c90f21e43c0f90f21e43b6db6db6ddad9452b2512133006fc60b036db6f8b52d62959289099c01b683a83b50750750750750740f5075075076141d41d41d8a26283a83a83d3141d03d41db6db6db6dbe2b58a564e24212770182
def R98 := Q3 W Z0 8 0x2614810c130c7e131b6db6faf8ad6d2295938909e00292185af1182616bd4c1318980cae232988615bc53f09826133c46b10cc6530986c2146fe16184f611982be290a408d9b6db6db6dbe2b5b48a564e2427701e28c1636db6f8b72d6d159389099c01aac02c6db6df1695ada452b121338035cc2308c0c18bcdb6db7d9d7c56b14ac9c484f0012d30b5e2f3921d21d03d03d21d21d21d21cc5648748748748748740f4874874874876db6db6db6faed6ca295938909dc05df218c7e287644e0bc622722722722731d889c89ca1ca1ca1ca1ca1db6db6db6dbebe2b58a564a242770146db6dbede2b58a564a242670058
def G17 := Q3 W Z0 8 0x5ff19ed09f03c2784f09e13e0f84ea1ccee84f83e13c27c1f09f07c27c1f09f07a8750ea1e07a8784f83e13e076db6db6dbdcb5b2564e2427601c78c6db6dee5ada592b27121338030ca2874628750e83d43a8750edb6db6db7b96b64ac86484cc017d4e69c538a724e66f12724e91e8a29c539a714e69c538a714e29c5392724e51ca38a751e51ca38a730edb6db6db7a16b6514ac484ec035113c4744f11d13c4748e91db6db6db6ed6ca29fd589099802df3394c32f8cb63278a1cc9622766602fd8be62d5889ccc22733089c89cae62a1883c89c89c89ccc2273238c6e319889c89c9a6227239886e2272271c1889c58e22713f8a1cc52873118a1ca1c46e2870b18a1c23e28728720f6db6db6db6faf8ad629593890a1c0cd2603318c866db6dbedebe2b58a564e24278008a98098db6dbebe2b58a564d24267006c
def G82 := Q3 W Z0 8 0x143a272a22744e2c44e89d13a8750ea1db6db6db6f8ad629590c90998037e4e49d93a2744ec3cbde32b89392764e49c93a2744e49c93b2724e49cd2e24ec9d1392764e49d9398744ec3cc398730e83d13b076db6db6dbe2dcb5564e2427601fe939872a12724e4c24e61cc39876db6db6dbe2dcb556432426600c8a714e69c538a731e29cd38a724e29c53927347a13c2714e29c539a714e69c538a714e49ca38a731f09e2394728e29cc3b6db6db6df1685ac52b1213b00f0c8f09e13a2748e91d23b6db6db6df15ac53fab12133005660316dc68719fd43d93b27a1f43e87d0f64e47732764e67350f213993901c38f3271659938a0cc3d87b0fa1e14f04dc06f30f61edb6db6db76b6514ac9c4850c03fd185af17fc5b3243a43840f40f48740f40f487487487341921d21d21d21d21d21c71648740f4874874874874876db6db6db6f72d6ca295938909dc074e5243c8790e2c90f21e43c8781f21e43c876db6db6dbb5b28a56432426600ea
def E26 := Q3 W Z0 8 0x243c13a13a13a13c13a13a13a13a13c13c13a13a139b109d09cd884e84e90e90e84e90e90e90edb6db6db6df15ac52e2b189213b80cfc8e48ec1e88e48f08f08e48e48e48e48e48e88e48e48ec8e48ec8e48e48e88e6b7123b23923b23a83923b07c23c83a83a83923b03b07923b23923b23923d23923d23923b23a23b07923b07a83b07b6db6db6db7c56b14ac9c480850e05bd41e11e11d11d41d41d03d41d11d11e11e11d11d11c223a23a239b111d41d41db6db6db6dbe2b58a563124042770169d5e3538d163358c3e30d8b862c18aee2a58a1627d89de27189ae259892e23f887620d88161d185d6167851e143848e11d83d60c182ce09d80e602380566db6db6dbe2b58a564e24296024893b930093a93a139aac64f093a13a1396fc24ea4e24ea4e24e24e24e24e24e84e24ea4e24ea4e24e24f26093a93893893a138e7c24ea4e24ea4e24ea4e90ea1e90e24f22a13a87a43a43a43893a83b6db6db6db7d9c56b14ac9c4850e05c7063684e84f04f04e84e84e84e84e84e84e84e84e84e90e90e90e90edb6db6db6df15ac544ab271213b80a549d998121cc9612750f3038b76487a14d4634d849d43c49d43c49d43c49c49c49d43c49d43c49d41c49d43c49d43c49d43c49c49d43d43cd2612750f1274871cd849d43c49d43d21d43c49d43d21c43d21d43c49d43d21d21c49d41db6db6db6dbe2b5b28a564e24287034b89c89c89d9850e86164c44e44e44e0bde13089c89c89c89c89c89c89c89c89cd3e2272272272271cb889c89ca1ca1ca1ca1ca1db6db6db6dbe2dcb58a564e242770208
def G95 := Q3 W Z0 8 0x487827487827827487704f04e90f04f04f04f04e6c82782736da09e09d21e09d21db6db6db6db7c56b1d14ac9c484ee02f513c2744f09db6db6db6f8ad63958c490998022e4e24ea1e24ea4e24ea4e24ea4e24f24e84e24f04f04e24e24e24e24e24ea4e24ea4e24e84e24e24ea4e24ea4e24e24ea4e24ea4ea4e6d3093a139b3d46012752712752748712750f82788712752748750f50f090e90e24ea0edb6db6db6df15ac8452b2712143819bc9c93b0f44e49e13c2724e49c9392724e89c9392724ec9c9392744e0ef12764e49d4392761f09e43a8750e49d8392764ea1db6db6db6f8ad62958d8909d807b643a13a13a13c13c13a13a13c13a13a43a13a43a43a43b6db6db6db7c56b2114ac62484ee024308ea0ec1e88e88f08f08e88e88f08f08e88e88e88ec1e88ec1ec1ed544760f847a0f4472d111cd8e44760f44760f60f3aa83a83b07c23c83a83a83a83b03a23b07a23b07c23d07c23b07a23b07a23b07a83b07a83b07b6db6db6db7c56b14ac9c480a50e064141e11d11d11e11e11d11d11d41d41d41d41d11d11e11e11d11d11d41d41db6db6db6dbe2b58a56312405277015d89c89d83d09c89e09e09c89d89c89d89c89d89c89e89c89d89d09d83c89c89c89c89c89d09c89d89c89d89d89d9a44ec4e44f44e44ec4e84e6bf113b13b1380cc44ec4ec4e6d227627227627627090e44ec1f04f10e90e90e44ec4e90ec1ec1e089d81db6db6db6dbe2b58a5c564e242870388
def p65 := Q3 W Z0 8 0xa1e13c2744e89d43a8750edb6db6db7c56b14ac6a484cc016f2732712732732737b849c49cc3c89c49c49cc9c89cde68278271271271273271273271271271272271273271273273273689399399385dc24e64e64e6d127327127927927024e64e44e6ef0939938939939938f4a1c49cc3c49cc9ca1cc3cc3c413c43943943893983b6db6db6db7c57d6b14ac9c4850e07712724ec3d1392784f09c9392724e49c93a2724ec9c93b2724ec9c9392744e6eb12764e49d93a8724ec3e13c8750ea1c93b076db6db6dbb9b58a564e2427601ed90f04e84e84f04f04e84e84e84e84e84e9c427827827084e84e109d09d09cd884e84e5c427427427a6243a43a43a43b6db6db6db7c56b14f6ac9c484ee03cf139139139bac50e44e44e089e09c89c89c89c89c89c89cd844e44e5c8278272272272872272872872872876db6db6db6f8afad62958c4909dc071e8744f09d13c2744ea1d43a876db6db6dbb9b58a56312426600c291c91d83d41c91e11e11c91c91c91c91c91e11c91c91d83c91e91c91c91e11cdc6247a47247a4750724760f847907507507247607247a4724760f84736fa11d83c91e91c91e91e11d83d41d83db6db6db6dbe2b58a564e240928702d4a0f08f08f08ea0ea0ea0f08ea0f08f08e6db423c23c23c23c239b211e11d41db6db6db6dbe2b58a563124092770168
def r36 := Q3 W Z0 8 0x281da81d40ea0738d940f207503a81d40e80f4079c5ca07503b0a07503c81d40e80f503a81d40ea07503a81d40ea07503a81d40e140ea0733140ea07331b6db6db6db6f8ad6295938904c34a200993a073076281cc1cc1c43e81e81e81cc1cc1cc1cc1cc1cc1cc1cb860edb6db6db6ddac52b2392098693b80a5d076a0ea0ec283a83c83a83a07a83a83a83a83a83a83a839b141db6db6db6dbe2b58a2724130d277013f93993893a93893893987893993913987913893a13a138939938939938938938938938939138939938939939939b449c49d9938127327127127227387849cc9c49cc9c49cc9ca1cc3cc3c143893987a13a43943943893983b6db6db6db7c7c56b14ac9c4850e065713a13943913913a13913913913913913971a13913913943943943943b6db6db6db7c7c56b14ac62484ee02a123923b07a23923c83c83923923923923923a23923b247647247647247247447383891d91c91d91d41c91d83d41e41d41d41c91d81c91e83c91d83d11ce0624764724764724764750760f24760f6db6db6db6f8ad6295938902ca1c0b5e83c83b907447507507507907507447447088e88e88e88e88e6ff223a83a83b6db6db6db7c56b14ac6248164ee02cb21d09d09e09e09dc13a13a13a13a13a13a13a13a139bfc84e84e109d09d21d21d21d21db6db6db6dbe2b58f8a564e242770189
def e99 := Q3 W Z0 8 0x90f08e88e88f08f08e88e88e88e90e90e90e90e88e88e88f08e88e88e111d11d11cd888e88e5c4474474474876db6db6db6f8ad628c49c90349dc074a63ac769eb1d63cc798ed1d63d4768ed1da3ac758ed3d8794f58e71730f68eb1d63ac769eb1d63ac769ed1da7b4768e7373476db6db6dbe2b58a27240d28601f29392761e89c93c2784e49c93b2724ec9c9392744e73312724e49c9392744e91c93b0f84f11d23a4724ec1db6db6db6f8ad629389c909d806da4784f09d13a2748e91d23b6db6db6df15ac5189392133005bc8e48e48e88e90f80e48e89e48e89e48e89e48e72b123a27a23a27a27b9491c91c91ce4624724744724744f487c0fa07c1521d21d21c91d13c91d13c91d13c91d13c91d13c91d13c91d13d13c123a27923a27b6db6db6db76b14ac9c48401a50e0605239239238278279239238247247d2123923d03d03d03d03923923923923824724724724724726923923ad091c91c91c91db6db6db6dbb58a563124200d27701f5907483a41d20eca241e20f10761520f107483a81d40e62a41d20e9074d120f107483a41cb4483a41cc5483a41d20e5a241d40ea07a5120e907391a20e9076140e907483a41d20e90748399890748398a907483a41d20e90761b6db6db6db6f8ad68e2959389034a200d0a8e28e48e28e28e28fa4147147028e48e28f20f20e28e28e28e28e28e051c51c51c51c51c51db6db6db6dbb5a38a564e200d277019a
def i58 := Q3 W Z0 8 0x852140d1c4908ee11e21e11e11c423c23c23c23c23c23c23c23c43b6db6db6db7c5bd6aac62481a4ee028f41da83a83b0a0ea0f20ea0e81ea0ea0ea0ea0ea0ea0ea0e6c5076db6db6db6f8ad62958904c349dc04fe83c13a13a13a13c13a13a1384274274274278278274274275075074275075075076db6db6db6f8ad62958d8c4909dc05e283c13a13a13a139d3c84f04e84e84e109d09d09ce664274278278274274275075075075076db6db6db6f8ad6295938c4909dc06529e83c2714e29e13987a0e61db6db6db6ed629591cc49099803024724760f4472478478472476472476476476a923b23923d23923b23a239d1c48e48e48e48e48e88e90e48ec1f08f10e90e90e48ec0e48ec8e48ec8e48ec8e48f48e48ec8e48ec8e48ec8e48ec8e48ec8e48ec1edb6db6db6df15ac53c2b12069438185c87847447447847847447447447487487487487447447447447447447088e88e88e6c4474472e223a23a23a23b6db6db6db7c56b14d8ac481a4ee03a523923b07a23923c23c23923b23923b23b23b5491d91c91e91c91d91d11ce7e24724724724724744748724760f847887487487247607247647247647247647247a4724764744760f24764724764748760f61b6db6db6dbe2b58a4e27240d28702f9
def t30 := Q3 W Z0 8 0xe39c758eb1f23e4738f51f27d47a8f91ea3a8f49f51ce3651f91d47d47c9e71d679c738e71d67ac759e71ce3acfa8eb1cef6a8edb6db6db76b14ac8e481a50c03f79c338670ce19c338674ce19c338673a7833a670ce99c33a27c1f09d13a2744e19ca394728e89d2394744f83db6db6db6ed62959391c909d806fe8e68e28e68e68ed514714730f2471471473472473b9a11e11c51c51c51cd1c51cd1cd1cea28e28e28e48e50e28e61f08f10e50e50e28e60e28e68e28e68e28e68e28f28e28e68e48e61e28e68e28e68e28e68f08e61edb6db6db6df16adac52b1206943818fc87847447447847847447447487487487487447447447847447447088e88e88e6c4474472e223a23a23c23b6db6db6db7c56b1502ac481a4ee038d40f047423a11d08e76b211e08e847423968847423a11ce7e423a11e08f047423a11d40ea07503a81d08e847423c11d08e84727108e847423a11d08e66211d08e62a81d86db6db6db6dbe2b58a564e31240d2880299a3d03c238a38a38a38a3c23c23983d039839838a38a38a38a381471471471478471471472e0a38a38f051cc1db6db6db6dbb58a564731240d27701d08475073b1911d11e11cebe8474474478478474474474472d111cb484755211d3444735111cd4507507395a11e41d41cd450750740f50731541ceb6447387911ce0e447377a11cdc64473678b4088e6c72239afc88e6b72239d5c6a1b4c88e6c71686d4473a9941c0166db6db6db6f8ad62958c49034a1c0eda23c83a23a23c83c83a23a23c83a83a83a83a23a23a23a83a23a23844744744744744736223a2397111d41db6db6db6dbb5b28a5631240d27701c6
def l71 := Q3 W Z0 8 0x943cd8a0ec88e0f1e223911c88e4472239684472239e5c447223911cb4223834223911c88e447223ca8507283941ca0e447223998447223998447223911ca0e447223911c88e50761b6db6db6db6faf8ad62959389034a200afa501281a0682a0681a0982606db6dbe2b5b48a564e240d27800c2a0e88e78b223a23a23a23ad05440f44744744744750750750750744744744750744744744744744744736223a2397111d41db6db6db6dbe2b58a564a240d27701fc823894828ca4143c79c11c411e08f04706905234823c11cb4823c11d54823c11e08f0478239d7d047823c11f14889047883b823c41e08f04733208f04731608f047823c11e08f047883b0db6db6db6db7c5bd6b14ac9c481a510059f2801e2c1a0681b6db6faf8b7ad5593890349e0025f6db6f8b7ad55928903499c016208f051c11c114129047823c11e08e0d20a469047823c11d34823c11e08f04735208f0474d208f047823e2911220f107883c41e08f107823c11e08f047823c11ccc823c11d4c823c11e20ec36db6db6db6df15ac53d2b271206944016be3863863863863863863a63863a63863a638639dac18e98e18e98e98e750c7447c0f8474474474470c7287287287447487287447c0f0c74c70c74c70c74c70c748f0c74c70c74c70c74c7447c4728748f61b6db6db6dbb58a564e47240d28702f7
def r20 := Q3 W Z0 8 0x111e09d09d09e09e09d09d09d09d09d09cd884e84e84e84e88e88e88e88e84edb6db6db6dbe2b58a5f5c5624277016998758768f587587987987687587a8768768768758758768f60f28f5873db983da1da3d61d61e61da3d61d61d61da3da1da3d868735d961d61da3d61da3e61ea3d61da3d61da3d61da3d83cf6658768f6db6db6db6f8ad62958903410a5c0baa81da81d40ec203d40ea07903c81d01e80f903a81d01ec281d40ea0735140ea07503c81d40ea07503a81d40ea075039a8a07503968db6db6db6db7c56b14ac48261a08510044323923b07a83923c83c83923923923923923b03923b07923b07b07b5491d83c91e83c91d83d41cf5e24760f24760f60f3aa83923b07a83c83a83a83923b03b07b048e48e48ec1e48e48ea0ec1e48ec1e48e48ec1ec1e7ab123b07923b07a83b6db6db6db6f8ad62958ac9034a1c0d9e83c23a23a23c23c23a23a23a83a83b50750744744744744744744736223a23b6db6db6db7c56b14ac54481a4ee02d32724ec3d1392784f09c9392724e49c93a2724e49d9392764e49c93a27077893b2724ec9d4392761f09e43a8750e49d83b6db6db6df15ac52b271213b00f1523b079e8c79f3239e4c787323b23d23d23b23b07b239aac8e6a9e0c77f3239ddd48eaab239aa76f1d9cc8e74b3239aa7431cecc1ec1e72f307d079c9c71f307b07b239c4cc8e70b3239bed48e6e73239b5cc1e6cb3239b0cc8e6bb307803cc36db6db6db7c56b14ac9c481a52e06d511d11e41f05247247247247247247447247647247647247647247a0fa0f6a923b23a239d8c48ec8e48ec8ec8e75447507507247a0f50750724760724764724764724764724760f24764744760f24764724764750760f61b6db6db6dbb5b28a564e240d2870325
def A45 := Q3 W Z0 8 0x143943943b28728728728760a1ca1ca1ca1cd850f10e50e41e50edb6db6db6df16c5ac52b120993b809f48788788740f40f487487487090e90f54487487887487487487017921d03d21db6db6db6dbe2b58a57562413277016bc51c51c51d8147147907907147147147147147268a3827c83c83c83b6db6db6db76b14b8ac4840264ee029721da43a43a43a43b090e90e90f10e90e81e90edb6db6db6df15ac5392b120993b808349c93b0f44e49e13c2724e49c93b2724e49d1380bc49c9392724e49d13a4724ec3e13c4748e91c93b2748e49d83b6db6db6df15ac5392b1213b00e644e44ec1e84e44f04f04e44ec4e44ec4ec4ecd227627227a272276274273e3889d89c89d89c89d89c89e89c89d89d09d83c89c89c89c89c89d09d11c89d83e09e11d11d11d11d83d83c113b03b6db6db6db7c56b14f0b8ac4850e05a511e09d09d09e09e09d09d09d09e09d09d09c213a13a139b109d09cd884e84e84e88e88e88e88e84e88edb6db6db6df15ac5362e2b1213b80dd44e44ec1e88e44f08f08e44ec1e44ec1ec1ecd22760f227a0f22760f4473df889c89c89d83c89c89d11d83c89d83d83c06622760f22722722722722760744722760f44784744744722760f44760f60760f61b6db6db6dbe2b58a695c562428702fb
def J61 := Q3 W Z0 8 0x5e84e84e84ecc427847847a6213c23c23884742742742736213a13a13817a13c23b8476db6db6db6f8ad672297158909dc061613a239fdc84e85e84e85e85ecd42742f8471360da6a13a17a13a13c239fcc84e84e88e7ef423a13a17a13a17a179b509d09d0bd09d09e11e41d09d0bd09d0bd0bcda84e84e84e88e7eb223c23a2394ac223833c88e88ea0edb6db6db6df15ad1c52e2b121438197c4744744726a23c23c23b3111e11d11d11d11d11d11cd888e88ea0ea0e6c8474476111db6db6db6dbb5b2a38a5c5624277018784702f02f708e05f08f08f08f08f20f0a423b8476db6db6db6f8ad68de97158909dc043a472472472472473612392392399491e11e11c5a48e48e48e5c8472472872871e123923923b0db6db6db6df16c5ad1c52b1213b80cdd3853853a3429c29c29c29c29da814e14e44e44ed40a70a76029c29c1260a70a78878870a76db6db6db6ed68e29715890809dc065621d21cfc6487487887710e90e90e90e7df443a43a439f6c81e90f10e81e81e81e90e90e7d7243c43a4391ac243817c90e90e81e90e46a4399910ea624391a90e661f4c7cf24399881e66243998db6db6db6df15ac52e2b1209943816bf10e90e90e90f10e90ec243a43a43c43c43a43a439b121d03e21db6db6db6dbb5b28a5c562413277013f
def Z58 := Q3 W Z0 8 0x538a740d8538a714e49ca394714e4bc538a714e29c538a724e29c9794729e29c9794729ea1e2a51ca39476db6db6dbd8b58a56242027601b3a714e0bc178a714e29cb453c8790f21db6db6db6ed62a0d589080998037a09cc3c91cc3cc3d9b04f21e48e61e48e48f04e46c13a04d04f04f04e48f04e61e61e2ab413987c13987c13c13c13a03c60e48f04e61f04e61f04f04f04f04e48e48e61f08f21ec123923c13987923923983b6db6db6db7c5936b14b8ac4850e05fb04e88ed11d11e09e09e09e09e09e09cd904f04f04e88ed11d11d11e09db6db6db6dbe2b58a7e5c5624277015582724724766413923c13c13c13c1399609e09e09e09e09e09c91e11d82476db6db6db6f8b26d6295d58909dc057a4724724f247247887247403891c91c91c93c91e21e21d00624724724724704f04f24724724f887a0f6221e21e21e83e21e21e81c91c93c91c93c93d9b10e7ff12391a48e49e49e6d24724f24724f24724f6db6db6db6f8ad62971589064a1c0be221d11d11e21e21d8887447447887887088e88f4c4474476db6db6db6f8a29e9715890649dc04a27c43c43827827827c43b110f10ea588704f04f66443c43c43c43a9621e21c13db6db6db6dbe2b58a57562419277016e
def F45 := Q3 W Z0 8 0x113c17913c1a44e44f04ee0bc11391a44e66113913913c17913c13c13c17913c17c179b489e0bc89c89c89e0bc89e09e09c89e0bc89e0bc89c89d046827227403a11cfe684784731489c8d827159a11e11c0bdb6db6db6dbe2b58a7a5c56242870301d39a735f29c57cb4979a734e4bd06e85f0bcd39a794f29cd38af15e2bd03e34e2ab18f31e2bcfde3ef8c78af6db6db6dbe2d8b58a562428601c084e91e1a89d13c2785f09d13a2784f0be13a2744f09e13a2745e89d13a2f44e91d23a06d09e23a472e24748e6548e91c17b6db6db6df15ac541ab1213b00f4cbd93b2f45ec9e17c2f64ec9c97ab593b2764e4bd93a2f3e32764ecbd93a2f64ecbd01e4019179f6cc3d05e64ec3d93b6db6db6df15ac52bab1214300ee44748ec3d23a4788f11d23a4761e91d87c4748e91c05e60e91e23b0741ec1d23b0f60ec3d23a4761ec3dd523c47a1e91d2397123b0761edb6db6db7c56b14dcac484ec042d04e411917a07d91f23e47c9e8bf23e47c8e8bd179fac7d722f0e1b23a2fc8e8bf2b91f27c4fcae47c8f93f23e47c8edb6db6db76b14b8ac484050c03b185380a70a70a76a053853853913853853b0a70a704f04f66053827827853b6db6db6db7bd6b14b8ac48404ee02c185380a70a70a70a726853853a23a2385385385385393429c29c29d11c13d11d11c29db6db6db6dbb58a7a5c5624202770181
def a95 := Q3 W Z0 8 0x9076907483a41e20e907483a41d20ec241d20e907483c41d20e9074839a89074839a880f483a41d20e907883a41d20e80f6120e907483a41ccc483a41ccc6db6db6db6dbe2b58a5c5624130d288026ca5ecbd0ae429997a11c83f32f65ecbd07665ecbd97a0cccbd97d2f65ecbd97b2f65e82b205c80b1fec7e71f2c2cf32f3e1997b6db6db6df15ac52e2b1214b00fac5e8be17e3693b2765ec9d93b2fa4ec9e93d2f64ec9e93d27a4f49d8792f61f49e979fdc7e3327165a93b0fa4edb6db6db76b6514b8ac4850c038d2733049d09e12712722f227645e089d08612712722f12722f22f36893893917893917893913913917893917893917893893917893893913913893917923a12c24e44e45e48e24e44e45e48e44e2c7113923913b6db6db6db7d7c56b14b8ac4850e06112712712712712766093b02f005e05f4c1271271271271273609381789389389389389389392824e05e2c336db6db6db7c56b6914b8ac484ee038921d21da43a43a43a43a43a43a43b090e90e90e90ecc13121d21d21e9890e90e90e6c48740f4876db6db6db6f8ad629715890849dc068e2782f2273320d66913817c1a44e843113c13b82f044e44e44f05e44f05f05e6d82782f82722722782f22722722782f22782f82782722722722702f413889e0be11d45827847227847704e2bb423c23c83b6db6db6db7c5bd6b14b8ac4850e05eb27127a63127044ec113893893893913893b02f12715b9b6db6db6dbebe2deb55c56242770121
def K62 := Q3 W Z0 8 0x213a2761e89d13c2784e89d13b0f44ec3e13a2744e2ef22744ec3d87baa2784f43d13a273a30744f09e83b0741ec1db0f689d87b07e2b58a3a240117601e29392724e89f03e0724e8bc9392724e3e312745e89d1792745e49d1792704b893ad093a2f44e8bc93a2fa0f83e83e1683e07a0edb6db6db76b14ac7448404ec03ef0e643792fd1f47d1d2f4bc12e0e392fd1f4f4bf56c7d3ec7d5b1f47b1db6db6dbb58a563a202750139a714e05392714e29c5392714e31c63ae0a718e31db6db6db6f7ad62958e880998040a9c53814e91c638a714e29c53968a705e29c638c718e31db6db6db6ed629e958e88099804631c6394f18e31c638c7560c718e51c6384f09e31c6394f90f43c63c8790f21e83d0f18e31ca794f6d18e31cb851c6394f6db6db6dbe2b58a563a1927601e2a0ed41d41da83a83a07a83a83a83ad141e41d41d850740f50750790750740f5076db6db6db6f8ad62958e8904c9dc05ca91d91d93d13d91e13e13d91d93d91d93d91d93d91d93d91d93d91d93d91d91e91d91d91d91d91d91d93d83c93d13d0be6473a5991d93d83d91d91d93d91d93d91d93d91d93d91d93d91d93d91d93d8647361991d93db6db6db6dbe2b58a5c56240d297031a
def J85 := Q3 W Z0 8 0x640248038db6dbebe2deb5563a24267007b88789221e21c14852443c07c07c4910f10f10f10f10f10e6588788780f07224437a21e21f2910f10f10f10f10e5c80f6db6db6db6f8ad629e958e8909dc07aa8e51ca3a47c0f81ca3a4f28e51ca38bdc51d27a4749e51e83e0fa0f85a0f81e8394728e93ca39475a14748e93ca3d07c1f83db5b6db6db6ed62958e8e0909d807f24e49cc7c2728e63c9392724e49c2e684f09c9392724e63c9398f84f09c9392728e51cc7c2788f23ca394728e61db6db6db6f8b3ad62958909d8073213a87445913a2784e31b42744e89e13c2744e89d13a2784eac84e89cd889d43a871f1a13c8750e5c50ea1d07a8732a876db6db6dbe2b58a56312427601e289e43a2790e89e43a8750edb6db6db76b6514ac62484cc016f2724ec3d2392788f11c9392761e49d8792724e91c05e24e49c9392724ec1d2392761e91e23a4748e49d83b0f6db6db6dbe2b58a73562427601c188e91d87a4748f11e23a4748ec3d23b0f88e91d238bccc1d23c4760e83d83a4748ec3d87baa4788f43d23a473a24760ec3db6db6cc543f9be2b58a3a262427601fc
def Y34 := Q3 W Z0 8 0x207b80f40f40f40f40f6103d03d03e03d03d03d03cd881e81e81edb6db6db6df15ac52cab120993b809fc83a83b07a83a83c83c83b03a83c83b03b03b03a83b07a83b07b07b5541d83e41e83d41cb4507363941d83d81d83d83ceaa0ea0ec1ec1ed5507907a0f50750745b941d81d83d41d83d41d83e41e83d41d83d81d83d41d83d41d83d86db6db6db6f8ad62958e89014a1c0d2683b5075076103d41d41d41d41d41e41d41d03d41d41d41d86db6db6db6f8ad62958e84c149dc04c287b0f457915661e8a3226cc3d87d0f61ec3d87b0f61e89730f449a8783dc2fb223cc3d10e61e88330f61e6d43d90ee61f43d0d607b90ce36b0f61e6d6db6db6dbe2b58a563a242860242a1d43c87c2c8750ec1e83c87a0f41d43b0f50ea1d87c87a1ea1d43a22ca1d87b0761ea1d43b0f50f21e87d0f6d50ea1d38a1d83b0f6db6db6dbb5b28a563a24276020892229c50eca1c227c41e41e50e50e50e50e1ff143943943943943907943943943970a1ca1cb80e143943907b6db6db6db7d7c56b14ac74484ee0397480c8540e07038db6dbe2b5b48a563a2426700918872922462c4889f443c43888790789221e21e21d4b10f10f10e31b443c838391221cd10f10f10e2d8878876241db6db6db6dbe2deb58a563a2427701dc
def g40 := Q3 W Z0 8 0xce0ce0ce5c0670670670671e033b06700ce0ce0ce0ce0ce14e0ce14e0ce0ce8db0338980cedb6db6db6df5f15bdac52b1213b80caf0581c6db6df15bdac52b12109338038670cf1c0ce19c33c670ce19c338678ce19c3386724e19c33a2724e8bc338670ce8cf4270ce19cb891d2399433a4705edb6db6db7c56b14f6ac484ec03b54e29d19e14e29ce829c9792714e49c9794728e29c978a714e29c538a714e49c5392f18e53c5392f18e53c63c546394718edb6db6db76f6b14ac48404ec03d14e29d238a714e29cb4538c718e31db6db6db6ed629ed589080998034f3833833833833c7019c19c19c5a0ce0ce0ce2d0670670672e03383388478870678878874e42908f08ec36db6db6db7c56f6b4714ac484ee037b12448e21dc43c43c07c4910f10ec0380e443c43ab221e21e21e03e03db6db6db6dbe2b7b58a5624132770151a4ec9d97a2f64f0be17b2764f49e97b2764ec9d97b2764f49d93b2764ecbd93b2765ec3c97a2f45f987a21cc9d87b276db6db6dbe2b58a59562428601dc
def d78 := Q3 W Z0 8 0x51c51c51d2a28e28e48e48ee4147147147028e28f20f20e28e48e28e28e097483b6db6db6db76b4714ac48400a4ee02e520ea0e8f7283a83c83a3cd20e81ea0f20e81e81e81ea0ea0e8ef283c83a8396872050740f5072d141cb490755141cb440f35141cd4507507907463941d03d17e507507433916eb2a83a83818c6c7223ca0e5a36db6db6db7c56b14ac48260a50e060941e41e41d41d41c283a83c83c83a07c83a83c83a07a83a83e5141d41d1165076db6db6db6ed6ca2958904c149dc05ae14852148470d241db6c483c838c6cdb6db6db6df16f5aab12098293b8071d0e50e50e0a1e81e81ca1ca1c23e81e81e81ca1c23ca1ca1f4940e50e50e3e3143b6db6db6db76b14ac4840260a4ee02ed23923b07a43923c43c43923b07923b07b07b5491d83c91e83c91d83d21d1ce24724724724724760748724760f48788748748760760f6091c91c91e83c91c91d83d83d10e24760f24760f24748760f2476db6db6db6f8ad629a5589014a1c0bbe43c23a23a23c23c23a23a23a23a43a43a43a43b847447447017911d11d21db6db6db6dbe2b58a5f56240527701628ce2be5b19c57cb51be15f19e33a35d19e339f0578af94f2be53ca794f2bc578af15e2bd1a691e8930af91e2bd196463a478af6db6db6dbe2b7b58a562428601f8
def C85 := Q3 W Z0 8 0x108e90f08e90e90f08f08f08f08e90ed21d21d21e11e11e11c2e68478474876db6db6db6f8ad629f95890149dc058f0e30e51e30e30e30e30e9170c38c39438c38478478c38c3947c83d07b120f20f20f40e30e51e30e51e51ed5187489861cb428728f18728f18718718728f18728728f187907a0fa0f435861c61ca3ca3d21e18728f6db6db6db6f8ad62958906414a1c0c530f20f20ec0c38c38c38c381871879a2438c3a43c83c83a7061c61c9adb6db6db6df1453d2b120c8293b80a7e3863863863ad031c31c31e6818e18e18e031d11c31c31e21e21c31d11e21db6db6db6dbe2b59c8a5624052770163a714e4bc538a714e29c9a29c5392714e29d138a714ec9c5392f14e29c5397093b2714e29c5392f90e29c53c8790ec1e43d0f14edb6db6db7c56b14ac6e484ec03f78e18e907063a63863a63a63b5431d31c31c558d2aa18e98e18e18e18e903063a23c43c83863a63a23a27a279d431d11c31d21d1fe4878874872d0b4090ea0e18e18e18e8cb063a23a27863a4383dc18edb6db6db6df15ad1c52b120294381776386386395431c31c31d6818e18e18ea0ea0e74887487487018e18ea0e90edb6db6db6ddad951c52b120293b80b063863863863863863c43c83c4910f10e18ec06386397241e21db6db6db6dbe2b5a37a5624052770137
def W88 := Q3 W Z0 8 0x18f18e18e5a468d50c70c78d031d2760c70c78c78c7018e18e18f18e48f09f08e18e18e48e18e18e92b063c63c43a8b08e18e18f10e8f3443c83863863863c63863923c27863c43a28c18edb6db6db6df16f5ac52b12029438161638639d186380c70c7018e18e9370638638638a3a27cdb6db6db6df5f16f5aab120293b808e491b6db7c5bd6aac48420a4ce00c58f18e18f1a063863863c63c6380c72d031cb40c70c724784f0c70c784724784f0c784f0c70c7493a11c31d22e0c7481a21e21cc50c72d221c13c31c31c31e31e31eb818e18f18f18e8d7063c63923c27863c43a26c18edb6db6db6df15ac53d2b12029438191495924e49fa1f43e8749e93d1fe477927e8749fa5b0fa3ec3e96c3e87b0e93d1a6b0fa1f47d8749e87b7150eeb0f61f47d876db6db6dbb58a5624200528601efa38a381472471471471471471871875a0a38c38c38a39238a38a3a1cc30edb6db6db6def5ac52b12100293b80aed1c51c0a3a438c38a38a38a38a395451c51c61c61c61c61c51c51d6828e28e8cf0a3a438a38a3a1bc30edb6db6db6ddac53d2b12100293b80de423987943987987b5611e43ca1cc3ca1ca1e11cb484748fa11e11cc1ca1e11cc3e11cc3e11e11e11e11ca1ca1cc3e21e43d828728728730728784784730f30f449a11cc3e11e43e11e11cc3e11ca1cc3e11db6db6db6dbe2c9b58a56240528702fb
def o70 := Q3 W Z0 8 0xa07903a81d40ea070a07503c81d40e80f503a81d40ea07503a81d40e140ea07503a81d40ea0735140ea072d140ea07903a81d01ea07503a81cc5503a81d40e957281d40e5a36db6db6db6df15ac52b120986829440152c83a83b07a83a83c83c83b03a83c83b03b03b03a83b07a83b07b07b5541d83e41e83d41cb45074ab941d83d81d83d83ceaa0ea0ec1ec1ed5507907a0f50750731541d81d83d41d83d41d83d41d83d41d83d41cc550760f50760f50760f50760f60f3d5941d83d83cdaa0ec1ea0ec1ec36db6db6db7c56b14ac74481a50e07d541e11d11d11e11e11d11d11d41d41d41d41d11d11d11e11d11d11c223a23a23a23a239b111d11cb888ea0edb6db6db6df15ac52b18920693b80e354f69e94f252cd3d27e4999a7b4fa9ed3da7b4f69ed3d25e491923648591f64759a7b4f69f53d1c669ed3d18669e8bb22ccd3db6db6db6f8ad629589014a5807d6c758f31f2b31da3b47a8f31ea3d4761e53d87cc7a9e90723dcc3ea3ac769eb1e63d4f58ed1da7ac761e8af2c76db6db6dbb5b28a56240528601c6c74d031d28e0c70c72c70c7658e031d2760c70c724f14724f0c70c72c71470c70c72470c72c72874a1831c31cb1ca1c31c31cb1ca1ca1c91c31c31c31d1be0c714724f0c7287455831db6db6db6dbebe2b58a56240528702b8c70c70c70c70c75a06386386380c70c73a0638638a38a386386386394818e18e18e18e3c0c70c72e0638a3a29cdb6db6db6df15ada452b120293b80ead0750749b941d41d41d41d41c283a83a83ad0545075075073a283a07a83a36c81ea0ea0f545075070ff941db6db6db6dbe2b58a5624210527701c7
def x34 := Q3 W Z0 8 0xa076a07503b0a07503c81e40e80f407c81d8503c81d40ea07503aa8a07503a81d40eda81e40ea07503a81d40ea0755140ea072d1b6db6db6db6f8ad62958904c3424a20086b1c31d31c31d31c31d31c31e31c31e31c31d31c31c31c31d863863c23863863c63a23a27863a23863863a63c23863863a63a4398a18e90ed21d11c31c31c31e31c31c31d31c31d31d31cda18e18e98ec223a27863c239b7c18edb6db6db6df15ac7452b1206943819bc23a83b07a83a83c23c23b03a83c23c23c23c23c23b07a83b07b07b5611d83e11e83e11cb48474b9a11d83e11d83d41d41d83e11e41e83d41d41d41d81e11d41e11d83e11e11e11d83e11d83e11e11d83d83cf5684760f84760f5076db6db6db6df15ac52b21120694381a65076a0ea0f08f08f08f08ea0ea0ea0ea0f08f08f08f08f08e6c8478476db6db6db6f8ad62958b890349dc054631d31d53d31d53d31d53d31d53e31e53d31d31e31e31d51d31e51e51d31d53d51d53d51d13d31d31d53d43e43d31d53d43d2d64c74b3943d13d31d31d31d53d31d31cad6151d53d31d51cdae4c76db6db6db6f8ad64229589034a5c0b7241d41d83d41d41e41e41d81d41e41d81d81d81d41d41d83d41e41d41cb450750760750760f50760f50760f507a0f5072d141ceb650760f50760f50750750760f50750750731541d83d41d41d83d83c283a83b07b079b4ca0ec1edb6db6db6df15ac52b120a86943819fc83a41d20e907883b483a03d01e907483a41d20ec241d20f107483a03d20e907483a41c241d20e9074839589076db6db6db6dbe2b5908a5624130d28801e398758768f587587987987687587a8768768768758758768f60f28f5874af983da1d61da3d61da3d61ea3d61da3d61cd561a1da3d61da3d83cd9658768f58768f58768f987a8f58768f68768f58768f60f4ad961da3db6db6db6dbe2b58a56240d052970318
def i40 := Q3 W Z0 8 0x49c49cc3c49c49cc3c91c49c49c91d33684784712730f12730f30f368939879878aac24e61e24e61e24f21f21e997093987923a63c24e24e24e61e24e24e24e24e21e48e24e61e24e61e48e48f08e48e48e60e61ec36db6db6db7c57d6b14d2ac4850e062d11e11e11d11d11d11d3888f08f08e993223a23a23a2399511d03d11d11d11d03d86db6db6db6f8ad629eda558909dc05df386725e19c338670ce9930670ce4bc338670ce19c9392f0ce19c179270ce19c3392f24e63c3386718e31c3392730edb6db6db7c57d14c6ac484ec03ab9c3386744e19c338c76db6db6dbe28a7b63562426600a989c91c89c89e09c89c89c89c89cd844f04f04e44e44e44e44e48e44e48e48e48edb6db6db6dbe2beb58a5f56242770174a38a38a78a38a38a78278a3983827a61d20e09e28e28e28e29e28e29e28e29e28e60e28e29e60e28e29e60e61e60e60f20e60e41e60e61ec0a38a78a38a78a38a78a79b451c53c51c53c51c53c13c4d14714f6db6db6db6f8afad62958903ca1c0c0a7827827827827827827827a07a07a0799503d804f04f04f04f04f04f2682782782793413db6db6db6dbe2b58a7b56240f277019298758768f587587987987687587a8768768768758758768f60f28f5874bf983da1d61d61e61ea3d858758768f68768f587a87373961d61da3d61da3d61d2f658768f68768f58768f60f4bb961da3db6db6db6dbe2b58a56240d0929702e0
def W98 := Q3 W Z0 8 0x50e50eca1ca1ca1ca1d828728736143943943a43943907943b6db6db6db77d736b14ac48264ee026543b48728728748728760a1ca1cd850e50e50e90e90e41e90edb6db6db6ddf5ad9452b120993b809948788788740f487487487090e90e654874878874874874870b9921d03d21db6db6db6dbe2b58a7b562413277015fa3b1471471476051d41c51d41d41c51c51c9a28e28e28e09ea0ea0ea0edb6db6db6ddf5ac52b12100993b80aad0e50e50eca1ca1ca1ca1d828728788728720f2876db6db6db6f8b36d62958904c9dc04469c539a714e29cc792714e29c9385cd09e138a714e29cd38a714e29c5392728e29cc78a734e51e13c4728e51c539876db6db6dbe2cdb58a562427601d6c70c70c7628e18e50ec31c31c31c31c51c31db6db6db6dbe2beb58a5624112770100c70c70c7628e18e50ec31c31c51c31db6db6db6dbe2beb58a56241027700e8
def l61 := Q3 W Z0 8 0x19c33a76c19c33a670ce99c33c70338670ce19c33a2788f21c33a2745e89d1386748e9c724788e91d23a4750edb6db6db7c56b46f6ac484ec03819c338670ce19d43c476db6db6dbb5b2a37b562426600a9ce0ce0ce0ce0cec19c19e11e11e21e148478476db6db6db6df15f5ad1bd2b1213b8084e70670670670672e03383383399419c19c19d4a0ce0ce0ce5c06724724724724761b6db6db1489cf37c57d6b4714a0484ee03159c19c19c19c19cb80ce0ce0ce6506706706752833b0676c89c89c89d8287650ef8afad68e2890005dc051e9c29c29c9a14e14e14e4d0a70a74e3829c29c29c49c49c5a14e14e09b053853b014e14e90e14e90e90edb6db6db6ddf5ad1c52b121013b80ddd38a724e29c538a714f21e43b6db6db6ddad1bdab1210133006050e50e9bf443943a6ec50e50e50e50e9b7443b88720f2872873ef883e21e03c83c83ca1ca1d3662870338a1ca1e21ca1c7460a1c83ca1c5c2870b4a1c6c4d793562874d3a21d2c2874d1883c6c2870b5b6db6db6dbe2beb58a56241328702eb
def K49 := Q3 W Z0 8 0x67067067067168338338338b419c19c19c19c19c19c19cb80ce90e90e5544744744744761b6db6db6dbe2b5a3968a5624277018fce19c578670ce2bc338af0ce2bc338670ce19c338672e0670ce29c338a715e19c3382f0ce19c57a470ce91d478670ce91d23a876db6db6dbe2b5968a562427601fcce0ce0ce0ce2d067067067168338338338338f019c51c19c61c61c6a28e28e28ec36db6db6db7c57d472914ac484ee02ef9c338af0ce19c578670ce19c33a78c19c338670ce29c5786714e19c3382f0ce19c5794731e19ca38670ce51ca39876db6db6dbe2be948a562427601d5ce0ce5c0670670670670671e306700ce0ce0ce28e28f20e28ec0a38a3b6db6db6db7d7c57d6b46ac484ee02a79c19c19d380ce0ce0ce0ce019c19c19c19c19c91ca1ca1c91c91c91db6db6db6db7c57d6b46f6ac484ee02a19c19c19c19d380ce0ce0ce9e3033833833833833833817817d3019c0bc0bd11d11d11c223b6db6db6db7c56b4714f6ac484ee03299c3386724e19c33a476db6db6dbe2948a7b562426600a9
def g36 := Q3 W Z0 8 0x63863923863863c43c43c43b018e18e18e18e031c31c5a48edb6db6db6df15f453d2b120c93b8098538a750b8538a714e4bc938a724e51ca38a725e29c538a714e29c5392718f1518e51c63b6db6db6ddf5ac52b120c13b00be538a748e29c538a72d18e31db6db6db6ed629ed58906099802f7383383383383397019c19c19c5a0ce0ce0ce2d0670670672e03383388470670678870678470678476db6db6db6df15f5ace452b1213b80d9e7067505819c19d40e0670b419c5c5018da0ce2e03385a9ff27ec0ce2e03385a9f727cc0ce9ef033833833a7ac9e7277c0ce0ce9d70339239239fbc50f08f10e0ce16943a74c360f419c0bc19c91d39624707d891c91e11c91c5c6091ca1db6db6db6dbe2beb5a38a5624287035fce0ce0ce0ce2d0670670672e0338338338b419c19cb80ce0ce48e0ce50e50e3c24724724761b6db6db6dbbeb9b5a38a56242770198ce0ce0ce2d06706706716833833833c7019c19d3b60670672470672872871e123a23923b0db6db6db6ddf5ad951c52b1213b80c8e7067067168338338338b419c19c19c19d380ce0ce28e0ce30e30e3c14744714761b6db6db6dbbeb5a39f8a56242770177
def N15 := Q3 W Z0 8 0x14e29d47614e29c5392f24e29c9394728e29c978a714e29c538a714e49c5392f18e53c63c546394718edb6db6db77d6b14ac48344ec03514e29d238a714e29cb4538c718e31db6db6db6ed629ed589068998034f383383383383397019c19c19c5a0ce0ce0ce2d0670670672e033923833943833923833923b6db6db6db6f8afad6762958909dc066209c63c51c63c63e5b04e28e31f04e31e31e1774138c7c13c478a38c78a38a3c138b904ea2f413c13a8ad04f04e30e28f04e31f04e31f04e31f04f04f04f04f04e28e28e31f04e31e28e31f08f11ec0a38a38a38c3b6db6db6db7c5937d6b14ac4850e062b23c13923c13b24724782782736413c13c13c13c13c13923c13b2472472476db6db6db6f8afad629f958909dc057e09c91c91e3904e48f04f04e5c82782782782732c13c13c13c13c13923c23b048e48edb6db6db6df164dac53dab1213b80bfe38638a78638638a7863863863863a88c18e18ea1f0638638a38a78638a38638a78278278638638a7c43c87863c43c87b110f10f10f20e18e29e18e29e29ea1b063a84c18e9a30a38a78638a7b6db6db6db7c57d6b14ac483250e05a58e18e18e18e18e18e48e18f10ec443c43c43a9431c31c31d42e0c70c72e0638638638b431c91c31db6db6db6dbe2b58a7b56241927701ad
def Y41 := Q3 W Z0 8 0xc718e91e43c8790eca31c638c718e31db6db6db6ed68655589080998037a9c69c29c69c69cda14e34e14e34e34ea570538538c78938538538d3893a94c14e34e24ea4b413c138538538538d38538d38d38f429c69c29c69c29c29c29c49c51c29c63c51c63c63c413c238a38a38538c3b6db6db6db7c5ab7d6b14ac4850e06034e29cc78a724ea4f12714e89d138a734e29cd38a714e29c538a724e51c5398f44e91ca394714e61db6db6db6f56e6d62958909d8067e27227227527891c89c89c113c139139139139139b089c89cb904f04e44e44e44e44e48e44e48e48e48e48edb6db6db6df15f5ac540ab1213b80e3c8e89e13a2784e89d23a4748edb6db6db7736b1502ac484cc018513913913a7091c89c89c113c13913913c13c13913913913d3089c89c91c91c91c91db6db6db6dbe2d5b58a7b5624277017dc70c714f0c70c714f0c70c70c70c7521831c31c31c31c51c53c31c51c31cc1c13c31c31c53ca1cc3cc3c1439878639439439439838638a78638a78a7a8fc18e29e18e29e18ea37063a69c28e29e18e29edb6db6db6df15f5ac52b120d9438178e3863863923863a43a43a43a4399431c31c31d4760c70c70c70c72e0638638638b431c91c31db6db6db6dbe2b58a7b56241b277019b
def r18 := Q3 W Z0 8 0x14e29d4f614e29c5392f24e29c9394728e29c978a714e29c538a714e49c5392f18e53c63c546394718edb6db6db7a76b14ac48404ec03514e29d238a714e29cb4538c718e31db6db6db6ed62a01589080998034e9c978a725e29c538a714ea730a724e29c9792728e51c538a714e4bc538a714e29c938a725e31ca78c78a8c728e31db6db6db6f1efa295890809d807529c53a4714e29c53968c718edb6db6db78f14f6ac48404cc017b8e18e18ea6b063863863863863a99c18e18e90e09e09e09e09e90e90e90e90e90e18e18e18e18e18e18e031db6db6db6dbbeb5a18a56242027701cdc718e31c6394790f21cb6438c718e31c638c718e31db6db6db6ed65629589080998042b1c63a4790f21e43b28c718e31c638c76db6db6dbb5a17b56242026600dec718ea5f0c718e51ca78c728e31ca394728ec3c63a8718ea1d4394728e31ca78c729e31ca78c729e51c6394f6db6db6dbbeb5a156242027601c0
def H13 := Q3 W Z0 8 0x97aa6ca972a1ca8312f40f89792f25e53ca792f0ed89792f25e9cb26cc4bc9792f53f8a7a8fc4bd4ee29ea1b29bca6314f29e53db6db6db6efad629589080a1807fa9c29c0538538538538639238638538538538538538b429c29c31c31d4760a70c70c70c70c76db6db6db6efad629ed5890809dc06629d6829c53934538a718e0bc17a472a8c714e29c53a71c29c53aa4c4d5478538a705e29d4e618ea170c75338638c7545863a4718edb6db6db76b14f6ac48404ec04039c338670ce19c17b0748e19d23a4748e91db6db6db6ed66a29ed588099803af38ce578ce338ce338ce538ce5395ec3b0e3395ea3b1ea3d2a8ec3a8edb6db6ddacd452b101328099e38c718e31ca3c8790e5b21c638c718e31c63b6db6db6ddaccc52b1210133007a5385385393429c29ce8c29c053893853893853853853b0a70c70c716853863853863863b6db6db6db7bd7d6b14ac48404ee03154ec29c0538539238638538538538538538b429c29c31c29c31c31c31c31db6db6db6dbbeb58a7a562420277015d
def S52 := Q3 W Z0 8 0x19c19e1c06786706787019c19c19c19e19c19dc33806717019c2d06706712782f06712782f06706782712782f06782f067067541a09c89606782706750f819d3ae84784719419d34684702f6db6db6db6f8afad629e95890a1c0b1e4e24e25e24e24e25e44e24e44e44e45f04f04e24e24e24e25e24e24e24e44e45e45e049c4bc49c4bc49c4bc4bcda24e25e24e25e24e25e05e24e25e44e43f017c138178179078878938978878ca24e25edb6db6db6df15f5ac52b27921438179e70af0670af0670670af0670af0670af0670670af0670af06717019c19c19c19d5660670670670af0a70af0670a70a70af0670a706706702f147631e051c63c19c51c19c19c51c51c61db6db6db6dbe6e2beb58a562428702bbce0ce0ce0ce0ce0ce0ce0ce0ce0ce24e24ec91c033923b6db6db6db7cdc56b14f6ac484ee02478e29e18e29e18e29e18e29e18eaab0638a7863863aa8c18e18e28e29e18e29e28e29e18e28e18e28e28e50ecc3c0a39878639438639439438a38a38638a78a79b431c53c31c53c53d5a18e29e18e2e42b2d0c714f14714f0c714f6db6db6db6f8afad629589080a1c0d0f1c31c31d54e0c70c70c70c704f04f2872872872872870c70c70c70c70c70c70c76db6db6db6faefad6295890809dc05d31c638c728ea1d43850e31c638c718e31c638c76db6db6dbbbb58a56242026600fac70c70c70c70c70c70c70c72470c7247690e121d21d21cca18e18e9c0c70c70c72e06386386397031c91c31db6db6db6dbe2b58a7b56242027701cc
def K11 := Q3 W Z0 8 0x670ce19c3386784e19c33a476db6db6dbdcb5b27b562426600bfce19c338670ce19c5386748e19c33b6db6db6ddb5ad9452b12133006ac474474474474e223c23c23a78d08e88e88e5c44744744784784744740f40fa6207a07a23a23aa4d08e88e88e88e88e3540f6db6db6db6f8ad66a29ed58909dc07f623a4751e91d23a8f48ea3e23c8f48e91e23c4748e91c2e650e91e23c8748ea3d43a8f11e23d23a4751ea3d51e48f11e47a4748e3548ea1d47b6db6db6df15acd452b1213b0113e3863863923863a43a43a4399431c31c31c31c91c31db6db6db6dbe2b58a7b562411277011bcf0ce0ce2e4386d06706787019e19c19e19e19d5a0ce0cf0e033ab1c0ce0ce0cf0cf0ceac3033b86700ce0ce0cf0cf04f05f04f05e0cf04e0cf05e0cf04e0ce0cea87033c33c23a4b04e457033c13833833c23b8478876db6db6db6f8b7afad6295890a1c0c8b38338f183380670671e033833833b00ce0ce44e0cec19c19c8a66db6db6db6faf8b7afad558909dc050338672ce19c339670ce19c338670ce19c338a714e19c938670ce19cb38672ce51e1386728e19ca38a76db6db6dbe2deb57b562427601a6
def I96 := Q3 W Z0 8 0x19c19c19d5f60670670670670670670670a70a70670672472470670676db6db6db6faefad6ca2958909dc053f38670ce19c338a70ce91c338676db6db6dbbbb5b28a562426600caa1ca1ca1ca1d943943943943943943b050e50e50e2d2872873614385850e50e50e3c28720f2876db6db6db6f8afad6295890849dc068b3933833933933abbc0ce0cf0e033833833933933806786706706726706726706786706786706706712722f06722f12706706722712722f06722f06706754d889d496067521a09c19c19d3d624724719419d34e24702f6db6db6db6f8afad629ed5890a1c0c8338678e0674ce19c33c670ce19d338670cf19c339270ce49c3386744e49d1786748e19d47684e19c3397123a473286748e0bdb6db6db6ee6d629ed58909d807c233ab9cae32674cf19d5868ce99d33c6756c6745e99e17c2f45e8bd179b517aaccaa32a5ca2b288c9e7277c9b72b5cad32b3c99b261cdb6db6db7c56b14f6ac4850c041b83380670670670670672e03383383383383383397019c19c19c49c19c49c19c19d11c19c19d11db6db6db6dbe2b5b28a7b562427701a5ce99c3386756f8338674ce19c33ab6c19c9386724e19c33a2724e8bc33a270ce91c33a85c19d3b648e91cca19d2382f6db6db6dbb5b28a7b562427601dc
def V63 := Q3 W Z0 8 0xce15e0ce15e0cec2bc033abfc0ce15e0ce0ceae7033833833c1a2e4b419c2bc19c2bc19c2bc29c2bc19c29c19c29c2bc19c2bc19c29c19c2bc19c2bc29ca3c19c91c19c91ca3c19c2bc19c91c29c29db6db6db6dbe2beb5b28a562428702e8b39675718b396758b962615e69cd79a734e69c578af15e2bcd391dc2bcc78af31e2bd436503937631e2bdb6db6db6efad6ca295890a1806cb3833833ab6c0ce0ce0ce0ce0ceadf033833833833806702f24706706702f0672472470670672476db6db6db6f72fad6ca2958909dc06a338675878338670cf09e13c2f0cf09c33c270cf0bc3394784f43c339470ce51c33c2f84f09db6db6db6f72fad6c958909d80623386784e19c339470cedb6db6db7b96d6b64ac484cc01539c59c19c59c59d60e06706716706747019d60606706757f819d8b38067067167067563819c19c4bc29c4bc19c19c59c29c4bc19c29c19c19c49c19c2d14757b819c19d556127239819c51c19c19d3de14714702f6db6db6db6faf8afad6295890a1c0c3f38672ce19c33abec19d3819c338672ce19c339670ce3c0ce19c3396714e4bc338a70ce19c938670ceaa71473286728e19c338f0a394705edb6db6db7c5776b14ac484ec043b9c19c19c19c19c19e380ce0cec19c0338338f019c19c29c29c29c19c19c8d606715019c19db6db6db6dbe2beb5b48a56242770195
def Z20 := Q3 W Z0 8 0x14724f14759d851c51c51c93c91c93c51c91ca1ca1c51c93c51c93c51c51c51c51c51c91c51c93c61ca3ca3daa28e49e30e51e30f128c39438c38a3927b028e49e28e49e28e49e28e49e28e49e28e49e28e49e28e49edb6db6db6ddf5ac52b121006943818d51c51c51d21c61c51c51c51caa28e28e30e30e30e30e28e28e28e28e051c51c51c9a28e28eb41471471471471471476db6db6db6ed629ed589080349dc07970e30e51e30e30e30e30e30e30e50e30ec0ec0e30e30e51ea0ec1e30ea0ea0ea0ec0e30e51e30e51e51ed518728f18728f1872d061cb428728f18728f18718718728f18718718728f28728f18750760f60f030e30e51e51e6d18728f6db6db6db6f8ad62958906c34a1c0d331c18e0c74d018e0c7063831cb4063831cb4063831c55063831c18e2a831c18e0c70639680c7243941c18e5072838e8487243921c90ec031c18e0c76018e0c717018e0c747018e0c7243831c90e0c76db6db6db6dbe2beb5a38a56240d28802f2a0e507283acac507283941d941c81e507283941ca0ec141ca0e5072839a8507283969107283903ca0e507283c41d8283941ca0f107283941ca0e5071b0a0e507171b6db6db6db6f8afad62958904c34a200a1a83b5075076141d41e41d41d03d41d41d41d41d41d41d41d41cd8a0edb6db6db6ddcdac52b12098693b80a5ebcd7ac8d2bd63e58d961635e6bd5e6575959655f8d79af35e83b1af95f2bcd7aaecab72abca9f296c47f291ca33289ca0f270c99f262cdb6db6db7c57d6b14ac4852c042d338af969672ceaef1672ce99d339a735e69cd396754ea9cd38af34ea570af31e2bd47e31e2bd4164df8c78af6db6db6dbbeb9b58a562428601c1
def r59 := Q3 W Z0 8 0x507688e88f08f08e88e88e88e88ea0ed41d41da23a23a23a23a239b111d11db6db6db6dbe2b58a5634240d2770163c70c74c70c74c70c74c70c78c70c78c70c70c7618f18e18e18e18f08e18e18e89e88e89e18e88e89e18e18e98f08e18e18e98e90eb57063a63a43a43a23863863863a63863863a63863a63a639b431c31d31d31c223a27863a239c0c18edb6db6db6df15ac7c52b120694381acd076a0ea0ec283a83c83a83a83a839d141d03d41d41d41d41d41d41d41cd8a0edb6db6db6df15ac52b120a0693b80b6483a83b07a83a83c83c83b03a83c83b03b03b03a83b07a83b07b07b5541d83e41e83d41d83d41d69e50760f60760f50750760f60f0a0f20ea0ea0ea0ec0ec1ea0ed41d41d83d41d41d41d83d41d83d41d41d83d83cf5650760f50760f5076db6db6db6df15ac52b24920694381b0507688e88f08f08e88e88ea0ed41d41da23a23a23a23a239b111d11db6db6db6dbe2b58a5630240d277014bb1cd3cb1cd3cd3d68e8c714f954b1cb1cb1cd3cb1d6868c78c73472c734734f34734f94794734714f14f14f59f8d1ceee14f59b8c3c53d6665978c3c53cb1cd3cb1cd3e31e53d82c734f2c794f34734f8c734f34737da31e53db6db6db6dbe2beb58a56240d297033898eb1da7ac758f31e63b4758f51da3b4768ec3d63b4f61e53d63acacc3da3ac769eb1d63b4f58eb1d63b4f68ed3d63b4737b963b6db6db6ddcdac52b120694300fee3863c6818e18e18f18e18e18e98e18e98e18f18e18f18e18e18e48e18e18e88e48e89e18e89e18e18eb3b42386386396890e90e6286396890e09e18e98e18e98e18e98e18f18e18e98e98e031d31c31d31d31cda18e98e98e6d24744f0c78c7447379831e31db6db6db6dbe2b58a7b56240d287039f
def d61 := Q3 W Z0 8 0x80f700f407a03d01f00f407b080f6101e80f807a03d01eda03d01e80f807a03d01eda03d01e80f31501e80f35101e80f407a03d01e80f40798a80f407a03d6e6407b6db6db6db6df15ac52b120987869440144e3863a27863a27863a27863c27863c27863a27863863863c27863a23c23a23863a27a23a27a279d431d11d13d13c063a23a27c23c07863a27a0798a18e81ed03d11c31c31c31d13c31c31d13c31d13d13cda18e18e89e88e89e18e88e01f063b6db6db6db7c56b2314ac481a50e06d549d93b2f45ec9e17c2f64ec9e93b2764ec9d93b2764ecbd93b2764ecbd93b2f64ecbd93b2765ec3c97a2f5b9987b2764e7ab3276db6db6dbe2b58a56292428601fda0ed41d41d41d03d41d41d850750750790750740f50750750736283b6db6db6db7c56b14ac5248264ee0297639a79639a7a639639a79639a79639a7963963a63a639639a79639a79a3963aa39a39a39a39639a79639a79639639a79878a7963adac61e68e58ed82c734f2c72c72c734f34734f2c73473898b1db6db6db6dbe3e2b58a56240d29702dda0e507283941ca0eca0e507283941ca0e50760a0e5072d0a0e5072d0a0e507483941c81e5076c141ca0e507283941ca0e36141db6db6db6db6f8f8ad62958904c34a20085a61d61da3d61d61e61e61da1d61ea1da1da1da1d61d61da3d83ca3d61d6c660f6875876c2c3b47ac3ac3ac3b47b43b47ac3b439c2cb0f30f51eb0ed1eb0eb5b2c3b47b43b47ac3b47b07ad4cb0ed1edb6db6db6df15ac52b12068594b8171d03b503a81d8503a81e40ea07407a81db0a07503a81d40ea075039a8a07903a81d40ea07407a81d40ea07503a81d6be503a81cb46db6db6db6dbe2b58a5624130d0b288021b
def Q54 := Q3 W Z0 8 0x88f04e84e84e84e84e84e84f04f04e84e84e84e88e88e88e88edb6db6db6dbe2b58a785f5624277013ca3da1da3d23da1d72e5c99a1da1ca3d71e68748f68768f60f68768f60fa0f5c196fe60f395868768f68768f28f555a1da3d23d6f668768f68768728f4c59a1d23da1da3da1da3da1da3d83c05668768768f68f5bb9a1da3db6db6db6dbe2b58a56240f0d297032c903823c11ed2023c11ec11e240f2079039c9207047823e40f207903a8ae40ec023c11f207903a692079039a9207903823c11f207903c81cd4903c81e40f207903c81e40e86c81db6db6db6db6f8b7ad62958903c34a200aca3c11ec11e011e08f047823d70e047823c11e62823c11f00f807c03e01e62823e01ec023c11e08f047a2a08f047823d15047823c11e8a823c11e5a023c11e08f0478aa08f047823e01e08f047a1a08f6db6db6db6dbe2b58a7a56240f0d28802f684718718f84718718f08f1878478475c5a11e11d70e84718718f847708f08f08f08f08e30e30e31f08e30e31e11e30f08f08f08e31f08e31f08e31f08f08f08e31f08f21f08f08e31f08edb6db6db6df16bdac51207869438160c7c23c23847c23c23b011e11f08f08f08f08f08f08f08edb6db6db6df15ac54112078693b809250e50f08f08e50e11f08f08f08f08f08edb6db6db6df16bc53d12078693b8078503a81d40ea0769140f207903b0a80f807c81d40ea075039c880f503a81d01ec281d8503a81e40f207407a03d40ea07503a81cd4503a81d40ea07503808ca0750391aa076db6db6db6dbe2b5a38a56240f0d288029b
def I14 := Q3 W Z0 8 0x110e887443a21d85443c21e10ec2a21e10e887443a21d34443c21d10e8872d110e88731510e887443968887503a81cc5443a21d776843a21d8503b0887443a21d10e62a21d10e887067910e887443b6db6db6db6df15ad1c534ab1206944017763863863863863e9031c31c12392380c78878870c70c70c70c70c7049831c31db6db6db6dbb5a38a6956200d277016b9076907483a41d766483c41d20e907483a41d8407b0907483c41e20e80f407a41d20e907483817c907483a41d20e90731520edb6db6db6db7c56b14d2ac48261a510041fc83983b120e60e60f20f20e41f20e60e60e60e60e60e60e60e6c3076db6db6db6ed6299958904c349dc052e2722760f44722784784722722760f22760f2272274475d5889d83c89d83d83d74e22760f227a0f22760f4475cf889c89c89c89c89d81d11c89d83d11e11d11d11d81d83d86db6db6db6f8ad629e1a55890a1c0a5223c23c23a23a23a23ae8c88f08e88e88e3c44744744732a23a07a07a23a23a23a07b0db6db6db6df15ac53634ab1213b80c1d38a714ea9c538a714eba30a744f83e13a2714e29c538a744e89c538c718e31c63a27c1e89d43b6db6db6ddac53c332b1213b00ca538a788f09e138a714e31c63c476db6db6dbb58a6c66562426600cb
def f30 := Q3 W Z0 8 0x247887847247247847847247247247287887287287648e48e48e48e48e48e6c2472472476db6db6db6ed629997d5890349dc063211d21d7ae4474478475e9a11d11cb44472d211d458474d111d11e11e11d11cb444744735111cd44874875e1a11e21d21cb448748731521ceb648740f688e88e88e98f223a239a888e8e7223af3c6a2f2c88e5a2239efc88e88e03f223b6db6db6db7c56b14beac481a50e06ab11e21d11d11e21e21d11d11d11e21d21d21d21da23a23a23a23a23a239b111d11d11db6db6db6dbb5b28a5f56240d2770181852140d1c23c4908edc23c23c23c23c23c23b6db6db6db7c5bd6abeac481a4ee01ff11e09d09d09d09d09d09e09e09d09d09d09d09d11d11d09d11d11db6db6db6db7c56b14dabeac484ee02912724ec3d1392784f09c9392724ec9c9392744e02f12724e49c9392744e49d9392748e49d87c2788e91d2392764e91c93b076db6db6dbe2b58a6d562427601eda38a38a3a278a3a278a3a278a3af0c28e88e90f80e28e28e28ebbb0a3a23a27b028e89e90f81f20f82a43a43a438a3a278a38a38a3a278a3a27a27870c28e89e28e89e28e28e89e28e28e89e28edb6db6db6ddac534ab121006943816cd1c51c51c13c13c13c51c51c0a38a3e9051d8a3c83c83c83c838a38a38a38a38a393451c51c51c51db6db6db6dbb58a5f5624200d27701af
def c84 := Q3 W Z0 8 0x18718744750f44750f44750f1875ef911d11f03e21d11d11d11d11f01d11d11c61c61c61c61c61d11f03d41d43d844750f44744744750f44750f50f5d3911d43d11d43d11d11d43d11d11d43d11db6db6db6dbb58a696656240d28702d9e39c738f31f27cc798ed1da3e47c8f91e63b0f49f31d76661f31f27b0fc8e71da79c738e71da79c769e71da3b4f38ed1c08638edb6db6db76b14ccac481a50c03f7473471473473476a8a38a39879238a38a39a3923afcd08f08e28e28e28e28e28e48e50e28e61f08f10e50e50e28e60ec51c51c51cd1cd1c5561473471473471471471473471473471471473471476db6db6db6f8b66d629589034a1c0b7e43c23a23a23c23c23a23a23a23a43a43a43a43b44744744744744736223a23a23b6db6db6db7c56b1508ac481a4ee02eb8e18e49e18e18e18e18ebeb063927863927927b5431d7ce0c74d031c31c91c93c31c31c13c91c93c31c93c31c31c93e21e83c31c31e21e21e83c31c93c91e81c31c31c31c93c93d32e0c70c70c724f0c724f24f36863927923927863923d07863b6db6db6db7c56b14c6ac481a50e06e98e18e18ec063863cd111d11c31c31e21c31c31c31c31c9a18e88f10edb6db6db6df1453d31ab120693b80a763863863863ad031c31c31e6818ec31c063a23863863c43b0c70c70c70c72e063a23c43b6db6db6db7c56b6314ac481a4ee031510f087443a21d10ebdf221e10e887443968887443c21e10e80f407a03d10e887443a21d01ec221d10e887443a21d73e443a21d10e62a21d10e8876db6db6db6dbe2b58a695f56240d2880251
def T37 := Q3 W Z0 8 0x90e90f10f82923923b07923b07923b07923d07d07b5491d83d21d7ae247247247247247a07487487487247a0f48748760760f6091d83c91c91d83c91c91c91d83c91d83d83c59624760f24760f24724760f2476db6db6db6ed6ca29a5589034a1c0c1a5182e243b2438605890e4872d090e487609890e487243968487068487243903c81e487243921c90e487207b0487243921cc5243921c90e487163890e487243b6db6db6db6df5f15ac534ab1206944013bca0850340d0540d00982c336db6df15ada4534ab120693c005e487447603911d11d11d682a207a23a23a23a23a23a43a43a43a43b44744744744736223a23a23b6db6db6db7c56b14d0ac481a4ee034508712909185848c0b384388438348491a421e10e5a421e10ea2c21e10f087843c21d7a6843c81e12421e10ee40ec421e10f08731610f087843c21c576843c21e10edb6db6db6db7c5bd6b14d2ac481a51005110a00c07068056e6db6dbebe2deb56956240d278009ddb6dbe2deb56856240d2670058843c24708704144a421c1a4248d210f087843afad087843c21e10e62c21e10e9a421e01f00f849087843c21e10f00f6210f087843c21cc5843c21e10e2b3421e10f0876db6db6db6dbe2b58a7a6956240d2880294
def p28 := Q3 W Z0 8 0x104e26418cc831876704e209e09e09e09e09cd904f04f04e31b413c4904f10ee09db6db6db6dbe2deb58a5636242770175980231b6db7d7c5bd6aac6c484ce00df04f06382704609904f04f04f04f04f04f04e6c82782789221e21e21e21e09db6db6db6dbe2b58a7a56362427701659392724e89d23e0724e8bc9392724e3e312745e89c9392724e4d24e49d1392745e49c93a2f48f83e83e1523a4748e49d17a476db6db6dbb58a5636242027601f490e90e90e90ecc48788788762a43c43a43a83a8399521d21d21d21cca90e90e5c48748748752c43a43b0a0e90e90edb6db6db6df15ad1c52b1b1213b80f0d076a0ea0ea0ea0ea0ec283a83a83c83a83a07a83b6db6db6db7c56b14ac6c48264ee022540ed40ea076140ea07903a81d01ea07503a81d40ea07503a81cd4503a81e40ea07407a81db6db6db6db6f8ad62958904c3408a20067e83d83d83e60d983d81e601983cd560f3557fe5fd983d7eea0f5f7983cd55f197b660f60fa0f60f60f60f60f60f5e3983e83d77e5db983cd56183d83d83d33e60f60f60f475983d75e3a5859e60f35583cf8660f60f023983db6db6db6dbe2b58a6956240d2970332
def H47 := Q3 W Z0 8 0x32472472472476091c91e81e81c91c91c91c13e81e81e81db6db6db6dbb58a5636242013277012a9850e50e44e44e44ec89c89c89c89c89c89c89c89c89ca1ca1ca1d913b6db6db6db7c9c56b14ac6c484ee02a741da83a83a83a83a83b0a0ea0ea0e81ea0edb6db6db6df15ac52b1b120813b807d48e48ec1e88e48f08f08e48e48e48e48e48e88e48ec8e48ec8e48ec8e48f48e48ec8e88e957123b23923b23a83923b07c23c83a83a83923b03923b23a83b07923b23923b23923b23923d23923b23a2399848ec8e48ec8e48ec8ea0ec1edb6db6db6df15ac52b1b120694381aa52761ec4b311cc9d87e61b993b27a4f49d93b0f64ec9d93a6ad49d939d5c88f3273e7993b0f61ec3330fa1ec2f30acc3d87b273d5987b6db6db6df15ac52b1b12143010844e89e43e149392724e49c9392744e49d9392724ec9c9392744e88b12764e49d13a8750e49e87a8750e49d8392764ea1db6db6db6ed6ca2958d8909d807866310c50ec89c30ec44e44e44e44e44e44e6ff113913913913943943943943913b6db6db6db7d7c56b14ac6c484ee02e33013058db6dbe2b5b48a5636242670075
def g20 := Q3 W Z0 8 0x91c91d83d11c91e11e11c91d91c91d91c91d5424715491d91d11d8f624724724724724744763b981c91d83e11c83d03d03c91d83d81d83c91d81d923923923b23923923923b23923b23b239f3c48ec8e48ec8e48e48ec8e48edb6db6db6df15ac5312b1206943819ac87847447447847847447447447487487487487688e88e88e88e88e6c4474474476db6db6db6f8ad6297d5890349dc05d60f44720f20f688e88e88e88e88edb6db6db6df15ac53127920693b806dd03b503a81d8503a81e01ea07407b6a07503c03d40ea07503a81d40ea0750398aa07503a81d8de503b6db6db6db6df15ac52b1209870694400e05076a0ea0ea0ea0ea0ec283a83a83c83a83a07a83a83a839b141db6db6db6dbe2b58a56282413277013fa076a07503a81e40ea07503a81d01ea07503b0a07503a81d40f207503a03d40ea07503a81d40ea07503a81d40ea07503a81d40e6636db6db6db6df15ac52b1b1209869440110c83a83b18ca0ea0f20ee41d03d41e41d03d03d03d41d41d41d35e907507507031941cfa640f50750762f941e41d41ce46141d03d41c74e50750762d941cc590753141d8ae40f33141cc56db6db6db6f8ad62958d8904ca1c0af79075075075075079075076141d41d41e41e41d03e41db6db6db6dbb5b28a56362413277011e
def E20 := Q3 W Z0 8 0x51e51c51cb4951aa28f28e28f2a326c28f08e9a423b25d08f08ec930a38a38a3ca38a3ca38a38a3ca38a3c23c438a3c8b08f21f10f21f08f10ee21e21c51e41c51c51c51e51e51d3561479471479471471471479471479471471479471476db6db6db6f8b0ad629589034a1c0d7742903415006816098db6db7d7c5856b14ac481a4f0015308e90ed21d21e11e11e11e11d21da43a43a43c23c23c23c239b211e11e11db6db6db6dbe2b58a7e56240d277016191c91e11c91c91c91c91ca1d923923923923923b6db6db6db7c58514f4ac481a4ee021740ed40ea076140ea07903b680f503a81d40e80f503a81d40ea07503a81d40ec57281d40ea07645940edb6db6db6db7c56b14ac4826201a510038941da83a83a83a83a83b0a0ea0ea0f20ea0e81ea0ea0ea0e6c5076db6db6db6f8ad62958c8904c9dc04ff0e30eb0e30e30e30ec61c61c61ca1c61d21d21c61c61d61e41c61d41da83c83a438c3ac38c3ac3943a478c3ac38c38c38c3a68c30e30e30eb0e50e91e30ea0e04b0c38c3ac3ac39b461d61db6db6db6dbe2b58a5624100d28702ca80f680f407c03d01e80f407a03d01e80f6101e80f680f407c03d01e80f6d01e80f407a03cfa6407a03d01e80f40799880f6db6db6db6dbe2b58a625624130d2880204
def Q73 := Q3 W Z0 8 0x31c31c31c31d8638638638a3863863a43863b0c70c70c70c70c71474876db6db6db6f92d6ca295890349dc055283a83b5075075075076141d41d41d682a283a83a839d141d03d41d41d41d41d41d41d41cd8a0edb6db6db6df15ac52b12108693b80d1d03a81da03d40ea076140ea0739052281d01ea07489211966503a03d40ea07503a81d40ea0750398aa07503a81d95e503b6db6db6db6df15ac52b1209890694401005076a0ea0ec283a83c83a83a07a83a83a83a83a83a83a839b141db6db6db6dbe2c18a5624130d277013fa0ed41d41d41d41d41d850750750790750740f50750750736283b6db6db6db7c56b14ac6648264ee027f10728911194e883c44710771077107883c03e01f11220f1077107619460a91076e01f00f883c41d35e883c41e20f107883c41e20e96441db6db6db6db6f8b0ad62958904c34a2008de41d41d41da83a83b0a0ea0f20ea0e81ea0ea0ea0ea0ea0ea0ea0ea0eac5076db6db6db6efed62958904c349dc05934290346c4c6db6dbe4e2c2b58a56240d278008e
def J46 := Q3 W Z0 8 0x907720ea0f20ea0ec283a83c83c83a07c83a83a83a83a83a83a839b141db6db6db6dbb59f8a5624130d2770158a0ed41d41d41d840f50750790750740f50750750750750750750732a83b6db6db6db7c52914ac48261a4ee02af41db5075079075076141d41d41e41d41d03d41d41da83a83a83a83a8399541db6db20acd336db7c56b14a048261a4ee02f909da13a13c13a13b084e84f04e84e84ed09d09d09d09cca84ed03d03d09d09f8ad628904c34005dc04fe83b5075076141d41e41d41d03d41d41da83a83a83a83d5141d41ccaa0edb6db6db6df15ac52b12098393b80abe3863ac3863863a63863863c6818e18e18e18e18e88f10ea0e18e88e89e18e88e18e30e30e30ea0e30e18e18e18eb0e18e18e18e98e18e18e98e88e89e18e30eb0e18edb6db6db6df15ad1c52b09869438142488507283941ca0e507640f283941ca0e507283941d8283941c746518a0e40f283941ca0e507283941ca0e507283b16c5076db6db6db6dbe4e2b58a5624130d2880207c74d031cb40c70c765f831cb1c31cb1c31c31cb1c31d8638639278a39278638a39278a3863863923863963943b2ec18e50e5a143863863b2872872470c72c70c72c70c70c70c72c70c70c70c72c714724f0c7247027831db6db6db6dbe4e2b58a56240d2870328
def s85 := Q3 W Z0 8 0x3a076054a07a07a0772503c07d03d0940f40f40f40f40f40f40f40f40f40e4da07a076db6db6db6ed62958908480349dc06032472472472476091c91e81e81c91c91c13e81c91c91c9a48f40f40edb6db6db6ddac52b2412100993b80a5d07283941d9e6883941d941d941d941c81e507883b050760a0e507883c41c81e40f283941c0ce283941ca0e507283941ca0e32941db6db6db6db6f8b26d62958904c34a20088641d41d41da83a83b0a0ea0f20ea0e81ea0ea0ea0ea0ea0ea0ea0ea0eac5076db6db6db6f0ed62958904c349dc0592423903c84903b12076201f2072892119d6903b7207903c03c32064903b7207807c03e40f20751640f2072d240f207903c81e40f207673a40f207903a8b2076db6db6db6dbe2b58a562419130d2880272ca1d8a0728728708fa07a07a0728728728728728728728726943b6db6db6db76b14ac4830261a4ee027f41da83a83a83a83a83a83b0a0ea0ea0f20ea0e81ea0ea0ea0e6c5076db6db6db6f8ad6295904904c9dc052e41d20e907483b37c907883c41d9b6483b7107483a03d01ecd73407a41d20e90751520f107483a03d20e907883a41d01e907483a41d20e9076679a41d20e5a241d20e907029920e907483b0bc9076db6db6db6dbe2b5a38a5624130d28802ea
def Y18 := Q3 W Z0 8 0x90ed21d21d21d21d21d848748748788748748748736243a07a43b6db6db6db7c56b14b0ac48264ee027f41d20e507283941d941c81e5072838283b040f283941d20e507207941ca0e507283941ca0e507283941c65283b6db6db6db6df3715ac52b12098694400f152281d40ea07680f503a81d40e140ec244908d13281d40ea0739140e80f503a81d40eb2281d40eb20a4503a03d40ea07503b2eca07503968a07503a81d40ea07503a81d40ed0f281d40ea0731540edb6db6db6db7c56b14ac4840261a51005dd41da83a83b0a0ea0f20ea0e81ea0ea0ea0ea0ea0ea0ea0e6c5076db6db6db6f8b1e2958904c349dc04fe83b5075075075075075076141d41d41e41d41d03d41d41d41cd8a0edb6db6db6df15ac52b24120993b80a5d0eca1ca1c23c23c23ca1ca1ca1d8560a1c23ca1da0ea07675a81da06a0780fa07287254a1d6408f61681da4a0767fa81d642874d98a1ca1ca1d1de2873eb8a1ca1c0ae28728767d8a1ca1d8be255866287591b6db6db6dbb58a562420130d2870303ca1d8a0728728708fa07a07a0728728728728728728728726943b6db6db6db78f14ac4840261a4ee027fd03b142503d0394940f01f40f40f40ec503d03d03d03d03d03d03b1681db6db6db6dbb5a1562420130d2770159
def E78 := Q3 W Z0 8 0x283b5075076141d41e41d41d03d41d41d41d41d41d41d41d41cd8a0edb6db6db6deb5ac52b12098693b80a5d40b1b6db6f8b5ed62950904c349e001d644720f22483b120f01f20f20f949079079079079079075636db6db6db7c56b14ac38261a4ee025b01ee01f00f080f407a03db407a03d01ec203d01e80f407c03e01eca203d01e80f407a03cc5407a03cb4807a03d01e80f407b4bc80f407a03d01ea6203db6db6db6db6f8ad6295948904c34a20098e43b4874874874874876121d21d21e21d21d21d21cd890e81e90edb6db6db6df15ac52d2b120993b809fc07a03d01f00f807b407a03c203d01e80f407b080f407c03d01e80f407a03d01e80f407b49c80f407a03d01e80f2b101edb6db6db6db7c56b6114ac48261a51003fd41da83a83b0a0ea0f20ea0e81ea0f20ea0e81ea0ea0ea0e6c5076db6db6db6f8ad62958904c209dc04fe03e01e80f4078407a03e01e80f407a03d01e101e80f40798a80f407a03e01e80f407a03d8ee407a03d01ec7b203d01e6a203d01e80f407a03d01ed1f203d01e80f40798a80f6db6db6db6dbe2b58a564f24130d28802aa
def N38 := Q3 W Z0 8 0x220f111c41c144289107807c03e22441e20f1071107883b56d1070680d220f107649a20f107883b25d10788396900f807c41e20f107883b55d107883c41e20f10761ba20edb6db6db6db7c56b14f4ac48261a510053b871871871874871871871871871874871871876db6db6db6f8ad66229584c349dc041e43a43b4874874874874876121d21e21d21d21d21cd890e81e90edb6db6db6df15ac6452b120993b809fc8840f207903c81e40f6c81e081e40f207903d8207903cd4207903cd4207903c81e6a054207903c81e40f207903c81e40f207903c81e36103db6db6db6db6fa78ad62958904c34a20090681d40eda03c34ec91140ea07503a81d40ec281d40ea07503aa8a07128a07407a81d40ea076a5940ea072d140ea07503a81d40ed47281d40ea07503998a076db6db6db6dbe2b58a565424130d288026e90ed11d11e11e11d11d11d11d11d21da43a43a23a23a23a239b111d11d11db6db6db6dbe2b58a6156240d277016090ed21d21d21d21d21d848748748788748748748736243a07a43b6db6db6db7c56b14b6ac48264ee027f107289111a7e889107883b883b4ed00f8078889107883c41da6e883b100f0a815220f10755220f10725620f107807c03e20f1073efa20f107883c41e20f107883a591076db6db6db6dbe2d7b58a5624130d2880299
def H23 := Q3 W Z0 8 0x2446bd8a0eca0e1ace207903ca0e507283941ca0e5070507283941c7464d8a0e40f283941ca0e5076bb8a0e507283941ca0e5076238a0edb6db6db6db7d7c56b14ac48261a51004634405200d054290342918866db6dbe2b5b48a5624130d27800bda0f20ea0ea0ea0e141d41e41d41d03d41e41d41d03d41d41d41cdfe5076db6db6db6f8ad62958904c309dc055a41da41c3488907407a03d20e907483b0907483968907483a41cb4483894483a41d20e5a241d20e5a203d20e907483a41d20e907483a41d20e66241db6db6db6db6f8ad62a1958904c34a20096220e5122235ad111ace6e20e220f00f700f889107883c41d80680d220f107807c03e20f107883b58d1077107883a3cd107883c41e20ec3f441db6db6db6db6f8b7ad62958904c34a20091283a83b5075076141d41e41d41d03d41d41d41d41d41d41d41cd8a0edb6db6db6deddac52b12098693b80a5d20010c61d9b6db6faf8b7ad558904c349e0023683b5075076141d41e41d41d03d41e41da83c83a83a83a839b141db6db6db6dbe2b58a5624130a2770142
def D58 := Q3 W Z0 8 0x6510241d20ed20e9076cd920e80f483a03d20e907483a41d20e9076120e90765f920e9074d02a241d20e9076cb920e9072d101e907483a41d20e907483b64c907483a41d20e90748394a9076db6db6db6dbe2b5b28a5624130d28802d7a1cc1d943983b287287609428728728728728728728728728736143b6db6db6db7c5b96aac48261a4ee029743943943ad19438a850e50e50e50e74287650e41e50e50e50e50eca1ca1cd850e50e50e50e50edb6db6db6df1605ac52b120693b80d150e50e50e50eca1ca1ca1ca1d828728728728736143c43943907943b6db6db6db7c5756b14ac48264ee029541da83c83b62d20ea0e81f01f20e81e81ea0ea0ea0f20eceb283ac8c283a07a839a8a0e9a483b61d20e9a207a8b20eaa283a6eca0ea0ed83283a83a83a3dca0e7e3283a8381bca0ea0ec631a8c4b283968db6db6db6ddad9452b120986943817b6a0ed41d145075075076103d41d41d41d41d41d41d41d41d8aa0edb6db6db6dee5ad92b12098693b80a0544874874875a243b48748740f487487487487487690e90e6c4874874874874874876db6db6db6f02d6ca295890349dc05f687287690e50e50e90e50ec1439439b0a1ca1ca1d21d21c83d21db6db6db6dbbab5b28a562413277013e
def e91 := Q3 W Z0 8 0x63863b6ec18e98e18e98e98ed50c74c70c715634aa863a63863863863b6dc18e88f10f20e18e98e88e89e89e750c74470c74876d9921e21d21cb46121d41c31c31c31db5e0c70c70c74c744744f0c748707b831db6db6db6dbe2b5a38a562407287030bc70c70c72a863863863ad031c31c31d41d41ce910e90ec063863863a43a43b6db6db6db76b654714ac480e4ee02c78e18e18e18e18e18f10f20f12443b0c70c78878876db6db6db6f8ad68de958901c9dc044e8e28e28e95147147247247720a38a3b028e28f20f20e28e28e28e28e28e0970a3b6db6db6db76b4714ac48400e4ee02eb9c19c19c19c19cb80ce0ce0ce2d0670670671683383383397019c91c19ca1ca1c7848e48e48ec36db6db6db7c5716b4714ac484ee034931d63b4f58eb1e63cc768eb1ea3b4768ed1d63ac769ec3ca7ac7667987b4758eb1e63d4f58eb1d63b4f68ed3d63b0f079963b6db6db6df15ac52b120394300f96d19b3e6c79afe6b99ade6d5f354cd4f350cd3334acd23346cd17342ccf733bcce3332cc2edcb7f331ccc332dc6ab2acc9f323cc87320cc7f31cc6aadacb632cbc9c325fc967257c8fb217c7e71edc71f01cc01331acc67314cc4f309c6ab6db6db6db7c56b14ac48261a52e06bd9440907483b483a41d01e907483c44483a41d8483a41d34483a41cb40680d120e90735120e80f407a41d20e907483a41d20e9074839589076db6db6db6dbece2b58a5624130d288023d
def o93 := Q3 W Z0 8 0x31c31c31c31c31d6818e18e18e550c70c70c75075073a243a43b018e18e18e18e18e5c0c74874876db6db6db6f0ed68e295890349dc06a31c31c31d863863863a83a43b618e18e18e90e90edb6db6db6df15ad1bf2b120693b8087e386395431c31c06386380c70c71470c74874870c70c704d831c31c31c31c31db6db6db6dbc9b5a38a56200d277016b8891070c9110a5883c41e20e52b73d107883b71d107903c81d458891076220ec441e20e49222370d107883b7107903c41e20f1078838ab107883c41e20e07f441e20e4e441db6db6db6db6f8ad68e2958906434a200a9b72c3200194807b038db6db7d7c56b46ac48321a4f00153c6db6df15a51ab120c86933802f48940f22483c83c83c8920f20f20f20f20f20f20e9c9076db6db6db6f8a8de9589064349dc04968e28e28e95147147247247720a38a3b028f20e28e28e28e28eb414714714714703b851db6db6db6dbb5a38a5624180d277018a
def j11 := Q3 W Z0 8 0x29cdb6dbb5a3975624200d2670062a38a38a3a5451c51c51d81471479079071471471471476a0a38a38a38a3828c28edb6d8946fb9b6dbb5a38a5024200d2770188a70a70a752b0a70a76029e09e09c29c29c29c29dc814e14e14e09f053b287650e14f6b471448401a002ee02a7471471474a8a38a3923923b9051c51d81479071471471471475a0a38a38a38a3822c28edb6db6db6de3d1c52b12100693b80c54838c922295bd6907a07a0772483c83b120f22483c83c83c83c83c83ad241e41e41e41c10e9076db6db6db6ed68e85589080349dc06860cdb6dbb5a3935624200d267006293893893a3449c49c89c89da824e24e24e24eb41271271271276049c49c49c1fe1279079076db6db6db6ed68e29592090809dc065a43921c90eddf421c90e487243921cc5243921cb4243921cc5243c21e10ea2921c90e487243b76d087243941c90e5072838ca487243b75d0876090ec141c90e48707d890e487243921c90e32921c90e4876db6db6db6dbe2c9b5a38a56240d2880302
def g33 := Q3 W Z0 8 0x54483a41d20eb2241d20eb2241c3244429520e90770d920ee13281d20e907503a81ce469070907483b090706911234483a41d20e5a241d40e907483a41d20e907483a41cb4483a41d20e907063920e90727120edb6db6db6db7c56b4714ac48401a510062dc2e50750772283c8980ea0ec283a83c88a0ea0ea0ea0ea0ea0ea0ea0e0c3283b6db6db6db7d76b46ac48401a4ee02d97e6db6ddada51ab121006933803158a200d03405d81c6db6dbe2b5a37a5624200d27800a3a3a4a28e4ab82ce070a38a3b80c28e48e28e4a923b7ecd239413c13c51dbae14714751581475dd891c51dbe69076e1a41dbde907a079071474e5851c51d641476d99646a8a38a3a3fc28e7eb0a38a382dc72302cc28e28ede70a3b6db6db6db76b4714ac48401a50e0687471472472472a8a38a3b028e28ea0ea0e28e28e28e4d147147147147147057851db6db6db6dba3948a5624200d2770175a394728e91f03e0728e93ca394728e51d2394749e61d479879298750e61ca3a4f28e51ca3a4f28e93ca394749e51ca3a4f28edb6db6db72914ac48401a4ec03e78a38a39238a38a38a3b147147891bfe147147147147147147055851db6db6db6dbb5a37a5624200d277014d
def j19 := Q3 W Z0 8 0xc70c70c762863863863ad031c31e21d21d80c70c70c70c70c72e063a43a43b6db6d9447179b6ed6ca8e294090349dc05db1c63b0f18e31c638c718e91e43b0718e91c63a8761ea1e438c750e7450ec1c638c718ec3c638c718eb1d23a4f18ea1d878c76db6c957159b6f8a52294090349d808131c31c31c31c31c31e21e24887618e18e18e18f10f10edb6db6db6df15ad1bd28120693b808fd3853b8bc14e94e14e94e94ee50a74a70a75162c715829d29c29c29c29d853a13b7dc84f04e84e563014e14e14e9cf053853a53853a53a539d429c29d29d09c21e0a70a7427827907487691ec29d21d09d41d09c29d29f8ad68e2890340061c0be69c29c29d8a14e14e14eac614f04e84ec05385385385385397029d09da83b0a7b5b2a38a240d001770142a714ec3c538a714e29c53a2761e89e138a744e6c14e29c53b0f14e29c53aa744ec3c538a744f09e838a750e89d83a2714ea9f8a52289034005d8073a63ac769eb1d63cc798ed1da3d4768e93da3ac768ed3d87d0f58ecd730f68eb1d63ac769eb1d63ac769ed1da7ac761e10b2c76db6cd57119b6f8ad629409034a18081253aa771ea9d53ca794ea9dc3b8f61f43d53b34ca9d53aa771ea9d53aa771ec3c20e54ee1dc3b87b0ee1d47b8761ee1d53b8fe2b58a240d0018601ce
def P73 := Q3 W Z0 8 0x30c70c70c70c7487507487891863863863863a43a43b6db6db6db76b6546f4ac481a4ee0233863863863863943983943c48c31c31c31ca1ca1db6db6db6dbb5a39f7a56240d277010dc70c70c70c790788789221d863863863c43c43b6db6db6db7c54728f4ac481a4ee020f9c19c19d833833833833c23c43c23c2908f08edb6db6db6dbe2b5a38c7a56242770109843813c09e9a013e10e04f027ca9087843969087843a8b087843c21c55027c21e10f08725610f087725809f1078838843c41e20e9a424843c21e10ec441e10f0873f7a10f087843c21e10e96421e10f0876db6db6db6dbe2d7b5a38a56240d288030488704f04f88704f90789221e41e21e21e21e21e21db6db6db6dbe2d7a37a56240d27701149f207027813d94903c81e40e4a813c09f2079038903c81e40e6a013c09f2079039692079039a804f027a03d01ec481e40f207903c81e40e66481e40f207903939207903b6db6db6db6df15ad1c52b291206944014ce3863b8fc18e98e18e98e98ed50c74c70c75163471d831d31c31c31c31dc6e0c74478879070c74470c74876fd921e21d21cb46121d41c31c31c31d3a60c70c74c70c74c74c736863863a63a23a27863a43844c18edb6db6455c666dbe2b5a38a50240d2870323
def E32 := Q3 W Z0 8 0xc70c70c75a063863863863a43e03a43b090e18e18e18e18e90e90edb6db6db6df5dad951ab120693b80a2e3831c18e9a031c18e0c7063c680c70639680c7063b9dc0c7063831d45063831c18e018e447063911c88f8a424063c21e10e92c21d8063831c18e4e031c18e0c7063a380c7223c21db6db6db6db6f8b7ad68e29589034a200af71c31c31c31d6818e18e18f340c70c70c7018e88e18e18f10ec31c31c31c31cb818e88f10edb6db6db6df15ace452b120693b80c9e3831c18e0c7063c680c7063831dcde063831c18e0c700c7063c21c18e04f027e280c7027813c09f09210f0878438843c21c18e0c7063831d1c063831c18e903031c18ee6b031e10f0876db6db6db6dbe2b5a38a7a56240d28802cbc70c70c70c7018e18e48e48e18e18e18e18f10e18e18e18e18e18e2d0c72478876db6db6db6f8a5229e95890349dc05cb3833833833a7019c19c19c5a0ce0ce0ce0ce5c0670670670672e033a43a4397111d11d11d11d86db6db6db6f8ad68e322958909dc06931dcc60c772f831c31dcb60c7618ee5706396818e18e09f10ee4b483863c83b8dc09e09e18ee13380d10f10edc7443c43b8879070c70c70c74eb831c31c31db6e0c7729831e21cfe60c788708b831db6db6db6dbe2b5a37a56240d28702e2c70c70c714748707031c31c51d21db6db6db6dbece2a37a56240d27700e0
def s37 := Q3 W Z0 8 0xc70c70c730730732a43943b018e18e18e2d0c70c70c72872876db6db6db6e8e524a295890349dc04db38338338338b419c19c19c5a0ce0ce0ce0ce3c0671470671871871a8a38a38a3b0db6db6db6df15351ca452b1213b80bbd3ca7ba4cb1d63ba3ce6f34758e53ca7a4f49eb1ca7b81cc3ca7ac766d987b0f58eb1ca7ba2cb1d63ac769ed1da7ac761e1232c76db6db6dbe2948a56240d28601ffc718e31e2a31ca38c728e31c63d0750e31d438c729e31d43a8760e31ca78c718e53c638c718e53ca394f18ea1d878c76db6db6db94928a56240d27601dcc70c70c75a06386386386380c72470c70c7887618e18e18e5c0c70c72478876db6db6db6f8a7252295890349dc059b386715e19c338af0ce19c338674f18338670ce19c538af0ce29c3386705e19c338af28e63c339470ce19ca394730edb6db6db7c54d2914ac484ec03ab8e18ee83063863b9fc18e18e58e58f550c70c7658e031cb1c31e340c72470c724724f04f04f0c724724f0c728795180c728770d8a1db9e287a070c70c72c70c70c70c74f7831c31c31cb1c91c93c31ca1c23e0c76db6db6db6faf8ad68d589034a1c0c3f1c31c31c31c31d863863863827827827b85cdcb30c70c70c704f08d9b6db6db6dbe2b5b4a356240d277014e
def L90 := Q3 W Z0 8 0x31c18e0c775d818e0c70638aa0c70639680c7063831dd6e063831c18e0c772b818e0c7063bacd087883831e20f10749610f107849087843c21e10f0876018e0c74fb818e0c7063831c2d063831dd5e063831e10f0876db6db6db6dbe2b5a3948a56240d2880326c70c70c72a863863863863863983983994a1ca1d80c70c70c70c716863863943943b6db6db6db765472914ac481a4ee02f78e18e18e550c70c70c73073073a443943b018e18e18e18e5c0c70c72872876db6db6db6ed68e4a295890349dc058f1c31c31d863863c43c83c4910ec31c31c31e21e21db6db6db6dbe2b5a37a56240d2770116ce0ce0ce0ce0ce0ce0ce9c067067067168338338338b419c19c19c19cb888e0ce90e90e5c44744744761b6db6db6dbe2b5a6a38a562427701bcc714f0c714f14f753831c53c31c53c53daa18e18e18ea2863b9bc18ee77063a6818e18e28e29e18e29e28e29e18e29e18e09e18e18e29f10f21e18e29f10f21e18e29e18f10f10f20e18e18e18e29e29e9f30638a78638a78a79b431c53c31c31c53c51c53c31e21e43c31db6db6db6dbe2b5948a56240d28703c8c729e31ca78c75a0c718e31ca38c728e31c63b0750e31ca7a8718e31d43a8760e31ca78c718e53c638c718e53ca394f18ea1d878c76db6db6dbb2948a56240d2760208c72c70c72c72c76a863863ba7c18e58e18e18e18ee57063923863963923927927b8ed10f20e18e48e18e50ee0b143c439438e8c1439838638638639638639639639b431dd360c70c70c72c724724f0c7287093831db6db6db6dbe2a3948a56240d2870314
def H46 := Q3 W Z0 8 0x6396818e2abaecea7063bb6c18e9a3adcd50c70c772f831ddae0c74875079078870c715541dc7e350ea18e09e90e90e90f10edc3243a68c243a83863a81c18e18eed306386396818edbb1686d0c70c7483921cfee0c748709b831db6db6db6dbb5b2a38a56240d2870343c70c70c72a8638638639839839d121d86386386397031c31c31ca1ca1db6db6db6dbdfb5b28a56240d2770154c70c70c70c75a0638638639d031c31c31ce890e18f80f80ed44876121c31c31c31c31c31c31cb890e90edb6db6db6dee5ad951ab120693b80dee70670670674e0338338338b419c19c19cb80ce0ce0ce48e0ce50e50e3c24744724761b6db6db6dbbab5b2a38a56242770183c78c70c715634aa863863badc18e18ee5b063c63863943983863c63c23c27c279d431e11c31e11ca1ca1c31e21dd962874d182873070c7501831c31e31c31e31e31cda18e18e18e18f18f08f09e18e50e133063b6db6db6db76b473f14ac481a50e0617471471474a8a38a3923923b9051c51d81471479079071471471471475a0a38a38a38a383fc28edb6db6db6ddad1c52b12100693b80d158f31ea7ac758f31f2b31da3b47a8f31ea3d4761e53e63cc7a9f31d9be61f51d63b4f58eb1d63ac758ed3da3b4f58ed1c25e58edb6db6db76b3f14ac481a50c03f58e58e18e58e58ed50c70c72c70c72c70c70c70c7618e48e18e58e48e49e49e758472470c72470c724724f8478870c7287650e48e18e18e18e58e18e58e58e6d0c72c70c70c70c72c724724f0c7247095831db6db6db6dbe2e1b58a56240d28702fd
def C31 := Q3 W Z0 8 0xa38a38a3a238a3c83c83b120e28e28e28e28e051c51e5888edb6db6db6df1453d2b20920c93b8098d1c51c51c51c91c51e41d8907907907528a38a38a3ab051c51cb828e48e28e28e28e6c1476db6db6db6f8ad62958b490649dc06469c29c29c29d5814e14e14f2c0a70a70a7014e84e14e14e14e14e14e6c0a70a72e213853853c43b8876db6db6db6f8ad672295904909dc06d253aa765ea9d53ca794ec9d53d2764ec9d93aa754ecbd53b2f94ea9d53bbbcc9d97b2754ea9d97b0f25ea9d9ce61ec9d939eac4bdb6db6db6f8ad629590490a1808029c53aa714e29c53ca714e29c5392714e29d138a714e29e538a724e8bc538a714ea9e138a714ea9d43a8744ea1cca29db6db6db6f8ad62958b4909d80773b9cee33b7c98e6aa639aaecf3b1c98eec33afceab3a8ce97263ba1c98ee7b39cce67227a27b93ce472639aa89ee431aae27227a27a63b87ce0f378cdd3338cccb30bbf2e0c98e98eb33283c98e98e6aa63b6fc6ab6ac98e98e90b2279fec98e72704ec98edb6db6db6df15ad1c52b120694b81c9e0c700c70639680c70638aa0c7063831e34063831c18e2a831c18e0c72d018e0c7063b98c0c7223831c88e4472d018e887848887443b00c7063831c18e0c70639380c7223a21db6db6db6db6fb38ad68e29589034a200ab70638063831c55063831d34063831c18e2a831c18e5a031c18e5a031c18ee7f031c18e0c70639680c7063a21d20e887063a41d20e5a031d10e887443a21d8063831c18e0c70639380c7063831c18e4e031d10e8876db6db6db6dbe2b5b2a38a56240d288031e
def q67 := Q3 W Z0 8 0xc70c70c7618e18e48e18e18e18ec31c31c31c91e21db6db6db6dbe2b59c7a56240d2770118c70c70c70c70c70c7887618e18e18e28f10edb6db6db6df14e453d2b120693b807ed1c51c51d2a28e28e051c91c51c51c51d8a38c38a38c38c3ad061c51c51c51c51d6828e28e28e28edb6db6db6ddace452b12100693b80d663863863863ad031c31c31e6818e18e18e031d11c31c31e21d863863a23c43b6db6db6db7c56b3914ac480c4ee02cd83b1838c1e40ec31838c1c60eb20c1db2838c1c60e3072838c1c60e307283c81c60e3072d060e3071838aa3076db6db6db6dbe2b58a562419100d28801e191c91c93c91c91d11c91de0e2476472476476476a923927923927923b23a2392a48e48ec8e48e48e49e48e88e48e48e49f10e48e88f10e48f41f10f41e48ec0f41e48e48e48e49e48e48e48ec8e48ec8ec8e6d247647247647247247a0f2476db6db6db6f8ad62995589034a1c0d9a4724724744724744724788780f2474472472478876db6db6db6f8a29e9955890349dc04528e28e49e28e28e28e28eeff0a38a39238a38278278a38a39278a39278a38a38a3bbec48e49e28e28e28e49f20f41ec483c83c83d03c83d078a38a39278a3927927b3451ddee1472b091c93c51c93db6db6db6dbe2b58a5641241928702e2
def f27 := Q3 W Z0 8 0x628e051d21c61c51c51c51c51caa28e30e30e30e28e28e28e28e4d1471471471476db6db6db6ed629e9589060349dc05d70e1870c3861ca50c3861c30e52861c30e18779ba20f2070c3c41d8883c41d861c30e187799830edc41c30e1870c3861c30e2a861e20f1070c3861ddee0c3b6db6db6db6df15ace452b120c869440137e1c61e41e41c61c61c61d21c61c61d21e41c61db6db6db6dbe29c7a5624190d2770107a38a38a3a5451c51c0a39238a38a38a3b1871471471471475a0a38a38a38a3b6db6db6db76b3914ac48301a4ee02cf8e18ef2b0639a818e5a3c9cd50c74d031c55747aaa18ef23063863863bc7cf1b00c70c78870c70c735111cd40c74470c70c778ba21c31c31cb488751431e21dc43c83863863863a84c18e18e5a063bc4c5a1b431c31d2264473ff831e21c28e0c76db6db6db6f8ad67229589034a1c0ddf1c31c31caa18e18e18eb40c70c7018e18ea0e18e18e90ec31c31c31c31c31cb818e90e90edb6db6db6ddad94e452b120693b80c9e3863863cd031c31c31c063863c23863943863b0c70c70c70c72e063c23943b6db6db6db76b393714ac481a4ee02cd8e18e031c31c31ce8c31c063863863b0c70c70c70c70c71470a19b6db6db6dbebe2b59c56240d2770141
def j37 := Q3 W Z0 8 0x143943b060e60e50e50e0a1ca1d2a50e50e60e50e50e50e50e50e50edb6db6db6dc53d2b12100c8693b80a5423a43a87c23a43a87a43a43c23c23c23c23a43a43c23c23c23c23a87c23c23a43a43a87a43a43c43a43c23c23c23c87c23c23a87c23c23c23a87c23a87c23c23a87c23b6db6db6db7c5936b14ac321a50e05158e29e18e29e18e18e29e18e29e18e5a063863863863bd4c18e29e18e29e18e18e28e18e18e48e18e29e18e29e18e18e29e90ec31c31d21d21d41c31c53c31c53c31c31c31c53c31c31c31c53c51c53c31d21d43c31db6db6db6dbe5e2b58a56240d2870319c70c70c70c70c70c7618e18e28e90edb6db6db6df2f1453d2b120693b8072c8e48ef4b123a23827827923a27b048e48e48e88e48ef33123ac848e89e88e89e60f22983a83983923a27923923923a27923a27923923a27923923a27a27b5491d13c91d13c91db6db6db6dbb58a562419180d28702a391c91d8247247048e48e952473073072472472472472472476db6db6db6e29e958906460349dc04cbd0cf3f24fd0fa1f43a4f49edc333ac93f43d87d2d87d0f61d27a86d61ec3d87d1fa1f47d8749e14f587b0fa3ec3b6db6db6ddac52b120c0694300e7e28e051c91c51c51d8c38a38a38a3ad051c51c51c51c51db6db6db6dbdeb58a5624180d2770127
def E70 := Q3 W Z0 8 0x30e1870c394a1870c3b0c38883c81c30f107883c41d861870c3861de860c3861db883861c30e1870c38aa1870c3c41e20e1870c3a381876db6db6db6dbe2deb58a5624190d2880232c3861c30ef7730c380c3861c90e187243861c30f1078838883c41e20ea2861c30e1870c3bcfc1870c3bc7c1870c3861c550c3861cb4243861c30e18750f830e1870c3861c550c3921e20e1870c3a381876db6db6db6dbe2b58a7a5624190d2880300c38c3c838c3c83c83b030e30e30e30e061c61caa90e30e30e30e90f20e30edb6db6db6dd9453d2b120c8693b80b0e1c61c61c61c61c61c23c23d21c61c61c61debe9076e3a41e41d346061e41e03c61dea61877a5861de3679b80c38c3b9bc52d5461d21de0e18718718718718748b861dede187487403861e41c2ae18718777f861db6db6db6dbe28a7a5624190d287030fc72470c70c78878878876031c31c31c31c31c0638638b491db6db6db6dbe28c8a7a56241927701308f047823c11e08f04794a08f047823c023c41ec023c41e20f91411e08f047aa808f0479a808f04796808f047823c11e08f047823c11e2a823c11e20f047823cac047b6db6db6db6df15ad8452b120c869440146c7823c11e08f008f047823c11e08f207b040f207903d45047823c11e08f65011e08f047823c11e08f51411e08f2d011e08f047823c11e2a823c81e08f04799808f6db6db6db6dbe2b58a564f24190d2880283a1ca1debe28748708f08f28748f60a1ca1ca1d21ca1d23cc1d43cc1e4530750730728778b8a1d6428748f48748f28748f30750f50f6a943a47943943943a47943a47943943a47943943a47943943a47a47b54a1d23db6db6db6dbb58a562420190d2870318
def l90 := Q3 W Z0 8 0x84e91d23c2748f09e13a4748e91db6db6db6f0ed62a055890998033a4e24e24e6c127127127127328a38938938938f18938938938d449c49c51e11db6db6db6db7c5c3ab6b14ac484ee02db23c13923c13b247247827827827827827827247648e48e48edb6db6db6df16adac53f2b1213b809951e51ef8f3e2c51ef7f3decf73147947947947bdacf67147947bd8d41ef5b30dd333bd41f41e51ef571479aaf4f3d1cf3b3cbcf0f321c51ef0b1479aa51e51e51ea27147d07947a46c51e80b147d07859c51e51ef031aaef31479aadb6db6db6df15ac52b120c8694b81a461c61deee18789461ca1c61ca1c61c23c23d41d83d850760f18728f50750750760718728f18728f28f6a8c3bcac30e9a1439478c39478c39478c38c39478c38c38c39479439478c3a83b078c38c39479479b461ca3db6db6db6dbb5b28a5624190d2870317c3861c30ef87061d861c061c30e187143861c30ef83061e1230dcf061c30e6a061c30e5a061c30e1872d030e187791830e2870c3861c30e18715430e187143858c1870c38b81876db6db6db6dbebe2b58a5624190d28802b4c38c38c38c38c38c3868c372c30e30e30e30f34187187050e30e30e50e15f0c3b6db6db6db7c56914ac48321a4ee02df918c8a2349034490a46db6dbe2b58a562421190d27800ad
def j36 := Q3 W Z0 8 0x411c21e10f55208e10f087843e08f0472d208f0477dda08f047823c11e08f047823c11c043c21ec043c21f047823959047823c11e08f04719608f047823b6db6db6db6df164dad8452b12069440134423887887887c23c23c23c23c23c23c23887887b021e21f08f08f08e6c8478478478476db6db6db6f8ad6b6295890349dc061608e20f107b29047107c11e08f047823c11cd4823c11c083c41f04782398b0478239a9047823883c41ec083c41e20f823c11c87e823c11e08f047823c11c65823c11db6db6db6db6f8b26d629593c9034a200a328e928a3bebc28e28e28e49e48e49e28e48e09e09e28e49ec0a3b75c28e28e48e28e49ea0ec1ea0f42a83b03a838a3927927876c28e49e28e49e28e28e28e49e28e49e28e28e49e28e28e49e28edb6db6db6de4dac52b121006943816be28e28e09e09ec51c51c0a38a395451c51e41e41e41e41c51c51c51c51c9a28e28e28e28edb6db6db6ddac53f2b12100693b80c84138a38c7c138c78a38c78c7be9d04f11e28e31e28e28f04f04efa3413be6d04ef97413c138c38a3c138c7c138c7c138c7c138c7c13c13c13c138a38a38c7c23c47b028e28e28e30edb6db6db6df16ae4dac52b12143815853aa714e63c53a277cf8a3c9453a2744e29d538a754e29c538a714e29d1394714e63d13a4728e51c539876db6db6dbd5c3b58a562427601b38272472477cfa09c91e09e09cb904f04f04f04e658278278278278272478476091c91db6db6db6dbe2c9b58a8156242770184
def K42 := Q3 W Z0 8 0x223b710e90e90e88e88e88e88edb6db6db6df671453f2b120693b8069f10e88e88f10f10e88e88ee21d21d21d21d11d11d11d11d11cd888e88e88edb6db6db6ddad9453f2b120693b80b0413a23c13b827447447827827827827827447704e88e88e88edb6db6db6df15ac6c53f2b1213b809a538a751e29c538a754e29d138a784f09c53a270b98538a714e29c53aa714e29d13a4714ea3e13c4714ea9d23a4748e29d43b6db6db6df15ac6c52b1213b00f6411c5241431608e0d20a469047823969047823aa9047828fcb411dc11db8238823c11e08f047823c24823c21e10e92c21d87047823c11c65823c11c8ae823c11e08f047823b6db6db6db6df16f64dac52b12069440152640c340d002299b6db6faf8b7b26d55890349e0026608e0d20a469047828e08ee08ee08e1f86149047823c11e08f0478490878438843c21e10f047823912d047823c11e08f04719608f047823b6db6db6db6df164dac53d2b1206944011be81a0688a3004c6db6dbeae2c9b58a56240d278009b
def i87 := Q3 W Z0 8 0x48e5a123bf6c48e48e90f42a43923987923987923923a83a43923923943987b050e90ea1e50e50e50e60e48e61e61e477123987923987923923987923923923987923987923923987923b6db6db6db7936b6514ac481a50e057d438a1cb41438a1dfee1438a1c50e5a2147f9a120a1d8a1c0a1c50e3a0a1df96107883c50e2871078a1c50e287128c0a1c50e2871438ca28714391cc2871438a1c50e2876db6db6db6dbebe2c9b58a56240d2880299a1ca1ca1d69121438a81a1439439439d0a1d943907907943943943b28728728736143943943943943b6db6db6db7c58b6b14ac481a4ee0367a428c0c808d6431b6db6f8b26d6d2295890349e0027e08e28714398b0471438a1cb48238a1c50ee08edc11e08f04719608f047143c21d87047823c11c65823c11df36823c11e08f047823b6db6db6db6df170e4dac52b12069440111c11c90e4877f3a08e48770476c90e487823c11e08f047823c11c90f0876090e487243c11e08ef97411e08f047823c11c65823c11e08edb6db6db6db7c5936b14fcac481a510045508e90e90ed21d21e11e11e11e11d21da43a43a43c23c23c23c23c23ab211e11e11db6db6db6dbc3b58a7e56240d27701798477ef921dfb6487487847708e90e5a24396908eaa423a6881e90f08f08f08f08f08e6a4239a890e90efaf423c43b4876ed921d21cc54873ad921d03e11e11e11d45e84784784748fa11dfae351fa68472d211d0268478470bda11db6db6db6dbe2b58a7e56240d2870348
def E11 := Q3 W Z0 8 0xe81d829281e03e81e84a07a07a07a07a07a07a07a0762d03d03b6db6db6db76b42ac4842401a4ee0277017404c8bf23e47c8e8bd4fea8f51ea3e4fc8f93ea3a2f45ede733ec8bf23a2f24daa3a2fcad47c9f51f2b51f23d476db6db6dbb58a5648242028601d9c49c093913893893893ad049c49c49c49c49d8938938a38a3ab049c51c51db6db6db6dbdeb58a564824202770160c49c093a238a389389389389393449c49c49c49c49c49c9a24e24e24e28e28e28e28edb6db6db6ddac53d2b24121013b80c0e1e6a9879ab00b401d21f003187bffcffb187bfbcec33facfe33f3cfc7187987987afdc61e6ac87c87befcfb7187987becd21ef5b30de333dc61e61e61e61e61efab1ddc47f1879aa61ea33187987987a48c61e817187987860c61edb6db6db6df164dac52b120694b81a444750f28730f4472d111dfce287914a1d11d11d11cc3d11cc3cc1ca1d11d11d11d11ca1ca1cc3d21d43d828728728730744730f30f7d3911cc3d11cc3d11d11cc3d11d11d11cc3d11cc3d11d11cc3d11db6db6db6dbc9c3b58a56240d28702ef98f53d63b4f58f5558f31e63b4758f51da3b4768ec3d63b4f61e53dbbe679987b4758ed3d63cc7a9eb1d63ac769ed1da7ac7a8e17f2c76db6db6dbc3b58a56240d286021488e88ea1ea1ed5447887721e111d11e21e21d11d11dfbe44744790788744744744744744748750f6121e21e43d21d21d21d41d11d11d11d11d11d43d11d11d11d43d11d43d11d11d43d11db6db6db6dbece2c98a56240d28702c4
def y13 := Q3 W Z0 8 0x30f03b0c3c0dc30f0330c3c0bc11e30f10f11f10f11f10f11f10f11f20e30f20eecb483b3fd20edef483b40d20f10e30f320c3cc38c3cc3cc38887187987187537861c61e61c61e61e61daa30f30e30f30f30ed588788f1879070d5861c61e61c61db6db6db6dbb5a18a5624200d287037ac51c0a39238a38a3b1471871871471471475a0a38a38a38a38a3b6db6db6db7c16b14ac48401a4ee027f8c38187187720c39439438c38c3c482a15461dbd61871871871871875a0c38c38c38c38c38c393461c61ca1c34e1876db6db6db6ed64e29589080349dc079f0e30e30ee4630e023c23c23d84630e30e30eb41871871871871871875a0c38c3847868c30edb6db6db6def5ad0ab12100693b80cbe30e121d21c61c61c5489144628c38c38c38c38c38c381871871871871872a8c3a43867c30edb6db6db6ddad0bd2b12100693b80cc409d02328fd0fa1f43e0f51edef407d83f43a8fd2d87d1fa1ec3e8f51ea63587b0f61f47e87d1f61f07864d61ec3e8fb0edb6db6db76b42ac48401a50c03cd8c3808f08f08f6118c38c38c38c38c38c3ad061c61c23c31e1876db6db6db6f82d685589080349dc04ff187090e90e30e30edeb448a231461c61c61c61c61c61d6830e30e30e30e30e551874870c5861db6db6db6dbb5a1935624200d27701a2
def N93 := Q3 W Z0 8 0x18a38147147b20a38a3a438c38a38a38a38a395451c51c61c61c61c61c51c51c51c51c9a28e28e28e28edb6db6db6ddac53eab12100693b80dd51c51c51ec8c51c0a39238a38a3b147187187030e28e28e28eb41471471471471476db6db6db6f7b1e29589080349dc05e7147028e90e30e28e28e28e28e55147187187187147147147147268a38a38a38a3b6db6db6db78f14f4ac48401a4ee02eb04f412c93f43e87d0e93d27b7ccd0724fd0f61f4b61f43d8749f047587b0f61f47e87d1f61d2786cd61ec3e8fb0edb6db6db78f14ac48401a50c03a18a38147247147147630e28e28e28eb41471471471471476db6db6db6f831e29589080349dc049f147028e90e30e28e28e28e28e55147187187187147147147147268a38a38a38a3b6db6db6db78f14faac48401a4ee02eb4e29e08614e29c5392f24e29c9394728e29c978a714e29c538a714e49c63c546394718edb6db6db7a78f14ac48404ec02f94e29d238a714e29cb4638c76db6db6dbc78a8056242026600bd
def G40 := Q3 W Z0 8 0x18e31ca78c718e31c638c728e31ca3b0760e31ca7a8761ea1e8aa1d83a8718e53c638c729e31c638c729e31ca78c718e53c63b6db6db6ddacc452b100693b00f961c61ec830ec61c0c38c3b9061ca1ca1c61c61e24150aa30edff0c38c38c38c38c38c38c38c393461c61ca1c3be1876db6db6db6ed65e29589080349dc07969d85380a70a70a72470c70a70a70a70a70a716853853863853863863863b6db6db6db76b1914f4ac48404ee02bb4e4bc538a714e29c53a33c29c938a725e49ca394714e29c5392f14e29c538a724e29c978c729e29c978c718f1518e51c63b6db6db6ddac6452b121013b00f551c93c51e0d6147147833891c93c93c1439438a39278a39278a38a38a38a38a39239278a3927943947947b5451c93ca1ca3c23e2528728728728f14724f24f40f851c93c51c93c51c51c51c93c51c93c51c51c93c51c51c93c51db6db6db6dbd7b58a5624200d287033fa38a38a38278278278a38a38a395451c13c51c23c23c23c23c51c51c51c51c51c9a28e28e28e28edb6db6db6ddac5412b12100693b80d4d1d21c51c51c51c13c51d21c23d21d21c51c51c51c51c51c51db6db6db6dbd78a7a5624200d2770137a3c0ec28f05f0a3c16c28f0570a39279239278a39279239279439438a39278a39278a39278a39278a38a38a39238c3947947818789461ca1c61c51c93c93d4fe14724f14724f24f53b851c93c51c51c93c51c93c51c51c93c51c51c93c51db6db6db6dbc7b58a5624200d2870360
def N48 := Q3 W Z0 8 0x5075076a0ea0ea0ea0ec283a83a83ad05450740f50750750750750750750736283b6db6db6db7c56b42ac48421a4ee02ed29d53b2f54ea9e53ca764ea9e93b2764ec9d53aa765ea9d97aa754ea9d97b2765ea9d87aa765ec3c97aa7687987b2764e7ab2a76db6db6dbe2b58a56482428601fd849a10e837b47e8fd1efb33d8ce0f342cbc768f831a0a6d1ef4740fd02b68fd1fa3d67e54fb47e8fd1e92f68f415b479cbc1eb68fd1f01b68f6db6db6dbb58a5624200d2960228a3b3900a392a48ed20a39238278278a3a4a28e4a8a38a38a38a3b14724714781d861e11e591aa28f05b0c3bd0c30f0330c38478c38a3ac828f08b2c8d5147543851c51c51d256147413851c51c3ce14714780b851db6db6db6dbdeb58a5624200d2870314c51c0a39238a38a3b1471871871471471475a0a38a38a38a38a3b6db6db6db7bd6b14ac483a1a4ee027f8a38147247147147628e30e30eb41471871871471471471471476db6db6db6f7ad629589080289dc04fe8ed64028f0670c3827827a4394a30ed20a38a3bd7c28ee030a38a3c20c4ac1fc28eb20a38278a3c15c30ef3f0c3c0bc30e30f07b0c3ac890e30e28ea830a38a38a3a49c28f07712b0730a3ac828e8230a38a3878c28e28f0130a3b6db6db6db76b14f4ac48401a50e068b8ec31c063863b03a43863a43a43a43a438638638638638638b431c31c31db6db6db6dbb5988a7a56200d277015d
def p56 := Q3 W Z0 8 0x98eb1da7ac758f31e63b4758f51da3b4768ec3d63b4f61e53d63b44cc3da3ac758eb1da7ac758eb1da7b4769eb1da3885cb1db6db6db6f8b1e29589034a1807cb1c31d31c31d31c31d31d31daa18e9a063c2dc18e98e18e98e98e031e1660c7857831c31d31c13c31c31d13d11d13c31d13d11d13c31c31d31d21c31c31d31d21d9760c74c74872d121d11c31c31c31d31c31c31d31c31d31d31cda18e98e18e98e98e6d44744f0c7447107831db6db6db6dbe2b5a18a56240d28703d6c70c70c70c70c75a063b0c7018e18e740c70c71471470c70c70c729031c31c31c31c31cb818e18e28e20b36db6db6db7c56b2714ac481a4ee03878e18e18eb40c70c70c70c70c70c73a30c7018e18e48e18e18e1a30c70c70c72e063863923881cdb6db6db6df16f5ad0ab120693b80d163863863b0c7018e18e18e031c91c91c31c31c31c31ca40c70c70c70c70c72e063923880cdb6db6db6df15ad0bd2b120693b80c853d63b4f58eb1da7c29d0a334758ed3ca7b4768ed1d63ac769ec3ca7ac784f987b4758eb1d63b4f58eb1d63b4f68ed3d63b470fd963b6db6db6df15ad0ab1206943010663863863ad031c31c31d86380c70c72470c70c731186386386397031c31c91c3ee6db6db6db6f8b82d6855890349dc05d71c31c31d86380c70c70c75a06392392386386386386394818e18e18e18e18e5c0c72470f99b6db6db6dbe2b5a19356240d2770196
def b93 := Q3 W Z0 8 0x30e4a8c3c36c30f0d30c3a43a47a43a478478c3a43a43a83ac8a0ecff2838c3a83b86ca0ea0e90e30f320c3ac38c3ac38c3ac3a438c3ac38c3ac38c3ac3ac3b5461d55618718718758748748f18750711b861c61d61c61db6db6db6dbebb58a5624200d2870326c61c0c38c3b9061ca1ca1c61c61e241500c3b85c30e30e30e30e30eb4187187187187187187268c38c394388cc30edb6db6db6ddada452b12100693b80f0e1c30e4a861c30eb2061c30e1870c3c34c1876187008f0c3823c11ec2a004798461870c3a681870c39681870c3a681870c3861e1660c3823c30e1870c3861c30e1872d030e18704788ac1870c3a381876db6db6db6dbe2deb58a5624200d28802fbc38c3b9061d8611e30e30e30e30e30e30e30e30e11e2270c3b6db6db6db7d7bd6aac48401a4ee0267870c3c32c1870c3861d861c061c30f0c7061c30eb2121c30e487243861d8540187709a1214431430e1870c3a681870c3861e15e0c3861c30f0c3061c30e5a121c30e1870c3861c30e1870c38aa187243888c1870c3a381876db6db6db6dbe2b58a7a5624200d288033da38a38a38a38a38a395461c61c51c51c51c51c51db6db6db6dbec8a7a5624200d2770110c38c38c38c3b2871876a0e061d41c61c61c61c61c61c61c61c61c61ca1d41c61db6db6db6dbeab58a5624200d2770170c70c70c70c70c75a063863ad031c31d86380c70c73a0638638a38a386386386394818e18e18e18e18e5c0c70c714710f9b6db6db6dbe2b5978a56240d27701f0
def H94 := Q3 W Z0 8 0xc714f0c714f0c714f0c72d031c31c31e150c70c714f14714f1470c71470c70c75072870c72870c714f0c72872873070c714f0c714f0c714f0c70c714f0c70c70c714f14714f0c728730f0c76db6db6db6f9ad6ca29589034a1c0b2b1c31e340c7618e18ec31c31d31c31d31c31e31c31e31c31d11e11c31c31d11c31d13d11d13c31d21d348470c70c7690e18e98e90e75b243a23863863863a63863863863a63863a63863a63a23a27863a23890c18edb6db6db6df15ac543ab12069438189e3831cb4063831d45063831c18e5a031c18e0c7063b063b063b0638063891c18e24760d0031d10ec18e0c7063831c18e2e031c18e247443b6db6db6db6df3716f5ac52b1206944011c63831c18f0ef031c18e0c7063b0638063831cb4063831cb4063831c18e247123891c18ec1a0063831d10e0c7063831c18e0c7063831c2d063891d10edb6db6db6db7cdc56b14f4ac481a51004b58e18e18e18e1863863cd091c31c31c31d863863863923c43b6db6db6db7c56714f4ac481a4ee026147c39cb0ed1eb0f0df2c3b47c35d0cf343b47ac3b47947b43b43b43b07b694307947b87cd17307b43947aab52c2fcb0ed1eb0f0bb54b0ab2c3b47b43b47ac3b47ac3b47ac3b47947aabcb0eb0eb0ed1ed0ed1eb0ec1e23b2c3ac3b47b47c26cb0ed1edb6db6db6df15ac52b12100694b81c151c93c51e1c6147147865851c93c91c93c51c91ca1ca1c51c93c51c93c51c93c51c51c51c51c91c51c93c61ca3c61e2518728718714724f14724f14724f14714714724f14724f14714724f14714724f1476db6db6db6fb2d62958908034a1c0bd7147147487187147628e051c51c61c61c61c61c51c51c51c51c51c51c51db6db6db6dbb58a895624200d277015a
def o88 := Q3 W Z0 8 0x127b23b27a27b23c27c27b23b23927b23a27c46c5a864764f64764f24f55591d93d13d91d93df6e7b3913da4660f64764f60f889991d93d91d91c93d57664744f64764f64764f64764764f64f887991d93d83c9de6476db6db6db6f8ad629593c9034a5c0c6f1c31c53c31c31c31c31c31c31c31c31c31c51c51c51c31c51c53e11c51c31c43e22e0c740f10f1470c70c70c714f0c70c70c714f0c70c714f14714f0c7447275831db6db6db6dbe2b5b08a4f240d287027e83c83c83c83d03c83d03c83c83c83c83c83c83db6db6db6dbe2b58a4f24170d277010888748760f48748788788748760f48760f60f6aa43b07c43d07a4396890ec7b303a43c43b03a07b03a43b07b03b07b079d521d21d83d83dca90f10f41e90e90e62a43b03b07b090e90e90ec1e90e90e90ec1e90ec1ec1e4e7243b07a43b07a43a43b07a43b6db6db6db7c56b14c0ac481a50e071f49d93b2f45ec9e17c2f64ec9d93b2f64ec9d93b2f64ec9e93b2764ec9d93b2f64ec9d93b2f61e4bd17b47cc9c9ce64ec3d93b6db6db6df15ac52c2b1214300f958e69e29f1070a78a7c3fc58e69e58f0fb163963c3dd0f31639a79a39a79a39a38a78a7927927987b3541878a7963b46c61e61e58e69e58e69e58e58e29eab71639639639a79a39a7963987891c58edb6db6db6df3715ac52b120694b817263b0c714f0c714f0c714f14f6a863863863863c3bc18f10306396818e18e28e18e28e29e18e29e18e09e18e18e29f10ec31e21e43c31c53c31e21e21e41c31c31c31c53c31c31c53c53cda18e29e18e18e29e28e29e18f10f21e18edb6db6db6df15ad9c52b120694381a463863863ad031c31c31c31e6818e18e18e031c91c31c31e21d86386386397031c31c91e21db6db6db6dbe2ddb58a56240d2770193
def A85 := Q3 W Z0 8 0x487690e90f08f08f08f08e90e90e90e90f08f08f08f08e6c8478478476db6db6db6f8ad629755890349dc054633a6765e99d33c678ce99d33a6765f19d33a6765ec9d33d2764ec9d93b2765ec9d33a6765ec3c97a67697993940c99d87b276db6db6dbe2b58a5a562428601f2a7aa3aa7aa3aa7aa3aa7aa3aaa29f133227aa3c27c27aa3aa38a78a7a27c46c6a844f54754f7df9ed654754f50f897913da5650f44f54754754754f54754754f54754f54f893951d51d53d51d53d51d51c9f65476db6db6db6f8ad6c229589034a5c0c3b1c53c31c53c31c53c31c53c31c31c31e13c31c31e13c31e13c31c31c51c53c31c51c53c31c53c31e11c31c31c53e11c31c53c43cc50c714f0c780f14704f0c70c70c714f0c70c714f14f368638a78638638a78a38a78638a393dc18edb6db6db6df15ad6452b120694381a7c1ec0ec1e81ec0f01f01ec0ec0ec0e41ec0e81f117303b07b03b079079078aa81e4aa07b03b07b03b03b07b03b07907a8a41e5a20792a81e75b303b07b03b07b03b03b03b07b03b03b03b07b03b07b03b03b07b03b03b07b07c4acc0ec1edb6db6db6df15ac52b120b8694381ae49c93b0f44e49e13c2724e49c9392724e89c9392724ec9c9392744e0ef12764e49d93a8724ec3e13c8750ea1c93b0724ec9d43b6db6db6df15ac52b1e9213b00fc4c758ed3d63ac798f31da3ac7a8ed1da3b4758eb1da7b0f29eb1da4e61ed1d63ac798f53d63ac758ed3da3b4f58ec3e24658edb6db6db7c56b14ac481050c03e52724ec3d4392790f21c9392724e49c93b0724e49d8792761e49c93a87077893b0f24ec3d4392761ea1e43a8750e49d83b0f6db6db6dbe2b58a563e2427601ed
def d98 := Q3 W Z0 8 0x22b6182455c1a0a81a06892146c1636db6df5f15ac52b120e0693c006bd1736db6f8ad2295890703499c01965058db6dbe2b58a56211c0d267006a91241e41e41e41e41e44907907120f20f20f20f20f20f20e50f483b6db6db6db7c514f4ac48381a4ee028f8e18e18e18eb40c70c70c79a06386386380c74474473a44818f10f10f948876031c31c31c31cb818e88f10edb6db6db6df15acf452b120693b80e5523b23b27a27b23c27c27b23b23d23d27d27824f64764764f64764f44f8a3991d93c93d91d93e83c93dc8e699983d91d83e28664764f647647a47a4f647a4764764f64764f64764764f64f89d991d93e91ca166476db6db6db6f8ad62959489034a5c0c471c31d31c31d31c31d31c31e13c31e13c31d31c31c31c31d863863c23863863a27a23a27863a23a27863863a63c23863863a63a4398a18e90ed21d11c31c31c31d31c31c31d31c31d31d31cda18e18e98e88e89e18e88e507063b6db6db6db7c56b5d14ac481a50e067b10e90ec1e90e90f10f10e90ec1e90ec1ec1ed548760f887a0f4872d121e27e60748788760720f60748760f60760f48748760f487887a0f48748748760760f48748748760f48748748760f48760f60f281921d83d21d83d21d21d83d21db6db6db6dbe2b58a6456240d2870355
def c78 := Q3 W Z0 8 0x84704f85511d11e11e13e11d11d13d11d13e11e13e11e13d11d11e11e11d11d13d11d11d13d11d13e21c13e0d684788788725621e21cc588725621c13d71644744744744f44744744f44744f44744f44f36a23a27a23a27a23a2394dc88edb6db6db6df15ac5412b120694381aec8f09e48f0a923923c23c27c23923923923923c59d08f08e48e48f09e48e48f067423c43c54d10ee4b443c43923c43827ae1c48e48e48f09e48f08e48f09e48f09e48e48f09e48f08e533123b6db6db6db7c5af14f4ac481a50e059d47628e29e28e28e29e28f1730a38a3827a238a3c59c28e28e29e88e28e28e28e29e28e60e21e28e09ed3b1838a38a78a38a38a38a78a38a38a78a38a38a38a78a38a78a38a394bc28edb6db6db6df16bdac52a1206943815b51c51c51e2de4471471478b5813d11c51c51c51c51c51ca566db6db6db6faf5ed6295090349dc04c62394709e51ca394728e51d23b6db6db6debda452a12069330061ca36db6f5ed6295090843499c018724724724724704f2472472472472472919b6db6db6dbe2d78a7a54240d27700f6907607a162be6079079078a9981d81e41e81d81c83e41d81e85907a0f90790790769ba41e83d81e41e83d81cb4a15ab20f41f20f41f20f14f48392b20f41ec0f41f20f20f20f41f20f20f20f41f20f41f20f20f41f41e51f483c83d07d079b641e83db6db6db6dbe2b58a56241c0d2870380
def Q64 := Q3 W Z0 8 0x110e90ec1e90e90f10f10e90ec1e90ec1ec1ed548760f887a0f48760f4878cd981d21e21d81d81d81d21d83d81d83d21d21d83d83c243c43a43a43a43b03b07a43a43a43b07a43a43a43b07a43b07b07954c90ec1e90ec1e90e90ec1e90edb6db6db6df15ac533ab120694381ad487688e88f08f08e88e88e90ed21d21d11d11d11d11cd888e88e88edb6db6db6df15ac52f2b120693b80a44674cecbd33a678cf19d33a674cecbd33a674cecbd93a67a4ec9d93b2764ecbd33b274cecbd8792f4ced473272a9933b0f64edb6db6db7c56b14b6ac4850c03e528f29e29e6acab18f4a38a7cab18b0a7ca3ca7c27c5fd09f09f17b0a78a7c5dd28f29f29e053c53c53c53e0de9475fba43e2c690f14f7279a8690f14f5c7a51e51e51e53e53d07694794f94794f94794794794f94794f9479472a5a51db6db6db6dbe2d7b58a56240d297035598eb1da7ac758f31e63b4758f51da3b4768ec3d63b4f61e53d63b4fcc3da3ac769eb1d63b4f58eb1d63b4f68ed3d63b472a3963b6db6db6deb5ac52b120694300fed1c28e9a051c28e4a851c28e1472d028e1470a3c61c147604f004f027813c28e1470a3851c350a3851e2e60a3851c051e3060278948af809e04f0a3851c28e96051c28e26851c28e1470a3950cdb6db6db6db7d7c5af6b14ac481a51005c54714714714704f04f1471471478b7851c51c0a3c56c09e09e28e28e28e28e53f36db6db6db7c5af6914ac481a4ee02e1448b58455c05415054850342902c6db6dbe2d7b58a5624210d27800d5
def r41 := Q3 W Z0 8 0x51c51e3761478d7851c91d13c91c91e2e61474474471471475471471475472475078db941c51d11d13d41d41d11d41c51d51c51c51d51c51d51c51c51c51d51c91d13c51c51d51c51d11cae61476db6db6db6faed62959509034a1c0b67147028e28ed42472478b7891c91c0a38a38a38a38a38a38a38278a38a38a38a39238a395bcdb6db6db6ddada452b2a120693b80cbf16b503d03d03b140f40f40f40f40ed480fa07a07a07a07a07a07a07a076db6db6db6ed62959509084349dc05668e1470a3aa81470a3851e35e61470c88e088e447027851c28e9a051c28e5a051c28e1470a3a2a1470a3911cc234481470a3851c28e56051c28e4470a3851d1c0a3959cdb6db6db6db7c5bd6b14aca8481a510052b471476a0a3b088e28e28ec91c51c51c51c51c91c51cac66db6db6db6faf7ad5595090349dc049e8e1470a3b0a380a3851d150a3b2238223911e2ce223911cd40a3851c28e9a051c28e1470a3851c950a3851cb40a3851c09e51028e89028e1470a3851c28e56051c88e1470a3a381472af9b6db6db6db6f8ad629e959509034a200b431c31d31c31d31c31d31c31e13c31e13c31c31d863c27863863863c23863863a27a23a27863a23a27863863a63c23863863a63a43c68c18e98e90e90e88e18e18e18e98e18e18e98e18e98e98e6d0c70c74c744744f0c74472ad831db6db6db6dbe2b5af8a56240d287034aa0ed41d41d41d850750780f5075075073a283a07a83a83a83a83a83a83a839b141db6db6db6dbe2b58a5624160d2770178
def g47 := Q3 W Z0 8 0xc3861d861c061c30e487243861c30e187883c41e20e72061c30e4870c3861c30e1870c3c75c187243c41c30e18747030edb6db6db6db7c56b14f4ac48201a51003ff9e19c19e1c06706706786706706706706770ce019c19e19c19c9c0670b419c19c49e0bc19c49e0bc19c19e09c49e0bc19e0bc19c19e0ee8270677b7a09cb16067067729a11e11ca50678eba11c0bdb6db6db6dbe2b58c8a7a562428702e1c70c7618e28e18e90ec31c31c51c31db6db6db6dbe2b58c8a56241027700e88ce2be5a99d33a6755f19d33a678cf19d33a6746b953a6794f29d53aaf54ea9c578af15f07328f15ea9cb0e15ee6b355ca3c57b6db6db6df15ac6452b1214300fce8eaa9a39a78a79a39a79a39a79a39a79279a39a7c72d1c71a3b34f029e68e68e68e68e69e68e69e68e68e69e61e29e49ed531879a39a39a79a39a79a39a39a39a79a39a39a39a79a39a79a39a3960c68edb6db6db6df4f15ac52b120694b817a63831d34063831cb4063831c18e6a031c18e0c7063831c18e0c760c70c48e018e247063813c09e0c7188c18e0c7063831c18e36031c18e2472bf9b6db6db6db6fa78b7ad629589034a2009371c18e9a031c18e0c7063831c18ec18e018e0c735018e0c74d018e0c70638e8c48e048e247063831c09e247063831c62031c18e0c7063831c18e0c71b018e2472bd9b6db6db6db6fa78ad629e9589034a200a224f54764f5478df951e3668d5991db27824f8bb991d91d91c93d5554764f5478d3951d93d91d51d93d83c93d13da9e60f64760f8cf951d93d51d51d51d93d51d51d51d93d91d93d51d51d93d93e32e54764f6472bb951db6db6db6dbe2b58a5654240d2970322
def E66 := Q3 W Z0 8 0x283c83a83a07a83a83c83a83c83c83a83a83a83a83b6db6db6db7c514f4ac483e1a4ee022b8e0c74d018e0c7063831c18e0c760c700c70638e80c7063831c48e247063831c18e0c7063831e3ce063831c18e0c7063831c18e2e031c48e59b36db6db6db6df5715ac53d2b1206944012563a6818f1f306386396818e58e18e58e18e18e58e18ec31c31c93c31c93c31c31c93c51c31c31c91c31cb1c31cb40c70c78639f860c70c72c728720f2470c72c70c72c70c70c70c72c70c70c70c72c714724f0c72472cb831db6db6db6dbeae2b58a56240d2870333c70c70c70c70c75a063b0c7018e18e740c70c71471470c70c70c729031c31c31c31c31cb818e18e28e59336db6db6db7c56b6914ac481a4ee03878e0c7063b0638063831cb4063911c88e0c7223831c18e0c7063924063a24063831c18e0c706389a0c7063831d1c063911cb1e6db6db6db6dbe2b58a7a7956240d2880211843c248438348491a421e10f0877379c21c421e10eeb3421e3ce249087843c03e01f00f129092106843c21f14843c21e10f0871d201f087843c21cb16843c21e10f08729610f087843b6db6db6db6df15acc453d2b12069440162c90340d0340d00682a0a804c6db6dbeae2b5988a56240d27800c388790f48750f48750f48750f50f6aa43a87c43c87c87d5521d21e21e21d21cb448764b941d21e21e41d21d43d41d43c43c43d21d21d43d43e0fe48788790f6121d21dab648750750f48748748750f48748750f50f2c3921d43d21d21d43d21d43d21d21d43d21db6db6db6dbe2b5988a56240d28703a4
def g69 := Q3 W Z0 8 0xc70638063831d831c031c18e5a031c18e0c74d018e0c74d018e0c78f9818e0c72d018e0c7123891c18e247063831c18e0c74480c7063924063831c18e0c7063831d1c063831c18e0c70b418e2472dd9b6db6db6db6f8ad6ca29e9589034a200bdb1da6380c790b831c31e4260c74d091d13c31c91c31c31d11c91d13c31d13d11c31deee4870c779f831dcbe48748731431d3448704f0c74c70c70c74c70c70c70c74c70c74c74c736863a63923a27863a2396dc18edb6db6db6ddad9453d2b12069438189e3b018e18ec423863c2386386386386394818e18e18e18e18e18e8d0c78472d99b6db6db6dbdcb5b27a56240d277016fc31c063863ad031c31c31c51c51c31c31c31ca40c70c70c70c70c70c72e0638638638a396bcdb6db6db6ddada59452b120693b80cce3831cb4063831c18ec18e018e0c700c7063831c74063891c18e247123831c18f20b031c18e0c71480c7063831c18e8e031c18e0c70638b80c712396acdb6db6db6db7d7c56b14f4ac481a51004c5880a40d0940d0a40d0a4431b6db6f8ad629e9589084349e002ff1c18ec18e1831c031c18e9a031c18e0c72d018e0c70639680c70639680c7223831c18e447063831c18e0c7063831c92031c18e0c7063831c18e0c727018e4472d19b6db6db6db6f8ad62a19e9589034a200a231cb1c31cb1c31c31c31c31c31c31c31cb1c51c31c51c91c31c31c31cb1c31ca1e3fe0c78872870c78872470c70c70c70c72c70c70c78c70c72c70c714724f0c72472cf831db6db6db6dbe2de8a7a56240d2870296
def a82 := Q3 W Z0 8 0x638639d186380c76031c31d8638638638638a3c8dcdb6db6db6df5f16f5aab120513b808a413919063160c91b9c13882782783209e09e09d5904f04f04e31b413c13c4904f10f10e6c8876db6db6db6df16f5ac52b231213b80d04c0248db6dbebe2deb5564624267006f98eb1da7ac758f31e63b4758f51da3b4768eb1d63b4f61e53d63b58cc3da3ac758f31ea7ac758eb1da7b4769eb1d87c8bcb1db6db6db6f8ad629589028a1807ca13a8761e89d13c2784e89d13c2784e89d13a2744ec3d13b0f84e89d1383bc89d87a2761ea1d43b0f84f21e87a8750ea1d83b6db6db6df15ac52b231213b00f7c63c89d21f486d20f481d18ee40611fb47dd1ef1ab1c746ad09f17b427c27c27c279ab09e6ac3cd0cf421cfc73decf7339cce67357d1eb478d1df321cc032e4d18f18f18eabf463c63c63a4cd18f1db1ab1d34639ab09e83f4639e1c5c3463b6db6db6db7c56b14f4ac481a52e06cd8e98e18e18e18e18e18ec31d31c31c31c31c31c51c91c31c31c31e4460c70c7865831dcc648748731431d21c13c31c31c31c31c31c31d31c31d31c31c51d13c31d11cb7e0c76db6db6db6fb38a29e9589034a1c0a6f1879079076061c61c61c61c0c38c3cd121c61c61d21e41c61db6db6db6dbe28a7a5624220d2770136
def d13 := Q3 W Z0 8 0x220e6122250b1124b671071107903c44883c41d34883c41dc81e20e0d222423d107883c41e20edc41e40f107883c41d45883c41e20f107883c41e4ae883b6db6db6db6df16f5ac52b120f869440133d080061a494cdb6db7d7c5bd6aac483e1a4f0012504e26418cc8324a6704e209e09e0c82782782756413c13c138c6d04f12413c43b8276db6db6db6f8b7ad6295914909dc05fe601246db6df5f16f5aab22921338037c83b03d0b24b303c83c83c7fcc0ec0f20f40ec0e41f20ec0f42c83d07c83c83a8b20f20ec0f41f20f41ec0e5a50ad5907a0f907a0f90773ba41ceb6907a0f607a0f907907907a0f907907907a0f907a0f907907a0f907907a0fa0f923a41e83db6db6db6dbe2b58a56241f0d287036bc40034290340d124131b6db6faf8ad62958907c349e002ba4e49d87a2724f09e1392724e49c9392744e49c93b2724ec9c9392744e0ef12764e49d4392761f09e43a8750e49d8392764ea1db6db6db6f8ad6295914909d807e31e31c31cb48d1aa18e18f1a063c8fc18e18ee31c063863863c63923c27c23863863923863863c22c18f18f10ea2c23863863c43b8879070c70c70c78c70c70c70c78c724784f0c784791d831db6db6db6dbe2deb58a56240a28702d2
def O86 := Q3 W Z0 8 0x638639d031d80c70c7618e18e18e18e18e28e5eb36db6db6db7d7bdb76aac481a4ee021d8e18eb40c76031d863863863863863863a23979cdb6db6db6df5ef5ad92b120693b808762000340d24d69399b6db6faf8b7ad5589084349e00296601246db6df5f16f5aab25921338037e38639d186380c70c7018e18f26b0638638638638a3c99cdb6db6db6df5f16f5aab120613b8094491b6db7c5bd6aac4842184ce00c59009200e36db6faf8b7ad559309099c01ef1c18e0c74d018e0c7063860c700c7063831c18e447063831c18e0c7308c18e0c7063831c18e4e031c18e0c7063911cbae6db6db6db6dbe2deb58a8656240d2880202
def Z69 := Q3 W Z0 8 0x98eb1da7ac7aaac798f31da3ac7a8ed1da3b4758eb1da7b0f29eb1dad661ed1d63ac758ed3d63ac758ed3da3b4f58ed1cc1658edb6db6db7b76b14ac481a50c03f78e0c72d018e0c74d1831c031c18f27b031d831c031c18f283031c18e0c7063813c09e0c7063831c18e51112031d831c18e0c7063831c9c063831c18e8e031c18e04f3039b6db6db6db6f8b7ad6ca29589034a200a6f1d96380c7949831c31cb1c91c93c91c31c13c31c31c91c31cb1ca1cc52470c72870c77a1831ca1d9439838639638639639639b431cb1c31c31cb1c31c31c31cb1c91c93c31c91cc060c76db6db6db6f7ad6ca29589034a1c0b031d80c704f0c70c761186386386386397031c31c31c13cbfe6db6db6db6f7b72d6c95890349dc04c31c18e9a031c18e5a031c18e0c72d018e0c70638e80c7063831c031c18e018e247063831c48e0c7123831e516063831e496063b59c0c7063831d1c063831c18e2e031c18e0c7063a4ec2472fd9b6db6db6db6faf8b7ad629589034a200b8288000d0342903465224dc8636db6df16f5ac52b12108693c0061e38638e928355431c31dc9fc031c31c746031c31e4f60c71470c70c78d7831c51c91c31c31e4ee618e18f0d30638e925b3f2c18ec0b027863863c9bc18e18e18e18f23f063ab1c18e28e8430639e3c5f3063b6db6db6db7d7c5bd6aac481a50e05fd8e18e18e740c70c70c70c76031c31c51c31c31cc4618e18e18e3c0c70c71472f79b6db6db6dbe2dedcb556240d2770175
def o56 := Q3 W Z0 8 0x131d63b4f58eb1e63cc768eb1ea3b4768ed1d63ac769ec3ca7ac76bb987b4758eb1e63d4f58eb1d63b4f68ed3d63b0f95d963b6db6db6df15ac52b120614300f948750ec3d43a8790f21d83a8790ec1d83b0750ea1d87a8761f21d43a87077943b0f60ec3d43a8761ec3c28790ea1d43a8760ec3db6db6db6f8ad6295930909d807f64f4c764f4c76da0931a40e24f55531d93d91d93d31c93d91d91d91d91d93d31d93d31d31d93d83c93d31dae64c7959931d93d83d91d31d31d31d93d31d31d31d93d31d93d31d93d91d93d31d91cc3e4c76db6db6db6f8ad62a19589034a5c0bd31c31d43c31d31c31d31d31daa18e98e18f21e18ec31c31c31c31d31c31d31c31d11e21d41c31d31d11d13c31d11c31d21da8784878870c74872d121d41c31c31c31d43c31c31d31c31d31c31c31d31d11d13c31d21d43c31db6db6db6dbe2b5a08a56240d28703328c755655635654e94fa31e53694ba51e943a4c68c7720308e5a3668c755613cd584f84f84f84f87ba1ae849a31dd8692fa49e7e79efe73d9ade6c0f2e5d18f18f18e6ac63c90c6ac8cd18eacb463c63c63a4fd09e8474639e4c61b463b6db6db6db7c5bd6b14ac481a52e06a78e0c72d018e0c7063831c18e0c793f818e0c7063ca0c0c760c700c7063831c48e0c7063831c18e0c71880c7063b063831c18e0c70638b80c7063831c18e24730b9b6db6db6db6f8b7b6ed629589034a200a0f1c31e340c7951831c31da6380c74c724744f0c70c74470c70c72470c74c748751431c31e11e4470c70c7487690ea0e18e98e18e98e98e6d0c70c70c74c70c70c70c74c724744f0c7447309831db6db6db6dbdedbb58a56240d28702d6c76031c31c51c31c31d44618e18e18e18e3c0c70c71473079b6db6db6dbdedcdbb556240d2770130
def l51 := Q3 W Z0 8 0x49c93b0f44e49e13c2724e49c9392724e89c9392764e49d9392724e89c1de24ec9c93a8724ec3e13c8750ea1c93b0724ec9d43b6db6db6df15ac52b259213b00fc63a6818f2d7063863963863b2c7018f26f0638639278a39278638639638a3863863923863963943cb4c18e18e58e50e18e18e58e50e50e48e18e18e18f2cf0638638639638a3927863943cb1c18edb6db6db6df5f15ac52b1206143816e63863863863863ad031c31c31c0638639d031c31c51c51c31c31c31ca40c70c70c70c71e06386397031c31c51e5866db6db6db6f8ad6d2295890309dc078683a83c9aca0ea0ea0ea0ea0e141d41d41d682a283a83a839d141d03d41e59650740f507507aa283a838ebca0edb6db6db6df15ac52b12108613b80e9e70670672e0338338338338f019d83380670670670670a70670a7067067965819c4c0676db6db6db6faf8af6d62958909dc062782c0e36db6f8af6d62958908499c01c2492c3143b28712671079079439439439438ebc50e50e50e50e41e50e50e50e5c2872872e143907b6db6db6db7d7c56b14ac98484ee0353480c8540db6dbe2b5b48a564c242670079
def V89 := Q3 W Z0 8 0x68520682a00d02c131b6db6faf8b22d6295890349e002a664bdc50ec89c49cc44e44e44e44e44e44e3af113913913913943943943943913b6db6db6db7d7c56b14ac96484ee02e33013058db6dbe2b5b48a564b242670075977941e5d6507507712516720b207a83c6dd183207a07a07a83968a0ecff283be0ca0e5a30a0ea0e81ea0e5a283968cff3565ce55141cb45072d213eaaa839d6c81e6a2839a8a0ea0ea0eaf7283a83a83a50ca0e84b283a83988ca0ea0f2e31a92df283968db6db6db6df15ac52b12108694381cae81a0682a0681636db6df6715ac52b12108693c004e720f20f20f20f20f20ec0a920f20f20f20eb49079075a483c07c83c83c83c83c83c83c83c839b241db6db6db6dbb5b28a5624210d27701afa2302a3850a40b1b6db6f8b22d629589084349e0027a83a83b5075075075075075075075076141d41d41d41d8a26283a83a83d3141d03d41db6db6db6dbe2b58a564b24212770182
def w32 := Q3 W Z0 8 0x18e18e18e18ec0638638639d031d11d11c31c31c31c31c640c70c70c70c70c71e063a23995cdb6db6db6df16e5ada2b120693b80cb681a1481a019114250543298546db6dbe2c6b5b48a56240d27800cbce0ce0ce0ce0ce0ce0cf1c06706760ce019c19c780ce0ce14e14e14e0ce0ce6530338a80ce0cedb6db6db6df15e5ada452b1213b80d0e3831d34063831cb4063831c18e5a30638063b063b60c700c7063831c18e0c70a3831c18e0c7063cbbc0c74480c7063831c18e0c70639380c7063851cc9e6db6db6db6dbecebe2b58a56240d288026bc72d031e4260c793d831c31d31c31d31c31d13c51d13c51c31c51c31d31c31d11c31c55487975921c31d21c31d31c31dcfe4874874470c74c70c74c74c736863abfc18e18e98e18e18e18e98e28e89e18e90e64b063b6db6db6db7d76b6514ac481a50e06373074c0c50765071277103c81e507283941c74283941ca0e5071d0a0e5072839692ff141ca0e5071d0a0e40f283941ca0e5079698a0e507283941ca0e50797d8a0edb6db6db6db7d7c56b14ac48421a5100509a06852058db6db7dbc56b14ac48421a4f0011144062228034150a40d0342925ee6db6dbe2b5b48a5624210d27800d1
def i90 := Q3 W Z0 8 0x28730f28730f28776d8a1e676287287487a1521ca1cc3cc1cc3ca1cc1d41d21d41d41ca1ca1cc3d21d43d43c14394394398398794398798799cc50e61e50e61e50e50e61e50e50e50e61e50e61e50e50e61e50edb6db6db6de25ad9452b12069438183f10e88e88f10f10e88e88f10ed21d21d11d11d11d11d11cd888e88e88edb6db6db6ddad9453e2b120693b80aa59cd79672ce59d579672ce99e9a99cd39af4ce69cd3aa74cea9d539a733993398f15e63d33aaf7699b0631ea9db6db6db6eead6ca295890a18071665e55664e991a6262c79878b1d9e8251e943a41e24f35493cd524f2c78dfa31624f24f24f2c73566169798b1cb1e1be7fd9f162c77439afe60d893cb1cd52c796d8d595f8b1cb1cb1d6162c72c72c74a5893d0a62c73cf8cd62c76db6db6db6faf8ad629589034a5c0d131c18e3a031d831c031c18e0c70a3831c28e0c7063ccac0c7983818e0c7063831c18e2e031c18e0c727018e0c70a3999cdb6db6db6db7dbd7c56b14ac481a51003fb880340d034290340d124131b6db6faf8ad62958908c349e002ff1c18e3a031c18e0c7063831cb460c700c7063a680c70638e80c7063851c18e1470a3831c18f303031c18e29018e0c7063831c18f2d7031c18e0c717018e0c70a3997cdb6db6db6db7d7c56b6914ac481a51005238e9a063c84c18e5a06396921335431c31c740c763a00c70c798f8b4aa863a6818e18f1bb0a3c61c18e28e6a0639a818e09e18e18f0db3fcc18ef874c6c6286396818ee8335ecc17027863863863ac0c18e18f3171686d0c72d031c31d28e147427831cf3632d831db6db6db6dbe2b5b48a56240d28703ad
def i19 := Q3 W Z0 8 0xb396735f19cb39af2ce6bcb39672ce59cb39af8cf19cd396734e6bcb3ca734e69cd38af2ce6bcd39a4c59cc78af2ced9318f34edb6db6db7c5756b14ac4850c03f7297486d3574d3d53da7b4fa9f53ea7d4f7ff9f1e99faa7bd1cedf363cc1f54f69eb1b34f69f33734f69ed3d29e69e85734f3d18d1669edb6db6db76b6514ac481a52c04298e5a063c84c18f293063c85c18e98e98e031d13d11d13c13c31d11c31d31c31d13d11d13c31ddb64879a9921c31d21c31d31c31ddae4876c5921d11c31d31c31d31d31cda18eb17063863a63863863a63863a63a63b3511d13c31d21cd0e0c76db6db6db6f72d6ca29589034a1c0daf90790790790790790760549079079079075a483c83ad241e03e41e41e41e41e41e41e41e41cd920edb6db6db6ddad9452b120f0693b80d7ca4d34b647c8f13f23e4758f93e68e9a1b07c4fc1eb1f27e0fc8eb1d63e4f89eb132c758f93d63e47c9eb1f0799fcb1db6db6db6f72d6c9589034a1807771d88478470c70c70c70c729031c31c31c31c31c31d1a18e18f08e67b36db6db6db7b96b6964ac481a4ee02a38e18e18e950c70c76076076a143943b050e18e18e18e5c0c70c70c72872876db6db6db6f7f72d6c95890349dc058f5075076141d41d145075075075073a207a83a83a83a83a83a83a83a83b1541db6db6db6dbdcb5b256241e0d277016a
def t20 := Q3 W Z0 8 0x31c31c31c31d6818e18e18f340c70c70c7018e88e18e18f10ec31c31c31c31cb818e88f10edb6db6db6df15ad1452b120693b80c9d3d9aa131e61e4c754f94da43e4c7a566ee9b7931d53d51d53d31d53c53d51d51d53d31d53d51d51c53e1fe4c754f50f14f50f9b3931d53ddc66cf943d51d31d53d31d53c53d63e4c74c754f54f9af931d53d31d31d53d51d53d31d43cd4e4c76db6db6db6f8ad6ca29589034a5c0db71cb1c31cb1cb1daa18e18e58e18e9a063c7cc18e58e18e58e58e031e5060c71d031c31cb1c31c93c91c93c13c31c31c93c91c93c31c31cb1c31cb1ca1e6e62870c70c72c72876cd8a1c91c31c31c31cb1c31cb1cb1cda18e58e18e18e58e18e58e58e6d24724f0c7247351831db6db6db6dbe2dcb58a56240d28703d6a0ea0ed41d41d41d85075075075a0a8a0ea0ea0e7450740f50750750750750750750736283b6db6db6db7c56b14ac483c1a4ee032fc738ed3d279c769f2834c7cd1ce3b4f68ed1d27b4738e71da79c79b5987a4f61ed1ce39c738e71da79c769e71da3b4f38ed1cd3638edb6db6db7c5b96aac481a50c041983983b30730730760c1cc1cc1ce84a1839079839839839839839839839b0c1db6db6db6dbe2dcb556241e0d2770169a1cc3ca1cc3cc3dab10eca1cc3ca1cc3e21e43ca1ca1ca1cb42879b1a21e21cc1ca1ca1cc3cc1cc3e21cc1cc1cc1ca1ca1cc3cc3c143c43c879439439439839879439439439879879a4c50e61e50e61e50e50e50e61e50e61e50e50e61e50edb6db6db6df1625ac52b120694381b2e90ed21d21e11e11e11e11d21da43a43c23c23c23c239b211e11e11db6db6db6dbe2b58a7c56240d277014b
def s55 := Q3 W Z0 4 0x27169bda6b6999a56e957a4568e7a3868c9a29689ba23e885a1d684ba01e7c99dd66d398465cd96de5b3969659393064b792c64a990c642d8f763d38d6600b9b6db6db6f8ad629589034a9809629ecd5098ea9e98f3874c4c29e98e98f227263aa7aa3aa78a78a7aa3aa38a78a7a63aa78a7ce0c29e29f0e7287c00c29eee7368ca1e29e98ea9e98ea9e98e98e98ea9e98e98e98ea9ea8ea9e98ea8e6af263b6db6db6db7d9c56b14ac481a52e05fb8e18e9a063b0c70c7618e18e98e18e98e18f18e18f18e18e18e48e18e18e88e18e89e18e89e18e18f0e3423863863a63a43863a6386396910e88e18e18e18e98e18e18e18e98e18e98e18e98e48e89e18e88e6ab063b6db6db6db7c56b1512ac481a50e06398718728f1871871871879118a1c61ca1c61c23c23e41d8c3947c83d07b030f20f20f20f40e30e51e30e51e51ed518728f28f6a8c39478c3cdfc30e5a1439478c39478c38c38c39478c38c38c39479439478c3c83d078c38c39479479b461ca3db6db6db6dbe2b58a5624220d287036d
def X : List (List (List (G5 × Nat))) := [[h29, t89, j96, j33, y24, C33, Q32, F63, L88, x54, T48, s88, V47, Z86, B51, r43],
 [k42, R53, t37, G14, G46, U27, L75, V30, Q52, E24, P66, U54, s83, f44, e21, Z18],
 [v83, X68, a69, v13, v64, w89, Q11, z28, K70, k90, G67, r21, b50, p43, X20, t14],
 [j14, w83, R98, G17, G82, E26, G95, p65, r36, e99, i58, t30, l71, r20, A45, J61],
 [Z58, F45, a95, K62, J85, Y34, g40, d78, C85, W88, o70, x34, i40, W98, l61, K49],
 [g36, N15, Y41, r18, H13, S52, K11, I96, V63, Z20, r59, d61, Q54, I14, f30, c84],
 [T37, p28, H47, g20, E20, Q73, J46, s85, Y18, E78, N38, H23, D58, e91, o93, j11],
 [g33, j19, P73, E32, s37, L90, H46, C31, q67, f27, j37, E70, l90, j36, K42, i87],
 [E11, y13, N93, G40, N48, p56, b93, H94, o88, A85, d98, c78, Q64, r41, g47, E66],
 [g69, a82, d13, O86, Z69, o56, l51, V89, w32, i90, i19, t20, s55]]
def R3 : List (List (List G5)) := l8 X
def P : G5 × Nat → Bool := Y0 T R3 Q0
set_option maxHeartbeats 0 in
theorem K99 : h29.all P ∧ t89.all P ∧ j96.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T3 : j33.all P ∧ y24.all P ∧ C33.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem i7 : Q32.all P ∧ F63.all P ∧ L88.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K5 : x54.all P ∧ T48.all P ∧ s88.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m49 : V47.all P ∧ Z86.all P ∧ B51.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem V99 : r43.all P ∧ k42.all P ∧ R53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k17 : t37.all P ∧ G14.all P ∧ G46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J81 : U27.all P ∧ L75.all P ∧ V30.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f77 : Q52.all P ∧ E24.all P ∧ P66.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O20 : U54.all P ∧ s83.all P ∧ f44.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I92 : e21.all P ∧ Z18.all P ∧ v83.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L15 : X68.all P ∧ a69.all P ∧ v13.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y27 : v64.all P ∧ w89.all P ∧ Q11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g41 : z28.all P ∧ K70.all P ∧ k90.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f76 : G67.all P ∧ r21.all P ∧ b50.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m17 : p43.all P ∧ X20.all P ∧ t14.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F17 : j14.all P ∧ w83.all P ∧ R98.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F46 : G17.all P ∧ G82.all P ∧ E26.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r71 : G95.all P ∧ p65.all P ∧ r36.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y43 : e99.all P ∧ i58.all P ∧ t30.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A98 : l71.all P ∧ r20.all P ∧ A45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K25 : J61.all P ∧ Z58.all P ∧ F45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem V49 : a95.all P ∧ K62.all P ∧ J85.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J35 : Y34.all P ∧ g40.all P ∧ d78.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem u29 : C85.all P ∧ W88.all P ∧ o70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I43 : x34.all P ∧ i40.all P ∧ W98.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S28 : l61.all P ∧ K49.all P ∧ g36.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem D97 : N15.all P ∧ Y41.all P ∧ r18.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g26 : H13.all P ∧ S52.all P ∧ K11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z89 : I96.all P ∧ V63.all P ∧ Z20.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r67 : r59.all P ∧ d61.all P ∧ Q54.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M67 : I14.all P ∧ f30.all P ∧ c84.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p36 : T37.all P ∧ p28.all P ∧ H47.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y52 : g20.all P ∧ E20.all P ∧ Q73.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B81 : J46.all P ∧ s85.all P ∧ Y18.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o80 : E78.all P ∧ N38.all P ∧ H23.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t50 : D58.all P ∧ e91.all P ∧ o93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S69 : j11.all P ∧ g33.all P ∧ j19.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem U78 : P73.all P ∧ E32.all P ∧ s37.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x28 : L90.all P ∧ H46.all P ∧ C31.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T54 : q67.all P ∧ f27.all P ∧ j37.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y19 : E70.all P ∧ l90.all P ∧ j36.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem R20 : K42.all P ∧ i87.all P ∧ E11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H14 : y13.all P ∧ N93.all P ∧ G40.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p51 : N48.all P ∧ p56.all P ∧ b93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I79 : H94.all P ∧ o88.all P ∧ A85.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J76 : d98.all P ∧ c78.all P ∧ Q64.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H33 : r41.all P ∧ g47.all P ∧ E66.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F82 : g69.all P ∧ a82.all P ∧ d13.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s48 : O86.all P ∧ Z69.all P ∧ o56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n16 : l51.all P ∧ V89.all P ∧ w32.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O74 : i90.all P ∧ i19.all P ∧ t20.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem R18 : s55.all P := by decide +kernel
theorem V0 : X.all (fun i7 => i7.all (fun T3 => T3.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, K99, T3, i7, K5, m49, V99, k17, J81, f77, O20, I92, L15, Y27, g41, f76, m17, F17, F46, r71, y43, A98, K25, V49, J35, u29, I43, S28, D97, g26, Z89, r67, M67, p36, Y52, B81, o80, t50, S69, U78, x28, T54, Y19, R20, H14, p51, I79, J76, H33, F82, s48, n16, O74, R18]
def y1 : Nat := 0x4e3cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem q0 : K2 (mkD T) ((M6 X).map Prod.fst) ((L0 B).filter (fun k => Nat.ble k.2.2 I6)) y1 = true := by decide +kernel
theorem L61 (C : PEqualNP.CircuitLowerBounds.Circuit) (D9 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 12) (a8 : PEqualNP.NotBracket.notCount C ≤ 2)
  (B0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (4557377015949495871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 C17 T B I6 (by decide +kernel) (by decide +kernel) (by decide +kernel) X R3 rfl Q0 V0 y1 q0
  C D9 hs a8 B0
end U
end PEqualNP.Outside.L_meta_135909_aux
theorem PEqualNP.Outside.L_meta_135909 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (4557377015949495871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, D9, _, W7, hnot, B0⟩
  exact PEqualNP.Outside.L_meta_135909_aux.U.L61 C D9 (Nat.le_of_eq W7) hnot B0
