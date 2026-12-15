import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135911_aux
namespace y1
def X8 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def J6 : Bool → Nat
 | true => 1
 | false => 0
theorem C7 (c u v : Bool) : X8 c u v = X8 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem m72 {c u F8 v : Bool} (h : X8 c u v ≠ X8 c F8 v) :
  X8 c u v = u ∧ X8 c F8 v = F8 ∧ v = !c := by
 cases c <;> cases u <;> cases F8 <;> cases v <;> simp_all [X8]
theorem M91 {c u v F8 L0 : Bool} (h1 : X8 c u v = true) (h2 : X8 c F8 L0 = false) :
  (u = true ∧ F8 = false) ∨ (v = true ∧ L0 = false) := by
 cases c <;> cases u <;> cases v <;> cases F8 <;> cases L0 <;> simp_all [X8]
theorem S5 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def b1 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem A6 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ b1 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [b1, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [b1]
theorem m7 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (b1 k w X).card + 1 = X.card + J6 k := by
 cases k
 ·simp only [b1, Bool.cond_false, J6, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [b1, Bool.cond_true, J6]
theorem d7 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section D28
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (u8 : P → Bool)
def V5 (S : Finset W) (w : W) (x q : P) : Prop :=
 u8 x ≠ u8 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def T9 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, V5 ev u8 S w x q
def R1 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, T9 ev u8 S i x ∧ T9 ev u8 S j x ∧ T9 ev u8 S i y ∧ T9 ev u8 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def Y2 (S : Finset W) (w : W) : Prop :=
 ∃ x y, T9 ev u8 S w x ∧ T9 ev u8 S w y ∧ u8 x = u8 y ∧ ev w x ≠ ev w y
def o6 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → R1 ev u8 S i j) ∧ (β = true → ∀ i ∈ C, Y2 ev u8 S i)
def Sep (S : Finset W) : Prop := ∀ x q, u8 x ≠ u8 q → ∃ w ∈ S, ev w x ≠ ev w q
def a7 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (b1 k a S)
def G3 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c k4 I4, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = X8 c (ev a x) (ev d x)) ∧
    S' = insert g (b1 I4 d (b1 k4 a S))
def Closed (ok : W → Prop) (s0 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {s0} b t) ∧ (∀ S S' b t, a7 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, G3 ev ok S S' → Q S' b t → Q S (b + 1) t)
def B2 (ok : W → Prop) (s0 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok s0 Q → Q S b t
def g6 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, T9 ev u8 S w x → T9 ev u8 S' w' x) ∧
    (∀ x y, T9 ev u8 S w x → T9 ev u8 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem Z7 {S S' : Finset W} {i j i' m4 : W} (h : R1 ev u8 S i j) (hi : g6 ev u8 S S' i i')
  (hj : g6 ev u8 S S' j m4) (z8 : i' ≠ m4) : R1 ev u8 S' i' m4 := by
 obtain ⟨-, x, y, h1, h2, s6, W7, h5⟩ := h
 refine ⟨z8, x, y, hi.1 x h1, hj.1 x h2, hi.1 y s6, hj.1 y W7, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 s6 h5)
 ·exact Or.inr (hj.2 x y h2 W7 h5)
theorem g22 {S : Finset W} {i j : W} (h : R1 ev u8 S i j) : R1 ev u8 S j i := by
 obtain ⟨z8, x, y, h1, h2, s6, W7, h5⟩ := h
 exact ⟨Ne.symm z8, x, y, h2, h1, W7, s6, h5.symm⟩
theorem f8 {S S' : Finset W} {w w' : W} (h : Y2 ev u8 S w) (hw : g6 ev u8 S S' w w') :
  Y2 ev u8 S' w' := by
 obtain ⟨x, y, h1, h2, s6, W7⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, s6, hw.2 x y h1 h2 W7⟩
theorem M2 {S S' C D : Finset W} {β : Bool} (h : o6 ev u8 S C β) (hD : D ⊆ C)
  (b9 : ∀ w ∈ D, w ∈ S' ∧ g6 ev u8 S S' w w) : o6 ev u8 S' D β := by
 refine ⟨fun w hw => (b9 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact Z7 ev u8 (h.2.1 i (hD hi) j (hD hj) hij) (b9 i hi).2 (b9 j hj).2 hij
 ·exact f8 ev u8 (h.2.2 hb i (hD hi)) (b9 i hi).2
theorem I3 {S S' C D : Finset W} {β : Bool} {e g : W} (h : o6 ev u8 S C β) (hD : D ⊆ C)
  (b9 : ∀ w ∈ D, w ∈ S' ∧ g6 ev u8 S S' w w) (he : e ∈ C) (H10 : e ∉ D) (hg : g ∈ S')
  (W8 : g ∉ D) (O3 : g6 ev u8 S S' e g) : o6 ev u8 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (b9 w hw).1
 ·intro i V43 j S84 hij
  rcases Finset.mem_insert.1 V43 with h1 | hi <;> rcases Finset.mem_insert.1 S84 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact Z7 ev u8 (h.2.1 e he j (hD hj) (fun s6 => H10 (s6 ▸ hj))) O3 (b9 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact Z7 ev u8 (h.2.1 i (hD hi) e he (fun s6 => H10 (s6 ▸ hi))) (b9 i hi).2 O3 hij
  ·exact Z7 ev u8 (h.2.1 i (hD hi) j (hD hj) hij) (b9 i hi).2 (b9 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact f8 ev u8 (h.2.2 hb e he) O3
  ·exact f8 ev u8 (h.2.2 hb i (hD hi)) (b9 i hi).2
theorem t59 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = X8 c (ev a x) (ev d x)) (m6 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (l0 : u ≠ a) (F26 : u ≠ d) : g6 ev u8 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, s6⟩ => ⟨q, h1, h2, fun v hv d5 => ?_⟩, fun x y _ _ h => h⟩
 by_cases l5 : v = g
 ·subst l5
  rw [hg, hg, s6 a ha (Ne.symm l0), s6 d hd (Ne.symm F26)]
 ·exact s6 v (m6 v hv l5) d5
theorem Z9 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = X8 c (ev a x) (ev d x)) (hd : d ∈ S) (I5 : d ≠ a)
  (m6 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (D9 : Sep ev u8 S') :
  ∀ x q, V5 ev u8 S a x q → V5 ev u8 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, s6⟩
 have N3 : ev d x = ev d q := s6 d hd I5
 have V1 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, z8⟩ := D9 x q h1
  by_cases H8 : w = g
  ·exact H8 ▸ z8
  ·exact absurd (s6 w (m6 w hw H8).1 (m6 w hw H8).2) z8
 rw [hg, hg, N3] at V1
 obtain ⟨e1, e2, R6⟩ := m72 V1
 refine ⟨⟨h1, ?_, fun v hv l5 => s6 v (m6 v hv l5).1 (m6 v hv l5).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, N3]; exact V1
 ·rw [hg, N3]; exact e1
 ·rw [hg]; exact e2
 ·rw [N3]; exact R6
theorem W4 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = X8 c (ev a x) (ev d x)) (hd : d ∈ S) (I5 : d ≠ a)
  (m6 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (D9 : Sep ev u8 S') : g6 ev u8 S S' a g := by
 have H := Z9 ev u8 hg hd I5 m6 D9
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, U3⟩ z8 => ?_⟩
 rw [(H x q hq).2.1, (H y r U3).2.1]
 exact z8
theorem s65 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = X8 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (f6 : a ≠ d)
  (m6 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (D9 : Sep ev u8 S') : ¬ R1 ev u8 S a d := by
 have b40 := Z9 ev u8 hg hd (Ne.symm f6) (fun v hv l5 => ⟨(m6 v hv l5).1, (m6 v hv l5).2.1⟩) D9
 have hg' : ∀ x, ev g x = X8 c (ev d x) (ev a x) := fun x => by rw [hg, C7]
 have i29 := Z9 ev u8 hg' ha f6 (fun v hv l5 => ⟨(m6 v hv l5).1, (m6 v hv l5).2.2⟩) D9
 rintro ⟨-, x, y, ⟨n4, s1⟩, ⟨S2, s2⟩, ⟨P1, o9⟩, ⟨O74, l8⟩, h5⟩
 have e1 := (b40 x n4 s1).2.2.2
 have e2 := (i29 x S2 s2).2.2.2
 have R6 := (b40 y P1 o9).2.2.2
 have i3 := (i29 y O74 l8).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans i3.symm)
 ·exact h5 (e1.trans R6.symm)
theorem M17 {S S' : Finset W} {a z u : W} (k3 : ∀ x, ev z x = !ev a x)
  (m6 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (l0 : u ≠ a) : g6 ev u8 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, s6⟩ => ⟨q, h1, h2, fun v hv d5 => ?_⟩, fun x y _ _ h => h⟩
 by_cases t6 : v = z
 ·subst t6
  rw [k3, k3, s6 a ha (Ne.symm l0)]
 ·exact s6 v (m6 v hv t6) d5
theorem p20 {S S' : Finset W} {a z : W} (k3 : ∀ x, ev z x = !ev a x)
  (m6 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : g6 ev u8 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, s6⟩ => ⟨q, h1, ?_, fun v hv t6 => s6 v (m6 v hv t6).1 (m6 v hv t6).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [k3, k3]; exact S5 h2
 ·rw [k3, k3]; exact S5 h
theorem p52 {S S' C : Finset W} {a d g : W} {c k4 I4 β : Bool}
  (hg : ∀ x, ev g x = X8 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (f6 : a ≠ d) (O9 : g ∉ S)
  (C3 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → k4 = true) ∧ (v = d → I4 = true))
  (U5 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (C5 : g ∈ S')
  (D9 : Sep ev u8 S') (hC : o6 ev u8 S C β) :
  ∃ C', o6 ev u8 S' C' β ∧ C.card ≤ C'.card + J6 k4 + J6 I4 := by
 have D8 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have W8 : g ∉ (C.erase a).erase d := fun h => O9 (hC.1 (D8 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ g6 ev u8 S S' w w := by
  intro w hw
  obtain ⟨b20, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨R4, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨U5 w (hC.1 hw) R4 b20, t59 ev u8 hg (fun v hv l5 => (C3 v hv l5).1) ha hd R4 b20⟩
 have hg' : ∀ x, ev g x = X8 c (ev d x) (ev a x) := fun x => by rw [hg, C7]
 have F59 := d7 (C.erase a) d
 have T78 := d7 C a
 have d9 := Finset.card_insert_of_notMem W8
 have o27 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have a85 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases k4 <;> cases I4
 ·have j5 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv l5 =>
   ⟨(C3 v hv l5).1, fun h => Bool.false_ne_true ((C3 v hv l5).2.1 h)⟩
  have C9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv l5 =>
   ⟨(C3 v hv l5).1, fun h => Bool.false_ne_true ((C3 v hv l5).2.2 h)⟩
  have t5 := W4 ev u8 hg hd (Ne.symm f6) j5 D9
  have TD := W4 ev u8 hg' ha f6 C9 D9
  by_cases w8 : a ∈ C
  ·have C8 : d ∉ C := fun C8 => s65 ev u8 hg ha hd f6
    (fun v hv l5 => ⟨(j5 v hv l5).1, (j5 v hv l5).2, (C9 v hv l5).2⟩) D9 (hC.2.1 a w8 d C8 f6)
   refine ⟨_, I3 ev u8 hC D8 tail w8 o27 C5 W8 t5, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => C8 (Finset.mem_of_mem_erase h))] at d9 ⊢
   simp only [J6]
   omega
  ·by_cases C8 : d ∈ C
   ·refine ⟨_, I3 ev u8 hC D8 tail C8 a85 C5 W8 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem w8] at d9 F59 ⊢
    simp only [J6]
    omega
   ·refine ⟨_, M2 ev u8 hC D8 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem w8, Finset.erase_eq_of_notMem C8]
    simp only [J6]
    omega
 ·have j5 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv l5 =>
   ⟨(C3 v hv l5).1, fun h => Bool.false_ne_true ((C3 v hv l5).2.1 h)⟩
  have t5 := W4 ev u8 hg hd (Ne.symm f6) j5 D9
  by_cases w8 : a ∈ C
  ·refine ⟨_, I3 ev u8 hC D8 tail w8 o27 C5 W8 t5, ?_⟩
   simp only [J6]
   omega
  ·refine ⟨_, M2 ev u8 hC D8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem w8] at F59 ⊢
   simp only [J6]
   omega
 ·have C9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv l5 =>
   ⟨(C3 v hv l5).1, fun h => Bool.false_ne_true ((C3 v hv l5).2.2 h)⟩
  have TD := W4 ev u8 hg' ha f6 C9 D9
  by_cases C8 : d ∈ C
  ·refine ⟨_, I3 ev u8 hC D8 tail C8 a85 C5 W8 TD, ?_⟩
   simp only [J6]
   omega
  ·refine ⟨_, M2 ev u8 hC D8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => C8 (Finset.mem_of_mem_erase h))]
   simp only [J6]
   omega
 ·refine ⟨_, M2 ev u8 hC D8 tail, ?_⟩
  simp only [J6]
  omega
theorem r77 {S S' C : Finset W} {a z : W} {k β : Bool}
  (k3 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (L8 : z ∉ S)
  (C3 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (U5 : ∀ v ∈ S, v ≠ a → v ∈ S') (R47 : z ∈ S') (hC : o6 ev u8 S C β) :
  ∃ C', o6 ev u8 S' C' β ∧ C.card ≤ C'.card + J6 k := by
 have D8 : C.erase a ⊆ C := Finset.erase_subset _ _
 have R51 : z ∉ C.erase a := fun h => L8 (hC.1 (D8 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ g6 ev u8 S S' w w := by
  intro w hw
  obtain ⟨R4, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨U5 w (hC.1 hw) R4, M17 ev u8 k3 (fun v hv t6 => (C3 v hv t6).1) ha R4⟩
 have T78 := d7 C a
 have d9 := Finset.card_insert_of_notMem R51
 cases k
 ·have j5 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv t6 =>
   ⟨(C3 v hv t6).1, fun h => Bool.false_ne_true ((C3 v hv t6).2 h)⟩
  by_cases w8 : a ∈ C
  ·refine ⟨_, I3 ev u8 hC D8 tail w8 (Finset.notMem_erase a C) R47 R51
    (p20 ev u8 k3 j5), ?_⟩
   simp only [J6]
   omega
  ·refine ⟨_, M2 ev u8 hC D8 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem w8]
   simp only [J6]
   omega
 ·refine ⟨_, M2 ev u8 hC D8 tail, ?_⟩
  simp only [J6]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev u8 S ∧ ∀ C β, o6 ev u8 S C β → S.card + C.card + J6 β ≤ b + 2
theorem V71 (s0 : W) (B8 : ∀ x, ev s0 x = u8 x) (b : Nat) : Bound ev u8 {s0} b := by
 refine ⟨fun x q Q7 => ⟨s0, Finset.mem_singleton_self _, by rw [B8, B8]; exact Q7⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [J6]
  omega
 ·have C6 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have y19 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, R0, z8⟩ := hC.2.2 rfl i hi
   rw [y19, B8, B8] at z8
   exact z8 R0
  subst C6
  simp only [J6, Finset.card_empty]
  omega
theorem S47 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : a7 ev ok S S')
    (h : Bound ev u8 S' b) : Bound ev u8 S b := by
  obtain ⟨a, z, k, ha, L8, -, k3, rfl⟩ := hs
  obtain ⟨D9, G1⟩ := h
  have M20 : z ∉ b1 k a S := fun h => L8 (A6.1 h).1
  have f5 := Finset.card_insert_of_notMem M20
  have X9 := m7 k ha
  refine ⟨fun x q Q7 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, z8⟩ := D9 x q Q7
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => z8 (by rw [k3, k3, h2])⟩
    · exact ⟨w, (A6.1 hw).1, z8⟩
  · obtain ⟨C', Z8, hle⟩ := r77 ev u8 k3 ha L8
      (fun v hv t6 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 t6
        · exact A6.1 hv)
      (fun v hv S9 => Finset.mem_insert_of_mem (A6.2 ⟨hv, fun h => absurd h S9⟩))
      (Finset.mem_insert_self _ _) hC
    have := G1 C' β Z8
    omega
theorem v31 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : G3 ev ok S S')
    (h : Bound ev u8 S' b) : Bound ev u8 S (b + 1) := by
  obtain ⟨a, d, g, c, k4, I4, ha, hd, f6, O9, -, hg, rfl⟩ := hs
  obtain ⟨D9, G1⟩ := h
  have hd' : d ∈ b1 k4 a S := A6.2 ⟨hd, fun h => absurd h (Ne.symm f6)⟩
  have N50 : g ∉ b1 I4 d (b1 k4 a S) := fun h => O9 (A6.1 (A6.1 h).1).1
  have f5 := Finset.card_insert_of_notMem N50
  have X9 := m7 I4 hd'
  have W61 := m7 k4 ha
  refine ⟨fun x q Q7 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, z8⟩ := D9 x q Q7
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (z8 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (A6.1 (A6.1 hw).1).1, z8⟩
  · obtain ⟨C', Z8, hle⟩ := p52 ev u8 hg ha hd f6 O9
      (fun v hv l5 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 l5
        · have h2 := A6.1 hv
          have s6 := A6.1 h2.1
          exact ⟨s6.1, s6.2, h2.2⟩)
      (fun v hv S9 q29 => Finset.mem_insert_of_mem
        (A6.2 ⟨A6.2 ⟨hv, fun h => absurd h S9⟩, fun h => absurd h q29⟩))
      (Finset.mem_insert_self _ _) D9 hC
    have := G1 C' β Z8
    omega
theorem b4 (ok : W → Prop) (s0 : W) (B8 : ∀ x, ev s0 x = u8 x) {S : Finset W} {b t : Nat}
    (h : B2 ev ok s0 S b t) : Bound ev u8 S b :=
  h (fun S b _ => Bound ev u8 S b)
    ⟨fun b _ => V71 ev u8 s0 B8 b, fun _ _ _ _ hs h => S47 ev u8 ok hs h,
      fun _ _ _ _ hs h => v31 ev u8 ok hs h⟩
def A62 (S : Finset W) : Prop := ∀ x q, u8 x = true → u8 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem D71 (ok : W → Prop) (s0 : W) (B8 : ∀ x, ev s0 x = u8 x) {S : Finset W} {b : Nat}
  (h : B2 ev ok s0 S b 0) : A62 ev u8 S := by
 refine h (fun S _ t => t = 0 → A62 ev u8 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨s0, Finset.mem_singleton_self _, by rw [B8]; exact hx, by rw [B8]; exact hq⟩
 ·intro _ _ _ t _ _ C6
  exact absurd C6 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs V3 C6 x q hx hq
  obtain ⟨a, d, g, c, k4, I4, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := V3 C6 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases M91 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (A6.1 (A6.1 hw).1).1, h1, h2⟩
end D28
end y1
namespace y1
def f4 : Nat := 18446744073709551615
theorem r8 : f4 = 2 ^ 64 - 1 := by decide
theorem N6 (i : Nat) : f4.testBit i = decide (i < 64) := by
 rw [r8]
 exact Nat.testBit_two_pow_sub_one 64 i
def r7 (v r : Nat) : Nat := if v.testBit r then v ^^^ f4 else v
theorem G6 {v r q : Nat} (hq : q < 64) : (r7 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold r7
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, N6, hq]
 ·simp [h]
def notM (c : Nat) : Nat := f4 ^^^ (c &&& f4)
theorem o76 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, N6, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, N6, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, S6 => S6
 | v :: l, Z5, S6 => cc r l (Z5 ||| r7 v r) (S6 ||| (Z5 &&& r7 v r))
theorem z31 (r q : Nat) : ∀ (l : List Nat) (Z5 S6 : Nat), S6.testBit q = true → (cc r l Z5 S6).testBit q = true
  | [], _, _, h => h
  | v :: l, Z5, S6, h => by
    simp only [cc]
    exact z31 r q l _ _ (by simp [Nat.testBit_or, h])
theorem V7 (r q : Nat) : ∀ (l : List Nat) (Z5 S6 u : Nat), Z5.testBit q = true → u ∈ l →
    (r7 u r).testBit q = true → (cc r l Z5 S6).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, Z5, S6, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact z31 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact V7 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem V58 (r q : Nat) : ∀ (l : List Nat) (Z5 S6 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (r7 u r).testBit q = true → (r7 v r).testBit q = true → (cc r l Z5 S6).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, Z5, S6, u, v, hu, hv, K5, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl K5
      · exact V7 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact V7 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact V58 r q l _ _ u v hu' hv' K5 h1 h2
def V6 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: V6 S (r + 1) n
def Y9 (T k c r : Nat) : Bool := (r7 T r &&& r7 k r &&& notM c) != 0
def O0 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if Y9 T k c r then 2 ^ r else 0) ||| O0 T k (r + 1) cs
theorem E29 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (O0 T k r (V6 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ Y9 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [V6, O0] at h
  | succ n Q6 =>
    intro r h
    simp only [V6, O0, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, s6⟩ := Q6 (r + 1) h
      exact ⟨by omega, by omega, s6⟩
def M0 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def P7 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem Q8 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : Y9 T k (cc p S 0 0) p = true) : T9 M0 (P7 T) S.toFinset k ⟨p, hp⟩ := by
 unfold Y9 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, s6⟩ := hq
 obtain ⟨a4, hc⟩ := (o76 _ _).1 s6
 refine ⟨⟨q, a4⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((G6 a4).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((G6 a4).1 h2) e.symm
 ·intro v hv Y25
  show v.testBit p = v.testBit q
  by_contra z8
  have W7 : (r7 v p).testBit q = true := (G6 a4).2 (fun e => z8 e.symm)
  have h5 := V58 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm Y25) h2 W7
  rw [hc] at h5
  exact Bool.false_ne_true h5
def P3 (s w : Nat) : Bool := (s &&& f4 &&& w) != 0 && (s &&& notM w) != 0
theorem x20 {s w : Nat} (h : P3 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [P3, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, N6, decide_eq_true_eq] at hx hy
 obtain ⟨⟨E15, I2⟩, W41⟩ := hx
 obtain ⟨j66, f94⟩ := hy
 obtain ⟨t24, u33⟩ := (o76 _ _).1 f94
 exact ⟨x, y, I2, t24, E15, j66, by rw [W41, u33]; decide⟩
def e6 (T : Nat) (S : List Nat) (k : Nat) : Nat := O0 T k 0 (V6 S 0 64)
theorem Q9 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (e6 T S k).testBit p = true) :
  ∃ hp : p < 64, T9 M0 (P7 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, s6⟩ := E29 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, Q8 hk hp s6⟩
def g40 (w s w' s' : Nat) : Bool := P3 (s &&& s') w || P3 (s &&& s') w'
theorem A3 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : g40 i (e6 T S i) j (e6 T S j) = true) : R1 M0 (P7 T) S.toFinset i j := by
 have key : ∀ w, P3 (e6 T S i &&& e6 T S j) w = true → ∃ x y : Fin 64,
   T9 M0 (P7 T) S.toFinset i x ∧ T9 M0 (P7 T) S.toFinset j x ∧
   T9 M0 (P7 T) S.toFinset i y ∧ T9 M0 (P7 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, M7, e9, z8⟩ := x20 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at M7 e9
  obtain ⟨_, s1⟩ := Q9 hi M7.1
  obtain ⟨_, s2⟩ := Q9 hj M7.2
  obtain ⟨_, o9⟩ := Q9 hi e9.1
  obtain ⟨_, l8⟩ := Q9 hj e9.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, o9, l8, z8⟩
 simp only [g40, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, o9, l8, z8⟩ := key i h
  exact ⟨hij, x, y, s1, s2, o9, l8, Or.inl z8⟩
 ·obtain ⟨x, y, s1, s2, o9, l8, z8⟩ := key j h
  exact ⟨hij, x, y, s1, s2, o9, l8, Or.inr z8⟩
def l2 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && l2 l
theorem I46 : ∀ l : List Nat, l2 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [l2, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, I46 l h.2⟩
end y1
namespace g5
open y1
section q73
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (u8 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def R2 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, R2 S n p ∧ u8 p = true ∧ Le ev S p q ∧ u8 q = false ∧ Le ev S q r
theorem d89 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem O88 {S : Finset W} (n : Nat) : ∀ {p r : P}, R2 ev u8 S n p → Le ev S p r → R2 ev u8 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h q50
    obtain ⟨K8, q, h1, h2, s6, W7, h5⟩ := h
    exact ⟨K8, q, h1, h2, s6, W7, d89 ev h5 q50⟩
theorem w5 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → R2 ev u8 S n r → R2 ev u8 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, s6, W7, h5⟩ := h
      exact w5 n m (by omega) (O88 ev u8 n h1 (d89 ev s6 h5))
theorem A58 {S S' : Finset W} (x7 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, R2 ev u8 S n r → R2 ev u8 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, s6, W7, h5⟩ := h
    exact ⟨p, q, A58 x7 n h1, h2, x7 _ _ s6, W7, x7 _ _ h5⟩
theorem o0 {S : Finset W} {a z : W} {k : Bool} (k3 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (b1 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [k3] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (A6.1 hw).1 hp
theorem a6 {S : Finset W} {a z : W} {k : Bool} (k3 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, R2 ev u8 S n r → ev a r = false → R2 ev u8 (insert z (b1 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, U3 => by
    obtain ⟨p, q, h1, h2, s6, W7, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at U3; exact absurd U3 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [s6 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, a6 k3 ha n h1 hp, h2, o0 ev k3 s6 (hp.trans hq.symm),
      W7, o0 ev k3 h5 (hq.trans U3.symm)⟩
theorem Y76 {S : Finset W} {a z : W} {k : Bool} (k3 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, R2 ev u8 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, R2 ev u8 (insert z (b1 k a S)) i s) ∧ R2 ev u8 (insert z (b1 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, U3 => by
    obtain ⟨p, q, h1, h2, s6, W7, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, a6 ev u8 k3 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := s6 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := Y76 k3 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, o0 ev k3 s6 (e.trans eq.symm), W7,
        o0 ev k3 h5 (eq.trans U3.symm)⟩⟩
theorem k28 {c u v F8 L0 : Bool} (h1 : u = true → F8 = true) (h2 : v = true → L0 = true)
  (h : X8 c u v = true) : X8 c F8 L0 = true := by
 cases c <;> cases u <;> cases v <;> cases F8 <;> cases L0 <;> simp_all [X8]
theorem a86 (ok : W → Prop) (s0 : W) (B8 : ∀ x, ev s0 x = u8 x) {S : Finset W} {b t : Nat}
  (h : B2 ev ok s0 S b t) : ∀ r, ¬ R2 ev u8 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ R2 ev u8 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := w5 ev u8 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, s6, W7, -⟩ := h1
  have := s6 s0 (Finset.mem_singleton_self _) (by rw [B8]; exact h2)
  rw [B8, W7] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs V3 r hd
  obtain ⟨a, z, k, ha, -, -, k3, rfl⟩ := hs
  cases e : ev a r
  ·exact V3 r (w5 ev u8 _ _ (by rw [Nat.pow_succ]; omega) (a6 ev u8 k3 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := Y76 ev u8 k3 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact V3 s (w5 ev u8 _ _ hi hs)
   ·exact V3 r (w5 ev u8 _ _ (by omega) hj)
 ·intro S S' _ t hs V3 r hd
  obtain ⟨a, d, g, c, k4, I4, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine V3 r (A58 ev u8 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact k28 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (A6.1 (A6.1 hw).1).1 hp
end q73
abbrev y4 := Nat × Nat × Nat × Nat × Nat
theorem r3 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem z4 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem k7 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem M3 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem h85 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def i7 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def Y7 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def K7 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => i7 (K7 s k X) (s * 2 ^ k)
def n7 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => Y7 (n7 s k X) (s * 2 ^ k)
def q6 (X : Nat) : Nat := i7 (i7 (i7 (i7 (i7 (i7 X 1) 2) 4) 8) 16) 32
def H7 (X : Nat) : Nat := i7 (i7 (i7 (i7 (i7 (i7 X 64) 128) 256) 512) 1024) 2048
def W6 (X : Nat) : Nat := Y7 (Y7 (Y7 (Y7 (Y7 (Y7 X 1) 2) 4) 8) 16) 32
def r63 (X : Nat) : Nat := Y7 (Y7 (Y7 (Y7 (Y7 (Y7 X 64) 128) 256) 512) 1024) 2048
theorem l47 (s X : Nat) (k : Nat) : ∀ i, (K7 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [K7, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k Q6 =>
    intro i
    simp only [K7, i7, r3, M3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Q6]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨C6, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases o7 : j < 2 ^ k
      · exact Or.inl ⟨j, o7, h1, h2⟩
      · obtain ⟨m4, rfl⟩ : ∃ m4, j = m4 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, m4, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * m4 = i - (s * m4 + s * 2 ^ k) by omega]; exact h2
theorem N35 (s X : Nat) (k : Nat) : ∀ i, (n7 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [n7, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k Q6 =>
    intro i
    simp only [n7, Y7, r3, h85, Bool.or_eq_true, Q6]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases o7 : j < 2 ^ k
      · exact Or.inl ⟨j, o7, h⟩
      · obtain ⟨m4, rfl⟩ : ∃ m4, j = m4 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨m4, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * m4 + s * 2 ^ k) = s * 2 ^ k + i + s * m4 by omega] at h; exact h
theorem G62 (X i : Nat) : (q6 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := l47 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem f46 (X i : Nat) : (H7 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := l47 64 X 6 i
theorem X7 (X i : Nat) : (W6 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := N35 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem t19 (X i : Nat) : (r63 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 N35 64 X 6 i
def B0 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (B0 w (x + 1) n)
def g2 (w : Nat) : Nat := B0 w 0 64
theorem Q81 (w : Nat) : ∀ (n x i : Nat), (B0 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [B0] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [B0, r3, Bool.or_eq_true, Q81 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, s6, W7⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, s6, W7⟩
    · rintro ⟨y, h1, h2, s6, W7⟩
      by_cases e : y = x
      · subst e
        left
        rw [W7]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact s6.symm
      · exact Or.inr ⟨y, by omega, by omega, s6, W7⟩
theorem z9 (w i : Nat) : (g2 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [g2, Q81]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, W7⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, s6⟩
  exact ⟨i / 64, by omega, by omega, by omega, s6⟩
def k78 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem d80 (n i : Nat) : (k78 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def N4 : Nat := k78 4096
theorem f1 (i : Nat) : N4.testBit i = decide (i < 4096) := d80 4096 i
def u6 : Nat := N4 / f4
theorem J49 : u6 = g2 f4 := by decide +kernel
theorem m3 (i : Nat) : u6.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [J49, z9, N6]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : y4) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def a5 (w r c s : Nat) : y4 := (w, r, c, s, Nat.xor r c)
def s7 (w s : Nat) : y4 := a5 w (q6 s) (H7 w) s
def mkD (w : Nat) : y4 := s7 w (g2 w)
theorem G0 {w r c s : Nat}
  (U3 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (a5 w r c s) := by
 intro i
 refine ⟨U3 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [k7, U3, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem I64 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem o4 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply G0
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [G62]
  simp only [z9, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, s26, ⟨h1, h2⟩, s6⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at s6
   exact ⟨by omega, s6⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [f46]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, s26, h⟩
   have x7 : i - 64 * j < 64 := by
    by_contra hc
    rw [I64 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact z9 w
def L5 (a : y4) : y4 := a5 (Nat.xor a.1 f4) (Nat.xor a.2.1 N4) (Nat.xor a.2.2.1 N4) (Nat.xor a.2.2.2.1 u6)
def O1 (c : Bool) (a d : y4) : y4 :=
 cond c (a5 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (a5 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem k85 {a : y4} (h : Good a) : Good (L5 a) := by
 apply G0
 ·intro i
  simp only [k7, (h i).1, f1, N6]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [k7, (h i).2.1, f1, N6]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [k7, (h i).2.2.1, m3, N6]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem h90 (c : Bool) {a d : y4} (ha : Good a) (hd : Good d) : Good (O1 c a d) := by
 cases c
 ·apply G0
  ·intro i; simp only [z4, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [z4, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [z4, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply G0
  ·intro i; simp only [r3, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [r3, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [r3, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem j0 {e : y4} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem x4 {e : y4} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [z4, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem b77 {e : y4} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [z4, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List y4 → Nat → Nat → Nat × Nat
 | [], Z5, S6 => (Z5, S6)
 | e :: l, Z5, S6 => acc l (Nat.lor Z5 e.2.2.2.2) (Nat.lor S6 (Nat.land Z5 e.2.2.2.2))
theorem u92 (i : Nat) : ∀ (l : List y4) (Z5 S6 : Nat), S6.testBit i = true → (acc l Z5 S6).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => u92 i l _ _ (by rw [r3, h]; rfl)
theorem y2 (i : Nat) : ∀ (l : List y4) (Z5 S6 : Nat) (u : y4), Z5.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l Z5 S6).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, Z5, S6, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact u92 i l _ _ (by rw [r3, z4, h1, h2]; simp)
    · exact y2 i l _ _ u (by rw [r3, h1]; rfl) hu h2
theorem i4 (i : Nat) : ∀ (l : List y4) (Z5 S6 : Nat) (u v : y4), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l Z5 S6).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, Z5, S6, u, v, hu, hv, K5, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl K5
      · exact y2 i l _ _ v (by rw [r3, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact y2 i l _ _ u (by rw [r3, h2, Bool.or_true]) hu' h1
      · exact i4 i l _ _ u v hu' hv' K5 h1 h2
def nl : List y4 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def u7 : List y4 → Nat → Nat
 | [], a => a
 | e :: l, a => u7 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem M41 (i : Nat) : ∀ (l : List y4) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => M41 i l _ (by rw [r3, h]; rfl)
theorem O8 (i : Nat) : ∀ (l : List y4) (a : Nat) (u : y4), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact M41 i l _ (by rw [r3, h, Bool.or_true])
    · exact O8 i l _ u hu h
theorem g88 (i : Nat) : ∀ (l : List y4) (a : Nat), a.testBit i = true → (u7 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => g88 i l _ (by rw [r3, h]; rfl)
theorem M65 (i : Nat) : ∀ (l : List y4) (a : Nat) (u : y4), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (u7 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact g88 i l _ (by rw [r3, h, Bool.or_true])
    · exact M65 i l _ u hu h
theorem e11 (i : Nat) (l : List y4) (h : (nl l 0).testBit i = false) (u : y4) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [O8 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem Q14 (i : Nat) (l : List y4) (h : (u7 l 0).testBit i = false) (u : y4) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [M65 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem k6 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [z4] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def I34 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def M5 (sh a : Nat) : Bool := I34 sh (Nat.land sh a)
theorem N0 {sh a : Nat} (h : M5 sh a = true) : ∃ p K8, sh.testBit p = true ∧ sh.testBit K8 = true ∧
  a.testBit p = true ∧ a.testBit K8 = false := by
 simp only [M5, I34, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨K8, J3⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [z4] at hp J3
 refine ⟨p, K8, ?_⟩
 revert hp J3
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit K8 <;> cases a.testBit K8 <;> simp
def j9 (u S6 : Nat) : Nat := Nat.land (W6 (Nat.xor u (Nat.land u S6))) u6
def p9 (TD e : y4) (S6 : Nat) : Nat := j9 (Nat.land TD.2.2.2.2 e.2.2.2.2) S6
def u4 (sh a b : Nat) : Bool := M5 sh a || M5 sh b
def pr (p K8 : y4 × Nat) : Bool := u4 (Nat.land p.2 K8.2) p.1.2.2.2.1 K8.1.2.2.2.1
def z3 (TD : y4) (p : y4 × Nat) : Bool :=
 M5 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || M5 (Nat.land p.2 (Nat.xor TD.2.2.2.1 u6)) p.1.2.2.2.1
def U4 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: U4 l (Nat.shiftRight m 1)) (U4 l (Nat.shiftRight m 1))
theorem N1 {α : Type} : ∀ (l : List α) (m : Nat), (U4 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [U4]
    cases Nat.beq (Nat.land m 1) 1
    · exact (N1 l _).cons w
    · exact (N1 l _).cons_cons w
def n8 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && n8 f l
theorem D0 {α : Type} (f : α → α → Bool) : ∀ (L : List α), n8 f L = true → ∀ p ∈ L, ∀ K8 ∈ L, p ≠ K8 →
    f p K8 = true ∨ f K8 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, K8, J3, z8 => by
    simp only [n8, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 J3 with e2 | hp2
    · exact (z8 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 K8 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact D0 f l h2 p hp1 K8 hp2 z8
def w48 (TD : y4) (L : List y4) (b : Nat) (β : Bool) (C : List (y4 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + J6 β) && n8 pr C && (!β || C.all (z3 TD))
def y6 (TD : y4) (L : List y4) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 w48 TD L b β ((U4 L m).map (fun e => (e, p9 TD e (acc L 0 0).2)))
def B3 (TD : y4) (Z5 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 Z5) TD.2.2.2.2)
def T3 (L3 m93 : Nat) : Bool := !(Nat.beq (Nat.land L3 m93) L3)
def i9 (TD : y4) (L : List y4) (t : Nat) : Bool :=
 Nat.beq t 0 && T3 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def h91 (GE X : Nat) : Nat := Nat.land (W6 (Nat.land GE (H7 X))) u6
def l7 (LE Y : Nat) : Nat := Nat.land (r63 (Nat.land LE (q6 Y))) f4
def A5 (LE GE N7 NT E : Nat) : Nat := l7 LE (Nat.land (h91 GE (Nat.land E N7)) NT)
def S7 (LE GE N7 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => S7 LE GE N7 NT n (A5 LE GE N7 NT E)
def U35 (LE GE N7 NT t : Nat) : Bool := !(Nat.beq (S7 LE GE N7 NT (2 ^ t) f4) 0)
def I0 (TD : y4) (L : List y4) (t : Nat) : Bool :=
 U35 (Nat.xor N4 (nl L 0)) (Nat.xor N4 (u7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 u6) t
def n6 (L : List y4) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section B53
variable {T : Nat} {TD : y4} {L : List y4}
theorem k5 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem Q8 (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e) {e : y4} (he : e ∈ L) {p : Nat}
  (h : (p9 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, T9 M0 (P7 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold p9 j9 at h
 simp only [z4, m3, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, U1⟩ := (X7 _ _).1 h1
 simp only [k7, z4] at U1
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert U1
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨q9, Y8, G5⟩ := hu
 rw [j0 d4, e1, e2, b9] at q9
 have H4 := (j0 (hL e he) _).1 Y8
 rw [e1, e2] at H4
 refine ⟨⟨j, hj⟩, q9.2, H4.2, fun v hv y3 => ?_⟩
 obtain ⟨e', X6, rfl⟩ := k5 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra z8
 have s6 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [j0 (hL e' X6), e1, e2]; exact ⟨q9.1, z8⟩
 have M9 : e' ≠ e := fun C6 => y3 (by rw [C6])
 rw [i4 (p + j) L 0 0 e' e X6 he M9 s6 Y8] at G5
 exact Bool.noConfusion G5
theorem A3 (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : y4} (he : e ∈ L) (X6 : e' ∈ L)
    (z8 : e.1 ≠ e'.1) (h : pr (e, p9 TD e (acc L 0 0).2) (e', p9 TD e' (acc L 0 0).2) = true) :
    R1 M0 (P7 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : y4, Good f → M5 (Nat.land (p9 TD e (acc L 0 0).2) (p9 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, T9 M0 (P7 T) (L.map Prod.fst).toFinset e.1 x ∧
        T9 M0 (P7 T) (L.map Prod.fst).toFinset e'.1 x ∧
        T9 M0 (P7 T) (L.map Prod.fst).toFinset e.1 y ∧
        T9 M0 (P7 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, K8, h1, h2, s6, W7⟩ := N0 hv
    rw [z4, Bool.and_eq_true] at h1 h2
    obtain ⟨E4, K1, K2⟩ := Q8 b9 d4 hL he h1.1
    obtain ⟨-, -, T8⟩ := Q8 b9 d4 hL X6 h1.2
    obtain ⟨Z5, S6, Z2⟩ := Q8 b9 d4 hL he h2.1
    obtain ⟨-, -, w0⟩ := Q8 b9 d4 hL X6 h2.2
    have n4 : p / 64 < 64 := by omega
    have S2 : K8 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at s6
    rw [(hf K8).2.2.1] at W7
    simp only [E4, K1, Z5, S6, decide_true, Bool.true_and] at s6 W7
    refine ⟨⟨p / 64, n4⟩, ⟨K8 / 64, S2⟩, K2 n4, T8 n4, Z2 S2, w0 S2, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (K8 / 64)
    rw [s6, W7]; exact Bool.noConfusion
  unfold pr u4 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, o9, l8, hd⟩ := key e (hL e he) h
    exact ⟨z8, x, y, s1, s2, o9, l8, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, o9, l8, hd⟩ := key e' (hL e' X6) h
    exact ⟨z8, x, y, s1, s2, o9, l8, Or.inr hd⟩
theorem J18 (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e) {e : y4} (he : e ∈ L)
  (h : z3 TD (e, p9 TD e (acc L 0 0).2) = true) : Y2 M0 (P7 T) (L.map Prod.fst).toFinset e.1 := by
 unfold z3 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, K8, h1, h2, s6, W7⟩ := N0 h
  rw [z4, Bool.and_eq_true] at h1 h2
  obtain ⟨E4, K1, K2⟩ := Q8 b9 d4 hL he h1.1
  obtain ⟨Z5, S6, Z2⟩ := Q8 b9 d4 hL he h2.1
  have n4 : p / 64 < 64 := by omega
  have S2 : K8 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(d4 p).2.2.1] at t1
  rw [(d4 K8).2.2.1] at t2
  rw [(hL e he p).2.2.1] at s6
  rw [(hL e he K8).2.2.1] at W7
  simp only [E4, K1, Z5, S6, decide_true, Bool.true_and, b9] at s6 W7 t1 t2
  refine ⟨⟨p / 64, n4⟩, ⟨K8 / 64, S2⟩, K2 n4, Z2 S2, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (K8 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (K8 / 64)
   rw [s6, W7]; exact Bool.noConfusion
 ·obtain ⟨p, K8, h1, h2, s6, W7⟩ := N0 h
  rw [z4, Bool.and_eq_true] at h1 h2
  obtain ⟨E4, K1, K2⟩ := Q8 b9 d4 hL he h1.1
  obtain ⟨Z5, S6, Z2⟩ := Q8 b9 d4 hL he h2.1
  have n4 : p / 64 < 64 := by omega
  have S2 : K8 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [k7, (d4 p).2.2.1, m3] at t1
  rw [k7, (d4 K8).2.2.1, m3] at t2
  rw [(hL e he p).2.2.1] at s6
  rw [(hL e he K8).2.2.1] at W7
  simp only [E4, K1, Z5, S6, decide_true, Bool.true_and, b9, Bool.xor_true, Bool.not_eq_true'] at s6 W7 t1 t2
  refine ⟨⟨p / 64, n4⟩, ⟨K8 / 64, S2⟩, K2 n4, Z2 S2, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (K8 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (K8 / 64)
   rw [s6, W7]; exact Bool.noConfusion
theorem L7 (ok : Nat → Prop) (t : Nat) (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e)
  (S3 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : y6 TD L b β m = true) :
  ¬ B2 M0 ok T (L.map Prod.fst).toFinset b t := by
 intro U3
 have d1 := b4 M0 (P7 T) ok T (fun _ => rfl) U3
 unfold y6 w48 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨K4, l1⟩, P9⟩ := h
 have x1 := N1 L m
 have l9 : ((U4 L m).map Prod.fst).Nodup := S3.sublist (x1.map Prod.fst)
 have A7 : ∀ i ∈ ((U4 L m).map Prod.fst).toFinset, ∃ e ∈ U4 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have G1 : o6 M0 (P7 T) (L.map Prod.fst).toFinset ((U4 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := A7 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (x1.subset he))
  ·intro i hi j hj hij
   obtain ⟨S0, O6, rfl⟩ := A7 i hi
   obtain ⟨Y4, d8, rfl⟩ := A7 j hj
   have z8 : (S0, p9 TD S0 (acc L 0 0).2) ≠ (Y4, p9 TD Y4 (acc L 0 0).2) :=
    fun C6 => hij (by rw [(Prod.mk.inj C6).1])
   rcases D0 pr _ l1 _ (List.mem_map_of_mem (f := fun e => (e, p9 TD e (acc L 0 0).2)) O6)
    _ (List.mem_map_of_mem (f := fun e => (e, p9 TD e (acc L 0 0).2)) d8) z8 with h1 | h1
   ·exact A3 b9 d4 hL (x1.subset O6) (x1.subset d8) hij h1
   ·exact g22 M0 (P7 T) (A3 b9 d4 hL (x1.subset d8) (x1.subset O6) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨S0, O6, rfl⟩ := A7 i hi
   rw [hb] at P9
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at P9
   exact J18 b9 d4 hL (x1.subset O6)
    (P9 _ (List.mem_map_of_mem (f := fun e => (e, p9 TD e (acc L 0 0).2)) O6))
 have h1 := d1.2 _ β G1
 rw [List.toFinset_card_of_nodup S3, List.toFinset_card_of_nodup l9, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((U4 L m).map (fun e => (e, p9 TD e (acc L 0 0).2))).length + J6 β := by
  rw [← Nat.blt_eq]; exact K4
 rw [List.length_map] at h2
 omega
theorem E3 (ok : Nat → Prop) (b t : Nat) (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : i9 TD L t = true) : ¬ B2 M0 ok T (L.map Prod.fst).toFinset b t := by
 intro U3
 unfold i9 T3 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨A2, h⟩ := h
 have N71 : t = 0 := Nat.eq_of_beq_eq_true A2
 subst N71
 have hm := D71 M0 (P7 T) ok T (fun _ => rfl) U3
 obtain ⟨i, h1, h2⟩ := k6 h
 obtain ⟨q7, m5, B59⟩ := (x4 d4 i).1 h1
 rw [b9] at m5 B59
 obtain ⟨w, hw, g3, l87⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ m5 B59
 obtain ⟨e, he, rfl⟩ := k5 hw
 have s6 := (x4 (hL e he) i).2 ⟨q7, g3, l87⟩
 rw [O8 i L 0 e he s6] at h2
 exact Bool.noConfusion h2
theorem d85 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (i6 : x < 64) (s8 : y < 64) (h : (Nat.xor N4 (nl L 0)).testBit i = true) :
  Le M0 (L.map Prod.fst).toFinset ⟨x, i6⟩ ⟨y, s8⟩ := by
 subst hx hy
 rw [k7, f1] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := k5 hw
 have C6 := e11 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(x4 (hL e he) i).2 ⟨hi, h1, e2⟩] at C6; exact absurd C6 Bool.noConfusion
 ·rfl
theorem O75 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (i6 : x < 64) (s8 : y < 64) (h : (Nat.xor N4 (u7 L 0)).testBit i = true) :
  Le M0 (L.map Prod.fst).toFinset ⟨y, s8⟩ ⟨x, i6⟩ := by
 subst hx hy
 rw [k7, f1] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := k5 hw
 have C6 := Q14 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(b77 (hL e he) i).2 ⟨hi, h1, e2⟩] at C6; exact absurd C6 Bool.noConfusion
 ·rfl
def Inv (L : List y4) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (U3 : r < 64), E.testBit r = true → R2 M0 (P7 T) (L.map Prod.fst).toFinset j ⟨r, U3⟩
theorem z68 (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (t58 : Inv L T E j) :
  Inv L T (A5 (Nat.xor N4 (nl L 0)) (Nat.xor N4 (u7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 u6) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r U3 h => ?_⟩
 ·unfold A5 l7
  rw [z4, N6]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold A5 l7 at h
 rw [z4, Bool.and_eq_true] at h
 obtain ⟨y8, Y6, f71⟩ := (t19 _ _).1 h.1
 rw [z4, Bool.and_eq_true] at f71
 obtain ⟨s97, K79⟩ := f71
 have w14 : r + 64 * y8 < 4096 := by omega
 have A31 := d85 hL w14 (show (r + 64 * y8) / 64 = y8 by omega) (show (r + 64 * y8) % 64 = r by omega) Y6 U3 s97
 obtain ⟨m4, n62, X49, F64⟩ := (G62 _ _).1 K79
 rw [z4, Bool.and_eq_true] at F64
 obtain ⟨z1, j35⟩ := F64
 rw [k7, (d4 _).2.2.1, m3] at j35
 have k54 : decide (r + 64 * y8 - m4 < 4096) = true ∧ decide ((r + 64 * y8 - m4) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * y8 - m4) / 64) = false := by
  revert j35
  cases decide (r + 64 * y8 - m4 < 4096) <;> cases decide ((r + 64 * y8 - m4) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * y8 - m4) / 64) <;> simp
 obtain ⟨X99, W87, F1⟩ := k54
 have L28 := of_decide_eq_true X99
 have Q90 := of_decide_eq_true W87
 have S0 : r + 64 * y8 - m4 = 64 * y8 := by omega
 rw [S0] at z1 F1
 rw [show 64 * y8 / 64 = y8 by omega, b9] at F1
 unfold h91 at z1
 rw [z4, Bool.and_eq_true] at z1
 obtain ⟨T40, -⟩ := z1
 obtain ⟨p, hp, hP⟩ := (X7 _ _).1 T40
 rw [z4, Bool.and_eq_true] at hP
 obtain ⟨q94, U1⟩ := hP
 have i64 : 64 * y8 + p < 4096 := by omega
 have W43 := O75 hL i64 (show (64 * y8 + p) / 64 = y8 by omega) (show (64 * y8 + p) % 64 = p by omega) Y6 hp q94
 obtain ⟨k, hk, p90, w11⟩ := (f46 _ _).1 U1
 rw [z4, Bool.and_eq_true] at w11
 obtain ⟨m8, z0⟩ := w11
 have K4 : 64 * y8 + p - 64 * k < 64 := by
  by_contra hc
  rw [t58.1 _ (by omega)] at m8
  exact Bool.noConfusion m8
 rw [show 64 * y8 + p - 64 * k = p by omega] at m8 z0
 rw [b9] at z0
 exact ⟨⟨p, hp⟩, ⟨y8, Y6⟩, t58.2 p hp m8, z0, W43, F1, A31⟩
theorem j42 (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (S7 (Nat.xor N4 (nl L 0)) (Nat.xor N4 (u7 L 0)) TD.1 (Nat.xor TD.2.2.2.1 u6) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := j42 b9 d4 hL n (z68 b9 d4 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem D81 (ok : Nat → Prop) (b t : Nat) (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : I0 TD L t = true) : ¬ B2 M0 ok T (L.map Prod.fst).toFinset b t := by
 intro b0
 have hI : Inv L T f4 0 := ⟨fun i hi => by rw [N6]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have a8 := j42 b9 d4 hL (2 ^ t) hI
 rw [Nat.zero_add] at a8
 unfold I0 U35 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, E9⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have U3 : r < 64 := by
  by_contra hc
  rw [a8.1 r (by omega)] at E9
  exact Bool.noConfusion E9
 exact a86 M0 (P7 T) ok T (fun _ => rfl) b0 ⟨r, U3⟩ (a8.2 r U3 E9)
theorem E1 (ok : Nat → Prop) (b t : Nat) (S3 : (L.map Prod.fst).Nodup)
    (h : n6 L b = true) : ¬ B2 M0 ok T (L.map Prod.fst).toFinset b t := by
  intro U3
  have d1 := b4 M0 (P7 T) ok T (fun _ => rfl) U3
  have G1 : o6 M0 (P7 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := d1.2 ∅ true G1
  rw [List.toFinset_card_of_nodup S3, List.length_map, Finset.card_empty] at h1
  unfold n6 at h
  rw [Nat.blt_eq] at h
  simp only [J6] at h1
  omega
end B53
end g5
namespace L9
def B4 : Nat := 2 ^ 64 - 1
theorem h8 (p : Nat) : B4.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem v9 : B4 < 2 ^ 64 := by unfold B4; omega
theorem H65 (a : Nat) (ha : a < 2 ^ 64) : B4 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow v9 ha
theorem P4 (y : Nat) (hy : y < 2 ^ 64) : y &&& B4 = y := by
 unfold B4; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem H92 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, H92 l n]
theorem i74 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := i74 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def d2 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def I7 : List Nat := (List.range 6).map d2
theorem V56 : ∀ i < 6, d2 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem f96 (i : Nat) (hi : i < 6) : d2 i < 2 ^ 64 := by
 rw [V56 i hi]
 have := i74 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem K34 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (d2 i).testBit p = p.testBit i := by
 rw [V56 i hi, H92, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem G9 : ∀ v ∈ I7, v < 2 ^ 64 := by
 intro v hv
 simp only [I7, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact f96 i hi
open PEqualNP.CircuitLowerBounds in
def D7 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) B4
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => B4 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def s5 (w : List Nat) (g : Gate) : List Nat := w ++ [D7 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def Q0 (R9 : List Gate) : List Nat := R9.foldl s5 I7
open PEqualNP.CircuitLowerBounds in
def X4 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def N9 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem V32 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem b12 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) B4).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [h8, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, b12 p hp xs]; simp
theorem a70 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, a70 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem q19 (op : GateOp) (v7 : X4 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (D7 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases v7 with rfl | rfl | rfl
 ·exact b12 p hp xs
 ·exact a70 p xs
 ·show (B4 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, h8, decide_eq_true hp]
  cases xs <;> simp
theorem k17 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) B4 < 2 ^ 64
 | [] => v9
 | x :: xs => Nat.and_lt_two_pow x (k17 xs)
theorem E30 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (E30 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem A9 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : D7 op xs < 2 ^ 64 := by
  cases op with
  | and => exact k17 xs
  | or => exact E30 xs h
  | not =>
    apply H65
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem z5 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem r9 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem q5 (p : Nat) (hp : p < 64) : ∀ (R9 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ R9, X4 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (R9.foldl s5 w).map (fun v => v.testBit p) =
      R9.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ R9.foldl s5 w, v < 2 ^ 64
  | [], w, w', _, h, x7 => ⟨h, x7⟩
  | g :: R9, w, w', v7, h, x7 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply q5 p hp R9
      · exact fun g' hg' => v7 g' (by simp [hg'])
      · rw [s5, List.map_append, h, List.map_cons, List.map_nil,
          q19 g.op (v7 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, z5, h]
      · intro v hv
        rw [s5, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact x7 v hv
        · apply A9
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact r9 w x7 i
theorem s81 (p : Nat) (hp : p < 64) : I7.map (fun v => v.testBit p) = N9 p := by
 simp only [I7, List.map_map, N9]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ d2) i = p.testBit i := by
  intro i hi; exact K34 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem Z6 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem K25 (T s : Nat) (b9 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (R9 : List Gate) (o : Nat), (∀ g ∈ R9, X4 g.op ∧ g.inputs.length ≤ 2) ∧ R9.length ≤ s ∧
      (Q0 R9).getD o 0 = T ∧ ∀ v ∈ Q0 R9, v < 2 ^ 64 := by
  obtain ⟨C, C4, B6, y7⟩ := h
  have v7 : ∀ g ∈ C.gates, X4 g.op := by
    intro g hg
    have := (C4 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have K4 := (q5 0 (by decide) C.gates I7 _ v7 rfl G9).2
  refine ⟨C.gates, C.output, fun g hg => ⟨v7 g hg, (C4 g hg).2⟩, B6, ?_, K4⟩
  apply Z6 _ _ (r9 _ K4 _) b9
  intro p hp
  have hw := (q5 p hp C.gates I7 (N9 p) v7 (s81 p hp) G9).1
  have he : C.eval (N9 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    y7 (fun i : Fin 6 => p.testBit i)
  rw [V32 p hp] at he
  rw [← he, z5]
  show _ = (C.wires (N9 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev N8 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def k2 (g : N8) : Nat := D7 g.1 g.2
def J5 (L : List N8) : List Nat := L.map k2
def j1 : List Nat → List N8 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = B4) ∧ j1 (A ++ [k2 g]) L
open PEqualNP.CircuitLowerBounds in
def y5 : List Nat → List Gate → List N8
 | _, [] => []
 | w, g :: R9 => (g.op, g.inputs.map fun i => w.getD i 0) :: y5 (s5 w g) R9
open PEqualNP.CircuitLowerBounds in
theorem l6 : ∀ (R9 : List Gate) (w : List Nat),
    j1 w (y5 w R9) ∧ w ++ J5 (y5 w R9) = R9.foldl s5 w ∧ (y5 w R9).length = R9.length ∧
    ∀ g ∈ y5 w R9, ∃ x8 ∈ R9, g.1 = x8.op ∧ g.2.length = x8.inputs.length
  | [], w => ⟨trivial, by simp [J5, y5], rfl, by simp [y5]⟩
  | g :: R9, w => by
      obtain ⟨h1, h2, s6, W7⟩ := l6 R9 (s5 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [y5, s6], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, y5, J5, List.map_cons, s5]
        simp [J5, k2]
      · intro g' hg'
        simp only [y5, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨x8, J8, e1, e2⟩ := W7 g' hg'
          exact ⟨x8, by simp [J8], e1, e2⟩
theorem H20 (T : Nat) (l4 : T ≠ 0)
    (R9 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ R9, X4 g.op ∧ g.inputs.length ≤ 2) (F4 : (Q0 R9).getD o 0 = T) :
    ∃ L : List N8, j1 I7 L ∧ L.length = R9.length ∧ (∀ g ∈ L, X4 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ I7 ++ J5 L := by
  obtain ⟨h1, h2, s6, W7⟩ := l6 R9 I7
  refine ⟨y5 I7 R9, h1, s6, ?_, ?_⟩
  · intro g hg'
    obtain ⟨x8, J8, e1, e2⟩ := W7 g hg'
    rw [e1, e2]; exact hg x8 J8
  · rw [h2]
    rw [Q0, List.getD_eq_getElem?_getD] at F4
    cases h : (R9.foldl s5 I7)[o]? with
    | none => rw [h] at F4; exact absurd F4.symm l4
    | some v => rw [h] at F4; subst F4; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def f2 : List Nat → List N8 → Prop
  | _, [] => True
  | A, g :: L => k2 g ∉ A ∧ (k2 g ≠ 0 ∧ k2 g ≠ B4) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ B4 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, k2 g ∈ g'.2) ∧ f2 (A ++ [k2 g]) L
def Q3 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = B4
open PEqualNP.CircuitLowerBounds in
def w3 : N8 → N8
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def Y5 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == B4
def g4 (T u : Nat) (R : List N8) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def F0 (T : Nat) : List Nat → List N8 → List N8
  | _, [] => []
  | C, g :: L =>
    if Y5 C (k2 g) then F0 T C L
    else if g4 T (k2 g) (F0 T (C ++ [k2 g]) L) then w3 g :: F0 T (C ++ [k2 g]) L
    else F0 T (C ++ [k2 g]) L
theorem t9 (T : Nat) (C : List Nat) (g : N8) (L : List N8) : F0 T C (g :: L) =
  if Y5 C (k2 g) then F0 T C L
  else if g4 T (k2 g) (F0 T (C ++ [k2 g]) L) then w3 g :: F0 T (C ++ [k2 g]) L
  else F0 T (C ++ [k2 g]) L := rfl
theorem Z4 (C : List Nat) (u : Nat) : Y5 C u = true ↔ Q3 C u := by
 simp [Y5, Q3, or_assoc]
theorem m2 (T u : Nat) (R : List N8) : g4 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [g4, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem Q1 (g : N8) : k2 (w3 g) = k2 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem H9 (T : Nat) : ∀ (L : List N8) (C : List Nat), (F0 T C L).length ≤ L.length
  | [], _ => by simp [F0]
  | g :: L, C => by
      rw [t9]
      have h1 := H9 T L C
      have h2 := H9 T L (C ++ [k2 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem g8 (T : Nat) : ∀ (L : List N8) (C : List Nat), F0 T C L ≠ [] →
    (J5 (F0 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [t9] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact g8 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [m2] at hk
          cases b0 : F0 T (C ++ [k2 g]) L with
          | nil =>
            rw [b0] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [J5, Q1, hu]
            · simp at hg'
          | cons Q62 R =>
            have := g8 T L (C ++ [k2 g]) (by rw [b0]; simp)
            rw [b0] at this
            simpa [J5, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact g8 T L _ h
theorem f67 {C : List Nat} {x : Nat} (u : Nat) (h : Q3 C x) : Q3 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem F5 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : Q3 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact v9
theorem R7 (T : Nat) (D4 : T ≠ 0) (M4 : T ≠ B4) : ∀ (L : List N8) (C D : List Nat), j1 D L →
    (∀ x ∈ D, Q3 C x) → T ∈ D ++ J5 L → F0 T C L = [] → T ∈ C
  | [], C, D, _, hD, b9, _ => by
      simp [J5] at b9
      rcases hD T b9 with h | h | h
      · exact h
      · exact absurd h D4
      · exact absurd h M4
  | g :: L, C, D, ⟨_, hw⟩, hD, b9, h => by
      have a14 : T ∈ (D ++ [k2 g]) ++ J5 L := by simpa [J5] using b9
      rw [t9] at h
      split at h
      · rename_i hd
        rw [Z4] at hd
        apply R7 T D4 M4 L C _ hw _ a14 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := R7 T D4 M4 L (C ++ [k2 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact f67 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) a14 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((m2 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem q8 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem J61 (y : Nat) (hy : y < 2 ^ 64) : B4 &&& y = y := by
 rw [Nat.and_comm]; exact P4 y hy
theorem o75 (y : Nat) (hy : y < 2 ^ 64) : B4 ||| y = B4 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, h8]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, q8 y hy p h]
theorem F31 (y : Nat) (hy : y < 2 ^ 64) : (B4 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, h8, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, q8 y hy p h]
theorem P98 (y : Nat) (hy : y < 2 ^ 64) : (B4 ^^^ y) ||| y = B4 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, h8]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, q8 y hy p h]
theorem J96 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : Q3 C x) (hy : Q3 C y)
  (hu : ¬ Q3 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ B4 ^^^ y := by
 have Y1 := F5 hC hx
 have b5 := F5 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [J61 y b5]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [P4 x Y1]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (F31 y b5)))
theorem e38 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : Q3 C x) (hy : Q3 C y)
  (hu : ¬ Q3 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ B4 ^^^ y := by
 have Y1 := F5 hC hx
 have b5 := F5 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (o75 y b5))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact o75 x Y1))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (P98 y b5)))
theorem B19 {C : List Nat} (x : Nat) (hx : Q3 C x) (hu : ¬ Q3 C (B4 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero B4))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self B4))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : N8) (v7 : X4 g.1) (x7 : g.2.length ≤ 2)
    (U5 : ∀ x ∈ g.2, Q3 C x) (hu : ¬ Q3 C (k2 g)) :
    (∃ x y, ((w3 g).1 = GateOp.and ∨ (w3 g).1 = GateOp.or) ∧ (w3 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ B4 ^^^ y) ∨ (∃ x, (w3 g).1 = GateOp.not ∧ (w3 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at v7 x7 U5
  rcases v7 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show Q3 C (x &&& B4)
      rw [P4 x (F5 hC (U5 x (by simp)))]; exact U5 x (by simp)
    · left
      have e : k2 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& B4) = x &&& y
        rw [P4 y (F5 hC (U5 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, J96 hC x y (U5 x (by simp)) (U5 y (by simp)) hu⟩
    · simp at x7
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show Q3 C (x ||| 0)
      rw [Nat.or_zero]; exact U5 x (by simp)
    · left
      have e : k2 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, e38 hC x y (U5 x (by simp)) (U5 y (by simp)) hu⟩
    · simp at x7
  · right
    refine ⟨l.headD 0, rfl, rfl, B19 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact U5 x (by simp)
theorem p7 (T : Nat) : ∀ (L : List N8) (C D B : List Nat), j1 D L → (∀ x ∈ D, Q3 C x) →
    (∀ g ∈ L, X4 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ F0 T C L, x ∈ g.2) → x ∈ B) → f2 B (F0 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨g3, hw⟩, hD, hg, hC, W5, d1 => by
      have U5 : ∀ x ∈ g.2, Q3 C x := by
        intro x hx
        rcases g3 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have M1 : ∀ g' ∈ L, X4 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [t9] at d1 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at d1
        rw [Z4] at hd
        apply p7 T L C _ B hw _ M1 hC W5 d1
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at d1
        have U0 : ¬ Q3 C (k2 g) := fun h => hd ((Z4 _ _).mpr h)
        have M47 : ∀ x ∈ D ++ [k2 g], Q3 (C ++ [k2 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact f67 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have Z8 : ∀ v ∈ C ++ [k2 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact A9 _ _ (fun x hx => F5 hC (U5 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at d1
          rw [m2] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [Q1]; exact fun h => U0 (Or.inl (W5 _ h))
          · rw [Q1]; exact ⟨fun h => U0 (Or.inr (Or.inl h)), fun h => U0 (Or.inr (Or.inr h))⟩
          · have E0 : ∀ x ∈ (w3 g).2, x ∈ C → x ∈ B := fun x hx E50 =>
              d1 x E50 ⟨w3 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 U5 U0 with
              ⟨x, y, v7, h2, hx, hy, R0, hc⟩ | ⟨x, v7, h2, hx⟩
            · exact Or.inl ⟨x, y, v7, h2, E0 x (by simp [h2]) hx, E0 y (by simp [h2]) hy, R0, hc⟩
            · exact Or.inr ⟨x, v7, h2, E0 x (by simp [h2]) hx⟩
          · rw [Q1]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [Q1]
            apply p7 T L (C ++ [k2 g]) _ (B ++ [k2 g]) hw M47 M1 Z8
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (W5 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx U3
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', u12⟩ := U3
                exact List.mem_append_left _ (d1 x hx ⟨g', List.mem_cons_of_mem _ hg', u12⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at d1
          apply p7 T L (C ++ [k2 g]) _ B hw M47 M1 Z8
          · intro x hx; exact List.mem_append_left _ (W5 x hx)
          · intro x hx U3
            rcases List.mem_append.mp hx with hx | hx
            · exact d1 x hx U3
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((m2 _ _ _).mpr (Or.inr U3)) hk
theorem normalize (T : Nat) (l4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List N8) (V0 : j1 I7 L)
    (hg : ∀ g ∈ L, X4 g.1 ∧ g.2.length ≤ 2) (b9 : T ∈ I7 ++ J5 L) :
    ∃ b7 : List N8, f2 I7 b7 ∧ b7.length ≤ L.length ∧
      ((b7 = [] ∧ T ∈ I7) ∨ (J5 b7).getLast? = some T) := by
  have W2 : ∀ x ∈ I7, Q3 I7 x := fun x hx => Or.inl hx
  refine ⟨F0 T I7 L, p7 T L I7 I7 I7 V0 W2 hg G9 (fun x hx => hx) (fun x hx _ => hx),
    H9 T L I7, ?_⟩
  by_cases he : F0 T I7 L = []
  · exact Or.inl ⟨he, R7 T l4.1 l4.2 L I7 I7 V0 W2 b9 he⟩
  · exact Or.inr (g8 T L I7 he)
end L9
namespace L9
open y1
def D5 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ f4
abbrev r5 (T : Nat) (S : List Nat) (b t : Nat) : Prop := B2 M0 D5 T S.toFinset b t
section s11
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (s0 : W)
theorem E5 (b t : Nat) : B2 ev ok s0 {s0} b t := fun _ V3 => V3.1 b t
theorem m0 {S S' : Finset W} {b t : Nat} (hs : a7 ev ok S S') (h : B2 ev ok s0 S' b t) :
  B2 ev ok s0 S b (t + 1) := fun Q V3 => V3.2.1 S S' b t hs (h Q V3)
theorem U2 {S S' : Finset W} {b t : Nat} (hs : G3 ev ok S S') (h : B2 ev ok s0 S' b t) :
  B2 ev ok s0 S (b + 1) t := fun Q V3 => V3.2.2 S S' b t hs (h Q V3)
theorem U86 {S : Finset W} {b t : Nat} (h : B2 ev ok s0 S b t) :
  ∀ b', b ≤ b' → B2 ev ok s0 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → B2 ev ok s0 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact E5 ev ok s0 b' t
 ·intro S S' b t hs V3 b' hb
  exact m0 ev ok s0 hs (V3 b' hb)
 ·intro S S' b t hs V3 b' hb
  obtain ⟨G4, rfl⟩ : ∃ G4, b' = G4 + 1 := ⟨b' - 1, by omega⟩
  exact U2 ev ok s0 hs (V3 G4 (by omega))
theorem U10 {S : Finset W} {b t : Nat} (h : B2 ev ok s0 S b t) :
    S = {s0} ∨ (∃ t' S', t = t' + 1 ∧ a7 ev ok S S' ∧ B2 ev ok s0 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ G3 ev ok S S' ∧ B2 ev ok s0 S' b' t) := by
  refine (h (fun S b t => (S = {s0} ∨ (∃ t' S', t = t' + 1 ∧ a7 ev ok S S' ∧ B2 ev ok s0 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ G3 ev ok S S' ∧ B2 ev ok s0 S' b' t)) ∧ B2 ev ok s0 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, E5 ev ok s0 b t⟩
  · intro S S' b t hs V3
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, V3.2⟩), m0 ev ok s0 hs V3.2⟩
  · intro S S' b t hs V3
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, V3.2⟩), U2 ev ok s0 hs V3.2⟩
end s11
def i1 (T : Nat) (L : List N8) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def P2 (g : N8) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def M6 : List N8 → Nat
 | [] => 0
 | g :: L => cond (P2 g) 1 0 + M6 L
def B9 : List N8 → Nat
 | [] => 0
 | g :: L => cond (P2 g) 0 1 + B9 L
theorem Q5 : ∀ L : List N8, B9 L + M6 L = L.length
  | [] => rfl
  | g :: L => by
      have := Q5 L
      simp only [B9, M6, List.length_cons]
      cases P2 g <;> simp only [cond] <;> omega
theorem K3 (T : Nat) (g : N8) (L : List N8) (v : Nat) :
  i1 T (g :: L) v = (decide (v ∈ g.2) || i1 T L v) := by
 simp only [i1, List.any_cons, Bool.or_assoc]
theorem O30 : f4 = B4 := by rw [r8]; rfl
theorem j19 (T : Nat) (L : List N8) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : i1 T L u = true) :
    ((A ++ [u]).filter (i1 T L)).toFinset =
      insert u (b1 (i1 T L y) y (b1 (i1 T L x) x (A.filter (i1 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, A6, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [K3]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, s6⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases T25 : v = y
        · subst T25; exact s6 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, T25]
          rw [e, Bool.false_or] at h1
          exact h1
theorem z38 (T : Nat) (L : List N8) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : i1 T L u = true) :
    ((A ++ [u]).filter (i1 T L)).toFinset =
      insert u (b1 (i1 T L x) x (A.filter (i1 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, A6, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [K3]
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
theorem O5 (T : Nat) (L : List N8) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (Y1 : x ∈ l) : x ∈ (A.filter (i1 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, K3]
 exact ⟨hx, by simp [Y1]⟩
theorem last_cons (T : Nat) (g : N8) (L : List N8) (h : (J5 (g :: L)).getLast? = some T) :
  (L = [] ∧ k2 g = T) ∨ (J5 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [J5] using h
 | cons g' L => right; simpa [J5, List.getLast?_cons_cons] using h
theorem t4 (T : Nat) : ∀ (L : List N8) (A : List Nat), f2 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (J5 L).getLast? = some T) →
    B2 M0 D5 T (A.filter (i1 T L)).toFinset (B9 L) (M6 L)
  | [], A, _, _, x7 => by
      have b9 : T ∈ A := by
        rcases x7 with ⟨_, h⟩ | h
        · exact h
        · simp [J5] at h
      have e : (A.filter (i1 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, i1, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨b9, rfl⟩
      rw [e]
      exact E5 M0 D5 T _ _
  | g :: L, A, ⟨G69, ⟨C6, hm⟩, H15, u18, u67⟩, W2, x7 => by
      have C40 : (L = [] ∧ k2 g = T) ∨ (J5 L).getLast? = some T := by
        rcases x7 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : i1 T L (k2 g) = true := by
        rcases u18 with h | ⟨g', hg', hv⟩
        · rcases C40 with ⟨_, e⟩ | h'
          · simp [i1, e]
          · subst h; simp [J5] at h'
        · simp only [i1, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [k2 g]) ∨ (J5 L).getLast? = some T := by
        rcases C40 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have Z0 : ∀ (K4 : k2 (o, l) < 2 ^ 64), D5 (k2 (o, l)) := fun K4 =>
        ⟨K4, C6, by rw [O30]; exact hm⟩
      rcases H15 with ⟨x, y, l3, C17, hx, hy, R0, _⟩ | ⟨x, l3, i57, hx⟩
      · simp only at l3 C17
        subst C17
        have K4 : k2 (o, [x, y]) < 2 ^ 64 := A9 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact W2 _ hx
          · exact W2 _ hy)
        have I6 : ∀ v ∈ A ++ [k2 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact W2 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact K4
        have P8 := t4 T L (A ++ [k2 (o, [x, y])]) u67 I6 hlast
        rw [j19 T L A x y _ o hu] at P8
        have r4 : B9 ((o, [x, y]) :: L) = B9 L + 1 := by
          rcases l3 with rfl | rfl <;> simp only [B9, P2, cond] <;> omega
        have S8 : M6 ((o, [x, y]) :: L) = M6 L := by
          rcases l3 with rfl | rfl <;> simp only [M6, P2, cond] <;> omega
        rw [r4, S8]
        have O9 : k2 (o, [x, y]) ∉ (A.filter (i1 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => G69 h.1
        rcases l3 with rfl | rfl
        · refine U2 M0 D5 T ⟨x, y, _, false, _, _, O5 T L A _ _ x hx (by simp),
            O5 T L A _ _ y hy (by simp), R0, O9, Z0 K4, ?_, rfl⟩ P8
          intro i
          show (x &&& (y &&& B4)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, h8, decide_eq_true i.isLt, Bool.and_true]
        · refine U2 M0 D5 T ⟨x, y, _, true, _, _, O5 T L A _ _ x hx (by simp),
            O5 T L A _ _ y hy (by simp), R0, O9, Z0 K4, ?_, rfl⟩ P8
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at l3 i57
        subst i57
        subst l3
        have K4 : k2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := H65 x (W2 x hx)
        have I6 : ∀ v ∈ A ++ [k2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact W2 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact K4
        have P8 := t4 T L _ u67 I6 hlast
        rw [z38 T L A x _ _ hu] at P8
        have r4 : B9 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = B9 L := by
          simp only [B9, P2, cond]; omega
        have S8 : M6 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = M6 L + 1 := by
          simp only [M6, P2, cond]; omega
        rw [r4, S8]
        have O9 : k2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (i1 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => G69 h.1
        refine m0 M0 D5 T ⟨x, _, _, O5 T L A _ _ x hx (by simp), O9, Z0 K4, ?_, rfl⟩ P8
        intro i
        show (B4 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, h8, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end L9
namespace L9
open y1
def P6 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == f4
def z2 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def j6 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def T0 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (P6 S (a ^^^ f4)) [] [z2 false a S ++ [a ^^^ f4], S ++ [a ^^^ f4]]
def j4 (S : List Nat) : List (List Nat) := S.flatMap (T0 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def N2 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun I4 => [false, true].map (fun k4 => z2 I4 d (z2 k4 a S) ++ [g]))
def K6 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (P6 S (j6 c a d)) [] (N2 S a d (j6 c a d))
def d6 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => K6 S p.1 p.2 false ++ K6 S p.1 p.2 true)
def W9 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (j4 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (d6 S).map (fun c => (c, b', t)))
theorem c55 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := Z6 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem K76 : f4 < 2 ^ 64 := by rw [O30]; exact v9
theorem o16 {S : List Nat} {g : Nat} (hg : g ∉ S) (C6 : g ≠ 0) (hm : g ≠ f4) : P6 S g = false := by
 cases hb : P6 S g
 ·rfl
 ·exfalso
  simp only [P6, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact C6 h
  ·exact hm h
theorem n5 (k : Bool) (w : Nat) (S : List Nat) : (z2 k w S).toFinset = b1 k w S.toFinset := by
 cases k
 ·ext v
  simp only [z2, b1, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem R5 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem S13 (k4 I4 : Bool) (a d : Nat) (X : Finset Nat) : b1 k4 a (b1 I4 d X) = b1 I4 d (b1 k4 a X) := by
 ext v
 simp only [A6]
 constructor <;> rintro ⟨⟨h1, h2⟩, s6⟩ <;> exact ⟨⟨h1, s6⟩, h2⟩
theorem l93 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, f6 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl f6
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases l93 l a d ha' hd' f6 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem j47 (c : Bool) (a d i : Nat) : (j6 c a d).testBit i = X8 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [j6, X8, cond, Nat.testBit_and]
 ·simp only [j6, X8, cond, Nat.testBit_or]
theorem r60 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : j6 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem R37 (c : Bool) (a d : Nat) : j6 c a d = j6 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem W93 (S : List Nat) (a d g : Nat) (k4 I4 : Bool) : z2 I4 d (z2 k4 a S) ++ [g] ∈ N2 S a d g := by
 cases k4 <;> cases I4 <;> simp [N2]
theorem r35 {S : List Nat} (t7 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : a7 M0 D5 S.toFinset S') : ∃ c ∈ j4 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, k3, Z0, y7, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have b27 := t7 a ha'
 have y87 : z = a ^^^ f4 := by
  apply c55 Z0.1 (Nat.xor_lt_two_pow b27 K76)
  intro i
  have := y7 i
  simp only [M0] at this
  rw [this, Nat.testBit_xor, N6, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst y87
 have hb := o16 (S := S) (fun h => k3 (List.mem_toFinset.2 h)) Z0.2.1 Z0.2.2
 refine ⟨z2 k a S ++ [a ^^^ f4], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold T0
  rw [hb]
  cases k <;> simp [z2]
 ·rw [R5, n5]
theorem E92 {S : List Nat} (t7 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : G3 M0 D5 S.toFinset S') : ∃ c ∈ d6 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, k4, I4, ha, hd, f6, hg, Z0, y7, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have e90 : g = j6 c a d := by
  apply c55 Z0.1 (r60 c (t7 a ha') (t7 d hd'))
  intro i
  have := y7 i
  simp only [M0] at this
  rw [this, j47]
 subst e90
 have hb := o16 (S := S) (fun h => hg (List.mem_toFinset.2 h)) Z0.2.1 Z0.2.2
 have hc : ∀ (x y : Nat), j6 c x y = j6 c a d → P6 S (j6 c x y) = false →
   ∀ k4 I4, z2 I4 y (z2 k4 x S) ++ [j6 c a d] ∈ K6 S x y false ++ K6 S x y true := by
  intro x y e t97 k4 I4
  cases c
  ·apply List.mem_append_left
   unfold K6
   rw [t97, ← e]
   exact W93 S x y _ k4 I4
  ·apply List.mem_append_right
   unfold K6
   rw [t97, ← e]
   exact W93 S x y _ k4 I4
 rcases l93 S a d ha' hd' f6 with hp | hp
 ·refine ⟨z2 I4 d (z2 k4 a S) ++ [j6 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb k4 I4⟩, ?_⟩
  rw [R5, n5, n5]
 ·have e := R37 c d a
  refine ⟨z2 k4 a (z2 I4 d S) ++ [j6 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) I4 k4⟩, ?_⟩
  rw [R5, n5, n5, S13]
def d0 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: d0 x l)
def f7 : List Nat → List Nat
 | [] => []
 | x :: l => d0 x (f7 l)
theorem s79 (x v : Nat) : ∀ l : List Nat, v ∈ d0 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [d0]
  | y :: l => by
      unfold d0
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, s79 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem A87 (v : Nat) : ∀ l : List Nat, v ∈ f7 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [f7, s79, A87 v l, List.mem_cons]
theorem c54 (l : List Nat) : (f7 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, A87]
abbrev D6 := List Nat × Nat × Nat
def nth : List D6 → Nat → Option D6
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List D6) (n : Nat) (e : D6), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def G8 (D : List D6) (i : Nat) (k : D6) : Bool :=
 match nth D i with
 | some e => decide (e = (f7 k.1, k.2.1, k.2.2))
 | none => false
def h9 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => h9 l ++ (h9 l).map (fun s => a :: s)
theorem A8 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ h9 l
  | [] => by simp [h9]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (A8 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, A8 p l, rfl⟩)
def W1 (B : Nat) : List D6 := (h9 I7).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end L9
namespace r6
open y1 g5 L9
def F2 (k : Bool) (w : Nat) (L : List y4) : List y4 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem G7 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem x2 (k : Bool) (w : Nat) (L : List y4) : (F2 k w L).map Prod.fst = z2 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => G7 e.1 w))
 ·rfl
def X1 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g f4
theorem p91 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem J0 (S : List Nat) (g : Nat) : X1 S g = P6 S g := by
 simp only [X1, P6, p91]
theorem A4 {k : Bool} {w : Nat} {L : List y4} {e : y4} (h : e ∈ F2 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem n0 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, n0 F G f F' h l]
def X5 (L : List y4) (a : y4) : List (List y4) :=
 cond (X1 (L.map Prod.fst) (a.1 ^^^ f4)) [] [F2 false a.1 L ++ [L5 a], L ++ [L5 a]]
def w1 (L : List y4) : List (List y4) := L.flatMap (X5 L)
theorem x82 (L : List y4) (a : y4) : (X5 L a).map (List.map Prod.fst) = T0 (L.map Prod.fst) a.1 := by
 unfold X5 T0
 rw [J0]
 cases P6 (L.map Prod.fst) (a.1 ^^^ f4)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, x2]
  rfl
 ·rfl
theorem S73 (L : List y4) : (w1 L).map (List.map Prod.fst) = j4 (L.map Prod.fst) :=
 n0 _ _ _ _ (x82 L) L
def t8 : List y4 → List (y4 × y4)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ t8 l
theorem V78 : ∀ L : List y4, (t8 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [t8, pairs, List.map_append, List.map_map, List.map_cons, V78 l]
    rfl
theorem i8 : ∀ (L : List y4) (p : y4 × y4), p ∈ t8 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [t8] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := i8 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def V9 (L : List y4) (a d g : y4) : List (List y4) :=
 [false, true].flatMap (fun I4 => [false, true].map (fun k4 => F2 I4 d.1 (F2 k4 a.1 L) ++ [g]))
def u0 (L : List y4) (a d : y4) (c : Bool) : List (List y4) :=
 cond (X1 (L.map Prod.fst) (j6 c a.1 d.1)) [] (V9 L a d (O1 c a d))
def b8 (L : List y4) : List (List y4) :=
 (t8 L).flatMap (fun p => u0 L p.1 p.2 false ++ u0 L p.1 p.2 true)
theorem p3 (c : Bool) (a d : y4) : (O1 c a d).1 = j6 c a.1 d.1 := by
 cases c <;> rfl
theorem i27 (L : List y4) (a d g : y4) : (V9 L a d g).map (List.map Prod.fst) = N2 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [V9, N2, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, x2]
theorem T61 (L : List y4) (a d : y4) (c : Bool) :
  (u0 L a d c).map (List.map Prod.fst) = K6 (L.map Prod.fst) a.1 d.1 c := by
 unfold u0 K6
 rw [J0]
 cases P6 (L.map Prod.fst) (j6 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [i27, p3]
 ·rfl
theorem V48 (L : List y4) : (b8 L).map (List.map Prod.fst) = d6 (L.map Prod.fst) := by
 unfold b8 d6
 rw [← V78]
 exact n0 (fun p : y4 × y4 => u0 L p.1 p.2 false ++ u0 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : y4 × y4 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => K6 (L.map Prod.fst) p.1 p.2 false ++ K6 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, T61, T61]) _
def T7 (L : List y4) (b t : Nat) : List (List y4 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (w1 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (b8 L).map (fun c => (c, b', t)))
theorem P82 (L : List y4) (b t : Nat) :
    (T7 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = W9 (L.map Prod.fst) b t := by
  unfold T7 W9
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (w1 L)) =
        List.map (fun c => (c, b, t')) (j4 (L.map Prod.fst))
      rw [← S73, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (b8 L)) =
        List.map (fun c => (c, b', t)) (d6 (L.map Prod.fst))
      rw [← V48, List.map_map, List.map_map]
      rfl
theorem T71 {L : List y4} (hL : ∀ e ∈ L, Good e) {c : List y4} (hc : c ∈ w1 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold X5 at hc
 rw [J0] at hc
 cases hb : P6 (L.map Prod.fst) (a.1 ^^^ f4)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (A4 he)
  ·rw [List.mem_singleton.1 he]; exact k85 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact k85 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem W55 {L : List y4} (hL : ∀ e ∈ L, Good e) {a d g : y4} (hg : Good g) {c : List y4}
  (hc : c ∈ V9 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨I4, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨k4, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (A4 (A4 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem E98 {L : List y4} (hL : ∀ e ∈ L, Good e) {a d : y4} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List y4} (hc : c ∈ u0 L a d cc) : ∀ e ∈ c, Good e := by
 unfold u0 at hc
 rw [J0] at hc
 cases hb : P6 (L.map Prod.fst) (j6 cc a.1 d.1)
 ·rw [hb] at hc
  exact W55 hL (h90 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem e61 {L : List y4} (hL : ∀ e ∈ L, Good e) {c : List y4} (hc : c ∈ b8 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := i8 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact E98 hL h2.1 h2.2 false hc
 ·exact E98 hL h2.1 h2.2 true hc
theorem v48 {L : List y4} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List y4 × Nat × Nat}
    (hk : k ∈ T7 L b t) : ∀ e ∈ k.1, Good e := by
  unfold T7 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact T71 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact e61 hL hc
theorem b72 {S : List Nat} {g : Nat} (h : P6 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [P6, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem S4 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, S4 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem X3 (k : Bool) (w : Nat) (S : List Nat) : (z2 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem e17 {L : List y4} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List y4 × Nat × Nat}
    (hk : k ∈ T7 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold T7 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold X5 at hc
      rw [J0] at hc
      cases hb : P6 (L.map Prod.fst) (a.1 ^^^ f4)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := b72 hb
        rcases hc with rfl | rfl
        · show ((F2 false a.1 L ++ [L5 a]).map Prod.fst).Nodup
          rw [List.map_append, x2]
          exact S4 _ _ (hL.sublist (X3 _ _ _)) (fun h => hg ((X3 _ _ _).subset h))
        · show ((L ++ [L5 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact S4 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ u0 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold u0 at hc
        rw [J0] at hc
        cases hb : P6 (L.map Prod.fst) (j6 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := b72 hb
          obtain ⟨I4, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨k4, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, x2, x2]
          have hs := (X3 I4 p.2.1 _).trans (X3 k4 p.1.1 (L.map Prod.fst))
          refine S4 _ (O1 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [p3]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def x6 : List y4 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (x6 l)
theorem A52 (i : Nat) : ∀ (l : List y4) (u : y4), u ∈ l → u.2.2.2.2.testBit i = true → (x6 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [x6, r3]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [A52 i l u hu h, Bool.or_true]
theorem p4 {T : Nat} {TD : y4} {L : List y4} (ok : Nat → Prop) (b t : Nat) (b9 : TD.1 = T) (d4 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : B3 TD (x6 L) = true) : ¬ B2 M0 ok T (L.map Prod.fst).toFinset b t := by
 intro U3
 have D9 := (b4 M0 (P7 T) ok T (fun _ => rfl) U3).1
 unfold B3 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := k6 h
 obtain ⟨q7, m5⟩ := (j0 d4 i).1 h1
 rw [b9] at m5
 obtain ⟨w, hw, z8⟩ := D9 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ m5
 obtain ⟨e, he, rfl⟩ := k5 hw
 have s6 : e.2.2.2.2.testBit i = true := (j0 (hL e he) i).2 ⟨q7, z8⟩
 rw [A52 i L e he s6] at h2
 exact Bool.noConfusion h2
def X84 (TD : y4) (D : List D6) (L : List y4) (b t c x : Nat) : Bool :=
 match c with
 | 0 => B3 TD (x6 L)
 | 1 => n6 L b
 | 2 => i9 TD L t
 | 3 => I0 TD L t
 | 4 => y6 TD L b false x
 | 5 => y6 TD L b true x
 | _ => G8 D x (L.map Prod.fst, b, t)
def x5 (TD : y4) (D : List D6) (L : List y4) (b t H : Nat) : Bool := X84 TD D L b t (H % 8) (H / 8 % 65536)
theorem q75 {T : Nat} {TD : y4} {D : List D6} {L : List y4} {b t H : Nat} (b9 : TD.1 = T)
    (d4 : Good TD) (hL : ∀ e ∈ L, Good e) (S3 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (f7 (L.map Prod.fst), b, t) → ¬ r5 T e.1 e.2.1 e.2.2)
    (h : x5 TD D L b t H = true) : ¬ r5 T (L.map Prod.fst) b t := by
  unfold x5 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact p4 D5 b t b9 d4 hL h
  | 1, h => exact E1 D5 b t S3 h
  | 2, h => exact E3 D5 b t b9 d4 hL h
  | 3, h => exact D81 D5 b t b9 d4 hL h
  | 4, h => exact L7 D5 t b9 d4 hL S3 h
  | 5, h => exact L7 D5 t b9 d4 hL S3 h
  | n + 6, h =>
    change G8 D x (L.map Prod.fst, b, t) = true at h
    intro U3
    unfold G8 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show B2 M0 D5 T (f7 (L.map Prod.fst)).toFinset b t
      rw [c54]
      exact U3
def l28 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def R3 (TD : y4) (D : List D6) : List (List y4 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: O7, H => x5 TD D k.1 k.2.1 k.2.2 H && R3 TD D O7 (l28 H)
theorem w6 (TD : y4) (D : List D6) : ∀ (O7 : List (List y4 × Nat × Nat)) (H : Nat), R3 TD D O7 H = true →
    ∀ k ∈ O7, ∃ H', x5 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: O7, H, h, k, hk => by
    simp only [R3, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact w6 TD D O7 _ h.2 k hk
theorem s9 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (s9 l)
def f9 : List y4 → List (List y4)
 | [] => [[]]
 | a :: l => f9 l ++ (f9 l).map (fun s => a :: s)
theorem n83 : ∀ L : List y4, (f9 L).map (List.map Prod.fst) = h9 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold f9 h9
    rw [← n83 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem I9 : ∀ (L R : List y4), R ∈ f9 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [f9, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (I9 l R h e he)
    · obtain ⟨e8, N5, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (I9 l e8 N5 e he)
def H5 : List y4 := I7.map mkD
def F3 (B : Nat) : List (List y4 × Nat × Nat) :=
 (f9 H5).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem M37 (B : Nat) : (F3 B).map (fun k => (k.1.map Prod.fst, k.2)) = W1 B := by
 unfold F3 W1
 rw [n0 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), n83, H5, s9]
theorem Z48 {B : Nat} {k : List y4 × Nat × Nat} (hk : k ∈ F3 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, b0, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (I9 _ R b0 e he)
 exact o4 (G9 w hw)
theorem j3 : ∀ (L R : List y4), R ∈ f9 L → R.Sublist L
  | [], R, h => by
    simp only [f9, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (j3 l R h).cons a
    · obtain ⟨e8, N5, rfl⟩ := List.mem_map.1 h
      exact (j3 l e8 N5).cons_cons a
theorem o32 : I7.Nodup := by decide +kernel
theorem S66 {B : Nat} {k : List y4 × Nat × Nat} (hk : k ∈ F3 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, b0, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (j3 _ R b0).map Prod.fst
 rw [H5, s9] at this
 exact o32.sublist this
end r6
namespace U9
open y1 g5 L9 r6
def v3 (T2 S6 : Nat) (e : y4) : Nat := Nat.land T2 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 S6))
def W3 (n b' a79 R64 D25 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - a79) || !(Nat.beq (Nat.land R64 D25) R64)
def V4 (L : List y4) (n b' g7 sd : Nat) (a d g : y4) : List (List y4 × Bool) :=
  [false, true].flatMap (fun I4 => [false, true].map (fun k4 =>
    (F2 I4 d.1 (F2 k4 a.1 L) ++ [g],
      W3 n b' (J6 (!k4) + J6 (!I4)) (Nat.lor (cond k4 0 g7) (cond I4 0 sd)) g.2.2.2.2)))
def i0 (L : List y4) (n b' g7 sd : Nat) (a d : y4) (c : Bool) : List (List y4 × Bool) :=
 cond (X1 (L.map Prod.fst) (j6 c a.1 d.1)) [] (V4 L n b' g7 sd a d (O1 c a d))
def J7 (L : List y4) (n b' g7 sd : Nat) (a d : y4) : List (List y4 × Bool) :=
 i0 L n b' g7 sd a d false ++ i0 L n b' g7 sd a d true
def w9 (L : List y4) (n b' T2 S6 : Nat) : List (List y4 × Bool) :=
 (t8 L).flatMap (fun p => J7 L n b' (v3 T2 S6 p.1) (v3 T2 S6 p.2) p.1 p.2)
def i2 (t' L3 P5 : Nat) (z : y4) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land L3 (Nat.lor P5 (Nat.land z.2.1 z.2.2.2.2))) L3)
def t3 (L : List y4) (n b t' L3 P5 : Nat) (a : y4) : List (List y4 × Bool) :=
  cond (X1 (L.map Prod.fst) (a.1 ^^^ f4)) []
    [(F2 false a.1 L ++ [L5 a], Nat.blt (b + 1) n || i2 t' L3 P5 (L5 a)),
     (L ++ [L5 a], Nat.blt (b + 1) (n + 1) || i2 t' L3 P5 (L5 a))]
def f3 (L : List y4) (n b t' L3 P5 : Nat) : List (List y4 × Bool) := L.flatMap (t3 L n b t' L3 P5)
def u9 (L : List y4) (n b t T2 S6 L3 P5 : Nat) : List (List y4 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (f3 L n b t' L3 P5).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (w9 L n b' T2 S6).map (fun c => (c.1, b', t, c.2)))
theorem Z1 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, Z1 F G F' h l]
theorem Q85 (L : List y4) (n b' g7 sd : Nat) (a d g : y4) :
  (V4 L n b' g7 sd a d g).map Prod.fst = V9 L a d g := rfl
theorem w41 (L : List y4) (n b' g7 sd : Nat) (a d : y4) (c : Bool) :
  (i0 L n b' g7 sd a d c).map Prod.fst = u0 L a d c := by
 unfold i0 u0
 cases X1 (L.map Prod.fst) (j6 c a.1 d.1)
 ·exact Q85 L n b' g7 sd a d _
 ·rfl
theorem Z36 (L : List y4) (n b' T2 S6 : Nat) : (w9 L n b' T2 S6).map Prod.fst = b8 L := by
 unfold w9 b8
 exact Z1 _ _ _ (fun p => by rw [J7, List.map_append, w41, w41]) _
theorem l55 (L : List y4) (n b t' L3 P5 : Nat) (a : y4) :
  (t3 L n b t' L3 P5 a).map Prod.fst = X5 L a := by
 unfold t3 X5
 cases X1 (L.map Prod.fst) (a.1 ^^^ f4) <;> rfl
theorem R53 (L : List y4) (n b t' L3 P5 : Nat) : (f3 L n b t' L3 P5).map Prod.fst = w1 L :=
 Z1 _ _ _ (l55 L n b t' L3 P5) L
theorem p22 (L : List y4) (n b t T2 S6 L3 P5 : Nat) :
    (u9 L n b t T2 S6 L3 P5).map (fun k => (k.1, k.2.1, k.2.2.1)) = T7 L b t := by
  unfold u9 T7
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (f3 L n b t' L3 P5)) =
        List.map (fun c => (c, b, t')) (w1 L)
      rw [← R53 L n b t' L3 P5, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (w9 L n b' T2 S6)) =
        List.map (fun c => (c, b', t)) (b8 L)
      rw [← Z36 L n b' T2 S6, List.map_map, List.map_map]
      rfl
theorem C42 (w : Nat) : ∀ L : List y4, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have Q6 := C42 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have K9 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [G7]
        simp only [bne_iff_ne, ne_eq]
        intro I2
        exact h.1 (by rw [hw, ← I2]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [G7, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 K9, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [G7]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem y9 (k : Bool) (w : Nat) (L : List y4) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (F2 k w L).length + J6 (!k) := by
 cases k
 ·exact C42 w L h
 ·simp [F2, J6]
theorem y27 (k : Bool) (w : Nat) (L : List y4) (h : (L.map Prod.fst).Nodup) : ((F2 k w L).map Prod.fst).Nodup := by
 rw [x2]
 exact h.sublist (X3 _ _ _)
theorem K72 {w : Nat} {L : List y4} {e : y4} (h : e ∈ F2 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [G7] at h2
 simpa using h2
theorem C16 (i : Nat) : ∀ l : List y4, (x6 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [x6] at h
  | v :: l, h => by
    rw [x6, r3] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := C16 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem r53 {TD : y4} {L b7 : List y4} {a g : y4} {i : Nat} (S3 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (v3 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (F6 : ∀ e ∈ b7, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : B3 TD (x6 b7) = true := by
 unfold v3 at hs
 rw [z4, k7, z4] at hs
 have b9 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have W2 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [W2]; cases (acc L 0 0).2.testBit i <;> simp
 have a9 : (x6 b7).testBit i = false := by
  cases l3 : (x6 b7).testBit i
  ·rfl
  ·obtain ⟨u, hu, j7⟩ := C16 i b7 l3
   rcases F6 u hu with rfl | ⟨J4, z8⟩
   ·rw [hg] at j7; exact absurd j7 Bool.noConfusion
   ·have v61 : u ≠ a := fun h => z8 (by rw [h])
    rw [i4 i L 0 0 u a J4 ha v61 j7 W2] at hC
    exact absurd hC Bool.noConfusion
 unfold B3
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (x6 b7)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have s6 : (Nat.land TD.2.2.2.2 (x6 b7)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [z4, b9, a9] at s6
  exact absurd s6 (by decide)
theorem v50 {TD : y4} {L : List y4} {a d g : y4} {b' : Nat} (S3 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List y4 × Bool}
  (hc : c ∈ V4 L L.length b' (v3 TD.2.2.2.2 (acc L 0 0).2 a) (v3 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : n6 c.1 b' = true ∨ B3 TD (x6 c.1) = true := by
 obtain ⟨I4, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨k4, -, rfl⟩ := List.mem_map.1 hc
 simp only [W3, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (F2 I4 d.1 (F2 k4 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := y9 k4 a.1 L S3
  have h2 := y9 I4 d.1 (F2 k4 a.1 L) (y27 k4 a.1 L S3)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := k6 hf
  rw [r3] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases k4
   ·refine r53 S3 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (K72 (A4 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases I4
   ·refine r53 S3 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := K72 he
     exact Or.inr ⟨A4 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem u52 {TD : y4} {L : List y4} {b' : Nat} (S3 : (L.map Prod.fst).Nodup) {c : List y4 × Bool}
  (hc : c ∈ w9 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  n6 c.1 b' = true ∨ B3 TD (x6 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := i8 L p hp
 have key : ∀ cc, c ∈ i0 L L.length b' (v3 TD.2.2.2.2 (acc L 0 0).2 p.1) (v3 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → n6 c.1 b' = true ∨ B3 TD (x6 c.1) = true := by
  intro cc hc
  unfold i0 at hc
  cases hb : X1 (L.map Prod.fst) (j6 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact v50 S3 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem n90 (i : Nat) : ∀ (l : List y4) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases n90 i l _ h with h | ⟨u, hu, h⟩
    · rw [r3] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem U74 {TD : y4} {L b7 : List y4} {z : y4} {t' : Nat}
  (F6 : ∀ e ∈ b7, e ∈ L ∨ e = z)
  (h : i2 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : i9 TD b7 t' = true := by
 unfold i2 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨A2, h⟩ := h
 obtain ⟨i, h1, h2⟩ := k6 h
 rw [r3, Bool.or_eq_false_iff] at h2
 have a9 : (nl b7 0).testBit i = false := by
  cases l3 : (nl b7 0).testBit i
  ·rfl
  ·rcases n90 i b7 0 l3 with C6 | ⟨u, hu, j7⟩
   ·simp at C6
   ·rcases F6 u hu with J4 | rfl
    ·rw [O8 i L 0 u J4 j7] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [j7] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold i9 T3
 rw [A2, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl b7 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have s6 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl b7 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [z4 (Nat.land TD.2.1 TD.2.2.2.2), h1, a9] at s6
  exact absurd s6 (by decide)
theorem T19 {TD : y4} {L : List y4} {b t' : Nat} (S3 : (L.map Prod.fst).Nodup) {c : List y4 × Bool}
  (hc : c ∈ f3 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  n6 c.1 b = true ∨ i9 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold t3 at hc
 cases hb : X1 (L.map Prod.fst) (a.1 ^^^ f4)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || i2 t' _ (nl L 0) (L5 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (F2 false a.1 L ++ [L5 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := y9 false a.1 L S3
    simp only [J6, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine U74 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (A4 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || i2 t' _ (nl L 0) (L5 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [L5 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine U74 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem n75 {TD : y4} {L : List y4} {b t : Nat} (S3 : (L.map Prod.fst).Nodup)
    {k : List y4 × Nat × Nat × Bool}
    (hk : k ∈ u9 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    n6 k.1 k.2.1 = true ∨ B3 TD (x6 k.1) = true ∨ i9 TD k.1 k.2.2.1 = true := by
  unfold u9 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases T19 S3 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases u52 S3 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def H6 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => H6 l n
theorem y0 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), H6 l n = some e → e ∈ l
  | [], _, _, h => by simp [H6] at h
  | x :: l, 0, e, h => by
      simp only [H6, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (y0 l n e h)
def T4 (o8 : List (List (List D6))) (x : Nat) : Option D6 :=
  match H6 o8 (x / 128) with
  | some D2 =>
    match H6 D2 (x / 8 % 16) with
    | some X2 => H6 X2 (x % 8)
    | none => none
  | none => none
theorem C76 (o8 : List (List (List D6))) (x : Nat) (e : D6) (h : T4 o8 x = some e) :
  ∃ D2 ∈ o8, ∃ X2 ∈ D2, e ∈ X2 := by
 unfold T4 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i X2 h1
   exact ⟨D2, y0 _ _ _ h2, X2, y0 _ _ _ h1, y0 _ _ _ h⟩
  ·cases h
 ·cases h
def U6 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && U6 l m
 | _, _ => false
theorem h96 : ∀ (l m : List Nat), U6 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [U6] at h
  | _ :: _, [], h => by simp [U6] at h
  | a :: l, b :: m, h => by
    simp only [U6, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, h96 l m h.2]
def z7 (e k : D6) : Bool := U6 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem E81 {e k : D6} (h : z7 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [z7, Bool.and_eq_true] at h
 rw [h96 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def z6 (o8 : List (List (List D6))) (i : Nat) (k : D6) : Bool :=
 match T4 o8 i with
 | some e => z7 e (f7 k.1, k.2.1, k.2.2)
 | none => false
def v5 (TD : y4) (o8 : List (List (List D6))) (L : List y4) (b t c x : Nat) : Bool :=
 match c with
 | 0 => B3 TD (x6 L)
 | 1 => n6 L b
 | 2 => i9 TD L t
 | 3 => I0 TD L t
 | 4 => y6 TD L b false x
 | 5 => y6 TD L b true x
 | _ => z6 o8 x (L.map Prod.fst, b, t)
def Q2 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def x3 (X : List (List (List (D6 × Nat)))) : List (List (List D6)) := X.map (List.map (List.map Prod.fst))
theorem T26 {α : Type} {X : List (List (List α))} {e : α} : e ∈ Q2 X ↔ ∃ S6 ∈ X, ∃ Z5 ∈ S6, e ∈ Z5 := by
 unfold Q2
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, x7, he⟩
  obtain ⟨S6, X9, rfl⟩ := List.mem_map.1 x7
  obtain ⟨Z5, f5, a30⟩ := List.mem_flatten.1 he
  exact ⟨S6, X9, Z5, f5, a30⟩
 ·rintro ⟨S6, X9, Z5, f5, he⟩
  exact ⟨S6.flatten, List.mem_map.2 ⟨S6, X9, rfl⟩, List.mem_flatten.2 ⟨Z5, f5, he⟩⟩
theorem T20 {X : List (List (List (D6 × Nat)))} {e : D6} (h : ∃ D2 ∈ x3 X, ∃ X2 ∈ D2, e ∈ X2) :
  e ∈ (Q2 X).map Prod.fst := by
 obtain ⟨D2, l67, X2, Y37, he⟩ := h
 obtain ⟨S6, X9, rfl⟩ := List.mem_map.1 l67
 obtain ⟨Z5, f5, rfl⟩ := List.mem_map.1 Y37
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, T26.2 ⟨S6, X9, Z5, f5, hp⟩, rfl⟩
theorem F51 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun S6 => S6.all (fun Z5 => Z5.all p)) = true) : (Q2 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨S6, X9, Z5, f5, he⟩ := T26.1 he
 have h2 := List.all_eq_true.1 (h S6 X9) Z5 f5
 exact List.all_eq_true.1 h2 e he
def G63 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match H6 W (i / 64) with
  | some a =>
    match H6 a (i / 8 % 8) with
    | some b => (H6 b (i % 8)).getD 0
    | none => 0
  | none => 0
def w4 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => G63 W (v % 2 ^ w) :: w4 W w n (v / 2 ^ w)
def F35 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (D6 × Nat) :=
 l.map (fun e => ((w4 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem I84 {T : Nat} {TD : y4} {o8 : List (List (List D6))} {L : List y4} {b t c x : Nat} (b9 : TD.1 = T)
    (d4 : Good TD) (hL : ∀ e ∈ L, Good e) (S3 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ o8, ∃ X2 ∈ D2, e ∈ X2) → e = (f7 (L.map Prod.fst), b, t) → ¬ r5 T e.1 e.2.1 e.2.2)
    (h : v5 TD o8 L b t c x = true) : ¬ r5 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact p4 D5 b t b9 d4 hL h
  | 1, h => exact E1 D5 b t S3 h
  | 2, h => exact E3 D5 b t b9 d4 hL h
  | 3, h => exact D81 D5 b t b9 d4 hL h
  | 4, h => exact L7 D5 t b9 d4 hL S3 h
  | 5, h => exact L7 D5 t b9 d4 hL S3 h
  | n + 6, h =>
    change z6 o8 x (L.map Prod.fst, b, t) = true at h
    intro U3
    unfold z6 at h
    cases he : T4 o8 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := E81 h
      apply hD e (C76 o8 _ e he) e1
      rw [e1]
      show B2 M0 D5 T (f7 (L.map Prod.fst)).toFinset b t
      rw [c54]
      exact U3
def a26 (X0 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + X0)))
end U9
namespace I1
open y1 g5 L9 r6 U9
def o2 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (D6 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((w4 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: o2 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def T6 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem J9 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : T6 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def v8 (TD : y4) (o8 : List (List (List D6))) (X0 m : Nat) (L : List y4) (b t H : Nat) : Bool :=
 v5 TD o8 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ X0))
def e7 (TD : y4) (o8 : List (List (List D6))) (X0 : Nat) (S : List Nat) (g : Nat) (L : List y4) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (X1 S g) (some H) (cond (v8 TD o8 X0 m L b t H) (some (a26 X0 m H)) none))
theorem g38 {TD : y4} {o8 : List (List (List D6))} {X0 : Nat} {S : List Nat} {g : Nat} {L : List y4}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : e7 TD o8 X0 S g L m b t f H = some r) :
  f = true ∨ X1 S g = true ∨ ∃ c x, v5 TD o8 L b t c x = true := by
 cases f
 ·cases hb : X1 S g
  ·cases hk : v8 TD o8 X0 m L b t H
   ·unfold e7 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem X13 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def q0 (L : List y4) (a d g : y4) (k4 I4 : Bool) : List y4 := F2 I4 d.1 (F2 k4 a.1 L) ++ [g]
def Y3 (n b' g7 sd : Nat) (g : y4) (k4 I4 : Bool) : Bool :=
 W3 n b' (J6 (!k4) + J6 (!I4)) (Nat.lor (cond k4 0 g7) (cond I4 0 sd)) g.2.2.2.2
def B5 (TD : y4) (o8 : List (List (List D6))) (X0 : Nat) (L : List y4) (n b t' L3 P5 : Nat) :
    List y4 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    T6 (e7 TD o8 X0 (L.map Prod.fst) (a.1 ^^^ f4) (F2 false a.1 L ++ [L5 a]) n b t'
        (Nat.blt (b + 1) n || i2 t' L3 P5 (L5 a)) H) fun H1 =>
    T6 (e7 TD o8 X0 (L.map Prod.fst) (a.1 ^^^ f4) (L ++ [L5 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || i2 t' L3 P5 (L5 a)) H1) fun H2 =>
    B5 TD o8 X0 L n b t' L3 P5 l H2
theorem x27 {TD : y4} {o8 : List (List (List D6))} {X0 : Nat} {L : List y4} {n b t' L3 P5 : Nat} :
    ∀ (l : List y4) (H r : Nat), B5 TD o8 X0 L n b t' L3 P5 l H = some r →
    ∀ a ∈ l, ∀ k ∈ t3 L n b t' L3 P5 a, k.2 = true ∨ ∃ cc x, v5 TD o8 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold B5 at h
    obtain ⟨H1, h1, h⟩ := J9 h
    obtain ⟨H2, h2, s6⟩ := J9 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold t3 at hk
      cases hb : X1 (L.map Prod.fst) (a.1 ^^^ f4)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact X13 hb (g38 h1)
        · exact X13 hb (g38 h2)
      · rw [hb] at hk
        simp at hk
    · exact x27 l H2 r s6 a ha k hk
theorem a60 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def O2 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem T91 (x k m p : Nat) : (O2 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold O2
 rw [r3, z4, M3, k7, z4]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def V8 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem B1 {g h w x m : Nat} (hx : V8 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (W70 : h < g)
    (c79 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (k39 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (o68 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    V8 h w (O2 x (63 * h) m) := by
  intro p
  have N41 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [T91, hx p, hx (p - 63 * h), hm p, N41]
  constructor
  · rintro (⟨⟨h1, -, s6⟩, -, h5⟩ | ⟨C6, ⟨h1, h2, s6⟩, W7⟩)
    · obtain ⟨e1, e2⟩ := c79 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact s6⟩
    · have w7 : ¬ (p - 63 * h) % (64 * g) < h := fun K0 => W7 ⟨h1, K0⟩
      obtain ⟨e1, e2, R6⟩ := o68 p C6 h1 h2 w7
      exact ⟨e1, e2, by rw [← R6]; exact s6⟩
  · rintro ⟨h1, h2, s6⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := c79 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact s6⟩, h1, c⟩
    · obtain ⟨e1, e2, R6, i3⟩ := k39 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [i3]; exact s6⟩, fun K0 => absurd K0.2 (by omega)⟩
def e5 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (e5 G h n) G)
theorem U7 (G h : Nat) (K0 : h ≤ G) : ∀ n p, (e5 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [e5]
  | n + 1, p => by
    rw [e5, r3, M3, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, U7 G h K0 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, s6⟩)
        · omega
        · exact ⟨by omega, s6⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem o86 : ∀ p, (e5 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 U7 4096 32 (by decide) 1
theorem V29 : ∀ p, (e5 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 U7 2048 16 (by decide) 2
theorem X74 : ∀ p, (e5 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 U7 1024 8 (by decide) 4
theorem F45 : ∀ p, (e5 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 U7 512 4 (by decide) 8
theorem p70 : ∀ p, (e5 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 U7 256 2 (by decide) 16
theorem B11 : ∀ p, (e5 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 U7 128 1 (by decide) 32
def u5 (w : Nat) : Nat :=
 O2 (O2 (O2 (O2 (O2 (O2 w (63 * 32) (e5 4096 32 1)) (63 * 16) (e5 2048 16 2)) (63 * 8) (e5 1024 8 4))
  (63 * 4) (e5 512 4 8)) (63 * 2) (e5 256 2 16)) (63 * 1) (e5 128 1 32)
theorem s22 {w : Nat} (hw : w < 2 ^ 64) : u5 w = g2 w := by
 have C6 : V8 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [I64 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := B1 C6 o86 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := B1 h1 V29 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have s6 := B1 h2 X74 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have W7 := B1 s6 F45 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := B1 W7 p70 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have w7 := B1 h5 B11 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold u5
 rw [w7 p, z9]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨E4, K1, K2⟩
  exact ⟨⟨E4, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact K2⟩
 ·rintro ⟨⟨E4, K1⟩, K2⟩
  exact ⟨E4, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact K2⟩
def t72 (w : Nat) : y4 := s7 w (u5 w)
theorem H31 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map t72 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, H31 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show s7 w (u5 w) :: _ = s7 w (g2 w) :: _
    rw [s22 (h w (List.mem_cons_self ..))]
end I1
namespace I1
open y1 g5 L9 r6 U9
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section v15
variable {T : Nat} {TD : y4} {L : List y4}
theorem Z3 (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e) {S6 : Nat} (X9 : Sub (acc L 0 0).2 S6)
  {e : y4} (he : e ∈ L) {p : Nat} (h : (p9 TD e S6).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, T9 M0 (P7 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold p9 j9 at h
 simp only [z4, m3, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, U1⟩ := (X7 _ _).1 h1
 simp only [k7, z4] at U1
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   S6.testBit (p + j) = false := by
  revert U1
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases S6.testBit (p + j) <;> simp
 obtain ⟨q9, Y8, G5⟩ := hu
 rw [j0 d4, e1, e2, b9] at q9
 have H4 := (j0 (hL e he) _).1 Y8
 rw [e1, e2] at H4
 refine ⟨⟨j, hj⟩, q9.2, H4.2, fun v hv y3 => ?_⟩
 obtain ⟨e', X6, rfl⟩ := k5 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra z8
 have s6 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [j0 (hL e' X6), e1, e2]; exact ⟨q9.1, z8⟩
 have M9 : e' ≠ e := fun C6 => y3 (by rw [C6])
 have W7 := X9 _ (i4 (p + j) L 0 0 e' e X6 he M9 s6 Y8)
 rw [G5] at W7
 exact Bool.noConfusion W7
theorem y40 (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e) {S6 : Nat} (X9 : Sub (acc L 0 0).2 S6)
    {e e' : y4} (he : e ∈ L) (X6 : e' ∈ L)
    (z8 : e.1 ≠ e'.1) (h : pr (e, p9 TD e S6) (e', p9 TD e' S6) = true) :
    R1 M0 (P7 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : y4, Good f → M5 (Nat.land (p9 TD e S6) (p9 TD e' S6)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, T9 M0 (P7 T) (L.map Prod.fst).toFinset e.1 x ∧
        T9 M0 (P7 T) (L.map Prod.fst).toFinset e'.1 x ∧
        T9 M0 (P7 T) (L.map Prod.fst).toFinset e.1 y ∧
        T9 M0 (P7 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, K8, h1, h2, s6, W7⟩ := N0 hv
    rw [z4, Bool.and_eq_true] at h1 h2
    obtain ⟨E4, K1, K2⟩ := Z3 b9 d4 hL X9 he h1.1
    obtain ⟨-, -, T8⟩ := Z3 b9 d4 hL X9 X6 h1.2
    obtain ⟨n4, S2, P1⟩ := Z3 b9 d4 hL X9 he h2.1
    obtain ⟨-, -, w0⟩ := Z3 b9 d4 hL X9 X6 h2.2
    have r1 : p / 64 < 64 := by omega
    have I8 : K8 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at s6
    rw [(hf K8).2.2.1] at W7
    simp only [E4, K1, n4, S2, decide_true, Bool.true_and] at s6 W7
    refine ⟨⟨p / 64, r1⟩, ⟨K8 / 64, I8⟩, K2 r1, T8 r1, P1 I8, w0 I8, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (K8 / 64)
    rw [s6, W7]; exact Bool.noConfusion
  unfold pr u4 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, o9, l8, hd⟩ := key e (hL e he) h
    exact ⟨z8, x, y, s1, s2, o9, l8, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, o9, l8, hd⟩ := key e' (hL e' X6) h
    exact ⟨z8, x, y, s1, s2, o9, l8, Or.inr hd⟩
theorem i77 (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e) {S6 : Nat} (X9 : Sub (acc L 0 0).2 S6)
  {e : y4} (he : e ∈ L)
  (h : z3 TD (e, p9 TD e S6) = true) : Y2 M0 (P7 T) (L.map Prod.fst).toFinset e.1 := by
 unfold z3 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, K8, h1, h2, s6, W7⟩ := N0 h
  rw [z4, Bool.and_eq_true] at h1 h2
  obtain ⟨E4, K1, K2⟩ := Z3 b9 d4 hL X9 he h1.1
  obtain ⟨n4, S2, P1⟩ := Z3 b9 d4 hL X9 he h2.1
  have r1 : p / 64 < 64 := by omega
  have I8 : K8 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(d4 p).2.2.1] at t1
  rw [(d4 K8).2.2.1] at t2
  rw [(hL e he p).2.2.1] at s6
  rw [(hL e he K8).2.2.1] at W7
  simp only [E4, K1, n4, S2, decide_true, Bool.true_and, b9] at s6 W7 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨K8 / 64, I8⟩, K2 r1, P1 I8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (K8 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (K8 / 64)
   rw [s6, W7]; exact Bool.noConfusion
 ·obtain ⟨p, K8, h1, h2, s6, W7⟩ := N0 h
  rw [z4, Bool.and_eq_true] at h1 h2
  obtain ⟨E4, K1, K2⟩ := Z3 b9 d4 hL X9 he h1.1
  obtain ⟨n4, S2, P1⟩ := Z3 b9 d4 hL X9 he h2.1
  have r1 : p / 64 < 64 := by omega
  have I8 : K8 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [k7, (d4 p).2.2.1, m3] at t1
  rw [k7, (d4 K8).2.2.1, m3] at t2
  rw [(hL e he p).2.2.1] at s6
  rw [(hL e he K8).2.2.1] at W7
  simp only [E4, K1, n4, S2, decide_true, Bool.true_and, b9, Bool.xor_true, Bool.not_eq_true'] at s6 W7 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨K8 / 64, I8⟩, K2 r1, P1 I8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (K8 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (K8 / 64)
   rw [s6, W7]; exact Bool.noConfusion
def g9 (TD : y4) (C : List y4) (S6 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + J6 β) && n8 pr (C.map (fun e => (e, p9 TD e S6))) &&
  (!β || (C.map (fun e => (e, p9 TD e S6))).all (z3 TD))
theorem R22 (ok : Nat → Prop) (t : Nat) (b9 : TD.1 = T) (d4 : Good TD) (hL : ∀ e ∈ L, Good e)
  (S3 : (L.map Prod.fst).Nodup) {C : List y4} (x1 : ∀ e ∈ C, e ∈ L) (l9 : (C.map Prod.fst).Nodup)
  {S6 len b : Nat} (X9 : Sub (acc L 0 0).2 S6) (hlen : len ≤ L.length) {β : Bool}
  (h : g9 TD C S6 len b β = true) : ¬ B2 M0 ok T (L.map Prod.fst).toFinset b t := by
 intro U3
 have d1 := b4 M0 (P7 T) ok T (fun _ => rfl) U3
 unfold g9 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨K4, l1⟩, P9⟩ := h
 have A7 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have G1 : o6 M0 (P7 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := A7 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (x1 e he))
  ·intro i hi j hj hij
   obtain ⟨S0, O6, rfl⟩ := A7 i hi
   obtain ⟨Y4, d8, rfl⟩ := A7 j hj
   have z8 : (S0, p9 TD S0 S6) ≠ (Y4, p9 TD Y4 S6) :=
    fun C6 => hij (by rw [(Prod.mk.inj C6).1])
   rcases D0 pr _ l1 _ (List.mem_map_of_mem (f := fun e => (e, p9 TD e S6)) O6)
    _ (List.mem_map_of_mem (f := fun e => (e, p9 TD e S6)) d8) z8 with h1 | h1
   ·exact y40 b9 d4 hL X9 (x1 _ O6) (x1 _ d8) hij h1
   ·exact g22 M0 (P7 T) (y40 b9 d4 hL X9 (x1 _ d8) (x1 _ O6) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨S0, O6, rfl⟩ := A7 i hi
   rw [hb] at P9
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at P9
   exact i77 b9 d4 hL X9 (x1 _ O6)
    (P9 _ (List.mem_map_of_mem (f := fun e => (e, p9 TD e S6)) O6))
 have h1 := d1.2 _ β G1
 rw [List.toFinset_card_of_nodup S3, List.toFinset_card_of_nodup l9] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + J6 β := by rw [← Nat.blt_eq]; exact K4
 omega
end v15
theorem h23 (i : Nat) {l₁ l₂ : List y4} (hs : l₁.Sublist l₂) : ∀ (Z5 S6 i5 m9 : Nat),
    (Z5.testBit i = true → i5.testBit i = true) → (S6.testBit i = true → m9.testBit i = true) →
    ((acc l₁ Z5 S6).1.testBit i = true → (acc l₂ i5 m9).1.testBit i = true) ∧
    ((acc l₁ Z5 S6).2.testBit i = true → (acc l₂ i5 m9).2.testBit i = true) := by
  induction hs with
  | slnil => intro Z5 S6 i5 m9 h1 h2; exact ⟨h1, h2⟩
  | cons a _ Q6 =>
    intro Z5 S6 i5 m9 h1 h2
    simp only [acc]
    apply Q6
    · intro h; rw [r3, h1 h]; rfl
    · intro h; rw [r3, h2 h]; rfl
  | cons_cons a _ Q6 =>
    intro Z5 S6 i5 m9 h1 h2
    simp only [acc]
    apply Q6
    · intro h
      rw [r3] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [r3, z4] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem k97 (g : y4) : ∀ (l : List y4) (Z5 S6 : Nat), acc (l ++ [g]) Z5 S6 =
    (Nat.lor (acc l Z5 S6).1 g.2.2.2.2, Nat.lor (acc l Z5 S6).2 (Nat.land (acc l Z5 S6).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, Z5, S6 => by
    rw [List.cons_append]
    simp only [acc]
    exact k97 g l _ _
theorem l54 (k : Bool) (w : Nat) (L : List y4) : (F2 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem l98 {k : Bool} {w : Nat} {L : List y4} {e : y4} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ F2 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem t73 {S : List Nat} {x : Nat} (h : X1 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold X1 at h
 rw [h1] at h
 simp at h
def f0 (TD : y4) (L : List y4) (n Z5 S6 b' x : Nat) (a d g : y4) (k4 I4 : Bool) : Bool :=
  (fun C : List y4 => C.all (fun e => (k4 || !(Nat.beq e.1 a.1)) && (I4 || !(Nat.beq e.1 d.1))) &&
    g9 TD C (Nat.lor S6 (Nat.land Z5 g.2.2.2.2)) (n + 1 - (J6 (!k4) + J6 (!I4))) b' (Nat.beq (x % 2) 1))
  (U4 (g :: L) (x / 2))
theorem Z70 {T : Nat} {TD : y4} {L : List y4} {a d g : y4} {k4 I4 : Bool} {b' t x : Nat}
  (b9 : TD.1 = T) (d4 : Good TD) (S3 : (L.map Prod.fst).Nodup) (o3 : g.1 ∉ L.map Prod.fst)
  (p5 : ∀ e ∈ q0 L a d g k4 I4, Good e) (f36 : ((q0 L a d g k4 I4).map Prod.fst).Nodup)
  (h : f0 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g k4 I4 = true) :
  ¬ B2 M0 D5 T ((q0 L a d g k4 I4).map Prod.fst).toFinset b' t := by
 unfold f0 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine R22 D5 t b9 d4 p5 f36 (C := U4 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have X6 := (N1 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 X6 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (l98 (l98 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨o3, S3⟩).sublist ((N1 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (q0 L a d g k4 I4).Sublist (L ++ [g]) :=
   ((l54 I4 d.1 _).trans (l54 k4 a.1 L)).append_right [g]
  have h2 := (h23 i hs 0 0 0 0 id id).2 hi
  rw [k97] at h2
  exact h2
 ·have h1 := y9 k4 a.1 L S3
  have h2 := y9 I4 d.1 (F2 k4 a.1 L) (y27 k4 a.1 L S3)
  show L.length + 1 - (J6 (!k4) + J6 (!I4)) ≤ (F2 I4 d.1 (F2 k4 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def k1 (TD : y4) (o8 : List (List (List D6))) (X0 : Nat) (L : List y4) (n Z5 S6 : Nat) (a d g : y4) (G : Nat)
    (k4 I4 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (X1 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (f0 TD L n Z5 S6 b' (H / 8 % 2 ^ (n + 2)) a d g k4 I4) (some (H / 2 ^ (n + 5))) none)
      (cond (v8 TD o8 X0 m (q0 L a d g k4 I4) b' t H) (some (a26 X0 m H)) none)))
theorem J2 {TD : y4} {o8 : List (List (List D6))} {X0 : Nat} {L : List y4} {n Z5 S6 : Nat} {a d g : y4}
    {G : Nat} {k4 I4 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : k1 TD o8 X0 L n Z5 S6 a d g G k4 I4 m b' t f H = some r) (hb : X1 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, v5 TD o8 (q0 L a d g k4 I4) b' t c x = true) ∨
      ∃ x, f0 TD L n Z5 S6 b' x a d g k4 I4 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : v8 TD o8 X0 m (q0 L a d g k4 I4) b' t H
      · unfold k1 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : f0 TD L n Z5 S6 b' (H / 8 % 2 ^ (n + 2)) a d g k4 I4
      · unfold k1 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def b6 (TD : y4) (o8 : List (List (List D6))) (X0 : Nat) (L : List y4) (n Z5 S6 b' t g7 sd : Nat) (a d : y4)
    (c : Bool) (H : Nat) : Option Nat :=
  T6 (k1 TD o8 X0 L n Z5 S6 a d (O1 c a d) (j6 c a.1 d.1) false false (n - 1) b' t
      (Y3 n b' g7 sd (O1 c a d) false false) H) fun H1 =>
  T6 (k1 TD o8 X0 L n Z5 S6 a d (O1 c a d) (j6 c a.1 d.1) true false n b' t
      (Y3 n b' g7 sd (O1 c a d) true false) H1) fun H2 =>
  T6 (k1 TD o8 X0 L n Z5 S6 a d (O1 c a d) (j6 c a.1 d.1) false true n b' t
      (Y3 n b' g7 sd (O1 c a d) false true) H2) fun J46 =>
  k1 TD o8 X0 L n Z5 S6 a d (O1 c a d) (j6 c a.1 d.1) true true (n + 1) b' t
      (Y3 n b' g7 sd (O1 c a d) true true) J46
def Y0 (T : Nat) (TD : y4) (o8 : List (List (List D6))) (k : List y4 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, v5 TD o8 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ B2 M0 D5 T (k.1.map Prod.fst).toFinset b t)
theorem k8 {T : Nat} {TD : y4} {o8 : List (List (List D6))} {L : List y4} {a d g : y4} {k4 I4 : Bool}
    {b' t : Nat} {f : Bool} (b9 : TD.1 = T) (d4 : Good TD) (S3 : (L.map Prod.fst).Nodup)
    (o3 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, v5 TD o8 (q0 L a d g k4 I4) b' t c x = true) ∨
      ∃ x, f0 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g k4 I4 = true) :
    Y0 T TD o8 (q0 L a d g k4 I4, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg F9 => Z70 b9 d4 S3 o3 hg F9 e))
theorem m84 {T : Nat} {TD : y4} {o8 : List (List (List D6))} {X0 : Nat} {L : List y4} {b' t g7 sd : Nat}
  {a d : y4} {c : Bool} {H r : Nat} (b9 : TD.1 = T) (d4 : Good TD) (S3 : (L.map Prod.fst).Nodup)
  (h : b6 TD o8 X0 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t g7 sd a d c H = some r) :
  ∀ k ∈ i0 L L.length b' g7 sd a d c, Y0 T TD o8 k b' t := by
 intro k hk
 unfold i0 at hk
 cases hb : X1 (L.map Prod.fst) (j6 c a.1 d.1)
 ·rw [hb] at hk
  have o3 : (O1 c a d).1 ∉ L.map Prod.fst := by rw [p3]; exact t73 hb
  unfold b6 at h
  obtain ⟨H1, h1, h⟩ := J9 h
  obtain ⟨H2, h2, h⟩ := J9 h
  obtain ⟨J46, s6, W7⟩ := J9 h
  have e1 := k8 b9 d4 S3 o3 (J2 h1 hb)
  have e2 := k8 b9 d4 S3 o3 (J2 h2 hb)
  have R6 := k8 b9 d4 S3 o3 (J2 s6 hb)
  have i3 := k8 b9 d4 S3 o3 (J2 W7 hb)
  obtain ⟨I4, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨k4, -, rfl⟩ := List.mem_map.1 hk
  cases I4 <;> cases k4
  ·exact e1
  ·exact e2
  ·exact R6
  ·exact i3
 ·rw [hb] at hk
  simp at hk
def j2 (TD : y4) (o8 : List (List (List D6))) (X0 : Nat) (L : List y4) (n Z5 S6 b' t T2 : Nat) :
    List (y4 × y4) → Nat → Option Nat
  | [], H => some H
  | p :: W0, H =>
    T6 (b6 TD o8 X0 L n Z5 S6 b' t (v3 T2 S6 p.1) (v3 T2 S6 p.2) p.1 p.2 false H) fun H1 =>
    T6 (b6 TD o8 X0 L n Z5 S6 b' t (v3 T2 S6 p.1) (v3 T2 S6 p.2) p.1 p.2 true H1) fun H2 =>
    j2 TD o8 X0 L n Z5 S6 b' t T2 W0 H2
theorem n30 {T : Nat} {TD : y4} {o8 : List (List (List D6))} {X0 : Nat} {L : List y4} {b' t T2 : Nat}
    (b9 : TD.1 = T) (d4 : Good TD) (S3 : (L.map Prod.fst).Nodup) :
    ∀ (W0 : List (y4 × y4)) (H r : Nat),
    j2 TD o8 X0 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t T2 W0 H = some r →
    ∀ p ∈ W0, ∀ k ∈ J7 L L.length b' (v3 T2 (acc L 0 0).2 p.1) (v3 T2 (acc L 0 0).2 p.2) p.1 p.2,
      Y0 T TD o8 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: W0, H, r, h, p, hp, k, hk => by
    unfold j2 at h
    obtain ⟨H1, h1, h⟩ := J9 h
    obtain ⟨H2, h2, s6⟩ := J9 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold J7 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact m84 b9 d4 S3 h1 k hk
      · exact m84 b9 d4 S3 h2 k hk
    · exact n30 b9 d4 S3 W0 H2 r s6 p hp k hk
def A1 (TD : y4) (o8 : List (List (List D6))) (X0 : Nat) (L : List y4) (n b t T2 Z5 S6 L3 P5 H : Nat) :
    Option Nat :=
  T6 (match t with
      | 0 => some H
      | t' + 1 => B5 TD o8 X0 L n b t' L3 P5 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => j2 TD o8 X0 L n Z5 S6 b' t T2 (t8 L) H1
theorem u24 {T : Nat} {TD : y4} {o8 : List (List (List D6))} {X0 : Nat} {L : List y4} {b t T2 L3 P5 H r : Nat}
    (b9 : TD.1 = T) (d4 : Good TD) (S3 : (L.map Prod.fst).Nodup)
    (h : A1 TD o8 X0 L L.length b t T2 (acc L 0 0).1 (acc L 0 0).2 L3 P5 H = some r) :
    ∀ k ∈ u9 L L.length b t T2 (acc L 0 0).2 L3 P5, Y0 T TD o8 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold A1 at h
  obtain ⟨H1, h1, h2⟩ := J9 h
  unfold u9 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold f3 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases x27 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold w9 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact n30 b9 d4 S3 (t8 L) H1 r h2 p hp c hc
def p8 (T : Nat) (o8 : List (List (List D6))) (X0 : Nat) (e : D6 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w f4) && e.1.1.any (fun w => w != T) && l2 e.1.1 &&
    (fun L : List y4 => (A1 (mkD T) o8 X0 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map t72)
theorem a89 (T : Nat) (b9 : T < 2 ^ 64) (X : List (List (List (D6 × Nat)))) (X0 : Nat)
    (K9 : (Q2 X).all (p8 T (x3 X) X0) = true) :
    ∀ e ∈ (Q2 X).map Prod.fst, ¬ r5 T e.1 e.2.1 e.2.2 := by
  have d4 : Good (mkD T) := o4 b9
  suffices H : ∀ n, ∀ e ∈ (Q2 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ r5 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n Q6 =>
    intro e he K4 U3
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, C3, rfl⟩ := List.mem_map.1 he
    have F9 := List.all_eq_true.1 K9 _ C3
    simp only [p8, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at F9
    obtain ⟨⟨⟨hb, ⟨w, hw, g76⟩⟩, S3⟩, hk⟩ := F9
    have x9 : ((S.map mkD).map Prod.fst).Nodup := by rw [s9]; exact I46 S S3
    have t7 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [r8] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [H31 S t7] at hk
    obtain ⟨O31, hk⟩ := a60 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact o4 (t7 w hw)
    have R77 : ∀ c b' t', (c, b', t') ∈ W9 S b t → b' + t' < b + t → r5 T c b' t' → False := by
      intro c b' t' hc Y27 L4
      have X9 : (c, b', t') ∈ (T7 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [P82, s9]; exact hc
      obtain ⟨⟨b7, G4, t''⟩, p6, M8⟩ := List.mem_map.1 X9
      simp only [Prod.mk.injEq] at M8
      obtain ⟨rfl, rfl, rfl⟩ := M8
      have p5 := v48 hL p6
      have Q4 := e17 x9 p6
      rw [← p22 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at p6
      obtain ⟨⟨L2, m47, t2, f⟩, f17, c73⟩ := List.mem_map.1 p6
      simp only [Prod.mk.injEq] at c73
      obtain ⟨rfl, rfl, rfl⟩ := c73
      rcases u24 rfl d4 x9 hk _ f17 with hf | ⟨N95, x0, Z0⟩ | hfast
      · rcases n75 (TD := mkD T) x9 f17 hf with hc | hc | hc
        · exact E1 D5 _ _ Q4 hc L4
        · exact p4 D5 _ _ rfl d4 p5 hc L4
        · exact E3 D5 _ _ rfl d4 p5 hc L4
      · refine I84 (T := T) rfl d4 p5 Q4 (fun e2 Z34 V66 => Q6 e2 (T20 Z34) ?_) Z0 L4
        rw [V66]
        simp only at K4 ⊢
        omega
      · exact hfast p5 Q4 L4
    rcases U10 M0 D5 T U3 with h1 | ⟨t', S', rfl, V2, C2⟩ | ⟨b', S', rfl, V2, C2⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact g76 this
    · obtain ⟨c, hc, L6⟩ := r35 t7 V2
      refine R77 c b t' ?_ (by omega) (by show B2 M0 D5 T c.toFinset b t'; rw [L6]; exact C2)
      unfold W9
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, L6⟩ := E92 t7 V2
      refine R77 c b' t ?_ (by omega) (by show B2 M0 D5 T c.toFinset b' t; rw [L6]; exact C2)
      unfold W9
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem j57 (T B : Nat) (b9 : T < 2 ^ 64) (l4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (B7 : T ∉ I7)
    (X : List (List (List (D6 × Nat)))) (o8 : List (List (List D6))) (R8 : o8 = x3 X) (X0 : Nat)
    (K9 : X.all (fun S6 => S6.all (fun Z5 => Z5.all (p8 T o8 X0))) = true) (n9 : Nat)
    (j8 : R3 (mkD T) ((Q2 X).map Prod.fst) (F3 B) n9 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst R8
  have k9 := F51 _ X K9
  intro s hs
  by_contra K4
  obtain ⟨R9, o, hg, e78, F4, Y27⟩ := K25 T s b9 hs
  obtain ⟨L, V0, A72, M1, O4⟩ := H20 T l4.1 R9 o hg F4
  obtain ⟨b7, F9, hle, hlast⟩ := normalize T l4 L V0 M1 O4
  rcases hlast with ⟨_, M40⟩ | hlast
  · exact B7 M40
  have U3 := t4 T b7 I7 F9 G9 (Or.inr hlast)
  have hsum := Q5 b7
  have w2 := U86 M0 D5 T U3 (B - M6 b7) (by omega)
  have C3 : ((I7.filter (i1 T b7)), B - M6 b7, M6 b7) ∈ W1 B :=
    List.mem_flatMap.2 ⟨_, A8 _ I7, List.mem_map.2 ⟨M6 b7, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← M37] at C3
  obtain ⟨⟨R, b', t'⟩, hk, M8⟩ := List.mem_map.1 C3
  simp only [Prod.mk.injEq] at M8
  obtain ⟨e1, rfl, rfl⟩ := M8
  obtain ⟨H, Z0⟩ := w6 _ _ _ _ j8 _ hk
  have o1 := q75 (T := T) rfl (o4 b9) (Z48 hk) (S66 hk)
    (fun e he _ => a89 T b9 X X0 k9 e he) Z0
  rw [e1] at o1
  exact o1 w2
end I1
namespace r85
open y1 g5 L9 r6 U9 I1
open PEqualNP.CircuitLowerBounds in
theorem V49 (g : N8) : (w3 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem D11 (g : N8) : P2 (w3 g) = P2 g := by
 unfold P2
 rw [V49]
theorem o5 (T : Nat) : ∀ (L : List N8) (C : List Nat), M6 (F0 T C L) ≤ M6 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [t9]
      have h1 := o5 T L C
      have h2 := o5 T L (C ++ [k2 g])
      split
      · show _ ≤ cond (P2 g) 1 0 + M6 L
        cases P2 g <;> simp only [cond] <;> omega
      · split
        · show cond (P2 (w3 g)) 1 0 + M6 _ ≤ cond (P2 g) 1 0 + M6 L
          rw [D11]
          omega
        · show _ ≤ cond (P2 g) 1 0 + M6 L
          cases P2 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem I91 : ∀ (R9 : List Gate) (w : List Nat) (o : Nat),
    M6 (y5 w R9) = PEqualNP.NotBracket.notCount ⟨R9, o⟩
  | [], _, _ => rfl
  | g :: R9, w, o => by
      have Q6 := I91 R9 (s5 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at Q6 ⊢
      show cond (P2 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + M6 (y5 (s5 w g) R9) = _
      rw [Q6]
      obtain ⟨op, d0⟩ := g
      cases op <;> simp [P2] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem T87 (T : Nat) (b9 : T < 2 ^ 64) (C : Circuit) (C4 : PEqualNP.MetaComplexity.FanInTwo C)
    (y7 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, X4 g.op ∧ g.inputs.length ≤ 2) ∧ (Q0 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ Q0 C.gates, v < 2 ^ 64 := by
  have v7 : ∀ g ∈ C.gates, X4 g.op := by
    intro g hg
    have := (C4 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have K4 := (q5 0 (by decide) C.gates I7 _ v7 rfl G9).2
  refine ⟨fun g hg => ⟨v7 g hg, (C4 g hg).2⟩, ?_, K4⟩
  apply Z6 _ _ (r9 _ K4 _) b9
  intro p hp
  have hw := (q5 p hp C.gates I7 (N9 p) v7 (s81 p hp) G9).1
  have he : C.eval (N9 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    y7 (fun i : Fin 6 => p.testBit i)
  rw [V32 p hp] at he
  rw [← he, z5]
  show _ = (C.wires (N9 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem G28 (T B U8 : Nat) (b9 : T < 2 ^ 64) (l4 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (B7 : T ∉ I7)
  (X : List (List (List (D6 × Nat)))) (o8 : List (List (List D6))) (R8 : o8 = x3 X) (X0 : Nat)
  (K9 : X.all (fun S6 => S6.all (fun Z5 => Z5.all (p8 T o8 X0))) = true) (n9 : Nat)
  (j8 : R3 (mkD T) ((Q2 X).map Prod.fst) ((F3 B).filter (fun k => Nat.ble k.2.2 U8)) n9 = true)
  (C : Circuit) (C4 : PEqualNP.MetaComplexity.FanInTwo C) (B6 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ U8)
  (y7 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst R8
 have k9 := F51 _ X K9
 obtain ⟨hg, F4, _⟩ := T87 T b9 C C4 y7
 obtain ⟨h1, h2, s6, W7⟩ := l6 C.gates I7
 have M1 : ∀ g ∈ y5 I7 C.gates, X4 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨x8, J8, e1, e2⟩ := W7 g hg'
  rw [e1, e2]; exact hg x8 J8
 have O4 : T ∈ I7 ++ J5 (y5 I7 C.gates) := by
  rw [h2]
  rw [Q0, List.getD_eq_getElem?_getD] at F4
  cases h : (C.gates.foldl s5 I7)[C.output]? with
  | none => rw [h] at F4; exact absurd F4.symm l4.1
  | some v => rw [h] at F4; subst F4; exact List.mem_of_getElem? h
 have W2 : ∀ x ∈ I7, Q3 I7 x := fun x hx => Or.inl hx
 have F9 := p7 T (y5 I7 C.gates) I7 I7 I7 h1 W2 M1 G9 (fun x hx => hx) (fun x hx _ => hx)
 have hle := H9 T (y5 I7 C.gates) I7
 have S8 := o5 T (y5 I7 C.gates) I7
 rw [I91 C.gates I7 C.output] at S8
 have hlast : (J5 (F0 T I7 (y5 I7 C.gates))).getLast? = some T := by
  by_cases he : F0 T I7 (y5 I7 C.gates) = []
  ·exact absurd (R7 T l4.1 l4.2 _ I7 I7 h1 W2 O4 he) B7
  ·exact g8 T _ I7 he
 have l65 : C.size = C.gates.length := rfl
 have L76 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ U8 := hnot
 generalize F0 T I7 (y5 I7 C.gates) = b7 at F9 hle S8 hlast
 have U3 := t4 T b7 I7 F9 G9 (Or.inr hlast)
 have hsum := Q5 b7
 have w2 := U86 M0 D5 T U3 (B - M6 b7) (by omega)
 have C3 : ((I7.filter (i1 T b7)), B - M6 b7, M6 b7) ∈ W1 B :=
  List.mem_flatMap.2 ⟨_, A8 _ I7, List.mem_map.2 ⟨M6 b7, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← M37] at C3
 obtain ⟨⟨R, b', t'⟩, hk, M8⟩ := List.mem_map.1 C3
 simp only [Prod.mk.injEq] at M8
 obtain ⟨e1, rfl, rfl⟩ := M8
 have R27 : (R, B - M6 b7, M6 b7) ∈ (F3 B).filter (fun k => Nat.ble k.2.2 U8) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (M6 b7) U8 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, Z0⟩ := w6 _ _ _ _ j8 _ R27
 have o1 := q75 (T := T) rfl (o4 b9) (Z48 hk) (S66 hk)
  (fun e he _ => a89 T b9 X X0 k9 e he) Z0
 rw [e1] at o1
 exact o1 w2
end r85
namespace U
open y1 g5 L9 r6 U9 I1 r85
def T : Nat := 6189165744628957232
def B : Nat := 12
def U8 : Nat := 2
def X0 : Nat := 11
def W : List (List (List Nat)) := [[[0x55007700550077, 0x77007700770077, 0xa000b000a000b0, 0xaa00bb00aa00bb, 0x5544554400000000, 0x5544554455445544, 0x5555554455555544, 0x5555557700000000], [0x5555557755555577, 0x5577557755775577, 0x8080808080808080, 0x8888000088880000, 0x8888888888888888, 0xa0a00000a0a00000, 0xa0a0a000a0a0a000, 0xa0a0a0a0a0a0a0a0], [0xa8a80000a8a80000, 0xa8a8a8a8a8a8a8a8, 0xaa000000aa000000, 0xaa00aa00aa00aa00, 0xaa88aa8800000000, 0xaa88aa88aa88aa88, 0xaaa00000aaa00000, 0xaaa0aa00aaa0aa00], [0xaaa0aaa0aaa0aaa0, 0xaaaa000000000000, 0xaaaa0000a0a00000, 0xaaaa0000aaaa0000, 0xaaaa8800aaaa8800, 0xaaaa8888aaaa8888, 0xaaaaa000aaaaa000, 0xaaaaa0a0aaaaa0a0], [0xaaaaaa00aaaa0000, 0xaaaaaa00aaaaaa00, 0xaaaaaa88aaaaaa88, 0xaaaaaaaa00000000, 0xaaaaaaaa88888888, 0xaaaaaaaaa0a0a0a0, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaaaa0000], [0xaaaaaaaaaaaaaaaa, 0xc0c00000c0c00000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcc88cc88cc88cc88, 0xcccc0000cccc0000, 0xcccccc00cccccc00, 0xcccccccc00000000], [0xccccccccc0c0c0c0, 0xcccccccccccccccc, 0xececccccececcccc, 0xeeaa0000eeaa0000, 0xeeaacc00eeaacc00, 0xeeaaeeaaeeaaeeaa, 0xeecccccceecccccc, 0xeecceecceecceecc], [0xeeee0000aaaa0000, 0xeeee0000eeee0000, 0xeeeeaaaaeeeeaaaa, 0xeeeecccccccccccc, 0xeeeecccceeeecccc, 0xeeeeeecceeeeeecc, 0xeeeeeeeeaaaaaaaa, 0xeeeeeeeeeeeeeeee]],
 [[0xf000f000f000f000, 0xf0a00000f0a00000, 0xf0a0f000f0a0f000, 0xf0a0f0a0f0a0f0a0, 0xf0c0f0c0f0c0f0c0, 0xf0f00000f0f00000, 0xf0f0a0a0f0f0a0a0, 0xf0f0c0c0f0f0c0c0], [0xf0f0f000f0f0f000, 0xf0f0f0c0f0f0f0c0, 0xf0f0f0f000000000, 0xf0f0f0f0f0f0f0f0, 0xfaaa0000faaa0000, 0xfaaaf000faaaf000, 0xfaaafaaafaaafaaa, 0xfaf0f0f0faf0f0f0], [0xfaf0faf0faf0faf0, 0xfafa0000fafa0000, 0xfafaaaaafafaaaaa, 0xfafaf0f0fafaf0f0, 0xfafafafafafafafa, 0xfcccfcccfcccfccc, 0xfcf0fcf0fcf0fcf0, 0xfcfc0000fcfc0000], [0xfcfcccccfcfccccc, 0xfcfcfcfcfcfcfcfc, 0xff000000ff000000, 0xff00ff0000000000, 0xff00ff00aa00aa00, 0xff00ff00f000f000, 0xff00ff00ff00ff00, 0xff55ff44ff55ff44], [0xff55ff77ff55ff77, 0xff88ff88ff88ff88, 0xffa00000ffa00000, 0xffa0ff00ffa0ff00, 0xffa0ffa0ffa0ffa0, 0xffaa0000aaaa0000, 0xffaa0000ffaa0000, 0xffaaaaaaffaaaaaa], [0xffaaff00aaaa0000, 0xffaaff00ffaaff00, 0xffaaff88ffaaff88, 0xffaaffaa00000000, 0xffaaffaaaaaaaaaa, 0xffaaffaaff00ff00, 0xffaaffaaffaaffaa, 0xffc0ffc0ffc0ffc0], [0xffcc0000ffcc0000, 0xffccccccffcccccc, 0xffccff00ffccff00, 0xffccffcc00000000, 0xffccffccaa880000, 0xffccffccaa88aa88, 0xffccffcccccccccc, 0xffccffccff00ff00], [0xffccffccffccffcc, 0xffecffeca0a0a0a0, 0xffee0000aaaa0000, 0xffeeccccffeecccc, 0xffeeffcc00000000, 0xffeeffccaaaa0000, 0xffeeffccaaaa8888, 0xffeeffccaaaaaa88]],
 [[0xffeeffccffeeffcc, 0xffeeffee00000000, 0xffeeffeeaaaaaaaa, 0xffeeffeeffaaffaa, 0xffeeffeeffeeffee, 0xfff00000fff00000, 0xfff0f0f0fff0f0f0, 0xfff0ff00fff0ff00], [0xfff0fff0f0f0f0f0, 0xfff0fff0fff0fff0, 0xfffcffccfffcffcc, 0xffff000000000000, 0xffff0000aaaa0000, 0xffff0000cccc0000, 0xffff0000f0f00000, 0xffff0000ffff0000], [0xffff8888ffff8888, 0xffffa0a0ffffa0a0, 0xffffaa00ffffaa00, 0xffffaaaaaaaaaaaa, 0xffffaaaaffff0000, 0xffffaaaaffffaaaa, 0xffffc0c0ffffc0c0, 0xffffcc00ffffcc00], [0xffffccccffff0000, 0xffffccccffffcccc, 0xffffeeeeffffeeee, 0xfffff000fffff000, 0xfffff0c0fffff0c0, 0xfffff0f0fffff0f0, 0xffffff00ffff0000, 0xffffff00ffffff00], [0xffffffaaffffffaa, 0xffffffcc00000000, 0xffffffccffff0000, 0xffffffccffffcccc, 0xffffffccffffffcc, 0xffffffeeffffaaaa, 0xffffffff00000000, 0xffffffff88880000], [0xffffffff88888888, 0xffffffffa0a00000, 0xffffffffa0a0a0a0, 0xffffffffaa000000, 0xffffffffaa00aa00, 0xffffffffaaaa0000, 0xffffffffaaaaaa00, 0xffffffffaaaaaaaa], [0xffffffffcccccccc, 0xfffffffff0f0f0f0, 0xffffffffff00ff00, 0xffffffffffff0000]]]
def F7 : Nat := 8
def b25 := o2 W F7 8 0x1ce39c738e71cf3c1ce39d33a670df1d4ce9bc738e734e69c73aa7ae0e74cec9c73ae758e39c03658e39d33a4f70eb1db6db6db6ea23d792cc4a0a18076f1c31c31c91e140c7187187187018e18e3c0c70c70c70c70c72472471e063b6db6db6db7511ebc966250364ee02c39c39c19c39c19c19c19c19c19c39c19c39c19c39c19c19c19c19e19c19e19c19c19e19c19e19c19c19c29c19c69c29c69c19c29c69c29e1c0670a71270670e70c70670e71272d019c49c0260c70671270c70a71a71276db6db6db6e9a423d792cc4a0a1c0c7f0e48e90e48f121238c38c39839238c3923923923b6db6db6db74d20bc966250364ee02238e18e18e18e18e19e18e18e18e18e18e19e18e19e18e18e48e48e49e18e09f0a8638639238638678c39239278638c38638638c3983923863867867af031c33c31c33c31c33c31c33c31c33db6db6db6dba68f5e4b31280b28702c9c70c70c74c70c74c70c70f031c1d0c70c70c78d031d31d11d11d11c31e1544744f0c744f44744f0c74c748748702f0c7487a50acae063a63a43d2818e98e88e05e18e98e18e18e18e18e98e18e98e18e18e98e88e18e90f4a063b6d9340039b6db6e9a3d85792cc4a0a1c0d4b0e30e30e30e30f320c3b48748748718789521d23c61da83a838278c3a83d4830ed21c13c61d61c61c61c61c61c61da438c3a83d4830e30ec61d8c3b187630ed8187690ec61da83ba900c3b18774d1ebc9662500230e055b8e18e18e18e18e19e18e18e18e18e18e19e18e19e18e18e48e18e48e09f0a8639239279238638678c38639238c38639238c3983b07923863867867af031c33c31c33c31c33c31c33c31c33db6db6db6dba68f5e4b31280a28702c9
def b53 := o2 W F7 8 0x907483a41c076027813c09e907027813c09e04f483a41d20e04f027a41d20e72013c09e907483a41d20e9074838483a41d2c483813c09e907483a41c6c027813db6db6db6db6e9a3de1792cc4a030a2009fa7827d03c83827c83c83d03c83c83c83804f04f90790756483c83c83d03d03b6db6db6db71ee6bc966250184ee02cb43943a43a4380cc09e50e50e50e50f52143b43a43a43b03943d0ac0e09ec0ec1e50ed0e50ed0e50e50e50e90f52143943943b43b03943943b43b43b70a1da1ca1c5c287134a1da1ca1da1da1c303b07943b07b6db6db6db74d1ef0bc96501850e06093c13e21c13c13c13e21e21e21e21c13c13e21e21d3910f10f10f10e013c13db6db6db6db8f78735e4b280c277016591c91c91c61c91c93c91c91c91c91c91c93c91c93c61c91c91c91c91d41ea4247247247247247187187247187307707707048e49e48e49e30eb0e48eb0e48e49e48e49edb6db6db6dd7c7af259894061438144e0e487483921e22121c60e3071838183981cc0e090e48759090e307243921c90e4872438e8487243921c036243921c90e013121c60e487243921c90e4872d090e487075b6db6db6db6e9a3d792cc4a06c30a200a568e28e28e28e28e49e28e48e48e28e28e68e48f48e28e28e28e28e28e28f520a38a39238c3ac38c38a38a38c38a39238c38a39a38a38a39a38a38a3ac38a39238a39a3b6db6db6db74d1ebc967e501850e050b239239238c39239279239239239239239279239278c3923923923923a83d4848e48e48e48eb0e30e48e48e30e30e48e30e60ee0ee0e091c93c91c93c61d61c91d61c91c93c91c93db6db6db6dba88f5e4b31280c28702ad
def q27 := o2 W F7 8 0x26038160380e016c1606db6dba68f695e4b3f312827800aedb6dba699695e4b3f28267005890748384c18911202a03d01e80f483a41d20e0541a241d20e56241d20e5a241d20e9072d101e80f029920e9074838d8907407a41d20e9074838483a41c36db6db6db6dd347b72f259f98941440132d83212801c01b6db6e9a663db9792cfca09e002464f70758758724f025961dc1c93c93c93c08e24f021961dc1dc1c93c93c07e01b961c93c93d61c05e58724f015961d61c93d23dc1cec01382c3978023007cb0e66927805c49e00f2c3802cb0e5e12793a49e00336db6db6db74d1ebc9662501852e0613239239238c39239239239239279239278c3923923923923a83d4848e48e48e48eb0e30e48e30f228c38c39238c3a839595202475875875e123ac39239279239278c3ac3923ac3923927923927b6db6db6db74d3ebc9662501850e05a911c61d11d11d11d13c61d11d11d11d13d11d11d11c13e2544744744f44744744744744f18718718744718744744750750f50f088e89e89e3d44744f18718f44744f44744f44f1ea23a27a23a27a23a27b6db6db6db74cbc968a62501850e05e14714714714714714714f14728714714f287147147147147147147607b1051c51da1ca1c51ca1c51ca1d23ca1ca1d41d43d43c0a3b43b43b7051da1c51c53c51c53c51c53c51c53ca1da1c51da1db6db6db6dba68f895e31280c28702d9
def D67 := o2 W F7 8 0x121d21e1a22a43c4890f02a07a07a43a43a4383826243a43a438f121d21d21c7881e81e90e90e121db6db6db6dbaf8f785e4b3f2827701ad81e607603981cc0e60730386a60703b8c0ec07303981cc0e06f018c607303981cc0e60706073038303981dc4303817c607603981cc0e6071b0c0edb6db6db6db74d1ebc967e625036510049fcc1a01ac124071b6db6e9a3e11792cc4a06c9e0026f3825038db6db8f815e4b31281b267007683cc1d81cc1cc1c0d630730730730702d8c1db6db6db6dba6995e4b3f281b2770100ce6db6dd34cc22f25940d9338030edb6e6605792ca06c958013614948505401240b02c6db6dba68f785e4b3f281b27800ae
def p93 := o2 W F7 8 0xc1cc1cc1d41c83c136307307607607307a1581d83d41cc1dc1cc1dc1cc1c6c30704b941c12630770760760f30760f3073077073070458c1d41c0fe30760730760f3073075073076073073077077070db6db6db6dd7c7af259f98941438172d0720f20f50750720f20f50750720f20f50720f50720f5075070db6db6db6dd7cfaf259f989413b809e670670670670670670670670672272271061139139d019c51c51c19db6db6db6dbaf8f5e4b393128277014b90e90e90e08f0380e243c4902a07a07a07a43a43821c90e81e90e90edb6db6db6dd7c7c22f25989413b80a6c522911e23820d21e83b6db6db6dc7c12f259894133005661c61c43c43c61c61e41c61c61c61ce830e30e010e187187030edb6db6db6dd7ccc7af259f9413b809e418581b6db75f331f08bc96504ce00ddb6db998f825e4b28256004d
def C56 := o2 W F7 8 0x19c19c19c19c19c59c19c19c19c19c19e19c19e19c19c19c59c19c59c19c59c19c59c19e19c19e19c19c49c49cc9cc9c033893c580ce24e44e24e64e64e7c06716706704b851c49cc9c19c51c19c89c51c49cc9c19c1761272276db6db6db6e9a3d792ce4c4a0a1c0cef1c31c31c91e140c7187187187018e18e3c0c70c70c70c70c72472471e063b6db6db6db74d1ebc966250364ee02c34e14e14e94e14e94e94e0b305383a14e1e053853853c5814e24e24e14e24f06853a17893a17893a17853a5385385385382ac14e14e94e14e14e24e85e90e09324385381dc90e14e94e24e81e14e90e6a36db6db6db74d1f08bc96625050e05e14e29c53cb0538a714e29c93d309392724f49c53ca714e0a70a714e29c53ca714e29c93d2714e073447047a13c4714e49e238a724edb6db6db71f02bc9662504ec04094e14e14e14e14e14e14e25e14e14e25e14e24e24e14e24f24e14e24f24e24f24e14e14e14e34e14e14e34e34e7c0a70a71a71a7014e0ab0538538938c3822c30e14e30e960d8029c61c0de029829c49c61db6db6db6dba6998f5e4b3f2828702f9ce0ce0a70338338f019c19c033833853853853833821c0e01ac0cedb6db6db6dd34cc7c22f259413b80a2e70ce29c538a70ce067020cdb6db6db7331f02bc96504cc01754e14e14e14e94e14e26853853853853c5814e94e24e24e14e24f06853893a17893a17853a53853a53853a5385389a14e2e053a53853a53a539f029d29c29d29d29cf814e85e24e85e90e07f243853818c14e90f4a168121c29d29c49d03db6db6db6dba68f785e4b3f28287035d
def E75 := o2 W F7 8 0x6db6dd34cb1af259894133802c63863863863923c2848e18e30e30e18e18eb40c70c70c76db6db6db6e9a3d792cc8a0349dc04971c31c31d13c31d13c31c3c0c7069831c31c31e150c744744744744f0c785511d13d13eb818e89e88e89e18e89e88e88e0cf063a0795818e89e81f42863a23a27a07863a27863a27863863863a27863a27863863a27a23a27863a07863b6db6db6db74d1ec8bc96625050e06ab9c19c19c19c19c19c19c19c19cb80ce0ce24e24e24e3c06783049c19c31c31c31c19db6db6db6dba68f625e4b31282770181e098261280e0071b6db6e9a663d91792cc4a09e0027b2732752752722f063949d89d89d89e89e8d62762f5273277273277273270618c9c17e52705b949cbc62762f62762f3273273270578c9d49c14652762762762f70704f9c1cc9c0f602b949d89d83dc1ee4013836db6db6db74d1ebc967e625052e060b2712712712722722712722722f22722f12712752712752712722f12722f12752712752712722f22722f12712712722f12712752712712722722f50704d941c49c83d41c49c89c83d41ea42d036db6db6db74d3ebc967e625050e05a19c69c19c69c19c19c19c19c19c1bc19c1bc19c1bc19c19c19c19e49c19e49c19c19e49c19e49c19c19c29c19c29c69c29e0d0670671270671a718706718707413c19c19c61c29c49db6db6db6dba69a8f5e4b312828702b1
def N13 := o2 W F7 8 0x3dc1c4a071b6db71ef0e6bc96501a4ce00fbee6db6dd3523c2f25940693380316db6e91cd792ca03495801371c31c31c31c91e140c74878870c70c72470c76db6db6db6e9a3d7964c4a0349dc04131c31c31c31c91e142471870c70c72472473a063b6db6db6db75f1ebc9662501a4ee021b8e18e18e18e48f0a1238c386386380c72471871872e36db6db6db74d1ebc9662461a4ee02398e18e18e18e48f0a1238638c38c38638639239239d031db6db6db6dba98f5e4b31280d2770125ce0ce0ce0ce3c0670670670670670670672e033833833837d060585c06783111c19c31c31c31c19c19db6db6db6dba68f635e4b312827701b8
def B91 := o2 W F7 8 0x63863c2888e88e18e30e50e50e031c31c7818e18e18e88e88e5c0c76db6db6db6e99792d14c4a0349dc05271c31c31c51c51e140c72872870c70c72e0638638638a38a397031db6db6db6dba68f895e31280d277014683c91c91d81c91c21624724730730730724706f891c91db6db6db6dba6995e4b31280d2770124878850d021602a068160580e0580e098db6db74d1ef0bc9662501a4f001c70729038db6db8f735e4b31280d2670075839b6db74d32f0bc96501a4ce00c7b6db99735e4b280d256004dff03ec48e48e48e48ec0e48e48e48e50e50e50e48e48e48e5c247072142e1239239239238f1b6db6db6dba68f785e4b280d2770198
def x58 := o2 W F7 8 0x63863863923c2818e30e30e30e031c31c7818e18e18e18e18e48e48e740c76db6db6db6eaa3d792cc4a06c9dc05870e1870c3861c30f08784394a187843861e10e3070c3861e12421c30e1870c3861c30f08784380c3861c3c0c3861c30e0e861c30e3070c3b6db6db6db6dd348c7af25989407944011be70e70670e70670670670670670e70670e70670e70670670670678670678670670678670678670670670a70671a70a71a70670a71a70a787019c29c49c19c39c31c19c39c31cb40670c707431c19c49c31c29c49db6db6db6dba6918f5e4b3128287030fc1d20e307483981e22241c60e307183a41d20e060e307097860e30718386a307183981c60e307183a4a3071838c1cc0e60731460edb6db6db6db74d1ebc9662501e1a510043f8e18e18e18e48f0a1238638c38c38638639239239d031db6db6db6dbaa8f5e4b31280d2770125c70c70c70c70c7093831c31c31c31c2460c708f831c2360c70c724724708b831c226081831c91c1e62470c7077861c1d61870d431c61c31d21c61cc1c91c31c3c07397818e4e063838c18e1e1238d80db1f031c1d6db6db6db6e9a3d792cc4a034a1c0c4b1c31c31c83e144870c71871870c70c71e06386386390790797031db6db6db6dba69f5e4b31280d2770146c70c70c714785031ca1c31c31c51db6db6db6dba69d8f5e31280d27700e0
def M39 := o2 W F7 8 0x61c61c61c61c61e2518748748748748f18789521d23c61d21cc1cc1c61d03e8518748748f30718718718718748748f48f060e30e30e1e0c383bc30e91e30e91e60ec1e30e91edb6db6db6dd7c7af25989407943814e61d09d09d09c61e2542742742742748f18789509d23d09d09d09cc1c61d09e8542742748f42718742742742742748f48f084e84e84e30e91e91e109c61c61c1d618748f42730718718748f48fae213b6db6db6db74d1ebc9662461e50e05cd870c3861c30e187843c21ca50c3c21c30f087183861c30f09210e1870c3861c30e210f08701870c38781870c3861c30e0e861c30e3070c3b6db6db6db6dd34ac7af25989407944011d60e907183a41cc0f11120e3071838c1c60e120e9070307183a4a3071838c1d20e90729460e60730398a3071838c1c27e1838c1c60e1a8c1c60e3073038c1c60e3072d060e3070a79b6db6db6db6e9a3d792cc4a06c3ca200ae71c31c31c31c91e142470c71871870c70c71e0638638639239238f031db6db6db6dba68f5e4b31280d2770152c70c70c70c70c789431c31c31c31d23c31e250c748f0c724724724724740fa1431c31d23c91c61d23c61c61c61c61c31cc1c91c31d23c31c31c31c31d23c31c91c31db6db6db6dba68f5e5431280f2870280c38c38c38c38c3c4a30e90e90e90e91e30f12a43a478c3a439839838c3a07d0a30e90e91e60e30e91e30e91e30e30e30e30e90e91e91e0c1c61c61c3c187097861d23c61d23cc1d83c61d23db6db6db6dbaa8f5e4b31280f28702cce71ce39c738e79e0e71ce99d3386f8ea674de39c739a734e39d53d7073a6764e39d73ac7ae0e709f9638e74ce93dc3ac76db6db6dbaa8f5e4b312828601e4
def D55 := o2 W F7 8 0xdb6dccc7bcaf259412b0026d0e50ec0ec0e17705bc50e50e50e50f42943b07b03b03b03b07943d0ac0ec1e81ec0ec1e50ec1e50ec1e50ec1e50e50e81e50ec1e50e50ec1ec0ec1ec1e0a1d83d83db850ec1e50e2e143840c81e4e143b07943b07943b07b079f1b6db6db6dba68f785e4b280f2870343b5b04c07c07c1301e03f01f01f01e03f01f01f01f01f01c0380ff407c07e03e0385cd80f80f80f80e9c6db6db6db6e3de1cd792ca03c9dc06eace88f1488f11e8903e83c4788f11e23c476db6db6db8f79785e4b2826600eac205ac0c41500380e0a80fb0380e36db6dd35247bc2f25940793c006afb82ce0e36db6e923dcd792ca03c99c01e76db7491ef2bc96504ac009b21d21d21d21e21e2548748748748748f88789521d23d21d21d21cc1cc1d03e8548748748f48748f88748748748748748f48730748748748f487887487079921d23d21cc1d21d23db6db6db6dba68f5e5931280f28702a9
def p87 := o2 W F7 8 0xa1ca1d21d21d21d23ca1e25287287287894a1d21d21e41ca1d21d23d41d03e8528728748f28748f28728748748f28728728750728728748f48f6e143a479438b850e11b143a47943a47a83a87943a47b6db6db6db74d1f12bc62501e50e05d7838c1c41e307107c81e40e528c1e40e3079038c1c60e3070187481c60e3071838c1c60f20790381838c1c60e360c1c60e3071b060e30725460e307183845c0cf0c1c60e3070f060edb6db6db6db74d331ebc9662501e510057983c41c60f107303981c4446038c1c60e307183c41e20e528c1c60e307183c41e20e060e3071838c1c6c1838c1c60e360c1c60e3073038c1c60e3071b060e307075b6db6db6db6e9a3d792cc4b4a03ca200a0e03d01e80f0c784286480a80f407c05407a03ca5407a03d01e80f407861c29101e80f080f40798a80f407a03d01e80f40792a80f407a03c203d01e80f407a5880f058113203d01e56203d01e0ea03d01e80f1b101e80f27101e80f135b6db6db6db6e9a3de1792cc4a03ca200d722488789221e21e21c306a0780f887a07887887887887016043d10f10e18b443c43c43d03d03b6db6db6db71ee6bc9662501e4ee033b148a44788e17f487a0f11e23b6db6db6dc7bcaf259894133006160c320190c400e0382a042c0e038db6db74d331ef0bc96501e4f001a50705fcdb6db998f735e4b280f2670071
def S10 := o2 W F7 8 0x123d23d23d23c3760d9923d23d23d23c3560d3834648f0cf923d23d83c3360cb83260bd923d23c2c660f48f0af923c2b60ab82a648f48f48f2742960c1e91e91e5e051c14324799a13b04dc13304ac91e0d7247978c1e76247800cdb6db6db6dd347af2598940794b81a161c30e1870c3861c30e210f08729430f08784394a187843883c30e20f0c3c24843861c30e1870c3861c30f08784380c3861c3c0c3861c30e1e061c30e1b7061c30e1e061c30e127061c30e20f0c3b6db6db6db6dd34fc7af25989407944017663863863863983c2890e18e30e30e18e18e3c0c70c70c71e0638638639839838f031db6db6db6dba68f5e4b31280e277017fc38c38c38c3a43a43a43a478c3c4a90e91e30e90e90e41e30e81f428c3a43a479078c3a478c3a478c38c38c38c3a43a47a47820f18718748f48f5e0c3a478c387830e1af0c3a478c3a4790795830e91edb6db6db6dd34faf259894079438176e3863863907c2890e18e30e30e18e18e3c0c70c70c720f20f2e063b6db6db6db74d3ebc9662501c4ee028d43943943943943943943947943a43c4a50e50e50e50e51e60ea0e90e41f22943943947943947943947943a43943943943983943943947943a43943848c50e51e50e60e50edb6db6db6dd34ec7af189407943814950e2871438a1e10f08710871438a1c50e2873038a1e22421cc0e2871438a1c50e287843c21c0a1c50ea60a1c50e28707450e287143a38287143847c2871438a1c50e8e0a1c50e14f181c50edb6db6db6db74d1ebc968a62501e51005ad8718718718718718f18718718728789461c61c61c43e2518718718f50760728718718f18718f18718718718f18f050ec60c3a838c38c38c78c78f461c63c61c63c61c63ca1d1c18708f941d43c61c63db6db6db6dba65e4b4531280f28702ed
def T52 := o2 W F7 8 0x63863863983c2818e30e30e30e031c31c7818e18e18e18e18e60e60e3c0c76db6db6db6e9a3d7940c4a06c9dc05879c738e71ce39e7839c73a674cf19e3a99d378e71ce69cd38e754f5c1ce99d938e75ceb1c73875cb1c73a6749e69d63b6db6db6dd347af259b9414300ede3863863983c2818e30e30e30e061c31c31c7818e18e18e18e18e60e60e3c0c76db6db6db6e9a3d792cdca06c9dc05b633a33a33a33c33c3a8ce8ce8de8ce8de8ce8df0ce1cf43a1cb233a37a33a37a33a33a33c33c3a8ce8de8ce8cec4f44f44e85f46a33a33a37b13b17a33b13a33a37a27d13871c89e8ce89f46852c189c8bdb6db6db6dba68f5e544b312829702f6ce0de0ce0de0ce0ce0cf0ce0cf0ce0ce0de0ce0de0cf0ce0cf0ce0ce0ce0cf0ce0cf0ce0cf0ce0ce0cf0ce0cf0ce0ce44e44f44e0cf0ce44f86033913d13833c33833913833837863913d13833870c18e0ce44f44e0ce0bb033863913913b6db6db6db74d1ebca296625050e06bf672ce59cb3c678e9672ce59cb396f2ce59e33c74b3b2725f2d2cf89e3396764e59cb79c738e59f13870c59ca7b2738edb6db6db74cbca296625050c03b9087443a21d10f087843870c887443c21d10f407a08887603a21d10f0878438443a21c221d10e8e221d10e887443a21d80ec0733110edb6db6db6db74d1ebca89662503651004518e18e18f0a2238638c38c38c380c70c72e063863863863863a23a239b031db6db6db6dba65e514b31281b2770161
def M70 := o2 W F7 8 0x39c738e71ce39e7839c73a674cf19e3a99d378e71ce69cd38e754f5c1ce99d938e75ceb1c7387ecb1c73a6749ea9d63b6db6db6dd647af25989414300ede3863863923c2818e30e30e30e031c31c7818e18e18e18e18e48e48e3c0c76db6db6db6eb23d792cc4a06c9dc05873873833873833873833873833833833873833873833873833873833833833c33833c33833c33833c33833c338338338538338d38338738338d3833873853c380ce0ce24e0ce1ce18e0ce1ce0ce1f303387383387bc18e0ce0ce18e14e24edb6db6db6dd34947af25989414381afe3863863983c2818e30e30e30e061c61c31c31c7818e18e18e3c0c70c70c70c70c73073071e063b6db6db6db74d1ebc966250424ee034d8e18e18e60f0a0638c38c38638638f031c31c31c31c31cc1cc1c7818edb6db6db6dd3492f2598940d93b80a9738e71ce39c73cf0738e74ce99e33c7533a6f1ce39cd39a71cea9eb839d33b271ceb9d638e70f39638e74ce93cd3ac76db6db6dba6925e4b312828601dbc70c70c730785031c61c61c61c0c38c38638638f031c31c31c31c31cc1cc1c7818edb6db6db6dd3492f2598941093b80bcf38e71ce39c73cf0738e74ce99e33c7533a6f1ce39cd39a71cea9eb839d33b271ceb9d638e70ef9638e74ce93cd3ac76db6db6dba68f5e50312828601db
def L12 := o2 W F7 8 0x31c31c31d6818e18e21b06386380c71471470c70c7850643a081c18e18e18e18e28e18edb6db6db6dd35247bc25940993b80c3d1ca3c5040610b8638c718e51c63b6db6db6dd247b9a5940993300686db6e923e092ca04c95801370e1870c3981e12484107830e3071838c1c0c1c60e060e1870c38e81870c3861c740c3861c30e6073039681870c3861c3f60c3861c30e1ef061c30e1870ef830e607303875c1870c3861c3e60c3861c3c6db6db6db6dba68f5e4b31281b1328802fe82c20714394398398398383072872873a143869121d0a1ca1ca1ca1ca1ca1ca1ca1ca1ca1ca1c78db6db6db6dd347bc25940d8993b80d4c0603452071b6db71ef0e6965036264ce0105019b6db74d48f0965036264ce00c9b6dba4734b281b13256004d
def U88 := o2 W F7 8 0xc3861c30e1870d430e1870c3a21c30e8870c388ec077061e12061c30e1870c380c3861c061c30e9a061c30e187443861c92424a5030edb6db6db6db74d1edcbc966250365100457a01ac1b6db6e9a65b9792cc4a06c9e001ef8e38e38e38e38f3a0e38e3a63a63c63c6a98e99e38e38ea8e2330e3aa3d6822f08ac38e98e89e38eb8eb0e38e2132c39e87a04c748f5475871c75c75c70ff871d71c71c3ee9d03d61c75c74c74cf4cf0f1871d71d51cecad03b61c75c76db6db6db6e9a3d792cc4a04ca5c0d631c18e0c7063831c18e0c7063831c28e1470a380a3851e34063831c60e3072d060f0502a00a3831c18e36031c18e0c71b018e0c70f018e0c71b018e0c7063a580c70a3851c3c063b6db6db6db6dd34cc7af25989409944015bd1c51c51c51d51c51c51c51d11c51e11e151474471475471475471471d051c7414744f44744f14754744714730714754730744730714754730770714754714714795051d51d11d13c51d51c51d51c51d51d51c36db6db6db74d1ef09662502650e060dc738e71d63889c21f1c738ed1da3d47aab4749e71de3b8738e20f2c770ed1d879c778e71ce3dd0e3bc768ed3ce3bc76db6db6dba68f784b281328601d9c710d8638c718e31ca3c546394789e51e238c7105863c8790e22344728f81c63cd063cc718f31c6394789e31e63b6db6db6dc7bc39a5940993b00e6c2e90f4481f21e4921e83c876db6db6db8f82784b281326600bf
def z81 := o2 W F7 8 0xe098260381b6db6e9a5a3db9792cc4a09e0022b1c31c31d31c31d31c31c3c0c712b831c31d31c31e340c70c74474470c785511d13c31d13d11d13c31d31c31d21c4a60c7487049831d31d21e940c744740f0c70c70c74c74c7088e18e90e18edb6db6db6dd7c7b72f2598941438167e70670670670670670670670671271271273a033c1818e18e0cedb6db6db6dd7c7b32f25989413b809e704c130021c1b6db6ebe663db9792cc4a09e002471c31c31d31c31c31c31c4960c70c70c78d031c31d11d11c31e154470c744f44744f0c74c70c7447123831d21c31d21e940c74476070c70c70c70c74c74470c74870c76db6db6db6e9a3db9792cc48ca1c0a133833833833833833893893c1818e18edb6db6db6dd347b32f25989193b8075cc13036db6dd34cc7b72f25989193c003c63831c18e0c7063831c3c063831cb4063831c18e0e831c18e0c70f018f047063831e08e0c7823831c09e0c706382c063c14063831c18e0c700c706386db6db6db6dba6958f6e5e4b3128288025b
def u59 := o2 W F7 8 0x27703826f423c23c23c23c2908f82407e03e03e03c23c23c23c23c23c2386db6db6db6e3de1cdb9792ca09dc05722827700705413581c13036db6dd35247bc372f259413c005bcce0db6dba48f736e5e4b2826700679bc26b1139138390617089c89c89c89c89c89c7844e44e44e44e44e44e48e48e48e48e44e44edb6db6db6dd347bc332f259413b80cecce0e071b6db71ef0e6ccbc96504ce00ed339b6db74d48f0ccbc96504ce00c9b6dba473665e4b28256004d80f40788c11901602a03d01e80f407a03d01e80f23501e80f407a03c203d01e25f034407a03c8d407a03c1d407a03d01e80f407a03c203d01e80f6db6db6db6dba68f6e5e4b312a282880250
def Y41 := o2 W F7 8 0x2280e0682600701c0db6db74d491edcbc9662504f0014b4b84c0b01c0b05160704c00e36db6dd347bc332f25989413c006350e0e36db6e3dcd99792cc4a099c01b68f12801c150516070540db6db74d331ef0dcbc96504f0016b43836db6e663dcdb9792ca099c019e8736db6e9a65e199792ca099c01936db732e6ccbc96504ac009b23923923a2389fc27b123923b23923b239238b848e27322393848ec8e48e48e48f4a123b23923a23b03923d0ac0e81ec0ec1e48ec1ec0ec1e48ec8e48ec8e48ec8e48e48e88e48ec8e48ec8ec8e181c91db6db6db6dba68f786e5e4b2828702f5
def n36 := o2 W F7 8 0x2af071b6db71f02ccbc9662504ce00db5b89400e0acc1b6db6e9a663e11b9792ca09e0025eaf06db6dccc7c0b72f25941338033d5e6db6dd34cc2332f259413380326db6e660599792ca095801362722722718722722f22722722722722722f22722f187227227227227507a9089c89c89c89d61c89d61c89c8bc89c8bc61d61c89d61c89c8bc89c8bc89d61c61c89c89c61c61c89c61cc1dc1c89c61d61c89d61db6db6db6dba68f5e4b312c28287030a887443a21c54614f81a221d10e0b0536443a21cac443a21cb484888780a80f407a03d01e80f443a21d10e293094443a21c9c443a21cd4443a21c203d01e887443a21d10e88727110e8870887443b6db6db6db6dd347bc372f2598941440174d8297423c23c290a423c23c23c238a3d10f10f10f10f01f08f08f08f08e1b6db6db6db8f736e5e4b3128277015b
def o31 := o2 W F7 8 0x36db6e9a66259978c4a099c01638db6db74d331edc968062504f000d3304c169836db6dd34cc7b72f25979413c00437036db6e9a663e0d792ca099c01870e1870c3861c8d0c3861c30f0870c3c21c30f0901280981878481870c3861c30e5a061c30e0e861c30f0870c3861c30e1870c3861c061c30edb6db6db6db74d1edcbc96625a50510048310e8874438b1c0541a221d10e0b058684901501e80f407a03d01e88715d910e88735110e80f443a21d10e88708876db6db6db6dba68f846e5e4b312828801edb057e8478478521484784784784715ba21e21e21e03e11e11e11e11c36db6db6db71f02dcbc9662504ee029f5f81c15981c6db6dba68f84665e4b31282780091
def e98 := o2 W F7 8 0x342280702601c02a0e84c0685a01c0982fb0bdc29f03417988a0bac2e704c0982e30b6c2d711402a05760580ab04c14984a612380a83411d82602c005336db6db6db6dd34cc7b72f2598941440131f05660db6db74d32dcccbc9662504f000f5305de12712716f849c49c49c5161271871871271876db6db6db6e9a6599792cc4a09dc045f417781c1300070340db6db74d3f32dcbc9662504f00153b6db74d32d2bc9662504ce00b1181a038260981b6db6e9a3db9792d1cc4a09e0025f84601301c0db6db74d32dcbc968a62504f0011bc1505be00e06db6dba6998f896e5e31282780091
def N75 := o2 W F7 8 0xe1181a1180e00db6db74cdcbcb0968a62504f0012f139139138a3913c2a44e44e44e44e89e44f0aa23a278a3913a27913a2791387844e3170a3a278a3a27913913913913a07d0a44e44e89e44e44e36113a27913a278a3a279139138a38a3a23a278a38a3a278a3a27907913b6db6db6db74d1ebc9686625050e06519c19c19c19c19c19c19c19c89e0c2272272271e0338338a39138a3833b6db6db6db74d1ebc968262504ee02a923923923a23a23923c2a48ec8e48ec8e48e2e1238c3c88e89e48e89e48e48e48f4a123923a238b8c48e88e81ec0e66123b23b03d8848e48ec8e48ec8e48e48e88e48e89e48ec8ec8e181c91db6db6db6dba68f896e5e312828702cdce0ce0ce0ce0ce0ce0ce0ce2df4181617019e0c0672472472470676db6db6db6e9a3e259978c4a09dc051a8e28e28e28ea8e28e28e28e88e88e28f0aa23a278a38a38a38a3ca828e28e88e2db0a3a8399828e88e81ea0f520a38a3aa38a3aa38a38a3a238a38a38a3aa3a838a3b6db6db6db74d1edc9680625050e050310e887443b1813046221e12424443a21d10e887483a41c0b5c907483a41d01e05510e8874438c0c887443998887443a21d10e887443a21d10e110e8876db6db6db6dba68f6e5e4b312f28288026188e88e88eac0701c44785214447447447447169921d21d21d03d11d11d11db6db6db6dba68f835e4b31282770160
def e24 := o2 W F7 8 0x8a0381a0cec01c072240db6db74d493edcbc9662504f00167b6db74d48d2bc9662504ce00b18e18e18e031c91c31c4c0c785031c31c31c31c428db6db6db6dd34fb72f25989093b808951c28e1470a3851c28e8e051c28e32f051c28f0478238823851e08e1470a3851c28e14713428e14718b828e147173828e23028f09208e32b051c28e1470a3851c28e14701470a3b6db6db6db6dd347b72f25a29894144015a6706706706706706700ce0ce0ce0ce9c0670672272272e033c1844e44e0ce18e18e0ce28edb6db6db6dd3332f25a2989413b80c8460680e09801c0db6db74d1edcbcb09662504f001358e19e18e19e18e18e18e18e18e19e18e19e18e19e18e19e18e18e28e468638c8c28f0a86386386384785a18e19e11f0a8638638678478c7c28e18e19e18e19e18e19e19e031c31c51c31c23c31db6db6db6dba66e5e4b45312828702d9ce0ce0ce0ce0ce0cf06213a13a13a1397019c19c51c91c51c19db6db6db6dba65e4b45413128277013c
def i46 := o2 W F7 8 0x63831c18e0c707418e0c7063831c18e0c7423831d08e0c7423831c5f6161818f050925280c78280c7063831c18e0c7063831c36db6db6db6dd347b7332f2598941440108670670670f019c9c0670670671a5819c19c69e0670f019c19c19c19c65e06727019c62e067187819c19c49c49c5ee0671271ab86c3e03383a29b09cc0ce24e24e0ce257063892c18e0e8338639680ce0bb063833a238638c3893b6db6db6db74d1eccbc96625050e067d4e14e14e44f06113853853853853913853863863863853b6db6db6db74d1ef6ccbc96504ee02518e0c7063831c18e0c7063831c3c063831c69e063831c3c063831c696063831c411c18f047063c11c18f0470638a7c0c7179818e0b018f05018e0c7063831c18e1e031c18e0c706386db6db6db6dba69f8f6e5e4b312828802bdce0ce0ce0ce3c067067067067067067067067177a0c0b0b80cf06033863863863833833b6db6db6db74d1ed2bc9662504ee03179c19c19c19c19c19c19c19c49c49c49cb80cf06033863893863833b6db6db6db74d3eccbc9662504ee02918e18e18e98e18e98e18e1e0638d0c18e18e18e88e88e18f0aa23a27863a27a23a27863a63863a238cfc18e90e56063a63a43d2818e88e81e18e98e18e98e18e18e337063a63a6384470c74870c76db6db6db6e9a7db9792cc4a0a1c0b6f38338338338338338338ced060585c06783019c31c31c31c19c19db6db6db6dba69f695e4b31282770146
def E73 := o2 W F7 8 0x338670ce19c33cd0338670ce19c33c5433a4f0ce19c939270cea1ea819c9392718e19c6386748e31cc39276db6db6dbaf8f5e4b3c2827601b6c70c70c724785031c61c61c61c063863ad031c31c31c31c31db6db6db6dba68f5e4b3c281b2770134c3861c30e4878481871838c1c60e030e1870d430e1870c3861c30e4872438e81870c38dcc1870c3861c30e1876db6db6db6dba68f5e4b31281b0b28801e0c70c70c724785031c61c61c61c0638638f031c31c31c31c31c91c91c7818edb6db6db6dd3c7af2598940d93b80b0cc74c74c72f131c6d61b386c61af86b64c74c71a9868e4c74c744f44f199864e44f27513c63644f189931c6164c718385fe167859605b931c55615385064c744f131931c4b64c7127848611f931cbc2f0227a27815c98edb6db6db6dd347b72f25989414b819249c49c49c3c1275274274c74271278d109d09d31d09d31c49c49c49c49e4c1275271275271275274274c712712752712712712752712752712742f1271271270c74c74271270c70c74c74274c70c74271270c71271276db6db6db6e9a3dad792cc4a0a1c0c771c18e0c7063831c18e0e831e08e0c7063c11c18f047063813c18e0c70580c78280c7063831c18e0c70db6db6db6db74d411edcbc966250510038b9c39c19c39c19c19c19c19c19c39c19c19c19c19e19c19e19c19c19e19c19e19c19c19c29c19c1bc29c4bc19c29c4bc29e1c0670a71270670e70c70670c707431c19c49c31c29c49db6db6db6dba6a08f5e4b312828702b1
def V45 := o2 W F7 8 0x18e18e18e48f0a0c38c380c70c70c70c76db6db6db6ebe3d792cf0a06c9dc03bf1c31c31c91e14187187018e18e031c31c61c61cb8db6db6db6dd347af259e118d93b8089e3863863923c2818e30e30e30e031c31c31c31db6db6db6dbad8f5e4b3c281b2770107ce19c338670cf340ce19c338670cf150ce93c3386724e49c33a87aa06724e49c33ac718eb1c6386718e19d238c730e49db6db6db6eb63d792cf0a09d8078b38338338338f019c19c19c19c19c19c19c19c7168302c2e033c180ce0ce18e18e18e0ce0cedb6db6db6dd347b4af259e1413b80cbedb6dd34cb4af259e14133802c63863863863923c2848e18e30e30e18e18eb40c70c70c76db6db6db6e9a3d792cf0a0349dc04979c738e71ce39e7839d33a674cf19e3a99d378e71ce69cd38e754f5c1cec9d93ac71bf9639a71bd9638e764e93cd3ac76db6db6dba68f5e4b3c2828601de
def P73 := o2 W F7 8 0x1dd8851db85401a2481636db6dd347c02f259e140d93c00597660a46db6dc7be2f259e140d93380387666db6dd34cc02f25940d93380326db6e65f1792ca06c9580137ab0e9c48e48e48e48e48e48e50e50e50e0a1c91c91c91da848e48e48e48e3c2472476db6db6db6e9a3e01792ca06c9dc0603a304a071b6db71f00f8bc9650364ce00f3d19b6db74d4900bc9650364ce00c9b6dba47c5e4b281b256004d
def a56 := o2 W F7 8 0x3db36db6e9a65e1792ca06c99c01936db732e6bc9650364ac009b305de0b01c0707160b01c6db6dba68f695e4b3c312827800b9c70c70c70c70c71e7831c31c31c31c31c7960c71e3831c31c91c91c7860c71df875e0c72472470c71cf861c7361871b035030e18e90e30e60e48e18e5a0e5c393063a3818e38f06387818e4e0638e1cdb6db6db6dd347af259e140d9438174e3863907c2818e30e30e18e18eb40c70c70c70c70c76db6db6db6e9a7d792cf0a06c9dc04671c31e144474470c7187287287018e18e350c70c70c70c70c71e063863863a7031db6db6db6dba65e4b453c281b2770176c70c790785031ca1ca1ca1c063863b5031c31c31c31c31db6db6db6dba68f895e3c281b277012883c91d81c91c76e2473073073072471c5891db6db6db6dba6995e4b3c281b2770100
def K47 := o2 W F7 8 0x63863863923c2818e30e30e30e031c31c7818e18e18e18e18e48e48e740c76db6db6db6ea63d792cc4a06c9dc05871c31c31c91e140c7187187187018e18eb40c70c70c70c70c72472471e063b6db6db6db74d1ebc966450364ee02c303c88ec07223911c88e4471f9888e3ef111c88e447223911c88e4471e1888e3e7111c88e447223981cc0e6070607223981c88e447223b884471eb888e447223911c88e1e36db6db6db6dd347af259e18940d944014f41e48ec0e48e3df1239839839839238bbc48e48e48edb6db6db6dd34caf2598940d93b808c7d621476e01a248160380e36db6dd347c02f2598940d93c005e7660a40e36db6e3df1792cc4a06c99c01e7e310a3df4282a0a802c4902c0702c6db6dba68f785e4b3c281b27800daf6c148db6db8f735e4b3c281b2670070
def j71 := o2 W F7 8 0x6db6e91cd2ca06c4895801371c31c31c91e140c7187187187018e18e3c0c70c70c70c70c72472471e063b6db6db6db7571ebc966250364ee02c38e18e18e48f0a0638c38c38c380c70c71e0638638638638639239238f031db6db6db6dba68f5e4f31281b2770161c70c70c724785031c61c61c61c0638638f031c31c31c31c31c91c91c7818edb6db6db6dd347af259b140d93b80b0e3831c18e0c7063831c386063831c18e0c789418e447828447223831d10f0878438443a21d10e0c7063a380c7063831c18e0c7201888e44733018edb6db6db6db74d1ebca69662503651004a5870c3861c30e4878484870c38c1c60e30701870c3901c1870c3861c30e187201890e4871c3830e1870c38ffc1870c3861c90e4871fd830edb6db6db6db74d1ebc966250361a51004718e18e18e18e48f0a1238638c38c38638639239239d031db6db6db6dbad8f5e4b31280d2770125c70c70c70c724785031c31c61c31c31c91db6db6db6dba68f5e5331280d27700f8
def o45 := o2 W F7 8 0xce0ce0ce0ce3c06706706706706706706706706721da0c292a80cf06063863833833b6db6db6db75f1ed2bc9662504ee02ffb6db75f32d2bc9662504ce00b19c19c19c19c19c19c19c19c19c8668320c0c70c76db6db6db6e9a3da5792cc48c9dc043f6db6e9a65a5792cc48c99c01630e1870c3921e12424215830e3071838c1c061c30e3a061c30e1871d030e187243921c740c3861c30e41b061c30e18720b830e487243904c1876db6db6db6dba68f5e4b31281b12288024684e2118a1ca1cc1cc1cc1c1839439439d0a1c34890e850e50e50e50e50e50edb6db6db6dd347bc25940d8913b80b2c1f01a291b6db71ef0e6965036244ce00f507cdb6dba6a4784b281b122670065
def a69 := o2 W F7 8 0x8b66db6dd34cbc34af25941338032edb6e65cda5792ca0958013629889e2272272272272e1138390617089c89c89c89c89c89c89c89c89c91c91c91c91c89c89db6db6db6dba68f78695e4b28277019e8960e071b6db71ef0e6d2bc96504ce00ef12cdb6dba6a478695e4b282670065db6dd239b4af259412b0026c609808861301c6db6dba68f695e4b312a28278009bdb6dba696695e4b31282670058
def h58 := o2 W F7 8 0x8f66db6dd34cc034af25941338032edb6e65f1a5792ca095801363988de2272272272272e113913913913913913913913913923923923923913913b6db6db6db74d1f00d2bc96504ee02eb1ac1c6db6dc7c03e34af2594133803746b36db6e9a9201a5792ca099c01976db748f8d2bc96504ac009b18c33b0581603845f038260071b6db6e9a3de1a5792cc4a09e0032ec22d838db6db8f73695e4b31282670076
def m10 := o2 W F7 8 0xe09809160b2142901c6db6dba68f695e4b312f2827800ace0380e0980e000e36db6dd34cc7b4af25989413c0050e7613067613092613091e13091623f81c22f887621981c1902c02d9b6db6db6dba699695e4b31282770147db6dba6695e4b4731282670058db6dba69989695e31282670058db6dba699695e4b2f28267005890619d82c23f81c071b6db6e9a3e01a5792cc4a09e002aac23d838db6db8f7c695e4b31282670076
def u10 := o2 W F7 8 0x1b6db75b32d2bc9662504ce00b19c19c19c3c06727019c3c1a1a780ce4b70338338338d0c0ce5a03383383383392cc0ce4e03392ac0ce4a7033928c0ce49f126c497033921c4771595c0670748ce22b819d11c88e06721f831c86e0c707419c31cb40670f9831c19c3c4470c702f831db6db6db6dba68f695e4b31282870381ce0ce0ce0ce0ce0ce0ce0ce0ce24e24e24e3c06783019c31c31c31c19db6db6db6dba68f665e4b31282770154ce0ce0ce0ce019c19c19c19c19d380ce0ce0cf060591c06783031c95e0670c70c70670671476db6db6db6e99a5792d14c4a09dc066b6db6e99a579612cc4a099c016338338338338338338338338f019c19c19c89e0c2272272271e0338338a39138a3833b6db6db6db74d1ebc968462504ee03039c19c19c19c19cb80ce0ce0ce0ce0ce48f418161b019e0c0672472472470670676db6db6db6e9a3e25a578c4a09dc05cf3833833833833833919060586c83019c51c51c51c19db6db6db6dba68f694b403128277011e
def q32 := o2 W F7 8 0x39c738e71ce39e7839c73a674ce1be3a99d378e71ce69cd38e754f5c1ce99d938e75ceb1eb839c9b658e39d33a4f70eb1db6db6db6eb63d792cc4a0a1807931c31c31c91e140c7187187187018e18e18e18e48e48e740c76db6db6db6eb63d792cc4a06c9dc04d30e1870c3921e12061c60e30718380c3861c740c3861c30e187243921d540c3861c30e1870c3921c90e4d3061db6db6db6db6e9a3d792cc4a06c64a2007831c31c31c91e140c7187187187018e18e3c0c70c70c70c70c72472471e063b6db6db6db74d1ebc967650364ee02c38e0c7063831c996063831c18e0c7063831c18e0c7263a0a0fbc3af031e0a031c30e1870c380c3831c18e0c7063930c0c7063831c3c063831c7ae82838f031db6db6db6db6e9a3da5792cc4a06ca2009cf1c31c83e140c71871870c70c71e06386386386386390790797031db6db6db6dba69f5e4b31281b2770146851db897e038b36db6dd34cb4af2598940d93c004ce70670670671e03383383383383383383383383392fd061495406783019c31c31c31c19c19db6db6db6dbad8f695e4b31282770197
def P48 := o2 W F7 8 0x9f66db6dd6ccbc2f25940d9338032edb6e65d1792ca06c95801367989de247247247247247247247287287287050e48e4a429542472472472471e123923b6db6db6db75b1ef0bc9650364ee03133ac038940e36db6e3de1d1792ca06c99c020e759b6db75b48f0bc9650364ce00cbb6dba4745e4b281b256004dc70c70c724785061c61c0638638638639239239d031db6db6db6dbaf8f5e4b31281b277011cc70c70c724785061c61c0638638638639239239d031db6db6db6dbad8f5e4b31271b277011c
def p10 := o2 W F7 8 0x63863863923c2818e30e30e30e031c31c7818e18e18e18e18e48e48e3c0c76db6db6db6e9a3d792cc49c6c9dc05871c31c31c31c31ca2e0c70c70c70c70c7289831ca1e0c70c7247247285831ca0e27b831c91c91c31c9ce187271861c3c0d40c3863a438c3983923863930c18e1e06393818e4071239c83970e4c18e0eb6db6db6db75b1ebc9662503650e05d38e18e18e41f0a0638c38c3863863863863907907d5031db6db6db6dbad9f5e4b31281b2770125c70c785111d11c31c61ca1ca1c06386386386380c70c70c78e063a23a2395431db6db6db6dbad5e4b4531281b2770170c70c790785031ca1ca1ca1c063863863863a83a83d9031db6db6db6dbad8f895e31281b277012883c91d81c91c9fe24730730730725f891c91c91db6db6db6dbad995e4b31281b277010ca062149fe00342901c0b094131b6db6eb63de1792cc4a06c9e0032a7d829038db6db8f745e4b31281b267007a
def H24 := o2 W F7 8 0x14ec537123923923923923943943828724724710a1239239239439439b1b6db6db6dba68f785e4b231b2770155a660118db6db8f78735e4b231b2670074a666db6dd3523c2f25918d9338032edb6e91cd792c8c6c95801370e1870c3861c30e1870c3861e10e187843861e10e3070c38c1c30f09030e1870f030e1870c3c21c30e3070c3861c30e1e061c30e187843861c60e3070f030edb6db6db6db74d2b1ebc9662503651004eb9c19c39c19c19c19c19c19c19c19c19c19c19c19c19c19c19c19e19c19c19c29c19c29c19c29c29e1c0670a71270670e70c70c70671270c70a71a71276db6db6db6e9a563d792cc46ca1c094f1c31c31c31c31c33c31c31c31c31c31c33c31c33c31c31c91c31c33c91c13e150c70c72470c70cf1871870c70c71873072470c70cf0c70c70cf0c70c70c70cf24724f0c70cf6db6db6db6e9a55792cc4a06ca1c0a731c18e0c7063831c18e0c7063831c18e0c7063831c18e0c7063891c18e247123c14063861c30e51f031c30e1870f030e18700c70638780c7063831c18e2471238e80c76db6db6db6dbada68f5e4b31281b2880292
def a47 := o2 W F7 8 0x18e18e41f0a0c386386380c70c720f1871872e36db6db6db74d3ebc966246364ee02098e18f0a223a2394394380c70c7018e18e18e18e18e88e30e30f1c6db6db6db6e99792d14c48c6c9dc050f1c31e41e14287287018e18e031c31d41ca1ca1cd8db6db6db6dd347c4af18918d93b8089c1e48ec0e48e54718398392390cc48e48e60edb6db6db6dd34caf2598918d93b808054b10a54700260251b6db6e9a3de1792cc48c6c9e00296a1804a36db6e3dcd792cc48c6c99c01d2a19b6db74d32f0bc9646364ce00cbb6db99735e4b231b256004d
def l61 := o2 W F7 8 0xaf66db6dd7ccbc2f25940d9338032edb6e65d5792ca06c9580136b98ade247247247247247247287287050e48e4a429542472472472471e123923b6db6db6db75f1ef0bc9650364ee02e35ac038940e36db6e3de1d5792ca06c99c020eb59b6db75f48f0bc9650364ce00cbb6dba4755e4b281b256004dc1c60e907303c441838c1c0c1c60e060e3074838c1cc0e3071838c1c351838c1c60e907183981c60e3071838e83071838c1d20e307303981ce41838c1c60e5a0c1c60e4e36db6db6db6dd347af259894118d944014ee3863863863863957c18e18e18e18e18e55b063955c18e18e48e48e553063953c53f0639239238c38781a80c71870c74871873072470c70f06c018e18e43706386386383ac48e39b0638c396851f57031db6db6db6dba68f5e4b31231b28702f3
def p23 := o2 W F7 8 0x63831c18e0c7063831c18e0c7063831c18e0c7063831c18e0c7123831c48e2478281870c380c3861c031c18e1e031c18e1e031c18e0c7063891c48e3a031db6db6db6db6ebe9a3d792cc4a06ca2009b71c31c31c31c31cb2e0c70c70c70c70c72c9831cb1e0c70c72472472c5831cb0e2bb831c91c91c61c3c0d40c3863a438c398392386390fc18e1e06393818e0ef1239c839f0dfc18e0eb6db6db6db75f1ebc9662503650e056b8e18e18e41f0a0c3863863863863907907d5031db6db6db6dbaf9f5e4b31281b277010dc70c785111d11ca1ca1c06386386386380c70c70c78e063a23a2395431db6db6db6dbaf5e4b4531281b2770158c70c7907850a1ca1c063863863863a83a83d9031db6db6db6dbaf8f895e31281b277011083c91d81c91cafe30730721d891c91c91db6db6db6dbaf995e4b31281b27700f4b06214afe00342901c0b094131b6db6ebe3de1792cc4a06c9e0032abd829038db6db8f755e4b31281b267007a
def n99 := o2 W F7 8 0xc70c70c724785031c61c61c31c31c7818e18e18e18e18e48e48e3c0c76db6db6db6e9a3d792cc4a0409dc054a07911d80e44722396dc4472238223911c88e4472d7888e5a3111c88e607303981c181cc0e447223911d8c223911c447223911c88e44733088e44722399844722383adb6db6db6db74d1ebc9662545036510051b6cc0b56010c1304c0b04c6db6dba68f785e4b2a281b27800b9b4e0c41636db6e3dcd792ca8a06c99c01ea0f2476072472472d5891cc1cc1cc1c91c8862472472476db6db6db6e9a59792cc4a06c9dc0492d39b6db74d2cf0bc9650364ce00cbb6db96735e4b281b256004d850d214010c1301c1302c6db6dba68f6f5e4b31281b27800b8
def K49 := o2 W F7 8 0xbb60940e36db6e3e01cd792ca06c99c01eb6db748e6bc9650364ac009b470a3851c88f0520a00a3851c28e1472e9828e1470a3973c1470a38c1c60e30703070a3851c28e36051c28e1470a3851c88e4471b028e1470a3972c1470a3878db6db6db6db74d1ebc966256503651004f98e18e18e48f0a0638c38c38638638f031c31c31c31c31c91c91c7818edb6db6db6dd34baf2598940d93b80a963863863923c2818e30e30e30e031c31c7818e18e18e18e18e48e48e3c0c76db6db6db6e9a3d7958c4a06c9dc058738338338338338338338f019c19c19c19c19c89e0c2272271e0338338a38a38a3833b6db6db6db74d1ebc966862504ee0303087223911c88e447223970c887443911c88f12a21c88f41088e4470447443c21e10e110e887443911c88e8e111d10e447223911c9c223911cb7e223911c88e0f3111c88e66111db6db6db6db6e9a3d79652cc4a06ca200acf1c31c31e144470c7187187187018e18e5c0c70c70c70c70c71e063863863a23a238f031db6db6db6dba65e574b31281b277018e
def s58 := o2 W F7 8 0xdb6cbdea4735e4b1b152560058bee2f98a1ca1ca1d81ca1ca1d8681943943b2876ca1dc480a1d943d347bc2f258d848bb808edef02a071ef0e6bc9636122ce00c57bcdba6a4785e4b1b091670059e91cd792c6c2455800faf38bc62ef874e02a0388a0380e36db6dd347c03c2f25940d93c0067f460940e071b6db71ef8f0bc9650364ce010576cdb6dba6a4785e4b281b2670065
def c98 := o2 W F7 8 0xdb6dd239a5a0140d92b0026e17128613008a0380e36db6dd347c23c2f25940d93c005660f04a07038db6db8f81785e4b281b2670083c1e6db6dd352422f25940d9338032edb6e9205792ca06c9580137038c0628728728760728728707034050e50e50e50e50e50e50e0a1ca1ca1cd8db6db6db6290bf6a68f785e4b1b15277017ebfe05408c6db6cbee8f78735e4b1b152670088bfe6db6cbe6a6a4785e4b1b152670070
def G22 := o2 W F7 8 0x1b6db9c735e4b281b256004da398dc6330a38a38a39839839838307147147147360a38a38a38390a1b051c51c51c51c78db6db6db6dd347c4bc2f140d93b80c8e2f00e31038db6db8f8978735e281b2670083c5e6db6dd35244bc2f140d9338032edb6e9225cd78a06c9580137138c46247247247247307307307060e48e48e48e6c24707214361239239239239239238f1b6db6db6dba68f784b40281b2770192c3e01c52071b6db71ef0e6968050364ce010787cdb6dba6a4784b40281b2670065
def Y53 := o2 W F7 8 0xdb6dd239ad25940d92b0026e57243a23a23994c88e88e88e90e90e88ea0ea0e111d11d3888e0e4291c4474474474472e223a23844744744766223b6db6db6db74cf0bc968a50364ee03cd93c038150e01636db6de1cd792d14a06c99c023f279b6db74d14f0bc9650364ce00cbb6db8a735e4b281b256004dc8e06430a810c1308c0b04c6db6dba68f785e4b44281b27800c0c7e085260b1b6db71ee6bc968850364ce01078fcdb6dba69c785e4b281b2670065
def u77 := o2 W F7 8 0x36d99dce91cd792c886c95801633b9b629a91e1792c6c2059c0173148e6bc9636102ac00839bc5e312392392392394394394392392392397091c1c850b848e48e48e48e091c91db6db6db6dba69f785e4b281b277017dbb60e25036db6e7de1cd792ca06c99c01eb338cc6247247247247287287287050e50e48e48e48e5c247072142e1239239239238f091c91db6db6db6dba68f785a4b281b277019ecbe01c4a071b6db71ef0e6b49650364ce010797cdb6dba6a4785a4b281b2670065
def b51 := o2 W F7 8 0x17fc1b6db748f0e6bc9650364ce00d1a1c62f187c67f1a5c693080c68f112c41f03dcdb6db6db748e6bc9650364cc01f1b6dba4825e4b281b256004ddb6dd239af258d8a12b0026edb6e91f5792ca06c9580137439b6db74cf0bc969250364ce00cbb6db735e4b49281b256004dcfe6db667b3a6a4785e4b221b2670070
def Q79 := o2 W F7 8 0x68f04a251b6db71efaf0bc9650364ce00f5abd11e23c5223c4782c0f81f11e23c4788f11db6db6db6e3df5e1792ca099803de843598198c2a00701c071b6db6e9a923de1792ca06c9e002e32f81abc1c6db6dd247b9af25940d933803fedb6e923df5792ca09580137538d4634f8d363458c663118ade29b8943418c26301840e277874e13089e21181f66db6db6db6e9a91e1792ca06c9dc05f2ed9b6db74942f0bc9650364ce00cb4ccdb6dba6a4735e4b281b2670065
def Z22 := o2 W F7 8 0xc38c3a43983c4830e30e30e60e60e061c61c61c61c1838c38c3971b6db6db6c321b6d4d1ebc9662362a4ee02af8718748730789061d8c3b3070c61db187307630f4d1ebc966236122ee01c9239239239b4c6cf1adc6ab12392392392399cc48e66b123923923923996cc0e64b12398ec48e62b12395dc50e53f1438b84a830d8a1cc16287247107981ca1c91c5c27b9b848e6617ac4e0ebd5c24713491c8ae2471708563e12399848e10336db6db6db74d1ef0bc96503650e06d1a8d4214ec0540704c070941301c6db6dba68f78735e4b281b27800d1d6634f8d363658cde3338cae3238c6e31381c054181c6c71b0c20b0385df2700d450d7e35d84c22981c2139381603fcdb6db6db6dc7bc39af25940d93b80f4ddb36db6e89e1cd792ca06c99c01974b825128db6db8f82785e4b281b267007ad260118db6db8f78735e4b1b142670074
def l89 := o2 W F7 8 0x1bec4a1bdc02c070128db6db377a9a3de1792cc46c549e002df798980251b6db375a3dcd792cc46c5499c0223799b6db373a9a65e1792c6c5499c01c36db371a65cd792c6c54958016375894373836dd347bc2f25988d848bc003fee313038f735e4b311b09167005fdc66e9a65e1792c6c2459c015b99735e4b1b09156003e
def P43 := o2 W F7 8 0xdb6dccb9af258d8a12b0026edb6e65f5792ca06c9580137899b6db74cf0bc968e50364ce00cbb6db735e4b47281b256004de166db6dd34cc4bc2f140d9338032edb6e6625cd78a06c9580137819b6db74d32f0968050364ce00cbb6db99734b40281b256004d
def M75 := o2 W F7 8 0x39d8850260382636db6dd34cbc2f2598940d93c004dedb6dccb9af2598940d933802c7331cbc72b178c2a178c2a1c5c70f1c1c57f151c4a01ac6f70c84ff0edc26117c2a042cdb6db6db6dd34cbc2f25940d93b80c454336db6e9a65cd792ca06c99c0196ed8de60db6db9978735e4b281b2670076e4e2ed8e263858e063918e3e38d88b60839b6db6db6e65cd792ca06c99803ab6db746e6bc9650364ac009bb6db99825e4b281b256004d
def x96 := o2 W F7 8 0x1d6c229c3c00a8460580e0580e058db6db74d1f12f0bc6250364f001a9c2c1481c6db6dc7c4b9af18940d933803d7531c1c0098160580e098db6db74d1ef096806250364f0016dc0c1481c6db6dc7b9a5a018940d933803d42d0802c0b02c2504c6db6dba68f785e4b2f281b27800abe8e1500a82a00701c071b6db6e9a663de1792ca06c9e002cba19b6db7331ee6bc9650364ce00cbb6db998f7d5e4b28256004d
def T79 := o2 W F7 8 0x1b6db748e6bc966250364ce00b107907907907978c41e41e41e41e41e41e33b107907907b6db6db6db74d48bc966250364ee0249dcc42978c0340b02c0700382636db6dd34fbc2f2598940d93c00655db290071b6db73ee6bc966250364ce00f5dac3210a0a43b38340160580e05804c0708c6db6dba6785e4b4531281b27800f5ec60a404c0e36db6dcd792d14c4a06c99c021bb19b6db74cf0bcb09650364ce00cbb6db735e584b281b256004d
def N16 := o2 W F7 8 0x3939b6db744e6bc966250364ce00cbc9c038946db6dc7bb39af25940d933803d5db00e25038db6db8f78735e4b281b2670083e460946db6dc7c12f2598940d9338038f1f00946db6dc7b9af25988d8a133803a71b04a36db6e3df5792cc4a06c99c01c64944a0f21ce8690f21e83c8790edb6db6db71efabc9662504cc019bdfc04c0704c6db6dba6a4785e4b31281b2780091
def E13 := o2 W F7 8 0x1eec41e48ec0e7b7123983983923922c48e48edb6db6db6dd34caf2597940d93b80817b68636db6e65796d2cbca06c99c01b7db06db6dd34cbbaf25940d9338033d1c28e147223911c4140a3851c28e1470a3851c28e3071838c1c0c1c60e36051c28e1471b028e1470a3851c28e4472238d81470a3851c3c0a3851c1d6db6db6db6dba68f5e4b312d281b288025bd0f563d38f4610a7831dec0d0eee12876f12410a75f1d5c250e9e3a58e7e39b84a0941280c216dc587153c0b00a803b8dfe0c86df0c403185202c28392c2180b07de2b0068340748ce0582506c09811302c1f389c01a2504d6db6db6db6dba68f785e4b31281b28803408901ccd0a152c04c0b08c2901c071b6db6e9a3dcd792cc4a06c9e0035bbf8e5e00df60b00d4902c0700d6db6db8f78735e4b31281b27800cef3e3b98ed63ad8ea63a38e763958f363cb8b660b01507931e3c921e2c78711846305826043c160f8c9c035b6db6db6db8f735e4b31281b27701c4
def U19 := o2 W F7 8 0x247123891c48e20f123883c48e247123891c48f207123891c48e0e961238c1c60e2471838c1c0c1c48e2471b048e49b091c48e247123891c3c123b6db6db6db6dd34cc7af2598940d9440127c8e48e48e7d71079dec48e48e48e48e48e7cb3039f1c7c31239239efc73f1cdc48e48e48e48e58b183954c60e1a92388ec60ec0e60e60e06f123923942c48e4c7125c48e48e48e1171238f0c48e0eb6db6db6db74d32bc9662503650e05c5421887bb1f4c7cf36db6dd34caf2da598940d93c00517b66db6dd34cbb2f25940d93380324c6db6dd34cb42f259894133803050740f44738b911d11d11d41d81d41d11c9264474474474474474476db6db6db6e99792d1cc4a06c9dc052641c43d41ce1e507507907507507507247941d41db6db6db6dba699895e31281b277010ec43838648304c6db6dba6995e4b4031281b2780098
def K60 := o2 W F7 8 0x18e0c7063831c18e0c7063831c18e2471238123c14063861c30e7fb031c30e1870c38063831c3c063831c1d063831c3c063831c18e0c7063891c48e1e031db6db6db6db6ec29a3d792cc4a06ca2009af1c31c31c91e140c7187187187018e18e031c31c91c91c0c38c3971b6db6db6dba68f5e4b31241b2770146fe6207911d80e4472238223911cf7e3a7888e4472239fac4473f3888e447223911cc0e6073038303911c88e44733088e49f111c88e447223911c6c223911c88e72111c88e4e36db6db6db6dd347af259897940d9440154fbb007e303f781c491b6db6e3d796d2cc4bca06c9e002a630291b6db71ed0bc96625e504ce00db1e48e90e48f42123a43983923923a43923923923b6db6db6db74d30bc966250364ee0221f8d1203dba1401a0585203816038db6db74d1eeebc966250364f001a9ed829038db6db8f735e4b31281b2670079
def v29 := o2 W F7 8 0x31c31c31c31c31c31d0360c70c70c740b831c31d41e41cf8e0c74875073af8c760c70c72c78a1caae28717035090e50e50e18ea0e50e18e2e143cdc0c727031c9c0c7409831c94e0c717141cac1e3ad818e0eb6db6db6db74d1f12bc62503650e06038e50f20f0a063943a43a4380c70c72e06386386380c70c70c74e0638638639839838f031db6db6db6dba689855e31281b2770191c710f85031ca1ca1c31c31cb818e18e18e18e18e21e21e6c0c76db6db6db6e9a7e2578c4a06c9dc04eb1c31c31e41d21e140c72872870c70c72e063863863a83a8397031db6db6db6dba68f895e3128162770146c7063831c18e0c700c7063831c18e80b031cf8682875718ad05062201c0c70638a1c50e2870287143831c18e0c717018e0c7063928c0c7063831c18e0c7401818e0c70f0264142b018edb6db6db6db74d1ebc9680625036510058f8e18e18e60f0a0638c38c38638638f031c31c31c31c31cc1cc1c7818edb6db6db6dd34daf2598940d93b80a951ca1e14147147147187187187028e28e3c1471471472872871e0a38a38a3b6db6db6db74d1ebcaa9650364ee02c59c19c19c19c19c780ce0ce0ce0ce0ce0ce0ce44f061139138f019c19c31c31c31c19db6db6db6dba68f5e4d4b31282770181
def b85 := o2 W F7 8 0x63831c18e0c7063831c031c18e0c7063831c88e0c7828447223831c18e2871438a1c0a1c50ea6031c18e0c707418e0c7063831c18e8e031c18e0c747018e0c70a7888e44753018edb6db6db6db74d1ebc968a625036510056d8e18e18e18e18e827063863863863a0dc18e18e88e76f196c18e88e32a23a23a0cc18e18e5930c3956c30e18e30e30e50ec606a031d41d11c31c3c28987a18e1e06392cc18e1e0638783280c708f831d1c0e1a3a18e11f2239583cb17431c1d6db6db6db6e99792d14c4a06ca1c0daf1c31c31c31c83e144870c71871870c70c74e063863863a7031c31c31c31c31c063907907d3031db6db6db6dba6875e4b31281b27701a681ec0e88e88e767223a23a83a83a83a2392bc88e88e88e88e88edb6db6db6dd32f2c2598940d93b809ee3831c18e0c7063a0ac0c7063831c18e0c7063a09c0c70638903a21d40f05110ea07063a21e10f0870887443a21d10e0c7063a380c7063831c9c063831d046063831c18e0c727018e0c708d940ea072b018edb6db6db6db74d1f12bc9662503651006158e18e18e18e48f0a1238638c38c38c380c70c74e063863863a7031c31c31c31c31c0639239239b031db6db6db6dba6855e4b31281b27701b5c718785281c31c61d21d21c0638638f031c31c31c063863863863863a7031cc1cc1c7818edb6db6db6dd344af2298940d93b80c8e3863863863923c2848e18e30e30e18e18e3c0c70c70c70c70c72e0639239238f031db6db6db6dba68f5e4b312816277017f
def Z66 := o2 W F7 8 0xc7063831d0b6063831c18e857031c18e0c700c7063831c48e247429848f05018e1870c3a13c0c70c3861c30e018e0c70f018e0c7425818e0c70f018e0c7063831c18e2471238d80c76db6db6db6dbb1a68f5e4b31281b28802c0c70c70c724785031c61c61c61c0638638f031c31c31c7818e18e18e18e18e48e48e6c0c76db6db6db6e9a39792cc4a06c9dc063b1c31c31c91e140c7187187187018e18e3c0c70c70c70c70c72472471e063b6db6db6db74d1eba966250364ee02c38e18e18e48f0a0638c38c38c380c70c71e0638638638638639239238f031db6db6db6dba68f5e4b30281b2770161c70c70c724785031c61c61c61c06386380c70c70c70c70c7247247360638c38c397031db6db6db6dba68f5e4b31251b2770188c70c70c724785031c61c61c61c0638638f031c31c31c31c31c91c91c7818edb6db6db6dd347af2598940d13b80b0e3831c18e018e0c7063831c18e0c7223c14223911c18e887047823c221d10e0c7063a380c7063831c18e0c7063831c9c063831c9c223911ccc063b6db6db6db6dd347af25a518940d944012863831c18e0c7063831c18e018e247123891e0a031c90e487243c21e10e090e0c70639380c7063831c18e0c7063848c2471238d80c76db6db6db6dba69d8f5e4b31281b2880223
def T27 := o2 W F7 8 0x72736db6e9a8dd9792ca06c99c019738338f019c19c19c780ce0ce0ce0ce0ce0ce0ce0ce0ce0ce7ef1f3d060585c06783019c31c31c31c19db6db6db6dba68f685e4b312827701bac7063831c18e0c70638063831c18e0c7063883c18e20f063c14063861c30e0c70c3861c031c18e1e031c18e0c7063831c41e20f87018edb6db6db6db74d3f1ebc96625036510045f8e18e18e18e18e18e18e18e86f063a05c18e18e41e41e77b0639ddc673063a43907863965c30e55f0c386a18e30e18e90e30e41e30e18e1e145cbc0c727031c6860c70f031c9c0c7093883cac1e7ab818e0eb6db6db6db74d3ebc9662503650e06018e18f0a0c3a078638c39438638638f031c31c31c31c31c063863863a7031d03d03e3818edb6db6db6dd32f25a418940d93b80c763831c031c18e0c7063831c18e867031c88f0520a19ac447223a18c0c7063861c30e18701870c392a0c7063831c3c063831c18e5a031c18e0c725b818e0c70f018e0c7223911c5c063b6db6db6db6dd347af2d2598940d9440162638638638a3c2818e50e50e50e031c31cb818e18e18e18e18e28e28e3c0c76db6db6db6e9a3e1978c4a06c9dc05868e48f0a0a39238a38c38c38c381471471e0a38a38a38f051c91c51c51c51db6db6db6dba68f715e4b281b2770162
def n58 := o2 W F7 8 0x18e0c700c7063831c18e0c7063831c48e247063c14063861c30e18701870c38780c7063831c3c063831c18e1e031c18e4e031c18e0c7063891c48e1e031db6db6db6db6e9a3e2d792cc4a06ca20099f1c18e0c70638063831c18e0c7063831c48e2478280c70c3861d12e063861c30e18700c70638780c70639380c70638780c7063831c18e0c7123891c3c063b6db6db6db6dd95347af2598940d9440135e3863863923c2818e30e30e30e031c31c0638639238c38c3971b6db6db6dba68f5e4b31261b2770137c70638063831c18e88f031c18e0c7063831c18e88b031cfe63eba0a4144439106063831c30e1870c380c3831c18e0c70f018e0c7063831c18e87b031c18e1e031c18e0b20a1380c76db6db6db6dba68f5e5b4b31281b28802bcc70c70c720f85031c61c61c31c31c7818e18e18e18e18ec0ec0e5c0c76db6db6db6e9a79792cc4a06c9dc054b1c31c31c31e41e140c7287287287018e18e5c0c70c70c70c70c75075072e063b6db6db6db74d1f10bc6250364ee02dbf8d4203e98098160580e0382636db6dd347bb2f2598940d93c006579b21fc48f0a12392392392394394394382872472472e1238390a17091c91c91c91c91db6db6db6dba68f765e4b281b2770187
def E66 := o2 W F7 8 0x6716706716706706706706745d819c4bc19c9c067067459819c19c19c59c19c59c59cf80ce2ce0ce2ce0ce14e0cf24e14f24e0ce14f24e0ce14e14f24e0ce2ce0ce2ce28e28f1609a019c51c51c19c59c29c51db6db6db6dba6958f785e4b282870307ce0ce0ce0ce0ce0ce0ce0ce0ce9c0670670670a70a70a70a70678300d08b7033b6db6db6db72b1ef0e6bc96504ee02df281b6db72b1f04f0bc96504ce00c99c19c19c19c19c19c29c29c29c19c19c91c19db6db6db6dba69578705e4b282770105ce1ce0ce1ce0ce0ce1ce0ce0ce0ce1ce0ce1ce0ce1ce0ce0ce0ce0ce0de0ce0de0ce0ce0de0ce0de0ce0ce14e0ce34e14e34e0ce14e34e14f0e033893893863c380e80c70671270c71871276db6db6db6ebe563d792cc4a0a1c0b2b0e1870c3861c30f0870c3861e10e3070c3861e12061c30e030e18701870c3861c30e1870c3c21c30e3070c3b6db6db6db6dd34ac7af2598941194400edc51913e44d912643b90e643590be423908641f9076417903e4078ffe3fb8fbe3ed8f663d78dae2eb8b8e2dd8b3e2cd8ace2b18a5e2958a4e023f084c1c7054c07b00ac52317851b137c4d713a4cf12ec42f17840f13a40b04ac3f71d83d30e0c377003cdb6db6db6dd347af2598940d94b81c463831c031c18e0c7063831c18e0c7063891c48f05018e1870c3947c0c70c3861c30e018e0c70f018e0c7063831c18e2471238780c76db6db6db6dbb3a68f5e4b31281b2880223
def L87 := o2 W F7 8 0x19c1bc19c1bc19c19c19e19c19e19c19c19c19e19c19e19c19e19c19c19c19c19e19c19c19c89c19e89c89e89c89f0c067227a27227227227a2706706f14714706722714722714707489c89db6db6db6dba6955e4b45312828702c9ce2ce0ce2ce0ce0ce0ce0ce0cf0ce0cf0ce0ce0cf0ce0ce0ce0ce2ce0ce2ce0ce2ce0ce0ce14e0cf14e14f14e0ce14f14e14e14e14f160338338b38a38a3c580e80a71471470670a70a76db6db6db6e9a563e2578c4a0a1c0afa4e24e24e24e24e45e24e24e44e24e44f44e44f44e24e24e24e24e64e24e24e8c3093893913893893893a34c24e24e44f44e24e64e30e30e24e44e30e24e44e24e44e45edb6db6db6dd34aaf259896941438145d3853853853893893893853853853853853853853863853b6db6db6db74d2ae4bc9662504ee02554e0a7053829c14e8cb029c14e0e829c14e36029c14e0a71b014e0a70539580a7053829c24e127053849c24e0a7053829c14e0a713414e0a727014e0a7053a30c0a70538053849c14f050068053834053829c05edb6db6db6db74d2b1ef0bc96625051006314e14e14e14e14e14e24e24e24e14e14e14e14e14e14e14e24f0a01a118e6db6db6db6e563dcd792cc4a09dc056f6db6e563e09792cc4a099c01629c29c29c29c49c49c29c29c29c49c29c29ca1db6db6db6dba695785e4b2d282770106
def h40 := o2 W F7 8 0x11447d80150a6e0708c071b6db6e9a923de1792ca08c9e002de99800e36db6e923dcd792ca08c99c01d30e1870c3861c30e187843861c30f087183861c30f09030e18701870c3861cb40c3861c1d0c3861c30e18727030e187843861c60e1876db6db6db6dba6948f5e4b312823288022ace1ce0ce1ce0ce0ce1ce0ce0ce0ce1ce0ce1ce0ce1ce0ce0ce0ce0cf0ce0cf0ce0ce0cf0ce0cf0ce0ce0ce14e0ce34e14e34e0ce14e34e14f0e033853893833873863833873863c385a57019c31e1c074063833893863853893b6db6db6db74d291ebc96625050e067704e84e84e98e84e98f04e1e213a63a13a13a63c13c6884e84e84e84f04f06a13a17a13a63a13a17a13a63a13a13c13c13a13a17a13a63a13a17a13a13a13863a63a13c13863863a63a13a63863a13a63a13863c13863b6db6db6db74d1edabc96625050e0641ce5e0739781ce1ce1ce1ce1ce3630739781ce8e7073873837c3393b0ce8e3433c33a37d0ce8db0738738d38d3830c34e760d38d3a35c8cf22fc1cf24f24e1ce8af22ac52f14ac5270121839e49c2ae1a712f6db6db6db6e9a563d792cc4a0a5c0bff3833833873833873833873833873873cf019c19c19c39c19c39c39c033833833833c33833c33833c33833c33833833853833853897833837853897853c380ce14e24e0ce1ce18e0ce18f0e03a031c19c49c31c29c49db6db6db6dba69f955e4b3128287031ece0ce0ce0ce0cf0ce0ce0ce0ce0cf0ce0cf0ce0cf0ce0ce0ce0de0ce0de0cf0ce0cf0cf0cf1d067867067867067227067227a27227c3019c89e89c89c89e89c89e89c19c1bc51c19c51c1d147067227a27147227a2714725489c89db6db6db6dba68f5e4b4631282870348
def H49 := o2 W F7 8 0x1838c1c41e307107c81c60e3079038c1c60e307090f0c1c60e060e307183968307183954c2470c1c60e3071838d8307183998307183a0c183c81c60e3071838783076db6db6db6dba6998f5e4b3128232880289c1c60f107303981c4441838c1c60e3078838c1c60e30703071838c1c60e3071838c1c60e660c1c60e3078838c1cc0e3071838c1c6c1838c1c9c6db6db6db6dba68f5e4b312d28232880248847423a11d22610a1920a211e0a211d08e847423a11d08e90f0a4423a11c211d08e90748382a7920e907483a11d01e90748382c423a11d08e56211d08e66211d08e847423a11d08e4e211d08e6a36db6db6db6dd347bc2f259894119440174c290a423c23a42d08f08f08e54b443c4388878870b211e11e11d5908f08f08f08f08f08f08e211db6db6db6db8f735e4b31282327701a790b12809402a151c0e1180e36db6dd34cc7bc2f25941193c0060d43001c6db6dccc7b9af259411933803a50e88e88e88e90323fc50e88e88e50f52223b43a23a23a23943d0a88e88e88ec1e88ed0e50ed0ed0e0a1ca1ca7e48728728768744768744728760f28717111da1d11c9c44768744768744768744760f4476876db6db6db6e9a3de1792ca08ca1c0c063ed0a423c2908f08f08e53b443c438887847c0707211e11e11c423c23c23a7211e11e11e11e11db6db6db6db8f78735e4b282327701a6
def K65 := o2 W F7 8 0x30e1870c3861c30e18710870c3c21c30f087107861c41e1878481870c380c3861c30e93b061c30e1872af830e1870c3861c3c0c3861c9c0c3861c3c0c3861c9c0c3861e10e187107861db6db6db6db6e9a7e3d792cc4a08ca200b231c31c31cc1e14187187030e30e18e18e031c31c31c31cc1c61c61cb8db6db6db6dd347af2598919093b80a7e1d11d11d11d11d11d11c61e2544748f44744744720f187447a9111d11d11c61d61d61c0c38c3a4cc30eb0e88e88e30e91ea0e30e30e1e223ac3a23ac3a23ac3a23a47a23ac3a2395888eb0edb6db6db6dd34faf25989411943816663863907c2830e30e061c61c31c31c0638639078c38c3971b6db6db6dba69f5e4b312321277012ba1c50e287143c21e10e210e2871438a1c50e607143c44843981c50e28714381438a1c50e55b0a1c50e2871438a1c1d61438a1d1c1438a1c3c1438a1e10e2871438a1d4c1438a1c9c3038a1db6db6db6db6e9a3d792d14c4a08ca200b5a8e28e28e28e28e31e28e30e28e50f128a38a38a38a3c4a28e28e31e28ec0e50e30e31e31e061c63c51c51c61c63ca1c61d24e50718714718f14718f14718f14718f28763051c63c51d43c51c63db6db6db6dba65e4b4531282328702dac70c785111d11ca1ca1c06386380c74471871878e36db6db6db74cbc968a62461a4ee022743a23a23a23a23943c4a88e88e50f52223a23a23c83943a23a23a23d8888e50ed0ed0e0a1ca1caae44728748f28768744750728728717111da1d11d23d11da1d11da1d11da1d11d43d11da1db6db6db6dba68f895e31282328702cd
def R61 := o2 W F7 8 0x674ab8338670ce19e3819e338670cf19c3382f86c2784f0be13c2784f0bc33c670ce57344726c4788e94f44788e19e33c2781edb6db6db71ef0eabc96504ec03ed9c19c19c9a0ce0ce0ce9570338338067067067067127127127067067830543615bc94b033b6db6db6db75f491ef0bc96504ee03299c338670ce49c939270ce19e1856b251c19db6db6db6e923dd5792ca099803be23a23a23a53c0e09888e88f0d4a5911e1444781503d03d03d03d11d11d11c223b6db6db6db75f1f08f0bc96504ee02e328e88f1488f11e8903e83c4788f11db6db6db6e3e09e1792ca0998035f894743006db6dd7d247c22f2594133803dedb6e923e09792ca09580136c3ac3ac3ac3a4fc9372c3ac3a47a47a4bc92b247a48cb0eb0ee0e91f246c917241cb0e91ec1eb0e5e2e811562b38ac6587127961d23d23c2b670758747b91e658727561d1de5872f123c9d587335c1cec587335b6db6db6dba68f5e4b312823297030a
def K27 := o2 W F7 8 0x59cb39674ce99c37c74b39672cf5c2ce59d538af2ce99d53b27b61672ce58f26749ed1cb3a8f68edb6db6db75f1f12bc625050c03359c69c19c69c19c19c69c19c19c19c4bc19c69c19c4bc19c19c19c19c4bc19c4bc19c19c4bc19c4bc19c19c29c69c29c69c69c053a5ac0ce24e24e0ce34e24e5a033893962c2530338938c38c3822c24edb6db6db6dd7ccc7af2598941438177538538538538538d385385385385385385785385785385389389399399381278b029c89c89c29c69c29c69c29c69c29c69c29c2bc29c2bc49cc9c29c61c29c89c61cc1c89c61cb40a70af6db6db6db6ebe3d792cc4b4a0a1c0b069c29c29d29c29d29d29d2de0a713429c3c0a70a74a70a78b029d29c29d09c29c0be0d42742f42742f42742f0a74a70a74a70a74a70a74b5829c5c0a74a74a7084e85e84e85e14e587243824c90e5a243853a53a13a07a4381fc90e6a36db6db6db75f1ef0bc96625050e06a34e29c53cb0538a714e29c17c3613c2784f0bc53ca714e9670a714f29c538a794e29e13c2785e29cb0690e08f48790e29e13d0790e4d90edb6db6db71eeabc9662504ec04319c19c19c19c19d2ce0670670671e03383380670670670671e0338338338938938938338338a857f021c0cedb6db6db6dd7ccc7bc2f259413b80e3670ce19c3392724e49c338672bd81066db6db6db998f755e4b2826600dbb39672ce99d2be4ad8b39672ced9cb3d70b3b672cec9d9392fa6b2745ec9d979676ce59caee4a99a3b472ced9d93b0f6db6db6dbaf8f785e4b2828601dc
def w56 := o2 W F7 8 0xce1ce1ce019c19c19c39c19c19c39c19c39c19c19c19c19c1bc19c1bc19c1bc19c1bc19c19c29c19c69c19c19c69c19c39c29e1c0670671270670e70670670e7067273831c19c19c31c61c49db6db6db6dbaf8f8c5e4b312828702d0ce1ce0ce1ce0ce1ce0ce1ce0ce0ce1ce0ce1ce1ce019c19c19c1bc19c1bc19c1bc19c1bc19c1bc19c19c29c19c4bc19c39c19c4bc19c39c29e1c0670671270670e70674cb819c39c19cb2e0c70670670c710f1276db6db6db6ebe7e3d792cc4a0a1c0c3b1c31c31cc1e14187187030e30e18e18e3c0c70c70c70c70c73073073a063b6db6db6db75f1ebc966250424ee02c3ce39c738e75ce39d33a670df1d4ce9bc738e754e4bc73aa7ae0e74ce4bc73a63cb1c73a6749e09b2c76db6db6dbaf9f5e4b312828601a9c70c70c720f85061c61c0c38c3863863863863907907d5031db6db6db6dbaf9f5e4b3128212770134ce0de0ce0de0ce0ce0ce0de0ce0de0ce0ce0ce0de0de019c1bc19c19c1bc19c1bc19c1bc19c1bc19c89c19c8bc19c1bc0be0d06706706f22722722f06706f06706f0672c9851c19c19c51c89c8bc19c1de3072276db6db6db6ebe3d792d14c4a0a1c0c3b9c738e71ce39c778e71ce1bc37c74738e754e2be3a39c738ef54e8bc378cf1ce39c67a2f4c1947a2f6db6db6dbaf5e4b45312828601a6c70c785111d11ca1ca1c063863a23a2395431db6db6db6dbaf5e4b4531280d2770104
def m68 := o2 W F7 8 0xce19c338a714e29c33969c9bb36db6db6dcb47b9af25941330062edb6e5a3e09792ca095801369c29c29c29c29e29c29c29c29c29c29e29c29e29c29c29c89c89e89c29c89f0c0a7227a272270a70af0a70af0a78a70a78a70a70af187227a270a71870a7227187227227227a270a70af6db6db6db6e9a3d792cc4a4a0a1c0b024e24e24e85e24e85e24e26893a3884e84e24f06a13a17893893893893c1a24e85e85f5c12742f12742f42742f12712742f12712712742f42fae093a17893a17a13a17893a17a17812742742f4271272d1849d0bc0bc1d40f42742f12740f12742f02f6db6db6db6e9a3dbd792cc4a0a1c0e139cb9c39d3560e72e70e74d3839cb9c39cb9c39cb9c39cb9c39e3c0e70e72e726726f0e72e726726f26706f87499c9bc39c39cb9c69ce9c39cb9c69ce9c69c39ca9e5c0e72673272c7370bc01ce59f1638739339279c3963b6db6db6db75f4d1ebc96625052e065b9c39c39c033833873873af019c39c19c19c19c39c19c19c39c19c39c19c19c19c19c1bc19c1bc19c1bc19c1bc19c19c29c19c69c19c19c69c19c39c29e1c0670671270670e70c747019c39c19c19c39c19c1760c70670670c71871276db6db6db6e9a3e31792cc4a0a1c0d3f3873833833833833873833833873833873833833833833837833837833a638338378338338538338338338d3833873853c380ce0ce24e0ce0ce0ce1ce0ce98e18e0ce0ce18e30e24edb6db6db6dd7c7c5af2598941438159dce99f2e75ce99b264cb9d73a6f4de98b261c9bd2fe5ceb9dd3a5ec97725cc9632e74decbd15e2cd84b65ce9bc2be04f805e6db6db6dbaf8f5e4b312829601ef
def B46 := o2 W F7 8 0x18718718718718799061d21d21d21c61e2548748f187487487307187507a9061d21cc1c61d61c61d61c61c61c61c61d61d21d23c61cc1dc1c61c61d61d61d7830eb0e30e1e0c396fc30eb0e30eb0e90e91e30e91e60ee0e30eb0edb6db6db6dd347af25989408943819f45ec4e45e85e45e9d7513b13b13b13d13d1ac4ec5e85ec4ec4ec5f44f44e85e9d3313b13b17b17862762f62762fa274e3a89d36e42f4d9989d8bd89d8bd83e89cb7613190bd89d83d89d8bc8bd89d8bc8bc0066db6db6db6e9a3d792cc4a8a0a5c0c162722722742722722722722722f22722f42722722722f22722722742f22722722f22f044e45e44e45e44e45e44e45e44e85e44e45e44e45e84e44e41e81e84e44e41e44e45e44e44e45e44e45edb6db6db6dd34faf259895141438169c9c49c49c49d0bd0bd39e12712742742712783509d0bc49c49c49c49e0d12742f42f024e24e85e84e85e24e85e24e85e24e9c3093a9824e85e84e85e85e109d0bd09c49cb6e12742f40f40f42742f12740f12742f02f135b6db6db6dba68f785e4b2a2828703279392724f0d44f09d1392724f4c24f49c93927a4e89e179274df893927a4e49c93c2f44e49cb6688e9cb42788e89c93c4724f41db6db6db6e3dcd792ca8a09d807ea291488f11d37681edb6db6db71f04bc9654504cc01439c69c19c69c19c19c19c19c19c4bc19c69c19c4bc19c19c19c19e49c19e49c19c19e49c19e49c19c19c29c69c19c69c29c69c19c29c69c29d3860670a71270671a71870671a71272d019c49cb5e12f819c49c61c29c69c49db6db6db6dba6968f5e4b31282870331ce0ce0ce0ce9bf0338338338338338338f019c19c19c29c29c29c19c19c19c542d5819c19db6db6db6dba6968f785e4b282770194
def L72 := o2 W F7 8 0x6706706706706706706706706722783089c89c780ce0ce28e28e28e0cedb6db6db6dd347af2599989413b80aa46746746746786787519d19d1bd19d1bd19d1be19d3ee8753e646746f46746f4674674678674f5a1d4f3919d1bd19d19d89e89e89d0be8d46762762f62f08ce8de89f44e5c7227a33a33a37a27a77c8ce89e163313917b6db6db6db74d1ebcb296625052e06459c39c19c39c19c19c19c39c19c39c19c39c19c39c19c39c19c39c19c19c19e19c19e19c19e19c19c19e19c19e19c19c29c29ca9c19c39c29e1c0670a72a70670e706722706706f0c70a72a70672e1831c19c29ca9c19cb7e0670c70a72276db6db6db6e9a3d795d2cc4a0a1c0d7f9c738e71ce39e7839cb39672ce5bc739678cf1d1ce69cd3cf073aa71ce59d939672de71ce38e754e9ef16729e69ce3b6db6db6dd32f2ba5989414300ede3863863c2888e18e30e30e30e031c31cb818e18e18e18e18e88e88e3c0c76db6db6db6e99795d2cc4a0409dc05873837833837833833833c33833c33833833833c33c3380678670678670670670670678670670670a70a7a270a7a270a7c3019c29c89e89c19c1be11c29e89c89c35847067067847227227079829c89db6db6db6dba68f5e5945312828702e6e71ce39c738e71de39c738e78cf1d1ce39d538af8e8e7c4f89c738ef19e33c738e719f89d3c654e8bdb6db6db6e99796514c4a0a18069b0f10f12223a238c3c43c4384474471e2238c3a23a23a2397111db6db6db6dba65e594531280d277013e
def A25 := o2 W F7 8 0x17bc03605247b9af2594048b3803169c69c69c69c69e6c1a71a74a74a78a78b529d2bc69c69cc9cc9c69d49eacb30253b138d3ad38d3ad38d3a85d36283c34eb4e94e95e95ea070d3ad38d3ad3ac38d3975cb0e34e94e91ea4eb0eb0ea030d3ad3b6db6db6db74d1ebc9662565052e06059c39c19c39c19c39c19c39c19c19c19c39c19c39c19c39c19c39c19c19c19e19c19e19c19e19c19e19c19e19c19c19c29c19c69c19c39c19c69c19c39c29e1c0670671270670e70c70670e7067509819c39c19cba60c70670670c70a71276db6db6db6e9a5e3d792cc4a0a1c0d7f1c31c31c91e140c7187187187018e18e3c0c70c70c71e0638638638638639239238f031db6db6db6dba68f5e4b31281c277018ee71ce39c738e79e0e71ce99d33c678ea674de39c739a734e39d53d7073a6764e39d73ac71cea0b2c71ce99d279a758edb6db6db74d2ebc96625050c03b78e18e18e48f0a0638c38c38c380c70c71e0638638638638639239238f031db6db6db6dba6975e4b31281c2770161e71ce39c738e79e0e71ce99d33c678ea674de39c739a734e39d53d7073a6764e39d73ac71ce5cf2c71ce99d279a758edb6db6db74d1ebcac625050c03b74714714714714795051c51d11d11c51e1544744f1471475471475471470f051d3fe14754714754744744f14744f147447307147507a9051d11cc1cc1dc1c51d51c51d51c51d51c51c51c51c51d51d11c51cc1c51d51db6db6db6dba68f5e4b353128287031d
def Y86 := o2 W F7 8 0x146689221e0580f80f887303a21e21c443c43a8ed10f10f01e0e01b10f10e9c8878878878874e407c07b6db6db6da24515a3de1cd792ca0549dc072e8e51ca394760e51ca3b6db6db62a289d1f04f0bc962a4cc017b2451980a860300704c071b6db6a23535247bc2f25940a93c00615ff001c0e36db6a1f5247b9af25940a933804450e50e90e90ea2b288c50e50e50e50f52143b43a43a43b03943d0ac0e81ec0ec1e50ed0e50ed0e50e50e50e5fb243ba90143943b28768760728760f287650eda1d943b287690eea4050eda1d943b2876c0eca1db438a68f785e4b280918702efa1f44910f02c07c07c4397dce21c443c43a89ce21e03db710e1b8876e21db6dc4388f78735e4b28091770150a394728e51d83947651c388e0a3c7c13c2f25848b30054c9143e02a17cc1b6d8a6a48f785e4b28091780093
def K74 := o2 W F7 8 0x6706706756033833a96c0ce0ce019c19c19c19c29c29c19e0c190e8623033853b6db6db6db74d491ef09680504ee02dd9c3386714f0c30f94ae14edb6db6db7491ee69680504cc0171b6dba48f824b4028256004dce0ce0ce8ce0ce8ce8cea4f03389a0ce2e033833a33833a92c0ce0ce0ce0cf0e033a33853853833853c1a0ce85e14e85e0ce14e85e14e85e0ce8ce88e953223833986c88f461a8111c19d19c29d03db6db6db6dba68f84785e4b2828702e4ce19c33a91c19c338678ce19e3819e338670ce19c53c34538a70ce29e178a785e19e3386730ba23a53d09c33c4788e19e338a7a0edb6db6db71f02f0bc96504ec04079c19c19d48e0670672e03383380670670a70a70a70674a588c070184c0cedb6db6db6dd35247c22f259413b80af670ce19c538a714e19d1860f251c19db6db6db6e923e05792ca099803668728748748751f946e287287287287a90a1da1d21d21d81ca1e8560740f60760f287687287687287287287305921c9ca90143b43943b43b03943b07943b43b43b70a1da1ca1c5c287134a1da1ca1da1da1cf8c0ec1e50ec1edb6db6db669145ea68f785e4b28152870346
def k43 := o2 W F7 8 0x19c33c3433a9cc19c3386785e19c338670ce19f1829f13a2714e19cc6e0cf41c33e07a0ea7b427a0e29f13b6db6db6dc7c4bc39af1413b00db4914de81f81e4921e43e0790edb6db6db71f1304f0bc504cc01859c19c19d580ce0ce0ce0ce0cea7303383380670a70a7067830643a18cc0ce14edb6db6db6dd35247c4bc2f1413b80b7670ce19c53c30c5e537853b6db6db6dd247c4b9af14133005c6db6e923e260978a095801374e69cd3aa753394be34e69d93b27a4f4d64e8bcd39a734f6c34ee9cd3ba770e69cc5654ee1d93b0f70e69dd3b6db6db6dd347bc25a01414300e1e752d8338670ce19c33c343386785e19c33867960a794e29c53867313833c8790ea634270cf81e438a794edb6db6db71ef0e69680504ec036d4ae90f4481f2490f21e43c876db6db6db8f82784b402826600c1
def y23 := o2 W F7 8 0xdb6dc539af25940692b0026c9c49c49c49d0bd0bd52e12712742742712783509d0bc49c49c49c49e0d12742f42f024e85e84e85e24e85e24e85e24ea8f093a9824e85e84e85e85e7c42742f427127325849d0bd03d03d09d0bc49d03c49d0bc0bc4d6db6db6db6e9a3de1792d10a0a1c0c864e49c93c3513c2f84e89c939278692785e49c93c2f44f0bc93aa2c49c93c2f24e49e17a2785e49cc8e88ea9342788e89e1792788e49c17b6db6db6dc7b9af25a21413b010dc5223c478a44788ea8740f88f11db6db6db6e3e09792d10a099803373833833833aa2c0ce0ce0ce0ce0ce0ce3c0670670670a70a70a7067067067150c860670676db6db6db6e9a723de1792ca09dc065338670ce19c338a714e29c3398fca870676db6db6db9c8f735e4b2826600e6db6dce47c12f259412b0026e9cd39a754ea9e53cb4d3b2753f94ee34ea9d179a734e69ed869dd39a774ee1cd398eca9d47b2770ee1cd3ba76db6db6dba68f89785e2828601c3
def K57 := o2 W F7 8 0x9e91d2384f48e91d566a224709e91db6db6db6e09e1792d14a0998035b383383387419c19d56e0670672e033833833833833893893812706702f06783094a6033833aa8cdb6db6db6dd3453c2f25a29413b80d3e70ce19c3386724e19e18ab306754f9b6db6db6e29cd792d14a099803676db71504bc968a504ac009b13913913913913913c13c1397089c89e09c89c89c89c89e09d21d21d21d21d21c36db6db6db74cf0bca4968a504ee02e954e487447447551911d11d11d21d21d11d41d41c223a23a7111c1c8523888e88e88e88e5c6db6db6db6e99e1792d14a0349dc064ea7c038150e36db6de1cd792d14a03499c0212a7cdb6dba68a785e4b280d2670066
def K33 := o2 W F7 8 0x338670ce19c339270cf0c56d83383dcdb6db6db748e6bc968a504cc01b3b6dba4825e4b4528256004dce0ce0ce9c0670670672e033833ab4c0ce0ce019c19c29c19c29c29c29c19c0bcca60678305436033833b6db6db6db74d1f14f0bc96504ee037f9c338670ce29c538a70ce64f43159e0cedb6db6db71f14e6bc96504cc01c9b6db8f8a825e4b28256004d93893893c13893893893893893b3049c49c49e09e09c7824e24f04e24e24e48e48e48e091c91db6db6db6dba68f785e524b2827701a099c37ab0c99d33a674ce99d3786f4ce9bd33a6f4ce99d576c4f89e9a99d37a674de93c37a4f49e99d37a6749eaaf2aacdb6db6db74cf0bc968a5050c03bf9c338670de19c378670de19c3386f0ce1bc33aadc49c9386724f0d0ce1bc3384f88eabf06788e19c3786788e49d54e6db6db6db78735e4b452827601d9
def W29 := o2 W F7 8 0xaf344788f4481f41e23c4788edb6db6db71f04f0b496504cc01879c19c19d380ce0ceaf703383380670a70a70a70670670678305436198c0ce0cedb6db6db6dd35247bc2d259413b80b7538a714e19e1865f2bcc19db6db6db6e923dcd692ca099802e76db7491f04b496504ac009b2722f12722f127127575849d5c6127a27227227127a27227a27a272e893893893d13d138127a27127127a27227a2712722f12722f12756b849e89c49e89c89e89e89cf844e45e50e24f44e44e65b093943943913d13893943893ab2c44e10336db6db6db74d1ef0bc968a5050e06d12712756f849c49c49c49c89c89c3a24e24e049c49c49c49c89c49c49d5a61271271271272272274e093995cae711389383fcdb6db6db6dc7bc39af25a29413b80ff56d8a8159e4a36db6e3e09e1792d14a099c02273833833a7019c19d5be06706700ce0ce0ce0ce24e24e0ce44e0cf061294c06706707d9b6db6db6dba6a4785e4b45282770186
def t39 := o2 W F7 8 0x14e29c53867862c2cb1b0676db6db6dba49f735e4b2826600b9db6dd24fc12f259412b0026d89961e247247247247287287287050e50e48e48e48e5c247072142e1239239239238f091c91db6db6db6dba69f785e4b2821277019fb0b00e25038db6db9f78735e4b28212670084b0b36db6e9a91e1792ca08499c019b6db748e6bc9650424ac009b672ce59d33ac0cafb1672ce59cb3b2764f49e9ac9d17b2765e59db39676ced1cb399ac99da3b472ced9d93b0f6db6db6dba68f785a4b2828601c5ceaf70670ce19c338670ce29e1a19c53c2f14e29c53c2f0cf19c33999c19e23c4757fa13c470cf19c53e076db6db6db8f78735a4b2827601b8
def y22 := o2 W F7 8 0x670670674e033833acec0ce0ce019c19c19c29c29c29c19c19c19e0c150d85e3033833b6db6db6db74d491ef0bc96504ee030d9c338a714e29c33c30bb64a3833b6db6db6dd247b9af25941330067599961e247247247247247247287287287050e50e48e48e48e5c2472472472e1238390a17091c91c91c91c7848e48edb6db6db6dd347bc2f25941093b80f2585807038940e36db6e3de1cd792ca08499c0236ce59cb3a6759596462ce59cb396764ec9e93d3593a2f64ecbcb3b672ced9da396758b933b4768e59db3b2761edb6db6db74d3ef0bc965050c038b9d63e0ce19c338670ce19c53c34338a785e29c538a785e19e33867589833c4788eb2742788e19e338a7c0edb6db6db73ef0e6bc96504ec037163688f11e8903e83c4788f11db6db6db6e7e09e1792ca0998030f3833833a7019c19d63e06706700ce14e14e14e0ce0ce0cf060a86c587819c19db6db6db6dba6a49f785e4b28277016e
def E24 := o2 W F7 8 0x5ada9a923d812c145580126923d812c1051400d33833833833ad4c0cf0e11a019c99c19c99c19c19c19c99c19c99c19c99c19c99c99cf80ce14e0ce14f44e0ce14e0cf44e14f44e14f44e0ce4ce0ce4ce48e0ce8b31138339238339a844e45e48e0ce4ce14e48edb6db6db6dd347bc382f25941438183e706700ce0ce0ce0ce0ce0ce0ce0ce9c0a70a70670a70a70670675a7819c0bc19db6db6db6db8f7873705e4b282770173946db6dc7c13c382f25941338030e71670671670671670671670670675a3819d67e067167067591819c59c19c19c19c59c59c033853833c93853c93833c93853c93833853853c938338b38338b38a38338b3893acdc0ce2ce24e6730338a38a38338b38538a3b6db6db6db74d3f1ef0bc965050e065d9c19d67606706706758f819c19c19c19c19c19c19c033853833853853853833833accc0ce66f2d0c0cedb6db6db6dcfc7bc39af259413b80dd4a396360db6db9f8f82785e4b282670077
def b88 := o2 W F7 8 0x21816be5bda194d491ebc96100a2ce00eb6b6a48f5e4b08041560049945b982dbd0c5b1a48b5f535247bc3025840b3804cc605ada923dcd812c205580156c038c2dad4d1ef0be96102ac00c3c0805b385347bc25840182b002f710a68f780802045003fd316b6a48f78604b071560054
def F99 := o2 W F7 8 0x922e6c01c33d81c071b6dd35247bc2f2591040bc0050e772e5c1c6dba48f735e4b22081670073c5247bfaf25840ab0020e70670674e033833ae3cd80670670670a70a70a70675c59ae1cc19d6fe5bba9a923de1792c205dc04e7386714e29c538676b8300ceb7b2dcd491ee6bc96102cc016bad8c8c5bda923de1792c201c59c01aee0c18700b1181c0e2dbc1ca68f785e4b0806167009ee01c8c8f735e4b08061560054
def P12 := o2 W F7 8 0x248bbb00701c34181c0701c2f181c071b6db6bb3535247bc2f25941113c0075e7f250385db2edc1c6db6d75ea48f735e4b282226700a7db6dd247bfaf259412b0026c9175e00e0382a19ec0e038db6c535247bc2f2594040bc005c677250381b62923dcd792ca02059c01c73833833a7019c19d74e06706700ce0ce0ce14e14e14e0ce0ce683033833b6db6db6dae7cb93535247bc2f259113b80b9e70ce29c538a70ce67f2e8c19db6db6db5cd971ea48f735e4b2226600dbdb6d72ea48f7f5e4b222560058
def l94 := o2 W F7 8 0x36db748f4e6bc96504ac009b76e5eb963657997a65e195b653794ae461a5c21736db6db6dd247c12f259413300816db6e9209e9792ca095801376db7491f04b896504ac009ba4c1b6db7491ee6bc9650284ce00d1271275e3849c49c89c49c49c49c49c89c49c49c49c49c49d9824e24e24e44e44e3c227345849c89c49c546db6db6db6e9a3de1792d24a09dc070e4e89c9392724e49d1392724e49c93a27343978644edb6db6db71ee6bc9692504cc0213b6db8f825e4b4928256004d
def d29 := o2 W F7 8 0x6717019c9c5fd99a0ce0ce0ce0cebf72fbcbe7033938268067067067591819d5f60670a706733029d7960670a7571819c29c29d4ee06752f819d2b647f819c4d5df9756352d80ce6b71aac0cea4b28dc27b033887c14e16f36db6db6db74d491ef0bc965050e065d9c19d67606706700ce0ce0ce14e14e14e0ce0cf061294c067353819c19db6db6db6dba4a18f785e4b282770159ce0ce019c19c19c19c19c19c19c19c19c19c29c29c29c29c19c19d1f6830d465f9819db6db6db6dba6a48f735e4b282770184e00db6dba6a48f825e4b282670064ce0ce019c19c19c29c29c19c29c29c19c19e0c4531869f033a8ccbeb033b6db6db6db7491ef0e6bc96504ee02b7280382c0db6dba48f82785e4b282670079ce19c33ac7c19d5ee0ce19c338a75e38338a756f8538a714ea7306752d833aeecba70673598d365f197b65e784ee0ce21b0a70b59b6db6db6e923dcd792ca09d8080af7c1c0db6dba48f82735e4b282670072
def E39 := o2 W F7 8 0xe306cbe3423c23b05d08f0a423c23c23c23a7211e11e84a07a0780fa07847a07847847847847108edb6db6db6dc7c13c39af259413b80d6def8381281c6db6dc7bd3c39af259413380424a04a39281b6db7451f04f0bc96504ce00fd81e60597d65ed969e88f11d38b432c9d11d5fe88f11d80ea0eae72afd41e83d0781ea9350753da23a98c8b71b1d11e23a8ed11e23888d41e83b6db6db6dc7c13c2f259413b01154a36db6e963e09e1792ca099c0186f5c944a36db6e3e09e9e1792ca099c01e2f4d11e2911e8903e83c4788f11db6db6db6e3e09e1712ca09980332f3d0a423c2908f08f08e6c3443c438887847c0707211e11e11e11e11db6db6db6db8f78735e4b28142770152
def L31 := o2 W F7 8 0xdc601b1331ee6bc9650122ce00bf8718718718718799061d21d21d21c61e2548748f187307307307187507a9061d21cc1c61d61c61c61c61cdbe18758718748718748f307707707030e30eb0eb0ebc1875871870f061c1d18758718758748748f18748f3077077073e0c3ac3b6db6db6d96461ba9a3d792cc4a054a1c0dcf0e30e30e30e30f320c3a43a43a438c3c4a90e91e30e60e60e60e30ea0f520c3a439838c3ac38c38c38c39b6c30ec61d21c61d23cc1db838187187630ed61d8c3b187630ec61d8c3b487630ecc1db8381876b0e29a3d792cc4a02461c0b83676ced9d85e61397fe5ab9b3b675a5965e6ceb0736765ecbd5de563997aa6ccbd5066cea6b3674b1920e45f8dae52994861419b388accbc2f66db6db6dba68f785e4b28296022ace8ce0ce8ce0ce8ce8ce019d7ee06706713419d19c19d19c19d19c19e1c0674670674670674670674670a742f0670a783419c29d0bc29d0bc29d0bc29d0bc19d19c19d19d09d206067369819d11d11d85642735111c19d19c29d81db6db6db6dba68f78735e4b28287034888e88e88e88e5c4474474e03826223a23afcc88e88e88e88f0a223a23a23a238f111d11e4450750740f507447447447447088e88edb6db6db6dd347c13c2f259413b8108df797ce5a998468ceb472cad19d6068cf19e17abacac342f85ea9742f85f0bd4fe8cea6722ec6cf46751f983e609980613fa33889d0bc2ee6db6db6db8f78735e4b28286021fce0ceb3b03383383383383380670670674e033833833853853853853833833c188a630d9660b819db6db6db6dba28f78735e4b2827701ac
def I87 := o2 W F7 8 0x36db6e3e09e1792cb4a099c016241d20e90762b84286488890780a80f407a03d20e907483b14c29120e907080f407a41cdfe483a41c6c483a41d01e907483938907483a41d2c48382c01a907483a41cac407a03d20e90727120e907351b6db6db6db244625a9a3de1792cc4a054a200c3244a1281e41d89e907907a0737da41e41dc920f40f20f20e02c03641e41d5920f20f20f40f40f20f20e9c9076db6db6db488c4747b9af2598940a93b80efe278640320a86f700701c1504c071b6db6c43534cc7bc2f25940a93c00706f300e00e36db6c3f4cc7b9af25940a9338044483a41d20ec470850c911120f01501e80f407a41d20e907621852241d20e101e80f4839bbcd20ed20ed20e80f690769076d20edb69076d20edb6d20eda41db4838a68f785e4b312809188025391284a0790761fa41e41e81cdd6907907723a07720e1b6e41db6db720e1c8388f735e4b3128091770140c3f0c8064150dce0db6d8a6998f785e4b280917800a0
def d17 := o2 W F7 8 0x18f61500a801c0707be0701c6db6dba6998f785e4b281d27800c1f6cc7736db6e663dcd792ca07499c01cb6db7331efcbc96504ac009b27093849d8de093849c2d093849c24e227093889c44e127093849c24e12723424e1271b024e227093849c24e1270938d8127113849c24e1270c812709380bc24e02f6db6db6db6dba68f785e4b312d28288028d938939139138938938938127127227127127127127127227127635849c0bdb6db6db6db8f735e4b312d282770160db6db8f825e4b312d282670058a70a70a70a7631829e2c234053853853853953853953853893853893d13853893893d1385395385395385395385395385395395380a7a27127a270a72a72870a7461889c29ca1ca1c29ca9c49ca1c29cd422722f6db6db6db6e9a3de1792cb4a0a1c0c3a9c29c05385385389389389385385385385385385380a71270a762f829c29c0bdb6db6db6db8f78735e4b2d28277016e
def j63 := o2 W F7 8 0x19c338670ce19c3386724ec9b041cdb6db6db732e6bc968a504cc01a1b6db99825e4b4528256004dce0ce0ce0ce0ce0ce0cec9303383383397019c19c0338538538f019c29c29c19c64387819c29db6db6db6dba6998f89785e2827701a0ce19c338670ce70b323cdb6db6db7331f12e6bc504cc015fb6db998f89825e28256004dce0ce0ce0cec870338338338338338338338538538f019c29c29c19c64383819c29db6db6db6dba6998f784b4028277017cce19c338670ce703320cdb6db6db7331ee69680504cc015fb6db998f824b4028256004d
def t20 := o2 W F7 8 0x338670ce19c338a714e29c33b2cccbb0676db6db6db9f99735e4b2826600e6db6dcfccc12f259412b0026e599b6db74d32f0bc9650424ce00cdb6db99735e4b2821256004d93893b2ac24e24e44e24e24e24e24e44e24e24e24e24e24ecc1271271272272271e1139c5c24e44e24e2a36db6db6db74d1ef0bc968e504ee03872724e49c9392744e49c9392724e713329cdb6db6db71ee6bc968e504cc01d1b6db8f825e4b4728256004dce0ce0ce0cec9f03383383397019c19c19cb80ce0ce019c19c19c19c49c49c19c89c19c940670670859b6db6db6dba699785e4b452827701b8
def C62 := o2 W F7 8 0xce19c538a714e19e18727334cdb6db6db7471ee6bc96504cc01879ae669836db6e663e09cd792ca099c01df6db732f4e6bc96504ac009bb6dba38f825e4b28256004dccb251ccbb329cc9b323cc831c8cdb6db6db7331f04bc96504cc019fb6db99827a5e4b28256004de3e01c6db6dccc7b9af25940a1338038e70670670670672e033833b2fc0ce0ce019c19c19cb80ce0ce0ce029c19c29c29c19c19d96e06715019c19db6db6db6dba69f99785e4b2827701c7
def L84 := o2 W F7 8 0x29c29c29c29c29c29c49c49c49c29c29c29c053853853853853893853a4873b33ec14e05edb6db6db6dccc7b9af25989413b80c7edb6dccc7c12f259894133802c6717019c9c06706706706767999d6671819d67e0670f09c3e03383387826806706706759f819c3c170f80cecc30338780ce14e0ce66053b2bc0ce14eca3033853853b25c0cec8b033a5ac90f03389ac7f1a80ce74b1cdc0ce0ab314c29303387814e18736db6db6db74d331ef0bc965050e07159c19c033833833833833833833833833833833833853853853853833833a42c73333bcdb6db6db6dd34cc7b9af259413b80c37006db6dd34cc7c12f259413380326706759d819c19d380ce0ce0ce019c19c19c19c19d380ce0ce0ce14e14e0ce14e14e0ce0ce8a1cbc0cec4f339c0cedb6db6db6dccc7bc39af259413b80f04a3928038940db6db998f82785e4b282670087cecdf0670ce19c33acec19c33b2fc19c338670ce29d9560ce29d93e14e29c53b24c19d90e0cec7b0673a38e5666d999e663851e0ce29c3066db6db6db998f735e4b282760220
def K39 := o2 W F7 8 0xa714f2c14e29c538a714f8c24e89c938a76498538a714f29c53ca714e29f1392714e75b0a788f11da3684f11c938a790edb6db6db71f12e6bc62504ec03c7148a323d21f03b6db6db6dc7c4c12f1894133004b53853853853a93a93b44c14e14e14e14e14e14f06853a17853893893853c9824ea4e14ea4e14ea4e14ec8b0538d814e85e14e85e14ea4e24ea4ea4e049d49d09c29ceae0a75275070a740f5071275270a7527507391b6db6db6dba68f784b4031282870317a714e29c53cb0538a714f4c24e49c938a76438538a794e29c538a794e29e9392714e753447687a138a788f11c938a790edb6db6db71ee6968062504ec03c7148a320d21e83b6db6db6dc7c125a01894133004b53853853a53853a5385389a14e14e14e94e14f16053a53853893853893c1a14e24e85e24e85e14e94e14e26853a53853a53853a53893a17893a17853a53a138539d3c14e90e90e14e94e24ec0e90ed07213a17b6db6db6db74d1ef0bc965e5050e060d21c4548789121e8440f6074874874872e24383826243a43a43a43a438f181d81d21d21d21d21db6db6db6dba68f785e4b3e2827701a1a7053829c14e0a767f814e0a713414e0a71b014e0a70538d80a7053829c6c053829c14e127093829c24e127053829c14e0a705389a0a70538053849c14e0a724873f029c32029c14e02f6db6db6db6dba6998f785e4b312828802cc
def l75 := o2 W F7 8 0x670ce19c338670ce19d13b4ecd2b36db6db6db9af2c25a29413300686db6e0979612d14a095801374cc3210a0a46978340160580e0580e118db6db74cf0bc968a62501a4f001d3a560a40e36db6dcd792d14c4a03499c01ef4acdb6dba6785e584b280d2670066db6db9af2c25940692b0026c4e44e44e84e44e45e84e44e44e44e44e45e44e85e84e44e45e44e45e44e45e44e45e44e85e84e85e44e44e45e44e44e44e85e84e44e45e45e089c89c8bc8beb844e45e44e45e84e44e41e81e84e44e41e44e45e05e0e913917817b6db6db6db74d1ebc9688625050e068d4e14e14e14e14e14f06853b13853b13b13b47c14e168538b814e85e14e85e44e44e14f46113b13853b13853b13853b25c14e36053a17853a17913b13b1382276274270a73af829d03c29d89d81cd46072276270a7627607391b6db6db6dba68f89785e31282870335
def u90 := o2 W F7 8 0xc9b354cdb6db8f825e4b4531282670074ce0ced5703383380670670670670670670672e0338338338f019c19c19c7824e24e24e0ce0ce24e05e7670338338338a8db6db6db6dd347bc2f2c259413b80f8e70ce19c3386724e49c339273b19aa66db6db6db8f735e584b2826600dbdb6dc7c12f2c259412b0026d3857853857857b52c14e14e14e14e14e15e15e3d0a70af0a70af0a70af0a70a70a723489d1c22783429c2bc29c2bc29c2bc29c2bc2bc05385785797429c2bc29da8622763029c2bc29c29c2bc23c3508f0a70af0a708f22769b829c2bc0bc956db6db6db6e99e1792d14c4a0a1c0db69c538a754e29c53aa714e2bd138a744f0d14e29d538a714e2bc538a754e29d538a769f9138c76a38538c714e29c63a27699853a876db6db6db735e4b4531282760206c718f1411e31d43b4ecdb6db6db704bc968a62504cc01579c19da7e0670670670670672e03383383397019c19c19c19c19c19cb80ce44e44e089c19c0bc19c19c19c946979b6db6db6dba6785e584b452827701d9
def Q38 := o2 W F7 8 0xa70a70a74a70a74a74a76bd829c4d0a70f029c29c29c49c29c49e0d0a742f12742f12742f0a74a70a74a70a74a70a7591829c5c0a74a74a7014e85e24e85e14e94e84e14ed73053a53a4396890e14e94e24e81e14e94e90e6a36db6db6db74d3ef0bc96625050e066f4e29c538a714e49e1a49c9392785e29e538a758f8538a794e29c53ca714e29c93c2f14ed6f4476bba13c4714f29c93c4714f21db6db6db6e7dcd792cc4a09d807ee23c5223c4758da43c0f88edb6db6db73f04bc9662504cc0173ade21561e00341502c0b01c0b01c131b6db6e9a7de1792cc4a0849e0037ec2c1482c0e36db6e7dcd792cc4a08499c02129c29c29c29d29c29e2c0a70a70a70a71270a7127a270a7127127a270a72a70a72a70a72a70a72a70a72a70a72a70a72a72a7014f44e24f44e14e54e84e14e44e14e50e50e14e54e24e50e14e94e44e45edb6db6db6dd347bc2d2598941438179c4e227113889c44ed63089c44e46889c44e8e089e04f02763044e2270227113a38227113c09c44e227113889c4d113889d1c113c09e04e36089c44e227113b28c227113b190278138113889d4c113889c44ed5b089c44ea600bc44e76f089c2a409c44e113089c05edb6db6db6db74d1ef0bc968a6250510077d13913913a13913913822722742722722722742722722764f889c89c89c89c89c89c89daae2272273b59abe2270879b6db6db6db8f735e4b45312827701e1
def P52 := o2 W F7 8 0xa70a70a70a70a70a71270a71271270a70a70a7014e14e14e9c0a70a71270a76cd829c0bdb6db6db6db8f73705e4b3128277018c946db6dc7c1382f2598941338030e70670670e70670e70670670670e70670670e70670e70670670670678670678670678670678670670670a70a71a71a700ce14e34e34e7c0670e70a787019c29c49c19c39c31c29c69c19c29c69c19c1bc31c19c49c31c29c49db6db6db6dba68f705e4b31282870337a7053829c14e0a7053829db1e053829c4d053829c3c053829c4d053829c3c053829c029c24e0a7093829c24e127053829c14e0a7053acfc0a70538b80a7053b30c0a70538b80a70538053849c14e0a76c3814e777029c1a029c14e02f6db6db6db6dba69f8f785e4b31282880360a70a70a70a70a70a7014e24e14e24e24e14e14e14eb3b053853853b2fc14e14e14e24e14ed830539dccd8b053b6db6db6db73f1ee6bc9662504ee03a728e65d9b6db73f1f04bc9662504ce00e9b0621596e00341502c0b02c0702c0704c6db6dba68f785e4b31282127800e9cb301629038db6db8f735e4b3128212670084
def C21 := o2 W F7 8 0xdb6dba58f825e4b31282670058ccb251b6db71f04f4bc9662504ce00df0a42908f08ecc7423c23c239e3d10f10e221e21c2c8478478478478478478474e423b6db6db6db71ee6bc966250284ee03014e0a7053a580a7053829db5e053829c1d053829c14e127093829c24e127053829c14e0a7053829c4d053829c029c24e0a7053c142494a1e0c0a708a0a705380bdb6db6db6db6e9a923de1792cc4a0a2009fe9c29c29c49c49c49c29c29c29c29c053853853853853893853c2892650efe6d5829c29c0bdb6db6db6dba48f735e4b31282770196a401c6db6dd247c12f2598941338036e712f06712f12f4e8338338338338338978339580ce0ce0ce25e0ce25e0ce0ce25e0ce25e0ce0ce14e25e0ce14e25e25e029d67e0670a712706712f10f06712f10f894b4ae0338879dec29f033893887853897893b6db6db6db74d491ebc96625050e06254e0a7053b67c0a705383a0a7053829c14e0a7053829c6c093829c24e0a7093849c14e0a7053829c14e46829c14e0a727014e0a717014e0a700a7093829c14e0a70680a7017829c14e02f6db6db6db6dba68f78705e4b312828802cd
def C63 := o2 W F7 8 0x14e14e029c29c29c29c49c49c49c29c29c29d9be0a70a70a70a70a71270a785124ca1e7cdcb36db6db6db7451ee6bc9662504ee03319d9be0ce19c338678e0670cf19c338670ce19c53cb0338a794e29c538a794e19e338673cd833c4788edc742788e19c53c876db6db6db8f76735e4b2827601edceb3b0670ce19c33c7033c670ce19c338a78686714f0bc538a714f0bc33c670ce79706788f11d29e84f11c33c6714f81db6db6db6e3de1cd792ca09d8078ac6e79b9684785211e11e11e11e1484784784784784784766da21e21e21e21db8e8478879078478470db6db6db6dc7c139af25989413b80d9d2335c1c6db6dc7bd39af259894133803c520669836db6e8a3e09792cc4a099c01d734d11e2911e4921e43c4788edb6db6db71f04ecbc96504cc0183b7e6dd9b166bba23c4788f11dabe6a3a23c4788ed1b44768799f666798d690f21e43a53d11e23d074e5918e3c9a23c4788f11e43c876db6db6db8f825e4b3128276020d
def d95 := o2 W F7 8 0x670670670e70670e70670e70e79e033873833833833873833873833833833833c33833c33833c33833c33833873833853853c380e80670a7870acae033873853c380ce1ce14e24e0ce1ce18e14e8d30338539680ce0de18e0ce1ce24e18e14e18edb6db6db6dd347b92f25989414381ba49c49c49c49c49c8bc49c89c89c49c89e89c89e89c49c49cc9c49cc9c49cc9c49cc9c49d51c49d51c49e89c89e89c49c49c49cc9c49c49ea412712722712732712732714754714712714799051c49c89c51c49c51dc1db6db6db6dba68f5e4b3a3128287031f94e94e94e5e253b7ccdeb378cdb3369cda3365c94e94ed9335fc94ed6b253a17a17b59cd4f21793a85ed27217b48c94ed172539b894ed0b340ccf731ccc672539b876042f3350bd3a64a74b9922e4678f5e4a705b98b661d854e4a711790bc3264a7051807e01b9b6db6db6dba68f785e4b312829703a8a74a70a74a70a707429d29c29d29c29d29c29e2c0a70a74a70a74a70a74a71275270a712793049d49c49d49c49d49c29d29c29d29d29c053a53853b3cc14e14e94e94f5c0a74a70a74a70a70a71275270a74a7427489829cf564476f7909ccc4470a71274470a74876db6db6db6e9a3dcd792cc4a0a1c0eca43a23a23a238f111d11d580e03888e88f0a223a23a23a23c2888e88e88e88e90e88ecef243a43a43a83a23a23a2386db6db6db6e9a3e09792cc4a09dc07929db5e0a76cf829c29c29e2c0a78a70a70a70a712783429e0bc49e0bc49c49c49e0bc29e29c29d9d60a7631829e29c29e29c29e29e29c053c17893c178539e9c14f14f10ec57443b79d04f10e14f14e24f01e14f14f10e03336db6db6db71ef0e6bc96625050e0663b566cda21e21e21d5912443c43c0b01f01f01f10ece7317d10f10f10f10e203e03e21e21e21d6910f10f10edb6db6db6dc7c13c2f25989413b80e56efa53b63cd7b4a794f29e93b58cd4b527a4f49da3e94ed1333fcce331bd29dbb694f29dbae94f49e93a73c8cb1e8cdd3370cdb70a8d29e93863d29c0766db6db6db8f735e4b3128286024b
def J71 := o2 W F7 8 0x301b618a6998f5e4b312800178006691c91c91c61c61e6424724724724724789521d23c61c91c91c91c91d41ea42472472472475871875871870f091c61c61d61d21c61cc1dc1dc1c123923ac3ac3af091d61c91c3c24705d861d61c91d61c91d23c91d23c91dc1dc1cf848eb0edb6db6db6dd347af2598940e94381b0e9c69c69c69c69dc261a71a70af8a78a7707a29dc161a71a73273277039c060c73319c34f44f44e34e5e0d397834edff0d397914e4ec53a6dc34e977246c64e8d71ecc2cf0d3d13865c64e45e64edfb057803cdb6db6db6dd347af2598969414b818253853853853853853853853c53853c5385385389389391791780a71278b029c49c89c29c69c29c69c29c69c29c69c29e29c29e29c29c69c61c49c8bc29c61c29c89c61c49c89c49c8bc29c2bdb6db6db6dba69f5e4b312d2828702cfa70a70a70a70a78a70a70a70a70a78a70a70a7427427c3029d09f09d09d09f09f09c053853857853857853c53853c53853c53c538f429e29c29e29e29e7814f14e14e15e50e50e14e84e50e84f84e14e84e84e84f84e14e15edb6db6db6dd32f25a2989694143819ad3853853853853853c53853853853953853853893893c93c93812712712793029c29ca9c29ca9c29e29c29e29c29ca9c29ca9c29ca9ca1c49e49c29c49ca1ca1c29c49c49c49e49c29c2bdb6db6db6dba68f895e312d2828702c3ce0ce0ce0ce0ce0ce0ce25e0ce0ce94e0ce0ce0ce0ce0ce0ce0ce0cf24e0ce0ce14e34e14e94e0ce14e24e0ce34e30e0ce24e0ce24e90e0ce24e30e14e34e24edb6db6db6dd34cc7af2596941438136e70670670670670af067067067067067a27067a2706706706706783419c19c19c29c29c29c2bc19c19c29e89c29cc9cc1c19cc9c89c23c19c19cc1c19c89c49c29c2bdb6db6db6dba6995e4b312d282870283
def Z10 := o2 W F7 8 0x3383383383383383383383383385385380a70a77198f7671d9c566db6db6db6e663d796d2cbca09dc05020cdb6db998f6c5e4b2f282670062ce0ce0cee3303383383383383380670670670671271271270670673db85a60676db6db6db6e9a663ddd792ca09dc05bb38670ce29c538a70ce3db020cdb6db6db7331ee6bc96504cc018bc5610f10f18718790718718718718718702d30c38c38c38c3b6db6db6db74d331ebc967c504ee0269066db6dccc7af2da59f14133803148e247107891c41e247123891e40e247123891c31fc2471838c1c60e1e0c1c48e3071838c1c3c123891c6c123891c48e2471f99c46123891c48e2471238782476db6db6db6dba6998f5e4b31281d288027be0982609801c83036dc3e6dba6998f6a5e4b312827800ac
def w49 := o2 W F7 8 0x1140701c1304c71d8038db6db74d331ed8bc9662504f001619c19c19c4bc19c4bc19c4bc19c4bc4be780ce0ce0ce25e0ce56078019c19c19c19c4bc19c4bc19c4bc19c4bc19c19c29c4bc19c29c4bc4bc053b30c0ce14e24e0ce25e21e0ce21ee570338978879682f3033893887853897893b6db6db6db74d3f32bc96625050e067907983b03983b2dc60e60e60e60e261839839839839838bbc60e60e60edb6db6db6dd34caf2598941093b80a96706706706706722f067067067067a27067a27067a2706706722f06722f067a27067a27a278e833917833d13833913917833913d13913b2bc0ce44f44e44e44f44e44f44e0ce45e60e0ce44e7cb0bac0ce44e60e44f44e44e4a913d13913b6db6db6db74d1ebc968e625050e06bd9c8bc19c8bc19c19c19c8bc19e89c19c19c19e89e89c033d13833d13833833833833917833833853917853b28c0ce14f44e14e14e44f44e0ce45e60e0cf44e44e1a8b9c0ce14e60e44e44e117053d13913b6db6db6db74d32bc968a625050e05f19c2bc19c2bc19c19c19c19c19e29c19e29c19c19e29c19c19c19c2bc19c5c0670af0670670a70af0a78a78a7014e14e14ec97033833857c43833c53c439a80cf10e7c7053c438b8c0ce14f14e14edb6db6db6dd34cc7c4af1894143816f67033819c0ce067033819c0ce067033819c019c0ce0670338d80670338780670338d8067093849c24e024e127645824e1270f00ce0670338543e185b60c8067093b6db6db6db6dd34cc7af25a018941440142671a706706706706706771f819c4bc19c19c4bc19c19c19c19c19c4bc19c19c4bc19c4bc19c19c29c69c29dc6e0671271270671a71870671270671273df85ae067127187187717849db6db6db6dba6998f5e4b2f2828702b3
def F11 := o2 W F7 8 0x538a714f2c14e29c538a724f4c24e49c93d2714f29c53b8cc29c53ca714e29e538a714e49e938a73f1a23823d09e238a724f11c53c876db6db6db8f735e4b3128276020fc1d11d11d11dcee20f739911d11d11d11cc1e8544760f4474477077075e223b839838d860ee6f2238c0c88ee0e88ec1e88ec1e60ee0e88e60ee2f183a83b41c88e88e60ec1e60ee0e60ee0e88ee0e88ee0e60e60e88e88e88e88e60e60ee0edb6db6db6dd347af259f189414381b2c290a42908f08f08f08f08f08e08f38ad20f20f20e301e41e11e41db6db6db6db8f5e5b4b3e3128277014788e88e41e88e88e88e3c44720f20f44744744744750720f50720f5075074474475076db6db6db6e9a7d792cf8c4a09dc05fb38338338338338f019c19c19c19c19c89c89c41844e44e3c0670671471471470676db6db6db6e9a3d792ce0c4a09dc05e34e5e0d39d834e34e34ee67097b69c34e5e097b96c34e34e25f24e4ec93b94d24f24ee4f493b92ce470d38d3b90c34ee07380c1a0667b869e49e49c69d2f648f869c1867139c361a73ef8fb617f84669270cd869c15e12f6db6db6db6e9a663d792cc4a0a5c0ca33819c0ce8e019c0ce00ce067033819c0ce26819c0ce1e019c0ce26819c0ce067033819c0ce067033a58067053829dc7e053829c029c14e0a773180ce0670338343eb9cbe033829db6db6db6db6e9a663d796d2cc4a0a200ae338338338067067719819c19c19c780ce0ce019c19c19c19c19c29c29c29c19c19c19c543e9819db6db6db6dba6998f765e4b2827701a6
def l60 := o2 W F7 8 0x670e70670670e70670e70670670670e70670670e70670e70670670670678670678670678670678670670670a70671a70670671a70670e70a787019c19c49c19c39c31c19c39c19c19c39c19c1bc31c19c19c31c29c49db6db6db6dba68f8d5e4b3128287031fc38c38c38c38c3cc830e30e90e90e30f12a43a478c38c39839838c3a83d4830e90e60e30eb0eb0e061c61c61cff618758718748718748f3077071871875875875e0c3ac38c387830e0e8c3ac38c3ac3a43a478c3a47983b838c3ac3b6db6db6db74d1ebc9662504850e069793993993a93ba4c45ee8b193993b13b13917d1ac4ec5ea4e64ee4ee4e0c9dc863275276858c9d89d89d8bcc9dd0e3277275277418c9dc9d89d8bd89d8bcc9dc9dc1cc9cfee183949d89d83cc9dc1dc1dcf662762f6db6db6db6e9a3d792cc4bca0a5c0c4f3c980ce0cf26033833833c1a0cf05e0cf24e0cf05e0ce0cee3f033833c93833833c93c93806706706782f06712712792792700ce24f24f24ee7f033833c138339fcd10e0cf10ee8f033833c43833c83c43b9dd04edb6db6db6dc7af2da59897941438189c4910f12443c43b8ed20f20f40f10f10e08f443c43c43b6db6db6db71ed8bc96625e504ee02452712752712712752712722712722722f22722f127127527527024e45e24e24ea4e24e24e44e45e24e45e24ea4e24ea4e24ea4e44e45e44e45e24ea4e84e24e41e90e24e44e90e24e44e90ee73113917b6db6db6db74d3ebc96625e5050e05d99c69c19c69c19c19c69c19c19c19c1bc19c69c19c1bc19c19c19c19e49c19e49c19c19e49c19e49c19c19c29c19c69c29c69c19c29c69c29e0d0670a71270671a71870671a71272d019c49cfd604f0671271870a71276db6db6db6e9a623d792cc4a0a1c0c7e9c29c29d29c29d29d29dcfe0a707429d29c29c29d29d29c053c5814e94e14e84e14e05f06a13a17a13a17a13a17853a53853a53853853b8dc14e14e94e94f5c0a74a70a74a70a74a70a742742f0a74a74270a73f3911c6064272d111c29d29d09d11c29d21db6db6db6dba68f775e4b3128287039a
def T18 := o2 W F7 8 0x31c31c31cc1e140c7187187187018e18e3c0c70c70c71e0638638638638639839838f031db6db6db6dba68f5e4b31281e277018ee71ce39c738e79e0e71ce99d33c678ea674de39c739a734e39d53d7073a6725e39d73ac71ceeb72c71ce99d279a758edb6db6db74d36bc96625050c03b78e18e18e60f0a0638c38c38c380c70c71e0638638638638639839838f031db6db6db6dba69b5e4b31281e2770161a70a70a70a70a722f0a70a72a70a72a70a72a70a72a70a74a70a74a70a72270a722722f22742f0a70a722f22722f0a72a70a72a70a72a70a72a70a74a70a74a70a722f22722f0a72a74270a72874870a70a72a72872d089c83c29ca9ca1cb46db6db6db6e9a3d79552cc4a0a1c0d9b9c738e71ce39e7839c739672ce39d33d70738e754ea9e53cb553aaf1cea9c978e75ceb1c73a01cb1c7396758ea9d47b6db6db6dd347af2aa59414300ede3863863863863c6818e18e98e18e98e18e1e063ba9c18e98e18e98e18e88e88e18f0aa23a27863a23a27863a27863a23943863a43d2818e50e36063a63a23943863a63863a63863863863863a63a23863a27943863b6db6db6db74d1ebc9c96625050e06359c19c19c19c19c19c19c19c19c89e0c2272271e033833863863863833b6db6db6db74d1ebc989662504ee02a9ce5ce1cee9f073873873973873973873873873c781ce1ce5ce4ce4de1ce4ce4ce0df0e9339378738d39d39d381a70e72a797039c99cc9c39cb9cb1dd360e72e72c70e73ff8b1c39c99c93c69ce1db6db6db6dbb0a68f5e4b312829702dd
def Y30 := o2 W F7 8 0x63943c83c2818e50e90e90e031c31cb818e18e18e60e60e3c0c76db6db6db6e9a261578c4a0589dc04f738b38338b38338b38338b3833833833c33833c33833c33833c338338338338b38b380670a70670af0671670670af0671670670a70a78b019c19c59c51c19c59c19ddae06716706740b819c51c51c19c29c29db6db6db6dba69f8f895e31282870302c70c790785031ca1ca1ca1c14394386386397031c31c31cb818e18e18e18e18ea0ea0e5c0c76db6db6db6e9a3e2578c4a0849dc066ace59cb3a674cf19e3a59cb396764e2bcb3a6715ec9ed859cb3b6768e59dd9e4ce93da396764ed1db6db6db6e9a7e2578c4a0a1806731c43e140c7287287287050e50e18e18e5c0c70c70c70c70c710f10f36063b6db6db6db74d3f12bc6250424ee02c343943a43a43a43a47943c4a50e50e50f12943a43a43c83943a43a47a83a07d0a50e50e91e50e91e50e50e90e91e91e0a1d23ca1d41ca1d23ca1d23d23db850e91e50e2e143a04c50e91e50e91ea0ea1e50e91edb6db6db6dd347c4af18940c143818359c59c59c59d59c59e5c16716746746786787519d1bd1bc0b3ab38b3ab38b3bb0d2e3aec2ceace2cea4ee470b3a93d58d1729ac2ce8ce85ea4f563acceaf0b3ab38b3ab3aa38b3a03ca8e30b0b3a33a27aa3baac2ceacea4ea8edb6db6db6dd347af25a0189414b819e670e70670e70670e70670e70670670670e70670e70670e70670e70670670678670678670678670678670678670670670a70671a70670e70671a70670e70a787019c19c49c19c39c31c19c39c19dd7e0670e7067405831c19c19c31c29c49db6db6db6dba69b8f5e4b3128287035f
def A13 := o2 W F7 8 0x31c31c31c31c91e142470c7187187187018e18e9c0c70c70c70c70c72e0639239239b031db6db6db6dba6855e4b312816277018ece0de0ce0de0ce0ce0cf0cf0ce019e19c19c19c19e19c19e19c19c1bc19c1bc19e19c19e19c19c49c19e49c19e19c19e19c49c49f0c06712792706786706706f247067867067413819c91c91c19c49e49c19c2361271276db6db6db6e9a3e257914c4a0a1c0c9b9c738e71ce39c73c678e8e71ce69c738ef34e2be3a39e93c671ce3bc678e719e33c73d277798d392f6db6db6dba6895e45312828601a6c718785281c31c61d21d21c0638638f031c31c31cc1cc1c7818edb6db6db6dd344af2298940693b809ee1c61c61c61c61e2518748748748748f18789521d23c61d21d21cc1c61d03e8518748748f30718748f18748f18718718748f18748748f48f030e60e30e91e30e91e91ebc18748f1870f061d04618748f18748f48748f48fae0c3a47983b078c3a47b6db6db6db74d1ebc9662503050e06f5b3b676ce9bd37bb9cee33676ceedb3b4cd9db3aaf7259c164deabda465419b3b674bf924646d903e4deecb0c4cd9d57810cdb6db6db74d1f12bc625052c03d99c1bc19c1bc19c19c19e19e19c033837833837833833833c33833c33833c33833c33833853833c53833c33833c33853853c53833c33853e180ce0ce0de48e0cf0ce0ce81b033923853c53833a04c48e0ce14e14edb6db6db6dd347c4c2af1894143818759cb39672ce59cb3c678e9672ce69cb396f34f29e3392f969672ce5bca796729f29ddbe29e59cd38af6db6db6dba689855e312828601a7
def A91 := o2 W F7 8 0x103d81d11d11d11da5e447447447507507507447789911d11db6db6db6dba65e584b31280d2770131c70c785111d11c31c61ca1ca1c063863a23a2395431db6db6db6dba95e4b4531280d277011cce0ce0ce0ce3c0670670670670674e033833833c181647019e0c0c7789819c31c31c19c19c51db6db6db6dba6635e4b45312827701a0db6dba6635e584b31282670058c70c785111d11c31c61ca1ca1c0638638d431c31c31db6db6db6dba65e4b4532280d277011c8ce8ce8ce8de8ce8de8ce8df0cef0743af03233a33c33c3a8ce8ce8de8ce8de8ce8df0ceefb43aef7233a37a37846752792786746746f52752f42fa3519d19d1bd49d4bd19d1bd13e19d05e46746f44f777913d19d19d1bd13c33e52712f6db6db6db6e9a3e25792cc4a0a5c0d7b3837833837833837833837833833833c33833c33833c33833c33833833833c33c338067867067867867ae033c33833c33833833893833c93833c33893c93833c33893e180ce0cf0ce24e0ce0de18e0cf0ce0ce82b093c93833a08c18e0ce0ce18e24e24edb6db6db6dd347c2af25989414381c7cce99d33a678cf1d4ce99d33a674df19e3a99d37a674cec9e93c6745f4d4ce99d37b274ce9bd27d2777f927a674ce93d9392f6db6db6dba6855e4b312828601f3
def A21 := o2 W F7 8 0xc70c785061d81c31c61c61ca1ca1c0c38638638f031c31c31c31c31c7818e18e18e9c0c75075072e063b6db6db6db74cbc968a62502e4ee037733a674ce99d33a674ce9be33c7533a6f4ce9bd3392f25f19d17d3533a674de4bd33a6f49e4bde6e49e99d33a4f25e4bdb6db6db6e9a1d792cc4a0a18077f1c31c31c31c83e144870c7187187187030e30e18e18e9c0c70c70c70c70c72e063907907d3031db6db6db6dba6875e4b31281727701a6a70a70a742f0a742f0a742f0a7c270a70a70a7c270a70a7c27c271e853e13a13a13a13a17853853853a17853b50c14e14f84e14f84e84f84f84e109d0bd41c63e0a70a7c274270d429d41d09d09de3e0a7c274276db6db6db6e9979612d14c4a0a1c0c3a9c29c29c29c29e29c29c29c29c29e29c29c29d09d09f0c0a7427c27427427c27c27014e15e14e15e14f14e14f14e14e15e50e50e14e84e50e84f84e14e84e84e84f84e14e15edb6db6db6dd32f25a2989494143814fc2714742742f42742f42742f8270f109d09d09f09e09d09f09d09f09d09d09d09d0be09d09d09d09d55e427427c27427c27427c27427427427c2742742f147147147427147e1051f84074213a13b6db6db6db74cbca4968a625050e05b58e18e18e18e18eef3063863863863bc8c18e18e88ed372aac18e88e9e3223a23bc7c18e18e9830c3a49c30e18e30e30e50ec606a141d11c31c3c78d87a18e1e063bc5c18e1e223958f0f17431c1d6db6db6db6e99792d14c4a034a1c0b7f1c31c31c31c83e144870c71871870c70c74e063863863907907d3031db6db6db6dba6875e4b31280d2770152
def f82 := o2 W F7 8 0x33833833833833833833c33833833c33833833833833c33833833853833c33853833c93833853e180ce14e0ce0ce0de48e0ce48e0ce0ce48e0ce24e0ce123053893b6db6db6db74d3b1ebc8a625050e04f39c1bc19c1bc19c1bc19c1bc19e19e19e780cf0cf0cf1d06706706786706786786700ce0ce0cf0cf0ce019e19c19e19e19eb80cf0ce0cf0ce0cf0ce0ce24e0ce25e0cf0ce24e25e0cf0ce24f86033833c33893833837863833c33833a0dc24e25e0cef57063833833863893893b6db6db6db74d1f0ebc96625050e07a98e18e18e18e60f0a2438638c38c38c38c38638638f031c31c31c7818e18e18e18e18e5c0c73073071e063b6db6db6db74d1ebc9662502e4ee03894e14e14e14e14e45e14e14e54e14e54e14e54e14e54e54f3c0a722f0a72a72272270a7227a27227a270a70a7a27227a270a70a72a70a70a72a72a7014ed5b053853913d13913917943853913a0cc32b05385395391396844e50e14e54e44edb6db6db6dd347af2c25989414381b144e44e44e18e44e45f04e44e45e44e45e44f44e44f44f44f1d22722f8270f089c89c89c89e89c89e89e09c89e89c89e89c89c89c89c89e89c89d596227227a27227a2722722722722f0c72270c7d101d018e18e44e18fa2113913b6db6db6db74d1ebca496625050e06858e0c7063831c18e0c700c7063831c18e0c7223831e0a111c88e0c70638a1c50e0c71438a1d4c063831c1d063831c18e447223a980c76db6db6db6dba68f5e4b4531280d2880229ef1de3bc778ef77b8778ef1def433cec3bc77aaf6a7958e1de3bd3ce55ef333cbc3bd30e495864e1de3bc3467959e4e55e04736db6db6dd32f25a2989414b00fae706f06706f0670670670670678678671e833c33833c33833c33833837833837833c33c33806722722722f067867227c3019c19e19c89c89c8bc19e19c19c1bc51c89c8bc19de7e14706706714722722f067791889c89db6db6db6dba6875e4b4531282870323
def C20 := o2 W F7 8 0xe71ce39c738e79e0e71ce99d33c678ea674de39c739a734e39d53d7073a6764e39d73ac71cef7b2c71ce99d27b2758edb6db6db74d1ebc96624a50c03b78e18e18e48f0a0638c38c38c380c70c71e0638638638638639239239b031db6db6db6dba68f5e4b31251a27701618ce8ce8ce8ce0df0ea33a33a37a37846706f87519d1bd19d19d1bd19d1bd19d1bd19d1bd19d89c8bc1bd0be8d46746762746746f62762f46746f44f06f423913d19d19d13d19d1bd89d8bd89c8bdb6db6db6dba68f5e4b4a312829702dc99c9bc99c9bc99c99c99c99c99c9bc99c9be19e1d2672672678677afa1d04ce4de4ce4ce64e4ce4de64e65f24f0ce45f26933933993933937927933937927bdbd0ce84312793393392786ac64e25edb6db6db6dd34ec7af25989414b8170e1c61c61c61c61e6418748748748718789521d23c61d21d21cc1c61d41ea41874873071875871875871870f061c61c61d21d23c61cc1c61c61d61d61d7830eb0e30e1e0c382ec30eb0e30eb0e90e91e30e91e60ee0e30eb0edb6db6db6dd347af2598940f94381986f0f41bc3d06f8678677b3a19c3d86706f8677af83d10ceefb4338379780de4ec33bd6d0ce5e037917d13b93d0cee0f359caef433c33a7ad44f44ef53433a6dc0de98b24bd0ce8df20fc83b0ccd0cf0ce1a7513bd3cf4b04ad44e45edb6db6db6dd347af25a2989414b81a66706f06706f06706706706706786786700cf0ce0cf0ce0ce0ce0de0ce0de0cf0ce0cf0ce0ce44e0ce45e0cf0ce44f86033833c33913913917833c338338378a3833c33833bd8c28e0ce0ce28e44e45e0ce127113913b6db6db6db74d3ebc968a625050e06358e18f0a0c3b038638c38c394394381870c70c71e06386386386386380c70c70c74e063a83a8397031db6db6db6dba65e4b4531282127701b5
def W50 := o2 W F7 8 0x18e18e18e98e18e98e18e1e06392dc18e18e18f1a063863a63863a63863a23a23863c2a88e89e18e89e88e89e18e18e88e30e18e30eb0e18e98e90f4a063a238c3863a63863a6386386391a18e18e98e88e18e30e18edb6db6db6dd347b3af259894143818d73973873c78f973e4c1ce1ce1ce5ce1ce5ce5cef8b073873873c781ce4ce4de4de099d19e1d26726f0e70e72e71a73a73a77c3839c69c69c39ca9e5c0e72673270e72e72c7971f067bf839cb9cb1c39d0be2c70e726724f3273876db6db6db6ec69a3d792cc4a0a5c0d073873833873833873833873833833833873833873833873833873833833833c33833c33833c33833c33833c338338338538338d38338738338d3833873853c380ce0ce24e0ce1ce18e0ce1ce0ce85b033873833a12c18e0ce0ce18e24e24edb6db6db6dd347c72f25989414381aff38e71ce39c73cf0738e74ce99e33c7533a6f1ce39cd39a71cea9eb839d33b271ceb9d638e77c79638e74ce93d93ac76db6db6dba68e5e4b312828601dbc70c70c724785031c61c61c61c0638638f031c31c31c31c31c91c91cd818edb6db6db6dd3472f2598940d13b80b0f38e71ce39c73cf0738e74ce99e33c7533a6f1ce39cd39a71cea9eb839d33b271ceb9d638e742b9638e74ce93cd3ac76db6db6dba68f5d4b312828601dbe71ce39c738e79e0e71ce99d33c678ea674de39c739a734e39d53d7073a6764e39d73ac71ce8532c71ce99d27b2758edb6db6db74d1ebc96605050c03b78718718718718799061c61d21d21c61e2548748f187187487307187507a9061d21cc1c61d61d61c0c3ac38c387830e84f0c3ac38c3ac3a43a478c3a47983b838c3ac38c3ac3ac3af061d61c61c3c187425861d61c61d61d21d23c61d23cc1dc1c61d61db6db6db6dba68f5e4b3128252870389
def i10 := o2 W F7 8 0xc70c785061d03c31c61c61ca1ca1c0c38638638f031c31c31c31c31c063863863a7031d03d03e3818edb6db6db6dd32f25a418941093b80dac1e41e41e41eb0f10790790790789841e41e41e33b107907907b6db6db6db74d48bc966250424ee02758e18e18e41f0a0638c38c38c381871870c70c70c70c720f20faa063b6db6db6db75d3ebc966250424ee02998e18e41f0a0638c38c38c381871870c70c75a063863863863863b6db6db6db74d3ebc967a50424ee0281ce1ce1ce1ce1cefab478039d39c39d39c39d19d19e19e1d46746f0e746746f46f7d3839d39c39ca9ca9c39d29e9c6b5960e0e72a7a70ec7d1839d39d19e89c39d39d31c39d0d64c70e74c77cf839d39d19d13d29d31db6db6db6dba68f5e5a4b3128297031dce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0cf0ce0ce0ce14e0ce25e0ce0ce0ce14e94e0ce0ce24e0ce1ce18e0ce0ce0ce0ce18e0ce0ce18e14e24edb6db6db6dd34fc7ad2598941438124d9cb39674ce99e33c74b39672cf5c2ce99d379672ce69cd39674cea9d93db0b39676ced1cb3a19c99d27b472ce69da3b6db6db6dd347c32f189414300ee738e71ce39c738e71ce59cb3d7073a67ae0e71cea9d53ca796aa754ea9d979671ceb9d638e7431873ac768e59d53a8f6db6db6dba68f715e4b2828601db
def Z89 := o2 W F7 8 0x2e75ceb9d73ae74de9bdfb67eb937bb4cb9d73ba2cfcf3f2cd7f2cbcb9d37a75cb9d32649b9f8e7e1868e5ce9bc36606380966db6db6dba69f5e4b312829601f2ce0de0ce0de0ce0ce0ce0ce0cf0cf0ce019e19c19c19c1bc19c1bc19e19c19e19c19c89c19c8bc19e19c89f0c06706786722722722f06786706706f1470678670677df851c19c19c51c89c8bc19c35e2272276db6db6db6e9a7d792d20c4a0a1c0c0b9c738e71ce39c778e71ce39e33c74738e715e2be3a39c738ef15e8be338e71de33c678e71ce33d17bf4c2bd17b6db6db6dd32f25a4189414300e3e3863c2830e81e18e30e50e50e031c31c7818e18e18e81e81f1c0c76db6db6db6e99792d20c4a0389dc05273897833897897a7419c19c19c19c19c19c19c4bc19c4bc19c19c4bc19c4bc19c19c29c4bc29c4bc4bc053ac8c0ce14e24e0ce25e21e0ce25e21f129695c06710f7dd867e06712710f0a712f1276db6db6db6e9a927d792cc4a0a1c0b629c29c29c29c29c29c29c29e29c29e29c29c29c49c49c8bc8bc093c5814e24e44e14e34e14e34e14e34e14e34e14f14e14f14e14e34e30e24e45e14e30e14e44e30e24e44e24e45e14e15edb6db6db6dd34faf259897141438161e70e70670e70670670670670670670678670678670670678670678670670670a706706f0a712f0670a712f0a787019c29c49c19c39c31c31e1c074063833893863853893b6db6db6db74d413ebc96625050e051d8e18e18e18e18e18e18e18efbf063bb3c18e18e41e41efbb063b5ccb17063a43907863a63c30e9330c38781a818719b831d21c61c83c61c4d0c70f1f6e5e06393818e34306387818e4e06386bc41e563ecd5c0c7075b6db6db6dba69f5e4b3128212870319
def V11 := o2 W F7 8 0x739781ce5e0739781ce5e073873873beac5e00e706f86727619dff686727619dece86776d839c39c4bc4bdb4e0e77fb84bdcb60e77099b265a5839e19c4bc39d33649f839c6c67f99fde0e747390ee43986a60e78670dd84bc4bdb6db6db6dba69f8f5e4b3128297033fce0de0ce0de0ce0ce0cf0ce0cf0ce0ce0ce0cf0cf0ce019e19c19e19c19c19c1bc19c1bc19e19e19e780cf0cf0cf1d06786706786706722706722f067867227c3019c19e19c89c89c8bc19e19c19c1bc51c19e19c19d0de14706706714722722f0670db889c89db6db6db6dba68f5e4b48312828703a4a70a70a70a70a71a70a70a70a70a70a78a70a78a70a70a7127127327327014e24f160538939138538d38538d38538d38d3cf029c69c29c69c29c69c29e29c29e29c29c69c61c49cc9c29c61c29c89c61c49c89c49cc9c29c2bdb6db6db6dba68f5e4b312e282870338c7063831c18e0c70638063831c18e0c7063883c18e20f063c14063861c30e1870f030e1870f018e1870c3831c18e1e031c18e0c70f018e0c7265818e0c7063831c41e20f87018edb6db6db6db74d3f1ebc9662504251005678e18e18e18e18efeb063863863863863bd8c18eed7063863983983b95c18ed872cdc18e90e60e18e9970c3a4ec30e1e06a031c61c740c748718730718713431c3c7f397818e4e0638781e74f031c1760c71a7831c3c0c727031c36e3071b1fc63e06383adb6db6db6dd347af2598941094381c763863907c2818e30e30e30e061c61c31c31c7818e18e18e18e18e41e41e5c0c76db6db6db6e9a7d792cc4a0849dc05b71c31c31cc1e140c7187187187030e30e18e18e3c0c70c70c70c70c73073073a063b6db6db6db75d1ebc966250424ee02f38e18e18e60f0a0638c38c38c381871870c70c75a0638638638f031c31c31c31c31db6db6db6dba68f5e4b3d28212770179
def v87 := o2 W F7 8 0x39c738e71ce39e7839c73a674cf19e3a99d378e71cea9c978e754f5c1ce99d938e75ceb1c73c06cb1c73a6749ea9d63b6db6db6dd34f2f25989414300ede3863863907c2818e30e30e30e061c61c31c31c7818e18e18e18e18ec0ec0e5c0c76db6db6db6e9a79792cc4a0809dc05e6ce59cb3a674cf19e3a59cb3967ae1674ce9bcb3b672cea9e539674cea9d93db0b39676ced1cb3a22c99d27b472cea9da3b6db6db6dd347c42f189414300f3d3853853a53853a53a53b9fc14e2685387814e14e14f16053853a53853a53853893853893c9814ea4e24ea4e24ea4e14e94e14e94e14e94e94e029dcc60a717029d29c29d29c29d49c49d49c29d29d09c29d10e0a74a74872d121c29c49d41c29d29d21cd46db6db6db6e9a3dd9792cc4a0a1c0e56ce59cb3a676eda0162ce59cb3967ae1674cf5c2ce59d53aa7a4f4d54ea9d53b2f2ced9cb3b6768e59d1064ced1da396754ec3db6db6db6e9a3dd9792ca0a1807e33833833a7019c19d9be06706700ce0ce0ce0ce0ce14e14e14e0ce0ce0cf060a86c43f819db6db6db6dba6a38f765e4b282770192c70c70c74c74c75e063a6386387818f003063a63863863c6818e18e98e18e98e18e88e88e18f0aa23a27863a27a23a27863a63863a23ba3ce5f063a4395818e98e90f4a063a23a83863a63863a63863863863863a63a23863a43863b6db6db6db74d1ed8bc96625050e06979c19c780ce0ce0ce0ce0ce0ce0ce0ce24e24e24e3c06783019c31c31c31c19db6db6db6dba68f655e4b31282770169
def x90 := o2 W F7 8 0x39c738e71ce39e7839c73a674cf19e3a99d378e71ce69cd38e754f5c1ce99d938e75ceb1c73947cb1c73a6749e69d63b6db6db6dd347af25989394300edf3978b600e70e70e78f039c39d39c39d39c39d19d19c1be1d46746f46746f46746f0e70e71a71a70e71a75a70e74e74a7a7039d19d49c39d34e4c70e744f839e06e46746f4c70e746744f1a75876db6db6db6e9a3e2d792cc4a0a5c0b673873873af019c39c19c39c19c19c39c19c39c19c19c19c39c19c39c19c39c19c19c19c19c1bc19c1bc19c19c1bc19c1bc19c19c29c19c69c29c69c19c29c29e1c0671271270670e70c72c70670c787031c19c49c31c61c49db6db6db6dba6938f5e4b31282870332e72e70e72e70e70e70e72e72e701cf1e073873973933937873933933837c3a4ce4de1ce1ce5ce34e760738d38d3873953cb81ce4ce25e1ce5ce58f02f073973963873a26c58e1ce4ce49e54e58edb6db6db6dd95347af25989414b816ce1d11d11d11c61e6444744744744718789511d23d11d11d11cc1c61d11ea4447447447187587587088e30e30e8970c3ac3a23a238c3a479838c3a23ac3ac3af111d61c61c3c44758744758744758744748f4475874477074475876db6db6db6e9a3d792cc4a098a1c0d079c39c39d39d39c073c781ce1cf02747901f073a73873a33a33c33c3a8ce8de1ce9ce8ce8de8df017073a73873a53ba4ce67073a53d381ce94f4e404d00f073a73a33a17873a73a63873a24c98e1ce98f007073a73a33a27a53a63b6db6db6db74d1ebcb696625052e068b9c39c19c39c19c39c19c39c19c19c19c39c19c39c19c39c19c39c19c19c19e19c19e19c19e19c19e19c19e19c19c19c29c19c4bc19c39c19c4bc19c39c29e1c0670671270670e70c70670e7067811819c39c19d11e0c70670670c70a71276db6db6db6e9a7a3d792cc4a0a1c0d7f1c31c31cc1e140c7187187187030e30e18e18e3c0c70c70c71e0638638638638639839838f031db6db6db6dba68f5e4b31282027701a6
def m51 := o2 W F7 3 0x823a076819a0567ff9fbe7d79f367bb9ee67b59e8e7859dd67639d4674b9cd670b9bee61994364fd93b64d793464a191d645386de11b83a60df81960279b6db6db6e9a3d792cc4a0a98092b9d3c3b0073973873973873873873c781ce1ce5ce4ce4de1ce4ce4ce0df0e9339378738739738d39d81ce34e34e1ce54f2e073933897873973963cb904340fc1ce5ce58e1ce8a31638739339278d3897b6db6db6db7674d1ebc96625052e05db8718718718718799061c61d21d21c61e2548748f187187307307187507a9061d21cc1c61d61d61c0c3ac38c387830e51f0c3ac38c3ac3a43a478c3a47983b838c3ac38c3ac3ac3af061d61c61c3c18705d861d61c61d61d21d23c61d23cc1dc1c61d61db6db6db6dba68f5e4b3128272870389
def X : List (List (List (D6 × Nat))) := [[b25, b53, q27, D67, p93, C56, E75, N13, B91, x58, M39, D55, p87, S10, T52, M70],
 [L12, U88, z81, u59, Y41, n36, o31, e98, N75, e24, i46, E73, V45, P73, a56, K47],
 [j71, o45, a69, h58, m10, u10, q32, P48, p10, H24, a47, l61, p23, n99, K49, s58],
 [c98, G22, Y53, u77, b51, Q79, Z22, l89, P43, M75, x96, T79, N16, E13, U19, K60],
 [v29, b85, Z66, T27, n58, E66, L87, h40, H49, K65, R61, K27, w56, m68, B46, L72],
 [A25, Y86, K74, k43, y23, K57, K33, W29, t39, y22, E24, b88, F99, P12, l94, d29],
 [E39, L31, I87, d17, j63, t20, C62, L84, K39, l75, u90, Q38, P52, C21, C63, d95],
 [J71, Z10, w49, F11, l60, T18, Y30, A13, A91, A21, f82, C20, W50, i10, Z89, V11],
 [v87, x90, m51]]
def o8 : List (List (List D6)) := x3 X
def P : D6 × Nat → Bool := p8 T o8 X0
set_option maxHeartbeats 0 in
theorem N95 : b25.all P ∧ b53.all P ∧ q27.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z5 : D67.all P ∧ p93.all P ∧ C56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S6 : E75.all P ∧ N13.all P ∧ B91.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z2 : x58.all P ∧ M39.all P ∧ D55.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j62 : p87.all P ∧ S10.all P ∧ T52.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem u48 : M70.all P ∧ L12.all P ∧ U88.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a77 : z81.all P ∧ u59.all P ∧ Y41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem q55 : n36.all P ∧ o31.all P ∧ e98.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a63 : N75.all P ∧ e24.all P ∧ i46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem N11 : E73.all P ∧ V45.all P ∧ P73.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A79 : a56.all P ∧ K47.all P ∧ j71.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g50 : o45.all P ∧ a69.all P ∧ h58.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F72 : m10.all P ∧ u10.all P ∧ q32.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b31 : P48.all P ∧ p10.all P ∧ H24.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g62 : a47.all P ∧ l61.all P ∧ p23.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem w70 : n99.all P ∧ K49.all P ∧ s58.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l12 : c98.all P ∧ G22.all P ∧ Y53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem V93 : u77.all P ∧ b51.all P ∧ Q79.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J74 : Z22.all P ∧ l89.all P ∧ P43.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d63 : M75.all P ∧ x96.all P ∧ T79.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O67 : N16.all P ∧ E13.all P ∧ U19.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j28 : K60.all P ∧ v29.all P ∧ b85.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem v46 : Z66.all P ∧ T27.all P ∧ n58.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem W36 : E66.all P ∧ L87.all P ∧ h40.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b94 : H49.all P ∧ K65.all P ∧ R61.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s76 : K27.all P ∧ w56.all P ∧ m68.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l39 : B46.all P ∧ L72.all P ∧ A25.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem h49 : Y86.all P ∧ K74.all P ∧ k43.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t70 : y23.all P ∧ K57.all P ∧ K33.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H19 : W29.all P ∧ t39.all P ∧ y22.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j89 : E24.all P ∧ b88.all P ∧ F99.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x68 : P12.all P ∧ l94.all P ∧ d29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem c81 : E39.all P ∧ L31.all P ∧ I87.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem V64 : d17.all P ∧ j63.all P ∧ t20.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z45 : C62.all P ∧ L84.all P ∧ K39.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X50 : l75.all P ∧ u90.all P ∧ Q38.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T58 : P52.all P ∧ C21.all P ∧ C63.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x29 : d95.all P ∧ J71.all P ∧ Z10.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a97 : w49.all P ∧ F11.all P ∧ l60.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X69 : T18.all P ∧ Y30.all P ∧ A13.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem P68 : A91.all P ∧ A21.all P ∧ f82.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem D77 : C20.all P ∧ W50.all P ∧ i10.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F57 : Z89.all P ∧ V11.all P ∧ v87.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B41 : x90.all P ∧ m51.all P := by decide +kernel
theorem K9 : X.all (fun S6 => S6.all (fun Z5 => Z5.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, N95, Z5, S6, Z2, j62, u48, a77, q55, a63, N11, A79, g50, F72, b31, g62, w70, l12, V93, J74, d63, O67, j28, v46, W36, b94, s76, l39, h49, t70, H19, j89, x68, c81, V64, Z45, X50, T58, x29, a97, X69, P68, D77, F57, B41]
def n9 : Nat := 0x412cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem j8 : R3 (mkD T) ((Q2 X).map Prod.fst) ((F3 B).filter (fun k => Nat.ble k.2.2 U8)) n9 = true := by decide +kernel
theorem Z24 (C : PEqualNP.CircuitLowerBounds.Circuit) (C4 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 12) (F9 : PEqualNP.NotBracket.notCount C ≤ 2)
  (y7 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (6189165744628957232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 G28 T B U8 (by decide +kernel) (by decide +kernel) (by decide +kernel) X o8 rfl X0 K9 n9 j8
  C C4 hs F9 y7
end U
end PEqualNP.Outside.L_meta_135911_aux
theorem PEqualNP.Outside.L_meta_135911 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (6189165744628957232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, C4, _, B6, hnot, y7⟩
  exact PEqualNP.Outside.L_meta_135911_aux.U.Z24 C C4 (Nat.le_of_eq B6) hnot y7
