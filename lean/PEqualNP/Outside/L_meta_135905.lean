import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135905_aux
namespace D4
def J2 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def J0 : Bool → Nat
 | true => 1
 | false => 0
theorem Q2 (c u v : Bool) : J2 c u v = J2 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem m43 {c u z7 v : Bool} (h : J2 c u v ≠ J2 c z7 v) :
  J2 c u v = u ∧ J2 c z7 v = z7 ∧ v = !c := by
 cases c <;> cases u <;> cases z7 <;> cases v <;> simp_all [J2]
theorem z63 {c u v z7 N7 : Bool} (h1 : J2 c u v = true) (h2 : J2 c z7 N7 = false) :
  (u = true ∧ z7 = false) ∨ (v = true ∧ N7 = false) := by
 cases c <;> cases u <;> cases v <;> cases z7 <;> cases N7 <;> simp_all [J2]
theorem G4 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def w9 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem F2 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ w9 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [w9, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [w9]
theorem g7 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (w9 k w X).card + 1 = X.card + J0 k := by
 cases k
 ·simp only [w9, Bool.cond_false, J0, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [w9, Bool.cond_true, J0]
theorem G6 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section s10
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (C2 : P → Bool)
def b0 (S : Finset W) (w : W) (x q : P) : Prop :=
 C2 x ≠ C2 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def R5 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, b0 ev C2 S w x q
def z3 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, R5 ev C2 S i x ∧ R5 ev C2 S j x ∧ R5 ev C2 S i y ∧ R5 ev C2 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def a9 (S : Finset W) (w : W) : Prop :=
 ∃ x y, R5 ev C2 S w x ∧ R5 ev C2 S w y ∧ C2 x = C2 y ∧ ev w x ≠ ev w y
def f4 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → z3 ev C2 S i j) ∧ (β = true → ∀ i ∈ C, a9 ev C2 S i)
def Sep (S : Finset W) : Prop := ∀ x q, C2 x ≠ C2 q → ∃ w ∈ S, ev w x ≠ ev w q
def z1 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (w9 k a S)
def i4 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c I0 x9, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = J2 c (ev a x) (ev d x)) ∧
    S' = insert g (w9 x9 d (w9 I0 a S))
def Closed (ok : W → Prop) (M9 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {M9} b t) ∧ (∀ S S' b t, z1 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, i4 ev ok S S' → Q S' b t → Q S (b + 1) t)
def h9 (ok : W → Prop) (M9 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok M9 Q → Q S b t
def y8 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, R5 ev C2 S w x → R5 ev C2 S' w' x) ∧
    (∀ x y, R5 ev C2 S w x → R5 ev C2 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem e7 {S S' : Finset W} {i j i' t5 : W} (h : z3 ev C2 S i j) (hi : y8 ev C2 S S' i i')
  (hj : y8 ev C2 S S' j t5) (S8 : i' ≠ t5) : z3 ev C2 S' i' t5 := by
 obtain ⟨-, x, y, h1, h2, p3, I6, h5⟩ := h
 refine ⟨S8, x, y, hi.1 x h1, hj.1 x h2, hi.1 y p3, hj.1 y I6, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 p3 h5)
 ·exact Or.inr (hj.2 x y h2 I6 h5)
theorem V77 {S : Finset W} {i j : W} (h : z3 ev C2 S i j) : z3 ev C2 S j i := by
 obtain ⟨S8, x, y, h1, h2, p3, I6, h5⟩ := h
 exact ⟨Ne.symm S8, x, y, h2, h1, I6, p3, h5.symm⟩
theorem S4 {S S' : Finset W} {w w' : W} (h : a9 ev C2 S w) (hw : y8 ev C2 S S' w w') :
  a9 ev C2 S' w' := by
 obtain ⟨x, y, h1, h2, p3, I6⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, p3, hw.2 x y h1 h2 I6⟩
theorem y2 {S S' C D : Finset W} {β : Bool} (h : f4 ev C2 S C β) (hD : D ⊆ C)
  (B4 : ∀ w ∈ D, w ∈ S' ∧ y8 ev C2 S S' w w) : f4 ev C2 S' D β := by
 refine ⟨fun w hw => (B4 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact e7 ev C2 (h.2.1 i (hD hi) j (hD hj) hij) (B4 i hi).2 (B4 j hj).2 hij
 ·exact S4 ev C2 (h.2.2 hb i (hD hi)) (B4 i hi).2
theorem N5 {S S' C D : Finset W} {β : Bool} {e g : W} (h : f4 ev C2 S C β) (hD : D ⊆ C)
  (B4 : ∀ w ∈ D, w ∈ S' ∧ y8 ev C2 S S' w w) (he : e ∈ C) (P22 : e ∉ D) (hg : g ∈ S')
  (L4 : g ∉ D) (d5 : y8 ev C2 S S' e g) : f4 ev C2 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (B4 w hw).1
 ·intro i c94 j g94 hij
  rcases Finset.mem_insert.1 c94 with h1 | hi <;> rcases Finset.mem_insert.1 g94 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact e7 ev C2 (h.2.1 e he j (hD hj) (fun p3 => P22 (p3 ▸ hj))) d5 (B4 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact e7 ev C2 (h.2.1 i (hD hi) e he (fun p3 => P22 (p3 ▸ hi))) (B4 i hi).2 d5 hij
  ·exact e7 ev C2 (h.2.1 i (hD hi) j (hD hj) hij) (B4 i hi).2 (B4 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact S4 ev C2 (h.2.2 hb e he) d5
  ·exact S4 ev C2 (h.2.2 hb i (hD hi)) (B4 i hi).2
theorem M20 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = J2 c (ev a x) (ev d x)) (m4 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (G9 : u ≠ a) (T65 : u ≠ d) : y8 ev C2 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, p3⟩ => ⟨q, h1, h2, fun v hv y5 => ?_⟩, fun x y _ _ h => h⟩
 by_cases N2 : v = g
 ·subst N2
  rw [hg, hg, p3 a ha (Ne.symm G9), p3 d hd (Ne.symm T65)]
 ·exact p3 v (m4 v hv N2) y5
theorem X6 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = J2 c (ev a x) (ev d x)) (hd : d ∈ S) (t4 : d ≠ a)
  (m4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (l8 : Sep ev C2 S') :
  ∀ x q, b0 ev C2 S a x q → b0 ev C2 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, p3⟩
 have V0 : ev d x = ev d q := p3 d hd t4
 have U9 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, S8⟩ := l8 x q h1
  by_cases m6 : w = g
  ·exact m6 ▸ S8
  ·exact absurd (p3 w (m4 w hw m6).1 (m4 w hw m6).2) S8
 rw [hg, hg, V0] at U9
 obtain ⟨e1, e2, p8⟩ := m43 U9
 refine ⟨⟨h1, ?_, fun v hv N2 => p3 v (m4 v hv N2).1 (m4 v hv N2).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, V0]; exact U9
 ·rw [hg, V0]; exact e1
 ·rw [hg]; exact e2
 ·rw [V0]; exact p8
theorem g3 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = J2 c (ev a x) (ev d x)) (hd : d ∈ S) (t4 : d ≠ a)
  (m4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (l8 : Sep ev C2 S') : y8 ev C2 S S' a g := by
 have H := X6 ev C2 hg hd t4 m4 l8
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, K1⟩ S8 => ?_⟩
 rw [(H x q hq).2.1, (H y r K1).2.1]
 exact S8
theorem F32 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = J2 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (N8 : a ≠ d)
  (m4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (l8 : Sep ev C2 S') : ¬ z3 ev C2 S a d := by
 have A91 := X6 ev C2 hg hd (Ne.symm N8) (fun v hv N2 => ⟨(m4 v hv N2).1, (m4 v hv N2).2.1⟩) l8
 have hg' : ∀ x, ev g x = J2 c (ev d x) (ev a x) := fun x => by rw [hg, Q2]
 have f68 := X6 ev C2 hg' ha N8 (fun v hv N2 => ⟨(m4 v hv N2).1, (m4 v hv N2).2.2⟩) l8
 rintro ⟨-, x, y, ⟨q6, s1⟩, ⟨a6, s2⟩, ⟨C5, E0⟩, ⟨V22, A3⟩, h5⟩
 have e1 := (A91 x q6 s1).2.2.2
 have e2 := (f68 x a6 s2).2.2.2
 have p8 := (A91 y C5 E0).2.2.2
 have o9 := (f68 y V22 A3).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans o9.symm)
 ·exact h5 (e1.trans p8.symm)
theorem z74 {S S' : Finset W} {a z u : W} (l3 : ∀ x, ev z x = !ev a x)
  (m4 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (G9 : u ≠ a) : y8 ev C2 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, p3⟩ => ⟨q, h1, h2, fun v hv y5 => ?_⟩, fun x y _ _ h => h⟩
 by_cases H5 : v = z
 ·subst H5
  rw [l3, l3, p3 a ha (Ne.symm G9)]
 ·exact p3 v (m4 v hv H5) y5
theorem g44 {S S' : Finset W} {a z : W} (l3 : ∀ x, ev z x = !ev a x)
  (m4 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : y8 ev C2 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, p3⟩ => ⟨q, h1, ?_, fun v hv H5 => p3 v (m4 v hv H5).1 (m4 v hv H5).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [l3, l3]; exact G4 h2
 ·rw [l3, l3]; exact G4 h
theorem o61 {S S' C : Finset W} {a d g : W} {c I0 x9 β : Bool}
  (hg : ∀ x, ev g x = J2 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (N8 : a ≠ d) (o7 : g ∉ S)
  (v9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → I0 = true) ∧ (v = d → x9 = true))
  (M5 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (O3 : g ∈ S')
  (l8 : Sep ev C2 S') (hC : f4 ev C2 S C β) :
  ∃ C', f4 ev C2 S' C' β ∧ C.card ≤ C'.card + J0 I0 + J0 x9 := by
 have J3 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have L4 : g ∉ (C.erase a).erase d := fun h => o7 (hC.1 (J3 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ y8 ev C2 S S' w w := by
  intro w hw
  obtain ⟨s82, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨y0, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨M5 w (hC.1 hw) y0 s82, M20 ev C2 hg (fun v hv N2 => (v9 v hv N2).1) ha hd y0 s82⟩
 have hg' : ∀ x, ev g x = J2 c (ev d x) (ev a x) := fun x => by rw [hg, Q2]
 have Z82 := G6 (C.erase a) d
 have a27 := G6 C a
 have I3 := Finset.card_insert_of_notMem L4
 have x81 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have j74 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases I0 <;> cases x9
 ·have x5 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv N2 =>
   ⟨(v9 v hv N2).1, fun h => Bool.false_ne_true ((v9 v hv N2).2.1 h)⟩
  have z4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv N2 =>
   ⟨(v9 v hv N2).1, fun h => Bool.false_ne_true ((v9 v hv N2).2.2 h)⟩
  have y3 := g3 ev C2 hg hd (Ne.symm N8) x5 l8
  have TD := g3 ev C2 hg' ha N8 z4 l8
  by_cases j4 : a ∈ C
  ·have Z1 : d ∉ C := fun Z1 => F32 ev C2 hg ha hd N8
    (fun v hv N2 => ⟨(x5 v hv N2).1, (x5 v hv N2).2, (z4 v hv N2).2⟩) l8 (hC.2.1 a j4 d Z1 N8)
   refine ⟨_, N5 ev C2 hC J3 tail j4 x81 O3 L4 y3, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => Z1 (Finset.mem_of_mem_erase h))] at I3 ⊢
   simp only [J0]
   omega
  ·by_cases Z1 : d ∈ C
   ·refine ⟨_, N5 ev C2 hC J3 tail Z1 j74 O3 L4 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem j4] at I3 Z82 ⊢
    simp only [J0]
    omega
   ·refine ⟨_, y2 ev C2 hC J3 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem j4, Finset.erase_eq_of_notMem Z1]
    simp only [J0]
    omega
 ·have x5 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv N2 =>
   ⟨(v9 v hv N2).1, fun h => Bool.false_ne_true ((v9 v hv N2).2.1 h)⟩
  have y3 := g3 ev C2 hg hd (Ne.symm N8) x5 l8
  by_cases j4 : a ∈ C
  ·refine ⟨_, N5 ev C2 hC J3 tail j4 x81 O3 L4 y3, ?_⟩
   simp only [J0]
   omega
  ·refine ⟨_, y2 ev C2 hC J3 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem j4] at Z82 ⊢
   simp only [J0]
   omega
 ·have z4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv N2 =>
   ⟨(v9 v hv N2).1, fun h => Bool.false_ne_true ((v9 v hv N2).2.2 h)⟩
  have TD := g3 ev C2 hg' ha N8 z4 l8
  by_cases Z1 : d ∈ C
  ·refine ⟨_, N5 ev C2 hC J3 tail Z1 j74 O3 L4 TD, ?_⟩
   simp only [J0]
   omega
  ·refine ⟨_, y2 ev C2 hC J3 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => Z1 (Finset.mem_of_mem_erase h))]
   simp only [J0]
   omega
 ·refine ⟨_, y2 ev C2 hC J3 tail, ?_⟩
  simp only [J0]
  omega
theorem Q45 {S S' C : Finset W} {a z : W} {k β : Bool}
  (l3 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (k2 : z ∉ S)
  (v9 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (M5 : ∀ v ∈ S, v ≠ a → v ∈ S') (I84 : z ∈ S') (hC : f4 ev C2 S C β) :
  ∃ C', f4 ev C2 S' C' β ∧ C.card ≤ C'.card + J0 k := by
 have J3 : C.erase a ⊆ C := Finset.erase_subset _ _
 have Y90 : z ∉ C.erase a := fun h => k2 (hC.1 (J3 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ y8 ev C2 S S' w w := by
  intro w hw
  obtain ⟨y0, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨M5 w (hC.1 hw) y0, z74 ev C2 l3 (fun v hv H5 => (v9 v hv H5).1) ha y0⟩
 have a27 := G6 C a
 have I3 := Finset.card_insert_of_notMem Y90
 cases k
 ·have x5 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv H5 =>
   ⟨(v9 v hv H5).1, fun h => Bool.false_ne_true ((v9 v hv H5).2 h)⟩
  by_cases j4 : a ∈ C
  ·refine ⟨_, N5 ev C2 hC J3 tail j4 (Finset.notMem_erase a C) I84 Y90
    (g44 ev C2 l3 x5), ?_⟩
   simp only [J0]
   omega
  ·refine ⟨_, y2 ev C2 hC J3 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem j4]
   simp only [J0]
   omega
 ·refine ⟨_, y2 ev C2 hC J3 tail, ?_⟩
  simp only [J0]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev C2 S ∧ ∀ C β, f4 ev C2 S C β → S.card + C.card + J0 β ≤ b + 2
theorem r94 (M9 : W) (a5 : ∀ x, ev M9 x = C2 x) (b : Nat) : Bound ev C2 {M9} b := by
 refine ⟨fun x q N1 => ⟨M9, Finset.mem_singleton_self _, by rw [a5, a5]; exact N1⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [J0]
  omega
 ·have q8 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have B12 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, O9, S8⟩ := hC.2.2 rfl i hi
   rw [B12, a5, a5] at S8
   exact S8 O9
  subst q8
  simp only [J0, Finset.card_empty]
  omega
theorem S95 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : z1 ev ok S S')
    (h : Bound ev C2 S' b) : Bound ev C2 S b := by
  obtain ⟨a, z, k, ha, k2, -, l3, rfl⟩ := hs
  obtain ⟨l8, I8⟩ := h
  have a66 : z ∉ w9 k a S := fun h => k2 (F2.1 h).1
  have I7 := Finset.card_insert_of_notMem a66
  have F4 := g7 k ha
  refine ⟨fun x q N1 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, S8⟩ := l8 x q N1
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => S8 (by rw [l3, l3, h2])⟩
    · exact ⟨w, (F2.1 hw).1, S8⟩
  · obtain ⟨C', l6, hle⟩ := Q45 ev C2 l3 ha k2
      (fun v hv H5 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 H5
        · exact F2.1 hv)
      (fun v hv x1 => Finset.mem_insert_of_mem (F2.2 ⟨hv, fun h => absurd h x1⟩))
      (Finset.mem_insert_self _ _) hC
    have := I8 C' β l6
    omega
theorem O94 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : i4 ev ok S S')
    (h : Bound ev C2 S' b) : Bound ev C2 S (b + 1) := by
  obtain ⟨a, d, g, c, I0, x9, ha, hd, N8, o7, -, hg, rfl⟩ := hs
  obtain ⟨l8, I8⟩ := h
  have hd' : d ∈ w9 I0 a S := F2.2 ⟨hd, fun h => absurd h (Ne.symm N8)⟩
  have F18 : g ∉ w9 x9 d (w9 I0 a S) := fun h => o7 (F2.1 (F2.1 h).1).1
  have I7 := Finset.card_insert_of_notMem F18
  have F4 := g7 x9 hd'
  have C87 := g7 I0 ha
  refine ⟨fun x q N1 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, S8⟩ := l8 x q N1
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (S8 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (F2.1 (F2.1 hw).1).1, S8⟩
  · obtain ⟨C', l6, hle⟩ := o61 ev C2 hg ha hd N8 o7
      (fun v hv N2 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 N2
        · have h2 := F2.1 hv
          have p3 := F2.1 h2.1
          exact ⟨p3.1, p3.2, h2.2⟩)
      (fun v hv x1 p76 => Finset.mem_insert_of_mem
        (F2.2 ⟨F2.2 ⟨hv, fun h => absurd h x1⟩, fun h => absurd h p76⟩))
      (Finset.mem_insert_self _ _) l8 hC
    have := I8 C' β l6
    omega
theorem d2 (ok : W → Prop) (M9 : W) (a5 : ∀ x, ev M9 x = C2 x) {S : Finset W} {b t : Nat}
    (h : h9 ev ok M9 S b t) : Bound ev C2 S b :=
  h (fun S b _ => Bound ev C2 S b)
    ⟨fun b _ => r94 ev C2 M9 a5 b, fun _ _ _ _ hs h => S95 ev C2 ok hs h,
      fun _ _ _ _ hs h => O94 ev C2 ok hs h⟩
def m66 (S : Finset W) : Prop := ∀ x q, C2 x = true → C2 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem F84 (ok : W → Prop) (M9 : W) (a5 : ∀ x, ev M9 x = C2 x) {S : Finset W} {b : Nat}
  (h : h9 ev ok M9 S b 0) : m66 ev C2 S := by
 refine h (fun S _ t => t = 0 → m66 ev C2 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨M9, Finset.mem_singleton_self _, by rw [a5]; exact hx, by rw [a5]; exact hq⟩
 ·intro _ _ _ t _ _ q8
  exact absurd q8 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs m3 q8 x q hx hq
  obtain ⟨a, d, g, c, I0, x9, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := m3 q8 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases z63 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (F2.1 (F2.1 hw).1).1, h1, h2⟩
end s10
end D4
namespace D4
def B3 : Nat := 18446744073709551615
theorem T7 : B3 = 2 ^ 64 - 1 := by decide
theorem A4 (i : Nat) : B3.testBit i = decide (i < 64) := by
 rw [T7]
 exact Nat.testBit_two_pow_sub_one 64 i
def j6 (v r : Nat) : Nat := if v.testBit r then v ^^^ B3 else v
theorem A8 {v r q : Nat} (hq : q < 64) : (j6 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold j6
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, A4, hq]
 ·simp [h]
def notM (c : Nat) : Nat := B3 ^^^ (c &&& B3)
theorem v74 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, A4, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, A4, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, b7 => b7
 | v :: l, y7, b7 => cc r l (y7 ||| j6 v r) (b7 ||| (y7 &&& j6 v r))
theorem N82 (r q : Nat) : ∀ (l : List Nat) (y7 b7 : Nat), b7.testBit q = true → (cc r l y7 b7).testBit q = true
  | [], _, _, h => h
  | v :: l, y7, b7, h => by
    simp only [cc]
    exact N82 r q l _ _ (by simp [Nat.testBit_or, h])
theorem e8 (r q : Nat) : ∀ (l : List Nat) (y7 b7 u : Nat), y7.testBit q = true → u ∈ l →
    (j6 u r).testBit q = true → (cc r l y7 b7).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, y7, b7, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact N82 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact e8 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem E48 (r q : Nat) : ∀ (l : List Nat) (y7 b7 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (j6 u r).testBit q = true → (j6 v r).testBit q = true → (cc r l y7 b7).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, y7, b7, u, v, hu, hv, X2, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl X2
      · exact e8 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact e8 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact E48 r q l _ _ u v hu' hv' X2 h1 h2
def r4 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: r4 S (r + 1) n
def Y0 (T k c r : Nat) : Bool := (j6 T r &&& j6 k r &&& notM c) != 0
def f7 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if Y0 T k c r then 2 ^ r else 0) ||| f7 T k (r + 1) cs
theorem l28 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (f7 T k r (r4 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ Y0 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [r4, f7] at h
  | succ n Z0 =>
    intro r h
    simp only [r4, f7, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, p3⟩ := Z0 (r + 1) h
      exact ⟨by omega, by omega, p3⟩
def J4 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def T3 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem B7 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : Y0 T k (cc p S 0 0) p = true) : R5 J4 (T3 T) S.toFinset k ⟨p, hp⟩ := by
 unfold Y0 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, p3⟩ := hq
 obtain ⟨P9, hc⟩ := (v74 _ _).1 p3
 refine ⟨⟨q, P9⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((A8 P9).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((A8 P9).1 h2) e.symm
 ·intro v hv X57
  show v.testBit p = v.testBit q
  by_contra S8
  have I6 : (j6 v p).testBit q = true := (A8 P9).2 (fun e => S8 e.symm)
  have h5 := E48 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm X57) h2 I6
  rw [hc] at h5
  exact Bool.false_ne_true h5
def K8 (s w : Nat) : Bool := (s &&& B3 &&& w) != 0 && (s &&& notM w) != 0
theorem y70 {s w : Nat} (h : K8 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [K8, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, A4, decide_eq_true_eq] at hx hy
 obtain ⟨⟨O21, Z6⟩, H47⟩ := hx
 obtain ⟨z65, J17⟩ := hy
 obtain ⟨O24, T88⟩ := (v74 _ _).1 J17
 exact ⟨x, y, Z6, O24, O21, z65, by rw [H47, T88]; decide⟩
def z8 (T : Nat) (S : List Nat) (k : Nat) : Nat := f7 T k 0 (r4 S 0 64)
theorem G3 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (z8 T S k).testBit p = true) :
  ∃ hp : p < 64, R5 J4 (T3 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, p3⟩ := l28 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, B7 hk hp p3⟩
def o81 (w s w' s' : Nat) : Bool := K8 (s &&& s') w || K8 (s &&& s') w'
theorem O0 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : o81 i (z8 T S i) j (z8 T S j) = true) : z3 J4 (T3 T) S.toFinset i j := by
 have key : ∀ w, K8 (z8 T S i &&& z8 T S j) w = true → ∃ x y : Fin 64,
   R5 J4 (T3 T) S.toFinset i x ∧ R5 J4 (T3 T) S.toFinset j x ∧
   R5 J4 (T3 T) S.toFinset i y ∧ R5 J4 (T3 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, J5, Y8, S8⟩ := y70 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at J5 Y8
  obtain ⟨_, s1⟩ := G3 hi J5.1
  obtain ⟨_, s2⟩ := G3 hj J5.2
  obtain ⟨_, E0⟩ := G3 hi Y8.1
  obtain ⟨_, A3⟩ := G3 hj Y8.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, E0, A3, S8⟩
 simp only [o81, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, E0, A3, S8⟩ := key i h
  exact ⟨hij, x, y, s1, s2, E0, A3, Or.inl S8⟩
 ·obtain ⟨x, y, s1, s2, E0, A3, S8⟩ := key j h
  exact ⟨hij, x, y, s1, s2, E0, A3, Or.inr S8⟩
def v5 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && v5 l
theorem R21 : ∀ l : List Nat, v5 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [v5, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, R21 l h.2⟩
end D4
namespace j5
open D4
section N93
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (C2 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def u5 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, u5 S n p ∧ C2 p = true ∧ Le ev S p q ∧ C2 q = false ∧ Le ev S q r
theorem f40 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem e14 {S : Finset W} (n : Nat) : ∀ {p r : P}, u5 ev C2 S n p → Le ev S p r → u5 ev C2 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h n98
    obtain ⟨U7, q, h1, h2, p3, I6, h5⟩ := h
    exact ⟨U7, q, h1, h2, p3, I6, f40 ev h5 n98⟩
theorem w6 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → u5 ev C2 S n r → u5 ev C2 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, p3, I6, h5⟩ := h
      exact w6 n m (by omega) (e14 ev C2 n h1 (f40 ev p3 h5))
theorem r43 {S S' : Finset W} (b9 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, u5 ev C2 S n r → u5 ev C2 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, p3, I6, h5⟩ := h
    exact ⟨p, q, r43 b9 n h1, h2, b9 _ _ p3, I6, b9 _ _ h5⟩
theorem M2 {S : Finset W} {a z : W} {k : Bool} (l3 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (w9 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [l3] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (F2.1 hw).1 hp
theorem C3 {S : Finset W} {a z : W} {k : Bool} (l3 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, u5 ev C2 S n r → ev a r = false → u5 ev C2 (insert z (w9 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, K1 => by
    obtain ⟨p, q, h1, h2, p3, I6, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at K1; exact absurd K1 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [p3 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, C3 l3 ha n h1 hp, h2, M2 ev l3 p3 (hp.trans hq.symm),
      I6, M2 ev l3 h5 (hq.trans K1.symm)⟩
theorem t44 {S : Finset W} {a z : W} {k : Bool} (l3 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, u5 ev C2 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, u5 ev C2 (insert z (w9 k a S)) i s) ∧ u5 ev C2 (insert z (w9 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, K1 => by
    obtain ⟨p, q, h1, h2, p3, I6, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, C3 ev C2 l3 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := p3 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := t44 l3 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, M2 ev l3 p3 (e.trans eq.symm), I6,
        M2 ev l3 h5 (eq.trans K1.symm)⟩⟩
theorem j50 {c u v z7 N7 : Bool} (h1 : u = true → z7 = true) (h2 : v = true → N7 = true)
  (h : J2 c u v = true) : J2 c z7 N7 = true := by
 cases c <;> cases u <;> cases v <;> cases z7 <;> cases N7 <;> simp_all [J2]
theorem n32 (ok : W → Prop) (M9 : W) (a5 : ∀ x, ev M9 x = C2 x) {S : Finset W} {b t : Nat}
  (h : h9 ev ok M9 S b t) : ∀ r, ¬ u5 ev C2 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ u5 ev C2 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := w6 ev C2 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, p3, I6, -⟩ := h1
  have := p3 M9 (Finset.mem_singleton_self _) (by rw [a5]; exact h2)
  rw [a5, I6] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs m3 r hd
  obtain ⟨a, z, k, ha, -, -, l3, rfl⟩ := hs
  cases e : ev a r
  ·exact m3 r (w6 ev C2 _ _ (by rw [Nat.pow_succ]; omega) (C3 ev C2 l3 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := t44 ev C2 l3 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact m3 s (w6 ev C2 _ _ hi hs)
   ·exact m3 r (w6 ev C2 _ _ (by omega) hj)
 ·intro S S' _ t hs m3 r hd
  obtain ⟨a, d, g, c, I0, x9, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine m3 r (r43 ev C2 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact j50 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (F2.1 (F2.1 hw).1).1 hp
end N93
abbrev A1 := Nat × Nat × Nat × Nat × Nat
theorem Q7 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem x4 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem W1 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem D8 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem F59 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def f9 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def z6 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def a4 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => f9 (a4 s k X) (s * 2 ^ k)
def n9 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => z6 (n9 s k X) (s * 2 ^ k)
def C4 (X : Nat) : Nat := f9 (f9 (f9 (f9 (f9 (f9 X 1) 2) 4) 8) 16) 32
def s5 (X : Nat) : Nat := f9 (f9 (f9 (f9 (f9 (f9 X 64) 128) 256) 512) 1024) 2048
def y9 (X : Nat) : Nat := z6 (z6 (z6 (z6 (z6 (z6 X 1) 2) 4) 8) 16) 32
def f69 (X : Nat) : Nat := z6 (z6 (z6 (z6 (z6 (z6 X 64) 128) 256) 512) 1024) 2048
theorem m61 (s X : Nat) (k : Nat) : ∀ i, (a4 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [a4, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k Z0 =>
    intro i
    simp only [a4, f9, Q7, D8, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Z0]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨q8, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases T9 : j < 2 ^ k
      · exact Or.inl ⟨j, T9, h1, h2⟩
      · obtain ⟨t5, rfl⟩ : ∃ t5, j = t5 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, t5, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * t5 = i - (s * t5 + s * 2 ^ k) by omega]; exact h2
theorem P86 (s X : Nat) (k : Nat) : ∀ i, (n9 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [n9, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k Z0 =>
    intro i
    simp only [n9, z6, Q7, F59, Bool.or_eq_true, Z0]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases T9 : j < 2 ^ k
      · exact Or.inl ⟨j, T9, h⟩
      · obtain ⟨t5, rfl⟩ : ∃ t5, j = t5 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨t5, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * t5 + s * 2 ^ k) = s * 2 ^ k + i + s * t5 by omega] at h; exact h
theorem E31 (X i : Nat) : (C4 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := m61 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem p22 (X i : Nat) : (s5 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := m61 64 X 6 i
theorem y4 (X i : Nat) : (y9 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := P86 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem L35 (X i : Nat) : (f69 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 P86 64 X 6 i
def E9 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (E9 w (x + 1) n)
def I5 (w : Nat) : Nat := E9 w 0 64
theorem F43 (w : Nat) : ∀ (n x i : Nat), (E9 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [E9] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [E9, Q7, Bool.or_eq_true, F43 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, p3, I6⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, p3, I6⟩
    · rintro ⟨y, h1, h2, p3, I6⟩
      by_cases e : y = x
      · subst e
        left
        rw [I6]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact p3.symm
      · exact Or.inr ⟨y, by omega, by omega, p3, I6⟩
theorem B8 (w i : Nat) : (I5 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [I5, F43]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, I6⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, p3⟩
  exact ⟨i / 64, by omega, by omega, by omega, p3⟩
def D67 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem N65 (n i : Nat) : (D67 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def U1 : Nat := D67 4096
theorem E4 (i : Nat) : U1.testBit i = decide (i < 4096) := N65 4096 i
def t7 : Nat := U1 / B3
theorem W40 : t7 = I5 B3 := by decide +kernel
theorem g8 (i : Nat) : t7.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [W40, B8, A4]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : A1) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def W2 (w r c s : Nat) : A1 := (w, r, c, s, Nat.xor r c)
def b8 (w s : Nat) : A1 := W2 w (C4 s) (s5 w) s
def mkD (w : Nat) : A1 := b8 w (I5 w)
theorem t9 {w r c s : Nat}
  (K1 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (W2 w r c s) := by
 intro i
 refine ⟨K1 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [W1, K1, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem i88 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem p4 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply t9
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [E31]
  simp only [B8, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, v24, ⟨h1, h2⟩, p3⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at p3
   exact ⟨by omega, p3⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [p22]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, v24, h⟩
   have b9 : i - 64 * j < 64 := by
    by_contra hc
    rw [i88 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact B8 w
def g9 (a : A1) : A1 := W2 (Nat.xor a.1 B3) (Nat.xor a.2.1 U1) (Nat.xor a.2.2.1 U1) (Nat.xor a.2.2.2.1 t7)
def r8 (c : Bool) (a d : A1) : A1 :=
 cond c (W2 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (W2 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem g33 {a : A1} (h : Good a) : Good (g9 a) := by
 apply t9
 ·intro i
  simp only [W1, (h i).1, E4, A4]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [W1, (h i).2.1, E4, A4]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [W1, (h i).2.2.1, g8, A4]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem X89 (c : Bool) {a d : A1} (ha : Good a) (hd : Good d) : Good (r8 c a d) := by
 cases c
 ·apply t9
  ·intro i; simp only [x4, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [x4, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [x4, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply t9
  ·intro i; simp only [Q7, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [Q7, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [Q7, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem x8 {e : A1} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem w8 {e : A1} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [x4, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem V54 {e : A1} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [x4, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List A1 → Nat → Nat → Nat × Nat
 | [], y7, b7 => (y7, b7)
 | e :: l, y7, b7 => acc l (Nat.lor y7 e.2.2.2.2) (Nat.lor b7 (Nat.land y7 e.2.2.2.2))
theorem K14 (i : Nat) : ∀ (l : List A1) (y7 b7 : Nat), b7.testBit i = true → (acc l y7 b7).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => K14 i l _ _ (by rw [Q7, h]; rfl)
theorem u7 (i : Nat) : ∀ (l : List A1) (y7 b7 : Nat) (u : A1), y7.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l y7 b7).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, y7, b7, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact K14 i l _ _ (by rw [Q7, x4, h1, h2]; simp)
    · exact u7 i l _ _ u (by rw [Q7, h1]; rfl) hu h2
theorem m0 (i : Nat) : ∀ (l : List A1) (y7 b7 : Nat) (u v : A1), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l y7 b7).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, y7, b7, u, v, hu, hv, X2, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl X2
      · exact u7 i l _ _ v (by rw [Q7, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact u7 i l _ _ u (by rw [Q7, h2, Bool.or_true]) hu' h1
      · exact m0 i l _ _ u v hu' hv' X2 h1 h2
def nl : List A1 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def N4 : List A1 → Nat → Nat
 | [], a => a
 | e :: l, a => N4 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem j13 (i : Nat) : ∀ (l : List A1) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => j13 i l _ (by rw [Q7, h]; rfl)
theorem i3 (i : Nat) : ∀ (l : List A1) (a : Nat) (u : A1), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact j13 i l _ (by rw [Q7, h, Bool.or_true])
    · exact i3 i l _ u hu h
theorem T46 (i : Nat) : ∀ (l : List A1) (a : Nat), a.testBit i = true → (N4 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => T46 i l _ (by rw [Q7, h]; rfl)
theorem z27 (i : Nat) : ∀ (l : List A1) (a : Nat) (u : A1), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (N4 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact T46 i l _ (by rw [Q7, h, Bool.or_true])
    · exact z27 i l _ u hu h
theorem u92 (i : Nat) (l : List A1) (h : (nl l 0).testBit i = false) (u : A1) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [i3 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem r23 (i : Nat) (l : List A1) (h : (N4 l 0).testBit i = false) (u : A1) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [z27 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem o5 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [x4] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def l21 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def o3 (sh a : Nat) : Bool := l21 sh (Nat.land sh a)
theorem r5 {sh a : Nat} (h : o3 sh a = true) : ∃ p U7, sh.testBit p = true ∧ sh.testBit U7 = true ∧
  a.testBit p = true ∧ a.testBit U7 = false := by
 simp only [o3, l21, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨U7, B2⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [x4] at hp B2
 refine ⟨p, U7, ?_⟩
 revert hp B2
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit U7 <;> cases a.testBit U7 <;> simp
def P7 (u b7 : Nat) : Nat := Nat.land (y9 (Nat.xor u (Nat.land u b7))) t7
def g5 (TD e : A1) (b7 : Nat) : Nat := P7 (Nat.land TD.2.2.2.2 e.2.2.2.2) b7
def M3 (sh a b : Nat) : Bool := o3 sh a || o3 sh b
def pr (p U7 : A1 × Nat) : Bool := M3 (Nat.land p.2 U7.2) p.1.2.2.2.1 U7.1.2.2.2.1
def i0 (TD : A1) (p : A1 × Nat) : Bool :=
 o3 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || o3 (Nat.land p.2 (Nat.xor TD.2.2.2.1 t7)) p.1.2.2.2.1
def Q4 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: Q4 l (Nat.shiftRight m 1)) (Q4 l (Nat.shiftRight m 1))
theorem D7 {α : Type} : ∀ (l : List α) (m : Nat), (Q4 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [Q4]
    cases Nat.beq (Nat.land m 1) 1
    · exact (D7 l _).cons w
    · exact (D7 l _).cons_cons w
def S9 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && S9 f l
theorem M7 {α : Type} (f : α → α → Bool) : ∀ (L : List α), S9 f L = true → ∀ p ∈ L, ∀ U7 ∈ L, p ≠ U7 →
    f p U7 = true ∨ f U7 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, U7, B2, S8 => by
    simp only [S9, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 B2 with e2 | hp2
    · exact (S8 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 U7 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact M7 f l h2 p hp1 U7 hp2 S8
def o77 (TD : A1) (L : List A1) (b : Nat) (β : Bool) (C : List (A1 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + J0 β) && S9 pr C && (!β || C.all (i0 TD))
def x3 (TD : A1) (L : List A1) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 o77 TD L b β ((Q4 L m).map (fun e => (e, g5 TD e (acc L 0 0).2)))
def N0 (TD : A1) (y7 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 y7) TD.2.2.2.2)
def W0 (s8 Z33 : Nat) : Bool := !(Nat.beq (Nat.land s8 Z33) s8)
def E1 (TD : A1) (L : List A1) (t : Nat) : Bool :=
 Nat.beq t 0 && W0 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def v27 (GE X : Nat) : Nat := Nat.land (y9 (Nat.land GE (s5 X))) t7
def V2 (LE Y : Nat) : Nat := Nat.land (f69 (Nat.land LE (C4 Y))) B3
def B5 (LE GE f8 NT E : Nat) : Nat := V2 LE (Nat.land (v27 GE (Nat.land E f8)) NT)
def I2 (LE GE f8 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => I2 LE GE f8 NT n (B5 LE GE f8 NT E)
def O37 (LE GE f8 NT t : Nat) : Bool := !(Nat.beq (I2 LE GE f8 NT (2 ^ t) B3) 0)
def Q9 (TD : A1) (L : List A1) (t : Nat) : Bool :=
 O37 (Nat.xor U1 (nl L 0)) (Nat.xor U1 (N4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 t7) t
def j9 (L : List A1) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section A26
variable {T : Nat} {TD : A1} {L : List A1}
theorem Y7 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem B7 (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e) {e : A1} (he : e ∈ L) {p : Nat}
  (h : (g5 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, R5 J4 (T3 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold g5 P7 at h
 simp only [x4, g8, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, i5⟩ := (y4 _ _).1 h1
 simp only [W1, x4] at i5
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert i5
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨i2, V4, Y4⟩ := hu
 rw [x8 W8, e1, e2, B4] at i2
 have s0 := (x8 (hL e he) _).1 V4
 rw [e1, e2] at s0
 refine ⟨⟨j, hj⟩, i2.2, s0.2, fun v hv T8 => ?_⟩
 obtain ⟨e', Z8, rfl⟩ := Y7 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra S8
 have p3 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [x8 (hL e' Z8), e1, e2]; exact ⟨i2.1, S8⟩
 have t3 : e' ≠ e := fun q8 => T8 (by rw [q8])
 rw [m0 (p + j) L 0 0 e' e Z8 he t3 p3 V4] at Y4
 exact Bool.noConfusion Y4
theorem O0 (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : A1} (he : e ∈ L) (Z8 : e' ∈ L)
    (S8 : e.1 ≠ e'.1) (h : pr (e, g5 TD e (acc L 0 0).2) (e', g5 TD e' (acc L 0 0).2) = true) :
    z3 J4 (T3 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : A1, Good f → o3 (Nat.land (g5 TD e (acc L 0 0).2) (g5 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, R5 J4 (T3 T) (L.map Prod.fst).toFinset e.1 x ∧
        R5 J4 (T3 T) (L.map Prod.fst).toFinset e'.1 x ∧
        R5 J4 (T3 T) (L.map Prod.fst).toFinset e.1 y ∧
        R5 J4 (T3 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, U7, h1, h2, p3, I6⟩ := r5 hv
    rw [x4, Bool.and_eq_true] at h1 h2
    obtain ⟨R3, Q6, n4⟩ := B7 B4 W8 hL he h1.1
    obtain ⟨-, -, A7⟩ := B7 B4 W8 hL Z8 h1.2
    obtain ⟨y7, b7, G7⟩ := B7 B4 W8 hL he h2.1
    obtain ⟨-, -, F1⟩ := B7 B4 W8 hL Z8 h2.2
    have q6 : p / 64 < 64 := by omega
    have a6 : U7 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at p3
    rw [(hf U7).2.2.1] at I6
    simp only [R3, Q6, y7, b7, decide_true, Bool.true_and] at p3 I6
    refine ⟨⟨p / 64, q6⟩, ⟨U7 / 64, a6⟩, n4 q6, A7 q6, G7 a6, F1 a6, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (U7 / 64)
    rw [p3, I6]; exact Bool.noConfusion
  unfold pr M3 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, E0, A3, hd⟩ := key e (hL e he) h
    exact ⟨S8, x, y, s1, s2, E0, A3, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, E0, A3, hd⟩ := key e' (hL e' Z8) h
    exact ⟨S8, x, y, s1, s2, E0, A3, Or.inr hd⟩
theorem u88 (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e) {e : A1} (he : e ∈ L)
  (h : i0 TD (e, g5 TD e (acc L 0 0).2) = true) : a9 J4 (T3 T) (L.map Prod.fst).toFinset e.1 := by
 unfold i0 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, U7, h1, h2, p3, I6⟩ := r5 h
  rw [x4, Bool.and_eq_true] at h1 h2
  obtain ⟨R3, Q6, n4⟩ := B7 B4 W8 hL he h1.1
  obtain ⟨y7, b7, G7⟩ := B7 B4 W8 hL he h2.1
  have q6 : p / 64 < 64 := by omega
  have a6 : U7 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(W8 p).2.2.1] at t1
  rw [(W8 U7).2.2.1] at t2
  rw [(hL e he p).2.2.1] at p3
  rw [(hL e he U7).2.2.1] at I6
  simp only [R3, Q6, y7, b7, decide_true, Bool.true_and, B4] at p3 I6 t1 t2
  refine ⟨⟨p / 64, q6⟩, ⟨U7 / 64, a6⟩, n4 q6, G7 a6, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (U7 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (U7 / 64)
   rw [p3, I6]; exact Bool.noConfusion
 ·obtain ⟨p, U7, h1, h2, p3, I6⟩ := r5 h
  rw [x4, Bool.and_eq_true] at h1 h2
  obtain ⟨R3, Q6, n4⟩ := B7 B4 W8 hL he h1.1
  obtain ⟨y7, b7, G7⟩ := B7 B4 W8 hL he h2.1
  have q6 : p / 64 < 64 := by omega
  have a6 : U7 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [W1, (W8 p).2.2.1, g8] at t1
  rw [W1, (W8 U7).2.2.1, g8] at t2
  rw [(hL e he p).2.2.1] at p3
  rw [(hL e he U7).2.2.1] at I6
  simp only [R3, Q6, y7, b7, decide_true, Bool.true_and, B4, Bool.xor_true, Bool.not_eq_true'] at p3 I6 t1 t2
  refine ⟨⟨p / 64, q6⟩, ⟨U7 / 64, a6⟩, n4 q6, G7 a6, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (U7 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (U7 / 64)
   rw [p3, I6]; exact Bool.noConfusion
theorem S5 (ok : Nat → Prop) (t : Nat) (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e)
  (r3 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : x3 TD L b β m = true) :
  ¬ h9 J4 ok T (L.map Prod.fst).toFinset b t := by
 intro K1
 have v8 := d2 J4 (T3 T) ok T (fun _ => rfl) K1
 unfold x3 o77 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨Y3, H7⟩, K0⟩ := h
 have s6 := D7 L m
 have S7 : ((Q4 L m).map Prod.fst).Nodup := r3.sublist (s6.map Prod.fst)
 have P1 : ∀ i ∈ ((Q4 L m).map Prod.fst).toFinset, ∃ e ∈ Q4 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have I8 : f4 J4 (T3 T) (L.map Prod.fst).toFinset ((Q4 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := P1 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (s6.subset he))
  ·intro i hi j hj hij
   obtain ⟨V9, N6, rfl⟩ := P1 i hi
   obtain ⟨H9, l0, rfl⟩ := P1 j hj
   have S8 : (V9, g5 TD V9 (acc L 0 0).2) ≠ (H9, g5 TD H9 (acc L 0 0).2) :=
    fun q8 => hij (by rw [(Prod.mk.inj q8).1])
   rcases M7 pr _ H7 _ (List.mem_map_of_mem (f := fun e => (e, g5 TD e (acc L 0 0).2)) N6)
    _ (List.mem_map_of_mem (f := fun e => (e, g5 TD e (acc L 0 0).2)) l0) S8 with h1 | h1
   ·exact O0 B4 W8 hL (s6.subset N6) (s6.subset l0) hij h1
   ·exact V77 J4 (T3 T) (O0 B4 W8 hL (s6.subset l0) (s6.subset N6) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨V9, N6, rfl⟩ := P1 i hi
   rw [hb] at K0
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at K0
   exact u88 B4 W8 hL (s6.subset N6)
    (K0 _ (List.mem_map_of_mem (f := fun e => (e, g5 TD e (acc L 0 0).2)) N6))
 have h1 := v8.2 _ β I8
 rw [List.toFinset_card_of_nodup r3, List.toFinset_card_of_nodup S7, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((Q4 L m).map (fun e => (e, g5 TD e (acc L 0 0).2))).length + J0 β := by
  rw [← Nat.blt_eq]; exact Y3
 rw [List.length_map] at h2
 omega
theorem x2 (ok : Nat → Prop) (b t : Nat) (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : E1 TD L t = true) : ¬ h9 J4 ok T (L.map Prod.fst).toFinset b t := by
 intro K1
 unfold E1 W0 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨V8, h⟩ := h
 have O68 : t = 0 := Nat.eq_of_beq_eq_true V8
 subst O68
 have hm := F84 J4 (T3 T) ok T (fun _ => rfl) K1
 obtain ⟨i, h1, h2⟩ := o5 h
 obtain ⟨z5, O7, V66⟩ := (w8 W8 i).1 h1
 rw [B4] at O7 V66
 obtain ⟨w, hw, P5, y15⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ O7 V66
 obtain ⟨e, he, rfl⟩ := Y7 hw
 have p3 := (w8 (hL e he) i).2 ⟨z5, P5, y15⟩
 rw [i3 i L 0 e he p3] at h2
 exact Bool.noConfusion h2
theorem m30 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (W5 : x < 64) (G0 : y < 64) (h : (Nat.xor U1 (nl L 0)).testBit i = true) :
  Le J4 (L.map Prod.fst).toFinset ⟨x, W5⟩ ⟨y, G0⟩ := by
 subst hx hy
 rw [W1, E4] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := Y7 hw
 have q8 := u92 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(w8 (hL e he) i).2 ⟨hi, h1, e2⟩] at q8; exact absurd q8 Bool.noConfusion
 ·rfl
theorem J77 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (W5 : x < 64) (G0 : y < 64) (h : (Nat.xor U1 (N4 L 0)).testBit i = true) :
  Le J4 (L.map Prod.fst).toFinset ⟨y, G0⟩ ⟨x, W5⟩ := by
 subst hx hy
 rw [W1, E4] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := Y7 hw
 have q8 := r23 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(V54 (hL e he) i).2 ⟨hi, h1, e2⟩] at q8; exact absurd q8 Bool.noConfusion
 ·rfl
def Inv (L : List A1) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (K1 : r < 64), E.testBit r = true → u5 J4 (T3 T) (L.map Prod.fst).toFinset j ⟨r, K1⟩
theorem p51 (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (G52 : Inv L T E j) :
  Inv L T (B5 (Nat.xor U1 (nl L 0)) (Nat.xor U1 (N4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 t7) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r K1 h => ?_⟩
 ·unfold B5 V2
  rw [x4, A4]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold B5 V2 at h
 rw [x4, Bool.and_eq_true] at h
 obtain ⟨V3, j1, D18⟩ := (L35 _ _).1 h.1
 rw [x4, Bool.and_eq_true] at D18
 obtain ⟨V24, h14⟩ := D18
 have S33 : r + 64 * V3 < 4096 := by omega
 have V69 := m30 hL S33 (show (r + 64 * V3) / 64 = V3 by omega) (show (r + 64 * V3) % 64 = r by omega) j1 K1 V24
 obtain ⟨t5, n92, H93, z66⟩ := (E31 _ _).1 h14
 rw [x4, Bool.and_eq_true] at z66
 obtain ⟨F6, F77⟩ := z66
 rw [W1, (W8 _).2.2.1, g8] at F77
 have U15 : decide (r + 64 * V3 - t5 < 4096) = true ∧ decide ((r + 64 * V3 - t5) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * V3 - t5) / 64) = false := by
  revert F77
  cases decide (r + 64 * V3 - t5 < 4096) <;> cases decide ((r + 64 * V3 - t5) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * V3 - t5) / 64) <;> simp
 obtain ⟨p23, l70, E5⟩ := U15
 have b53 := of_decide_eq_true p23
 have L74 := of_decide_eq_true l70
 have V9 : r + 64 * V3 - t5 = 64 * V3 := by omega
 rw [V9] at F6 E5
 rw [show 64 * V3 / 64 = V3 by omega, B4] at E5
 unfold v27 at F6
 rw [x4, Bool.and_eq_true] at F6
 obtain ⟨u95, -⟩ := F6
 obtain ⟨p, hp, hP⟩ := (y4 _ _).1 u95
 rw [x4, Bool.and_eq_true] at hP
 obtain ⟨a16, i5⟩ := hP
 have O88 : 64 * V3 + p < 4096 := by omega
 have i71 := J77 hL O88 (show (64 * V3 + p) / 64 = V3 by omega) (show (64 * V3 + p) % 64 = p by omega) j1 hp a16
 obtain ⟨k, hk, O27, u49⟩ := (p22 _ _).1 i5
 rw [x4, Bool.and_eq_true] at u49
 obtain ⟨Q8, h8⟩ := u49
 have Y3 : 64 * V3 + p - 64 * k < 64 := by
  by_contra hc
  rw [G52.1 _ (by omega)] at Q8
  exact Bool.noConfusion Q8
 rw [show 64 * V3 + p - 64 * k = p by omega] at Q8 h8
 rw [B4] at h8
 exact ⟨⟨p, hp⟩, ⟨V3, j1⟩, G52.2 p hp Q8, h8, i71, E5, V69⟩
theorem K37 (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (I2 (Nat.xor U1 (nl L 0)) (Nat.xor U1 (N4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 t7) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := K37 B4 W8 hL n (p51 B4 W8 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem B10 (ok : Nat → Prop) (b t : Nat) (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : Q9 TD L t = true) : ¬ h9 J4 ok T (L.map Prod.fst).toFinset b t := by
 intro m9
 have hI : Inv L T B3 0 := ⟨fun i hi => by rw [A4]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have L7 := K37 B4 W8 hL (2 ^ t) hI
 rw [Nat.zero_add] at L7
 unfold Q9 O37 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, M1⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have K1 : r < 64 := by
  by_contra hc
  rw [L7.1 r (by omega)] at M1
  exact Bool.noConfusion M1
 exact n32 J4 (T3 T) ok T (fun _ => rfl) m9 ⟨r, K1⟩ (L7.2 r K1 M1)
theorem a7 (ok : Nat → Prop) (b t : Nat) (r3 : (L.map Prod.fst).Nodup)
    (h : j9 L b = true) : ¬ h9 J4 ok T (L.map Prod.fst).toFinset b t := by
  intro K1
  have v8 := d2 J4 (T3 T) ok T (fun _ => rfl) K1
  have I8 : f4 J4 (T3 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := v8.2 ∅ true I8
  rw [List.toFinset_card_of_nodup r3, List.length_map, Finset.card_empty] at h1
  unfold j9 at h
  rw [Nat.blt_eq] at h
  simp only [J0] at h1
  omega
end A26
end j5
namespace I4
def b4 : Nat := 2 ^ 64 - 1
theorem X8 (p : Nat) : b4.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem n6 : b4 < 2 ^ 64 := by unfold b4; omega
theorem M26 (a : Nat) (ha : a < 2 ^ 64) : b4 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow n6 ha
theorem B0 (y : Nat) (hy : y < 2 ^ 64) : y &&& b4 = y := by
 unfold b4; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem W70 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, W70 l n]
theorem L77 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := L77 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def l5 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def k7 : List Nat := (List.range 6).map l5
theorem d68 : ∀ i < 6, l5 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem B55 (i : Nat) (hi : i < 6) : l5 i < 2 ^ 64 := by
 rw [d68 i hi]
 have := L77 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem b13 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (l5 i).testBit p = p.testBit i := by
 rw [d68 i hi, W70, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem X3 : ∀ v ∈ k7, v < 2 ^ 64 := by
 intro v hv
 simp only [k7, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact B55 i hi
open PEqualNP.CircuitLowerBounds in
def P8 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) b4
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => b4 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def C8 (w : List Nat) (g : Gate) : List Nat := w ++ [P8 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def F0 (K6 : List Gate) : List Nat := K6.foldl C8 k7
open PEqualNP.CircuitLowerBounds in
def w5 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def T2 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem j94 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem F47 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) b4).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [X8, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, F47 p hp xs]; simp
theorem t57 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, t57 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem b60 (op : GateOp) (u9 : w5 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (P8 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases u9 with rfl | rfl | rfl
 ·exact F47 p hp xs
 ·exact t57 p xs
 ·show (b4 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, X8, decide_eq_true hp]
  cases xs <;> simp
theorem f76 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) b4 < 2 ^ 64
 | [] => n6
 | x :: xs => Nat.and_lt_two_pow x (f76 xs)
theorem Z64 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (Z64 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem g6 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : P8 op xs < 2 ^ 64 := by
  cases op with
  | and => exact f76 xs
  | or => exact Z64 xs h
  | not =>
    apply M26
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem f3 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem y6 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem o0 (p : Nat) (hp : p < 64) : ∀ (K6 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ K6, w5 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (K6.foldl C8 w).map (fun v => v.testBit p) =
      K6.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ K6.foldl C8 w, v < 2 ^ 64
  | [], w, w', _, h, b9 => ⟨h, b9⟩
  | g :: K6, w, w', u9, h, b9 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply o0 p hp K6
      · exact fun g' hg' => u9 g' (by simp [hg'])
      · rw [C8, List.map_append, h, List.map_cons, List.map_nil,
          b60 g.op (u9 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, f3, h]
      · intro v hv
        rw [C8, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact b9 v hv
        · apply g6
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact y6 w b9 i
theorem S83 (p : Nat) (hp : p < 64) : k7.map (fun v => v.testBit p) = T2 p := by
 simp only [k7, List.map_map, T2]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ l5) i = p.testBit i := by
  intro i hi; exact b13 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem u8 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem C93 (T s : Nat) (B4 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (K6 : List Gate) (o : Nat), (∀ g ∈ K6, w5 g.op ∧ g.inputs.length ≤ 2) ∧ K6.length ≤ s ∧
      (F0 K6).getD o 0 = T ∧ ∀ v ∈ F0 K6, v < 2 ^ 64 := by
  obtain ⟨C, Z3, w3, l7⟩ := h
  have u9 : ∀ g ∈ C.gates, w5 g.op := by
    intro g hg
    have := (Z3 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have Y3 := (o0 0 (by decide) C.gates k7 _ u9 rfl X3).2
  refine ⟨C.gates, C.output, fun g hg => ⟨u9 g hg, (Z3 g hg).2⟩, w3, ?_, Y3⟩
  apply u8 _ _ (y6 _ Y3 _) B4
  intro p hp
  have hw := (o0 p hp C.gates k7 (T2 p) u9 (S83 p hp) X3).1
  have he : C.eval (T2 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    l7 (fun i : Fin 6 => p.testBit i)
  rw [j94 p hp] at he
  rw [← he, f3]
  show _ = (C.wires (T2 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev W9 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def q7 (g : W9) : Nat := P8 g.1 g.2
def k5 (L : List W9) : List Nat := L.map q7
def d4 : List Nat → List W9 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = b4) ∧ d4 (A ++ [q7 g]) L
open PEqualNP.CircuitLowerBounds in
def U3 : List Nat → List Gate → List W9
 | _, [] => []
 | w, g :: K6 => (g.op, g.inputs.map fun i => w.getD i 0) :: U3 (C8 w g) K6
open PEqualNP.CircuitLowerBounds in
theorem X4 : ∀ (K6 : List Gate) (w : List Nat),
    d4 w (U3 w K6) ∧ w ++ k5 (U3 w K6) = K6.foldl C8 w ∧ (U3 w K6).length = K6.length ∧
    ∀ g ∈ U3 w K6, ∃ r6 ∈ K6, g.1 = r6.op ∧ g.2.length = r6.inputs.length
  | [], w => ⟨trivial, by simp [k5, U3], rfl, by simp [U3]⟩
  | g :: K6, w => by
      obtain ⟨h1, h2, p3, I6⟩ := X4 K6 (C8 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [U3, p3], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, U3, k5, List.map_cons, C8]
        simp [k5, q7]
      · intro g' hg'
        simp only [U3, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨r6, d9, e1, e2⟩ := I6 g' hg'
          exact ⟨r6, by simp [d9], e1, e2⟩
theorem L69 (T : Nat) (r7 : T ≠ 0)
    (K6 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ K6, w5 g.op ∧ g.inputs.length ≤ 2) (k3 : (F0 K6).getD o 0 = T) :
    ∃ L : List W9, d4 k7 L ∧ L.length = K6.length ∧ (∀ g ∈ L, w5 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ k7 ++ k5 L := by
  obtain ⟨h1, h2, p3, I6⟩ := X4 K6 k7
  refine ⟨U3 k7 K6, h1, p3, ?_, ?_⟩
  · intro g hg'
    obtain ⟨r6, d9, e1, e2⟩ := I6 g hg'
    rw [e1, e2]; exact hg r6 d9
  · rw [h2]
    rw [F0, List.getD_eq_getElem?_getD] at k3
    cases h : (K6.foldl C8 k7)[o]? with
    | none => rw [h] at k3; exact absurd k3.symm r7
    | some v => rw [h] at k3; subst k3; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def S6 : List Nat → List W9 → Prop
  | _, [] => True
  | A, g :: L => q7 g ∉ A ∧ (q7 g ≠ 0 ∧ q7 g ≠ b4) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ b4 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, q7 g ∈ g'.2) ∧ S6 (A ++ [q7 g]) L
def R1 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = b4
open PEqualNP.CircuitLowerBounds in
def i1 : W9 → W9
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def J6 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == b4
def T0 (T u : Nat) (R : List W9) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def A5 (T : Nat) : List Nat → List W9 → List W9
  | _, [] => []
  | C, g :: L =>
    if J6 C (q7 g) then A5 T C L
    else if T0 T (q7 g) (A5 T (C ++ [q7 g]) L) then i1 g :: A5 T (C ++ [q7 g]) L
    else A5 T (C ++ [q7 g]) L
theorem L9 (T : Nat) (C : List Nat) (g : W9) (L : List W9) : A5 T C (g :: L) =
  if J6 C (q7 g) then A5 T C L
  else if T0 T (q7 g) (A5 T (C ++ [q7 g]) L) then i1 g :: A5 T (C ++ [q7 g]) L
  else A5 T (C ++ [q7 g]) L := rfl
theorem V1 (C : List Nat) (u : Nat) : J6 C u = true ↔ R1 C u := by
 simp [J6, R1, or_assoc]
theorem v3 (T u : Nat) (R : List W9) : T0 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [T0, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem Y9 (g : W9) : q7 (i1 g) = q7 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem X9 (T : Nat) : ∀ (L : List W9) (C : List Nat), (A5 T C L).length ≤ L.length
  | [], _ => by simp [A5]
  | g :: L, C => by
      rw [L9]
      have h1 := X9 T L C
      have h2 := X9 T L (C ++ [q7 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem l4 (T : Nat) : ∀ (L : List W9) (C : List Nat), A5 T C L ≠ [] →
    (k5 (A5 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [L9] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact l4 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [v3] at hk
          cases m9 : A5 T (C ++ [q7 g]) L with
          | nil =>
            rw [m9] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [k5, Y9, hu]
            · simp at hg'
          | cons b67 R =>
            have := l4 T L (C ++ [q7 g]) (by rw [m9]; simp)
            rw [m9] at this
            simpa [k5, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact l4 T L _ h
theorem W21 {C : List Nat} {x : Nat} (u : Nat) (h : R1 C x) : R1 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem t6 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : R1 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact n6
theorem g4 (T : Nat) (C6 : T ≠ 0) (w0 : T ≠ b4) : ∀ (L : List W9) (C D : List Nat), d4 D L →
    (∀ x ∈ D, R1 C x) → T ∈ D ++ k5 L → A5 T C L = [] → T ∈ C
  | [], C, D, _, hD, B4, _ => by
      simp [k5] at B4
      rcases hD T B4 with h | h | h
      · exact h
      · exact absurd h C6
      · exact absurd h w0
  | g :: L, C, D, ⟨_, hw⟩, hD, B4, h => by
      have N80 : T ∈ (D ++ [q7 g]) ++ k5 L := by simpa [k5] using B4
      rw [L9] at h
      split at h
      · rename_i hd
        rw [V1] at hd
        apply g4 T C6 w0 L C _ hw _ N80 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := g4 T C6 w0 L (C ++ [q7 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact W21 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) N80 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((v3 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem P3 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem W18 (y : Nat) (hy : y < 2 ^ 64) : b4 &&& y = y := by
 rw [Nat.and_comm]; exact B0 y hy
theorem o94 (y : Nat) (hy : y < 2 ^ 64) : b4 ||| y = b4 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, X8]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, P3 y hy p h]
theorem C67 (y : Nat) (hy : y < 2 ^ 64) : (b4 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, X8, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, P3 y hy p h]
theorem x74 (y : Nat) (hy : y < 2 ^ 64) : (b4 ^^^ y) ||| y = b4 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, X8]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, P3 y hy p h]
theorem d20 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : R1 C x) (hy : R1 C y)
  (hu : ¬ R1 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ b4 ^^^ y := by
 have a8 := t6 hC hx
 have Z2 := t6 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [W18 y Z2]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [B0 x a8]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (C67 y Z2)))
theorem F82 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : R1 C x) (hy : R1 C y)
  (hu : ¬ R1 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ b4 ^^^ y := by
 have a8 := t6 hC hx
 have Z2 := t6 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (o94 y Z2))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact o94 x a8))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (x74 y Z2)))
theorem j35 {C : List Nat} (x : Nat) (hx : R1 C x) (hu : ¬ R1 C (b4 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero b4))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self b4))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : W9) (u9 : w5 g.1) (b9 : g.2.length ≤ 2)
    (M5 : ∀ x ∈ g.2, R1 C x) (hu : ¬ R1 C (q7 g)) :
    (∃ x y, ((i1 g).1 = GateOp.and ∨ (i1 g).1 = GateOp.or) ∧ (i1 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ b4 ^^^ y) ∨ (∃ x, (i1 g).1 = GateOp.not ∧ (i1 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at u9 b9 M5
  rcases u9 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show R1 C (x &&& b4)
      rw [B0 x (t6 hC (M5 x (by simp)))]; exact M5 x (by simp)
    · left
      have e : q7 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& b4) = x &&& y
        rw [B0 y (t6 hC (M5 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, d20 hC x y (M5 x (by simp)) (M5 y (by simp)) hu⟩
    · simp at b9
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show R1 C (x ||| 0)
      rw [Nat.or_zero]; exact M5 x (by simp)
    · left
      have e : q7 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, F82 hC x y (M5 x (by simp)) (M5 y (by simp)) hu⟩
    · simp at b9
  · right
    refine ⟨l.headD 0, rfl, rfl, j35 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact M5 x (by simp)
theorem q9 (T : Nat) : ∀ (L : List W9) (C D B : List Nat), d4 D L → (∀ x ∈ D, R1 C x) →
    (∀ g ∈ L, w5 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ A5 T C L, x ∈ g.2) → x ∈ B) → S6 B (A5 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨P5, hw⟩, hD, hg, hC, d7, v8 => by
      have M5 : ∀ x ∈ g.2, R1 C x := by
        intro x hx
        rcases P5 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have H8 : ∀ g' ∈ L, w5 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [L9] at v8 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at v8
        rw [V1] at hd
        apply q9 T L C _ B hw _ H8 hC d7 v8
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at v8
        have j3 : ¬ R1 C (q7 g) := fun h => hd ((V1 _ _).mpr h)
        have x97 : ∀ x ∈ D ++ [q7 g], R1 (C ++ [q7 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact W21 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have l6 : ∀ v ∈ C ++ [q7 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact g6 _ _ (fun x hx => t6 hC (M5 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at v8
          rw [v3] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [Y9]; exact fun h => j3 (Or.inl (d7 _ h))
          · rw [Y9]; exact ⟨fun h => j3 (Or.inr (Or.inl h)), fun h => j3 (Or.inr (Or.inr h))⟩
          · have s9 : ∀ x ∈ (i1 g).2, x ∈ C → x ∈ B := fun x hx r79 =>
              v8 x r79 ⟨i1 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 M5 j3 with
              ⟨x, y, u9, h2, hx, hy, O9, hc⟩ | ⟨x, u9, h2, hx⟩
            · exact Or.inl ⟨x, y, u9, h2, s9 x (by simp [h2]) hx, s9 y (by simp [h2]) hy, O9, hc⟩
            · exact Or.inr ⟨x, u9, h2, s9 x (by simp [h2]) hx⟩
          · rw [Y9]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [Y9]
            apply q9 T L (C ++ [q7 g]) _ (B ++ [q7 g]) hw x97 H8 l6
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (d7 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx K1
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', K41⟩ := K1
                exact List.mem_append_left _ (v8 x hx ⟨g', List.mem_cons_of_mem _ hg', K41⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at v8
          apply q9 T L (C ++ [q7 g]) _ B hw x97 H8 l6
          · intro x hx; exact List.mem_append_left _ (d7 x hx)
          · intro x hx K1
            rcases List.mem_append.mp hx with hx | hx
            · exact v8 x hx K1
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((v3 _ _ _).mpr (Or.inr K1)) hk
theorem normalize (T : Nat) (r7 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List W9) (Z7 : d4 k7 L)
    (hg : ∀ g ∈ L, w5 g.1 ∧ g.2.length ≤ 2) (B4 : T ∈ k7 ++ k5 L) :
    ∃ w2 : List W9, S6 k7 w2 ∧ w2.length ≤ L.length ∧
      ((w2 = [] ∧ T ∈ k7) ∨ (k5 w2).getLast? = some T) := by
  have R0 : ∀ x ∈ k7, R1 k7 x := fun x hx => Or.inl hx
  refine ⟨A5 T k7 L, q9 T L k7 k7 k7 Z7 R0 hg X3 (fun x hx => hx) (fun x hx _ => hx),
    X9 T L k7, ?_⟩
  by_cases he : A5 T k7 L = []
  · exact Or.inl ⟨he, g4 T r7.1 r7.2 L k7 k7 Z7 R0 B4 he⟩
  · exact Or.inr (l4 T L k7 he)
end I4
namespace I4
open D4
def t8 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ B3
abbrev o4 (T : Nat) (S : List Nat) (b t : Nat) : Prop := h9 J4 t8 T S.toFinset b t
section C57
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (M9 : W)
theorem k6 (b t : Nat) : h9 ev ok M9 {M9} b t := fun _ m3 => m3.1 b t
theorem O8 {S S' : Finset W} {b t : Nat} (hs : z1 ev ok S S') (h : h9 ev ok M9 S' b t) :
  h9 ev ok M9 S b (t + 1) := fun Q m3 => m3.2.1 S S' b t hs (h Q m3)
theorem y1 {S S' : Finset W} {b t : Nat} (hs : i4 ev ok S S') (h : h9 ev ok M9 S' b t) :
  h9 ev ok M9 S (b + 1) t := fun Q m3 => m3.2.2 S S' b t hs (h Q m3)
theorem i12 {S : Finset W} {b t : Nat} (h : h9 ev ok M9 S b t) :
  ∀ b', b ≤ b' → h9 ev ok M9 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → h9 ev ok M9 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact k6 ev ok M9 b' t
 ·intro S S' b t hs m3 b' hb
  exact O8 ev ok M9 hs (m3 b' hb)
 ·intro S S' b t hs m3 b' hb
  obtain ⟨U5, rfl⟩ : ∃ U5, b' = U5 + 1 := ⟨b' - 1, by omega⟩
  exact y1 ev ok M9 hs (m3 U5 (by omega))
theorem E54 {S : Finset W} {b t : Nat} (h : h9 ev ok M9 S b t) :
    S = {M9} ∨ (∃ t' S', t = t' + 1 ∧ z1 ev ok S S' ∧ h9 ev ok M9 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ i4 ev ok S S' ∧ h9 ev ok M9 S' b' t) := by
  refine (h (fun S b t => (S = {M9} ∨ (∃ t' S', t = t' + 1 ∧ z1 ev ok S S' ∧ h9 ev ok M9 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ i4 ev ok S S' ∧ h9 ev ok M9 S' b' t)) ∧ h9 ev ok M9 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, k6 ev ok M9 b t⟩
  · intro S S' b t hs m3
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, m3.2⟩), O8 ev ok M9 hs m3.2⟩
  · intro S S' b t hs m3
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, m3.2⟩), y1 ev ok M9 hs m3.2⟩
end C57
def k8 (T : Nat) (L : List W9) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def n7 (g : W9) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def K5 : List W9 → Nat
 | [] => 0
 | g :: L => cond (n7 g) 1 0 + K5 L
def B6 : List W9 → Nat
 | [] => 0
 | g :: L => cond (n7 g) 0 1 + B6 L
theorem O5 : ∀ L : List W9, B6 L + K5 L = L.length
  | [] => rfl
  | g :: L => by
      have := O5 L
      simp only [B6, K5, List.length_cons]
      cases n7 g <;> simp only [cond] <;> omega
theorem Z5 (T : Nat) (g : W9) (L : List W9) (v : Nat) :
  k8 T (g :: L) v = (decide (v ∈ g.2) || k8 T L v) := by
 simp only [k8, List.any_cons, Bool.or_assoc]
theorem l45 : B3 = b4 := by rw [T7]; rfl
theorem C49 (T : Nat) (L : List W9) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : k8 T L u = true) :
    ((A ++ [u]).filter (k8 T L)).toFinset =
      insert u (w9 (k8 T L y) y (w9 (k8 T L x) x (A.filter (k8 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, F2, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [Z5]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, p3⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases o21 : v = y
        · subst o21; exact p3 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, o21]
          rw [e, Bool.false_or] at h1
          exact h1
theorem E22 (T : Nat) (L : List W9) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : k8 T L u = true) :
    ((A ++ [u]).filter (k8 T L)).toFinset =
      insert u (w9 (k8 T L x) x (A.filter (k8 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, F2, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [Z5]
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
theorem D9 (T : Nat) (L : List W9) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (a8 : x ∈ l) : x ∈ (A.filter (k8 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, Z5]
 exact ⟨hx, by simp [a8]⟩
theorem last_cons (T : Nat) (g : W9) (L : List W9) (h : (k5 (g :: L)).getLast? = some T) :
  (L = [] ∧ q7 g = T) ∨ (k5 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [k5] using h
 | cons g' L => right; simpa [k5, List.getLast?_cons_cons] using h
theorem o1 (T : Nat) : ∀ (L : List W9) (A : List Nat), S6 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (k5 L).getLast? = some T) →
    h9 J4 t8 T (A.filter (k8 T L)).toFinset (B6 L) (K5 L)
  | [], A, _, _, b9 => by
      have B4 : T ∈ A := by
        rcases b9 with ⟨_, h⟩ | h
        · exact h
        · simp [k5] at h
      have e : (A.filter (k8 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, k8, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨B4, rfl⟩
      rw [e]
      exact k6 J4 t8 T _ _
  | g :: L, A, ⟨x76, ⟨q8, hm⟩, f43, n84, P92⟩, R0, b9 => by
      have O58 : (L = [] ∧ q7 g = T) ∨ (k5 L).getLast? = some T := by
        rcases b9 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : k8 T L (q7 g) = true := by
        rcases n84 with h | ⟨g', hg', hv⟩
        · rcases O58 with ⟨_, e⟩ | h'
          · simp [k8, e]
          · subst h; simp [k5] at h'
        · simp only [k8, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [q7 g]) ∨ (k5 L).getLast? = some T := by
        rcases O58 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have d0 : ∀ (Y3 : q7 (o, l) < 2 ^ 64), t8 (q7 (o, l)) := fun Y3 =>
        ⟨Y3, q8, by rw [l45]; exact hm⟩
      rcases f43 with ⟨x, y, R2, U12, hx, hy, O9, _⟩ | ⟨x, R2, B58, hx⟩
      · simp only at R2 U12
        subst U12
        have Y3 : q7 (o, [x, y]) < 2 ^ 64 := g6 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact R0 _ hx
          · exact R0 _ hy)
        have d8 : ∀ v ∈ A ++ [q7 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact R0 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact Y3
        have b6 := o1 T L (A ++ [q7 (o, [x, y])]) P92 d8 hlast
        rw [C49 T L A x y _ o hu] at b6
        have P4 : B6 ((o, [x, y]) :: L) = B6 L + 1 := by
          rcases R2 with rfl | rfl <;> simp only [B6, n7, cond] <;> omega
        have k1 : K5 ((o, [x, y]) :: L) = K5 L := by
          rcases R2 with rfl | rfl <;> simp only [K5, n7, cond] <;> omega
        rw [P4, k1]
        have o7 : q7 (o, [x, y]) ∉ (A.filter (k8 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => x76 h.1
        rcases R2 with rfl | rfl
        · refine y1 J4 t8 T ⟨x, y, _, false, _, _, D9 T L A _ _ x hx (by simp),
            D9 T L A _ _ y hy (by simp), O9, o7, d0 Y3, ?_, rfl⟩ b6
          intro i
          show (x &&& (y &&& b4)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, X8, decide_eq_true i.isLt, Bool.and_true]
        · refine y1 J4 t8 T ⟨x, y, _, true, _, _, D9 T L A _ _ x hx (by simp),
            D9 T L A _ _ y hy (by simp), O9, o7, d0 Y3, ?_, rfl⟩ b6
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at R2 B58
        subst B58
        subst R2
        have Y3 : q7 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := M26 x (R0 x hx)
        have d8 : ∀ v ∈ A ++ [q7 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact R0 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact Y3
        have b6 := o1 T L _ P92 d8 hlast
        rw [E22 T L A x _ _ hu] at b6
        have P4 : B6 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = B6 L := by
          simp only [B6, n7, cond]; omega
        have k1 : K5 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = K5 L + 1 := by
          simp only [K5, n7, cond]; omega
        rw [P4, k1]
        have o7 : q7 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (k8 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => x76 h.1
        refine O8 J4 t8 T ⟨x, _, _, D9 T L A _ _ x hx (by simp), o7, d0 Y3, ?_, rfl⟩ b6
        intro i
        show (b4 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, X8, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end I4
namespace I4
open D4
def b5 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == B3
def x7 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def G5 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def X0 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (b5 S (a ^^^ B3)) [] [x7 false a S ++ [a ^^^ B3], S ++ [a ^^^ B3]]
def w4 (S : List Nat) : List (List Nat) := S.flatMap (X0 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def J7 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun x9 => [false, true].map (fun I0 => x7 x9 d (x7 I0 a S) ++ [g]))
def z2 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (b5 S (G5 c a d)) [] (J7 S a d (G5 c a d))
def R9 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => z2 S p.1 p.2 false ++ z2 S p.1 p.2 true)
def A6 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (w4 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (R9 S).map (fun c => (c, b', t)))
theorem g85 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := u8 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem S72 : B3 < 2 ^ 64 := by rw [l45]; exact n6
theorem y35 {S : List Nat} {g : Nat} (hg : g ∉ S) (q8 : g ≠ 0) (hm : g ≠ B3) : b5 S g = false := by
 cases hb : b5 S g
 ·rfl
 ·exfalso
  simp only [b5, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact q8 h
  ·exact hm h
theorem F3 (k : Bool) (w : Nat) (S : List Nat) : (x7 k w S).toFinset = w9 k w S.toFinset := by
 cases k
 ·ext v
  simp only [x7, w9, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem D6 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem G85 (I0 x9 : Bool) (a d : Nat) (X : Finset Nat) : w9 I0 a (w9 x9 d X) = w9 x9 d (w9 I0 a X) := by
 ext v
 simp only [F2]
 constructor <;> rintro ⟨⟨h1, h2⟩, p3⟩ <;> exact ⟨⟨h1, p3⟩, h2⟩
theorem o74 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, N8 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl N8
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases o74 l a d ha' hd' N8 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem r88 (c : Bool) (a d i : Nat) : (G5 c a d).testBit i = J2 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [G5, J2, cond, Nat.testBit_and]
 ·simp only [G5, J2, cond, Nat.testBit_or]
theorem p59 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : G5 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem M30 (c : Bool) (a d : Nat) : G5 c a d = G5 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem K36 (S : List Nat) (a d g : Nat) (I0 x9 : Bool) : x7 x9 d (x7 I0 a S) ++ [g] ∈ J7 S a d g := by
 cases I0 <;> cases x9 <;> simp [J7]
theorem s55 {S : List Nat} (U2 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : z1 J4 t8 S.toFinset S') : ∃ c ∈ w4 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, l3, d0, l7, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have s46 := U2 a ha'
 have X52 : z = a ^^^ B3 := by
  apply g85 d0.1 (Nat.xor_lt_two_pow s46 S72)
  intro i
  have := l7 i
  simp only [J4] at this
  rw [this, Nat.testBit_xor, A4, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst X52
 have hb := y35 (S := S) (fun h => l3 (List.mem_toFinset.2 h)) d0.2.1 d0.2.2
 refine ⟨x7 k a S ++ [a ^^^ B3], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold X0
  rw [hb]
  cases k <;> simp [x7]
 ·rw [D6, F3]
theorem Y59 {S : List Nat} (U2 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : i4 J4 t8 S.toFinset S') : ∃ c ∈ R9 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, I0, x9, ha, hd, N8, hg, d0, l7, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have R37 : g = G5 c a d := by
  apply g85 d0.1 (p59 c (U2 a ha') (U2 d hd'))
  intro i
  have := l7 i
  simp only [J4] at this
  rw [this, r88]
 subst R37
 have hb := y35 (S := S) (fun h => hg (List.mem_toFinset.2 h)) d0.2.1 d0.2.2
 have hc : ∀ (x y : Nat), G5 c x y = G5 c a d → b5 S (G5 c x y) = false →
   ∀ I0 x9, x7 x9 y (x7 I0 x S) ++ [G5 c a d] ∈ z2 S x y false ++ z2 S x y true := by
  intro x y e H27 I0 x9
  cases c
  ·apply List.mem_append_left
   unfold z2
   rw [H27, ← e]
   exact K36 S x y _ I0 x9
  ·apply List.mem_append_right
   unfold z2
   rw [H27, ← e]
   exact K36 S x y _ I0 x9
 rcases o74 S a d ha' hd' N8 with hp | hp
 ·refine ⟨x7 x9 d (x7 I0 a S) ++ [G5 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb I0 x9⟩, ?_⟩
  rw [D6, F3, F3]
 ·have e := M30 c d a
  refine ⟨x7 I0 a (x7 x9 d S) ++ [G5 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) x9 I0⟩, ?_⟩
  rw [D6, F3, F3, G85]
def Q1 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: Q1 x l)
def U8 : List Nat → List Nat
 | [] => []
 | x :: l => Q1 x (U8 l)
theorem g64 (x v : Nat) : ∀ l : List Nat, v ∈ Q1 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [Q1]
  | y :: l => by
      unfold Q1
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, g64 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem u60 (v : Nat) : ∀ l : List Nat, v ∈ U8 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [U8, g64, u60 v l, List.mem_cons]
theorem O73 (l : List Nat) : (U8 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, u60]
abbrev O6 := List Nat × Nat × Nat
def nth : List O6 → Nat → Option O6
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List O6) (n : Nat) (e : O6), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def A9 (D : List O6) (i : Nat) (k : O6) : Bool :=
 match nth D i with
 | some e => decide (e = (U8 k.1, k.2.1, k.2.2))
 | none => false
def L8 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => L8 l ++ (L8 l).map (fun s => a :: s)
theorem Y1 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ L8 l
  | [] => by simp [L8]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (Y1 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, Y1 p l, rfl⟩)
def M8 (B : Nat) : List O6 := (L8 k7).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end I4
namespace v7
open D4 j5 I4
def D0 (k : Bool) (w : Nat) (L : List A1) : List A1 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem q0 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem j0 (k : Bool) (w : Nat) (L : List A1) : (D0 k w L).map Prod.fst = x7 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => q0 e.1 w))
 ·rfl
def Y6 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g B3
theorem p44 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem f0 (S : List Nat) (g : Nat) : Y6 S g = b5 S g := by
 simp only [Y6, b5, p44]
theorem F9 {k : Bool} {w : Nat} {L : List A1} {e : A1} (h : e ∈ D0 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem q5 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, q5 F G f F' h l]
def G1 (L : List A1) (a : A1) : List (List A1) :=
 cond (Y6 (L.map Prod.fst) (a.1 ^^^ B3)) [] [D0 false a.1 L ++ [g9 a], L ++ [g9 a]]
def P2 (L : List A1) : List (List A1) := L.flatMap (G1 L)
theorem N87 (L : List A1) (a : A1) : (G1 L a).map (List.map Prod.fst) = X0 (L.map Prod.fst) a.1 := by
 unfold G1 X0
 rw [f0]
 cases b5 (L.map Prod.fst) (a.1 ^^^ B3)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, j0]
  rfl
 ·rfl
theorem Q89 (L : List A1) : (P2 L).map (List.map Prod.fst) = w4 (L.map Prod.fst) :=
 q5 _ _ _ _ (N87 L) L
def n0 : List A1 → List (A1 × A1)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ n0 l
theorem e19 : ∀ L : List A1, (n0 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [n0, pairs, List.map_append, List.map_map, List.map_cons, e19 l]
    rfl
theorem L0 : ∀ (L : List A1) (p : A1 × A1), p ∈ n0 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [n0] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := L0 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def N9 (L : List A1) (a d g : A1) : List (List A1) :=
 [false, true].flatMap (fun x9 => [false, true].map (fun I0 => D0 x9 d.1 (D0 I0 a.1 L) ++ [g]))
def W3 (L : List A1) (a d : A1) (c : Bool) : List (List A1) :=
 cond (Y6 (L.map Prod.fst) (G5 c a.1 d.1)) [] (N9 L a d (r8 c a d))
def T4 (L : List A1) : List (List A1) :=
 (n0 L).flatMap (fun p => W3 L p.1 p.2 false ++ W3 L p.1 p.2 true)
theorem F8 (c : Bool) (a d : A1) : (r8 c a d).1 = G5 c a.1 d.1 := by
 cases c <;> rfl
theorem Q59 (L : List A1) (a d g : A1) : (N9 L a d g).map (List.map Prod.fst) = J7 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [N9, J7, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, j0]
theorem I46 (L : List A1) (a d : A1) (c : Bool) :
  (W3 L a d c).map (List.map Prod.fst) = z2 (L.map Prod.fst) a.1 d.1 c := by
 unfold W3 z2
 rw [f0]
 cases b5 (L.map Prod.fst) (G5 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [Q59, F8]
 ·rfl
theorem N68 (L : List A1) : (T4 L).map (List.map Prod.fst) = R9 (L.map Prod.fst) := by
 unfold T4 R9
 rw [← e19]
 exact q5 (fun p : A1 × A1 => W3 L p.1 p.2 false ++ W3 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : A1 × A1 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => z2 (L.map Prod.fst) p.1 p.2 false ++ z2 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, I46, I46]) _
def T6 (L : List A1) (b t : Nat) : List (List A1 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (P2 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (T4 L).map (fun c => (c, b', t)))
theorem e23 (L : List A1) (b t : Nat) :
    (T6 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = A6 (L.map Prod.fst) b t := by
  unfold T6 A6
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (P2 L)) =
        List.map (fun c => (c, b, t')) (w4 (L.map Prod.fst))
      rw [← Q89, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (T4 L)) =
        List.map (fun c => (c, b', t)) (R9 (L.map Prod.fst))
      rw [← N68, List.map_map, List.map_map]
      rfl
theorem f32 {L : List A1} (hL : ∀ e ∈ L, Good e) {c : List A1} (hc : c ∈ P2 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold G1 at hc
 rw [f0] at hc
 cases hb : b5 (L.map Prod.fst) (a.1 ^^^ B3)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (F9 he)
  ·rw [List.mem_singleton.1 he]; exact g33 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact g33 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem h67 {L : List A1} (hL : ∀ e ∈ L, Good e) {a d g : A1} (hg : Good g) {c : List A1}
  (hc : c ∈ N9 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨x9, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨I0, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (F9 (F9 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem O98 {L : List A1} (hL : ∀ e ∈ L, Good e) {a d : A1} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List A1} (hc : c ∈ W3 L a d cc) : ∀ e ∈ c, Good e := by
 unfold W3 at hc
 rw [f0] at hc
 cases hb : b5 (L.map Prod.fst) (G5 cc a.1 d.1)
 ·rw [hb] at hc
  exact h67 hL (X89 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem z96 {L : List A1} (hL : ∀ e ∈ L, Good e) {c : List A1} (hc : c ∈ T4 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := L0 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact O98 hL h2.1 h2.2 false hc
 ·exact O98 hL h2.1 h2.2 true hc
theorem o73 {L : List A1} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List A1 × Nat × Nat}
    (hk : k ∈ T6 L b t) : ∀ e ∈ k.1, Good e := by
  unfold T6 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact f32 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact z96 hL hc
theorem Y53 {S : List Nat} {g : Nat} (h : b5 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [b5, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem K4 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, K4 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem K2 (k : Bool) (w : Nat) (S : List Nat) : (x7 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem n19 {L : List A1} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List A1 × Nat × Nat}
    (hk : k ∈ T6 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold T6 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold G1 at hc
      rw [f0] at hc
      cases hb : b5 (L.map Prod.fst) (a.1 ^^^ B3)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := Y53 hb
        rcases hc with rfl | rfl
        · show ((D0 false a.1 L ++ [g9 a]).map Prod.fst).Nodup
          rw [List.map_append, j0]
          exact K4 _ _ (hL.sublist (K2 _ _ _)) (fun h => hg ((K2 _ _ _).subset h))
        · show ((L ++ [g9 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact K4 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ W3 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold W3 at hc
        rw [f0] at hc
        cases hb : b5 (L.map Prod.fst) (G5 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := Y53 hb
          obtain ⟨x9, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨I0, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, j0, j0]
          have hs := (K2 x9 p.2.1 _).trans (K2 I0 p.1.1 (L.map Prod.fst))
          refine K4 _ (r8 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [F8]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def W7 : List A1 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (W7 l)
theorem K53 (i : Nat) : ∀ (l : List A1) (u : A1), u ∈ l → u.2.2.2.2.testBit i = true → (W7 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [W7, Q7]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [K53 i l u hu h, Bool.or_true]
theorem M6 {T : Nat} {TD : A1} {L : List A1} (ok : Nat → Prop) (b t : Nat) (B4 : TD.1 = T) (W8 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : N0 TD (W7 L) = true) : ¬ h9 J4 ok T (L.map Prod.fst).toFinset b t := by
 intro K1
 have l8 := (d2 J4 (T3 T) ok T (fun _ => rfl) K1).1
 unfold N0 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := o5 h
 obtain ⟨z5, O7⟩ := (x8 W8 i).1 h1
 rw [B4] at O7
 obtain ⟨w, hw, S8⟩ := l8 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ O7
 obtain ⟨e, he, rfl⟩ := Y7 hw
 have p3 : e.2.2.2.2.testBit i = true := (x8 (hL e he) i).2 ⟨z5, S8⟩
 rw [K53 i L e he p3] at h2
 exact Bool.noConfusion h2
def x82 (TD : A1) (D : List O6) (L : List A1) (b t c x : Nat) : Bool :=
 match c with
 | 0 => N0 TD (W7 L)
 | 1 => j9 L b
 | 2 => E1 TD L t
 | 3 => Q9 TD L t
 | 4 => x3 TD L b false x
 | 5 => x3 TD L b true x
 | _ => A9 D x (L.map Prod.fst, b, t)
def V5 (TD : A1) (D : List O6) (L : List A1) (b t H : Nat) : Bool := x82 TD D L b t (H % 8) (H / 8 % 65536)
theorem J54 {T : Nat} {TD : A1} {D : List O6} {L : List A1} {b t H : Nat} (B4 : TD.1 = T)
    (W8 : Good TD) (hL : ∀ e ∈ L, Good e) (r3 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (U8 (L.map Prod.fst), b, t) → ¬ o4 T e.1 e.2.1 e.2.2)
    (h : V5 TD D L b t H = true) : ¬ o4 T (L.map Prod.fst) b t := by
  unfold V5 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact M6 t8 b t B4 W8 hL h
  | 1, h => exact a7 t8 b t r3 h
  | 2, h => exact x2 t8 b t B4 W8 hL h
  | 3, h => exact B10 t8 b t B4 W8 hL h
  | 4, h => exact S5 t8 t B4 W8 hL r3 h
  | 5, h => exact S5 t8 t B4 W8 hL r3 h
  | n + 6, h =>
    change A9 D x (L.map Prod.fst, b, t) = true at h
    intro K1
    unfold A9 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show h9 J4 t8 T (U8 (L.map Prod.fst)).toFinset b t
      rw [O73]
      exact K1
def A42 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def u6 (TD : A1) (D : List O6) : List (List A1 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: P6, H => V5 TD D k.1 k.2.1 k.2.2 H && u6 TD D P6 (A42 H)
theorem m7 (TD : A1) (D : List O6) : ∀ (P6 : List (List A1 × Nat × Nat)) (H : Nat), u6 TD D P6 H = true →
    ∀ k ∈ P6, ∃ H', V5 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: P6, H, h, k, hk => by
    simp only [u6, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact m7 TD D P6 _ h.2 k hk
theorem j8 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (j8 l)
def F5 : List A1 → List (List A1)
 | [] => [[]]
 | a :: l => F5 l ++ (F5 l).map (fun s => a :: s)
theorem f66 : ∀ L : List A1, (F5 L).map (List.map Prod.fst) = L8 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold F5 L8
    rw [← f66 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem k4 : ∀ (L R : List A1), R ∈ F5 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [F5, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (k4 l R h e he)
    · obtain ⟨A2, Q3, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (k4 l A2 Q3 e he)
def z0 : List A1 := k7.map mkD
def m8 (B : Nat) : List (List A1 × Nat × Nat) :=
 (F5 z0).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem k98 (B : Nat) : (m8 B).map (fun k => (k.1.map Prod.fst, k.2)) = M8 B := by
 unfold m8 M8
 rw [q5 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), f66, z0, j8]
theorem N27 {B : Nat} {k : List A1 × Nat × Nat} (hk : k ∈ m8 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, m9, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (k4 _ R m9 e he)
 exact p4 (X3 w hw)
theorem o8 : ∀ (L R : List A1), R ∈ F5 L → R.Sublist L
  | [], R, h => by
    simp only [F5, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (o8 l R h).cons a
    · obtain ⟨A2, Q3, rfl⟩ := List.mem_map.1 h
      exact (o8 l A2 Q3).cons_cons a
theorem H90 : k7.Nodup := by decide +kernel
theorem P99 {B : Nat} {k : List A1 × Nat × Nat} (hk : k ∈ m8 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, m9, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (o8 _ R m9).map Prod.fst
 rw [z0, j8] at this
 exact H90.sublist this
end v7
namespace z9
open D4 j5 I4 v7
def m2 (K9 b7 : Nat) (e : A1) : Nat := Nat.land K9 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 b7))
def S0 (n b' o27 l33 O22 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - o27) || !(Nat.beq (Nat.land l33 O22) l33)
def w7 (L : List A1) (n b' J8 sd : Nat) (a d g : A1) : List (List A1 × Bool) :=
  [false, true].flatMap (fun x9 => [false, true].map (fun I0 =>
    (D0 x9 d.1 (D0 I0 a.1 L) ++ [g],
      S0 n b' (J0 (!I0) + J0 (!x9)) (Nat.lor (cond I0 0 J8) (cond x9 0 sd)) g.2.2.2.2)))
def O4 (L : List A1) (n b' J8 sd : Nat) (a d : A1) (c : Bool) : List (List A1 × Bool) :=
 cond (Y6 (L.map Prod.fst) (G5 c a.1 d.1)) [] (w7 L n b' J8 sd a d (r8 c a d))
def d1 (L : List A1) (n b' J8 sd : Nat) (a d : A1) : List (List A1 × Bool) :=
 O4 L n b' J8 sd a d false ++ O4 L n b' J8 sd a d true
def H4 (L : List A1) (n b' K9 b7 : Nat) : List (List A1 × Bool) :=
 (n0 L).flatMap (fun p => d1 L n b' (m2 K9 b7 p.1) (m2 K9 b7 p.2) p.1 p.2)
def o2 (t' s8 V7 : Nat) (z : A1) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land s8 (Nat.lor V7 (Nat.land z.2.1 z.2.2.2.2))) s8)
def r9 (L : List A1) (n b t' s8 V7 : Nat) (a : A1) : List (List A1 × Bool) :=
  cond (Y6 (L.map Prod.fst) (a.1 ^^^ B3)) []
    [(D0 false a.1 L ++ [g9 a], Nat.blt (b + 1) n || o2 t' s8 V7 (g9 a)),
     (L ++ [g9 a], Nat.blt (b + 1) (n + 1) || o2 t' s8 V7 (g9 a))]
def W4 (L : List A1) (n b t' s8 V7 : Nat) : List (List A1 × Bool) := L.flatMap (r9 L n b t' s8 V7)
def w1 (L : List A1) (n b t K9 b7 s8 V7 : Nat) : List (List A1 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (W4 L n b t' s8 V7).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (H4 L n b' K9 b7).map (fun c => (c.1, b', t, c.2)))
theorem i7 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, i7 F G F' h l]
theorem F86 (L : List A1) (n b' J8 sd : Nat) (a d g : A1) :
  (w7 L n b' J8 sd a d g).map Prod.fst = N9 L a d g := rfl
theorem R35 (L : List A1) (n b' J8 sd : Nat) (a d : A1) (c : Bool) :
  (O4 L n b' J8 sd a d c).map Prod.fst = W3 L a d c := by
 unfold O4 W3
 cases Y6 (L.map Prod.fst) (G5 c a.1 d.1)
 ·exact F86 L n b' J8 sd a d _
 ·rfl
theorem B17 (L : List A1) (n b' K9 b7 : Nat) : (H4 L n b' K9 b7).map Prod.fst = T4 L := by
 unfold H4 T4
 exact i7 _ _ _ (fun p => by rw [d1, List.map_append, R35, R35]) _
theorem d63 (L : List A1) (n b t' s8 V7 : Nat) (a : A1) :
  (r9 L n b t' s8 V7 a).map Prod.fst = G1 L a := by
 unfold r9 G1
 cases Y6 (L.map Prod.fst) (a.1 ^^^ B3) <;> rfl
theorem n54 (L : List A1) (n b t' s8 V7 : Nat) : (W4 L n b t' s8 V7).map Prod.fst = P2 L :=
 i7 _ _ _ (d63 L n b t' s8 V7) L
theorem t65 (L : List A1) (n b t K9 b7 s8 V7 : Nat) :
    (w1 L n b t K9 b7 s8 V7).map (fun k => (k.1, k.2.1, k.2.2.1)) = T6 L b t := by
  unfold w1 T6
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (W4 L n b t' s8 V7)) =
        List.map (fun c => (c, b, t')) (P2 L)
      rw [← n54 L n b t' s8 V7, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (H4 L n b' K9 b7)) =
        List.map (fun c => (c, b', t)) (T4 L)
      rw [← B17 L n b' K9 b7, List.map_map, List.map_map]
      rfl
theorem U50 (w : Nat) : ∀ L : List A1, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have Z0 := U50 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have L3 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [q0]
        simp only [bne_iff_ne, ne_eq]
        intro Z6
        exact h.1 (by rw [hw, ← Z6]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [q0, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 L3, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [q0]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem O2 (k : Bool) (w : Nat) (L : List A1) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (D0 k w L).length + J0 (!k) := by
 cases k
 ·exact U50 w L h
 ·simp [D0, J0]
theorem P77 (k : Bool) (w : Nat) (L : List A1) (h : (L.map Prod.fst).Nodup) : ((D0 k w L).map Prod.fst).Nodup := by
 rw [j0]
 exact h.sublist (K2 _ _ _)
theorem j51 {w : Nat} {L : List A1} {e : A1} (h : e ∈ D0 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [q0] at h2
 simpa using h2
theorem X63 (i : Nat) : ∀ l : List A1, (W7 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [W7] at h
  | v :: l, h => by
    rw [W7, Q7] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := X63 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem q62 {TD : A1} {L w2 : List A1} {a g : A1} {i : Nat} (r3 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (m2 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (X7 : ∀ e ∈ w2, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : N0 TD (W7 w2) = true := by
 unfold m2 at hs
 rw [x4, W1, x4] at hs
 have B4 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have R0 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [R0]; cases (acc L 0 0).2.testBit i <;> simp
 have p5 : (W7 w2).testBit i = false := by
  cases R2 : (W7 w2).testBit i
  ·rfl
  ·obtain ⟨u, hu, O1⟩ := X63 i w2 R2
   rcases X7 u hu with rfl | ⟨C7, S8⟩
   ·rw [hg] at O1; exact absurd O1 Bool.noConfusion
   ·have I87 : u ≠ a := fun h => S8 (by rw [h])
    rw [m0 i L 0 0 u a C7 ha I87 O1 R0] at hC
    exact absurd hC Bool.noConfusion
 unfold N0
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (W7 w2)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have p3 : (Nat.land TD.2.2.2.2 (W7 w2)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [x4, B4, p5] at p3
  exact absurd p3 (by decide)
theorem X42 {TD : A1} {L : List A1} {a d g : A1} {b' : Nat} (r3 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List A1 × Bool}
  (hc : c ∈ w7 L L.length b' (m2 TD.2.2.2.2 (acc L 0 0).2 a) (m2 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : j9 c.1 b' = true ∨ N0 TD (W7 c.1) = true := by
 obtain ⟨x9, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨I0, -, rfl⟩ := List.mem_map.1 hc
 simp only [S0, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (D0 x9 d.1 (D0 I0 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := O2 I0 a.1 L r3
  have h2 := O2 x9 d.1 (D0 I0 a.1 L) (P77 I0 a.1 L r3)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := o5 hf
  rw [Q7] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases I0
   ·refine q62 r3 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (j51 (F9 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases x9
   ·refine q62 r3 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := j51 he
     exact Or.inr ⟨F9 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem d16 {TD : A1} {L : List A1} {b' : Nat} (r3 : (L.map Prod.fst).Nodup) {c : List A1 × Bool}
  (hc : c ∈ H4 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  j9 c.1 b' = true ∨ N0 TD (W7 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := L0 L p hp
 have key : ∀ cc, c ∈ O4 L L.length b' (m2 TD.2.2.2.2 (acc L 0 0).2 p.1) (m2 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → j9 c.1 b' = true ∨ N0 TD (W7 c.1) = true := by
  intro cc hc
  unfold O4 at hc
  cases hb : Y6 (L.map Prod.fst) (G5 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact X42 r3 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem o90 (i : Nat) : ∀ (l : List A1) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases o90 i l _ h with h | ⟨u, hu, h⟩
    · rw [Q7] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem P55 {TD : A1} {L w2 : List A1} {z : A1} {t' : Nat}
  (X7 : ∀ e ∈ w2, e ∈ L ∨ e = z)
  (h : o2 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : E1 TD w2 t' = true := by
 unfold o2 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨V8, h⟩ := h
 obtain ⟨i, h1, h2⟩ := o5 h
 rw [Q7, Bool.or_eq_false_iff] at h2
 have p5 : (nl w2 0).testBit i = false := by
  cases R2 : (nl w2 0).testBit i
  ·rfl
  ·rcases o90 i w2 0 R2 with q8 | ⟨u, hu, O1⟩
   ·simp at q8
   ·rcases X7 u hu with C7 | rfl
    ·rw [i3 i L 0 u C7 O1] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [O1] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold E1 W0
 rw [V8, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl w2 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have p3 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl w2 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [x4 (Nat.land TD.2.1 TD.2.2.2.2), h1, p5] at p3
  exact absurd p3 (by decide)
theorem R19 {TD : A1} {L : List A1} {b t' : Nat} (r3 : (L.map Prod.fst).Nodup) {c : List A1 × Bool}
  (hc : c ∈ W4 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  j9 c.1 b = true ∨ E1 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold r9 at hc
 cases hb : Y6 (L.map Prod.fst) (a.1 ^^^ B3)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || o2 t' _ (nl L 0) (g9 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (D0 false a.1 L ++ [g9 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := O2 false a.1 L r3
    simp only [J0, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine P55 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (F9 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || o2 t' _ (nl L 0) (g9 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [g9 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine P55 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem S75 {TD : A1} {L : List A1} {b t : Nat} (r3 : (L.map Prod.fst).Nodup)
    {k : List A1 × Nat × Nat × Bool}
    (hk : k ∈ w1 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    j9 k.1 k.2.1 = true ∨ N0 TD (W7 k.1) = true ∨ E1 TD k.1 k.2.2.1 = true := by
  unfold w1 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases R19 r3 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases d16 r3 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def Q5 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => Q5 l n
theorem p9 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), Q5 l n = some e → e ∈ l
  | [], _, _, h => by simp [Q5] at h
  | x :: l, 0, e, h => by
      simp only [Q5, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (p9 l n e h)
def p6 (F7 : List (List (List O6))) (x : Nat) : Option O6 :=
  match Q5 F7 (x / 128) with
  | some D2 =>
    match Q5 D2 (x / 8 % 16) with
    | some Q0 => Q5 Q0 (x % 8)
    | none => none
  | none => none
theorem E84 (F7 : List (List (List O6))) (x : Nat) (e : O6) (h : p6 F7 x = some e) :
  ∃ D2 ∈ F7, ∃ Q0 ∈ D2, e ∈ Q0 := by
 unfold p6 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i Q0 h1
   exact ⟨D2, p9 _ _ _ h2, Q0, p9 _ _ _ h1, p9 _ _ _ h⟩
  ·cases h
 ·cases h
def f2 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && f2 l m
 | _, _ => false
theorem P91 : ∀ (l m : List Nat), f2 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [f2] at h
  | _ :: _, [], h => by simp [f2] at h
  | a :: l, b :: m, h => by
    simp only [f2, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, P91 l m h.2]
def K7 (e k : O6) : Bool := f2 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem X29 {e k : O6} (h : K7 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [K7, Bool.and_eq_true] at h
 rw [P91 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def n8 (F7 : List (List (List O6))) (i : Nat) (k : O6) : Bool :=
 match p6 F7 i with
 | some e => K7 e (U8 k.1, k.2.1, k.2.2)
 | none => false
def Y5 (TD : A1) (F7 : List (List (List O6))) (L : List A1) (b t c x : Nat) : Bool :=
 match c with
 | 0 => N0 TD (W7 L)
 | 1 => j9 L b
 | 2 => E1 TD L t
 | 3 => Q9 TD L t
 | 4 => x3 TD L b false x
 | 5 => x3 TD L b true x
 | _ => n8 F7 x (L.map Prod.fst, b, t)
def e9 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def b1 (X : List (List (List (O6 × Nat)))) : List (List (List O6)) := X.map (List.map (List.map Prod.fst))
theorem Z92 {α : Type} {X : List (List (List α))} {e : α} : e ∈ e9 X ↔ ∃ b7 ∈ X, ∃ y7 ∈ b7, e ∈ y7 := by
 unfold e9
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, b9, he⟩
  obtain ⟨b7, F4, rfl⟩ := List.mem_map.1 b9
  obtain ⟨y7, I7, i45⟩ := List.mem_flatten.1 he
  exact ⟨b7, F4, y7, I7, i45⟩
 ·rintro ⟨b7, F4, y7, I7, he⟩
  exact ⟨b7.flatten, List.mem_map.2 ⟨b7, F4, rfl⟩, List.mem_flatten.2 ⟨y7, I7, he⟩⟩
theorem A62 {X : List (List (List (O6 × Nat)))} {e : O6} (h : ∃ D2 ∈ b1 X, ∃ Q0 ∈ D2, e ∈ Q0) :
  e ∈ (e9 X).map Prod.fst := by
 obtain ⟨D2, q16, Q0, J39, he⟩ := h
 obtain ⟨b7, F4, rfl⟩ := List.mem_map.1 q16
 obtain ⟨y7, I7, rfl⟩ := List.mem_map.1 J39
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, Z92.2 ⟨b7, F4, y7, I7, hp⟩, rfl⟩
theorem I38 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun b7 => b7.all (fun y7 => y7.all p)) = true) : (e9 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨b7, F4, y7, I7, he⟩ := Z92.1 he
 have h2 := List.all_eq_true.1 (h b7 F4) y7 I7
 exact List.all_eq_true.1 h2 e he
def b31 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match Q5 W (i / 64) with
  | some a =>
    match Q5 a (i / 8 % 8) with
    | some b => (Q5 b (i % 8)).getD 0
    | none => 0
  | none => 0
def N3 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => b31 W (v % 2 ^ w) :: N3 W w n (v / 2 ^ w)
def h90 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (O6 × Nat) :=
 l.map (fun e => ((N3 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem S34 {T : Nat} {TD : A1} {F7 : List (List (List O6))} {L : List A1} {b t c x : Nat} (B4 : TD.1 = T)
    (W8 : Good TD) (hL : ∀ e ∈ L, Good e) (r3 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ F7, ∃ Q0 ∈ D2, e ∈ Q0) → e = (U8 (L.map Prod.fst), b, t) → ¬ o4 T e.1 e.2.1 e.2.2)
    (h : Y5 TD F7 L b t c x = true) : ¬ o4 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact M6 t8 b t B4 W8 hL h
  | 1, h => exact a7 t8 b t r3 h
  | 2, h => exact x2 t8 b t B4 W8 hL h
  | 3, h => exact B10 t8 b t B4 W8 hL h
  | 4, h => exact S5 t8 t B4 W8 hL r3 h
  | 5, h => exact S5 t8 t B4 W8 hL r3 h
  | n + 6, h =>
    change n8 F7 x (L.map Prod.fst, b, t) = true at h
    intro K1
    unfold n8 at h
    cases he : p6 F7 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := X29 h
      apply hD e (E84 F7 _ e he) e1
      rw [e1]
      show h9 J4 t8 T (U8 (L.map Prod.fst)).toFinset b t
      rw [O73]
      exact K1
def L84 (f5 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + f5)))
end z9
namespace K3
open D4 j5 I4 v7 z9
def Z9 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (O6 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((N3 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: Z9 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def j2 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem G8 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : j2 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def u4 (TD : A1) (F7 : List (List (List O6))) (f5 m : Nat) (L : List A1) (b t H : Nat) : Bool :=
 Y5 TD F7 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ f5))
def W6 (TD : A1) (F7 : List (List (List O6))) (f5 : Nat) (S : List Nat) (g : Nat) (L : List A1) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (Y6 S g) (some H) (cond (u4 TD F7 f5 m L b t H) (some (L84 f5 m H)) none))
theorem Q69 {TD : A1} {F7 : List (List (List O6))} {f5 : Nat} {S : List Nat} {g : Nat} {L : List A1}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : W6 TD F7 f5 S g L m b t f H = some r) :
  f = true ∨ Y6 S g = true ∨ ∃ c x, Y5 TD F7 L b t c x = true := by
 cases f
 ·cases hb : Y6 S g
  ·cases hk : u4 TD F7 f5 m L b t H
   ·unfold W6 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem V57 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def J9 (L : List A1) (a d g : A1) (I0 x9 : Bool) : List A1 := D0 x9 d.1 (D0 I0 a.1 L) ++ [g]
def R4 (n b' J8 sd : Nat) (g : A1) (I0 x9 : Bool) : Bool :=
 S0 n b' (J0 (!I0) + J0 (!x9)) (Nat.lor (cond I0 0 J8) (cond x9 0 sd)) g.2.2.2.2
def U4 (TD : A1) (F7 : List (List (List O6))) (f5 : Nat) (L : List A1) (n b t' s8 V7 : Nat) :
    List A1 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    j2 (W6 TD F7 f5 (L.map Prod.fst) (a.1 ^^^ B3) (D0 false a.1 L ++ [g9 a]) n b t'
        (Nat.blt (b + 1) n || o2 t' s8 V7 (g9 a)) H) fun H1 =>
    j2 (W6 TD F7 f5 (L.map Prod.fst) (a.1 ^^^ B3) (L ++ [g9 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || o2 t' s8 V7 (g9 a)) H1) fun H2 =>
    U4 TD F7 f5 L n b t' s8 V7 l H2
theorem i11 {TD : A1} {F7 : List (List (List O6))} {f5 : Nat} {L : List A1} {n b t' s8 V7 : Nat} :
    ∀ (l : List A1) (H r : Nat), U4 TD F7 f5 L n b t' s8 V7 l H = some r →
    ∀ a ∈ l, ∀ k ∈ r9 L n b t' s8 V7 a, k.2 = true ∨ ∃ cc x, Y5 TD F7 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold U4 at h
    obtain ⟨H1, h1, h⟩ := G8 h
    obtain ⟨H2, h2, p3⟩ := G8 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold r9 at hk
      cases hb : Y6 (L.map Prod.fst) (a.1 ^^^ B3)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact V57 hb (Q69 h1)
        · exact V57 hb (Q69 h2)
      · rw [hb] at hk
        simp at hk
    · exact i11 l H2 r p3 a ha k hk
theorem X10 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def Y2 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem L61 (x k m p : Nat) : (Y2 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold Y2
 rw [Q7, x4, D8, W1, x4]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def X1 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem e5 {g h w x m : Nat} (hx : X1 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (n67 : h < g)
    (z76 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (g57 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (G73 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    X1 h w (Y2 x (63 * h) m) := by
  intro p
  have D37 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [L61, hx p, hx (p - 63 * h), hm p, D37]
  constructor
  · rintro (⟨⟨h1, -, p3⟩, -, h5⟩ | ⟨q8, ⟨h1, h2, p3⟩, I6⟩)
    · obtain ⟨e1, e2⟩ := z76 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact p3⟩
    · have o6 : ¬ (p - 63 * h) % (64 * g) < h := fun e6 => I6 ⟨h1, e6⟩
      obtain ⟨e1, e2, p8⟩ := G73 p q8 h1 h2 o6
      exact ⟨e1, e2, by rw [← p8]; exact p3⟩
  · rintro ⟨h1, h2, p3⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := z76 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact p3⟩, h1, c⟩
    · obtain ⟨e1, e2, p8, o9⟩ := g57 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [o9]; exact p3⟩, fun e6 => absurd e6.2 (by omega)⟩
def l2 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (l2 G h n) G)
theorem U0 (G h : Nat) (e6 : h ≤ G) : ∀ n p, (l2 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [l2]
  | n + 1, p => by
    rw [l2, Q7, D8, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, U0 G h e6 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, p3⟩)
        · omega
        · exact ⟨by omega, p3⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem F92 : ∀ p, (l2 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 U0 4096 32 (by decide) 1
theorem q95 : ∀ p, (l2 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 U0 2048 16 (by decide) 2
theorem E61 : ∀ p, (l2 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 U0 1024 8 (by decide) 4
theorem h94 : ∀ p, (l2 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 U0 512 4 (by decide) 8
theorem L87 : ∀ p, (l2 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 U0 256 2 (by decide) 16
theorem x86 : ∀ p, (l2 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 U0 128 1 (by decide) 32
def m5 (w : Nat) : Nat :=
 Y2 (Y2 (Y2 (Y2 (Y2 (Y2 w (63 * 32) (l2 4096 32 1)) (63 * 16) (l2 2048 16 2)) (63 * 8) (l2 1024 8 4))
  (63 * 4) (l2 512 4 8)) (63 * 2) (l2 256 2 16)) (63 * 1) (l2 128 1 32)
theorem p26 {w : Nat} (hw : w < 2 ^ 64) : m5 w = I5 w := by
 have q8 : X1 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [i88 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := e5 q8 F92 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := e5 h1 q95 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have p3 := e5 h2 E61 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have I6 := e5 p3 h94 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := e5 I6 L87 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have o6 := e5 h5 x86 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold m5
 rw [o6 p, B8]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨R3, Q6, n4⟩
  exact ⟨⟨R3, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact n4⟩
 ·rintro ⟨⟨R3, Q6⟩, n4⟩
  exact ⟨R3, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact n4⟩
def e32 (w : Nat) : A1 := b8 w (m5 w)
theorem I75 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map e32 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, I75 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show b8 w (m5 w) :: _ = b8 w (I5 w) :: _
    rw [p26 (h w (List.mem_cons_self ..))]
end K3
namespace K3
open D4 j5 I4 v7 z9
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section P45
variable {T : Nat} {TD : A1} {L : List A1}
theorem l9 (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e) {b7 : Nat} (F4 : Sub (acc L 0 0).2 b7)
  {e : A1} (he : e ∈ L) {p : Nat} (h : (g5 TD e b7).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, R5 J4 (T3 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold g5 P7 at h
 simp only [x4, g8, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, i5⟩ := (y4 _ _).1 h1
 simp only [W1, x4] at i5
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   b7.testBit (p + j) = false := by
  revert i5
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases b7.testBit (p + j) <;> simp
 obtain ⟨i2, V4, Y4⟩ := hu
 rw [x8 W8, e1, e2, B4] at i2
 have s0 := (x8 (hL e he) _).1 V4
 rw [e1, e2] at s0
 refine ⟨⟨j, hj⟩, i2.2, s0.2, fun v hv T8 => ?_⟩
 obtain ⟨e', Z8, rfl⟩ := Y7 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra S8
 have p3 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [x8 (hL e' Z8), e1, e2]; exact ⟨i2.1, S8⟩
 have t3 : e' ≠ e := fun q8 => T8 (by rw [q8])
 have I6 := F4 _ (m0 (p + j) L 0 0 e' e Z8 he t3 p3 V4)
 rw [Y4] at I6
 exact Bool.noConfusion I6
theorem U31 (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e) {b7 : Nat} (F4 : Sub (acc L 0 0).2 b7)
    {e e' : A1} (he : e ∈ L) (Z8 : e' ∈ L)
    (S8 : e.1 ≠ e'.1) (h : pr (e, g5 TD e b7) (e', g5 TD e' b7) = true) :
    z3 J4 (T3 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : A1, Good f → o3 (Nat.land (g5 TD e b7) (g5 TD e' b7)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, R5 J4 (T3 T) (L.map Prod.fst).toFinset e.1 x ∧
        R5 J4 (T3 T) (L.map Prod.fst).toFinset e'.1 x ∧
        R5 J4 (T3 T) (L.map Prod.fst).toFinset e.1 y ∧
        R5 J4 (T3 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, U7, h1, h2, p3, I6⟩ := r5 hv
    rw [x4, Bool.and_eq_true] at h1 h2
    obtain ⟨R3, Q6, n4⟩ := l9 B4 W8 hL F4 he h1.1
    obtain ⟨-, -, A7⟩ := l9 B4 W8 hL F4 Z8 h1.2
    obtain ⟨q6, a6, C5⟩ := l9 B4 W8 hL F4 he h2.1
    obtain ⟨-, -, F1⟩ := l9 B4 W8 hL F4 Z8 h2.2
    have r1 : p / 64 < 64 := by omega
    have V6 : U7 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at p3
    rw [(hf U7).2.2.1] at I6
    simp only [R3, Q6, q6, a6, decide_true, Bool.true_and] at p3 I6
    refine ⟨⟨p / 64, r1⟩, ⟨U7 / 64, V6⟩, n4 r1, A7 r1, C5 V6, F1 V6, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (U7 / 64)
    rw [p3, I6]; exact Bool.noConfusion
  unfold pr M3 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, E0, A3, hd⟩ := key e (hL e he) h
    exact ⟨S8, x, y, s1, s2, E0, A3, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, E0, A3, hd⟩ := key e' (hL e' Z8) h
    exact ⟨S8, x, y, s1, s2, E0, A3, Or.inr hd⟩
theorem M46 (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e) {b7 : Nat} (F4 : Sub (acc L 0 0).2 b7)
  {e : A1} (he : e ∈ L)
  (h : i0 TD (e, g5 TD e b7) = true) : a9 J4 (T3 T) (L.map Prod.fst).toFinset e.1 := by
 unfold i0 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, U7, h1, h2, p3, I6⟩ := r5 h
  rw [x4, Bool.and_eq_true] at h1 h2
  obtain ⟨R3, Q6, n4⟩ := l9 B4 W8 hL F4 he h1.1
  obtain ⟨q6, a6, C5⟩ := l9 B4 W8 hL F4 he h2.1
  have r1 : p / 64 < 64 := by omega
  have V6 : U7 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(W8 p).2.2.1] at t1
  rw [(W8 U7).2.2.1] at t2
  rw [(hL e he p).2.2.1] at p3
  rw [(hL e he U7).2.2.1] at I6
  simp only [R3, Q6, q6, a6, decide_true, Bool.true_and, B4] at p3 I6 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨U7 / 64, V6⟩, n4 r1, C5 V6, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (U7 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (U7 / 64)
   rw [p3, I6]; exact Bool.noConfusion
 ·obtain ⟨p, U7, h1, h2, p3, I6⟩ := r5 h
  rw [x4, Bool.and_eq_true] at h1 h2
  obtain ⟨R3, Q6, n4⟩ := l9 B4 W8 hL F4 he h1.1
  obtain ⟨q6, a6, C5⟩ := l9 B4 W8 hL F4 he h2.1
  have r1 : p / 64 < 64 := by omega
  have V6 : U7 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [W1, (W8 p).2.2.1, g8] at t1
  rw [W1, (W8 U7).2.2.1, g8] at t2
  rw [(hL e he p).2.2.1] at p3
  rw [(hL e he U7).2.2.1] at I6
  simp only [R3, Q6, q6, a6, decide_true, Bool.true_and, B4, Bool.xor_true, Bool.not_eq_true'] at p3 I6 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨U7 / 64, V6⟩, n4 r1, C5 V6, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (U7 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (U7 / 64)
   rw [p3, I6]; exact Bool.noConfusion
def f1 (TD : A1) (C : List A1) (b7 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + J0 β) && S9 pr (C.map (fun e => (e, g5 TD e b7))) &&
  (!β || (C.map (fun e => (e, g5 TD e b7))).all (i0 TD))
theorem k74 (ok : Nat → Prop) (t : Nat) (B4 : TD.1 = T) (W8 : Good TD) (hL : ∀ e ∈ L, Good e)
  (r3 : (L.map Prod.fst).Nodup) {C : List A1} (s6 : ∀ e ∈ C, e ∈ L) (S7 : (C.map Prod.fst).Nodup)
  {b7 len b : Nat} (F4 : Sub (acc L 0 0).2 b7) (hlen : len ≤ L.length) {β : Bool}
  (h : f1 TD C b7 len b β = true) : ¬ h9 J4 ok T (L.map Prod.fst).toFinset b t := by
 intro K1
 have v8 := d2 J4 (T3 T) ok T (fun _ => rfl) K1
 unfold f1 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨Y3, H7⟩, K0⟩ := h
 have P1 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have I8 : f4 J4 (T3 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := P1 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (s6 e he))
  ·intro i hi j hj hij
   obtain ⟨V9, N6, rfl⟩ := P1 i hi
   obtain ⟨H9, l0, rfl⟩ := P1 j hj
   have S8 : (V9, g5 TD V9 b7) ≠ (H9, g5 TD H9 b7) :=
    fun q8 => hij (by rw [(Prod.mk.inj q8).1])
   rcases M7 pr _ H7 _ (List.mem_map_of_mem (f := fun e => (e, g5 TD e b7)) N6)
    _ (List.mem_map_of_mem (f := fun e => (e, g5 TD e b7)) l0) S8 with h1 | h1
   ·exact U31 B4 W8 hL F4 (s6 _ N6) (s6 _ l0) hij h1
   ·exact V77 J4 (T3 T) (U31 B4 W8 hL F4 (s6 _ l0) (s6 _ N6) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨V9, N6, rfl⟩ := P1 i hi
   rw [hb] at K0
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at K0
   exact M46 B4 W8 hL F4 (s6 _ N6)
    (K0 _ (List.mem_map_of_mem (f := fun e => (e, g5 TD e b7)) N6))
 have h1 := v8.2 _ β I8
 rw [List.toFinset_card_of_nodup r3, List.toFinset_card_of_nodup S7] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + J0 β := by rw [← Nat.blt_eq]; exact Y3
 omega
end P45
theorem s97 (i : Nat) {l₁ l₂ : List A1} (hs : l₁.Sublist l₂) : ∀ (y7 b7 l1 C9 : Nat),
    (y7.testBit i = true → l1.testBit i = true) → (b7.testBit i = true → C9.testBit i = true) →
    ((acc l₁ y7 b7).1.testBit i = true → (acc l₂ l1 C9).1.testBit i = true) ∧
    ((acc l₁ y7 b7).2.testBit i = true → (acc l₂ l1 C9).2.testBit i = true) := by
  induction hs with
  | slnil => intro y7 b7 l1 C9 h1 h2; exact ⟨h1, h2⟩
  | cons a _ Z0 =>
    intro y7 b7 l1 C9 h1 h2
    simp only [acc]
    apply Z0
    · intro h; rw [Q7, h1 h]; rfl
    · intro h; rw [Q7, h2 h]; rfl
  | cons_cons a _ Z0 =>
    intro y7 b7 l1 C9 h1 h2
    simp only [acc]
    apply Z0
    · intro h
      rw [Q7] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [Q7, x4] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem D91 (g : A1) : ∀ (l : List A1) (y7 b7 : Nat), acc (l ++ [g]) y7 b7 =
    (Nat.lor (acc l y7 b7).1 g.2.2.2.2, Nat.lor (acc l y7 b7).2 (Nat.land (acc l y7 b7).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, y7, b7 => by
    rw [List.cons_append]
    simp only [acc]
    exact D91 g l _ _
theorem H24 (k : Bool) (w : Nat) (L : List A1) : (D0 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem k76 {k : Bool} {w : Nat} {L : List A1} {e : A1} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ D0 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem a19 {S : List Nat} {x : Nat} (h : Y6 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold Y6 at h
 rw [h1] at h
 simp at h
def j7 (TD : A1) (L : List A1) (n y7 b7 b' x : Nat) (a d g : A1) (I0 x9 : Bool) : Bool :=
  (fun C : List A1 => C.all (fun e => (I0 || !(Nat.beq e.1 a.1)) && (x9 || !(Nat.beq e.1 d.1))) &&
    f1 TD C (Nat.lor b7 (Nat.land y7 g.2.2.2.2)) (n + 1 - (J0 (!I0) + J0 (!x9))) b' (Nat.beq (x % 2) 1))
  (Q4 (g :: L) (x / 2))
theorem L68 {T : Nat} {TD : A1} {L : List A1} {a d g : A1} {I0 x9 : Bool} {b' t x : Nat}
  (B4 : TD.1 = T) (W8 : Good TD) (r3 : (L.map Prod.fst).Nodup) (p7 : g.1 ∉ L.map Prod.fst)
  (R8 : ∀ e ∈ J9 L a d g I0 x9, Good e) (M34 : ((J9 L a d g I0 x9).map Prod.fst).Nodup)
  (h : j7 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g I0 x9 = true) :
  ¬ h9 J4 t8 T ((J9 L a d g I0 x9).map Prod.fst).toFinset b' t := by
 unfold j7 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine k74 t8 t B4 W8 R8 M34 (C := Q4 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have Z8 := (D7 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 Z8 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (k76 (k76 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨p7, r3⟩).sublist ((D7 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (J9 L a d g I0 x9).Sublist (L ++ [g]) :=
   ((H24 x9 d.1 _).trans (H24 I0 a.1 L)).append_right [g]
  have h2 := (s97 i hs 0 0 0 0 id id).2 hi
  rw [D91] at h2
  exact h2
 ·have h1 := O2 I0 a.1 L r3
  have h2 := O2 x9 d.1 (D0 I0 a.1 L) (P77 I0 a.1 L r3)
  show L.length + 1 - (J0 (!I0) + J0 (!x9)) ≤ (D0 x9 d.1 (D0 I0 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def i9 (TD : A1) (F7 : List (List (List O6))) (f5 : Nat) (L : List A1) (n y7 b7 : Nat) (a d g : A1) (G : Nat)
    (I0 x9 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (Y6 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (j7 TD L n y7 b7 b' (H / 8 % 2 ^ (n + 2)) a d g I0 x9) (some (H / 2 ^ (n + 5))) none)
      (cond (u4 TD F7 f5 m (J9 L a d g I0 x9) b' t H) (some (L84 f5 m H)) none)))
theorem B9 {TD : A1} {F7 : List (List (List O6))} {f5 : Nat} {L : List A1} {n y7 b7 : Nat} {a d g : A1}
    {G : Nat} {I0 x9 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : i9 TD F7 f5 L n y7 b7 a d g G I0 x9 m b' t f H = some r) (hb : Y6 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, Y5 TD F7 (J9 L a d g I0 x9) b' t c x = true) ∨
      ∃ x, j7 TD L n y7 b7 b' x a d g I0 x9 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : u4 TD F7 f5 m (J9 L a d g I0 x9) b' t H
      · unfold i9 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : j7 TD L n y7 b7 b' (H / 8 % 2 ^ (n + 2)) a d g I0 x9
      · unfold i9 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def u0 (TD : A1) (F7 : List (List (List O6))) (f5 : Nat) (L : List A1) (n y7 b7 b' t J8 sd : Nat) (a d : A1)
    (c : Bool) (H : Nat) : Option Nat :=
  j2 (i9 TD F7 f5 L n y7 b7 a d (r8 c a d) (G5 c a.1 d.1) false false (n - 1) b' t
      (R4 n b' J8 sd (r8 c a d) false false) H) fun H1 =>
  j2 (i9 TD F7 f5 L n y7 b7 a d (r8 c a d) (G5 c a.1 d.1) true false n b' t
      (R4 n b' J8 sd (r8 c a d) true false) H1) fun H2 =>
  j2 (i9 TD F7 f5 L n y7 b7 a d (r8 c a d) (G5 c a.1 d.1) false true n b' t
      (R4 n b' J8 sd (r8 c a d) false true) H2) fun t50 =>
  i9 TD F7 f5 L n y7 b7 a d (r8 c a d) (G5 c a.1 d.1) true true (n + 1) b' t
      (R4 n b' J8 sd (r8 c a d) true true) t50
def X5 (T : Nat) (TD : A1) (F7 : List (List (List O6))) (k : List A1 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, Y5 TD F7 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ h9 J4 t8 T (k.1.map Prod.fst).toFinset b t)
theorem I1 {T : Nat} {TD : A1} {F7 : List (List (List O6))} {L : List A1} {a d g : A1} {I0 x9 : Bool}
    {b' t : Nat} {f : Bool} (B4 : TD.1 = T) (W8 : Good TD) (r3 : (L.map Prod.fst).Nodup)
    (p7 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, Y5 TD F7 (J9 L a d g I0 x9) b' t c x = true) ∨
      ∃ x, j7 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g I0 x9 = true) :
    X5 T TD F7 (J9 L a d g I0 x9, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg s7 => L68 B4 W8 r3 p7 hg s7 e))
theorem T10 {T : Nat} {TD : A1} {F7 : List (List (List O6))} {f5 : Nat} {L : List A1} {b' t J8 sd : Nat}
  {a d : A1} {c : Bool} {H r : Nat} (B4 : TD.1 = T) (W8 : Good TD) (r3 : (L.map Prod.fst).Nodup)
  (h : u0 TD F7 f5 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t J8 sd a d c H = some r) :
  ∀ k ∈ O4 L L.length b' J8 sd a d c, X5 T TD F7 k b' t := by
 intro k hk
 unfold O4 at hk
 cases hb : Y6 (L.map Prod.fst) (G5 c a.1 d.1)
 ·rw [hb] at hk
  have p7 : (r8 c a d).1 ∉ L.map Prod.fst := by rw [F8]; exact a19 hb
  unfold u0 at h
  obtain ⟨H1, h1, h⟩ := G8 h
  obtain ⟨H2, h2, h⟩ := G8 h
  obtain ⟨t50, p3, I6⟩ := G8 h
  have e1 := I1 B4 W8 r3 p7 (B9 h1 hb)
  have e2 := I1 B4 W8 r3 p7 (B9 h2 hb)
  have p8 := I1 B4 W8 r3 p7 (B9 p3 hb)
  have o9 := I1 B4 W8 r3 p7 (B9 I6 hb)
  obtain ⟨x9, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨I0, -, rfl⟩ := List.mem_map.1 hk
  cases x9 <;> cases I0
  ·exact e1
  ·exact e2
  ·exact p8
  ·exact o9
 ·rw [hb] at hk
  simp at hk
def k9 (TD : A1) (F7 : List (List (List O6))) (f5 : Nat) (L : List A1) (n y7 b7 b' t K9 : Nat) :
    List (A1 × A1) → Nat → Option Nat
  | [], H => some H
  | p :: n5, H =>
    j2 (u0 TD F7 f5 L n y7 b7 b' t (m2 K9 b7 p.1) (m2 K9 b7 p.2) p.1 p.2 false H) fun H1 =>
    j2 (u0 TD F7 f5 L n y7 b7 b' t (m2 K9 b7 p.1) (m2 K9 b7 p.2) p.1 p.2 true H1) fun H2 =>
    k9 TD F7 f5 L n y7 b7 b' t K9 n5 H2
theorem m58 {T : Nat} {TD : A1} {F7 : List (List (List O6))} {f5 : Nat} {L : List A1} {b' t K9 : Nat}
    (B4 : TD.1 = T) (W8 : Good TD) (r3 : (L.map Prod.fst).Nodup) :
    ∀ (n5 : List (A1 × A1)) (H r : Nat),
    k9 TD F7 f5 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t K9 n5 H = some r →
    ∀ p ∈ n5, ∀ k ∈ d1 L L.length b' (m2 K9 (acc L 0 0).2 p.1) (m2 K9 (acc L 0 0).2 p.2) p.1 p.2,
      X5 T TD F7 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: n5, H, r, h, p, hp, k, hk => by
    unfold k9 at h
    obtain ⟨H1, h1, h⟩ := G8 h
    obtain ⟨H2, h2, p3⟩ := G8 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold d1 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact T10 B4 W8 r3 h1 k hk
      · exact T10 B4 W8 r3 h2 k hk
    · exact m58 B4 W8 r3 n5 H2 r p3 p hp k hk
def R6 (TD : A1) (F7 : List (List (List O6))) (f5 : Nat) (L : List A1) (n b t K9 y7 b7 s8 V7 H : Nat) :
    Option Nat :=
  j2 (match t with
      | 0 => some H
      | t' + 1 => U4 TD F7 f5 L n b t' s8 V7 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => k9 TD F7 f5 L n y7 b7 b' t K9 (n0 L) H1
theorem S81 {T : Nat} {TD : A1} {F7 : List (List (List O6))} {f5 : Nat} {L : List A1} {b t K9 s8 V7 H r : Nat}
    (B4 : TD.1 = T) (W8 : Good TD) (r3 : (L.map Prod.fst).Nodup)
    (h : R6 TD F7 f5 L L.length b t K9 (acc L 0 0).1 (acc L 0 0).2 s8 V7 H = some r) :
    ∀ k ∈ w1 L L.length b t K9 (acc L 0 0).2 s8 V7, X5 T TD F7 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold R6 at h
  obtain ⟨H1, h1, h2⟩ := G8 h
  unfold w1 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold W4 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases i11 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold H4 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact m58 B4 W8 r3 (n0 L) H1 r h2 p hp c hc
def M4 (T : Nat) (F7 : List (List (List O6))) (f5 : Nat) (e : O6 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w B3) && e.1.1.any (fun w => w != T) && v5 e.1.1 &&
    (fun L : List A1 => (R6 (mkD T) F7 f5 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map e32)
theorem M61 (T : Nat) (B4 : T < 2 ^ 64) (X : List (List (List (O6 × Nat)))) (f5 : Nat)
    (L3 : (e9 X).all (M4 T (b1 X) f5) = true) :
    ∀ e ∈ (e9 X).map Prod.fst, ¬ o4 T e.1 e.2.1 e.2.2 := by
  have W8 : Good (mkD T) := p4 B4
  suffices H : ∀ n, ∀ e ∈ (e9 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ o4 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n Z0 =>
    intro e he Y3 K1
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, v9, rfl⟩ := List.mem_map.1 he
    have s7 := List.all_eq_true.1 L3 _ v9
    simp only [M4, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at s7
    obtain ⟨⟨⟨hb, ⟨w, hw, a83⟩⟩, r3⟩, hk⟩ := s7
    have i6 : ((S.map mkD).map Prod.fst).Nodup := by rw [j8]; exact R21 S r3
    have U2 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [T7] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [I75 S U2] at hk
    obtain ⟨T56, hk⟩ := X10 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact p4 (U2 w hw)
    have U28 : ∀ c b' t', (c, b', t') ∈ A6 S b t → b' + t' < b + t → o4 T c b' t' → False := by
      intro c b' t' hc z47 Z4
      have F4 : (c, b', t') ∈ (T6 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [e23, j8]; exact hc
      obtain ⟨⟨w2, U5, t''⟩, f6, L6⟩ := List.mem_map.1 F4
      simp only [Prod.mk.injEq] at L6
      obtain ⟨rfl, rfl, rfl⟩ := L6
      have R8 := o73 hL f6
      have D5 := n19 i6 f6
      rw [← t65 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at f6
      obtain ⟨⟨L2, o87, t2, f⟩, k79, M79⟩ := List.mem_map.1 f6
      simp only [Prod.mk.injEq] at M79
      obtain ⟨rfl, rfl, rfl⟩ := M79
      rcases S81 rfl W8 i6 hk _ k79 with hf | ⟨X48, x0, d0⟩ | hfast
      · rcases S75 (TD := mkD T) i6 k79 hf with hc | hc | hc
        · exact a7 t8 _ _ D5 hc Z4
        · exact M6 t8 _ _ rfl W8 R8 hc Z4
        · exact x2 t8 _ _ rfl W8 R8 hc Z4
      · refine S34 (T := T) rfl W8 R8 D5 (fun e2 y26 Y93 => Z0 e2 (A62 y26) ?_) d0 Z4
        rw [Y93]
        simp only at Y3 ⊢
        omega
      · exact hfast R8 D5 Z4
    rcases E54 J4 t8 T K1 with h1 | ⟨t', S', rfl, U6, S2⟩ | ⟨b', S', rfl, U6, S2⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact a83 this
    · obtain ⟨c, hc, I9⟩ := s55 U2 U6
      refine U28 c b t' ?_ (by omega) (by show h9 J4 t8 T c.toFinset b t'; rw [I9]; exact S2)
      unfold A6
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, I9⟩ := Y59 U2 U6
      refine U28 c b' t ?_ (by omega) (by show h9 J4 t8 T c.toFinset b' t; rw [I9]; exact S2)
      unfold A6
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem N35 (T B : Nat) (B4 : T < 2 ^ 64) (r7 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (M0 : T ∉ k7)
    (X : List (List (List (O6 × Nat)))) (F7 : List (List (List O6))) (H6 : F7 = b1 X) (f5 : Nat)
    (L3 : X.all (fun b7 => b7.all (fun y7 => y7.all (M4 T F7 f5))) = true) (x6 : Nat)
    (d6 : u6 (mkD T) ((e9 X).map Prod.fst) (m8 B) x6 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst H6
  have g2 := I38 _ X L3
  intro s hs
  by_contra Y3
  obtain ⟨K6, o, hg, S40, k3, z47⟩ := C93 T s B4 hs
  obtain ⟨L, Z7, f18, H8, S3⟩ := L69 T r7.1 K6 o hg k3
  obtain ⟨w2, s7, hle, hlast⟩ := normalize T r7 L Z7 H8 S3
  rcases hlast with ⟨_, q93⟩ | hlast
  · exact M0 q93
  have K1 := o1 T w2 k7 s7 X3 (Or.inr hlast)
  have hsum := O5 w2
  have L5 := i12 J4 t8 T K1 (B - K5 w2) (by omega)
  have v9 : ((k7.filter (k8 T w2)), B - K5 w2, K5 w2) ∈ M8 B :=
    List.mem_flatMap.2 ⟨_, Y1 _ k7, List.mem_map.2 ⟨K5 w2, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← k98] at v9
  obtain ⟨⟨R, b', t'⟩, hk, L6⟩ := List.mem_map.1 v9
  simp only [Prod.mk.injEq] at L6
  obtain ⟨e1, rfl, rfl⟩ := L6
  obtain ⟨H, d0⟩ := m7 _ _ _ _ d6 _ hk
  have i8 := J54 (T := T) rfl (p4 B4) (N27 hk) (P99 hk)
    (fun e he _ => M61 T B4 X f5 g2 e he) d0
  rw [e1] at i8
  exact i8 L5
end K3
namespace i44
open D4 j5 I4 v7 z9 K3
open PEqualNP.CircuitLowerBounds in
theorem R12 (g : W9) : (i1 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem u97 (g : W9) : n7 (i1 g) = n7 g := by
 unfold n7
 rw [R12]
theorem B1 (T : Nat) : ∀ (L : List W9) (C : List Nat), K5 (A5 T C L) ≤ K5 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [L9]
      have h1 := B1 T L C
      have h2 := B1 T L (C ++ [q7 g])
      split
      · show _ ≤ cond (n7 g) 1 0 + K5 L
        cases n7 g <;> simp only [cond] <;> omega
      · split
        · show cond (n7 (i1 g)) 1 0 + K5 _ ≤ cond (n7 g) 1 0 + K5 L
          rw [u97]
          omega
        · show _ ≤ cond (n7 g) 1 0 + K5 L
          cases n7 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem a26 : ∀ (K6 : List Gate) (w : List Nat) (o : Nat),
    K5 (U3 w K6) = PEqualNP.NotBracket.notCount ⟨K6, o⟩
  | [], _, _ => rfl
  | g :: K6, w, o => by
      have Z0 := a26 K6 (C8 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at Z0 ⊢
      show cond (n7 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + K5 (U3 (C8 w g) K6) = _
      rw [Z0]
      obtain ⟨op, Q1⟩ := g
      cases op <;> simp [n7] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem Q33 (T : Nat) (B4 : T < 2 ^ 64) (C : Circuit) (Z3 : PEqualNP.MetaComplexity.FanInTwo C)
    (l7 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, w5 g.op ∧ g.inputs.length ≤ 2) ∧ (F0 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ F0 C.gates, v < 2 ^ 64 := by
  have u9 : ∀ g ∈ C.gates, w5 g.op := by
    intro g hg
    have := (Z3 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have Y3 := (o0 0 (by decide) C.gates k7 _ u9 rfl X3).2
  refine ⟨fun g hg => ⟨u9 g hg, (Z3 g hg).2⟩, ?_, Y3⟩
  apply u8 _ _ (y6 _ Y3 _) B4
  intro p hp
  have hw := (o0 p hp C.gates k7 (T2 p) u9 (S83 p hp) X3).1
  have he : C.eval (T2 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    l7 (fun i : Fin 6 => p.testBit i)
  rw [j94 p hp] at he
  rw [← he, f3]
  show _ = (C.wires (T2 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem e95 (T B R7 : Nat) (B4 : T < 2 ^ 64) (r7 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (M0 : T ∉ k7)
  (X : List (List (List (O6 × Nat)))) (F7 : List (List (List O6))) (H6 : F7 = b1 X) (f5 : Nat)
  (L3 : X.all (fun b7 => b7.all (fun y7 => y7.all (M4 T F7 f5))) = true) (x6 : Nat)
  (d6 : u6 (mkD T) ((e9 X).map Prod.fst) ((m8 B).filter (fun k => Nat.ble k.2.2 R7)) x6 = true)
  (C : Circuit) (Z3 : PEqualNP.MetaComplexity.FanInTwo C) (w3 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ R7)
  (l7 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst H6
 have g2 := I38 _ X L3
 obtain ⟨hg, k3, _⟩ := Q33 T B4 C Z3 l7
 obtain ⟨h1, h2, p3, I6⟩ := X4 C.gates k7
 have H8 : ∀ g ∈ U3 k7 C.gates, w5 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨r6, d9, e1, e2⟩ := I6 g hg'
  rw [e1, e2]; exact hg r6 d9
 have S3 : T ∈ k7 ++ k5 (U3 k7 C.gates) := by
  rw [h2]
  rw [F0, List.getD_eq_getElem?_getD] at k3
  cases h : (C.gates.foldl C8 k7)[C.output]? with
  | none => rw [h] at k3; exact absurd k3.symm r7.1
  | some v => rw [h] at k3; subst k3; exact List.mem_of_getElem? h
 have R0 : ∀ x ∈ k7, R1 k7 x := fun x hx => Or.inl hx
 have s7 := q9 T (U3 k7 C.gates) k7 k7 k7 h1 R0 H8 X3 (fun x hx => hx) (fun x hx _ => hx)
 have hle := X9 T (U3 k7 C.gates) k7
 have k1 := B1 T (U3 k7 C.gates) k7
 rw [a26 C.gates k7 C.output] at k1
 have hlast : (k5 (A5 T k7 (U3 k7 C.gates))).getLast? = some T := by
  by_cases he : A5 T k7 (U3 k7 C.gates) = []
  ·exact absurd (g4 T r7.1 r7.2 _ k7 k7 h1 R0 S3 he) M0
  ·exact l4 T _ k7 he
 have D56 : C.size = C.gates.length := rfl
 have O53 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ R7 := hnot
 generalize A5 T k7 (U3 k7 C.gates) = w2 at s7 hle k1 hlast
 have K1 := o1 T w2 k7 s7 X3 (Or.inr hlast)
 have hsum := O5 w2
 have L5 := i12 J4 t8 T K1 (B - K5 w2) (by omega)
 have v9 : ((k7.filter (k8 T w2)), B - K5 w2, K5 w2) ∈ M8 B :=
  List.mem_flatMap.2 ⟨_, Y1 _ k7, List.mem_map.2 ⟨K5 w2, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← k98] at v9
 obtain ⟨⟨R, b', t'⟩, hk, L6⟩ := List.mem_map.1 v9
 simp only [Prod.mk.injEq] at L6
 obtain ⟨e1, rfl, rfl⟩ := L6
 have R55 : (R, B - K5 w2, K5 w2) ∈ (m8 B).filter (fun k => Nat.ble k.2.2 R7) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (K5 w2) R7 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, d0⟩ := m7 _ _ _ _ d6 _ R55
 have i8 := J54 (T := T) rfl (p4 B4) (N27 hk) (P99 hk)
  (fun e he _ => M61 T B4 X f5 g2 e he) d0
 rw [e1] at i8
 exact i8 L5
end i44
namespace U
open D4 j5 I4 v7 z9 K3 i44
def T : Nat := 62206910737226523
def B : Nat := 12
def R7 : Nat := 2
def f5 : Nat := 11
def W : List (List (List Nat)) := [[[0x11001355555f5f, 0x11001f55555f5f, 0x33003f33333f3f, 0x55005f55555f5f, 0x1111111f1111111f, 0x1111131355555f5f, 0x1133153f1133153f, 0x3333333333333f3f], [0x3333333f3333333f, 0x3333333f33333f3f, 0x3333373733333f3f, 0x3333373f3333373f, 0x8888808088888080, 0x8888888800000000, 0x8888888888888888, 0xa8a8a8a8a8a8a8a8], [0xaa00aa00aa00aa00, 0xaa88aa8888888888, 0xaa88aa88aa88aa88, 0xaaaa8888aaaa8888, 0xaaaaa0a0aaaaa0a0, 0xaaaaa8a8aaaaa0a0, 0xaaaaa8a8aaaaa8a8, 0xaaaaaaa0aaaaa0a0], [0xaaaaaaa0aaaaaaa0, 0xaaaaaaaa00000000, 0xaaaaaaaaaaaaa0a0, 0xaaaaaaaaaaaaaaaa, 0xc8c8c8c8c8c8c8c8, 0xcc88cc8888888888, 0xcccc8888cccc8888, 0xccccc0c000000000], [0xccccc0c088888080, 0xccccc0c0cc00c000, 0xccccc0c0ccccc0c0, 0xccccc8c0ccccc8c0, 0xccccc8c800000000, 0xccccc8c888888888, 0xccccc8c8ccccc0c0, 0xccccc8c8ccccc8c8], [0xccccccc000000000, 0xccccccc0cc00cc00, 0xccccccc0ccccc0c0, 0xccccccc0ccccccc0, 0xccccccc8ccccc8c8, 0xcccccccc00000000, 0xcccccccc88888888, 0xccccccccc0c0c0c0], [0xcccccccccc00cc00, 0xcccccccccccc0000, 0xccccccccccccc0c0, 0xcccccccccccccccc, 0xe0e0e0e0e0e0e0e0, 0xeecce0c0eecce0c0, 0xeecceac0eecceac0, 0xeecceecceecceecc], [0xeeee0000eeee0000, 0xeeeee0e000000000, 0xeeeee0e0aaaaa0a0, 0xeeeee0e0eeeee0e0, 0xeeeeeaea00000000, 0xeeeeeaeaaaaaaaaa, 0xeeeeeaeaeeeeeaea, 0xeeeeececaaaaa0a0]],
 [[0xeeeeececeeeeecec, 0xeeeeeee0eeeeeee0, 0xeeeeeeeaeeeeeeea, 0xeeeeeeee00000000, 0xeeeeeeeeaaaaaaaa, 0xeeeeeeeeeeeeeeee, 0xf0f0f0f0f0f0f0f0, 0xf8f8f8f8f8f8f8f8], [0xfafafafafafafafa, 0xfcfcfcfc00000000, 0xfcfcfcfcf0f0f0f0, 0xfcfcfcfcfcfcfcfc, 0xfefef0f000000000, 0xfefef0f0fefef0f0, 0xfefefafafefefafa, 0xff00ff0000000000], [0xff00ff00aa00a000, 0xff00ff00aa00aa00, 0xff00ff00cc00c000, 0xff00ff00cc00cc00, 0xff00ff00f000f000, 0xff00ff00ff000000, 0xff00ff00ff00f000, 0xff00ff00ff00ff00], [0xff88ff8888888888, 0xffaaf0a0aaaaa0a0, 0xffaaffa0aaaaa0a0, 0xffaaffaaaaaaaaaa, 0xffccf0c000000000, 0xffccf0c0ccccc0c0, 0xffccf0c0ff00f000, 0xffccf0c0ffccf0c0], [0xffccfac8ccccc8c8, 0xffccfac8ffccfac8, 0xffccffc000000000, 0xffccffc0ccccc0c0, 0xffccffc0ff00ff00, 0xffccffc0ffccffc0, 0xffccffc8ccccc8c8, 0xffccffcc00000000], [0xffccffcccccccccc, 0xffccffccff00ff00, 0xffccffccffccffcc, 0xffeefaeaaaaaaaaa, 0xffeeffe0aaaaa0a0, 0xffeeffeaaaaaaaaa, 0xffeeffecaaaaa0a0, 0xffeeffeeeeeeeeee], [0xfff0fff0f0f0f0f0, 0xffff0000ffff0000, 0xffff8888ffff8888, 0xffffaaaaffffaaaa, 0xffffcccc00000000, 0xffffccccffff0000, 0xffffccccffffcccc, 0xffffe0e000000000], [0xffffe0e0ffffe0e0, 0xffffeaeaffffeaea, 0xfffff0f000000000, 0xfffff0f0aaaaa0a0, 0xfffff0f0ccccc0c0, 0xfffff0f0ff00f000, 0xfffff0f0fffff0f0, 0xfffff8f800000000]],
 [[0xfffff8f8fffff8f8, 0xfffffaf0fffffaf0, 0xfffffafa00000000, 0xfffffafaaaaaaaaa, 0xfffffafafffff0f0, 0xfffffafafffffafa, 0xfffffcfc00000000, 0xfffffcfccccccccc], [0xfffffcfcfffff0f0, 0xfffffcfcfffffcfc, 0xffffff00ffff0000, 0xfffffff000000000, 0xfffffff0ff00ff00, 0xfffffff0fffff0f0, 0xfffffff0fffffff0, 0xfffffffaaaaaaaaa], [0xfffffffafffffafa, 0xfffffffccccccccc, 0xfffffffcfffff0f0, 0xffffffff00000000, 0xffffffffaaaaa0a0, 0xffffffffaaaaaaaa, 0xffffffffccccc0c0, 0xffffffffcccccccc], [0xfffffffff0f0f0f0, 0xffffffffff00ff00, 0xffffffffffff0000, 0xfffffffffffff0f0]]]
def E3 : Nat := 8
def Y50 := Z9 W E3 8 0x33ca3833ca3833ca3833833833806c0cf09e0cf30e0ce0ce0ce0ce0cf28e0cf28e0cf28f28e0170338338338a38c3833cc3c23cc3833c23cc3c438338338338a38a3833ca38a3ca38338a3ca3c238338338338c3cc3c23b6db6db6db726e4e2ae8c663650e064b9c19c19c19c19c19c19c19c19c19c0260671870671871878870671471478471876db6db6db6e4dc9c53d18cc6c9dc05cf38670cf31c33cc70cf31c33cc70ce19c0260ce19c33c4f0cfa1c63a870cf21c33e8788fa1e4386718e31c338c798e19e638c798f11c33a87d0f11db6db6db6e4df9c95ccc6c9d808e338670ce19c338670ce19d4386750f81c6386718f11d43b6db6db6dc9bf3927998d933008be7067067067005819c19c19e91c19e91c19e91c19e91c19e13c19f81c19e91c19c19e91e91c00e067067067247607067067887067067e07847e07067847e07247247067067847067067a47247a47067247a47887e078476db6db6db6e4dc55d1d18cc6ca1c0c973833833833833833833833833833800c0cec0f80e0cec0ec0f08e0ce48e48ec0edb6db6db6dc9b8a7a3a3198d93b80b9e70ce19c33800c19c33867a8e19ea3867a8e19ea386789e19f8394760e19e83d070ce19f83c47e0e51ca386728f51e238670cf51ca3d4760fc1e23b6db6db6dc9bf2ba3998d93b011c670ce19c338670ce19c33b07c0e19d8394788e19ca3b076db6db6db937e4f47331b2660117
def n64 := Z9 W E3 8 0x768c4c6db6e4d5ccc7c503895801976db4f331f140e2450042cc0381c0e45000e36db6e4e01f95cccb46c99c025b898036db700fc9e665a364ac00c307c41e20e02b181cc0e0c0e6071107883c41e20f107883981cc0e3a441cc0e60733220f107883c41e20f107883c41e20e3a441e20eb236db6db6db6dc9b8aba3198d8c87144011740f607607120ec0ec0e241e41e41e41d81d81ce920ec0ec0ecc9079079079079079079073a483c83b91b6db6db6db937e57331b190e27701b7c70c70c70c714f0c70c70c70c70c7d1384011831c31c31c51c31c51c31c31c31d11c31cc1c31e21c31c31c31e21c31cc1ec1e21c31ec1ec1fa818f60e18e29e18f60e18fc0fc0fb40c7b076db6db6db6e4dc55d18cc6c34a1c0b1b1c638c718e93c638c748e31e43d0718e31d838c790f21c638c760fc1e438c75a713d063f0718e93c63f076db6db6db937e57331b0d27601b6
def k18 := Z9 W E3 8 0x41e20f02da4250402b8c0e6070607303883c41ec07603981cc0e0c0e6071d0c0e607303998607303981c41e607603981cc0e6071b0c0e607591b6db6db6db6e4dc55d18ccb46c38a2009168789224029a21ca1c83ca1ca1ca1c303943943943943c43c43b03b03b6db6db6db6e29e8c665a361c4ee02a303d03c0a6607607092013c81e81e047303b0386076073a303b03b03b3181c06e60740f60760760736303b03b91b6db6db6db937e57332d1b0e27701d592487025a07810d21e43c87181c066c0f21e43e07c0edb6db6db6fc9e665a361c4cc021f2c03f01a29038db6db937e57331f1b0e267008dec1b6db7e4f331f1b0e256005886003f13228228db6db937e57332d140e2670090ec98131b6db7e4f332d140e2560068
def k25 := Z9 W E3 8 0x7b01dd09e13c2788f11db6db6db6e4e015ccc503899802b7980e36db726feae66281c4ac00c3ccdb6dc9c027998a0712b002b6db6fe9e66281c48a00859e638670e86798e19c33867035833c4f0cf13c3386718e03706789f21c0ce0cf21d6921c338c718e19e638c798f31f70338c798f31c4470cf21d3911db6db6db6e4e01f95ccc6c9d8090f38670ce3a19c338670ce19c0660ce0630d21819c638c79c18e31c4470e36db6db6dc9c03f27998d93300a5e3507a0e1ca0f41e83e07a0f41c507a0e283d075ca0edb6db6db726fcae664e364cc021dc0071b6db937e4f33271b2560061
def R33 := Z9 W E3 8 0x26c00e36db726fca066281c4ac00cbb6dbd28198a0712280217012684f09e43c2790f21db6db6db6e4df95d00503899802d78db6dc9bf27a00a0712b0029c43822d10e087443c43c43c83c83c43c43c43b1621e21c0fe907907120f10f10f10e9c8878876db6db6db6e4e01f95ccc6c389dc0676901062a01ec0381c0e36db6e4dfdf95ccc6c3899c02920cc403b8071b6db72700fc9e66361c4ce010bcc1b6db7f7e4f331b0e2560059
def b14 := Z9 W E3 8 0x2cc38db6dc9c5ab998a0712b002fd9a2789e4791db6db6db8b5733140e2550083b336db7271c9e66281c4ac00afb6dc5a7998a07122802155807e81f81f03aae07c0ee981f038c0f81f31b6db6db6e4d5ccc88503899803d7b0e4604c6db6e4d3ccc88503895801c31014604f8001c6db6dca49bf2b998a071338047cd9b6db947a5733140e2560057
def N64 := Z9 W E3 8 0x1b6dbd34278a0712280216b804c6c1a66dc9bf2d27998712b003860cf36de9693ccc3891401373c00937e4f330e03156004ef49e661c0628a00678e0981b6db937e584f33142560065db6de9613ccc50914010afd2405d816ea0f41e43c876db6db6db938e5733140e26600ba
def d78 := Z9 W E3 8 0xfb0126fcae661c062ac0097e95ccc380c51400cfcc0ef03ac0e7010c0ab038c0db13012601c03b8032c34624e36db6db6dc9bf27998a071330093f1b6db937a4f33140e2560053e36db6fcf49e66281c4ac00a7661c01d81be06b8707018e346db6db6de93ccc503895402cecc02636db7271a9e66281c4ac00cbbe0151b6db937e684f140e2560065
def I52 := Z9 W E3 8 0x3cc10b03ac11b07007e0519881c0e2517068db6db6db726f4ae66281c4cc01db181b6db938c5733140e2560059898001c6db6dccc9bf2b998a07133803aedb6e4df55ccc503895801361600b72914810700a44636db6e4df95d3ccc503899c02b2302066db6de95d3ccc50389580192060131b07f9b726fcb4ae661c4ac00e383ecdb7a5a57330e245004d
def N71 := Z9 W E3 8 0x4ec12f062190681c6db6dc9bf27998d8a07133804c6db6de93ccc6c5038958013666097a13c2784f11e23b6db6db6dc9c2ab998a071330057cac071b6db93825733140e2560063959b6db93854f33140e2560058db6e093ccc5038914010a43848c11f045c10f03dd21c18690f41c08e90f41c15ea0f03c14e90f21e43d0762825c243d0790f21d6807f090f21e43c875a3177243b6db6db6dc9bf2b998a0713b0109f7918007038db6db937e7a5733140e2670083
def u21 := Z9 W E3 8 0x56d40f40e0c4027a03e03e81e81c15ea07a07140f40eb4a07a07a07a07a0772503d03d03d03d03819d40f40e9c6db6db6db6e4df95ccc886c389dc07565815603432018c1c6db6dc9bf2799910d87133804dc43854c14f443c43c43c83c43c4384dd20f20e241e21e21e21e21e21db6db6db6db93857e57331b0e277014fa586813300e07038db6db93827e57331b0e2670098a5825e0db6db93857e4f331b0e267007495836db704fc9e66361c4ac00b74304fd20f40f40f20f20f20e137483c83d03d03831241e41e41e81e81d8b20f40f20f20f20ee49079079079079075a483c83a71b6db6db6db937e57331b140e27702099d928031118db6db937a57331b140e2670084
def r41 := Z9 W E3 8 0x6db6f4b29e661c48a00857720f41e1c41f8441f81f03d6607c0f81c196c0f81db303e07c0f81f0386db6db6db937e584f331b266014d980c71606db6df9e9613ccc6c95801ba21c2de8902d68870b3a21e21c443c83c43c43c43b1621e21c186907907101f10f10f10e9c88788772443c43c43c43b6db6db6db7271cfcae66361c4ee03cb48163310a80bf00e070381c6db6dc9c5bf2b998d87133805b4870b1a43e0790f21c176a0f41c60790f21e43c8790edb6db6db716fcae66361c4cc021d6331016e01c0e36db6e4e39f93ccc6c3899c023ecc1b6db8b7e4f331b0e256005a
def i80 := Z9 W E3 8 0x32e0db6dc6c5a7998d8712b002de5c02636db7271a9e662e1c4ac00cdb6dc5a7998b87122802163c83f080e3607c0e303a0f41e2c41f81f03b6db6db6dc9bf34278d8713300786f836db6fcf4d09e361c4ac00b587060d8441f81f038c0e83d078b107e07c0edb6db6db726fcb69e661c4cc01e17f06db6df9e96d3ccc38958016efe0071b6db937e594f330e2560066
def B79 := Z9 W E3 8 0x540798070381c0e36db6e4df9e93ccc6c3899c02575e0b1836e025831e0778276075830e1a0d0070381c0e05dc1c6db6db6db7e7a4f331b0e266012ab1b6db877e7a4f1b0e2560054b1835e01ab039c0381c0e071b6db7271afc9e66361c4ce016fa706db6e35e93ccc6c38958016f4e0071b6db937e4f33170e2560066db6de93ccc5c38914010b3e41f81c336c0f81f03841e83c3883f03e076db6db6db938d4f331b0e26600f2
def N70 := Z9 W E3 8 0x2288a00df838e0dd83b64903ae5118a04f048c143047ca22481a06801c0701c0701c511680e2489c0701c6db6db6db6e4df9e95ccc6c389dc070248023601c0e36db6e4e31f95ccc6c3899c02236e86071b6db7270efcf4ae361c4ce00eb83873c41e41e0c1cc1cc1cc1c22e307307060e60e3c3073077218398383860e41e60edb6db6db6dccc9bf2b998d8713b80c144c0381c6db6dc9bf3eab998d87133803c71c81e81e02cec0749304c2e03a07e03e03e03e03b1701c21ec07c07c07c0762e03e03e03840f40f07103f01f01c9b80f80e5cc07c0762e03e03971b6db6db6db937e574f331b0e277024792042c0381c6db6dbf3d2ba7998d871338042e0e1bf06ec1b3068d81d83b07029b03856d81c326c0ec1d83853c13f03dd81c316c0ec1ce8740c1c78c1c9a08701acc1cd981c2f660e5c6db6db6db937e4f331b0e2760217
def v77 := Z9 W E3 8 0x48748725121d21d21f8841e90e60e90e90e90e60e60e121d21c7890e90ee43074874874874874876db6db6db6e624df95ccc6c389dc06a7ee0f9a21e21e21e21e21e81e21e21e21e21e81e81c443c4388878875a443c43c43ab1b6db6db6db937e574633140e2770182f78290381b6db726f4ae8c66281c4ce00f7ef001c1636db6e4df93d18cc503899c01ef6db6f49e8c66281c4ac009be7077c1d3072c1c305cd83f83815d83c2bec1f83f8380ac157051c12760fc1fc1de8f41c1cf9c1c04604780dee0eecc1ecde0e5d6db6db6db937e57331b0e286020194250243a43a43f1083d21d21cc1d21d21d21c3c6487307307090e90e3c48748772183a43a43a439d121d21d21db6db6db6db9b937e57331b0e27701d89441f21e43b0760e183c8790e243c873c6db6db6db937e57331a0e26600e4
def U44 := Z9 W E3 8 0x21b443c43885d10f10f10f20f10f10f10f10f20f20e221e21c443c43ad221e21e21d38db6db6db6dc9bf38ab998a0713b80c1d2084c1c0db6db937a715733140e267007b84c007038db6db937e714f33140e267007cdb6dbd38a7998a0712b0026c43882cc0f80e207443c43c4387fd10fc0f10f81f10fc0ec0ec0f10f40f40f80f10fc0f10fc0ec0f10f10f10e1fb443c43c43f03c43f03b03f03f038607e07887e0788755221f81e21f03e21f81e21f81f81c00e887e07e073e36db6db6db726fcae8c66361c50e067501914491242503ee00e0380e038db6db726fcf4ae8c66361c4f001a101b04607607c07607607c076076070f9b01d81d81d81d81c303b03838c0f80ec0ec0ec0e003303b038f1b6db6db6db937e4f46331b0e27701bdf7807038db6db7e7a4f46331b0e2670078
def I55 := Z9 W E3 8 0x11b871b6db937a5733140e25600618dc00e36db726fc9e66281c4ac00cfb6dbd27998a07122802144388bd10e22b443e83a83e03889d10f10f10f81f10fa0ea0ea0f10f20f10fa0f10fa0f20f80ea0f10f10f10e21f443e83c43e83c43c43a83e83e838507d07887d078874d221f41e21f41f41c02e887d07d073e443e07c43e83b6db6db6db726fce2ae66361c50e0675144912411189410d80380e0380e36db6dc9bf3d38ab998d8713c006948748725121d21d21f8841e90e60e90e90e90e60e60e121d21c7890e90ee43074874874874874876db6db6db6e6a4df95ccc6c389dc06a623283a83e0980ea0ea0ea0ea0f80e217283a83e03a83a83850750707141d41d41c0265075071e603a83b6db6db6db726fce29e66361c4ee037b09807038db6db7e7a714f331b0e2670079
def f46 := Z9 W E3 8 0x124129824825b06801c071b6db6e4de9c55d18cc6c389e002de4f15047e01c0e36db6e4df9e95ccc6c3899c02425318824700701c0701c0701c6db6db937e714f46331b0e27800c693c1b6db6f4e29e8c66361c4ce00cf1b836db6fcf49e66361c4ac00b910e247443c43c43c43890d10f10f10f10f10f40f40e221e21c443c4388878875636db6db6db726e2ae8c66281c4ee02e91d8002c6db6dc9b8a7a3198a07133803b47e11da43d07a0f41c48790e243c875c6db6db6db937e5733140e26600df
def p29 := Z9 W E3 8 0xc1cc1e41c4f630730760712b844e1038386307c0713ba41cc1cc1c0b6307307907139a41e41d81cc1cc1cc1cc1e41c4de9076076073071d074060e1e18385a60e01b18387920e26b183878c0e00b1838b8db6db6db6dc9b8a7a3198d87143817ae0982068d80e21f20f20f20f20e043c43e41e41e41e41f01f01db6db6db6db938a4f46331b0e277013bc13040d1a81c83e81e81e81e81c107907d03d03e03e03d03d03b6db6db6db726e2e09e66361c4ee02771f10f82608193603c43c43888708f08f887887887887c07c076db6db6db6e4dc5a13d186c389dc04de21f04c10316c0708f887887110e11e11f10f10f10f10f80f80edb6db6db6dc9b8ada7a3198713b809dc7847c43c43c43e098205ed80f80f80e11f10f10f1c8878878878878874e443c43c43c43c4386db6db6db6e4dc5613d18cc6c9dc067621d10e887443a21f44087981d8443a21c3fe443a21c60e8874438c1c60e110e8870f110e88759060e887443a21d10e887443a21cb4443b6db6db6db6dcc49b8aba3198d871440119c21c4be843c21c4ae843c21e10f087843c21e10f08771210f087843c81e10f087843c21e10f087843892d087843c21e10f2079038903c21e10f08755210f08747210f08755210f08717210f087843c21d34843c21c3c6db6db6db6db937e715746331b0e288032b
def T75 := Z9 W E3 8 0x5366db6e4e15f95d14b495801676db857e4f452d2450042a4cdb6dc9bf2ba4228f92b002cedb6fc9e908a3e48a008545ac1c50e14184fe90fb07133b81c4c6119841e0f5ac1f03f81ec1c0beb07b0790f90fe07e07b07017ac1ec1e43e43f81f81ec1d745d05838f960e027583807d60e3e487a5b60e1ef03803d60e6e36db6db6db726e2ae8c66361c52e05c183b0887443a21f44087a21d10e887443a21c4564438c1d10e8871838c1c221d10e1e221d10eb20c1d10e8874439a8887443a21d10e8876db6db6db6db9a93715746331b0e2880231c1c60e10f0878183981e224840e9860e3071838c1c60e3070307183878307183ac83071838c1c60e10f183981c60edb6db6db6db73326e2ae8c66361c51003df0f0878883c41e20f10751620f81302072d807883e01f00ec2c41c21f107883c41e20e92c41e20f107883c41d25883c41e20e021e10f883c41e20f1070b620f1070f220f10749620f1070f300f8076db6db6db6db9371574f46331b0e28802ed
def x73 := Z9 W E3 8 0xa0ea0e2bb0adc2af4882a7488c0ea0ea0ec0ea0edb6db6db6dc9b8aba423229693b8086c3056684e2ab43054684f0c84f09e13d07a0edb6db6db6e29e908c8a5a4cc01e559853e6db6dc9c2b8aba3229693380395366db6e15c53d1914b49580166ab0a7cdb6db937e715748452d2670072a6cdb6dbf38a7a4229692b002cd0ea1c54614fa48c1c52e50ec1db6db6db6e4df95d2114b499803263053689e322789c526a1db6db6db7e4f48452d25500a6
def C81 := Z9 W E3 8 0x60e2db28750e2d750750ec1d83d07167a83d0750ea1d43a87a0eace27628750ea1d83f07e0ef8a1d438a9ca1e838b1ca1f07a8750ec1f83f070db6db6db726fcae908a664ec0455699482c0e0a5c1b6db726fcf4ae908a664ce012169a482cb60750e2c925628760ec1cf143a87151858650ec1d8386db6db6db937e4f4845332660131b0705260db6dbf3d27a4229992b0036d9690f21d7243c875c14fa43c87121e43b6db6db6dc9c2bf2ba299933007270705360db6dc9c2bf27a29992b0036586a0f41e83d0714ba07d07a0edb6db6db726fcae908a444cc018d499b6db937e4f4845222560059
def k15 := Z9 W E3 8 0x5f66db6e4df9cd5d147c95801676db7e734f451f2450042c0f10ea0ea0e2f3443c43c43b03c438bbd10f10f10ea0ea0f40e2e77082df443a83a83c43a83c43c43f0910f10f10f10fc0fc0eec887507e07e07110ea0e2bf443c43c43e07c43c43c43f03f0388875076db6db6db6e4dc55d211914cca1c0bca44175b01c5c69105ae50750791141d81d81cd8a0ea0e141d41c5765076076070db6db6db6dc9b8a7a423229993b80b7dd6907907167a21e21d5910f20e2b7443c4388876db6db6db6e4e15c55d1914cc9dc0436cb0b05660db6db9385714f464533267007e907907171a41e41e41e41e41e41c59e90790790756483c83c83c83a7055e9079079079079079070db6db6db6dc9bf38aba4229993b80d4d96160705560db6db937e714f4845332670087
def L52 := Z9 W E3 8 0x48790e31b48790e2ff48790f03db6db6db6e4df9cd5d14889980326fb36db726fce69e8a444ac00b321d21c62615ba24187860e18718789061c61d21db6db6db6db9373715746452d277010da714e2b3430616181a1829c538a78618790edb6db6db6e6e29e8c8a5a4cc01df85853e6db6dc9bf39aba3229693380395366db6df9cd3d1914b495801669f30760e303491438bfca1d83b6db6db6dc9bf39aba2969330063d368c89e322789c5f6c1db6db6db7e734f452d25500a3
def G50 := Z9 W E3 8 0xc38c38c38c38c3a438ced10e90e90e30e30f20f10e2ef483c83e483370cbc30f20e90e30e30e30e30f30f30ebc187187987987030e90e30f20f920c38c38c5c30e30f30f30e061c61d21e23d21d21e41db6db6db6db9373715746453328702f0887487175a24199864ea1061c61c61c7830e30e061e24187187189861c61c243b6db6db6db726e6e29e8c8a664ee02df20f20e333483c83c83c838b3d20f20f20f20f20eac90790756483c838c3d20f20f20e241e41e41db6db6db6db937e735746453327701a9b2c2c160c2c1b6db726fce69e8c8a664ce010f438caca1d43c87167a43a8760e32748760f21e43a8750ea1e43a7349b8a1d43e87d0ef8a1d83a8750e30748790e31f28750fa1f43890f83d83b6db6db6dc9bf39aba29993b0115520c8c1c0e0bfc1b6db726fcf4e6ae8a664ce0125918596a260750e1c924e28750e78a1d43a87181863650ea1c3076db6db6db937e734f45332660131e0e0bec1b6db7e7a734f4533256006c
def N62 := Z9 W E3 8 0xdb6df9713d146c914010b574506a688f11c4471a7a83c4788f11e83b6db6db6dc9c2bf352ba29330075e966db6e4e15f99d5d1495801669ca71a58c731cc761db6db6db857e675745255009ad2c1b6db93857e6a4f45256005cdb6e15f99d3d14914010a0fa03d01c686303981cc0e6073038e8607107981d80ec072d0c0e20f303981c181d80e6073038303981c41f407603b01cc0e6073038d8db6db6db6db726e2ae8c8a663632510046303d81d81d81e81e81ec8c0e81ec0f40e81ec0ec0e281d81d81c503d03a07d03b03b03b039b1b6db6db6db937e5745331b192770199
def r34 := Z9 W E3 8 0x1471bd94789e2789c6ce89d87c589f0f89e2789f0f51c6a651d8751d4789db6db6db7e6757451b2650141d7c9868db6dbf33ae2ba28d92b0034ee61b1a07c0f90f21e43c8790f21db6db6db6e4df97d5d146c99803475f36db726fcb8ae8a364ac00b3b5913a271b386c68622744f0c44e89e7113a271a7b03e07181db6db6db6e4df9a93d146c99804af5f0e06db6df9e9a93d146c95801935f464644f13c4f138d2d83b6db6db6fcce9e8a364aa015baf9b6db937e5f4f451b2560059
def W67 := Z9 W E3 8 0x29c29c29c29c73689472e0a70a70a70a71c9829c29d09d09e41f05c147160a70a74274270a70a788f0a70a70a788f0a70a788f88f8e853853c47c4780a7427c0f88708f88788f0a70a788788f88f110e14f10f81e84edb6db6db6dc9b8b52ba3228d943818dd38538538538538e3c14e14e84e84f0641838305385380a70a70a70a70a742708f08f08f08f40f6db6db6db6e4dc59d5d19146c9dc06969c538a714e29c538e3c91e8b851bf853c2784f09c538a714ea3c53a8f14e29c53a8f14f09f07a4751e29d43a4748e29d23e0f84edb6db6db6e2ceae8c8a364ec04034e14e38f053c19060dbc84e14e14e14e14e14f1c0a70a7427887887887110f80edb6db6db6dc9b8b527a3228d93b80b953c321836742714e29c538a714f09d43a87c0edb6db6db6e2ce9e8c8a364cc01ed078e1c89d138e0d851bf913c871bb913a271b7a07a2744f83d13a2790f8544e89f07e0fad44e89f07e0f121d07c871ada43a2790f83f07890e89db6db6db6e4df9a95d146c9d808ce483730dac4c0e04a06db6dc9bf3d352ba28d933804fc1e641b9913a2744e36722744e89d13844f0c44e89d13a0f41e35720f6db6db6db937e6757451b2660143
def p21 := Z9 W E3 8 0x7766db6e4de15d147c6c95801676db784f451f1b2450042eccdb6dc9bcbc2ba29692b002cedb6f2f09e8a5a48a00854e14f250a70a71064183ab053853853853a13847847a07b6db6db6db726e2d2ae8c8a364ee025113a27c51d3913a27089e1889d138e8c83db6db6db6e4df9a55d146c998039f6db726fcbcae8a364ac009b181b6db93857e6957452560059
def p15 := Z9 W E3 8 0x3db36db726ae9a8a3e364ac00b3b6da7a6a28f8d92280217a66db6e4d5d393514b495801676db4f4e4d452d2450042a70a71e5829c29d09e0c83078e0a72876072876db6db6db6e4dc55d14d0b46c9dc041a9c538a78643078684e29c638c788edb6db6db6e29e8a685a364cc01ab13a271e1913c3077e44e3b73076db6db6db937857452d1b26600c98c8c89c77689c76691db6db6db784f452d1b255009c
def i37 := Z9 W E3 8 0x1fd87ee0c41636db6e4df95d14b46c5099c021ff306db6df93d14b46c509580173f336db726ae8a3e36284ac00b3b6da7a28f8d8a1228021538538fac14e14e44f064183e7053a43b03a43b6db6db6db726ae8c8a705a364ee020d4e29c53a27864307c614e31c63a476db6db6db4f4645382d1b26600d5939271f1893c30938f7c3d73076db6db6db93574d452d1b26600c88c49e31271ed9471e99b6db6db4f4d452d1b255009c
def y76 := Z9 W E3 8 0x8366db6e4e155d14ecb4958016b6db854f453b2d24500428266db6e4e15f95d1490958016b6db857e4f452424500428166db6e4e22155d14b4958016b6db88854f452d24500428066db6e4e15f95d147c958016b6db857e4f451f2450042
def s49 := Z9 W E3 8 0x6db6e4e15f93d14b4958013631b6db857e574f452d2560056866217884620d8856209881620186966db6db6e15f93d14b4954033b6db907e4f452d2450042db6e36153d14b4914010b6db857e6f4f2d24500428466db6e4df95d14f8b4958016b6db7e4f453e2d2450042
def O80 := Z9 W E3 8 0x4a06db6e4df9915d146c95801662b9b6db937e57453d1f256005adb6df93d14f47c914010a27889601b6db7270afcae8a5a364ce00f311c1b6db857e4f452d1b256005d88e6db6e4df95d14906c958016b6db7e4f45241b245004287e21d886e213883e20b881e20387466db6db6db93857e57452d26600dc
def i41 := Z9 W E3 8 0x251b6db7e574f451f1b25600568ee23188e623788061f988d622b9b6db6db7e4f451f1b25500c0db6e353d147c6c914010b6db7e6f4f1f1b2450042db6df9893d146c914010b6db7e5b4f451f24500428c66db6e4d5d14ec7c6c958016b6db4f453b1f1b2450042
def Z43 := Z9 W E3 8 0x936040f36db6e4e21f95d14b46c99c01da059b6db887e4f452d1b256005a926048f36db6e4df95d14b47c6c99c01da459b6db7e4f452d1f1b256005a9166db6e4df95d14f4b4958016b6db7e4f453d2d245004290623f88f623388be20387ee22d858db6db6db726fcae8a3e364cc01afb6db937e4f451f1b256004d
def Q99 := Z9 W E3 8 0x976094233896e20f884e6db6dc9bf2ba29d968d9338054c6312cc41b108cdb6dbf27a29d968d92b00424b336db726fcae8a3e364ac00b5b6dbf27a28f8d9228021538a7255853a8714e467129ca1db6db6db6e4d5d14ecb46c99803269e30a72318c72519b6db6db4f453b2d1b25500929466db6e4d5d14f8ecb4958016b6db4f453e3b2d2450042
def g93 := Z9 W E3 8 0x1b6dc846a7a2969228021464611cd1390ad23b6db6db6fcde9e5a364aa01250cd191913c4f13c4e46b60edb6db6dbf2da7a29692a80574cf132c098e6db6dc9c73f2ba2968d93380424c6db6e2df95d14b46c9580156619b6db8e7e4f452d1b256005a9866db6e4df95d14a06c958016b6db7e4f45281b2450042
def w27 := Z9 W E3 8 0x60e4fb43113a27089e1889c90644ec1d8390fc83d83b6db6db6dc9bf27a2968d93300864b313dcdb6dbf3d27a2968d92b00346db706fc9e8a5a48a008532d09e190c84f09e1391fd09e13884f09e13e290ed11e13c476db6db6db7e574f452d1b26601299d6273a2789c976255a2726da2724d892623da271b3a27227886e1fda4726ba27c1f076db6db6df93d14b46c99405aa6188ee219885e6db6e35f93d14b46c95802123227271a2726fa476db6db6e353d14b46c95402536db8d4f45281b2450042
def U82 := Z9 W E3 8 0x21909e13c3213c2784e51742784f09ca1e88f11e238a8d09db6db6db6df93d1914b46c99804828b852e6db6dc9bf2ba3228f8d9338039d266db6df93d19147c6c9580166879b6db7270afcae8c8a5a4ce00cbb6db857e4f46452d256004dc1ca0e44e89c9fe27989de269913a271e22744e4bf12bc89d13927c497121c89c75644ec1d83914c4430ffc83d13b0760e6c6db6db6db937e57452d1b27601f09f61612dc50336db6e4df9e95d14b46c99c022a7b9b6db93837e57452d256005a
def v44 := Z9 W E3 8 0x2599b6db714f46451f1b256005a84e84e84e84e537213a13a13c1884e84e533213a13a1394aca0ea0e307213a83b6db6db6db726fce2ae8a5a364ee02df0c84f09e1909e13c27297a13c2784e52744788e30342788edb6db6db6fce29e8a5a364cc02414bc2ff36db6e4df9c55d147c6c99c01cefb36db6fce29e8a3e364ac00b349cdb6db93857e7157452d2670065db6dc2bf38a7a29692b0026c2742728f909d09d09d09d09e0c42742728d909d09d09ca26607607153909d81db6db6db6db937e5746452d1b277016f
def r49 := Z9 W E3 8 0x93956c49ca8e29b8a3e277893c272ab89392724e3eb1272a989392784e3cb12724e49c71e24f09e139471898939472a7893c4715da13b0760edb6db6db6e29e8c8a5a364ec044f0c86139d09c9392784e49ca394788edb6db6db7149e8c8a5a364cc01b10c86139c89d13c2744e89d23c4748edb6db6db6e2e09e8a5a364cc01b14e29e190c26da13c2714e31c63c476db6db6db716f4f462d1b26600d5a714f0c86135d09e138a714e29c538a784ea1db6db6db6dc56d3d1914b499803daa388c2a1856e187855e6db6db937e715746452d1b27800b28c29f856618585566db6dbf38a7a322968d933804cd3f12dcdb6db93715746451f1b2670073
def D98 := Z9 W E3 8 0x6db69e76663e3648a00855dd242b9805236db6e4e15f95d14ccb499c022e90ade0db6dc2bf27a2999692b0033d6f02c6db6e4e155cecccb495801976db854f3b332d245004293893893893959c563157c24e24e84e84e54b14ec523142c24e84e24e24e1e0938938938fbc24e24e24e84e3cf0938938938ebc24e84e84e60e60e60e317093887893b038afc84e60e60e3636db6db6db726e2ae8c8a5a3650e0597271271274274278320c27f909c49c49c093893893a13893983983983887b03983b6db6db6db726e29e8c8a5a364ee02e9271271278320c279a09c49e09c49c49c49c49e09c49c49c093893893c9451c51c49c51e11db6db6db6db71574f46452d1b2770195
def K86 := Z9 W E3 8 0x11893a4e9395fca3965c93a8edb6db6da79d99968d92a805959701c6db6e4d5cf8ecccb495801976db4f3e3b332d2450042b1e08c2612dc42736db6e4df95d14b4886c99c025a5988466db6df93d14b4886c95801a2c38b060a46db6dc9bf2ba2998f8d933803fd7f06db6df93d14cc7c6c9580176bf8b1b6db93573b331f1b2560062
def L23 := Z9 W E3 8 0x38383b306db6e4de5e13d14cc95801b22711396dd0320616cc227113889c44e22733044e227113a09d04e66089c44e044e227113889c44e827113889c44e227413a09cc0ec07303981c181cc0edb6db6db6db726e2ae8c8a665a3651004cb13c190616bd04e44e44e44ecc22722722782782766113913913913913c13913923923c2392392386db6db6db6dc53d1914ccb46c9dc06ae13a1396bc84e84e84e5ab4185a3213a13a13a1384272c9909d09d442c5909d09caf66076070c0ec0edb6db6db6dc9bf2ba299968d93b80d9c3213969d0c2cfa13c2784e58f42784e5874272bba23c4788e1b6db6db6df93d14ccb46c99804a6d38580130a858325038573491b6db726fcae76665a364ce017b30afe1c2b7a91b6db7e4f3b332d1b2560081939272cf98392724e09392724e942c18b3624ec1d83b076db6db6db93573b332d1b2660118
def s37 := Z9 W E3 8 0x5385385385397029c29c29ce814e14f064185d32138538538f2c14e50f10ec0e50e50e1b6db6db6db93714f4534331b2770187c1cbae44e89cba6a0e89d13f0744e1d44fc1e83ad389e889f83a27c1e89d138f1c89e83972c89f07a2760ec1e83970d41e83a2760fc1f8386db6db6db93785745331b2760220b9e1a0b0383bf29036db6e4de1dd5d14cc6c99c026ae7a1889d13a273c44e34865a22744e89d138f0c5c72272dfb03b0760e1b6db6db6e4de13d14cc6c998052341c1dd836db6f0ee9e8a66364ac00db71d41e838efd03e83d07a0f41db6db6db6e4de15d14886c998031fbb36db726f09e8a44364ac00b36fd21e43ae48790eb83b748790e243c876db6db6db93797857453326600e5
def Q27 := Z9 W E3 8 0x5f74309392724eb849c939272a432d0939271f189397bd41cbce60ec1c36db6db6dc9a7a6a2998d93300a45f702a0b0383df29036db6e4d5d353114cc6c99c0276a0e0f6c1b6db4f4d4c45331b256006ebdec0f81c7be81f81f03e07c0edb6db6db726ae9a8a44364cc018fed9b6db934f4d45221b2560059bce90f21db303e076c1eba43c8790e303b6db6db6dc9aba726a2999330072d8583d306db6e4d3d393514cc95801b69c29c29c29cbbe0a70a70a7a870a707429ea1c29ea1ea1de814f50e14f11e84e84f40fa27085db053a138538538538f3c14e14e14f11e14e14e84e50e50e50f50e14f10e14f10fc0e84e50f50f50e1b6db6db6db9371574534331b28702e6
def f13 := Z9 W E3 8 0x2323227259a2714da476db6db6df93d14b46c95402733833833833837837985c0ce0ce0ce0ce0ce0de0de6130338338338338378338378338378338378338378338378938978338938338338338938338938978338979839980ce60e0ce0ce0cec0e0ce60eb2033837893983b6db6db6db726e2ae8c86663650e06439c378670ce99d33983c19c3386f0ce19c338670de19c3386724e19c9392f0ce49c339270cec9c6386718f0d0ce31c33a470ce49cc3b6db6db6db8a7a321998d93b0105670ce19c3386f0de60f0670ce19c378670de19c378670de89d1786744e0bc3386744e8bc33a2f60ecc0ce13c278670cec1dc819c37a2760edb6db6db726fcae8666364ec043d9c6f19c6719d6719c6f19d2749e278bc6749c67c9cc731cc78d19d4719e27a1db6db6db7e4f43331b2650151a70a7303829c29c29c29c29f21c29c1d0a7c870a788f0a7c870a7c87c877a113913913853e03f09c2180c14e14e14e3ef053c47853853853853913a43a43c43853a43e43853c43f03913a43e43e4386db6db6db6e4d5d1914e0cc6ca1c0b9a9c29c29c29d3814e14e14e14e14e742278320c2ff829c29c7d60a78874876074874870db6db6db6dc9a7a3229c198d93b80c3c9c9397fcc1cbf6c0e49c93f0724e1d24fc1c93d0f24fc1f03b5389e849c938f9c49e8792724f81cbe660ec1e83927a0e5eb60760fc1f8386db6db6db93574d45331b276021f
def O33 := Z9 W E3 8 0x54259836db6fc9e8a7266364ac00cd8dc096e6db6dc9bf2ba2a1910d933803b4b336db6fc9e8a8644364ac00b58bc2880d029f36db6e4e15f95d150ccc99c022ec2c029b36db70afc9e8a86664ac00db27127313a0c830c461271274271273076073076db6db6db6e4dc55d1914b46c9dc041e4f0c86187d09c9392784e49ca394788edb6db6db6e29e8c8a5a364cc01c313a2730f913c3096e44e29f3076db6db6db937e57452d1b26600c9
def N46 := Z9 W E3 8 0x3f336db7269e8a4436284ac00b313889ccae819030ca6113889c9c113889c44e0e889c44e227413a09c1d113889c44e227413a09c44e227113889c44e2273158c0e607603981cc0e60730386db6db6db6db937157464543331b288026d89e0c830c9e8272272272274e113913913c13c1397089c89c89c89cc4e2872878872872870db6db6db6db8a7a322a1998d93b80cac27427327909d09cb884e0ac1864b213a13b03990c84e84e84e84e63b213a13a13a13988cc0e633303b03b03b0386db6db6db6e4df95d150ccc6c9dc07761909ca90c323a13c2731fa1398dd09e13c2730f8c5e90f21e4386db6db6db7e4f4543331b2660132a714e6470a714ea1d4384f14e29c53a8750ea1c27a876db6db6db9357433b331b2660110a713e4729ca761e4761db6db6db4f433b331b25500a0c7e2a12dca40db6db937e574539331b2670088
def R87 := Z9 W E3 8 0x36db934f3b33272450042cee90f21c80e81edb6db6db7270afcae8a444cc013700cdb6dc9c2bf27a29112b002d66f19ad40f40e12d03d03d03b9281e03c7fea07a07331a81e81e81c503d03831281e03e81e81e81e81cd8db6db6db6dc9bf2ba2998d8a13b80e06671907ee46010c6db6dc9bd2ba2998d8a133804a667190c83fb197c00b1b6db726fc9e8a6636284ce0145907e60db6dbd27a2998d8a12b003365f0fdd03f03e076db6db6db935745221b14266009b
def d75 := Z9 W E3 8 0x585841b06db6e4e153d14eccc95801b69ca729c2f34ba2789ca729e2789ca72b9a4791cd0691e4791e876db6db6e4e155ceccc99404929c2f29c2f2b78cfe856db6db6e4e153ceccc954027347a43c8720ba43c876db6db6db93857e57452726600a68266db6e4e15f93d149c958016b43a83d07341a83d076db6db6db937e5745332726600a6cfe6db6e4df93d14cc9c958016b3fa87a1db6db6db93573b33272550072
def h11 := Z9 W E3 8 0x7070100cdb6dc2bf3d27a29992b003670348660db6dc9c83f27a29992b0036723085e0db6dc9c6c2a7a29992b003670708560db6dc9c2bf37a79992b00366961282adb6dc9c2bf3427a292b00366a75072a507a0f41db283e07a0f41c84ea0f41e83d070db6db6db726fcae8a7c664cc0225616108c1b6db937e4f453e33256006dd3e88e0d88f11e23b644788e41f44788e223d076db6db6db938557453b3326600fc
def b77 := Z9 W E3 8 0x90e6db48736b8da63658d8e90f41e43c0f90e63348790e9c355b7243c874e1a8c69b487a0f21caf6221a43c873498d16121e4399ed21c6b6a0edb6db6db7270afcae8a664ec0457b0c1c0e020b9b6db7270b04fcae8a664ce0111afc1c0e02039b6db7270afcf4ae8a664ce0111c0e1b3c1b6db733270afcae8a664ce00f1b6db93857e574530256004da4524301a9421d80d3c946db6dc9c2bf2ba7a2999338056ec31afc6bb1adc62f070d4e9c0e1a7c6971acc43f15dc4371a3c687033b8d5e6db6db6db93857e4f4533266015be0e02099b6db85827e4f4533256006c
def Y80 := Z9 W E3 8 0x37d9b6db937e57453e1f256005adb6df93d14f87c914010a41cde6377a41e81e41c159079074e483c83ad241e41e41d6920f40e453483c83c839b9d20f20f20f20f20f20e241e41e41e41c36db6db6db7270afcae8a66364ee0413bac1c160706844b05206db6dc9c13f2ba2998d93380536eb0d038341a113c6e300db6db93857e4f45331b26700abe1a111c1b6db827e4f45331b256006cdc6a0f41c896a0f41e83d07a0f41db6db6db6e4df95d149c6c998034a239b6db937e4f45271b256005a
def N34 := Z9 W E3 8 0x71b36db72cfcae8a3e364ac00b5b6dbf29228f8d9228021713414e1e81e70b40f81f03e07c0f81f03db6db6db6e4df9955d146c99803a6379b6db937e6257451b256005aa3a8e46f21f83e0ea3a8f83b6db6db6fcc4ae8a364aa015f1bcdb6dc9bf32a7a28d92b002d703507a0f41e839bfd03db6db6db6e4df95d14f88899802c77d9b6db937e4f453e22256005a
def x91 := Z9 W E3 8 0x8de6db6e4df98d3d146c958016a359b6db937e5b4f4522256005ae66233a07e07c0f81f03b6db6db6dc9aba29d910d9330058c6336db7269e8a7644364ac00b5cac71f36db6e5a4df95d14886c99c01cf8d9b6db937e5245221b256005ae4638f8dfe5236db6e4df95d14887c6c99c022b7d9b6db7e4f45221f1b256005a
def f30 := Z9 W E3 8 0x1d6cdb6db99937e5745221b2670065db6dc9bf2ba2908d92b0026e22908fe3858ea65236db6e4df95d3d14886c99c027651b6db937e6357451b2560056e963a38c6e0e1ccc743120c72311ec73f19dc65f1cec7030b1b6db6db6e4df93d14886c998049a599b6db7e7a4f45221b256005a8ee6db6e4e353d14886c958016a399b6db937e6f4f221b256005a
def W66 := Z9 W E3 8 0x9385e77b24e93c4f13a4e93c4f13a4e59b48f23c8f239a0d23e0edb6db6dc9ab9f1d999328092c9c2f49c2f2cba14cfe6db6db6e4d3cf8eccc9540277b9a81c0da07a07a073b7a81e03e81cb26a07a07140f01e62162d01f01f40f40f40f40e281e81cd56a076db6db6db6e4df95d14cc886c9dc06f261dac58f02c381a9cdb6db937e4f4533221b267009eed6c0f81c0d0b0681f03f03e07c0f81f03e076cc0edb6db6db726ae766644364cc020f5fc58db6dc9a79d99910d92b00315073b18ebe3ab8e9ea0f03e8398ed41d3941ce6ea0f03ce5e393890e81e71740fa0f41e8399ed41ccc6a0f41e839c1d41cd8db6db6db726fcae8a44364ec03ddd2c2c25b948db6db937e7a5745221b2670085
def N55 := Z9 W E3 8 0xf36046725036db6e4d5d14ece4cc6c99c020a31836db69e8a767266364ac00bbe4d11c1b11e23929d11e23c47181db6db6db6e4d5d14f8eccc998034e6128c1b6db934f453e3b332560066e399e78b38e78749f63b8e5a351e67d1e76f38ee3d8f63e8e77f68fc3f0ef8db6db6dc9ab9d998d93a80a4e3a8e78309f2a5394e53967c53ca94e539dac6398e6399e53a8e77b28e53b0e78db6db6dc9a79d998d93280aa4f09e78324748e02784f16160c91d23a4748ed891c98db6db6db726ae767266364cc021d3c4f852bf84f91e4791d31b6db6db4f3b39331b25500a9
def S38 := Z9 W E3 8 0x1eed41e8392dd03e83d07a0f41db6db6db6e4df95d14886c998031e599b6db937e4f45221b256005aa39d0a39ecc51c279ebd11e27c4789e51c7851c3b11e27c4789e51cb56a0ed4a0e76f50709f41d8b41d5851ca3947a8f51cd3628f51e23c4728f51ea3ee147a8f41e83ab1b6db6db6e4df95ceccc6c9d80a0a784f3d582784f28e51c14728e7851c5858314728ed851ca39470e36db6db6dc9bd2b9d998d933009bd1ca39473d582784f28e51ca39e04f09e5a70b0ed6829305851ca39a5c51c2794728f3851c58db6db6db726fc9e7666364cc031d3d4751c4f2bfa154713d4751c71b6db6db7a4f3b331b25500bda714e7a30a7d0e29cc9614fa1c53c8f50e79f40f14e29c5392bc29e478a714f81ce6e50ea1e438a790e79760750fa1f4386db6db6db9357453b331b27601e8a714e29cc8e14e29cf36860a714e4ab0a7399a439e4ca1d4386db6db6db934f453b331b2660128
def n29 := Z9 W E3 8 0xa384f09e51ca394728e51dd02784f81f41e8394728e51ca3d076db6c543ed9b6e4df95d04cc6c99804fb0ec47b661db6cc386db6dc9bf2b998d820b30049fd3507a0f41c98ea0f03e83d07a0edb6db6db726fcae8a56364cc01a530cdb6dc9bf27a2958d92b002d5039f2c7c7503c07d0382b40f40e74a0780f310c8680f80f25fa81e81e81ce6ea07a07a07a073dfa81e81cd46a07a07a07355a81e81e81c36db6db6db726fcae8a7666364ee0455f0c2c2a086119c940db6db937a57453b331b267009df862a0b0c7e25d8e663dd8d3e353836db6e4df93d14eccc6c99c033aa118c1b6db7a4f453b331b2560066
def n94 := Z9 W E3 8 0x1fec6bb51183b0760e5ac1c1b448d60f81f03ce30760ec1c30760e4d71ced81f03860edb6db6db726fcb69e8a664cc02e9a583808d60db6dbf3d2da7a29992b003b4839fcd221fbd20e7e7407c07880f07241e41d3920f20e7df483c83c83a5603e03c9a69079079073eba41e03e41e41e41e41e41e41c36db6db6db7271cfcae8a66364ee04350c3f18981c0e0b03815267898e5206db6dc9c5bf2ba2998d93380675073f1a07e070e507a0f41d5703e073f5a83e07c0f41e83d07a0e1b6db6db6e2df95d14cc6c99804d6619b6db8b7e5745281b256005afc60e07068152658fa60db6db938e7e4f45331b26700a8e0a930c1b6db8b7e4f45331b256006c
def G37 := Z9 W E3 8 0x2a384e306db6e362d3d14cc6c95801b2719b6db938d4f452a1b256005a8c0d26f836db727211a9e8a664ac00df01e44e89d138ea271a432d21889d13936c743227359b03a8750e1b6db6db6e4df9bd3ccc6c99804cf41c239836db6fcf4de9e66364ac00db00e44e89c6ce401a1889d13a272d44e258652a2744e89e7113a2744e0d5ec0f81c6076db6db6db937e684f451b2660175d7c4a5838036db6fcf4d09e8a364ac00efaf9b6db937e5d4f451b2560059
def q59 := Z9 W E3 8 0x20ac7e3070687c31eac2c0e18fc7880f070e9641d8b0e23d900e35f8cce41b8ff6160b036db6db6dbf3d27a2998d93300bdc199b6db7e7a4f451f1b256005be0e0083336db706fcf49e8a664ac00dfb6dc1bf27a28f92280217e320ac0381c1a0702a4eb209c7471aec6b706db6dc9c6bf27a2998d9338076683847706db6e35e93d14cc6c95801b6619b6db937e4f452a1b256005a81f22744e89c7513856192a89d13a2744e4e7206c89d02ec0f81f0386db6db6db938d4f45331b2660140
def H78 := Z9 W E3 8 0x113a16c44e44e089c89c7844e44e1d2272272270d20c9a113913913913913a15c44e75f1139139839b4c60e60e1b6db6db6db99937e5745331b27701d5d0381c3ad9481b6db726fcfaae8a66364ce011713a27089e1889d139d6c89cd9e60edb6db6db726fcae8a60364cc01a909e42742707e7213a890661509d09d09d09c3a84e0ac19154274270ea13a1397109d09dc884e84e5c4274272798eae4274271b7909d09d09d8a84e6cb603a13e03e03b1509f01f01c36db6db6db726fcae9e8a66364ee0569440a870381c23f86d60db6db7e7a574f45331b26700a5c1d08e41f905e411913a271e2270e993c60f227361f1c7af1e8c78b22740991397113a2727f8b5e2779139dcc74f227405913b0760e6ef1b1c66b6073ff913b07361b036db6db6dc9bf27a2998d93b013cf03834160709f624190860db6db937e7a4f45331b26700afe0e13dc1b6db93837e4f4533256006c
def B13 := Z9 W E3 8 0xc4310183907907f1083d41cc1cc1c7860e60e953073073075075079a183907983983983b90c1d41c83cc1cc1d41cc1cc1c36db6db6db73726fcae8a66364ee03ef88620423909e41f90ee2301c0701c0d0f963d982c230d80e190c1d0701c2838ec62310de2c5890e1c38dae33790d65110c62302c0b036db6db6db726fcf4ae8a66364ee04394401c0e0550e60db6db938c7e5745331b2670091db6dc9bf2ba2948d92b0026c1d85886736db6e4df9e95d147c6c99c01f60dc1c0e070219cdb6db93837e7a574533267009283336db72706fcae8a3e4ac00b721e43a10c4c90f21d7243c875c90e50348790e243c876db6db6db93837e5745332660111
def U97 := Z9 W E3 8 0x226d06213a13a13a13a13a13a1397109c54832a884e84e84e84e6c4274271e213a13947c88f213a13a13a21d80ec0ec0e2d7213b03b0386db6db6db6e4df93d1914cc6c9dc0892a070381c28b85a60db6db7e7a4f4645331b267009ac1d41cc4227227227e21139139138f089c89c3a44e44e44ea0ea0f3422722722722722772113a83913983983a8398398386db6db6db6e624df95d14cc6c9dc07da23d40f40f40f40f40f40f40f40e9ca0728da03e81e81e81e81e81e81c58ea07a07a076db6db6db6e4df95d1914886c9dc061385170b0cdb6db937e4f4645221b267007a887483c83c83c83c83c83ab241e41d5920f20e513483c8389079079079076db6db6db6e4e15f95d1914cc9dc057ac16143c1b6db7270afc9e8c8a664ce00f30fe43d90be42990963fbb07f073e194c613707761f3c7b71e9c78f7074ee0f2ef072d98a16c1e7771d9d83c716c1fc1c68637b8dbe339b07e0fe0eec7606db6db6db937e5745331b286024d
def W85 := Z9 W E3 8 0x8bb213a13c1884e84e84e84e84e3c4270d20c9a213a139b109d09c7884e84e84e84e53722cc84e84e84e8ab283a838c9c84f80ea0ea0e1b6db6db6db937e714f45331b2770224d0381c0e14bc32306db6dbf3d38a7a2998d933804cc83c83a2cd20f20f20f20f20f20e9c907299a41e41e03e41e41e41e41c63e9079079076db6db6db6e4df9c55d14886c9dc0617852f0c6cdb6db937e714f45221b267007a887887455a21e21e21e21d3910f10e9c887887295a21e21c443c43c43c43b6db6db6db7270afce2ae8a664ee02bfc0e149c1b6db7270afce29e8a664ce00f181d14642742744fa81d09d09d12e427e07427c0f427e07427e0742707509f81e81d54e13a884fc0e84f81e84fc0fc0eec427e07e073e213a13948c84f40e893213e07a13a13f03a13f03b03b03d03a22d40f40e84ec0fc0fc0e2df213f03b03f03f0386db6db6db6e4df95d1914cc6ca1c0e1e26c62288460a8260380e03851b2882db06db6db937e7a574645331b27800ea
def D85 := Z9 W E3 8 0x11b62301c070540701c0701c2a3919e1758666171836db6dc9bf38a7a322998d93c008546b8381c0e14fc1b6db6f4e29e8c8a66364ce0125a0e12cc1b6db7e7a4f45331b256006d8cf503d039efd40f40f40f40e543503c07d03d03d03d03d03d03d03b6db6db6db726e2ae8c8a44364ee0297eec53f36db6e4dc53d1914886c99c01ce83a31c84e8c3213e83a13a13a2fd20e84e84f81e84fa0e84fa0e84e0ea13e83c83a69a26d109f41f41dd884fa0fa0e7c427d07427c0f42742729d909e41d16e427d07427d07427c0f427507507907457a41d41f41f41c65e427d07907427507d07d070db6db6db6dc9bf38aba2998d94381c3e22884622ec1a0580e0380e14cc920cac1b6db6e4df9e9c55d14cc6c9e003a70750731089c89c89f8844e44e44e3c2272270e913913913a83a83cd089c89c89c89c89dc844ea0e44e60e60ea0e60e60e1b6db6db6db9a937e5745331b27701f6
def u85 := Z9 W E3 8 0x10641882311391391391387489c89c89cb844e84e84e5c2272272272272ab889e81f01e81e81e81c36db6db6db726e2e09e8a66364ee03594e14e14e1d0a70a70a71e053c1906204c14e84e84e3c4270a70a72a9829c61e21d41c61c61c36db6db6db726e2de9e8c66364ee03394e14e38f053c1906202c84e14e14e14e1d0a70a70a72e053853853c7029c29c29c053a13a139b221e21e21c443e03b6db6db6db726e2d09e8c8a364ee03c910e50f225087ff603b03943943943934a1ca1ca1cb850f10f10e9c287287287050ec0ec0e6c2872872a7a21e21c143b6db6db6db726e2b69e8c8a664ee03d1838c1c84e427213e88427213b0a07503a25c427213909c3c213909c1d213909c84e307183878427213909c84e4270f084e427213ac84272138c1c60e3073038c1c60e1b6db6db6db6e624dc55d1914cc6ca200a4e40e8e7481e40e8df481e01f207903c81e40f207903b89207903c81c0e481e40e8e481e40eaa481e40e8e481e40e2e481e01f207903a3920790387854b481e40f207469a40f207903c81e40f2079038bbd207903c81c66e903c81e40e2e7481e40f2070db6db6db6db726fce2ae8c8a6636510072b06236c20c47182c0701c070a8649036db6dc9bd38aba322998d93c006d46b8682c0e12dca40db6db937e7a5745331b267009b
def Q26 := Z9 W E3 8 0x38db6dbf3d27998e0d92b0029c8bac1d226485920e90fb07477b81d1d6465914e441ac1f03f81ec1c7c32d8c36b075b2c1c7c3059f960e8ec8787b60eb67039b85e33f2c1cb762b5ac1ec1e43c73e90fe07e07b071a3ac1c67eb0790f90fe0717bb81ec1d6c5b036db6db6db726e2ae8c8a663652e0685276024e127093e881270938c1cc0ea07503a30c12709387812709383a127093849c24e1270f024e127093981cc0e1e049c24e12771024e1271838c1c60e6071838c1c36db6db6db6dcd49b8aba322998d944014949c24e1270938093909e0640c42f824e1270f024e12707424e127093849c24e1e049c24e127213909c3c093849c24e90f049c24e1271838c1cc0e30718386db6db6db6db999371574645331b288026b9389388320c42b849c49c49d09c49c49cc1d81cc1db6db6db6db9371574645301b277011493849c049c24e127093a8a1278190310a6413849d04e82761424e127093849c1d093849c24e1e049c24e0e849c24e1e049c24eb2049c24e1e049d04e82727024e1272b1824e1271c9824e127093a4a127883c41c24f107883a4a127c03c41e20e1b6db6db6db6e4dc55d3d1914cc6ca200e0a4e24e24e903093a13a13a37c8bf227c84b093a13a3fc24e24e1e09383a657185c24e360938786071f049d1f61270f049c6c427170bbe3e093893959c5b7157c24e24e24e8f7093893a139839839838cec24f20e8f3093b038bcc84e60e360d81b6db6db6db93714f4645331b287036e8320c411909c49c49c49c3a24e24e24e3c1271271274274272e093893956c24f20f20f80f20f20e1b6db6db6db938a4f4645331b27701ac
def g10 := Z9 W E3 8 0x2c029336db6fc9e90663e364ac00cb10f20ec0f80e937443c43b03c43c43a4cdc224ad10f10f10f20ec0f10f20f20f20f20fc0f10f20fc0f10fc0f10eaa443f03c43e07c43f03c43f03c43f03c83c43c43c43c43c43c43c43f03c83f03f038887887e07e0776443f03b6db6db6db726e2ae8c66383650e06818224bd42248d80ec0f80ec0ec0ec0e0e303e03b03b03b03e03b03b03b03860760736303b6db6db6db726e29e8c6638364ee031910f20e92f443c43c43c83c83c43c43c43c43c43ad221e21c7910f10f10f10e221e21e41e41c443c43a7221db6db6db6db937e7157331c1b27701c9e07000e36db6e4df9c53ccc706c99c01da43a49cc1f03a48d21e43b0760f21e83d07c0ec1f83c87e0f21d6921f83c87c1f21f83b0790f21e43b1643c8760fc1f83890f21f83f077c90fc1db6db6db6e4df95ccc706c9d808c247c4c0e07000e36db6e4df9e95ccc706c99c024247d8460f81d83b070e307c0ec1c9981d83b070c1d839e3076db6db6db937e4f331c1b2660122
def o46 := Z9 W E3 8 0x251c1c1599b6db70ae29e8c665a364ce00fb2ae0b12960b00380e0380e038055e431b6db6e4df9c55d20ccb46c9e0038ec4a385805566db6dbf38a7a419968d9338043c0f40f4a7981d81d2960b103d03d81d81c303b03838943207a07b03b039b181d81dc852303b038a9cc0ec0ee46076db6db6db6e4df95d20ccb46c9dc0776289470b223c4788f11e23a4fd03f03e074644788f11c546c0edb6db6db6fc9e90665a364cc025328e01c0e0700a7c8c6db6dc9c2bf2b99968d933804f700a6cdb6dc2bf2799968d92b003249f8581c0e014b858db6db937e5748331f1b267009b
def p39 := Z9 W E3 8 0x338670ce19c339e0670ce19c33a4fd0c0ce91f14728e1238b4cdb6db6db6fcf49e9066364cc02539e638670e8670ce19c33a5dc19e2786789e19c338c74a5833c4f90e06706790f21c338c718e31e63cc7111c33c87167a23b6db6db6dc9c2bf2b998d93b00f5670ce19c74338670ce19d28e0ce063430638c7111c5966db6db6db93857e4f331b266011396f503d03d03d03d03b3281e81e81e81c503d03a7281c544a1a03e03e81e81d6940f40e9ca07a0746d03d038b1d40f40eaca076db6db6db6e4df95d20cc886c9dc081a600e24fc1c0e0b05861636db6e4df93d20cc886c99c02b203d01e967301d80e96302c407a03d2b6a08953301d80e180ec0703807101e80f603b01c6c603b01dc4603b01d15603b01d80e180ec0715f980ec0771180edb6db6db6db726e2ae908c665a3651004db0a257c16423c23a55d0a253d08f08f08f08f01f80f80f80f08f08f08e211e11c576c076db6db6db6dc53d2118ccb46c9dc061e57c94b00701c0701c15b90c6db6db9385715746332d1b27800c2
def A21 := Z9 W E3 8 0x19c19c19c3a0ce0ce0ce0ce0ce977033a57c0ce9974180cf08e0ce2eb36db6db6db7270ae29e8c66364ee02a132ea07a07033a41e41e41c1c907907907907907a07907a07907907120f20eac9076db6db6db6e4dc55d18cc9c6c9dc05df1838058db6db93714f4633271b2670076ce0ce0cf28e0cf28e0ce0ce98f033833833c27833ca3833ca3833ca3833ca3833ca3ca3af019e51e51d2f60679479473e033c27833c278a3a56c0cf20e0cf09e0cf28f20e0ce0cf09f08e9330a38a38338a3ca3ca38067947067947847067907173a11db6db6db6db937e715748331b2870388ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce3c0670674bb819c19c780ce0ce957033833c180ce92f0a38a380670678471719b6db6db6db937e714f48331b27701ecd1d30e68f91d30689f91da3f4768e5da8e97b5475e647c9f91f27b474a9a27a5cd83f23f07767074959a3b47a8f51d9b91f23f0716fb83b6db6db6dc9bf2ba4198d943010ce706700ce0ce97f0338338338338338338338f019c19d680ce0ce3c067067511286067493851c51c0a38a38b6cdb6db6db6dc9bf3d2ba4198d93b80ea670ce97f067ca0670ced1c33b470ce9770671e067c8e19f2394760e94f0674b7b03f1033867363074918a39470ce51d9891f2386760e2d73076db6db6db937e4f48331b2760227
def t47 := Z9 W E3 8 0xbe8392724e0bc9392724e0939273c24f41e83d075c24f41db6db6db6e4df95cd4cc6c998047a2724e49c93a2724f41e83d07a0eb849db6db6db6e4df95cdc886c99803839c738e71ce3bc738e71ce59cb3c763a9b30e74ce39c738af0de39c578e70de59c738e798e39e638e7a8e59e47c8f6db6db6db93715746371b28601d2e739ce759d6f1bd6739d2f1bd35e4bd6739d67b1ec7d1d67c3f0f6db6db6e4df95cdc6c9d4049afa0e49c93824e49c17927a0f41e83d075c24edb6db6db726fcae6e6a364cc01eb91e91d91f11d34e84fa47647e4764727691d346a471f311f13f11f13d91d91e91d326e51316647c476476474b5a13e91f03f11f81d6ce0749db81d91d91d91e91e91f11f11d91f91f91c7038bddc0edb6db6db6dc9b8aba423198d94b817367067067c5019c19d91c19d91c19d33e0670f019f11c19f11c19c19c19d31ea51306067067c470672476074b3819c19f01f840670671b181d26e067247247247067067447c470672476476470c0e2f3303b6db6db6db726e29e908c663650e05ed9e51c19c1d0670670670674cf819e13c19e13c19c19c19c19c19e51e51d2f60670670671474b1819e13e21d336067067887067067067147147067067947847067067067947887177a11db6db6db6db9385715746331b28702bd
def l53 := Z9 W E3 8 0x27d03d03804f04f04f04fa0780f80f140f40f40eb4a0704fa07a07a07a07a074dda81e81e81d3b6a07a072e36db6db6db726fcae664436204ee0393782f05f41e8382f05f41e83d079ca0f41e07d07a0eb941e83b6db6a2275cdb726fcae6c66364cc0271ba0edb6db6dd070db126fcae66360c2cc01099e638670de19e638670ce19c378670de19c378670ce1bc338670ce1be43a73c19e4382f0ce19c3386798e31e6386718f31e2386790f11db6db6db6e4e05f95ccc6c9d8085efa0e0bc17d07a0e0bc17d07a0f41e83ae5076db6db5113966e4df95ccc8c6c9980413741db6db6e8386e838937e57331b0b166008693893893893897893893893893913c1b06a70c24e84e24e24e25e24e25e24e25e24e25e24e25e24e25e24e25e44e85e24e25e24e25e24e25e24e25e24e25e24e25e24e25e44e85e24e24f20e24f20e24f20e44e24f21f20f21e24f21f20f21edb6db6db6dc9b8aba31b998d94381b4c9c9392744e8be83a2724e8bc93a2f24e8bc93a6fc89d17a2745e49d1792745e49d179274dd913a2f44e8bc93a27a0f41e83a2744f83e83e0f44f83e83e0f6db6db6db937e5737331b2760253
def u30 := Z9 W E3 8 0x13f6887a07887887887a07a078878878878878878878875a443c438f221e21c443c43d03d03888788756443b6db6db6db726fcae8c663c364ee0391c0e002c6db6dc9bf27a3198f0d933803b4874f9983e074f7a43c8760ec1e43d07a0f81d83f0790fc1e43ad243f0790f83e43f0760f21e43c8762c8790ec1f83f07121e43f07e0ef921f83b6db6db6dc9bf2b998f0d93b01184f58981c0e001c6db6dc9bf3d2b998f0d93380484f5b08c1f03b0760e1c60f81d8393303b0760e183b073c60edb6db6db726fc9e663c364cc0245c6db6df9e93ccc786c958014f8e38e38e38e39e38e38e38e98e19f1ac6a9e30e3a638e38e38a78678e38a78e3867a638e38e3cc38e3cc3cc7cc78c874c790f90f1c71cf1c71cf1c71cf1c71cf4c74cf1c71cf14f4e3a354db871c73db6db6db6db93715746331b1029702eab1c67ac758eb3c67ac758e93c67a77c93d63ac758f23e47e87d1fa3c60fc1eb1d67ac759e33d3a658eb3d27a70d554d9963acf6db6db6db937e57331b1028601f8
def w18 := Z9 W E3 8 0xb14364a582c00e0380e0380e018790c6db6db937e735746332d1b27800e0b128e1601859b6db6fce69e8c665a364ce010f41d41d2960b103d03d42640f40f5075070a0ea0e0e283ca0ea0e6c50750772207a07988a0ea0e307283a83b5141db6db6db6db937e7357332d1b27701dd9470b22911e23c4788f11d416a0f41e07a3223c4788e3035076db6db6db7e734f332d1b2660128b14160e0700bfc1c6db6dc9bf39ab998f8d933804cd805f66db6df9cd3ccc7c6c958019707887307907501a21e21e21e81e21f444ff93ee887887887307307307b07887907907887a07307b07887b07887b07887b0788790f887b0788755221ec1cc1e21e21e21ec1e21e21e21e21cc1ec1ec1c443c43d83d83af221ec1db6db6db6db93715746331e1b287033e9079113f64f7b04307307907307307307307907307070c1cc1e41cc1cc1c1839838f0c1db6db6db6db93714f46331e1b277018c
def z83 := Z9 W E3 8 0x58ea3b2c7d8eb1cbb31d2f698ebc58f91d46e89f91f23e4fc8f93d63a85d13d45ed0eecd0e9f760fc8eb1d63cc798ecdc8f91f438cbda1db6db6db6e4df9cd5ccc6ca180867383380670670670670671e033833ad019c19c780ce0cea33033833833833a48a0f033a7cc18e18e031c31c6566db6db6db6e4df9e9cd5ccc6c9dc07533867519833ac70ceb1c33a5dc19c7819f2819c33e470cf91c63a87509833a8ac19cd8a1d3dec0fc40ce31c6386718ecc48f91c33a87193943b6db6db6dc9bf39a7998d93b0113e70ce19cf0338670ce19c33867505833a7ad0c18e31c2471919b6db6db6df9e9cd3ccc6c99804a641e41e41e41e41d98a2b483c83c83c8389079074e483868a0f483c83ad241e41d3901f01f20f20e8d90790718fa41e41d3920edb6db6db6dc9bf39ab99910d93b8103cc01c5058381c260c6c1c6db6dc9bf39a799910d933805660e307087843d446087843d2c605911143e50b860e30703071838c1c60e660c1c60eb20c1c60e8a8c1c21e10f03807060e30703071838c5c307183a683076db6db6db6db9373715746332d1b288026ba38a38a3a57c16428a1b284d0a0a38a38a39839839838878a38a381471471471898c1db6db6db6db73714f46332d1b2770184
def A14 := Z9 W E3 8 0x17d07a0e01782fa0f41e728382f05f41e83d07a0eb941db6db6d4452d9b937e5733261b26601259ee838a0edb6e8386dd070dd07126fcae6636142cc014f2712732712712712f127127127227627227a87a87529849d09c89c49c49c49c49c49c49c49c89c49c49c49c49c49c89c49c49c51c49c51c51c91c89c49c51db6db6db6db95715746331b19287026593927a612744e8be43a4724e49c9392724e89c9392724e89c9392728e51d2394724e51db6db6db6e55f95ccc6c649d805eb8f38e38e1e8e38e38e3c63a92d18f19f18f19f18e38e38f28f28e9a34a39b928f9a291ca3f0e3c27c638e3a89d30eb64c3a81d30e38f11f18f09f28e38e38e38f38f38e231e31e51e51e61c67e9876db6db6db6e4dcdc55d18cc6ca5c0b9338e38338e3833833833c63833c63833c63833833833833a67c0ce2e033c68a4328dc0ce0cf8a0338638c3a88c0ce360c3a80c0ce18f10f8a0338338338638638638e38e380c78c706706706718719d861db6db6db6db9373714f46331b28702f6ce0ce0cf28e0cf28e0cf28e0cf28f28edc067067521819c19c19e13c19e13c19e51c19e51c19e51e51d2f60679479473e033c27833ca38a3a87c0cf20e0cf09f08e9ff483833833c27833ca38a38a38338a3ca3ca3884706706794706794790719ba11db6db6db6db937e735746331b2870388ce0ce0ce0ce0ce0ce5c0670670670670670670674bb819c19c780ce0cea1b033a7ed060338338a38a388470670671999b6db6db6db937e734f46331b27701ec
def P16 := Z9 W E3 8 0x44e89dd0638c7089c27a2744e89db6db6db6e564e155ccc5099803364e24e24e24e25e24e24e24e44e44f26518a77093a13893893993893893893893893913913893993893993893993893993893897893897913b13913b13893983983893c83893c83913983d83983983d83983d83b6db6db6db726e2ae8c665c3650e06132724e49d13a2fa0e89c93b2724e49c93a2744e49d9392764e49f079275622745e89d1792760f41e83d0744ec1f83b0760fc1d83f076db6db6db937e57332e1b2760209e38e38e38e38e78e38e3a63a63d43c6b1aa9bc38e98e38e70e29e29e38e29e38e89e98e70e3e295c0e1c71c71c71da1d31c68e017871c73c71c73c71c73c71c73d31d33d31d33c53d2d14f0139b6db6db6db93715746331b1929702d4e1c67ac758eb3c67ac770e93e47a9ac93d63b873e294c2c3d8758eb1c686015ac3a98d61d3ab1d67ac759e93d9a93c0466db6db6db937e57331b1928601e49f40f40e013c13c13c13c4c230503d03d03d03a99d40f40f40e09f40f40f40e8da07a07a075a503d03a71b6db6db6db937e5733221b1927701c0a1ca394728e51d43a8750ea1db6db6db6e4df95cf8cc64998030b3cc70ce1bc338670de19c3386f0ce1bc3386f0ce1bc338c70ce19c37c8752f83386f90e19c338c70ce19e638c798e19c63cc70ce19e43c476db6db6db93847e57331b2760222
def I65 := Z9 W E3 8 0xe739ce759d6f1bd6739da74bd5364bd6739dc7b1ec7d1d67e1f876db6db6e4ded5ccc6c9d4049af24e49c12724e0bc93d07a0f41e83ae1276db6db6db937b5733201b26600eae739ce759d6f1bd6739da71bd5164beb56739d67b1ec7d1f4f59f87e1db6db6db937e51331b275013893893893aa3c24e05e05ea8b01789389389389381271271e093893ab049c49c0bc49ca4130283a83a83a83a83c7049db6db6db6db95937e5733221b27701e8bc93927049c9392724e7849c17927a0f41e83d07049db6db6db6e4ded5ccc886c998043af24e49c50724e49c17927a0f41e83d07a0f3849db6db6db6e4df944cc886c99804031c31c7818e18eb40c70c70c71e063863863ad031d41d41f2809e90ea0e18e90e90e90e18e18e031c31d4fe4874876db6db6db6e564e15f95ccc6c9dc07830e30e30ee418718708f08fd20478478c3a83a838c38c3818718753f941d41c61c61c23c23d41d41db6db6db6db95937e57331b1427701ae
def l77 := Z9 W E3 8 0x143943943c43aaed10e50e50e50e50f50f50eab7143c43c43943b03c43943c83c43c43c43f03943943943943d43c43c43943d43943c83f03c43943f03943d43943d43943d43c43c47c43f03943d43943d43c83f03c43f03b6db6db6db726e2ae8c66361e50e065110e50e50eab3443b03c83b03943c43943c83943943943943c43c43943943c83c83b6db6db6db726e29e8c66361e4ee02f18730e61e43aacd21e4398760f21e83d0790e61cc398730f61e43c8760fc1e43987e0e61ec3987b0e61ec3c8791f21f83b07e0f21f83b6db6db6dc9bf2b998d8793b010761e43b07c0e61e43b0730e61cc398790f21d83b076db6db6db937e4f331b0f2660103e71e70e71e71e77e0738738738f3873877877aaac1ce1ce1de1ce1ce1ce3ce2ce6ce6cefc0e71671678f25c553839c99c39c39c79c69d4f60e71a71a70e70af0e73271671c78f14ae038e1ce19e8e8739a38b3ac3ac3b6db6db6db72b26e2ae8c663652e063fce39c738e71de39c738e72ce59e795c54b873a671ce39cd39a71ce2be3a39d939671ce39ce38e798f33c73b472cf61ec3b6db6db6dc9b8a8a3198d94300f3739e71cf3c551953e1ce39c739e72ce5bcb7aa5c39cb396f0de59c739e734ea770e734ec3d52625e59ce3cf14a60a872a0c53d5a59dc3b876db6db6db95937e57331b286021fce39c338e70ce39c338e70ce19c378670de19c378670de19c3786714e29c3a29d51e14e4d14eac90e19c338c718f31c63cc718f31c63cc788e19e43c876db6db6db937e7b57331b2760248
def t52 := Z9 W E3 8 0x189e19d89c1bd5b6867867867e2762756ba19e1be19e1be19e1be19e1bd89d89e19e1be1bd59e8678678676276278678678a78676277c4e189d0be13e19f09c1be19f89f81d57ee07627e07e076db6db6db6e4dc55d2d18cc6ca5c0b4f3833833837833833b13833b13b13ab4c0ce0de0ce0de0ce0de0ce0de0ce0ce0ce0de0deacb033833837833853853b13833833853857833913b627044e84e0ce0cf08f06833833b13c23aaec0ce44e14f10edb6db6db6dc9b8a7a5a3198d943817de706706706706f06f569819c19c19c1bc19c1bc19c1bc19c1bc19d89c19c19c1bc1bd58e0670670670676270676270a76270670670670670670a76270676270670672270670670670670672271b019c1bc19c19c29d81db6db6db6db9371574946331b2870323ce1bc338670ce19c378670ce99d33ab0c19c3386f0ce19c338670ce29c5786714e19d538670ce19c339478686744e19c3386714e61db6db6db6dc53d2518cc6c9d8082b270dec9c37ab2d19e33c67e4ec9d58e8cf1be33c6f8cf1be33c6f64ec9e33d27766278cec9d17c4f89f89c37c67e4fc1d56ee0fc1db6db6db6e4df95d2ccc6ca18082338670de19c378670cec9c33b2764eac30670de19c378670de19c3792724ec9c339273622745e19c93a270cf11e23c343386764f11d56644ec1db6db6db6e4df93d2ccc6c9d808b338670ce19c3786f5618338670ce1bc3386f0ce1bc3386f24ec9c3386724e19c3392764e19d939270ce19c278670ce49cd819c37a2760edb6db6db726fcae9266364ec042b9c6f19c6719d6719c6f19c6749e278bc6749c67c9c6731cc78d19d2719e27a1db6db6db7e4f49331b2650151
def n17 := Z9 W E3 8 0x90eafb20fc0eaf748790f41d07c87a0f41f03d0790f21e43abbd21f07c87a0f83f07890f41f07c8726c875a48736487c1f21f07d07c1f83eb643e0f6db6db6db937e57331b12276023caf31515d601c0e071b6db726fcf4ae6636244ce01375e6c220fc0eae7607c0f81c20f41e1c41f81f03e07c0f3981db6db6db6e4df93ccc6c48998049eb8c071b6db7e7a4f331b122560066aeb2b9d21e83c87a0f41c48790e283c8790f21d71b6db6db6e4df95ccc5048998040ab8c38db6dc9bd2b998a0912b0031d71801c6db6e4df93ccc504895801a76db7a4f3314122450042
def l86 := Z9 W E3 8 0x58593231b6db935c57331b14256006bb172c4cb0f05738381c2636db6e4df9a93ccc6c5099c02bac2cae336db6f4d49e6636284ac00d3616098db6dbf33a7998d8a12b003358580e06db6e4d7d3ccc6c5095801a76db5c4f331b14245004288788710f907581a21e21e21e21e21f05c155fe88788788790710f88788790790788788790788788788788790f88788788790790f90f110f20f21f10e16c43c87c43c87c43c87c43c87c43e07c43e07c83c87c87c7621e43db6db6db6db93715746331b122870330907c130457bb01c43e41e41e41e41c087887c83c83c83c83e03e03c83c83c7241db6db6db6db93714f46331b122770174
def e26 := Z9 W E3 8 0x166e58f962e08c5758431b6db726f4d4ae6636284ce015166e58f9626520520460702a1c2636db6e4df99d5ccc6c5099c031f2264606db6de99d5ccc6c5095801a2cbca1d62660ec1d07a8750e183a87595943a8750ec1d83b2a876db6db6db7e6757331b14266012eb0b2608c6db6d9d715ccc6c5095801ba300e2606b2736dbf3733ab998d92b003bedf99d5ccc6c005580106c7cb0f40fa0f41e838a0f41e83d075c81f41e8386db6db6db935f57331b142660102
def W73 := Z9 W E3 8 0x44383910eb5b448b57443c43a7221e21d6a68878875a7a21e81e81c9b10f10f10f40f40e221e21c443c43c43c438d6cdb6db6db6dc9c2bf352b998d93b80f446070381c0e2d2c1c0e0860860d5cdb6db93857e6757331b26700cba3870a394728e51d3569628e61cc3b0728e51c18730e61c6a66db6db6db857e6757331b266012890e1c90f21d68e90f81e43c8790f21c48790f21e4386db6db6db937e6157331b266010ce2d2c1c5a3838069e6db6dc9c2bf3527998d933804ef0700d2cdb6dc2bf33a7998d92b00367006db6e4df9853ccc6c9580166cfd20eb3b488b33483c83c83ac8cb1b407c83c83c07c078907907120f20f20eaef483c8391920f20f20e9c90790736407c83c83c83b1641db6db6db6db937e6a57331b14277022e
def U88 := Z9 W E3 8 0x22731d2749d2749d2749e2f49d278bcc731e27a3cc731d2749d276db6db6df9a19d5c6c994049338670ce3c0ceb770670ceb6706785e19c33c2f0cf0be4386784f0be13c2785f09e1786784f21c33c8790eb234875a4873606790f21c6ee90edb6db6db726fcbeae66364ec044b9c338675b183386744e89eb033ac7d0c1a2e0671b99b6db6db6e4df9715ccc6c998042f38675b7833a2f0ce8bd17adac19d178675b3833c3433a2745e19d17a2705e89d1786745e89c33ad3cb1b06745f81d5eec0f450ce89c6dec0edb6db6db726fcd49e66364ec044b9c338670ce19d6c60ce19e1386784eb17067579a1836b36db6db6dbf3d3527998d933008b6719d6c619e346789c2f89e2f19e2f89e2f19e2f5a5962683c67c1f146789c6cec1db6db6db7e674f331b265015fce19c338675b18338670ce19c1782f05e0bd61e1a02f860d8cdb6db6db726fcbe9e66364cc024f9c6789c6789d6168c8c1af9b6db6db7e5c4f331b25500ad
def h24 := Z9 W E3 8 0x22f5cdb13e2f45eb9763571ec4f8be17adec8bd17adcd0bf13a2f36a2fc4f0bf13e2fc5e117a2f5af9686c4f8bf07abfd89d17e0f1c5b07b6db6db6dc9bf352b998d943010de706700ce0ce0ceb93033833833833a7019c19d6ee0670675b7819c19d09d09d09c9a0ce84e84e167e49019c19d5f61c39b6db6db6db937e7a6a57331b27701f3ce8bc33ae4c19c3a19d6ee0ce8bc33a2f45eb6b0670ce19d1786745e8bef113a2f45e033a2f44e0bd13a2f45f5a19d178670ce8bd13a2f0ce8bd6b659d907b9033a2f0ce19d138e0c83db6db6db6e4df99d5ccc6c9d80abb3867019c33ce0670ce19c338679c84f09c06784e19d66e320671a36db6db6dbf3d33ab998d933009bdc5970e59d678be2f5b5b274be2f5bfa2fc9f27cbd6ae599b0f8bd678bf0f1bfb0f6db6db6df99d5ccc6c9d405773867019c338674d0ce19ca382f05e0bc3394728e51c87b6db6db6dc93f33ab998d933008be70ce0338675b183386784f09e13a68670ceb2f430c8b830671bd9b6db6db6df99d715ccc6c99804d71d2749d2731cc749db6db6db7e6b6757332550096
def O51 := Z9 W E3 8 0x18730e61e43aeed21e4398760f21e83d0790e61cc398730f61e43c8760fc1e43987e0e61ec3987b0e61ec3c8791f21f83b07e0f21f83b6db6db6dc9bf2b998d8993b010761e43b07c0e61e43b0730e61cc398790f21d83b076db6db6db937e4f331b132660103af8a78a78af0af5d9a2d5d7a29e2be29e2bc2bc2bd74e8a78a70afc2782fc370d5cfa29e29e2bf09f0bf09e29c2bc5d0af8a78a78a78af8af114f84e15e15f11f14f14f15f11eb07453857e07e13c478e7d11edb6db6db6dc9b8b52ba3198d94b8182e70af0670af0670af0670af0670af0670af0af5d1819c19c19c2bc19c2bc2be780ce15e0ce85e0cf06c1ab97033833a17833a1783383385385785780670af0a70670a70af0af8e833857833833857853833853857833857847833847ac80ce15e0ce0ce81e0ce14e39b047b6db6db6db726e2ceae8c663650e078d5e99d33a6715e2bd7464cf4dc6ae3c99e17a674ce99d53a6715ebab0af54ea9d57aa74cea3d33a8f15e99c57e0f4cea3c72e51edb6db6db6e2ceae8c663650c03f99c338670ce19c338670ce1bc338670de89e1b0d5bf83386744e89c338670ce51c3386729e51ca38670ce19ca3a276db6db6db71686757461b27601d1ce0ce0ce15e0ce15e15eba3033857833857833857833833833833c1b06adcc0ce0ce15e0ce85e0ce85e0ce14e15e0ce15e14e0ce14e15e0ce15e14e0ce14e0cf10e0ce0ce15f10eb03443c2a0cf80e0ce14e393443b6db6db6db726e2d49e8c663650e062f9c3386715e19c33c361ab6b0670ce19c33c2f0ce29c338a715e19c578a715e19c578a70cea1c3388f0cea1e2a19f0386714e38f2876db6db6db71674f46331b2760209
def s81 := Z9 W E3 8 0x671a70671a71a75ed819c19c19c1bc19c1bc19c1bc19c19c19c19c1bc19c1bc19c1bc1bd79e06706706f0670a70a71a70a7634e029c2bc19c19c19c29c29c19c69e11d7860670a784783419c19c19c29c61db6db6db6db9376714f46331b28702fbce19c3386f0ce19c378670ce19c339672cebcb0670ce1bc338a70ce69c3386714e2bc338670ce49c338670cf11e1a19c3386714e61db6db6db6dd1c53d18cc6c9d8082aa70df19f53aa75e9a33c6f8cf1bd5386f5e7a33c678cf1be33c6f54ea9e33ca76e6278cea9d17c4f89f19f53e875dfb1386fd0fa1db6db6db6e4df9d95ccc6ca18082338670ce1bc3386f0ce19c3786f5e58338670ce1bc3386f14ea9c3386714e29d5386754e19c338a70ce19c278a7360670de19c33a2750edb6db6db726fce8ae66364ec042b9c3386f0cea9c33aa754ebcb0670de19c378670de19c3386f0ce1bc538a754e19c5397113a2f0ce29d1386788e19d53c475dda23c3433a2750edb6db6db726fcec9e66364ec04599c6739c671bc6719c6f19c6729ca719ea789e2f19c6731ca719d478d19e27a1db6db6db7e744f331b2650151a1ca1ca1e21d786887887287287287a87a875df8a1e21ca1ca1cc1e21e21ec1e41e21e21ca1ca1ca1ca1ea1ca1e21e21ca1ca1ea1cc1ec1e21ca1ec1ca1ea1ca1ea1ca1ea1e21e23e21ec1ca1ea1ca1ea1cc1ec1e21ec1db6db6db6db93715746331b1328703288872872875dda21cc1cc1e41ca1e21ca1cc1ca1ca1ca1ca1e21e21ca1ca1cc1cc1db6db6db6db93714f46331b132770178
def M44 := Z9 W E3 8 0xbfb450014f8381c6db6dc9c2bf2ba21996933804aca014d836db70afc9e88665a4ac00d508f08e60e09ebf3423c23c23c23c23c27c27afbd08f08f08e60f60e60e0ec23d83c23d83d839f211ec1e11e13e11ec1e11f81f81cf860e60f08f08f20f20f08f08e60f60e60f60e60e60e9a423d83c23c23c27c23c23f03c23983983d83b6db6db6db726e2ae8c88663650e06b93c13c13d7d604f3073073072e1839839838f0c1c13cc1d81d81c7860e21e60e60e60e60e0c1c13d81cc1db6db6db6db93714f4644331b27701c188e13d8384f5f5a23c4760fc1d8387623f0788f13e27fa447e0f11e27b0760f11e83d07c0ec1f83b07e0ec1d83b5223c4f88f11e27c4760ec1f83b6db6db6dc9bf2ba2198d93b011acf09ec1d83b073c60e13c27da30709ec1d07b0760ec1d83809e13d83b6db6db6dc9bf27a2198d93300a0433cd38d3af8c34e34e34e0debdf433c37c33c37c33c338d3c33c33c37c33c37c33c37c37af5d0cf0cf0ce34e34e34ee69c453c33c33c338d3857c33cd3cc3af1d30e34f14e0df09f0cf30f30edb6db6db6dc9bb38aba3198d94b816a671a70670671a70671a706706706f06f5ed819c1bc19c1bc19c19c19c19c19c1bc19c1bc19c1bc1bd7a60670670670a71a70670a71a70671a70670670670670670670a706712733019c1bc19c19c19c19c19c19c29c61db6db6db6db9374715746331b2870323
def z68 := Z9 W E3 8 0x12724ec1b30724e49c12724e49d28c07305c49d83b0760edb6db6db726ae74665a364cc02311893a4e93b00c87b04c93e0f83b6db6db69e74665a364aa0179826038db6dc9ab9e9d199692b00336db69e7a74665a48a0085816603896e4636db6e4df95d10cc7c6c99c022f00c4b336db6fc9e88663e364ac00d38062c6db6e4d5ce8cc7c6c958018f6db4f3a331f1b2450042
def h28 := Z9 W E3 8 0x19c19c19c19c1bc19c19c19d89c19d89c19c1bc19c1bc19c1bc19c1bc19c19d89c19c1bc1bd87606706706f06722706706706706706706762706762706706762722706706706706706706706f06706f06784f0674278476db6db6db6e4dc55d2918cc6ca1c0c8f38670ce19c378670ce19d9386764e19c378670de19c378670de49c3386724e19c3386764e19d939270ce19e238670ce19f83867e0e89e23b6db6db6dc9bf2ba5198d93b010fc1e20f619a425046178c0e607303981cc0e66181c41e607603b01ccc303981c181cc0e62b181cc0e607107883d80ec07303981c41ec07303981cc0e6070f1b6db6db6db6e4dc55d1910ccb46ca2009b60fa1304615a03d81d81d81d98c0e41ec0f80f80ecc20f607607313981c83d81c83f01d81d81d81d81c36db6db6db6e29e8c88665a364ee037303d03d856607607607613a8460f981d03d81d81c303b03988cc0e8a303c81e81ec0ebff207b03b03b03b03971b6db6db6db937e5744332d1b27701d182e07611b08c1b60781f03f03e0730fb03b02d03d7f681f81f03e07c0e1b6db6db6df93d10ccb46c998052b08c4c04c2a301c940e08a36db6e4df95ce8ccb46c99c02c26300c38251b6db7e4f3a332d1b2560076
def d44 := Z9 W E3 8 0xce34e0ce34e0ce0ce34e0ce0ce0de0ce0de0ce0de0ce0de0ce0ce0ce0ce0de0ce0de0ce0de0dec5b0338338338538338338d38338d38338338d3833833833833853833833837833837833c27833833833833833853c23b6db6db6db726eae2ae8c663650e06479c3386754e19d538670de19c378670ce1bc338670ce1bc3386f14e19c338a70cea9c33aa70ce19c538670cf11c33e870cfa1c3386744f11db6db6db6e4df9d55ccc6c9d8087f3833833857833857857cb419c2bc19c2bc19c19c2bc2bc033833833833833c1b06b14c0ce0ce15e0ce85e0ce0ce14e15e0ce14e0ce0ce15e0ce15e0ce0ce15e14e0ce14e0ce11e0ce0ce15e0ce15e0ce0ce81e0ce14e3af047b6db6db6db726e2d2ae8c663650e06739c3386745e19d17a2fcd0ce8bc33b13c19c33a2f45e03386744e8bc33a2784e19d1786745e19c33a2f44e19d896623833a2f0ce8bc3386744e3ab20f6db6db6db937e6957331b2760241ce19c33867019c3386744e19d8861a0671d39b6db6db6e4df9795ccc6c99803ca281c0e00e01d19b6db7270afcd2ae66364ce0123246218046070384c6db6dc9bf34ab998d8a133804d71b6db935e57331b142560053
def N13 := Z9 W E3 8 0x63d8990c04c0e06db1dcdb937e573f332d1b267009b8c4c01b6399b6fc9e7e665a364ac00df8e608c0c3726fcae665a360a2ce00d987e4f332d1b051560041a70a70a70a70af0af635829c29c29c29c29ca9ca9d8ce0a70a70a71270a71270a71270a70a70a70a70a70a70a70a71471470a71270a71470a71271471470a76db6db6db6e5dc55d18ccb46ca1c099a9c538a754ea9d8c614e29c5392714e49c5392714e29c538a714e29c5394714e51c5394714e49ca394714edb6db6db6e2a68c665a364ec036b4e29c538a715e2bd8c614e29c938a744e29c538a714e29c5394728e29d138a744e51ca38a76db6db6db977e57332d1b2760189a729d2729e2729ca729ca729d4729d4729e2751d4729db6db6db7e53332d1b2650104
def K56 := Z9 W E3 8 0x6db69e803e362848a00853000db6dca3f2ba0168d92b002f44e89d92644e89c43191e44ec8722741e83db6db6db6e4df95d00b46c99803b6323227645a27641a4789e476db6db6df93d00b46c95402c322cdb6dc9bf2ba00f8d92b002dedb6fc9e803e3648a00859066db6e4e15f95d00b4958016f6db857e4f402d2450042
def q38 := Z9 W E3 8 0xdb6d3ccc906c50914010b2dc19660c9b0b1b6db728fcae665a36284ce012395e098db6dbf2819968d8a12b00336579b6db9457331f1b14256005bdb6d40cc7c6c50914010b29c19460c9b0b1b6db726fcae805a36284ce012393e0db6dbf27a0168d8a12b002f64f9b6db9357401f1b14256005b
def X62 := Z9 W E3 8 0x1181b6db936457331b142560059cd71636db726ae7a663e284ac00c7b6da79e998f8a1228021667807190e4636db6e4e15f95cccb45099c022720cdb6dc2bf2799968a12b002de638330c8c4a36db6e4e155cccb46c5099c02272fcdb6dc2a799968d8a12b002de5f930d1b6db935733241b14256006b
def K33 := Z9 W E3 8 0x19f66db5a57331f1b245004dae663e360628a00679e667799d61f9807666b99ce64f98066db6db6d3ccc7c6c50954033f6db684f1f1b142450042db6d893ccc6c50914010b6db5b4f331f142450042ce336dad27998f8d9228026cf331f1b031450033
def j43 := Z9 W E3 8 0x6459b6db7e4f331f1b14256005bd1706898590c6db6dc9ab99968f8d8a1338044e8784636db69e665a3e36284ac00cda1e038db6dc9ab9e99968a12b00336db69e7a665a2848a0085a0e68199ee66f87ee01f99b6463a32ccca3301c64746db6db6db9357331f1b14266010dd231b6db934f331f1b14256005c8c67f9b6db574f331f1b142560064
def q39 := Z9 W E3 8 0xd3736db71c9e665a36284ac00b7a6e4c8c6db6e4d5ccca06c5095801af6db4f33281b142450042d2f06958016431b6db726ae665a4436284ce011fa4e0231b6db4f332d221b142560069d27264636db726ae663e36284ac00d7b6da7998f8d8a122802168f80d098c8f0d038db6db937e57331f1b14267009b
def a88 := Z9 W E3 8 0xcfb07e57332d1b03156004cd5734bcd53347cd1733dcb13333ccc706a787f60219a961623194e649858c7b0b1b6db6db6df93cccb46c50998059b4dc131b6db8d4f332d1b142560066cf304c6db6df9a13cb46c50958019b3ac98db6dbf2da799968a12b0031d898ce704c6d4736dbf2d2799968d92b0040671800c3f2799968d818ab002c611a7e0d3b23128db6db938e57332d1b142670093
def C62 := Z9 W E3 8 0x6bd9ae66b39ab66a191415034cc92348cd1b342cc47248cd3332c07fe0239244904c65d9981605816118cab325c1631fc922542c49138db6db6db6dc9bf2b99968d8a13b81106b7834acd77026291b6db726f4ae665a36284ce0135ad6058db6dc9c1ab99968a12b00336b78341c0982c2605438db6db937e4f332d1b1426700a7d2735ac981b6db7a4f332d1b142560074db6e0d3cccb450914010b4fc1a0612402c16358c8c6db6dbf2ba799968d8a1338057d819fe0dabe6db7e5a57332d1b2560073
def O28 := Z9 W E3 8 0x6cd838082e0e36db6e4e15f95ccc906c99c0226099b6db857e4f33241b256005aa714ed9322714e29e70538a714ecc3112d141a2e0a76db6db6db937e5733241b266010ca789ca729ca765fa5088e946db6db6df93ccc906c95402bac6c58070103c8c6db6dc9c442ab99968d9338049d83808166db6e22153cccb46c95801b760c080e0e36db6e4e15f95ccc7c6c99c0202019b6db857e4f331f1b256005a
def q76 := Z9 W E3 8 0x582c01c114043b36db6e15f95d3cccb46c99c02476dc2c6d9898da336bc4c6cd858d93362cd832d2cccf331c1b562bb889e21b97f66db6db6db857e4f332d1b2660166e02199b6db907e4f332d1b2560064b00e02179b6db8d854f332d1b2560070b0b010acdb6dc2bf3427968d92b0036cc008562c6db6e15f96d3cccb495801c768c1884c16070052491b6db726fcae665a4e364ce014bc0291b6db7e4f332d271b2560061
def k41 := Z9 W E3 8 0xddb301c4b7336c45b071b6db726fcae7a663e364ce014f80625999ae22b836db6fc9e7a663e364ac01118e31dba66e788b618e31db6db6db6e4df95cf4cc7c99802cf1db9694a1c8ae31db6db6db7e4f3d331f2550092dcb36db726ae7a74663e4ac00b7b6da79e9d198f92280214c0b1b866df9b760b02c0d054026369c0e0986c6cf82c6cb81c6c792ad87312c0e334cccb02bd88a622197fe4511a8a36db6db6db7270afcae665a364ee03d530580381c0e021fa18db6db93857e4f332d1b26700a1
def r77 := Z9 W E3 8 0x49d2767988e6a4a46db6db6df9a13c7c6c954024738ce338cf138cf138cecef464611bcdb6db6dbf3127998d92a8065ef988e6675811acdb6dbf2da7998f8d92b00446db6b29e663e3648a0085bd651dbcec1e51476db6db6df96d3ccc7c954024f6db5b594f331f2450042db6df9bd6d3c7c914010b38670cf3819c338670ce0338670ce19d9be0ce19c8be6db6db6db937e6457331b2660112
def H87 := Z9 W E3 8 0x31c63b86cc1718730e091e18e31cf0638c718e8c18edb6db6db726fcae7a665a4cc02138ec134a50e48b18e6398e63b6db6db6fc9e7a665a4aa01614e29c538a77099c1e7058538a724e29c9392714e29c53b78c29cb849c53b61cd23342c29c53962c487013cddf375cb4dc14e9c6db6db6db937e57331f1b27601f9a714e29c938a744e29c5392714ed074509068a0d27053b6db6db6dc9bf27998f8d933008ad38a714e29c53c2714e29c0a714e29e71a0614e29e2847f451b6db6db6df95d3ccc7c6c99804969dc0e29d2749e276ff8a729dbf629db0668f99ee6fb9bde29cb0e23d80966ed9ba629db6db6db7e4f331f1b265016a89ca7701a508ee946db6db6e353ccc7c6c954024b6db4f331f1b172450042
def A17 := Z9 W E3 8 0x538a714e49c9392705e29c53814e49dc6e6c5a2849b36db6db6dc43f2799968d933008671b82300d0982c2625038db6db937e57332d1b1526700abb131b6db7e4f332d1b15256005cce1bc3386f0ce19c378670ce1bc3386f0ce1bc3386f0ce29c338670de29cd819c538f03386714e19c3386f88f13c33c4f88e19c33c8788edb6db6db72710fcae66364ec043727127715889c89c0938939b049c49c49c49da3624b981e127891c4e70f849db6db6db6db937e57332d1f1b277016593c2724e49c12724e49c93b45d24249981624f247119c3624edb6db6db6fc9e665a3e364cc024fc4686026151281c689891e46071b6db726fcae7a665a364ce0189189838d0f122c1b6db7e4f3d332d1b2560085
def M97 := Z9 W E3 8 0x5e89d13805e89d1382f05e89d13a2744ee5734bd052c7a88e4f391c89db6db6db6df93cccb4886c99805169c53b95c29c53b4ac4b745068b829db6db6db6e4df95ccc7c6c99803629e2729da4e94259a51b6db6db7e4f331f1b255009ae4f430130a8940e02139181c6db6dc9bf2b9f19968d933805cc6260e02119b6db7e4f3e332d1b2560077a1d43b91c59b18730e0c3909c61cc39e18750ea1d18a1db6db6db6e4df95cf8ccb4998045a3cb2ec461e8721198761e87a1db6db6db7e4f3e332d25500baa70a70a70a70a771f829c29c29c49c49c0938938938538538f029c29c49dc766c7893e45029db6db6db6db93887e57332d1b277019c
def G38 := Z9 W E3 8 0x4639ed18de750edb6db6dbf37ada79692a80446db720fcde9e5a48a00854e14e14ee73053853853b9bc14e14e089c89c053913853853a7029c29dcd60a70a70e85385385385390ad43134c8a053b6db6db6db7271cfcae665a364ee03e14e29c53e60a744e89c0a714f3829c538a7029c538a762133c9414edb6db6db716fcae665a364cc02714e29d13a2714e29c53b99c29c538a714e9469fa284cb36db6db6dc73f2799968d9330089538a77339138a714f3829c538a769d898e8a0d17053b6db6db6dc9bf2b99940d933008653c4e5394e53b4dd284c34a36db6db6fc9e6650364aa015d7817b97c44e44e089c89c1139139b089c0bc0bc89c89d9844e05e44e44e44e6c22722772d9a662c994402f911ca6725889db6db6db6db937e57332d221b27701f9
def V79 := Z9 W E3 8 0xe9b04c6db6e353cccb46c5c958019b6db4f33281b17245004289c2f49e352749d276ff9278bd276d79aa689c9b691e47c549e8749db6db6db7e684f2d1b2650130db73a3d1488f11c9b688f11dbee81f03e07b6acd4f44788e223c4726ba23c0f81edb6db6db6fcb69e665a364cc02cf31be6098db6dbf2ca799968d92b00377439d0651f162789d0f89dcfe89e27c3e2751d476f7a0f51d47c3e276db6db6df96d3cccb499404c79ec58db6dc83f2da7999692b0031cc6f59b6db7e5b594f332d2560063
def Z73 := Z9 W E3 8 0x4c038d6b13dcdb6dc1bf2799968d92b003e53b9bc29e178a7868a784e0bc53c2f14f0be13c2f85e0538a714ee0f0a785f0bc0a785e29e17c2fcd14edbf359c29e178a785f11f0a29e1393cd11e078a76db6db6db7e574f332d1b276024feb33aad17c5ee5f45ee9745ee3f38ace0b45eb6b45edbb356ce933a2d1796bc4ef014cc2b45edb6db6dbf2799968d93a80c0d38a700bc1782f05e0bc538a714ee670a714e29dc0e14edb73abcdb3355d142759b6db6db6e35f93cccb46c998059780c0b131b6db7e4f332d1b17256006e89c2f89e2f29ca729dd4e29e2f29dd4674fa47c529e27273a4783ca76db6db6e353cccb46c99404ca2729dd3694271a51b6db6db8d4f33281b2550092e026f9b6db908d4f332d1b2560064
def G99 := Z9 W E3 8 0xed704a0b0588c6db6dbf27a319968d8a1338046f6b8c81182c8636db6e4d5d18cc7c6c5099c0236c6db6d3d18cc7c6c50958015327767993a2f7639d7675b9cee45ec9cf8c67045ee6322f45ee4338cce2f385c8bd8a645e5d64e8bdb8e6bf917a2f2d98a1602b985e5f7917808cdb6db6db726fcae665a3650c04634e14e029c29dd860a70a7127127024e24e4d0a70a70a70e85385385387429c29dcb60a70a76bd9d960a72838150a76db6db6db6e4df9e95cccb46c9dc078e63afc0582c0e251aee281918db6db93837e57332d1b26700baa764e29dd8614f0d14e49d93b27049c93a2745e29c5387453b84c29d178a745e49d938a745edc335cc83e8a29d1393fcc1d83afac29d17b6db6db6dc9bf2799968d93b010cd38a714e49c93814f09c538a7029c538a73c14e29dcae14e29dade75f853c509f61a0a76db6db6db7e7a4f332d1b266017b
def R15 := Z9 W E3 8 0x58db6db8a7998f8d8a12b002a53853853853a17a17bbdc14e14e14ec4e14ec4e14e85e14ec4e44ec4ec4e089c89c29c29c89d89c29d89c29c1d0a7779829d0bc29d0bc29d89d89d8760a76276273e113853bbacee3053853b03a54c14ec4e84e523303b03b8814e85edb6db6db6dc9bf2ba319968d94381a853c34538a785e29f13a2744f09e178a744f89c53e2714e29ddde14f0bc538a7c4e29f13bb9cedf447c28a788e94f0a7c4f09ca3e88f81c53b6db6db6dbf27a319968d93b011053853bbbc14e14e14e14e44e14e14e14e14e14e3c0a70a71e3b6c943053946d0a0a8ac0a76db6db6db6e4df95d18cc7c6c9dc06469c538a784e89c538a714e29ddae8a24fc29ca2e8a36db6db6dbf27a3198f8d9330083f7380380e0380e0380a26431b6db6e4e15f95d18ccb46c9e0030780a1e6db6dc2bf27a319968d9338037f6f83b6c920c82842302c0b08c4501c6db6db937e5746332d1b1427800df
def e82 := Z9 W E3 8 0x14f0d14e29e178a7a4e49c93927a4e29e93c2785e29c538a778b853d2714f49c53c2f14ef0f3c1d11d42614f49e23e1453c2729ba23d0714edb6db6db6fce29e665a364ec04414e14e14e14ef170538538938538538538f029c29c7814e14ef03283c14e5334281a27029db6db6db6db937e7157331f1b2770191a714e29c938a784e29c538a777f941614f14297a28db6db6db6fce29e663e364cc020fe1e00e0380e0380e029590c6db6db93857e7157332d1b27800c1e02939b6db70afce29e665a364ce00dfe0e0f03248320a104c0b02c23114071b6db6e4df9c55cccb46c509e0037fbfc1282c16231b6db6fce29e665a36284ce011bdfe320460b218db6db937157331f1b14267008d
def a10 := Z9 W E3 8 0xa70a70a70a70a70a766053853913913913853817913853853853853bcdc14e14e14e14e14e95f3cbca1b053c28957053951cdb6db6db6dbf38a7a319968d93b80fed3853bcdc14e14ee5b05385397029c29c29c29c29c7814e14e14e5434282a2b029db6db6db6db93715746331f1b2770177a714e29dcae14e49c538a714e29e2829ca7e8a36db6db6db8a7a3198f8d933007cf979e560520c8009816058162280e36db6dc9b8aba319968d8a13c006c79380160b058db6db714f46332d1b142670087f270695813098940e36db6e4df95cccb46c5099c027b49c131b6db7e4f332d1b142560066a70a70a75270a75270a70a742f42f78f829c29c29d0bc29d49c49d49d49c093893893a93853a9385385385383a14ef1b053a93a93b16c14ea4ea4e7c0a742f0a742f1270a77899e1650750b829d49c29c29d09ca7650750769029d0bdb6db6db6db937e7157332d1b2870350
def e86 := Z9 W E3 8 0x97bd6cc9de7e78f9dee75b993c2f7abb13b2764e4bdea625f89f13b2764e4bd74625f89f13a88cc9de9e7a5897a59d89cb6e2af80b6619897b6db6db6db8a7a319968d9430112d3c361aeab0a714f0bc5392714e49c978a724e29c538a714e4bc538a714e51c53947928a788e29c93956c51c878a76db6db6db8a4f46332d1b27601d3a786c35d5614e29d178a744e29d138a744e8bc538a714e29c538a745e29d238a788e29d23d1453a272ab923a0f14edb6db6db6e2e09e665a364ec03a74e29c538af14e89e1b0d74b8538a744e89e178a714e29c538af14e89c538c714e29caa618e31e2a29e23a2730e29db6db6db6dc5a13d18b46c9d8074e8e28e28f0a428e93423c23c238a38a3954c28e28e21e21e21e28e28e28e28e211e11c51c51ca9e14710f10f6db6db6db6dc56d3d18ccb46c9dc07329c538a751e29d23d170ae8b0a784f09e13e0f14e29c538a77a38538a751e29c53c2748e29c47a4748ea3c53a4784edb6db6db6e2b69e8c665a4ec03ab9c3386786431cfe84f09e139476db6db6db716f5b4f462d26600c9a7053829c14e0a7053bcfc0a7053829c14e0a7053829c14e66029c14e2271138113889c44e0a7113829c14e0a707414e0a779d814e0a707414e0a717014e0a7053829c1d053829c3c4b19e6650f814e95b029ca964280a76db6db6db6db937e715746332d1b2880338
def G82 := Z9 W E3 8 0x39ce739d675bc6f59ce769d8c61bdeee4beb56739d67b1ec7d1d67e1f876db6db6e4df94ccc6c9d404f24e24e24e05e05ef7701789389381271270a0e24e24e05e24e24ea0ea0ea0ea0ea0f1c1276db6db6db6e5e4df95ccc886c9dc0642f05e49c93927141c9392705e49e83d07a0f41e7093b6db6db6dc9bf2999910d9330085e38638f031c31d6818e18e18e1d0c70c70c7507507ca027a43a839281a04874874870c70c70c70c7090edb6db6db6dcbc9c2bf2b998d93b80de61c61c61dc830e30e11e11fa408f08f250340a0ea0e30e30e30eb41871870a0e30e30e3c1871874e0c38c3847a83a83a83b6db6db6db72f26fcae6636284ee03ed93993993897bd9cf633d7c25e64e64ec4ef433c8cefb3b4c64e85ec4e64e3e31bc0c9cc9c4bc4bd89d89cc9d8be3271f04bd8ae12f0f589d87e627370c9c4bd44e32712f12f4b5989cb762b580be61b97ee12f0139b6db6db6db93715746332d1b2970315a73270a73270a712f0a70a73270a76270a79328c763829c29d0bc29c49cc9cc9c093853893897853893853853993853993853897853897853b13853b13893993853897983853887c4a14ec0e14e24e567183983afcc14e25edb6db6db6dc9b8a7a319968d9438198d3897853897853897853853c1b06baec14e14f05e14e25e14f05e14e24e14e14e25e14e25e24e25e25e029c49c29c29c29c29c4bc4bc053897853897897cb429c29c29c51c29c29c4bc29c4bc51e250a78470a71272b1851c43c29db6db6db6db71574f46332d1b2870347
def y91 := Z9 W E3 8 0x7cd9f2e907a07907907140f20e2a483c83c83d03d039d0649079079076db6db6db6e4df95ccc6c50309dc0547e4cc40540643236db6e4de95ccc6c503099c0243e4c068db6db937e4f331b140c2670072db6dbd27998d8a0612b0026f38f38738f38738738738f3873877877be2c1ce1ce1de1ce1ce1ce3ce2ce6ce1ce2ce2cf1e4b8f870739338738d3c78c6f01a70e70af87439cc9c59c39c79c71d740e71c71c70e70af0e73471675875876db6db6db6e5e4dc55d18cc6ca5c0bc79c738e71ce3bc738e71ce59cb3cf2b8f7f0e74ce39c739a76358d38e715f1d1cec9cb38e71ce71c73cc71ced1cb3d87b0edb6db6db726e2a68c663650c03d3ce79c73be0c39c738e73ce59cb796f7bf8739672de1bcb39a79e319c097bdec4be5a59c739e738ef41ce71dee67b789796770ee1db6db6db6e5e4df95ccc6ca18080f38e70ce19c738671ce19c3386f0ce19c3386f0ce1bc338a714e1d14e29c9a29d5921c3386718e31c63cc718f31c63cc788e19e43c876db6db6db937e7c57331b276020e
def P41 := Z9 W E3 8 0xfbb43113a2744e7889c690cb444e89d13a276499f6686044efab60744f81f03ce607c0e1b6db6db6e4df93d00cc6c99805fb41c0c8b0e06db6df9e93d00cc6c95801e3ecd41e83b23d03e83d07a0f41e83d076db6db6db937e5740221b26600dec8b36db726fc9e8044364ac00b721df5690f21d7243c875c643a43c877d3a43c87121db6db6db6e4e15f95d00cc998042f838c833e8c1b6db93857e4f4033256007aa1df4689e876db6db6e4df95d009c95401fb6db937e4f40272450042
def U17 := Z9 W E3 8 0x3f5c64651918348608606db6dc9bd2ba0198d8a1338053feb8c8646539f9e034049858db6db937e4f40331b1426700b7c8c9f1a2606db6de93d00cc6c5095801dbf3cca340fc0f81f03e076db6db6db935740221b1426600b2c9f36db7269e804436284ac00b70c04c0e250583426326c007036db6e524df95d00cc6c99c02ee83bf0c89d13befd41d13a27c1e89c3a89f07d075a617d113e0f44f83d13a2764b913d077dbb0a113e0f44f41e83d077d7a83d0744e89f07d07c1f83f7113d07c1f83c36db6db6dc9bf2ba0198d93b013bfdd8682c0e06479481c0db6db937e7a5740331b26700a7
def C34 := Z9 W E3 8 0x197e6db6e4d3ccc9c6c50958016f0e30e30ee41871877fb861c23c23dfe618708f08f1875119767f5861c61c61c61c61c029c30e30e6c08f08f7e582c6db6db6db6e524df95ccc6c509dc07928750efef08f6598c3828c61d43b6db6db6dca3d2b998d8a1330065e1cc3bfbc61e43c8765b9fcec218730e243827c61cc3c8790e4c0e36db6db6dc9bf28198d8a133009c47b2bd88c3d0e09b30f43b6db6db6f4a06636284aa014dfce6232cc001a36db6e524d5ccc886c5099c023f2bc04636db726a0664436284ac00d3fbe7eda81e81c25a07a07a0772503c07b2ad40f40efd3503d03d038a07a07a075a503d03825cfcb503c07d03d03d039b1b6db6db6db937e5740331b1427701f1
def u38 := Z9 W E3 8 0x3e8c38db6dc9bf2799938a12b0031c05d11e238d223c47141e83ae36db6db6dc9c2ab99910a133006271b6db93854f332214256005384e61e01e30f21e01684f23e13c27665a13c27801a13c2784ea7f18784f09e13c2709b8c3c4788f11e13c476db6db6db938557331b1427601bc8f11f00708f30ecc318730e0c3987740998c39876db6db6db938257331b142660100c3987803a43b31cfff610c3c87097a43b6db6db6dc9c2a7998d8a1330070c7b2fd88c3d0e12b50edb6db6dc127998d8a12a804e7ff998684f09e13c2784f09e13c276db6db6db935733271b1426600d3
def M21 := Z9 W E3 8 0x81d9b6db1895ccc6c914013b12b998d808a28019e779b6db93654f331b14256005b817a23c472a44788e303e076c6db6db6db93573e33221426600c4b1b6db934f3e3322142560054ce19c33cc70ce19c33c09c19c338670ce31d9a60cf21e0460cf21e03690e19c638c788e19e43bebd11db6db6db6e4e15f95ccc509d806ab38670ce19c33b33d01f405d0c88efab36db6db6dc9c2bf27998a133006fd0780fa83d07a0f41e83d077d3a83d075c6db6db6db937e5733271426600e7
def q53 := Z9 W E3 8 0x104f0118db6dc9a919910d8a12b0035415d05306202c1988db6db935733221f1b14267009bafe6db6d3ccc887c6c50958016a09e6db6e595ccc7c6c5095801736db52331f1b142450042823a0b04340dd03e07c0f81f03e07c0f6db6db6db936557331b1426600e0cef264636db726c4ae6636284ac00d79de89e2789e2789e07e89db6db6db6257331b1425500a9
def S62 := Z9 W E3 8 0x1a5e83d9a0e82b99ee83ba0de32f81568178c820d60e3f3c0ed6325a36db6db6dc9a799910d8a133009f679808c6db6e4da13c886c5095801a73bc23038399b6e4d8d3ccc6c5095801d24d3ccc6c500855800f33ac04636db726b69e6644284ac00d39ce8c0e0ce6db935a4f33221b2560071ce30024d3ccc886c0c558014a0be829868068db6db96935733221b14267008a
def D88 := Z9 W E3 8 0x109b424d07f607699b03c0f831a0b6685a07c12d03f03e07c0f81f03998d81c15ec0f0333906077f5b03c0fc0f81d2afd30c0f81cede727a6076db6db6db935733221b14276022984b808636db6e664d5ccc886c5099c01da31b6db935733211b142560056c4681a06e847988210e10c6db6dc9aba799910d8a1338058c608c0e1166db936357331b14256006f9357331b1402156003ccff460708336dc9ad2b99910d92b0038e7d80935733221b03156004f
def X43 := Z9 W E3 8 0x34dd8847d0e0b311f43b6db6db7169e6636284aa013b0b740f69da07e07c0f81f03e076db6d848599b6e4d5cccac6c50998036f4dcdb6dc9a799958d8a12b002dede076dbc0e1b9357331b1408166006fa07855a14ea0780fa07a07032348d01f01f40f40f01b503d03d03d03ad281c4ca0780fa07a07a077dba81e81e81d6940f40e9c6db6db6db6e4df95ccc886c509dc081a1460643234acc40098068db6db937a5733221b1426700ae8518347d0170d1f661a071b6db726fc9e664436284ce015fa4e00d1b6db7a4f33221b142560069
def y22 := Z9 W E3 8 0x23e87671b128723e87a1c19e6e870e870f49e6636062aa016b21c47c35d25867847c87861847b50d21e83c2ed03e4388f90f21e47c8790f21e83c8706184797243c8790f23e83c876db6db6db938e57331b1427601d98f11e23e17e11e23c47b11a7611e23c4788f869817e11e23c08f11e23e71b6db6db6e4e2d5ccc6c50998053a789f13c4edb6db6dc9c7ab998a12a803bc7d0f0bf44f0cb44f13c4f0c750f13c4f13c4e0bb11e3b23c8f23c4f23b6db6db716ae6636284ca0275a6e09918a8db6dc5ab99940d8a12b003b49c4f49db6db6db8f8b573314255006f8f11f0bf34fd0b761243c8705b847c876db6db6db938e4f331b1426600e0
def S32 := Z9 W E3 8 0xdb6de9a13c5044914010a784f87ba23c47111da9e837a1e6c204f09f11e2399058db6db6db726fcb69e66284cc022b3c4f675a1dec413e476db6db6de96d3ccc50954026e1de0071b6db937e4f331d14256006adb6de93ccc7450914010a784f87382784f88f11e7223c4788ed4b41ac4c0e61223c4788e223c476c88f11e23836cdb68a438cdb6dc9bf2d27998d93300c7cf13e47673b124713e4791e4791c1ae6d290df36db6f4b49e66364aa01bd1e23e1be90f21da8e833b0921dc87121e43834cdb721c390e1b6e438937e4f331b03166011d
def m69 := Z9 W E3 8 0x22360071b6db937e4f331411256006adb6de93ccc5044914010a1e43e226887a216a0f41e838881a8390f21e4c16507a0edb6db6db726fcd09e36284cc023310721e87c3fd83a1f83b6db6db6f4d09e36284aa014110704c6db6df9a19d3c6c50958019e20e0231b6db93685d4f1b14256006adb6da1713c6c50914010a1fe0151b6db937e684f1411256006a
def n61 := Z9 W E3 8 0xdb6de93ccc9450914010b6db834f331f1424500428f11f0bf355d13361243c87121c1ce11e23e43c8726071b6db6db6e4e353ccc6c50998045b4dc04636e25e6e4d3ccca86c5095801d24d3ccc6c502455800f224e589a2466a9a0f60223e0718981c260b1b6db726fcd09e6636284ce01cb6166798446c0df36db6f4d09e6636284ac01116161181b6db935d4f331b142560069
def M58 := Z9 W E3 8 0x479876b79a0e8298730e61cc3c56c23c1e630e61c18730e61cf047b6db6db6dc9bd27998d8a133009c6389ed6b455d0a6389edb6db6dc9c1a7998a12a804e6db7269e664a2848a008543a8711ea1e14668fa8861cc3830ea1c1de30e61d43a877dd838db6db6db6fcf49e6636284cc02611f0bf50f14b451ccf7449d11350ec3c50cc3d0f0f750e66704ec0eb30e78c3d0f0e750efd73e4cdb6db6dbd27998d8a13280c56858db6dc3bd27998d8a12b002e44ec689868db6dbd27998f8d8a12b003a4f13e27e89da14c713db6db6db837a4f3314255009b
def y56 := Z9 W E3 8 0x212e04c2613038db6db937e5733301b14267008e8f08f8bb823c23c443c43c30d10f10f10ea58876b3a12658da21f045130b10f10f10e221e21e21e21d2b10e10f047847c43c4387621e21cb910f10f173443c439708c071b6db6db6db937e574f331b14277028c8f11e24388f11f4ad032c5d21f0823e43c8790e10b08f90f21e43c878b79b6db6db6de95d3ccc6c50998053a784f8b782784f88f11e722384f88f11e23c4788f11cf1ac68438981c88f11e23888f11db223c470839b6d148b59b6db937e5a57331b26601ba9e27c8f23b3fd2389f23c8e10336948b39b6db7a5a57331b25500cc8f11f167390f21e43b57d083487721c48707f9b6e438721c36db90e24df95ccc6c0c598046ba1d9f6a1c8fa1c1f6743d0ef4ae6636062aa01238730f15f454d14f48789ba439876b99ab690f0a741fd12b445d21cc398730f027402c243c3ed21ccd609f81ee30e3c30e1d90f0eb4872e3f6cfbf3e5c6c6db6db6db937e4f331b14276024d
def d71 := Z9 W E3 8 0x451c23261a0260d1b6db726f4ae663e36284ce012d3c27c50c13c27c65c8c8c98638c718edb6db6db72706f4ae66284cc01b913f01c6db6e4de95ccc9450958019e2761c6db6e4e0d5ccc7c5095801922731cc713e2b689e2789daee89e278c5a2789cc731e4791e27a1db6db6db938357331426501268aba2789db6db6db93573325142550074c38c38c3c60c30e11e11e023c61e2fe84d861c61c61c61c045c30e30e3c1871875a0c38c38f061c23c23c4c071b6db6db6db99937e57331b1427701d4c388f11e047c25c61cc380898c3987061cc39e08f6db6db6db937d57331b142660104
def g30 := Z9 W E3 8 0x241c0d8dda41e03e41e41d3920f20f20e0346c3a03e03e41e41e03690790733da41e41d3920edb6db6db6dc9c2bf2b99910d93b80cde870360d01719dc1c6db6dc9c2bf2799910d933804e5878d9a35e8c3a2f68b1a47c36d23dede6bfa47c2bd09f2d0d23d506b0f61e056809848f91e673051c1273fec7cb0e9d91e9d91e5d7f19f8e7cf9d8db6db6db726fcae66362850c047587187011e11f153047847847847847c2aca2348c30e30e061c61d6830e1230c38c38f061c61c61c7830e30e9c08f08f7e181c6db6db6db6e4df9e95ccc6c509dc080f0e23e2be8bba29e11f1ab08f30ed7b468d19f342cb3f08f30e61cc3c66ce48c78c388f11e66f050c11f1871e3fdc0c39871e392f0c388f11efdf3e6cdb6db6db726f4ae6636284ec04831e23e944788f11a708f08d84788f023db6db6db6e4e315ccc6c50998037f6db726ae665236284ac009b14b01a23218058db6db93877a57331b142670091
def o55 := Z9 W E3 8 0x1c0231b6db938d4f33271b2560061b00128db6dc9bf3427938d92b0032f0b04606db6e4df9993ccc6c95801a6c8c6db6e4df96d3ccc9c9580172396163100a2291b6db726fcae664e48364ce012388db6dbf279993920d92b002b470d41e839a0d41e83d07141ca941e83d07c0edb6db6db726fcae7c664e4cc01ed9fc151b6db937e4f3e33272560065
def w95 := Z9 W E3 8 0x47ec1c6cd81a3c1c6db6dc9c2bf2799938d933804c7001c6db6e09f93ccc9c6c958018683c7cd1ef47ad1e750781f41db4ea0e95a0f41f03d071e473cd975075a50756507666072e507a0f41e83c08d0030a0f41e839a2c6e70a0f41e38e5a6e5077236db6db6dc9bf2b99938d93b012dc78c4c1a07000e36db6e4df9e95ccc9c6c99c024781c0038db6db99937e5733271b2670076c452070381c52070290431b6db726fcae9e664e364ce015f1e3477cda30723b60e0723966c98382c8eb83901f3ffc23a63438dc611c30d270c8db6db6db726fc9e664e364cc02d9c0071b6db7e7a4f33271b2560061
def V35 := Z9 W E3 8 0x538a714e5a29e43614f2170a714e29cf053c8790e242690edb6db6db7270afcd09e364cc023d61609079b6db857e68674f1b256006db0700946db6e4df9a1813c6c95801aa505641e0db6dc9c2bf37b42792b0037edb70afcdece9e48a00854e29c53968a714f09e13b642784e0538a714e053b6ac29e3a6359a28db6db6db7270afcb69e664cc028120f20347fd20f40f20f20e9c9079076cfa41e41e41e81e41e41c483c839a4d20f20e9c9076db6db6db6e4e15f95ccc9c6c9dc064e3f616070681c0038db6db93827e5733271b267009a
def l74 := Z9 W E3 8 0xce19c338670ce19e3f66cda1831c63848e6c336db6db6dc2c13f27998d933007ae719c6f19c6f19c671bc6749c676c98670bd278d19cc719c6731e00e91e346737582966db6db6e09f93ccc6c99405a738670ce19c33c78cd83430638c7051cd7e6db6db6db857e7a4f331b26600eace19c338e8670cedb7067917a1911e23888e6bb36db6db6dc9c83f27998d933007ef001c6db6e4df93cccb06c958018738670ce19c74338670cf3819c338670db30678efa1911e23888e6b736db6db6dc9c6c2a7998d933009fc62d2c1c911898daf0b23b600d663579b6db7270afcd09e66364ce01adc2c0381b6db937e604f331b2560069
def w68 := Z9 W E3 8 0x4c73e496d2574c7929a49e923a48689e9d89e5d89f13dee66e3a27bb240e8fba27c6fcb5f44f543a63cc7815a026113e279bdc6df055cdb6db6db7270afcae663650c04259c19c780ce0ce0ce0ce0cf23f033833833833863833c80c92367c18e18e18e18e18e0db66db6db6db6e4e1609f95ccc6c9dc063f386f0ce19c378670de19c3386f0df23b0670de19c378670ce49c3a19c939b033b65c19c178670ce31c7819c63ad03386f0ce31e01e0ce19cde60a99b6db6db6e4e09f95ccc6c9d808f33833833833806706791b819c19c19c19c19e3e6491b0e0c70c7018e18e6d736db6db6db7270afcf4ae66364ee02cb9c19c780ce0ce1d06706706706706706700ce0ce0cf24b033c7bc0ce18e18e18e0da66db6db6db6e664e15f95ccc6c9dc060f81c06cf431b6db7270afcae6660364ce01039c19c19c3a0ce0ce0ce019c19c3a0ce0ce5c0670670670674a83383397019c19d2a0cedbf033c7acb4f033c189261419e11e11c423833c23c23a3419cd966db6db6db6e4e15f95d3ccc6c9dc097f38f03387647e91d83386791b833c8cc19cb819e4560ce31db866dd8339b23fe8f3833c6ed227487c19c638c718f027402c223c82c19cdde363829e6db6db6db93857e4f331b276023a
def Z94 := Z9 W E3 8 0x49ecdb6dc9ab9f1d998f92b002e6db69e7c76663e48a00854728e51c27c9cd11e239471e1470e947a8e51ea3d47f488f13e23c4f28ee53507a0f41f03d07725070338a38f0a3a99c51ea3947a8f51c44789f11e27d07355a83ab1b6db6db6e4df95cf8cc6c9d809ce8e13ca394728e3a51ca3947b409e13dc9e829300c628e51ca394728e02784f353858db6db6db726fc9e7c66364cc02e3ce739ce37c9ad33cce73c99d53d4e77f68e379cee4b58f63e8fa39aad1c736db6db726fcae7c664ea02899c6739c671bc6719ca79318a729cef60be346719cc77238c731d478d19cd4e8e19b6db6db937e4f3e332650159a1d43c98c49c93824e49c93a8750e49d43a876db6db6db937e573e3c3326600f4bd270bd27a1e87a1db6db6db7e4f3e3c332550094
def Q84 := Z9 W E3 8 0x94d8b0625b81bfc2c0e36db6e4df95cf8cc7c6c99c029abf896606fb36db6fc9e7c663e364ac00f38730e61c47ca4d21e4398711f41e83ca3d21c4798730e61ec3d87121e43d07383a839871e187943a43c8f30f23db6db6db6e4df95cf8cc889d8072f0e23c47ca2d0530e61cc3811e70318730e61e50611e61db6db6db6e4df93cf8cc889980462516c0f81f03e0704c93fa07c0f6db6db6db93573e3b332226600ca93d9b6db934f3e3b3322256005ca1d43ca0d27f18737f9439876db6db6db937e573e331f26600c08f93db1187a1cdf6a1db6db6db7e4f3e331f255009c
def e67 := Z9 W E3 8 0x19c338670cf3819c338670cedfb0670ce19c339e2270ce89d13d60670ce0bc33c11d0c52468673899b6db6db6e4df9895ccc6c998067f3cadc338ce33ace338cedfb24e93c4f2b30ce338cf93a8ea3c10d83cabc338ce33e0e70f28edb6db6dbf312b998d93280bfe719e2719d478c43db6db6db8d6257331b255009393a4e93a4e47d0f43b6db6db6fcd0c4ae364aa012f1e93a4e93a4f43d0e93b6db6db6fcdac4ae664aa01419c338670cedfb0670ce19c338670ce89d1386781b83382f861c2cdb6db6db726fcca9e66364cc02692a350381b40f40f40e76f503c07d03d038a07a073dfa81c5494fa03e03e81e81e81e81e81e066a07a07a07a07383a81e81e81c78db6db6db6dc9bf2b9f19910d93b810769dac0f7694da05e381838db6db937e4f3e33221b26700af
def n11 := Z9 W E3 8 0xde736db726fcdeb69e444ac00b72712712712702f02f96b849c0bc49c49c49c49c49c093893cb2c05e24e24e05f0631cbd120691c1276db6db6db6e5a4df95ccc886c9dc06ce4e49c1782f24e49c93805e49c9392796381792782fa0a72b490693849db6db6db6e4df948cc886c9980522f02f967889c89c113913cb2d04e44f04e44f05b1c9d224a7d287113c88a269089db6db6db6db937e5733221f1b2770176bd13a2700bc17a2705f057414e46a24a6d283227a236db6db6dbf2799910f8d9330084d38a7963853c14c71f451b6db6db6e59f95ccc7c6c99802c69e2729e09e9438da51b6db6db7e52331f1b255009ace19c33c2f0cf2bf4365760cf0bc33c2f0ce19e5560ce19e17a270cf09e1386785e89e1786744f0bc1786781f03e0960cf0bc179343382f81e71740f6db6db6db937e6557331b2760240
def Q54 := Z9 W E3 8 0x380c04636db7269e6644362e4ac00d3782f05e0bc02f05e0bc17b7fc0bc17c1ec7434160a259505edb6db6db726fcd09e44364cc0249782f05e0bdbf605e0be701782f05e0bc1782f00bc17d602f05e0be0ee828563417c14e7e6db0365e66db6e4df98d3ccc6c998064e784f09e13d84f013c27c1cd056c27b6d84f0c2786c2786e0ae4df93ccc6c0859804125d6074337dc150e41bc0e76068b1b6db726fcb69e6644364ce0193be68c0db6dc9aca799910d92b003343e5c621e43c8790f12df10f21e43c87b7bc0d82c690f21e43db6db6db6e4df96d3ccc8899804a77ac231b6db935b594f33222560066
def S28 := Z9 W E3 8 0xbc1782fa0f41c02f05e0bc17d07a0f41e83c6d076db6db6db938d5733221b2660100be43c8700bc1782f05e0bc17c8790f21e43cac876db6db6db937e6857221b2660100bc1782f05f380bc17ce02f05e0bc1782f05e0bcf01782f05e01782fac05e0be11e82a9234179d4cdb606cc4cdb6dc9bf31ab998d93300d6cf09e13c2784f613c04f8459b09e1b613c309e1b613c3705726fcae6636042cc01fd21c8790f90f21c48721e43e43c878d90e43c87b6db6db6dc9bf2dab9991133007d49c93cc1c0be60605e49c93b97c49cd86c00be5f605e49c7849dc269679c1605f2f71272e12705f1bb429d07f4bbd2e702f3b98e9e0ada546949a4e69358939b1b6db6db6e4df93ccc886c9d80986f05e49c93824e49c1792724e49dcae05e49e146829d2d241a4e1276db6db6db7e7a4f33221b266013abc1782f05e01782f05e0bdc0e05e0be5fe829d1d050ac682f6db6db6db938d4f33221b2660124
def w61 := Z9 W E3 8 0xce339ce338de338ce33a5e3394e7893a5e338ce338ce63c8f1a33a4f83b6db6db726fc9e662c4ca02773374cbd32b4c8d30b42f85ef7b398d49dd8ec10be17cb6c7c9699c2e85f2c342f6e2a4ca6b46fd0af427d0bd3be3bb8ece0afa54e94ba4ee937a93bb1b6db6db6e4df95ccc886ca18090e4e24e049c0bc0be66602f507127127127127024e24e05e24e24ea0ea0ea0ea0ea0f1c1276db6db6db6e6e4df95ccc886c9dc06424e0be8392724e01792724e0bc93d07a0f41e83ce1276db6db6db937e5633221b266010e93893802f02f98380bc0bc49c49c0938939b049c49c49c7824e24e24e3c12712772d80bc49e1565100bcec6890348e093b6db6db6db726fcf4ae6644364ee03e72712702f02f024e24e24e24e049c49c7824e24f3270938938f049d09c49c49c0be1363afa240d23824edb6db6db6dccc9bf2b99910d93b80dd538a7029c539e0a714e29e12e3ada28345c14edb6db6db726fcae6642364cc01ed7817817802f02f02f02f98f80bc0bc0bc0bc017817817817cc6c05e05e05e05ee0f017817caac05e05e5c02f02f98b80bc0bcb9093017817c0aa24c3c05e75740a0ac340bdb6db6db6db937e574f33221b2770295
def n86 := Z9 W E3 8 0x61e43a0fc0e61e43e0730e61cc398790f21f03e076db6db6db937e4f331b1826601038cf1bc37cd5c1bc3786f0df3534678df19e37c678ce4bc97ca75e2f05278cf43e27c678df13f1b34b4d0d13e27c2f0df43e87b6db6db6dc9c4bf2b998d94300fae70de19c3386f0ce1bc338670de1be69e0ce1bc3386f0ce19c5392f0ce29c9786725e19c538670ce29c338a7360670de19c278670ce49c87b6db6db6dc9c33f2b998d93b0110670de19c3786f9a78338670de19c378670de19c3786714e29c978a71e0f012725e19c5382f0ce1be23c3668e99f833c4788f0d0ce49e83b6db6db6dc9c4bf27998d93b010c6719ce719c6f19c671bc6729c6769c6729d274bc6729c6719cc791e346749d876db6db6e19f93ccc6c99405470e61cc3c879a3a43c8730e83e43d077250790e61f07987b0e61ec3987b0f21e47c8791f41f07c87c1e61f07987b0e61ec3987b0f21e47c8791f41f07c87c1edb6db6db726fcae66362c4ec04b38790e83cc981cc398730e61e43c87c0f81cc398730e61e43c87c0f81db6db6db6e4df93ccc6c58998050f9ce739c6f99fa6799ce74be67a9df32799ce7b1ec7b1e671bf0fc3db6db6db937e573316275012e
def J12 := Z9 W E3 8 0x30709e13c7427b0760ec1c742784f60ec1c2784f013c27c31cc1d83b6db6db6dc7c5bf2b998d933009de70de19c3786f9bb83386f0ce1bc3386f0ce1bc3386773783386f24f36f06705e49e1a19c338670ce1be23cd7c19e23c30d11e1a19cfce0b39b6db6db6e4e39f93ccc6c9d8089738de338de338de338de938cee670ce17a4f1a3389e338cf23c2fd23c68ce7e3058cdb6db6dc5bf27998d93280afd0744e89d13cdbc89e13a2744f09e17c2744f0bd13a271e227735a13c2f84f0bd13c2f44f0be83a27a0f41e17644f41e839f5d41e83cdad41dc8db6db686cd9cdc9bf2b99958d93b012044e0bd1382f44e89d13a2773381782f44e89e16ea21f4c3405edb6db6db726fc9e6656364cc02553ca394728e51ca3ba507c0f41e83d0728e51ca3d07a0edb6db6db726fcae8466364cc022941d23a4748ed23c4748e91e23b88e91da47a0e91e83d07859923d07a0ee83a47691dc47711da47691da47713c507741dc9bf2b998d840bb00df61cc398790f35f48790e61d07c87a0f81e4398730e61ec398790f23e43d0790f83cc38f0c3d8730f61cc3d8790f23e43c8fa0f83e43e0f6db6db6db937e57331b182760217
def h56 := Z9 W E3 8 0x36db7a594f331d24500428cf1bc37ce5d1d9c78379743786f0df37b4678df1bc06f73ba33c6f85f37346785f0be3386f0df19e37c4f9b1a27c4f86da3386f3fb82e66db6db6db938e7e57331b286021cce1bc3780ce1bc3386f0df3a19c378670de19c3786f9bb83386f0ce1bc37de0670ce1bc3386f0cee731272686773583382f0ce19c3386f0ce1bc27ce4c19c3786709f0d70670ce7f305bcdb6db6db72716fcae66364ec056721c2784f9c90f21e439e04f90f41e839e48790e13c27890f21e1a690f21db6db6db6e4e3df95ccc6c998053f7ce2c378de37cddd33ccf37ce1d3834cf17e4f33cdfc37c9f27c33d338de7ef05acdb6db6dc5bf2b998d93a80afe719c6f19c671bc6761e2719c6719c6751d4f13c6719c6761d476db6db6e362d5ccc6c99404870705e0bc9392724e3a49c9392724e01792760ec1d07b076db6db6db918b7e57331b266011aa714e29dcce14e89d13814e29c74538a714f0cb1fad144a660a76db6db6db8b7e5733281b2660130
def B68 := Z9 W E3 8 0x2f05f3bb42784e01782f84f09e13ba0d2e34e8c6416611b6db6db6e4df96d653ccc9980452f0bc2f89dbd69cfb11b6db6db7a5b594f33255009a9d9943a8750e5aa1c1b248d9d7a48a1d43b9fd2df607c0e143b6db6db6dc9bf37ada7999330094e96379c1b6db7e7a6f5b4f33256006b8c0d73d836db72720fcde9e664ac00df3a74e8d8441f81f038c0e83d078b107e07c0edb6db6db726fcb69e663a4cc01e939f06db6df9e96d3ccc74958017e73e0071b6db937e594f331d256006a
def U90 := Z9 W E3 8 0x638c79ed8638c788f11e23ba3d2eb130398418e31c0c718ed831e23860cdb6db6db726fcb29e66364cc02958e27c8edf36218e6398f2385fcdb6db6dbd2ca7998d92a805d4f4d8441f81d07a0f0e20fc0f81e1e6c0f81f038c0f81e7303b6db6db6dc9bf27998e8d933009443bc071b6db7e7a4f331d1b2560067d395f3cb34ed3cf1d3bf15f5ad3b4ec7ba2c57cb9d3b74eacc7dab4edb6db6dc9bf2da79993a8098d3a4f3bb05e5394e5794e5395e5394e47d0e53b7bd3b34e9d43ca94edb6db6dbf3d2da7999328098538a714e5a29e13c27029dd0e14f3c34ebd146db6db6db93907e5b4f3326600f3b231b6db937e5b4f332c256005c
def B26 := Z9 W E3 8 0x4a593f306db6df9e9bda13c6c95801b6327e68c907a876db6db6df9bd9d3c6c95402227e66db6e4df9bd753c6c95801736db7e6f5c4f1b24500429f5907e12206c0f81c60741e83c5883f03e076db6db6db937e684f1b1126600f487f836db6fcf4d09e36224ac00bf2384f9f1923a4f48e93e23c8cd11e7be88f9448e91d07ba4d11e5dec0e8136079ebb03f1123a4749e91d27c47905a23c3ec91f23e47181cffec0e18b36db6db6dc9bf2da7998d93b012148e91d23cf6c13c27a4709edf7203d3d351123a4748f0f704f09e91d2383fd830e6db6db6db7e7a5b4f331b2660167
def H55 := Z9 W E3 8 0xa0db0883f03c47d81f03e07083d0787107e07c0f81f03ce6076db6db6db937e4f331b11266012888d80e36db6fcf49e6636224ac00cfa72be82669d2fa078afa058afad69da769e43e88ba8069f7b87b569db6db6db937e684f1b2750131a70be2729e80e29caf29ca72bca729d8788988f29e7fe9f59879529db6db6db7e7a684f1b265013089c2f49d27a039278d49e436887a279fda8783d27a1f15276db6db6df9a19d3c6c994044af05e0bc17805e0bc17d01c0bc1782f885a7ee828965417c15b6db6db6e4df9a1753c6c99804924e93c41d3f3525236db6db6fcd0b89e364aa01233ff22744e89cb513896194a89d13cfed3f7432426c0f81c6076db6db6db937e6f684f1b2660129
def v12 := Z9 W E3 8 0x3804636db7271a9e6658364ac00c31e23e86e74fa866c248790e243866c23c47c8790e4c0e36db6db6dc9c6a7998d8b933008b74db108fa1c32e23e876db6db6e2d3ccc6c5c9540277a6c04636e85e6e4d3ccca86c5c95801d24d3ccc6c5c2455800f22744f42722745e89d17a2f5b5913a2f05f42302f86a2744e8bd13a2f45ee9722745e0be5f644e8bd17844e89e44e895913a04d81e83ec0f4544e89d016c0e19336db6db6dc9bf3427998d93b0131de0be13c2784eb6302f84e0bc17c2784f09dbfe84f09c449c80f506d84403831e6db6db6db7e7a684f331b2660163bc1782f05eb6302f05e0bc1782f05e01782fac05e0be246828d23417c150066db6db6db937e5d4f331b2660158
def Z75 := Z9 W E3 8 0x4f09e13d84f0e25e82b613db6c2786d84f0dc15c9bf27998d848b3006c61cc3d15d21dd5e97fb0861cc3890e1ab18730e61cc3ce18790f21c981c6db6db6db937e4f331b17266014b8f701b1187a1c34e61e876db6db6de93ccc6c5c954029ace37d13cb3a5eeab0df44b25f5ab3aceb3d10d43b68f5ab3a08c1a336db6db7271a9e66364ea02639c2f89c67753a278d19c6751e86e13c6751e346740f833e6db6db6e362d3ccc6c994043ef05e0bc17805e0bc1782f75381782fa19a0a81b4142b1a0bdb6db6c0da239b938d4f332a1b26601369e13d84f0e85e82b613db613c36c2786e0ae4e353ccc6c24598032b38670ce3a19dd460cf43f43223c47111d02e6db6db6db93908d4f331b26600f2
def T26 := Z9 W E3 8 0x538a714e89c17a2714e29c53844e29c6914b51036e6db6db6db877e7a4f331b2660107a714e29c93927109c538a78a3a8de14f1441da28349c14edb6db6db6fcf49e663e364cc02378e31c639e04f09e13c278b28e6a37a0a31c63c50c31c63809e83736db6db6dc1bf3d27998d933009b7227e038db6dbf3d2799928d92b00364c113b20ccdb6dc1bf27998f8d92b003a670de19c3786f9bb83386f0ce1bc37d19c19c3786f019c33bacc19c3782fa3183386f05f30302f868670ce19c33c8cd11e8b60cf22b44789ba23c3433a0bc1b336db6db6dc9c6bf27998d93b0130671bc6719c2f89c67703a278d19c6731e8ae31c6751e3467415835e6db6db6e35e93ccc6c99404b6f05e0bc1782f00bc1782f05ee6702f05f380bc1782f899a0a82741469380bdb6db6c0da2f9b937e4f332a1b266016a
def o79 := Z9 W E3 8 0x1a72bda74bd6fe2be93669da76bcaf69d2f69daf69da7a3e8fc3f0f69da76db6db6e4df9a15c6c9d404fef88f11c02f05e0bc1782f05f11e23c4788f2b11db6db6db6e4df9a1755c6c99804034e57b4ed3c5f17b4ed3b5e57b4ed3b4ed7b4ec795f30f61f87b1ed3b6db6db726fcb6ae664ea0263e7a47a906a35a8a65bde77639d6e9a9a616a15a82e5bde75be4868b1a7ce9e796f42583866db6db6e4df93ccc6ca1405df38e71ce03386f0ce19c378670de19c738677618338a714e4d0cee13227868670ce39c3386f0ce31e2be18f48b0670de13e1a19d08e0df9b6db6db6e4df9e93ccc6c9d808631c638c71d18e31c638c73c09e13c27bafc2ca43a0a31c63818e31e2b609e84336db6db6dc9c1bf27998d93300aff22ae038db6dc9bf2799928d92b00366fa3386f1be6ee1bc6f983a8fea3d9c16a13a8261be46e8a9a29ea3b86f9f1a7961bd07e0dd9b6db6db7e7a4f331b275017f
def t59 := Z9 W E3 8 0x670de19c3786f9d0ce1bc3386f0de0338670de19c378670de1bef03386f0ce1bc3780ce19c3386f90f4bb0670df21e63e0ce19c338670cf13e23c4f0cf13e23c4f0ce19e43c476db6db6db938d7e57331b2760293be83d0700bc17d07a0f3941c1782fa0f41e83d075ca0edb6db6a252dcdc9bf2b99950d9330092cf741c5076db741c36e8386e83b937e57331b0916600a7b38df38b2ceb3ade37aceb7ace978df4af25eb3aceb3c9f27aceb3e1f87b6db6db7271aae66364ea027f782f05f41e83805e0bc1782fa0f41e83d078da0edb6db6a252acdc9c6ab99950d93300894f09e13dd07141db6e8386dd070dd077271aae6636122cc017513a2744e8bd13a2f45f9a89d17c87a51913a2745e89d13a2745e89d17a2fbc44e8bd13a2f45e113a2f90f31b22745e89d17a2f089d13c8790e89f07c87c1e89d13a27c1f21f07b6db6db6dc9bf342b998d93b014b5e0bc1782f05f21e43890f21eb243c8790f21d7243c876db6db6db937e5d57331b2660113
def n63 := Z9 W E3 8 0x9946f0b2326433838db6db93837e57331f1b267009cc71e0c70e8c718e31e638c798f31ef06384fa45a23c4f88f13e23c4718eecb48736487a6ba43c8790f41c638c7268c718f31e63c63d11e27c4790e8634876db6db6db93837e57331b2760250a43a8387283d07a0f81e83d078c5a83d07141e83ae5076db6db6db937e5733251b2660114e73ce39e99e1ce39cb396f2de0379671ce79cd3d32c39cd386f9958979671ce79cb396f1ce59e49e8c38b396742f83a66db6db6db99937e57331b28601e0ce39c338671ce19c738670ce1bc3780ce1bc338670de19c378670ce19c538670de19e64e0ce19c338670ce31e3060ceb40ce1bc3386742d839e6db6db6db937e7d57331b276022ca714e29c53a2f45e0538a724ec9c5392724e89d178a714ec9c53b2714e8bc53cc9c29d178a745e49c53c92d17f22714e89d0ae60e89dc829d17b6db6db6dc9bf2b99980d93b0116cce1be9864ce9bd3780df37b2674de1be97e8ed2cc99d37a6745eebb06f991917adcc99d37a2fa6d29d49f2674de99d33c91d17b2674de99d37e47a6b5692e4ce9bd0a60e59b6db6db6e4df95d3ccc6ca180a27386f0ce1bc3386f0de03386f0ce1bc3780ce19c3786f9d0ce19c17c270cee0f0675b783386f84f0d0ce19d23c5dc13c338670de19c37a4786867427838e6db6db6db7e7a574f331b276024e
def t75 := Z9 W E3 8 0x6719c6719c6729ca719e2719c6731cc719d4719d8789db6db6db7e7a56331b2650103ce1bc3386f0df3a19c378670ce1bc3386f0ce19c3786f019c3386f0ce19c3386f0cf4f706784e19c338670ce19c378670de19c27c6ac19c33a1dc1db36db6db6dc9c63f2b998d93b0120d38a7089c538a714e29c538a78d390e61a0a76db6db6db937e5733291b26600f3a70a70a70a7014e14e44e44f47f0539139139138538538538538f089c29c348d19242270eb9b6db6db6db93877e7a57331b2770198a725e29c978a714e29c978a71e0a724e4bc5392f24e4bc9392714e29c978a714e3c24e4bc938a724e29c97c87a1f21e4392724e49e43d0f6db6db6db93877e57331b276021ca70a7014e14f47b0538538938939b029c29e33ea6f829d0de850348e053b6db6db6db726fcf4ae663e364ee02b78e18e18e18e031c31c31c7809e09f4770278278278278594e32494df063863863c66c18e18e4d04f4359b6db6db6db93837e7a57331b27701bda398981c0e465c038db6db937e7a5733251b267009c
def w64 := Z9 W E3 8 0x546d507534d4c7524d39b6def873b4d35b4cecb9f6deaa729bd25f46ddb7a78c88307acdb6db6dc9bf2b998d94a80b673cf2a06039cf39672de5bea2e1ce59cb786f8e9671ce79cd3d44c39cd386f99b8979671ce79ce3d42c39ce3ac758e1bcb3a1fc1e736db6db6dcdc9bf2b998d9430104739cf4ff1ceb3ade37ceace73b4e37cccc97ace73acf63d8fa3acfc3f0edb6db6dc9bf2b198d93a809e49c9392744e8be83a2724ec9c939270e92744e89c93b2724ec9c9387493ab113a2f44e8bc93b07a0f41e83a2760fc1d83b07e0ec1f83b6db6d99950f3726fcae6664364ec04454728e51d23a4fa0e91ca3b28e51d94748e91ca3b07a0f41e83a4760ed83947651d947651da47691d9476d1c3076c1dc9bf2b998d838bb00db61cc3d90c3a8751f21e47a8730ec1e43d0741ea1cc3b8730e61ec398750ea1d83c870f18c3b8730ee1cc3d8730f61d43a8f50ea3d83b9243b91b6db6db6e4df95ccc6c689d808a79cf950301ce1be91ea61a9060de1bc37d3ec1bcba39dd9e0df32f53cd4ef53ace172e6c1bc7386f929a3668d7a9cea6d837a743786f43d83be6db6db6db937e7a57331b286022ace19c3786fa7f8338670ce19c338a70ce29c538670ce19c338c70ce31c638670ce19cc3a276db6db6db9b7e7a57331b2760188
def R84 := Z9 W E3 8 0x2a76a07a07a07a07a07a07a0772503d0383940f40f40f80f40f40eb4a07a071e503d038a07a07a07a07140f40eaca076db6db6db6e4df95d18cc9c6c9dc07a381c0e07001636db6e4df93d18cc9c6c99c022287287a998a1e21ea5e88788f887287a87287a8788788f287a87287771a21e81ea4ea0788788788f287a87287287287a87a87110f10e50f50f50ed5287a87a078870fd8a1c5c287a8788788f88788f287a87a875e143d43d439f281d85887471b6db6db6db937e5746331b14287036a8f08fa95823ca1ca1c143943943b90a1c23ca1ddb608f2872872876a14394382870fb8a1ca1c143943970a1ca1c7850edb6db6db6dc9bd2ba3198d8a13b80f6d0e50f52b443943943c43943bb7d52360910e50e50e50e221ca1ca1da850e1f3143943c43c439439438f0a1ca1c7846038db6db6db6dc9bf27a3198d8a13b80fa47a8750f21d43bb5d8490ea1d43c8750ea1c2870f7943c8750ea1cf143b6db6db6dbd27a3198d8a13300a4548d80f80f80f80f80f80e301ddb680fc07c0772603e03e03a5701f01f01f01f01c603e03b3301f01f01c603e03b51b6db6db6db93574633221b1427701e3ed719128098218db6db934f4633221b142670090
def W84 := Z9 W E3 8 0x6719c6719c6729ca719e2719c6731cc719d4719d8789db6db6db7e7a54331b2650103a714e29c53a2f14e29c93b2714e49c938a714e29d938a764e29c3a29d5829d178a745e49c53d07a0e29c53a27e0ec1d83f0714fc1db6db6db6e4df95cccbc6c9d8081a2722722702faa9a09e09c89ea9e227a2782782f227a27227227227a27a27104f04e44f44f44eec227a2722717089dde682782f22782f227a27a275e113d13d139f089e81e81e81ea4e827a07a074b9889e89e81d126a07a07d1154d6113d13b6db6db6db726fcae8c66443650e06d313817913913817913913913913802f22722736113913913913bbbc05e44e44e44e3c2272271e548d02a5bc44e88f4882a4b089db6db6db6db937e4f4633221b277020993893893893817817d52c05e24e24e24e24e049c49c7824e24eac12712702f1271275075075075075078e093b6db6db6db73126fcae6644364ee039f2705f41c9392700bc9392705e49e83d07a0f41e7093b6db6db6dc9bf2a19910d93300876794706707419c19c19c19ea8606784f06784f06706706794706794706784f067947147775819e13e41ea7e06790790706706784f067947147147147947947108e0ce0cf28e0cf28f20e88b423b6db6db6db7270afcae8c663650e05ad9c19c19c3a0ce0ce0ce0ce0ce0ce0ce0ceee7033d4ed060338338a38a388470670674439b6db6db6db93857e4f46331b277018d
def s17 := Z9 W E3 8 0xeff19128098218db6db93714f33221b142670090d9eaee6ce9beae68df99db3d5acd9fb3e67cded9fb3b6777da37d55d8bf33f275679b3f676ce9bea8ea9bb33a6fe8e98b367ece8a7083cdb6db6db726fcae8c663652c042f9c59c59c033833837837d5bc0ce0ce0ce0de0ce0de0ce2ce2cf5670338b38338b38b3af019c59c59cf80ce0de0ce2ce0ce0ce0ce24e24e46833bbcc0ce0ce0ce0de0ce2ce0ce0ce0ce28f5330a3aa80ce0de0ce0ce0ce9870338b3a28c20b36db6db6db726fcf4ae8c663650e06c9672cf56f06f8ea672ced9cb3b674ce9bcb3b672cec9ddee0df55322fa6a6764eacb1676ce59d33d50d52f647a6a6768e9831676ce89f081cdb6db6db726fc9e8c663650c04419c378670ce1bc338672ce19cb38670de19cb386724e49c33bbbd09e1a19c3386f0ce59c33947a958a386748f0d0ce19d2fe0ce59d1361019b6db6db6df9e93d18cc6c9d8087f9cf38e75e0e71cf5670e73ce59cb796fab18739672de1bcb38e73ce69eab61ce69c37d53c4bcb38e73ce59cb78e72ceb1d639672ce89707fcdb6db6db73126fcae663650c044b9c738670ce19c3786faaf8338670ce19c338670ce29c538670ce19c338670ce31c638670ce19cc3a276db6db6db987e7a57331b27601a9e739eabe39d675bc6f9d59ce769c6faa592f59ce759ec7b1f4759f87e1db6db6db937e54331b275013c
def s99 := Z9 W E3 8 0x670670670e833833833833833833833833bc3c0cf597033833c1818e18e019c19e11d1566db6db6db6e4e15f9c53ccc6c9dc063641e41eb2e90790790790790772483c8383920f20f20f20eb49079071e483e03c83c838907907907907120f20e9c9076db6db6db6e4df9c55ccc9c6c9dc07a381c0e07000e36db6e4df9c53ccc9c6c99c02230e30f58f0c3cc38c3cc38c3c43d62d10f11f10f10f11e30f30e30ef0b443c83d60d10f11e30f30f20f10e30e30e30f30f30e061e61e61daa30f30f10f10f20f10e21f0c387830f30e30f30f30ebc1879879873e443c47c43c47c83b0b10e8e36db6db6db726fce2ae66362850e06d387187030e30e30ee418708f08fac3823c23c61de0608f1871871875a0c38c3818710d861c61c0c38c38f061c61c7830edb6db6db6dc9bd38ab998d8a13b80f761c61eb0e187187887887187783aafe887187c1061c61c0c38c3b5061e21c42e1871871871871e0c38c38f221e21c8c071b6db6db6db937e714f331b1427701f3c398711f21cc3bbfd21cc3e10c398730e0c3c871098c398730e7861e43b6db6db6dbd38a7998d8a13300a4d03d03d5fd40f40f40f40e281de06a07a0772503c07d03d03a5681e81e81e81e81c503d03b3281e81e81c503d03ad1b6db6db6db93715733221b1427701e3
def U64 := Z9 W E3 8 0x538a714e29d178a714e49d938a724e49c538a714ec9c53b2714e1d14eac14e8bc53a2f24e29e83d0714e29d13f0760ec1f838a7e0edb6db6db726fcae6662364ec040dce39eb6e1ceb9c73ae70df1d4ce99d378e75ce39d53bc7c1beb4e54ebcf0e75ce8be9a99c73a67acfab1658ea370e75cf91e9a99d17e1139b6db6db6e4df9c53ccc6ca18087f38e70ce39c3386f0ce19c378670ce1bc338e70ce29c5386778b83386f0ce39e13c343386718f5870c70ce19d4660ce39d23c3433a2ec22336db6db6dbf3d38a7998d93b010fc9c49c49eb5e12792712702fad3a09e09e09e0bc49e49c49c49c49e49e49c093c93c93bb049e49e09e09c49c3c12778d849e49e49d7824f24f24e7c82782f12782f127907907907ac1a41d45e12792782790790745ba41e41f244d33824f24edb6db6db6dc9bf38ab99910d94381b449c49c49c49c0bc0beb5602f127127127127024e24e3c12712756093893817893893a83a83a83a83a83c7049db6db6db6db9a937e5733221b27701cf9382fa0e49c93805e49c9382f24f41e83d07a0f3849db6db6db6e4df954cc886c998043a4e24e24e05e05e24e24e24e24e049c49cd824e05e24e24e24ef170938938f049c49c7805e24f57f28ac24f02a2cd120691c1276db6db6db6e4df9c53ccc886c9dc08233c6383383a0ce0ce0cf18e0cf18e0ce0cf59f033c27833c27833833833c27833c63863bc4c0cf09f10f59b033c43833c27833c63c43833863863863c63c6380678c70678c7847067887457a11db6db6db6db93857e7157331b28702d6
def p66 := Z9 W E3 8 0x2bb6695a07e07c0f81f038c0f81c607c0ee8db6db6db726ae664436284cc01dba4e0231b6db934f33221b142560069b9eba65cf5cf2e7dceb9d37d6ed1bf33e67cdeb9f73ae7791a37d6cda9d7ae5cfb9f17e675ce9beb46ac9b63a8fcb9f73e674de8cb08ccdb6db6db726fce2ae663652c042f9c39c39c033873873d72c0ce1ce0ce1ce1cebc0670e70e73e033833837837d6dc0ce0ce0ce0de0ce0de0ce0de0ce1ce0ce0ce0ce14e14e46833bc6c0ce0de0ce1ce0ce0ce0ce0ce0ce18f58f063a680ce0de0cea3b033873833833a31c22f36db6db6db726fcf4e2ae663650e06c9ce79c73af0738e7ae58739e72ce5bcb7d71c39cb396f0de59c739e734f5bf0e734e1beb5e25e59c739e72ce5bc7396758eb1cb396746184566db6db6db9a937e57331b2860225ce39c338670ce1bc37d70c19c338670ce19c3386714e29c338670ce19c3386718e31c338670ce61d13b6db6db6dcd3f3d2b998d93b00d4f39cf5c31ceb3ade37ceace73b4e37d6ac97ace73acf63d8fa3acfc3f0edb6db6dc9bf2a998d93a809e6719c6719c6729ca719e2719c6731cc719d4719d8789db6db6db7e7a55331b2650103
def P76 := Z9 W E3 8 0x49c9392705f5fb42784e49c93927a4f49c42784e49c7849dcb684f0bc93c2f24f41e83d07aefa13d07a0e7bf507a0fa45a6e127a4edb6db6db726fcae6644364ec040d2705e49c9392700bc9392724ee5702f24f5db414f76920d27093b6db6db6dc9bf2799910d933009950e50f50e50f10f5f3443c47943943943d43943d43d43d7bc50f10f11e50e50ef33443943d43d03c43c43943d43943943943d43d438287887887287a87a87050f40f10e24b14387850f50e50f50f50edc287a8788788f88788f287a87a875e143d43d03a4b10e8e36db6db6db726e2ae8c66362850e075543c43943943943d79d10ef2f143e0850e50e50e221ca1ca1c091c50e50e50e50e5c2878878872872871e1438580e36db6db6db726e29e8c6636284ee03c18730f5eb18790f5e748791f21cc3bcad21e83d77d41e4398730e61ec3d87121e43d0790e2431871e187b0f21e47c8791f41d8b21d38db6db6db726fcae6636284ec04191e23ebc611ed2b18730ee823f18730e0c39873c6db6db6db937a57331b1426600fdc3987af1a43bc9d5db610c3987121c47630e61e43c8726071b6db6db6e4df93ccc6c50998048a3da4ec461e8711b987a1db6db6db7a4f331b1425500a6
def u58 := Z9 W E3 8 0x2ce3e0b3d86c2ce6e0b3cb38b3837d84d0cf0df0cf0df0cf0de2cf2ce2ce5e0b3cb38b3cb3cb3bf219e1bc59e59c59de8686786f927b03a19e1bc59e59e0be19e19e1bc59e59c59e51e51d346947afba51d48e16796786706f9474c9859e59d1d61319b6db6db6db937e715746331b2970382ce2ce2ce019c19c59c59db80ce2ce0ce0ce0de0df60f0338378338378338338338b38b380670671671675e0338b38338b38b3d85c0ce0ce0ce0ce0ce14e16833bcec0ce0ce0ce0ce0ce0ce0ce0ce28eaa0338378338338b38338338338338b3a39c25f36db6db6db726f4e2ae8c663650e070f9c738e7019c3386f0df60b0670ce19c378670de19c3386714e29c9a19dcb60ce19c338670ce31ebd618eb40ce1bc3386747184b66db6db6db937e7a57331b2760201ce2ce0ce2ce2cf60f0338b38338b38338378338378338378338b38338b38338b38338b38b39f019c1bc19c59c19c19de7e06706f127b01819c1bc19c59c0be0d06706706f0671670670670674cf851ebe6067521819c59e11e0d0670674c7819c59d1be12b9b6db6db6db937e714f46331b2870398ce59c338670de19c3386f0ce19cb38670ce59cb3d82c19c3386f0ce29c33bcdc19c338a7868670ce19ca38670ce19cb3c47868670ce19cb3a36c25336db6db6dbd38a7a3198d93b011ee71bc6719c6f19c6729ca719dcae89e346719cc7af18c719d478d19d1ae1279b6db6db7e7a4f331b265014b89c89c89c0bec06827227227227227a27a27aff889e09c89c89c89c89e89e89c113c13c13913d13d1382272270f089de76227a27a276e113d13c13c17913c17913d13d13af089e89c89e81e81c89e89e09e81e81c89e89e81d1a6a07a07d1154d6113d13b6db6db6db726e2ae8c66443650e071f7913913d7ec05e44e44e44e00bc89c89c113913913bcdc44e44e5c22702f2272272271e113913c0a44e8cf4882a4b089db6db6db6db93714f4633221b27701f1
def t38 := Z9 W E3 8 0xc70c70c70cf0c70cf0c78c70c78c70c78c70c70c7447847c53149f3831d11f11d11f11d11f11c31c31c23de9e8470c788747da21ec76887c5031e11d11c31c33c31c33c31e31c31e31c31e31e31c223e23a23e23c43a3cd10e26f36db6db6db726e2b69e8c663650e068720f826093d7603887c83887887c83c83c83c83e03e03c83c83c8389079074e483b6db6db6db726e29e8c663a364ee02e9672ce59cb3c672ce59cb79672cec9c97cb69b3cf167c4ec9d93b2f2ce59ca7bd2c4bcb3d8cd62f14f9696725ec9db6db6db6e4dc56d3d18cca18073e8e28e28e4d1471471472e4238a3c49224edc28ea0ea0e6cc075071471477a3a11e11c0a3b6db6db6db726e2deb69e8c664ee032310f826093ab603847c43c43888708f08f887887887887c07c076db6db6db6e4dc56d3d18cc749dc04ef9c79c39c79c39c39c39c79c39c3bc3bec4e0e70e70ef0e70e71673676059e3c972ad60e726726f0e70e71e71a7b11839c69c69c39c2bc39cc9c59c39c79c99c9bc39c99c71c39c99c39cd1c59d1de1339b6db6db6db9893715746331b29702f2e71ce39c738ef1ce3bc738e72ce59e795cab1873a674de39c739a734e39c578e764e59c738e738e39e638e768e59ec3d876db6db6db93715446331b28601e8a70a70a70a712f0a70a70a70a70a79328caad829c29c29c49cc9c29c49c49c29c29c89d89c29c29cc9c29cc9c29cc9c29cc9c29c4bc29c4bc29d89c29d89c49c29cc1c49c29c29d81c29d09ec1cc1cc1ec1c29ec1db6db6db6db93715746332f1b2870314
def C10 := Z9 W E3 8 0x1672ce59d3386f8ec768a62ce59cb79672ce4bdeae0de59c37a6725f2d2ce59cb3d472cf91d33d479696747f84ee6db6db6db9371704f331b28601cda70a70a70af0a70af0af5d1829c2bc29c2bc29c2bc29c29c29c0be0d8368560a70a70af42742f42742f0a70a70af0a70af0af7a9829c2bc29c2bc29c2bc2bc053857a13a17853853c43853853a3ed10f657443c2a14f80e84e14e8f744389ccdb6db6db6dc9b8b427a3198d94381b4c83e0982507d80e21f20f20f20f20e043c43e41e41e41e41f01f01e41e41e3920edb6db6db6dc9b8a7a3198d8893b80ba59cb39670df64f06f2ce59cb79672cec9c97cb69b4171670dec9d93b2f2ce59cb3d472cf64b590d51e5a59f83b276db6db6db9371684f461b28601cfce19c338670ce1bc33a2786c3681e0ce19d13a270ce89e1786728e19c33d91c51c2786728f0d0cf41d13b6db6db6db8b433a7a30d93b00d8e70670670e83383383397019c19ec8e0678320ca01819d09d09cd884f08f08f08e211f01db6db6db6db93716f684f461b277018fce19e190c9fda13c2728e51e83b6db6db6db8b7b3a7a30d9330064c7c43e09824fbd80f10f10e221c23c23e21e21e21e21f01f01db6db6db6db9371684f461b112770137
def r28 := Z9 W E3 8 0xe70e70e70ef0ef01ce1de1ce1de1ce1de1df67b073877873a33837c3b0ed31c1ce8ce8de1ce1de8ce8de8df677073877873857bd8c0de1ce15eba7073877857c3b67359bc1ce1de0de8ce1ce1cf18e1ce1ce1de1ce1df18f0ea6b66b073877e23a33a42c28336db6db6db726e2ae9e8c663652e0737ce39c738e71de39c738ef1ce99c37c763b4b30e74ce39c738af0de39c578e70de99c738e798e39c738e7c8e99e47c8f6db6db6db938a5746331b28601ddb39672ce99c37c763b4b31672ce59cb79672ce99cb396f2ce4bc379670de99c979672ce59ea3967c8e99cb3967a1f43db6db6db6e4dc5c15ccc6ca18077a9c29c29c2bc29c2bc2be5a14e15e14e15e14e14e15e14e14e14e15e14e15e15f3c0a70a79078360da53829c29c2bd09d0bc29c29c29c2bc29c2bc2bc05385785385785385785385785780a70af42742f0a70a78870a70a788f88788f0a70a78874270a788f88788f6db6db6db6e4dc5a15d18cc6ca1c0ec2ce59cb386f5d58379672ce59cb79672ce1bcb396f2cec9c97cb69b49f1670dec9d939672ce59ea396789f13cb3967e0ec9db6db6db6e4dc5a15d186ca1807b2ce59cb39678ce59cb39672de59cb39672ce5bcb3b2725f2da6d25c59f13b2764e59cb394f25e59e27c4f29e59c97b276db6db6db93715b57463328601def39e71df6631e73ced9ec26addaae6a498f3a6fb2f9b39e77b39ebe5ef8f3d96d6530ef56d9b39e71dea4b1e7b1fac6e1de9a736748384fe6db6db6db93714f46331b2960220e71ce39d3386f8ec768a61ce99d378e71ce2bdeb60de39c57c747386f4ce39c73cc71cf31e3a39f23a6748184f66db6db6db938a4f46331b28601cc
def m46 := Z9 W E3 6 0x5a4d79ed0eb3facce9df79ec56ecf61f575d57b547d79f37f677c79ed65f3af3aedd3bd5beeceaaf29cca4f5e79de9e726add9d2361479b6db6db6e4dc55d18cc6ca9808579c79d80e71e70e70ef0efb47839c39c3bc39c3bc39c39c79c59cd9c39c59c59e3c972b9e0e72670e70e71e71a7b45839c69c69c39c2bc39cc9c59c39c79c39c3bc39c39c71c39c39c39cd1c59d22e1459b6db6db6db9a93715746331b29702f2e71ce39c738ef1ce3bc738e72ce59e795cae3873a674de39c739a734e39c578e764e59c738e738e39e638e768e59ec3d876db6db6db93715546331b28601e8a70a70a70a712f0a70a70a70a70a79328cadf829c29c29c49cc9c29c49cc9c29c29c29c49c89c29cc9c29cc9c29cc9c29cc9c29c4bc29c4bc29d89c29d89c49c29cc1c29c29c29d81c89c49f81cc1cc1f81c29f81db6db6db6db9371574633311b2870314e71e70e71e70e70e70e70ef0ef01ce1ce1ce3ce2ce6ce1ce2ce2cf1e4b94d30739338738738f38d3da0c1ce34e34e1ce15e1ce64e2ce1ce3ce1ce1de1ce1ce38e1ce1ce1ce68e2ce9130a1cdb6db6db6dccc9b8aba3198d94b8164d385385385389789780a70a70a70a70a79328ca65829c29c29c49cc9c29c49c29c49c4bc29c49c29c29cc9c29cc9c29cc9c29cc9c29c4bc29c4bc29d89c29d89c49c29cc1c29c49c29d81c29c49d21e30712759029c4bdb6db6db6db9371574633301b2870323
def X : List (List (List (O6 × Nat))) := [[Y50, n64, k18, k25, R33, b14, N64, d78, I52, N71, u21, r41, i80, B79, N70, v77],
 [U44, I55, f46, p29, T75, x73, C81, k15, L52, G50, N62, r34, W67, p21, p15, i37],
 [y76, s49, O80, i41, Z43, Q99, g93, w27, U82, v44, r49, D98, K86, L23, s37, Q27],
 [f13, O33, N46, R87, d75, h11, b77, Y80, N34, x91, f30, W66, N55, S38, n29, n94],
 [G37, q59, H78, B13, U97, W85, D85, u85, Q26, g10, o46, p39, A21, t47, l53, u30],
 [w18, z83, A14, P16, I65, l77, t52, n17, l86, e26, W73, U88, h24, O51, s81, M44],
 [z68, h28, d44, N13, K56, q38, X62, K33, j43, q39, a88, C62, O28, q76, k41, r77],
 [H87, A17, M97, G38, V79, Z73, G99, R15, e82, a10, e86, G82, y91, P41, U17, C34],
 [u38, M21, q53, S62, D88, X43, y22, S32, m69, n61, M58, y56, d71, g30, o55, w95],
 [V35, l74, w68, Z94, Q84, e67, n11, Q54, S28, w61, n86, J12, h56, B68, U90, B26],
 [H55, v12, Z75, T26, o79, t59, n63, t75, w64, R84, W84, s17, s99, U64, p66, P76],
 [u58, t38, C10, r28, m46]]
def F7 : List (List (List O6)) := b1 X
def P : O6 × Nat → Bool := M4 T F7 f5
set_option maxHeartbeats 0 in
theorem X48 : Y50.all P ∧ n64.all P ∧ k18.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y7 : k25.all P ∧ R33.all P ∧ b14.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b7 : N64.all P ∧ d78.all P ∧ I52.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem G7 : N71.all P ∧ u21.all P ∧ r41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o85 : i80.all P ∧ B79.all P ∧ N70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem C85 : v77.all P ∧ U44.all P ∧ I55.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem c99 : f46.all P ∧ p29.all P ∧ T75.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S26 : x73.all P ∧ C81.all P ∧ k15.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J30 : L52.all P ∧ G50.all P ∧ N62.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X74 : r34.all P ∧ W67.all P ∧ p21.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n34 : p15.all P ∧ i37.all P ∧ y76.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S78 : s49.all P ∧ O80.all P ∧ i41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m71 : Z43.all P ∧ Q99.all P ∧ g93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q90 : w27.all P ∧ U82.all P ∧ v44.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d11 : r49.all P ∧ D98.all P ∧ K86.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z20 : L23.all P ∧ s37.all P ∧ Q27.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o26 : f13.all P ∧ O33.all P ∧ N46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X56 : R87.all P ∧ d75.all P ∧ h11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X18 : b77.all P ∧ Y80.all P ∧ N34.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L37 : x91.all P ∧ f30.all P ∧ W66.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem j19 : N55.all P ∧ S38.all P ∧ n29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T97 : n94.all P ∧ G37.all P ∧ q59.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem P33 : H78.all P ∧ B13.all P ∧ U97.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S39 : W85.all P ∧ D85.all P ∧ u85.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g12 : Q26.all P ∧ g10.all P ∧ o46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a92 : p39.all P ∧ A21.all P ∧ t47.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L64 : l53.all P ∧ u30.all P ∧ w18.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a65 : z83.all P ∧ A14.all P ∧ P16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J34 : I65.all P ∧ l77.all P ∧ t52.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E50 : n17.all P ∧ l86.all P ∧ e26.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X96 : W73.all P ∧ U88.all P ∧ h24.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A90 : O51.all P ∧ s81.all P ∧ M44.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X67 : z68.all P ∧ h28.all P ∧ d44.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40 : N13.all P ∧ K56.all P ∧ q38.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k62 : X62.all P ∧ K33.all P ∧ j43.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem h13 : q39.all P ∧ a88.all P ∧ C62.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem i77 : O28.all P ∧ q76.all P ∧ k41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I85 : r77.all P ∧ H87.all P ∧ A17.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem R98 : M97.all P ∧ G38.all P ∧ V79.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M74 : Z73.all P ∧ G99.all P ∧ R15.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B48 : e82.all P ∧ a10.all P ∧ e86.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p58 : G82.all P ∧ y91.all P ∧ P41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem V19 : U17.all P ∧ C34.all P ∧ u38.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m35 : M21.all P ∧ q53.all P ∧ S62.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k14 : D88.all P ∧ X43.all P ∧ y22.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem D83 : S32.all P ∧ m69.all P ∧ n61.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E76 : M58.all P ∧ y56.all P ∧ d71.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M50 : g30.all P ∧ o55.all P ∧ w95.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O30 : V35.all P ∧ l74.all P ∧ w68.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L90 : Z94.all P ∧ Q84.all P ∧ e67.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem P84 : n11.all P ∧ Q54.all P ∧ S28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H36 : w61.all P ∧ n86.all P ∧ J12.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z25 : h56.all P ∧ B68.all P ∧ U90.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem w80 : B26.all P ∧ H55.all P ∧ v12.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p34 : Z75.all P ∧ T26.all P ∧ o79.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l22 : t59.all P ∧ n63.all P ∧ t75.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d43 : w64.all P ∧ R84.all P ∧ W84.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O81 : s17.all P ∧ s99.all P ∧ U64.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X24 : p66.all P ∧ P76.all P ∧ u58.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z52 : t38.all P ∧ C10.all P ∧ r28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t83 : m46.all P := by decide +kernel
theorem L3 : X.all (fun b7 => b7.all (fun y7 => y7.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, X48, y7, b7, G7, o85, C85, c99, S26, J30, X74, n34, S78, m71, Q90, d11, Z20, o26, X56, X18, L37, j19, T97, P33, S39, g12, a92, L64, a65, J34, E50, X96, A90, X67, s40, k62, h13, i77, I85, R98, M74, B48, p58, V19, m35, k14, D83, E76, M50, O30, L90, P84, H36, z25, w80, p34, l22, d43, O81, X24, z52, t83]
def x6 : Nat := 0x5a5cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d6 : u6 (mkD T) ((e9 X).map Prod.fst) ((m8 B).filter (fun k => Nat.ble k.2.2 R7)) x6 = true := by decide +kernel
theorem Q78 (C : PEqualNP.CircuitLowerBounds.Circuit) (Z3 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 12) (s7 : PEqualNP.NotBracket.notCount C ≤ 2)
  (l7 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (62206910737226523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 e95 T B R7 (by decide +kernel) (by decide +kernel) (by decide +kernel) X F7 rfl f5 L3 x6 d6
  C Z3 hs s7 l7
end U
end PEqualNP.Outside.L_meta_135905_aux
theorem PEqualNP.Outside.L_meta_135905 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (62206910737226523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, Z3, _, w3, hnot, l7⟩
  exact PEqualNP.Outside.L_meta_135905_aux.U.Q78 C Z3 (Nat.le_of_eq w3) hnot l7
