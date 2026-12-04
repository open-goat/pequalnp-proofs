import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135916_aux
namespace d8
def T7 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def k7 : Bool → Nat
 | true => 1
 | false => 0
theorem o6 (c u v : Bool) : T7 c u v = T7 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem W36 {c u f3 v : Bool} (h : T7 c u v ≠ T7 c f3 v) :
  T7 c u v = u ∧ T7 c f3 v = f3 ∧ v = !c := by
 cases c <;> cases u <;> cases f3 <;> cases v <;> simp_all [T7]
theorem q81 {c u v f3 n6 : Bool} (h1 : T7 c u v = true) (h2 : T7 c f3 n6 = false) :
  (u = true ∧ f3 = false) ∨ (v = true ∧ n6 = false) := by
 cases c <;> cases u <;> cases v <;> cases f3 <;> cases n6 <;> simp_all [T7]
theorem J9 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def x3 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem x2 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ x3 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [x3, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [x3]
theorem k1 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (x3 k w X).card + 1 = X.card + k7 k := by
 cases k
 ·simp only [x3, Bool.cond_false, k7, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [x3, Bool.cond_true, k7]
theorem Z3 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section L74
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (N4 : P → Bool)
def A8 (S : Finset W) (w : W) (x q : P) : Prop :=
 N4 x ≠ N4 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def g5 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, A8 ev N4 S w x q
def U5 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, g5 ev N4 S i x ∧ g5 ev N4 S j x ∧ g5 ev N4 S i y ∧ g5 ev N4 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def W6 (S : Finset W) (w : W) : Prop :=
 ∃ x y, g5 ev N4 S w x ∧ g5 ev N4 S w y ∧ N4 x = N4 y ∧ ev w x ≠ ev w y
def B2 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → U5 ev N4 S i j) ∧ (β = true → ∀ i ∈ C, W6 ev N4 S i)
def Sep (S : Finset W) : Prop := ∀ x q, N4 x ≠ N4 q → ∃ w ∈ S, ev w x ≠ ev w q
def V7 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (x3 k a S)
def L4 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c M5 X8, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = T7 c (ev a x) (ev d x)) ∧
    S' = insert g (x3 X8 d (x3 M5 a S))
def Closed (ok : W → Prop) (m6 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {m6} b t) ∧ (∀ S S' b t, V7 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, L4 ev ok S S' → Q S' b t → Q S (b + 1) t)
def K8 (ok : W → Prop) (m6 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok m6 Q → Q S b t
def N5 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, g5 ev N4 S w x → g5 ev N4 S' w' x) ∧
    (∀ x y, g5 ev N4 S w x → g5 ev N4 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem R2 {S S' : Finset W} {i j i' G3 : W} (h : U5 ev N4 S i j) (hi : N5 ev N4 S S' i i')
  (hj : N5 ev N4 S S' j G3) (X4 : i' ≠ G3) : U5 ev N4 S' i' G3 := by
 obtain ⟨-, x, y, h1, h2, S2, Q9, h5⟩ := h
 refine ⟨X4, x, y, hi.1 x h1, hj.1 x h2, hi.1 y S2, hj.1 y Q9, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 S2 h5)
 ·exact Or.inr (hj.2 x y h2 Q9 h5)
theorem U42 {S : Finset W} {i j : W} (h : U5 ev N4 S i j) : U5 ev N4 S j i := by
 obtain ⟨X4, x, y, h1, h2, S2, Q9, h5⟩ := h
 exact ⟨Ne.symm X4, x, y, h2, h1, Q9, S2, h5.symm⟩
theorem V8 {S S' : Finset W} {w w' : W} (h : W6 ev N4 S w) (hw : N5 ev N4 S S' w w') :
  W6 ev N4 S' w' := by
 obtain ⟨x, y, h1, h2, S2, Q9⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, S2, hw.2 x y h1 h2 Q9⟩
theorem M0 {S S' C D : Finset W} {β : Bool} (h : B2 ev N4 S C β) (hD : D ⊆ C)
  (d1 : ∀ w ∈ D, w ∈ S' ∧ N5 ev N4 S S' w w) : B2 ev N4 S' D β := by
 refine ⟨fun w hw => (d1 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact R2 ev N4 (h.2.1 i (hD hi) j (hD hj) hij) (d1 i hi).2 (d1 j hj).2 hij
 ·exact V8 ev N4 (h.2.2 hb i (hD hi)) (d1 i hi).2
theorem M1 {S S' C D : Finset W} {β : Bool} {e g : W} (h : B2 ev N4 S C β) (hD : D ⊆ C)
  (d1 : ∀ w ∈ D, w ∈ S' ∧ N5 ev N4 S S' w w) (he : e ∈ C) (a33 : e ∉ D) (hg : g ∈ S')
  (A7 : g ∉ D) (L7 : N5 ev N4 S S' e g) : B2 ev N4 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (d1 w hw).1
 ·intro i Z24 j e21 hij
  rcases Finset.mem_insert.1 Z24 with h1 | hi <;> rcases Finset.mem_insert.1 e21 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact R2 ev N4 (h.2.1 e he j (hD hj) (fun S2 => a33 (S2 ▸ hj))) L7 (d1 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact R2 ev N4 (h.2.1 i (hD hi) e he (fun S2 => a33 (S2 ▸ hi))) (d1 i hi).2 L7 hij
  ·exact R2 ev N4 (h.2.1 i (hD hi) j (hD hj) hij) (d1 i hi).2 (d1 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact V8 ev N4 (h.2.2 hb e he) L7
  ·exact V8 ev N4 (h.2.2 hb i (hD hi)) (d1 i hi).2
theorem G23 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = T7 c (ev a x) (ev d x)) (o8 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (v3 : u ≠ a) (E89 : u ≠ d) : N5 ev N4 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, S2⟩ => ⟨q, h1, h2, fun v hv Y2 => ?_⟩, fun x y _ _ h => h⟩
 by_cases y3 : v = g
 ·subst y3
  rw [hg, hg, S2 a ha (Ne.symm v3), S2 d hd (Ne.symm E89)]
 ·exact S2 v (o8 v hv y3) Y2
theorem N2 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = T7 c (ev a x) (ev d x)) (hd : d ∈ S) (V2 : d ≠ a)
  (o8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (X5 : Sep ev N4 S') :
  ∀ x q, A8 ev N4 S a x q → A8 ev N4 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, S2⟩
 have p6 : ev d x = ev d q := S2 d hd V2
 have C6 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, X4⟩ := X5 x q h1
  by_cases d0 : w = g
  ·exact d0 ▸ X4
  ·exact absurd (S2 w (o8 w hw d0).1 (o8 w hw d0).2) X4
 rw [hg, hg, p6] at C6
 obtain ⟨e1, e2, O5⟩ := W36 C6
 refine ⟨⟨h1, ?_, fun v hv y3 => S2 v (o8 v hv y3).1 (o8 v hv y3).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, p6]; exact C6
 ·rw [hg, p6]; exact e1
 ·rw [hg]; exact e2
 ·rw [p6]; exact O5
theorem N6 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = T7 c (ev a x) (ev d x)) (hd : d ∈ S) (V2 : d ≠ a)
  (o8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (X5 : Sep ev N4 S') : N5 ev N4 S S' a g := by
 have H := N2 ev N4 hg hd V2 o8 X5
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, H6⟩ X4 => ?_⟩
 rw [(H x q hq).2.1, (H y r H6).2.1]
 exact X4
theorem Z52 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = T7 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (g2 : a ≠ d)
  (o8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (X5 : Sep ev N4 S') : ¬ U5 ev N4 S a d := by
 have R57 := N2 ev N4 hg hd (Ne.symm g2) (fun v hv y3 => ⟨(o8 v hv y3).1, (o8 v hv y3).2.1⟩) X5
 have hg' : ∀ x, ev g x = T7 c (ev d x) (ev a x) := fun x => by rw [hg, o6]
 have G86 := N2 ev N4 hg' ha g2 (fun v hv y3 => ⟨(o8 v hv y3).1, (o8 v hv y3).2.2⟩) X5
 rintro ⟨-, x, y, ⟨Q6, s1⟩, ⟨f7, s2⟩, ⟨W2, v5⟩, ⟨H92, r6⟩, h5⟩
 have e1 := (R57 x Q6 s1).2.2.2
 have e2 := (G86 x f7 s2).2.2.2
 have O5 := (R57 y W2 v5).2.2.2
 have J7 := (G86 y H92 r6).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans J7.symm)
 ·exact h5 (e1.trans O5.symm)
theorem h84 {S S' : Finset W} {a z u : W} (P7 : ∀ x, ev z x = !ev a x)
  (o8 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (v3 : u ≠ a) : N5 ev N4 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, S2⟩ => ⟨q, h1, h2, fun v hv Y2 => ?_⟩, fun x y _ _ h => h⟩
 by_cases v8 : v = z
 ·subst v8
  rw [P7, P7, S2 a ha (Ne.symm v3)]
 ·exact S2 v (o8 v hv v8) Y2
theorem V39 {S S' : Finset W} {a z : W} (P7 : ∀ x, ev z x = !ev a x)
  (o8 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : N5 ev N4 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, S2⟩ => ⟨q, h1, ?_, fun v hv v8 => S2 v (o8 v hv v8).1 (o8 v hv v8).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [P7, P7]; exact J9 h2
 ·rw [P7, P7]; exact J9 h
theorem M79 {S S' C : Finset W} {a d g : W} {c M5 X8 β : Bool}
  (hg : ∀ x, ev g x = T7 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (g2 : a ≠ d) (q0 : g ∉ S)
  (U1 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → M5 = true) ∧ (v = d → X8 = true))
  (P1 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (U8 : g ∈ S')
  (X5 : Sep ev N4 S') (hC : B2 ev N4 S C β) :
  ∃ C', B2 ev N4 S' C' β ∧ C.card ≤ C'.card + k7 M5 + k7 X8 := by
 have C3 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have A7 : g ∉ (C.erase a).erase d := fun h => q0 (hC.1 (C3 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ N5 ev N4 S S' w w := by
  intro w hw
  obtain ⟨x11, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨D4, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨P1 w (hC.1 hw) D4 x11, G23 ev N4 hg (fun v hv y3 => (U1 v hv y3).1) ha hd D4 x11⟩
 have hg' : ∀ x, ev g x = T7 c (ev d x) (ev a x) := fun x => by rw [hg, o6]
 have Z14 := Z3 (C.erase a) d
 have S85 := Z3 C a
 have T4 := Finset.card_insert_of_notMem A7
 have P20 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have S78 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases M5 <;> cases X8
 ·have a8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv y3 =>
   ⟨(U1 v hv y3).1, fun h => Bool.false_ne_true ((U1 v hv y3).2.1 h)⟩
  have Y4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv y3 =>
   ⟨(U1 v hv y3).1, fun h => Bool.false_ne_true ((U1 v hv y3).2.2 h)⟩
  have X1 := N6 ev N4 hg hd (Ne.symm g2) a8 X5
  have TD := N6 ev N4 hg' ha g2 Y4 X5
  by_cases G1 : a ∈ C
  ·have S3 : d ∉ C := fun S3 => Z52 ev N4 hg ha hd g2
    (fun v hv y3 => ⟨(a8 v hv y3).1, (a8 v hv y3).2, (Y4 v hv y3).2⟩) X5 (hC.2.1 a G1 d S3 g2)
   refine ⟨_, M1 ev N4 hC C3 tail G1 P20 U8 A7 X1, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => S3 (Finset.mem_of_mem_erase h))] at T4 ⊢
   simp only [k7]
   omega
  ·by_cases S3 : d ∈ C
   ·refine ⟨_, M1 ev N4 hC C3 tail S3 S78 U8 A7 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem G1] at T4 Z14 ⊢
    simp only [k7]
    omega
   ·refine ⟨_, M0 ev N4 hC C3 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem G1, Finset.erase_eq_of_notMem S3]
    simp only [k7]
    omega
 ·have a8 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv y3 =>
   ⟨(U1 v hv y3).1, fun h => Bool.false_ne_true ((U1 v hv y3).2.1 h)⟩
  have X1 := N6 ev N4 hg hd (Ne.symm g2) a8 X5
  by_cases G1 : a ∈ C
  ·refine ⟨_, M1 ev N4 hC C3 tail G1 P20 U8 A7 X1, ?_⟩
   simp only [k7]
   omega
  ·refine ⟨_, M0 ev N4 hC C3 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem G1] at Z14 ⊢
   simp only [k7]
   omega
 ·have Y4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv y3 =>
   ⟨(U1 v hv y3).1, fun h => Bool.false_ne_true ((U1 v hv y3).2.2 h)⟩
  have TD := N6 ev N4 hg' ha g2 Y4 X5
  by_cases S3 : d ∈ C
  ·refine ⟨_, M1 ev N4 hC C3 tail S3 S78 U8 A7 TD, ?_⟩
   simp only [k7]
   omega
  ·refine ⟨_, M0 ev N4 hC C3 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => S3 (Finset.mem_of_mem_erase h))]
   simp only [k7]
   omega
 ·refine ⟨_, M0 ev N4 hC C3 tail, ?_⟩
  simp only [k7]
  omega
theorem E37 {S S' C : Finset W} {a z : W} {k β : Bool}
  (P7 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (z7 : z ∉ S)
  (U1 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (P1 : ∀ v ∈ S, v ≠ a → v ∈ S') (E70 : z ∈ S') (hC : B2 ev N4 S C β) :
  ∃ C', B2 ev N4 S' C' β ∧ C.card ≤ C'.card + k7 k := by
 have C3 : C.erase a ⊆ C := Finset.erase_subset _ _
 have M92 : z ∉ C.erase a := fun h => z7 (hC.1 (C3 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ N5 ev N4 S S' w w := by
  intro w hw
  obtain ⟨D4, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨P1 w (hC.1 hw) D4, h84 ev N4 P7 (fun v hv v8 => (U1 v hv v8).1) ha D4⟩
 have S85 := Z3 C a
 have T4 := Finset.card_insert_of_notMem M92
 cases k
 ·have a8 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv v8 =>
   ⟨(U1 v hv v8).1, fun h => Bool.false_ne_true ((U1 v hv v8).2 h)⟩
  by_cases G1 : a ∈ C
  ·refine ⟨_, M1 ev N4 hC C3 tail G1 (Finset.notMem_erase a C) E70 M92
    (V39 ev N4 P7 a8), ?_⟩
   simp only [k7]
   omega
  ·refine ⟨_, M0 ev N4 hC C3 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem G1]
   simp only [k7]
   omega
 ·refine ⟨_, M0 ev N4 hC C3 tail, ?_⟩
  simp only [k7]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev N4 S ∧ ∀ C β, B2 ev N4 S C β → S.card + C.card + k7 β ≤ b + 2
theorem i21 (m6 : W) (u6 : ∀ x, ev m6 x = N4 x) (b : Nat) : Bound ev N4 {m6} b := by
 refine ⟨fun x q L6 => ⟨m6, Finset.mem_singleton_self _, by rw [u6, u6]; exact L6⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [k7]
  omega
 ·have g7 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have a41 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, k9, X4⟩ := hC.2.2 rfl i hi
   rw [a41, u6, u6] at X4
   exact X4 k9
  subst g7
  simp only [k7, Finset.card_empty]
  omega
theorem e23 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : V7 ev ok S S')
    (h : Bound ev N4 S' b) : Bound ev N4 S b := by
  obtain ⟨a, z, k, ha, z7, -, P7, rfl⟩ := hs
  obtain ⟨X5, l9⟩ := h
  have I60 : z ∉ x3 k a S := fun h => z7 (x2.1 h).1
  have D7 := Finset.card_insert_of_notMem I60
  have Q0 := k1 k ha
  refine ⟨fun x q L6 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, X4⟩ := X5 x q L6
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => X4 (by rw [P7, P7, h2])⟩
    · exact ⟨w, (x2.1 hw).1, X4⟩
  · obtain ⟨C', O2, hle⟩ := E37 ev N4 P7 ha z7
      (fun v hv v8 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 v8
        · exact x2.1 hv)
      (fun v hv Y7 => Finset.mem_insert_of_mem (x2.2 ⟨hv, fun h => absurd h Y7⟩))
      (Finset.mem_insert_self _ _) hC
    have := l9 C' β O2
    omega
theorem r34 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : L4 ev ok S S')
    (h : Bound ev N4 S' b) : Bound ev N4 S (b + 1) := by
  obtain ⟨a, d, g, c, M5, X8, ha, hd, g2, q0, -, hg, rfl⟩ := hs
  obtain ⟨X5, l9⟩ := h
  have hd' : d ∈ x3 M5 a S := x2.2 ⟨hd, fun h => absurd h (Ne.symm g2)⟩
  have y25 : g ∉ x3 X8 d (x3 M5 a S) := fun h => q0 (x2.1 (x2.1 h).1).1
  have D7 := Finset.card_insert_of_notMem y25
  have Q0 := k1 X8 hd'
  have b70 := k1 M5 ha
  refine ⟨fun x q L6 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, X4⟩ := X5 x q L6
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (X4 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (x2.1 (x2.1 hw).1).1, X4⟩
  · obtain ⟨C', O2, hle⟩ := M79 ev N4 hg ha hd g2 q0
      (fun v hv y3 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 y3
        · have h2 := x2.1 hv
          have S2 := x2.1 h2.1
          exact ⟨S2.1, S2.2, h2.2⟩)
      (fun v hv Y7 N86 => Finset.mem_insert_of_mem
        (x2.2 ⟨x2.2 ⟨hv, fun h => absurd h Y7⟩, fun h => absurd h N86⟩))
      (Finset.mem_insert_self _ _) X5 hC
    have := l9 C' β O2
    omega
theorem Z2 (ok : W → Prop) (m6 : W) (u6 : ∀ x, ev m6 x = N4 x) {S : Finset W} {b t : Nat}
    (h : K8 ev ok m6 S b t) : Bound ev N4 S b :=
  h (fun S b _ => Bound ev N4 S b)
    ⟨fun b _ => i21 ev N4 m6 u6 b, fun _ _ _ _ hs h => e23 ev N4 ok hs h,
      fun _ _ _ _ hs h => r34 ev N4 ok hs h⟩
def W82 (S : Finset W) : Prop := ∀ x q, N4 x = true → N4 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem G87 (ok : W → Prop) (m6 : W) (u6 : ∀ x, ev m6 x = N4 x) {S : Finset W} {b : Nat}
  (h : K8 ev ok m6 S b 0) : W82 ev N4 S := by
 refine h (fun S _ t => t = 0 → W82 ev N4 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨m6, Finset.mem_singleton_self _, by rw [u6]; exact hx, by rw [u6]; exact hq⟩
 ·intro _ _ _ t _ _ g7
  exact absurd g7 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs Z4 g7 x q hx hq
  obtain ⟨a, d, g, c, M5, X8, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := Z4 g7 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases q81 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (x2.1 (x2.1 hw).1).1, h1, h2⟩
end L74
end d8
namespace d8
def z1 : Nat := 18446744073709551615
theorem w6 : z1 = 2 ^ 64 - 1 := by decide
theorem F7 (i : Nat) : z1.testBit i = decide (i < 64) := by
 rw [w6]
 exact Nat.testBit_two_pow_sub_one 64 i
def U7 (v r : Nat) : Nat := if v.testBit r then v ^^^ z1 else v
theorem F8 {v r q : Nat} (hq : q < 64) : (U7 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold U7
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, F7, hq]
 ·simp [h]
def notM (c : Nat) : Nat := z1 ^^^ (c &&& z1)
theorem V37 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, F7, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, F7, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, X0 => X0
 | v :: l, g9, X0 => cc r l (g9 ||| U7 v r) (X0 ||| (g9 &&& U7 v r))
theorem f10 (r q : Nat) : ∀ (l : List Nat) (g9 X0 : Nat), X0.testBit q = true → (cc r l g9 X0).testBit q = true
  | [], _, _, h => h
  | v :: l, g9, X0, h => by
    simp only [cc]
    exact f10 r q l _ _ (by simp [Nat.testBit_or, h])
theorem x1 (r q : Nat) : ∀ (l : List Nat) (g9 X0 u : Nat), g9.testBit q = true → u ∈ l →
    (U7 u r).testBit q = true → (cc r l g9 X0).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, g9, X0, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact f10 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact x1 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem K55 (r q : Nat) : ∀ (l : List Nat) (g9 X0 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (U7 u r).testBit q = true → (U7 v r).testBit q = true → (cc r l g9 X0).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, g9, X0, u, v, hu, hv, f8, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl f8
      · exact x1 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact x1 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact K55 r q l _ _ u v hu' hv' f8 h1 h2
def R6 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: R6 S (r + 1) n
def K5 (T k c r : Nat) : Bool := (U7 T r &&& U7 k r &&& notM c) != 0
def S6 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if K5 T k c r then 2 ^ r else 0) ||| S6 T k (r + 1) cs
theorem T39 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (S6 T k r (R6 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ K5 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [R6, S6] at h
  | succ n E1 =>
    intro r h
    simp only [R6, S6, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, S2⟩ := E1 (r + 1) h
      exact ⟨by omega, by omega, S2⟩
def A5 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def g3 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem b7 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : K5 T k (cc p S 0 0) p = true) : g5 A5 (g3 T) S.toFinset k ⟨p, hp⟩ := by
 unfold K5 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, S2⟩ := hq
 obtain ⟨X6, hc⟩ := (V37 _ _).1 S2
 refine ⟨⟨q, X6⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((F8 X6).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((F8 X6).1 h2) e.symm
 ·intro v hv I82
  show v.testBit p = v.testBit q
  by_contra X4
  have Q9 : (U7 v p).testBit q = true := (F8 X6).2 (fun e => X4 e.symm)
  have h5 := K55 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm I82) h2 Q9
  rw [hc] at h5
  exact Bool.false_ne_true h5
def a5 (s w : Nat) : Bool := (s &&& z1 &&& w) != 0 && (s &&& notM w) != 0
theorem j55 {s w : Nat} (h : a5 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [a5, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, F7, decide_eq_true_eq] at hx hy
 obtain ⟨⟨u58, T6⟩, W56⟩ := hx
 obtain ⟨B45, X64⟩ := hy
 obtain ⟨W96, g78⟩ := (V37 _ _).1 X64
 exact ⟨x, y, T6, W96, u58, B45, by rw [W56, g78]; decide⟩
def n5 (T : Nat) (S : List Nat) (k : Nat) : Nat := S6 T k 0 (R6 S 0 64)
theorem s9 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (n5 T S k).testBit p = true) :
  ∃ hp : p < 64, g5 A5 (g3 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, S2⟩ := T39 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, b7 hk hp S2⟩
def P48 (w s w' s' : Nat) : Bool := a5 (s &&& s') w || a5 (s &&& s') w'
theorem I4 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : P48 i (n5 T S i) j (n5 T S j) = true) : U5 A5 (g3 T) S.toFinset i j := by
 have key : ∀ w, a5 (n5 T S i &&& n5 T S j) w = true → ∃ x y : Fin 64,
   g5 A5 (g3 T) S.toFinset i x ∧ g5 A5 (g3 T) S.toFinset j x ∧
   g5 A5 (g3 T) S.toFinset i y ∧ g5 A5 (g3 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, l5, F4, X4⟩ := j55 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at l5 F4
  obtain ⟨_, s1⟩ := s9 hi l5.1
  obtain ⟨_, s2⟩ := s9 hj l5.2
  obtain ⟨_, v5⟩ := s9 hi F4.1
  obtain ⟨_, r6⟩ := s9 hj F4.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, v5, r6, X4⟩
 simp only [P48, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, v5, r6, X4⟩ := key i h
  exact ⟨hij, x, y, s1, s2, v5, r6, Or.inl X4⟩
 ·obtain ⟨x, y, s1, s2, v5, r6, X4⟩ := key j h
  exact ⟨hij, x, y, s1, s2, v5, r6, Or.inr X4⟩
def d2 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && d2 l
theorem r47 : ∀ l : List Nat, d2 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [d2, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, r47 l h.2⟩
end d8
namespace K2
open d8
section l50
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (N4 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def o5 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, o5 S n p ∧ N4 p = true ∧ Le ev S p q ∧ N4 q = false ∧ Le ev S q r
theorem E92 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem i76 {S : Finset W} (n : Nat) : ∀ {p r : P}, o5 ev N4 S n p → Le ev S p r → o5 ev N4 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h J10
    obtain ⟨q6, q, h1, h2, S2, Q9, h5⟩ := h
    exact ⟨q6, q, h1, h2, S2, Q9, E92 ev h5 J10⟩
theorem y1 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → o5 ev N4 S n r → o5 ev N4 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, S2, Q9, h5⟩ := h
      exact y1 n m (by omega) (i76 ev N4 n h1 (E92 ev S2 h5))
theorem r20 {S S' : Finset W} (F3 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, o5 ev N4 S n r → o5 ev N4 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, S2, Q9, h5⟩ := h
    exact ⟨p, q, r20 F3 n h1, h2, F3 _ _ S2, Q9, F3 _ _ h5⟩
theorem U2 {S : Finset W} {a z : W} {k : Bool} (P7 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (x3 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [P7] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (x2.1 hw).1 hp
theorem E5 {S : Finset W} {a z : W} {k : Bool} (P7 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, o5 ev N4 S n r → ev a r = false → o5 ev N4 (insert z (x3 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, H6 => by
    obtain ⟨p, q, h1, h2, S2, Q9, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at H6; exact absurd H6 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [S2 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, E5 P7 ha n h1 hp, h2, U2 ev P7 S2 (hp.trans hq.symm),
      Q9, U2 ev P7 h5 (hq.trans H6.symm)⟩
theorem U83 {S : Finset W} {a z : W} {k : Bool} (P7 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, o5 ev N4 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, o5 ev N4 (insert z (x3 k a S)) i s) ∧ o5 ev N4 (insert z (x3 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, H6 => by
    obtain ⟨p, q, h1, h2, S2, Q9, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, E5 ev N4 P7 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := S2 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := U83 P7 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, U2 ev P7 S2 (e.trans eq.symm), Q9,
        U2 ev P7 h5 (eq.trans H6.symm)⟩⟩
theorem D65 {c u v f3 n6 : Bool} (h1 : u = true → f3 = true) (h2 : v = true → n6 = true)
  (h : T7 c u v = true) : T7 c f3 n6 = true := by
 cases c <;> cases u <;> cases v <;> cases f3 <;> cases n6 <;> simp_all [T7]
theorem P15 (ok : W → Prop) (m6 : W) (u6 : ∀ x, ev m6 x = N4 x) {S : Finset W} {b t : Nat}
  (h : K8 ev ok m6 S b t) : ∀ r, ¬ o5 ev N4 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ o5 ev N4 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := y1 ev N4 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, S2, Q9, -⟩ := h1
  have := S2 m6 (Finset.mem_singleton_self _) (by rw [u6]; exact h2)
  rw [u6, Q9] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs Z4 r hd
  obtain ⟨a, z, k, ha, -, -, P7, rfl⟩ := hs
  cases e : ev a r
  ·exact Z4 r (y1 ev N4 _ _ (by rw [Nat.pow_succ]; omega) (E5 ev N4 P7 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := U83 ev N4 P7 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact Z4 s (y1 ev N4 _ _ hi hs)
   ·exact Z4 r (y1 ev N4 _ _ (by omega) hj)
 ·intro S S' _ t hs Z4 r hd
  obtain ⟨a, d, g, c, M5, X8, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine Z4 r (r20 ev N4 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact D65 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (x2.1 (x2.1 hw).1).1 hp
end l50
abbrev o3 := Nat × Nat × Nat × Nat × Nat
theorem F2 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem U4 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem u9 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem j6 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem L93 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def D8 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def x9 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def Z6 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => D8 (Z6 s k X) (s * 2 ^ k)
def q7 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => x9 (q7 s k X) (s * 2 ^ k)
def m7 (X : Nat) : Nat := D8 (D8 (D8 (D8 (D8 (D8 X 1) 2) 4) 8) 16) 32
def k6 (X : Nat) : Nat := D8 (D8 (D8 (D8 (D8 (D8 X 64) 128) 256) 512) 1024) 2048
def t9 (X : Nat) : Nat := x9 (x9 (x9 (x9 (x9 (x9 X 1) 2) 4) 8) 16) 32
def j30 (X : Nat) : Nat := x9 (x9 (x9 (x9 (x9 (x9 X 64) 128) 256) 512) 1024) 2048
theorem y46 (s X : Nat) (k : Nat) : ∀ i, (Z6 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [Z6, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k E1 =>
    intro i
    simp only [Z6, D8, F2, j6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, E1]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨g7, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases A4 : j < 2 ^ k
      · exact Or.inl ⟨j, A4, h1, h2⟩
      · obtain ⟨G3, rfl⟩ : ∃ G3, j = G3 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, G3, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * G3 = i - (s * G3 + s * 2 ^ k) by omega]; exact h2
theorem v79 (s X : Nat) (k : Nat) : ∀ i, (q7 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [q7, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k E1 =>
    intro i
    simp only [q7, x9, F2, L93, Bool.or_eq_true, E1]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases A4 : j < 2 ^ k
      · exact Or.inl ⟨j, A4, h⟩
      · obtain ⟨G3, rfl⟩ : ∃ G3, j = G3 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨G3, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * G3 + s * 2 ^ k) = s * 2 ^ k + i + s * G3 by omega] at h; exact h
theorem T55 (X i : Nat) : (m7 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := y46 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem Y33 (X i : Nat) : (k6 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := y46 64 X 6 i
theorem U0 (X i : Nat) : (t9 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := v79 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem g27 (X i : Nat) : (j30 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 v79 64 X 6 i
def j7 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (j7 w (x + 1) n)
def Z8 (w : Nat) : Nat := j7 w 0 64
theorem x62 (w : Nat) : ∀ (n x i : Nat), (j7 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [j7] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [j7, F2, Bool.or_eq_true, x62 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, S2, Q9⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, S2, Q9⟩
    · rintro ⟨y, h1, h2, S2, Q9⟩
      by_cases e : y = x
      · subst e
        left
        rw [Q9]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact S2.symm
      · exact Or.inr ⟨y, by omega, by omega, S2, Q9⟩
theorem V5 (w i : Nat) : (Z8 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [Z8, x62]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, Q9⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, S2⟩
  exact ⟨i / 64, by omega, by omega, by omega, S2⟩
def q14 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem v71 (n i : Nat) : (q14 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def q9 : Nat := q14 4096
theorem z2 (i : Nat) : q9.testBit i = decide (i < 4096) := v71 4096 i
def j2 : Nat := q9 / z1
theorem W68 : j2 = Z8 z1 := by decide +kernel
theorem y8 (i : Nat) : j2.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [W68, V5, F7]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : o3) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def B3 (w r c s : Nat) : o3 := (w, r, c, s, Nat.xor r c)
def x6 (w s : Nat) : o3 := B3 w (m7 s) (k6 w) s
def mkD (w : Nat) : o3 := x6 w (Z8 w)
theorem x8 {w r c s : Nat}
  (H6 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (B3 w r c s) := by
 intro i
 refine ⟨H6 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [u9, H6, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem S84 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem B1 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply x8
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [T55]
  simp only [V5, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, f86, ⟨h1, h2⟩, S2⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at S2
   exact ⟨by omega, S2⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [Y33]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, f86, h⟩
   have F3 : i - 64 * j < 64 := by
    by_contra hc
    rw [S84 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact V5 w
def Y8 (a : o3) : o3 := B3 (Nat.xor a.1 z1) (Nat.xor a.2.1 q9) (Nat.xor a.2.2.1 q9) (Nat.xor a.2.2.2.1 j2)
def T0 (c : Bool) (a d : o3) : o3 :=
 cond c (B3 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (B3 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem Q85 {a : o3} (h : Good a) : Good (Y8 a) := by
 apply x8
 ·intro i
  simp only [u9, (h i).1, z2, F7]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [u9, (h i).2.1, z2, F7]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [u9, (h i).2.2.1, y8, F7]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem A44 (c : Bool) {a d : o3} (ha : Good a) (hd : Good d) : Good (T0 c a d) := by
 cases c
 ·apply x8
  ·intro i; simp only [U4, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [U4, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [U4, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply x8
  ·intro i; simp only [F2, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [F2, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [F2, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem I6 {e : o3} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem z3 {e : o3} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [U4, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem d19 {e : o3} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [U4, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List o3 → Nat → Nat → Nat × Nat
 | [], g9, X0 => (g9, X0)
 | e :: l, g9, X0 => acc l (Nat.lor g9 e.2.2.2.2) (Nat.lor X0 (Nat.land g9 e.2.2.2.2))
theorem x47 (i : Nat) : ∀ (l : List o3) (g9 X0 : Nat), X0.testBit i = true → (acc l g9 X0).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => x47 i l _ _ (by rw [F2, h]; rfl)
theorem X9 (i : Nat) : ∀ (l : List o3) (g9 X0 : Nat) (u : o3), g9.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l g9 X0).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, g9, X0, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact x47 i l _ _ (by rw [F2, U4, h1, h2]; simp)
    · exact X9 i l _ _ u (by rw [F2, h1]; rfl) hu h2
theorem T2 (i : Nat) : ∀ (l : List o3) (g9 X0 : Nat) (u v : o3), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l g9 X0).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, g9, X0, u, v, hu, hv, f8, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl f8
      · exact X9 i l _ _ v (by rw [F2, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact X9 i l _ _ u (by rw [F2, h2, Bool.or_true]) hu' h1
      · exact T2 i l _ _ u v hu' hv' f8 h1 h2
def nl : List o3 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def K4 : List o3 → Nat → Nat
 | [], a => a
 | e :: l, a => K4 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem S61 (i : Nat) : ∀ (l : List o3) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => S61 i l _ (by rw [F2, h]; rfl)
theorem s5 (i : Nat) : ∀ (l : List o3) (a : Nat) (u : o3), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact S61 i l _ (by rw [F2, h, Bool.or_true])
    · exact s5 i l _ u hu h
theorem h15 (i : Nat) : ∀ (l : List o3) (a : Nat), a.testBit i = true → (K4 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => h15 i l _ (by rw [F2, h]; rfl)
theorem Z67 (i : Nat) : ∀ (l : List o3) (a : Nat) (u : o3), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (K4 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h15 i l _ (by rw [F2, h, Bool.or_true])
    · exact Z67 i l _ u hu h
theorem R75 (i : Nat) (l : List o3) (h : (nl l 0).testBit i = false) (u : o3) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [s5 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem T42 (i : Nat) (l : List o3) (h : (K4 l 0).testBit i = false) (u : o3) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [Z67 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem L9 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [U4] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def P92 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def n7 (sh a : Nat) : Bool := P92 sh (Nat.land sh a)
theorem i6 {sh a : Nat} (h : n7 sh a = true) : ∃ p q6, sh.testBit p = true ∧ sh.testBit q6 = true ∧
  a.testBit p = true ∧ a.testBit q6 = false := by
 simp only [n7, P92, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨q6, w4⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [U4] at hp w4
 refine ⟨p, q6, ?_⟩
 revert hp w4
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit q6 <;> cases a.testBit q6 <;> simp
def i2 (u X0 : Nat) : Nat := Nat.land (t9 (Nat.xor u (Nat.land u X0))) j2
def C5 (TD e : o3) (X0 : Nat) : Nat := i2 (Nat.land TD.2.2.2.2 e.2.2.2.2) X0
def b0 (sh a b : Nat) : Bool := n7 sh a || n7 sh b
def pr (p q6 : o3 × Nat) : Bool := b0 (Nat.land p.2 q6.2) p.1.2.2.2.1 q6.1.2.2.2.1
def p8 (TD : o3) (p : o3 × Nat) : Bool :=
 n7 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || n7 (Nat.land p.2 (Nat.xor TD.2.2.2.1 j2)) p.1.2.2.2.1
def t5 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: t5 l (Nat.shiftRight m 1)) (t5 l (Nat.shiftRight m 1))
theorem i4 {α : Type} : ∀ (l : List α) (m : Nat), (t5 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [t5]
    cases Nat.beq (Nat.land m 1) 1
    · exact (i4 l _).cons w
    · exact (i4 l _).cons_cons w
def k5 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && k5 f l
theorem p7 {α : Type} (f : α → α → Bool) : ∀ (L : List α), k5 f L = true → ∀ p ∈ L, ∀ q6 ∈ L, p ≠ q6 →
    f p q6 = true ∨ f q6 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, q6, w4, X4 => by
    simp only [k5, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 w4 with e2 | hp2
    · exact (X4 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 q6 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact p7 f l h2 p hp1 q6 hp2 X4
def N72 (TD : o3) (L : List o3) (b : Nat) (β : Bool) (C : List (o3 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + k7 β) && k5 pr C && (!β || C.all (p8 TD))
def N0 (TD : o3) (L : List o3) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 N72 TD L b β ((t5 L m).map (fun e => (e, C5 TD e (acc L 0 0).2)))
def Q8 (TD : o3) (g9 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 g9) TD.2.2.2.2)
def N8 (C4 o72 : Nat) : Bool := !(Nat.beq (Nat.land C4 o72) C4)
def y9 (TD : o3) (L : List o3) (t : Nat) : Bool :=
 Nat.beq t 0 && N8 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def b42 (GE X : Nat) : Nat := Nat.land (t9 (Nat.land GE (k6 X))) j2
def I9 (LE Y : Nat) : Nat := Nat.land (j30 (Nat.land LE (m7 Y))) z1
def U9 (LE GE g6 NT E : Nat) : Nat := I9 LE (Nat.land (b42 GE (Nat.land E g6)) NT)
def S7 (LE GE g6 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => S7 LE GE g6 NT n (U9 LE GE g6 NT E)
def L30 (LE GE g6 NT t : Nat) : Bool := !(Nat.beq (S7 LE GE g6 NT (2 ^ t) z1) 0)
def O7 (TD : o3) (L : List o3) (t : Nat) : Bool :=
 L30 (Nat.xor q9 (nl L 0)) (Nat.xor q9 (K4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 j2) t
def W1 (L : List o3) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section p13
variable {T : Nat} {TD : o3} {L : List o3}
theorem J6 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem b7 (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e) {e : o3} (he : e ∈ L) {p : Nat}
  (h : (C5 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, g5 A5 (g3 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold C5 i2 at h
 simp only [U4, y8, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, Y3⟩ := (U0 _ _).1 h1
 simp only [u9, U4] at Y3
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert Y3
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨B9, l8, I5⟩ := hu
 rw [I6 P9, e1, e2, d1] at B9
 have G8 := (I6 (hL e he) _).1 l8
 rw [e1, e2] at G8
 refine ⟨⟨j, hj⟩, B9.2, G8.2, fun v hv Z5 => ?_⟩
 obtain ⟨e', j8, rfl⟩ := J6 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra X4
 have S2 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [I6 (hL e' j8), e1, e2]; exact ⟨B9.1, X4⟩
 have r7 : e' ≠ e := fun g7 => Z5 (by rw [g7])
 rw [T2 (p + j) L 0 0 e' e j8 he r7 S2 l8] at I5
 exact Bool.noConfusion I5
theorem I4 (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : o3} (he : e ∈ L) (j8 : e' ∈ L)
    (X4 : e.1 ≠ e'.1) (h : pr (e, C5 TD e (acc L 0 0).2) (e', C5 TD e' (acc L 0 0).2) = true) :
    U5 A5 (g3 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : o3, Good f → n7 (Nat.land (C5 TD e (acc L 0 0).2) (C5 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, g5 A5 (g3 T) (L.map Prod.fst).toFinset e.1 x ∧
        g5 A5 (g3 T) (L.map Prod.fst).toFinset e'.1 x ∧
        g5 A5 (g3 T) (L.map Prod.fst).toFinset e.1 y ∧
        g5 A5 (g3 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, q6, h1, h2, S2, Q9⟩ := i6 hv
    rw [U4, Bool.and_eq_true] at h1 h2
    obtain ⟨W4, o1, b9⟩ := b7 d1 P9 hL he h1.1
    obtain ⟨-, -, S9⟩ := b7 d1 P9 hL j8 h1.2
    obtain ⟨g9, X0, x4⟩ := b7 d1 P9 hL he h2.1
    obtain ⟨-, -, T3⟩ := b7 d1 P9 hL j8 h2.2
    have Q6 : p / 64 < 64 := by omega
    have f7 : q6 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at S2
    rw [(hf q6).2.2.1] at Q9
    simp only [W4, o1, g9, X0, decide_true, Bool.true_and] at S2 Q9
    refine ⟨⟨p / 64, Q6⟩, ⟨q6 / 64, f7⟩, b9 Q6, S9 Q6, x4 f7, T3 f7, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (q6 / 64)
    rw [S2, Q9]; exact Bool.noConfusion
  unfold pr b0 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, v5, r6, hd⟩ := key e (hL e he) h
    exact ⟨X4, x, y, s1, s2, v5, r6, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, v5, r6, hd⟩ := key e' (hL e' j8) h
    exact ⟨X4, x, y, s1, s2, v5, r6, Or.inr hd⟩
theorem p33 (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e) {e : o3} (he : e ∈ L)
  (h : p8 TD (e, C5 TD e (acc L 0 0).2) = true) : W6 A5 (g3 T) (L.map Prod.fst).toFinset e.1 := by
 unfold p8 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, q6, h1, h2, S2, Q9⟩ := i6 h
  rw [U4, Bool.and_eq_true] at h1 h2
  obtain ⟨W4, o1, b9⟩ := b7 d1 P9 hL he h1.1
  obtain ⟨g9, X0, x4⟩ := b7 d1 P9 hL he h2.1
  have Q6 : p / 64 < 64 := by omega
  have f7 : q6 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(P9 p).2.2.1] at t1
  rw [(P9 q6).2.2.1] at t2
  rw [(hL e he p).2.2.1] at S2
  rw [(hL e he q6).2.2.1] at Q9
  simp only [W4, o1, g9, X0, decide_true, Bool.true_and, d1] at S2 Q9 t1 t2
  refine ⟨⟨p / 64, Q6⟩, ⟨q6 / 64, f7⟩, b9 Q6, x4 f7, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (q6 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (q6 / 64)
   rw [S2, Q9]; exact Bool.noConfusion
 ·obtain ⟨p, q6, h1, h2, S2, Q9⟩ := i6 h
  rw [U4, Bool.and_eq_true] at h1 h2
  obtain ⟨W4, o1, b9⟩ := b7 d1 P9 hL he h1.1
  obtain ⟨g9, X0, x4⟩ := b7 d1 P9 hL he h2.1
  have Q6 : p / 64 < 64 := by omega
  have f7 : q6 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [u9, (P9 p).2.2.1, y8] at t1
  rw [u9, (P9 q6).2.2.1, y8] at t2
  rw [(hL e he p).2.2.1] at S2
  rw [(hL e he q6).2.2.1] at Q9
  simp only [W4, o1, g9, X0, decide_true, Bool.true_and, d1, Bool.xor_true, Bool.not_eq_true'] at S2 Q9 t1 t2
  refine ⟨⟨p / 64, Q6⟩, ⟨q6 / 64, f7⟩, b9 Q6, x4 f7, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (q6 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (q6 / 64)
   rw [S2, Q9]; exact Bool.noConfusion
theorem n0 (ok : Nat → Prop) (t : Nat) (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e)
  (W7 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : N0 TD L b β m = true) :
  ¬ K8 A5 ok T (L.map Prod.fst).toFinset b t := by
 intro H6
 have p9 := Z2 A5 (g3 T) ok T (fun _ => rfl) H6
 unfold N0 N72 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨b1, H8⟩, A1⟩ := h
 have m0 := i4 L m
 have i0 : ((t5 L m).map Prod.fst).Nodup := W7.sublist (m0.map Prod.fst)
 have k3 : ∀ i ∈ ((t5 L m).map Prod.fst).toFinset, ∃ e ∈ t5 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have l9 : B2 A5 (g3 T) (L.map Prod.fst).toFinset ((t5 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := k3 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (m0.subset he))
  ·intro i hi j hj hij
   obtain ⟨a4, O1, rfl⟩ := k3 i hi
   obtain ⟨x5, M3, rfl⟩ := k3 j hj
   have X4 : (a4, C5 TD a4 (acc L 0 0).2) ≠ (x5, C5 TD x5 (acc L 0 0).2) :=
    fun g7 => hij (by rw [(Prod.mk.inj g7).1])
   rcases p7 pr _ H8 _ (List.mem_map_of_mem (f := fun e => (e, C5 TD e (acc L 0 0).2)) O1)
    _ (List.mem_map_of_mem (f := fun e => (e, C5 TD e (acc L 0 0).2)) M3) X4 with h1 | h1
   ·exact I4 d1 P9 hL (m0.subset O1) (m0.subset M3) hij h1
   ·exact U42 A5 (g3 T) (I4 d1 P9 hL (m0.subset M3) (m0.subset O1) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨a4, O1, rfl⟩ := k3 i hi
   rw [hb] at A1
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at A1
   exact p33 d1 P9 hL (m0.subset O1)
    (A1 _ (List.mem_map_of_mem (f := fun e => (e, C5 TD e (acc L 0 0).2)) O1))
 have h1 := p9.2 _ β l9
 rw [List.toFinset_card_of_nodup W7, List.toFinset_card_of_nodup i0, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((t5 L m).map (fun e => (e, C5 TD e (acc L 0 0).2))).length + k7 β := by
  rw [← Nat.blt_eq]; exact b1
 rw [List.length_map] at h2
 omega
theorem k4 (ok : Nat → Prop) (b t : Nat) (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : y9 TD L t = true) : ¬ K8 A5 ok T (L.map Prod.fst).toFinset b t := by
 intro H6
 unfold y9 N8 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨I0, h⟩ := h
 have z31 : t = 0 := Nat.eq_of_beq_eq_true I0
 subst z31
 have hm := G87 A5 (g3 T) ok T (fun _ => rfl) H6
 obtain ⟨i, h1, h2⟩ := L9 h
 obtain ⟨y7, j5, t23⟩ := (z3 P9 i).1 h1
 rw [d1] at j5 t23
 obtain ⟨w, hw, L5, w59⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ j5 t23
 obtain ⟨e, he, rfl⟩ := J6 hw
 have S2 := (z3 (hL e he) i).2 ⟨y7, L5, w59⟩
 rw [s5 i L 0 e he S2] at h2
 exact Bool.noConfusion h2
theorem F85 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (P8 : x < 64) (Z0 : y < 64) (h : (Nat.xor q9 (nl L 0)).testBit i = true) :
  Le A5 (L.map Prod.fst).toFinset ⟨x, P8⟩ ⟨y, Z0⟩ := by
 subst hx hy
 rw [u9, z2] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := J6 hw
 have g7 := R75 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(z3 (hL e he) i).2 ⟨hi, h1, e2⟩] at g7; exact absurd g7 Bool.noConfusion
 ·rfl
theorem i56 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (P8 : x < 64) (Z0 : y < 64) (h : (Nat.xor q9 (K4 L 0)).testBit i = true) :
  Le A5 (L.map Prod.fst).toFinset ⟨y, Z0⟩ ⟨x, P8⟩ := by
 subst hx hy
 rw [u9, z2] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := J6 hw
 have g7 := T42 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(d19 (hL e he) i).2 ⟨hi, h1, e2⟩] at g7; exact absurd g7 Bool.noConfusion
 ·rfl
def Inv (L : List o3) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (H6 : r < 64), E.testBit r = true → o5 A5 (g3 T) (L.map Prod.fst).toFinset j ⟨r, H6⟩
theorem B34 (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (q98 : Inv L T E j) :
  Inv L T (U9 (Nat.xor q9 (nl L 0)) (Nat.xor q9 (K4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 j2) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r H6 h => ?_⟩
 ·unfold U9 I9
  rw [U4, F7]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold U9 I9 at h
 rw [U4, Bool.and_eq_true] at h
 obtain ⟨B0, b5, I39⟩ := (g27 _ _).1 h.1
 rw [U4, Bool.and_eq_true] at I39
 obtain ⟨K13, M56⟩ := I39
 have I99 : r + 64 * B0 < 4096 := by omega
 have k16 := F85 hL I99 (show (r + 64 * B0) / 64 = B0 by omega) (show (r + 64 * B0) % 64 = r by omega) b5 H6 K13
 obtain ⟨G3, K59, h19, m77⟩ := (T55 _ _).1 M56
 rw [U4, Bool.and_eq_true] at m77
 obtain ⟨o0, m32⟩ := m77
 rw [u9, (P9 _).2.2.1, y8] at m32
 have H39 : decide (r + 64 * B0 - G3 < 4096) = true ∧ decide ((r + 64 * B0 - G3) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * B0 - G3) / 64) = false := by
  revert m32
  cases decide (r + 64 * B0 - G3 < 4096) <;> cases decide ((r + 64 * B0 - G3) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * B0 - G3) / 64) <;> simp
 obtain ⟨r33, y21, M4⟩ := H39
 have U94 := of_decide_eq_true r33
 have P26 := of_decide_eq_true y21
 have a4 : r + 64 * B0 - G3 = 64 * B0 := by omega
 rw [a4] at o0 M4
 rw [show 64 * B0 / 64 = B0 by omega, d1] at M4
 unfold b42 at o0
 rw [U4, Bool.and_eq_true] at o0
 obtain ⟨T49, -⟩ := o0
 obtain ⟨p, hp, hP⟩ := (U0 _ _).1 T49
 rw [U4, Bool.and_eq_true] at hP
 obtain ⟨R84, Y3⟩ := hP
 have e54 : 64 * B0 + p < 4096 := by omega
 have E64 := i56 hL e54 (show (64 * B0 + p) / 64 = B0 by omega) (show (64 * B0 + p) % 64 = p by omega) b5 hp R84
 obtain ⟨k, hk, u86, U84⟩ := (Y33 _ _).1 Y3
 rw [U4, Bool.and_eq_true] at U84
 obtain ⟨U6, B8⟩ := U84
 have b1 : 64 * B0 + p - 64 * k < 64 := by
  by_contra hc
  rw [q98.1 _ (by omega)] at U6
  exact Bool.noConfusion U6
 rw [show 64 * B0 + p - 64 * k = p by omega] at U6 B8
 rw [d1] at B8
 exact ⟨⟨p, hp⟩, ⟨B0, b5⟩, q98.2 p hp U6, B8, E64, M4, k16⟩
theorem S42 (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (S7 (Nat.xor q9 (nl L 0)) (Nat.xor q9 (K4 L 0)) TD.1 (Nat.xor TD.2.2.2.1 j2) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := S42 d1 P9 hL n (B34 d1 P9 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem O67 (ok : Nat → Prop) (b t : Nat) (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : O7 TD L t = true) : ¬ K8 A5 ok T (L.map Prod.fst).toFinset b t := by
 intro O4
 have hI : Inv L T z1 0 := ⟨fun i hi => by rw [F7]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have f2 := S42 d1 P9 hL (2 ^ t) hI
 rw [Nat.zero_add] at f2
 unfold O7 L30 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, z6⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have H6 : r < 64 := by
  by_contra hc
  rw [f2.1 r (by omega)] at z6
  exact Bool.noConfusion z6
 exact P15 A5 (g3 T) ok T (fun _ => rfl) O4 ⟨r, H6⟩ (f2.2 r H6 z6)
theorem W8 (ok : Nat → Prop) (b t : Nat) (W7 : (L.map Prod.fst).Nodup)
    (h : W1 L b = true) : ¬ K8 A5 ok T (L.map Prod.fst).toFinset b t := by
  intro H6
  have p9 := Z2 A5 (g3 T) ok T (fun _ => rfl) H6
  have l9 : B2 A5 (g3 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := p9.2 ∅ true l9
  rw [List.toFinset_card_of_nodup W7, List.length_map, Finset.card_empty] at h1
  unfold W1 at h
  rw [Nat.blt_eq] at h
  simp only [k7] at h1
  omega
end p13
end K2
namespace G4
def Q3 : Nat := 2 ^ 64 - 1
theorem i7 (p : Nat) : Q3.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem B6 : Q3 < 2 ^ 64 := by unfold Q3; omega
theorem i69 (a : Nat) (ha : a < 2 ^ 64) : Q3 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow B6 ha
theorem Y9 (y : Nat) (hy : y < 2 ^ 64) : y &&& Q3 = y := by
 unfold Q3; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem G42 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, G42 l n]
theorem t86 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := t86 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def I7 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def A9 : List Nat := (List.range 6).map I7
theorem A56 : ∀ i < 6, I7 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem P49 (i : Nat) (hi : i < 6) : I7 i < 2 ^ 64 := by
 rw [A56 i hi]
 have := t86 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem v15 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (I7 i).testBit p = p.testBit i := by
 rw [A56 i hi, G42, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem h9 : ∀ v ∈ A9, v < 2 ^ 64 := by
 intro v hv
 simp only [A9, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact P49 i hi
open PEqualNP.CircuitLowerBounds in
def R7 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) Q3
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => Q3 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def q8 (w : List Nat) (g : Gate) : List Nat := w ++ [R7 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def r4 (m9 : List Gate) : List Nat := m9.foldl q8 A9
open PEqualNP.CircuitLowerBounds in
def f6 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def i8 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem I85 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem N60 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) Q3).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [i7, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, N60 p hp xs]; simp
theorem T21 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, T21 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem W98 (op : GateOp) (s6 : f6 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (R7 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases s6 with rfl | rfl | rfl
 ·exact N60 p hp xs
 ·exact T21 p xs
 ·show (Q3 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, i7, decide_eq_true hp]
  cases xs <;> simp
theorem W63 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) Q3 < 2 ^ 64
 | [] => B6
 | x :: xs => Nat.and_lt_two_pow x (W63 xs)
theorem r82 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (r82 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem s0 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : R7 op xs < 2 ^ 64 := by
  cases op with
  | and => exact W63 xs
  | or => exact r82 xs h
  | not =>
    apply i69
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem G7 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem Z7 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem O9 (p : Nat) (hp : p < 64) : ∀ (m9 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ m9, f6 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (m9.foldl q8 w).map (fun v => v.testBit p) =
      m9.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ m9.foldl q8 w, v < 2 ^ 64
  | [], w, w', _, h, F3 => ⟨h, F3⟩
  | g :: m9, w, w', s6, h, F3 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply O9 p hp m9
      · exact fun g' hg' => s6 g' (by simp [hg'])
      · rw [q8, List.map_append, h, List.map_cons, List.map_nil,
          W98 g.op (s6 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, G7, h]
      · intro v hv
        rw [q8, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact F3 v hv
        · apply s0
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact Z7 w F3 i
theorem z32 (p : Nat) (hp : p < 64) : A9.map (fun v => v.testBit p) = i8 p := by
 simp only [A9, List.map_map, i8]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ I7) i = p.testBit i := by
  intro i hi; exact v15 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem y4 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem G29 (T s : Nat) (d1 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (m9 : List Gate) (o : Nat), (∀ g ∈ m9, f6 g.op ∧ g.inputs.length ≤ 2) ∧ m9.length ≤ s ∧
      (r4 m9).getD o 0 = T ∧ ∀ v ∈ r4 m9, v < 2 ^ 64 := by
  obtain ⟨C, m8, W5, S0⟩ := h
  have s6 : ∀ g ∈ C.gates, f6 g.op := by
    intro g hg
    have := (m8 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have b1 := (O9 0 (by decide) C.gates A9 _ s6 rfl h9).2
  refine ⟨C.gates, C.output, fun g hg => ⟨s6 g hg, (m8 g hg).2⟩, W5, ?_, b1⟩
  apply y4 _ _ (Z7 _ b1 _) d1
  intro p hp
  have hw := (O9 p hp C.gates A9 (i8 p) s6 (z32 p hp) h9).1
  have he : C.eval (i8 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    S0 (fun i : Fin 6 => p.testBit i)
  rw [I85 p hp] at he
  rw [← he, G7]
  show _ = (C.wires (i8 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev A3 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def G0 (g : A3) : Nat := R7 g.1 g.2
def I2 (L : List A3) : List Nat := L.map G0
def I3 : List Nat → List A3 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = Q3) ∧ I3 (A ++ [G0 g]) L
open PEqualNP.CircuitLowerBounds in
def t3 : List Nat → List Gate → List A3
 | _, [] => []
 | w, g :: m9 => (g.op, g.inputs.map fun i => w.getD i 0) :: t3 (q8 w g) m9
open PEqualNP.CircuitLowerBounds in
theorem j0 : ∀ (m9 : List Gate) (w : List Nat),
    I3 w (t3 w m9) ∧ w ++ I2 (t3 w m9) = m9.foldl q8 w ∧ (t3 w m9).length = m9.length ∧
    ∀ g ∈ t3 w m9, ∃ L8 ∈ m9, g.1 = L8.op ∧ g.2.length = L8.inputs.length
  | [], w => ⟨trivial, by simp [I2, t3], rfl, by simp [t3]⟩
  | g :: m9, w => by
      obtain ⟨h1, h2, S2, Q9⟩ := j0 m9 (q8 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [t3, S2], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, t3, I2, List.map_cons, q8]
        simp [I2, G0]
      · intro g' hg'
        simp only [t3, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨L8, C8, e1, e2⟩ := Q9 g' hg'
          exact ⟨L8, by simp [C8], e1, e2⟩
theorem w32 (T : Nat) (M7 : T ≠ 0)
    (m9 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ m9, f6 g.op ∧ g.inputs.length ≤ 2) (r9 : (r4 m9).getD o 0 = T) :
    ∃ L : List A3, I3 A9 L ∧ L.length = m9.length ∧ (∀ g ∈ L, f6 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ A9 ++ I2 L := by
  obtain ⟨h1, h2, S2, Q9⟩ := j0 m9 A9
  refine ⟨t3 A9 m9, h1, S2, ?_, ?_⟩
  · intro g hg'
    obtain ⟨L8, C8, e1, e2⟩ := Q9 g hg'
    rw [e1, e2]; exact hg L8 C8
  · rw [h2]
    rw [r4, List.getD_eq_getElem?_getD] at r9
    cases h : (m9.foldl q8 A9)[o]? with
    | none => rw [h] at r9; exact absurd r9.symm M7
    | some v => rw [h] at r9; subst r9; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def i3 : List Nat → List A3 → Prop
  | _, [] => True
  | A, g :: L => G0 g ∉ A ∧ (G0 g ≠ 0 ∧ G0 g ≠ Q3) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ Q3 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, G0 g ∈ g'.2) ∧ i3 (A ++ [G0 g]) L
def D9 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = Q3
open PEqualNP.CircuitLowerBounds in
def s7 : A3 → A3
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def N1 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == Q3
def L3 (T u : Nat) (R : List A3) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def V0 (T : Nat) : List Nat → List A3 → List A3
  | _, [] => []
  | C, g :: L =>
    if N1 C (G0 g) then V0 T C L
    else if L3 T (G0 g) (V0 T (C ++ [G0 g]) L) then s7 g :: V0 T (C ++ [G0 g]) L
    else V0 T (C ++ [G0 g]) L
theorem m3 (T : Nat) (C : List Nat) (g : A3) (L : List A3) : V0 T C (g :: L) =
  if N1 C (G0 g) then V0 T C L
  else if L3 T (G0 g) (V0 T (C ++ [G0 g]) L) then s7 g :: V0 T (C ++ [G0 g]) L
  else V0 T (C ++ [G0 g]) L := rfl
theorem W9 (C : List Nat) (u : Nat) : N1 C u = true ↔ D9 C u := by
 simp [N1, D9, or_assoc]
theorem V1 (T u : Nat) (R : List A3) : L3 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [L3, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem D6 (g : A3) : G0 (s7 g) = G0 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem F0 (T : Nat) : ∀ (L : List A3) (C : List Nat), (V0 T C L).length ≤ L.length
  | [], _ => by simp [V0]
  | g :: L, C => by
      rw [m3]
      have h1 := F0 T L C
      have h2 := F0 T L (C ++ [G0 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem K6 (T : Nat) : ∀ (L : List A3) (C : List Nat), V0 T C L ≠ [] →
    (I2 (V0 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [m3] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact K6 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [V1] at hk
          cases O4 : V0 T (C ++ [G0 g]) L with
          | nil =>
            rw [O4] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [I2, D6, hu]
            · simp at hg'
          | cons g48 R =>
            have := K6 T L (C ++ [G0 g]) (by rw [O4]; simp)
            rw [O4] at this
            simpa [I2, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact K6 T L _ h
theorem e42 {C : List Nat} {x : Nat} (u : Nat) (h : D9 C x) : D9 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem o7 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : D9 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact B6
theorem o4 (T : Nat) (i1 : T ≠ 0) (K7 : T ≠ Q3) : ∀ (L : List A3) (C D : List Nat), I3 D L →
    (∀ x ∈ D, D9 C x) → T ∈ D ++ I2 L → V0 T C L = [] → T ∈ C
  | [], C, D, _, hD, d1, _ => by
      simp [I2] at d1
      rcases hD T d1 with h | h | h
      · exact h
      · exact absurd h i1
      · exact absurd h K7
  | g :: L, C, D, ⟨_, hw⟩, hD, d1, h => by
      have u30 : T ∈ (D ++ [G0 g]) ++ I2 L := by simpa [I2] using d1
      rw [m3] at h
      split at h
      · rename_i hd
        rw [W9] at hd
        apply o4 T i1 K7 L C _ hw _ u30 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := o4 T i1 K7 L (C ++ [G0 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact e42 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) u30 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((V1 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem K1 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem Q89 (y : Nat) (hy : y < 2 ^ 64) : Q3 &&& y = y := by
 rw [Nat.and_comm]; exact Y9 y hy
theorem a80 (y : Nat) (hy : y < 2 ^ 64) : Q3 ||| y = Q3 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, i7]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, K1 y hy p h]
theorem g29 (y : Nat) (hy : y < 2 ^ 64) : (Q3 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, i7, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, K1 y hy p h]
theorem n25 (y : Nat) (hy : y < 2 ^ 64) : (Q3 ^^^ y) ||| y = Q3 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, i7]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, K1 y hy p h]
theorem o45 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : D9 C x) (hy : D9 C y)
  (hu : ¬ D9 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ Q3 ^^^ y := by
 have r3 := o7 hC hx
 have R0 := o7 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [Q89 y R0]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [Y9 x r3]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (g29 y R0)))
theorem G22 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : D9 C x) (hy : D9 C y)
  (hu : ¬ D9 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ Q3 ^^^ y := by
 have r3 := o7 hC hx
 have R0 := o7 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (a80 y R0))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact a80 x r3))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (n25 y R0)))
theorem R13 {C : List Nat} (x : Nat) (hx : D9 C x) (hu : ¬ D9 C (Q3 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero Q3))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self Q3))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : A3) (s6 : f6 g.1) (F3 : g.2.length ≤ 2)
    (P1 : ∀ x ∈ g.2, D9 C x) (hu : ¬ D9 C (G0 g)) :
    (∃ x y, ((s7 g).1 = GateOp.and ∨ (s7 g).1 = GateOp.or) ∧ (s7 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ Q3 ^^^ y) ∨ (∃ x, (s7 g).1 = GateOp.not ∧ (s7 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at s6 F3 P1
  rcases s6 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show D9 C (x &&& Q3)
      rw [Y9 x (o7 hC (P1 x (by simp)))]; exact P1 x (by simp)
    · left
      have e : G0 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& Q3) = x &&& y
        rw [Y9 y (o7 hC (P1 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, o45 hC x y (P1 x (by simp)) (P1 y (by simp)) hu⟩
    · simp at F3
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show D9 C (x ||| 0)
      rw [Nat.or_zero]; exact P1 x (by simp)
    · left
      have e : G0 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, G22 hC x y (P1 x (by simp)) (P1 y (by simp)) hu⟩
    · simp at F3
  · right
    refine ⟨l.headD 0, rfl, rfl, R13 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact P1 x (by simp)
theorem R3 (T : Nat) : ∀ (L : List A3) (C D B : List Nat), I3 D L → (∀ x ∈ D, D9 C x) →
    (∀ g ∈ L, f6 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ V0 T C L, x ∈ g.2) → x ∈ B) → i3 B (V0 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨L5, hw⟩, hD, hg, hC, i9, p9 => by
      have P1 : ∀ x ∈ g.2, D9 C x := by
        intro x hx
        rcases L5 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have v7 : ∀ g' ∈ L, f6 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [m3] at p9 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at p9
        rw [W9] at hd
        apply R3 T L C _ B hw _ v7 hC i9 p9
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at p9
        have x7 : ¬ D9 C (G0 g) := fun h => hd ((W9 _ _).mpr h)
        have h61 : ∀ x ∈ D ++ [G0 g], D9 (C ++ [G0 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact e42 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have O2 : ∀ v ∈ C ++ [G0 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact s0 _ _ (fun x hx => o7 hC (P1 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at p9
          rw [V1] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [D6]; exact fun h => x7 (Or.inl (i9 _ h))
          · rw [D6]; exact ⟨fun h => x7 (Or.inr (Or.inl h)), fun h => x7 (Or.inr (Or.inr h))⟩
          · have d7 : ∀ x ∈ (s7 g).2, x ∈ C → x ∈ B := fun x hx e78 =>
              p9 x e78 ⟨s7 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 P1 x7 with
              ⟨x, y, s6, h2, hx, hy, k9, hc⟩ | ⟨x, s6, h2, hx⟩
            · exact Or.inl ⟨x, y, s6, h2, d7 x (by simp [h2]) hx, d7 y (by simp [h2]) hy, k9, hc⟩
            · exact Or.inr ⟨x, s6, h2, d7 x (by simp [h2]) hx⟩
          · rw [D6]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [D6]
            apply R3 T L (C ++ [G0 g]) _ (B ++ [G0 g]) hw h61 v7 O2
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (i9 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx H6
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', j88⟩ := H6
                exact List.mem_append_left _ (p9 x hx ⟨g', List.mem_cons_of_mem _ hg', j88⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at p9
          apply R3 T L (C ++ [G0 g]) _ B hw h61 v7 O2
          · intro x hx; exact List.mem_append_left _ (i9 x hx)
          · intro x hx H6
            rcases List.mem_append.mp hx with hx | hx
            · exact p9 x hx H6
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((V1 _ _ _).mpr (Or.inr H6)) hk
theorem normalize (T : Nat) (M7 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List A3) (z9 : I3 A9 L)
    (hg : ∀ g ∈ L, f6 g.1 ∧ g.2.length ≤ 2) (d1 : T ∈ A9 ++ I2 L) :
    ∃ l4 : List A3, i3 A9 l4 ∧ l4.length ≤ L.length ∧
      ((l4 = [] ∧ T ∈ A9) ∨ (I2 l4).getLast? = some T) := by
  have R9 : ∀ x ∈ A9, D9 A9 x := fun x hx => Or.inl hx
  refine ⟨V0 T A9 L, R3 T L A9 A9 A9 z9 R9 hg h9 (fun x hx => hx) (fun x hx _ => hx),
    F0 T L A9, ?_⟩
  by_cases he : V0 T A9 L = []
  · exact Or.inl ⟨he, o4 T M7.1 M7.2 L A9 A9 z9 R9 d1 he⟩
  · exact Or.inr (K6 T L A9 he)
end G4
namespace G4
open d8
def O6 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ z1
abbrev y5 (T : Nat) (S : List Nat) (b t : Nat) : Prop := K8 A5 O6 T S.toFinset b t
section w19
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (m6 : W)
theorem G9 (b t : Nat) : K8 ev ok m6 {m6} b t := fun _ Z4 => Z4.1 b t
theorem V9 {S S' : Finset W} {b t : Nat} (hs : V7 ev ok S S') (h : K8 ev ok m6 S' b t) :
  K8 ev ok m6 S b (t + 1) := fun Q Z4 => Z4.2.1 S S' b t hs (h Q Z4)
theorem U3 {S S' : Finset W} {b t : Nat} (hs : L4 ev ok S S') (h : K8 ev ok m6 S' b t) :
  K8 ev ok m6 S (b + 1) t := fun Q Z4 => Z4.2.2 S S' b t hs (h Q Z4)
theorem R68 {S : Finset W} {b t : Nat} (h : K8 ev ok m6 S b t) :
  ∀ b', b ≤ b' → K8 ev ok m6 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → K8 ev ok m6 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact G9 ev ok m6 b' t
 ·intro S S' b t hs Z4 b' hb
  exact V9 ev ok m6 hs (Z4 b' hb)
 ·intro S S' b t hs Z4 b' hb
  obtain ⟨u8, rfl⟩ : ∃ u8, b' = u8 + 1 := ⟨b' - 1, by omega⟩
  exact U3 ev ok m6 hs (Z4 u8 (by omega))
theorem M44 {S : Finset W} {b t : Nat} (h : K8 ev ok m6 S b t) :
    S = {m6} ∨ (∃ t' S', t = t' + 1 ∧ V7 ev ok S S' ∧ K8 ev ok m6 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ L4 ev ok S S' ∧ K8 ev ok m6 S' b' t) := by
  refine (h (fun S b t => (S = {m6} ∨ (∃ t' S', t = t' + 1 ∧ V7 ev ok S S' ∧ K8 ev ok m6 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ L4 ev ok S S' ∧ K8 ev ok m6 S' b' t)) ∧ K8 ev ok m6 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, G9 ev ok m6 b t⟩
  · intro S S' b t hs Z4
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, Z4.2⟩), V9 ev ok m6 hs Z4.2⟩
  · intro S S' b t hs Z4
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, Z4.2⟩), U3 ev ok m6 hs Z4.2⟩
end w19
def u4 (T : Nat) (L : List A3) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def Z1 (g : A3) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def O3 : List A3 → Nat
 | [] => 0
 | g :: L => cond (Z1 g) 1 0 + O3 L
def f9 : List A3 → Nat
 | [] => 0
 | g :: L => cond (Z1 g) 0 1 + f9 L
theorem m2 : ∀ L : List A3, f9 L + O3 L = L.length
  | [] => rfl
  | g :: L => by
      have := m2 L
      simp only [f9, O3, List.length_cons]
      cases Z1 g <;> simp only [cond] <;> omega
theorem G5 (T : Nat) (g : A3) (L : List A3) (v : Nat) :
  u4 T (g :: L) v = (decide (v ∈ g.2) || u4 T L v) := by
 simp only [u4, List.any_cons, Bool.or_assoc]
theorem K90 : z1 = Q3 := by rw [w6]; rfl
theorem H45 (T : Nat) (L : List A3) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : u4 T L u = true) :
    ((A ++ [u]).filter (u4 T L)).toFinset =
      insert u (x3 (u4 T L y) y (x3 (u4 T L x) x (A.filter (u4 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, x2, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [G5]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, S2⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases K11 : v = y
        · subst K11; exact S2 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, K11]
          rw [e, Bool.false_or] at h1
          exact h1
theorem h55 (T : Nat) (L : List A3) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : u4 T L u = true) :
    ((A ++ [u]).filter (u4 T L)).toFinset =
      insert u (x3 (u4 T L x) x (A.filter (u4 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, x2, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [G5]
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
theorem e6 (T : Nat) (L : List A3) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (r3 : x ∈ l) : x ∈ (A.filter (u4 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, G5]
 exact ⟨hx, by simp [r3]⟩
theorem last_cons (T : Nat) (g : A3) (L : List A3) (h : (I2 (g :: L)).getLast? = some T) :
  (L = [] ∧ G0 g = T) ∨ (I2 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [I2] using h
 | cons g' L => right; simpa [I2, List.getLast?_cons_cons] using h
theorem B7 (T : Nat) : ∀ (L : List A3) (A : List Nat), i3 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (I2 L).getLast? = some T) →
    K8 A5 O6 T (A.filter (u4 T L)).toFinset (f9 L) (O3 L)
  | [], A, _, _, F3 => by
      have d1 : T ∈ A := by
        rcases F3 with ⟨_, h⟩ | h
        · exact h
        · simp [I2] at h
      have e : (A.filter (u4 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, u4, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨d1, rfl⟩
      rw [e]
      exact G9 A5 O6 T _ _
  | g :: L, A, ⟨t82, ⟨g7, hm⟩, X17, X56, g39⟩, R9, F3 => by
      have s35 : (L = [] ∧ G0 g = T) ∨ (I2 L).getLast? = some T := by
        rcases F3 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : u4 T L (G0 g) = true := by
        rcases X56 with h | ⟨g', hg', hv⟩
        · rcases s35 with ⟨_, e⟩ | h'
          · simp [u4, e]
          · subst h; simp [I2] at h'
        · simp only [u4, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [G0 g]) ∨ (I2 L).getLast? = some T := by
        rcases s35 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have u7 : ∀ (b1 : G0 (o, l) < 2 ^ 64), O6 (G0 (o, l)) := fun b1 =>
        ⟨b1, g7, by rw [K90]; exact hm⟩
      rcases X17 with ⟨x, y, E3, V28, hx, hy, k9, _⟩ | ⟨x, E3, v55, hx⟩
      · simp only at E3 V28
        subst V28
        have b1 : G0 (o, [x, y]) < 2 ^ 64 := s0 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact R9 _ hx
          · exact R9 _ hy)
        have P2 : ∀ v ∈ A ++ [G0 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact R9 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact b1
        have r8 := B7 T L (A ++ [G0 (o, [x, y])]) g39 P2 hlast
        rw [H45 T L A x y _ o hu] at r8
        have P3 : f9 ((o, [x, y]) :: L) = f9 L + 1 := by
          rcases E3 with rfl | rfl <;> simp only [f9, Z1, cond] <;> omega
        have F1 : O3 ((o, [x, y]) :: L) = O3 L := by
          rcases E3 with rfl | rfl <;> simp only [O3, Z1, cond] <;> omega
        rw [P3, F1]
        have q0 : G0 (o, [x, y]) ∉ (A.filter (u4 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => t82 h.1
        rcases E3 with rfl | rfl
        · refine U3 A5 O6 T ⟨x, y, _, false, _, _, e6 T L A _ _ x hx (by simp),
            e6 T L A _ _ y hy (by simp), k9, q0, u7 b1, ?_, rfl⟩ r8
          intro i
          show (x &&& (y &&& Q3)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, i7, decide_eq_true i.isLt, Bool.and_true]
        · refine U3 A5 O6 T ⟨x, y, _, true, _, _, e6 T L A _ _ x hx (by simp),
            e6 T L A _ _ y hy (by simp), k9, q0, u7 b1, ?_, rfl⟩ r8
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at E3 v55
        subst v55
        subst E3
        have b1 : G0 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := i69 x (R9 x hx)
        have P2 : ∀ v ∈ A ++ [G0 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact R9 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact b1
        have r8 := B7 T L _ g39 P2 hlast
        rw [h55 T L A x _ _ hu] at r8
        have P3 : f9 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = f9 L := by
          simp only [f9, Z1, cond]; omega
        have F1 : O3 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = O3 L + 1 := by
          simp only [O3, Z1, cond]; omega
        rw [P3, F1]
        have q0 : G0 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (u4 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => t82 h.1
        refine V9 A5 O6 T ⟨x, _, _, e6 T L A _ _ x hx (by simp), q0, u7 b1, ?_, rfl⟩ r8
        intro i
        show (Q3 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, i7, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end G4
namespace G4
open d8
def F5 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == z1
def j3 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def T8 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def K0 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (F5 S (a ^^^ z1)) [] [j3 false a S ++ [a ^^^ z1], S ++ [a ^^^ z1]]
def z5 (S : List Nat) : List (List Nat) := S.flatMap (K0 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def Z9 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun X8 => [false, true].map (fun M5 => j3 X8 d (j3 M5 a S) ++ [g]))
def y2 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (F5 S (T8 c a d)) [] (Z9 S a d (T8 c a d))
def K9 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => y2 S p.1 p.2 false ++ y2 S p.1 p.2 true)
def I8 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (z5 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (K9 S).map (fun c => (c, b', t)))
theorem k25 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := y4 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem F30 : z1 < 2 ^ 64 := by rw [K90]; exact B6
theorem P71 {S : List Nat} {g : Nat} (hg : g ∉ S) (g7 : g ≠ 0) (hm : g ≠ z1) : F5 S g = false := by
 cases hb : F5 S g
 ·rfl
 ·exfalso
  simp only [F5, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact g7 h
  ·exact hm h
theorem R8 (k : Bool) (w : Nat) (S : List Nat) : (j3 k w S).toFinset = x3 k w S.toFinset := by
 cases k
 ·ext v
  simp only [j3, x3, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem f5 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem R90 (M5 X8 : Bool) (a d : Nat) (X : Finset Nat) : x3 M5 a (x3 X8 d X) = x3 X8 d (x3 M5 a X) := by
 ext v
 simp only [x2]
 constructor <;> rintro ⟨⟨h1, h2⟩, S2⟩ <;> exact ⟨⟨h1, S2⟩, h2⟩
theorem y42 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, g2 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl g2
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases y42 l a d ha' hd' g2 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem j13 (c : Bool) (a d i : Nat) : (T8 c a d).testBit i = T7 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [T8, T7, cond, Nat.testBit_and]
 ·simp only [T8, T7, cond, Nat.testBit_or]
theorem C65 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : T8 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem T24 (c : Bool) (a d : Nat) : T8 c a d = T8 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem W53 (S : List Nat) (a d g : Nat) (M5 X8 : Bool) : j3 X8 d (j3 M5 a S) ++ [g] ∈ Z9 S a d g := by
 cases M5 <;> cases X8 <;> simp [Z9]
theorem t89 {S : List Nat} (p3 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : V7 A5 O6 S.toFinset S') : ∃ c ∈ z5 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, P7, u7, S0, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have s61 := p3 a ha'
 have d73 : z = a ^^^ z1 := by
  apply k25 u7.1 (Nat.xor_lt_two_pow s61 F30)
  intro i
  have := S0 i
  simp only [A5] at this
  rw [this, Nat.testBit_xor, F7, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst d73
 have hb := P71 (S := S) (fun h => P7 (List.mem_toFinset.2 h)) u7.2.1 u7.2.2
 refine ⟨j3 k a S ++ [a ^^^ z1], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold K0
  rw [hb]
  cases k <;> simp [j3]
 ·rw [f5, R8]
theorem r72 {S : List Nat} (p3 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : L4 A5 O6 S.toFinset S') : ∃ c ∈ K9 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, M5, X8, ha, hd, g2, hg, u7, S0, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have s46 : g = T8 c a d := by
  apply k25 u7.1 (C65 c (p3 a ha') (p3 d hd'))
  intro i
  have := S0 i
  simp only [A5] at this
  rw [this, j13]
 subst s46
 have hb := P71 (S := S) (fun h => hg (List.mem_toFinset.2 h)) u7.2.1 u7.2.2
 have hc : ∀ (x y : Nat), T8 c x y = T8 c a d → F5 S (T8 c x y) = false →
   ∀ M5 X8, j3 X8 y (j3 M5 x S) ++ [T8 c a d] ∈ y2 S x y false ++ y2 S x y true := by
  intro x y e W52 M5 X8
  cases c
  ·apply List.mem_append_left
   unfold y2
   rw [W52, ← e]
   exact W53 S x y _ M5 X8
  ·apply List.mem_append_right
   unfold y2
   rw [W52, ← e]
   exact W53 S x y _ M5 X8
 rcases y42 S a d ha' hd' g2 with hp | hp
 ·refine ⟨j3 X8 d (j3 M5 a S) ++ [T8 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb M5 X8⟩, ?_⟩
  rw [f5, R8, R8]
 ·have e := T24 c d a
  refine ⟨j3 M5 a (j3 X8 d S) ++ [T8 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) X8 M5⟩, ?_⟩
  rw [f5, R8, R8, R90]
def B5 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: B5 x l)
def w1 : List Nat → List Nat
 | [] => []
 | x :: l => B5 x (w1 l)
theorem M25 (x v : Nat) : ∀ l : List Nat, v ∈ B5 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [B5]
  | y :: l => by
      unfold B5
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, M25 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem E91 (v : Nat) : ∀ l : List Nat, v ∈ w1 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [w1, M25, E91 v l, List.mem_cons]
theorem K94 (l : List Nat) : (w1 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, E91]
abbrev N7 := List Nat × Nat × Nat
def nth : List N7 → Nat → Option N7
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List N7) (n : Nat) (e : N7), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def J2 (D : List N7) (i : Nat) (k : N7) : Bool :=
 match nth D i with
 | some e => decide (e = (w1 k.1, k.2.1, k.2.2))
 | none => false
def E9 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => E9 l ++ (E9 l).map (fun s => a :: s)
theorem r5 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ E9 l
  | [] => by simp [E9]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (r5 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, r5 p l, rfl⟩)
def S5 (B : Nat) : List N7 := (E9 A9).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end G4
namespace H7
open d8 K2 G4
def h8 (k : Bool) (w : Nat) (L : List o3) : List o3 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem a9 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem f4 (k : Bool) (w : Nat) (L : List o3) : (h8 k w L).map Prod.fst = j3 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => a9 e.1 w))
 ·rfl
def E4 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g z1
theorem D32 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem Y1 (S : List Nat) (g : Nat) : E4 S g = F5 S g := by
 simp only [E4, F5, D32]
theorem D5 {k : Bool} {w : Nat} {L : List o3} {e : o3} (h : e ∈ h8 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem w8 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, w8 F G f F' h l]
def J4 (L : List o3) (a : o3) : List (List o3) :=
 cond (E4 (L.map Prod.fst) (a.1 ^^^ z1)) [] [h8 false a.1 L ++ [Y8 a], L ++ [Y8 a]]
def b6 (L : List o3) : List (List o3) := L.flatMap (J4 L)
theorem L33 (L : List o3) (a : o3) : (J4 L a).map (List.map Prod.fst) = K0 (L.map Prod.fst) a.1 := by
 unfold J4 K0
 rw [Y1]
 cases F5 (L.map Prod.fst) (a.1 ^^^ z1)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, f4]
  rfl
 ·rfl
theorem M15 (L : List o3) : (b6 L).map (List.map Prod.fst) = z5 (L.map Prod.fst) :=
 w8 _ _ _ _ (L33 L) L
def i5 : List o3 → List (o3 × o3)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ i5 l
theorem w22 : ∀ L : List o3, (i5 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [i5, pairs, List.map_append, List.map_map, List.map_cons, w22 l]
    rfl
theorem d9 : ∀ (L : List o3) (p : o3 × o3), p ∈ i5 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [i5] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := d9 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def z4 (L : List o3) (a d g : o3) : List (List o3) :=
 [false, true].flatMap (fun X8 => [false, true].map (fun M5 => h8 X8 d.1 (h8 M5 a.1 L) ++ [g]))
def Q4 (L : List o3) (a d : o3) (c : Bool) : List (List o3) :=
 cond (E4 (L.map Prod.fst) (T8 c a.1 d.1)) [] (z4 L a d (T0 c a d))
def a7 (L : List o3) : List (List o3) :=
 (i5 L).flatMap (fun p => Q4 L p.1 p.2 false ++ Q4 L p.1 p.2 true)
theorem K3 (c : Bool) (a d : o3) : (T0 c a d).1 = T8 c a.1 d.1 := by
 cases c <;> rfl
theorem F42 (L : List o3) (a d g : o3) : (z4 L a d g).map (List.map Prod.fst) = Z9 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [z4, Z9, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, f4]
theorem f65 (L : List o3) (a d : o3) (c : Bool) :
  (Q4 L a d c).map (List.map Prod.fst) = y2 (L.map Prod.fst) a.1 d.1 c := by
 unfold Q4 y2
 rw [Y1]
 cases F5 (L.map Prod.fst) (T8 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [F42, K3]
 ·rfl
theorem O51 (L : List o3) : (a7 L).map (List.map Prod.fst) = K9 (L.map Prod.fst) := by
 unfold a7 K9
 rw [← w22]
 exact w8 (fun p : o3 × o3 => Q4 L p.1 p.2 false ++ Q4 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : o3 × o3 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => y2 (L.map Prod.fst) p.1 p.2 false ++ y2 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, f65, f65]) _
def l7 (L : List o3) (b t : Nat) : List (List o3 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (b6 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (a7 L).map (fun c => (c, b', t)))
theorem N75 (L : List o3) (b t : Nat) :
    (l7 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = I8 (L.map Prod.fst) b t := by
  unfold l7 I8
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (b6 L)) =
        List.map (fun c => (c, b, t')) (z5 (L.map Prod.fst))
      rw [← M15, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (a7 L)) =
        List.map (fun c => (c, b', t)) (K9 (L.map Prod.fst))
      rw [← O51, List.map_map, List.map_map]
      rfl
theorem g58 {L : List o3} (hL : ∀ e ∈ L, Good e) {c : List o3} (hc : c ∈ b6 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold J4 at hc
 rw [Y1] at hc
 cases hb : F5 (L.map Prod.fst) (a.1 ^^^ z1)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (D5 he)
  ·rw [List.mem_singleton.1 he]; exact Q85 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact Q85 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem g56 {L : List o3} (hL : ∀ e ∈ L, Good e) {a d g : o3} (hg : Good g) {c : List o3}
  (hc : c ∈ z4 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨X8, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨M5, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (D5 (D5 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem T71 {L : List o3} (hL : ∀ e ∈ L, Good e) {a d : o3} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List o3} (hc : c ∈ Q4 L a d cc) : ∀ e ∈ c, Good e := by
 unfold Q4 at hc
 rw [Y1] at hc
 cases hb : F5 (L.map Prod.fst) (T8 cc a.1 d.1)
 ·rw [hb] at hc
  exact g56 hL (A44 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem c91 {L : List o3} (hL : ∀ e ∈ L, Good e) {c : List o3} (hc : c ∈ a7 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := d9 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact T71 hL h2.1 h2.2 false hc
 ·exact T71 hL h2.1 h2.2 true hc
theorem o20 {L : List o3} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List o3 × Nat × Nat}
    (hk : k ∈ l7 L b t) : ∀ e ∈ k.1, Good e := by
  unfold l7 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact g58 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact c91 hL hc
theorem F17 {S : List Nat} {g : Nat} (h : F5 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [F5, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem e7 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, e7 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem H5 (k : Bool) (w : Nat) (S : List Nat) : (j3 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem b24 {L : List o3} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List o3 × Nat × Nat}
    (hk : k ∈ l7 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold l7 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold J4 at hc
      rw [Y1] at hc
      cases hb : F5 (L.map Prod.fst) (a.1 ^^^ z1)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := F17 hb
        rcases hc with rfl | rfl
        · show ((h8 false a.1 L ++ [Y8 a]).map Prod.fst).Nodup
          rw [List.map_append, f4]
          exact e7 _ _ (hL.sublist (H5 _ _ _)) (fun h => hg ((H5 _ _ _).subset h))
        · show ((L ++ [Y8 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact e7 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ Q4 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold Q4 at hc
        rw [Y1] at hc
        cases hb : F5 (L.map Prod.fst) (T8 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := F17 hb
          obtain ⟨X8, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨M5, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, f4, f4]
          have hs := (H5 X8 p.2.1 _).trans (H5 M5 p.1.1 (L.map Prod.fst))
          refine e7 _ (T0 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [K3]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def P6 : List o3 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (P6 l)
theorem q40 (i : Nat) : ∀ (l : List o3) (u : o3), u ∈ l → u.2.2.2.2.testBit i = true → (P6 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [P6, F2]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [q40 i l u hu h, Bool.or_true]
theorem e8 {T : Nat} {TD : o3} {L : List o3} (ok : Nat → Prop) (b t : Nat) (d1 : TD.1 = T) (P9 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : Q8 TD (P6 L) = true) : ¬ K8 A5 ok T (L.map Prod.fst).toFinset b t := by
 intro H6
 have X5 := (Z2 A5 (g3 T) ok T (fun _ => rfl) H6).1
 unfold Q8 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := L9 h
 obtain ⟨y7, j5⟩ := (I6 P9 i).1 h1
 rw [d1] at j5
 obtain ⟨w, hw, X4⟩ := X5 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ j5
 obtain ⟨e, he, rfl⟩ := J6 hw
 have S2 : e.2.2.2.2.testBit i = true := (I6 (hL e he) i).2 ⟨y7, X4⟩
 rw [q40 i L e he S2] at h2
 exact Bool.noConfusion h2
def N14 (TD : o3) (D : List N7) (L : List o3) (b t c x : Nat) : Bool :=
 match c with
 | 0 => Q8 TD (P6 L)
 | 1 => W1 L b
 | 2 => y9 TD L t
 | 3 => O7 TD L t
 | 4 => N0 TD L b false x
 | 5 => N0 TD L b true x
 | _ => J2 D x (L.map Prod.fst, b, t)
def P4 (TD : o3) (D : List N7) (L : List o3) (b t H : Nat) : Bool := N14 TD D L b t (H % 8) (H / 8 % 65536)
theorem B84 {T : Nat} {TD : o3} {D : List N7} {L : List o3} {b t H : Nat} (d1 : TD.1 = T)
    (P9 : Good TD) (hL : ∀ e ∈ L, Good e) (W7 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (w1 (L.map Prod.fst), b, t) → ¬ y5 T e.1 e.2.1 e.2.2)
    (h : P4 TD D L b t H = true) : ¬ y5 T (L.map Prod.fst) b t := by
  unfold P4 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact e8 O6 b t d1 P9 hL h
  | 1, h => exact W8 O6 b t W7 h
  | 2, h => exact k4 O6 b t d1 P9 hL h
  | 3, h => exact O67 O6 b t d1 P9 hL h
  | 4, h => exact n0 O6 t d1 P9 hL W7 h
  | 5, h => exact n0 O6 t d1 P9 hL W7 h
  | n + 6, h =>
    change J2 D x (L.map Prod.fst, b, t) = true at h
    intro H6
    unfold J2 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show K8 A5 O6 T (w1 (L.map Prod.fst)).toFinset b t
      rw [K94]
      exact H6
def z93 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def e9 (TD : o3) (D : List N7) : List (List o3 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: n4, H => P4 TD D k.1 k.2.1 k.2.2 H && e9 TD D n4 (z93 H)
theorem Y5 (TD : o3) (D : List N7) : ∀ (n4 : List (List o3 × Nat × Nat)) (H : Nat), e9 TD D n4 H = true →
    ∀ k ∈ n4, ∃ H', P4 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: n4, H, h, k, hk => by
    simp only [e9, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact Y5 TD D n4 _ h.2 k hk
theorem n9 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (n9 l)
def o9 : List o3 → List (List o3)
 | [] => [[]]
 | a :: l => o9 l ++ (o9 l).map (fun s => a :: s)
theorem x94 : ∀ L : List o3, (o9 L).map (List.map Prod.fst) = E9 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold o9 E9
    rw [← x94 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem l1 : ∀ (L R : List o3), R ∈ o9 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [o9, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (l1 l R h e he)
    · obtain ⟨g8, w5, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (l1 l g8 w5 e he)
def R4 : List o3 := A9.map mkD
def V6 (B : Nat) : List (List o3 × Nat × Nat) :=
 (o9 R4).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem V32 (B : Nat) : (V6 B).map (fun k => (k.1.map Prod.fst, k.2)) = S5 B := by
 unfold V6 S5
 rw [w8 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), x94, R4, n9]
theorem K16 {B : Nat} {k : List o3 × Nat × Nat} (hk : k ∈ V6 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, O4, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (l1 _ R O4 e he)
 exact B1 (h9 w hw)
theorem p5 : ∀ (L R : List o3), R ∈ o9 L → R.Sublist L
  | [], R, h => by
    simp only [o9, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (p5 l R h).cons a
    · obtain ⟨g8, w5, rfl⟩ := List.mem_map.1 h
      exact (p5 l g8 w5).cons_cons a
theorem C36 : A9.Nodup := by decide +kernel
theorem b27 {B : Nat} {k : List o3 × Nat × Nat} (hk : k ∈ V6 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, O4, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (p5 _ R O4).map Prod.fst
 rw [R4, n9] at this
 exact C36.sublist this
end H7
namespace f1
open d8 K2 G4 H7
def Q1 (f0 X0 : Nat) (e : o3) : Nat := Nat.land f0 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 X0))
def E0 (n b' t51 F90 L12 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - t51) || !(Nat.beq (Nat.land F90 L12) F90)
def Y0 (L : List o3) (n b' e5 sd : Nat) (a d g : o3) : List (List o3 × Bool) :=
  [false, true].flatMap (fun X8 => [false, true].map (fun M5 =>
    (h8 X8 d.1 (h8 M5 a.1 L) ++ [g],
      E0 n b' (k7 (!M5) + k7 (!X8)) (Nat.lor (cond M5 0 e5) (cond X8 0 sd)) g.2.2.2.2)))
def M8 (L : List o3) (n b' e5 sd : Nat) (a d : o3) (c : Bool) : List (List o3 × Bool) :=
 cond (E4 (L.map Prod.fst) (T8 c a.1 d.1)) [] (Y0 L n b' e5 sd a d (T0 c a d))
def W0 (L : List o3) (n b' e5 sd : Nat) (a d : o3) : List (List o3 × Bool) :=
 M8 L n b' e5 sd a d false ++ M8 L n b' e5 sd a d true
def T9 (L : List o3) (n b' f0 X0 : Nat) : List (List o3 × Bool) :=
 (i5 L).flatMap (fun p => W0 L n b' (Q1 f0 X0 p.1) (Q1 f0 X0 p.2) p.1 p.2)
def M6 (t' C4 J3 : Nat) (z : o3) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land C4 (Nat.lor J3 (Nat.land z.2.1 z.2.2.2.2))) C4)
def J0 (L : List o3) (n b t' C4 J3 : Nat) (a : o3) : List (List o3 × Bool) :=
  cond (E4 (L.map Prod.fst) (a.1 ^^^ z1)) []
    [(h8 false a.1 L ++ [Y8 a], Nat.blt (b + 1) n || M6 t' C4 J3 (Y8 a)),
     (L ++ [Y8 a], Nat.blt (b + 1) (n + 1) || M6 t' C4 J3 (Y8 a))]
def m5 (L : List o3) (n b t' C4 J3 : Nat) : List (List o3 × Bool) := L.flatMap (J0 L n b t' C4 J3)
def d4 (L : List o3) (n b t f0 X0 C4 J3 : Nat) : List (List o3 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (m5 L n b t' C4 J3).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (T9 L n b' f0 X0).map (fun c => (c.1, b', t, c.2)))
theorem X3 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, X3 F G F' h l]
theorem u81 (L : List o3) (n b' e5 sd : Nat) (a d g : o3) :
  (Y0 L n b' e5 sd a d g).map Prod.fst = z4 L a d g := rfl
theorem f68 (L : List o3) (n b' e5 sd : Nat) (a d : o3) (c : Bool) :
  (M8 L n b' e5 sd a d c).map Prod.fst = Q4 L a d c := by
 unfold M8 Q4
 cases E4 (L.map Prod.fst) (T8 c a.1 d.1)
 ·exact u81 L n b' e5 sd a d _
 ·rfl
theorem z42 (L : List o3) (n b' f0 X0 : Nat) : (T9 L n b' f0 X0).map Prod.fst = a7 L := by
 unfold T9 a7
 exact X3 _ _ _ (fun p => by rw [W0, List.map_append, f68, f68]) _
theorem J44 (L : List o3) (n b t' C4 J3 : Nat) (a : o3) :
  (J0 L n b t' C4 J3 a).map Prod.fst = J4 L a := by
 unfold J0 J4
 cases E4 (L.map Prod.fst) (a.1 ^^^ z1) <;> rfl
theorem x28 (L : List o3) (n b t' C4 J3 : Nat) : (m5 L n b t' C4 J3).map Prod.fst = b6 L :=
 X3 _ _ _ (J44 L n b t' C4 J3) L
theorem L18 (L : List o3) (n b t f0 X0 C4 J3 : Nat) :
    (d4 L n b t f0 X0 C4 J3).map (fun k => (k.1, k.2.1, k.2.2.1)) = l7 L b t := by
  unfold d4 l7
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (m5 L n b t' C4 J3)) =
        List.map (fun c => (c, b, t')) (b6 L)
      rw [← x28 L n b t' C4 J3, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (T9 L n b' f0 X0)) =
        List.map (fun c => (c, b', t)) (a7 L)
      rw [← z42 L n b' f0 X0, List.map_map, List.map_map]
      rfl
theorem B18 (w : Nat) : ∀ L : List o3, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have E1 := B18 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have W3 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [a9]
        simp only [bne_iff_ne, ne_eq]
        intro T6
        exact h.1 (by rw [hw, ← T6]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [a9, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 W3, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [a9]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem q5 (k : Bool) (w : Nat) (L : List o3) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (h8 k w L).length + k7 (!k) := by
 cases k
 ·exact B18 w L h
 ·simp [h8, k7]
theorem B19 (k : Bool) (w : Nat) (L : List o3) (h : (L.map Prod.fst).Nodup) : ((h8 k w L).map Prod.fst).Nodup := by
 rw [f4]
 exact h.sublist (H5 _ _ _)
theorem l67 {w : Nat} {L : List o3} {e : o3} (h : e ∈ h8 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [a9] at h2
 simpa using h2
theorem b49 (i : Nat) : ∀ l : List o3, (P6 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [P6] at h
  | v :: l, h => by
    rw [P6, F2] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := b49 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem p48 {TD : o3} {L l4 : List o3} {a g : o3} {i : Nat} (W7 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (Q1 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (w2 : ∀ e ∈ l4, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : Q8 TD (P6 l4) = true := by
 unfold Q1 at hs
 rw [U4, u9, U4] at hs
 have d1 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have R9 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [R9]; cases (acc L 0 0).2.testBit i <;> simp
 have p4 : (P6 l4).testBit i = false := by
  cases E3 : (P6 l4).testBit i
  ·rfl
  ·obtain ⟨u, hu, d6⟩ := b49 i l4 E3
   rcases w2 u hu with rfl | ⟨Q2, X4⟩
   ·rw [hg] at d6; exact absurd d6 Bool.noConfusion
   ·have f56 : u ≠ a := fun h => X4 (by rw [h])
    rw [T2 i L 0 0 u a Q2 ha f56 d6 R9] at hC
    exact absurd hC Bool.noConfusion
 unfold Q8
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (P6 l4)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have S2 : (Nat.land TD.2.2.2.2 (P6 l4)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [U4, d1, p4] at S2
  exact absurd S2 (by decide)
theorem F44 {TD : o3} {L : List o3} {a d g : o3} {b' : Nat} (W7 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List o3 × Bool}
  (hc : c ∈ Y0 L L.length b' (Q1 TD.2.2.2.2 (acc L 0 0).2 a) (Q1 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : W1 c.1 b' = true ∨ Q8 TD (P6 c.1) = true := by
 obtain ⟨X8, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨M5, -, rfl⟩ := List.mem_map.1 hc
 simp only [E0, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (h8 X8 d.1 (h8 M5 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := q5 M5 a.1 L W7
  have h2 := q5 X8 d.1 (h8 M5 a.1 L) (B19 M5 a.1 L W7)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := L9 hf
  rw [F2] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases M5
   ·refine p48 W7 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (l67 (D5 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases X8
   ·refine p48 W7 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := l67 he
     exact Or.inr ⟨D5 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem f83 {TD : o3} {L : List o3} {b' : Nat} (W7 : (L.map Prod.fst).Nodup) {c : List o3 × Bool}
  (hc : c ∈ T9 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  W1 c.1 b' = true ∨ Q8 TD (P6 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := d9 L p hp
 have key : ∀ cc, c ∈ M8 L L.length b' (Q1 TD.2.2.2.2 (acc L 0 0).2 p.1) (Q1 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → W1 c.1 b' = true ∨ Q8 TD (P6 c.1) = true := by
  intro cc hc
  unfold M8 at hc
  cases hb : E4 (L.map Prod.fst) (T8 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact F44 W7 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem q63 (i : Nat) : ∀ (l : List o3) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases q63 i l _ h with h | ⟨u, hu, h⟩
    · rw [F2] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem B20 {TD : o3} {L l4 : List o3} {z : o3} {t' : Nat}
  (w2 : ∀ e ∈ l4, e ∈ L ∨ e = z)
  (h : M6 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : y9 TD l4 t' = true := by
 unfold M6 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨I0, h⟩ := h
 obtain ⟨i, h1, h2⟩ := L9 h
 rw [F2, Bool.or_eq_false_iff] at h2
 have p4 : (nl l4 0).testBit i = false := by
  cases E3 : (nl l4 0).testBit i
  ·rfl
  ·rcases q63 i l4 0 E3 with g7 | ⟨u, hu, d6⟩
   ·simp at g7
   ·rcases w2 u hu with Q2 | rfl
    ·rw [s5 i L 0 u Q2 d6] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [d6] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold y9 N8
 rw [I0, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl l4 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have S2 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl l4 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [U4 (Nat.land TD.2.1 TD.2.2.2.2), h1, p4] at S2
  exact absurd S2 (by decide)
theorem l94 {TD : o3} {L : List o3} {b t' : Nat} (W7 : (L.map Prod.fst).Nodup) {c : List o3 × Bool}
  (hc : c ∈ m5 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  W1 c.1 b = true ∨ y9 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold J0 at hc
 cases hb : E4 (L.map Prod.fst) (a.1 ^^^ z1)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || M6 t' _ (nl L 0) (Y8 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (h8 false a.1 L ++ [Y8 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := q5 false a.1 L W7
    simp only [k7, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine B20 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (D5 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || M6 t' _ (nl L 0) (Y8 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [Y8 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine B20 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem X39 {TD : o3} {L : List o3} {b t : Nat} (W7 : (L.map Prod.fst).Nodup)
    {k : List o3 × Nat × Nat × Bool}
    (hk : k ∈ d4 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    W1 k.1 k.2.1 = true ∨ Q8 TD (P6 k.1) = true ∨ y9 TD k.1 k.2.2.1 = true := by
  unfold d4 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases l94 W7 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases f83 W7 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def N9 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => N9 l n
theorem R5 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), N9 l n = some e → e ∈ l
  | [], _, _, h => by simp [N9] at h
  | x :: l, 0, e, h => by
      simp only [N9, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (R5 l n e h)
def C9 (P5 : List (List (List N7))) (x : Nat) : Option N7 :=
  match N9 P5 (x / 128) with
  | some D2 =>
    match N9 D2 (x / 8 % 16) with
    | some F6 => N9 F6 (x % 8)
    | none => none
  | none => none
theorem d58 (P5 : List (List (List N7))) (x : Nat) (e : N7) (h : C9 P5 x = some e) :
  ∃ D2 ∈ P5, ∃ F6 ∈ D2, e ∈ F6 := by
 unfold C9 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i F6 h1
   exact ⟨D2, R5 _ _ _ h2, F6, R5 _ _ _ h1, R5 _ _ _ h⟩
  ·cases h
 ·cases h
def w0 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && w0 l m
 | _, _ => false
theorem s56 : ∀ (l m : List Nat), w0 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [w0] at h
  | _ :: _, [], h => by simp [w0] at h
  | a :: l, b :: m, h => by
    simp only [w0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, s56 l m h.2]
def D0 (e k : N7) : Bool := w0 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem y97 {e k : N7} (h : D0 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [D0, Bool.and_eq_true] at h
 rw [s56 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def j9 (P5 : List (List (List N7))) (i : Nat) (k : N7) : Bool :=
 match C9 P5 i with
 | some e => D0 e (w1 k.1, k.2.1, k.2.2)
 | none => false
def H9 (TD : o3) (P5 : List (List (List N7))) (L : List o3) (b t c x : Nat) : Bool :=
 match c with
 | 0 => Q8 TD (P6 L)
 | 1 => W1 L b
 | 2 => y9 TD L t
 | 3 => O7 TD L t
 | 4 => N0 TD L b false x
 | 5 => N0 TD L b true x
 | _ => j9 P5 x (L.map Prod.fst, b, t)
def J5 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def z8 (X : List (List (List (N7 × Nat)))) : List (List (List N7)) := X.map (List.map (List.map Prod.fst))
theorem h21 {α : Type} {X : List (List (List α))} {e : α} : e ∈ J5 X ↔ ∃ X0 ∈ X, ∃ g9 ∈ X0, e ∈ g9 := by
 unfold J5
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, F3, he⟩
  obtain ⟨X0, Q0, rfl⟩ := List.mem_map.1 F3
  obtain ⟨g9, D7, S95⟩ := List.mem_flatten.1 he
  exact ⟨X0, Q0, g9, D7, S95⟩
 ·rintro ⟨X0, Q0, g9, D7, he⟩
  exact ⟨X0.flatten, List.mem_map.2 ⟨X0, Q0, rfl⟩, List.mem_flatten.2 ⟨g9, D7, he⟩⟩
theorem C80 {X : List (List (List (N7 × Nat)))} {e : N7} (h : ∃ D2 ∈ z8 X, ∃ F6 ∈ D2, e ∈ F6) :
  e ∈ (J5 X).map Prod.fst := by
 obtain ⟨D2, h43, F6, r18, he⟩ := h
 obtain ⟨X0, Q0, rfl⟩ := List.mem_map.1 h43
 obtain ⟨g9, D7, rfl⟩ := List.mem_map.1 r18
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, h21.2 ⟨X0, Q0, g9, D7, hp⟩, rfl⟩
theorem r84 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun X0 => X0.all (fun g9 => g9.all p)) = true) : (J5 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨X0, Q0, g9, D7, he⟩ := h21.1 he
 have h2 := List.all_eq_true.1 (h X0 Q0) g9 D7
 exact List.all_eq_true.1 h2 e he
def O33 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match N9 W (i / 64) with
  | some a =>
    match N9 a (i / 8 % 8) with
    | some b => (N9 b (i % 8)).getD 0
    | none => 0
  | none => 0
def S8 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => O33 W (v % 2 ^ w) :: S8 W w n (v / 2 ^ w)
def Z57 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (N7 × Nat) :=
 l.map (fun e => ((S8 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem U50 {T : Nat} {TD : o3} {P5 : List (List (List N7))} {L : List o3} {b t c x : Nat} (d1 : TD.1 = T)
    (P9 : Good TD) (hL : ∀ e ∈ L, Good e) (W7 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ P5, ∃ F6 ∈ D2, e ∈ F6) → e = (w1 (L.map Prod.fst), b, t) → ¬ y5 T e.1 e.2.1 e.2.2)
    (h : H9 TD P5 L b t c x = true) : ¬ y5 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact e8 O6 b t d1 P9 hL h
  | 1, h => exact W8 O6 b t W7 h
  | 2, h => exact k4 O6 b t d1 P9 hL h
  | 3, h => exact O67 O6 b t d1 P9 hL h
  | 4, h => exact n0 O6 t d1 P9 hL W7 h
  | 5, h => exact n0 O6 t d1 P9 hL W7 h
  | n + 6, h =>
    change j9 P5 x (L.map Prod.fst, b, t) = true at h
    intro H6
    unfold j9 at h
    cases he : C9 P5 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := y97 h
      apply hD e (d58 P5 _ e he) e1
      rw [e1]
      show K8 A5 O6 T (w1 (L.map Prod.fst)).toFinset b t
      rw [K94]
      exact H6
def K48 (V3 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + V3)))
end f1
namespace G6
open d8 K2 G4 H7 f1
def Q7 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (N7 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((S8 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: Q7 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def N3 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem g4 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : N3 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def A2 (TD : o3) (P5 : List (List (List N7))) (V3 m : Nat) (L : List o3) (b t H : Nat) : Bool :=
 H9 TD P5 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ V3))
def X2 (TD : o3) (P5 : List (List (List N7))) (V3 : Nat) (S : List Nat) (g : Nat) (L : List o3) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (E4 S g) (some H) (cond (A2 TD P5 V3 m L b t H) (some (K48 V3 m H)) none))
theorem C92 {TD : o3} {P5 : List (List (List N7))} {V3 : Nat} {S : List Nat} {g : Nat} {L : List o3}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : X2 TD P5 V3 S g L m b t f H = some r) :
  f = true ∨ E4 S g = true ∨ ∃ c x, H9 TD P5 L b t c x = true := by
 cases f
 ·cases hb : E4 S g
  ·cases hk : A2 TD P5 V3 m L b t H
   ·unfold X2 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem t33 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def s8 (L : List o3) (a d g : o3) (M5 X8 : Bool) : List o3 := h8 X8 d.1 (h8 M5 a.1 L) ++ [g]
def a6 (n b' e5 sd : Nat) (g : o3) (M5 X8 : Bool) : Bool :=
 E0 n b' (k7 (!M5) + k7 (!X8)) (Nat.lor (cond M5 0 e5) (cond X8 0 sd)) g.2.2.2.2
def t4 (TD : o3) (P5 : List (List (List N7))) (V3 : Nat) (L : List o3) (n b t' C4 J3 : Nat) :
    List o3 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    N3 (X2 TD P5 V3 (L.map Prod.fst) (a.1 ^^^ z1) (h8 false a.1 L ++ [Y8 a]) n b t'
        (Nat.blt (b + 1) n || M6 t' C4 J3 (Y8 a)) H) fun H1 =>
    N3 (X2 TD P5 V3 (L.map Prod.fst) (a.1 ^^^ z1) (L ++ [Y8 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || M6 t' C4 J3 (Y8 a)) H1) fun H2 =>
    t4 TD P5 V3 L n b t' C4 J3 l H2
theorem H95 {TD : o3} {P5 : List (List (List N7))} {V3 : Nat} {L : List o3} {n b t' C4 J3 : Nat} :
    ∀ (l : List o3) (H r : Nat), t4 TD P5 V3 L n b t' C4 J3 l H = some r →
    ∀ a ∈ l, ∀ k ∈ J0 L n b t' C4 J3 a, k.2 = true ∨ ∃ cc x, H9 TD P5 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold t4 at h
    obtain ⟨H1, h1, h⟩ := g4 h
    obtain ⟨H2, h2, S2⟩ := g4 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold J0 at hk
      cases hb : E4 (L.map Prod.fst) (a.1 ^^^ z1)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact t33 hb (C92 h1)
        · exact t33 hb (C92 h2)
      · rw [hb] at hk
        simp at hk
    · exact H95 l H2 r S2 a ha k hk
theorem q20 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def Q5 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem F93 (x k m p : Nat) : (Q5 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold Q5
 rw [F2, U4, j6, u9, U4]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def u0 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem l0 {g h w x m : Nat} (hx : u0 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (Z22 : h < g)
    (q83 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (F59 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (A96 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    u0 h w (Q5 x (63 * h) m) := by
  intro p
  have m93 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [F93, hx p, hx (p - 63 * h), hm p, m93]
  constructor
  · rintro (⟨⟨h1, -, S2⟩, -, h5⟩ | ⟨g7, ⟨h1, h2, S2⟩, Q9⟩)
    · obtain ⟨e1, e2⟩ := q83 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact S2⟩
    · have l6 : ¬ (p - 63 * h) % (64 * g) < h := fun u5 => Q9 ⟨h1, u5⟩
      obtain ⟨e1, e2, O5⟩ := A96 p g7 h1 h2 l6
      exact ⟨e1, e2, by rw [← O5]; exact S2⟩
  · rintro ⟨h1, h2, S2⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := q83 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact S2⟩, h1, c⟩
    · obtain ⟨e1, e2, O5, J7⟩ := F59 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [J7]; exact S2⟩, fun u5 => absurd u5.2 (by omega)⟩
def C7 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (C7 G h n) G)
theorem v9 (G h : Nat) (u5 : h ≤ G) : ∀ n p, (C7 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [C7]
  | n + 1, p => by
    rw [C7, F2, j6, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, v9 G h u5 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, S2⟩)
        · omega
        · exact ⟨by omega, S2⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem M46 : ∀ p, (C7 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 v9 4096 32 (by decide) 1
theorem k97 : ∀ p, (C7 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 v9 2048 16 (by decide) 2
theorem p72 : ∀ p, (C7 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 v9 1024 8 (by decide) 4
theorem H34 : ∀ p, (C7 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 v9 512 4 (by decide) 8
theorem O99 : ∀ p, (C7 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 v9 256 2 (by decide) 16
theorem E46 : ∀ p, (C7 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 v9 128 1 (by decide) 32
def t7 (w : Nat) : Nat :=
 Q5 (Q5 (Q5 (Q5 (Q5 (Q5 w (63 * 32) (C7 4096 32 1)) (63 * 16) (C7 2048 16 2)) (63 * 8) (C7 1024 8 4))
  (63 * 4) (C7 512 4 8)) (63 * 2) (C7 256 2 16)) (63 * 1) (C7 128 1 32)
theorem C20 {w : Nat} (hw : w < 2 ^ 64) : t7 w = Z8 w := by
 have g7 : u0 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [S84 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := l0 g7 M46 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := l0 h1 k97 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have S2 := l0 h2 p72 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have Q9 := l0 S2 H34 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := l0 Q9 O99 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have l6 := l0 h5 E46 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold t7
 rw [l6 p, V5]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨W4, o1, b9⟩
  exact ⟨⟨W4, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact b9⟩
 ·rintro ⟨⟨W4, o1⟩, b9⟩
  exact ⟨W4, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact b9⟩
def J75 (w : Nat) : o3 := x6 w (t7 w)
theorem L77 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map J75 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, L77 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show x6 w (t7 w) :: _ = x6 w (Z8 w) :: _
    rw [C20 (h w (List.mem_cons_self ..))]
end G6
namespace G6
open d8 K2 G4 H7 f1
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section K46
variable {T : Nat} {TD : o3} {L : List o3}
theorem l2 (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e) {X0 : Nat} (Q0 : Sub (acc L 0 0).2 X0)
  {e : o3} (he : e ∈ L) {p : Nat} (h : (C5 TD e X0).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, g5 A5 (g3 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold C5 i2 at h
 simp only [U4, y8, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, Y3⟩ := (U0 _ _).1 h1
 simp only [u9, U4] at Y3
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   X0.testBit (p + j) = false := by
  revert Y3
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases X0.testBit (p + j) <;> simp
 obtain ⟨B9, l8, I5⟩ := hu
 rw [I6 P9, e1, e2, d1] at B9
 have G8 := (I6 (hL e he) _).1 l8
 rw [e1, e2] at G8
 refine ⟨⟨j, hj⟩, B9.2, G8.2, fun v hv Z5 => ?_⟩
 obtain ⟨e', j8, rfl⟩ := J6 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra X4
 have S2 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [I6 (hL e' j8), e1, e2]; exact ⟨B9.1, X4⟩
 have r7 : e' ≠ e := fun g7 => Z5 (by rw [g7])
 have Q9 := Q0 _ (T2 (p + j) L 0 0 e' e j8 he r7 S2 l8)
 rw [I5] at Q9
 exact Bool.noConfusion Q9
theorem i84 (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e) {X0 : Nat} (Q0 : Sub (acc L 0 0).2 X0)
    {e e' : o3} (he : e ∈ L) (j8 : e' ∈ L)
    (X4 : e.1 ≠ e'.1) (h : pr (e, C5 TD e X0) (e', C5 TD e' X0) = true) :
    U5 A5 (g3 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : o3, Good f → n7 (Nat.land (C5 TD e X0) (C5 TD e' X0)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, g5 A5 (g3 T) (L.map Prod.fst).toFinset e.1 x ∧
        g5 A5 (g3 T) (L.map Prod.fst).toFinset e'.1 x ∧
        g5 A5 (g3 T) (L.map Prod.fst).toFinset e.1 y ∧
        g5 A5 (g3 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, q6, h1, h2, S2, Q9⟩ := i6 hv
    rw [U4, Bool.and_eq_true] at h1 h2
    obtain ⟨W4, o1, b9⟩ := l2 d1 P9 hL Q0 he h1.1
    obtain ⟨-, -, S9⟩ := l2 d1 P9 hL Q0 j8 h1.2
    obtain ⟨Q6, f7, W2⟩ := l2 d1 P9 hL Q0 he h2.1
    obtain ⟨-, -, T3⟩ := l2 d1 P9 hL Q0 j8 h2.2
    have r1 : p / 64 < 64 := by omega
    have M9 : q6 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at S2
    rw [(hf q6).2.2.1] at Q9
    simp only [W4, o1, Q6, f7, decide_true, Bool.true_and] at S2 Q9
    refine ⟨⟨p / 64, r1⟩, ⟨q6 / 64, M9⟩, b9 r1, S9 r1, W2 M9, T3 M9, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (q6 / 64)
    rw [S2, Q9]; exact Bool.noConfusion
  unfold pr b0 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, v5, r6, hd⟩ := key e (hL e he) h
    exact ⟨X4, x, y, s1, s2, v5, r6, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, v5, r6, hd⟩ := key e' (hL e' j8) h
    exact ⟨X4, x, y, s1, s2, v5, r6, Or.inr hd⟩
theorem n50 (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e) {X0 : Nat} (Q0 : Sub (acc L 0 0).2 X0)
  {e : o3} (he : e ∈ L)
  (h : p8 TD (e, C5 TD e X0) = true) : W6 A5 (g3 T) (L.map Prod.fst).toFinset e.1 := by
 unfold p8 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, q6, h1, h2, S2, Q9⟩ := i6 h
  rw [U4, Bool.and_eq_true] at h1 h2
  obtain ⟨W4, o1, b9⟩ := l2 d1 P9 hL Q0 he h1.1
  obtain ⟨Q6, f7, W2⟩ := l2 d1 P9 hL Q0 he h2.1
  have r1 : p / 64 < 64 := by omega
  have M9 : q6 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(P9 p).2.2.1] at t1
  rw [(P9 q6).2.2.1] at t2
  rw [(hL e he p).2.2.1] at S2
  rw [(hL e he q6).2.2.1] at Q9
  simp only [W4, o1, Q6, f7, decide_true, Bool.true_and, d1] at S2 Q9 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨q6 / 64, M9⟩, b9 r1, W2 M9, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (q6 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (q6 / 64)
   rw [S2, Q9]; exact Bool.noConfusion
 ·obtain ⟨p, q6, h1, h2, S2, Q9⟩ := i6 h
  rw [U4, Bool.and_eq_true] at h1 h2
  obtain ⟨W4, o1, b9⟩ := l2 d1 P9 hL Q0 he h1.1
  obtain ⟨Q6, f7, W2⟩ := l2 d1 P9 hL Q0 he h2.1
  have r1 : p / 64 < 64 := by omega
  have M9 : q6 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [u9, (P9 p).2.2.1, y8] at t1
  rw [u9, (P9 q6).2.2.1, y8] at t2
  rw [(hL e he p).2.2.1] at S2
  rw [(hL e he q6).2.2.1] at Q9
  simp only [W4, o1, Q6, f7, decide_true, Bool.true_and, d1, Bool.xor_true, Bool.not_eq_true'] at S2 Q9 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨q6 / 64, M9⟩, b9 r1, W2 M9, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (q6 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (q6 / 64)
   rw [S2, Q9]; exact Bool.noConfusion
def m4 (TD : o3) (C : List o3) (X0 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + k7 β) && k5 pr (C.map (fun e => (e, C5 TD e X0))) &&
  (!β || (C.map (fun e => (e, C5 TD e X0))).all (p8 TD))
theorem M73 (ok : Nat → Prop) (t : Nat) (d1 : TD.1 = T) (P9 : Good TD) (hL : ∀ e ∈ L, Good e)
  (W7 : (L.map Prod.fst).Nodup) {C : List o3} (m0 : ∀ e ∈ C, e ∈ L) (i0 : (C.map Prod.fst).Nodup)
  {X0 len b : Nat} (Q0 : Sub (acc L 0 0).2 X0) (hlen : len ≤ L.length) {β : Bool}
  (h : m4 TD C X0 len b β = true) : ¬ K8 A5 ok T (L.map Prod.fst).toFinset b t := by
 intro H6
 have p9 := Z2 A5 (g3 T) ok T (fun _ => rfl) H6
 unfold m4 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨b1, H8⟩, A1⟩ := h
 have k3 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have l9 : B2 A5 (g3 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := k3 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (m0 e he))
  ·intro i hi j hj hij
   obtain ⟨a4, O1, rfl⟩ := k3 i hi
   obtain ⟨x5, M3, rfl⟩ := k3 j hj
   have X4 : (a4, C5 TD a4 X0) ≠ (x5, C5 TD x5 X0) :=
    fun g7 => hij (by rw [(Prod.mk.inj g7).1])
   rcases p7 pr _ H8 _ (List.mem_map_of_mem (f := fun e => (e, C5 TD e X0)) O1)
    _ (List.mem_map_of_mem (f := fun e => (e, C5 TD e X0)) M3) X4 with h1 | h1
   ·exact i84 d1 P9 hL Q0 (m0 _ O1) (m0 _ M3) hij h1
   ·exact U42 A5 (g3 T) (i84 d1 P9 hL Q0 (m0 _ M3) (m0 _ O1) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨a4, O1, rfl⟩ := k3 i hi
   rw [hb] at A1
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at A1
   exact n50 d1 P9 hL Q0 (m0 _ O1)
    (A1 _ (List.mem_map_of_mem (f := fun e => (e, C5 TD e X0)) O1))
 have h1 := p9.2 _ β l9
 rw [List.toFinset_card_of_nodup W7, List.toFinset_card_of_nodup i0] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + k7 β := by rw [← Nat.blt_eq]; exact b1
 omega
end K46
theorem t22 (i : Nat) {l₁ l₂ : List o3} (hs : l₁.Sublist l₂) : ∀ (g9 X0 O8 R1 : Nat),
    (g9.testBit i = true → O8.testBit i = true) → (X0.testBit i = true → R1.testBit i = true) →
    ((acc l₁ g9 X0).1.testBit i = true → (acc l₂ O8 R1).1.testBit i = true) ∧
    ((acc l₁ g9 X0).2.testBit i = true → (acc l₂ O8 R1).2.testBit i = true) := by
  induction hs with
  | slnil => intro g9 X0 O8 R1 h1 h2; exact ⟨h1, h2⟩
  | cons a _ E1 =>
    intro g9 X0 O8 R1 h1 h2
    simp only [acc]
    apply E1
    · intro h; rw [F2, h1 h]; rfl
    · intro h; rw [F2, h2 h]; rfl
  | cons_cons a _ E1 =>
    intro g9 X0 O8 R1 h1 h2
    simp only [acc]
    apply E1
    · intro h
      rw [F2] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [F2, U4] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem s22 (g : o3) : ∀ (l : List o3) (g9 X0 : Nat), acc (l ++ [g]) g9 X0 =
    (Nat.lor (acc l g9 X0).1 g.2.2.2.2, Nat.lor (acc l g9 X0).2 (Nat.land (acc l g9 X0).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, g9, X0 => by
    rw [List.cons_append]
    simp only [acc]
    exact s22 g l _ _
theorem m79 (k : Bool) (w : Nat) (L : List o3) : (h8 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem j68 {k : Bool} {w : Nat} {L : List o3} {e : o3} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ h8 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem g68 {S : List Nat} {x : Nat} (h : E4 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold E4 at h
 rw [h1] at h
 simp at h
def H4 (TD : o3) (L : List o3) (n g9 X0 b' x : Nat) (a d g : o3) (M5 X8 : Bool) : Bool :=
  (fun C : List o3 => C.all (fun e => (M5 || !(Nat.beq e.1 a.1)) && (X8 || !(Nat.beq e.1 d.1))) &&
    m4 TD C (Nat.lor X0 (Nat.land g9 g.2.2.2.2)) (n + 1 - (k7 (!M5) + k7 (!X8))) b' (Nat.beq (x % 2) 1))
  (t5 (g :: L) (x / 2))
theorem C52 {T : Nat} {TD : o3} {L : List o3} {a d g : o3} {M5 X8 : Bool} {b' t x : Nat}
  (d1 : TD.1 = T) (P9 : Good TD) (W7 : (L.map Prod.fst).Nodup) (C2 : g.1 ∉ L.map Prod.fst)
  (J8 : ∀ e ∈ s8 L a d g M5 X8, Good e) (s32 : ((s8 L a d g M5 X8).map Prod.fst).Nodup)
  (h : H4 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g M5 X8 = true) :
  ¬ K8 A5 O6 T ((s8 L a d g M5 X8).map Prod.fst).toFinset b' t := by
 unfold H4 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine M73 O6 t d1 P9 J8 s32 (C := t5 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have j8 := (i4 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 j8 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (j68 (j68 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨C2, W7⟩).sublist ((i4 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (s8 L a d g M5 X8).Sublist (L ++ [g]) :=
   ((m79 X8 d.1 _).trans (m79 M5 a.1 L)).append_right [g]
  have h2 := (t22 i hs 0 0 0 0 id id).2 hi
  rw [s22] at h2
  exact h2
 ·have h1 := q5 M5 a.1 L W7
  have h2 := q5 X8 d.1 (h8 M5 a.1 L) (B19 M5 a.1 L W7)
  show L.length + 1 - (k7 (!M5) + k7 (!X8)) ≤ (h8 X8 d.1 (h8 M5 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def t6 (TD : o3) (P5 : List (List (List N7))) (V3 : Nat) (L : List o3) (n g9 X0 : Nat) (a d g : o3) (G : Nat)
    (M5 X8 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (E4 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (H4 TD L n g9 X0 b' (H / 8 % 2 ^ (n + 2)) a d g M5 X8) (some (H / 2 ^ (n + 5))) none)
      (cond (A2 TD P5 V3 m (s8 L a d g M5 X8) b' t H) (some (K48 V3 m H)) none)))
theorem j1 {TD : o3} {P5 : List (List (List N7))} {V3 : Nat} {L : List o3} {n g9 X0 : Nat} {a d g : o3}
    {G : Nat} {M5 X8 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : t6 TD P5 V3 L n g9 X0 a d g G M5 X8 m b' t f H = some r) (hb : E4 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, H9 TD P5 (s8 L a d g M5 X8) b' t c x = true) ∨
      ∃ x, H4 TD L n g9 X0 b' x a d g M5 X8 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : A2 TD P5 V3 m (s8 L a d g M5 X8) b' t H
      · unfold t6 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : H4 TD L n g9 X0 b' (H / 8 % 2 ^ (n + 2)) a d g M5 X8
      · unfold t6 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def L0 (TD : o3) (P5 : List (List (List N7))) (V3 : Nat) (L : List o3) (n g9 X0 b' t e5 sd : Nat) (a d : o3)
    (c : Bool) (H : Nat) : Option Nat :=
  N3 (t6 TD P5 V3 L n g9 X0 a d (T0 c a d) (T8 c a.1 d.1) false false (n - 1) b' t
      (a6 n b' e5 sd (T0 c a d) false false) H) fun H1 =>
  N3 (t6 TD P5 V3 L n g9 X0 a d (T0 c a d) (T8 c a.1 d.1) true false n b' t
      (a6 n b' e5 sd (T0 c a d) true false) H1) fun H2 =>
  N3 (t6 TD P5 V3 L n g9 X0 a d (T0 c a d) (T8 c a.1 d.1) false true n b' t
      (a6 n b' e5 sd (T0 c a d) false true) H2) fun J86 =>
  t6 TD P5 V3 L n g9 X0 a d (T0 c a d) (T8 c a.1 d.1) true true (n + 1) b' t
      (a6 n b' e5 sd (T0 c a d) true true) J86
def I1 (T : Nat) (TD : o3) (P5 : List (List (List N7))) (k : List o3 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, H9 TD P5 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ K8 A5 O6 T (k.1.map Prod.fst).toFinset b t)
theorem y6 {T : Nat} {TD : o3} {P5 : List (List (List N7))} {L : List o3} {a d g : o3} {M5 X8 : Bool}
    {b' t : Nat} {f : Bool} (d1 : TD.1 = T) (P9 : Good TD) (W7 : (L.map Prod.fst).Nodup)
    (C2 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, H9 TD P5 (s8 L a d g M5 X8) b' t c x = true) ∨
      ∃ x, H4 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g M5 X8 = true) :
    I1 T TD P5 (s8 L a d g M5 X8, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg l3 => C52 d1 P9 W7 C2 hg l3 e))
theorem i29 {T : Nat} {TD : o3} {P5 : List (List (List N7))} {V3 : Nat} {L : List o3} {b' t e5 sd : Nat}
  {a d : o3} {c : Bool} {H r : Nat} (d1 : TD.1 = T) (P9 : Good TD) (W7 : (L.map Prod.fst).Nodup)
  (h : L0 TD P5 V3 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t e5 sd a d c H = some r) :
  ∀ k ∈ M8 L L.length b' e5 sd a d c, I1 T TD P5 k b' t := by
 intro k hk
 unfold M8 at hk
 cases hb : E4 (L.map Prod.fst) (T8 c a.1 d.1)
 ·rw [hb] at hk
  have C2 : (T0 c a d).1 ∉ L.map Prod.fst := by rw [K3]; exact g68 hb
  unfold L0 at h
  obtain ⟨H1, h1, h⟩ := g4 h
  obtain ⟨H2, h2, h⟩ := g4 h
  obtain ⟨J86, S2, Q9⟩ := g4 h
  have e1 := y6 d1 P9 W7 C2 (j1 h1 hb)
  have e2 := y6 d1 P9 W7 C2 (j1 h2 hb)
  have O5 := y6 d1 P9 W7 C2 (j1 S2 hb)
  have J7 := y6 d1 P9 W7 C2 (j1 Q9 hb)
  obtain ⟨X8, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨M5, -, rfl⟩ := List.mem_map.1 hk
  cases X8 <;> cases M5
  ·exact e1
  ·exact e2
  ·exact O5
  ·exact J7
 ·rw [hb] at hk
  simp at hk
def w3 (TD : o3) (P5 : List (List (List N7))) (V3 : Nat) (L : List o3) (n g9 X0 b' t f0 : Nat) :
    List (o3 × o3) → Nat → Option Nat
  | [], H => some H
  | p :: b8, H =>
    N3 (L0 TD P5 V3 L n g9 X0 b' t (Q1 f0 X0 p.1) (Q1 f0 X0 p.2) p.1 p.2 false H) fun H1 =>
    N3 (L0 TD P5 V3 L n g9 X0 b' t (Q1 f0 X0 p.1) (Q1 f0 X0 p.2) p.1 p.2 true H1) fun H2 =>
    w3 TD P5 V3 L n g9 X0 b' t f0 b8 H2
theorem c99 {T : Nat} {TD : o3} {P5 : List (List (List N7))} {V3 : Nat} {L : List o3} {b' t f0 : Nat}
    (d1 : TD.1 = T) (P9 : Good TD) (W7 : (L.map Prod.fst).Nodup) :
    ∀ (b8 : List (o3 × o3)) (H r : Nat),
    w3 TD P5 V3 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t f0 b8 H = some r →
    ∀ p ∈ b8, ∀ k ∈ W0 L L.length b' (Q1 f0 (acc L 0 0).2 p.1) (Q1 f0 (acc L 0 0).2 p.2) p.1 p.2,
      I1 T TD P5 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: b8, H, r, h, p, hp, k, hk => by
    unfold w3 at h
    obtain ⟨H1, h1, h⟩ := g4 h
    obtain ⟨H2, h2, S2⟩ := g4 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold W0 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact i29 d1 P9 W7 h1 k hk
      · exact i29 d1 P9 W7 h2 k hk
    · exact c99 d1 P9 W7 b8 H2 r S2 p hp k hk
def z0 (TD : o3) (P5 : List (List (List N7))) (V3 : Nat) (L : List o3) (n b t f0 g9 X0 C4 J3 H : Nat) :
    Option Nat :=
  N3 (match t with
      | 0 => some H
      | t' + 1 => t4 TD P5 V3 L n b t' C4 J3 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => w3 TD P5 V3 L n g9 X0 b' t f0 (i5 L) H1
theorem P34 {T : Nat} {TD : o3} {P5 : List (List (List N7))} {V3 : Nat} {L : List o3} {b t f0 C4 J3 H r : Nat}
    (d1 : TD.1 = T) (P9 : Good TD) (W7 : (L.map Prod.fst).Nodup)
    (h : z0 TD P5 V3 L L.length b t f0 (acc L 0 0).1 (acc L 0 0).2 C4 J3 H = some r) :
    ∀ k ∈ d4 L L.length b t f0 (acc L 0 0).2 C4 J3, I1 T TD P5 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold z0 at h
  obtain ⟨H1, h1, h2⟩ := g4 h
  unfold d4 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold m5 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases H95 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold T9 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact c99 d1 P9 W7 (i5 L) H1 r h2 p hp c hc
def Y6 (T : Nat) (P5 : List (List (List N7))) (V3 : Nat) (e : N7 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w z1) && e.1.1.any (fun w => w != T) && d2 e.1.1 &&
    (fun L : List o3 => (z0 (mkD T) P5 V3 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map J75)
theorem P62 (T : Nat) (d1 : T < 2 ^ 64) (X : List (List (List (N7 × Nat)))) (V3 : Nat)
    (W3 : (J5 X).all (Y6 T (z8 X) V3) = true) :
    ∀ e ∈ (J5 X).map Prod.fst, ¬ y5 T e.1 e.2.1 e.2.2 := by
  have P9 : Good (mkD T) := B1 d1
  suffices H : ∀ n, ∀ e ∈ (J5 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ y5 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n E1 =>
    intro e he b1 H6
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, U1, rfl⟩ := List.mem_map.1 he
    have l3 := List.all_eq_true.1 W3 _ U1
    simp only [Y6, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at l3
    obtain ⟨⟨⟨hb, ⟨w, hw, G67⟩⟩, W7⟩, hk⟩ := l3
    have F9 : ((S.map mkD).map Prod.fst).Nodup := by rw [n9]; exact r47 S W7
    have p3 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [w6] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [L77 S p3] at hk
    obtain ⟨b15, hk⟩ := q20 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact B1 (p3 w hw)
    have w11 : ∀ c b' t', (c, b', t') ∈ I8 S b t → b' + t' < b + t → y5 T c b' t' → False := by
      intro c b' t' hc W12 t8
      have Q0 : (c, b', t') ∈ (l7 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [N75, n9]; exact hc
      obtain ⟨⟨l4, u8, t''⟩, A6, B4⟩ := List.mem_map.1 Q0
      simp only [Prod.mk.injEq] at B4
      obtain ⟨rfl, rfl, rfl⟩ := B4
      have J8 := o20 hL A6
      have o2 := b24 F9 A6
      rw [← L18 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at A6
      obtain ⟨⟨L2, R18, t2, f⟩, m99, E95⟩ := List.mem_map.1 A6
      simp only [Prod.mk.injEq] at E95
      obtain ⟨rfl, rfl, rfl⟩ := E95
      rcases P34 rfl P9 F9 hk _ m99 with hf | ⟨Z88, x0, u7⟩ | hfast
      · rcases X39 (TD := mkD T) F9 m99 hf with hc | hc | hc
        · exact W8 O6 _ _ o2 hc t8
        · exact e8 O6 _ _ rfl P9 J8 hc t8
        · exact k4 O6 _ _ rfl P9 J8 hc t8
      · refine U50 (T := T) rfl P9 J8 o2 (fun e2 z56 Q53 => E1 e2 (C80 z56) ?_) u7 t8
        rw [Q53]
        simp only at b1 ⊢
        omega
      · exact hfast J8 o2 t8
    rcases M44 A5 O6 T H6 with h1 | ⟨t', S', rfl, w7, b4⟩ | ⟨b', S', rfl, w7, b4⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact G67 this
    · obtain ⟨c, hc, n8⟩ := t89 p3 w7
      refine w11 c b t' ?_ (by omega) (by show K8 A5 O6 T c.toFinset b t'; rw [n8]; exact b4)
      unfold I8
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, n8⟩ := r72 p3 w7
      refine w11 c b' t ?_ (by omega) (by show K8 A5 O6 T c.toFinset b' t; rw [n8]; exact b4)
      unfold I8
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem p26 (T B : Nat) (d1 : T < 2 ^ 64) (M7 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (y0 : T ∉ A9)
    (X : List (List (List (N7 × Nat)))) (P5 : List (List (List N7))) (S4 : P5 = z8 X) (V3 : Nat)
    (W3 : X.all (fun X0 => X0.all (fun g9 => g9.all (Y6 T P5 V3))) = true) (w9 : Nat)
    (k8 : e9 (mkD T) ((J5 X).map Prod.fst) (V6 B) w9 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst S4
  have O0 := r84 _ X W3
  intro s hs
  by_contra b1
  obtain ⟨m9, o, hg, S90, r9, W12⟩ := G29 T s d1 hs
  obtain ⟨L, z9, v18, v7, V4⟩ := w32 T M7.1 m9 o hg r9
  obtain ⟨l4, l3, hle, hlast⟩ := normalize T M7 L z9 v7 V4
  rcases hlast with ⟨_, r51⟩ | hlast
  · exact y0 r51
  have H6 := B7 T l4 A9 l3 h9 (Or.inr hlast)
  have hsum := m2 l4
  have M2 := R68 A5 O6 T H6 (B - O3 l4) (by omega)
  have U1 : ((A9.filter (u4 T l4)), B - O3 l4, O3 l4) ∈ S5 B :=
    List.mem_flatMap.2 ⟨_, r5 _ A9, List.mem_map.2 ⟨O3 l4, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← V32] at U1
  obtain ⟨⟨R, b', t'⟩, hk, B4⟩ := List.mem_map.1 U1
  simp only [Prod.mk.injEq] at B4
  obtain ⟨e1, rfl, rfl⟩ := B4
  obtain ⟨H, u7⟩ := Y5 _ _ _ _ k8 _ hk
  have k2 := B84 (T := T) rfl (B1 d1) (K16 hk) (b27 hk)
    (fun e he _ => P62 T d1 X V3 O0 e he) u7
  rw [e1] at k2
  exact k2 M2
end G6
namespace f43
open d8 K2 G4 H7 f1 G6
open PEqualNP.CircuitLowerBounds in
theorem R25 (g : A3) : (s7 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem t61 (g : A3) : Z1 (s7 g) = Z1 g := by
 unfold Z1
 rw [R25]
theorem X7 (T : Nat) : ∀ (L : List A3) (C : List Nat), O3 (V0 T C L) ≤ O3 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [m3]
      have h1 := X7 T L C
      have h2 := X7 T L (C ++ [G0 g])
      split
      · show _ ≤ cond (Z1 g) 1 0 + O3 L
        cases Z1 g <;> simp only [cond] <;> omega
      · split
        · show cond (Z1 (s7 g)) 1 0 + O3 _ ≤ cond (Z1 g) 1 0 + O3 L
          rw [t61]
          omega
        · show _ ≤ cond (Z1 g) 1 0 + O3 L
          cases Z1 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem r12 : ∀ (m9 : List Gate) (w : List Nat) (o : Nat),
    O3 (t3 w m9) = PEqualNP.NotBracket.notCount ⟨m9, o⟩
  | [], _, _ => rfl
  | g :: m9, w, o => by
      have E1 := r12 m9 (q8 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at E1 ⊢
      show cond (Z1 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + O3 (t3 (q8 w g) m9) = _
      rw [E1]
      obtain ⟨op, B5⟩ := g
      cases op <;> simp [Z1] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem x97 (T : Nat) (d1 : T < 2 ^ 64) (C : Circuit) (m8 : PEqualNP.MetaComplexity.FanInTwo C)
    (S0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, f6 g.op ∧ g.inputs.length ≤ 2) ∧ (r4 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ r4 C.gates, v < 2 ^ 64 := by
  have s6 : ∀ g ∈ C.gates, f6 g.op := by
    intro g hg
    have := (m8 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have b1 := (O9 0 (by decide) C.gates A9 _ s6 rfl h9).2
  refine ⟨fun g hg => ⟨s6 g hg, (m8 g hg).2⟩, ?_, b1⟩
  apply y4 _ _ (Z7 _ b1 _) d1
  intro p hp
  have hw := (O9 p hp C.gates A9 (i8 p) s6 (z32 p hp) h9).1
  have he : C.eval (i8 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    S0 (fun i : Fin 6 => p.testBit i)
  rw [I85 p hp] at he
  rw [← he, G7]
  show _ = (C.wires (i8 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem V96 (T B d5 : Nat) (d1 : T < 2 ^ 64) (M7 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (y0 : T ∉ A9)
  (X : List (List (List (N7 × Nat)))) (P5 : List (List (List N7))) (S4 : P5 = z8 X) (V3 : Nat)
  (W3 : X.all (fun X0 => X0.all (fun g9 => g9.all (Y6 T P5 V3))) = true) (w9 : Nat)
  (k8 : e9 (mkD T) ((J5 X).map Prod.fst) ((V6 B).filter (fun k => Nat.ble k.2.2 d5)) w9 = true)
  (C : Circuit) (m8 : PEqualNP.MetaComplexity.FanInTwo C) (W5 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ d5)
  (S0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst S4
 have O0 := r84 _ X W3
 obtain ⟨hg, r9, _⟩ := x97 T d1 C m8 S0
 obtain ⟨h1, h2, S2, Q9⟩ := j0 C.gates A9
 have v7 : ∀ g ∈ t3 A9 C.gates, f6 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨L8, C8, e1, e2⟩ := Q9 g hg'
  rw [e1, e2]; exact hg L8 C8
 have V4 : T ∈ A9 ++ I2 (t3 A9 C.gates) := by
  rw [h2]
  rw [r4, List.getD_eq_getElem?_getD] at r9
  cases h : (C.gates.foldl q8 A9)[C.output]? with
  | none => rw [h] at r9; exact absurd r9.symm M7.1
  | some v => rw [h] at r9; subst r9; exact List.mem_of_getElem? h
 have R9 : ∀ x ∈ A9, D9 A9 x := fun x hx => Or.inl hx
 have l3 := R3 T (t3 A9 C.gates) A9 A9 A9 h1 R9 v7 h9 (fun x hx => hx) (fun x hx _ => hx)
 have hle := F0 T (t3 A9 C.gates) A9
 have F1 := X7 T (t3 A9 C.gates) A9
 rw [r12 C.gates A9 C.output] at F1
 have hlast : (I2 (V0 T A9 (t3 A9 C.gates))).getLast? = some T := by
  by_cases he : V0 T A9 (t3 A9 C.gates) = []
  ·exact absurd (o4 T M7.1 M7.2 _ A9 A9 h1 R9 V4 he) y0
  ·exact K6 T _ A9 he
 have t12 : C.size = C.gates.length := rfl
 have U23 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ d5 := hnot
 generalize V0 T A9 (t3 A9 C.gates) = l4 at l3 hle F1 hlast
 have H6 := B7 T l4 A9 l3 h9 (Or.inr hlast)
 have hsum := m2 l4
 have M2 := R68 A5 O6 T H6 (B - O3 l4) (by omega)
 have U1 : ((A9.filter (u4 T l4)), B - O3 l4, O3 l4) ∈ S5 B :=
  List.mem_flatMap.2 ⟨_, r5 _ A9, List.mem_map.2 ⟨O3 l4, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← V32] at U1
 obtain ⟨⟨R, b', t'⟩, hk, B4⟩ := List.mem_map.1 U1
 simp only [Prod.mk.injEq] at B4
 obtain ⟨e1, rfl, rfl⟩ := B4
 have p52 : (R, B - O3 l4, O3 l4) ∈ (V6 B).filter (fun k => Nat.ble k.2.2 d5) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (O3 l4) d5 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, u7⟩ := Y5 _ _ _ _ k8 _ p52
 have k2 := B84 (T := T) rfl (B1 d1) (K16 hk) (b27 hk)
  (fun e he _ => P62 T d1 X V3 O0 e he) u7
 rw [e1] at k2
 exact k2 M2
end f43
namespace U
open d8 K2 G4 H7 f1 G6 f43
def T : Nat := 17578670846072564483
def B : Nat := 12
def d5 : Nat := 2
def V3 : Nat := 11
def W : List (List (List Nat)) := [[[0xfc000000fc, 0x3ffffffffff, 0x303030f0303030f, 0x303030f0f0f0f0f, 0x30303ff030303ff, 0x30303ffffffffff, 0x333333ff333333ff, 0x333333ffffffffff], [0x8888888800000000, 0x8888888888888888, 0xa0a0a0a0a0a0a0a0, 0xa8a8a800a8a8a800, 0xa8a8a8a800000000, 0xa8a8a8a8a0a0a0a0, 0xa8a8a8a8a8a8a8a8, 0xaa00aa00aa00aa00], [0xaaa0aaa0aaa0aaa0, 0xaaa8aa00aaa8aa00, 0xaaa8aaa8aaa8aaa8, 0xaaaa000000000000, 0xaaaa0000aaaa0000, 0xaaaaa0a0a0a0a0a0, 0xaaaaa0a0aaaaa0a0, 0xaaaaa800aaaaa800], [0xaaaaa8a8aaaaa8a8, 0xaaaaaa0000000000, 0xaaaaaa00aaaaaa00, 0xaaaaaa88aaaaaa88, 0xaaaaaaa0aaaaaaa0, 0xaaaaaaaa00000000, 0xaaaaaaaaa0a0a0a0, 0xaaaaaaaaa8a8a8a8], [0xaaaaaaaaaaaa0000, 0xaaaaaaaaaaaaaa00, 0xaaaaaaaaaaaaaaaa, 0xabababffabababff, 0xc0c0c0c000000000, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc000000000000], [0xcccc0000cccc0000, 0xccccc0c000000000, 0xccccc0c0c0c0c0c0, 0xccccc0c0ccccc0c0, 0xcccccc0000000000, 0xcccccc00cccccc00, 0xcccccccc00000000, 0xccccccccc0c0c0c0], [0xcccccccccccccccc, 0xe0e0e0e0e0e0e0e0, 0xec00ec00ec00ec00, 0xecec0000ecec0000, 0xecececec00000000, 0xececececa0a0a0a0, 0xecececececececec, 0xee00ee00ee00ee00], [0xeeee0000eeee0000, 0xeeeeeeee00000000, 0xeeeeeeeee0e0e0e0, 0xeeeeeeeeeeeeeeee, 0xf000f000f000f000, 0xf0a0f0a0f0a0f0a0, 0xf0c0f0c0f0c0f0c0, 0xf0f00000f0f00000]],
 [[0xf0f0a0a0f0f0a0a0, 0xf0f0c0c0f0f0c0c0, 0xf0f0f00000000000, 0xf0f0f000f0f0f000, 0xf0f0f0f000000000, 0xf0f0f0f0a0a0a0a0, 0xf0f0f0f0c0c0c0c0, 0xf0f0f0f0f000f000], [0xf0f0f0f0f0f00000, 0xf0f0f0f0f0f0f0f0, 0xf0f0f3ffffffffff, 0xf3f3f3ff00000000, 0xf3f3f3fff3f3f3ff, 0xf3f3f3ffffffffff, 0xf8f8f8f8f0f0f0f0, 0xf8f8f8f8f8f8f8f8], [0xfaf0faf0faf0faf0, 0xfafaf0f000000000, 0xfafaf0f0f0f0f0f0, 0xfafaf0f0fafaf0f0, 0xfafafaf0aaaaaa00, 0xfafafaf0f0f0f0f0, 0xfafafaf0fafafaf0, 0xfafafafa00000000], [0xfafafafaaaaaaaaa, 0xfafafafaf0f0f0f0, 0xfafafafafafa0000, 0xfafafafafafafafa, 0xfc00fc00fc00fc00, 0xfcccfcccfcccfccc, 0xfcecfcecfcecfcec, 0xfcf0fcf0fcf0fcf0], [0xfcfc000000000000, 0xfcfc0000fcfc0000, 0xfcfcccccfcfccccc, 0xfcfcececfcfcecec, 0xfcfcf0f000000000, 0xfcfcf0f0f0f0f0f0, 0xfcfcf0f0fcfcf0f0, 0xfcfcfc0000000000], [0xfcfcfc00fcfcfc00, 0xfcfcfcccfcfcfccc, 0xfcfcfcf0f0f0f0f0, 0xfcfcfcf0fcfcfcf0, 0xfcfcfcfc00000000, 0xfcfcfcfc000000fc, 0xfcfcfcfccccccccc, 0xfcfcfcfcecececec], [0xfcfcfcfcf0f0f0f0, 0xfcfcfcfcfc00fc00, 0xfcfcfcfcfcfc0000, 0xfcfcfcfcfcfcfcfc, 0xfe00fe00fe00fe00, 0xfefe0000fefe0000, 0xfefefefe00000000, 0xfefefefef0f0f0f0], [0xfefefefefefefefe, 0xff000000ff000000, 0xff00fc00ff00fc00, 0xff00ff0000000000, 0xff00ff00aa00aa00, 0xff00ff00f000f000, 0xff00ff00fa00fa00, 0xff00ff00fc00fc00]],
 [[0xff00ff00ff00ff00, 0xffa0ffa0ffa0ffa0, 0xffaaff0000000000, 0xffaaff00ffaaff00, 0xffaaffaa00000000, 0xffaaffaaf0a0f0a0, 0xffaaffaaff00ff00, 0xffaaffaaffaaff00], [0xffaaffaaffaaffaa, 0xffccff00ffccff00, 0xffccffcc00000000, 0xffccffccffccffcc, 0xfff0f0f0fff0f0f0, 0xfff0ff00fff0ff00, 0xfff0fff000000000, 0xfff0fff0f0f0f0f0], [0xfff0fff0ff00ff00, 0xfff0fff0fff0fff0, 0xfffafff0f0f0f0f0, 0xfffafffaf0f0f0f0, 0xfffc0000fffc0000, 0xfffcff0000000000, 0xfffcff00fffcff00, 0xfffcfffc00000000], [0xfffcfffcf0f0f0f0, 0xfffcfffcff00ff00, 0xfffcfffcfffcfffc, 0xffff000000000000, 0xffff0000aaaa0000, 0xffff0000f0f00000, 0xffff0000fafa0000, 0xffff0000fcfc0000], [0xffff0000ffff0000, 0xffff03ff030303ff, 0xffffa0a0a0a0a0a0, 0xffffa0a0ffffa0a0, 0xffffaa00aaaaaa00, 0xffffaa00ffffaa00, 0xffffaaaa00000000, 0xffffaaaaaaaaaaaa], [0xffffaaaaf0f0a0a0, 0xffffaaaaffff0000, 0xffffaaaaffffaaaa, 0xffffc0c000000000, 0xffffc0c0c0c0c0c0, 0xffffc0c0ffffc0c0, 0xffffcc00ffffcc00, 0xffffcccc00000000], [0xffffccccffff0000, 0xffffccccffffcccc, 0xfffff00000000000, 0xfffff000f000f000, 0xfffff000f0f0f000, 0xfffff000fffff000, 0xfffff0f000000000, 0xfffff0f0f0f0f0f0], [0xfffff0f0ffff0000, 0xfffff0f0fffff0f0, 0xfffffafaaaaaaaaa, 0xfffffafaf0f0f0f0, 0xfffffc0000000000, 0xfffffc00fffffc00, 0xfffffcfc00000000, 0xfffffcfcf0f0f0f0]],
 [[0xfffffcfcffff0000, 0xfffffcfcfffffcfc, 0xffffff0000000000, 0xffffff00f0f0f000, 0xffffff00ff00ff00, 0xffffff00fff0ff00, 0xffffff00ffff0000, 0xffffff00fffff000], [0xffffff00ffffff00, 0xffffffaa00000000, 0xffffffaaff00ff00, 0xffffffaaffffff00, 0xffffffaaffffffaa, 0xffffffccffffffcc, 0xfffffff000000000, 0xfffffff0f0f0f0f0], [0xfffffff0ff00ff00, 0xfffffff0fff0fff0, 0xfffffff0ffffff00, 0xfffffff0fffffff0, 0xfffffffaf0f0f0f0, 0xffffffff00000000, 0xffffffff000000fc, 0xffffffff030303ff], [0xffffffff88888888, 0xffffffffa0a0a0a0, 0xffffffffaa00aa00, 0xffffffffaaaa0000, 0xffffffffaaaaaa00, 0xffffffffaaaaaaaa, 0xffffffffc0c0c0c0, 0xffffffffcc00cc00], [0xffffffffcccc0000, 0xffffffffcccccccc, 0xffffffffe0e0e0e0, 0xfffffffff000f000, 0xfffffffff0a0f0a0, 0xfffffffff0f00000, 0xfffffffff0f0a0a0, 0xfffffffff0f0f000], [0xfffffffff0f0f0f0, 0xfffffffffafafafa, 0xfffffffffc00fc00, 0xfffffffffcfc0000, 0xfffffffffcfcfcfc, 0xffffffffff000000, 0xffffffffff00ff00, 0xfffffffffff0fff0], [0xffffffffffff0000, 0xfffffffffffff0f0, 0xffffffffffffff00]]]
def j4 : Nat := 8
def Y56 := Q7 W j4 8 0x24e44e18e24e24e24e24e18e21edb6db6db6decead04024980493b806bd38d38538d3853853853953853953853853853c5814e24ec1e24ec1e24e24e24e14e14e44e14e34e14e34e14e14e34e14e14e14e14e24ec1e24e18e31e18e31e18e18e31e18e14e14e18e50e18e30e18edb6db6db6dec6ad040249811143817861c61c61c61c61e64187287287187187187187307307187187187187a070098a1c61ce1c61c61c61c61c61ca1c61cc1c61c61ce1c61ce1c61d61d61dd830e70e50e00f0c39c3b6db6db6db7ab41009260441050e053d22107983a83983983d03983983a83a83b30c1cc1cc1db6db6db6dbd5a08073492208277011d85091c91c91c91d11c91c91c91e81e81d5848f40e48e48e48e48e48edb6db6db6dead0402724981113b80a6c1f40e81f80f01f82d03e03e0790794b40f41f40f41f80f81f80f81e41f40f41f40f40f41f80f40f40e41f40f40f40f80f40f41f41e007503d07d03d07d03d07e03e07907d03d03e03e03d03d07d03d07d07800d40f40f41f41e281e83e81db6db6db6dbd5a0804f49302228703639392744e89e13e309392724f4c24e49e9392744f89c93927b0e49c93a2724e61cc3c2724f09e1392788f43cc39276db6db6dbd5a08073492227601d0a714e29c538a794e29c9392724e29c5392714e29c538a714e29c93d2724e31c63c2714e29e13d0724e49e938c76db6db6dbd5a08049300e27601c8
def n27 := Q7 W j4 8 0x338670ce19e3819c33c670ce19ea38670ce89d13c27c62270ce89f13a270ce51ca3c2784e19e23c4f28e19e13a276db6db6dbd5807349382227601cece19c338678e0670cf19c33867e0e19c33a2744f09f1819c33a27c4e89c33b0760f09c3386788f13e2386784f09db6db6db6f5681cd24dc889d8073a4e49d13a2784f31c9392724e49c93a2724e49c9392724f49c93a27c4e49e9392718e31e1392784f09ca392724e31e47b6db6db6dead040249b1113b00efe1f60ea1fa0f21fa2d8380bd41f21f60f21fa0f60e61f60f60fa0fa0f41e027507e83e87987d83d83e83e83e83c87808d60f61f61e0c3c036b0700bac1ec3ec1ec3f41f43ec1ec3e83c016b07b0f6db6db6db6f56820124c08824a5c0b760f107883c81f01441e20f020f107883c41e20f107883c056107883c41e20f020f107b0a20f1078e820f107883c41e40f107883c41edb6db6db6db7d1ab410092604412510044b87a07187187907907030f40e30e30e9c6db6db6db6f56820124c078249dc03be21e81e21e21e21f0588788720fa1621e21e83e21e21f03c83e81e83e21e81e21e21f01f03c83e21e21e21e21e21e83e21e83e81e81e83f01f03e81c026887a0f887a0f887c0f887a0fa07a0fa07a0f6db6db6db6f568201cd248824a1c0ba22722742742718790f227227227227227427227227227227227227427227a0f22722700f889c89c89d09c89c89e43e43c1138c38c38c39138c38c3d03d07d07822718790f90f001889db6db6db6dbd5a08049300a0928702b6
def r57 := Q7 W j4 8 0xa70a70a70a7014e44f06053853853853853863b6db6db6db7d1ab00927060444ee020fa734e05764794f29d93b27a4fac34f89e539a734e69cd3ca701da53ca764ed1da3b47a8ed1ea3b4768f29ec3b6db6db6dead0249b981114300e15385385385380a722783029c29c29c29c29c91db6db6db6dbe8d5a049373022277010789c89d09d09e09f0c227227027889c89c89d09c89c89c096227a47227a27227a27427c27227a27227227227227227427227a27a27044e44f44f44e037113d13923923c13913c13c13923d23913923d23913d23913d03d07b6db6db6db7ab41009262604450e065706093893893893893887b6db6db6db7d1ab41006260444ee0181271271272270c71271271271271271271270c70c76db6db6db6f8b56820124c0889dc044e27227427427827c3089c89c89e8c227227a27227427c27227227d07227227427227227a27227021889e89c89e89e89c07e227a27427c27c2701d889e89c89e89e89c06e227a27227a27a270a0ea0f04e44f04f04e44f10f41f41e141c89db6db6db6dbd5a08073493b22287035e83089c89d09c89c89d6844e44e84e84e44e44e44e44e44e141c83d41d41db6db6db6dbd5a08073493922277015c
def p88 := Q7 W j4 8 0x18718718720f187187030e30e30e30e30ecc1872871879071876db6db6db6f56820124d888749dc04de4e49d13a2784f23c9392724e49c93a2724e49c9392724f49c93a27c4e49e9392718e31e1392784f09e839276db6db6dbd5a08049360e27601bec3ec1d51f09e51f45a27039b11e89e89f09e89e89f51d51c0d6a27d47a27b0fb0f031a89f51f09f51f51c0b6a27d47a27029a89cc3e89e89e89f09e89c08ea27547547547947547547547c47b07b0fb0f0db6db6db6dead040249d981114b817ac4e227113909e06089c44e044e22753044e227037844e227113889c44e05f089c84e42702b844e227113813c227113889c44e227223883c41e1b6db6db6db6fa356820124ecc088a2009168e44e44e44e44e44e44e84e44e44e44e44e44e44e28f20edb6db6db6dead040249d181113b8095c9c49c49c49c49e4c1272272274d089c49c49c89c49cc9c49cc9c49d49c49d49c89c0ce22753049cc9c49c49c49c49c49c89c0862271273271273271475471471471271271471472271475471475472273076db6db6db6f56820124e4c088a1c0bf60c22722722736113913913a1391391382272272272272274476db6db6db6f568201dd24c0889dc04e34e69c0be98f29e53b2764f49f98c9f13ca734e69cd39a794e03f4a794ec9ce39c7a4e71ce3cc738ec9e53d876db6db6dbd5804938302228601c2
def o52 := Q7 W j4 8 0x247826d23f13cc704ba93823d51e93d27c4f49e93822d49e93821d49f13820d49c00ea4f91c0fe98f31e63cc7a8f31e93c8f03d9b6db6db6f56820124d888a1807f24e24e031c31c1260c70c766093893893893893893863893893863863a7049c31db6db6db6dbd5a09b80493622277017284e31d13a27049913a2784e89d13e2744e89d13a2784f23d13a27c4e89f13a2718e31e138c798f09d13cc748e89d138c791edb6db6db7ab9140926c444ec03df13c8744e89c638c744e31db6db6db6f57226d24d88899802de4e24e24e44f06093893812712712722712712712714710f6db6db6db6fa356820124d8889dc04b21e44e44e44e089d09c89c89c89d09d09c89c89c43c43c43c43db6db6db6dbd5a08049363422277013ace19c338670ce19c338670ce19e338678ce19d13a2784f43d13a270cf11cc3c2784f11c3386788f13e13a276db6db6dbd5804936332227601bcce19c338670ce19c338670ce19e338678ce19d13a2784f61c33a270ce61cc3c270cf11c3386788f13e13c276db6db6dbd5a04936322227601bc
def D53 := Q7 W j4 8 0x19c19c19c19c19c49c49c13c61db6db6db6dbd9d5a0805b493027700d5a78a70a71b029e29c29c29c29c29e29c29e29c29e29e29c16e0a71271271279271279271271279270a71270a70a70a78a70a78a70a70a70a70a71279271270c70c78278c71278c78271278c70a78271471271270c76db6db6db6f568e820124c088a1c0c5a9c538a714e6c14e29e53a2744e29d13a27c4e89c538a714e29c538a794e89f13a2718e31c538c798f09d13cc748e89d138c76db6db6dbd5c8a349302227601f2a70a70a78a70a78c70a78a70a78a70a78a70a70a78a70a74274278270a70a78a7427c270a7427c270a70a70a70a70a78a70a78a70a70a7427c274270c70c78270a70a78a70c78c70a70c78c74474274270c76db6db6db6f5682060124c088a1c0bfa2722742742782790f227227227227227427227227a272271b089e89c89e89e89dd844f44e84f84f84eec227a27227a27227a27227055889e89c89e89c89e89d09f09c89e89c89e89f01e41e09c89e09e09e81c89c89e89e41e43e43c006227a2790790f90f0db6db6db6dead040249b181114381cdc3c89c89c89d09c89c89c89d09d09c89c89c43c43c43db6db6db6dbd5a08049362e22277011f91c91d11d11c61e61c91c91c91c91c91d11c91c91c91c91c91e43c91d11e61c91e83c91c61c61c61c91c61c61ca1ea1ea1c1238c3c87923828c48f30e48f30e48f30e88f30e48f30edb6db6db6dead040249b11051438158c9c49c49c89c89c89c31c49c49c49c49c49c49c49c89c49c31c31c31c51c31db6db6db6dbd9d5a0804936222770167
def T34 := Q7 W j4 8 0xc72871870c70c79070c76db6db6db6f56820164c088289dc02fb1c31c31c31c31e31c31c31c31c31c31c31c31c91c91c91c91d11c31e21cc1e21c91e21c31c31e21e23e21e23c91c31c17e0c70c70c70c70c788788f0c76db6db6db6f5682016d24c028a1c096247123891c88e447223861c48e247123891c48e2470c3861c30e28714380c3891c48e36091c48e447123891c48e0a3091db6db6db6db6f6756820124c08828a2008024e960938d824e92893913a5844e56113a4a44e18e0cf093893832c24eaa09389396824e24e44e24e24ea60938d824e24e24e24e24e44e24e0c70938638e818e0c306386389a18e24e18e18e28e0bf093893863807cdb6db6db6decead040249811143818be38638639139139139b089c89c89c89c89c89c89c89c89c89c31c31c31c31c89c91c31db6db6db6dbd9d5c8a0493022277018793893893913c1824e24e049c49c49c49c49c51db6db6db6dbe8d5a080493022277010893893893913913913c1824e24e24e24e44e24e24e24eb4127127030e30e30e21e30edb6db6db6decead04039a49113b80bee1e81c61ca1c61c61c61c61c61c61c61ca1c61e41c61db6db6db6dbd5a0804930221e277011f
def U48 := Q7 W j4 8 0xc38c3a23a2383ec88e88e30e88e88f30e88e88e88e88f20e88e88f21e88f81e88e30e30e30e30f30e30e88f30e90f90f90e111c61e43d11c19e44798718798744798744798798705b911e61d11e43e43c12e4479876db6db6db6f57228124c08828a1c0c5a23a23a238c38c3a23a43a43818744744718744744744707b911d11d11c1264476db6db6db6f57226d24c088289dc05c22744e89d13a2718e31d13a4718edb6db6db7ab91449260444cc019b23891c88e4478282471238123891c48e2471438a1c50e287020f123891c48e247223891c48e247047848edb6db6db6db7d1ab41009260441451003a107911c88e4470447223911d08e847223911c81e40f020f107883c88e447223911d08e447223911c156223911c88e0eb111c88e3636db6db6db6dead0402498171105144010f43c89c89c89c89c89d09d09c89c89c89c89c89c89d5844e41e21e21e21edb6db6db6dead040249a981113b80ac48e48e88e88f20fa2123923923d0a48e48f41e48e88fa0e48e48f60e48e48e88e48e60e60e60e48ea0ea0e48f40f41e60f60f60e091c18e247b07247b07247b07447d07247b076db6db6db6f568201cd248828a1c0a87072078c1c60e0a0e50703071838c1c60e30759060e507283837c3079038c1c60e30725460e3071838c1c60f20790381fc3071838c1c1861838c1c6c6db6db6db6dbd5a0804930221d0a288025a
def M65 := Q7 W j4 8 0x91c48e447223c14123891c74123891c236123891c48e5a091c48e447223891c48e048e20f107911c41e20f123891c48e24708b848e24712386db6db6db6dbe8d5a0805b493022288024085091c91c91c91d11c91c91c91e81c91e81c91c91c91c91c91db6db6db6dbd5a080594930222770138c70c7a07a070c72476db6db6db6f5682016d24c0789dc02cb07307507507907d10c1e81c83e85a07307a0fa07507d07307d073070878c1ec1cc1ec1d41f41d41f41d41f41e81e83cc1cc1ec1cc1cc1ec1d41cc1cc1f41cc1cc1cc1d41d41d41e81e83cc1ec1ec1c36db6db6db7ab4100e6b6924450e05d383a83c8841e60ea0e60e60ea0ea0ecc30720f3073073073073073073075a183983820f3073075a183983b6db6db6db7ab4100e6ae92444ee038121e107487cc3cc383fd30e0f3543cc3cc3cc3cc3d0783bd21f21f21f30f41e0e7543e43838d30f30f30f30f50e0db358321e43c04606b81a69875b261c1769875b261c1669876b243c15e053813e9875b1b6db6db6dbd5a0804930220a29702f591c48e030e18707d830e18759048e247123891c48e247123861c30e9a091c50e2870187123891c48e247123891c206123891c6c0c3891c48e24704d848edb6db6db6db7ab4137009260441451004cf27127127127024e24e18e24e18e18e0f70938938938938938638638f049c49c51c31db6db6db6dbd5a2a0804930222770181
def W95 := Q7 W j4 8 0x4ec133263a63c6384bc98e98f98e98e127263e63c63ae898f98e98f98e11f523d23d23e23a63a47a47c47c47e43a63a63e63e43e47d07844d48e98f98e98e98f18e98e98f48e0db728131f21db6db6db6dbd5a0805b49302229702cfc70638063831c18e0c70638d80c706384dc0c7063831e25063831c18e0c7123891c48e08f047891c18e08f107831c18e0c7123891c36db6db6db6df86ad0402da498111440112e3863863863863863863863ab031c91c91c91c91f01c91f01c31c31c31db6db6db6dbd5a0805a4930222770157c70638063831c256063831cb4063831c18e0c7063831c6c063831cb4063831c6c063831c48e247903891c18f207903831c18e0c70639380c7123891c36db6db6db6dead04dc02da49811144012ee386386386384ac18f18e18e123063c63863c63863c63863c63c63bd111d11e11d11d11f11d11f01c23e21e21e21d11e23c31e31e21e23f01f03d11c31e31c31c31c31e31c31c31e31d11f11f11c063c43b6db6db6db7ab9140b692604450e05ed8e18e18e18e18e18e18e6c4474470c7c07c070c70c70c70c74474470db6db6db6deae44dada4981113b80a7638ca18e18e98e18e18e123063863a6818e36063a63a63bb031d31c91d342470c72470c70c724708d891d5448748748f0c72470c70c748748f24748f20f087891c31d31d31c063863863863863863a63a63b7031d31c31c91c31d21db6db6db6dbd5a08057493022287034bc70c70c70c70c7560638638638639b111c31d11d11c23d11c23d11d03c31c31c063863863863a7031db6db6db6dbd5c8a05749302227701b4
def u17 := Q7 W j4 8 0x43028e6db6dead2cdc039a4911338038538a70ab8538a794e29e538a70a7a23c2798e29c53ca784e29c538a714f29c538a794f09c29684e31c63c2714e29e53c2788e31e138c76db6db6dbd5a08049301a2760213a714e1530a714e29c28e18e31c53b6db6db6deacdc024980d1330068edb6f56de0124c0689580136c1606db6df46ad04024980d1338035d1d09e13c3213c2790f09e13c2788edb6db6db7ab4100e692344cc01adb6dbd59b8073491a256004d827a07447827827c1609d11f03d11f11e09e83e09f11e09f11e09f11d11d11f11e09e09f11e09e09f11e09c83e09e09e09e09e09e83e09f11e09e83e09f11d11f11d11e09e11d11e09d11f11d11f11d11d11f11e09e81db6db6db6dbd5a080504930222870324
def g30 := Q7 W j4 8 0x2182605ec44e44e44ecc2272270177113913913c1844e44e44e44eb422722722728728728728720f6db6db6db6f6b568201cd24889dc06b218db6dbdaa09b807349222670062984c2613098db6dbdad5c8a0734922267008482788f0c71d209c31c2de8278278c78278c78c7d6413c63c13c63c13c63859d08f04f18f04f18f04f18f04f04f18f04f04e11f04f11f04f11f04f04f11f04f04f18f04e163413863c63863c13c63863c63c63856d04e18f18f18e209e31e09c31c31e09c31db6db6db6dbd5a5a0804930222870398c70c7018e18e18f2c0c70c70b5831c31c31c2be0c70c70c70ab831c31c31db6db6db6dbd5a59b80493022277016086054cdb6dbd5b7a5804930222670070b0340d10c830053c1b6db6fa35696820124c0889e0029a09c640afa09e09e09f1904f04f04f06413c13c13c13c43c13c13c13c13c43c13c23c23852d08f08e209e11db6db6db6dbd5a5a08073492227701ca
def A50 := Q7 W j4 8 0xdb6dedcdc039a48792b0026d3a5814e36053853865c14e54e14e54e54eec0a70a72a72a7014e18f053913b0a44eaa113862c44e18e44e44e18311385395385395385385395385385385385395391385fc44e18e58e18e58e18e18e58e18e18e18e58e18e18e44e44e18edb6db6db6ded6ad04024981114381b05385380a70a70a796053853864c18e14e14e17b063863853863b6db6db6db7b54137009260444ee02750c6db6ded5bd0402498111338031538538539b029c29cd814e14e14e6c0a70a73611846061c14e18e14e14e14e14e14e177063863863853863863b6db6db6db7b5ab91409260444ee03a513913ab034227227044e18711391382272272272272272472476db6db6db6fa36a820124c0889dc04eec2613036db6fa36b228124c08899c01d29c29c29c29cd814e14e029c89c89c29c29c89c31c31c29db6db6db6dbdad5a091493022277012a
def m29 := Q7 W j4 8 0x262280e00d3800a79b6db6fa356820124c0503c9e002936e8478478476a42908f08f20f08f08e1a3443c438887847847108f10f10e14b36db6db6db7ab4100e692281e4ee02db5033e4a0014736db6f566e01cd24503c99c022e9c29d6814e14e1af053853853853869c18e14e14e14e14e1a3063863b6db6db6db7b7ab410092601e4ee02a34e29c35614e29c53867c31c63b6db6db6dedcdc024980793300636db6f6ede0124c03c9580136c6db6df46dd040249807933802fca067cdb6dbdbd5a08073490f267006f
def O89 := Q7 W j4 8 0x1906410611886061c1b6db6fa357228124c0883c9e0029e11c61c61c61f21e11e61e11d21d21e11e11e11c43e11e11e11e11f21e11f03e11c61f21c61e11c61e61c61e61c61d21c61e11c61c61c3068478479878478478479878478476db6db6db6f56824524c0883ca1c0a6211c3a6887847d078470e7a11e11d03f05847847c1611e11f41d41d41f41e11e11e11f41e11d41f41d41e11e21c376887d07d07108f10f81ea0ea0ea0e17f423e83c23858d08fa0f08f81f08fa0f08fa0f08fa0edb6db6db6dead04039a491079438185c889206dc8a00bd82be4504c6db6dbd5a09b807349220f27800c3c431214847847907847847847907847887887887d244385dd08f08f08f08e211e11e11e11db6db6db6dbd5c8a07349220f277019493893871c24e24f30e24f30f30ef41270dfa21e11e61c49c49e61e11c49c49c49c49e43c49c49e61e11c3768471270d9849c49e61e61c093c438938938938c3c23c23cc3cc381278478478478471879879870ad849db6db6db6dbd5a0804930140f2870318938938939d03861271271270db849c49c35e1271275a0938938187187187030e30e15736db6db6db7ab37009260281e4ee030fc0d58054cdb6dbd5b7804930140f267007d
def l59 := Q7 W j4 8 0x104e1fb41387dd04f04f04f8c8278278276641904f04f04f04f10f04f04f04f04f08f08e211e11db6db6db6dbd5c8a08873492227701a58613036db6f57226e21cd248899c01ba30981b6db7ab914108e692444ce00db21e1ef2c3ac3ec3cc3879cb0e1e3643cc3cc3cc3876cb0fa0ea1f21f21fa0eb0fb0f81e1d7643ac3ec3ac3ac3cc3872cb0fb0fb0e161e61d61f41d61c336587d879870b9961f61f21c286587d87d07d0f587d876db6db6db6f56820124c0883ca5c0c2f0e18701870c3861e640c3861ce40c387ac1870c3c41c30e1870e9830e1870c3871c1870c39681870c3861c061c30e197061c30e1870b7830e1870c39681870c38d891030f1070c3b6db6db6db6dead04dc024981107944015de489038601931281605acdb6db7ab6f41009260441e4f0016d08e30e724238c39c81df443c23cc3c23c23cc3c23c23887c23c23c87c23c23c87c23873d08e30f30e30f08f30e30f30f08e30f30f30fb41871878471871870c7a11e61e11e61e11e61e61c423b0b08f30f08f21f08f30edb6db6db6deae45024981107943819340f0c8487243921ce4243877c4872438243903c81e487207921c90e48724386fc4872438243921d85243921cb4243921c316243859c487243921c81e4876db6db6db6dbe8d5a0804930220f2880267
def W45 := Q7 W j4 8 0xb02c0d20c13006db6dbe8d5c8a088493022278009889c89d09d09e09e51c89c89c89c89c89d09f09c89c89c42e227947227a27227a27427c27227a27227227227227227427227a27227227a27a27109889e89c51c51e09c89e09c51c91e91c89c51e51c89e51c89c51db6db6db6dbd5a080493d3022287031093893893913863893893893893893893893863b6db6db6db7c9ab41009260444ee020f2724e89d13c2798e49c9392724e49e9392744f89c9392724e49d1392724f49c938c718f09c93c2784e49c63c4f30e49db6db6db6f5682017924889d8077e09c416827c87487103a09f21e09d4c827101a11e09c3fe82782740fc1609e09f05827c87827c0f827827c87487487c87827827827c87827c87827827487487827847847c87c87104f08f81e90e90edb6db6db6dead0444039a4911438171cc4304c0fd90c43036db6dead04dc44039a49113c005243121d09d09c07dc84e84ecc42742783109d09d09d09d09d09d21d21d21d21d03db6db6db6dbd5a08480734922277017384e84e84ecc287287084e84e41e84e84e84e50e84e88e88e111db6db6db6dbeed5a088734922277013c
def G12 := Q7 W j4 8 0x29d29c29c29c29c29c29d29d29dd814e14e58e58e029d29c29c29d09c91c91d09c29c29d29d09c29c29c29c29c29c29c29c29d29d09c4064270a70c72c72c7018e18e84e14e18e18e84e18edb6db6db6df76ad0442498111438163d3c5385385385388dc14f14e14e22f053c53853c53c53eb029e29c29e29e29dd821f423853c13c13c63853853c53c13c63853853853853853853c53853c53853c53c1387fd04e18e18e14e18f18f18e209c29e31c31c31e09c31db6db6db6dbd5c8a088493022287033fa70a70a70a70a70a7960538538539b04660a70c70a70a70a70fd831c31c063853b6db6db6db7ab9137109260444ee02e70c2606db6deae45bc4249811133803753853853853ab029c29c29c29cd818e22b06385385385387dc18e18e18e029c31c31db6db6db6dbd5c8a084493022277017fb036db6f5722824d24c08899c018a0782c223911c6c223911c446223911c88e13088e447223887c4472238223911c81e40f223903c81e447223911c88e4470db6db6db6db7d1ab411100926044510040309d09c31c31d09c31d09d09d09d09d09d09d09c31c31c31db6db6db6dbd5a08580493022277012d
def x66 := Q7 W j4 8 0xdb6deae129a4980d12b0026c4e18e18e18e257113913b3089c31c31cd844e44e44e44e44e44e44e44e18e18e5c2276db6db6db6f5682014524c0889dc06171c63a2744e89d13a2744e31c63a276db6db6dbd5c85149302226600d68a7127a29f31d31c48e8a7cc78a75b229c47e4c78a711da29c44ec478c78a78a7cc78c710da29d31e29d23e29e29e29f31e29f23e29e29f03c41ec474c74c74c78c74c7cc7cc7098f18e98f90edb6db6db6dead0444024981114b816ad3829c029c14e0a7053829c6c053829d2c053829c6c053829c14e237029c14e96029c496053829c18e0a7053829c14e20b029c18e0c727014e0c706386db6db6db6dbd5a09b8880493022288025fb04c1304660db6db7ab6f4111009260444f0011f4e14e14e96053a63853a53a5380a70a7117829c29d29d29dd814e94e84e84e18e14e84e243213a63853a13853853853853853a53853a53853853a13881c84e18e98e18e18e14e18e98e18e98e14e18e98e18e84e84e18edb6db6db6dead042402498111438193427427427447427115909d09d09d09d09d09d09d09d11d11db6db6db6dbd5a09380493022277012f
def r88 := Q7 W j4 8 0x160d036db6fa356820d24c06899c01ae7709cd09e1909e13c8784f09e23b6db6db6dead041b9a48d1330067edb6f566e0dcd246895801376db7ab4104e692344ac009b13913a07c23c23e298289ac44e44ec2913896c44f48e44f48f08f81e44f48e44e44f48e44e44f48f08e44e44e44e44e44e44f08e44f41e44f41e44f41e44f48e48e48e48e44f08f08e48f48e44f48e48e44f48e44f40edb6db6db6dead04029a49811143819140f133913a2712ba23a27c8e89d13e4788e89f23a2744e89e07a2744f83d13e0f44f91d23a4788f11c4c648e89f23a4744f91d13e076db6db6dbd5c853493022276020b982c12f9b6db7ab9184a69260444ce00ef2f86911e23c4788f11e07c0f81f11e23c476db6db6dbd5c85349301a26600ed
def s40 := Q7 W j4 8 0x12724e29b42714ba13e309392724f4c24e49e9392784f8c24e49ec3927a4e49e1392730e61e1392784f11c4f624f11e8798724edb6db6db7ab4106e692444ec03f10c24e49e1849c9398713ba83b6db6db6deacdc1b9a49113300614e66db6dead041c139a4911338032538a71478538a7143853ca714e27f44784f31c538a794f09c538a714e29e538a714f29e1389ed09c638c784e29e238c784e31db6db6db6f56820d24c0689d807d69c538a2c29c538a713b8638c76db6db6dbd59b8349301a26600c6db6deadbc1a4980d12b0026d38a718e2830a714e2730c718edb6db6db7ab41049260344cc018db6dbd5a09249301a256004d
def K32 := Q7 W j4 8 0xd39a715da538acd29f5869c556a8f49c54e34f29e939a734e69cd3da794f29e938a7d49ce39c738e69e53cc7149a63cc7a4f61db6db6db6f56820d24c088a1807ea9c538a7960a724e49c938adc29c5392714e29c538a734e29c5392714d8938c718e31ce38a714e31c51e18e49c938c76db6db6dbd59b8349302227601da9392724e49c938a2cdb6db6db7ab6f069260444cc01474e14e14e029c29c29c31c55e0c70a70a70a714b831c31c50e0c70c76db6db6db6f56820e0924c0889dc052e8336db6f56824a0d24c08899c01924e24e24e6c1271270d20c127127024e24e24e24e24e24e24e28e27f36db6db6db7d1ab41069260444ee029b2724e2a342718f09c9392724f09c9392724e49c93d2724f09c93d2724e31c63c2724f09c63cc728e49c938c76db6db6dbd5b98349302227601c1c718e49c9392724e49c638c76db6db6dbd5b68349302226600c0
def G38 := Q7 W j4 8 0x44e89d13a2744e89d138b6c89d13b6db6db6deae42924981113300686db6f57214924c06895801369c29c5a60a78a70a72b029e29c29e29c29e29c29e31c29e29c29e29c5968478278c70a70a78a78278c70a78a78278c70a70a70a70a78a70a78a70a78a70a78a70a78a7827163a09c31c31e09c29c29e29c31e31e31c2b60a78a70c78c78c7018e18f04e18edb6db6db6dead041c024981114381cbd38538538538538538b3c14e18e14e14e14e2c3063863863855c14e18e18e1b6db6db6dbd59b83804930222770163a9836db6f56de0e0124c08899c019ac0b08c0b10c014f06db6dbe8d5a0838049302227800a6b0d04e46413c13c13c23c13c13c1904f04f04f04f04f10f04f04f04f04f04f04f08f08e14b413c23c2388476db6db6db6f56820e01cd24889dc072a8e0db6dbd59b83807349222670066
def a36 := Q7 W j4 8 0x21849c93c309392730e19f5076db6db6dbdb9b8073492226600c2a38a38a38a38a3ca9320bdc28e48e48e48e28e28e48e28e28e28e28e28e28e48e2ef1238c38c38c38a38a38c38c39239238c38a3ac3ac3bb051cd1c91c5c61473471473471473476db6db6db6f56820124c0884ca1c0aaa8e51d23a4728e91ca394728e51d238bac91cc398728e61c5e630e91d2398748e2df14728e51da3b6db6db6deae42498110993b00cdd1ca39471738c38b6c51db6db6db6f572124c0684c99802c6149105d6247247507247a0750750766123923923923923b6db6db6db7ab4100e69244264ee025323c5123a47173b03a4748edb6db6db7ab90e69244264cc0171b6dbd5c873491a13256004d8321416f889c89c89c89d11c89c89c89c89c89c89c89c91c89c89db6db6db6dbd5a080524930222770144
def n93 := Q7 W j4 8 0x36db7ab84e69234284ac009b4e34e14e34e34ef40a70a71a71a718b829d2c0a72b029c29c29e2c0a712761449d54127187849c49c6160a70a71270a71a70a71a70a70a71a70a70a71a70a70a7127181849c31c71c31c71c31c31c71c31c71c29c29c31c3660c71271270c76db6db6db6f6f56820124c088a1c0d9e9c538a7960a724e49c938c4c29c5392714e29c538a734e29c5392717f8938c718e31ce38a714e31c35e18e49c938c76db6db6dbdb9b8049302227601da9392724e49c9386acdb6db6db7b76f009260444cc014727127360938939b049e0c127127024e24e24e24e24e28e28e1a736db6db6db7d1b741009260444ee0281271279a0938938c1c18e24e24e24e24e24e18e18e18edb6db6db6dedeadcc024981113b808f638c724e49c938c718edb6db6db7b76d009260444cc015527127127720938938bfc8611906093893893893c1824e24e24eb41271271271871871871870d1843db6db6db6dbdbd5a08073492227701b1
def U32 := Q7 W j4 8 0x48e48e33b0c38c38c3cc39239239238c3923923923923923c879238c3923d079238c38c38c3cc39238c38c3cc39439239238c39238c2c48e30f30f30e2a7123923923cc3923923b6db6db6db7ab73009260442850e054d87187187361239239239239238c38c38187247247183891c91e6830e30e2a336db6db6db7ab6d00926044284ee02d1239238ccd10f10f10fa20cbc32b123923923d0a48e48f41e48f10f82923923d83923d83923c43923983983c43d83d8388878870dd891e21e83cc1c91c91c606247177a21c58ed1053e247b07247a0f247a0f247b07247b076db6db6db6f568201cd248850a1c0cbe141319848e48f0a12392398398380dba81c91c91c5fe247247720b0d0a0a6c48edb6db6db6deacdc039a4910a13b80b9cc88788789221e21e21e41e21e41e21e21e21e21e21e21e21d5910e52443c43c4388879076db6db6db6f572201cd2488509dc0646438c9c91d23e1523c87c2a4748fc1e43a47e0ec1d83c8790e32324790f83d83a4748e91c5d648e91f07a47e0e91db6db6db6f5721cd2488509d80742a0c7c4c6db6deae46139a4910a133803be3e92487a0f21e83c87173a43d076db6db6dbd5c873491a1426600cf
def a87 := Q7 W j4 8 0x3530b1b6db7ab9f90926044284ce00db4728e3570d0d21ca3d8790e51ca394728f43e838c8d21cc398790e61e8398728e51c5e690e26314728e51e87b6db6db6deae424980d0a13b00e16a628e31f18730e51ca394728e25f1476db6db6dbd5c249301a1426600dfdb6deae7a4980d0a12b0026c8e2471239a824712386482834b0d1c2471238123891c48e247123891c48e2871438a1c06fc247123b0a2471238d82471238c3c247165a0a0aac247123891c48e2476db6db6db6dbe8d5a08049302214288028bb0541900381606db6dbe8d5c88049302214278009891c64247247048e48e48e48e48e48e50e3431239239239b091c91c91c91db6db6db6dbe8d5c849302214277015cc8058db6dbe8d5c849301a14267006c
def x35 := Q7 W j4 8 0x1871871872872871bd861e2410f10f187187287187187187187187030e30eb418718710f6db6db6db6f569a8201cd24889dc062e1392724e89c9392744f11db6db6db6f572a81cd248899802e3473471b9a43e61e61f641b586ce3471a7aa1e61c67e347987987347347347347b0f90f987a0f19baa1ce1ce1ce1ee1ee1c4c3cc3872d30f30f30f60e68e31b1a38bed30e2d76c82bf1a3dc3d4389bc68f70e68f61e68f61edb6db6db6dead0402498110a14b8197d1c51c51e541b1d828e48e48e48e36f0a38a39238a38a38a38a39a38a38a39238ccc48e30e30e30e70e70e051c51c61c38e18724724718714734734718b851c51cd1cd1de828e28e2d34a82bb0a39238a38a38a3b6db6db6db7ab37009260442850e061d2385848e48e48e48e50e1c31239238c4c48e2cf4282b736db6db6db7ab6f00926044284ee0249471471b051e43c51e61c69688714798788714798718798714714714714790f14790f147987907197a21c61c61c51e61c61e61c51e61c61e61e61d7830e30e30e30e28e28e5a0a3cc38a3cc3cc3888761451c51c51e43db6db6db6dbd5c880493022142870321a1e3630d1da1ec3e8768ed1e87d0fc1e32b68770ee1ec3d871adac3d87b0fc1da3b4717bb4389acd1da3b47e1edb6db6db7ab909260442850c038f47147035f12828e28e3270c38c38d5c30e30e28e28e28e28e28e6c133851db6db6db6dbd5c8c2493022142770161
def q22 := Q7 W j4 8 0x538a714e29c53ca714e49c938a724e89c538a714e29c538a714e49c6f624e31c638a718f09c53aa718e49c938c76db6db6dbd5caa049302227601cba38a38a38a39238a3c2828e28f20e28f20e28e28e28e28e28edb6db6db6deaddd04024981113b809ad1c28e36051c28e393051c28e1470a3891c48e247123c140a3851c051c28e10f087891c21e10f0a3851c28e1470a3851c36db6db6db6df46ad550402498111440100638638638638638638638a3863c43863c83863863863863b6db6db6db7ab5141009260444ee025513913a13a13c13ca3913913913913d13913a139139138e2c44f28e44f44e44f44e84f84e44f44e44e44e44e44e44e84e44f44e44e44f44f44e387113d138a38a3c13913c13c13923d239138a3ca3913ca39138a3b6db6db6db7ab41009280604450e0621271272272270c71271271271271271272270c76db6db6db6f9b56820124c0889dc041e4e49d13a2784f31c9392724e49c93d2724e89f1392724e49c93a2724e49e9392718e31e1392784f09c938c789e61c93b6db6db6dead04031a49113b00efc13d438c38dfd04e30f04f04f04f50f04f50f04f92413c13887c8b04f50f04f21f04f04f21f04f04f50e30e30f30f04f30f04f30f04f04f04f04e30f50e30f08f30f30e209e09e09e11e43c61c61db6db6db6dbd5aaa08073492228702df
def x83 := Q7 W j4 8 0xb0340b02c430541dd9b6db6f572282016524c0889e002ab6db6f5682016524c06899c016223a23a2385888e88e88e88e6c447447447447447c07447c074474471d9911d11d11d11db6db6db6dbd5c8a059493022277018ab036db6f5722816524c06899c018a4420f307507307307307307507307a07307307307307a073073073076db6db6db6f568201cd6524889dc054224287a072872872872876db6db6db6f56820164c094889dc03038f58e38e3a30e38e3963963963d63963d63c63e6838e3974a3963d63c638e3d18e38f18e58f30e31e58f58f30f31f30e38f50e58f21e3834a38e3d638e38e3ce3ce382c72c72c78c72c79876db6db6db6f56aa820124c088a5c0b331c71c31c31c71c31c71c31c31c31cb1cb1c73e0c71c70c78d031c51c51c51c7360c71c70c70c70c70c718718718718f0c71c70c70c70c70c710f1bf851c31c71c71c0638638e38e3af031c71c31c31c71c31c31c31c31c31c31db6db6db6dbd5a6a080493022287033e
def K91 := Q7 W j4 8 0xd39a754ea9e538f6c69c7aec8f31cd3ca7c4e69cd39a734ea9d53e271e9b139c738e71cd3ca758eb1e63e27d0edb6db6db7ab410c92604450c038f4e29c538a754e89d138a744e89e638a714e29c538a714e29d53a271e79138c718e29c63cc784e29d538c744e89c63b6db6db6deae5d024981113b00eb49c49c49c89e0c127127024e24e24e24e24e28e28edb6db6db6df46ad04324981113b808a49c93a2744f09c79e24e49c93e3093927c612744f89c93927d0e49c93a2724e61cc3c2724f09e2392788f83cc39276db6db6dbd5a08673492227601d389d13c2744e89d13a2788e89e23b6db6db6deae5d039a4911330066c24243921c90e487443921c90e487207921c81e487243921c121c90e487243921d10e8871e3890e487243a3840f243b6db6db6db6dead0402ca498110e94400fa42848e48e48e48e88e48e48e48e48e41e48e41e48e48e48e091c91c91db6db6db6dbd5a08659493022277015391c91d11d11c77e1db891c91c1962472d091d342471b111d2c2472d091c91d542472471d111c91e81c83e81c91e81d11e81d4c24729681c75e2471d5891d4c2472472474474472472d091c18624724706f911e81db6db6db6dbd5a080594930222870310
def k78 := Q7 W j4 8 0x60ea0f22107983a83983a83983983820f30730730750750772183907983983983b6db6db6db7ab4100e688443a4ee02e502907907a07907907907a07a07b3083c83c83c107907907907907820f20fd2107b6db6db6db7ab4100e6923a1c4ee02e922107983a83983983983820f30730750750766183983983b6db6db6db7ab4100e69244184ee0259110a0e40f2078283941ca0e507483941ca0e5070507283941ca0e907483b18507283941c756283903ca0e5072839685072838d8db6db6db6db7ab410092604a443a510043104e38e18e38f04e18e38f04f04f04f18f18e3db4138e3c13c63c138a38a3c13c63c138e3c13c63c13c13c13c138c3c138c7c138e3c13c138e3c13c13c138fad04e18e38e18f04e38e18e38f04e18e38f04f04e18e18f04e18edb6db6db6dead4d040249811143819b4138c38c3c13c138f3d04f04e21f04f04f04f04e30f04f04f04e30f04f08f08f08edb6db6db6dead4d04039a49113b80bc61c61c61c61c61e6418728728718718718718730730718718718718720f1f18a1c61ce1ce1c0c38c38c38c38c38c38c38c38c39c38c39c39438f1c30e70e60e61e30e70edb6db6db6dead0432498110e943814648841e60ea0e60e60e60e083cc1cc1c83cc1cc1cc1db6db6db6dbd5a0867349221d2770117
def F54 := Q7 W j4 8 0x60e60ea0ea0e41b104c60e41e41e40b107983901c41ea0e4031839838ffc60e60ea0e60e60eb22980c1cc1d41d41d41c83c7f63073073071f58c1c5de5076307c61e98c1d6420f530c1c7ee3071d78c1d4c6db6db6db6f568201cd248874a1c0be72020b90c190a44310c6db6dbd5c8a0807349221d27800ae8c6db6dead04039a48e8d1338030d0740f81541d41d41d41d41d41c103ca0e81e864883cf283a83a83a838bac81ea0ea0ea0edb6db6db6deae45039a4910e93b80c85ce08c6db6deae45039a48e8d133803840a81f01e81e81e81e81e103d03e03e03d5881e81e81e103d03d03e9881e81e81edb6db6db6dd04039b624910e93b80ba43c43e84607607607021e21e21eac60710f10f56303b03b03b03b03b6db6db6db7ab00e6c292443a4ee02950f10f81581d81d81c087887b03887b03b03b03b3181d81d81db6db6db6dbd5a0735c49221d2770135
def q61 := Q7 W j4 8 0x187187187187907187207861c61c0c38c38c38c38bcc3b30c3c838c38c38c381871871874e0c3b6db6db6db7ab914092603a344ee0341438a1c90e4878482871438107883c41e2871438a1c50e2870287143921c90e3d70a1c50e2871078a1db6db6db6db6fa356820124c08874a20070e43a21e12121c90e090e48799090e8874439c8487207903c81e3ff103c81f32121c90e4870487243968487243921d10e88765090e487243aa8487243921cb4243921c6c207921db6db6db6db6f5682012510c08874a200ac30e1870c3861c30e1870c390bc28714380c38a1c41e1870c380c3861c30e1870c3a681870c38d81870c3a681870c3861d340c38a1c30f1070c3b6db6db6db6deadcd0402498110e9440123e1c61d21d21d03c61c61c0c38c38c38c3ad061c61c61c61cd890e30f20e30edb6db6db6deae45ca498110e93b80b261c30e1870c3861c30e88744380c3a21d01e1870c380c3861c30e1870c3861c30e96061c30e3a061c30e96061d10e187883861db6db6db6db6f5682460124c08874a20085602903c81e40f31481e40f2079c840f407a03ce4207903c81e40f207903d01e40f2078207903c103c81e40f211881e40f207903d01e80f63081e40f207a9840f2078e840f207903c81ea6103c81e01336db6db6db6dead04039a498110e944017be1c83c61c61c61c61d5830e41e30f20f20e061c61c61c4838c38c3a7061db6db6db6dbd5a08049301d0e277015b
def j26 := Q7 W j4 8 0x12724f11d43c47d212724e49e8a49c93d0f24f11f4392724f61c9392788e49cc398788f61c93c4788fa1c93c47a1e61c93b6db6db6deace4039a49113b00f342730e89d13c27d242744e89f1889e13d0f44e89f13a2744f61e13a2744e89cc398784f11e23c2744f11e8798744edb6db6db7ab40f8e692444ec03a543a43a43e90a1ca1ca1dc850e50e41e41e81e50e50e50e50ed4287287287287287090e50e50e41e50edb6db6db6deeeae45039a49113b80db49c93a2744f21f4849c93927a292724f43c93a27d0e49c93d8724e49d1392730e61cc392750ea1c93d07a1e61ec39276db6db6dbd5a08073452227601dbe1ce1d61d61c8962218e1c87621b8866387215961cc3cc3cc3ce1d43d61c84e20f87e63875d16c070e70eb0eb0eb0e0e32c39879c38fbc70e2fb2c3b583e70f7c70eba0f2c3c31c3ad861eb61c3805cdb6db6db6dead0402498110e94b8174e1c30e1870c3861c30e18701871481870c3861c30f1070c3861c30e41b061c30e030e1870c3911c1870c3861c30e1874b030e1871d030e1870c39681870c3a581870c39683bf061e20e1876db6db6db6dbd5c8a0804930221d28802d3c38c38c38c38c38c38c3905c30e30e30e30e061c776187907187187187030e30e30e9c1876db6db6db6f56820124c074689dc064b0e30e30e30eb0e90e90e30e90e30e42f0c3a83a838c3c838c38c3ac3a07904c90e30eb0eb0e061c61c87e1871875871871871871871874b2641ed861d61c61d61c61d61d61c5ee4871db861d61d41d43c61d61db6db6db6dbd5c8a04930221d287030a
def K26 := Q7 W j4 8 0x51c28e3a051c28e47b051c28e1470a3851c8ee0a3891c48e147123891c8e6123c140a3851c28e46f051c28e021e10f0a3843c21e1470a3851c28e56051c28e028e2470a3843db6db6db6db6fa37756820124c088a200aa64e24e24e44e44e44e18e24e24e24e24e24e24e18e18e18e28e18edb6db6db6decead04024981113b80a1c9c49c49c49c91e0c127127024e24e24e24e24e28e28e48edb6db6db6df46ace4024981113b809644e28e44e44e44f0a11391382272272272272271476db6db6db6fa35681f124c0889dc04560c1271271271271471475076db6db6db6fa356820114c0889dc03331c18e36031c18eaa031c18e0c7063831d34063831c18e0c74d018e0c7063831c8ce0a3851c28e1470147047831c28e10f063831c031c18e2e031c18e0c7063851c18edb6db6db6db7bbab73410092604451005238e18e18eb40c70c70c76a06386392392392392384792390786386380c70c70c72470c76db6db6db6f775722e524c0889dc061f0ed0e30f522c845f0c38c38c3b43943b43b43916c50e50e90e4570c38c3b43b03b07b03887d0ac0e30f42b03943b438c3b438c3b43b43914c30e30ed0e30e30e50e30e30e5a0d8061da1c61ca1ca1da1ca1d81d83c61da1c61db6db6db6dbddd5a080734922287033a
def H30 := Q7 W j4 8 0x2138c744e89c93684e89f13a2744f09d13a27c4e89d13a2744f09d13a27c4e89f13a2718e31e138c798f09d13cc718e89d138c76db6db6dbd5c8ad49302227601fac744e89d13a2718e31d13b6db6db6deae455a49811133005af1db1c71eb45d09261c71c71c76c72c76c76c72478b1cb1d31c9161c71c76c764724388fe647235871d91cb1c71db1da1da3c63c63c63c71da1cb1d83c8c66471c72f07c038ed8e38e58e58ed8e58ed8ec8e58ed0ed1edb6db6db6deeead04024981114b819069cd3ac758f31f6869c8eea8f51cd3cc758e69cd39a734fa1d63d0f22faa39c738e71ee39a758eb1f63ac798eb1ec3b6db6db6deace4024981114300ec4a738ea9d53ca7da4a7239aa3cc7c4f89f13aa754f29e53aa754f89c8b6c4e71ce39c738eb1d63ac798f89ec3b6db6db6dead03e24981114300e263963863a63a63ed031c31c31cb1c31cb1cb1de818e18e58e18e58e48eca123923863923863919c18e18e58e50e51e50e50e18e90e18e18e58e41e45712386396396380c70c74c70c72c70c72c70c74c70c70c70c728f6db6db6db6f7757228124c088a1c0c8627227427427847c5089c89c8de22722722742722722723d889e91c89e91c89e91d09f11c89e91c89c89c89c89c89d09c89e83e83c8a6227227a0fa0f241889e91c91c91c91c89d11d11c91e91e91c113923d23d23b7089e91c89e81e83db6db6db6dbd5a08049453022287035a9392744e89e13cc724e49c93d3093927a4e49d13e2724e49c9392744e49c93d2724e31c63c2724f09e1392718f13cc39276db6db6dbd5a0806f492227601e8
def X40 := Q7 W j4 8 0x83089c89c89d09c89c89c89c89c83db6db6db6dbd5a080732e252227700e489c44e227213c0c113889c96e113889c44e227113889c44e22702271138d8227113909c44e2271438a1c44edb6db6db6db7bdab410092604a4451003af06093893b6db6db6db7d1ab4100604a444ee01214e34e14e34e14e14e14e54e14e54e14e14e14f16053893832c24ea60938938d824e14e14e24e14e34e14e34e14e14e34e14e14e14e14e24e4af0938938e38638e3863863863853853863863893893863b6db6db6db7bdab410092604450e05e12712712722783049c49c49c49c89c49c49c49d5824e24e049c61c43db6db6db6dbded5a080734922277014d89c89d09d09e09f0c22722753089c89c89d09c89c89c89c89c89c89d09c89e89e89c113913d13d13ed089e89d09f09f09dd844f44e50e50f04e44f04f04e50e44e44f40e50f50f50edc227a276db6db6db6f56820124c09088a1c0b4a4f11e24e4a3093c47893c13c13c13c63893c93c13c63c63927c24e24e24e24f24e24f24e24e24f24f04e24e24e24e24f24e24f24e24e24f24e24f04e24f24e24e18e18f04f18e24f18f04e24f18f04f04e18e24e24e18edb6db6db6dead6d0402498111438193c9c49c093893b3049c31c31cd824e18e18e49b09389389389389386386397049c49db6db6db6dbd5aba080493022277017b
def M45 := Q7 W j4 8 0x2c26d9b6db6fa357228200c094889e001e36db6fa3568200c0946899c016227227227227227227227269889db6db6db6dbe8d5c8a030252227700dadb6dbe8d5c8a030251a2670058818427213909c84e084e42725f884e427413a09c84e427265884e427213998427213909d04e427213909c6c213909d4c207903c81e4276db6db6db6dbd5a08049302e2522288023083089c89c89c89db6db6db6dbd5a0807030252227700a889c89d09d09e09f0c227227227a3089c89e89c89d09f09c89c89ec1c89c89d09c89c89c95e227a27227a27227a27427c27227a27307307827227827827227887a0f307227887b07227a276db6db6db6f568201cd249488a1c0b0a27227427427827c3089c89e89c89e8c227227a27227427c2722722725f889c89c89d09c89c89e89c89c89d09c89f01c83e09c89e09e09c89e11e83c89e11e21c89db6db6db6dbd5a08073302522287027a
def Z91 := Q7 W j4 8 0x1189200b08c0d09de6db6dbd5c8c2a04930252227800a584e84e84ee4427427427084e84e16213a13a1393dc84e4eb243a13a43a13b6db6db6db7ab913692604a444ee02bf13a2744e89d138c744edb6db6db7ab91589260444cc01593bc4eb134d04f04f04f04f04f04e02c82782782756413c13c13ad209e21e21e21e09db6db6db6dbd5c8a04930251a2770181a402c1a36db6f570a8124c0946899c01da18058346db6deae44da498128d133803bc4e227113909e06089c44e044e227213889c44e227113889c089c44e227113909c44e2271438a1c44e287113b6db6db6db6df46ad0402498129114400ee49c49c49c49c49c89c89c89c9be26b849c49d4c1271271271271271272271271272b049c49c89c49c49c61c61c61c61c49ca1ca1c49c43c61c49db6db6db6dbe8d5a080302522287023f
def u62 := Q7 W j4 8 0x89c44e206143c4fb40c218c6089c44e227113ac8227113889c44e2270227113889c44e227113946c2271138d80b044e2271438a1d541138a1c44edb6db6db6db7ab41370092604a44510049f271271271271270c71270c70c727b849c49c49c49c49c31c49c49db6db6db6dbd5aca0804930222770145827413909c84e104e427213909c84e427213909c84e4270427213958427213a98427213a09c84e4272138d8427413921d04e487213b6db6db6db6df76ad040249812911440112c09c86143d027813c09e04e09be813c09e04f027813c09e04f027813c09e04f02700b204f027813a59027813a99027813a69027813c09d2c813c09d8c813c21e10e50b421e04f027843c09db6db6db6db6f5722820124c09488a200b560c01a05846141cdb6db7ab91370092604a444f0013b41d04f04e4db413c13c13c13c13c1380b209e09e09d6904f04f04eac8278278878878276db6db6db6f56820124c094689dc062e180682c6db6deacdc02498128d133803bc1393fc84e84e4fb213935c84f04e84e84f84e84e84e84e84f04e84e84f84e84f84f84e109cac427c278274b109f09d09f09f09c93e427c27487487827887279a09d09f21d21d09d09f01d21f21d09f09db6db6db6dbd5c8a04930252228702f3
def U68 := Q7 W j4 8 0x14f2c14e29c53aa714e29e538a744e29c538a714e29c53a2744ea3c53a2714e29e43a0f50e89db6db6db6e8201cdb124389d8063e9c538a714f2c14e29e53a2744f09f1889c538a791e29c53a2714f21c47c2784f09d13c8714edb6db6db7ab00e6c2921c4ec031b4e29c538a7960a714f29d13a2784f8c14e29c53c8f14e29d138a7c0e23e138a784f09e438a76db6db6dbd5a0735c490e276018d93893893913c1824e24e24e24e44e24e24e049c43db6db6db6dbe8d5a08073490e27701149392744e89e07e149392724f4524e49e8792744f83c93d0f24e89f07927c0e43e83927c0f81e83d0f24edb6db6db7ab4100e6881c4ec035f02907907a07907907907820f20f40f40f66107907907b6db6db6db7ab4100e6921c184ee024148c51f145d84e513140d44e4e7138d50f44f44f84f44f44e4cf513d13d13e13d13931c4c3025d8966a27255a89c94ea275b309daca276d321c7e6a87a87c87c87a87a87a27a0fa876d289d6c6db6db6db6f56820124c09488a5c0b3e271138413a09d04e227113889c44e227113889c44e22702271138d8227113a98227113889c44e52889d04e2274138a1c50e2276db6db6db6dbf0d5a080493025222880216
def o23 := Q7 W j4 8 0xdb6deacdc039a48592b0026c272ab913a272a9913a27c622784f8c44e89f13a2744f83e13a27c4e89f13a2741e83e13c472a7a13a27c1f81d13b6db6db6deae45039a48713b00e84c26152cdb6dbd5c8c2a073490e267007789e1889d13a2744e54760744edb6db6db7ab9136e6921c4cc018752c54743213c2781f09e13c2788edb6db6db7ab9140e692164cc01a1b6dbd5c2a073490b256004ddb6deae44db9a48592b0026c4e44e84e84f0611391382274272272274274272272272272a913913913a9483c83c83c83db6db6db6dbd5a080736c490e2770193
def q65 := Q7 W j4 8 0x887a07887887887c1621e21c83e85887887a0f887887c0f20fa07a0f887a07887887c07c0f20f1fda21e83e21e83e21f03e21f03e21e83e83c503d07d03d07e03e079078fdd10f41f10f41f10f81f10f81f40f41f40f41edb6db6db6dead04039a491071438194d7715cc56f6272b58ab6a4f49ca8629fa93d2729da93e2729b8a66a1e52f527a4f89e93e0f295a87d0fc1f83e87d0f6db6db6dbd5a08073490e28601d793893842742742712712712712742712712712756093893a13a23b6db6db6db7e1ab4100e6921c4ee028727127106159c5534184633049c49c49c49c49e0c127127127127907907d2093b6db6db6db7ab413700e6921c4ee02d909d09c89c89c213913913913a13913913913913ab089c89d09d11d09db6db6db6dbeed5a08073490e2770151827230ace827827827827106413c13c13c13c13c07c13c13c13ab209e09e09e09e11e11cac68478278276db6db6db6f57228201cd24389dc06faaf9b6db7ab913700e6921c4ce00cb57d09e13c3213c27c0f09e13c276db6db6dbd5a08073490b26600cd
def U67 := Q7 W j4 8 0x44e44e84e84f04f86113913913d1844e44f44e44e84f84e44e44f60e44e44f44e84f84f84e089cb36227a27227a27a272cb889e89cc1cc1e09c89e09e09c89e21e83cc1c89e21ec1c89e89db6db6db6dbd5a08073493c2228702c793893913913913c1824e24e24e24e44e24e24e24eac127127044e30e30e30e21edb6db6db6df1ead04039a49113b80b8c9c93a2744f09f1849c93927a612724f49c93a27c4e49c93d8724e49e93a27c4e49cc398784e49e13c2724f11e8798724edb6db6db7ab6b00e692444ec03cd13913a13a13c13e1844e44f44e44e58f51858b113d13913d13d13961c44f44e84f84f84e583113913d1844e44f44e44e84f84e44e44f90e44e44e84e44e90e90f04e44f04f04f08f41f41e121c89db6db6db6dbd5a0807873492228702e189c89d09d09e0c2272274274272272272274272272272272272275a113913913ad121d21d21d21c83db6db6db6dbd5a0807673492227701b493d309392744e49c9392724ec9c93927a4e49d13d309392724e49d13a27b0e49d1392724e61e4392728ec3cc3a276db6db6dba0807673492227601d09392744e89e13e311392724f4c24e49e9392744f89c93927b0e49c93a2724e61cc3c2784f09d1392788f43cc39276db6db6dbd5807573492227601d09392744e89e13e309392724f4c24e49e9392744f89c93927d0e49c93a2724ea1d43c2724f09e1392788f43d439276db6db6dbd5a07473492227601d0
def w66 := Q7 W j4 8 0x24e49d13a2784f8c24e49c93d3093927a4e49d13e2724e49ec3927a4e49d13927a4e61cc3c2724f09e2392788f43cc39276db6db6dbd5a08d73492227601e68272db909f09d09f21d09f09e09f21d09cb664278272d7a09d09d09f0c427827c3109f09d09f09d09d09f09d09d09f21e09d09d09f09f09c243a43c13c23a13e13c23e43c13c13e43a13c23e07a43a13b6db6db6db7ab412300e6924450e05df182616ac460431b6db6f56826e4601cd24889e0026e13913913b3089c89c113913913a1391391391382274472274476db6db6db6fbb568245cd24889dc04f209cb5682788782782782766413c13c13883209e09e09e09e21e09e09c413c23c23969d08f04f08f08edb6db6db6deae45048b9a49113b80dbda336db6f57226e45cd248899c0196d1a43c278642784f21e13c2788edb6db6db7ab4122e692344cc019bb6dbd59b9173491a256004d
def d48 := Q7 W j4 8 0x84e5db22744e5d742744f89d13a27c622784f8c44e89f13a2744fa1e13a27c4ea1d43c2788e5d342744fa1d13c47c1ea1d13b6db6db6deae45cb9a49113b00f8cc26173cdb6dbd5c8c2b97349222670077990c44e89e1889d13a2744e89d13972ca1d13e076db6db6dbd5c8b67349222660100b9e2e5a13c278642784f21e13c2788f11db6db6db6f5722e5cd2468998039b6db7ab8572e692344ac009bb6dbd5c8b673491a256004d89c89d09d09e09f0c227227227a3089c89e89c89d09f09c89c89ec1c89e89e89c213913d13913970c44f44e84f84f84e5bf113d13983983c13913c13c13913d03d07983d83913983d83913d13b6db6db6db7ab4100e6927e4450e05a72712712722722783049c49c49c49c89c49c49c49d5824e24e049c61c61c61c43db6db6db6dbe5d5a0807349222770171
def C47 := Q7 W j4 8 0x28e51d23a4790fa428e51ca3d14a3947a1e51d23e8730e61cc394750ea1ca3d07a1e51ec3947b0e91f439476db6db6dbd5a08073584427601ba93b1824e5f709397cc24f04f04f04ec6093c93c13e185ef177c24e24e24f26093c93893c93893893c93893c13e1824e24f30e24f24f24e209c49c61c61e09e61c49e61e09c49e61e09e09c49e11e43c61c49db6db6db6dbd5b9a080734922287030093893812712766093a1906118cc127830bd62eb849c49c49c49e0c1271271271271275a0938c38c3ad049c49e41db6db6db6dbd5b6a08073492227701dc93893b3049c49c213893893893a1389389381274474476db6db6db6fc356e601cd24889dc048a09cbd682782766413c13c13c13c13883209e09e09e09e21e09e09c413c13c23c23979d08f04f04f08edb6db6db6deae45cc039a49113b80dbcc05e336db6f5722da01cd248899c01c6f1a13c278642784f21e13c2788edb6db6db7ab7300e692344cc019bb6dbd5b68073491a256004d
def d49 := Q7 W j4 8 0x1b6dbd5c2a073441a256004ddb6deae44db9a20d12b0026c4e44e84e84f06113913822742722722742742722742720f20f20f20f20f20f6db6db6db6f568201cdb110889dc05a63e4a89d13a2751e89e13c8f44e89e13c2744ea3d13c2791e89d43a2790f21d13a8751f21d07a8751e89db6db6db6e8201cdb110889d806c29c538a714f2514e29e47a2744f03f0a89c53c8f14e89f078a790ec1e43c8714f21e47c8744f21e478a76db6db6dbd5807361442227601aea714e29c53c94538a791e89d13d07c28a714f23c53a27e0e29d83b0790e29c53c8791ec1d83c87e0e29db6db6db6f5681cd7110889d806ba4e49d13a2790fa424e49c93d1493927a1e49d13e8744fa1c9398730e61c93a8750e49e83d0f30f61c93b6db6db6deadc4039a21113b00d7c9c93a2744f21f4849c93927a292724f43c93a27d0e49ec392730e61cc392750ea1c93d07a1e61ec39276db6db6dbd5a09073442227601af
def N58 := Q7 W j4 8 0x63b48790f8481f21e43c8790f81e43b6db6db6dead04039a20d133006c6db6f566e01cd10689580137198c5e44e89cc5644e89f0a89e07e1513a27c1f21f4889f43a27d0e89d43a8790f21cc4650e89f43a27c0f83d43e8744edb6db6db7ab9140e688444ec03cb89c946db6df96ae45039a21113380374c26187cdb6dbd5c8c2a07344222670077c4e44f0c44f0c44e89cc3650e89f03a876db6db6dbd5c89b73442226600e4db6df9644db9a21112b0026e1f186d0581f03e43c8790f21e07c876db6db6dbd5c8a073441a26600db
def W19 := Q7 W j4 8 0x127127064b11906093893893893c1824f060c38c38c38878c3b6db6db6db7e1ab4100e688444ee026927127065341864718ad06118e412712712712712783049c49c49e0c1271871875a093c838c3b6db6db6db7ab413700e688444ee033992c26194c44e44e0c8622722722783089e0c22728728728728720f2876db6db6db6fbb568201cd10889dc054e18db6dbeea09b807344222670062c96230c8e321a21e21e21c40b01f01f01f01f10f10f10f10eb488788788788788788731fa21e21e21e03e21db6db6db6dbd5c8a08073442227701cc946db6df96ad04039a2111338030c6031d9b6db7ab913700e688444ce00e53013098db6dbeed5c8a07344222670075
def N12 := Q7 W j4 8 0x14e14e14e14e14e14e14e44f0605385380a730708f6db6db6db6fa35601cd8524889dc044e9c29c29c29c29c29c29c89e0c0a70a7014e60e11edb6db6db6df46ad039ae249113b8089c8841e60ea0e60e60f40e60e60e60e60e60ea0e60f40e60e60e60edb6db6db6dead04039a4910f13b80a244e44e84e84f20fa2113913913d0a44e44f41e44e84fa0e44ea2d88089ec1c89ec1d09f41c89ec1c89ec1ec1ccde227b07427d07d07335889ec1cc1cc1cc1c89d41d41c89e81e83cc1ec1c89ec1cc1ec1ec1ccce227b076db6db6db6f568201cd251088a1c0c964e49d13a2784f8c24e49c93d3093927a4e49d13e2724e49ec392724f49d1392730e61e1392784f09c93c47a1e61c93b6db6db6deadc4039a49113b00edc9c93a2744f09f1849c93927a612724f49c93a27c4e49c93d8724e49d13927a4e61cc3c2724f09e2392788f43cc39276db6db6dbd5a09073492227601dba394748e91e43e90a394728f4528e51e8794748fa1cc398730e51d43a8728f41e8794728f61ca3947b0e91ca398728f61db6db6db6f568201cd61249d8079b2f8cb632bb43993c637587a1e617184d43e87983d43f43982d61cc0eb0fa1cc06b0fa1c7feb0f61f43e87d0f43ca5eb0e5ff5876db6db6dbd5a08073442228601fe
def c92 := Q7 W j4 8 0x89cd3622722722734b889c89c89c89e0c227227227044e44e44e50e693113907b6db6db6db7d1ab9140e692444ee02df309868f36db6f57230e81cd248899c01de2744f0c44e89d13a27345913e076db6db6dbd5c89d73492226600ced1e345836db6fa3572281cd246899c01db6db7ab8740e692344ac009bb6dbd5c89d73491a256004d83089c89c89d09c89c89c89e9844e44e44e84e44e44e083c89c83db6db6db6dbd5a08073704922277014489c89c89d09e0c227227044e44e84e44e44e089c83c83db6db6db6dbe8a080736c49222770124
def y95 := Q7 W j4 8 0x6ad039a50b8a2801a6db6f56f66dcd245c95801364ec60939acc24e24e24ec6113b1844e44e6af1a7c24e24ea60939a1c24e24e68309389399fc24e44e67b09394ab2012712722712712769061ccee18718718712728728712710f299861c49db6db6db6dbe8d5a08073492228702ca93893893c186ab1a5d06118cc12712712712712783049c49c49c49c49c61c49e41db6db6db6dbd5a09d80734922277017898461aac4621800586a736db6df46ae4504039a49113c005aea336db6f57227601cd248899c0197519181b6db7d1ab4100e692344ce00e3b6dbd59d8073491a256004d
def n92 := Q7 W j4 8 0x42736d913a27367913a27c622784f8c44e89f13a2744f83e13a27c4e89f13a2790e83e13c47365a13a27c1e89e23e0f90e89db6db6db6f56f681cd24889d807c66130d8e6cdae6dbd5bdbca07349222670082d86019b4dab7b40e69244022ce00cfafdab7b40e694442ac009113c3113a2744e89cd76c0e89f03b6db6db6deadecdb9a49113300676c71aed0c84f09e43c2784f09e23c476db6db6dbd5bda073491726600dbcd866dbd5bca07349172560058d7ed5a0734917011560048
def y60 := Q7 W j4 8 0x29c29c29c29c053853853a13a13c1884e84e14e14e14e350a70a70a772047847847847847b6db6db6db7ab40e6d8b892444ee03234e29cd38a714e49e5829c9392714e29c538a731e49c5392714e29ca398fa0e23c9392730e29db6db6db6e81cdb17124889d8063e9e538a7960a714e49c93c27c60a714e29e478a714e49c53d0711e29e23c8f84e29e13c2790e29db6db6db6f55cd857124889d8066213a13913913913a1391391384272272272274e113913a13a23a23a13b6db6db6db7d5ab40e6b892444ee02a304e461bad06413c13c13c13c13c13c1389078278278274e413c13c13c13c23c239b9d08f08f04f04edb6db6db6deaded039ae249113b80d96e336db6f56f66dcd71248899c019771a1909e13c27a0f09e13c4784edb6db6db7ab40e6b8922e4cc019bb6dbd59b735c4917256004d
def r70 := Q7 W j4 8 0x84e84e44e44e44ecc227227084e44e44e44e84e44e44e44e44eac2272274274474274476db6db6db6fab568201cd24889dc062a09c8c38ba09e09e09e09f1904f04ecc827827827106413c13c13c13c13c43c13c13c13ab209e09e09e09e11e11ce268478278278476db6db6db6f56f68201cd24889dc0862180e1e6db6deadecdc039a4911338039f0f42784f0c84f09e43c2784f09e23b6db6db6dead04039a48b933006c6db6f566e01cd245c9580137838e0694e6ff1bed29e539bdc6f36273778dbe94e67b707305a53ca7c4f29f83900dc1e47ca791e537707e0fc1f83b6db6db6dead039ae249114300ebd385380a70a70a70a74274274270a70a70a74e053853a13a23a23b6db6db6db7e1ab40e6b892444ee02854e14e029c29c29c29e0c3758d9e8308c66053853853853853c43c43e5029e21db6db6db6dbd5a09b735c4922277016d
def b23 := Q7 W j4 8 0x9392744e89e13e309392724f4c24e49e9392744f89c93927a1e49c93a2724f81c87c2724f09e1392788f43e439276db6db6dbd5a08073491227601d082739b909ce66427c27827397a09f41d09d09f0c427827c3109f09f09c2139c7c84f84f04e71b413e83a13a13e83c13a13a13e13a13e13a13e13a13e13a83a83c13c23c13e83c13e83a13c23e07c13e83c13e83a83a13b6db6db6db7ab4100e6b8924450e0647cac460580e2e2304c431b6db6f56826e01cd7124889e002ce13a13913913913a1391391384272272272274e113913a13a23a23a13b6db6db6db7ddab40e6b892444ee02a304e461cad06413c13c13c13c13c13c13c1389078278278274e413c13c13c13c23c239c9d08f08f04f04edb6db6db6deae45039ae249113b80df72336db6f57226dcd71248899c019791a1909e13c27a0f09e13c4784edb6db6db7ab40e6b892344cc019bb6dbd59b735c491a256004d
def q45 := Q7 W j4 8 0x44f0c44e89d139d4d81d83a276db6db6dbd5967360492226600c3eae864273a9a07c2784f09e13c4788edb6db6db7ab2ce6c292224cc01b7b6dbd59573614911256004ddb6deacb39b0248892b0026c9c49c49e49c49ce96930e8e1279271279279273a1909d09e09f0c12712712793049c49e49d09f09f09c093893c87893893a13893e03887c13893893c93c23c87c879cfd04f04e24f08f21f20e24edb6db6db6dead04d4039a491143817049c49c49c49d09d09e0c4274271271271271271274271271271273a093893893ad061c61c61c61c43db6db6db6dbd5a0978073492227701b39392744f4c24e89d1392724ec9c93927a612744f89c9392724e49dc3a2724e89c9398730e89d1392748ec3cc39276db6db6dba0978073492227601d09392744e89e13e309392724f4c24e49e9392744f89c93927b0e49c93a2724e61cc3c2724f09e1392788f43cc39276db6db6dbd5948073492227601d0
def p56 := Q7 W j4 8 0x84e84e44e44e44e84e44e44e109c89c89c89d3844e44e84e88e88edb6db6db6df5eac039b0a49113b80a2c2783109d09c1dcd061d7c16418ac427427427427c07427607607ca213b6db6db6db7ab00e6c2c092444ee02ad04e16413c13c1904f04f04f04e773413c13880f8278278274e413c13c13c13c23c239dbd04f04f08f08edb6db6db6deacb4039b0a49113b80df76b36db6f565a01cd81248899c019613c32139dad09e43c2784f09e13c476db6db6dbd5807361491126600dadb6deac039b0248892b0026c273b1913a27c622784f8c44e89cebe44e89f07c2744f89d13e2744ec1d83c2788e75b22788f83e13a27c1ec1d13b6db6db6deacb39b0a49113b00e84c261d5cdb6dbd59695736149222670077
def m47 := Q7 W j4 8 0x4c161e4cdb6dbd5a096957349222670077f2e3c9a13c278642784f21e13c2784f11e23b6db6db6dead04b39a4889330078edb6f566e59cd244495801376db7ab412ae692224ac009be2d29e539e1c7834a794e6f71dfc77b1ddc76762733fa47983d29e53e2794f23c80e91f23e53c8f29da47e0f91f23db6db6db6f5601cd852488a18075e9c29c053853853853a13a13a13853853853a7029c29d09d11d09d11db6db6db6dbeed58073614922277014ea70a70a70a7014e14e14e84e84f06213a138538538538d429c29c29d2a11e11e11e11e11edb6db6db6deac039b630a49113b80c8d38a734e29c53927a612724f09c538a714e29cc792714e49c938a728e63cc388f24f09cc38a76db6db6db80736c614922276018f
def s38 := Q7 W j4 8 0x44f0c44e89d139eed81d83a276db6db6dbd5c87360492226600c3db6deae439b0248d12b0026fb341391904f04f04ecc827827827827827106413c13c13c13c13c43c13c13c13c13ab209e09e11e09e11e11cf5e8278278476db6db6db6f56825a01cd24889dc0807d59b6db7ab372d00e692444ce00cbead09e13c3213c2790f09e13c2788edb6db6db7ab4100e692224cc01b1b6dbd59b80734911256004d939273d1a139e7d09f1849e9392724f4c24e49e9392784f8c24e49ec3927a4e49e13927a4e61cc3c2724f61e13c473cd893c47a1e61c93b6db6db6dead04b39a49113b010cc309392724f0c24e49c9398724e7975076db6db6dbd59b9673492226600e3
def y45 := Q7 W j4 8 0x2139f6c89d13e3113c27c622744e7bf22744f83e13a27c4e89f13a2760ec1e13c473eb913c47c1f09d13e0f60e89db6db6db6f5721cd8524889d807426130fa66db6deae46139b0a491133803bfd3432139eed03e13c2784f09e23c476db6db6dbd5c87361491a26600dbdb6deae139b0a48d12b0026c9c49c49d9824e24e109d09d09c49c49c49c49d09c49c49c49d5824e24e84e88e88edb6db6db6df5ead04039a49113b80be44e44e20c3e38f7e2272278308c8319844e44e44e44e44f40e60e60eb42276db6db6db6f568201cd8124889dc0587e19b6db7ab9100e6c092444ce00cbb6dbd5807360491a256004d
def P46 := Q7 W j4 8 0x49c93a2744f09f1849c93927a612724f49c93a27c4e49c93e8724e49d1392750ea1e1392784f09c93c47a1ea1c93b6db6db6ddf504039a49113b00e849c93a2744f09f1849c93927a612724f49c93a27c4e49c93e8724e49d1392750ea1e1392784f09c93c47a1ea1c93b6db6db6dead03d39a49113b00e849c93a2744f09f1849c93927a612724f49c93a27c4e49c93d0f24e49d13927c0e43e1392784f09c93c47a1f21c93b6db6db6dead04039a48c13b00e844e7ef1139fad04f04f04f861f9c7df113d13913913d1844f44f44e089e09f0c2273e7889cf968273dbb0c3d3889e89c89c89e83c89e89c89e89e09c89c89e89c89e89cc1cc1e09e83c89e83e09e09c89e11e83e09e83c89e83cc1c89db6db6db6dbd5a08073614922287035384e84e44e44e44e84e44e44e109c89c89c89d3844e44e84e88e88edb6db6db6df86ac039b0a49113b80a2c18162b089c89c89c89c113c1844e44e089c89d9844e7b34187a3113913913983983e5089e81c89db6db6db6dbd59b807361492227701ab8270b209e09e0c8278278278273e3a09e09e09c407c13c13c13a7209e09e09e09e11e11cfc68278278478476db6db6db6f572201cd8524889dc072a13c32139f0d09e43c2784f09e13c476db6db6dbd5807361491a26600da
def W11 := Q7 W j4 8 0x6db6e01cdb181246895801361909e13c2740ba83d0784edb6db6db790e6d8c092444cc0173b6dbc8736c60491a256004da70a70a70a70a70a70a7827827014e14e14e5c0a78270a70c70a70c76db6db6db6e826601cdb124889dc053a0c427827427427427827427427081e84e81edb6db6db6dd04039b836249113b807fc0a81f01e81e81e81e81e103d03e03e03d5881e81e81edb6db6db6dd04039b624910613b809049e49c49d006930ffe127127227227127927227a27a273fda09f0c12712712793049e49e49c093913d13893893c87893893913893d03887893c93c23c87c879fdd04e24f04f04e24f08f21f20e24edb6db6db6deae0d04039a491143817049c49c49c49c89c89c89c89e0c1271271271271272271271271276a093893893ad0a1ca1ca1ca1c43db6db6db6dbd5bea08073492227701b3
def u49 := Q7 W j4 8 0x3082f645039b626910ab0027d38a741b902e14e29c5388f18e29c63b6db6db6de45039b6248d133006e6da0ccdd039b633a48d12b002c6105ea0736c491a05156004fc5039b6268d0a2801cd385385385385385385391391380a70a70a72e053913853863863b6db6db6db7814100e6d892444ee028506208c81b213c1884e84e02c8315884e84e84e84e84ea0ea0ea0f544276db6db6db6e8201cdb18124889dc055e07cdb6dbc880736c6049222670066
def m35 := Q7 W j4 8 0x109d09d09e9904f04e84e84e209d09e09d09d09d09d09d09d09d09d5884f04f08f04f08edb6db6db6dead04cc039a49113b80c549c93a2744f21f4849c93927a292724f43c93a27d0e49ec392744fa1c9398730e61c93a8750e49e83d0f30f61c93b6db6db6dead04039a21113b00e8429909654ea9d539e0ca9e539bec82b209c8134a754ea9e53aa7407947984ca3d47c8f91ea9d4794fd23d01651ea3db6db6db6e8201cdb12488a1807569c29c053853853853853853a1882305385385385385397029c29c29c23c29c31c31d09e0c70a70a70c76db6db6db6f228201cdb124889dc06f29c538a740f8538a714f21c538a718edb6db6db74100e6d892344cc01b34e29e5829c53ca714e8470a784e81b0a714f29c53ca714f09e13c8f14e31d07614f09e478a718f23c47c0f90f09db6db6db6f2281cdb124889d8073e311883736da10cde45039b633a4911338041c19836107ec8a0736c492205167006b
def X27 := Q7 W j4 8 0x10f643b821cc7bb05528db6dbd5c8a0736c491a26700a5db6de15039b6248d12b0026edb6f226dcdb1246895801376d0de6f5681cd9d246895801621adab40e692340a2ac0093ab40e69a3428a00692722783049c49c49c49c43db6db6db6dbecd5a0806c492227700c993893893d3049c49c413c13c13893893893893c13893893893893ab049e09e11e11db6db6db6dbd5c0a080734922277017c
def D26 := Q7 W j4 8 0x11361603e1918944a36db6f568201cdb1246899c026f6db73700e6d892344ac009b6224c84e84e84e88f213a13883109d0c445909d09d09cf7e4274274274aa13a13a13a13a13b5103d03d0fe42740f40f40f6db6db6db6f572281cdb124889dc07de300462310f66db6de4615039b624911338043c3213c2784f09e13c2784e87748784f21db6db6db6f226dcdb12488998039661310e66db4439bd5c8a073674922267008286f00c220dab9140e692440a2ce00d70d6d5c8a0734d221560049
def j12 := Q7 W j4 8 0x9392744e89e13e309392724f4c24e49e9392744f89c93927b0e49c93a2724e61cc3c2724f09e1392788f43cc39276db6db6dbd5a07f73492227601d09392744e89e13e309392724f4c24e49e9392744f89c93927a1e49c93a2724f81c87c2724f09e1392788f43e439276db6db6dbd5a08073491f27601d089d166227457909d1564274b114e44b889c89d0ce2b01139139e1c44e84e6ff113a18c44e7cb213a17c84ec61139a0c44e61714a613113913a139139139a1c44e6172c885b107a4a41e40b107913a07a07913907950c41ed21078fdc41e44edb6db6db6dead04039b6249114381b2d385385385385385385391391380a70a70a72e053913853863863b6db6db6db7e14100e6d892444ee028506228c88f418162b089c89c89c89c113c1844e44e089c89e9844e44e44e44e44e50e50f542272876db6db6db6e826e01cdb124889dc06ae9c29c29c29c29c29c29d09d09c05385385397029d09c29c31c29c31db6db6db6dbeea080736c4922277014eb10c45182c0b004308c3e390c430151311444f9b6db6f57228201cdb124889e003fa26cdb6dbc89b80736c49222670066
def h48 := Q7 W j4 8 0x1488db2511ae4a06db6dee6ae45039a48d13380496db6f730a81cd246895801376db7b99136e692344ac009b739b6db7ab9140e69234324ce00c913913c13c13c13e19920227465889e89c89c89e8c227227a27227827c87227a27227a27227227a87227227827227227a27227a27287287827227827827827a87227a27227847a0f2872276db6db6db6f568201e5cd2488a1c0b0e4e24e24e44e44e44e84e24e24e24e24e44e24e24e24eac1274274474476db6db6db6fb7568201cd24889dc05624ea4e24ea4ea4e8c3093893893a93913b13b13a2fc44e44e84f46093893a19d26012712752712722762712712750f12712722712712752744750f50f45d981c43d09c49d09d09c49d11d43d41c49db6db6db6dbecd5a08073492228702e29392744e89e13e309392724f4c24e49e9392744f89c93927b0e49c93a2724e61cc3c2724f09e1392788f43cc39276db6db6dbd59f8073492227601d0
def o17 := Q7 W j4 8 0x11f689e3227713b89c48f13c8fab40e698342aa01318d59b734c1a14500398f323bd0c84f09e43c2788f11db6db6db6f574e81cd2468998031b6db7ab9d40e692344ac009bb6dbd5d39b73491a256004d8e7238d0c84f09e43c2788f11db6db6db6f572281cd0c68998031b6db7ab8540e686344ac009bb6dbd5c89b73431a256004d
def Y12 := Q7 W j4 8 0x246c877242c7bb186c8ef238c917235c9130b9c54736db6db6deae44db9a48d1330083edb6f570a6dcd246895801376db7ab916ee692344ac009bb6dbd5c8a49b7349256004d90b4278642784e87342784f03e13c2784f11e13c4784f11db6db43120e6dbd5a07368491a2660130db4819bd59b7368491a25600589034478a44788f03e23c8788f21db88e1c47111e23a3fce438d5a073491a0416601048fb0d59b73491a04156004c
def S10 := Q7 W j4 8 0x6db6f73226dcd2488958013613a4dc92f427491923e84e87f20ed09e13a43d09e139f5c693487311a13a3dd09d1d684e5d342746f91a684f11c64684f11ca9e90f21db6db6db6f572281cd24689d808524cc8e7251b6db7ab918540e692344ce00fbb6dbd5c89b73491a256004d9891b23123643d90e63e98c3e495924e2e791b6520c7c54b36db6db6deae15039a48d1330090edb6f573e81cd246895801376db7ab8540e684344ac009b18db6dbd5c8a09b73491a2670061
def q60 := Q7 W j4 8 0x209d2b68274aba0c82782782782788782782782766413c13c23c2388478476db6db6db6f57332281cd24889dc058230984c0db6dbd5c9c8a07349222670076981b6db7ab999136e692444ce00c729e4a5a24887887907887907887907207a21e21c443c43c438c8d10f10f20f20e94714910f10f10ee48878879079076db6db6db6f572281cd2488689dc079f1f250ca46db6deae15039a4910d133803ddce49f898db6dbd5c89b7349221a267007ba44a189893f131181b6db7b9ab9140e692444ce0137b6dbdcc2a0734922256004d
def I92 := Q7 W j4 8 0x97b4478a44788f03e23c8790f21e35b88e223c47111f5681cd248c1059803aa300d59b73492304156004a8274b9a09d2de83209e09e09e09e21e09e09c413c13c23c23f1211e11d1ee8478476db6db6db6f574f2281cd24889dc05ea30984c4799b6db7ab9d9140e692444ce0103888ef36db6f574f226dcd248899c01be13a59c89d13a58c89d13e3113c27c622744f89d13a27d0e89f13a2750ea1e13c47475a13a27d0e89e23e0f50e89db6db6db6f572281cd0c889d8074261311ce6db6deae4615039a191133803bc4f0c44e89d13a38ca1d13e076db6db6dbd5c89b73432226600c3
def U81 := Q7 W j4 8 0xd6d5a0492204156003c9974478a44788e98f44788f11d7243c874c1a23c470e23890ef5681cd308810598041a62c389930d59b734c220415600629870d5a1734c22145004498b002335681cd2c8810558016a61c26dcd2c8810514011285cd2c884d000b2300d7d5a0734c22156004a
def F12 := Q7 W j4 8 0x18d59b734c0b1450039ce19d36e0cf19c33c7033c670cf19c3386785e19e3386705e0be1386785e19e13c2f84e19d35e88f11da3406788ed34e111d3360cf21d2fe88fab40e69244082ec040f9c338670ce19c33c270cf09da6cc1a68c132e4bdb566dcd248810598037e30264dab42e69244082ac00abc4d5838004c19ebead039a491020b3803d7ab40da9244082ac007d34681f21e83c87721c5074cfa43c87121e43ae507d5a04922040016600e18c1cd59b49220400156004c
def h27 := Q7 W j4 8 0x9db423c2908f08f08e9d7423c23c23a7203e11e11e11e11d3910f10f08f10f10e9d336e11db708ee11e11d3966e21dbd5a0736849220417701c0e07139e6d38e7ab36e6d09244082ce00efc0e0035681cd9d24881059c016e73d11e2911e23c0f88f21db88e1c47111e23a70ce438d5a073490b0416600ee9bf0d59b73490b04156004c9c742786384f09e13c27709dc276e13888f11e23c474e1b5681cda1308859803db6137ed59b73684c2215600529bf44f1913b89dc4e247d5a0734c0b1550084
def T80 := Q7 W j4 8 0x581c4f59b69d727ecdead039b433a49113380464f383613eed5a07368492205167006bc278dab40e6d09a442ac009f3de84f0c84f09d3d684f09e07c2784f09e23b6db686274cdb7ab40e6d092164cc0209b69cf37ab36e6d092164ac00b1b69e737ab40e6ce92164ac00b13c6d5a073490b051560049d5a0734d0b1450034
def C46 := Q7 W j4 8 0x260709890b151cdb6a1337ab9136e6d092444ce013308ea17284d08f0a423c23884784784780f8478478474e423c23c43c43a41d10f10edb8470e11db708e211e11d41e6e21dbd5c8a07349220417701cde0703800d5c2a0734922041670064e240c185059eae44db9a491020b38038c27505a13c3213c276e13884ee13888f11d1fe88f11f572281cd308859803a7011f6d5c89b734c221560052a714ea030a794e29e5829e538a794f09d3fe84f8c14f29c538a791e29e538a784e29e5388f11f09c53c8f14f11e47c2788e9f348714edb6da77c9bb36dead039b4249113b0112d38a714e29e1829c538a714f21c53c874f79b6db4ed936e6dbd59b736849222660103
def n76 := Q7 W j4 8 0x51d946644e89d11e44ea1f280c89d139efc89d1398ac96f2274b1913a8bc89d43a874ab929648f943a8ac89c5d644f81caa650e89db6db6db6f57226dcd24889d808166189ca3736db6fcb57226dcd248899c01f36db7ab9136e692424ac009b312366db6deae4614db9a491133803744e89d13c3113a2744e917227c0edb6db6db7ab916ee692444cc019d22660f44c0e91d23a4748edb6db6db7ab914f36e6924cc017104ea23287d04f06413c138827827827445a09e09e09d9901f04f04f04e9c82782782782766413c23c23a43d08f08f04f08f08e54f36db6da0c50d9b6f572281cda124889dc089ec16046070a966db50b9bd5c2a0736849222670096
def a39 := Q7 W j4 8 0x296c4602314664314662314a644994462311163ed8c5e4b3949e52588c6a176c937253c92f248520c9c55736db6db6db7ab918540e692444ee038b4ae6db6df96ae15039a49113380336db6f570a81cd24849580136278622744e89d13a4cca1d13e076db6db6dbd5c89b73492226600ce9892b36db6f573f2281cd248899c01ba6249cdb6dbd5c8c2a0734222267006e84e84f06113913822722722742722722722722766113913913a13a23a23913a23b6db6db6db7e1ab9140e692444ee02e709d09c213c1884e84e84e84e84e84e84e84e84e84e923243a13a43a43b5109f01db6db6db6dbd5c8a09b7349222770175
def l16 := Q7 W j4 8 0x53d92668642784f21e13c2784f11e23b6db6db6deae45039a48d133006e6db6f570a81cd24689580136514e64625036db6f73568201cd246899c02136db7b93700e692344ac009b18db6dbd5a08073491a192670061a67297ca47290ca3f62744b9096c4ea27281d89f139f7c69f68731b92eec4e96b6272efb13915c413257c95324eda1f438cad89f07956da1f43b6db6db6deae45039a4911430116d2da0c0a3b213a13c1884e84e84e84e84ecc319909d09d09d09d11d11d4c64274474474476db6db6db6fcb572281cd24889dc064695ca3743213c2790f09e13c2784f11e23c476db6db6dbd5c8a073492126600f2
def G68 := Q7 W j4 8 0x213aa6ca9742784ea8742753fa13c2744f909e84f09cfc684f09ce4e353a4398fd09cbce84f09cb4e84ea7729bd09e23c2713da13c2788e56348790edb6db6db7ab4100e692344ec047b26646231b6db7ab413700e692344ce00f150654991363e18e4631d951e2d194e654584ee2af9b6db6db6f566e01cd2468998041f6db7ab8936e692344ac009bb6dbd5b78073491a256004ddb6dead24dc039a492b0026d41a13c3213c2784f09e13c4788edb6db6db7ab40f6e692344cc019db6dbd59b7b73491a256004d
def q29 := Q7 W j4 8 0x51c1188c0946db6deae1504039a48d13380425599b6db7ab913700e692344ce00cd56684f09e1909e13c8784f09e13c476db6db6dbd5a08073431a26600d9db6deacdc039a18d12b0026d55a21e21e2488788790788788790720ba21e21e21e21c443c43c43c83c83aa9c32443c43c43c43e3221e21e21e41e41db6db6db6dbd5a0807349221a27701efaa3431b6db7ab3700e69244344ce00df31546260b1181b6db7b9ab4100e692444ce0119b6dbdc9b80734922256004d
def b93 := Q7 W j4 8 0x15b6827827827827827104f06413c13c13c13882782723209e09e09d9904f04f8c82782766407c13c13c13c13c13c13ab211e09e09e11e09e11e11cac66db6db418ad736dead04039b4249113b8133430abe6db5699bd59b8073684922267007bad3423c23c23c23b108f0a423c23c23c23884780f8478478478878478478876dc2386e11c38470e11c423c23b31b8876f568201cd2488105dc071b566e01cd24881059c011209c8c565a09e09e09e09c41904f04f04f04f04f10f04f04f04f04f08f08eab7423c13c13c23b6db6db6db7ab914100e686444ee033b5666db6deae44dc039a191133803349c93a2744f09f1849c93927a612724f49c93a27c4e49c93d8724f49c93a27c4e49cc398784e49e13c2724f11e8798724edb6db6db7ab4100e686444ec03cd04eabf2aed04f04f04f04e20c82782782782782788782782782755ba09e09e09e11e09e09e11db6db6db6dbd5c8a08073491a27701a1
def v52 := Q7 W j4 8 0x2becdb6dbf2d59b807349222670066db6deacdc039a49092b0026cc5499b6db7ab918936e692444ce00dd51e6db6deae45bc039a4911338033545836db6f57229e6e01cd2499c01a613a13a13b304c830213a13a13b304c42742783109d09d09d09d09d98643213a13a13a13a23a13a23a23a23b6db6db6db7ddab9140e692444ee039304eae3413c13c13883209e09e09e09e21e09e09e09e09e11e11d50e8478478278476db6db6db6f572281edcd24889dc05eea0cdb6dbd5c89b7b7349222670066
def X38 := Q7 W j4 8 0x15fe42742742742783109d09d09d09d09d5864b213a13a13a23a23ac6c84e88edb6db6db6df96ad04039a49113b80b557da13c278642784f21e13c2784f11db6db6db6f568201cd24849980366316262310c4300988a2afcdb6db7ab91854100e692444f0017b4736db6f57226e01cd248899c018e310c13089c89c113913b3089d61622722722783089c89c89c89c89d6850e50f12143907b6db6db6db7ab854100e692444ee031b3098a7b36db6f57230a81cd248899c01de310c2302c54d90c6db6dbd5c8a09b8073492227800a2aff118ae32bdc46218114656d8f8e230e5632395965798b56231576555952e5778a40fd8a42b39b6db6db6dbd5c89b8073492227701a4
def g82 := Q7 W j4 8 0x84e84e209d09d09e09d09d09d09d09d09e9904f04e84e84e84ecc42742742742742756413c23c13c23b6db6db6db7ab4100e6e292444ee036f09d09c89c89c213913913913a13913913a13913a13a23a13a23b6db6db6db7ddab4100e68e444ee02792724e89d13c27c612724e49e9849c93d2724e89f1392724f61c93d2724e89f1392730e61e1392784f11c93c47a1e61c93b6db6db6dead04039a39113b00f3413acbc84ec6318209d5ce827827595a09f21d09d09f0c427827c3109d09f09d09f09d09f09d09d09f21e09d09d09d09d09f09d09f09d21d21e09e11e11e09f21e11f21e09f21d09e11f03d21d09db6db6db6dbd5a0807b73492228702dfae3118b2711826128db6db7ab413700f6e692444f0014f04e462c9d04f04f04f8c82782782783209e09e09e09e21e09e09e09d5904f04f08f08f04f08edb6db6db6deae3504039a49113b80cf431b6db7ab8d3700e692444ce00c504eb1f2c5cb0f413ac1cb03413abad04eae7413b18d2082745390a682753209d5be8278273f3a09d8c8273978d5e887327a09d8c82756794c563a09cbde8278272d7a09d8c88720da09d8c847561955e54fa09e11c65e8270ffa09c39e8278472b5a21e21db6db6db6dbd5c8a0807349222870395
def e79 := Q7 W j4 8 0xb132bdc260588636db6deae2504dc039a49113c004ec274270af7418a53213c1884e84e84e84e84e84e84e84e90e90eb4427c076db6db6db6f5712826dcd24889dc05764e49d13a2784f8c44e49c93d3093927a4e49d13e2724e49ec392724f49d1392730e61e13c4784e89f4392788f43cc39276db6db6dbd5c4a073492227601e69389389389389391824f062bcca2f093893893893c1824e24e30e24e24f20edb6db6db6deadbd04039a49113b80b2e386380c78515de515a144316818e90f10e18e90e18f42063863863b6db6db6db7ab4f413700e6924ee02958e31c638c784f09e63c2728f09e13c27ca42784ea1f4909e13c8f84f09f43c2784f51c638c798e31c638c718f09c63b6db6db6dead3d04039a493b00ed42758f909d4c4275a1889ccc330213abac84e44ea6113acfc44e44e8ab113a139e2c44e44e733113b1844eb3b298b37113913995c84e44e44e5b3113a13b4888ed2143943a13a23a13880c88e44e88e56f143913b6db6db6db7ddab4100e6924450e061d5fe020c1302c32988c6db6dbeed5a09b8073492227800ad
def m23 := Q7 W j4 8 0x89c89c413913913913913c13913913913d3089c89c89d9904f04e44e44e44e44e44eac8478278476db6db6db6f568201cdc924889dc06aa4e24e109d09d09c49c49c49c49d09c49c49d09d09d11d11db6db6db6dbf0d5a080734822277012e9392744e89e13e309392724f4c24e49e9392744f89c93927b0e49e9392744f89c9398730f09c93c2784e49e23d0f30e49db6db6db6f568201cd20889d8079b0788720f8878873078873078878878873073078878878878875b7a21e21e21cc1cc1db6db6db6dbd5a08073492220277018293c2724e49e1392724f11e23b6db6db6dead043b9a4911330060c9d6ce5b182d0cb2f2c1ca432c0ca3f093ad7cb5b318b57093a9824e24e8af0938939fac24ea60939f2c24e7371c0c24e24e65b093893893ad4c24ea616dc24e30e30e30e24e3330c3ad3cb22d2c24e2ef082c1d3093c8395cc30e24edb6db6db6dead04dc039a49114381a857fa0c12712712783049c49c49c61c61c61c43db6db6db6dbf0d59b80734922277010789c89c49c49c49c89c49c89c61c91db6db6db6dbf0a09b8073492227700e4
def R22 := Q7 W j4 8 0x14e29c538a75cd913a2714e89d13e2714e29c538a714e29c53ca744f89d138c718e29c63c8f84e29e47e0744e89f138c76db6db6dbd5c8a049300e27601e189c53a2718e31c53a276db6db6dbd5c89b49300e26600ac93893893913c1824e24e049c49c49c49c49c43c49db6db6db6dbe8d5a08049300e277011493913893893822712712712712722722722710f10f6db6db6db6f56820124c0b8389dc045a4e49d13a2784f8c24e49c93d3093927a4e49d13e2724e49e8792724e89c93e0721f09c93c2784f41c93b6db6db6dead04039a48713b00d7e1c83c61c61c4838c38c38c38c3ab061c83c61e41e41d3830edb6db6db6dead0402498070613b809a5c196d65a3966659194d6467918e45b90ae4038fe63c78e9e39d8e1635b8ce63318bf62e38b762cf88c620f870619b841e0eb8b262bf8af608981ce6db6db6dbd5a080734922296023b93ad9cb63042758f909d8c427427427523849c49d4c1275bf849c49d1661271273f7849d09ce0e12763049d6f65316ee12712732f849cbe612742712742763111d6e61871874271274274271274472bb861c49db6db6db6dbf0d5a0807349222870308
def N78 := Q7 W j4 8 0xa70a70a70a70a70a70a70a70a72272272272270a70a7014e14e14e9c0a722708f08f08f08f2276db6db6db6f568201b124c0389dc068a9cd38a714e29c538a724e29c5392744e89c538a714e29c539a714e49d9392724e29c53927a0e61d83a2724ec9cc3b6db6db6dd0403624980713b00e9d38a714e29c53ca714e49c938a724e89c538a714e29c538a794e29c93d2724e31c638a784f09c53d0724e49e938c76db6db6dbd5806149300e27601d3a714e29c538a794e29c9392724e49d1392714e29c538a714f29c53927a4e49c638c784e49e13c27a0e49c93d2718edb6db6db7ab40b892601c4ec03a706113913913a13913913d5089c89d09d09c89c89c89c107907b6db6db6db7ab4100e6925c1c4ee02718718718718718790f18720fa0718718718718790710f187187187187907a0fa07187c0f187211861e43c61e43c61e43c61e43e81e83c61e43e41e43e43c0c3c878c3e078c38e830f21e30f21e30f21e30f21f40f41e30f21f20f21f21e0370c3c87b6db6db6db7ab41009260441c50e06f929d74694f29e53ae7d29d72ea1f49e53ca7a4f29d72694f29e53ca7a4eb8f527c1eb8b48f91f29e47d0f91f49c0f691edb6db6db7ab410092601c50c03c14e14e029c29d7360a70a756053893853853853893853863863a7029c49db6db6db6dbd5a09b8049300e2770159
def p94 := Q7 W j4 8 0x8275eda0c8278279078278274e413c13c13c13c13c1388278278878875eba21e21e09e09db6db6db6dbd5c8a0734926222770190bd336db6f57226dcd24988899c019af4d0c84f41e13c2784f09e43c276db6db6dbd5a07349261a26600cedb6deacdb9a4930d12b0026c9c49c89c89c89d09c49c49c49c49c89c49c49c49d5824e84e88e88edb6db6db6defead04039a49113b80a6413918bc7413c13c13e3209e09e09e0c827827827827887827827827104f04f04f08f08f04f08edb6db6db6dead7504039a49113b80d2431b6db7ab5d3700e692444ce00c513913a13a13c13e1844e44f44e44ebbf518bbb113d13913d13d13aedc44f44e84f84f84ebb3113913d07913913a13913913d13913aebc44f44e44f44e44f44e84f84e44f44f44e301c83e09c89e09e09e81c89c89e89e21e83db6db6db6dbd5a0807349300e2870339
def K71 := Q7 W j4 8 0x89e1889d13a275fdb03b0744edb6db6db7ab90e6924e444cc0187b6dbd5c87349271a256004d9392744e89e13e309392724f4c24e49e9392744f89c93927b0e49c93a2724f49cc398784e49ec3c2788e49e23d0f30e49db6db6db6f568225cd24889d8079a4e24e24f24e24ebef093c93893c93a13a13c13e1824e24e24f26093893c93893c93893c93c93b7049d09f09f09c093893c87893893893c93893c93c938427127c0710f82712712792784790f82782712784790f9071276db6db6db6f56822e01cd2488a1c0c924e24e84f06213a13893893893893a138938939d049c49c49c0c38c3887b6db6db6db7ab411500e692444ee02b304ebe7213af8c84f04ebdf413a13a13e1884f04f86213e13a13e13a13a13e83c13a13a13a13e13a13af3c84f84f04ebcb413e83a13e13a13e13a83a83c13c43c13c13e83a13c43e07a83a13c13e83c13e83b6db6db6db7ab4100e6924c4450e05f97b623178e2304c451b6db6f56826e01cd2498889e0029e13913913a13913913a7089c89d09c89d21d21d09db6db6db6dbeed5a0734926222770112
def R43 := Q7 W j4 8 0x109d83644e89f1889e13e3113a27c1f09d13e2744e89d7fe44f89d13b0760f09e43b05c89e43e0f60e89e13a27c1edb6db6db7ab90e69250444ec03a13098c1336db6f572309cd24a08899c01df04d0c84f03e13c275fda13c2790f21db6db6db6f5721cd24a06899803736db7ab84e69250344ac009b2712712722722742712712712712722712712712756093a13a23a23b6db6db6db7c1ab4100e692444ee029913c18c072ffc44e44f061139190633089c89c89c89e81cc1cc1d6844edb6db6db6dead04039a4939113b80a96019b6db7ab9100e6924e444ce00cdb6dbd5807349271a256004d
def G84 := Q7 W j4 8 0x127127127827827827127127127127827127127127127024f04f08f08edb6db6db6dead8504039a49113b80a941844e44e44e84e44e84e41e41edb6db6db6dead0403997121113b806c49e49c49d866127127227227127927227a27827c3049c49c49e4c1279271279279275e093893c93c938127227a2712712790f127927127927927024e24e44e24f40e21e24f24f08f21f04e24f04f04e24f08f21f20e24edb6db6db6dead8d04039a491143819249c49c49c89c89e0c1271271271272271271276a093893893828728710f6db6db6db6f56be8201cd24889dc056627615889e09e09e09f0c613983e227227227a3089e89c89e89c89e09f0c227227a0f227227a27827227227607889d8168276330c5fb889e89c89e89c89e89cc1cc1e09c89e83e09e09c89e21e83cc1c89e09e83c89e83db6db6db6dbd5a08073492822287032684e44e44e84e44e44e9c2272274272274874876db6db6db6fc35601cd24a0889dc041a09e09e09e0c82782782780f8278274e413c13b01d04f04f04e209e21e21d8468278278878876db6db6db6f572201cd24a0889dc067213c3213c4784ec0342784f09e13c476db6db6dbd5807349281a26600da
def l77 := Q7 W j4 8 0x6db62d9ead039a4960d12b002c435b5681cd24681c55801264e44f06093893893887b6db6db6db7d9ab4100925c444ee017b06213c13a13a13d5109d09e09e09d09d09d09c207a07a07b6db6db6db74100e6d8925c444ee02592712712783049c49e6824e24e84e84e24e24e24e043c43c43db6db6db6dbd5807361492e22277013593893893c1824e24f34127127427427127127127021e21e21edb6db6db6dead039ae24971113b809ac4e44e84e84f061139138227227427227427227227427427227227227041e41e41e41e41e41edb6db6db6dead04039a2171113b80ce63cd113a2744eb1d13c2798e89d27a2784f13d13a2744f09e13a27a2a2718e89c638c744e31d638c798e89c63a876db6db6dba08073442e2227601cf
def m19 := Q7 W j4 8 0x40c213909c84e66109c84e42733084e82741399842721392a4272138213909c84e827213909c97e213909d04e827213909c84ea6109c81e40f5c9884e40f207903db6db6db6db6f568201cd24c0b888a200a162722742742763b98de22722762b889d8a6227227627889d09d896227227623895621889c89d09c89c89d87e227605909d8c42763089cd0e227531876041e41e41e44e81e81e44e41ebaf107913907b4841e01336db6db6db7ab4100e6925c4450e06130a09886118c072188606399b6db6f57228201cd24b8889e002fe518064606db6dead04039a4970d133803dc2742742783109d09d09f2884e84e8631ac84e84e84ebff213a13a138631909d03d03d03db6db6db6dbd5c8a073492e22277018f9818be6db6c673d5c8a073492c22267007cc5b00c220dab9140e692440e2ce00d71462f97f60db6dbd5c8a073492e1a2670081
def M66 := Q7 W j4 8 0x44e227113909e06089c44ea6089c44ec9b089c44e2271b044e227113b25c227213909d926113889c089c44ea6089c44ec8f089c44e227113889c84e2271138113883c44e20f107ae5c227107b6db6db6db6df46ad04039a49811144016e41844e44e44e6c227227227427227227044e44e44eac22722722722720f6db6db6db6f568201c124c0889dc05664e24e24e44f0609389381271271271271271272476db6db6db6fa356018524c0889dc04524e24e24e44f0609389381271271271271271272476db6db6db6fa356817124c0889dc04520c227227227427227227044e44e44e44e44e84e44e44e44e083c89c83db6db6db6dbd5a08073492f22277015689c89d09d09e03f05227227a0f227a1489c89e83c89d09f03c89e83c89d09f03c89c89e83c89d88ea15886227a0f227a0f227a0f427c0f227a0f227a0fa0f180e41f40e44f80f80e44f40f41f40f41e44e44f41f40f41edb6db6db6dead04039a218111438192c9d49c49d49c49c49c49d49c89d89c89c89d09e8c1271275271275275275e093893879260127127527127227627127527127527527641849c49d43c49c49c89c49c49d49d11d43d81c43d09c49d09d09c49d11d43d41c49db6db6db6dbe1d5a080734922287032b9392744e89e13e309392724f4c24e49e9392744f89c93927b0e49c93a2724e61cc3c2724f09e1392788f43cc39276db6db6dbd5a08073462227601d0
def I29 := Q7 W j4 8 0x1271271279271271b24cb6093c93893c93c93b9509d09e09f0c42712712790f127127427127127927127627849e49c49e49c49e49d09f09c49e49e49c483887c13c13893c93c43c87c87aedd04e84f20e24e24f24f10f21edb6db6db6deac039b0a49811143819569cd3aa754f29f58a9d92ea1f29e93e2754e69cd39a734ea9f53aa7a4ecb752758eb1e53d8758ea9ec3c8fa4f61db6db6db6f56018524c088a1807369c538a714f2c14e29e53a2744f09f1889c538a791e29c53a2714f21d83c2784e29e23c8f84e89e438a76db6db6dbd5807361492227601aea70a70a78a70a71b22cb6053c53853c53c53bb029c29c29e29c29c49c49c49c29c29c49c29c29c29c29c29c29e29c49e49c49c31c31e09c29c29e29c31e23e23d95e0a78279071271270c76db6db6db6f56826a0124c088a1c0b1a9c538a714e29e538a724e49c938a714e49c538a714e29c538a724f49c938c718f09c538a784f11c9392718edb6db6db7ab41009260244ec037b271271279271271b24cb6093c93893c93c93b9509d09e09f0c12712712790f127127427127127927127625849e49c49e49c49e49d09f09c49e49e49c603887c13893893c93c43c87c87aecd04f04f20e24e24f24f10f21edb6db6db6dead039ae249811143819569cd3aa754f29f5869d926c8f49e93e27a4e69cd39a734ea9f53aa7a4eca352758eb1d63cc758eb1d63cc7a4f61db6db6db6f56817124c088a1807369c538a714f2c14e29e53a2744f09f1829c538a7e0e29c53a2714ec1d83c2714e29e23c8f84f09e438a76db6db6dbd5a0735c492227601ae
def z87 := Q7 W j4 8 0x53953853953853a53853a53853c5814e14e54e14e54e14e94e14e94e44e5611398a44e14e14e44e44ec9b113aa814e54e54e029ca9c29c29c29c29c29ca9ca9d7814e54e44ecdb113943947943947943853853a43943947943947a43913913943b6db6db6db7ab4100d892604450e06e513913a13a13c1844e44e089d09c89c89d09d09c89c89c89caa44e44e44eb420f20f20f20f20f6db6db6db6f568201cdb124889dc067e4f26093893a93893a93a93bb049d49c49e49e49dd824e84e24e24e24e24e24e24e84e84ea1e24ea4e24ea4e24ea4e24f24e24ea4e84ec53093a93a93812742712712712752718750f50f5dda41d03d41d09c49d49c61d43db6db6db6dba080736c493022287032ed3db0d39a754e69cd3b2734e69d93b33cc3cd39a734e69cd3ba754ec9d99664ee1d539a7b0f61d47d8731ec9dc3b6db6db6dd0403624981114300e6c1884e84e84f04e84e84e109d09cd884e84e84e84e84e81edb6db6db6dd040383624981113b809653cb0538a714ea9c538a794e29d138a714e29c538a714e89d13a8f14e89c538a714e31d47c8741ea1d13b6db6db6dd04039b6249113b00d853c538538d9165b029c29c29c29c29e29c29e29e29dd814f14e14e24e24e24e24e14e24e14e14e14e14f14e14e14e24f24e24e18e18e14f14e18f11f11ecc3413893853c13c83893893863b6db6db6db7ab83410092604450e058d4e29c538a714f29c5392724e49c538a724e29c538a714e29c53927a4e49c638c784e29c53c2788e49c938c76db6db6dbd5a08049301827601bd
def i40 := Q7 W j4 8 0x19f684f0c84f09e07c2762fa13c2784f09e43c2790f09db6db6d0c67b9bd5a073492d1a2660125db6cf33d59b73492d1a2560058cf34478a388f03e23c8788f21db88e1c47111e23a3fcf5681cd24681859803ba3edab36e692340c2ac00932752712752752776093893893a93913b13b13bb089c89d09e8c12712712750f12712722712712712762b849c49c49c89c49d49c49d49c49d49d21d43d43d9d660710f4271274274275071271274876db6db6db6fb356820124c088a1c0b8e9c538a714e29e538a724e49c938a714e49c538a714e29c538a724f49c938c718f09c538a784f11c9392718edb6db6db7ab410092603e4ec037b09c84e827413c0c213909c6c213909c84e56109d04e8272b084e427413a09c84e42721394a427213909d45213909cac213909d8a6213909c84e827213909d4c213909d9c6213909c103c81e427207903d77e207903c84e40f6db6db6db6dbd5a080736c493022288034183089c89c89d09c89c89ea844e44e84e84e44e44e44e083c83c83db6db6db6dbd5a08073492e222770144
def N49 := Q7 W j4 8 0x109d09d09d5884e92419a442742742736213a13a13a13a13a13b45c84e84e84ebff213a138681b01d09d09f01f01d736427c076db6db6db6f57226dcd24c0889dc080e09da2e82783209e09e09e09e03e09e09d3904f04ec6b413c13c13b3209e09e09c443c43b3fd10f10f04f10edb6db6da0c6899bd5c8a073492d2227701dee13033ecdb6da1e7ab9136e6925a444ce010708ed0f423c28e11dc23c07c23c23a7211e21e21d9ee8878876dc238708edb847108f08ea0f36f572281cd2488185dc05df8cf3061416d5c89b73492206167006ed07340d04e164192c82782782752c13c13c13ab203e09e09e09e09d8c682782782767fa09e09e09d82e827827110f04f10f10f948278876db6db6db6f572281cd24c0689dc089ac160b18be6098071b6db7ab8540e69260344ce0133629058cfb2fec038db6dbd5c89b7349301a2670099
def b20 := Q7 W j4 8 0x113889c40c6999a3e8184318c113889c44e2271b044e2271138d8227113a982271138d82270590322c113889c44e227113889c44e227113a98227113b02c2275f3844e2270227903c81f44113889e40f2075d1844f2076db6db6db6dbd5a09b8073493022288032d827413909c84e104e427213a58427213958427213909cac213a09d04e56109c84e4271b084e427213a98427213909c84ea6109c84ec6109c84e427413909c84e4275f1884e4270827443a09c84e887443d28427443b6db6db6db6df76ad04039a498111440192c09c8634cd027813c09e04e204e0b206459027813a59027813a4b027813c09d2c813c09d2c813c09d2c807c09e04f02753204f027813c09d8ee813c09d4c813c09d8c813c09e04ec27409e04ec6409e04ebdf409e04e204f087843b4bd087813c09e04f087843e29027843b6db6db6db6deae4504039a4981114401ea589205816058c07118bdb069581c6db6dbd5c89b807349302227800d3d2b413c13c13859064b209e09e09d5904f04f04eacc07827827827639a09e09e09d8468278278275eba09e09c413c13c43c43e5209e21db6db6db6dbd5a0807349301a2770224b0582c60197a601c6db6deacdc039a4980d133804cc13b48c84e84ed1f213e13a13959866b109f09e09d25c334a84f84e84f84f84eec427427c0f827427c27427c27427427c27427637909f09e09da36427c27427c27c2760f909f09f09c207a07c13c43b42d04e84f81e84f84f10f81f81eb9f603a13a13e13c43e07b6db6db6db7ab9140e692604450e0755181604a46058161184631acc1b068381c6db6dbd5c8c2a07349302227800e9
def E75 := Q7 W j4 8 0x354c461181605802c231b6db6f56826e017d24c0889e002c2139139139b089c89c11391391382272272272272272472276db6db6db6fbb56817d24c0889dc04c209daa682784782782782766413c13c138847827827104f04f04f04ecc8278278278478476a7a11e09e11db6db6db6dbd5c8a05f49302227701c298d4b36db6f57226d7d24c08899c01bb52d11e13c4784f09e13c2784f09e13b6db6db6dead02fa4980d133006dedb6f566d7d24c068958013750cd3f34ed84ed37349d44f44ecef339ccdf335ccd3513b31d44eb632fccbb513b2cd84ed632acca7327d41ec8b513d13e13d13d13b21cc7f31ed44ec37513b0bd44ebf3613afad44e4c7130c303c84ea0fa0fc0fc0fa276d283d7865d5974ea0fa0fa27023a83c04e6db6db6db6f568201cd24c088a5c0ee2271138413a09d04e227113a582271138d8227113889c6c113889c44e36089d04e8272b044e227113a98227113889c44ea6089c44ec6089c44e227113889d856113a09c44e2270827443889d10e887a5044e8876db6db6db6dbf0d5a080734930222880316
def L79 := Q7 W j4 8 0x4609801c2302c0d7b36db6df46ae4502498131113c00544c02c6db6df46ad02498130d1338036538d38538d3853853853953853953853853953853a53853893b1824ea60938938938538539138538d38538d38538538d3853853853853893af3c24e84e58e18e58e18e18e84e14e14e18e18e44e44e18edb6db6db6defead040249811143817853c5385395814e14ed6f053c53853853c53c53eb029e29c29e29c29e29dace8470a78a782753209e31c29c29e09e31c29c29c29e29c29e29c29c29e29c29e29c29e09d7968270c70c70a78a70c78c78270a78c70a78278c70c70c78270c76db6db6db6f56ba820124c088a1c0d769c29c29c29e5814e14ed6b063853853af1c18e18e14e18edb6db6db6dead74dc024981113b8095c31b6db7ab6f5d009260444ce00c56058160590600b1b6db6fa356ba820124c0889e0027e09dabe4276ad909e09daae827427c27427c47427c27827c47427c27427c27c2776213a13e23c13a13a13a13e13e138427427427827427c27427427c27c27003909f09d09f09d09f09d11d11e09e11e09e09f11d09f09d11f11d11d09d09e21db6db6db6dbd5a0805f493022287036a
def I44 := Q7 W j4 8 0x24ea4e24e24e24e24e44e8e113913a13893893993893893893893893913af8c44e24e24e64e24ea4e24e44ed5b1138938c39c38c38c3a138938c39139138c3a139c38c3b6db6db6db7ddab4092604c4450e0513279271271271276cb9afe88712782747209e61c49c49c49c49e49c49c49c49e49e09d7be827127927127927127927127927927104ed57413cc38c38c38938c3cc3cc3b63d04e24f30e30e30f04e30f04f30f04f30edb6db6db6deae45024981311143818b49db261275ed849c49c49c49c49c354c30e30e30ed8b0c38938c38c3b6db6db6db7ab913692604c444ee029db0e6db6deae45ba4981311133803349c93b62cd7b48784f61c9392724e49c93d2784ebd742724e49e93927a4e49e13b53d09cc398784e49e4398784e61e13d8784edb6db6db7ab4092604c344ec03edb0e24ebd312724ed4b18730e61db6db6db6f566d24c09868998032f6db7ab6e92604c344ac009b09c26109c84e42733084ed7f109c84e084e427213909c84e084e427213909d8c213909cac213909dace243909c84e427243921c90e4876db6db6db6dbe8d5a080493026222880231
def a62 := Q7 W j4 8 0x538a714e29c53ca714e49c9392714e29c938a714e29c53ca714e29e53927a4e49c638c784e29c53c2788e49c938c76db6db6dbd5a08049301b27601d3a70a70a70a72b029e29c29cac0a78a70a78a78a776053c53853c53c53bb109d09c29d09d09f09c29c29e29d09f09c29c29c29c29e29e29c053853c53a13e13a13863863853863c47c13853c47853c53863c47c43a13a13863b6db6db6db7ab91411692604450e066727093849c24e96049c24e56049c24e127093849c84f03024e1270127093849db5e093849c84e4270127093849c21e127087b6db6db6db6df46ad045c0249811144010544e44e84e84f04f86113913b6bc44e44e44e84f84e44e44e56113d13913d13913d13a13e13913d13913913913913913a13e13913d13d138227227a27a276e113d13923923c13913c13c13923913923d23913d13913d03b6db6db6db7ab4100927c604450e06452783049c49c89c49c49db6db6db6dbe8d5a0803e302227700bd9276d3949db3e5279276cda49db06c87987927927c27d87527527927927527d27d27184ebeb613a93b5dca4fa4f24ed73493ec3e13b58d84fb0eb0eb0eb0f30f24eb0fb0eb0f30f84fa0eb0fb0eb0fb0edb6db6db6dead0402498131114b8178c9c24e024e127093b65c1270939981276d1824e187093849c24e1270be7049c24e127093b5bc127093849cac093849c6c6af830e1270c3861cb4093861c30e1876db6db6db6dbd5a09b8049302622288027fe364c08c131ad66db6dbd5b7a08049302622278009c
def v42 := Q7 W j4 8 0x36db7ab84cc9260344ac009b13913808f08f08f6eb889c89d9844e11e11e6c2272272272272272272271e11391391392392397089db6db6db6dbd5a0806449302227701b58f11e89d13a2744e89d13a2711e91d13b6db6db6deae4322498111330070c53b73c94f94e94edcb453b70d14eb6253a53c53b6ed14edb7487c93c53c53b2cd24edb3453c93a53a53c53c53a53e53e5389275f9a49f21d23f21e23d29f29f21f23e29f21f21e23e49f21db6db6db6dbd5a08b8049302229702cba70538053829c14e0a7053829cac053829c6c053829e2c053829cac053849c14e0a7093829c14e0a70538093829c18e0c765014e0a7063b6db6db6db6dead04dc5c0249811144011ad38538538d38538d3853a53853853c5814e14e94e14e94e24e24e6a093853893b71c24ea60538938538d38538538538538d38538d3853853893afbc24e18e18e18e14e18e38e18e38e14e18e18e24e24e18edb6db6db6dead04540249811143817e49c49c49cd824e24f06093a1389389381271271271271271476db6db6db6f5682620124c0889dc04d69e29c29c6c0a70a70a70a70a78a70a71271270a78a71279271270a70a71270a70a70a70a78a70a70a78a71279271270c70c70a78a70c788f88f6dfa09c29c29e09e21c49c49c31db6db6db6dbd5cda08049302228702aa
def Z26 := Q7 W j4 8 0x938938939b049c89e0c127127024e24e24e24e24e24e28e24edb6db6db6df46ad044a4981113b809ac4edf7113c13c13c13e18df337ac44e44ec6113b76c44f44e44f44f44eec8274b089e89c89c89e83c89c89e89e89c413913913913913d13913913c13913d13d13801c44f44e44f44e44f44e48e48f04e44f41f04f04f04f41e44f41e48e44e44f10edb6db6db6dead0403324981114381be427227227661139138227227044e44e44e44e44e48edb6db6db6df86ac03324981113b808c413c13c1384b04f04ecc827827827101f04f04e209e09e09e09e09e09e09e09e21e21dbde8278278876db6db6db6f5722019924c0889dc06d61389613d0784f09e13c2784f09e13c276db6db6dbd5806649301a26600e284ede722744edd742744f89d13a27c1f09d13e2744e89d13c2744f89d13e2744f89d13e2748e91e13c876f1a13a27c1e91d13a2790edb6db6db7ab90cc9260444ec04173058ddf36db6f5723099924c08899c01df77c2584f09e07c2784f09e13c2784f09e43c276db6db6dbd5c86649301a26600fa
def s42 := Q7 W j4 8 0x49c93a2744e49d1392724e49c93a275ff913a2770589398730e49cc3b86ca1d13a2730e61dc392764edb6db6db7ab9092604e444ec034d2724e49d7f67038c3d0730e49db6db6db6f572124c09c68998031e27831c26705889c89c89c89c2c22722722722722756113913913913923913b6db6db6db7ab4100ca9260444ee02cbc1e6db6deae44032a4981113380336db6f56019524c06895801362744e89d13a2744e89d13b81c89db6db6db6f57219524c08899803436db7ab90ca9260344ac009ba734ea9d53ca7d61a76ffaa3d2734f29e939a734e69cd3aa754f49d7eea4e71ce39c734f71e53cc798f31e93d876db6db6dbd5a08949302228601cd
def A70 := Q7 W j4 8 0x382609801c0b038ecdb6db7d1ab9100926050444f0014b300b1b6db7d1ab00926050344ce00d9138c844e44e089c89c89c89c89c89c89c89cd844e44e44e50ee33113b6db6db6db7d1ab90926050444ee02a1900b1b6db7d1ab90926050344ce00d94e34e14e34e14e14e34e14e54e14e54e14e14e14e94e14e24ec6093a9824e24e24e14e14e24e14e34e14e34e14e14e34e14e14e14e14e24ec0f093a138e38638e3863863a13853853a13863893893863b6db6db6db7c1ab410092604450e05e127327127127127127931c4e70f849c89c89c89c49c49c89c49c49c49c49c49c49c89d8162271272b24c76093993913b85c24e64e30e30e30e24e64e24e30e50e44e44e30e30e70e70ebc1273276db6db6db6f56820124c09c88a1c0b5e4e24e24e24e21e24e24ec070938938938709861c61dc461271871871276db6db6db6f57220124c09c889dc05624e49c93b00c49dc1e30e49e839876db6db6dbd5804930271a26600d2
def A80 := Q7 W j4 8 0x49c93d2771da23927a4f09c9392724e49e93c27611a1392724ee23127a4e49e13b7bc49cc398724f49e13c4788f09e87c4784e49db6db6db6f560124c0a0689d8080693b95ce3760fa4f89d93b27a4f49f13b07d89d93b2770fb13b7acc9dc3b87a4f43dc9ea1f43f13f0770ec9f87b6db6db6deae42498141114300e3c9c49c394c46093893b06c24e24e24e24e24e6c6f3861c61dc961871871276db6db6db6f57230924c0a0889dc0586c7239b6db7ab9f90926050444ce00db2724ee4b38cd03c93d2784e49c9392724f49e13b05d09c9392770da13b78c49cc398781e61e13d0f30f09c93d0f6db6db6dbd5c84930281a27601cde4712760989392724e49dbbe30e61c879276db6db6dbd5c24930281a26600ecdb6deae7a498140d12b0026c4e22711399822711384c818e3f38dc2271138113889c44e2271138113889c44e22763044e2271b044e227119031bfe113889c44e227143889c50e2276db6db6db6dbe8d5a08049302822288025f
def P27 := Q7 W j4 8 0xa71a70a70a71a70a71a70a70a70a72a70a72a70a78b029c49c49d9412773d849d4c1270a70a71270a71a70a70a71a70a71a70a70a70a70a7127619849c31c31c31cb1c31cb1c31c29c29c31c31c49c49c31db6db6db6dbd5afa08049302228702fc938938939b049c49c49c89e0c127127024e24e24e24e24e48edb6db6db6deadfd04024981113b809ac9c24e96049c24e36049c24e127093849c44e127113c0c093849c049c24e127737824e127093849c049c24e127087849c21edb6db6db6db7d1ab634100926044510041513913a13a13c13e1844e44ee6f113913d13913a139139138d844f44e44f44e44f44e84f84e44f44e44e44e44e44f44e44e84e44f44f44e089c89e89e89d7844f44e48e48f04e44f04f04e48e44e48f48e44f44e44f40edb6db6db6dead04024a09811143819149e0c1271271271271276db6db6db6fa356820104c0889dc02f7277338c9e49e49e49f4c7319cb6327721a83e89cc9ec9e49e89cc9cc9cc9ec9ec9c493c93d13b0bd44e64ee2f193b8ad24ed6698e03193d93d13b7ec64f64e70e70e70e64f61f24f21f21f21f44f60e70f61e64f61edb6db6db6dead0402498141114b818dc9d49c49c49c49c49c89d1c227227127227127327127127127127127227615889c49c49cc9c49d49c49c89dbee1271271873871871871274272872272271874271276db6db6db6fc3560124c0a088a1c09f64f24e24e24f24e24f24ee3f407893c13a3824f24f04f21e24e24e24f24e24e24f24e24f24f04ec27413893893b89c24f24e24f24f24e209dbe612718718712718790f90f72f849e49e09e43e41c61e09c61e09c49e43db6db6db6dbd5c880493028222870322
def k83 := Q7 W j4 8 0x5816118160581601310c74d9b6db6f57228201c124c0889e00306c160b0231b6db7ab4100e09260344ce00fb09d09d09d09d5884e92213a13a139b109d09c213a13a13a13a13a13b3109d09d09dd2642742740f6db6db6db6f572281c124c0889dc06aec520b0231b6db7ab9140e09260344ce00fb06093893893893893893b6db6db6db7c3ab4100e092444ee018187a07187287187187187187187187187287187907907560c3b6db6db6db7ab41009260441a4ee026903084e427213909c109c84ec3b109c84e827413909c84ea6109c84f22909d04e82733084e40f207903c81e52909db6db6db6db6f56820124c0b89088a2007af4f34e34ee7f0d38d3c53c53c53b70d14ed6453e5834ee77487c53b31d24ee734938d3c53c938d38d38d3cd3cd388a78a792761ba49c63c63c69e69e61e63e61c69e29e23e23e23e49e61db6db6db6dbd5b1a08049302229702c2
def z28 := Q7 W j4 8 0x427427a2a13a13a13a13a13842742710f10f42742742775b909d09c43d09c43c43db6db6db6dbd5c8b949302e22277017789c43c43dd6e227227227661138878879b089c89c89c89ca1ca1cb844edb6db6db6dead0402498149113b80aac4e43d13a2721ea1d13b6db6db6deae424981491133005649c24e12753024e127093849d04e8274138093849c049c24e827093849c24e1274b024e1272b024e1274b024e827413849c21e10f087843db6db6db6db6f5682460124c0b888a2008e69c29c29c29c29c29c29c29c29e2c0a712762b849c49c49c49c29c29c49c29c29c29c29c49dd1e1271271871871871870a70a72872871271871876db6db6db6f8756820124b888a1c09029c69c29c69c29c29c69c29c29c29e29c29e29c29e29c29c49c49c29e29c49d4c12788f0a70a71270a70a70a71a70a71a70a70a71a70a70a712761f849c31c31c29e29c31c63e09c29c29e09c31c49c49c31db6db6db6dbd5b0a08049302228702fe818427213909ccc213909c84e827213909c95213909c109c84ece3109c84e427213909d04e827213909d4c213903c81e40f6db6db6db6dbd5a0807049302e22288020889c89d09d09dd3e74b889c89c1962271b199eb6113a5844e36113a5884e56113913a8a528227227427227227747889c89c89c89d09c89cd0e53000e2271b089cd0e227265883c83c83c89d03d03c89cb420f745883c89c89c83db6db6db6dbd5a08070493022287033c
def G58 := Q7 W j4 8 0x1ab40926034062ac00794721e51ca3b16c43ca390f651c328e1dae651c3d5a049301a0716600d986b6ad026a4980d0ab0024c4e227113909e06089c44e044e22762b844e2271138113889c44e227213909c44e227113958227107883c41edb6db6db6db7d1ab410092605c4451003b509c84e827413c0c213909c109c84f22909d04e82733084e4272138213909d88e213909c6c213909c84e827413909c84ea2909c84e4271b084e42753081e40f207903ca5213903c81edb6db6db6db7ab41009288605c4451005813e1542742742782742742744f42782784f42742742742782742744f44f621909d09d13d13c213a13a13c13c13a1398a4a8427427a14ccb6213a23a13c23c23a23a13a23a27a13a13a23c23a07b6db6db6db741009288605c4450e05a913889c44eec3089c21e227087843dd7e113889c44e044e2270227113889c44e2274b044e22775d844e22749444e10f087889c44e10f113889c21e10f6db6db6db6dbd5b9a08049302e22288025d89c43c43c43d8a44e44e44e089c89c89cd844e44e043c89c91c89db6db6db6dbb6a08049302e222770144
def V97 := Q7 W j4 8 0x24e24e21e24e24ec6b0938938939b1df623043c43ddce12710f10f6db6db6c263bccdeae4502498161113b80abd84c7719b6ef736f572281a924c08899c0207b7cc0d5c8a049302203167005aa38a38878a38a3b19c21e21eedb0a3b1470c51c31476ddde6c51c37ab91409260440e2ee023f84419daed5c8a04d49302216700659389382a24e21e24e24e049c49d8c6127127127773849c49c49dc3674990c10f12710f10f10f6db6db6db6f57228124c0b8689dc067a4e43c9392762f89392777188792721e43db6db6c4c76d9bd5a049302c1a26600fadbb7cdbd5a06a49301a2560058
def P14 := Q7 W j4 8 0x34eb4e34eb4e34e34e54ed4e54ed4e54e54e94f560d3a93b3bca4ef1b3c5ca1ea4e34e94ea4e34eeaf4d8069c69ca9ca9d49d90e52752758f58758f18f18f5871a74a768728f50f5275876db6db6db6f8756820124c088a5c0b0227227427427827c3089c89de262272272274272272271b089e91c89e89c89e89d09f09c89e89c89c89e8c227227227427227a27a27641889c89e89e89d7844f44e48e48f04e44f04f04e48e44e48f48e44f48e44f40edb6db6db6dead04024a31811143818fc9c24ea6049c24e36049c24e127093849c44e127113c0c093849c24ef13049c24e024e1270938781270938093849c24e10f093843db6db6db6db6fa38756820124c088a2008860c1271271271276db6db6db6fa356820118c0889dc02a3273275275277859e063277699d9e7659d8e327759943cc9dd5e370193993a93a93b1fcc7b133c64eeab193b8aca4ed6293b58ea73a8ce8712ac61e61e61e64ea1ea1ea1e0ef187987987b6861e01736db6db6db7ab410092605c4452e05cb27093849c24e127093849c01509388c087849c21e1270938093849c24e127093b1dc127093a58127093958127093849dc4e093849d2c093849d2c74f906049c21e10f783824e127087843c21edb6db6db6db7ab91410092605c4451005c12712712745043c49c49c49c093893b1cc24e24e24ee23093893893ab1d3643043c49c43c43c43db6db6db6dbd5a08049302e1a27701a593893893893a93a13a13a2a24e84e84eebf093893a93a938127127127127527427637909c49d2c12777f849d49c49d49d49dc3e42774b909d8c50750712710f775941c49d49c43d09d09d41d41d43d41d43db6db6db6dbd5c8a049302e2228702fc
def y62 := Q7 W j4 8 0x9389380c70c70c779b831c31d9824e24e24e18e24e24e18e24e24e18e18e5c1276db6db6db6f56d6ca0124c0889dc05ca138c744e89de6e44e89e13cc744e89f13a2744e89d13c2791e89d13e2744f89d138c718f09c63cc784e89e638c744e89c63b6db6db6deae45aa4981113b00f7e3a2744e89c638c744edb6db6db7ab91649260444cc01552712722722783049c49c0939138938939138938939138a3b6db6db6db7d1ab6b009260444ee025919de564ce99e33bc9d19d33a678cf19d33a67ccef23587a4f49f13d27a4e00752758eb1d63cc758eb1e93e4758f31db6db6db6f568201752488a18075f383380670678e03383397019c19c19c19c49c19c49c49c31c31cb80cedb6db6db6dead04dc02ea49113b80a9e70ce19c33970338670ce19e338670cf19d13a270ce89d13e2744e89f13a2718e31c338c798f09d13cc744e31c63a276db6db6dbd5c8a05d492227601db93893893913c1824e24e44e24e24e049c49c49c61db6db6db6dbe8d5a0805d49222770114
def P29 := Q7 W j4 8 0x113a2744e89c63a276db6db6dbd5c8b349302226600a189c44e427213c0c113889c089c84e4270227113889c44ef33089c44e227213889c44e227113bc8c227213891c48e2276db6db6db6dbe8d5a080493c302228801f8a74b029c6c0a70a70a72a70a72a70a70a72a70a77a9829c49c19612753049c49cac1271272271b049c29ca9c29ca9c29c29c29c29c29c29ca9c49cb361270c72c70c72c70c72c70c70c71270c70c70c71271270c76db6db6db6f8f56820124c088a1c0c4a9c29c29c29c29c29cd814e44e44e44e14e44e14e14e14e14e44e18e18e18e18e44edb6db6db6df1eae45024981113b80bdc9e23c49de9612788f1277a3a09e09e09e31e31f5824f24f04f18f18ef3b093c93893893893c93893c93893c93893c93c13c63893893893893c93893c93893c93893c93893c13c63893c93893863863c13c63893c63c13c63893c63c13c13863893893863b6db6db6db7ab6b410092604450e072527127024e24ecc1270c70c70c736093863863bcdc24e24e24e24e24e18e18e5c1271276db6db6db6f56ca820124c0889dc061e4e18e18f2c0c70c76609389389386389389386389389386386397049db6db6db6dbd5b59b80493022277015291ef3f2c7c4f31de76a4ef33547a4f49f13bb293d2751f49e93d27c4fb1e93965d49d63ac758f31d63ac758f31e93e876db6db6dbd5b58049302228601e0
def o88 := Q7 W j4 8 0x2c0b02c4302c13000f7b36db6df46ae45048a4981113c0059d88c1606db6df46ad048a4980d133803a61c61c61c61c61e61c61d21d21c61c61c61c61e41c43c61c61c61c61e41e83d21c61f21c61c61c61e61c61e61c61d21f21c61d21c61e43c61f03c61e61c61e61c61e61c61e61c61e61d21f21c61e61e41e43c61e61db6db6db6dbd5a08049302210287031790f7b7951f09e51decea277ada91e89e89f09dcc7302a3bd5d44fa8f44ef4f6a8f43513ea3d13a87d13d13d13e13ea3d13967d44f44fa1fa1ef2f513ea3aa3aa3aa3ca3aa3aa3aa3ca3aa3ea3d13ea3d13e83b6db6db6db7ab41009278604452e060713889c051c28ef63051c28ec6089c44e227058130089c44e227113bd1c227113889ded6113889c6c113889c28e227113889de56113889c28e1472b044e147113b6db6db6db6dead04dc0249e1811144013f49c49c49c49c49d9824e18e18e6c1270c70c77af849c49c2c1271270c71270c71271276db6db6db6f56ce820124c0889dc061609c51d09d09dec6427427827947427427c274274277a9909f09d09f09f09de76427c2742742742782790f427427c27427c27427427c27c27793909f09c51c51e09c51e51e09d09e51c51d09c51e51d09f09d09c51db6db6db6dbd5c8a0493c3022287031684e84e84e84e84ef5f213a13a13a13a1397109c51c51d09c51d09db6db6db6dbd5c89b493c30222770144
def R72 := Q7 W j4 8 0xa70a70a70a70a70a70a70a70463e6c14e14e14e5ab063863be3c18e14e14e18edb6db6db6deae44dc8a4981113b80b6fc59b6db7ab916f229260444ce00cd4e14e14e14eac0a70a70a70a7016063c23c23853853853853c07863863be1c14e18e18edb6db6db6deae4504724981113b80c5538a77c78538a77c3853ca714ef7b44784f31c538a714e29c53ca714e29e53c272d3a138c718f09c538a794e31e238c784e31db6db6db6f56824524c0689d807d69c53be2c29c53968c31c638a76db6db6dbd59b9149301a26600c6db6deadbc8a4980d12b0026d38a71642784e29c538a784e31db6db6db6f56823924c06899803261382c213909d2c213909d8c213909c84e56109c88e427213909cac213bdfc4272138213909c109c84e427213909c84e427223909c88e4476db6db6db6dbe8d5a09180493022288023a
def r28 := Q7 W j4 8 0x53829c029c14e0a7053829c14e96029c14e36029c14e0a77cf814e0a74b014efbb029c1602c00a7053829c14e5b7029c18e0c747014e0a7063831db6db6db6db6f56826e460124c088a200946c1302c7cd836db6deadbd048c024981113c0047d3a53853a53853853853853853a53853893893893853853913853a53853a53853853853853853853893b13893853a53863a47863863a13853853863923913893863b6db6db6db7dfab410092604450e04f54e14e14e96053e23853a53a5380a70a77cb829c29d29d29dd814e94e84e96213863853a13e23a13e23853a13853853a53853853853a53853a53853853a13e07a13863863863853863a63863a63853863a63863a13a13863b6db6db6db7ab411d0092604450e06594f14e14e56053853853c53853853c53853913913c13853853913d13853853853c53853c53853853853853913d13913863863853c53863c63c63bead04e14f18e14f04f18f08e18e44e18edb6db6db6deae9d0402498111438161538a714e29c53ca714e49c9392714e29d138a714e29c538a714e49e9392718e31e138a714f09e238c724e31db6db6db6f56820124c0709d806f69d29c29c29c29c29c29d29d29dd814e14e36458029d29c29c29c89e8c530113913a13853853853853853853853853853a5391396cc44e14e18e91e18e18e84e14e14e94e18e48e44e44e18edb6db6db6df76ad048a498111438165d3c53853853853be7c14f14e14ef97053c53853c53c53eb029e29c29e29e29c3dfd08e14f04ec6258209e31c29c29c29c29c29c29c29e29c29e29c29e29e09cb5e8270c70c70a70c78c78c77c9a09c29e31c29e29c31e31e11c31e09c31db6db6db6dbd5c8a091493022287035b
def y67 := Q7 W j4 8 0xa70a70a70a70a70a71270a70c76db6db6db6f9756e60124c0889dc035a9c29c29e29c29f11c29e29c29e29c29e29c29f09c29e29c29e29d09d09e09e31c29c29e29d09f09c29e29d09f09c29c29c29c29e29c29e29c29e29c29e29c29e29d09f09d09c31c31e09c29c29e29c31e31c29e29e09e31c31d09d09c31db6db6db6dbd5a08d80493022287035ed39a794f91e53eb0d3bf4d51e93bf3c69e53d2734e69cd39a7b4f29e53d272dfa939c738e71cd3ca798f31e63d27b0edb6db6db7ab411a92604450c03b72712712722783049c49c0938938938938938938938938a3b6db6db6db7d1ab411a9260444ee02594e29c538a714e29c938a744e49c538a714e29e538a714e49e9392718e29c5392784e31ca392724e31db6db6db6f56e63524c0889d8069ece59e33c678cf9c2ce59cb39672cf59e33c677e3ac3d272cf19e93d27003a939c738e71cb3c6798f49ea3cc798edb6db6db7ab4100c4924450c039b2712712722783049c49c49c49c49c0938938938c3b6db6db6db7d1ab4100c492444ee022914efbf453bedd88efb3453bebd14eb6453be9d84f14efa3453be0d88f18f14f84ed6358229dd668a78a78a7659a29dac8a78a7c272ddb09f11c8568c78c78a76b231deee8a78c70edb11e31f09e23db6db6db6dbd5a0918049302229702e5
def E25 := Q7 W j4 8 0x89e43c89e09e09e09e43e43dff6227227227227227a27827227227227227a27227227827227a2722722790f22775d889e89c89e89e09e43c89e89c89e89c89e89ca1ca1e09c89e43e09e09ca1c89c89e41e09e43c89e43db6db6db6dbd5a08049302b22287032884e43d13a2784e89d13a2744f09d13e2744e89d13badd09d13e2744f89d13a8750f09e83d0f50e89d13d0784e89e87b6db6db6deae42498159113b00ecc8e48e30e30e30f30f30eff31239239239239238c39239239239239239238c3923d079238c38c38c3cc39238c38c3cc3943d439239238c3c87923b0a48e36123cc3923cc38c3cc3923cc3923d43923cc3923c87923c87b6db6db6db7ab41009260442c50e06458730e91d2398748e91d23a47a0e91f07a4730e61cc3987b0ea1f43a4748e61e87a4748e6c30e91ec3a47d0e91d23a47a1edb6db6db7ab909260442c4ec03d193993c93e13c93e9864efeb523d13e98fe70927a273277f18c9ec9e49dfb6d31fae327b27327327327327b27927927a272e3a89cc9ec9ec9df96327b27347347347327927947a47947347b47327b27a27b076db6db6db6f56820124fcc088a5c0bfe27113889c84f03044e22702271138113889c44e427213bf4c227113889c44e227113889c44efc7089c44e247123891c44edb6db6db6db7d1ab4100927e6044510040b271271271271271272271274272271277ef849c49e49e49df9e127127127127127927127127227a272271279271271471271272278278272472271471279272271476db6db6db6f56e60124fcc088a1c09fe9c69c29c69c29c29c69c29d2c0a72b029c29c29e2c0a7127065849d4c12712755049dfbe0a70a71270a71a70a71a70a70a70a70a71a70a70a71272e1849c31c71c31c71c31c71c31c31c29c29c31c31c49c49c31db6db6db6dbe5d5a0804930222870312
def u28 := Q7 W j4 8 0x46406d06098462180080b9b6db6fa35722e60124c0889e002e6a66db6deae45bc02498111338031d4d0c4606db6df46adcc024980d133803c44f00f113913913c02c44e44e74227227227044e44e44e44e44e44e44e48f007113b6db6db6db7d1ab91729260444ee02f530981c6db6deae461dca49811133803944e89d13a2744e89d13c00c89db6db6db6f5722dd24c08899803174801a181b6db7d1ab91729260344ce00f3b6dbd5c8b749301a256004d
def b62 := Q7 W j4 8 0x670ce19c33a2744ec1d13b076db6db6dbd5c8bab6493026600bf84e31e06e84e31e05e84f31e13cc7803a23c2798f09d6909c47c2784f23e13c2791f09cba684e31c63c2718f31e238c784e31db6db6db6f5722e524c0689d807db1c638c781984788f2e78638c718edb6db6db7ab85729260344cc01a3b6dbd5cfb949301a256004dc718e31c6393063c00c23c4788f2e58638c718edb6db6db7ab916c9260344cc01f727093a58127093c09c127093849c74093849c24f023049c24e83046049e06407d013049c24e024e1270127093849c24e127093849c28e147093849db6db6db6db6fa356e6820124c088a20095e4e24e24e24e24e16093c1901b402c24e24e24e24e24e24e28e24e24edb6db6db6deadbd04024981113b80a7d3853853853853ab029c29c49c49c29db6db6db6dbd5b99d8049302227700eb
def k94 := Q7 W j4 8 0x42718f05b42784f31e13cc784f01744784f31e13c2711f09e13c8f84f09e63c272f3a138c718f09c63c2798f09e238c784e31db6db6db6f56e60124c0689d807d71c638c746054c31c4788f18e5e30c718e31db6db6db6f56da0124c06899803c247c14d23e096823a63e2779da026c8f31f13bd313bafd89e47e27c4effb6272efb13919c42f4c798f03b4c798eff364798f89e47b6db6db6deae45ca498111430101e386380c70c70c70c70c779b83482788c08f08f08f2ed831c31e06e0c70c70c76db6db6db6f57230ae524c0889dc05b6640ccdb6dbd5cfc8b9493022267006ec74274275a063a13863863e3109d09d09d09d09d09d09d09d09d09d09c31c31d09c31c31d9884edb6db6db6deae45cdb24981113b80d2e3994638c7821913bcdc89d6889c63a2744f00b22744e89cca89c47a2744eeb72272eb9138c718e31c63c0bc31e07e44e6c18e89d138c76db6db6dbd5c8b64930222760217c744e89d13a2744e31c63a276db6db6dbd5d2b649302226600c0
def T10 := Q7 W j4 8 0x93893a47a47ed049c49e0f6894213a47a13a13a13a138938938938d8a6012712742712712712712712712712748f1274271272f9849d09c31d23c31c31d09c49d09d09c51c49c49c31db6db6db6dbf0d5b98049302228702b8c70c70c71271271271271270c70c70c76db6db6db6fc356da0124c0889dc03ba4e127093849c031c24e0c7063c1ac0c7063e18127093849c049c24e127093849c24e127063849c24e0c7063a581276db6db6db6dbd5b9a09b8049302228801f28270c742788f427837a09e31d09f09d09e23d09e0d6427427827427c27427c27c27084e84e84f04e84f84e84f84e84f84e84f84e84f84e84e18e18f04e18f18f04f18e84f18f04f18e84f18e88e84e84e18edb6db6db6deae45cd0249811143817ee3863863ab109d09d09cca84e84e84ecc42742736213a13a13a13a13a13a13a13a13a13a13863863863a7109c31d09db6db6db6dbd5c8b6a049302227701e784e84e18e84e84e84e84e84e84e84e84e84e18e18e84e18e18e9c4276db6db6db6f5722e66d24c0889dc053a09e23c31e09c31e0c68278278c78c7da413c47c13c63c13c63c13c63c63880fa11e09e09d54530413c63c13c63c13847c13c13c13c13c47c13c47c13c63c1397bd04e18e18f04e18f18f18f05f413863c63c13c63c13c63c23863c13863b6db6db6db7ab91730092604450e06bb8e18e031c31c31c31cca18e18e18e18e08c80d831c31c23c23c31c31cbd60c70c782d831c31c31c31db6db6db6dbd5c8b68049302227701b5
def l80 := Q7 W j4 8 0x93893893913913913c1824e24e24e24e24e049c49c61c61c61c49db6db6db6dbe8d5a080584930277014488f84ba126847a23e0fe83ba23e31e31df5e9276d231e0e6833a0ae927815a51e49dac7f38463c93c93bb1d24ecc7493bffd24f24f24f18f24e5fb49391ac433463b6918eff7463c638cfd18f18f28f18f24f11edb6db6db6deadcd04024981114b8186d3853853a53853a53853853853a53853893893893893853893853a53853a53853853853853853853893b13893853a53863a47863863a13893853a138a3893893863b6db6db6db7e3ab410092604450e04f5270938e812709394a127093a98127063831c24e0c7063e18127063831e096093849c24e1270938093849c24e127093849c18e127063831d2c093849db6db6db6db6f56e6da820124c088a20096e4f07b24a049c49e1165336824e36063a4a18e18f087158ec12753031e0de831a08e1271271d049c49e04e12755049c49c31c49c49c49dd861271b049dd761271271270c71272fb849c31c31c31e1062d1b824e360638938cec18e18e18e24e24e18edb6db6db6deadb504024981114381bfc9c49c063863863c10c18e18ecc1271271271271271271271271270c70c72e093b6db6db6db7ab716d009260444ee02e58e84e84e031c31e08642742766213a13a13a13a13a13a13a138638638f109d09db6db6db6dbd5d0b6a04930222770171ce0ce019c19c19e380ce0ce0ce0ce3c06706706781f829c29c29d21d21c29d21db6db6db6dbd5bab6a08049302770170
def Q95 := Q7 W j4 8 0x670ce19c33867c60670ce19c338670ce19c939709386724e19c3386724e91d23a4f0ce49c338670ce91cc3d0f24edb6db6db7ab7100b092604ec039d9c338670ce19f1819c338670ce19c3386724e5c24e19c9386724e19c93a4748e93c339270ce89c33a4730f43c93b6db6db6dead0482c249813b00e7538a714e29c53e9053a2744e8bc5394714e29c538a714e29c538a714e89ca394714e51c538a728f43ca38a728edb6db6db7ab4100dcb0924ec038d0af42ac99d33c67853933a674ce99e33a674cf09f527a4f49f13a674cf49d27a4f89f13f23a674cf91e87999d49db6db6db6f5682016124c0a18073f383380670670670670670670671271270670671871871271876db6db6db6fc35682016124c09dc04e338338067067067851819c19cb80ce0ce0ce0ce5c0671271271871271876db6db6db6f56826e016124c09dc056338670ce19e1460ce19c338678ce19c33c6744e89c33a270cf89d1386744ea1d4386788e19d13c4f0cf11d43e0f44edb6db6db7ab9140b092604ec03ab9c338670ce89d13a876db6db6dbd5c89b58493026600a9
def V89 := Q7 W j4 8 0x24e24e24e24e44f0609389381271271271271271271471476db6db6db6fa356e20124c0889dc04b227227427427847c5089c89d4c330113913a13913913d23d23ed089e91c89c89e85227227227427227a0fa0f301889c89e83e83d7844f48e48e48e48e44e88e88e48e44e48f48f48f0bb113d23913d03b6db6db6db7ab41209288604450e05dba734ea9d53ca7d61a7869aa3d2734f29e939a734e69cd3aa754f49ccd6a4e71ce39c734f29d63ac798f49ec3b6db6db6dead04824981114300e149c49c49c89c89e0c127127024e24e24e24e24e24e28e28edb6db6db6df46ad04824981113b809644e44e84e84f20fa2113913913d0a44e44e44e84e44ea6158089c89d09c89c89e83e83d0b6227227b07b07da113d83a13e83e83b7089ec1cc1cc1cc1c89d41d41c89e81cc1c89cc1ec1ec1e16e227b076db6db6db6f568201b9251088a1c0bb6ce59d33a678cf9c2ce59cb3d70b39674ce99e18eb0f49cb3c67a4f49c00ea4e71ce39c72cf19d63d27a8eb1ec3b6db6db6dead04037249114300e5c9c49c49c89e0c127127127127127024e24e24e30edb6db6db6df46ad04037249113b808a44e44e84e84f04f86113913913913913a13a13913a98560227227427227227227227a27a2785f889e89d09f09f09e176227a27307307a14c1c89cc1d09d09e81cc1e83e83cbfe227307a0fa0f85b889e89db6db6db6dbd5a0805849443028702f7
def N38 := Q7 W j4 8 0x93c47893c3ec24f11e24f0f7413c13c13c63c63eb049e49e09e31e31e1e61279271271271279271279271279271279278271271271271279271279271279271279271278271279271270c70c78278c71278c78278c71278c78278270c71271270c76db6db6db6f56e2820124c088a1c0dea4e24e049c49d9824e18e18e18e6c1270c70c7877849c49c49c49c49c49c49c31c31cb824e24edb6db6db6deadb504024981113b80cfc9c31c31e5818e18ecc1271271271271271271270c70c72e093b6db6db6db7ab7137009260444ee027509c63a2744f0ef42798e89f13a2744f09d13a27c4e89d13a2744f09d13a27c4e89f13a2718e31e138c798f09d13cc718e89d138c76db6db6dbd5c8b84930222760205c718e89d13a2744e89d138c718e89db6db6db6f5722d924c088998035a27227427427847c5089c89d4c330113913a13913a13e23e23bd089e91c89c89e85227227227427227a0fa0f303889c89e83e83fa844f48e48e48e48e44e88e88e48e44e48f48f48f0bf113d23913d03b6db6db6db7ab71009288604450e05db23e11658f89e63c38d49e1bea8f49e93e27a4f49d47d27a4f49f13d27337a93ac758eb1e63ac758eb1e63d27d0edb6db6db7ab710092604450c039909c63a2744f04322744f09d13a27c4e89d13a2744f09d13a27c4e89f13a2718e31e138c798f09d13cc718e89d138c76db6db6dbd5d2b849302227601d9
def i25 := Q7 W j4 8 0x86189c1c6db6df9644da4a21811133803cc45d11321826084784784784756423c23c23ad211e0580f80f80f80f311a03e03d3908f08f08f08f08f10f423b6db6db6db7ab9140928860344ee03a5182c1a187c1c0e36db6f570a812510c06899c024e30583430d8381c6db6deae44da4a2180d1338049e70ce19c338670e0670ce13c2784f81edb6db6db7ab9140a892604cc01bd13889c44e227113909c84e427818227113909c44e227113c37c227213909e1a6113889c44e227113889c44e52889c44e227863844e227123891c48e247113891c48f09f089db6db6db6db6fa35682012510c088a200a9e4e24e24e24e24e44e44e44e84f46093893a93893913b13893893a93893893893893893893913893a93893a938938a38a38a3a13893a13a138a3aa3893893a83b6db6db6db7d1ab410088604450e04db2712712712712793049c49c89c49c49c49cc9c49c49d49c49c49c49cc9c49c49c49c49c89cc3c89c49cc9c49c49c51c49c89c49c49c91c89c51cd1c49c89cc1db6db6db6dbe8a08049443022287026d
def S99 := Q7 W j4 8 0x11808c23005846190c0e038db6db7ddab9140928860444f00179137423c23a182608478478478475a423c23c23ab211f0480f847c07c0731fb01f01d3908f08f08f08f08f133423b6db6db6db7ab4100928860344ee03b918341618ec1c0e36db6f566e012510c06899c024f38670ce19c3819c3384f09e19f03b6db6db6dead0402a24981330069c4ad127213a13c48c84ec6298211d09d09f11d09e11d2cc535884f88e84f88f88f0f3213e23a13a13e0a84f01e84e84f81e84f81f81e637213a13e07e07b7109f11d11d11e11e11e236447427c47447427447c47c47853909f11d09f01db6db6db6dbd5c8a049443022287035788f80584618cc0e2180e36db6df96ae45024a2181113c005ac604302c0b08c0d0c5e07222e071b6db6f57230a812510c0889e0034623e427427084e84ecc0b20c96213a13a13c3bc84e84e84e84e84e62b213a1397109e226447427447447851909db6db6db6dbd5c89b4944302227701d6
def j10 := Q7 W j4 8 0x8ada2ae8a9b11e296897a91e216883a206148f48f88f48f48f0ff43ad0e7523ad988ed6436d0d7523b6941eecf3b2d41f41f41f88f41e673322c663523d07c33cb6432d48e4ab62390dd48f48f88f88f48f48f48f0c33690b3523ad988f41edb6db6db6dead04024a2181114b81b2c4e227114710c818227113889c44e044e22711394a227059030ac113889c44e227113889c44e65f089c44e1e089c48e247123891c48f0af089db6db6db6db6fc35682012510c088a2009162711388a7a06450d12340c218ca089c44e2270227113a98227113889e1ee113889c44f0fb089c44e3602c81916089c44e227113889c44e65b089c44e1e089c44e247123a98227123891e156113b6db6db6db6dead04dc024a218111440173c51c23229e213909c44fc427213909c84e084e43206468427213909c6c213909c84e427213909c84e657109c84e2e109c88e447223911c88e44717084edb6db6db6db7ddab41009288604451004c5060106194c0e36db6df7504dc024a2181113c004b451c43228689fa08f0478238418130411e08f047823c11e08f0474b208f04755208f0474d208f047823a59047823b1901601f00f807c03e08f00f807993d00f807a39047823c11e08f13b411e08f047823c11d1c823b6db6db6db6deae4504024a2181114401944605864b03886038db6db7e5ab4100928860444f001450c010c0b0340b08c32381c89b81c6db6dbd5c89b804944302227800d5
def E29 := Q7 W j4 8 0x12722783049c49c49c49c43db6db6db6dbecd5a080492f2227700c993893893893893c9824e44e44e66113893893913893993893893893893893913b23c44e24e64e24e64e24e64e24e64e24ea4e24ea4e44ec9b113a9860e60e60e24e24ea0ea0e44e44e60e44e61e60e61edb6db6db6dead040249817911438178c9c24e1278b9824e127093889c44f16f049c44f03024e1270127093849c24e127093851c28e4e36db6db6db6df4f46ad04024981114400d849c49c49c89e0c127127024e24e24e24e24e28edb6db6db6df46acf4024981113b808449c49c49c89e0c127127024e24e24e24e24e28edb6db6db6df46ad03f24981113b808450e287243921e120a1c50e041e20f1078a1c50e2874b050e2871078a1c50e287143921c50e287143883c50edb6db6db6db7d1ab41009260443c51003ad871871871871878b1861ca1ca1c61c61c61c61e81c43c61c61c61c61e81ccee28718755061c61c61c61c61ca1c22e187487187015861c8f61871d061d341871b061d2c1872d0a1c2361874d241d4c1871d1b6db6db6dbd5a0804930221e28702f9c38c38c3e038c38c38c3a438c38c38c38c38c38c38c38c39b121c61e41c61db6db6db6dbd5c8a04930221e2770164
def m82 := Q7 W j4 8 0x6130746ad026180d0ab002668341a00db6dbe8dcc8a049301a267007789c44e227223c0c828044e2274b044e2271b044e227113889c089c44e227113889c44e227113889c48e247113b6db6db6db6df46ad0403ca4981114400f0c9c24e1278c7824e127093889c44f18b049c44f03024e1270127093c5fc127093849c24e10f087c61c127087b6db6db6db6df6746ad04024981114400ee49c49c49c89e0c127127024e24e24e24e24e28edb6db6db6df46acfc024981113b808449c49c49c89e0c127127024e24e24e24e24e28edb6db6db6df46ad03fa4981113b808449c49c49c89e0c127127024e24e24e24e24e21edb6db6db6df46ad04024980f93b808444e227113909e06089c44e044e2278bf844e227113889c44e227113889c84e227113889c96e113883c44e20f6db6db6db6dbe8d5a08049302f2228801db
def a96 := Q7 W j4 8 0x1a06db6df46ae44ea4980d1338031538a714f0030a714e68b0c714edb6db6db7ab913a9260344cc018da06db6df46ae44da4980d133803146bc2c1606db6df46ae9d024980d133803e6db6f573e8124c06895801376db6fa35722810cc06899c016260460b1b6dc68cfa3568124c0b46899c0202a0463119f0e8d5a049301a06167006e
def Z28 := Q7 W j4 8 0x30118233ee8d5c8a04c30221670066b0340b00981b6db6fa35733228124c0889e0023b20c80340d00d0c460691d3098db6db7d1ab9140926044344f0019318341a00db6dbe8dcc8a04930222670079b23960d238e8e182c8df82c8dda36e2302c11b346ad00721816469ce331a4c4d32481a466c34336db6db6db7d1ab91409260344ee0347a06db6df46ae1d024980d1338031638c718e31e35e1a48718e68f0c718e31db6db6db6f570e8124c0689980396c0db6dbe8d5c2a049301a2670062
def r83 := Q7 W j4 8 0x11386844e44e44e089c89c89c89c89c89c89c89c91e37e2276db6db6db6fa357227524c0889dc04be9c538a714ea9d13a2714e89d13c02c29c538a714e29c538a754e89cd2e44e31c638a718f1bb0c714ea9c63a2744e31db6db6db6f57227524c0889d80772270d089c89c113913913913913913913913923c6dc48e44edb6db6db6df46ae44da4981113b8097d91ef4481605804891b336db6df46ae9e45024981113c005a591af36db6f573f228124c08899c01b6c2272272272272272270b089c89c89e3562276db6db6db6fa35722810cc0889dc0412882600710c046058260991a736db71e33e8d5c8a049302d2227800d2a20a801c450468cd871df0e8d5c8a04930220617800a4
def e26 := Q7 W j4 8 0x341606db6df46ae45024980d1338035e83401b6db7d1b941009260344ce00dd13a59213483d20b480c44e96113c7fc5647ec44e44f1f71139985608f9889e3d6227809889c89d8c2272b089c89c89e3ce22722771b889cd3e22726b889cb42478b1891c91e3b68eba39e2472271a3891c89c89c83db6db6db6dbe8d5c8a04930222870319b0341300991cb36db6df46ae461d024981113c004ce38638638638638638639b02c8f788c807a21e21e21c31cd360c70c78e3831c31c31db6db6db6dbd5c8c3a0493022277017fb08c0d00582609039b6db6fcba357228124c0889e0029b41606db6df46ae4502498109338035d82601323866db6dbe8d5c8c2a0493022278008f
def f45 := Q7 W j4 8 0x1906401a06804c0d2476831b6db6fa356820124c088689e002ee60d006db6df46e50402498111338037d923305922f48ac16489c162b244690f88c0b0405cf7b2181638ecd7b1a9c4db2481a486c27f36db6db6db7d1ab41009260344ee033da06db6df46acec024980d1338031538a714e1530a714e29cd4618e29db6db6db6f56760124c0689980346c0db6dbe8d59b8049301a2670062d036db6fa35681f524c06899c018ac0db6dbe8d5a07b49301a2670062
def n68 := Q7 W j4 8 0x2c0b009159b6db6fa357226e0124c0889e00222c0d009139b6db6fa3572281f524c0889e00222c0b04c130098160981b6db6fbba357228124c0889e002b2c024466db6dbe8d5c8a07b493022278007eb02c124336db6df46ae4504021981113c0042c9c89e0c1271272271271272271271276db6db6db6fa35682010cc0889dc03b6c0d02c0b02c024866db6dbe8d5c8a08049301a27800a6db6dbe8d5a08043301a2670058
def A17 := Q7 W j4 8 0x21382c213909c84e427125349ec447213909c109c84e427213909c84e427213909c88e447223911db6db6db6db6fa3568201ed24c088a2006e2c0b02c830058db6db7d1ab8d41009260444f0012b30162582301a49cd26f08c05926702c931a4be1180b12c92d816259257494c2304a02180b008c927826492d01f3dfc2310602c098231c7e118d7f1abc4df03406823248e91fa46e1a5843e0ef9b6db6db6db6fa35722820124c088a200b8e272270c70c722722722756113863913913c1844e44e44e18e44e44e18e18e18e18edb6db6db6deae1d04024981113b80bdd8260581605824d66db6dbf2e8d5a08049302227800a3b0581b6db7d1ab41009260424ce00d760581a0123336db6df46ae44ec024981113c00495385385385385385385380a780d829c31c29c29c29c29cd560c70c7917829c29c31db6db6db6dbd5c89d80493022277017b
def B47 := Q7 W j4 8 0x12783049c49c89c49c49c49c49db6db6db6dbe8d5a08048302227700d593849c24e12701270590324be8fba0608c94b824e1270938093849c24e127093849c24e127093851c24e1470a3ca4c1276db6db6db6dbe8d5a09b80493022288020093893893913c1824e24e049c49c49c49c49c49c51c89db6db6db6dbe8d5c4a04930222770120a70a70a70a70a70a712712783029c29c143943943853b6db6db6db7d1ab4f410092604ee023f27093849c24e2271138d903024e1270127093849c24e127093849c48e127123b6db6db6db6df7f46ad04024981114400bd4270684272138d842792d884e427943888e4272138213909c84e427213909c84e427213909c84e447223911c88edb6db6db6db7d1ab4100fa92604451003cd6118160590600b1b6db6fa3571e820124c0889e0027e27113a5822711395926f04c11382c113889c44e36089c44e24ae113889c44e66089c44e044e227113889c44e227113889c48e247113891c48e2476db6db6db6dbeee8d5a0804930222880252
def r78 := Q7 W j4 8 0x29c69c29c69c29c29c69c29ca9c29ca9c29c29ca9c29d29c29c29d29c49d4c1271271270a70a71270a71a70a71a70a70a70a70a70a70a7127465849c29d29c31c71c31c31d09c29c29c31c31c49c49c31db6db6db6dbedd5a08049302228702f293893893c47893ca3893c93893c93c13c13c13c63c6381278278c71279271271271271279278271279271271271271271279271279271278271279271270c70c78271278278c71278c78278271471271270c76db6db6db6f5682320124c088a1c0c0a56684ba55e953a54694da51e7dba5166b250693fa4ee90ba32e885a20e881840acfeb3e0cf5b464ccef460d17b3c5ced339dce4336dcd83327c6b7139c4e345dcda45ad16711fc43b0e5c34f089c1e3047c0f301cc02f36db6db6db7d1ab410092604452e064b270938d8127113849c44f03024e1270127093849c24e127093849c28e1270a3b6db6db6db6df8f46ad04024981114400bd49c24e36049c24e12709383481926747fd030464aac127093849c049c24e127093849c24e127093849c24e1270a3849c28e1276db6db6db6dbe8d5a09d80493022288021393893913913c1824e24e049c89c49c49c89c49c49c89c51c89db6db6db6dbe8d5c5a04930222770138a71a70a70a71a70a71a70a70a70a78b24c68fd829c29e2c4b35814e34e24e24e24f023053893c09c14e34e14e24e14e14e14e14e34e14e34e14e34e14e14e24e6b30938638638638538d38638e38538d3853863863893893863b6db6db6db7ab413b0092604450e067727093a581270938d8127093849c6c093849c49bc23024e0b206049c24e12794f824e1270127093849c24e127093849c24e1470a3849c28e1476db6db6db6dbf0e8d5a0804930222880245
def Y36 := Q7 W j4 8 0xb0581b6db7ab9140aa9260344ce00d72d74b4d01e1a423c23ab211e11e11e11d6908f08f08f08f08f01f01f01f01f01f08f2cf423c23c2386db6db6db6f5722815924c0689dc06ce50592cb23036db6f570a815924c06899c0212c164b1c1b6db7ab9136ac9260344ce00f3192cb4b1c1c01b6db7b9ab9140ac92604ce0119b6dbdcc2a0564930256004ddb6dee644dab249812b0026d4e54f14f14f14f966680a9e57e2a7aa78cba91e89ca9e29e89e89e5762a7aa72a72a72a72a78a78a72a7aa72a7aa7a27467a89cb1cb1cb1ca9e29d31cb1eb1ca9ea9d31e31e89ea1db6db6db6dbd5a0807949302229702b3
def Z81 := Q7 W j4 8 0x4becdc27119f42784ee13c276213c2747fa07b81f09f56813124c06859803a711811f6d59b4c49301a156005ac70c70c75a063863cbcc18e18e18eb40c70c79759244523360c70c708f08f08f08f0c746f831c31c063863cb3c18edb6db6db6dee6ae45024980d13b80f0e38c718f2ef0c711e31d1b618e31c63cb2c31db6db6db6f730a8124c06899803d76db7b99f409260344ac009b8e31e5ce90e31d1ae18e31e58e18edb6db6db7b991369260344cc01a9b6dbdcc8b749301a256004dc38c38c38c3c838c3a34c30e30e061c61c61c61c5e696f861e41c61db6db6db6dbd5c8a049301a19277014c
def n96 := Q7 W j4 8 0x36dcc0cf56dd24c0b468958016262e1642784f03e13c2784f09e13c2784f09e43c2790f09db6d0c9899b6dbd5a06b49301a266012edcc3cdbd59b6b49301a2560058987a07c4788f11e23c47741e23b711c44788e1c470e838d5a049301a0216600f4d59b49301a02156003ca3947983a34681f11e8794728f51ca3947651ea3c4767ba2390fa0f11ca3d0f81f41e23d0fa0e51ca3b28eea3828f11e5fe88e51dd47141dc47d5a049301a0617602089818a394728ecf310fa0e51e83b651c4becca387ab369260340c2cc01b760d5b749301a061560045
def J91 := Q7 W j4 8 0x14e29c538a71646bc31c538a714e8f30c718e29db6db6db6f573a8124c06899803ee9e66e14e29d1de18e31c53b6db6db6deae9cda4980d133005dedb6f574edd24c068958013665e995a356827827104f04eb40d211e09e09d6904f04f04f04f04e8eb413c13e5209e11e11e11e11db6db6db6dbd5c8a04943301a27701b2d0688e7451b6db7ab8540928660344ce00ff141a238c946db6deae44da4a1980d133804149c93cc8d1a740f84f43c93927a4e49c93d2724f49e13b3fd09c93927773893d2724f49e13cc6d09c87d0784e49e87c0fa0f09e87d0784f43e83b6db6da9930b37ab4092605a344ec048531f12724e49d9f624e49c93cc5c43e83927a0f41db6db6c4c9839bd59b49302d1a2660115
def k38 := Q7 W j4 8 0x4d6d34f0a714e91b0c718e31c53b6db6db6deae14da4980d13300666db6f573e6d24c0689580136c134736db6f5722de6d24c06899c01c269e1a4cdc34164cdc3498f9489170b25ce1a36db6db6deae45ba4980d1330079edb6f570add24c068958013738670cf3471470ce91336db6db6deae4524da4981330057edb6f5722de9124c095801369c53ccfc29c53cced1b344784f31c538a714e29c53ca714e29e53c2747ba138c718f09c53cc788e31e138c76db6db6dbd5d3a049301a27601be
def F49 := Q7 W j4 8 0x29cd829e6be14eac14f35f470d1174ded3774dbc31e06e14e29c538a714eee70a714ee4b341c92f13bc31e5e618e31d6831c638a71aba5ae18e23c63b6db6db6deae15024980d13b011fd935b06db6deae7e15024980d13380385935b0b26e64640cc2c72392562a4bbc941a99b6db6db6f573e8124c06899803d76db7ab9f3a9260344ac009ba249c1c0e36db6f570a812508c06899c01fe9c29c29c053863853cd9c14e14e14e14e14e14e923063863853863863a7029db6db6db6dbd5c8a09b49301a277016ab1182c0db6dbd5c8b7a049301a2670074a714f35f46dd1130a799da6569aba6a614e29c538a714f3230a714ee1b340c91f13ac31e5d618e31e69614e2f34b4c31e438c76db6db6dbd5c89b49301a27601f8
def D73 := Q7 W j4 8 0x18e31c63ce6c31c478c74a18638c718e31c638c76db6db6dbdcc2a049302226600fddb6dee67d024981112b0026e38c79c9a438c749f8638c718e31c638c718edb6db6db7b991369260444cc01e5b6dbdcc8b7493022256004d94f38b4dfd29e6d69b1a39e88da53cd0d3334c781da53ca7775a53ca7993a53ca77279a1649d89e697ba5c698f31c6b696da63c8f91edb6db6db7ab914092603450c041f4e14e029c29c29c29c29e70e0a7997a70645031c29c29c29c29c29d26e0c70c70c70a76db6db6db6f57230a8124c0689dc061e9c53c00c29c53a4cc31c638a76db6db6dbd5c89b49301a26600c6b0682c0db6dbd5cfc8a049301a2670074
def d10 := Q7 W j4 8 0xa70a70a70a72327760a70a70a74ab831c31c063853b6db6db6db7ab9991369260444ee022f30981b6db7ab99916e9260444ce00d9871879d9861c61e7568eba21c61e61e21c61e61c61e41c43c61e41e43c61c61e43e41d2a688718798718721f861e61e61c0c3cc38c3cc3cc38d6c30f30e30f30e30f30e30f21e30f3a30c396830f30e30f30f30ef488761461e61e41e43c61e43db6db6db6dbd5c8a04930221a2870375c38c38c38c3cebc30e21e30e94f0c38c38c38c381871871871871ab861c61c61c61c61c61e73e1871875a0c38c3b6db6db6db7ab8540926044344ee03b7a9a7366db6deae7d02498110d133803961c61e74e9071874a5861c61c61c61c0c38c38c38bcc30e30e30e30e30e30f3970c38c38c38c39b1841879071876db6db6db6f57226d24c088689dc076749c9898db6dbd5c8b74930221a2670076c70c70c75a063863ce7c18e18e18e6c0c70c79cb88c2323a60c70c708f08f08f08f0c74a3831c31c31d3818e18e031c31c31c31c31c31db6db6db6dbdcd5c8a04930222770224
def a67 := Q7 W j4 8 0x28f28e28e28e28f3db478d01e28f08e8e423c878a38a3ca38a38a3b6051c51d8a3ca3c23b44d08f20f20e28f20f21f21f30b4238a3c87c83c83c23c838a3b147628ee51c0a3b947628ee11e7a6847628ee51c483b8477ab91409260440c30e05eb470727ae1476c0a38a3b43d20f20f3074838a3b6c51c31476e79e6c51c37ab91369260440c2ee0269c0e098183160d5c8b74930220616700758279e79b704e1c13b71df413c13c13b704f04ec413c13a83d01f01f2ff407b7ab9140989260442ee027f870c0a0b4bedab9136989260442ce00e94f14e14f3c7053c53853853853cefd1db423853c53c13b1814f04f04f18e14e14e14e14f14e14f14e14e14e14e14f14f04e95f413863863863c63c6388270a78c70c70c78270c76db6db6db6f5733228124c088a1c0a9e9c29c053853ab029c29c29c29c29c29cd93c311818e14e14e14e95b06386386386386380a76db6db6db6f5727228124c0889dc0662c0db6dbd5d4c8a04930222670062
def i60 := Q7 W j4 8 0x44e29c53a2718e31c53b6db6db6deae44da4980d933005649e49c49c49c49e7ee8f3a03c49e09d1c82790f127127927127127927927024f24e24f24f04ed1b413893c93893bbfc24f24e24f24f24eec8279f7a09d8c90790712790790f90f993a09c49e43e41e41e09e41e09e43e41e43db6db6db4993df37ab914092605a4450e0695270727e6127127127024e24ed170938938938938939b27d623241e41e6469071279079076db6db6c264f6cdeae44da498169113b80d170380982c98f9b6dcf5cf5722dd24c0b48899c025609e7d68270b209e09e09f1904f04f04e6c80f827827104f04f04f04f04f04f04ecc82782782788788798da21e09e21e21f28db6da0c9f39b6dbd5c8a06b4930222770212860b013262e0e36e7c66deae44db5a49811133804cc23cf8d01ee11c423c23c23c23c23c23b907907989a41db708e1b8476e11e11c3708e1c83b7ab9140926044042ee02dd30f0603d5c89b493022021670061
def P31 := Q7 W j4 8 0x89e1889d139476db6db6dbd5c8b7433022266009489c5889e43a2744e31d13b6db6db6deae45a249811133005ae38638639139139139b089c89c89c89c2c22722722708f2272270c70c70c70c72276db6db6db6f9f57228124c0889dc05e6138c744e89e81e44e89d13c2789e89d13e2744e89e13a2744f89d13a27c4e89c638c784e31e63c2744f31d138c789e31d13b6db6db6deae45034a49113b00f7c4744e89d138c718e89c63b6db6db6deae44db4a491133005c53c5385395814e14e14e14f407113913853c53913d13853913913d13853853853853c53c5380a70a78a7227a272270c70c70a78a70c788f88fa01829c31e23e09c29e23e21c89c89c31db6db6db6dbd5cdc8a049302228702bba70a70a72272270a70a7014e44e14e18e18f3ff063863853b6db6db6db7ab9b91369260444ee025f4e29c538a79ff913a2714e89d13e2714e29c538a714f29c538a794e89f13a2718e31c538c798f09c53cc788e89d138c76db6db6dbd5c8a049301b27601e1
def Q97 := Q7 W j4 8 0x5385380a70a7560538538538538538539b1248f788c0c70a70a70a70a74b9831c31c31c31e67e0a76db6db6db6f573b228124c0889dc06b69c29c29c4c0b050dc14e14e14e96f053863863d0bc18e18f33b063853b6db6db6db7aba791369260444ee02ab60624cdcdb6dbd5d3c8b74930222670079a714e29c53d0bc89d138a784e89f138a714e29c538a714e29e53a27c4e89c638c714e31e63c2714f31e238c744e31db6db6db6f57228124c0709d8075a2714e89c638c714edb6db6db7ab91369260384cc014304f427213a13d08c84f1eb213c13a58a60427c27c27ea213a13d05c84f88e84f84f84ef3b213e13a13a13a13c13e1884e84f84e84f84f84e96b213a13e13e13d04c84f84e88e88f04f08f333413a13e23a23a13a23e23a13e23a13e03b6db6db6db7ab91409286604450e06a91808c0d10c0d08c0d12ce85265e6db6dbd5c8c2a04943302227800d184e16098109d09e83e427427427427a0d909e0c4274274274b1909d09e81e427995911d09d11d09db6db6db6dbd5c89b4943302227701ac
def A85 := Q7 W j4 8 0x132184c145b36db6fcb5722dd24c08899c020f6db7ab916e9260424ac009b305934f36db6f57230add24c08899c01de2744e89d13d0744edb6db6db7ab90926054444cc01432398750e61d23a4748e91db6db6db6f572124c0885499802df38670ce19c338679a5913a270ce89c3386744f44706728e51c339470ce19ca38674cec1d45644edb6db6db7ab914f3692604ec033313a279a3913a2744e89d13a8744edb6db6db7ab916f4e92604cc01a14f14e14f43f053c53853853853d0ed1f3423c13a989608278c70a70a70a70a78a70a78a70a70a70a70a78a78274bba09c31c31c29e29c31e31e31e8660a70c78c78c79a1a09c29e31e11c31e09c31db6db6db6dbd5d3c8a049302228702e5
def Q81 := Q7 W j4 8 0x109d09c2c42742742742742766213a139b109d09d09d09d09c213a13a13a13a13a13cd9c88e84e88e84edb6db6db6deae45bd024981113b80dd51dd46f47dd12350ed423519d4632a754ea9e80e9fb953aa770f9a3e51f89f658eb1e77e9d5a6c658f44b2a717b825607db43e876db6db6dbd5c89b49302228601ffa70a7014e46447c14f45f053853853853a8ec14e18e18f473063853863863853b6db6db6db7e5ab91369260444ee02df4e29e8b614e29d46e18e29c638c714edb6db6db7ab91369260424cc01b94e14e28d62328ae0a70a70a7519831c31e6be0c70c70c70a76db6db6db6f57230a6d24c0889dc04ce6b66db6deae7e44da498111338033c274270b109d09d09d09d09c213a13a13a13a13a13cd5c88e84e88e88f447213b6db6db6db7ab916f369260444ee02dd45f515c89d13c3bd437227a0d913a275650dc89e83e44e89d13cfcc89d13d14c89d45e44ed448e91e7769d3a6a648e89e89e48e89d13e076db6db6dbd5c8b7493022276021d
def e72 := Q7 W j4 8 0x5946b09937b36db6deae7e4615024981113c0048460594970581a51ac16523c161b10c13209e2302c729949e450340d27069d7a6ee1af9b6db6db6dbd5cfc8a04930222770183a499b6db7e5ab9f409260444ce00cfb6dbd5cfa0493021256004d9b99b6db7ab9f913a9260444ce00cf1846068a4b03936f038db6db7ab918540928460444f001614e94e14e94e14e14f1605395395380a74a722763089c89c29c89c89d23c29c29ca9c29ca9c29c29c29c29c29c29ca9c89d48e2270a74a70c72c70c70c70a70c748f4270a72a70c72272270c76db6db6db6fc357228124c088a1c0b3e9c29c29d29d29c213a13853a13a13c1ac14e94e84f47f053a53853853853853853a53853a53853a53853a53a13a90c84e18e18e14e18f36b063a63853a53863a63a63b7029d29c31d09d09c31db6db6db6dbd5c8a09b49302228702d6
def D84 := Q7 W j4 8 0x6db6f726e015924c0958013696ea57a90ea41a8f690ba25ea21a856839a0aed4fa9de06a05a7f6d4fa9dcb669394d62818916221a7969dba71ed8fb1c6ce09781fed1fa3db6db6db6f57228124c088a5808929e9568b0053853d1dc14e94e84ec6482d12b053a53a13a13a47853853a53853a53853853853853a53853853a53a13a99c84e14e94e18e91e91f4b3063863853a53863a47a13853a47863863a13863b6db6db6db7e5ab914092604450e05cb4e29e94e14e29e8e6903a238a794f09e13cc714e29c538a714f29c538a794f09d4c684e31c638a794e31e63c2714f31e238c784e31db6db6db6f57228124c0849d8082e9e9562b005395814f46f053a5814f46f1594a3480d127053d09d49f526d48b32818f05305385385385385385395814eeff053853b95cd23297c4ff063863853863ce2d3b34dfc18e9a06396818e14e363063863863863b6db6db6db7ab91854092604450e064b4e14e14e14f497063853853a96c18e18f4a7063863853b6db6db6db7e5ab85409260444ee02494e29c538a7a498638a714ea570c718e29db6db6db6f570a8124c084998039e9c53a2744e29d13a278058538a714e29c538a714ea9d13a94c89c638c714e31e70e18eb1c53aa718e89d138c76db6db6dbd5c89b49302227601c6
def Q39 := Q7 W j4 8 0x18e18e18eb40c70c7a6d831c31c31d5818e18e9222921b063863847847847863863a9dc18e18e031c31c31e9860c76db6db6db6f7356820124c0689dc077f1c63d35c31c638c75398638c718f4bf0c76db6db6dbdc9b8049301a26600eadb6dee5bc024980d12b0026e1c61c61c61c61c61c61d4de187187030e30e30e30e30eac187a67861e41c61db6db6db6dbd5a08049301a19277016bb036db6f5682015524c06899c018a98e84784780f0d211e11e11e11d5908f08f08f08f08f01f08f80f80f80f08f4c3423c23c2386db6db6db6f5682015924c0689dc0672ca5f836db6f566e015924c06899c01c297e0e00db6dbdcd5a0805649302670076
def S34 := Q7 W j4 8 0xdb6deadbd240249812b0026d38a7a7b853ca714f22342784f31c53c27a77a138a714e29c53ca714e29e53c27543a138c718f09c538c798f09e23c2784e31db6db6db6f5681ed24c0689d807d69e9e6a758538a75418638c718edb6db6db7ab36f69260344cc0193b6dbd5b77b49301a256004da75a13c2784f09e13c2784f09e23b6db6db6dead047a4980d1330068edb6f566e3d24c06895801369c53d38c29c53ce1d21f44714f29e13c2798e29c538a714e29e538a714f29e13a9fd09c638c784e29e63c4718f09c63b6db6db6deae45024980d13b00efd38a714e29e35e18e29c53a9ec31c638a76db6db6dbd5c2a049301a26600e7
def B49 := Q7 W j4 8 0x460b05900306db6deadbd04024980d1338042538a7a7b853d45c29e45689baa26a858538a77c78638a714e29c53b88c29c53b62cd2b2a5c5070c7a6d8638c7a818538a7147863d31c31e438c76db6db6dbd59b8049301a276022fa714f50f0a714ea930c714e31c53b6db6db6deae24da4980d1330068d950f0a7f9b6db7ab6f37009260344ce00fdb6dbd5c4b749301a256004dd29e6a83898f8b291b0e5478994d70a2cdb6db6db7ab6f009260344cc01c7b6dbd5d1b749301a256004dce19c338670cf4ff0670ce19d5166db6db6dbd5a49b80493026600d0
def I73 := Q7 W j4 8 0x61c61ea7618718798718798718791fa21c61e61c61c61e61c61e41c43c61c61e43c61c61e61e41d55e887187987187223861e61c61e61c61e61e61c0c3cc38c3cc38c3cc38c3cc38c3c878c3d4cc30e3a0c3cc38c3cc38c3cc3cc3eb061e61e21d4518798790790f18790f6db6db6db6f56820124c08868a1c0f170e30f5370c38c38c3aaac30e30e30e30e30e30e061c61c61c61c61c61c61ea5e1871871879636db6db6db7ab3700926044344ee033b52b431b6db7ab6f00926044344ce00e18e18e18e6c0c70c7a97831c31c31cd818e18e2609923b063863847847847863863aa9c18e18e18e9c0c70c7018e18e18e18e18edb6db6db6dee6ad04024981113b8105638c7a958638c718eaa30c718e31c638c718edb6db6db7b937009260444cc01e5b6dbdcb780493022256004d94f523546d29e53d3ed29e9ce94f23744ed31e0be94f29df2698f29de0e94f29dcbe94f29db1e697953e285a9bea69a63cc794e2934c7a65a63c8f91edb6db6db7ab410092603450c04874e14e029c29c29e70e0a70a70a756053863853d47c14e14e14e14e14e14e14ea9b063863853863863a7029c29db6db6db6dbd5a09b8049301a27701d5
def z97 := Q7 W j4 8 0x24e49d13a2784f31c9392724e49c93d2724e89f1392724e49c93a2724e49e9392718e31e1392784f09c938c789e31c93b6db6db6dead04034a49113b00efd3c53853d55c14e14f54f053c53853c53853c53c538923a11c29e29e09ea8e8278c70a70a78a78278c70a70a70a78a70a78a70a70a78a70a78a70a78a7827561a09c31c31e09c29e31c29e29e09e31e11c31e09c31db6db6db6dbd5c8a08049301a2870317a70a70a70a70a70ab829c29c053853853ab029c29d5814e14e14e2aa645031c29c31c29c29c29c29c29d57e0c70c70c70a70a70c76db6db6db6f570a820124c0689dc084ac160b036db6f573e820124c06899c01d29c29c29c29c29c29c29c053d50d54b053863853853853853853aaec18e18e14e14e18edb6db6db6deae44dc024980d13b80c3e8036db6f5722de0124c06899c0196a86827827921a09e09c413c1380d211e09e09d6904f04f04eac82782782782782755ba09e09f2904f04f08f08f08edb6db6db6dead04024a1980d13b80f1e82c559928db6dbd59b804943301a267007f
def s44 := Q7 W j4 8 0x14e14e029c29c29c55ed573063853853853ab8c18e18f4f7063853863863b6db6db6db7ab9136f69260444ee02b94f336db6f5722dded24c08899c019e09eae623211e09e09e09e09e09c423c13c13c13c13c13c13c13c23c23d3bd08f08f08edb6db6db6deae45047a4981113b80c3d3acdb6dbd5c89b8f493022267006781390cab5a04f027813c09c493d027813a59027813a69027813a59027069047813c09d34813c09e04e96409e04ec6409e04f027813c09e04f027567a04f027c5204f027823c11ea8e823c09e04f047823b6db6db6db6deae4504024a198111440180ca0581a058462b2c8a550cdb6db7ab913700928660444f0017513913a13a13c13e1844e44f24b113913d13d138227427c27c27044e44f563113d23913d13d13ed089e89d09f09f09f5844f44e44e44e44e44f44e44e84f84e44f44f44eac7113913d13d13d57c44f44e48e48f04e44f04f04e48e44e48f48e44f48e44f40edb6db6db6dead04024a1981114381cb49c49c89c89c31c49c49c49c49c89c49c49c49c89c49c31c31c31db6db6db6dbe7d5a0804930222770143
def y23 := Q7 W j4 8 0x2b360d034232af6ac988c4300982a3e6c4624846364caf309954b54dd50b068233128db6db6db6deae45bc024981113b80bfd65cdb6dbf2d5b7804930222670067db6deadbc024981092b0026d41cdb6dbd5d1c8b74930222670067ce0ce0cf5030338338338338338338338ac5819c19c19c19c19d5de6db6db6db6f57229e6e0124c09dc052a9fe0db6dbd5c8b7a7804930267006aa74a70a74a74a7760538538d91600a74a70a74a74a7760538538d814e94e84ec6495d13f053a53a13a13a47853853a53853a53853853853853a53853853a53a13abac84e14e94e18e91e18e18e14e94e18e91e84e14e91e18e18e84e18edb6db6db6df76ae45024981114381acd3c53853853853d5fc14f14e14f14f14e24a68470a78278278c70a7827abba09e31c29c29c29c29c29c29e29c29e29c29e29e09d5ce8270c70c70a70c78c78c7a7da09c29e31c31e31e09e31c31c31e09c31db6db6db6dbd5c8a07b49302228702ff
def X44 := Q7 W j4 8 0x29c14e0a70538053829c14e0a72b014e0a74b014e0a72b014e13018e0a7add814e0a7063829c14e0a7053829c14e0a7053ac1c0a7063831ea46063829c18e0c747014e0a7063b6db6db6db6deae4504dc02498111440155d8262181605846118160a8f9b6db6f5722de820124c0889e003069eb660a70a72b029eafe0a7ad5829cac4b0497d143053d5ad5a7567c14e14ef9f063bd8c14e14e14e14e14e14ee2705395814ed9734ccb03143c18e18e14e18f54f54ed51b063d63c14e5a05388dc18e5a063863863863b6db6db6db7ab91370092604450e06534e14f59b053853853abfc18e18f5af063863853b6db6db6db7e5ab37009260444ee02194e29eb2e14e29c53abec31c638a76db6db6dbd59b8049302126600d1a70a70a70a7232b460a70a70a757b831c31ea2e0a70c70c70a76db6db6db6f5723126d24c0889dc04eac232b46230544d58b36db6deae45bcdc024981113c0055cc16543cdb6dbd5c8c4b74930222670077
def Z86 := Q7 W j4 8 0x29c29eb660a70a74a70a74a70a70a74a74275324de8a3909d23c29c29d29d09c29d29c29d29c29c29c29c29d29c29c29d29d09d63e4270a74a70c748f48faed831c31d09c29c29d29d09c31c31d09c31db6db6db6dbf2d5a08049302228702eea714f5af0a714f29c53ca714f26b44784f31c538a794f09c538a714e29e538a714f29e13ac6d09c638c784e29c53ca784f11c63c2718edb6db6db7ab41009260424ec04274e0a72b014e0a7053829c14f5d3029c14e56029c14e0a74b014e0a74b014e0a700a71195cf214063829c18e0a7053829c14e0a7053829d62e053831c18f557031c18e0a7053831db6db6db6db6f57230a820124c088a200ade9c29c29c29c29c29c406c14e18e14e14e14eb13063863855c18e14e14e18edb6db6db6deae44dc024981113b80b1d8460581605802caa99b6db6f573f22820124c0889e002b69cac0a70a74b029c6c0a72a72a7014e14e54e54eec0a72a70a7ae3829c89c89c89eb8622755031c29c29c89c29c29c29ca9c29ca9c29c29c29c29c89d61e2270c70c70c72c70c72c70c70a78d029c31cb1c31c89c89c31db6db6db6dbd5c2a080493022287032aa70a7014e14e14e14e14e6c8f788c0c70a70a70a7585831c31e9c60c70c70a76db6db6db6f57230a8124c0889dc05aa272272270b089c89c89e3de22722722722722722724785091db6db6db6dbd5cfa0804930222770136
def t80 := Q7 W j4 8 0x53829c029c14e014e0a7abf814e0a72b014e0a7053d7cc0a7053829cac053829c6cafd814f5e7031c14e0a7053829d65e053831c18e4e029c18e0c7063b6db6db6db6dead04dc03da49811144013255ec460995ef36db6deadbd0403da4981113c004a53c5385395814e14f5f3053c53853853c53c53eb029e29c29e29c29e29e4f68470a78a782753209e31c29c29e09c29c29c29e29c29e29c29c29e29c29c29e09d6568270c70c70a78a70c78c78270a78c70a78278c70c70c78270c76db6db6db6f571a820124c088a1c0d169c29c29c29e5814e14f5ef053ac9c18e18e14e18edb6db6db6deae34dc024981113b8089c31b6db7ab8d6f009260444ce00c504f5e7213832c84f88e84e96413e23a13b1884f04f577413a13e13a13e13a13a13e23c13a13a13a13e13a13a13a13c13a13e13a13e13a13a13a13e13a13e13a23a23c13c23a13e23a23e23a23c13e23a23a13a13e03b6db6db6db7ab411f0092604450e0639181655cc46118db6db7ab41371f009260444f0013114f5df575d5cb453d6fd5b7453d61d14f583453b58da093ba2968a77d7aadeab3a31e0ce8a78a77d1a31dece8a7785a29db868a76b229e29dcc68a76dda29db3669b9646289a31c8968a76b231eab6a9faa4e8c78c71b5a29c4768c70f3a31e31e31e23db6db6db6dbd5c8a080493022297038d
def X71 := Q7 W j4 8 0x14e14e14e14e14e14e029c29c29c1c0a7832b16a23829c29c29ca1c29ca1c29db6db6db6dbd5b7a7a08049302770169e71ce39c738e71cf39cb39672ce59e33e7073ca4d29cb3c6794e39e3396758eb1cb3cc758e39da3967d0eb4b4a76db6db6dbd5a7a080493028601cc94f5df253ad894f6131539d87604a7ac3929d29df6eb05ac0e941a2a648f4a74a77d38b1ca9dac2a76b0a9ca9d29d29ca9ca9db3e69d968e28b929db42c76d0b1cb1cb1d23d29c47e2c72c748f2c728f6db6db6db6fbb56820124c088a5c0bba9c14f5b3029c14e0a700a70538053829e2c053829c6c053829c26453d60f029c14e0a7053829c14e0a75a1814e0c7063829c18e0c717014e0a76db6db6db6dbeed5a09b80493022288024ab04c832b360164181606db6dbeed5b7a08049302227800b0827413909c84e104e427213a58427213909cac213909d04e8278d084e4272138d8427213909c84e427213acec4272138b8427413911d04e447213b6db6db6db6df76ad04024a398111440128c4e44e84e84f04f86113913b1844e44e44e84f84f84e089c89cac227a47227a27a27da113d13a13e13e13bb089e89c89c89c89c89c89d09f09c89e89e89d66e227227a27a276e113d13923923c13913c13a23923913923d23913d23913d03b6db6db6db7ab4100928e604450e06c514f5ff253b58d608a7ac1a29e29ebee8a7cc793fb11e31f09f09f09f09ebd6c27cc74a74a78a78a74a74a74a7ca74a7ca7c27599b09d31d31d31e31d31d31f31d31f31d31f31d31e31f09f21db6db6db6dbd5a0807b49302229702d1
def u64 := Q7 W j4 8 0x5826406c160995a3058db6db7ab896f41009260444f0015d09d09c2c427427ad1a0c805909d09d09d09d09d09d09d09d09d11d09d09db6db6db6dbd5c4b7a0493022277015d93832c24f0fb093d8cc24e24ea60938d960f57ed62f25824ea656ed47f567d463093893893a5824e24e563eec24e24e24e24ea6093d8ac24e24e24eda3093ad4c24e9a0a38a38a396824f6270a38938dbc24b07ac28e24e24f20edb6db6db6deadbd04024981114381a0c9c49eb361271271271271271471476db6db6db6fc356de0124c0889dc0396cac99b6db6f5746de820124c0889e001e227907907a29889c89c89c89c89e41c89c89c89c89ca1c89db6db6db6dbd5a08049302a22277012ec38c3d13c48e50e30e48e48e48e48e30e48e48e48e48e48edb6db6db6dead0402498110a93b8096e70670670e70e700ce0ce1ce0ce0ce0ce0ce0cf0e563d44b033833c382e2f019c39c29c29c19c19c19c19c29ec3e0670e70670670c70c70670670670670c74c70670e70670674875a7829db6db6db6dbd5a7a09b80493028702c3
def H33 := Q7 W j4 8 0xa714e69c538a714f29c5392724e49e638a714e49c538a714e29cd38a714e49d6de24e31c63c2714e29c63cc718e49c938c76db6db6dbd5a08749302227601ecd3d95d6530b09abfeadfa906adba8f61a7b27ac966b2c8e1a75b25368aba0ee1a7b21ac6e1a75b1f7e7b7869c69c69c69c69d6c1a77159b9e6d39a7e5b58a3e1c71c71c71a71b9871ec465d2c361a717d849e0f78266083a61e61db6db6db6dbd5a09b804930222970344a7ad9829c29c29c29e2c0a70a7127127127127b19829c29c49c29c29c29c29c29c29c69c29c29c49d6ce1270a70c71c70c71c70c70c71c70a70a70c70c71271270c76db6db6db6fc3566e0124c088a1c09fa9c29c29ca9c29c29ca9c29c29c49c49c29c49c29c29c49c29c29c29c29c29c29c29c29c49d6c61270a70c72271c70a70c71c70a70a72270c71271270c76db6db6db6fc2826e0124c088a1c09629c14e0a70538053829eba6053829c14e0a7053d6ac0a7053829c6c05384cb1f814e0a7063829c14e0a7053829c14eb5f029c18e0a7063831c5c053829c18edb6db6db6db7ab8941370092604451004e34e14e14e94e94e029eb568b29460a74274270a74274270a7427b1d829d29c29c29c29c29c29c29c29d29c29d29d09d6b64270c70c70a70c70c70a74a70c74c74c75e053a53863a13a13863b6db6db6db7ab89413692604450e0591a734ea9d53ca7d62a794baa3ca7a4f89d539a734e69cd3aa754f49d6aea4e71ce3ca738e71d53ec738f31e93d876db6db6dbd5c4a049302228601cd93849c24e127012709382c093c0cad3a8ce81963f58ec127093849c24e1272b024e127093849c24e1270a3849c24e1470a3d87c1276db6db6db6dbd5b7a09b804930222880224
def t41 := Q7 W j4 5 0x59bd65b585d603578d4bb4b0d2b7457d09b3fbcfc33dccf1f3c3ce8339acdd336acd472e1c527125c44f0e9c377094c1f304fc10b01dc03336db6db6dead040249811153011069ecaeb298253d77c94ed6253a53a53d21c34e94f09759ad6674a8d15b247c1fc34e94e91e34eb60d3b5834e34e34e34ee67253a53b50cb83148c94ed60e3d98c38e38e38e34e94e91e13b2478c78c7b6db6db6db7e1ab410092604452e05d513889c209d04e827113889d2c113889c44f26089c44e22711394a227413a09cac113889c44e227113889d6f6113889c3c113a09c48e247113b6db6db6db6df86ad04024a41811144012144e44e84e84f04f86113913ca7c44e44f44f44e089d09c89c89c6c227a47227a27a27da113d13a13e13e13eb089e89c89c89c89c89e89c89d09c89e89e89d6ee227227a27a275e113d13923923c13913c13c13923913923d23913d23913d03b6db6db6db7ab41009290604450e06cd871873871871871879871872872871879871871871873073071871873871871879075b98a1c61ce1c61c61ce1c61c61c61e61c61c61c61c61c61ce1c61ce1c61ce1c61ce1c61e61e61ecbe18738728755061ce1cc1cc3c61ce1db6db6db6dbd5a08049302220287033d
def X : List (List (List (N7 × Nat))) := [[Y56, n27, r57, p88, o52, D53, T34, U48, M65, W95, u17, g30, A50, m29, O89, l59],
 [W45, G12, x66, r88, s40, K32, G38, a36, n93, U32, a87, x35, q22, x83, K91, k78],
 [F54, q61, j26, K26, H30, X40, M45, Z91, u62, U68, o23, q65, U67, w66, d48, C47],
 [d49, N58, W19, N12, c92, y95, n92, y60, r70, b23, q45, p56, m47, s38, y45, P46],
 [W11, u49, m35, X27, D26, j12, h48, o17, Y12, S10, q60, I92, U81, F12, h27, T80],
 [C46, n76, a39, l16, G68, q29, b93, v52, X38, g82, e79, m23, R22, N78, p94, K71],
 [R43, G84, l77, m19, M66, I29, z87, i40, N49, b20, E75, L79, I44, a62, v42, Z26],
 [s42, A70, A80, P27, k83, z28, G58, V97, P14, y62, P29, o88, R72, r28, y67, E25],
 [u28, b62, k94, T10, l80, Q95, V89, N38, i25, S99, j10, E29, m82, a96, Z28, r83],
 [e26, f45, n68, A17, B47, r78, Y36, Z81, n96, J91, k38, F49, D73, d10, a67, i60],
 [P31, Q97, A85, Q81, e72, D84, Q39, S34, B49, I73, z97, s44, y23, X44, Z86, t80],
 [X71, u64, H33, t41]]
def P5 : List (List (List N7)) := z8 X
def P : N7 × Nat → Bool := Y6 T P5 V3
set_option maxHeartbeats 0 in
theorem Z88 : Y56.all P ∧ n27.all P ∧ r57.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g9 : p88.all P ∧ o52.all P ∧ D53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X0 : T34.all P ∧ U48.all P ∧ M65.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x4 : W95.all P ∧ u17.all P ∧ g30.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z16 : A50.all P ∧ m29.all P ∧ O89.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem h90 : l59.all P ∧ W45.all P ∧ G12.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem V13 : x66.all P ∧ r88.all P ∧ s40.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem v92 : K32.all P ∧ G38.all P ∧ a36.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r16 : n93.all P ∧ U32.all P ∧ a87.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I77 : x35.all P ∧ q22.all P ∧ x83.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I15 : K91.all P ∧ k78.all P ∧ F54.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem u91 : q61.all P ∧ j26.all P ∧ K26.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m65 : H30.all P ∧ X40.all P ∧ M45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem W57 : Z91.all P ∧ u62.all P ∧ U68.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F64 : o23.all P ∧ q65.all P ∧ U67.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T75 : w66.all P ∧ d48.all P ∧ C47.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S94 : d49.all P ∧ N58.all P ∧ W19.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem u92 : N12.all P ∧ c92.all P ∧ y95.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem w56 : n92.all P ∧ y60.all P ∧ r70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem G16 : b23.all P ∧ q45.all P ∧ p56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem h62 : m47.all P ∧ s38.all P ∧ y45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O47 : P46.all P ∧ W11.all P ∧ u49.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K39 : m35.all P ∧ X27.all P ∧ D26.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k54 : j12.all P ∧ h48.all P ∧ o17.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m86 : Y12.all P ∧ S10.all P ∧ q60.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d21 : I92.all P ∧ U81.all P ∧ F12.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E49 : h27.all P ∧ T80.all P ∧ C46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m15 : n76.all P ∧ a39.all P ∧ l16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f74 : G68.all P ∧ q29.all P ∧ b93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n58 : v52.all P ∧ X38.all P ∧ g82.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z83 : e79.all P ∧ m23.all P ∧ R22.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem G17 : N78.all P ∧ p94.all P ∧ K71.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A67 : R43.all P ∧ G84.all P ∧ l77.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y43 : m19.all P ∧ M66.all P ∧ I29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O60 : z87.all P ∧ i40.all P ∧ N49.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o48 : b20.all P ∧ E75.all P ∧ L79.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d28 : I44.all P ∧ a62.all P ∧ v42.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m58 : Z26.all P ∧ s42.all P ∧ A70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K51 : A80.all P ∧ P27.all P ∧ k83.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T13 : z28.all P ∧ G58.all P ∧ V97.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J95 : P14.all P ∧ y62.all P ∧ P29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H56 : o88.all P ∧ R72.all P ∧ r28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z94 : y67.all P ∧ E25.all P ∧ u28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a16 : b62.all P ∧ k94.all P ∧ T10.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z78 : l80.all P ∧ Q95.all P ∧ V89.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z46 : N38.all P ∧ i25.all P ∧ S99.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o80 : j10.all P ∧ E29.all P ∧ m82.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43 : a96.all P ∧ Z28.all P ∧ r83.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l76 : e26.all P ∧ f45.all P ∧ n68.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T81 : A17.all P ∧ B47.all P ∧ r78.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y32 : Y36.all P ∧ Z81.all P ∧ n96.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K49 : J91.all P ∧ k38.all P ∧ F49.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F53 : D73.all P ∧ d10.all P ∧ a67.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem c75 : i60.all P ∧ P31.all P ∧ Q97.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B28 : A85.all P ∧ Q81.all P ∧ e72.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F92 : D84.all P ∧ Q39.all P ∧ S34.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y40 : B49.all P ∧ I73.all P ∧ z97.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S43 : s44.all P ∧ y23.all P ∧ X44.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem G44 : Z86.all P ∧ t80.all P ∧ X71.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem P12 : u64.all P ∧ H33.all P ∧ t41.all P := by decide +kernel
theorem W3 : X.all (fun X0 => X0.all (fun g9 => g9.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Z88, g9, X0, x4, Z16, h90, V13, v92, r16, I77, I15, u91, m65, W57, F64, T75, S94, u92, w56, G16, h62, O47, K39, k54, m86, d21, E49, m15, f74, n58, z83, G17, A67, Y43, O60, o48, d28, m58, K51, T13, J95, H56, z94, a16, z78, Z46, o80, s43, l76, T81, y32, K49, F53, c75, B28, F92, Y40, S43, G44, P12]
def w9 : Nat := 0x59ccd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem k8 : e9 (mkD T) ((J5 X).map Prod.fst) ((V6 B).filter (fun k => Nat.ble k.2.2 d5)) w9 = true := by decide +kernel
theorem W35 (C : PEqualNP.CircuitLowerBounds.Circuit) (m8 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 12) (l3 : PEqualNP.NotBracket.notCount C ≤ 2)
  (S0 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (17578670846072564483 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 V96 T B d5 (by decide +kernel) (by decide +kernel) (by decide +kernel) X P5 rfl V3 W3 w9 k8
  C m8 hs l3 S0
end U
end PEqualNP.Outside.L_meta_135916_aux
theorem PEqualNP.Outside.L_meta_135916 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17578670846072564483 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, m8, _, W5, hnot, S0⟩
  exact PEqualNP.Outside.L_meta_135916_aux.U.W35 C m8 (Nat.le_of_eq W5) hnot S0
