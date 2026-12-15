import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135913_aux
namespace t4
def R9 (c u v : Bool) : Bool := cond c (u || v) (u && v)
def B8 : Bool → Nat
 | true => 1
 | false => 0
theorem P6 (c u v : Bool) : R9 c u v = R9 c v u := by
 cases c <;> cases u <;> cases v <;> rfl
theorem j85 {c u g7 v : Bool} (h : R9 c u v ≠ R9 c g7 v) :
  R9 c u v = u ∧ R9 c g7 v = g7 ∧ v = !c := by
 cases c <;> cases u <;> cases g7 <;> cases v <;> simp_all [R9]
theorem m21 {c u v g7 y5 : Bool} (h1 : R9 c u v = true) (h2 : R9 c g7 y5 = false) :
  (u = true ∧ g7 = false) ∨ (v = true ∧ y5 = false) := by
 cases c <;> cases u <;> cases v <;> cases g7 <;> cases y5 <;> simp_all [R9]
theorem o5 {u v : Bool} (h : u ≠ v) : (!u) ≠ (!v) := by
 cases u <;> cases v <;> simp_all
def k9 {W : Type} [DecidableEq W] (k : Bool) (w : W) (X : Finset W) : Finset W := cond k X (X.erase w)
theorem I2 {W : Type} [DecidableEq W] {k : Bool} {w v : W} {X : Finset W} :
  v ∈ k9 k w X ↔ v ∈ X ∧ (v = w → k = true) := by
 cases k
 ·simp only [k9, Bool.cond_false, Finset.mem_erase]
  constructor
  ·rintro ⟨h1, h2⟩
   exact ⟨h2, fun h => absurd h h1⟩
  ·rintro ⟨h1, h2⟩
   exact ⟨fun h => Bool.false_ne_true (h2 h), h1⟩
 ·simp [k9]
theorem r8 {W : Type} [DecidableEq W] (k : Bool) {w : W} {X : Finset W} (h : w ∈ X) :
  (k9 k w X).card + 1 = X.card + B8 k := by
 cases k
 ·simp only [k9, Bool.cond_false, B8, Finset.card_erase_add_one h, Nat.add_zero]
 ·simp only [k9, Bool.cond_true, B8]
theorem P4 {W : Type} [DecidableEq W] (X : Finset W) (w : W) : X.card ≤ (X.erase w).card + 1 := by
 by_cases h : w ∈ X
 ·exact (Finset.card_erase_add_one h).ge
 ·rw [Finset.erase_eq_of_notMem h]
  omega
section l33
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (J2 : P → Bool)
def Z1 (S : Finset W) (w : W) (x q : P) : Prop :=
 J2 x ≠ J2 q ∧ ev w x ≠ ev w q ∧ ∀ v ∈ S, v ≠ w → ev v x = ev v q
def z2 (S : Finset W) (w : W) (x : P) : Prop := ∃ q, Z1 ev J2 S w x q
def Y4 (S : Finset W) (i j : W) : Prop :=
  i ≠ j ∧ ∃ x y, z2 ev J2 S i x ∧ z2 ev J2 S j x ∧ z2 ev J2 S i y ∧ z2 ev J2 S j y ∧
    (ev i x ≠ ev i y ∨ ev j x ≠ ev j y)
def M9 (S : Finset W) (w : W) : Prop :=
 ∃ x y, z2 ev J2 S w x ∧ z2 ev J2 S w y ∧ J2 x = J2 y ∧ ev w x ≠ ev w y
def L3 (S C : Finset W) (β : Bool) : Prop :=
 C ⊆ S ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Y4 ev J2 S i j) ∧ (β = true → ∀ i ∈ C, M9 ev J2 S i)
def Sep (S : Finset W) : Prop := ∀ x q, J2 x ≠ J2 q → ∃ w ∈ S, ev w x ≠ ev w q
def U7 (ok : W → Prop) (S S' : Finset W) : Prop :=
 ∃ a z k, a ∈ S ∧ z ∉ S ∧ ok z ∧ (∀ x, ev z x = !ev a x) ∧ S' = insert z (k9 k a S)
def z6 (ok : W → Prop) (S S' : Finset W) : Prop :=
  ∃ a d g c W2 g9, a ∈ S ∧ d ∈ S ∧ a ≠ d ∧ g ∉ S ∧ ok g ∧ (∀ x, ev g x = R9 c (ev a x) (ev d x)) ∧
    S' = insert g (k9 g9 d (k9 W2 a S))
def Closed (ok : W → Prop) (H7 : W) (Q : Finset W → Nat → Nat → Prop) : Prop :=
  (∀ b t, Q {H7} b t) ∧ (∀ S S' b t, U7 ev ok S S' → Q S' b t → Q S b (t + 1)) ∧
    (∀ S S' b t, z6 ev ok S S' → Q S' b t → Q S (b + 1) t)
def O0 (ok : W → Prop) (H7 : W) (S : Finset W) (b t : Nat) : Prop :=
 ∀ Q, Closed ev ok H7 Q → Q S b t
def B0 (S S' : Finset W) (w w' : W) : Prop :=
  (∀ x, z2 ev J2 S w x → z2 ev J2 S' w' x) ∧
    (∀ x y, z2 ev J2 S w x → z2 ev J2 S w y → ev w x ≠ ev w y → ev w' x ≠ ev w' y)
theorem q6 {S S' : Finset W} {i j i' Z3 : W} (h : Y4 ev J2 S i j) (hi : B0 ev J2 S S' i i')
  (hj : B0 ev J2 S S' j Z3) (B3 : i' ≠ Z3) : Y4 ev J2 S' i' Z3 := by
 obtain ⟨-, x, y, h1, h2, m0, X9, h5⟩ := h
 refine ⟨B3, x, y, hi.1 x h1, hj.1 x h2, hi.1 y m0, hj.1 y X9, ?_⟩
 rcases h5 with h5 | h5
 ·exact Or.inl (hi.2 x y h1 m0 h5)
 ·exact Or.inr (hj.2 x y h2 X9 h5)
theorem A76 {S : Finset W} {i j : W} (h : Y4 ev J2 S i j) : Y4 ev J2 S j i := by
 obtain ⟨B3, x, y, h1, h2, m0, X9, h5⟩ := h
 exact ⟨Ne.symm B3, x, y, h2, h1, X9, m0, h5.symm⟩
theorem G6 {S S' : Finset W} {w w' : W} (h : M9 ev J2 S w) (hw : B0 ev J2 S S' w w') :
  M9 ev J2 S' w' := by
 obtain ⟨x, y, h1, h2, m0, X9⟩ := h
 exact ⟨x, y, hw.1 x h1, hw.1 y h2, m0, hw.2 x y h1 h2 X9⟩
theorem d2 {S S' C D : Finset W} {β : Bool} (h : L3 ev J2 S C β) (hD : D ⊆ C)
  (k3 : ∀ w ∈ D, w ∈ S' ∧ B0 ev J2 S S' w w) : L3 ev J2 S' D β := by
 refine ⟨fun w hw => (k3 w hw).1, fun i hi j hj hij => ?_, fun hb i hi => ?_⟩
 ·exact q6 ev J2 (h.2.1 i (hD hi) j (hD hj) hij) (k3 i hi).2 (k3 j hj).2 hij
 ·exact G6 ev J2 (h.2.2 hb i (hD hi)) (k3 i hi).2
theorem m2 {S S' C D : Finset W} {β : Bool} {e g : W} (h : L3 ev J2 S C β) (hD : D ⊆ C)
  (k3 : ∀ w ∈ D, w ∈ S' ∧ B0 ev J2 S S' w w) (he : e ∈ C) (T90 : e ∉ D) (hg : g ∈ S')
  (x9 : g ∉ D) (J4 : B0 ev J2 S S' e g) : L3 ev J2 S' (insert g D) β := by
 refine ⟨?_, ?_, ?_⟩
 ·intro w hw
  rcases Finset.mem_insert.1 hw with h1 | hw
  ·exact h1 ▸ hg
  ·exact (k3 w hw).1
 ·intro i W57 j x73 hij
  rcases Finset.mem_insert.1 W57 with h1 | hi <;> rcases Finset.mem_insert.1 x73 with h2 | hj
  ·exact absurd (h1.trans h2.symm) hij
  ·rw [h1] at hij ⊢
   exact q6 ev J2 (h.2.1 e he j (hD hj) (fun m0 => T90 (m0 ▸ hj))) J4 (k3 j hj).2 hij
  ·rw [h2] at hij ⊢
   exact q6 ev J2 (h.2.1 i (hD hi) e he (fun m0 => T90 (m0 ▸ hi))) (k3 i hi).2 J4 hij
  ·exact q6 ev J2 (h.2.1 i (hD hi) j (hD hj) hij) (k3 i hi).2 (k3 j hj).2 hij
 ·intro hb i hi
  rcases Finset.mem_insert.1 hi with h1 | hi
  ·subst h1
   exact G6 ev J2 (h.2.2 hb e he) J4
  ·exact G6 ev J2 (h.2.2 hb i (hD hi)) (k3 i hi).2
theorem x48 {S S' : Finset W} {a d g u : W} {c : Bool}
  (hg : ∀ x, ev g x = R9 c (ev a x) (ev d x)) (X1 : ∀ v ∈ S', v ≠ g → v ∈ S)
  (ha : a ∈ S) (hd : d ∈ S) (n5 : u ≠ a) (x22 : u ≠ d) : B0 ev J2 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, m0⟩ => ⟨q, h1, h2, fun v hv L8 => ?_⟩, fun x y _ _ h => h⟩
 by_cases a5 : v = g
 ·subst a5
  rw [hg, hg, m0 a ha (Ne.symm n5), m0 d hd (Ne.symm x22)]
 ·exact m0 v (X1 v hv a5) L8
theorem g5 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = R9 c (ev a x) (ev d x)) (hd : d ∈ S) (L4 : d ≠ a)
  (X1 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (Q4 : Sep ev J2 S') :
  ∀ x q, Z1 ev J2 S a x q → Z1 ev J2 S' g x q ∧ ev g x = ev a x ∧ ev g q = ev a q ∧ ev d x = !c := by
 intro x q ⟨h1, h2, m0⟩
 have y6 : ev d x = ev d q := m0 d hd L4
 have Q5 : ev g x ≠ ev g q := by
  obtain ⟨w, hw, B3⟩ := Q4 x q h1
  by_cases s8 : w = g
  ·exact s8 ▸ B3
  ·exact absurd (m0 w (X1 w hw s8).1 (X1 w hw s8).2) B3
 rw [hg, hg, y6] at Q5
 obtain ⟨e1, e2, O7⟩ := j85 Q5
 refine ⟨⟨h1, ?_, fun v hv a5 => m0 v (X1 v hv a5).1 (X1 v hv a5).2⟩, ?_, ?_, ?_⟩
 ·rw [hg, hg, y6]; exact Q5
 ·rw [hg, y6]; exact e1
 ·rw [hg]; exact e2
 ·rw [y6]; exact O7
theorem D7 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = R9 c (ev a x) (ev d x)) (hd : d ∈ S) (L4 : d ≠ a)
  (X1 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a) (Q4 : Sep ev J2 S') : B0 ev J2 S S' a g := by
 have H := g5 ev J2 hg hd L4 X1 Q4
 refine ⟨fun x ⟨q, hq⟩ => ⟨q, (H x q hq).1⟩, fun x y ⟨q, hq⟩ ⟨r, e6⟩ B3 => ?_⟩
 rw [(H x q hq).2.1, (H y r e6).2.1]
 exact B3
theorem y41 {S S' : Finset W} {a d g : W} {c : Bool}
  (hg : ∀ x, ev g x = R9 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (s7 : a ≠ d)
  (X1 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a ∧ v ≠ d) (Q4 : Sep ev J2 S') : ¬ Y4 ev J2 S a d := by
 have X63 := g5 ev J2 hg hd (Ne.symm s7) (fun v hv a5 => ⟨(X1 v hv a5).1, (X1 v hv a5).2.1⟩) Q4
 have hg' : ∀ x, ev g x = R9 c (ev d x) (ev a x) := fun x => by rw [hg, P6]
 have S25 := g5 ev J2 hg' ha s7 (fun v hv a5 => ⟨(X1 v hv a5).1, (X1 v hv a5).2.2⟩) Q4
 rintro ⟨-, x, y, ⟨o4, s1⟩, ⟨o6, s2⟩, ⟨V8, y1⟩, ⟨y81, w3⟩, h5⟩
 have e1 := (X63 x o4 s1).2.2.2
 have e2 := (S25 x o6 s2).2.2.2
 have O7 := (X63 y V8 y1).2.2.2
 have U8 := (S25 y y81 w3).2.2.2
 rcases h5 with h5 | h5
 ·exact h5 (e2.trans U8.symm)
 ·exact h5 (e1.trans O7.symm)
theorem L40 {S S' : Finset W} {a z u : W} (X5 : ∀ x, ev z x = !ev a x)
  (X1 : ∀ v ∈ S', v ≠ z → v ∈ S) (ha : a ∈ S) (n5 : u ≠ a) : B0 ev J2 S S' u u := by
 refine ⟨fun x ⟨q, h1, h2, m0⟩ => ⟨q, h1, h2, fun v hv L8 => ?_⟩, fun x y _ _ h => h⟩
 by_cases O5 : v = z
 ·subst O5
  rw [X5, X5, m0 a ha (Ne.symm n5)]
 ·exact m0 v (X1 v hv O5) L8
theorem W34 {S S' : Finset W} {a z : W} (X5 : ∀ x, ev z x = !ev a x)
  (X1 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a) : B0 ev J2 S S' a z := by
 refine ⟨fun x ⟨q, h1, h2, m0⟩ => ⟨q, h1, ?_, fun v hv O5 => m0 v (X1 v hv O5).1 (X1 v hv O5).2⟩,
  fun x y _ _ h => ?_⟩
 ·rw [X5, X5]; exact o5 h2
 ·rw [X5, X5]; exact o5 h
theorem T63 {S S' C : Finset W} {a d g : W} {c W2 g9 β : Bool}
  (hg : ∀ x, ev g x = R9 c (ev a x) (ev d x)) (ha : a ∈ S) (hd : d ∈ S) (s7 : a ≠ d) (m6 : g ∉ S)
  (T9 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ (v = a → W2 = true) ∧ (v = d → g9 = true))
  (A9 : ∀ v ∈ S, v ≠ a → v ≠ d → v ∈ S') (u9 : g ∈ S')
  (Q4 : Sep ev J2 S') (hC : L3 ev J2 S C β) :
  ∃ C', L3 ev J2 S' C' β ∧ C.card ≤ C'.card + B8 W2 + B8 g9 := by
 have Z0 : (C.erase a).erase d ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
 have x9 : g ∉ (C.erase a).erase d := fun h => m6 (hC.1 (Z0 h))
 have tail : ∀ w ∈ (C.erase a).erase d, w ∈ S' ∧ B0 ev J2 S S' w w := by
  intro w hw
  obtain ⟨w97, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨E4, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨A9 w (hC.1 hw) E4 w97, x48 ev J2 hg (fun v hv a5 => (T9 v hv a5).1) ha hd E4 w97⟩
 have hg' : ∀ x, ev g x = R9 c (ev d x) (ev a x) := fun x => by rw [hg, P6]
 have X61 := P4 (C.erase a) d
 have N31 := P4 C a
 have g4 := Finset.card_insert_of_notMem x9
 have t84 : a ∉ (C.erase a).erase d := fun h => Finset.notMem_erase a C (Finset.mem_of_mem_erase h)
 have j12 : d ∉ (C.erase a).erase d := Finset.notMem_erase d _
 cases W2 <;> cases g9
 ·have E5 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv a5 =>
   ⟨(T9 v hv a5).1, fun h => Bool.false_ne_true ((T9 v hv a5).2.1 h)⟩
  have f4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv a5 =>
   ⟨(T9 v hv a5).1, fun h => Bool.false_ne_true ((T9 v hv a5).2.2 h)⟩
  have M7 := D7 ev J2 hg hd (Ne.symm s7) E5 Q4
  have TD := D7 ev J2 hg' ha s7 f4 Q4
  by_cases w7 : a ∈ C
  ·have J6 : d ∉ C := fun J6 => y41 ev J2 hg ha hd s7
    (fun v hv a5 => ⟨(E5 v hv a5).1, (E5 v hv a5).2, (f4 v hv a5).2⟩) Q4 (hC.2.1 a w7 d J6 s7)
   refine ⟨_, m2 ev J2 hC Z0 tail w7 t84 u9 x9 M7, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => J6 (Finset.mem_of_mem_erase h))] at g4 ⊢
   simp only [B8]
   omega
  ·by_cases J6 : d ∈ C
   ·refine ⟨_, m2 ev J2 hC Z0 tail J6 j12 u9 x9 TD, ?_⟩
    rw [Finset.erase_eq_of_notMem w7] at g4 X61 ⊢
    simp only [B8]
    omega
   ·refine ⟨_, d2 ev J2 hC Z0 tail, ?_⟩
    rw [Finset.erase_eq_of_notMem w7, Finset.erase_eq_of_notMem J6]
    simp only [B8]
    omega
 ·have E5 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ a := fun v hv a5 =>
   ⟨(T9 v hv a5).1, fun h => Bool.false_ne_true ((T9 v hv a5).2.1 h)⟩
  have M7 := D7 ev J2 hg hd (Ne.symm s7) E5 Q4
  by_cases w7 : a ∈ C
  ·refine ⟨_, m2 ev J2 hC Z0 tail w7 t84 u9 x9 M7, ?_⟩
   simp only [B8]
   omega
  ·refine ⟨_, d2 ev J2 hC Z0 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem w7] at X61 ⊢
   simp only [B8]
   omega
 ·have f4 : ∀ v ∈ S', v ≠ g → v ∈ S ∧ v ≠ d := fun v hv a5 =>
   ⟨(T9 v hv a5).1, fun h => Bool.false_ne_true ((T9 v hv a5).2.2 h)⟩
  have TD := D7 ev J2 hg' ha s7 f4 Q4
  by_cases J6 : d ∈ C
  ·refine ⟨_, m2 ev J2 hC Z0 tail J6 j12 u9 x9 TD, ?_⟩
   simp only [B8]
   omega
  ·refine ⟨_, d2 ev J2 hC Z0 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem (fun h => J6 (Finset.mem_of_mem_erase h))]
   simp only [B8]
   omega
 ·refine ⟨_, d2 ev J2 hC Z0 tail, ?_⟩
  simp only [B8]
  omega
theorem m12 {S S' C : Finset W} {a z : W} {k β : Bool}
  (X5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) (z5 : z ∉ S)
  (T9 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ (v = a → k = true))
  (A9 : ∀ v ∈ S, v ≠ a → v ∈ S') (C10 : z ∈ S') (hC : L3 ev J2 S C β) :
  ∃ C', L3 ev J2 S' C' β ∧ C.card ≤ C'.card + B8 k := by
 have Z0 : C.erase a ⊆ C := Finset.erase_subset _ _
 have g93 : z ∉ C.erase a := fun h => z5 (hC.1 (Z0 h))
 have tail : ∀ w ∈ C.erase a, w ∈ S' ∧ B0 ev J2 S S' w w := by
  intro w hw
  obtain ⟨E4, hw⟩ := Finset.mem_erase.1 hw
  exact ⟨A9 w (hC.1 hw) E4, L40 ev J2 X5 (fun v hv O5 => (T9 v hv O5).1) ha E4⟩
 have N31 := P4 C a
 have g4 := Finset.card_insert_of_notMem g93
 cases k
 ·have E5 : ∀ v ∈ S', v ≠ z → v ∈ S ∧ v ≠ a := fun v hv O5 =>
   ⟨(T9 v hv O5).1, fun h => Bool.false_ne_true ((T9 v hv O5).2 h)⟩
  by_cases w7 : a ∈ C
  ·refine ⟨_, m2 ev J2 hC Z0 tail w7 (Finset.notMem_erase a C) C10 g93
    (W34 ev J2 X5 E5), ?_⟩
   simp only [B8]
   omega
  ·refine ⟨_, d2 ev J2 hC Z0 tail, ?_⟩
   rw [Finset.erase_eq_of_notMem w7]
   simp only [B8]
   omega
 ·refine ⟨_, d2 ev J2 hC Z0 tail, ?_⟩
  simp only [B8]
  omega
def Bound (S : Finset W) (b : Nat) : Prop :=
 Sep ev J2 S ∧ ∀ C β, L3 ev J2 S C β → S.card + C.card + B8 β ≤ b + 2
theorem N66 (H7 : W) (w5 : ∀ x, ev H7 x = J2 x) (b : Nat) : Bound ev J2 {H7} b := by
 refine ⟨fun x q r5 => ⟨H7, Finset.mem_singleton_self _, by rw [w5, w5]; exact r5⟩, fun C β hC => ?_⟩
 have h1 : C.card ≤ 1 := by
  have := Finset.card_le_card hC.1
  rwa [Finset.card_singleton] at this
 rw [Finset.card_singleton]
 cases β
 ·simp only [B8]
  omega
 ·have C9 : C = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]
   intro i hi
   have P78 := Finset.mem_singleton.1 (hC.1 hi)
   obtain ⟨x, y, -, -, l2, B3⟩ := hC.2.2 rfl i hi
   rw [P78, w5, w5] at B3
   exact B3 l2
  subst C9
  simp only [B8, Finset.card_empty]
  omega
theorem e54 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : U7 ev ok S S')
    (h : Bound ev J2 S' b) : Bound ev J2 S b := by
  obtain ⟨a, z, k, ha, z5, -, X5, rfl⟩ := hs
  obtain ⟨Q4, S8⟩ := h
  have s74 : z ∉ k9 k a S := fun h => z5 (I2.1 h).1
  have w0 := Finset.card_insert_of_notMem s74
  have R8 := r8 k ha
  refine ⟨fun x q r5 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, B3⟩ := Q4 x q r5
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      exact ⟨a, ha, fun h2 => B3 (by rw [X5, X5, h2])⟩
    · exact ⟨w, (I2.1 hw).1, B3⟩
  · obtain ⟨C', p4, hle⟩ := m12 ev J2 X5 ha z5
      (fun v hv O5 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 O5
        · exact I2.1 hv)
      (fun v hv H5 => Finset.mem_insert_of_mem (I2.2 ⟨hv, fun h => absurd h H5⟩))
      (Finset.mem_insert_self _ _) hC
    have := S8 C' β p4
    omega
theorem y29 (ok : W → Prop) {S S' : Finset W} {b : Nat} (hs : z6 ev ok S S')
    (h : Bound ev J2 S' b) : Bound ev J2 S (b + 1) := by
  obtain ⟨a, d, g, c, W2, g9, ha, hd, s7, m6, -, hg, rfl⟩ := hs
  obtain ⟨Q4, S8⟩ := h
  have hd' : d ∈ k9 W2 a S := I2.2 ⟨hd, fun h => absurd h (Ne.symm s7)⟩
  have T25 : g ∉ k9 g9 d (k9 W2 a S) := fun h => m6 (I2.1 (I2.1 h).1).1
  have w0 := Finset.card_insert_of_notMem T25
  have R8 := r8 g9 hd'
  have M20 := r8 W2 ha
  refine ⟨fun x q r5 => ?_, fun C β hC => ?_⟩
  · obtain ⟨w, hw, B3⟩ := Q4 x q r5
    rcases Finset.mem_insert.1 hw with h1 | hw
    · subst h1
      by_cases e1 : ev a x = ev a q
      · by_cases e2 : ev d x = ev d q
        · exact (B3 (by rw [hg, hg, e1, e2])).elim
        · exact ⟨d, hd, e2⟩
      · exact ⟨a, ha, e1⟩
    · exact ⟨w, (I2.1 (I2.1 hw).1).1, B3⟩
  · obtain ⟨C', p4, hle⟩ := T63 ev J2 hg ha hd s7 m6
      (fun v hv a5 => by
        rcases Finset.mem_insert.1 hv with h1 | hv
        · exact absurd h1 a5
        · have h2 := I2.1 hv
          have m0 := I2.1 h2.1
          exact ⟨m0.1, m0.2, h2.2⟩)
      (fun v hv H5 K17 => Finset.mem_insert_of_mem
        (I2.2 ⟨I2.2 ⟨hv, fun h => absurd h H5⟩, fun h => absurd h K17⟩))
      (Finset.mem_insert_self _ _) Q4 hC
    have := S8 C' β p4
    omega
theorem f5 (ok : W → Prop) (H7 : W) (w5 : ∀ x, ev H7 x = J2 x) {S : Finset W} {b t : Nat}
    (h : O0 ev ok H7 S b t) : Bound ev J2 S b :=
  h (fun S b _ => Bound ev J2 S b)
    ⟨fun b _ => N66 ev J2 H7 w5 b, fun _ _ _ _ hs h => e54 ev J2 ok hs h,
      fun _ _ _ _ hs h => y29 ev J2 ok hs h⟩
def z22 (S : Finset W) : Prop := ∀ x q, J2 x = true → J2 q = false → ∃ w ∈ S, ev w x = true ∧ ev w q = false
theorem X17 (ok : W → Prop) (H7 : W) (w5 : ∀ x, ev H7 x = J2 x) {S : Finset W} {b : Nat}
  (h : O0 ev ok H7 S b 0) : z22 ev J2 S := by
 refine h (fun S _ t => t = 0 → z22 ev J2 S) ⟨?_, ?_, ?_⟩ rfl
 ·intro _ _ _ x q hx hq
  exact ⟨H7, Finset.mem_singleton_self _, by rw [w5]; exact hx, by rw [w5]; exact hq⟩
 ·intro _ _ _ t _ _ C9
  exact absurd C9 (Nat.succ_ne_zero t)
 ·intro S S' _ _ hs K9 C9 x q hx hq
  obtain ⟨a, d, g, c, W2, g9, ha, hd, -, -, -, hg, rfl⟩ := hs
  obtain ⟨w, hw, h1, h2⟩ := K9 C9 x q hx hq
  rcases Finset.mem_insert.1 hw with e | hw
  ·rw [e, hg] at h1 h2
   rcases m21 h1 h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
   ·exact ⟨a, ha, e1, e2⟩
   ·exact ⟨d, hd, e1, e2⟩
  ·exact ⟨w, (I2.1 (I2.1 hw).1).1, h1, h2⟩
end l33
end t4
namespace t4
def Y5 : Nat := 18446744073709551615
theorem B9 : Y5 = 2 ^ 64 - 1 := by decide
theorem m7 (i : Nat) : Y5.testBit i = decide (i < 64) := by
 rw [B9]
 exact Nat.testBit_two_pow_sub_one 64 i
def W5 (v r : Nat) : Nat := if v.testBit r then v ^^^ Y5 else v
theorem z8 {v r q : Nat} (hq : q < 64) : (W5 v r).testBit q = true ↔ v.testBit q ≠ v.testBit r := by
 unfold W5
 by_cases h : v.testBit r
 ·simp [h, Nat.testBit_xor, m7, hq]
 ·simp [h]
def notM (c : Nat) : Nat := Y5 ^^^ (c &&& Y5)
theorem J31 (c q : Nat) : (notM c).testBit q = true ↔ q < 64 ∧ c.testBit q = false := by
 unfold notM
 by_cases hq : q < 64
 ·simp [Nat.testBit_xor, Nat.testBit_and, m7, hq]
 ·simp [Nat.testBit_xor, Nat.testBit_and, m7, hq]
def cc (r : Nat) : List Nat → Nat → Nat → Nat
 | [], _, p3 => p3
 | v :: l, W1, p3 => cc r l (W1 ||| W5 v r) (p3 ||| (W1 &&& W5 v r))
theorem t12 (r q : Nat) : ∀ (l : List Nat) (W1 p3 : Nat), p3.testBit q = true → (cc r l W1 p3).testBit q = true
  | [], _, _, h => h
  | v :: l, W1, p3, h => by
    simp only [cc]
    exact t12 r q l _ _ (by simp [Nat.testBit_or, h])
theorem Y9 (r q : Nat) : ∀ (l : List Nat) (W1 p3 u : Nat), W1.testBit q = true → u ∈ l →
    (W5 u r).testBit q = true → (cc r l W1 p3).testBit q = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, W1, p3, u, h1, hu, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact t12 r q l _ _ (by simp [Nat.testBit_or, Nat.testBit_and, h1, h2])
    · exact Y9 r q l _ _ u (by simp [Nat.testBit_or, h1]) hu h2
theorem L13 (r q : Nat) : ∀ (l : List Nat) (W1 p3 u v : Nat), u ∈ l → v ∈ l → u ≠ v →
    (W5 u r).testBit q = true → (W5 v r).testBit q = true → (cc r l W1 p3).testBit q = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, W1, p3, u, v, hu, hv, u7, h1, h2 => by
    simp only [cc]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl u7
      · exact Y9 r q l _ _ v (by simp [Nat.testBit_or, h1]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact Y9 r q l _ _ u (by simp [Nat.testBit_or, h2]) hu' h1
      · exact L13 r q l _ _ u v hu' hv' u7 h1 h2
def V9 (S : List Nat) : Nat → Nat → List Nat
 | _, 0 => []
 | r, n + 1 => cc r S 0 0 :: V9 S (r + 1) n
def I3 (T k c r : Nat) : Bool := (W5 T r &&& W5 k r &&& notM c) != 0
def t3 (T k : Nat) : Nat → List Nat → Nat
 | _, [] => 0
 | r, c :: cs => (if I3 T k c r then 2 ^ r else 0) ||| t3 T k (r + 1) cs
theorem d99 (T k : Nat) (S : List Nat) (p : Nat) : ∀ n r, (t3 T k r (V9 S r n)).testBit p = true →
    r ≤ p ∧ p < r + n ∧ I3 T k (cc p S 0 0) p = true := by
  intro n
  induction n with
  | zero => intro r h; simp [V9, t3] at h
  | succ n n9 =>
    intro r h
    simp only [V9, t3, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rw [Nat.testBit_two_pow] at h
        have e := of_decide_eq_true h
        subst e
        exact ⟨Nat.le_refl _, by omega, by assumption⟩
      · simp at h
    · obtain ⟨h1, h2, m0⟩ := n9 (r + 1) h
      exact ⟨by omega, by omega, m0⟩
def H6 (w : Nat) (x : Fin 64) : Bool := w.testBit x.val
def C5 (T : Nat) (x : Fin 64) : Bool := T.testBit x.val
theorem r3 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (hp : p < 64)
  (h : I3 T k (cc p S 0 0) p = true) : z2 H6 (C5 T) S.toFinset k ⟨p, hp⟩ := by
 unfold I3 at h
 obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h)
 simp only [Nat.testBit_and, Bool.and_eq_true] at hq
 obtain ⟨⟨h1, h2⟩, m0⟩ := hq
 obtain ⟨L9, hc⟩ := (J31 _ _).1 m0
 refine ⟨⟨q, L9⟩, ?_, ?_, ?_⟩
 ·show T.testBit p ≠ T.testBit q
  exact fun e => ((z8 L9).1 h1) e.symm
 ·show k.testBit p ≠ k.testBit q
  exact fun e => ((z8 L9).1 h2) e.symm
 ·intro v hv u50
  show v.testBit p = v.testBit q
  by_contra B3
  have X9 : (W5 v p).testBit q = true := (z8 L9).2 (fun e => B3 e.symm)
  have h5 := L13 p q S 0 0 k v hk (List.mem_toFinset.1 hv) (Ne.symm u50) h2 X9
  rw [hc] at h5
  exact Bool.false_ne_true h5
def e8 (s w : Nat) : Bool := (s &&& Y5 &&& w) != 0 && (s &&& notM w) != 0
theorem A87 {s w : Nat} (h : e8 s w = true) : ∃ x y, x < 64 ∧ y < 64 ∧ s.testBit x = true ∧
  s.testBit y = true ∧ w.testBit x ≠ w.testBit y := by
 simp only [e8, Bool.and_eq_true] at h
 obtain ⟨h1, h2⟩ := h
 obtain ⟨x, hx⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h1)
 obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.1 h2)
 simp only [Nat.testBit_and, Bool.and_eq_true, m7, decide_eq_true_eq] at hx hy
 obtain ⟨⟨m35, J3⟩, b99⟩ := hx
 obtain ⟨I72, e60⟩ := hy
 obtain ⟨D10, N26⟩ := (J31 _ _).1 e60
 exact ⟨x, y, J3, D10, m35, I72, by rw [b99, N26]; decide⟩
def g8 (T : Nat) (S : List Nat) (k : Nat) : Nat := t3 T k 0 (V9 S 0 64)
theorem G7 {T k p : Nat} {S : List Nat} (hk : k ∈ S) (h : (g8 T S k).testBit p = true) :
  ∃ hp : p < 64, z2 H6 (C5 T) S.toFinset k ⟨p, hp⟩ := by
 obtain ⟨-, h2, m0⟩ := d99 T k S p 64 0 h
 have hp : p < 64 := by omega
 exact ⟨hp, r3 hk hp m0⟩
def D67 (w s w' s' : Nat) : Bool := e8 (s &&& s') w || e8 (s &&& s') w'
theorem V3 {T : Nat} {S : List Nat} {i j : Nat} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
  (h : D67 i (g8 T S i) j (g8 T S j) = true) : Y4 H6 (C5 T) S.toFinset i j := by
 have key : ∀ w, e8 (g8 T S i &&& g8 T S j) w = true → ∃ x y : Fin 64,
   z2 H6 (C5 T) S.toFinset i x ∧ z2 H6 (C5 T) S.toFinset j x ∧
   z2 H6 (C5 T) S.toFinset i y ∧ z2 H6 (C5 T) S.toFinset j y ∧
   w.testBit x.val ≠ w.testBit y.val := by
  intro w hw
  obtain ⟨x, y, hx, hy, u5, R5, B3⟩ := A87 hw
  simp only [Nat.testBit_and, Bool.and_eq_true] at u5 R5
  obtain ⟨_, s1⟩ := G7 hi u5.1
  obtain ⟨_, s2⟩ := G7 hj u5.2
  obtain ⟨_, y1⟩ := G7 hi R5.1
  obtain ⟨_, w3⟩ := G7 hj R5.2
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, s1, s2, y1, w3, B3⟩
 simp only [D67, Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨x, y, s1, s2, y1, w3, B3⟩ := key i h
  exact ⟨hij, x, y, s1, s2, y1, w3, Or.inl B3⟩
 ·obtain ⟨x, y, s1, s2, y1, w3, B3⟩ := key j h
  exact ⟨hij, x, y, s1, s2, y1, w3, Or.inr B3⟩
def j9 : List Nat → Bool
 | [] => true
 | x :: l => l.all (fun y => x != y) && j9 l
theorem v27 : ∀ l : List Nat, j9 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [j9, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    exact List.nodup_cons.2 ⟨fun hx => h.1 x hx rfl, v27 l h.2⟩
end t4
namespace Q7
open t4
section D24
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (J2 : P → Bool)
def Le (S : Finset W) (p q : P) : Prop := ∀ w ∈ S, ev w p = true → ev w q = true
def n6 (S : Finset W) : Nat → P → Prop
 | 0, _ => True
 | n + 1, r => ∃ p q, n6 S n p ∧ J2 p = true ∧ Le ev S p q ∧ J2 q = false ∧ Le ev S q r
theorem J44 {S : Finset W} {p q r : P} (h1 : Le ev S p q) (h2 : Le ev S q r) : Le ev S p r :=
 fun w hw h => h2 w hw (h1 w hw h)
theorem E76 {S : Finset W} (n : Nat) : ∀ {p r : P}, n6 ev J2 S n p → Le ev S p r → n6 ev J2 S n r := by
  cases n with
  | zero => intro _ _ _ _; exact trivial
  | succ n =>
    intro p r h Z20
    obtain ⟨d9, q, h1, h2, m0, X9, h5⟩ := h
    exact ⟨d9, q, h1, h2, m0, X9, J44 ev h5 Z20⟩
theorem a9 {S : Finset W} : ∀ (n m : Nat) {r : P}, m ≤ n → n6 ev J2 S n r → n6 ev J2 S m r
  | 0, m, r, hm, _ => by
    have : m = 0 := by omega
    subst this; exact trivial
  | n + 1, m, r, hm, h => by
    by_cases e : m = n + 1
    · subst e; exact h
    · obtain ⟨p, q, h1, h2, m0, X9, h5⟩ := h
      exact a9 n m (by omega) (E76 ev J2 n h1 (J44 ev m0 h5))
theorem O43 {S S' : Finset W} (W9 : ∀ p q, Le ev S p q → Le ev S' p q) :
    ∀ (n : Nat) {r : P}, n6 ev J2 S n r → n6 ev J2 S' n r
  | 0, _, _ => trivial
  | n + 1, _, h => by
    obtain ⟨p, q, h1, h2, m0, X9, h5⟩ := h
    exact ⟨p, q, O43 W9 n h1, h2, W9 _ _ m0, X9, W9 _ _ h5⟩
theorem A2 {S : Finset W} {a z : W} {k : Bool} (X5 : ∀ x, ev z x = !ev a x) {p q : P}
  (h : Le ev S p q) (e : ev a p = ev a q) : Le ev (insert z (k9 k a S)) p q := by
 intro w hw hp
 rcases Finset.mem_insert.1 hw with h1 | hw
 ·subst h1
  rw [X5] at hp ⊢
  rw [← e]; exact hp
 ·exact h w (I2.1 hw).1 hp
theorem W6 {S : Finset W} {a z : W} {k : Bool} (X5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, n6 ev J2 S n r → ev a r = false → n6 ev J2 (insert z (k9 k a S)) n r
  | 0, _, _, _ => trivial
  | n + 1, r, h, e6 => by
    obtain ⟨p, q, h1, h2, m0, X9, h5⟩ := h
    have hq : ev a q = false := by
      cases e : ev a q
      · rfl
      · rw [h5 a ha e] at e6; exact absurd e6 Bool.noConfusion
    have hp : ev a p = false := by
      cases e : ev a p
      · rfl
      · rw [m0 a ha e] at hq; exact absurd hq Bool.noConfusion
    exact ⟨p, q, W6 X5 ha n h1 hp, h2, A2 ev X5 m0 (hp.trans hq.symm),
      X9, A2 ev X5 h5 (hq.trans e6.symm)⟩
theorem w15 {S : Finset W} {a z : W} {k : Bool} (X5 : ∀ x, ev z x = !ev a x) (ha : a ∈ S) :
    ∀ (n : Nat) {r : P}, n6 ev J2 S n r → ev a r = true →
      ∃ i j, n ≤ i + j + 1 ∧ (∃ s, n6 ev J2 (insert z (k9 k a S)) i s) ∧ n6 ev J2 (insert z (k9 k a S)) j r
  | 0, r, _, _ => ⟨0, 0, by omega, ⟨r, trivial⟩, trivial⟩
  | n + 1, r, h, e6 => by
    obtain ⟨p, q, h1, h2, m0, X9, h5⟩ := h
    cases e : ev a p
    · exact ⟨n, 0, by omega, ⟨p, W6 ev J2 X5 ha n h1 e⟩, trivial⟩
    · have eq : ev a q = true := m0 a ha e
      obtain ⟨i, j, hij, hs, hj⟩ := w15 X5 ha n h1 e
      exact ⟨i, j + 1, by omega, hs, ⟨p, q, hj, h2, A2 ev X5 m0 (e.trans eq.symm), X9,
        A2 ev X5 h5 (eq.trans e6.symm)⟩⟩
theorem q23 {c u v g7 y5 : Bool} (h1 : u = true → g7 = true) (h2 : v = true → y5 = true)
  (h : R9 c u v = true) : R9 c g7 y5 = true := by
 cases c <;> cases u <;> cases v <;> cases g7 <;> cases y5 <;> simp_all [R9]
theorem q59 (ok : W → Prop) (H7 : W) (w5 : ∀ x, ev H7 x = J2 x) {S : Finset W} {b t : Nat}
  (h : O0 ev ok H7 S b t) : ∀ r, ¬ n6 ev J2 S (2 ^ t) r := by
 refine h (fun S _ t => ∀ r, ¬ n6 ev J2 S (2 ^ t) r) ⟨?_, ?_, ?_⟩
 ·intro _ t r hd
  have h1 := a9 ev J2 (2 ^ t) 1 (Nat.one_le_two_pow) hd
  obtain ⟨p, q, -, h2, m0, X9, -⟩ := h1
  have := m0 H7 (Finset.mem_singleton_self _) (by rw [w5]; exact h2)
  rw [w5, X9] at this
  exact Bool.noConfusion this
 ·intro S S' _ t hs K9 r hd
  obtain ⟨a, z, k, ha, -, -, X5, rfl⟩ := hs
  cases e : ev a r
  ·exact K9 r (a9 ev J2 _ _ (by rw [Nat.pow_succ]; omega) (W6 ev J2 X5 ha _ hd e))
  ·obtain ⟨i, j, hij, ⟨s, hs⟩, hj⟩ := w15 ev J2 X5 ha _ hd e
   rw [Nat.pow_succ] at hij
   by_cases hi : 2 ^ t ≤ i
   ·exact K9 s (a9 ev J2 _ _ hi hs)
   ·exact K9 r (a9 ev J2 _ _ (by omega) hj)
 ·intro S S' _ t hs K9 r hd
  obtain ⟨a, d, g, c, W2, g9, ha, hd', -, -, -, hg, rfl⟩ := hs
  refine K9 r (O43 ev J2 ?_ _ hd)
  intro p q hpq w hw hp
  rcases Finset.mem_insert.1 hw with e | hw
  ·subst e
   rw [hg] at hp ⊢
   exact q23 (hpq a ha) (hpq d hd') hp
  ·exact hpq w (I2.1 (I2.1 hw).1).1 hp
end D24
abbrev T6 := Nat × Nat × Nat × Nat × Nat
theorem T8 (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem E3 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem j3 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i
theorem b8 (a m i : Nat) : (Nat.shiftLeft a m).testBit i = (decide (i ≥ m) && a.testBit (i - m)) :=
 Nat.testBit_shiftLeft a
theorem Z42 (a m i : Nat) : (Nat.shiftRight a m).testBit i = a.testBit (m + i) := Nat.testBit_shiftRight a
def G5 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftLeft Y m)
def m5 (Y m : Nat) : Nat := Nat.lor Y (Nat.shiftRight Y m)
def K3 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => G5 (K3 s k X) (s * 2 ^ k)
def i8 (s : Nat) : Nat → Nat → Nat
 | 0, X => X
 | k + 1, X => m5 (i8 s k X) (s * 2 ^ k)
def y0 (X : Nat) : Nat := G5 (G5 (G5 (G5 (G5 (G5 X 1) 2) 4) 8) 16) 32
def r4 (X : Nat) : Nat := G5 (G5 (G5 (G5 (G5 (G5 X 64) 128) 256) 512) 1024) 2048
def N2 (X : Nat) : Nat := m5 (m5 (m5 (m5 (m5 (m5 X 1) 2) 4) 8) 16) 32
def L93 (X : Nat) : Nat := m5 (m5 (m5 (m5 (m5 (m5 X 64) 128) 256) 512) 1024) 2048
theorem r79 (s X : Nat) (k : Nat) : ∀ i, (K3 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ s * j ≤ i ∧ X.testBit (i - s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [K3, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simp, by simpa using h⟩
    · rintro ⟨j, hj, -, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k n9 =>
    intro i
    simp only [K3, G5, T8, b8, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, n9]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨C9, j, hj, h1, h2⟩)
      · exact ⟨j, by omega, h1, h2⟩
      · refine ⟨j + 2 ^ k, by omega, ?_, ?_⟩
        · rw [Nat.mul_add]; omega
        · rw [Nat.mul_add, show i - (s * j + s * 2 ^ k) = i - s * 2 ^ k - s * j by omega]; exact h2
    · rintro ⟨j, hj, h1, h2⟩
      by_cases M4 : j < 2 ^ k
      · exact Or.inl ⟨j, M4, h1, h2⟩
      · obtain ⟨Z3, rfl⟩ : ∃ Z3, j = Z3 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        rw [Nat.mul_add] at h1 h2
        refine Or.inr ⟨by omega, Z3, by omega, by omega, ?_⟩
        rw [show i - s * 2 ^ k - s * Z3 = i - (s * Z3 + s * 2 ^ k) by omega]; exact h2
theorem V94 (s X : Nat) (k : Nat) : ∀ i, (i8 s k X).testBit i = true ↔
    ∃ j, j < 2 ^ k ∧ X.testBit (i + s * j) = true := by
  induction k with
  | zero =>
    intro i
    simp only [i8, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨j, hj, h⟩
      have : j = 0 := by omega
      subst this; simpa using h
  | succ k n9 =>
    intro i
    simp only [i8, m5, T8, Z42, Bool.or_eq_true, n9]
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
      · exact ⟨j, by omega, h⟩
      · refine ⟨j + 2 ^ k, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * j + s * 2 ^ k) = s * 2 ^ k + i + s * j by omega]; exact h
    · rintro ⟨j, hj, h⟩
      by_cases M4 : j < 2 ^ k
      · exact Or.inl ⟨j, M4, h⟩
      · obtain ⟨Z3, rfl⟩ : ∃ Z3, j = Z3 + 2 ^ k := ⟨j - 2 ^ k, by omega⟩
        refine Or.inr ⟨Z3, by omega, ?_⟩
        rw [Nat.mul_add, show i + (s * Z3 + s * 2 ^ k) = s * 2 ^ k + i + s * Z3 by omega] at h; exact h
theorem a56 (X i : Nat) : (y0 X).testBit i = true ↔ ∃ j, j < 64 ∧ j ≤ i ∧ X.testBit (i - j) = true := by
 have h := r79 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem a74 (X i : Nat) : (r4 X).testBit i = true ↔
  ∃ j, j < 64 ∧ 64 * j ≤ i ∧ X.testBit (i - 64 * j) = true := r79 64 X 6 i
theorem H9 (X i : Nat) : (N2 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + j) = true := by
 have h := V94 1 X 6 i
 simp only [Nat.one_mul] at h
 exact h
theorem w62 (X i : Nat) : (L93 X).testBit i = true ↔ ∃ j, j < 64 ∧ X.testBit (i + 64 * j) = true :=
 V94 64 X 6 i
def U9 (w : Nat) : Nat → Nat → Nat
 | _, 0 => 0
 | x, n + 1 => Nat.lor (cond (w.testBit x) (2 ^ (64 * x)) 0) (U9 w (x + 1) n)
def d6 (w : Nat) : Nat := U9 w 0 64
theorem Q38 (w : Nat) : ∀ (n x i : Nat), (U9 w x n).testBit i = true ↔
    ∃ y, x ≤ y ∧ y < x + n ∧ i = 64 * y ∧ w.testBit y = true
  | 0, x, i => by
    constructor
    · intro h; simp [U9] at h
    · rintro ⟨y, h1, h2, -, -⟩; exact absurd h2 (by omega)
  | n + 1, x, i => by
    simp only [U9, T8, Bool.or_eq_true, Q38 w n (x + 1) i]
    constructor
    · rintro (h | ⟨y, h1, h2, m0, X9⟩)
      · cases hw : w.testBit x
        · rw [hw] at h; simp at h
        · rw [hw] at h
          simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨x, by omega, by omega, h.symm, hw⟩
      · exact ⟨y, by omega, by omega, m0, X9⟩
    · rintro ⟨y, h1, h2, m0, X9⟩
      by_cases e : y = x
      · subst e
        left
        rw [X9]
        simp only [Bool.cond_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact m0.symm
      · exact Or.inr ⟨y, by omega, by omega, m0, X9⟩
theorem b1 (w i : Nat) : (d6 w).testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64)) := by
 apply Bool.eq_iff_iff.2
 rw [d6, Q38]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨y, -, h2, rfl, X9⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rwa [show 64 * y / 64 = y by omega]
 ·rintro ⟨⟨h1, h2⟩, m0⟩
  exact ⟨i / 64, by omega, by omega, by omega, m0⟩
def L56 (n : Nat) : Nat := Nat.pow 2 n - 1
theorem k31 (n i : Nat) : (L56 n).testBit i = decide (i < n) := Nat.testBit_two_pow_sub_one n i
def M1 : Nat := L56 4096
theorem P2 (i : Nat) : M1.testBit i = decide (i < 4096) := k31 4096 i
def l8 : Nat := M1 / Y5
theorem R47 : l8 = d6 Y5 := by decide +kernel
theorem Y6 (i : Nat) : l8.testBit i = (decide (i < 4096) && decide (i % 64 = 0)) := by
 rw [R47, b1, m7]
 by_cases h : i < 4096
 ·have : i / 64 < 64 := by omega
  simp [h, this]
 ·simp [h]
def Good (e : T6) : Prop :=
  ∀ i, e.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i / 64)) ∧
    e.2.2.1.testBit i = (decide (i < 4096) && e.1.testBit (i % 64)) ∧
    e.2.2.2.1.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && e.1.testBit (i / 64)) ∧
    e.2.2.2.2.testBit i = (decide (i < 4096) && (e.1.testBit (i / 64) != e.1.testBit (i % 64)))
def V1 (w r c s : Nat) : T6 := (w, r, c, s, Nat.xor r c)
def J0 (w s : Nat) : T6 := V1 w (y0 s) (r4 w) s
def mkD (w : Nat) : T6 := J0 w (d6 w)
theorem J7 {w r c s : Nat}
  (e6 : ∀ i, r.testBit i = (decide (i < 4096) && w.testBit (i / 64)))
  (hc : ∀ i, c.testBit i = (decide (i < 4096) && w.testBit (i % 64)))
  (hs : ∀ i, s.testBit i = (decide (i < 4096) && decide (i % 64 = 0) && w.testBit (i / 64))) :
  Good (V1 w r c s) := by
 intro i
 refine ⟨e6 i, hc i, hs i, ?_⟩
 show (Nat.xor r c).testBit i = (decide (i < 4096) && (w.testBit (i / 64) != w.testBit (i % 64)))
 rw [j3, e6, hc]
 cases decide (i < 4096) <;> cases w.testBit (i / 64) <;> cases w.testBit (i % 64) <;> rfl
theorem V21 {w k : Nat} (hw : w < 2 ^ 64) (hk : 64 ≤ k) : w.testBit k = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
theorem J8 {w : Nat} (hw : w < 2 ^ 64) : Good (mkD w) := by
 apply J7
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [a56]
  simp only [b1, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, Q97, ⟨h1, h2⟩, m0⟩
   have e : (i - j) / 64 = i / 64 := by omega
   rw [e] at m0
   exact ⟨by omega, m0⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i % 64, by omega, by omega, ⟨by omega, by omega⟩, ?_⟩
   rwa [show (i - i % 64) / 64 = i / 64 by omega]
 ·intro i
  apply Bool.eq_iff_iff.2
  rw [a74]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  ·rintro ⟨j, hj, Q97, h⟩
   have W9 : i - 64 * j < 64 := by
    by_contra hc
    rw [V21 hw (by omega)] at h
    exact Bool.noConfusion h
   rw [show i - 64 * j = i % 64 by omega] at h
   exact ⟨by omega, h⟩
  ·rintro ⟨h1, h2⟩
   refine ⟨i / 64, by omega, by omega, ?_⟩
   rwa [show i - 64 * (i / 64) = i % 64 by omega]
 ·exact b1 w
def Z2 (a : T6) : T6 := V1 (Nat.xor a.1 Y5) (Nat.xor a.2.1 M1) (Nat.xor a.2.2.1 M1) (Nat.xor a.2.2.2.1 l8)
def F6 (c : Bool) (a d : T6) : T6 :=
 cond c (V1 (Nat.lor a.1 d.1) (Nat.lor a.2.1 d.2.1) (Nat.lor a.2.2.1 d.2.2.1) (Nat.lor a.2.2.2.1 d.2.2.2.1))
  (V1 (Nat.land a.1 d.1) (Nat.land a.2.1 d.2.1) (Nat.land a.2.2.1 d.2.2.1) (Nat.land a.2.2.2.1 d.2.2.2.1))
theorem k26 {a : T6} (h : Good a) : Good (Z2 a) := by
 apply J7
 ·intro i
  simp only [j3, (h i).1, P2, m7]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [j3, (h i).2.1, P2, m7]
  by_cases hi : i < 4096
  ·have : i % 64 < 64 := by omega
   simp [hi, this]
  ·simp [hi]
 ·intro i
  simp only [j3, (h i).2.2.1, Y6, m7]
  by_cases hi : i < 4096
  ·have : i / 64 < 64 := by omega
   by_cases h2 : i % 64 = 0 <;> simp [hi, this, h2]
  ·simp [hi]
theorem Y54 (c : Bool) {a d : T6} (ha : Good a) (hd : Good d) : Good (F6 c a d) := by
 cases c
 ·apply J7
  ·intro i; simp only [E3, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [E3, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [E3, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
 ·apply J7
  ·intro i; simp only [T8, (ha i).1, (hd i).1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [T8, (ha i).2.1, (hd i).2.1]
   cases decide (i < 4096) <;> simp
  ·intro i; simp only [T8, (ha i).2.2.1, (hd i).2.2.1]
   cases decide (i < 4096) <;> cases decide (i % 64 = 0) <;> simp
theorem a4 {e : T6} (h : Good e) (i : Nat) : e.2.2.2.2.testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) ≠ e.1.testBit (i % 64) := by
 rw [(h i).2.2.2]; simp [bne_iff_ne]
theorem N3 {e : T6} (h : Good e) (i : Nat) : (Nat.land e.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i / 64) = true ∧ e.1.testBit (i % 64) = false := by
 rw [E3, (h i).1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
theorem e61 {e : T6} (h : Good e) (i : Nat) : (Nat.land e.2.2.1 e.2.2.2.2).testBit i = true ↔
  i < 4096 ∧ e.1.testBit (i % 64) = true ∧ e.1.testBit (i / 64) = false := by
 rw [E3, (h i).2.1, (h i).2.2.2]
 by_cases hi : i < 4096
 ·simp only [hi, decide_true, Bool.true_and, true_and]
  cases e.1.testBit (i / 64) <;> cases e.1.testBit (i % 64) <;> simp
 ·simp [hi]
def acc : List T6 → Nat → Nat → Nat × Nat
 | [], W1, p3 => (W1, p3)
 | e :: l, W1, p3 => acc l (Nat.lor W1 e.2.2.2.2) (Nat.lor p3 (Nat.land W1 e.2.2.2.2))
theorem X71 (i : Nat) : ∀ (l : List T6) (W1 p3 : Nat), p3.testBit i = true → (acc l W1 p3).2.testBit i = true
 | [], _, _, h => h
 | _ :: l, _, _, h => X71 i l _ _ (by rw [T8, h]; rfl)
theorem I0 (i : Nat) : ∀ (l : List T6) (W1 p3 : Nat) (u : T6), W1.testBit i = true → u ∈ l →
    u.2.2.2.2.testBit i = true → (acc l W1 p3).2.testBit i = true
  | [], _, _, _, _, hu, _ => by simp at hu
  | v :: l, W1, p3, u, h1, hu, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact X71 i l _ _ (by rw [T8, E3, h1, h2]; simp)
    · exact I0 i l _ _ u (by rw [T8, h1]; rfl) hu h2
theorem x3 (i : Nat) : ∀ (l : List T6) (W1 p3 : Nat) (u v : T6), u ∈ l → v ∈ l → u ≠ v →
    u.2.2.2.2.testBit i = true → v.2.2.2.2.testBit i = true → (acc l W1 p3).2.testBit i = true
  | [], _, _, _, _, hu, _, _, _, _ => by simp at hu
  | w :: l, W1, p3, u, v, hu, hv, u7, h1, h2 => by
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact absurd rfl u7
      · exact I0 i l _ _ v (by rw [T8, h1, Bool.or_true]) hv' h2
    · rcases List.mem_cons.1 hv with rfl | hv'
      · exact I0 i l _ _ u (by rw [T8, h2, Bool.or_true]) hu' h1
      · exact x3 i l _ _ u v hu' hv' u7 h1 h2
def nl : List T6 → Nat → Nat
 | [], a => a
 | e :: l, a => nl l (Nat.lor a (Nat.land e.2.1 e.2.2.2.2))
def p8 : List T6 → Nat → Nat
 | [], a => a
 | e :: l, a => p8 l (Nat.lor a (Nat.land e.2.2.1 e.2.2.2.2))
theorem d54 (i : Nat) : ∀ (l : List T6) (a : Nat), a.testBit i = true → (nl l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => d54 i l _ (by rw [T8, h]; rfl)
theorem S3 (i : Nat) : ∀ (l : List T6) (a : Nat) (u : T6), u ∈ l →
    (Nat.land u.2.1 u.2.2.2.2).testBit i = true → (nl l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact d54 i l _ (by rw [T8, h, Bool.or_true])
    · exact S3 i l _ u hu h
theorem S26 (i : Nat) : ∀ (l : List T6) (a : Nat), a.testBit i = true → (p8 l a).testBit i = true
 | [], _, h => h
 | _ :: l, _, h => S26 i l _ (by rw [T8, h]; rfl)
theorem u84 (i : Nat) : ∀ (l : List T6) (a : Nat) (u : T6), u ∈ l →
    (Nat.land u.2.2.1 u.2.2.2.2).testBit i = true → (p8 l a).testBit i = true
  | [], _, _, hu, _ => by simp at hu
  | v :: l, a, u, hu, h => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact S26 i l _ (by rw [T8, h, Bool.or_true])
    · exact u84 i l _ u hu h
theorem g15 (i : Nat) (l : List T6) (h : (nl l 0).testBit i = false) (u : T6) (hu : u ∈ l) :
  (Nat.land u.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [S3 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem D27 (i : Nat) (l : List T6) (h : (p8 l 0).testBit i = false) (u : T6) (hu : u ∈ l) :
  (Nat.land u.2.2.1 u.2.2.2.2).testBit i = false := by
 cases e : (Nat.land u.2.2.1 u.2.2.2.2).testBit i
 ·rfl
 ·rw [u84 i l 0 u hu e] at h; exact absurd h Bool.noConfusion
theorem r9 {a b : Nat} (h : Nat.beq (Nat.land a b) a = false) : ∃ i, a.testBit i = true ∧ b.testBit i = false := by
 obtain ⟨i, hi⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h)
 refine ⟨i, ?_⟩
 rw [E3] at hi
 revert hi
 cases a.testBit i <;> cases b.testBit i <;> simp
def U64 (sh y : Nat) : Bool := !(Nat.beq y 0) && !(Nat.beq y sh)
def o8 (sh a : Nat) : Bool := U64 sh (Nat.land sh a)
theorem a8 {sh a : Nat} (h : o8 sh a = true) : ∃ p d9, sh.testBit p = true ∧ sh.testBit d9 = true ∧
  a.testBit p = true ∧ a.testBit d9 = false := by
 simp only [o8, U64, Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h.1)
 obtain ⟨d9, b6⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_beq_eq_false h.2)
 rw [E3] at hp b6
 refine ⟨p, d9, ?_⟩
 revert hp b6
 cases sh.testBit p <;> cases a.testBit p <;> cases sh.testBit d9 <;> cases a.testBit d9 <;> simp
def x7 (u p3 : Nat) : Nat := Nat.land (N2 (Nat.xor u (Nat.land u p3))) l8
def I9 (TD e : T6) (p3 : Nat) : Nat := x7 (Nat.land TD.2.2.2.2 e.2.2.2.2) p3
def o1 (sh a b : Nat) : Bool := o8 sh a || o8 sh b
def pr (p d9 : T6 × Nat) : Bool := o1 (Nat.land p.2 d9.2) p.1.2.2.2.1 d9.1.2.2.2.1
def i4 (TD : T6) (p : T6 × Nat) : Bool :=
 o8 (Nat.land p.2 TD.2.2.2.1) p.1.2.2.2.1 || o8 (Nat.land p.2 (Nat.xor TD.2.2.2.1 l8)) p.1.2.2.2.1
def l5 {α : Type} : List α → Nat → List α
 | [], _ => []
 | w :: l, m => cond (Nat.beq (Nat.land m 1) 1) (w :: l5 l (Nat.shiftRight m 1)) (l5 l (Nat.shiftRight m 1))
theorem L5 {α : Type} : ∀ (l : List α) (m : Nat), (l5 l m).Sublist l
  | [], _ => List.Sublist.slnil
  | w :: l, m => by
    simp only [l5]
    cases Nat.beq (Nat.land m 1) 1
    · exact (L5 l _).cons w
    · exact (L5 l _).cons_cons w
def V4 {α : Type} (f : α → α → Bool) : List α → Bool
 | [] => true
 | p :: l => l.all (f p) && V4 f l
theorem j1 {α : Type} (f : α → α → Bool) : ∀ (L : List α), V4 f L = true → ∀ p ∈ L, ∀ d9 ∈ L, p ≠ d9 →
    f p d9 = true ∨ f d9 p = true
  | [], _, p, hp, _, _, _ => by simp at hp
  | p0 :: l, h, p, hp, d9, b6, B3 => by
    simp only [V4, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hp with e1 | hp1 <;> rcases List.mem_cons.1 b6 with e2 | hp2
    · exact (B3 (by rw [e1, e2])).elim
    · rw [e1]; exact Or.inl (h1 d9 hp2)
    · rw [e2]; exact Or.inr (h1 p hp1)
    · exact j1 f l h2 p hp1 d9 hp2 B3
def y15 (TD : T6) (L : List T6) (b : Nat) (β : Bool) (C : List (T6 × Nat)) : Bool :=
 Nat.blt (b + 2) (L.length + C.length + B8 β) && V4 pr C && (!β || C.all (i4 TD))
def N1 (TD : T6) (L : List T6) (b : Nat) (β : Bool) (m : Nat) : Bool :=
 y15 TD L b β ((l5 L m).map (fun e => (e, I9 TD e (acc L 0 0).2)))
def z4 (TD : T6) (W1 : Nat) : Bool := !(Nat.beq (Nat.land TD.2.2.2.2 W1) TD.2.2.2.2)
def T7 (R3 X41 : Nat) : Bool := !(Nat.beq (Nat.land R3 X41) R3)
def P7 (TD : T6) (L : List T6) (t : Nat) : Bool :=
 Nat.beq t 0 && T7 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)
def t52 (GE X : Nat) : Nat := Nat.land (N2 (Nat.land GE (r4 X))) l8
def V6 (LE Y : Nat) : Nat := Nat.land (L93 (Nat.land LE (y0 Y))) Y5
def t6 (LE GE Z4 NT E : Nat) : Nat := V6 LE (Nat.land (t52 GE (Nat.land E Z4)) NT)
def p7 (LE GE Z4 NT : Nat) : Nat → Nat → Nat
 | 0, E => E
 | n + 1, E => p7 LE GE Z4 NT n (t6 LE GE Z4 NT E)
def A77 (LE GE Z4 NT t : Nat) : Bool := !(Nat.beq (p7 LE GE Z4 NT (2 ^ t) Y5) 0)
def H4 (TD : T6) (L : List T6) (t : Nat) : Bool :=
 A77 (Nat.xor M1 (nl L 0)) (Nat.xor M1 (p8 L 0)) TD.1 (Nat.xor TD.2.2.2.1 l8) t
def K0 (L : List T6) (b : Nat) : Bool := Nat.blt (b + 1) L.length
section u90
variable {T : Nat} {TD : T6} {L : List T6}
theorem w6 {v : Nat} (h : v ∈ (L.map Prod.fst).toFinset) : ∃ e ∈ L, e.1 = v := by
 rw [List.mem_toFinset, List.mem_map] at h; exact h
theorem r3 (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) {e : T6} (he : e ∈ L) {p : Nat}
  (h : (I9 TD e (acc L 0 0).2).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, z2 H6 (C5 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold I9 x7 at h
 simp only [E3, Y6, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, r7⟩ := (H9 _ _).1 h1
 simp only [j3, E3] at r7
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   (acc L 0 0).2.testBit (p + j) = false := by
  revert r7
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases (acc L 0 0).2.testBit (p + j) <;> simp
 obtain ⟨B7, t8, f2⟩ := hu
 rw [a4 Y2, e1, e2, k3] at B7
 have U6 := (a4 (hL e he) _).1 t8
 rw [e1, e2] at U6
 refine ⟨⟨j, hj⟩, B7.2, U6.2, fun v hv Q6 => ?_⟩
 obtain ⟨e', t9, rfl⟩ := w6 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra B3
 have m0 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [a4 (hL e' t9), e1, e2]; exact ⟨B7.1, B3⟩
 have Z8 : e' ≠ e := fun C9 => Q6 (by rw [C9])
 rw [x3 (p + j) L 0 0 e' e t9 he Z8 m0 t8] at f2
 exact Bool.noConfusion f2
theorem V3 (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) {e e' : T6} (he : e ∈ L) (t9 : e' ∈ L)
    (B3 : e.1 ≠ e'.1) (h : pr (e, I9 TD e (acc L 0 0).2) (e', I9 TD e' (acc L 0 0).2) = true) :
    Y4 H6 (C5 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : T6, Good f → o8 (Nat.land (I9 TD e (acc L 0 0).2) (I9 TD e' (acc L 0 0).2)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, z2 H6 (C5 T) (L.map Prod.fst).toFinset e.1 x ∧
        z2 H6 (C5 T) (L.map Prod.fst).toFinset e'.1 x ∧
        z2 H6 (C5 T) (L.map Prod.fst).toFinset e.1 y ∧
        z2 H6 (C5 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, d9, h1, h2, m0, X9⟩ := a8 hv
    rw [E3, Bool.and_eq_true] at h1 h2
    obtain ⟨A7, l1, U2⟩ := r3 k3 Y2 hL he h1.1
    obtain ⟨-, -, V7⟩ := r3 k3 Y2 hL t9 h1.2
    obtain ⟨W1, p3, T0⟩ := r3 k3 Y2 hL he h2.1
    obtain ⟨-, -, G1⟩ := r3 k3 Y2 hL t9 h2.2
    have o4 : p / 64 < 64 := by omega
    have o6 : d9 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at m0
    rw [(hf d9).2.2.1] at X9
    simp only [A7, l1, W1, p3, decide_true, Bool.true_and] at m0 X9
    refine ⟨⟨p / 64, o4⟩, ⟨d9 / 64, o6⟩, U2 o4, V7 o4, T0 o6, G1 o6, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (d9 / 64)
    rw [m0, X9]; exact Bool.noConfusion
  unfold pr o1 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, y1, w3, hd⟩ := key e (hL e he) h
    exact ⟨B3, x, y, s1, s2, y1, w3, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, y1, w3, hd⟩ := key e' (hL e' t9) h
    exact ⟨B3, x, y, s1, s2, y1, w3, Or.inr hd⟩
theorem K83 (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) {e : T6} (he : e ∈ L)
  (h : i4 TD (e, I9 TD e (acc L 0 0).2) = true) : M9 H6 (C5 T) (L.map Prod.fst).toFinset e.1 := by
 unfold i4 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, d9, h1, h2, m0, X9⟩ := a8 h
  rw [E3, Bool.and_eq_true] at h1 h2
  obtain ⟨A7, l1, U2⟩ := r3 k3 Y2 hL he h1.1
  obtain ⟨W1, p3, T0⟩ := r3 k3 Y2 hL he h2.1
  have o4 : p / 64 < 64 := by omega
  have o6 : d9 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(Y2 p).2.2.1] at t1
  rw [(Y2 d9).2.2.1] at t2
  rw [(hL e he p).2.2.1] at m0
  rw [(hL e he d9).2.2.1] at X9
  simp only [A7, l1, W1, p3, decide_true, Bool.true_and, k3] at m0 X9 t1 t2
  refine ⟨⟨p / 64, o4⟩, ⟨d9 / 64, o6⟩, U2 o4, T0 o6, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (d9 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (d9 / 64)
   rw [m0, X9]; exact Bool.noConfusion
 ·obtain ⟨p, d9, h1, h2, m0, X9⟩ := a8 h
  rw [E3, Bool.and_eq_true] at h1 h2
  obtain ⟨A7, l1, U2⟩ := r3 k3 Y2 hL he h1.1
  obtain ⟨W1, p3, T0⟩ := r3 k3 Y2 hL he h2.1
  have o4 : p / 64 < 64 := by omega
  have o6 : d9 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [j3, (Y2 p).2.2.1, Y6] at t1
  rw [j3, (Y2 d9).2.2.1, Y6] at t2
  rw [(hL e he p).2.2.1] at m0
  rw [(hL e he d9).2.2.1] at X9
  simp only [A7, l1, W1, p3, decide_true, Bool.true_and, k3, Bool.xor_true, Bool.not_eq_true'] at m0 X9 t1 t2
  refine ⟨⟨p / 64, o4⟩, ⟨d9 / 64, o6⟩, U2 o4, T0 o6, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (d9 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (d9 / 64)
   rw [m0, X9]; exact Bool.noConfusion
theorem T3 (ok : Nat → Prop) (t : Nat) (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e)
  (o2 : (L.map Prod.fst).Nodup) {b : Nat} {β : Bool} {m : Nat} (h : N1 TD L b β m = true) :
  ¬ O0 H6 ok T (L.map Prod.fst).toFinset b t := by
 intro e6
 have N6 := f5 H6 (C5 T) ok T (fun _ => rfl) e6
 unfold N1 y15 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨D5, Y1⟩, n7⟩ := h
 have N8 := L5 L m
 have O9 : ((l5 L m).map Prod.fst).Nodup := o2.sublist (N8.map Prod.fst)
 have x4 : ∀ i ∈ ((l5 L m).map Prod.fst).toFinset, ∃ e ∈ l5 L m, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have S8 : L3 H6 (C5 T) (L.map Prod.fst).toFinset ((l5 L m).map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := x4 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (N8.subset he))
  ·intro i hi j hj hij
   obtain ⟨G4, l9, rfl⟩ := x4 i hi
   obtain ⟨l4, q9, rfl⟩ := x4 j hj
   have B3 : (G4, I9 TD G4 (acc L 0 0).2) ≠ (l4, I9 TD l4 (acc L 0 0).2) :=
    fun C9 => hij (by rw [(Prod.mk.inj C9).1])
   rcases j1 pr _ Y1 _ (List.mem_map_of_mem (f := fun e => (e, I9 TD e (acc L 0 0).2)) l9)
    _ (List.mem_map_of_mem (f := fun e => (e, I9 TD e (acc L 0 0).2)) q9) B3 with h1 | h1
   ·exact V3 k3 Y2 hL (N8.subset l9) (N8.subset q9) hij h1
   ·exact A76 H6 (C5 T) (V3 k3 Y2 hL (N8.subset q9) (N8.subset l9) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨G4, l9, rfl⟩ := x4 i hi
   rw [hb] at n7
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at n7
   exact K83 k3 Y2 hL (N8.subset l9)
    (n7 _ (List.mem_map_of_mem (f := fun e => (e, I9 TD e (acc L 0 0).2)) l9))
 have h1 := N6.2 _ β S8
 rw [List.toFinset_card_of_nodup o2, List.toFinset_card_of_nodup O9, List.length_map, List.length_map] at h1
 have h2 : b + 2 < L.length + ((l5 L m).map (fun e => (e, I9 TD e (acc L 0 0).2))).length + B8 β := by
  rw [← Nat.blt_eq]; exact D5
 rw [List.length_map] at h2
 omega
theorem M8 (ok : Nat → Prop) (b t : Nat) (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : P7 TD L t = true) : ¬ O0 H6 ok T (L.map Prod.fst).toFinset b t := by
 intro e6
 unfold P7 T7 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨k6, h⟩ := h
 have x52 : t = 0 := Nat.eq_of_beq_eq_true k6
 subst x52
 have hm := X17 H6 (C5 T) ok T (fun _ => rfl) e6
 obtain ⟨i, h1, h2⟩ := r9 h
 obtain ⟨N5, Z5, f58⟩ := (N3 Y2 i).1 h1
 rw [k3] at Z5 f58
 obtain ⟨w, hw, N4, I11⟩ := hm ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ Z5 f58
 obtain ⟨e, he, rfl⟩ := w6 hw
 have m0 := (N3 (hL e he) i).2 ⟨N5, N4, I11⟩
 rw [S3 i L 0 e he m0] at h2
 exact Bool.noConfusion h2
theorem F35 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (z1 : x < 64) (C4 : y < 64) (h : (Nat.xor M1 (nl L 0)).testBit i = true) :
  Le H6 (L.map Prod.fst).toFinset ⟨x, z1⟩ ⟨y, C4⟩ := by
 subst hx hy
 rw [j3, P2] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := w6 hw
 have C9 := g15 i L h e he
 show e.1.testBit (i % 64) = true
 cases e2 : e.1.testBit (i % 64)
 ·rw [(N3 (hL e he) i).2 ⟨hi, h1, e2⟩] at C9; exact absurd C9 Bool.noConfusion
 ·rfl
theorem K19 (hL : ∀ e ∈ L, Good e) {i x y : Nat} (hi : i < 4096) (hx : i / 64 = x) (hy : i % 64 = y)
  (z1 : x < 64) (C4 : y < 64) (h : (Nat.xor M1 (p8 L 0)).testBit i = true) :
  Le H6 (L.map Prod.fst).toFinset ⟨y, C4⟩ ⟨x, z1⟩ := by
 subst hx hy
 rw [j3, P2] at h
 simp only [hi, decide_true, Bool.true_xor, Bool.not_eq_true'] at h
 intro w hw h1
 obtain ⟨e, he, rfl⟩ := w6 hw
 have C9 := D27 i L h e he
 show e.1.testBit (i / 64) = true
 cases e2 : e.1.testBit (i / 64)
 ·rw [(e61 (hL e he) i).2 ⟨hi, h1, e2⟩] at C9; exact absurd C9 Bool.noConfusion
 ·rfl
def Inv (L : List T6) (T E j : Nat) : Prop :=
  (∀ i, 64 ≤ i → E.testBit i = false) ∧
    ∀ r (e6 : r < 64), E.testBit r = true → n6 H6 (C5 T) (L.map Prod.fst).toFinset j ⟨r, e6⟩
theorem U75 (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) {E j : Nat} (a90 : Inv L T E j) :
  Inv L T (t6 (Nat.xor M1 (nl L 0)) (Nat.xor M1 (p8 L 0)) TD.1 (Nat.xor TD.2.2.2.1 l8) E) (j + 1) := by
 refine ⟨fun i hi => ?_, fun r e6 h => ?_⟩
 ·unfold t6 V6
  rw [E3, m7]
  simp only [show ¬ i < 64 by omega, decide_false, Bool.and_false]
 unfold t6 V6 at h
 rw [E3, Bool.and_eq_true] at h
 obtain ⟨q7, F3, k78⟩ := (w62 _ _).1 h.1
 rw [E3, Bool.and_eq_true] at k78
 obtain ⟨u51, T86⟩ := k78
 have l68 : r + 64 * q7 < 4096 := by omega
 have a13 := F35 hL l68 (show (r + 64 * q7) / 64 = q7 by omega) (show (r + 64 * q7) % 64 = r by omega) F3 e6 u51
 obtain ⟨Z3, N20, f57, i56⟩ := (a56 _ _).1 T86
 rw [E3, Bool.and_eq_true] at i56
 obtain ⟨Z7, P80⟩ := i56
 rw [j3, (Y2 _).2.2.1, Y6] at P80
 have M75 : decide (r + 64 * q7 - Z3 < 4096) = true ∧ decide ((r + 64 * q7 - Z3) % 64 = 0) = true ∧
   TD.1.testBit ((r + 64 * q7 - Z3) / 64) = false := by
  revert P80
  cases decide (r + 64 * q7 - Z3 < 4096) <;> cases decide ((r + 64 * q7 - Z3) % 64 = 0) <;>
   cases TD.1.testBit ((r + 64 * q7 - Z3) / 64) <;> simp
 obtain ⟨f46, Z28, O8⟩ := M75
 have T55 := of_decide_eq_true f46
 have h61 := of_decide_eq_true Z28
 have G4 : r + 64 * q7 - Z3 = 64 * q7 := by omega
 rw [G4] at Z7 O8
 rw [show 64 * q7 / 64 = q7 by omega, k3] at O8
 unfold t52 at Z7
 rw [E3, Bool.and_eq_true] at Z7
 obtain ⟨G71, -⟩ := Z7
 obtain ⟨p, hp, hP⟩ := (H9 _ _).1 G71
 rw [E3, Bool.and_eq_true] at hP
 obtain ⟨F71, r7⟩ := hP
 have W73 : 64 * q7 + p < 4096 := by omega
 have x63 := K19 hL W73 (show (64 * q7 + p) / 64 = q7 by omega) (show (64 * q7 + p) % 64 = p by omega) F3 hp F71
 obtain ⟨k, hk, P15, P48⟩ := (a74 _ _).1 r7
 rw [E3, Bool.and_eq_true] at P48
 obtain ⟨R1, x6⟩ := P48
 have D5 : 64 * q7 + p - 64 * k < 64 := by
  by_contra hc
  rw [a90.1 _ (by omega)] at R1
  exact Bool.noConfusion R1
 rw [show 64 * q7 + p - 64 * k = p by omega] at R1 x6
 rw [k3] at x6
 exact ⟨⟨p, hp⟩, ⟨q7, F3⟩, a90.2 p hp R1, x6, x63, O8, a13⟩
theorem W54 (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) :
    ∀ (n : Nat) {E j : Nat}, Inv L T E j →
      Inv L T (p7 (Nat.xor M1 (nl L 0)) (Nat.xor M1 (p8 L 0)) TD.1 (Nat.xor TD.2.2.2.1 l8) n E) (j + n)
  | 0, _, _, h => h
  | n + 1, E, j, h => by
    have := W54 k3 Y2 hL n (U75 k3 Y2 hL h)
    rw [show j + 1 + n = j + (n + 1) by omega] at this
    exact this
theorem A49 (ok : Nat → Prop) (b t : Nat) (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e)
  (h : H4 TD L t = true) : ¬ O0 H6 ok T (L.map Prod.fst).toFinset b t := by
 intro d7
 have hI : Inv L T Y5 0 := ⟨fun i hi => by rw [m7]; exact decide_eq_false (by omega), fun _ _ _ => trivial⟩
 have k7 := W54 k3 Y2 hL (2 ^ t) hI
 rw [Nat.zero_add] at k7
 unfold H4 A77 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨r, D9⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_beq_eq_false h)
 have e6 : r < 64 := by
  by_contra hc
  rw [k7.1 r (by omega)] at D9
  exact Bool.noConfusion D9
 exact q59 H6 (C5 T) ok T (fun _ => rfl) d7 ⟨r, e6⟩ (k7.2 r e6 D9)
theorem L6 (ok : Nat → Prop) (b t : Nat) (o2 : (L.map Prod.fst).Nodup)
    (h : K0 L b = true) : ¬ O0 H6 ok T (L.map Prod.fst).toFinset b t := by
  intro e6
  have N6 := f5 H6 (C5 T) ok T (fun _ => rfl) e6
  have S8 : L3 H6 (C5 T) (L.map Prod.fst).toFinset ∅ true :=
    ⟨Finset.empty_subset _, fun i hi => absurd hi (Finset.notMem_empty i),
      fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
  have h1 := N6.2 ∅ true S8
  rw [List.toFinset_card_of_nodup o2, List.length_map, Finset.card_empty] at h1
  unfold K0 at h
  rw [Nat.blt_eq] at h
  simp only [B8] at h1
  omega
end u90
end Q7
namespace P8
def A4 : Nat := 2 ^ 64 - 1
theorem l3 (p : Nat) : A4.testBit p = decide (p < 64) := Nat.testBit_two_pow_sub_one 64 p
theorem I6 : A4 < 2 ^ 64 := by unfold A4; omega
theorem I97 (a : Nat) (ha : a < 2 ^ 64) : A4 ^^^ a < 2 ^ 64 := Nat.xor_lt_two_pow I6 ha
theorem t7 (y : Nat) (hy : y < 2 ^ 64) : y &&& A4 = y := by
 unfold A4; rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hy]
def bitsOf : List Bool → Nat
 | [] => 0
 | b :: l => cond b 1 0 + 2 * bitsOf l
theorem o24 : ∀ (l : List Bool) (n : Nat), (bitsOf l).testBit n = l.getD n false
  | [], n => by simp [bitsOf]
  | b :: l, 0 => by
      have h : (cond b 1 0 + 2 * bitsOf l) % 2 = cond b 1 0 := by cases b <;> simp only [cond] <;> omega
      simp only [bitsOf, Nat.testBit_zero, h, List.getD_cons_zero]
      cases b <;> rfl
  | b :: l, n + 1 => by
      have h : (cond b 1 0 + 2 * bitsOf l) / 2 = bitsOf l := by cases b <;> simp only [cond] <;> omega
      rw [bitsOf, Nat.testBit_succ, h, List.getD_cons_succ, o24 l n]
theorem z77 : ∀ (l : List Bool), bitsOf l < 2 ^ l.length
  | [] => by simp [bitsOf]
  | b :: l => by
      have := z77 l
      rw [bitsOf, List.length_cons, Nat.pow_succ]
      generalize 2 ^ l.length = m at *
      cases b <;> simp only [cond] <;> omega
theorem getD_eq (l : List Bool) (n : Nat) : l.getD n false = (l[n]?).getD false := by
 rw [List.getD_eq_getElem?_getD]
def l7 (i : Nat) : Nat := ((List.range 64).filter (fun p => p.testBit i)).foldr (fun p acc => acc ||| (1 <<< p)) 0
def j6 : List Nat := (List.range 6).map l7
theorem V62 : ∀ i < 6, l7 i = bitsOf ((List.range 64).map (fun p => p.testBit i)) := by
 decide +kernel
theorem R87 (i : Nat) (hi : i < 6) : l7 i < 2 ^ 64 := by
 rw [V62 i hi]
 have := z77 ((List.range 64).map (fun p => p.testBit i))
 simpa using this
theorem m72 (i : Nat) (hi : i < 6) (p : Nat) (hp : p < 64) : (l7 i).testBit p = p.testBit i := by
 rw [V62 i hi, o24, getD_eq, List.getElem?_map, List.getElem?_range hp]; rfl
theorem k1 : ∀ v ∈ j6, v < 2 ^ 64 := by
 intro v hv
 simp only [j6, List.mem_map, List.mem_range] at hv
 obtain ⟨i, hi, rfl⟩ := hv
 exact R87 i hi
open PEqualNP.CircuitLowerBounds in
def S9 : GateOp → List Nat → Nat
 | GateOp.and, xs => xs.foldr (fun x y => x &&& y) A4
 | GateOp.or, xs => xs.foldr (fun x y => x ||| y) 0
 | GateOp.not, xs => A4 ^^^ xs.headD 0
 | _, _ => 0
open PEqualNP.CircuitLowerBounds in
def l6 (w : List Nat) (g : Gate) : List Nat := w ++ [S9 g.op (g.inputs.map fun i => w.getD i 0)]
open PEqualNP.CircuitLowerBounds in
def X6 (O3 : List Gate) : List Nat := O3.foldl l6 j6
open PEqualNP.CircuitLowerBounds in
def C6 (op : GateOp) : Prop := op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not
def X0 (p : Nat) : List Bool := List.ofFn (fun i : Fin 6 => p.testBit i)
theorem o61 : ∀ p < 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i) = p := by
 simp only [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_six]
 decide +kernel
theorem h42 (p : Nat) (hp : p < 64) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x &&& y) A4).testBit p = (xs.map fun v => v.testBit p).all id
  | [] => by simp [l3, hp]
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_and, h42 p hp xs]; simp
theorem o89 (p : Nat) : ∀ xs : List Nat,
    (xs.foldr (fun x y => x ||| y) 0).testBit p = (xs.map fun v => v.testBit p).any id
  | [] => by simp
  | x :: xs => by
      rw [List.foldr_cons, Nat.testBit_or, o89 p xs]; simp
open PEqualNP.CircuitLowerBounds in
theorem M18 (op : GateOp) (g3 : C6 op) (xs : List Nat) (p : Nat) (hp : p < 64) :
  (S9 op xs).testBit p = op.eval (xs.map fun v => v.testBit p) := by
 rcases g3 with rfl | rfl | rfl
 ·exact h42 p hp xs
 ·exact o89 p xs
 ·show (A4 ^^^ xs.headD 0).testBit p = !((xs.map fun v => v.testBit p).headD false)
  rw [Nat.testBit_xor, l3, decide_eq_true hp]
  cases xs <;> simp
theorem H26 : ∀ xs : List Nat, xs.foldr (fun x y => x &&& y) A4 < 2 ^ 64
 | [] => I6
 | x :: xs => Nat.and_lt_two_pow x (H26 xs)
theorem T41 : ∀ xs : List Nat, (∀ v ∈ xs, v < 2 ^ 64) → xs.foldr (fun x y => x ||| y) 0 < 2 ^ 64
 | [], _ => by decide
 | x :: xs, h => Nat.or_lt_two_pow (h x (by simp)) (T41 xs (fun v hv => h v (by simp [hv])))
open PEqualNP.CircuitLowerBounds in
theorem y8 (op : GateOp) (xs : List Nat) (h : ∀ v ∈ xs, v < 2 ^ 64) : S9 op xs < 2 ^ 64 := by
  cases op with
  | and => exact H26 xs
  | or => exact T41 xs h
  | not =>
    apply I97
    cases xs with
    | nil => show 0 < 2 ^ 64; decide
    | cons x xs => exact h x (by simp)
  | mod m => show 0 < 2 ^ 64; decide
  | maj => show 0 < 2 ^ 64; decide
theorem F9 (w : List Nat) (p i : Nat) : (w.getD i 0).testBit p = (w.map fun v => v.testBit p).getD i false := by
 rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
 cases w[i]? <;> simp
theorem I1 (w : List Nat) (hw : ∀ v ∈ w, v < 2 ^ 64) (i : Nat) : w.getD i 0 < 2 ^ 64 := by
 rw [List.getD_eq_getElem?_getD]
 cases h : w[i]? with
 | none => show 0 < 2 ^ 64; decide
 | some v => exact hw v (List.mem_of_getElem? h)
open PEqualNP.CircuitLowerBounds in
theorem f1 (p : Nat) (hp : p < 64) : ∀ (O3 : List Gate) (w : List Nat) (w' : List Bool),
    (∀ g ∈ O3, C6 g.op) → w.map (fun v => v.testBit p) = w' → (∀ v ∈ w, v < 2 ^ 64) →
    (O3.foldl l6 w).map (fun v => v.testBit p) =
      O3.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w' ∧
    ∀ v ∈ O3.foldl l6 w, v < 2 ^ 64
  | [], w, w', _, h, W9 => ⟨h, W9⟩
  | g :: O3, w, w', g3, h, W9 => by
      rw [List.foldl_cons, List.foldl_cons]
      apply f1 p hp O3
      · exact fun g' hg' => g3 g' (by simp [hg'])
      · rw [l6, List.map_append, h, List.map_cons, List.map_nil,
          M18 g.op (g3 g (by simp)) _ p hp, List.map_map]
        congr 3
        apply List.map_congr_left
        intro i _
        simp only [Function.comp, F9, h]
      · intro v hv
        rw [l6, List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact W9 v hv
        · apply y8
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨i, _, rfl⟩ := hx
          exact I1 w W9 i
theorem Z84 (p : Nat) (hp : p < 64) : j6.map (fun v => v.testBit p) = X0 p := by
 simp only [j6, List.map_map, X0]
 have : ∀ i ∈ List.range 6, ((fun v : Nat => v.testBit p) ∘ l7) i = p.testBit i := by
  intro i hi; exact m72 i (List.mem_range.mp hi) p hp
 rw [List.map_congr_left this]
 rfl
theorem G0 (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ p < 64, x.testBit p = y.testBit p) :
  x = y := by
 apply Nat.eq_of_testBit_eq
 intro p
 rcases Nat.lt_or_ge p 64 with hp | hp
 ·exact h p hp
 ·rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hp)),
   Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))]
open PEqualNP.CircuitLowerBounds in
theorem p12 (T s : Nat) (k3 : T < 2 ^ 64)
    (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s) :
    ∃ (O3 : List Gate) (o : Nat), (∀ g ∈ O3, C6 g.op ∧ g.inputs.length ≤ 2) ∧ O3.length ≤ s ∧
      (X6 O3).getD o 0 = T ∧ ∀ v ∈ X6 O3, v < 2 ^ 64 := by
  obtain ⟨C, w4, l0, K2⟩ := h
  have g3 : ∀ g ∈ C.gates, C6 g.op := by
    intro g hg
    have := (w4 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have D5 := (f1 0 (by decide) C.gates j6 _ g3 rfl k1).2
  refine ⟨C.gates, C.output, fun g hg => ⟨g3 g hg, (w4 g hg).2⟩, l0, ?_, D5⟩
  apply G0 _ _ (I1 _ D5 _) k3
  intro p hp
  have hw := (f1 p hp C.gates j6 (X0 p) g3 (Z84 p hp) k1).1
  have he : C.eval (X0 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    K2 (fun i : Fin 6 => p.testBit i)
  rw [o61 p hp] at he
  rw [← he, F9]
  show _ = (C.wires (X0 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
abbrev k8 := PEqualNP.CircuitLowerBounds.GateOp × List Nat
def O2 (g : k8) : Nat := S9 g.1 g.2
def u4 (L : List k8) : List Nat := L.map O2
def o0 : List Nat → List k8 → Prop
 | _, [] => True
 | A, g :: L => (∀ x ∈ g.2, x ∈ A ∨ x = 0 ∨ x = A4) ∧ o0 (A ++ [O2 g]) L
open PEqualNP.CircuitLowerBounds in
def W7 : List Nat → List Gate → List k8
 | _, [] => []
 | w, g :: O3 => (g.op, g.inputs.map fun i => w.getD i 0) :: W7 (l6 w g) O3
open PEqualNP.CircuitLowerBounds in
theorem P5 : ∀ (O3 : List Gate) (w : List Nat),
    o0 w (W7 w O3) ∧ w ++ u4 (W7 w O3) = O3.foldl l6 w ∧ (W7 w O3).length = O3.length ∧
    ∀ g ∈ W7 w O3, ∃ S0 ∈ O3, g.1 = S0.op ∧ g.2.length = S0.inputs.length
  | [], w => ⟨trivial, by simp [u4, W7], rfl, by simp [W7]⟩
  | g :: O3, w => by
      obtain ⟨h1, h2, m0, X9⟩ := P5 O3 (l6 w g)
      refine ⟨⟨?_, h1⟩, ?_, by simp [W7, m0], ?_⟩
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD]
        cases h : w[i]? with
        | none => exact Or.inr (Or.inl rfl)
        | some v => exact Or.inl (List.mem_of_getElem? h)
      · rw [List.foldl_cons, ← h2, W7, u4, List.map_cons, l6]
        simp [u4, O2]
      · intro g' hg'
        simp only [W7, List.mem_cons] at hg'
        rcases hg' with rfl | hg'
        · exact ⟨g, by simp, rfl, by simp⟩
        · obtain ⟨S0, J9, e1, e2⟩ := X9 g' hg'
          exact ⟨S0, by simp [J9], e1, e2⟩
theorem r84 (T : Nat) (z9 : T ≠ 0)
    (O3 : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hg : ∀ g ∈ O3, C6 g.op ∧ g.inputs.length ≤ 2) (y2 : (X6 O3).getD o 0 = T) :
    ∃ L : List k8, o0 j6 L ∧ L.length = O3.length ∧ (∀ g ∈ L, C6 g.1 ∧ g.2.length ≤ 2) ∧
      T ∈ j6 ++ u4 L := by
  obtain ⟨h1, h2, m0, X9⟩ := P5 O3 j6
  refine ⟨W7 j6 O3, h1, m0, ?_, ?_⟩
  · intro g hg'
    obtain ⟨S0, J9, e1, e2⟩ := X9 g hg'
    rw [e1, e2]; exact hg S0 J9
  · rw [h2]
    rw [X6, List.getD_eq_getElem?_getD] at y2
    cases h : (O3.foldl l6 j6)[o]? with
    | none => rw [h] at y2; exact absurd y2.symm z9
    | some v => rw [h] at y2; subst y2; exact List.mem_of_getElem? h
open PEqualNP.CircuitLowerBounds in
def b4 : List Nat → List k8 → Prop
  | _, [] => True
  | A, g :: L => O2 g ∉ A ∧ (O2 g ≠ 0 ∧ O2 g ≠ A4) ∧
      ((∃ x y, (g.1 = GateOp.and ∨ g.1 = GateOp.or) ∧ g.2 = [x, y] ∧ x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ x ≠ A4 ^^^ y) ∨
       (∃ x, g.1 = GateOp.not ∧ g.2 = [x] ∧ x ∈ A)) ∧
      (L = [] ∨ ∃ g' ∈ L, O2 g ∈ g'.2) ∧ b4 (A ++ [O2 g]) L
def Y0 (C : List Nat) (u : Nat) : Prop := u ∈ C ∨ u = 0 ∨ u = A4
open PEqualNP.CircuitLowerBounds in
def Q3 : k8 → k8
 | (GateOp.not, xs) => (GateOp.not, [xs.headD 0])
 | g => g
def q8 (C : List Nat) (u : Nat) : Bool := decide (u ∈ C) || u == 0 || u == A4
def W4 (T u : Nat) (R : List k8) : Bool := (R.isEmpty && u == T) || R.any (fun g' => decide (u ∈ g'.2))
def G9 (T : Nat) : List Nat → List k8 → List k8
  | _, [] => []
  | C, g :: L =>
    if q8 C (O2 g) then G9 T C L
    else if W4 T (O2 g) (G9 T (C ++ [O2 g]) L) then Q3 g :: G9 T (C ++ [O2 g]) L
    else G9 T (C ++ [O2 g]) L
theorem v7 (T : Nat) (C : List Nat) (g : k8) (L : List k8) : G9 T C (g :: L) =
  if q8 C (O2 g) then G9 T C L
  else if W4 T (O2 g) (G9 T (C ++ [O2 g]) L) then Q3 g :: G9 T (C ++ [O2 g]) L
  else G9 T (C ++ [O2 g]) L := rfl
theorem p5 (C : List Nat) (u : Nat) : q8 C u = true ↔ Y0 C u := by
 simp [q8, Y0, or_assoc]
theorem n8 (T u : Nat) (R : List k8) : W4 T u R = true ↔ (R = [] ∧ u = T) ∨ ∃ g' ∈ R, u ∈ g'.2 := by
 simp [W4, List.any_eq_true]
open PEqualNP.CircuitLowerBounds in
theorem A6 (g : k8) : O2 (Q3 g) = O2 g := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem g2 (T : Nat) : ∀ (L : List k8) (C : List Nat), (G9 T C L).length ≤ L.length
  | [], _ => by simp [G9]
  | g :: L, C => by
      rw [v7]
      have h1 := g2 T L C
      have h2 := g2 T L (C ++ [O2 g])
      split
      · simp; omega
      · split
        · simp; omega
        · simp; omega
theorem I5 (T : Nat) : ∀ (L : List k8) (C : List Nat), G9 T C L ≠ [] →
    (u4 (G9 T C L)).getLast? = some T
  | [], _, h => absurd rfl h
  | g :: L, C, h => by
      rw [v7] at h ⊢
      split
      · rw [if_pos (by assumption)] at h; exact I5 T L C h
      · rw [if_neg (by assumption)] at h
        split
        · rename_i hk
          rw [n8] at hk
          cases d7 : G9 T (C ++ [O2 g]) L with
          | nil =>
            rw [d7] at hk
            rcases hk with ⟨_, hu⟩ | ⟨g', hg', _⟩
            · simp [u4, A6, hu]
            · simp at hg'
          | cons d48 R =>
            have := I5 T L (C ++ [O2 g]) (by rw [d7]; simp)
            rw [d7] at this
            simpa [u4, List.getLast?_cons_cons] using this
        · rw [if_neg (by assumption)] at h; exact I5 T L _ h
theorem K12 {C : List Nat} {x : Nat} (u : Nat) (h : Y0 C x) : Y0 (C ++ [u]) x := by
 rcases h with h | h | h
 ·exact Or.inl (List.mem_append_left _ h)
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr h)
theorem j7 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) {x : Nat} (h : Y0 C x) : x < 2 ^ 64 := by
 rcases h with h | rfl | rfl
 ·exact hC x h
 ·exact Nat.two_pow_pos 64
 ·exact I6
theorem e5 (T : Nat) (y4 : T ≠ 0) (u0 : T ≠ A4) : ∀ (L : List k8) (C D : List Nat), o0 D L →
    (∀ x ∈ D, Y0 C x) → T ∈ D ++ u4 L → G9 T C L = [] → T ∈ C
  | [], C, D, _, hD, k3, _ => by
      simp [u4] at k3
      rcases hD T k3 with h | h | h
      · exact h
      · exact absurd h y4
      · exact absurd h u0
  | g :: L, C, D, ⟨_, hw⟩, hD, k3, h => by
      have B18 : T ∈ (D ++ [O2 g]) ++ u4 L := by simpa [u4] using k3
      rw [v7] at h
      split at h
      · rename_i hd
        rw [p5] at hd
        apply e5 T y4 u0 L C _ hw _ B18 h
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · split at h
        · cases h
        · rename_i hk
          have hC := e5 T y4 u0 L (C ++ [O2 g]) _ hw (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact K12 _ (hD x hx)
            · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))) B18 h
          rcases List.mem_append.mp hC with hC | hC
          · exact hC
          · rw [List.mem_singleton] at hC
            exact absurd ((n8 _ _ _).mpr (Or.inl ⟨h, hC.symm⟩)) hk
theorem T4 (y : Nat) (hy : y < 2 ^ 64) (p : Nat) (hp : 64 ≤ p) : y.testBit p = false :=
 Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hp))
theorem B20 (y : Nat) (hy : y < 2 ^ 64) : A4 &&& y = y := by
 rw [Nat.and_comm]; exact t7 y hy
theorem n53 (y : Nat) (hy : y < 2 ^ 64) : A4 ||| y = A4 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, l3]
 rcases Nat.lt_or_ge p 64 with h | h
 ·simp [h]
 ·simp [Nat.not_lt.mpr h, T4 y hy p h]
theorem N73 (y : Nat) (hy : y < 2 ^ 64) : (A4 ^^^ y) &&& y = 0 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_and, Nat.testBit_xor, l3, Nat.zero_testBit]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, T4 y hy p h]
theorem u74 (y : Nat) (hy : y < 2 ^ 64) : (A4 ^^^ y) ||| y = A4 := by
 apply Nat.eq_of_testBit_eq; intro p
 rw [Nat.testBit_or, Nat.testBit_xor, l3]
 rcases Nat.lt_or_ge p 64 with h | h
 ·cases y.testBit p <;> simp [h]
 ·simp [Nat.not_lt.mpr h, T4 y hy p h]
theorem x49 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : Y0 C x) (hy : Y0 C y)
  (hu : ¬ Y0 C (x &&& y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ A4 ^^^ y := by
 have d0 := j7 hC hx
 have Q0 := j7 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.zero_and y))) hu
  ·exact absurd (by rw [B20 y Q0]; exact hy) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (Or.inr (Or.inl (Nat.and_zero x))) hu
  ·exact absurd (by rw [t7 x d0]; exact hx) hu
 ·rintro rfl; exact hu (by rw [Nat.and_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inl (N73 y Q0)))
theorem z84 {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (x y : Nat) (hx : Y0 C x) (hy : Y0 C y)
  (hu : ¬ Y0 C (x ||| y)) : x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ x ≠ A4 ^^^ y := by
 have d0 := j7 hC hx
 have Q0 := j7 hC hy
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rcases hx with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.zero_or]; exact hy) hu
  ·exact absurd (Or.inr (Or.inr (n53 y Q0))) hu
 ·rcases hy with h | rfl | rfl
  ·exact h
  ·exact absurd (by rw [Nat.or_zero]; exact hx) hu
  ·exact absurd (Or.inr (Or.inr (by rw [Nat.or_comm]; exact n53 x d0))) hu
 ·rintro rfl; exact hu (by rw [Nat.or_self]; exact hx)
 ·intro e; subst e; exact hu (Or.inr (Or.inr (u74 y Q0)))
theorem P54 {C : List Nat} (x : Nat) (hx : Y0 C x) (hu : ¬ Y0 C (A4 ^^^ x)) : x ∈ C := by
 rcases hx with h | rfl | rfl
 ·exact h
 ·exact absurd (Or.inr (Or.inr (Nat.xor_zero A4))) hu
 ·exact absurd (Or.inr (Or.inl (Nat.xor_self A4))) hu
open PEqualNP.CircuitLowerBounds in
theorem shape {C : List Nat} (hC : ∀ v ∈ C, v < 2 ^ 64) (g : k8) (g3 : C6 g.1) (W9 : g.2.length ≤ 2)
    (A9 : ∀ x ∈ g.2, Y0 C x) (hu : ¬ Y0 C (O2 g)) :
    (∃ x y, ((Q3 g).1 = GateOp.and ∨ (Q3 g).1 = GateOp.or) ∧ (Q3 g).2 = [x, y] ∧ x ∈ C ∧ y ∈ C ∧
      x ≠ y ∧ x ≠ A4 ^^^ y) ∨ (∃ x, (Q3 g).1 = GateOp.not ∧ (Q3 g).2 = [x] ∧ x ∈ C) := by
  obtain ⟨o, l⟩ := g
  simp only at g3 W9 A9
  rcases g3 with rfl | rfl | rfl
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inr rfl)) hu
    · exfalso; apply hu
      show Y0 C (x &&& A4)
      rw [t7 x (j7 hC (A9 x (by simp)))]; exact A9 x (by simp)
    · left
      have e : O2 (GateOp.and, [x, y]) = x &&& y := by
        show x &&& (y &&& A4) = x &&& y
        rw [t7 y (j7 hC (A9 y (by simp)))]
      rw [e] at hu
      exact ⟨x, y, Or.inl rfl, rfl, x49 hC x y (A9 x (by simp)) (A9 y (by simp)) hu⟩
    · simp at W9
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · exact absurd (Or.inr (Or.inl rfl)) hu
    · exfalso; apply hu
      show Y0 C (x ||| 0)
      rw [Nat.or_zero]; exact A9 x (by simp)
    · left
      have e : O2 (GateOp.or, [x, y]) = x ||| y := by
        show x ||| (y ||| 0) = x ||| y
        rw [Nat.or_zero]
      rw [e] at hu
      exact ⟨x, y, Or.inr rfl, rfl, z84 hC x y (A9 x (by simp)) (A9 y (by simp)) hu⟩
    · simp at W9
  · right
    refine ⟨l.headD 0, rfl, rfl, P54 _ ?_ hu⟩
    cases l with
    | nil => exact Or.inr (Or.inl rfl)
    | cons x l => exact A9 x (by simp)
theorem X8 (T : Nat) : ∀ (L : List k8) (C D B : List Nat), o0 D L → (∀ x ∈ D, Y0 C x) →
    (∀ g ∈ L, C6 g.1 ∧ g.2.length ≤ 2) → (∀ v ∈ C, v < 2 ^ 64) → (∀ x ∈ B, x ∈ C) →
    (∀ x ∈ C, (∃ g ∈ G9 T C L, x ∈ g.2) → x ∈ B) → b4 B (G9 T C L)
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | g :: L, C, D, B, ⟨N4, hw⟩, hD, hg, hC, b9, N6 => by
      have A9 : ∀ x ∈ g.2, Y0 C x := by
        intro x hx
        rcases N4 x hx with h | h | h
        · exact hD x h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have z7 : ∀ g' ∈ L, C6 g'.1 ∧ g'.2.length ≤ 2 := fun g' hg' => hg g' (by simp [hg'])
      rw [v7] at N6 ⊢
      split
      · rename_i hd
        rw [if_pos hd] at N6
        rw [p5] at hd
        apply X8 T L C _ B hw _ z7 hC b9 N6
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hD x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hd
      · rename_i hd
        rw [if_neg hd] at N6
        have Z9 : ¬ Y0 C (O2 g) := fun h => hd ((p5 _ _).mpr h)
        have L62 : ∀ x ∈ D ++ [O2 g], Y0 (C ++ [O2 g]) x := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact K12 _ (hD x hx)
          · rw [List.mem_singleton] at hx; subst hx; exact Or.inl (List.mem_append_right _ (by simp))
        have p4 : ∀ v ∈ C ++ [O2 g], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hC v hv
          · rw [List.mem_singleton] at hv; subst hv
            exact y8 _ _ (fun x hx => j7 hC (A9 x hx))
        split
        · rename_i hk
          rw [if_pos hk] at N6
          rw [n8] at hk
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [A6]; exact fun h => Z9 (Or.inl (b9 _ h))
          · rw [A6]; exact ⟨fun h => Z9 (Or.inr (Or.inl h)), fun h => Z9 (Or.inr (Or.inr h))⟩
          · have s5 : ∀ x ∈ (Q3 g).2, x ∈ C → x ∈ B := fun x hx h36 =>
              N6 x h36 ⟨Q3 g, List.mem_cons_self .., hx⟩
            rcases shape hC g (hg g (by simp)).1 (hg g (by simp)).2 A9 Z9 with
              ⟨x, y, g3, h2, hx, hy, l2, hc⟩ | ⟨x, g3, h2, hx⟩
            · exact Or.inl ⟨x, y, g3, h2, s5 x (by simp [h2]) hx, s5 y (by simp [h2]) hy, l2, hc⟩
            · exact Or.inr ⟨x, g3, h2, s5 x (by simp [h2]) hx⟩
          · rw [A6]
            rcases hk with ⟨h, _⟩ | h
            · exact Or.inl h
            · exact Or.inr h
          · rw [A6]
            apply X8 T L (C ++ [O2 g]) _ (B ++ [O2 g]) hw L62 z7 p4
            · intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact List.mem_append_left _ (b9 x hx)
              · exact List.mem_append_right _ hx
            · intro x hx e6
              rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨g', hg', E94⟩ := e6
                exact List.mem_append_left _ (N6 x hx ⟨g', List.mem_cons_of_mem _ hg', E94⟩)
              · exact List.mem_append_right _ hx
        · rename_i hk
          rw [if_neg hk] at N6
          apply X8 T L (C ++ [O2 g]) _ B hw L62 z7 p4
          · intro x hx; exact List.mem_append_left _ (b9 x hx)
          · intro x hx e6
            rcases List.mem_append.mp hx with hx | hx
            · exact N6 x hx e6
            · rw [List.mem_singleton] at hx; subst hx
              exact absurd ((n8 _ _ _).mpr (Or.inr e6)) hk
theorem normalize (T : Nat) (z9 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (L : List k8) (I4 : o0 j6 L)
    (hg : ∀ g ∈ L, C6 g.1 ∧ g.2.length ≤ 2) (k3 : T ∈ j6 ++ u4 L) :
    ∃ P3 : List k8, b4 j6 P3 ∧ P3.length ≤ L.length ∧
      ((P3 = [] ∧ T ∈ j6) ∨ (u4 P3).getLast? = some T) := by
  have W3 : ∀ x ∈ j6, Y0 j6 x := fun x hx => Or.inl hx
  refine ⟨G9 T j6 L, X8 T L j6 j6 j6 I4 W3 hg k1 (fun x hx => hx) (fun x hx _ => hx),
    g2 T L j6, ?_⟩
  by_cases he : G9 T j6 L = []
  · exact Or.inl ⟨he, e5 T z9.1 z9.2 L j6 j6 I4 W3 k3 he⟩
  · exact Or.inr (I5 T L j6 he)
end P8
namespace P8
open t4
def x8 (w : Nat) : Prop := w < 2 ^ 64 ∧ w ≠ 0 ∧ w ≠ Y5
abbrev W0 (T : Nat) (S : List Nat) (b t : Nat) : Prop := O0 H6 x8 T S.toFinset b t
section o11
variable {W P : Type} [DecidableEq W] (ev : W → P → Bool) (ok : W → Prop) (H7 : W)
theorem K4 (b t : Nat) : O0 ev ok H7 {H7} b t := fun _ K9 => K9.1 b t
theorem U5 {S S' : Finset W} {b t : Nat} (hs : U7 ev ok S S') (h : O0 ev ok H7 S' b t) :
  O0 ev ok H7 S b (t + 1) := fun Q K9 => K9.2.1 S S' b t hs (h Q K9)
theorem A1 {S S' : Finset W} {b t : Nat} (hs : z6 ev ok S S') (h : O0 ev ok H7 S' b t) :
  O0 ev ok H7 S (b + 1) t := fun Q K9 => K9.2.2 S S' b t hs (h Q K9)
theorem j65 {S : Finset W} {b t : Nat} (h : O0 ev ok H7 S b t) :
  ∀ b', b ≤ b' → O0 ev ok H7 S b' t := by
 refine h (fun S b t => ∀ b', b ≤ b' → O0 ev ok H7 S b' t) ⟨?_, ?_, ?_⟩
 ·intro b t b' _
  exact K4 ev ok H7 b' t
 ·intro S S' b t hs K9 b' hb
  exact U5 ev ok H7 hs (K9 b' hb)
 ·intro S S' b t hs K9 b' hb
  obtain ⟨i5, rfl⟩ : ∃ i5, b' = i5 + 1 := ⟨b' - 1, by omega⟩
  exact A1 ev ok H7 hs (K9 i5 (by omega))
theorem U92 {S : Finset W} {b t : Nat} (h : O0 ev ok H7 S b t) :
    S = {H7} ∨ (∃ t' S', t = t' + 1 ∧ U7 ev ok S S' ∧ O0 ev ok H7 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ z6 ev ok S S' ∧ O0 ev ok H7 S' b' t) := by
  refine (h (fun S b t => (S = {H7} ∨ (∃ t' S', t = t' + 1 ∧ U7 ev ok S S' ∧ O0 ev ok H7 S' b t') ∨
      (∃ b' S', b = b' + 1 ∧ z6 ev ok S S' ∧ O0 ev ok H7 S' b' t)) ∧ O0 ev ok H7 S b t)
    ⟨?_, ?_, ?_⟩).1
  · intro b t
    exact ⟨Or.inl rfl, K4 ev ok H7 b t⟩
  · intro S S' b t hs K9
    exact ⟨Or.inr (Or.inl ⟨t, S', rfl, hs, K9.2⟩), U5 ev ok H7 hs K9.2⟩
  · intro S S' b t hs K9
    exact ⟨Or.inr (Or.inr ⟨b, S', rfl, hs, K9.2⟩), A1 ev ok H7 hs K9.2⟩
end o11
def R0 (T : Nat) (L : List k8) (v : Nat) : Bool := L.any (fun g => decide (v ∈ g.2)) || v == T
open PEqualNP.CircuitLowerBounds in
def F8 (g : k8) : Bool :=
 match g.1 with
 | GateOp.not => true
 | _ => false
def O6 : List k8 → Nat
 | [] => 0
 | g :: L => cond (F8 g) 1 0 + O6 L
def M0 : List k8 → Nat
 | [] => 0
 | g :: L => cond (F8 g) 0 1 + M0 L
theorem B2 : ∀ L : List k8, M0 L + O6 L = L.length
  | [] => rfl
  | g :: L => by
      have := B2 L
      simp only [M0, O6, List.length_cons]
      cases F8 g <;> simp only [cond] <;> omega
theorem x5 (T : Nat) (g : k8) (L : List k8) (v : Nat) :
  R0 T (g :: L) v = (decide (v ∈ g.2) || R0 T L v) := by
 simp only [R0, List.any_cons, Bool.or_assoc]
theorem a96 : Y5 = A4 := by rw [B9]; rfl
theorem T73 (T : Nat) (L : List k8) (A : List Nat) (x y u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : R0 T L u = true) :
    ((A ++ [u]).filter (R0 T L)).toFinset =
      insert u (k9 (R0 T L y) y (k9 (R0 T L x) x (A.filter (R0 T ((o, [x, y]) :: L))).toFinset)) := by
  ext v
  simp only [Finset.mem_insert, I2, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [x5]
  constructor
  · rintro ⟨hv | rfl, h⟩
    · exact Or.inr ⟨⟨⟨hv, by rw [h, Bool.or_true]⟩, fun e => e ▸ h⟩, fun e => e ▸ h⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨⟨⟨hv, h1⟩, h2⟩, m0⟩)
    · exact ⟨Or.inr rfl, hu⟩
    · refine ⟨Or.inl hv, ?_⟩
      by_cases ex : v = x
      · subst ex; exact h2 rfl
      · by_cases q62 : v = y
        · subst q62; exact m0 rfl
        · have e : decide (v ∈ [x, y]) = false := by simp [ex, q62]
          rw [e, Bool.false_or] at h1
          exact h1
theorem C15 (T : Nat) (L : List k8) (A : List Nat) (x u : Nat) (o : PEqualNP.CircuitLowerBounds.GateOp)
    (hu : R0 T L u = true) :
    ((A ++ [u]).filter (R0 T L)).toFinset =
      insert u (k9 (R0 T L x) x (A.filter (R0 T ((o, [x]) :: L))).toFinset) := by
  ext v
  simp only [Finset.mem_insert, I2, List.mem_toFinset, List.mem_filter, List.mem_append,
    List.mem_singleton]
  rw [x5]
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
theorem s9 (T : Nat) (L : List k8) (A : List Nat) (o : PEqualNP.CircuitLowerBounds.GateOp) (l : List Nat)
  (x : Nat) (hx : x ∈ A) (d0 : x ∈ l) : x ∈ (A.filter (R0 T ((o, l) :: L))).toFinset := by
 rw [List.mem_toFinset, List.mem_filter, x5]
 exact ⟨hx, by simp [d0]⟩
theorem last_cons (T : Nat) (g : k8) (L : List k8) (h : (u4 (g :: L)).getLast? = some T) :
  (L = [] ∧ O2 g = T) ∨ (u4 L).getLast? = some T := by
 cases L with
 | nil => left; simpa [u4] using h
 | cons g' L => right; simpa [u4, List.getLast?_cons_cons] using h
theorem N0 (T : Nat) : ∀ (L : List k8) (A : List Nat), b4 A L → (∀ v ∈ A, v < 2 ^ 64) →
    ((L = [] ∧ T ∈ A) ∨ (u4 L).getLast? = some T) →
    O0 H6 x8 T (A.filter (R0 T L)).toFinset (M0 L) (O6 L)
  | [], A, _, _, W9 => by
      have k3 : T ∈ A := by
        rcases W9 with ⟨_, h⟩ | h
        · exact h
        · simp [u4] at h
      have e : (A.filter (R0 T [])).toFinset = {T} := by
        ext v
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, R0, List.any_nil, Bool.false_or,
          beq_iff_eq]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨k3, rfl⟩
      rw [e]
      exact K4 H6 x8 T _ _
  | g :: L, A, ⟨U35, ⟨C9, hm⟩, K33, w94, I17⟩, W3, W9 => by
      have n27 : (L = [] ∧ O2 g = T) ∨ (u4 L).getLast? = some T := by
        rcases W9 with ⟨h, _⟩ | h
        · exact absurd h (List.cons_ne_nil _ _)
        · exact last_cons T g L h
      have hu : R0 T L (O2 g) = true := by
        rcases w94 with h | ⟨g', hg', hv⟩
        · rcases n27 with ⟨_, e⟩ | h'
          · simp [R0, e]
          · subst h; simp [u4] at h'
        · simp only [R0, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          exact Or.inl ⟨g', hg', hv⟩
      have hlast : (L = [] ∧ T ∈ A ++ [O2 g]) ∨ (u4 L).getLast? = some T := by
        rcases n27 with ⟨h, e⟩ | h
        · exact Or.inl ⟨h, by rw [e]; simp⟩
        · exact Or.inr h
      obtain ⟨o, l⟩ := g
      have j5 : ∀ (D5 : O2 (o, l) < 2 ^ 64), x8 (O2 (o, l)) := fun D5 =>
        ⟨D5, C9, by rw [a96]; exact hm⟩
      rcases K33 with ⟨x, y, x1, P44, hx, hy, l2, _⟩ | ⟨x, x1, N43, hx⟩
      · simp only at x1 P44
        subst P44
        have D5 : O2 (o, [x, y]) < 2 ^ 64 := y8 _ _ (by
          intro v hv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
          rcases hv with rfl | rfl
          · exact W3 _ hx
          · exact W3 _ hy)
        have m9 : ∀ v ∈ A ++ [O2 (o, [x, y])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact W3 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact D5
        have b0 := N0 T L (A ++ [O2 (o, [x, y])]) I17 m9 hlast
        rw [T73 T L A x y _ o hu] at b0
        have Q8 : M0 ((o, [x, y]) :: L) = M0 L + 1 := by
          rcases x1 with rfl | rfl <;> simp only [M0, F8, cond] <;> omega
        have K1 : O6 ((o, [x, y]) :: L) = O6 L := by
          rcases x1 with rfl | rfl <;> simp only [O6, F8, cond] <;> omega
        rw [Q8, K1]
        have m6 : O2 (o, [x, y]) ∉ (A.filter (R0 T ((o, [x, y]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => U35 h.1
        rcases x1 with rfl | rfl
        · refine A1 H6 x8 T ⟨x, y, _, false, _, _, s9 T L A _ _ x hx (by simp),
            s9 T L A _ _ y hy (by simp), l2, m6, j5 D5, ?_, rfl⟩ b0
          intro i
          show (x &&& (y &&& A4)).testBit i.val = (x.testBit i.val && y.testBit i.val)
          rw [Nat.testBit_and, Nat.testBit_and, l3, decide_eq_true i.isLt, Bool.and_true]
        · refine A1 H6 x8 T ⟨x, y, _, true, _, _, s9 T L A _ _ x hx (by simp),
            s9 T L A _ _ y hy (by simp), l2, m6, j5 D5, ?_, rfl⟩ b0
          intro i
          show (x ||| (y ||| 0)).testBit i.val = (x.testBit i.val || y.testBit i.val)
          rw [Nat.or_zero, Nat.testBit_or]
      · simp only at x1 N43
        subst N43
        subst x1
        have D5 : O2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) < 2 ^ 64 := I97 x (W3 x hx)
        have m9 : ∀ v ∈ A ++ [O2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x])], v < 2 ^ 64 := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact W3 v hv
          · rw [List.mem_singleton] at hv; rw [hv]; exact D5
        have b0 := N0 T L _ I17 m9 hlast
        rw [C15 T L A x _ _ hu] at b0
        have Q8 : M0 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = M0 L := by
          simp only [M0, F8, cond]; omega
        have K1 : O6 ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L) = O6 L + 1 := by
          simp only [O6, F8, cond]; omega
        rw [Q8, K1]
        have m6 : O2 (PEqualNP.CircuitLowerBounds.GateOp.not, [x]) ∉
            (A.filter (R0 T ((PEqualNP.CircuitLowerBounds.GateOp.not, [x]) :: L))).toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact fun h => U35 h.1
        refine U5 H6 x8 T ⟨x, _, _, s9 T L A _ _ x hx (by simp), m6, j5 D5, ?_, rfl⟩ b0
        intro i
        show (A4 ^^^ x).testBit i.val = !x.testBit i.val
        rw [Nat.testBit_xor, l3, decide_eq_true i.isLt]
        cases x.testBit i.val <;> rfl
end P8
namespace P8
open t4
def K7 (S : List Nat) (g : Nat) : Bool := S.any (fun v => v == g) || g == 0 || g == Y5
def v5 (k : Bool) (w : Nat) (S : List Nat) : List Nat := cond k S (S.filter (fun v => v != w))
def P9 (c : Bool) (a d : Nat) : Nat := cond c (a ||| d) (a &&& d)
def m3 (S : List Nat) (a : Nat) : List (List Nat) :=
 cond (K7 S (a ^^^ Y5)) [] [v5 false a S ++ [a ^^^ Y5], S ++ [a ^^^ Y5]]
def q5 (S : List Nat) : List (List Nat) := S.flatMap (m3 S)
def pairs : List Nat → List (Nat × Nat)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ pairs l
def v9 (S : List Nat) (a d g : Nat) : List (List Nat) :=
 [false, true].flatMap (fun g9 => [false, true].map (fun W2 => v5 g9 d (v5 W2 a S) ++ [g]))
def J5 (S : List Nat) (a d : Nat) (c : Bool) : List (List Nat) :=
 cond (K7 S (P9 c a d)) [] (v9 S a d (P9 c a d))
def m8 (S : List Nat) : List (List Nat) :=
 (pairs S).flatMap (fun p => J5 S p.1 p.2 false ++ J5 S p.1 p.2 true)
def X3 (S : List Nat) (b t : Nat) : List (List Nat × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (q5 S).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (m8 S).map (fun c => (c, b', t)))
theorem i22 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : ∀ i : Fin 64, x.testBit i.val = y.testBit i.val) :
  x = y := G0 x y hx hy (fun p hp => h ⟨p, hp⟩)
theorem m53 : Y5 < 2 ^ 64 := by rw [a96]; exact I6
theorem O67 {S : List Nat} {g : Nat} (hg : g ∉ S) (C9 : g ≠ 0) (hm : g ≠ Y5) : K7 S g = false := by
 cases hb : K7 S g
 ·rfl
 ·exfalso
  simp only [K7, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hb
  rcases hb with (⟨v, hv, rfl⟩ | h) | h
  ·exact hg hv
  ·exact C9 h
  ·exact hm h
theorem d4 (k : Bool) (w : Nat) (S : List Nat) : (v5 k w S).toFinset = k9 k w S.toFinset := by
 cases k
 ·ext v
  simp only [v5, k9, cond, List.mem_toFinset, List.mem_filter, Finset.mem_erase, bne_iff_ne, ne_eq]
  exact and_comm
 ·rfl
theorem i7 (l : List Nat) (z : Nat) : (l ++ [z]).toFinset = insert z l.toFinset := by
 ext v
 simp [or_comm]
theorem W85 (W2 g9 : Bool) (a d : Nat) (X : Finset Nat) : k9 W2 a (k9 g9 d X) = k9 g9 d (k9 W2 a X) := by
 ext v
 simp only [I2]
 constructor <;> rintro ⟨⟨h1, h2⟩, m0⟩ <;> exact ⟨⟨h1, m0⟩, h2⟩
theorem n97 : ∀ (S : List Nat) (a d : Nat), a ∈ S → d ∈ S → a ≠ d → (a, d) ∈ pairs S ∨ (d, a) ∈ pairs S
  | [], _, _, ha, _, _ => by simp at ha
  | x :: l, a, d, ha, hd, s7 => by
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact absurd rfl s7
        · exact Or.inl (Or.inl ⟨d, hd', rfl, rfl⟩)
      · rcases List.mem_cons.1 hd with rfl | hd'
        · exact Or.inr (Or.inl ⟨a, ha', rfl, rfl⟩)
        · rcases n97 l a d ha' hd' s7 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
theorem b33 (c : Bool) (a d i : Nat) : (P9 c a d).testBit i = R9 c (a.testBit i) (d.testBit i) := by
 cases c
 ·simp only [P9, R9, cond, Nat.testBit_and]
 ·simp only [P9, R9, cond, Nat.testBit_or]
theorem P73 (c : Bool) {a d : Nat} (ha : a < 2 ^ 64) (hd : d < 2 ^ 64) : P9 c a d < 2 ^ 64 := by
 cases c
 ·exact Nat.and_lt_two_pow a hd
 ·exact Nat.or_lt_two_pow ha hd
theorem e36 (c : Bool) (a d : Nat) : P9 c a d = P9 c d a := by
 cases c
 ·exact Nat.and_comm a d
 ·exact Nat.or_comm a d
theorem h17 (S : List Nat) (a d g : Nat) (W2 g9 : Bool) : v5 g9 d (v5 W2 a S) ++ [g] ∈ v9 S a d g := by
 cases W2 <;> cases g9 <;> simp [v9]
theorem G51 {S : List Nat} (f8 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : U7 H6 x8 S.toFinset S') : ∃ c ∈ q5 S, c.toFinset = S' := by
 obtain ⟨a, z, k, ha, X5, j5, K2, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have q46 := f8 a ha'
 have v77 : z = a ^^^ Y5 := by
  apply i22 j5.1 (Nat.xor_lt_two_pow q46 m53)
  intro i
  have := K2 i
  simp only [H6] at this
  rw [this, Nat.testBit_xor, m7, decide_eq_true i.isLt]
  cases a.testBit i.val <;> rfl
 subst v77
 have hb := O67 (S := S) (fun h => X5 (List.mem_toFinset.2 h)) j5.2.1 j5.2.2
 refine ⟨v5 k a S ++ [a ^^^ Y5], List.mem_flatMap.2 ⟨a, ha', ?_⟩, ?_⟩
 ·unfold m3
  rw [hb]
  cases k <;> simp [v5]
 ·rw [i7, d4]
theorem Y11 {S : List Nat} (f8 : ∀ w ∈ S, w < 2 ^ 64) {S' : Finset Nat}
  (h : z6 H6 x8 S.toFinset S') : ∃ c ∈ m8 S, c.toFinset = S' := by
 obtain ⟨a, d, g, c, W2, g9, ha, hd, s7, hg, j5, K2, rfl⟩ := h
 have ha' := List.mem_toFinset.1 ha
 have hd' := List.mem_toFinset.1 hd
 have u65 : g = P9 c a d := by
  apply i22 j5.1 (P73 c (f8 a ha') (f8 d hd'))
  intro i
  have := K2 i
  simp only [H6] at this
  rw [this, b33]
 subst u65
 have hb := O67 (S := S) (fun h => hg (List.mem_toFinset.2 h)) j5.2.1 j5.2.2
 have hc : ∀ (x y : Nat), P9 c x y = P9 c a d → K7 S (P9 c x y) = false →
   ∀ W2 g9, v5 g9 y (v5 W2 x S) ++ [P9 c a d] ∈ J5 S x y false ++ J5 S x y true := by
  intro x y e G80 W2 g9
  cases c
  ·apply List.mem_append_left
   unfold J5
   rw [G80, ← e]
   exact h17 S x y _ W2 g9
  ·apply List.mem_append_right
   unfold J5
   rw [G80, ← e]
   exact h17 S x y _ W2 g9
 rcases n97 S a d ha' hd' s7 with hp | hp
 ·refine ⟨v5 g9 d (v5 W2 a S) ++ [P9 c a d], List.mem_flatMap.2 ⟨(a, d), hp, hc a d rfl hb W2 g9⟩, ?_⟩
  rw [i7, d4, d4]
 ·have e := e36 c d a
  refine ⟨v5 W2 a (v5 g9 d S) ++ [P9 c a d], List.mem_flatMap.2 ⟨(d, a), hp, hc d a e (by rw [e]; exact hb) g9 W2⟩, ?_⟩
  rw [i7, d4, d4, W85]
def B6 (x : Nat) : List Nat → List Nat
 | [] => [x]
 | y :: l => cond (Nat.ble x y) (x :: y :: l) (y :: B6 x l)
def o7 : List Nat → List Nat
 | [] => []
 | x :: l => B6 x (o7 l)
theorem q84 (x v : Nat) : ∀ l : List Nat, v ∈ B6 x l ↔ v = x ∨ v ∈ l
  | [] => by simp [B6]
  | y :: l => by
      unfold B6
      cases Nat.ble x y
      · simp only [cond, List.mem_cons, q84 x v l]
        tauto
      · simp only [cond, List.mem_cons]
theorem w48 (v : Nat) : ∀ l : List Nat, v ∈ o7 l ↔ v ∈ l
  | [] => Iff.rfl
  | x :: l => by
      simp only [o7, q84, w48 v l, List.mem_cons]
theorem t25 (l : List Nat) : (o7 l).toFinset = l.toFinset := by
 ext v
 simp only [List.mem_toFinset, w48]
abbrev b7 := List Nat × Nat × Nat
def nth : List b7 → Nat → Option b7
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => nth l n
theorem nth_mem : ∀ (l : List b7) (n : Nat) (e : b7), nth l n = some e → e ∈ l
  | [], _, _, h => by simp [nth] at h
  | x :: l, 0, e, h => by
      simp only [nth, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (nth_mem l n e h)
def U3 (D : List b7) (i : Nat) (k : b7) : Bool :=
 match nth D i with
 | some e => decide (e = (o7 k.1, k.2.1, k.2.2))
 | none => false
def D8 : List Nat → List (List Nat)
 | [] => [[]]
 | a :: l => D8 l ++ (D8 l).map (fun s => a :: s)
theorem S6 (p : Nat → Bool) : ∀ l : List Nat, l.filter p ∈ D8 l
  | [] => by simp [D8]
  | a :: l => by
      rw [List.filter_cons]
      cases p a
      · exact List.mem_append_left _ (S6 p l)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨_, S6 p l, rfl⟩)
def L0 (B : Nat) : List b7 := (D8 j6).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
end P8
namespace i9
open t4 Q7 P8
def i3 (k : Bool) (w : Nat) (L : List T6) : List T6 := cond k L (L.filter (fun e => !(Nat.beq e.1 w)))
theorem u8 (a w : Nat) : (!(Nat.beq a w)) = (a != w) := by
 cases h : Nat.beq a w
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem z3 (k : Bool) (w : Nat) (L : List T6) : (i3 k w L).map Prod.fst = v5 k w (L.map Prod.fst) := by
 cases k
 ·show (L.filter _).map Prod.fst = (L.map Prod.fst).filter _
  rw [List.filter_map]
  exact congrArg (List.map Prod.fst) (List.filter_congr (fun e _ => u8 e.1 w))
 ·rfl
def I8 (S : List Nat) (g : Nat) : Bool := S.any (fun v => Nat.beq v g) || Nat.beq g 0 || Nat.beq g Y5
theorem d67 (a b : Nat) : Nat.beq a b = (a == b) := by
 cases h : Nat.beq a b
 ·have h' := Nat.ne_of_beq_eq_false h
  simp [h']
 ·have h' := Nat.eq_of_beq_eq_true h
  subst h'
  simp
theorem C8 (S : List Nat) (g : Nat) : I8 S g = K7 S g := by
 simp only [I8, K7, d67]
theorem D0 {k : Bool} {w : Nat} {L : List T6} {e : T6} (h : e ∈ i3 k w L) : e ∈ L := by
 cases k
 ·exact (List.mem_filter.1 h).1
 ·exact h
theorem N9 {α β γ δ : Type} (F : α → List β) (G : β → γ) (f : α → δ) (F' : δ → List γ)
    (h : ∀ a, (F a).map G = F' (f a)) : ∀ l : List α, (l.flatMap F).map G = (l.map f).flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, h, N9 F G f F' h l]
def C3 (L : List T6) (a : T6) : List (List T6) :=
 cond (I8 (L.map Prod.fst) (a.1 ^^^ Y5)) [] [i3 false a.1 L ++ [Z2 a], L ++ [Z2 a]]
def u6 (L : List T6) : List (List T6) := L.flatMap (C3 L)
theorem M47 (L : List T6) (a : T6) : (C3 L a).map (List.map Prod.fst) = m3 (L.map Prod.fst) a.1 := by
 unfold C3 m3
 rw [C8]
 cases K7 (L.map Prod.fst) (a.1 ^^^ Y5)
 ·simp only [Bool.cond_false, List.map_cons, List.map_nil, List.map_append, z3]
  rfl
 ·rfl
theorem s38 (L : List T6) : (u6 L).map (List.map Prod.fst) = q5 (L.map Prod.fst) :=
 N9 _ _ _ _ (M47 L) L
def a7 : List T6 → List (T6 × T6)
 | [] => []
 | a :: l => l.map (fun d => (a, d)) ++ a7 l
theorem F77 : ∀ L : List T6, (a7 L).map (fun p => (p.1.1, p.2.1)) = pairs (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    simp only [a7, pairs, List.map_append, List.map_map, List.map_cons, F77 l]
    rfl
theorem d5 : ∀ (L : List T6) (p : T6 × T6), p ∈ a7 L → p.1 ∈ L ∧ p.2 ∈ L
  | [], _, h => by simp [a7] at h
  | a :: l, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hd⟩
    · have := d5 l p h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩
def v3 (L : List T6) (a d g : T6) : List (List T6) :=
 [false, true].flatMap (fun g9 => [false, true].map (fun W2 => i3 g9 d.1 (i3 W2 a.1 L) ++ [g]))
def C2 (L : List T6) (a d : T6) (c : Bool) : List (List T6) :=
 cond (I8 (L.map Prod.fst) (P9 c a.1 d.1)) [] (v3 L a d (F6 c a d))
def n0 (L : List T6) : List (List T6) :=
 (a7 L).flatMap (fun p => C2 L p.1 p.2 false ++ C2 L p.1 p.2 true)
theorem o9 (c : Bool) (a d : T6) : (F6 c a d).1 = P9 c a.1 d.1 := by
 cases c <;> rfl
theorem h48 (L : List T6) (a d g : T6) : (v3 L a d g).map (List.map Prod.fst) = v9 (L.map Prod.fst) a.1 d.1 g.1 := by
 simp only [v3, v9, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
  List.append_nil, z3]
theorem p92 (L : List T6) (a d : T6) (c : Bool) :
  (C2 L a d c).map (List.map Prod.fst) = J5 (L.map Prod.fst) a.1 d.1 c := by
 unfold C2 J5
 rw [C8]
 cases K7 (L.map Prod.fst) (P9 c a.1 d.1)
 ·simp only [Bool.cond_false]
  rw [h48, o9]
 ·rfl
theorem z21 (L : List T6) : (n0 L).map (List.map Prod.fst) = m8 (L.map Prod.fst) := by
 unfold n0 m8
 rw [← F77]
 exact N9 (fun p : T6 × T6 => C2 L p.1 p.2 false ++ C2 L p.1 p.2 true) (List.map Prod.fst)
  (fun p : T6 × T6 => (p.1.1, p.2.1))
  (fun p : Nat × Nat => J5 (L.map Prod.fst) p.1 p.2 false ++ J5 (L.map Prod.fst) p.1 p.2 true)
  (fun p => by rw [List.map_append, p92, p92]) _
def U4 (L : List T6) (b t : Nat) : List (List T6 × Nat × Nat) :=
  (match t with
    | 0 => []
    | t' + 1 => (u6 L).map (fun c => (c, b, t'))) ++
  (match b with
    | 0 => []
    | b' + 1 => (n0 L).map (fun c => (c, b', t)))
theorem d85 (L : List T6) (b t : Nat) :
    (U4 L b t).map (fun k => (k.1.map Prod.fst, k.2)) = X3 (L.map Prod.fst) b t := by
  unfold U4 X3
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c, b, t')) (u6 L)) =
        List.map (fun c => (c, b, t')) (q5 (L.map Prod.fst))
      rw [← s38, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c, b', t)) (n0 L)) =
        List.map (fun c => (c, b', t)) (m8 (L.map Prod.fst))
      rw [← z21, List.map_map, List.map_map]
      rfl
theorem T44 {L : List T6} (hL : ∀ e ∈ L, Good e) {c : List T6} (hc : c ∈ u6 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
 unfold C3 at hc
 rw [C8] at hc
 cases hb : K7 (L.map Prod.fst) (a.1 ^^^ Y5)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  intro e he
  rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
  ·exact hL e (D0 he)
  ·rw [List.mem_singleton.1 he]; exact k26 (hL a ha)
  ·exact hL e he
  ·rw [List.mem_singleton.1 he]; exact k26 (hL a ha)
 ·rw [hb] at hc
  simp at hc
theorem g62 {L : List T6} (hL : ∀ e ∈ L, Good e) {a d g : T6} (hg : Good g) {c : List T6}
  (hc : c ∈ v3 L a d g) : ∀ e ∈ c, Good e := by
 obtain ⟨g9, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨W2, -, rfl⟩ := List.mem_map.1 hc
 intro e he
 rcases List.mem_append.1 he with he | he
 ·exact hL e (D0 (D0 he))
 ·rw [List.mem_singleton.1 he]; exact hg
theorem v80 {L : List T6} (hL : ∀ e ∈ L, Good e) {a d : T6} (ha : a ∈ L) (hd : d ∈ L) (cc : Bool)
  {c : List T6} (hc : c ∈ C2 L a d cc) : ∀ e ∈ c, Good e := by
 unfold C2 at hc
 rw [C8] at hc
 cases hb : K7 (L.map Prod.fst) (P9 cc a.1 d.1)
 ·rw [hb] at hc
  exact g62 hL (Y54 cc (hL a ha) (hL d hd)) hc
 ·rw [hb] at hc
  simp at hc
theorem z33 {L : List T6} (hL : ∀ e ∈ L, Good e) {c : List T6} (hc : c ∈ n0 L) :
  ∀ e ∈ c, Good e := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := d5 L p hp
 rcases List.mem_append.1 hc with hc | hc
 ·exact v80 hL h2.1 h2.2 false hc
 ·exact v80 hL h2.1 h2.2 true hc
theorem a27 {L : List T6} (hL : ∀ e ∈ L, Good e) {b t : Nat} {k : List T6 × Nat × Nat}
    (hk : k ∈ U4 L b t) : ∀ e ∈ k.1, Good e := by
  unfold U4 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact T44 hL hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      exact z33 hL hc
theorem K11 {S : List Nat} {g : Nat} (h : K7 S g = false) : g ∉ S := by
 intro hg
 have : S.any (fun v => v == g) = true := List.any_eq_true.2 ⟨g, hg, beq_self_eq_true g⟩
 simp only [K7, this, Bool.true_or] at h
 exact Bool.noConfusion h
theorem Y7 : ∀ (l : List Nat) (g : Nat), l.Nodup → g ∉ l → (l ++ [g]).Nodup
  | [], g, _, _ => List.nodup_singleton g
  | x :: l, g, h, hg => by
    rw [List.cons_append]
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨?_, Y7 l g h'.2 (fun hm => hg (List.mem_cons_of_mem _ hm))⟩
    intro hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.1 hx
    · exact hg (by rw [← List.mem_singleton.1 hx]; exact List.mem_cons_self ..)
theorem O4 (k : Bool) (w : Nat) (S : List Nat) : (v5 k w S).Sublist S := by
 cases k
 ·exact List.filter_sublist ..
 ·exact List.Sublist.refl _
theorem E89 {L : List T6} (hL : (L.map Prod.fst).Nodup) {b t : Nat} {k : List T6 × Nat × Nat}
    (hk : k ∈ U4 L b t) : (k.1.map Prod.fst).Nodup := by
  unfold U4 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      unfold C3 at hc
      rw [C8] at hc
      cases hb : K7 (L.map Prod.fst) (a.1 ^^^ Y5)
      · rw [hb] at hc
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
        have hg := K11 hb
        rcases hc with rfl | rfl
        · show ((i3 false a.1 L ++ [Z2 a]).map Prod.fst).Nodup
          rw [List.map_append, z3]
          exact Y7 _ _ (hL.sublist (O4 _ _ _)) (fun h => hg ((O4 _ _ _).subset h))
        · show ((L ++ [Z2 a]).map Prod.fst).Nodup
          rw [List.map_append]
          exact Y7 _ _ hL hg
      · rw [hb] at hc
        simp at hc
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      obtain ⟨p, -, hc⟩ := List.mem_flatMap.1 hc
      have key : ∀ cc, c ∈ C2 L p.1 p.2 cc → (c.map Prod.fst).Nodup := by
        intro cc hc
        unfold C2 at hc
        rw [C8] at hc
        cases hb : K7 (L.map Prod.fst) (P9 cc p.1.1 p.2.1)
        · rw [hb] at hc
          have hg := K11 hb
          obtain ⟨g9, -, hc⟩ := List.mem_flatMap.1 hc
          obtain ⟨W2, -, rfl⟩ := List.mem_map.1 hc
          rw [List.map_append, z3, z3]
          have hs := (O4 g9 p.2.1 _).trans (O4 W2 p.1.1 (L.map Prod.fst))
          refine Y7 _ (F6 cc p.1 p.2).1 (hL.sublist hs) ?_
          rw [o9]
          exact fun h => hg (hs.subset h)
        · rw [hb] at hc
          simp at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact key false hc
      · exact key true hc
def n4 : List T6 → Nat
 | [] => 0
 | e :: l => Nat.lor e.2.2.2.2 (n4 l)
theorem g85 (i : Nat) : ∀ (l : List T6) (u : T6), u ∈ l → u.2.2.2.2.testBit i = true → (n4 l).testBit i = true
  | [], _, hu, _ => by simp at hu
  | v :: l, u, hu, h => by
    rw [n4, T8]
    rcases List.mem_cons.1 hu with rfl | hu
    · rw [h, Bool.true_or]
    · rw [g85 i l u hu h, Bool.or_true]
theorem i2 {T : Nat} {TD : T6} {L : List T6} (ok : Nat → Prop) (b t : Nat) (k3 : TD.1 = T) (Y2 : Good TD)
  (hL : ∀ e ∈ L, Good e) (h : z4 TD (n4 L) = true) : ¬ O0 H6 ok T (L.map Prod.fst).toFinset b t := by
 intro e6
 have Q4 := (f5 H6 (C5 T) ok T (fun _ => rfl) e6).1
 unfold z4 at h
 rw [Bool.not_eq_true'] at h
 obtain ⟨i, h1, h2⟩ := r9 h
 obtain ⟨N5, Z5⟩ := (a4 Y2 i).1 h1
 rw [k3] at Z5
 obtain ⟨w, hw, B3⟩ := Q4 ⟨i / 64, by omega⟩ ⟨i % 64, by omega⟩ Z5
 obtain ⟨e, he, rfl⟩ := w6 hw
 have m0 : e.2.2.2.2.testBit i = true := (a4 (hL e he) i).2 ⟨N5, B3⟩
 rw [g85 i L e he m0] at h2
 exact Bool.noConfusion h2
def G15 (TD : T6) (D : List b7) (L : List T6) (b t c x : Nat) : Bool :=
 match c with
 | 0 => z4 TD (n4 L)
 | 1 => K0 L b
 | 2 => P7 TD L t
 | 3 => H4 TD L t
 | 4 => N1 TD L b false x
 | 5 => N1 TD L b true x
 | _ => U3 D x (L.map Prod.fst, b, t)
def R6 (TD : T6) (D : List b7) (L : List T6) (b t H : Nat) : Bool := G15 TD D L b t (H % 8) (H / 8 % 65536)
theorem U31 {T : Nat} {TD : T6} {D : List b7} {L : List T6} {b t H : Nat} (k3 : TD.1 = T)
    (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) (o2 : (L.map Prod.fst).Nodup)
    (hD : ∀ e ∈ D, e = (o7 (L.map Prod.fst), b, t) → ¬ W0 T e.1 e.2.1 e.2.2)
    (h : R6 TD D L b t H = true) : ¬ W0 T (L.map Prod.fst) b t := by
  unfold R6 at h
  generalize H % 8 = c at h
  generalize H / 8 % 65536 = x at h
  match c, h with
  | 0, h => exact i2 x8 b t k3 Y2 hL h
  | 1, h => exact L6 x8 b t o2 h
  | 2, h => exact M8 x8 b t k3 Y2 hL h
  | 3, h => exact A49 x8 b t k3 Y2 hL h
  | 4, h => exact T3 x8 t k3 Y2 hL o2 h
  | 5, h => exact T3 x8 t k3 Y2 hL o2 h
  | n + 6, h =>
    change U3 D x (L.map Prod.fst, b, t) = true at h
    intro e6
    unfold U3 at h
    cases he : nth D x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := of_decide_eq_true h
      apply hD e (nth_mem D _ e he) e1
      rw [e1]
      show O0 H6 x8 T (o7 (L.map Prod.fst)).toFinset b t
      rw [t25]
      exact e6
def T70 (H : Nat) : Nat := cond (Nat.blt (H % 8) 4) (H / 8) (H / 524288)
def y9 (TD : T6) (D : List b7) : List (List T6 × Nat × Nat) → Nat → Bool
 | [], _ => true
 | k :: O1, H => R6 TD D k.1 k.2.1 k.2.2 H && y9 TD D O1 (T70 H)
theorem g6 (TD : T6) (D : List b7) : ∀ (O1 : List (List T6 × Nat × Nat)) (H : Nat), y9 TD D O1 H = true →
    ∀ k ∈ O1, ∃ H', R6 TD D k.1 k.2.1 k.2.2 H' = true
  | [], _, _, k, hk => by simp at hk
  | k0 :: O1, H, h, k, hk => by
    simp only [y9, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨_, h.1⟩
    · exact g6 TD D O1 _ h.2 k hk
theorem A3 : ∀ S : List Nat, (S.map mkD).map Prod.fst = S
 | [] => rfl
 | a :: l => congrArg (List.cons a) (A3 l)
def M6 : List T6 → List (List T6)
 | [] => [[]]
 | a :: l => M6 l ++ (M6 l).map (fun s => a :: s)
theorem h73 : ∀ L : List T6, (M6 L).map (List.map Prod.fst) = D8 (L.map Prod.fst)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons]
    unfold M6 D8
    rw [← h73 l, List.map_append, List.map_map, List.map_map]
    rfl
theorem s6 : ∀ (L R : List T6), R ∈ M6 L → ∀ e ∈ R, e ∈ L
  | [], R, h, e, he => by
    simp only [M6, List.mem_singleton] at h
    subst h; simp at he
  | a :: l, R, h, e, he => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ (s6 l R h e he)
    · obtain ⟨t5, f7, rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (s6 l t5 f7 e he)
def R2 : List T6 := j6.map mkD
def G8 (B : Nat) : List (List T6 × Nat × Nat) :=
 (M6 R2).flatMap (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
theorem b52 (B : Nat) : (G8 B).map (fun k => (k.1.map Prod.fst, k.2)) = L0 B := by
 unfold G8 L0
 rw [N9 _ _ (List.map Prod.fst) (fun R => (List.range (B + 1)).map (fun t => (R, B - t, t)))
  (fun R => by rw [List.map_map]; rfl), h73, R2, A3]
theorem T96 {B : Nat} {k : List T6 × Nat × Nat} (hk : k ∈ G8 B) : ∀ e ∈ k.1, Good e := by
 obtain ⟨R, d7, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 intro e he
 obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (s6 _ R d7 e he)
 exact J8 (k1 w hw)
theorem S2 : ∀ (L R : List T6), R ∈ M6 L → R.Sublist L
  | [], R, h => by
    simp only [M6, List.mem_singleton] at h
    subst h; exact List.Sublist.slnil
  | a :: l, R, h => by
    rcases List.mem_append.1 h with h | h
    · exact (S2 l R h).cons a
    · obtain ⟨t5, f7, rfl⟩ := List.mem_map.1 h
      exact (S2 l t5 f7).cons_cons a
theorem J64 : j6.Nodup := by decide +kernel
theorem z46 {B : Nat} {k : List T6 × Nat × Nat} (hk : k ∈ G8 B) : (k.1.map Prod.fst).Nodup := by
 obtain ⟨R, d7, hk⟩ := List.mem_flatMap.1 hk
 obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
 have := (S2 _ R d7).map Prod.fst
 rw [R2, A3] at this
 exact J64.sublist this
end i9
namespace B5
open t4 Q7 P8 i9
def R7 (F0 p3 : Nat) (e : T6) : Nat := Nat.land F0 (Nat.xor e.2.2.2.2 (Nat.land e.2.2.2.2 p3))
def o3 (n b' j66 W81 f16 : Nat) : Bool := Nat.blt (b' + 1) (n + 1 - j66) || !(Nat.beq (Nat.land W81 f16) W81)
def f0 (L : List T6) (n b' j2 sd : Nat) (a d g : T6) : List (List T6 × Bool) :=
  [false, true].flatMap (fun g9 => [false, true].map (fun W2 =>
    (i3 g9 d.1 (i3 W2 a.1 L) ++ [g],
      o3 n b' (B8 (!W2) + B8 (!g9)) (Nat.lor (cond W2 0 j2) (cond g9 0 sd)) g.2.2.2.2)))
def S7 (L : List T6) (n b' j2 sd : Nat) (a d : T6) (c : Bool) : List (List T6 × Bool) :=
 cond (I8 (L.map Prod.fst) (P9 c a.1 d.1)) [] (f0 L n b' j2 sd a d (F6 c a d))
def A5 (L : List T6) (n b' j2 sd : Nat) (a d : T6) : List (List T6 × Bool) :=
 S7 L n b' j2 sd a d false ++ S7 L n b' j2 sd a d true
def f6 (L : List T6) (n b' F0 p3 : Nat) : List (List T6 × Bool) :=
 (a7 L).flatMap (fun p => A5 L n b' (R7 F0 p3 p.1) (R7 F0 p3 p.2) p.1 p.2)
def m4 (t' R3 V0 : Nat) (z : T6) : Bool :=
 Nat.beq t' 0 && !(Nat.beq (Nat.land R3 (Nat.lor V0 (Nat.land z.2.1 z.2.2.2.2))) R3)
def S5 (L : List T6) (n b t' R3 V0 : Nat) (a : T6) : List (List T6 × Bool) :=
  cond (I8 (L.map Prod.fst) (a.1 ^^^ Y5)) []
    [(i3 false a.1 L ++ [Z2 a], Nat.blt (b + 1) n || m4 t' R3 V0 (Z2 a)),
     (L ++ [Z2 a], Nat.blt (b + 1) (n + 1) || m4 t' R3 V0 (Z2 a))]
def N7 (L : List T6) (n b t' R3 V0 : Nat) : List (List T6 × Bool) := L.flatMap (S5 L n b t' R3 V0)
def W8 (L : List T6) (n b t F0 p3 R3 V0 : Nat) : List (List T6 × Nat × Nat × Bool) :=
  (match t with
    | 0 => []
    | t' + 1 => (N7 L n b t' R3 V0).map (fun c => (c.1, b, t', c.2))) ++
  (match b with
    | 0 => []
    | b' + 1 => (f6 L n b' F0 p3).map (fun c => (c.1, b', t, c.2)))
theorem a6 {α β γ : Type} (F : α → List β) (G : β → γ) (F' : α → List γ)
    (h : ∀ a, (F a).map G = F' a) : ∀ l : List α, (l.flatMap F).map G = l.flatMap F'
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, h, a6 F G F' h l]
theorem F89 (L : List T6) (n b' j2 sd : Nat) (a d g : T6) :
  (f0 L n b' j2 sd a d g).map Prod.fst = v3 L a d g := rfl
theorem H87 (L : List T6) (n b' j2 sd : Nat) (a d : T6) (c : Bool) :
  (S7 L n b' j2 sd a d c).map Prod.fst = C2 L a d c := by
 unfold S7 C2
 cases I8 (L.map Prod.fst) (P9 c a.1 d.1)
 ·exact F89 L n b' j2 sd a d _
 ·rfl
theorem B55 (L : List T6) (n b' F0 p3 : Nat) : (f6 L n b' F0 p3).map Prod.fst = n0 L := by
 unfold f6 n0
 exact a6 _ _ _ (fun p => by rw [A5, List.map_append, H87, H87]) _
theorem G29 (L : List T6) (n b t' R3 V0 : Nat) (a : T6) :
  (S5 L n b t' R3 V0 a).map Prod.fst = C3 L a := by
 unfold S5 C3
 cases I8 (L.map Prod.fst) (a.1 ^^^ Y5) <;> rfl
theorem X90 (L : List T6) (n b t' R3 V0 : Nat) : (N7 L n b t' R3 V0).map Prod.fst = u6 L :=
 a6 _ _ _ (G29 L n b t' R3 V0) L
theorem g42 (L : List T6) (n b t F0 p3 R3 V0 : Nat) :
    (W8 L n b t F0 p3 R3 V0).map (fun k => (k.1, k.2.1, k.2.2.1)) = U4 L b t := by
  unfold W8 U4
  rw [List.map_append]
  congr 1
  · cases t with
    | zero => rfl
    | succ t' =>
      show List.map _ (List.map (fun c => (c.1, b, t', c.2)) (N7 L n b t' R3 V0)) =
        List.map (fun c => (c, b, t')) (u6 L)
      rw [← X90 L n b t' R3 V0, List.map_map, List.map_map]
      rfl
  · cases b with
    | zero => rfl
    | succ b' =>
      show List.map _ (List.map (fun c => (c.1, b', t, c.2)) (f6 L n b' F0 p3)) =
        List.map (fun c => (c, b', t)) (n0 L)
      rw [← B55 L n b' F0 p3, List.map_map, List.map_map]
      rfl
theorem L29 (w : Nat) : ∀ L : List T6, (L.map Prod.fst).Nodup →
    L.length ≤ (L.filter (fun e => !(Nat.beq e.1 w))).length + 1
  | [], _ => by simp
  | e :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have n9 := L29 w l h.2
    rw [List.filter_cons]
    by_cases hw : e.1 = w
    · have B4 : ∀ x ∈ l, (!(Nat.beq x.1 w)) = true := by
        intro x hx
        rw [u8]
        simp only [bne_iff_ne, ne_eq]
        intro J3
        exact h.1 (by rw [hw, ← J3]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
      have hb : ¬ ((!(Nat.beq e.1 w)) = true) := by rw [u8, hw]; simp
      rw [if_neg hb, List.filter_eq_self.2 B4, List.length_cons]
    · have hb : (!(Nat.beq e.1 w)) = true := by rw [u8]; simpa using hw
      rw [if_pos hb, List.length_cons, List.length_cons]
      omega
theorem v8 (k : Bool) (w : Nat) (L : List T6) (h : (L.map Prod.fst).Nodup) :
  L.length ≤ (i3 k w L).length + B8 (!k) := by
 cases k
 ·exact L29 w L h
 ·simp [i3, B8]
theorem T49 (k : Bool) (w : Nat) (L : List T6) (h : (L.map Prod.fst).Nodup) : ((i3 k w L).map Prod.fst).Nodup := by
 rw [z3]
 exact h.sublist (O4 _ _ _)
theorem w68 {w : Nat} {L : List T6} {e : T6} (h : e ∈ i3 false w L) : e ∈ L ∧ e.1 ≠ w := by
 have h' := List.mem_filter.1 h
 refine ⟨h'.1, ?_⟩
 have h2 := h'.2
 rw [u8] at h2
 simpa using h2
theorem d34 (i : Nat) : ∀ l : List T6, (n4 l).testBit i = true → ∃ u ∈ l, u.2.2.2.2.testBit i = true
  | [], h => by simp [n4] at h
  | v :: l, h => by
    rw [n4, T8] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨v, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h2⟩ := d34 i l h
      exact ⟨u, List.mem_cons_of_mem _ hu, h2⟩
theorem I73 {TD : T6} {L P3 : List T6} {a g : T6} {i : Nat} (o2 : (L.map Prod.fst).Nodup) (ha : a ∈ L)
  (hs : (R7 TD.2.2.2.2 (acc L 0 0).2 a).testBit i = true) (hg : g.2.2.2.2.testBit i = false)
  (C7 : ∀ e ∈ P3, e = g ∨ (e ∈ L ∧ e.1 ≠ a.1)) : z4 TD (n4 P3) = true := by
 unfold R7 at hs
 rw [E3, j3, E3] at hs
 have k3 : TD.2.2.2.2.testBit i = true := by
  revert hs; cases TD.2.2.2.2.testBit i <;> simp
 have W3 : a.2.2.2.2.testBit i = true := by
  revert hs; cases a.2.2.2.2.testBit i <;> simp
 have hC : (acc L 0 0).2.testBit i = false := by
  revert hs; rw [W3]; cases (acc L 0 0).2.testBit i <;> simp
 have Y3 : (n4 P3).testBit i = false := by
  cases x1 : (n4 P3).testBit i
  ·rfl
  ·obtain ⟨u, hu, I7⟩ := d34 i P3 x1
   rcases C7 u hu with rfl | ⟨f9, B3⟩
   ·rw [hg] at I7; exact absurd I7 Bool.noConfusion
   ·have u46 : u ≠ a := fun h => B3 (by rw [h])
    rw [x3 i L 0 0 u a f9 ha u46 I7 W3] at hC
    exact absurd hC Bool.noConfusion
 unfold z4
 cases hb : Nat.beq (Nat.land TD.2.2.2.2 (n4 P3)) TD.2.2.2.2
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have m0 : (Nat.land TD.2.2.2.2 (n4 P3)).testBit i = TD.2.2.2.2.testBit i := by rw [he]
  rw [E3, k3, Y3] at m0
  exact absurd m0 (by decide)
theorem A42 {TD : T6} {L : List T6} {a d g : T6} {b' : Nat} (o2 : (L.map Prod.fst).Nodup)
  (ha : a ∈ L) (hd : d ∈ L) {c : List T6 × Bool}
  (hc : c ∈ f0 L L.length b' (R7 TD.2.2.2.2 (acc L 0 0).2 a) (R7 TD.2.2.2.2 (acc L 0 0).2 d) a d g)
  (hf : c.2 = true) : K0 c.1 b' = true ∨ z4 TD (n4 c.1) = true := by
 obtain ⟨g9, -, hc⟩ := List.mem_flatMap.1 hc
 obtain ⟨W2, -, rfl⟩ := List.mem_map.1 hc
 simp only [o3, Bool.or_eq_true] at hf
 rcases hf with hf | hf
 ·left
  show Nat.blt (b' + 1) (i3 g9 d.1 (i3 W2 a.1 L) ++ [g]).length = true
  rw [Nat.blt_eq] at hf ⊢
  have h1 := v8 W2 a.1 L o2
  have h2 := v8 g9 d.1 (i3 W2 a.1 L) (T49 W2 a.1 L o2)
  rw [List.length_append, List.length_singleton]
  omega
 ·right
  rw [Bool.not_eq_true'] at hf
  obtain ⟨i, h1, h2⟩ := r9 hf
  rw [T8] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
  ·cases W2
   ·refine I73 o2 ha h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inr (w68 (D0 he))
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
  ·cases g9
   ·refine I73 o2 hd h1 h2 ?_
    intro e he
    rcases List.mem_append.1 he with he | he
    ·have := w68 he
     exact Or.inr ⟨D0 this.1, this.2⟩
    ·exact Or.inl (List.mem_singleton.1 he)
   ·simp at h1
theorem M28 {TD : T6} {L : List T6} {b' : Nat} (o2 : (L.map Prod.fst).Nodup) {c : List T6 × Bool}
  (hc : c ∈ f6 L L.length b' TD.2.2.2.2 (acc L 0 0).2) (hf : c.2 = true) :
  K0 c.1 b' = true ∨ z4 TD (n4 c.1) = true := by
 obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
 have h2 := d5 L p hp
 have key : ∀ cc, c ∈ S7 L L.length b' (R7 TD.2.2.2.2 (acc L 0 0).2 p.1) (R7 TD.2.2.2.2 (acc L 0 0).2 p.2)
   p.1 p.2 cc → K0 c.1 b' = true ∨ z4 TD (n4 c.1) = true := by
  intro cc hc
  unfold S7 at hc
  cases hb : I8 (L.map Prod.fst) (P9 cc p.1.1 p.2.1)
  ·rw [hb] at hc
   exact A42 o2 h2.1 h2.2 hc hf
  ·rw [hb] at hc
   simp at hc
 rcases List.mem_append.1 hc with hc | hc
 ·exact key false hc
 ·exact key true hc
theorem o16 (i : Nat) : ∀ (l : List T6) (a : Nat), (nl l a).testBit i = true →
    a.testBit i = true ∨ ∃ u ∈ l, (Nat.land u.2.1 u.2.2.2.2).testBit i = true
  | [], _, h => Or.inl h
  | v :: l, a, h => by
    rcases o16 i l _ h with h | ⟨u, hu, h⟩
    · rw [T8] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
theorem m16 {TD : T6} {L P3 : List T6} {z : T6} {t' : Nat}
  (C7 : ∀ e ∈ P3, e ∈ L ∨ e = z)
  (h : m4 t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0) z = true) : P7 TD P3 t' = true := by
 unfold m4 at h
 rw [Bool.and_eq_true, Bool.not_eq_true'] at h
 obtain ⟨k6, h⟩ := h
 obtain ⟨i, h1, h2⟩ := r9 h
 rw [T8, Bool.or_eq_false_iff] at h2
 have Y3 : (nl P3 0).testBit i = false := by
  cases x1 : (nl P3 0).testBit i
  ·rfl
  ·rcases o16 i P3 0 x1 with C9 | ⟨u, hu, I7⟩
   ·simp at C9
   ·rcases C7 u hu with f9 | rfl
    ·rw [S3 i L 0 u f9 I7] at h2
     exact absurd h2.1 Bool.noConfusion
    ·rw [I7] at h2
     exact absurd h2.2 Bool.noConfusion
 unfold P7 T7
 rw [k6, Bool.true_and]
 cases hb : Nat.beq (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl P3 0)) (Nat.land TD.2.1 TD.2.2.2.2)
 ·rfl
 ·have he := Nat.eq_of_beq_eq_true hb
  have m0 : (Nat.land (Nat.land TD.2.1 TD.2.2.2.2) (nl P3 0)).testBit i =
    (Nat.land TD.2.1 TD.2.2.2.2).testBit i := by rw [he]
  rw [E3 (Nat.land TD.2.1 TD.2.2.2.2), h1, Y3] at m0
  exact absurd m0 (by decide)
theorem m24 {TD : T6} {L : List T6} {b t' : Nat} (o2 : (L.map Prod.fst).Nodup) {c : List T6 × Bool}
  (hc : c ∈ N7 L L.length b t' (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0)) (hf : c.2 = true) :
  K0 c.1 b = true ∨ P7 TD c.1 t' = true := by
 obtain ⟨a, -, hc⟩ := List.mem_flatMap.1 hc
 unfold S5 at hc
 cases hb : I8 (L.map Prod.fst) (a.1 ^^^ Y5)
 ·rw [hb] at hc
  simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl
  ·change (Nat.blt (b + 1) L.length || m4 t' _ (nl L 0) (Z2 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (i3 false a.1 L ++ [Z2 a]).length = true
    rw [Nat.blt_eq] at hf ⊢
    have h1 := v8 false a.1 L o2
    simp only [B8, Bool.not_false] at h1
    rw [List.length_append, List.length_singleton]
    omega
   ·right
    refine m16 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl (D0 he)
    ·exact Or.inr (List.mem_singleton.1 he)
  ·change (Nat.blt (b + 1) (L.length + 1) || m4 t' _ (nl L 0) (Z2 a)) = true at hf
   rw [Bool.or_eq_true] at hf
   rcases hf with hf | hf
   ·left
    show Nat.blt (b + 1) (L ++ [Z2 a]).length = true
    rw [List.length_append, List.length_singleton]
    exact hf
   ·right
    refine m16 ?_ hf
    intro e he
    rcases List.mem_append.1 he with he | he
    ·exact Or.inl he
    ·exact Or.inr (List.mem_singleton.1 he)
 ·rw [hb] at hc
  simp at hc
theorem Z34 {TD : T6} {L : List T6} {b t : Nat} (o2 : (L.map Prod.fst).Nodup)
    {k : List T6 × Nat × Nat × Bool}
    (hk : k ∈ W8 L L.length b t TD.2.2.2.2 (acc L 0 0).2 (Nat.land TD.2.1 TD.2.2.2.2) (nl L 0))
    (hf : k.2.2.2 = true) :
    K0 k.1 k.2.1 = true ∨ z4 TD (n4 k.1) = true ∨ P7 TD k.1 k.2.2.1 = true := by
  unfold W8 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases m24 o2 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      rcases M28 o2 hc hf with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
def h8 {α : Type} : List α → Nat → Option α
 | [], _ => none
 | e :: _, 0 => some e
 | _ :: l, n + 1 => h8 l n
theorem p6 {α : Type} : ∀ (l : List α) (n : Nat) (e : α), h8 l n = some e → e ∈ l
  | [], _, _, h => by simp [h8] at h
  | x :: l, 0, e, h => by
      simp only [h8, Option.some.injEq] at h
      subst h; exact List.mem_cons_self ..
  | x :: l, n + 1, e, h => List.mem_cons_of_mem _ (p6 l n e h)
def e9 (P1 : List (List (List b7))) (x : Nat) : Option b7 :=
  match h8 P1 (x / 128) with
  | some D2 =>
    match h8 D2 (x / 8 % 16) with
    | some d1 => h8 d1 (x % 8)
    | none => none
  | none => none
theorem U41 (P1 : List (List (List b7))) (x : Nat) (e : b7) (h : e9 P1 x = some e) :
  ∃ D2 ∈ P1, ∃ d1 ∈ D2, e ∈ d1 := by
 unfold e9 at h
 split at h
 ·rename_i D2 h2
  split at h
  ·rename_i d1 h1
   exact ⟨D2, p6 _ _ _ h2, d1, p6 _ _ _ h1, p6 _ _ _ h⟩
  ·cases h
 ·cases h
def H8 : List Nat → List Nat → Bool
 | [], [] => true
 | a :: l, b :: m => Nat.beq a b && H8 l m
 | _, _ => false
theorem Z97 : ∀ (l m : List Nat), H8 l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [H8] at h
  | _ :: _, [], h => by simp [H8] at h
  | a :: l, b :: m, h => by
    simp only [H8, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Z97 l m h.2]
def i6 (e k : b7) : Bool := H8 e.1 k.1 && Nat.beq e.2.1 k.2.1 && Nat.beq e.2.2 k.2.2
theorem i32 {e k : b7} (h : i6 e k = true) : e = k := by
 obtain ⟨S, b, t⟩ := e
 obtain ⟨S', b', t'⟩ := k
 simp only [i6, Bool.and_eq_true] at h
 rw [Z97 _ _ h.1.1, Nat.eq_of_beq_eq_true h.1.2, Nat.eq_of_beq_eq_true h.2]
def i0 (P1 : List (List (List b7))) (i : Nat) (k : b7) : Bool :=
 match e9 P1 i with
 | some e => i6 e (o7 k.1, k.2.1, k.2.2)
 | none => false
def i1 (TD : T6) (P1 : List (List (List b7))) (L : List T6) (b t c x : Nat) : Bool :=
 match c with
 | 0 => z4 TD (n4 L)
 | 1 => K0 L b
 | 2 => P7 TD L t
 | 3 => H4 TD L t
 | 4 => N1 TD L b false x
 | 5 => N1 TD L b true x
 | _ => i0 P1 x (L.map Prod.fst, b, t)
def j4 {α : Type} (X : List (List (List α))) : List α := (X.map List.flatten).flatten
def U1 (X : List (List (List (b7 × Nat)))) : List (List (List b7)) := X.map (List.map (List.map Prod.fst))
theorem P39 {α : Type} {X : List (List (List α))} {e : α} : e ∈ j4 X ↔ ∃ p3 ∈ X, ∃ W1 ∈ p3, e ∈ W1 := by
 unfold j4
 rw [List.mem_flatten]
 constructor
 ·rintro ⟨l, W9, he⟩
  obtain ⟨p3, R8, rfl⟩ := List.mem_map.1 W9
  obtain ⟨W1, w0, e84⟩ := List.mem_flatten.1 he
  exact ⟨p3, R8, W1, w0, e84⟩
 ·rintro ⟨p3, R8, W1, w0, he⟩
  exact ⟨p3.flatten, List.mem_map.2 ⟨p3, R8, rfl⟩, List.mem_flatten.2 ⟨W1, w0, he⟩⟩
theorem y56 {X : List (List (List (b7 × Nat)))} {e : b7} (h : ∃ D2 ∈ U1 X, ∃ d1 ∈ D2, e ∈ d1) :
  e ∈ (j4 X).map Prod.fst := by
 obtain ⟨D2, a31, d1, U91, he⟩ := h
 obtain ⟨p3, R8, rfl⟩ := List.mem_map.1 a31
 obtain ⟨W1, w0, rfl⟩ := List.mem_map.1 U91
 obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
 exact List.mem_map.2 ⟨p, P39.2 ⟨p3, R8, W1, w0, hp⟩, rfl⟩
theorem t57 {α : Type} (p : α → Bool) (X : List (List (List α)))
  (h : X.all (fun p3 => p3.all (fun W1 => W1.all p)) = true) : (j4 X).all p = true := by
 rw [List.all_eq_true] at h ⊢
 intro e he
 obtain ⟨p3, R8, W1, w0, he⟩ := P39.1 he
 have h2 := List.all_eq_true.1 (h p3 R8) W1 w0
 exact List.all_eq_true.1 h2 e he
def i58 (W : List (List (List Nat))) (i : Nat) : Nat :=
  match h8 W (i / 64) with
  | some a =>
    match h8 a (i / 8 % 8) with
    | some b => (h8 b (i % 8)).getD 0
    | none => 0
  | none => 0
def w9 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List Nat
 | 0, _ => []
 | n + 1, v => i58 W (v % 2 ^ w) :: w9 W w n (v / 2 ^ w)
def R95 (W : List (List (List Nat))) (w : Nat) (l : List Nat) : List (b7 × Nat) :=
 l.map (fun e => ((w9 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
theorem n59 {T : Nat} {TD : T6} {P1 : List (List (List b7))} {L : List T6} {b t c x : Nat} (k3 : TD.1 = T)
    (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) (o2 : (L.map Prod.fst).Nodup)
    (hD : ∀ e, (∃ D2 ∈ P1, ∃ d1 ∈ D2, e ∈ d1) → e = (o7 (L.map Prod.fst), b, t) → ¬ W0 T e.1 e.2.1 e.2.2)
    (h : i1 TD P1 L b t c x = true) : ¬ W0 T (L.map Prod.fst) b t := by
  match c, h with
  | 0, h => exact i2 x8 b t k3 Y2 hL h
  | 1, h => exact L6 x8 b t o2 h
  | 2, h => exact M8 x8 b t k3 Y2 hL h
  | 3, h => exact A49 x8 b t k3 Y2 hL h
  | 4, h => exact T3 x8 t k3 Y2 hL o2 h
  | 5, h => exact T3 x8 t k3 Y2 hL o2 h
  | n + 6, h =>
    change i0 P1 x (L.map Prod.fst, b, t) = true at h
    intro e6
    unfold i0 at h
    cases he : e9 P1 x with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      have e1 := i32 h
      apply hD e (U41 P1 _ e he) e1
      rw [e1]
      show O0 H6 x8 T (o7 (L.map Prod.fst)).toFinset b t
      rw [t25]
      exact e6
def E37 (F4 n H : Nat) : Nat :=
 cond (Nat.blt (H % 8) 4) (H / 8) (cond (Nat.blt (H % 8) 6) (H / 2 ^ (3 + n)) (H / 2 ^ (3 + F4)))
end B5
namespace Z6
open t4 Q7 P8 i9 B5
def M3 (W : List (List (List Nat))) (w : Nat) : Nat → Nat → List (b7 × Nat)
  | 0, _ => []
  | k + 1, v =>
    (fun e : Nat => ((w9 W w (e % 16) (e / 4096), e / 16 % 16, e / 256 % 16), e / 2 ^ (12 + w * (e % 16))))
      (v / 2 ^ 16 % 2 ^ (v % 2 ^ 16)) :: M3 W w k (v / 2 ^ (16 + v % 2 ^ 16))
def F7 (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
 match o with
 | none => none
 | some h => f h
theorem X4 {o : Option Nat} {f : Nat → Option Nat} {r : Nat} (h : F7 o f = some r) :
  ∃ x, o = some x ∧ f x = some r := by
 cases o with
 | none => cases h
 | some x => exact ⟨x, rfl, h⟩
def U0 (TD : T6) (P1 : List (List (List b7))) (F4 m : Nat) (L : List T6) (b t H : Nat) : Bool :=
 i1 TD P1 L b t (H % 8) (cond (Nat.blt (H % 8) 6) (H / 8 % 2 ^ m) (H / 8 % 2 ^ F4))
def w1 (TD : T6) (P1 : List (List (List b7))) (F4 : Nat) (S : List Nat) (g : Nat) (L : List T6) (m b t : Nat)
    (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (I8 S g) (some H) (cond (U0 TD P1 F4 m L b t H) (some (E37 F4 m H)) none))
theorem W19 {TD : T6} {P1 : List (List (List b7))} {F4 : Nat} {S : List Nat} {g : Nat} {L : List T6}
  {m b t : Nat} {f : Bool} {H r : Nat} (h : w1 TD P1 F4 S g L m b t f H = some r) :
  f = true ∨ I8 S g = true ∨ ∃ c x, i1 TD P1 L b t c x = true := by
 cases f
 ·cases hb : I8 S g
  ·cases hk : U0 TD P1 F4 m L b t H
   ·unfold w1 at h
    rw [hb, hk] at h
    cases h
   ·exact Or.inr (Or.inr ⟨_, _, hk⟩)
  ·exact Or.inr (Or.inl rfl)
 ·exact Or.inl rfl
theorem U58 {f b : Bool} {P : Prop} (hb : b = false) (e : f = true ∨ b = true ∨ P) : f = true ∨ P := by
 rcases e with e | e | e
 ·exact Or.inl e
 ·rw [hb] at e; cases e
 ·exact Or.inr e
def Y8 (L : List T6) (a d g : T6) (W2 g9 : Bool) : List T6 := i3 g9 d.1 (i3 W2 a.1 L) ++ [g]
def K6 (n b' j2 sd : Nat) (g : T6) (W2 g9 : Bool) : Bool :=
 o3 n b' (B8 (!W2) + B8 (!g9)) (Nat.lor (cond W2 0 j2) (cond g9 0 sd)) g.2.2.2.2
def F2 (TD : T6) (P1 : List (List (List b7))) (F4 : Nat) (L : List T6) (n b t' R3 V0 : Nat) :
    List T6 → Nat → Option Nat
  | [], H => some H
  | a :: l, H =>
    F7 (w1 TD P1 F4 (L.map Prod.fst) (a.1 ^^^ Y5) (i3 false a.1 L ++ [Z2 a]) n b t'
        (Nat.blt (b + 1) n || m4 t' R3 V0 (Z2 a)) H) fun H1 =>
    F7 (w1 TD P1 F4 (L.map Prod.fst) (a.1 ^^^ Y5) (L ++ [Z2 a]) (n + 1) b t'
        (Nat.blt (b + 1) (n + 1) || m4 t' R3 V0 (Z2 a)) H1) fun H2 =>
    F2 TD P1 F4 L n b t' R3 V0 l H2
theorem n43 {TD : T6} {P1 : List (List (List b7))} {F4 : Nat} {L : List T6} {n b t' R3 V0 : Nat} :
    ∀ (l : List T6) (H r : Nat), F2 TD P1 F4 L n b t' R3 V0 l H = some r →
    ∀ a ∈ l, ∀ k ∈ S5 L n b t' R3 V0 a, k.2 = true ∨ ∃ cc x, i1 TD P1 k.1 b t' cc x = true
  | [], _, _, _, a, ha, _, _ => by simp at ha
  | a0 :: l, H, r, h, a, ha, k, hk => by
    unfold F2 at h
    obtain ⟨H1, h1, h⟩ := X4 h
    obtain ⟨H2, h2, m0⟩ := X4 h
    rcases List.mem_cons.1 ha with rfl | ha
    · unfold S5 at hk
      cases hb : I8 (L.map Prod.fst) (a.1 ^^^ Y5)
      · rw [hb] at hk
        simp only [Bool.cond_false, List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl
        · exact U58 hb (W19 h1)
        · exact U58 hb (W19 h2)
      · rw [hb] at hk
        simp at hk
    · exact n43 l H2 r m0 a ha k hk
theorem a49 {o : Option Nat} (h : o.isSome = true) : ∃ r, o = some r := by
 cases o with
 | none => cases h
 | some r => exact ⟨r, rfl⟩
def D6 (x k m : Nat) : Nat := Nat.lor (Nat.land x m) (Nat.shiftLeft (Nat.xor x (Nat.land x m)) k)
theorem H95 (x k m p : Nat) : (D6 x k m).testBit p = true ↔
  (x.testBit p = true ∧ m.testBit p = true) ∨ (k ≤ p ∧ x.testBit (p - k) = true ∧ m.testBit (p - k) = false) := by
 unfold D6
 rw [T8, E3, b8, j3, E3]
 cases x.testBit p <;> cases m.testBit p <;> cases x.testBit (p - k) <;> cases m.testBit (p - k) <;> simp
def E1 (g w x : Nat) : Prop :=
 ∀ p, x.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < g ∧ w.testBit (g * (p / (64 * g)) + p % (64 * g)) = true)
theorem w2 {g h w x m : Nat} (hx : E1 g w x) (hm : ∀ p, m.testBit p = true ↔ (p < 4096 ∧ p % (64 * g) < h))
    (z29 : h < g)
    (d55 : ∀ p, p < 4096 → p % (64 * g) < h →
      p % (64 * h) < h ∧ h * (p / (64 * h)) + p % (64 * h) = g * (p / (64 * g)) + p % (64 * g))
    (K82 : ∀ p, p < 4096 → p % (64 * h) < h → ¬ p % (64 * g) < h →
      63 * h ≤ p ∧ (p - 63 * h) % (64 * g) < g ∧ h ≤ (p - 63 * h) % (64 * g) ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h))
    (m92 : ∀ p, 63 * h ≤ p → p - 63 * h < 4096 → (p - 63 * h) % (64 * g) < g → ¬ (p - 63 * h) % (64 * g) < h →
      p < 4096 ∧ p % (64 * h) < h ∧
      g * ((p - 63 * h) / (64 * g)) + (p - 63 * h) % (64 * g) = h * (p / (64 * h)) + p % (64 * h)) :
    E1 h w (D6 x (63 * h) m) := by
  intro p
  have q90 : m.testBit (p - 63 * h) = false ↔ ¬ (p - 63 * h < 4096 ∧ (p - 63 * h) % (64 * g) < h) := by
    rw [← hm]; simp
  rw [H95, hx p, hx (p - 63 * h), hm p, q90]
  constructor
  · rintro (⟨⟨h1, -, m0⟩, -, h5⟩ | ⟨C9, ⟨h1, h2, m0⟩, X9⟩)
    · obtain ⟨e1, e2⟩ := d55 p h1 h5
      exact ⟨h1, e1, by rw [e2]; exact m0⟩
    · have k2 : ¬ (p - 63 * h) % (64 * g) < h := fun r6 => X9 ⟨h1, r6⟩
      obtain ⟨e1, e2, O7⟩ := m92 p C9 h1 h2 k2
      exact ⟨e1, e2, by rw [← O7]; exact m0⟩
  · rintro ⟨h1, h2, m0⟩
    by_cases c : p % (64 * g) < h
    · obtain ⟨-, e2⟩ := d55 p h1 c
      exact Or.inl ⟨⟨h1, by omega, by rw [← e2]; exact m0⟩, h1, c⟩
    · obtain ⟨e1, e2, O7, U8⟩ := K82 p h1 h2 c
      exact Or.inr ⟨e1, ⟨by omega, e2, by rw [U8]; exact m0⟩, fun r6 => absurd r6.2 (by omega)⟩
def K5 (G h : Nat) : Nat → Nat
 | 0 => 0
 | n + 1 => Nat.lor (2 ^ h - 1) (Nat.shiftLeft (K5 G h n) G)
theorem d8 (G h : Nat) (r6 : h ≤ G) : ∀ n p, (K5 G h n).testBit p = true ↔ (p < G * n ∧ p % G < h)
  | 0, p => by simp [K5]
  | n + 1, p => by
    rw [K5, T8, b8, Nat.testBit_two_pow_sub_one, Nat.mul_succ]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, d8 G h r6 n (p - G)]
      constructor
      · rintro (h1 | ⟨-, h2, m0⟩)
        · omega
        · exact ⟨by omega, m0⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨by omega, by omega, h2⟩
theorem N36 : ∀ p, (K5 4096 32 1).testBit p = true ↔ (p < 4096 ∧ p % (64 * 64) < 32) :=
 d8 4096 32 (by decide) 1
theorem a37 : ∀ p, (K5 2048 16 2).testBit p = true ↔ (p < 4096 ∧ p % (64 * 32) < 16) :=
 d8 2048 16 (by decide) 2
theorem q21 : ∀ p, (K5 1024 8 4).testBit p = true ↔ (p < 4096 ∧ p % (64 * 16) < 8) :=
 d8 1024 8 (by decide) 4
theorem X15 : ∀ p, (K5 512 4 8).testBit p = true ↔ (p < 4096 ∧ p % (64 * 8) < 4) :=
 d8 512 4 (by decide) 8
theorem K40 : ∀ p, (K5 256 2 16).testBit p = true ↔ (p < 4096 ∧ p % (64 * 4) < 2) :=
 d8 256 2 (by decide) 16
theorem e66 : ∀ p, (K5 128 1 32).testBit p = true ↔ (p < 4096 ∧ p % (64 * 2) < 1) :=
 d8 128 1 (by decide) 32
def S4 (w : Nat) : Nat :=
 D6 (D6 (D6 (D6 (D6 (D6 w (63 * 32) (K5 4096 32 1)) (63 * 16) (K5 2048 16 2)) (63 * 8) (K5 1024 8 4))
  (63 * 4) (K5 512 4 8)) (63 * 2) (K5 256 2 16)) (63 * 1) (K5 128 1 32)
theorem O94 {w : Nat} (hw : w < 2 ^ 64) : S4 w = d6 w := by
 have C9 : E1 64 w w := by
  intro p
  by_cases hp : p < 64
  ·rw [show 64 * (p / (64 * 64)) + p % (64 * 64) = p by omega]
   exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩
  ·rw [V21 hw (by omega)]
   simp only [Bool.false_eq_true, false_iff]
   rintro ⟨h1, h2, -⟩
   omega
 have h1 := w2 C9 N36 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h2 := w2 h1 a37 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have m0 := w2 h2 q21 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have X9 := w2 m0 X15 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have h5 := w2 X9 K40 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 have k2 := w2 h5 e66 (by decide) (fun p _ _ => by omega) (fun p _ _ _ => by omega) (fun p _ _ _ _ => by omega)
 apply Nat.eq_of_testBit_eq
 intro p
 apply Bool.eq_iff_iff.2
 unfold S4
 rw [k2 p, b1]
 simp only [Bool.and_eq_true, decide_eq_true_eq]
 constructor
 ·rintro ⟨A7, l1, U2⟩
  exact ⟨⟨A7, by omega⟩, by rw [show p / 64 = 1 * (p / (64 * 1)) + p % (64 * 1) by omega]; exact U2⟩
 ·rintro ⟨⟨A7, l1⟩, U2⟩
  exact ⟨A7, by omega, by rw [show 1 * (p / (64 * 1)) + p % (64 * 1) = p / 64 by omega]; exact U2⟩
def D44 (w : Nat) : T6 := J0 w (S4 w)
theorem Y84 : ∀ (S : List Nat), (∀ w ∈ S, w < 2 ^ 64) → S.map D44 = S.map mkD
  | [], _ => rfl
  | w :: S, h => by
    rw [List.map_cons, List.map_cons, Y84 S (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    show J0 w (S4 w) :: _ = J0 w (d6 w) :: _
    rw [O94 (h w (List.mem_cons_self ..))]
end Z6
namespace Z6
open t4 Q7 P8 i9 B5
def Sub (x y : Nat) : Prop := ∀ i, x.testBit i = true → y.testBit i = true
section S27
variable {T : Nat} {TD : T6} {L : List T6}
theorem x2 (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) {p3 : Nat} (R8 : Sub (acc L 0 0).2 p3)
  {e : T6} (he : e ∈ L) {p : Nat} (h : (I9 TD e p3).testBit p = true) :
  p < 4096 ∧ p % 64 = 0 ∧ ∀ hp : p / 64 < 64, z2 H6 (C5 T) (L.map Prod.fst).toFinset e.1 ⟨p / 64, hp⟩ := by
 unfold I9 x7 at h
 simp only [E3, Y6, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨h1, hp1, hp2⟩ := h
 refine ⟨hp1, hp2, fun hp => ?_⟩
 obtain ⟨j, hj, r7⟩ := (H9 _ _).1 h1
 simp only [j3, E3] at r7
 have e1 : (p + j) / 64 = p / 64 := by omega
 have e2 : (p + j) % 64 = j := by omega
 have hu : TD.2.2.2.2.testBit (p + j) = true ∧ e.2.2.2.2.testBit (p + j) = true ∧
   p3.testBit (p + j) = false := by
  revert r7
  cases TD.2.2.2.2.testBit (p + j) <;> cases e.2.2.2.2.testBit (p + j) <;>
   cases p3.testBit (p + j) <;> simp
 obtain ⟨B7, t8, f2⟩ := hu
 rw [a4 Y2, e1, e2, k3] at B7
 have U6 := (a4 (hL e he) _).1 t8
 rw [e1, e2] at U6
 refine ⟨⟨j, hj⟩, B7.2, U6.2, fun v hv Q6 => ?_⟩
 obtain ⟨e', t9, rfl⟩ := w6 hv
 show e'.1.testBit (p / 64) = e'.1.testBit j
 by_contra B3
 have m0 : e'.2.2.2.2.testBit (p + j) = true := by
  rw [a4 (hL e' t9), e1, e2]; exact ⟨B7.1, B3⟩
 have Z8 : e' ≠ e := fun C9 => Q6 (by rw [C9])
 have X9 := R8 _ (x3 (p + j) L 0 0 e' e t9 he Z8 m0 t8)
 rw [f2] at X9
 exact Bool.noConfusion X9
theorem k70 (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) {p3 : Nat} (R8 : Sub (acc L 0 0).2 p3)
    {e e' : T6} (he : e ∈ L) (t9 : e' ∈ L)
    (B3 : e.1 ≠ e'.1) (h : pr (e, I9 TD e p3) (e', I9 TD e' p3) = true) :
    Y4 H6 (C5 T) (L.map Prod.fst).toFinset e.1 e'.1 := by
  have key : ∀ f : T6, Good f → o8 (Nat.land (I9 TD e p3) (I9 TD e' p3)) f.2.2.2.1 = true →
      ∃ x y : Fin 64, z2 H6 (C5 T) (L.map Prod.fst).toFinset e.1 x ∧
        z2 H6 (C5 T) (L.map Prod.fst).toFinset e'.1 x ∧
        z2 H6 (C5 T) (L.map Prod.fst).toFinset e.1 y ∧
        z2 H6 (C5 T) (L.map Prod.fst).toFinset e'.1 y ∧ f.1.testBit x.val ≠ f.1.testBit y.val := by
    intro f hf hv
    obtain ⟨p, d9, h1, h2, m0, X9⟩ := a8 hv
    rw [E3, Bool.and_eq_true] at h1 h2
    obtain ⟨A7, l1, U2⟩ := x2 k3 Y2 hL R8 he h1.1
    obtain ⟨-, -, V7⟩ := x2 k3 Y2 hL R8 t9 h1.2
    obtain ⟨o4, o6, V8⟩ := x2 k3 Y2 hL R8 he h2.1
    obtain ⟨-, -, G1⟩ := x2 k3 Y2 hL R8 t9 h2.2
    have r1 : p / 64 < 64 := by omega
    have j8 : d9 / 64 < 64 := by omega
    rw [(hf p).2.2.1] at m0
    rw [(hf d9).2.2.1] at X9
    simp only [A7, l1, o4, o6, decide_true, Bool.true_and] at m0 X9
    refine ⟨⟨p / 64, r1⟩, ⟨d9 / 64, j8⟩, U2 r1, V7 r1, V8 j8, G1 j8, ?_⟩
    show f.1.testBit (p / 64) ≠ f.1.testBit (d9 / 64)
    rw [m0, X9]; exact Bool.noConfusion
  unfold pr o1 at h
  dsimp only at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨x, y, s1, s2, y1, w3, hd⟩ := key e (hL e he) h
    exact ⟨B3, x, y, s1, s2, y1, w3, Or.inl hd⟩
  · obtain ⟨x, y, s1, s2, y1, w3, hd⟩ := key e' (hL e' t9) h
    exact ⟨B3, x, y, s1, s2, y1, w3, Or.inr hd⟩
theorem s20 (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e) {p3 : Nat} (R8 : Sub (acc L 0 0).2 p3)
  {e : T6} (he : e ∈ L)
  (h : i4 TD (e, I9 TD e p3) = true) : M9 H6 (C5 T) (L.map Prod.fst).toFinset e.1 := by
 unfold i4 at h
 dsimp only at h
 rw [Bool.or_eq_true] at h
 rcases h with h | h
 ·obtain ⟨p, d9, h1, h2, m0, X9⟩ := a8 h
  rw [E3, Bool.and_eq_true] at h1 h2
  obtain ⟨A7, l1, U2⟩ := x2 k3 Y2 hL R8 he h1.1
  obtain ⟨o4, o6, V8⟩ := x2 k3 Y2 hL R8 he h2.1
  have r1 : p / 64 < 64 := by omega
  have j8 : d9 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [(Y2 p).2.2.1] at t1
  rw [(Y2 d9).2.2.1] at t2
  rw [(hL e he p).2.2.1] at m0
  rw [(hL e he d9).2.2.1] at X9
  simp only [A7, l1, o4, o6, decide_true, Bool.true_and, k3] at m0 X9 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨d9 / 64, j8⟩, U2 r1, V8 j8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (d9 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (d9 / 64)
   rw [m0, X9]; exact Bool.noConfusion
 ·obtain ⟨p, d9, h1, h2, m0, X9⟩ := a8 h
  rw [E3, Bool.and_eq_true] at h1 h2
  obtain ⟨A7, l1, U2⟩ := x2 k3 Y2 hL R8 he h1.1
  obtain ⟨o4, o6, V8⟩ := x2 k3 Y2 hL R8 he h2.1
  have r1 : p / 64 < 64 := by omega
  have j8 : d9 / 64 < 64 := by omega
  have t1 := h1.2
  have t2 := h2.2
  rw [j3, (Y2 p).2.2.1, Y6] at t1
  rw [j3, (Y2 d9).2.2.1, Y6] at t2
  rw [(hL e he p).2.2.1] at m0
  rw [(hL e he d9).2.2.1] at X9
  simp only [A7, l1, o4, o6, decide_true, Bool.true_and, k3, Bool.xor_true, Bool.not_eq_true'] at m0 X9 t1 t2
  refine ⟨⟨p / 64, r1⟩, ⟨d9 / 64, j8⟩, U2 r1, V8 j8, ?_, ?_⟩
  ·show T.testBit (p / 64) = T.testBit (d9 / 64)
   rw [t1, t2]
  ·show e.1.testBit (p / 64) ≠ e.1.testBit (d9 / 64)
   rw [m0, X9]; exact Bool.noConfusion
def p9 (TD : T6) (C : List T6) (p3 len b : Nat) (β : Bool) : Bool :=
 Nat.blt (b + 2) (len + C.length + B8 β) && V4 pr (C.map (fun e => (e, I9 TD e p3))) &&
  (!β || (C.map (fun e => (e, I9 TD e p3))).all (i4 TD))
theorem G39 (ok : Nat → Prop) (t : Nat) (k3 : TD.1 = T) (Y2 : Good TD) (hL : ∀ e ∈ L, Good e)
  (o2 : (L.map Prod.fst).Nodup) {C : List T6} (N8 : ∀ e ∈ C, e ∈ L) (O9 : (C.map Prod.fst).Nodup)
  {p3 len b : Nat} (R8 : Sub (acc L 0 0).2 p3) (hlen : len ≤ L.length) {β : Bool}
  (h : p9 TD C p3 len b β = true) : ¬ O0 H6 ok T (L.map Prod.fst).toFinset b t := by
 intro e6
 have N6 := f5 H6 (C5 T) ok T (fun _ => rfl) e6
 unfold p9 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨⟨D5, Y1⟩, n7⟩ := h
 have x4 : ∀ i ∈ (C.map Prod.fst).toFinset, ∃ e ∈ C, e.1 = i := by
  intro i hi; rw [List.mem_toFinset, List.mem_map] at hi; exact hi
 have S8 : L3 H6 (C5 T) (L.map Prod.fst).toFinset (C.map Prod.fst).toFinset β := by
  refine ⟨fun w hw => ?_, ?_, ?_⟩
  ·obtain ⟨e, he, rfl⟩ := x4 w hw
   exact List.mem_toFinset.2 (List.mem_map_of_mem (N8 e he))
  ·intro i hi j hj hij
   obtain ⟨G4, l9, rfl⟩ := x4 i hi
   obtain ⟨l4, q9, rfl⟩ := x4 j hj
   have B3 : (G4, I9 TD G4 p3) ≠ (l4, I9 TD l4 p3) :=
    fun C9 => hij (by rw [(Prod.mk.inj C9).1])
   rcases j1 pr _ Y1 _ (List.mem_map_of_mem (f := fun e => (e, I9 TD e p3)) l9)
    _ (List.mem_map_of_mem (f := fun e => (e, I9 TD e p3)) q9) B3 with h1 | h1
   ·exact k70 k3 Y2 hL R8 (N8 _ l9) (N8 _ q9) hij h1
   ·exact A76 H6 (C5 T) (k70 k3 Y2 hL R8 (N8 _ q9) (N8 _ l9) (Ne.symm hij) h1)
  ·intro hb i hi
   obtain ⟨G4, l9, rfl⟩ := x4 i hi
   rw [hb] at n7
   simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at n7
   exact s20 k3 Y2 hL R8 (N8 _ l9)
    (n7 _ (List.mem_map_of_mem (f := fun e => (e, I9 TD e p3)) l9))
 have h1 := N6.2 _ β S8
 rw [List.toFinset_card_of_nodup o2, List.toFinset_card_of_nodup O9] at h1
 simp only [List.length_map] at h1
 have h2 : b + 2 < len + C.length + B8 β := by rw [← Nat.blt_eq]; exact D5
 omega
end S27
theorem j94 (i : Nat) {l₁ l₂ : List T6} (hs : l₁.Sublist l₂) : ∀ (W1 p3 E9 s0 : Nat),
    (W1.testBit i = true → E9.testBit i = true) → (p3.testBit i = true → s0.testBit i = true) →
    ((acc l₁ W1 p3).1.testBit i = true → (acc l₂ E9 s0).1.testBit i = true) ∧
    ((acc l₁ W1 p3).2.testBit i = true → (acc l₂ E9 s0).2.testBit i = true) := by
  induction hs with
  | slnil => intro W1 p3 E9 s0 h1 h2; exact ⟨h1, h2⟩
  | cons a _ n9 =>
    intro W1 p3 E9 s0 h1 h2
    simp only [acc]
    apply n9
    · intro h; rw [T8, h1 h]; rfl
    · intro h; rw [T8, h2 h]; rfl
  | cons_cons a _ n9 =>
    intro W1 p3 E9 s0 h1 h2
    simp only [acc]
    apply n9
    · intro h
      rw [T8] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h1 h]; rfl
      · rw [h, Bool.or_true]
    · intro h
      rw [T8, E3] at h ⊢
      rcases Bool.or_eq_true_iff.1 h with h | h
      · rw [h2 h]; rfl
      · rw [Bool.and_eq_true] at h
        rw [h1 h.1, h.2]; simp
theorem D38 (g : T6) : ∀ (l : List T6) (W1 p3 : Nat), acc (l ++ [g]) W1 p3 =
    (Nat.lor (acc l W1 p3).1 g.2.2.2.2, Nat.lor (acc l W1 p3).2 (Nat.land (acc l W1 p3).1 g.2.2.2.2))
  | [], _, _ => rfl
  | e :: l, W1, p3 => by
    rw [List.cons_append]
    simp only [acc]
    exact D38 g l _ _
theorem h66 (k : Bool) (w : Nat) (L : List T6) : (i3 k w L).Sublist L := by
 cases k
 ·exact List.filter_sublist
 ·exact List.Sublist.refl _
theorem l15 {k : Bool} {w : Nat} {L : List T6} {e : T6} (he : e ∈ L) (h : (k || !(Nat.beq e.1 w)) = true) :
  e ∈ i3 k w L := by
 cases k
 ·rw [Bool.false_or] at h
  exact List.mem_filter.2 ⟨he, h⟩
 ·exact he
theorem w10 {S : List Nat} {x : Nat} (h : I8 S x = false) : x ∉ S := by
 intro hx
 have h1 : S.any (fun v => Nat.beq v x) = true := List.any_eq_true.2 ⟨x, hx, Nat.beq_refl x⟩
 unfold I8 at h
 rw [h1] at h
 simp at h
def A8 (TD : T6) (L : List T6) (n W1 p3 b' x : Nat) (a d g : T6) (W2 g9 : Bool) : Bool :=
  (fun C : List T6 => C.all (fun e => (W2 || !(Nat.beq e.1 a.1)) && (g9 || !(Nat.beq e.1 d.1))) &&
    p9 TD C (Nat.lor p3 (Nat.land W1 g.2.2.2.2)) (n + 1 - (B8 (!W2) + B8 (!g9))) b' (Nat.beq (x % 2) 1))
  (l5 (g :: L) (x / 2))
theorem n36 {T : Nat} {TD : T6} {L : List T6} {a d g : T6} {W2 g9 : Bool} {b' t x : Nat}
  (k3 : TD.1 = T) (Y2 : Good TD) (o2 : (L.map Prod.fst).Nodup) (Q2 : g.1 ∉ L.map Prod.fst)
  (V5 : ∀ e ∈ Y8 L a d g W2 g9, Good e) (b76 : ((Y8 L a d g W2 g9).map Prod.fst).Nodup)
  (h : A8 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g W2 g9 = true) :
  ¬ O0 H6 x8 T ((Y8 L a d g W2 g9).map Prod.fst).toFinset b' t := by
 unfold A8 at h
 simp only [Bool.and_eq_true] at h
 obtain ⟨hm, hf⟩ := h
 refine G39 x8 t k3 Y2 V5 b76 (C := l5 (g :: L) (x / 2)) ?_ ?_ ?_ ?_ hf
 ·intro e he
  have t9 := (L5 (g :: L) (x / 2)).subset he
  rcases List.mem_cons.1 t9 with rfl | heL
  ·exact List.mem_append_right _ (List.mem_singleton_self _)
  ·have hc := List.all_eq_true.1 hm e he
   rw [Bool.and_eq_true] at hc
   exact List.mem_append_left _ (l15 (l15 heL hc.1) hc.2)
 ·exact (List.nodup_cons.2 ⟨Q2, o2⟩).sublist ((L5 (g :: L) (x / 2)).map Prod.fst)
 ·intro i hi
  have hs : (Y8 L a d g W2 g9).Sublist (L ++ [g]) :=
   ((h66 g9 d.1 _).trans (h66 W2 a.1 L)).append_right [g]
  have h2 := (j94 i hs 0 0 0 0 id id).2 hi
  rw [D38] at h2
  exact h2
 ·have h1 := v8 W2 a.1 L o2
  have h2 := v8 g9 d.1 (i3 W2 a.1 L) (T49 W2 a.1 L o2)
  show L.length + 1 - (B8 (!W2) + B8 (!g9)) ≤ (i3 g9 d.1 (i3 W2 a.1 L) ++ [g]).length
  rw [List.length_append, List.length_singleton]
  omega
def q0 (TD : T6) (P1 : List (List (List b7))) (F4 : Nat) (L : List T6) (n W1 p3 : Nat) (a d g : T6) (G : Nat)
    (W2 g9 : Bool) (m b' t : Nat) (f : Bool) (H : Nat) : Option Nat :=
  cond f (some H) (cond (I8 (L.map Prod.fst) G) (some H)
    (cond (Nat.beq (H % 8) 7)
      (cond (A8 TD L n W1 p3 b' (H / 8 % 2 ^ (n + 2)) a d g W2 g9) (some (H / 2 ^ (n + 5))) none)
      (cond (U0 TD P1 F4 m (Y8 L a d g W2 g9) b' t H) (some (E37 F4 m H)) none)))
theorem w8 {TD : T6} {P1 : List (List (List b7))} {F4 : Nat} {L : List T6} {n W1 p3 : Nat} {a d g : T6}
    {G : Nat} {W2 g9 : Bool} {m b' t : Nat} {f : Bool} {H r : Nat}
    (h : q0 TD P1 F4 L n W1 p3 a d g G W2 g9 m b' t f H = some r) (hb : I8 (L.map Prod.fst) G = false) :
    f = true ∨ (∃ c x, i1 TD P1 (Y8 L a d g W2 g9) b' t c x = true) ∨
      ∃ x, A8 TD L n W1 p3 b' x a d g W2 g9 = true := by
  cases f
  · cases h7 : Nat.beq (H % 8) 7
    · cases hk : U0 TD P1 F4 m (Y8 L a d g W2 g9) b' t H
      · unfold q0 at h
        rw [hb, h7, hk] at h
        cases h
      · exact Or.inr (Or.inl ⟨_, _, hk⟩)
    · cases hc : A8 TD L n W1 p3 b' (H / 8 % 2 ^ (n + 2)) a d g W2 g9
      · unfold q0 at h
        rw [hb, h7, hc] at h
        cases h
      · exact Or.inr (Or.inr ⟨_, hc⟩)
  · exact Or.inl rfl
def b5 (TD : T6) (P1 : List (List (List b7))) (F4 : Nat) (L : List T6) (n W1 p3 b' t j2 sd : Nat) (a d : T6)
    (c : Bool) (H : Nat) : Option Nat :=
  F7 (q0 TD P1 F4 L n W1 p3 a d (F6 c a d) (P9 c a.1 d.1) false false (n - 1) b' t
      (K6 n b' j2 sd (F6 c a d) false false) H) fun H1 =>
  F7 (q0 TD P1 F4 L n W1 p3 a d (F6 c a d) (P9 c a.1 d.1) true false n b' t
      (K6 n b' j2 sd (F6 c a d) true false) H1) fun H2 =>
  F7 (q0 TD P1 F4 L n W1 p3 a d (F6 c a d) (P9 c a.1 d.1) false true n b' t
      (K6 n b' j2 sd (F6 c a d) false true) H2) fun N98 =>
  q0 TD P1 F4 L n W1 p3 a d (F6 c a d) (P9 c a.1 d.1) true true (n + 1) b' t
      (K6 n b' j2 sd (F6 c a d) true true) N98
def M2 (T : Nat) (TD : T6) (P1 : List (List (List b7))) (k : List T6 × Bool) (b t : Nat) : Prop :=
  k.2 = true ∨ (∃ cc x, i1 TD P1 k.1 b t cc x = true) ∨
    ((∀ e ∈ k.1, Good e) → (k.1.map Prod.fst).Nodup → ¬ O0 H6 x8 T (k.1.map Prod.fst).toFinset b t)
theorem R4 {T : Nat} {TD : T6} {P1 : List (List (List b7))} {L : List T6} {a d g : T6} {W2 g9 : Bool}
    {b' t : Nat} {f : Bool} (k3 : TD.1 = T) (Y2 : Good TD) (o2 : (L.map Prod.fst).Nodup)
    (Q2 : g.1 ∉ L.map Prod.fst)
    (e : f = true ∨ (∃ c x, i1 TD P1 (Y8 L a d g W2 g9) b' t c x = true) ∨
      ∃ x, A8 TD L L.length (acc L 0 0).1 (acc L 0 0).2 b' x a d g W2 g9 = true) :
    M2 T TD P1 (Y8 L a d g W2 g9, f) b' t := by
  rcases e with e | e | ⟨x, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (fun hg y7 => n36 k3 Y2 o2 Q2 hg y7 e))
theorem f66 {T : Nat} {TD : T6} {P1 : List (List (List b7))} {F4 : Nat} {L : List T6} {b' t j2 sd : Nat}
  {a d : T6} {c : Bool} {H r : Nat} (k3 : TD.1 = T) (Y2 : Good TD) (o2 : (L.map Prod.fst).Nodup)
  (h : b5 TD P1 F4 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t j2 sd a d c H = some r) :
  ∀ k ∈ S7 L L.length b' j2 sd a d c, M2 T TD P1 k b' t := by
 intro k hk
 unfold S7 at hk
 cases hb : I8 (L.map Prod.fst) (P9 c a.1 d.1)
 ·rw [hb] at hk
  have Q2 : (F6 c a d).1 ∉ L.map Prod.fst := by rw [o9]; exact w10 hb
  unfold b5 at h
  obtain ⟨H1, h1, h⟩ := X4 h
  obtain ⟨H2, h2, h⟩ := X4 h
  obtain ⟨N98, m0, X9⟩ := X4 h
  have e1 := R4 k3 Y2 o2 Q2 (w8 h1 hb)
  have e2 := R4 k3 Y2 o2 Q2 (w8 h2 hb)
  have O7 := R4 k3 Y2 o2 Q2 (w8 m0 hb)
  have U8 := R4 k3 Y2 o2 Q2 (w8 X9 hb)
  obtain ⟨g9, -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨W2, -, rfl⟩ := List.mem_map.1 hk
  cases g9 <;> cases W2
  ·exact e1
  ·exact e2
  ·exact O7
  ·exact U8
 ·rw [hb] at hk
  simp at hk
def T2 (TD : T6) (P1 : List (List (List b7))) (F4 : Nat) (L : List T6) (n W1 p3 b' t F0 : Nat) :
    List (T6 × T6) → Nat → Option Nat
  | [], H => some H
  | p :: B1, H =>
    F7 (b5 TD P1 F4 L n W1 p3 b' t (R7 F0 p3 p.1) (R7 F0 p3 p.2) p.1 p.2 false H) fun H1 =>
    F7 (b5 TD P1 F4 L n W1 p3 b' t (R7 F0 p3 p.1) (R7 F0 p3 p.2) p.1 p.2 true H1) fun H2 =>
    T2 TD P1 F4 L n W1 p3 b' t F0 B1 H2
theorem R59 {T : Nat} {TD : T6} {P1 : List (List (List b7))} {F4 : Nat} {L : List T6} {b' t F0 : Nat}
    (k3 : TD.1 = T) (Y2 : Good TD) (o2 : (L.map Prod.fst).Nodup) :
    ∀ (B1 : List (T6 × T6)) (H r : Nat),
    T2 TD P1 F4 L L.length (acc L 0 0).1 (acc L 0 0).2 b' t F0 B1 H = some r →
    ∀ p ∈ B1, ∀ k ∈ A5 L L.length b' (R7 F0 (acc L 0 0).2 p.1) (R7 F0 (acc L 0 0).2 p.2) p.1 p.2,
      M2 T TD P1 k b' t
  | [], _, _, _, p, hp, _, _ => by simp at hp
  | p0 :: B1, H, r, h, p, hp, k, hk => by
    unfold T2 at h
    obtain ⟨H1, h1, h⟩ := X4 h
    obtain ⟨H2, h2, m0⟩ := X4 h
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold A5 at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact f66 k3 Y2 o2 h1 k hk
      · exact f66 k3 Y2 o2 h2 k hk
    · exact R59 k3 Y2 o2 B1 H2 r m0 p hp k hk
def Q1 (TD : T6) (P1 : List (List (List b7))) (F4 : Nat) (L : List T6) (n b t F0 W1 p3 R3 V0 H : Nat) :
    Option Nat :=
  F7 (match t with
      | 0 => some H
      | t' + 1 => F2 TD P1 F4 L n b t' R3 V0 L H) fun H1 =>
  match b with
  | 0 => some H1
  | b' + 1 => T2 TD P1 F4 L n W1 p3 b' t F0 (a7 L) H1
theorem j54 {T : Nat} {TD : T6} {P1 : List (List (List b7))} {F4 : Nat} {L : List T6} {b t F0 R3 V0 H r : Nat}
    (k3 : TD.1 = T) (Y2 : Good TD) (o2 : (L.map Prod.fst).Nodup)
    (h : Q1 TD P1 F4 L L.length b t F0 (acc L 0 0).1 (acc L 0 0).2 R3 V0 H = some r) :
    ∀ k ∈ W8 L L.length b t F0 (acc L 0 0).2 R3 V0, M2 T TD P1 (k.1, k.2.2.2) k.2.1 k.2.2.1 := by
  intro k hk
  unfold Q1 at h
  obtain ⟨H1, h1, h2⟩ := X4 h
  unfold W8 at hk
  rcases List.mem_append.1 hk with hk | hk
  · cases t with
    | zero => simp at hk
    | succ t' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold N7 at hc
      obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      rcases n43 L H H1 h1 a ha c hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
  · cases b with
    | zero => simp at hk
    | succ b' =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
      unfold f6 at hc
      obtain ⟨p, hp, hc⟩ := List.mem_flatMap.1 hc
      exact R59 k3 Y2 o2 (a7 L) H1 r h2 p hp c hc
def X2 (T : Nat) (P1 : List (List (List b7))) (F4 : Nat) (e : b7 × Nat) : Bool :=
  e.1.1.all (fun w => Nat.ble w Y5) && e.1.1.any (fun w => w != T) && j9 e.1.1 &&
    (fun L : List T6 => (Q1 (mkD T) P1 F4 L L.length e.1.2.1 e.1.2.2 (mkD T).2.2.2.2 (acc L 0 0).1 (acc L 0 0).2
      (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl L 0) e.2).isSome) (e.1.1.map D44)
theorem m61 (T : Nat) (k3 : T < 2 ^ 64) (X : List (List (List (b7 × Nat)))) (F4 : Nat)
    (B4 : (j4 X).all (X2 T (U1 X) F4) = true) :
    ∀ e ∈ (j4 X).map Prod.fst, ¬ W0 T e.1 e.2.1 e.2.2 := by
  have Y2 : Good (mkD T) := J8 k3
  suffices H : ∀ n, ∀ e ∈ (j4 X).map Prod.fst, e.2.1 + e.2.2 < n → ¬ W0 T e.1 e.2.1 e.2.2 from
    fun e he => H _ e he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro e _ h; omega
  | succ n n9 =>
    intro e he D5 e6
    obtain ⟨⟨⟨S, b, t⟩, hs⟩, T9, rfl⟩ := List.mem_map.1 he
    have y7 := List.all_eq_true.1 B4 _ T9
    simp only [X2, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, bne_iff_ne, ne_eq] at y7
    obtain ⟨⟨⟨hb, ⟨w, hw, C48⟩⟩, o2⟩, hk⟩ := y7
    have L7 : ((S.map mkD).map Prod.fst).Nodup := by rw [A3]; exact v27 S o2
    have f8 : ∀ w ∈ S, w < 2 ^ 64 := by
      intro w hw
      have := Nat.le_of_ble_eq_true (hb w hw)
      rw [B9] at this
      exact Nat.lt_of_le_of_lt this (Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos)
    rw [Y84 S f8] at hk
    obtain ⟨j87, hk⟩ := a49 hk
    have hL : ∀ e ∈ S.map mkD, Good e := by
      intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      exact J8 (f8 w hw)
    have Z53 : ∀ c b' t', (c, b', t') ∈ X3 S b t → b' + t' < b + t → W0 T c b' t' → False := by
      intro c b' t' hc x24 j0
      have R8 : (c, b', t') ∈ (U4 (S.map mkD) b t).map (fun k => (k.1.map Prod.fst, k.2)) := by
        rw [d85, A3]; exact hc
      obtain ⟨⟨P3, i5, t''⟩, z0, f3⟩ := List.mem_map.1 R8
      simp only [Prod.mk.injEq] at f3
      obtain ⟨rfl, rfl, rfl⟩ := f3
      have V5 := a27 hL z0
      have M5 := E89 L7 z0
      rw [← g42 (S.map mkD) (S.map mkD).length b t (mkD T).2.2.2.2 (acc (S.map mkD) 0 0).2
        (Nat.land (mkD T).2.1 (mkD T).2.2.2.2) (nl (S.map mkD) 0)] at z0
      obtain ⟨⟨L2, d17, t2, f⟩, G98, X20⟩ := List.mem_map.1 z0
      simp only [Prod.mk.injEq] at X20
      obtain ⟨rfl, rfl, rfl⟩ := X20
      rcases j54 rfl Y2 L7 hk _ G98 with hf | ⟨w43, x0, j5⟩ | hfast
      · rcases Z34 (TD := mkD T) L7 G98 hf with hc | hc | hc
        · exact L6 x8 _ _ M5 hc j0
        · exact i2 x8 _ _ rfl Y2 V5 hc j0
        · exact M8 x8 _ _ rfl Y2 V5 hc j0
      · refine n59 (T := T) rfl Y2 V5 M5 (fun e2 X54 s10 => n9 e2 (y56 X54) ?_) j5 j0
        rw [s10]
        simp only at D5 ⊢
        omega
      · exact hfast V5 M5 j0
    rcases U92 H6 x8 T e6 with h1 | ⟨t', S', rfl, Q9, k4⟩ | ⟨b', S', rfl, Q9, k4⟩
    · have : w ∈ S.toFinset := List.mem_toFinset.2 hw
      rw [h1, Finset.mem_singleton] at this
      exact C48 this
    · obtain ⟨c, hc, e7⟩ := G51 f8 Q9
      refine Z53 c b t' ?_ (by omega) (by show O0 H6 x8 T c.toFinset b t'; rw [e7]; exact k4)
      unfold X3
      exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    · obtain ⟨c, hc, e7⟩ := Y11 f8 Q9
      refine Z53 c b' t ?_ (by omega) (by show O0 H6 x8 T c.toFinset b' t; rw [e7]; exact k4)
      unfold X3
      exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩)
theorem S73 (T B : Nat) (k3 : T < 2 ^ 64) (z9 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (F5 : T ∉ j6)
    (X : List (List (List (b7 × Nat)))) (P1 : List (List (List b7))) (X7 : P1 = U1 X) (F4 : Nat)
    (B4 : X.all (fun p3 => p3.all (fun W1 => W1.all (X2 T P1 F4))) = true) (K8 : Nat)
    (E0 : y9 (mkD T) ((j4 X).map Prod.fst) (G8 B) K8 = true) :
    ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => T.testBit (PEqualNP.MetaComplexity.tableIndex x)) s →
      B + 1 ≤ s := by
  subst X7
  have D4 := t57 _ X B4
  intro s hs
  by_contra D5
  obtain ⟨O3, o, hg, m46, y2, x24⟩ := p12 T s k3 hs
  obtain ⟨L, I4, s78, z7, y3⟩ := r84 T z9.1 O3 o hg y2
  obtain ⟨P3, y7, hle, hlast⟩ := normalize T z9 L I4 z7 y3
  rcases hlast with ⟨_, a61⟩ | hlast
  · exact F5 a61
  have e6 := N0 T P3 j6 y7 k1 (Or.inr hlast)
  have hsum := B2 P3
  have k5 := j65 H6 x8 T e6 (B - O6 P3) (by omega)
  have T9 : ((j6.filter (R0 T P3)), B - O6 P3, O6 P3) ∈ L0 B :=
    List.mem_flatMap.2 ⟨_, S6 _ j6, List.mem_map.2 ⟨O6 P3, List.mem_range.2 (by omega), rfl⟩⟩
  rw [← b52] at T9
  obtain ⟨⟨R, b', t'⟩, hk, f3⟩ := List.mem_map.1 T9
  simp only [Prod.mk.injEq] at f3
  obtain ⟨e1, rfl, rfl⟩ := f3
  obtain ⟨H, j5⟩ := g6 _ _ _ _ E0 _ hk
  have h9 := U31 (T := T) rfl (J8 k3) (T96 hk) (z46 hk)
    (fun e he _ => m61 T k3 X F4 D4 e he) j5
  rw [e1] at h9
  exact h9 k5
end Z6
namespace A54
open t4 Q7 P8 i9 B5 Z6
open PEqualNP.CircuitLowerBounds in
theorem f79 (g : k8) : (Q3 g).1 = g.1 := by
 obtain ⟨o, l⟩ := g
 cases o <;> rfl
theorem N99 (g : k8) : F8 (Q3 g) = F8 g := by
 unfold F8
 rw [f79]
theorem F1 (T : Nat) : ∀ (L : List k8) (C : List Nat), O6 (G9 T C L) ≤ O6 L
  | [], _ => Nat.le_refl _
  | g :: L, C => by
      rw [v7]
      have h1 := F1 T L C
      have h2 := F1 T L (C ++ [O2 g])
      split
      · show _ ≤ cond (F8 g) 1 0 + O6 L
        cases F8 g <;> simp only [cond] <;> omega
      · split
        · show cond (F8 (Q3 g)) 1 0 + O6 _ ≤ cond (F8 g) 1 0 + O6 L
          rw [N99]
          omega
        · show _ ≤ cond (F8 g) 1 0 + O6 L
          cases F8 g <;> simp only [cond] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem E72 : ∀ (O3 : List Gate) (w : List Nat) (o : Nat),
    O6 (W7 w O3) = PEqualNP.NotBracket.notCount ⟨O3, o⟩
  | [], _, _ => rfl
  | g :: O3, w, o => by
      have n9 := E72 O3 (l6 w g) o
      simp only [PEqualNP.NotBracket.notCount, List.filter_cons] at n9 ⊢
      show cond (F8 (g.op, g.inputs.map fun i => w.getD i 0)) 1 0 + O6 (W7 (l6 w g) O3) = _
      rw [n9]
      obtain ⟨op, B6⟩ := g
      cases op <;> simp [F8] <;> omega
open PEqualNP.CircuitLowerBounds in
theorem O19 (T : Nat) (k3 : T < 2 ^ 64) (C : Circuit) (w4 : PEqualNP.MetaComplexity.FanInTwo C)
    (K2 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) :
    (∀ g ∈ C.gates, C6 g.op ∧ g.inputs.length ≤ 2) ∧ (X6 C.gates).getD C.output 0 = T ∧
      ∀ v ∈ X6 C.gates, v < 2 ^ 64 := by
  have g3 : ∀ g ∈ C.gates, C6 g.op := by
    intro g hg
    have := (w4 g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  have D5 := (f1 0 (by decide) C.gates j6 _ g3 rfl k1).2
  refine ⟨fun g hg => ⟨g3 g hg, (w4 g hg).2⟩, ?_, D5⟩
  apply G0 _ _ (I1 _ D5 _) k3
  intro p hp
  have hw := (f1 p hp C.gates j6 (X0 p) g3 (Z84 p hp) k1).1
  have he : C.eval (X0 p) = T.testBit (PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => p.testBit i)) :=
    K2 (fun i : Fin 6 => p.testBit i)
  rw [o61 p hp] at he
  rw [← he, F9]
  show _ = (C.wires (X0 p)).getD C.output false
  unfold Circuit.wires
  rw [← hw]
open PEqualNP.CircuitLowerBounds in
theorem M12 (T B G3 : Nat) (k3 : T < 2 ^ 64) (z9 : T ≠ 0 ∧ T ≠ 2 ^ 64 - 1) (F5 : T ∉ j6)
  (X : List (List (List (b7 × Nat)))) (P1 : List (List (List b7))) (X7 : P1 = U1 X) (F4 : Nat)
  (B4 : X.all (fun p3 => p3.all (fun W1 => W1.all (X2 T P1 F4))) = true) (K8 : Nat)
  (E0 : y9 (mkD T) ((j4 X).map Prod.fst) ((G8 B).filter (fun k => Nat.ble k.2.2 G3)) K8 = true)
  (C : Circuit) (w4 : PEqualNP.MetaComplexity.FanInTwo C) (l0 : C.size ≤ B)
  (hnot : PEqualNP.NotBracket.notCount C ≤ G3)
  (K2 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (PEqualNP.MetaComplexity.tableIndex x)) : False := by
 subst X7
 have D4 := t57 _ X B4
 obtain ⟨hg, y2, _⟩ := O19 T k3 C w4 K2
 obtain ⟨h1, h2, m0, X9⟩ := P5 C.gates j6
 have z7 : ∀ g ∈ W7 j6 C.gates, C6 g.1 ∧ g.2.length ≤ 2 := by
  intro g hg'
  obtain ⟨S0, J9, e1, e2⟩ := X9 g hg'
  rw [e1, e2]; exact hg S0 J9
 have y3 : T ∈ j6 ++ u4 (W7 j6 C.gates) := by
  rw [h2]
  rw [X6, List.getD_eq_getElem?_getD] at y2
  cases h : (C.gates.foldl l6 j6)[C.output]? with
  | none => rw [h] at y2; exact absurd y2.symm z9.1
  | some v => rw [h] at y2; subst y2; exact List.mem_of_getElem? h
 have W3 : ∀ x ∈ j6, Y0 j6 x := fun x hx => Or.inl hx
 have y7 := X8 T (W7 j6 C.gates) j6 j6 j6 h1 W3 z7 k1 (fun x hx => hx) (fun x hx _ => hx)
 have hle := g2 T (W7 j6 C.gates) j6
 have K1 := F1 T (W7 j6 C.gates) j6
 rw [E72 C.gates j6 C.output] at K1
 have hlast : (u4 (G9 T j6 (W7 j6 C.gates))).getLast? = some T := by
  by_cases he : G9 T j6 (W7 j6 C.gates) = []
  ·exact absurd (e5 T z9.1 z9.2 _ j6 j6 h1 W3 y3 he) F5
  ·exact I5 T _ j6 he
 have J97 : C.size = C.gates.length := rfl
 have H57 : PEqualNP.NotBracket.notCount ⟨C.gates, C.output⟩ ≤ G3 := hnot
 generalize G9 T j6 (W7 j6 C.gates) = P3 at y7 hle K1 hlast
 have e6 := N0 T P3 j6 y7 k1 (Or.inr hlast)
 have hsum := B2 P3
 have k5 := j65 H6 x8 T e6 (B - O6 P3) (by omega)
 have T9 : ((j6.filter (R0 T P3)), B - O6 P3, O6 P3) ∈ L0 B :=
  List.mem_flatMap.2 ⟨_, S6 _ j6, List.mem_map.2 ⟨O6 P3, List.mem_range.2 (by omega), rfl⟩⟩
 rw [← b52] at T9
 obtain ⟨⟨R, b', t'⟩, hk, f3⟩ := List.mem_map.1 T9
 simp only [Prod.mk.injEq] at f3
 obtain ⟨e1, rfl, rfl⟩ := f3
 have s95 : (R, B - O6 P3, O6 P3) ∈ (G8 B).filter (fun k => Nat.ble k.2.2 G3) :=
  List.mem_filter.2 ⟨hk, by show Nat.ble (O6 P3) G3 = true; rw [Nat.ble_eq]; omega⟩
 obtain ⟨H, j5⟩ := g6 _ _ _ _ E0 _ s95
 have h9 := U31 (T := T) rfl (J8 k3) (T96 hk) (z46 hk)
  (fun e he _ => m61 T k3 X F4 D4 e he) j5
 rw [e1] at h9
 exact h9 k5
end A54
namespace U
open t4 Q7 P8 i9 B5 Z6 A54
def T : Nat := 8499794249291726847
def B : Nat := 12
def G3 : Nat := 2
def F4 : Nat := 12
def W : List (List (List Nat)) := [[[0xaaaaaaaa, 0x1155115533ff33ff, 0x11551155ffffffff, 0x1155337733ff33ff, 0x115533ff33ff33ff, 0x22aa33ff000033ff, 0x44004400cc00cc00, 0x44444444cccccccc], [0x50505050f0f0f0f0, 0x55005500ff00ff00, 0x5555000000000000, 0x55550000ffff0000, 0x5555555500000000, 0x555555555555ffff, 0x5555555577ff77ff, 0x55555555cc00cc00], [0x55555555f0f0f0f0, 0x55555555ffffffff, 0x555555ffffffffff, 0x55557777ffffffff, 0x8080808000000000, 0x8080808080808080, 0x8800880000000000, 0x8800880088008800], [0x8888888800000000, 0x8888888888888888, 0x88888888aaaaaaaa, 0xa0a0a0a000000000, 0xa0a0a0a0a0a0a0a0, 0xaa00aa0000000000, 0xaa00aa00aa00aa00, 0xaa88aa8800000000], [0xaa88aa88aa88aa88, 0xaaaa000000000000, 0xaaaa0000aaaa0000, 0xaaaa888800000000, 0xaaaa8888aaaa8888, 0xaaaaaa0000000000, 0xaaaaaa00aaaaaa00, 0xaaaaaaaa00000000], [0xaaaaaaaa88008800, 0xaaaaaaaa88888888, 0xaaaaaaaaa0a0a0a0, 0xaaaaaaaaaa00aa00, 0xaaaaaaaaaaaa0000, 0xaaaaaaaaaaaaaaaa, 0xc000c000c000c000, 0xc0c0c0c000000000], [0xc0c0c0c0c0c0c0c0, 0xc400c400cc00cc00, 0xc4c4c4c4c0c0c0c0, 0xc4c4c4c4cccccccc, 0xc8c8c8c8c0c0c0c0, 0xc8c8c8c8c8c8c8c8, 0xcc000000cc000000, 0xcc008800cc000000], [0xcc008800cc008800, 0xcc00c000cc00c000, 0xcc00cc0000000000, 0xcc00cc00cc000000, 0xcc00cc00cc00cc00, 0xcc40cc40ccc0ccc0, 0xcc44cc44cc00cc00, 0xcc44cc44cccccccc]],
 [[0xcc88cc88cc00cc00, 0xcc88cc88cc88cc88, 0xccc0ccc0ccc0ccc0, 0xcccc0000cccc0000, 0xcccc4444cccccccc, 0xcccc8888cccc0000, 0xcccc8888cccc8888, 0xccccc0c0ccccc0c0], [0xcccccc00cc00cc00, 0xcccccc00cccccc00, 0xcccccccc00000000, 0xcccccccc88888888, 0xccccccccc0c0c0c0, 0xcccccccccc00cc00, 0xcccccccccccc0000, 0xcccccccccccccccc], [0xcccccccceeeeeeee, 0xd0d0d0d0f0f0f0f0, 0xd5d5d5d500000000, 0xd5d5d5d5c0c0c0c0, 0xd5d5d5d5ffffffff, 0xdc00dc00fc00fc00, 0xdc50dc50fcf0fcf0, 0xdcdcdcdcfcfcfcfc], [0xdd00dd00cc00cc00, 0xdd00dd00ff00ff00, 0xdd55cc00cc00cc00, 0xdd55cc00ffffcc00, 0xdd55dd5500000000, 0xdd55dd55cc00cc00, 0xdd55dd55fcf0fcf0, 0xdd55dd55ffffffff], [0xddccddccffccffcc, 0xddddcccc00000000, 0xddddccccffffcccc, 0xdddddddd00000000, 0xddddddddcccccccc, 0xddddddddf0f0f0f0, 0xddddddddffffffff, 0xee00ee00cc00cc00], [0xee00ee00ee00ee00, 0xeeaa0000cc000000, 0xeeaacc00cc00cc00, 0xeeaacc88cc00cc00, 0xeeaaeeaa00000000, 0xeeaaeeaacc00cc00, 0xeeaaeeaaeeaaeeaa, 0xeecceecccccccccc], [0xeecceecceecceecc, 0xeeeecccc00000000, 0xeeeecccccccccccc, 0xeeeecccceeeecccc, 0xeeeeeeee00000000, 0xeeeeeeeecccccccc, 0xeeeeeeeeeeeeeeee, 0xf000f000f000f000], [0xf0c0f0c0f0c0f0c0, 0xf0f00000f0f00000, 0xf0f08080f0f00000, 0xf0f08080f0f08080, 0xf0f0a0a0f0f00000, 0xf0f0a0a0f0f0a0a0, 0xf0f0c0c0f0f00000, 0xf0f0c0c0f0f0c000]],
 [[0xf0f0c0c0f0f0c0c0, 0xf0f0d0d0f0f0f0f0, 0xf0f0f000f0f0f000, 0xf0f0f0c0f0f0f0c0, 0xf0f0f0f000000000, 0xf0f0f0f0f0f00000, 0xf0f0f0f0f0f0f0f0, 0xf4f0c4c0fcf0ccc0], [0xf4f0f4f0fcf0fcf0, 0xf500f500ff00ff00, 0xf5f50000ffff0000, 0xf5f5c4c4f0f0c0c0, 0xf5f5c4c4fcf0ccc0, 0xf5f5d5d5f0f0c0c0, 0xf5f5d5d5fcf0ccc0, 0xf5f5f0f0f0f0f0f0], [0xf5f5f5f500000000, 0xf5f5f5f5f0f0f0f0, 0xf5f5f5f5fcf0fcf0, 0xf5f5f5f5ffffffff, 0xf8f0f8f0f0f0f0f0, 0xf8f0f8f0f8f0f8f0, 0xfafafafa00000000, 0xfafafafaf0f0f0f0], [0xfafafafafafafafa, 0xfc00fc00fc00fc00, 0xfcccfcccfcccfccc, 0xfcf00000fcf00000, 0xfcf08880fcf00000, 0xfcf08880fcf08880, 0xfcf0c0c0fcf0c0c0, 0xfcf0cc00fcf0cc00], [0xfcf0cc80fcf0cc00, 0xfcf0cc80fcf0cc80, 0xfcf0ccc0fcf00000, 0xfcf0ccc0fcf0cc00, 0xfcf0ccc0fcf0ccc0, 0xfcf0dcd0fcf0fcf0, 0xfcf0f0f0fcf0f0f0, 0xfcf0fcf0f0f0f0f0], [0xfcf0fcf0fcf0fcf0, 0xfcfccccc00000000, 0xfcfcccccfcfccccc, 0xfcfcfcfc00000000, 0xfcfcfcfccccccccc, 0xfcfcfcfcfcfcfcfc, 0xfdf5ccc4fcf0ccc0, 0xfdf5ddd5fcf0ccc0], [0xfdf5fdf5f0f0f0f0, 0xfdf5fdf5fcf0fcf0, 0xff00000000000000, 0xff000000ff000000, 0xff008800ff000000, 0xff00aa00ff000000, 0xff00aa00ff00aa00, 0xff00c000ff00c000], [0xff00cc00ff000000, 0xff00cc00ff00cc00, 0xff00f000ff00f000, 0xff00ff0000000000, 0xff00ff00cc00cc00, 0xff00ff00ff000000, 0xff00ff00ff00ff00, 0xff50ff50fff0fff0]],
 [[0xff55ff5500000000, 0xff55ff55ff00ff00, 0xff55ff55ffffffff, 0xff88ff88ff00ff00, 0xff88ff88ff88ff88, 0xffaa0000ff000000, 0xffaaff00ff00ff00, 0xffaaff00ffaaff00], [0xffaaffaa00000000, 0xffaaffaaff00ff00, 0xffaaffaaffaaffaa, 0xffc0ffc0ffc0ffc0, 0xffccccccffcccccc, 0xffccffcc00000000, 0xffccffcccccccccc, 0xffccffccff00ff00], [0xffccffccffccffcc, 0xffddffdd00000000, 0xffddffddffffffff, 0xfff00000fff00000, 0xfff0ff00fff0ff00, 0xfff0fff000000000, 0xfff0fff0fff0fff0, 0xffff000000000000], [0xffff0000aaaa0000, 0xffff0000cc000000, 0xffff0000f0f00000, 0xffff0000fcf00000, 0xffff0000ff000000, 0xffff0000ffff0000, 0xffff4400cc00cc00, 0xffff4400ffffcc00], [0xffff5050fffff0f0, 0xffff555500000000, 0xffff5555cc00cc00, 0xffff5555ffff0000, 0xffff5555ffffffff, 0xffff8080ffff0000, 0xffff8080ffff8080, 0xffff8800ffff0000], [0xffff8800ffff8800, 0xffff888800000000, 0xffff888888888888, 0xffff8888cc000000, 0xffff8888cc008800, 0xffff8888ffff0000, 0xffff8888ffff8888, 0xffffaa0000000000], [0xffffaa00aa00aa00, 0xffffaa00ffff0000, 0xffffaa00ffffaa00, 0xffffaaaa00000000, 0xffffaaaaaaaaaaaa, 0xffffaaaaffff0000, 0xffffaaaaffffaaaa, 0xffffc000ffffc000], [0xffffc0c000000000, 0xffffc0c0c0c0c0c0, 0xffffc0c0cc00c000, 0xffffc0c0ccc0c0c0, 0xffffc0c0ffff0000, 0xffffc0c0ffffc0c0, 0xffffc4c4ffffc0c0, 0xffffc8c8ffffc0c0]],
 [[0xffffcc0000000000, 0xffffcc00cc00cc00, 0xffffcc00fcf0cc00, 0xffffcc00ffff0000, 0xffffcc00ffffcc00, 0xffffcc88cc00cc00, 0xffffcc88ffffcc00, 0xffffccc000000000], [0xffffccc0cc00cc00, 0xffffccc0ccc0ccc0, 0xffffccc0ffffccc0, 0xffffcccc00000000, 0xffffccccaaaa8888, 0xffffcccccc000000, 0xffffcccccc00cc00, 0xffffcccccccccccc], [0xffffccccf0f0c0c0, 0xffffccccfcf0ccc0, 0xffffccccffff0000, 0xffffccccffffc0c0, 0xffffccccffffcc00, 0xffffccccffffcccc, 0xffffd0d0fffff0f0, 0xffffdd55cc00cc00], [0xffffdd55ffffcc00, 0xffffdddd00000000, 0xffffddddffff0000, 0xffffddddffffffff, 0xfffff00000000000, 0xfffff000f000f000, 0xfffff000fffff000, 0xfffff0f000000000], [0xfffff0f0f0f0f0f0, 0xfffff0f0fffff0f0, 0xfffffcf0fffffcf0, 0xffffff0000000000, 0xffffff00aaaaaa00, 0xffffff00f0f0f000, 0xffffff00ff00ff00, 0xffffff00ffff0000], [0xffffff00ffffff00, 0xffffff5500000000, 0xffffff55ffffffff, 0xffffffcc00000000, 0xffffffccffffffcc, 0xffffffff00000000, 0xffffffff88008800, 0xffffffff88888888], [0xffffffffa0a0a0a0, 0xffffffffaa00aa00, 0xffffffffaaaa0000, 0xffffffffaaaaaaaa, 0xffffffffc000c000, 0xffffffffc0c0c0c0, 0xffffffffcc000000, 0xffffffffcc00cc00], [0xffffffffcccc0000, 0xffffffffcccccccc, 0xffffffffeeaaeeaa, 0xfffffffff000f000, 0xfffffffff0f00000, 0xfffffffff0f0c0c0, 0xfffffffff0f0f0f0, 0xfffffffffafafafa]],
 [[0xfffffffffcf0ccc0, 0xfffffffffcf0fcf0, 0xffffffffff000000, 0xffffffffff00ff00, 0xffffffffffff0000, 0xffffffffffffcc00]]]
def V2 : Nat := 9
def M90 := M3 W V2 8 0x83c83c83d41d41d41d41c01b107a83a839d141c83c83c007283a83a83b5070a0ed41c283cb5babe4313c2a11177016c8f11e23d8388f41ec1d8388f11e001983b60e1b0712d6ea187815088b30074c2718f09e13c2784f13c27c2784f09e27c2784f09e13c2784f43e13c27c1f83c01342784e31c63801e84e31e13c2718f09e13c276db6db6db96b997c86278b49d808162731c4f89e2789e4f61e2789e4f89f0f89f0f89cc731c00b44e6398f1398f13b6db6db72d73218782d2650156c718e13c2798750ea1c00b36db6db61a000e96b997c862789c998034b1c4f13d8731d8743db6db6c68001a5ae6430f04e4aa015b8e31c2784f30ea1d438006631c4b5ccbe4313c222cc01598e2789ec398ec3a1ecc712d732187811155008d
def o58 := M3 W V2 8 0x4b5ba9d1e04451400e609c31e09e31e09f03e09e31e09e31e09e09e09e09c13e09e09e09e09e31e09e13e09e09c61e09e09e09e61e09e31e09e61e61f6904f04f90f90e209e09c31c31c037413863c13c63c13c63c13c13c63863c13863c13b6db6db6db72d6eb117c86278b4a1c0c931c31c31c31c31c13c31d21c61c31c61c61e6890e90e031c31db6db6db6c1a006696b7588be4313c4e4ee02a38e18e18e18e18e09e18e90ec31c61c61e68d21c30c7018e18f2d6eb117c86278445dc044e11c83e11e11e11e11c83e11e11e11e83e11e11e11e83e11e11e11e83e11e11f03f03c02b423d07c23a83a83804e8478878478478878478478475071d211e83e11e83e83c017423d07c23e07c23e07b6db6db6db72d6eaf90c4f16854a1c0bb22388f11f11e23c4791ec1e23c4791f11e23e0f88f21d83804688f21e43c4790f11d83c4791f11e47c8f004d11e23e0f88edb6db6db72d6ea18782d0a93b00f7c1e41e41ea0ea0ea0ea0e011883d41d41d41ce8a0e41e41e007941d41d41d41d41c78a0edb6db6d944007cdcb5babe4313c4e1527701a78f11e23d8388f41ec1d8388f11e005983b0760edb6db66200366e5add430f04e152660114
def E77 := M3 W V2 8 0x31c6384f18ed1924d418e31dd2dd5f2189e11166009ec718e13c63b8a490053318e063cb5babe3d93c222cc01578e31ed0638c709e13c2780a618e025863c50638086631c0c718f2d773750c3c088b300896398e2798e0238c7013ccc7063cb5ba7b1e04455402865add508f02228a00731802384dddcdd430f0222ac00b9376e9ec781114500398c00fc25aee6eaa07811156005c
def x38 := M3 W V2 8 0x18e31ed0638c709e13c2780f618e039863c506380d618e31db6db6db0d00574b5dcdd430f04e4cc02718e6389e6380de31c07718edb6db634014d2d6e9ec782725500c1db6027a5add508f04e48a00a7180379b6d80969bbb9ba861e09c95801df6d808e9bb74f63c139228029c600ce6db6021a5aee6eaa078272560077db601fa5add4e8f04e48a00a78e18e18e02f831c31c31c31c31e6818e09e18e09e09e02d831c31c61c61e68d885224015cc31c063863863cb5dcdd5f2189e1117701a5
def I74 := M3 W V2 8 0x13151b6db96bb1ba861e0b4958018e601c01bcdb6dcde5add3d8f05a4ac00eb2684f09e13811e84f09e13c2784e035a43c8784edb6db6db72d77375503c1693300834c546db6e5ae96eaa0782d256006389e2789e2789e27019d13b6db6db72d6ea74782d25500acc70c70c7021c18e18e18e18e18f340c704f0c704f04f020c18e18e30e30f34187621489007f063863863b6db6db6d834018d2d773757c862789c9dc076b1c6384f18e61d1924d418e31db6db6db0d005f3a5babe4313c4e4cc01bb8e31c278c730f149200f618edb6db6d86802da5add5f1ec9e2726600d9
def F58 := M3 W V2 8 0x31c31c063863a5431c31c31c13c13c31c61c61c61c61e148900b3063863810e0c70c76db6db6db6e5ae96eaf90c4f1693b80c3c2789e31e13c2784f09c27c2784f13e13c2784f09e13c2784f61e13c27ca6900ab42784e31c63810684e31e13c2718f09e13c276db6db6db96b757c7b278b49d80806138c702cd09e278c709f09e13c2789f13c0ab42789f09c0a342784f31e13e5213cc784f09c09742718e31c07f42718f31e138c798e31e138c784edb6db6db72d773750c3c1693b011de38c7031c63aa84f18e1c02bc31c0930c718eb831db6db6db6e5ae96ea18782d266010b98a8db6dcb60add430f05a4ac00c713c9e6389f13c4f27c4e04da2789ec789e27029d1398e6380f689cc731e2731e276db6db6e5add3d8f05a4ca02c113c4f13c4e03ba276db6db6e5add508f05a4aa01313e0e23009b00e00e66db6dcde5aee6ea18782d26700a5
def T28 := M3 W V2 8 0xc388f60e61d0798730e063983b07661c3661c4b5ba861e060222cc01af09c63c2784f09e13c4f09f09e13c2789f09e13c2784f09e13d0f84f09f07e0f035d09e138c718e069a138c784f09c63c2784f09db6db6db6e5aed5f2189e2d276020589cc713e2789e2793d8789e2793e27c3e27c3e2731cc7033d1398e63c4e63c4edb6db6dcb5da861e0b4994055b1c6384f09e61d43a87033cdb6db6d868065a5aed5f2189e2726600d2c713c4f61cc761d0f6db6db1a018e96bb50c3c1392a8056e38c709e13cc3a8750e06398c712d76af90c4f088b300566389e27b0e63b0e87b31c4b5da861e044554023609e31c31c0bf413c27863c13c13c13c63c13c63c63ed209e31e09c13e09e09e31e09e13e13c0bb413c27c13c13c13c13c13c13c63c13cc3cc3ed209e09e61e61c413c13e2992016e8278270c70c7022d04f18e18f18f04e18f18f04f04e18f04f04f04edb6db6db6dcb5dcdd5f2189e2d2870392
def N54 := M3 W V2 8 0x48e48e48e48e88e88e5c2472472472472472476db6db6db6e5edd5f2189e270c93b8086671c70671c70670670671c70672c70670670670670671c706714f0670670670670670670671c718759019c61d940c71870c728703dc0ce50e0ce38e18e38e38ebc0670c71c71c7018e18e18e18e0ce28e18e30edb6db6db6dcbe5add5f2189e2d287030fa38a38a3a238a38a38a3ad051c51c0a3a238a39838a39078a38a38a3ab051c51c0a3b6db6db6db72f96b750c4f1e0b49dc061b0730784784784784720f8478478478478473071b211e11e11f03e11e11f03f03c0ef423e07c2398398381d6307307847847307847307708f08e8ae0a06da11f03e11f03e11f03e11f03e11f03db6db6db6db96b757c86278b43050e05bb8730e23e23c4788ec1c5b11e23e1623c47c1f11cc3987039c61cc398788e61f07c4788e95c281ae88f11e23e0f88f83e23b6db6db6dcb5ba861e0b4304ec03e183907983983a83a8381ce307660e0c1cc1c0d3183a83a83907a83b6db6db63100e3372d6eaf90c4f138609dc057f0e23d8398741ec1cc3987033cc1d83b6db6d8c806f9b96b750c3c1386099803d30720f307307507507037c60e60e60e0658c1d41d41c83d41d9838660ecc1c4b5babe4313c30111770142
def U12 := M3 W V2 8 0x53c4e5394e5394edd431743211155007389e13c27045c89d13a2744f09d13a2784e89e13b757c9127864222cc01bf4f1394e5394e53b75223c0c84455401cf0720f307307043c60e60e60ea0ea0e7430720f307307507507042c60ecc1c330712d6eaf90c66278445dc05530784f09e13c2784eb909e13c2784edd5f218c64f088b3005bd1c2794728f9851c27b0728e83d94712d6ea18cc3c088b3005e60e307183941c60ea071838c1c6c1838c1c60e307283941c1030c1c60e307183ac830718381fe63070307183b183071838c1ca0e307283b6db6db6db6dcbe5add5f2189e2d0c944011e61c61c61d21c61cc1c61c83c61c61c61d6830e30e6c187187187030e90e30edb6db6db6dcbe5add430f05a19277016b
def q34 := M3 W V2 8 0x9d907d1107b076c1c04b30760ec1db070c1d83cddba861e064222cc01b7bad9430f032111560041c388f60e83d98730ec1cc3b30e1b30e25b04430f0321116600c097907b0760f446c1c04330760ec1db070d83b6c1c4b5baa81e064222cc01cfbad7540f032111560041a384f651ca3b0760e51d07b28e0a3cb5ba86208f0222cc016f11e11e11c123223a23a23a23c23a23a23c23a23c23a23a23c23a23a238236447688e1babe4313c3211060bb80af51e2394728e51ca394728e51ca3822e88f11c11f328e1ba861e064220c16600f3
def z37 := M3 W V2 8 0x60e41e60ea0e60ecc1db0d41cc1cc1e68cc1c3307660e25add5f2188619088bb808055ca0ea0ea0ea0e81ea0ea0ea0ea0eb491141d03d03ea8d41c346a0e141d41d41d41e68d41c283a83b5076a0e25add5f2187819088bb80d870680431bad75f2187819088b3803450e11e50e50e50e50e50ec0ec0e50e81e50ec143943943943b03943b03b2870ca1d943b650e0a1e5add4313c7819088bb80c261cc3829611e0a184798711ec1c13f30730e09b983a0f04ccc1cc3b30e06f8c380ae30e61d83803630e0959839876091818730e23c47b076c1cc3b042c0c3cb5ba861e064222ec046d8711e61c147025e30e61d811e61cc398730edd6ba187819088b30069405ba861e064222ac00851e83c47a0f623c4788f11ec47811e23e7cdd430f0321116600c1
def R35 := M3 W V2 8 0x17b20f60ec1e88c1d83b0760e035983b0760ec1d83b6db6d9880999b96b75503c13864998047f6d825e6dd6baa078270c92b002fd1c2794728e51d83b0728e83ca3b6db6db62a025696b750c411e09c998039703903cc0e607503a81c16f181cc0e607503a81c81e40f303981c74303981d8303981cc0e607503981d40e6073038e860730381c666076db6db66076cc0ed981dcb5babe4313c4e19088c4012be0e21ec0e60e81e60e60e21e21ec0ec0ecc1cc1d81cc1cc1cc1cc1c0df33076db6db3076e5add430f04e19088bb80b660e60e0b3941d41cc1d41c83c163107983907a83a839838e860e60e60e0af8c1d41c15b02a6053c60e2aa839838e8c18381c6307018c60e3a18380665072d0c1c55507007c60ec127030730750750720f20f307660e3a183b044c0c1c7496b757c86278642230e066d8390798398382ae91014b183983983983b060e60e1a183907983983983983983b75aebe4313c3211177014d83c83c83d03d03c143107907b041e41e41e41e81e41e41ec83c107907907907cf9babe4313c32111770148
def x77 := M3 W V2 8 0xa1c23ca1ca1ca1ca1ca1d81d81ca1d03d9438287607287287050e50e50e50ec0e50ec0e50e50eac2876db6db6c5202a66e5add4313c78270c93b80e8e1cc3832e11e0c784798711ec1c18b30730e0c1983a0f05fcc1cc398711e23d83875839874e187039c61c07f18730ec1c02318705dcc1cc3ad0c381ce6db6db05bc0a79b96b750c3c138649d809870e23cc3832605ec61cc398730e61c08f30e61db6db6c64052cdb75ae861e09c324cc0223b6c147380b750c3c13864958017e3d0788f41e23c4788f11e23c4788f6db6db094143373e6ea1878270c9330077e1c83e8883d83b0760ec1c07330760ec1d83b6db6d98809f9b9bb750c3c1386499804276d82766dd6ca1878270c92b002fe1c47b0741ec1cc398730ec1cc398730edb6db632026e6e5b04430f04e1926600fb
def g39 := M3 W V2 8 0x303903cc0e607503a81c1bb181cc0ec181cc0e607303a81cc0e40f303b06076cc0e607303981d40e607503b30386db6db303b66070cc0ed981dcb5babe4313c5a19088c4010fe0e21ec0e60e81e60ec183983983983887983b03b307307607307660e1b6db660e1983b72d6ea18782d0c8445dc05a70730706cca0ea0e60ea0e41e0d7883cc1c83d41d41cc1c6c30730730706ac60ea0e0d3819f033630713541cc1cc1d41d41c83c83cc1d8d80c1cc1c7403fc0c1c0eb18381163071d0c1c03728396860e2aa83804e3071d1645e18381d66db6db6c17302d66e5add5f2189e270c94381b9e0e41e60e60e0d1a44065c60e60e60e60e60e60e60e60e0c1cc1c3430720f3073076db6db6c6202ce6dbad75f2189e270c93b80ca41e41e41e81e81e0c7883c83c83c83c83c107907907907a07907907907907b6db6db6214163373e6eaf90c4f138649dc05f70720f307507307660e0c1cc1cc1cc1c183a83983983cd0c1cc1db6db6db1880af9b96b757c862189c324ee02b3a3283a83a83a83a07a83a83a83a83ab24450740f40fa6283a83a83a8385075070d141d41c283a83a83a83cd141d41db6db6db2880ad9b96b757c861e09c324ee0401c16010c6db60ab9b75aebe430f04e192670089
def V26 := M3 W V2 8 0x103c1db20f88f11e23b0788fc1e23f1223b0760e0bf983d0760f11d83f0788fc1d83c47c1f11c09744788f11f07c47e0f11f83b6db6db6dcb5baa81e0b4324ec03f97b03ae6db6dcb5bad7540f05a192670079db6dcb5d4dd540f05a4ac00a709ca384f84f09e1394784f83e13d4784f09e13c4f60f09e13d4784f09f07c2728e51c17742728e51e1394784f51ca3c27e0edb6db6db72d6ea18823c1693b00fb60e307183941c60ea071838c1c6c1838c1c60e50728383961838c1c60e18c1c0c1c60e3071838c1ca0e307283b6db6db6db6dcce5add5f2189e2d0c94400f461c61c61d21c61cc1c61d81c61c61c0c38c38c3a438c3b6db6db6db73396b750c3c168649dc04a703903cc0e607503a81c1c3181cc0e6070607303981d40e607207981cc0e0c0e607503a81c81e40f303981c6c303981cc0e72181cc0e607303a81cc0ea07303981c74303981d856db6db6db18406fcdcb5babe4313c5a270c9440167e0e21ec0e60e81e60e60e0c1cc1cc1c43cc1d81cc1cc1c43c43d81d81cc1cc1cc1d81cc1cc1cc1cc1d8adb6db6d8c406ecdcb5ba861e0b44e1927701d7
def m48 := M3 W V2 8 0x91e0fd81ef48f91f23c1eb707b0e0f1b83e0f077dc1c1cb0386066d61ec3c8f91f61de9c1c10360f03bd61c0b758791f23c02b587074dc1db6db6db6e5add430f05a192860224c38c3818708f18718707dc30e0ed861c61c1970c38c38c38c38c38c38c383e618708f1876db6db6db6e5add6ba18782d0c93b80caca03261a36db6e5b016ea18782d0c9338040638c718f11c638c718e0eb8638c7031db6db6db6e5aea6ea18782d26600e38f08f08f08f041e41e11e41e11e11e11e9508f08f063c11e11e11e11e11e9508f08f08f08f6db6db6db6e7d2d6ea18782d0c93b80cee4079c41e41e60e60e24420f3073073073074a98398383163073073073073074a983983c540a3183983983b6db6db6db73796b750c3c168649dc07370e1a36db6e5add6ca18782d0c9338039e1cc388f88f11e23b0788f11f07c4730e61c18318730e61e23987b0f11cc3c47c1f11ec3c4788f11e47c47b0f11db6db6db6e5b04430f05a1927601d3
def i63 := M3 W V2 8 0x60e307085060e3071078c1c60e3071838c1d64183840e8880fd860e30718383661838c1d8c1c0c1c60e3071838c1c60e10d860e3071d060e0d060e20f6db6db6db6db96b75aebe4313c5a192880267c70c70c70c70c70c70c71879070c71871871878522407cc18e18e031c31db6db6db6db96ba9babe4313c5a4ee02c707883c81e40f107883c083c41e36083c41e20f207903c1ef083c41e20f107a8a20f107835e107b1078107883c74107883d45107883c41e20f107903c41e20f6db6db6db6db9f4b5babe4313c5a19288027da70a71a70a70a70a70a72a72a7760538538538538538d38938538938938938939138538d38538d38538538d38538538538538538938538c396830e30e30e50e24e50ea1edb6db6db6dce65add5f2185a192870294c1cc1e11e11e11e11c83e11e11e11e11e11cc1e83e11e11e11f41e11e83e11cc1cc1c1ab183983c23c23983c23983bb07108e60f08f81f08f60f60e211e11ec1e11e11e11e83e11ec1ec1f6908edb6db6db6dcb5babe4310c5a1928702e080f081d08f81f08fa0f08fa0f08fa0e81f08f08f08f08f81f08fa0ea0e56423c23e8908fa0f08f81f81fcc847507507069ca0f20f08fa0f08fa0ea0f08ea0fa0fa0e211d41e11f03e11d34847847d07d07108fa0f08f08f81f08fa0fa0fb48476db6db6db6e5add5f218782d0c94381bac51140b02c068c03410636db6dcb5bad75f218782d0c93c005e50e50e11f08f08f08e50f50f08f81f08f50f08f50f08f50f08f11ec0f08f08f50f08f08f81f08e50e50e0cf8a1ca1ca1e11ca1dd438287a8784728703dd08f81f08f50f08f50f08f11f08f11f08f50f08fc0edb6db6db6dcb5ba86278f05a192870307
def e25 := M3 W V2 8 0xce19ce386719e19c338670ced1c338670ce19c3386730e51cc386760e51d83847618e31c338c718e51c639876db6db6c7408bd2d6ea18d04f1393b00ecd1c2794728ec1d8394741e51db6db6db15022b4b5ba86278f04e4cc01b523827923923923923923827923923b03b03923a07b2470db6db6db62502274b5ba863b13c78272770141a38a39a38a38a38a38a38a39279238a39238a3a238a39a38a39a38a39a38a39a38a39a38a3aa3aa3845e14734724724f147307147307147507089c48ea0e28ecd1c0a38a38a38a39238a38a3b347060e28ee5add5f218ec4f088c3816ce70ce71c338cf0ce19c33867619c338670ce19c3398728e61c33b0728ec1c22b0c7671c0c718e19c6394718e61c63cb5ba863413c222ec036d4709e51ca3b0760e51d07b28e0a3cb5ba86278f0222cc016923827923923923923923827923923b03b03923a07b2470c91c123b96b750c76278f0222ee024941e10fb03f41ec1f41c217507d07d07e07e83d838426c0fb07b07083d60fa0e105820303feb0753683c1cf038e06dd60f60f60fa0f41f41f60ed6c008380fb60781e6b07030d60eba5838076d076d283d55a0f00bcdb6db6db6dcb5babe4313c5a19297031d
def h71 := M3 W V2 8 0x51c51cd1c51c51c51c51c51c93c91c51c91c51d11c51cd1c51cd1c51d51c51d51c51c93c91c93c51d9838a39838a3a83848e24750714734730761451cd1c51cd1c51c51c51c51c51c91c51cd1c51cd1cd1c25b0a3983b6db6db6db6e5add5f218e84f169438194670ce71c338670ce19c3394f0ce19c338670ce19cc38c730e31d4384760cea1c638c718e31c3394718e61db6db6db1d02574b5babe4313c4e4ec039d9c339c70ce19c338670ce53c338670ce19c3386730e31cc38c750e115833a8718ece3818e31c638c70ce31cc38c796b757c86278445d806ce339c719e33e33c6768ed1e33c678cf19ce3e0fa8f61e33c8fa8fc1c24f1c738e11f8e39c738f31ce3b4738f61f68db6db6db72d6ea18d04f1694300ebc2728e13e13c2784f09e13e0f84f51e13c2784f13d83c2784f51e13c27c1f09ca394708ed09ca394784f09e13d4728f09db6db6db6e5add4313c782d27601eb82724704f827827827827a47247091d04f48f04f48f04f48f04f09f04e48f81f04f48f04f04f04f09ec0f04f04f48f04f04f81f04e48e48e11ba09c91c91e09c91dd2382478276db6db6db6e5add431d89e3c169438154c8e09e48e48e09e09ec91c91d81c91c91c91d8ac0e48e81ec0ec0e48e48e48e48e48e11d992386db6db6db6e5add431d09e3c1693b80d451c51cd1c51c51c51c51c51c93c91c51c91c51d11c51cd1c51cd1c51cd1c51cd1c51cd1c51d51d51c23f0a39a39239278a39838a39838a3a83846e2475071471471471471472471473076db6db6db63502334b5babe431d89e2728702db
def F36 := M3 W V2 8 0x11e23c47a0f11e23d07b11e04788f9f3749e3c0e04459802cf38e38338e38338338339638339638338338338338338a78338a78338338a78338338338338338e38c3b0a0ce30e18e30e18e50e13b819ca1c19c71c31c71c71d5a0ce18e38e38e139831c31c31c31c19c51c31c61db6db6db6db984b5babe4313c5a50e063b4714704f04f04f1471471474a8a38a39839839838a39078a38a38a3a3451c51c26f0a3b6db6db6db73096b750c4f1e0b49dc063f386738e19c338670ce19ca78670ce19c338670ce61c6398718ea1c26f06750e31c638c718e19ca38c730edb6db6d8e8135a60dd5f2189e2727601cea384f28e51d83b0728e83ca3b6db6db62a04ce983750c4f1e09c998036b386738e19c338670ce19ca78670ce19c338670ce61c6398718ea1c26706750e31d9c7031c638c718e19c6398718f306eaf90c4f088bb00d9d1c2794728ec1d8394741eca3828f306ea189e3c088b3005a68e68ea8ea8f28f28e49e49e68f48ea8f88e68f68e68e12f8d1ed1cd1ed1cd1ed1d51f51f51c2531a3da3d23d279a3e07ca3d83ca3e838496a47a0f347347090c68e68e68ea8e68f48f60ef640db6db6db6dcb5babe431d89e2d29702db
def M59 := M3 W V2 8 0x47847847847907847847847847847851e08f08f08f011e41edb6db6db6dcfa5add278f05a1c2770137a1ca1ca3ca1d21c23c23ca1ca3ca3c297143943943947943a43943907847907847a07852628720f28728728748728728f28f050e50e41e50e51e51e1398a1ca3ca1ca3ca1ca3ca1d23d21d23ca1ca3c83c027143947947ab4a1ca3db6db6db14a1459b96b757c862789c3850e06c74e29cc78a714e29c538a721e23c8788f41e1478538a714e29c5390f18e31c638c718e43c5398731edb6db632850e6e7cdd5f13c4e1c27601b98f08f08f0a3c11e11e11e11e81e11e81e11e11e023c23c23c26f047847847847847847804640f40f08f08f46847b6db6db6094283372d6ea189e3c138709dc07da3c4788f41e23c4788f41e23db6db6c2509fcdcf9ba4f1e09c384cc01b343943947943a43847847943947947850e28728728728f28748728720f08f20f08f40f0a0c50e41e50e51e51e1358a1ca3ca1ca3ca1ca3ca1d23d21d23ca1ca3c83c01f143b28f050e50e90e50e50eca1ca3c83ca1ca1d947828728f96b757c86278702230e06514e29cc78a714e29c538a721e23c8788f41e13f8538a714e29c5390f18ecc7818e31c638c721e31c5398f18f3e6eaf89e1c088bb00cf4784784784fe08f08f08f08f40f08f40f08f08f099c11e11e11e11e11e11e00d903d03d8478611e11ec23c047cb5ba86278f0381117701af
def M70 := M3 W V2 8 0xc388f60e61d0798730e61d8398730edb6db6d8c8157a5add430f06a2726600f0ce0ce58e0ce0ce0ce0ce0ce58ec033963833963833963833963833a63833927833833833833833833943863943863a43856e0672c72870acc0ce90e18ecb1c063863863863863b2c700ce18eca1c31e5add5f2610c4f088c38162d1c51d814714714704f1471471471471470abca0ea0e28e28ea0e81ec51c31470c51e5add4c2189e3c088bb80ae60e41e60e60ea0ea0e1578c1cc1d8307307307307507307507660e0c1cc1cc1e5add5f2189e35088bb80a461c47b0730e83d98730ec1cc3b30e0c3cb5ba861e0d4222cc018550e51f90e91f11f11e51e153aa1ea1ea1ea3f21f21ca3f03e23e83e23f03c2a3543d07d439478536a87a87a87c87a87a8fa8f150f41e51e13daa1ea3ea1ea3ea1ea3f21f23f21f23ea1ea3e83c02f36db6db6db72d6eaf90c4f16870a5c0bae9c29c63c29c29c29c29c29c29c29c29c29c43c29c43c23c43c23c83c29f0538c78538c78538538c78c7852e0a70a70a70a70a710f0a718718f18f030e30e30e50e30e21edb6db6db6dcfa5add5f13c5a1c287029684708f08f0a7d08f08f08f11f08f08f81f08f11f08f08f08f11e81f08f08f11f08f08f81f08f10e11e149a11e21e21e23e23c423c23c47c43c2384784ee84788f84788f84788f84788f84788f88f00ad08f81f08f81edb6db6db6dcb5ba86278f05a1c2870324
def j43 := M3 W V2 8 0xa38a38a385b61470b5c28f09e28f09e09f08e28f08e28e28f81e28f09e28e28f09e28f09f09e167851e11e13d41d41c51e13d41c51e13d41f03f01f03e11c51c51c2c70a38a3c23c27c27814714784f1475076db6db6db6e5add4c2189e3c169438184d1c51c51c51c51d6828e28e88e28e60e28ec0e28e28e111c51db6db6db6db9fcb5ba86278f05a4ee027d4714714704f04f04f14714714714714762a83a838a3a83a83a078a38a38a38a38a3847604f1476db6db6db6e5add4b2189e3c1693b80d5413983c13c13c13c13907c13c13c13c13c13983d07c13c13c13d83c13c13e83e83859e827a0f8273071d209f03e09ec1e09ec1e09ec1e09f41e09e83e09e83cc1cc1c2c3413983c13c13983c13983d83c13983d83c13d83b6db6db6db72d6eaf90c4f1a8b4a1c0cc61398711f09e13c2760f09e13d8784f09f07c2730f09f07c27b0f09e13c2791f09ec3c2730e61c2bf42730e61e1398784e61e13d876db6db6db96b750c3c1a8b49d80833383396383383383383383396396380672c70672c70672c70672c70674c706724f0670670670670670672870c72870c74870b1c0ce58e50e161819d21c31c31c31c31c19c91c93c31ca1db6db6db6c5a057696b757c984313c4e50e05b347147147028e28e28e09e28e28e28e28e28e15f941d41c51c51d41d03c13c51db6db6db6c2a056e96b753086278f04e4ee031183907983983a83a83857e307307307060e60e60e60ea0e60ea0e60e60e60edb6db6db63102b34b5babe4313c6a27277017d
def P11 := M3 W V2 8 0x19c19c19c2fb0338338338339d1b00ce0ce0ce18e30e18e50ec31c063863cb5e4dd5f2189e111770139cec33a8718eef6eaf90c4f088b30036c138a38a3c13c13c13827c13c13c13c13c13c13ca3c13e07c13ca3c13ca3c13ca3c13ca3ca3bd209e51e09e13e09e09e09e09ec1e09e09f41f41c413c138a38a385e6827147147827147827827947827947827827b076db6db6db6e5add5f218e04f16943819251c13c51c51c51c51c51c51c51ce828ea0e60ea0ea0e051c51db6db6db6c2a05de96b757c863813c4e4ee02a54704f1471471471471471471473a0a3a83b6a0e18a3814714796b757c863813c222ee022963963a63a63c27c2796385ce2c70b8c58f49e58f49e58f49e98f89e49f48e58f48e98f88e58f81f09f41f09f81e16f8b1e93e83c2d3523d0796396385962c72c72c74c7a47a4fa4f058f41edb6db6db6dcb5babe4c2189e2d29702d1ce38e0ce38e0ce0ce0ce38e0ce58e0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce0ce38e30eb20338c38638c386394385b60672870670c71c71c7018e18e18e18e0ce28ea8e18e30edb6db6db6dcfe5add5f2189e2d287029cce0ce58e0ce0ce0ce0ce0ce58e0ce58e0ce98e0ce98e0ce49e0ce0ce0ce0ce0ce0ce49e0ce49e0ce50e18e50e18e90e16b819cb1ca1d850674870672c70c72c70c70c70c70c70672c70c72c72c7096c0ce48e49e18e50edb6db6db6dcb5babe4b2189e2d287032c
def T89 := M3 W V2 8 0x63640f60719181d81d81dc942303a07a07d9181d86076076076076076076181d81d81ce8c0ed81c303b6076c0e181e5add4313c781e088bb80e058340038dd6ba189e3c0f04459c01a738e38338e3833833833963833963833833963833833833963833b238338338338338338338338e38c3b0a0ce30e18e30e18e50e189819ca1c19c71c31c71c71d5a0ce18e38e38e031c31c31c31c19c51c31c61db6db6db6db98cb5babe4313c5a50e0623471473076071471471474a8a38a39839839838a3b038a38a38a3a3451c51c0a3b6db6db6db73196b750c4f1e0b49dc05df3c3383386160670670670670678670678678677a033833c33b00ce0ce0cf0ce0cf0ce0ce0ce0ce0ce0cf04f04f18f04f30f04f18f04f04f04f50e0cf04e0ce18e183a09e31c31e31e09c31e31e09e09c19e09e09e09db6db6db6db96bc9babe4313c5a50e064b9c19c19c19c19c19c19c19c19c61c31ca1c31c31c303063863b6db6db6db72d77b757c86278b49dc04ff383383386060670670670673a033b00ce0ce0ce18e30e18e50e18e18edb6db6db60d02ff4b5e4dd5f2189e27277016ece19c33a8718edb6db6d86817d9dedd5f2189e2726600ac
def e18 := M3 W V2 8 0x30e30e19d861d61c61c61c61c3370c3a47a438c38478c3ac3a438c3a838c3a838c3a8386664875071871871876b0e061c61d21c61d41c61d61d61c0c3ac38c3860e1875871875871875871870bcc30eb0e30eb0eb0ead1875876db6db6cb206566e5add5f2189e270f14381a9e1c61c61c23c61c32f0c38c38c38c38c38c38c381871871871871871871876db6db6c32064e6dbad75f2189e270f13b80be61c61c61c61d41d8c381871871876061c61ce830e30e30e30edb6db6d8640c8cdcb5bab34313c4e1e277014fcbc81ec0e32303b03b03b928460740f40fb2303b03b0386076070c0ec0ec0ec0ec0ec0ec0e181d81d81ce8c0ec0ec0e8d6076db6db6cc2063e6e5add4313c78270f13b810ce82c0038db6c31b36eb5d0c4f1e09c3c4ce0115871870c9c30eb0e30e30e30e191861d23d21c61c23c61d61d21c61d41c61d41c61d41c31f243a838c3ac3b030eb0e30e17f861d61c61d61c61d61c61c2ef0c3ac38c3b587030e30e30ec61d61d21c61d41c61c61dac3818758796b757c86278782230e06318718718708f1870c6c30e30e30ec0c38c38c38c38c38c38c38c38c38c3b75aebe4313c3c111770135c38c38c38c3a83b1876c0c38c39d061c61d8c38630ec61c4b5bab34313c3c111770108
def P90 := M3 W V2 8 0xce19ce38670ce19c3386729e19c338670ce19c33b30e31cc38c750e095833a8718ece3818e31c638c70ce31cc38c796b757c86208445d806da8e28e28e28e28e09e28e09e28e28e28e28e28e095941d41c51d03d8a38628e051e5add652189e3c088bb80a9c4786a6587c8f5879879870d2c91f90f11f11eb0f91f90eb0f81f30fa0f30fa0e1a3b21f03d61d61c33f2c3cc3ac3bd870b0f90eb0fa0eb0e18b961f61e61c30f2c3ec3ac3e47ac3ec3cc385ee587d876db6db6db6e5add5f2189e2d0f14b817a61c30e030e1870c3861d640c3861c11e1870c3a140c386860c3861c33b061c30ec30e030e1870c3861c30e1870d3c1870c38e81870c3861c30edb6db6db6db72d6eb5d7c86278b43c510049d9c19c19c19c19c19c19c19c19c31c31ca1c31c31c063863b6db6db6db72d783757c86278b49dc04cf0e30e30f11f08e30f08f08f08f08f11f08f08f08f08f08f08f08fa0f08f08e30e30e19b861c61c61dcc388471878478478471878479878479876211e11e61e61de908f08f08f30f08f08f30edb6db6db6dcb5bab34313c5a1e28702d680f0d0c81f08f08f08f08f08f81f08eb2423c23c23e07b039c908f08fc2423f03c23e07e07f9211d81d81c333303d03b03c23c23c23f03b03f03f0388476070c4d08fc0f08fc0f08fc0f08f81f08fc0f08fc0fc0e211f81e11f81f81de908fc0edb6db6db6dcb5ba86278f05a1e28703788a0c816065e02a21801c6db6db96b75ae86278f05a1e27800bc
def R37 := M3 W V2 8 0x104e28f04f28e28e1bda09e51e09e51c13e09e09e09e09e51e09e13c51e09f03e09e51e09e09e51e09e51e51c1d3413c13c27a83c13c13ca3c13c13e07c138a38a386d6827147147827147827947147827d076db6db6db6e5add652189e3c16943818351c51c51c13c13c13c51c51c51c51c51d8aa0ea0e28ea0ea0e81e28e28e28e28e28e11d851db6db6db6db96b759086278f05a4ee033d8e18e38e18e38e18e38e18e38e18e38e18e18e18e18e18e29e28e18e28e18e38e28e29e18e88e18e30e18e30e18e38e30f1a06e60dbc18e90e1b5851d21c31c31c31c31d8638a38638c3b6db6db6d8740d9d2d6eb297c862789ca1c0b6f0720f30730730730730750750705dc60ea0e60e60e0c1cc1cc1cc1d41d41c23b183a83983983983983b6db6db6d8c40d8d2d6eaf90c4f2089c9dc0753386738e19c338670ce19ca78670ce19c338670ce71cc38c730e31d4382ee0cea1c638c718e31c3394718e61db6db6db1d035f4b5babe431044e4ec03b34714714714714704f14704f14714714714714705dca0ea0e28e81e28edb6db6db615035b4b5baca4313c7827277016dc70c71c70c71c70c71c70c71c70c71c70c70c70c70c70c714f1470c71470c71c714714f0c74470c71870c71870c71c71878d036306be0c74870d6c28e90e18ec71c063863863b1c7018e18ec51c31c61c31e5add652f90c4f088c3816ce0e41e60e60e60e60e60ea0ea0e0958c1d41cc1d830730730730750750708ac60ea0ecc1c183983983983cb5babe4313c8211177019f
def N89 := M3 W V2 8 0x51c51c13c51c51c51c51c51c51c51c51e6828e09ee2491039b3147028e28e28f2d6eaf90c73278445dc05268e51c2794728e51c27872e28e1c99947051ca3cb5ba86398f0222cc01bb376ea18e63c088ab00214b5baa8398f0222ac0085c71c71c79c71c70e2c38f38e38f38e98e98f18f18e29f88e38f28e38f38f28f29e98f88e38f81f18f30e38f38f30f9a070e0e0d18f90e1bfa51e43c71c71c3770e38e3a63bcc7038f28e38f30edb6db6db6dcb5baca5f2189e2d29702ddc70c71c70c71c70c71c70c7618e18e18e18e98e18e98e18e29e28e18e28e18e29e28e29e18e88e18e30e18e30e18e38e30ec2863a4386f61474870c71c70c71c70c70c70c71c70c71c71c7096c18e18ec31c51c31c61db6db6db6db96b7590be4313c5a50e064f04e60f04f04f04f04e41f04f04f04f04f04e60f60f04f81f04f60f04f60f04f60f04fa0fa0e0e9a09ec1e09e83cc1c74827c0f827b07827b07827b07827d07d07093d04f41f04f41e60e60e1b9a09cc1e09e09f41cc1e09cc1ec1e09ec1cc1ec1e09ec1db6db6db6db96b757c86279045a50e072919ce3c6758f19e3394f8cf19e33c678ce71f07cc7b0f31f4383a68cf43ce39c70dbc71ce39c758fb1ce3d4738f61db6db6db6e5add5f218822d28601d9
def E23 := M3 W V2 8 0x84f13ca384f84f09e27c2784e51c3bb427a8f09e13c2789e1dba13c27a8f09e13876684e51ca3875684e51ca3c2784e51ea394784edb6db6db72d6ea18e63c1693b0106d1ca394728eab81c3851f03e0728e51db6db6db6e5add431c4782d26600e38c620700b03a736db6e6f2d6ea18e63c16933804ac2784f03e13c2784f09c3a350784edb6db6db72d6eaa0e63c16933006c51c51c13c51c51c51c51c51c51c51c51e6828e09e60f124881d5851c51c51db6db6db6c2a073e96b757c863993c4e4ee02fd4728e13ca394728e13c3a71470e8c51ca3b6db6db62a073696b750c731e09c998040f6db0e5d376ea18e63c1392b002fedb61c9a5add541cc7827256005f
def v89 := M3 W V2 8 0x726025add5413c7822088b3802e671c70671c70670671c70671c70672c70670672c70670670671c70675470670670670670670670671c718751419c61d850c71870c72870f5c0ce50e0ce38e18e38e38ead0670c71c71c7018e18e18e18e0ce28e18e30edb6db6db6dcca5add5f2189e2d2870327a38a38a38a3a238a38a38a3a5451c51e3828e88e28e60e60e28e41e28e28e28e8d147147028edb6db6db6dcca5add4313c782d27701a4ce0ce0cf0ce0ced2033c33833c33833833833833c33833833833833833c33833c33833833833c13c13c13c13c63c13cc3c13c13e43833c13833863879e8270c78278c70c78c78270c78c70678270c78276db6db6db6e5add63af90c4f16943817ce70670670670670670670670670c71874870c70c76db6db6db0681e5a5add63af90c4f1393b80966706706706706760ce0ce0ce18e30e90ec31c063863cb5bac75f2189e1117700f782784f14714782782782704f82782784f8278278278279471470f0d04f28f04f28f04f28f04f28f28fb482794782784f827307827827b07827827c93440efd04f04e28e28e1d7a09c51c51e09c51e09e09e51c51e51e09cc1ec1db6db6db6db96b757c863993c5a50e068f471471471474a8a38a38a3e03e03b307c07c070eec60e60e28e28e28edb6db6db6dcb5babe431c49e2d2770159
def i50 := M3 W V2 8 0xd0641900150540d01c0d0a46db6c3eb396b757c86278f04e2227800d4a1ca1c23ca1ca1ca1c23c3f714387e6287287050e50e50e0a1ca1ca1ca1ca1c3ab143943943943943a34a1db6db6db1481f39b96b750c4f1e09c444ee03c7d39b6d87c67376ea189e3c1388899c01dfa3191b6d87be72d6eaa09e3c1388899c02030e70e30e70e30e30e30e30e30e51e50e30e70e50e30e11e30e60e30e60e30e1f583e71439078c39c3b030e70e30e1e5861ce1c61ce1c61ce1c61c39f0c39c38c3b387030ec61ce1c61c61ca1c61cc1c61c61d9c3818738796b757c86278882230e061360c8320150540d01c0d0096b757c86278f0441117800a9a1ca1c23ca1ca1ca1c23c3e314387be28760a1ca1ca1ca1ca1c39b143943943b2870ca1ca1d943828796b750c4f1e088222ee0327cb84ddba86278f044111670059
def j56 := M3 W V2 8 0x61c30ec061c30e18759030e1870c3823c30f107883861c30e1870c380c3861c30e1874d030e1870c3861c30e9a061c30e3a061c30e1870c3b6db6db6db6dcb5babe5da189e2d111440122607303981d8303c03e01e2078c0e607303a4a607807c03c81e40f303981cc0e0c0e607303981f05303981cc0e607303981cc0e607303a2a6073038e8db6db6db6db72d6eaf90c4f250b44451004c500f807c81e40f207807c03e40f00f903c81e40e201e19240f207903ac9207807c03f2490387fe903c81c481e40f207903c81ca2481e40f20755240f20755201f207903c81d34903c81e40e9a481e40e3a36db6db6db6dcb5babe4313c782d11144018550f11e50e11f10e50f11f10e50e50e2078a1ea1ca1ca1e21e23c40b503943d43d03c07880e8872872870fec50f50f50e0a1e21ca1ca1ea1ca1e81ca1c3d7143d43943c47943d43943d43d43877e287a87287a87287a876db6db6db6e5add4313c782d11143819450e50e50e50ea508f0d0a1e03e03ca1ca1ca1c1439439438f0a1ca1ca1ca1ca1d2a50e50e50edb6db6db6dcb5ba86250f05a2227701a38a20a1a01503f70150540edcdb6db73796b750c4f1e0b4444f0019701f01f01f40f01f40f40e1f9a81e81c503d0398940f01f40f40f40e1d9a81e81e81db6db6db6db96b75504f1e0b4444ee03098738718738718718718718718728f28718738728718708f1873071873071870ffc1fd8a1c83c61ce1ce1c0c38c38c38c39438c39838c39c39c381873871870f3c30e70e30e70e30e70e30e1d7861ce1c61ce1ce1d5a30e70edb6db6d8e40fbcdcb5babe4313c4e22287034d
def E64 := M3 W V2 8 0x19c339c70ce19c338670ce53c338670ce19c3386730e31cc38c750e21d833a8718ece3818e31c638c70ce31cc38c796b757c86230445d806ce8e13ca394760ec1ca3a0f651c14796b750c461c04459802d28e28e28e219851c13c51c13c13c42f0a38a38a38a38856147307307147307307109c28e41ec51c31470c51e5af66ea189e3c088bb80d3d1c2794728ec1d8394741eca38651de6dd4313c781116600b7a384f28e51d83b0728e83d947051e5add3e93c781116600b4a384f28e51d83b0728e83ca3b07651c14796b750c461e044598032a8e13ca394760ec1ca3a0f651c14796b750c4f1c04459802d387a8f38788f107d30f30e51f50e70f51f50f11f11e70e20da61ec1e61c4170826a87a0f387387100c70f70f70e0e1e61ce1ea1ce1ec1ce1c3db1c3dc3cc387a6387b87387a8f387b879870f1c70f70edb6db6db6dcb5babe4313c5a2229702f2
def V44 := M3 W V2 8 0x14709e51ca3b0760e51d079476db6db6c5410bd2d6e9f49e3c13933006d51c2794728ec1d8394741e51d839476db6db6c5410ad2d6ea188c3c13933007851c2794728ec1d8394741e51db6db6db1504274b5ba86278e04e4cc01b58e38e18e38e38e227831c31c71c31c31c31c71c31cb1cb1c44b0638638638a78a38638e38a38a78a7888e0c71470c72470c71870c71c71878d0443087e0c71870c728710dc28e50e18ec71c063b1c7018e18ec31c31c51c31c61c31e5af66eaf90c4f088c38195638c738e31c638c718e31ca794718e51c63a4718e61c6398718ea1c43314750e31d9c7031c63b18e31ca38c730e31de6dd5f2189e1117601b7ce19ce38670ce19c3386729e19c338670ce19c3398718e61c63a87109c19d438c7671c0c718e31c6386718e61c63cb5bab64313c222ec03678e31ce38c718e31c638c729e51c6394718e91c6398718e61c63a8710bc51d438c7671c0c718e31c6394718e61c63cb5babe3e93c222ec036983907983983983983983a83a838856307507307307307307307507507109c60ea0ecc1c183983983983cb5babe4313c8c111770199
def H16 := M3 W V2 8 0x638c738e31c638c718e31ca794718e51c63a4718e61c6398718ea1c46314750e31c639c718e31c6394718e61db6db6db1d044f3cdbabe4313c4e4ec03b59c339c70ce19c338670ce53c338670ce19c3386730e31cc38c750e22b833a8718e31c638c70ce51c639876db6db6c74112d2d6ead90c4f1393b00e7638c738e31c638c718e31ca794718e51c63a4718e61c6398718ea1c45f14750e31c638c718e31ca38c730edb6db6d8e8223a5add5f1f49e2727601cfc1c83cc1cc1cc1cc1cc1d41d41c45b183a83983983983983983a83a8388ae3075073073073073076db6db6db188221a5add5f2189e461393b80e2e70ce71c338670ce19c3394f0ce19c338670ce19cc38c730e31d4388d60cea1c638c718e31c3394718e61db6db6db1d043f4b5babe431184e4ec039d4709e51ca3b0760e51d079476db6db6c5410ed2d6ea188c3813933006d51c51c51c4630a38278a382782788be147147147147116c28e60e60e28e60e60e22b851c83c51c51db6db6db6c2a086e96bd9ba86278f04e4ee03954709e51ca3b0760e51d0794728edb6db6d8a82199e6dd4313c782726600e5
def Q65 := M3 W V2 8 0x109ca384f84f09e13c2784f83e13d4784f09e13c4f60f09e13d4784f09f07c2728e51c46b42728e51e13c2784f51ca3c276db6db6db96b750c461c0b49d807ae09e51c51c4974a8249a09c51c13e09e09e51e09e13e13c48f413c13c138a3d07c13ca3c13ca3ca3891682794782782782784f307307827947827b07b07121d04f28f04f04f41f04e28e28e233851e51e51c0a3c13c138a3ca38a3983b6db6db6db72d7b3750c4f1e0b4a1c0d628e28e28e28e09e09e09e09e28e28e28ec5147147147628a39839839839839838a39078a38a38a388c614714714708ec28e28edb6db6db6dcb5e6dd4313c782d277020a84e51c27c2784f09e13947c1f09ea3c2784f09e27b0760f09ea3c2784f83e1394728e231a13947a8e51e13c2728f51ca3b076db6db6db79b750c4f1e0b49d807da1394709f09e13c2784f09f07c27a8f09e13c2789ec1e13c27a8f09e13e0f84e51ca388be84e51ca3c2784f09ea394784edb6db6db72d6e9f49e3c1693b00f5c2728e13e13c2784f09e13e0f84f51e13c2784f13d83c2784f51e13c27c1f09e13d4784fc1ca3947116d09ca394784f09e13d4728f09db6db6db6e5add43118782d276021784e51c27c2784f09e13c27c1f09ea3c2784f09e27b0784f09ea3c2784f83e1394728e22ba1394728f09e13c27a8e51e13b6db6db6dcb5ba86278e05a4ec03d78e38e18e38e38e23f831c31c71c31c31c31c71c31cb1cb1c47b0638638638a78a38638e38a38a78a788ee0c71470c72470c71870c71c71878d047308de0c71870c7287119c28e50e18e18e38e18e18e18e28e18e30edb6db6db61d04534b5ecdd5f2189e272870335
def N15 := M3 W V2 8 0xa1c23ca1ca1d81d81ca1d03d9438650e1943943943943847b03b03b03cb5ba86278f022071770130e3ce38e3896e9d04b30e38e39639638e3ce3963d63d63895e8c78c714f9471c79c794794f94f12ac38f28e58f48e38f41e38f38f30f9a094e128d18f30f18f50e24da51e43c71c71c4830e3ce3ce381c72c71c79471c79876db6db6db6e5af66eaf90c4f1694b819ae38e38638e38638e38638e38639638639638639638639638638638638a78a38a78638a78a38a78638a38639238638e38c3b0a18e38e30ec28638c3863943892e1472870c71c70c71c71c711fc18e38e18e38e38e12d831c31c71c31c31c31c51c31c61db6db6db6db96bcdbabe4313c5a50e071dc738eb1d63cc798e53ea39c7a8eb1f239c7c1f31ec3cc7d0e249aa3d0f38e71c47f1c738f71ce3ac738f51ce3d876db6db6db79b757c86278b4a18075e339c78ceb1e33c6729f19e33c678cf19ce3e0f98f61e63e87121d19e879c738e23d8e39c738eb1ce3d4738f61db6db6db6e5add5b2189e2d28601cee39c758eb1e63cc729f51ce3d4758f91ce3e0f98f61e63e87123d51e879c738e23b8e39c738eb1ce3d4738f61db6db6db6e5add5f1f49e2d28601cc82730782782782782720f827827827827827827b07827c0f827b07827b07827b07827d07d07122d04f60f04f41f04f60f04f81f04f60f04f60f04f60f04fa0fa0e243a09ec1e09e83cc1cc1c473413983c13c13983c13c13d83c13d83c13d83c13d83b6db6db6db72d6eaf90c4f230b4a1c0e2a339c78ceb1e33c6729f19e33c678cf19ce3e0f98f61e63e87127d19e879c738e2378e39c738eb1ce3d4738f61db6db6db6e5add5f2188c2d28601ce
def o40 := M3 W V2 8 0x2304db096c6dbaa81e04455801725add528f02228a007311d11d11e81e81d6888e88e88f40f40e269911db038447447a07447447132c88edd5f218cc4f088305dc053f1c638c781e31c638c718e263b03e07133cdd431987811060b30065e719c6783dba8633174222aa00bd13a2744f41e83ae22744e89e83d07131c89db070dd5f244cc4f088b300716719c6783dba91330f0222aa00bd8718738718718718718718728f287287287287487187307990c1cc1cc1d41c4bf143a83c8a30ece1c0c38c38c38c39438c3983b9900c39c38c39c38c39c38c39c38c3ac38c3ac39439478c3ac3cb5babe4313c220718702b5
def v81 := M3 W V2 8 0x18e2789ec398ec3a1ecc712d8b2187811155008d9ee41ec1d83e609e641f4441ec1db070c1e6edd43198781116600ccdd6ca18cc3c088ab0020c609de1378db750c3c088ab002e4ddba811e04451400e68e13ca3947cc28e13d83a0f651c4b60886330f0222cc016338c83d83b07cc137c83d83b07a2360e183cb5baa8330f0222cc0199bad75419878111560041
def O81 := M3 W V2 8 0x28e51c2784f28e51c51b30760ec1ca3a0f60eca3828ee5add4318c781116600f2c713c4f61cc761d0f663872d8d2187811155009091d23a4709e91d2384f48f03f03b48e1ba863318c781116600c0a729d47143d13c4f1394f585394f5394f13e614e6398e6398ea3c4ec394edd4318c781116501289f13a8f13c4f13c4f1a4318c7811155007cc718f6831c6384f09e13c5070c713cc31c4df318e063cb636dd430f0222cc01e78e6389e6389de31c4db331c18f2d6ea04781115500a19e13c2784f09e13c2784f13fc83c27a0f41ec27809e13e5add43144781116600f8
def C39 := M3 W V2 8 0x341a375aebe431987811167005a91c13c91c91c537123923923827923923923923923b03b03923a07b2470c91c4b5ba863313c7811177014891e13c2748f09e13c2784f09d23c2784f09d23c276ea18c64f1e044598039a8e51c52f04f149c13ca384f28e28f85170a2628e2858a394709e28198389f660e51c4eb30741e2739839476269814728e13c27b0760f2d6ea18cc3c088bb00f9d1c2794728e51ca384f28e29584e314728edd6ba18cc3c088b30066405ba86330f0222ac00853c2784f148c13c27a0f09e83d84f013e7cdd43198781116600c19e27d0f0798edd4319478111550068
def w79 := M3 W V2 8 0x50e11e50e50e2ad8a1ca1ca1c23ca1ca1ca1d81d81c10b32870ca1c4b5ba86331649e111770127a1e13c2784f09e13c2784eb909e13b750c632c93c222cc016f8e31ce38c7154c31c638c728e51ca394748e91cc398730e61cc3b0730ec1c22b0c7671c0c718e31c6394728e61cc3cb5ba862c93c222ec03718e91d07b18e063cf9ba862c93c222cc00f90790790790790790795483c83c83c54b107a07a07907907a07a078a0620f6083c83e6841ec83c107907907907cb5babe431449e1117701b1c718e13c2798750ea1c4ff318e25b165f2189e1116600acc1c83cc1cc1f18da83907983a83983b307060f2d6eaf90c66218445dc038a9f941d41d41d41d03d41d41d41d41f181a35070a0e81ea0ea0eb491141d03d03ea8d41c283a83a83cb5babe431987811177018e
def K67 := M3 W V2 8 0x109e13b0741f09e13b0715ed09ce909e13c274e42760f09d3909e13a705370a2684e9c84f09c57742760ec1e13c2741e83d83c272e30784e9c6eaf90c63278445d8081e13a0f84f09e13c27143d09e13c2784f1a5f218c64f088b3005fc2784f09d7213b0784f09e13c2784edd5f218c863088b3005c638638ade0c70c70c70c70c73a0278638278278ad60c770a448285986380c796c6dbabe4313c222ee02858e31c278c768c926a0c718f196eaf90c4f088b3004f638c709e31dc524828398c7031e5add5f2049e1116600abc70c70c7158c18e18e09e18e09eda438618e25add692f90c4f088bb806ec2784edc27109dbad15f2189e111660077
def l71 := M3 W V2 8 0x14709e51ca384f60e51d07b28e0a3cb5ba862b954222cc0169839838b2e50750730750720f164c41e60e41ea0ea0e60e2c585830afe30715cc60e3a1838ace5072d055f0aae3071d083c54f1838e860e60e60e2a38c1d41c5430a7614cc60e2aa83983b135c0c1cc1d41d41c83c83cc1d8e825add5f218cc4f088c3818b60e41e60e60e60e743073073073a183869224d0c1c83cc1cc1c53f4882978c1cc1cc1d98386eb5d7c863313c222ee02e5079079078b1e20f20f20f40f40f154c41e41e41e41e81e81e293883d907820f641e27cdd5f218cc4f088bb80ad41e83d07a0f81f03c52320f41e83d07a0f6eaf90c652784459803270730750750720f20f307307161c60ea0ea0e41ea0e60e60e5c307307507507147c60e60e60f34307660e0c1d983b660e25add5f218c64f088bb80e7e38c709e13cc3a8750e28d98c70e5b1a5f2189e1116600afc0ec0ec0f40f40e2ad981d03d81d81d03d81e81e81c517303b03b6070d81c3757c863318c9e111770140
def K30 := M3 W V2 8 0x18e31ce38c718e31c638c729e51c6394718e91c6398718e61c63a8716ec51d438c7671c0c718e31c6394718e61c63cb5c0be4313c222ec03694709e51ca3b0760e51d07b28e0a3cb5c086278f0222cc01698e31ca78c718e31c638c729e51c6394718e91c63a8718ea1c63a8716cc51d438c76b1c0c718e31c6394718ea1c63cb5babf4313c222ec03693c27b0709ec1d8384f41ed83860f2d6ea189e3d088b3005960e41e60e60e60e60e60ea0ea0e2d58c1c83cc1cc1cc1cc1cc1d41d41c5a7183907b307060e60e60e60f2d6eaf90c57278445dc06670e23d8398741e61cc3b0730ec1d987061e5add431549e1116600caa384f28e51c27b0728e83d947051e5add4315c781116600b4c718e71c638c718e31c6394f28e51ca394748e31cc398730e61d438b3e28e43c63b38e0638c718e31ca38c730e31e5add5f218ae1117601b4
def t48 := M3 W V2 8 0xa384f28e51d83b0728e83d947051e5add4313c621116600b4ce19ca78670ce19c3386729e19c3386729e19c3386750e31d438c750e2eb833a8718ed63818e31c638c70ce51d4394796b757c86198445d806fa784f09ec1c27b0760e13d07b60e183cb5ba86198c4222cc017b8718728f18718718718718728f28728f28728728748718720f08f20f08f40f173c50e41e30eca3c0c38c38c38c3943b28f041e30e30e51e51e2e3861ca3c61ca3ca3c5bf0c39478c3a47a478b6e18728f20f16bd228b4618728f96b757c86278441030e06391e11e11e11e11e11e81e11e81ec23c308f011e11e11e2e1823c23c23c5bb0478478478b4e08f40f40f172c11f2d6ea189e3c088205dc06be3c4788f41e23d0788f11e23c47a0f623c08f11f2d6ea18ac4f088b3006fe70ce53c338670ce19c338670ce19c3390f09e43c27a0f170c19c878c7653c0c718e31c6386729e31c878c79f3757c86278445d80676784f09e13d0784f41ec27809e13e7cdd4313c781116600b2
def F12 := M3 W V2 8 0x19c6719c6719c6719d2719e2717ac33a4e3398e33c4e3398e93c4edd5f2449e11165010d9e09e09e2fb813c13c13c5f30278278bde04f04f04f04f04f04f178c09e81e09e09e81e81e2ef903d8278609e013e5add49a189e3c088bb80dee70ce19c338bd60ce19c3386784f09c2784f0cedd482189e3c088b3006e51c2794728e13d0784f41eca3828f2d452189e3c088b3005a4f09e13c5eb04f09e13c27a0f09e13d07b09e027cf9ba93278f0222cc01c59c6719e2719dba91278f0222aa00d107907907a83a83907a83a83a83a838bc620f50750750720f507507507507177c41ea0ed41c283a83a83a83cb5babe4313c661117701a58f11e23d8388f41ec1c47b0760ec1db070c1e5add430f0661116600d4
def y70 := M3 W V2 8 0x68346eb5d0c4f1e044122ce00b583907983983983983983a83a839d0c1d41cc1cc1d41d41c617183b307060e60e60f2d6eaf90c60278445dc055e8e13ca394760ec1ca3a0f651c14796b750c601e04459802d338339278338338338338339279278c1e06724f06724f24f182c0ce49e0ce89e89e303819c93c93c603033833833927833833833907827907827a078bf606724f20f9145e70bb606720f247649e091c91d11c91c91d927820f24796b757c934313c2230e063b9c338670ce99c338670ce19d338670ce19d33a6717fc19c33a270cf09c5f706744e19d1386748e19e1386748e93c33a4749e89e13b757c904313c222ec03d19c338670ceb1c338670ce53c338670ce19c3386750ea1c878be650ea1c3390f18ed63818e31c638c70ce51d4394796af91486278445d806cf386738e19c338670ce19ca78670ce19c338670ce61cc398730ea1c5df06750e31d9c7031c638c718e19ca398728f2d6ea250c4f088bb00d9e70ce53c338670ce19c3394f29e2ff83386729e19c33a4f0ce43c2790f09e83c5ef06721f2518eca7818e31c638c721e31e7cdd5f24c9e1117601cb
def j93 := M3 W V2 8 0x18eca0ea0e81ea0ea0e1a350750750750707141d41d41d41c22b207a83b5070a0ea0ea0ea0f2d6eaf90c4f1f8445dc05ce48dd6baf90c4f1f84459c015319941d41c62f2838a881ea0e81ea0e1a35070a0ea0ea0ea0eb491141d03d03ea8d41c283a83cb5bac24313c7811177017a8c4601a0d1bad7612189e3c088b38038c2784e34709e1909e13c275c84f09cf213d0784edd602189e3c088b3007061c61c6270c38c3ac38c38c38c3a479438c39438c3a43a478c3a838c3a838c3a838c462875071876b0e061c61c61dac382871875071871875871875871871d061d61ca1d23c61d61d41c61b0c3ac3cb5babe4313c220918702bfc39438478c3e187187630e061c61c61c61ca1c61c641876eb5d7c8627844122ee020787c81ec0e32303b03b03d0881ec0ed81c303b6070c0ec0e2a303a07b03b03b038c2e6076076073a303cb5ba86278f022091770195
def U24 := M3 W V2 8 0xc1e13c2784f09e13ae42784f09e13b757c863093c222cc016f4709e51ca3e614709ec1ca3a0f651c14796b750c621e044598031f1c31c653063a63a638c9e0c7192c18e3a063a638638638638c860c744f4470c704f0c74c744744f0c74c74470c74870c74870c7159c90e31f831d21c637223a43863b4c7018e18e18ed31c223863a43863cb5bac25f2189e1118702d6c70c70c73a063863863a7031c31c31c13c31c13c31c31c63b0c660c70c7618e1bad7612f90c4f088bb80a4e70cf19c338672e0678ce19c338670cf19c338678ce19c63c2784f09e13c2718bc19e138c718e31e13cc718f09e6386718f21e13b7580be4313c222ec03c58e18e323831d8638638278638c3943b0c712d953757c86278445dc035f3b0ce89c63ca5babe4313c222cc00db8e18e18f1c618e18e09e18e90e90ec31c063cb5bac259a189e1117700dd
def H80 := M3 W V2 8 0x1601376ea189e110282b002770b0096b75504f0881415801571c638c718e31c638c748e31e238ce618e91c6398718f11c6398748f11c63cc718e31d63ac719ac31d23d5063b757c8627844142ec034b8e31c63c4718e31c638cce18f11e238cde6ea189e3c08828598032e9e2729ca729ca76ea18b44f088aa8039e719c6719c6719c6749c6789c6670ce938ce638cf138ce63a4f13b757c8f27844594043738ce33c4e33b751e4f1e04455401a30720f307307307197c60e60e60ea0ea0f3430720f307307507507196c60ecc1c183983983cb5babe431889e111770172
def y43 := M3 W V2 8 0x3088c2a0d361a0d261a3c068b4b5ba862d93c781116700aec41a5c692806874b62a862d8f0222ac00f7a540341a5a802d8f02228a00b130d00cfe9bb750c5b27844558018ec4c34033da5add5416c9e11156006ac20d0e19fc33d82084b5ba86278f022050670090c41a0c59181012d8aa1878110282b003ad930212d400f02205045004f
def R69 := M3 W V2 8 0xc3987e411e23c478d761acc3539987061cc398711e34da5b15430f0220b16600f88f1abc3519b0e18761c8f1a5d2d400f0220b155009cc20d660118641a4d376ea189e3c0882c59c022b106af0949bc550c3c0882c5580192a4dd003c0882c514010308353804619068f4b5baa8278f0220b167008ac41a8c2525b15540f0220b1560064a92d520f0220b1450040
def n98 := M3 W V2 8 0x385baa8278f0222ac0083871873873871b5c30e30e30e30e30e51e50e30e50e51e30e90e30e60e30e3698c1c61c6cb0d8e28720f187670e061d9c3818718728718730718718738718738738719dc30e5a0c396850e51e30e51e60e331861ce1e5add5f2189e11058c3817b61cc3a8730e61e43b0730e61e838d8650f41cc3b30e61cc3a8730ec1cc398770e61cc398750ea3cc3b0730ed75f2189e11058bb00ce61c61ec830e11e11e11e367a249106bf3187030e30e30e30e11ee5b155f2189e11058bb808e47c928835d9987061cc388f96af9004f0882c5980276841900c81a0c8021862188520681a4b5babe4313c7811058bc0065d0e50e361823c23ca1ca1ca1c6bf0478d6e2871aacca1c3287050e50e50e50e339823c23ca1ca1c65b1438d3e3125add4313c7811058bb80dc50f81f09846a1d4388f50f81dae86278f0220b16600a3
def N61 := M3 W V2 8 0x6fb0a8620680340d0a40d034025ae46eaf90c4f1e0445e002e781c0e385babe4313c78111670062a38a38de614714704f14704f147147147147142c28e28e09e375851cc41471b8cc51c3147028f2d723750c4f1e0445dc05fa8e51c2794728e51c278dde28e36f8a394728ee16ea189e3c088b3006bc5dba86278f0222ac0085b9c279989bb91ba86278f0222ce00d9c4dd4313c78111560041dbe137c04b5c8dd5413c7811167006c
def f72 := M3 W V2 8 0x18e31c63c4718e31c638c718e387a23c471c5cdd43190b011060b3006b6719c6719c6719c6749c6789c7170ce938ce638cf138ce63a4f13b75828632044594043738ce33c4e33b750c642e84455401a338ce338ce338ce33a4e33c4e38786749c6731c6789c6731d2789dbabe48990222ca021b9c6719e2719dba9132160222aa00d18e38e38e383831c71c31c71c31c31c31c64b06396818e18e18e29e28e18e38e28e29e18e38e28e18e09e18e30e18e2b9861c7030638c38638dfe1bdc28e21e18ec71c063b1c7018e18e28e18e30e18f2d723757c862784461c0b1f39c70ce71c338670ce19c3394f0ce19ce38670ce19cc38c718e61c638df61bcc19c878c718e71c638c738e31c6386718e61c63b85babe4313c222ec03bb83907983b6a0ea0e60e60e60e60e60ea0e60ea0ecc1c183983983cb5babe4313c88111770121
def Y61 := M3 W V2 8 0xa3c4728e51ca3c4728e51ca394728e395a23c471ccc51dba862c13c220c16600f8c718e31e238c718e31c638c71c9d11e238e2e6ea18c83c08830598035a2784f09c73322744e89d13c276113a2784e89e13b7582863213c222cc01cb4f1394e5394e53b750c5d2784455401ce2744e89e13c271cac89d13a2744e89e13c271c9c89d13a2784e89e13b757c913213c222cc024b4f1394e5394f1394edd489609e11155007dce338cf138cedd4899078111550068c718e31c638c718e31d238c788e38f863a4718e61c63c4718e61d23c4718eb1c63ac718f31e638e3618e31d63ac71c4c31dbabe43190220c17601cc
def k89 := M3 W V2 8 0xeb689e3307c1dbab1278f0222aa00d7d5d156eac478111450045dd570f022268005f13a2784f09c74f2276113a271d2c89e13c2784f41e13b757c91278c8222cc01e94e53c4e5394e3a3a27c1dba911e0c8222aa01199c6749e2789c7473f97c912784455401df399e4f277f2447811144005288e88e88f08f08e39f911d11d11d11d11e11e11c73b223a23a23c23a23c23a23a23c23c238e6e4474471cbcd11c3757c863213c220c17701b8
def e65 := M3 W V2 8 0x67719183b38c76eaf9164f088aa80366c384e89d13c2744e89d13a2784edd5f2449e43088b30058670ce19c33b709c06784edd682f9224f088b3004a42784f09e13871c27109c390c9c84f09e13ae42784f09e83d0784edd5f2449e3c088b3008c6719c671dac338ce338e9e19c76344f138ebe89c6751c4f13c67131d13e0f13b75224f1e04459404d738ce3b386719c75b0ce63c55ba911e0445540243399c75731dba8b1e044510016338cf138cf044893c7811155005e
def z48 := M3 W V2 8 0x338ce338ce338ce33a4e33c4e3cd86749c6731c6789c6731d2789dc6be4893c222ca021b9c6719e2719dc691278f0222aa00d19c6719c6719c6719d2719e271e4c33a4e3398e33c4e3398e93c4edd60a449e11165010dce338cf138cedd4893c7c111550068f161e1cb3acf33cce3c1877b0eee1dcc3b79671d4cb3b8f33d8ea7a9e2659c76eaf9224f088ba809aec0670ce19c9386744e19c63ca1babe4893c222cc0145b019c3386784e19e138670cf09dbabe59a449e1116600adce19c33ce0670ce19c338efe0ced88643076b06718e31e2add5f2449e1116600f8
def S33 := M3 W V2 8 0x19c338670ce19c338670ce3db833c2784f09c2784f09e19dba914313c781116600fd89d13c2784e3db913a2744e3d9913c2784f09e83c276eaf9224f1804459803ba9ca789ca729c7af44f83b75223c18044554023338ce93c4f138f5e7eaf9224f088aa803be733c9e4efd488f02228800a58e31c638c718e31c63a4718f11c7a70c748e31cc38c788e31cc3a4788e31d63ac71e7c31d638c798f31c7970c758e91c72f5507130c758edd5f2449e11060bb00ff638c718f11c638c718e3cd8638c718e393863c4788e3d1863b75224f1e044182cc020d4f1394e5394f1394edd489749e11155007d
def k87 := M3 W V2 8 0x44e89d13a2744e7889e13c271f6c89d844f09e13b757c862993c222cc01c59c6719c6789e276ea18a63c088aa8039638c718e31c638c718e91c63c471f4c31d238c730e31e238c730e91e238c798e31c63ac758e3cf863a47aa0c771af90c4f088305d806971c638c788e31c638c71e6c31e23c471f3ce34313c7811060b30065d3c4e5394e5394ee3431749e111550073c718e31c638c718e31d238c788e3e3863a4718e61c63c4718e61d23c4718eb1c63ac718eb1d638f2e18e91c73755071b0c76eb050c4f088305d8073b1c638c788e31c638c718e31c793318e223c471cccdd4313c7c11060b30073e70ce19c33a670ce19c33a670ce99c33c670cf19c33a270cf09c7bf06744e19d33a271eec19d2386784e19d23a4f0ce93d23a4f44f09dbabe48a189e1117601f3
def K54 := M3 W V2 8 0x3fda2add589742228a008bbaae2e8444d000be23a23c23c238fe64476111d11c7eb223c23c23c23d03c23a23a23c23a23a238f764474474471f7c88edd5f2189e30088305dc06528e51e2394728e3f3a23e0728e51ca39471edd11e238fde28e51c7db3750c3c18044182cc02434e53c4e5394e3f1a27c1dba862e8c0222aa01198e31d23c4788e3f38638c718e31c638f6648efd5f2189e11060b3006b6398f23c8e6398e6398e3d7a4791c7e33f50c3c0883055402e7399e4f277ea18ba111440052
def X94 := M3 W V2 8 0xc3c4ec3c4f13b0edd541749e111550074a3c4728e51ca3c4728e51ca38f9e28e51ca38f4628e51ca38e2e28edd431749e11060b3008ed394e53902689e27203d1394e4058a729ca71fbc538e2e89ca761c8f23f0789ca7133d13b750c5d2784459405662729ca729ca78c218ba4f088aa8035c60ffe89e2789f07c1dbab12e93c222aa01059c67201c338cf18338ffe19cc78ab750c5d088aa80516733900663b75005d088a2002c6eabcba11134002f
def X50 := M3 W V2 8 0x41da23c5303e078a44788f11c75f44788f11c81f375504f1e044182cc01c506e1d6d29156eaa07811060ab0033413aa375483c0883051401361909e13c271d7c417a13c271643082342784f09c81f42784f81f03c276ea18ba4f1e04459804a20ac3ad872522add431747811156006e8271ca8dd4017478111450054dd578f022268005f4f13c4e5394e5394f04431749e11155007d
def M73 := M3 W V2 8 0x31c31c31c31db847018f08e18e18e18e18e18e18e18e3bb891dbad05f2189e11060bb8089c23c23c23c23868e11c4238690a4d211e11e11d6908f08f08f40f40f08f0a423c23c23c23c238ee6847847847215d08edd5f2189e3c088305dc072613c2784f09e1909e13c2784f09d7038e13884f09e13c2784f09e83b757c862e93c222cc023b8e31c63909e18e31c638fe618e421a23c4720fd11c63a8711e23c6389a688f81e238c71f4c31c6730c71efc3d3876f0c718e39d863c4720cc40d88170c76ea189e3c088305d808bf1c63909618e31c83b0c730e31c638c718e31c638ed620bd14202d156ea187811060b3008be398e41b98731cc731cc7211c415a50807375003c088305540307399c82731dba8d1e04451001631c63c4718e31c638c718e3b1863c4788e411a0886278f0220c16600d6
def C55 := M3 W V2 8 0x14709e51ca3e614760ec1ca3a0f651c14772d6ea18c858088b3006543b88732c758f31e6390de218c42f885b10a658e3fb963b8798f61d47a8f135ce1d638fae58e33ba638f9658eb1c7c30f561e3cb1c7430e4658edd5f2189e11060c301086c063863863923863a238638c386386386397031c31c31c31c31c78b123ca1babe4313c220c1770137d80c70c70c78470c78470c70c78470c70c70c70c70c70c70c71e1d08edd5f2cd0c4f088305dc04bb1c31c31e6818e18e18e18e435831db10a428427831c61c61c31c31c31cb818e18e18e18e18e3c1891e2add5f2189e11060bb80c9e3b8a45084b18718e31c638c718e433923b757c8027844182cc01959dc646108e31dbabe4693c222aa00d9b0e11d11d11e11d11d11d11d11e11d11d11e11d11d11c77b223a23a23b757c862790c220c1770131
def z89 := M3 W V2 8 0x338ce93c4f139126892f9224f088aa803bd1ca384f09e51ca3947225c51d83b0760e51d07b28e194796b75224f1e04459803f68ea3912689d4789e2751dba91250f0222aa011b9ccf2793c49223c088a2002960ea0e41e60e60e60e0878c1cc1cc1d41d41c88b183a83983983b060e60e60ea0ea0e4438c1d41d9838307660ecc1d983896b757c863213c222ee03a58711ec1cc3a0f30e61d8398760ecc3830f2d6ea18b04f088b3006551c2794728f9851d83b0728e83d947051dcb5ba86320f0222cc01958e31ce38c758e31c638c718e53ca38c728e31d238c730e2bb86398718ea1c87f14750e31d9c7031c638c718e51c6398718ee5add5f218c81117601d1
def E59 := M3 W V2 8 0x61e2761d8722ed13c4ec3b750c5d250445540237399e4f2789218ba111440052c718e71c638c718e31c6394f28e31ca38c748e31cc38c730e31d43916628ea1c63b38e0638c7631c6394718e61c63cb5c6be4313c222ec036f4709e51ca3b0760e51d07b28e194796b8d0c4f1e04459802df1c639c718e31d638c718e31ca794718e51c63a4718e71cc38c730e31d43915628ea1c63b38e0638c718e31d94718e61c63cb5bac14313c222ec039b4709eca394760ec1ca3a0f651c14796b750c4f1f04459802df39c70ce71c33ac70ceb1c338670ce53c3394f0ce19c338670ce71cc3914618e61c63a87226c19d438c7671c0c718e31c6386718ecc38c796b757c91278445d807f213c2784e44ba13b0760e44fa13c2784f09e13c2760f09dbabe4893c941116600fa
def p52 := M3 W V2 8 0x19c6719c6789e276ea18a43c088aa803961ce1c61ce1c61d61c61d61c61c61c61ca3ca1ca3c61ca1c61d21c61ce1cc1c8d70c39838c3a83919e287507187630ec61d8c3b287630ecc1d8c3b18738738722dc30e70e30eb0eb0e457861ce1ca1ca3ca3c8a70c39c3983911e9908830c39c3cb5babe4313c220c187034f847847847232d08ec0ec0e469a11e11e11e11e11db8476c0e211d81e11e11e11e11c8a33847108f08e087a11dbabe4313c9411060bb80d6e38c748f11e23918e18e31c638c718e44f923c497c8627844182cc01ad43943847847943943943919628760760760728740f6db650edb650e50e4598a1c23c23c89b143943943910e287607607230c50f2d6ea189e3c088305dc079e8750e463a23a8788f11db50e1a8788f11e23912e88f11f3223c4722fcdd431287811060b30093e398f23c8e6398e6398e449a4791c8bb4490c3c0883055402e70e61c4788f60ec1cc3a0f30e61cc3917e30ec1cc3b07661c330ee5add431749e111660116
def w26 := M3 W V2 8 0x31c4f13d8743d98e25afd430e4222aa00f31ee43c8f330ec3d230ed870c3cb5faa81e044554027ff5f0a81e04451400e25afd4f0f02228a00738e18e18e18e18e18e09e09e18e90e90ec31d21d21ea8d21c3618e031c31c31e5add65af90c4f088bb80a341e41e41ea0ea0e473883c83d41d41d41ce841e41ea0ea0ea0ea0e471883d41d41d41ea8d41c36d41c4b5babe431509e11177019389d13a2744e89cf113c2784e46f913a2784f09dbabe431489e1116600dc9e13c27b0760e46f82784f60e13d07b0760ed8386e5add43150781116600e8
def V82 := M3 W V2 8 0x210fd430f02228a00733c4f43c4f43d0f627813e7cfd430f0222aa01198e6389e4838c794244ccc7063cb5fa801e044554027e5afd520f02228a007321643c9075230e87b0ed870c3cddfa861e044554027ff5f4861e04451400e26efd400f02228a00738e2789ec3a1ecc712d8521878111550079
def C88 := M3 W V2 8 0x6384f09e61d43a8723fcc63896bf56e86278445980286784f09e43d07a0f246cc27809f3e7eaf90c4f088b30055e38c718e13cc3c524848b98c7031e5afd5f2009e1116600b3c718e13c27a8750e47f98c712d7eaf90c47088b30050e38c718e31c6384f09e31d43a8718ea1d07b18e0638c796bf57c861e04459803d68e13c2794728e51ca394760ec1ca3b0741eca3828e51e5afd4313c781116600f6c731c92309e48d84f31c4f245cc3921e61cc7240cc391fe43c8fb30e63b1f9c0c731c4f13d8761e5afd430f0222ca02e78e2789e63ca123e23dc6398efd7c21878111550099
def P64 := M3 W V2 8 0x118984ad8096bf5baa81e044558019e5add4f0f02228a007307a83907907a83a83a83a8392a620f6141d41c94f283a83a83b5070a0ea0ea0f2d7eaf90c4f180445dc052e3c4788f60e23d83a0f60ec1c94b30760ec1db070c1d83cb5fa861e0c0222cc01f38e31c2784f50ea1d439296631c4d5fabe4313c222cc01598e2789ec398ec3a1ecc71357ea187811155008dc718e4a18638c718e31c93f04f24ec13c6384f24dc31d4398730e31cc3926618ea1c92f1256249c61d438c763f580c718e31c6384f09e61cc3cb5fabe4313c222ec04178e31c2784f30f1492124618e31dfaf85f2189e1116600ad
def B24 := M3 W V2 8 0x18e31c278c77149212de631c0c796b757c802784459802af1c6392ee18e31c6392e609e13c2792de18ec278259c31e2831cc84af98c7031c638c796bf5ba861e04459805631e2771913c4e63be1ba861e04455401d27c4e63c4f13c4f13bf5ae861e04455401f31cc713cc7258c6392d6663831e5add400f0222aa01432d6ea90781114500398c4c258c04ddfadd430f0222ac00cf376ea0078111450039
def X12 := M3 W V2 8 0x13c27b0709ec1d8384f41ed83860f356ea189e3c088b3005941e41e41ea0ea0ea0ea0e4cb883c83c83c993283a83a83b5070a0ea0ea0f2d6eaf90c4f178445dc04e63c4788f60e23d0788f11e4c7983b60e183cb5ba861e0bc222cc019b8e31c2784f30ea1d43931e631c4b5f8be4313c222cc01598e2789ec398ec3a1ecc712d7e2187811155008dc70c70c7261c18e18e18e4c1831c31c31e6818e18e09e18e09e09e4bf831d82780c71871879a063b18710a4484bd986380c70c70c70c796bf5babe4313c222ee03ff8e31c278c76d192425dc31c63be1babe4313c222cc01518e31c2784f30e8c9212e618e31dfad75f2189e1116600ad
def O96 := M3 W V2 8 0x23231bad7540f06011156005295b096b75363c18044558014a6cc83c9af30760e34a2120641ec1d83b07a220f60ed83860ec1e5add4310878111660112e46375ae86210f0222ac009f2d612d6e9e4843c088ab002941e41e41ea0ea0ea0ea0e4d3883d820f20f253ca0ea0ea0ed41c283a83a83cd5babe4313c6011177013f8f11e23d8388f41e23c47929660ed83860f356ea187830088b30066e70ce53c338670ce19c3394f0ce19c338670ce19d438c750e31d43933e0cea1c63b58e0638c718e31c338c750e31e6add5f2189e1117601b3
def i80 := M3 W V2 8 0x4788f41e23d0788f11e48d907b11e04788f9f3750c3c1804459803363c4788f272c23c9d708f11ec47811e23c96f135e623c08f11f2d6e9e47830088b30085cb584b5ba9f1e0c0222ac00a539e41e4e5a8883d83b0760e4b3a88487983b076c1c30760f376ea187830088b300814646375b2861e0c0222ac00a52c61376e9e47830088ab00294788f11ec1d07b0760e23c47920660ed83860f2d822187830088b3006c4df907937660ec1e88c1d8392bea211f660ed83860ec1e5add540f0601116600f7
def u27 := M3 W V2 8 0x27eca0ea0ea0ea0e81e4fb941d41d41d41d2b22283a07a0785075070d24424bcd41c283a83a83d51a83850750750750796b757c861e0c0222ee0393c10c86086375aebe430f060111670071e002290c12d6eaf8f23c1804459c01ba3c23c23d81d81c23d81c23d860708f40f607607267cc0e11e11e495981d81d81db03860760760760796b750c4f1e0c0222ee03231e23c9eb08f277c23c4788f276cc1c9d330711e4e3983a0f270cc1d83934e60e4cb84792f6254c493983b0726dcc1d83b1fcc04788f11e23d83b0760e471983cb5ba861e0c0222ec04811e23c4788f279c4df84788f25cc23c4793c626cc23c4788f6eb5d0c3c18044598040e323202dd430f060111560052c789dc644f1398ef96ea1878111550074
def b53 := M3 W V2 8 0x3386729e19d278670ce19c3394f0ce19c3386749e19c339879298730e61d4384560cea1e4a51d94f051ca3a4728e19ca39879294796b753286278445d807928e28e28e28e28e09e28e28e09ec2078a3a07b147028e28e28f2d6eab50c4f1e0445dc04520f20f284ca0ea0ea0ea0e41e505883c83c83ca07283a83a838aaa0e41ea0e501941d41c9ff13e627bc41e2ab0a0e5a1356268ca0e4cd883c98b12ae251ca0e5a28391de5072d141d8fee041e41ea0ea0e41e41ea0ea0e2aa8391d65072d25add5f2189e30088c3819dc1e41e41e41e41e4fda0527ac41ec107907930620f20f20f283c41e1a06841e41e41e41e41edd6baf90c4f180445dc05d71c6384f18eda320a4f18638c77cb757c862784459802a20f20f20f20f40f40f277c41ec107907927620f40f40f641e083c83c83c83e7cdd5f2189e30088bb809fc1e41e41e41e41e4fba05276c41ec107907b20f01a10790792fe641e083c83c83e5add5f1e49e30088bb80a841e41e41ea0ea0e41ec283a83b20f0d41d41e68d41c283a83cb5babe4310c6011177010f
def x21 := M3 W V2 8 0xdd6ca189e3c088ab0020c612c61378ab750c3c088ab002e51c2794728ec1d8394741eca3828f2d6fa189e3c088b3005a517907b0728acc1d83b07a220f60ed83860ec1e5add4413c781116600dbdd6ba209e3c088ab0020c6144e12d8ab75103c088ab002e4b5ba871e04451400e73833927833833833833833927833927833927833927833927833a27a27943e06724f06706706706744f067067287914a1ca1ca1d03ca1b107c8ac123b24f048e48e88e48e0ce49e48e49e0ce48e50f22923cb5babe56a189e1118702da
def x25 := M3 W V2 8 0x14852da504b62add5417c222ac00c9504b5baa42f844514010e94c81ec0e525981d81d81e8440f6076c0e181db038607607290cc0e2a50851b981d03d03ca33303cb5ba86278f02206177018aa85278a2f375ae86278f022061670070de6ea189e3c088ab0020c50a470051d868515a5b156ea187811030b380484b18d0a274b5ba801e0440c2ac00cd47e41ec1ca3b307a220f60ed83860ec1e6edd4313c781116600c5
def b94 := M3 W V2 8 0x2a5498dd401707811145004ea7720f60ec1c73320f60e539983b0760ed83860ee6edd4317c9e1116600e4dd6ca18be4f088ab0020d214de8c1378ab750c5f088ab00324c1376ea00be111450043a6720f60ec1ca6320f60e52f983b0760ed8386c1dcb5baa82f93c222cc01cfbad75417c9e111560041c3c4ec3c4f13b0edd541709e111550074
def q91 := M3 W V2 8 0x54d903d81d81ca930a82a207a07b039516607607607042cc0ec0ec0e53da8460740f40f29acd81c303b6c0e25add4317c9e3c088bb80d454460d0a9714ce0dd6ba18be4f1e04459c0216601016ea18be4f088ab0027c3213c2784e5478a8342784f0c84f09e1394c684f09c733427c0f09dba862e13c7811166011fa3c4ea3c4ea3b75604f1e04455401aa885438a830d0685398a5f012d8ab750c5f1e04459c02a29fc685378a5b012d6ea00be3c088ab003dd3fa5252322add4317078111560067
def K71 := M3 W V2 8 0x430abb155e0341a096c55ba861e0b8222ce01155560686825add400f05c111560065ab320f60e557983d11b070c1d83cddba86278b8222cc015fbad94313c5c1115600418c2aac26f156ea185c11156005c9bb75002e088a2801cd1c2794728ec1d8394741eca3828f346ea189e3c088b3005a51c2794728ec1d8394760e83d947051e5af74313c781116600bf
def O93 := M3 W V2 8 0x1184b584b62add540f0222ac00b95ae41ec1cad330760ec1db070c1d83cb608a8278f0222cc017904802a09e3c088ab002146159e12d8ac11503c088ab002e4b608a41e04451400e6b1c81ec0e55f981d81d81cab7508c0e81e81e181d81caa73038a94215466076c0e181d81d81d81e5add4313c782e088bb80c3d618150a8dd6ba189e3c1704459c01b602dd4313c5c111560042
def S78 := M3 W V2 8 0x1376ea9078111450039af720f60e579983d11b070c1d83cb5baa8278e8222cc015fbad75413c741115600418c2bbc25b156eaa07411156005c96b75483a088a2801cd738ae315be2b4c04b608dd5413c7811167008b80375504f1e044558010a08d75413c78111560042
def d83 := M3 W V2 8 0x96b096b7536421e044558014a313096b012d85375503c088ab0033d8990f2c3cc3b0ed870c3cb614a81e04455402361507540f02228a00732d8529078111450039b0720f60e581983d11b070c1d83cddbaa8278f0222cc015fbad95413c781115600418c2bfc26f156eaa07811156005c
def e79 := M3 W V2 8 0x505baa41e04451400e6cdc5998b2f161e2bfc5778acf320dc06a314b696b75483c088aa8069e2892d520f02228a007dbad7520f02228a0071406ea9078111450039b290096c8a2aa81e044558015ac8c83cb1f30760e58da8858b983b07a2360e183b0796b7550421e04459803b23231bad75410878111560052
def n75 := M3 W V2 8 0x2d6d13c644f13d0f43c2dbaa81e0445540202250b540f02228a0073480b37314496c55503c088ab0031599a2add6baa07811156004f8c2cfc283156eaa07811156005cb47096c55baa41e044558014a16dd520f02228a007367e14825add542907811156005d
def w82 := M3 W V2 8 0x2d6c8796f661d87a461db0e18796c49503c088aa804fcb624a21e04451400e6dcc5b78096c55baa8278f0222ce00db0b6eaa09e3c088ab00214b5baa4278f0222ac00856ce2d8c5af8b5716a62d3c5a58b4316762cac5818af315a6641d809be1a9c52fa5b156eaa078111660145a44c12d85b75503c088ab002ada3a2b0b6eaa07811156004f
def d96 := M3 W V2 8 0x6eb6d504f1e044558010630980c859584b644dd5413c7811167007a852c7c5c984b5baa84d93c7811167007496b096b7554a81e044558014ae2c83cb87510b7f30760ec1e88c1d83b60e183b0796b75504a1e04459803a231bad7541287811156004a8c05c184b624dd540f0222ac00bf2d6ea8878111450039
def T74 := M3 W V2 8 0x5dd8bb7175e41e5d190797362e5cc1d83971e2ddc5b5983a0f60e593983961660e57d8aeb15b660ec1d907e037186ab20f41ec1c4e730760e535983cb5baa8278f0222ec043d443216ae32314496b75504f1e04459c01eee2c5d98af7096b75aea8278f0222ce00f31825b0f6eaa07811156004d988c2d4c5d58b2315c62e9cc44609c6299cdd6baa09e3c088b30066c3dbad7540f0222ac0085016eaa09e3c088ab00215cf907969e41f05683c20f41e83e82dd5413c781116600af
def l48 := M3 W V2 8 0x430bdb17ae1a17a62f2c5e18096c55baa8430f0222ce015d185e385062add430f0222ac00b9a179e12804b5baa4430f0222ac00d1185e784fa2add540f0222ac00b93e6ea9078111450039bc70a412d6eaa1003c088ab002ed05ba801e04451400e6ca4025b218aaa078111560056
def g57 := M3 W V2 8 0x388c262309b3137e0dd6baa10c4f1e04459c0232fdc83cbdb20f82a0f41ed07841e83d07d05ba86278f0222cc018bbadb4313c78111560041851441a137612d6ea6d0c4f1e04459c01eafac83d07a0f2f4c83d07a0f82b41e107a0f41f3e6eaa09e3c088b3006deeb69504f1e04455801063099440642f0c04b642dd5413c781116700868526bc5c984b5baa83c93c78111670074
def q19 := M3 W V2 8 0x304c4ad84b5ba801e0d8222ac00c347e41ec1cc1730760ec1ca883d83b60e183b079b3750c4f1e044598036e30c1309b455ba861e04455801726cdd400f02228a007381641ec1cc0730760ec1ca883d83b60e183b0796b754c4f1e044598036f75aea6278f0222ac0083184ad84b62add530f0222ac00b97fe40f40f2fec81e2a17e640f40f2fbc81e5f38be320797be40f40f40f26dc81e81e81e4e1903d03e0540f40f0d03c207a07a07a07a07a07cb5baa84313c7811177020d
def P70 := M3 W V2 8 0x6398e2798e6178acf331c18f2d8220078111550097c3720f60e619983a0f60ed83860ec1e6f044313c781116600bc824050c4f1e044558010a30c2f09bc5608861e04455801726f04400f02228a007384e40f607308cc0ec0ec0eca4081ec0ec0ec0e60d981d03d03cc0f303b6070c0ec0ec0ec0f2d6ea189e3c1b0445dc05cf28fc6059bad74313c7836088b38035c30c1f0305c60384b62add430f06c111670087
def e69 := M3 W V2 8 0x80b750c4f1e044558010a8e51cc5704f314c13ca384f28e51cc4f147311c51ca3b07271cc1cc3b30741e56d9839476421814728e13c2794713ac51d83b0796c110c4f1e0445d807828e13ca394709e61b8ad714728e51e09004313c781116600b69e13c2784f41e83d84f013c27cfa0886278f0222cc014f4709e51ca3989660ec1d07b07651c14796c110c4a1e044598030f1c4f13d8743d98e25b14430f0222aa00f38e31cc430c718e13c2784f30fc31cc3315a6631c0c718f2d8ac110c3c088b3007d63c4f191398f0b8221878111550067
def Y90 := M3 W V2 8 0x1376ea0074111450039a384f28e51d83b0728ec1d07b28e0a3cb60686278f0222cc017f4709e51ca3b0760e51d07b28e0a3cb5baa7278f0222cc01694714714731bc28e28e28e635813c51c13c51c13c51c51c51cc670a38a38a3988e14704f318cc54057598a3814714714714714796c11ba86278f0222ee03c94728e13ca394728e13cc5f14765738a394728f006ea189e3c088b3006d670ce19c3386730dc5718a39470cf046ba189e3c088b3005a638c7b418e31c2784f09e4b7863947618e56f98c7031c63cb62add430f0222cc01fd8be0e147630cc04de08dd4313c78111670085
def q89 := M3 W V2 8 0xc9b207b039926607607607322d42303a07a0795f61528431ecc0e81e81e63b981db03860760760760796b750c4f1e0e8222ee032792e2bdc1c2a451bad74313c783a088b38041405ba86278e8222ac00850c323c6418af30d22825b156ea18783a088b3804b63f8aef1a4a096b75003c1d04455801c721c83d83990660f4441ec1db070c1d83cddba86278e8222cc018bbad94313c741115600418c31fc26f156ea187411156005c
def W46 := M3 W V2 8 0x1652013790c550c3c088ab002b65ba23c5223c47781de0711488f11e23995688f11e238e666ea189e3c0883c59804072cc0ca746455ba861e0441e2ac00d395e98dd400f0220f145004ddd470f022268005f94e89e322789f07c1dba92278f0222aa01019468ab75243c088a280236ea307811134002f
def X65 := M3 W V2 8 0xcc7455bad9430f0222ac009f9ae1378ab75003c088ab0029439ba801e04451400e6f1c290aab09bb750c801e04455801b332c6638cc3120e30bc57f8aab332cc06af14de9bb75003c088aa8069ee8b37400f02228a007dbad9400f02228a0071406ea0078111450039
def Q25 := M3 W V2 8 0x21cdd4313c781115600429bb75004f1e044558010b3cc6778ceb19c6337c5ed8cdb19a6333c65f8c3316062abcccb7013cc3598a734de2add430f0222cc028b4826f0e6ea187811156004dcd74561cdd430f0222ac009f9ce89e2789e27a1e87873750c3c088aa80414521c861e04451400e69019966e8b378aa1878111560062
def M93 := M3 W V2 8 0x12c61376eaa90c3c088ab002968b9079a26a21a1660f4441ec1db070c1d83cddba86268f0222cc01a518dd6ca189a3c088ab0025460343c26f146ea187811156005f9bb74fe3c088a2801ce7390f341c87b0ed870c3cde28861e04455402366f143f8f02228a00739fe33ec04de2add4313c7811167006d
def b72 := M3 W V2 8 0x1a7634dc69790797f641e6938d2330760e68d8d0319ee60e83d8393a6318c61d983a0f2c2cc1cab7307665d80dd61adc83d07b0713ecc1d8394f660f376ea189e3c088bb010f510c86719ba2cddba86278f0222ce00e5a2e34cc26edd6ca189e3c088b380354609bc3dba861e04455801366230cdf1a56273c1c317c5838ab33111827b8a77375b286278f0222cc01cb0f6eb650c3c088ab002146130190cbf1904de42dd4313c7811167008385272c68f84ddba863c93c78111670074
def l62 := M3 W V2 8 0x44a1a861e04451400e66f123f0f02228a0073aa6353c34352c6a38c83313796c55ba861e04459c028e301a26096c39ba861e0445580182904de16dd430f0222ac009b480d4307449bc550c3c088ab0031686a18c7f313796b75003c088ab00367449ba007811145003b
def W67 := M3 W V2 8 0x1aee34cc26edd6ba189e3c088b380356bb907b0760e34a2189660ec1d83d1107b076c1c30760f2d6ea189a3c088b3007c46375ae86268f0222ac0095ade41e6b5a886b1983d1107b0760ec1db070c1d83cddba86250f0222cc01d118dd6ca18943c088ab0025460359c26f126ea187811156005f9bb74fc3c088a2801ceaf90f356d48c3a1ec3b61c30f37892187811155009f
def A50 := M3 W V2 8 0xcc31a1b36244c04b5baa4400f0222ac00f73d6ea9078111450039c718e31c63d60c718e6c982784f09e0cbf0c78a1786631c0c718f2d90c550c3c088b3008ae389e27b0e63b0e87b31c4b5fa861e04455402364704f2472476181c91c91c91d81d81c91d03c91d81d923824724724796b750c4f218f0222ee025b50d871b0635fc41e41e41e41e60e60e60e6bd8c1cc1cc1cd731aae307307307322d22107983b3076cc1c183983cde5add4313c781117701b5c42a1ade1a190e12d6eb650c4f1e04459c021b10510c86a58c81d126edd4313c78111670086
def Z33 := M3 W V2 8 0xc731c4f31ccd718e5a38c731e16dd400f0222aa01373c2784f09e6db82784f09e02784f09e13c279b26334c13cbcb15762f5cc27809e13c2784f96b750c801e044598059e789e27978e13cbcf313c09e27cf9ba801e04455402831cdaf18e6d584f368c2798e48b84f351c6678c8f18e61f8c1f1b3e2cec55d8c76425818e638d7613c4f2a1c523a5add400f0222ca034b8e2789e63ca1a862cdccc76cc714496a00781115500a5c713cc7369c5998c731dbad7400f0222aa010f016ea00781114500399e2789e66184f366cc4f02789f3d6ea00781115500a0
def y58 := M3 W V2 8 0x894390c3c088a2801ce38c7375c31c63818e13c2784f09e6d7863c50d4b16ae631db18e063d125b15430f0222cc02458e2789ec398ec3a1ecc712d892187811155008d9e13cdab0c709e31cdcf16a618e31c63c55bad7430f0222cc0187b4e8ac05ba861e044558013e784f371c13c2784f09e6db82797b609e5e9984f013c2784f9f455ba861e0445980412789f13c644f13c8f23c41ba861e04455402131c638c736fc31c6384f18e66d8639696631c0c718e31e5b156ea00781116600f6
def o29 := M3 W V2 8 0x28e51c2794728e51ca394728e13ccff1472dcc51ca394728f0b6ea189e3c088b30081d1ca384f28e51ca394728e51c2799f628e5b79947051ca394796b75004f1e04459804271c639be637bc6f58639bb618e6e98279b9609e31c279b8636ec6d98639b2e09e6ab8cf7192618e6238c2317be2dac55f863b213c0638a1618e31c638d7e09e13ca8b149696c55ba861e0445d809931c63818e31c639bae09e13c278c7353c8c354c31cb67318e0638c796c2dba861e04459804731c638c709e13cdbf04f18e67786396c618e31c638c78ac2dba861e04459803c31cde718e2789f13b644e6f18ceb44f13988689e272d7d1398e6398e63d8f23c8f43c4f0b6ea1878111650152c713c4f31e50ddf16b631cc78942d0c3c088aa804ce86ef9321d0b6ea187811156005f
def z54 := M3 W V2 8 0x12d6ea8c78111450039a384f09e13d83b0728ec1d07b0760eca3828e51e5b1243128781116600e0c731cde709e70984f31c4f383cc39ac661cc7312cc39c0e43cb7f30e63b231c0c731c4f13d8761e5b12430f0222ca02e73c4f43c4f43d0f627813e7d12430f0222aa01198e6389e6ad8c794382ccc7063cb6247e1e044554027e5b12518f02228a00738e2789ec3a1ecc712d8921876111550079a38a38a39bfe14714704f14704f04f37ec28e28e28e28ec0a38279a061472ddcc51c0a38a38a38a38a3cb62add4313c78111770198
def W38 := M3 W V2 8 0x48e09e48ec123923923b039239239c7624704f60760724740f607607648e091c91c91c91e5add4313c943c088bb80b651c2784f28e51ca394728ec1d8394760e83d947051ca3cb62486278f0222cc01ed4728e7198279c5609e51c27947389c70d8e1714709ec1c99730735ccc1ca3989e60e83cb8f30760e6bd9839476465814728e13c27947042c51d83b0796b750c4a1e0445d8088e8e13ca3947051ca3da04f28e7178b8b1aee28e51ca3b75ae86250f0222cc01e318202dd431287811156004d9e13c279c2609e83c27a0f41ec27809e13e7cdd43128781116600ccc718f6831c638c7013c2784f388c31c279ad618f1418e642e1cc63818e31c63cb624dd430f0222cc027f8e6389e639ace31ce1f331c18f2d6e9f8781115500a1
def M95 := M3 W V2 8 0x51d13b44e51d13a2728e89ca39478fb750c4f1e04459802c68e13d94728e51cd9330760e51d0794760eca3828f2d6ea188e3c088b30073d1c2794728ec1d8394741eca3828f2d6ea189e39088b3005a4f04f04f04f609e013c13ce4f02782782782782793b604f04f392c09e691813cbe31c8e04f609e013c13c13c13c13e5add431e49e3c088bb80e04f09e13c2784f09e83c27a0f613c04f09f3c6ea189e3c088b30064638c718e31c278c709e13c96f1a3e18e5c998c7031c63cb5baaa430f0222cc01ed0a541441a13ae12d6ea7d0c4f1e04459c020e8e28e28e28e09e09e28ec0a39839838a3907b1476c51c0a3ce65add4313c7811177010e
def w14 := M3 W V2 8 0x813750c4f1e044558010a784f09e73b827a0f09e83d07b09e02784f9f3750c4c1e0445980332789e8789e87a1ec4f027cfa26861e04455402323c4788f81ec47811e23c4788f11e2f5847c0f81e7379ba86278f0221016600f2a783ca729ca723ca76ea18bc4f088aa803ecf04f04f399c09e09e09e09e09e09e09e09e09e4cb903c13d03d03d03d827804f04f04f04f96b750c84278f0222ee02e53c2784f09e83c27a0f613c04f09f3e6ea109e3c088b3005951c51c51ce5f0a38a3d3013d8278147147147147396c28e28e6cb813cd270a3c48621cae1472f9cc51c0a38a38a38a3cb642dd4313c781117701c7
def u18 := M3 W V2 8 0x1c1a1d2e7016eb5d0c4f1e04459c01af0dc51f9184c3a5c6e789e7186e65d38ac3231882958a97405ba86278f0222cc01fb0f80b750c3c088ab00214f04f04f04f04f04f399c09e09e09e747813c13c13ce2b027827907907907907827907b04f6c13c027827cfa5add4313c7811177019fa384f28e51ca39473a2cc1d8394741ec1d947051e5add43130781116600e4c713c4f61cc761d0f663896c4d0c3c088aa8046cf09e74182784f09e13ce7b04f372c13c2784f277c83cbfb20f09e629907a0f2fbc83c27b39cc02784f09e2f782784f149c13d07a0f9f3750c4f1e0445d807b6784f09e13c2784f39fc5f582784f09e13dbada4313c781116600ca
def q95 := M3 W V2 8 0x14709e51ca3947375cc1d8394741e51d83b28e0a3cb5ba86270f0222cc01c94709e51ca3b0760e51d07b28e0a3cb5ba86278ec222cc016947147009e09e28e09e28e28e28e28e719851c51c51ceb30a38279afe326c28e757851cbb73147028e28e28e28f2d6eb5d0c4f1e0445dc06cf1c63da0c718e31c2784f18e6998639766631c0c718f2d87b750c3c088b30077e2150150e2f0d0c97096c05ba86278f0222ce0125476604f09e7538a3947374c51ca39d4628e51c2793d628e6358c271d3e3a6c51cbff175e2b1c51ca38d8628e51c67304f09e51c52f1472a6c5299bad74313c781117602159ed1384f44e89c27a2709e13c27c81ba86278f0222cc015f8e13c6384f18e74b8bab0c718e31e1edd6ba18781116600b5
def u87 := M3 W V2 8 0xedb070ed702b7c25b156eaf9504f088b38042cc85b757ca82784455801265ac25add5f2909e111560052ecf20f60e56f983b0760f446c1c30760f2d6eaa09e3c088b30062eeb5d504f1e0445580107b1c75b8eab1d263a1c7358e631ca6390c71f8e371c0637dc6c78a1b13e627bc6c58d3f193e31cc62d8c2b18062efc56588cf3214c06f70d8e17ec2e7853b0a6612fc54f8a574b5ba86278f02230c04e347147028e09e09e761813c13c51c51c51cebf0a38a38a39bb604f147890c43aec6c1851cbbb31476c51c0a38a3d125add4313c781117701b5a384f28e51d83b0728e83d947051e5add4293c781116600b4
def B16 := M3 W V2 8 0xefb283b40f5075076d41d41d41d41d68a0e81e81f545076a0e141d41d41d41e5add5f2189e36088bb80a2f038dd6baf90c4f1b04459c0167bcca0ea0ea0ea0e81ea0ea0ea0e7779a8385075075075a283839224d141da83850750750750750796b757ca8278f0222ee0313c0e375aebe5413c78111670059860321dd612d8ab757ca81e04459c01ca5add5f29078111560042ce19cee30670ceb1c338670ce93c338670ce19c33a4f0cea1ea876f943a8750e769833a87a28c76b1c0c718e31d638c70ce31d43d5063cb5babe5413c222ec03ef9c338673b3d0c18e31c63c51bad75f2a09e1116600a1
def u78 := M3 W V2 8 0xce19d8670cf2418e31e00dd5f2189e11166008cce19c33c30638678235d7c862784459801fbc4ca0ea0ea0ea0e81ea0ea0ea0e1a35070a0ea0ea0eb450740f40faa283b5070a0ea0ea0ea0ea0f2d822f90c4f1e0445dc062381c824017c86278f0222ce00b39c339e160ce19c338673c1c19d278670ce19c338670ce61c6398718ea1cf0306750e31dac7031c638c718e19c6398718f2d822f90c4f088bb00e3670ce19e4831c63c1200be4313c222cc00fd9c33a87631c4b608b94313c222cc00e14709e51ca3b0760e83d947051e5b044313c781116600a9
def V97 := M3 W V2 8 0x670ce19ca3f430638c718f146eb657c86278445980287cdc1c3ccc0a3b09bc55babe4313c222ce010b321cdd5f2189e11156004996309bb757c8027844558014bcac79385431054150340d00380e03825b046eaf90c4f1e0445e0034381c0e401babe4313c78111670062e07208d75f2189e3c088b3802ce70670673c7c0ce0ce0ce78d819c19c19e680cec19c0338338338338338638c38638c3c48c31c063863863863cb608dd5f2189e1117701af
def R72 := M3 W V2 8 0x18e31c638c709e31c2798721ec63818f2d944550c3c088b3005f638c718e31c638c709e31c6384f3d1c31d9dd6631c0c718e31e5add5f2007811166010ba38a38a38a38a38278a3a838a38a3a83a838a3a07b147028e28e28f2d6eb410c4f1e0445dc049bd3ca0ea0ea0ea0e81ea0ea0ea0e7a59a838507072449a283a07a07d5141da8385075075075075079bb757c86278f0222ee0313c0e071bad95f2189e3c088b38031430190f4709bc55babe430f0222ce00e5376eaf9003c088ab0021670ce79f83386758e19c3386749e19c338670ce19d2786750f543ceca1d43a87290c19d43d1463b58e0638c718eb1c6386718ea1ea831e6edd5f2189e1117601f7
def R92 := M3 W V2 8 0x1ef650750750750740f5075070d2443ddcd41c283a83a83a83ad24450740f40faa283a83d51a83850750750750796b757c86250f0222ee03690c01c0e431bad75f218943c088b38039638c718e31c6384f09e31d43a8718ea1d07b18e0638c796c497c861e04459803d7dbc2a1882a1ed601a1e760d0edf096c55babe4313c781117800c68c3cdc343b6d0b6eaf90c4f1e04459c01eb43ccc343b5c25add5f2009e3c088b3803de38639ec60c70c70c70c70c76031c31c31cf5f0638278278279eb60c70c704f3d2c18eceef30c7018e18e18e18f2d8ab757c861e0445dc06d71c63c2784f09e13c2784f0c84ee138c718f09e16dd5f218781116600da
def a20 := M3 W V2 8 0xf9b283a83a839f2e40f3e4ca0e1a283a83a83936e40f50750750791103d41da83850750750750796b75ac86278f0222ee03073666eb5dac86278f0222ce00b1a096b75a686278f0222ce00a935e3e3c25add6b1e49e3c088b380354b584b5bad6550f0222ac00a5f0e40f6076073e0cc0e2a303b0382ac0ed81c303b03b03a568460740f40f0c0ec0e556076c0e181d81d81d81e5add431dc9e3c088bb80d74c4600e00e375ae863b93c78111670073a384f28e51d83b0728e83d947051e76dd4313c781116600b4
def a51 := M3 W V2 8 0x1f7650750740f40f5075070d141d41cfb7283a83a83a83b150283a83cd141d03d41da83850750750750796b756686278f0222ee0331a061c6eb5d6686278f0222ce00c18e31c6384f50ea1c63a0f631c0c796b7598861e04459802cfebc81e81e81e81e81e81e81e0ab40f081e81e81e9540f072058aa07a07a0795503da07840f40f40f40f40f40f9f3757c86278f0222ee0363c0e071bada5f2189e3c088b380314304c150c405206801c070a40701c12d90b757c86278f0222f00195f26414c415013ee3e8c0e0380e0381a096b757c863c93c781117800d5f8f4504b5babe5521878111670064
def Q22 := M3 W V2 8 0x19c33867619c33867317d0c18e31c63c5202dd5f2189e1116600c5c1cfd71fa630720f20f30730730735ec60e60e1a183983983c8841e60ecc1db307060e60f4396b750c4f1e0445dc05baa0d04b5badc4313c7811167005ed7743050dbad74313c78111670064fcb0a8a0e81e81ea0ea0e1a35070a0ea0ea0ea0eb491141d41d41ce8a0e81e81f546a0e141d41d41d41e5add5da189e3c088bb80ccc600e07038dd6baed0c4f1e04459c01c68e28e28e7e1851c13c51c13c51d8a381471471473d7c60e60e28ec83d8a3814714714796ca1ba86278f0222ee02cb4744eca3a2744e51da2728e51e46dd4313c781116600a9
def U53 := M3 W V2 8 0x3fec7fb8fef2839fb65073f3ca0e7e3941cfbf2079f6640f3eac7d3941cf9f2839f165075073dfc7b98f67283a83b3d5c103d41c9ff2839687a98f432839687978f231e2e3c3ca0e77f903c953bdc773941cb4507642d80dfe1b2ca0e31b941c623207a07a838a865075072d141cb496b757c86278f02230e078350c4a10a40d0038520380e038c5125add5f2189e3c088bc005f7e98fcb1882a1ef63fcc01c0d01c070340704b5bad75f2189e3c088bc00724311804b61edd5f21878111670063a87dd8feb0a8262187cd8f870687f398a809fb0387938f1b1df6070fe31fbe0d01c3bcc7718345110c18cc30f853f0681a375aebe4313c781117701d486499bad74313c781116700548c87b75aebe430f0222ce00a7c0e405babe4313c78111670059
def x75 := M3 W V2 8 0x63863a0360c71d031d017063a0260c71d031c31c31c31c13d0070278638278638e890e801831d21c61c61c31c61da43b3d5c061d21c31d90be018e18e18e2b3831c740c70c704f04f18718796b75a0be4313c2230e054d8e18e18e18e18e09e18e09edc48031c31c31c31dbad7682f90c4f088bb807563863863b0c70c704f04f4876c61c61da438618e031c31e5add66af90c4f088bb808263863863a01e0c704f0c704f04f402cd9438618e031c31e5b2c6eaf90c4f088bb808263a276d13818f2b6eaf90c4f088b3003a6384f6d438631c4b5babe4193c222cc00f53c13c13c13c13c13c13db40f0c13c027827827cf9bad05f2189e1117700e59e09e09ed41d41d68a0e09ea0ea0ea0eda8386a0ea0ed41c283a83cb5babe431e09e111770124
def O72 := M3 W V2 8 0x31c27b8a490dab0c718edd6baf9004f088b30047cf09e13dc160a6d1984f013c27cf5babe4013c222cc01558e18e18e18f2c0c70c740cc18e18e18e09e09e09e061d885224365cc31c063863cb643155f2189e111770151c718e13c2798750ea1cd93318e25afd5f2189e1116600acc1cc1d02b283a83983a83907a04e20f30720f507507307307408c60ed83076a0e6c78c1d41ca031838e860e3a183968a0e77f8c1c555072d0c1d90c6060e60ea0ea0e41e41e60e2a38c1cc1c743071d25add5f2189e43088c38164e0e41ed86e4420f3073073073bec60e41e60e60e60e60e60edd6baf90c4f218445dc04360f20f6c340f20f20f20f20f40f20f20f641e083c83c83c83e7cdd5f2189e43088bb8087e0e41ecc1c35073076141cc1cc1cc1e68cc1c183983cb5babe43128861117700f7
def m86 := M3 W V2 8 0x13c2784f09e13da320a6e382784f09f106eaf90c4f088b3005d63863863a0ae0c70c70c70c70c7414c18e09e18ed885224370cc31c063863863cb62add5f2009e11177014bc718e13c63b8a490dbf0c718f0b6eaf9004f088b30052e38c718e13c63b8a49096f318e063cb5bab94013c222cc016d3c13c13c13d04b027827827804f04f04f04f04f2a827827827a06604f04f04f702c0a6dd883c83c83c83d827804f04f04f04f04f96b757c864013c222ee03d93c2784f705829b6e613c04f09f3e6eaf9004f088b3005563a08618e81f8638c718e31c27a07609e31c93704f18e13cc398718e61d8c73dac7ad8dfb1b6630e43c63b21ac0638c71b3c31c6384f09e61cc3cb5babe4013c222ec04258e31c2784f30f14921b5e631db18e2892d5f2009e1116600b9
def B70 := M3 W V2 8 0xc718e13c2798750ea1cdd7318e25b125f2189e1116600acc70c70c79a063863827827a07e0c704f6c429121ba60c70c70c70c78ab75aebe4313c222ee024f8e18e18e839831c31c31c13c31c13c13d053063b6214890c6730c7018e18e18f2d8ab757286278445dc052f1c638c709e31da3249a831c63c2dbab94313c222cc01539c19c19c19d80670670670670679a033833833833833833863a43863a43b0c7018e18e18e18f2d6eaf97286278445dc05ef386738e19c338673c1c19c3394f0ce19c338670ce19cc38c730e31d4384560cea1c63b38e0638c718e31c338c730e31e5add5ca189e1117601c2c70c70c70c70c79a063b009e18e09e30ec1439439ebe618e031e5b288aaf90c4f088bb808ccf04f04f417c09e09e09e09e09f1504f04f04f04f412c09ed881605372cc13c027827827827cfa2add5f2189e111770177
def Q55 := M3 W V2 8 0x31c6384f09ea1d439c0e631c4b624be43138222cc01438e18e18e18e18e18e09e18e90e90ed863a43a43d51a438618e031c31c31e5add67af90c4f088bb809d638e818e849908f21160c7420c18e83d831c31c31d013063a0ee41bc835831d067063827a0c604f0c71d013d05b209e411c18e81b813c31c13c61c61c61db018e7b98f671c0637dc30e21e18ec86f00c715cc18e3a0638638da60c70c704f04f18718796c55babe4313c2230e06c58e18e031c31c31d07f0638638638638638278278278278638c38c38c38c3b8522437ccc31c063863863cb616dd5f2189e111770199c70c70c70c70c741cc18e18e09e09e82b813c31db10a4486f7831c31c31c31e2b0b6eaf90c4f088bb80a2e3a10e18e7418e31c638c709e9c09e31d5813c6384f30e61c63987631cf6f1ec637fc6f58c390f18e31cb831c63ad0638c709e13cc398785b757c86278445d807e71c6384f09e61e2924379c31c63c4a16be4313c222cc015b8e18e83f831c31c063863863863827827827827a0861876214890ddb30c76c31c063d125b155f2189e11177015d
def I71 := M3 W V2 8 0xc70c70c742ec18e18e18e031c31c31e6818e18e09e18e09e09e85b831c13c31c61c61e6818ec61c429121c4e618e031c31c31c31e5b126eaf90c4f088bb80f6e38c709e31da3249a831c63c2dbabe4313c222cc013d8e31c278c7714921c46631c0c796b757c7e2784459802af0750720f20f30760c1d41d41ce1b183a83a83907a83b307060e60e60f2d892f90c4f250445dc04c31c63a10e18e31c638c742ac13d0a704f18e13d0a30c750e61cc38c730e84f863a873ddc71d8e1718750e31d91a6031c638c718e13c2798730f2d892f90c4f088bb0105e384f09e61d43a87381cc63896c497086278445980286784f09e43d07a0f384cc27809f3e892f90c4f088b30055e38c718e13cc3c524870798c7031e5b125f1f89e1116600b3
def w52 := M3 W V2 8 0xce0ce0ce86d819c19c780ce0ce0ce746c0338338338338638c3863c48c31c063863863cb63cdd5f2189e111770164cec33a2718f1c6eaf90c4f088b30036d0e50e50e50e50e50e90e90e5520f650e90e50eda438487650e0a1ca1ca1e5add5f2690c4f088bb809e671c70671c70670671c70671c70672c72c7433c0ce58e0ce0ce0ce0ce38e0ce29e0ce29e0ce0ce0ce0ce0ce30f1a3030e30e30e50e721819ca1e250c7638ec31d8e380c70c70c70c70670c71878d031e732d6eaf90c4f088c38164670ce71c33ac70ce19c3386729e19c338670ce19c339879a18730e61d4384560cea1e4a31d9c7031c638c718e19c639879a0c796b757886278445d8076707307431ca0ea0e60ea0e41e861883cc1c83d41d41cc1c7460c1cc1d023183a839efe38fc71b8c1c5550730742fc85990af1838e8a0e84d941cb420f15541c99b183b235c0c1cc1d41d41c83c83cc1cc1c74307044c60e3a4b5babe4313c9411187030ec1c83cc1cc1d83ded221c66307307307060e60e60e85d8c1c340d083c83cc1cc1cc1cc1cc1dbad75f2189e4a088bb80bac1e41ec107a07a079c5620f20f20f429c41e81e81e41e41ec83c107907907907cf9babe4313c9411177014b
def C23 := M3 W V2 8 0xce19c338670ce31c9af21f6631c0c718f2d6eaf8f242088b30062cb584b5babe52108222ac00a58e31c6384f09ea1d43a8750e481907b18e063cb614be43108222cc01b19c19d0ef033a27833833833a1ce06744f067067067067689e019d13d13d0e3033a27833a1be06744f06750704f5075075073e2c0cea0ea0e86b911cb4447689e013d11d11d11d13c19d11d11d13d11d13d41d11e5add5f218ee4f088c381756706706706760ce019c19c780ce0ce0ce875819cf870c81a027827827827827b75aebe431dc9e111770147cec33a2718f1d6eaf90c4f088b30036e706706760ce019c19db00ce0ce745075076a0e141d41e5add59a18ee4f088bb8080670ce71c338670ce19c3394f0ce19c338670ce19cc398730e61d439f060cea1c63b38e0638c718e31c338c730e31e76dd5f2189e1117601b3
def p83 := M3 W V2 8 0x446ca0e81e889941d41d41c3450750750750726dc81ec283a83a83ad141c3491110f283a83a83a83845640f40faa283b5070a0ea0ea0ea0ea0f2d6eaf90c4f210445dc08566cc03888ba481c6eb5d7c8627908222ce010b3212dd5f2189e1115600499af0076b84b5babe3c93c84111670070c718e13c2798750ea1c903318e25b0a5f2189e1116600acce19d1070670ceb1c338670ce93c338670ce87f83386749e19d27a8718e87b9438c750e4db833a4f50e31dac7031c638c758e31c3394750e51e5add5f2188411176020cce19c3386718e88189b306718e31c63b75aebe43108222cc017f3212dd5f21884111560049
def L53 := M3 W V2 8 0xce19ca78670ce19c3386729e19ca78670ce19c3386721e13c8784f41e72783390f18eca7818e31c638c70ce53c6390f18f3c6eaf90c4f088bb00e4e706706706706706760ce0ce0ce0ce18e90e90ec31c063863863cb5bad45f2189e11177011ba1ca1ca1ca1ca1ca1ca1c1c8922a41e50e8918a1c83c83c97f143b3e8d121c9620f61943828728728728796b757caa4313c222ee033f9c19d12f033a63833a63833a63833a2560670674c706706706744f067067067449c0ced13c033a43863a43833a63a43d2888f910b063a439f3e06744f4870c7698e031c31c19d31c31d31c31d31c31c19c51d21c51e5add6b2f90c4f088c3817b6706706706706706706760ce019e0c446c8838f9b033863863833863863b75aed65f2189e111770137ce0ce0ce0ce0cec19c19c19c19c19c19c19c31ca43e5cc31c063863863863cb5bad35f2189e111770140ce0ce0cec19c19dc1888990ff1f26448cc31c063833863cb5bad65f1e49e111770104ed7007c784b5bad65f2a89e111670070
def Y89 := M3 W V2 8 0x19c3394f0ce19c338670ce19c338670ce43c2790f09e83ce6706721e31d94f031c638c718e19ca78c721e31e7cdd5f2109e11176019dce38e0ce38e38e8ab819c19c71c71e780ce0ce0ce38e0cf1a1688a9819c19c19c53c19c19d8a780670670671870671c71878d114f22960c740dc30e18e7d58e63033887863b1c700ce38e18e38e18e38e18e18e18e0ce28e30e28f2d90b757c862784461c0c8b386738e19c338670ce19d338670ce19d8670ce19d138c744e89d139cbe0ce89c338c738e31c63a2744e19ca398744f1f6eaf90c4f088bb00dde70ce71c338670ce19c3394f0ce19c338670ce19cc38c730e31d439cae0cea1c63b38e0638c718e31c338c730e31e5add5d2189e1117601b3c1c83d983983983b060e60ea0ea0e72d8c1d41cc1cc1cc1cc1d033183983a83a839cae307507660e0c1cc1cc1cc1e5add5f2189e47088bb80dee70ce71c338670ce19c3394f0ce19c33b0ce19c3398718e4998c38c750e8a3833a8718ece3818e31c638c70ce51cc394796b757c86238445d807168e13d94728e51c8ff30760e51d07b28e0a3cb5ba86238e4222cc01a39c93c19c93c19c19c19c19c19c93c19c93c19d9278067449c0ce0ce49e49e89f819c93c19d13b0339278339078279078279f4e394c0ce41e503883d13712396848ec93c123923927827923833927923923927923927907923cb5babe431e49e111870311
def s58 := M3 W V2 8 0x670ce19c3386729e19c3394f0ce19c3384f21e43ca384f3ebc74183390f18e31ca78c718e53c638c70ce53c6390f18edd6d2f90c4f088bb00de6706706745dc0ced806706704f10f04f20f618e031c31c19e7d286eaf90c4f088bb808667619d138c70cf256eaf90c4f088b3003c670676c033833833833833a07827a07b0c7018e18e18e0cf3e6eaf96686278445dc04260f20f6083d03d03ce7b107907907a2d620f40f40f20f20f641e083c83c83c83e7cdd5f2189e4c088bb80a5cf09e13c87a0f41e73b984f013e7d135f2189e1116600abc398750ea1d43c8711e83c47c0f39cca1d0798730e61cc3a876a3c18741e61cc3a8f30ea3cc3c8f30ea1d47a8f17fc61d07d14c3b757c8627844202ec03c79c19c93c19c19c19c19c19c93c93d15f033833927833833833927833927833a27833a27833907827907827a079cd606720f06724f20f266c48ec93c123923a23923833923927833927923927907923cb5babe432109e1118702c5
def j34 := M3 W V2 8 0xce0ce8cd819c19d197033b6019cb40671d019d173033833833833833a1ce06725419c550674870c74870c74873efc18e8c9921ceff033a43863b21cc031c31c31c6430638638e818e5a033863a43863cb5babe59a189e1118702c8d860ce0ce0ce0ce0ce0ce0ce7dd831cefb063863863863863b75aebe59a189e111770110ced80676019c19ce80ce0ce0ce18e90ec31c063863cb5babb59a189e1117700f4c70c70c70c70c7618e18e18f3404f0c7487690e90e7db986380c70c796b7598be4313c222ee02579c53c19c53c19c53c19c53c19c93c19c93c19c93c19c93c19c19c19c53c53d15f0338338338338338a7887a31606714f10f430c09e21e09e41e749819c43c31d8a7b0c7629e031c31c31c31c19c53c31c43c31e7d2d6eaf90c4f088c3817341e41ea0ec283a83a839d1e20f5075075a283907907a30e50750750720f5076a0e141d41d41e5add5f2189e4c088bb80bc638c709e13cc3a8750e74598c712d89af90c4f088b3005653ca7a2fe49e93d17b22e629e53d27a4f29e8b79063204e401c7d98e8714f282c53da2ce053ca7a4f49e53c60314f164c53e7cdd5f2189e1118601cf
def H31 := M3 W V2 8 0xc38c38c38c38c3b1874874873a0878c3a438c3b690e121d8c3818718718796b759cbe4313c222ee02779c7406746dc8d991af033833a3560670670676c033a2f60670671d019d1a70338338338338338c3863a026187468c18e833861c31ca1cfc7033943863b21dc031c64b0638e818e18e18e18e0ce18e30e18f2d943757c862784461c0b5f3833833833833833833833b0670670670670671871870c7287618e031c31e5b236eaf90c4f088bb809fe76c0338338338638c3863943863863863ca246dd5f2189e1117700d3ce19ce819c338670cec33a70338670ce19c33a2744e31d13a2744e7e1833a2718e31cb831c638c718e19c6398744f236eaf90c4f088bb00daec0338338338338638c3863c4818e18e18e18f286eb5d7c86278445dc03873b06706760ce0ce0ce5506706706706706740f20f20f20f609e019c13c13e5add5f219044f088bb809fe0ec83cc1cc1d86a0ea0e60e60e60e60f3430730750750708ac60ea0ecc1c183983983cb5babe4313c92111770163
def J77 := M3 W V2 8 0xce19d1db0670ceb1c338670ce93c338670ce19c33a4f0ceb1d438c7474ca1c63a8735ec19d438c76b1c0c718e31d638c70ce31d438c796b757c86268445d807cb38670ce31d1d71aee18e31c63b75aebe43134222cc0153321cdd5f2189a111560049c718e31c2784f50ea1d43a87312cc63818f2d8a2f90c4d088b30066e7067472c0ce98ec033833a32e067471c0ce98e0ce89e0ce0ce0ce0ce98e0ce0ce89e0ce98e0ce90e18e90e18e90e7e7921d1bf063a63833a43863b4c7018e18e18e18e98e18e98e18e98e0ce18e90e18f2d6eaf976862784461c0b473833b00ce0ce019c19c19d1c30338338338338338339f9619031c31c31c31c31c31dbad75f2ed0c4f088bb80ade7067067470c0ce0ce019c19c19ce8d80670670670670c71870c789186380c70c70c796c9dbabe4313c222ee02bd9d86744e31e46dd5f2189e11166006d
def L65 := M3 W V2 8 0x3801324d0f6eaf90c4f088b3802fe72c706747dc0ce0ce8f9819cb1d80670670672c706724f06724f06706706706706724f0672c72879511eb23be0672c72870c72870c72873f6c0ce50e18ecb1d863b2c7018e18e18e58e18e0ce18e50e18f4396b757c862784461c0b5738338338338339d019d860ce0ce0ce0ce0ce0ce0ce0ce18e521fae618e031c31c31c31e5add6e2f90c4f088bb80b3e706760ce0ce0ce0ce0ce0cf0623ce476c8f78fd330c7018e18e18f436eb5d7c86278445dc0497cdc013050e1edd5f2189e11167006a8f3941d03d41d41d85070d141d41d41d41cd7b207a83a83a83ad141c349111e3283a83a83a83845640f5076a0e141d41d41d41d41e5add5f2189e4d088bb80f8ebb81e6e92375aebe4313c9a111670073c718e13c2798750ea1cc4b318e25b145f2189e1116600ac
def v70 := M3 W V2 8 0x338e38e3806747cc0ce8e5819c19c19d21b0338e38338a78338a78338e38338338a78338e38338338338e38c3a18e0c7187187485c18e38e18e7fb8eb7033887863b1c7018e18e38e18e38e18e38e18e18e0ce18e30e18f2d6eb5d7c862784461c0c133833833a38606706706706761833833833833833863943943b0c7018e18e18f2d933757c86278445dc05230e30e30e85d861c61c61c61d1ef0c3c480e4d043c61c43c61c61d867f9a243acc21ec61c0c38c38c38c3cb61edd5f2189e11177019e8d5919b241e38e71d7853ca7a40e38e89790ef20f640ac9018e3a0363fbc7558a7942638e71c6d71c738e33b86530c4e29e53c5971c76eb5d7c862784461807cb3833b6c033833833833833863a41647fc7f5831c31c31c31c31e4cdd6baf90c4f088bb808df039246eb5d7c8627920222ce00c59c3394f0ce19c338670ce19d8670ce19d1384f44e89d139d4e0ce89c3394729e51ca3a2744e19ca794721e89e40dd5f2189e1117601a5c38c38c3c480e4d11ff0c38878c3887b6c1fce890ea30878c38c38c38c38c3c3dbad75f2189e111770144
def k42 := M3 W V2 8 0x50e11e50e50f6428708f60728740f28728708f08f287287037cc0ec0eca1db6db72d6ea18cc3c138445dc054646e487c90991fb239e46ec8cf918f2306458c8ad9143226643cc86990cb212e40bc80f8fff1d96288c50b88db321ec070b0db6195c31586130ba6166c261a5add5f2189e111960236ce38e38e019c71c19e342d12330338338338338338e38338a78a7a45e06714f06706706714f0670670671c71878d122b244e0671870c7420c30e18e7fd8ec7033887863b1c7618ec71c0638e38638638638338638c3863d125add5f2189e111870304ce19ce38670ce19c3386729e19c338670ce19c3398718e61c63a873aec19d438c7671c0c718e31c6386718e61c63cb5babd4313c222ec03679c339c70ce19c338670ce53c338670ce19c3386730e31cc38c750e761833a8718ece3818e31c638c70ce31cc38c796b757c85278445d806cf0720f30730730760c1cc1d41d41cebf183a83983983983983a0fe3073075075073aec60ea0ecc1c183983983983cb5babe4313c9c1117701bace19ce38670ce19c3386729e19c338670ce19c3398718e84f8c38c750e911833a8718ece3818e31c638c70ce31cc38c796b757c86270445d8070a8e13ca394728e703983b0728e83d947051e5add43138761116600ce
def e16 := M3 W V2 8 0xc398730ea1cc3c8730ec1cc3d07496ca1e8398770e61dc3987b0e61ec398751ea1d4798770ec1d257187661d987661da87661db07661db757c912789c222ec03ef43e0750f03d43a8711e23d43a8750e929b03e076db6a1db6dba91278f04e11166010584f09e13a4a684ec1d83a49e84f09e13c2784edc276c1c3757c9127860222cc01f78789d8761d24b44f13b6d870dd488f030111550099ce33a4f13c4e9259dabe4893c222aa00ef9ccf2793bb5223c088a20029607207981cc0e9218c0e607303a81d40e72181c81e607303a81d40e91f8c0e607303a81d40e40f207981cc0e0718c0e6071d0c0ecc0edb6db660772d6eaf90c662789c22310045581d81d03d81e81e81dc8c0ec0ec0ec0f40f40e81e81ec0ec0e746076076072e303b6db6db03b6d81db757c863193c4e111770191
def F48 := M3 W V2 8 0x141f01d41e03d41d41c43c43d41d41d41d273603e03b6db5076db50750710f10f496ca0f80f80e93d941d41c22b3750c4f1e09c220c17701b5c1e07b07c0ec1d83b0721e43f03e0760ec1d83a4de6db6db076dba862e93c4e11166011084784784749cd08ec0ec0e935a11e11e11e11e11db8476c0e181e11e11e11e11d257423c23c23821e6eaf90c4f0c044182ee031f83c4760ec1d26744788edb60e183c4788f11d25344788e937a23c47cc6ea18781808830598049f0f13b0ec3a4c689e276db0e1ba862e860222aa01338e31d23c4788e9338638c718e31c63a49e48eed5f2189e11060b3006b6398f23c8e6398e6398e925a4791d2633b50c3c0883055402e7399e4f2776a18ba111440052
def a29 := M3 W V2 8 0x3b5d2a81e04451400e25aed4e0f02228a00738e18e18e18e18e18e09e18e90e90ec31d21d21ea8d21c30c7018e18e18f2d6eb0d7c86278445dc04de0f20f20f5075075075074a3c41e41e41e945941d41d41da8385076a0e25add5f2189e14088bb8099c788f11ec1c47a0f11e23d2873076c1c360e25add430f0281116600d3c718e13c2798750ea1d287318e25ae55f2189e1116600acc713c4f61cc761d0f663896b950c3c088aa8046e0e60e60ea0e60f20e60ec0e60f40e93f941e81cc1dc1cc1dc1cc1ec1cc1ec1cc1d43d41d43cc1dc1d81d277183b307660ecc1da83b3076c0ecc1d983b83983b83983d83983a83a87a87a4be307607b10c1cc1dc1dc1c2573757c862789c220c187030b
def t87 := M3 W V2 8 0x6398e27a55e31e512bb331c18f2d769e87811155009f96bb5403c088a2801ccacc87a55ea461d0f61db0e1879bbb50c3c088aa805076bad0c3c088a2801c4ddda7a1e04451400e71c4f13d8743d98e25b06430f0222aa00f38e2789ec3a1ecc712d76a186e11155007994f90f4a6cc3b0f48c3b61c30f2d76aa0781115500a0
def B66 := M3 W V2 8 0xc718e31c279878a4912bf318e063cb5dabe3d13c222cc01678e31c2784f50ea1d2a7318e25aed5f2188a1116600a1c718e31c638c709e13c63a8750e31d43a0f631c0c718f2d76af90c3c088b3007ad1c2784f28e51ca394728ec1d8394760e83d947051ca3cb5da86278f0222cc01ed8e63a59613d2c309e6389e95f9874adcc398e9559874a9c87a54661cc76933818e6389e27b0ec3cb5da861e04459405cf1c4f13cc7944b1c94f8c731ddae9430f0222aa01330576a18781114500399e27a1e27a1e87b13c09f3e76a187811155008c
def o86 := M3 W V2 8 0x231312fb096bb5baa81e04455801925add4e0f02228a007383a83907907983983a83a83a5e630750750720f507660e1983b30712d76af90c4f0c0445dc049f0e23c47b0730ec1d0788f60ec1d83b30e1b30e25aed430f0301116600dec718e9758638c718e31d2e704f4b8c13c6384f4b7c31d4398730e31cc3a5b618ea1d2d725a64b3c61d438c7693580c718e31c6384f09e61cc3cb5dabe4313c222ec04178e31c2784f30f1492259618e31ddae95f2189e1116600adc709e13cc3a8750e95398c712d76ad10c4f088b30050cf09e13c87a0f41e961984f013e7ced5f2189e1116600ab
def k69 := M3 W V2 8 0x19c338670ce49d190c4c4c31c93bb5aebe4313c222cc01598e31c278c771492261e631c0c796b757c7a2784459802af1c63da0c718e31d31304f09e13d30f0c709e983863c50639912ff318e0638c718f2d76b750c3c088b300a5e719c6789e2789c6776b5d0c3c088aa803e6398e2798e9818c74c2ccc7063cb5ba7a1e04455402865add500f02228a0073189898184dddadd430f0222ac00c9376e9e878111450039
def v47 := M3 W V2 8 0x4cec83e8883d83a60ea2256e60ec1d83b60e1b076d8389bb750c3c0c04459803d6323186eb650c3c0c04455801630e23d83a0f30e61d2ab30760ecc386cc3896c110c3c0c044598033265e41ec1d83d112ff5112a330760ec1db070d83b6c1c4b5baa81e060222cc01eb1918c375aea81e060222ac00b132720f60ec1c69444aacc1d83b07a220f60ed83860ec1e5add43100781116600f9e46375ae86200f0222ac009f8e18e18e02f831c31c31d31f063863863cd031c31c13c31c13c13d31b0638278638c38c3cd031d8c38852244c5cc31c063863863863cb5dadd5f2189e1117701f9
def r17 := M3 W V2 8 0x183907983a83983b3070d41cc1cc1e68cc1c3307660e25add5f2188618088bb807d4d5ca0ea0ea0ea0e81ea0ea0ea0ea0eb491141d03d03ea81a48896b9a838507507507507aa35070a0ea0ed41da83896b757c861e060222ee037da0d0390c10c0dd6baf90c3c0c04459c01ee8708f28728728728728760760728740f2872874b4c50e11ec0ec0ec0eca1c3287650ed943896b750c4f1e060222ee02eb8730e9a5847a68611e61c47b074cfcc1cc3a66e60e83d33330730e98b92f3259e30e23d83a51e60e9959839876939818730e23c47b076c1cc3b042c25add430f030111760221c388f30e9a3932f18730e9898c3987b411e9938c39876cc386eb5d0c3c0c044598041a3231880b750c3c0c04455801623d0788f41e23c47a58611e83d88f023db11e27cdd430f0301116600d6
def u29 := M3 W V2 8 0x91c13c91c91c91c91c91c13c91c91d81d81c91d03d9238648e091dcb5ba863a93c78111770124c0e40f303981d40ea074ddc607303981d40ea07207903cc0e6071d0c0e6074dcc607503a81c81ea0766076db6db66076cc0ee5add5f2189e270c044620079b0710f60730740f30730710f10f6076073073074dbcc0ec0ecc1db6db6cc1dcb5ba861e09c30111770142c38c3847847983a83a83a6de18718718718708f08f307307630edb6db6e5aed5f2189e27088bb809ae1c4788f60e61d83a0f30e61c4788f60ec1d9876db6dcb5da861e09c222cc01e583983a6ce50750730750720f4d8c41e60e41ea0ea0e60e3a183983983a6be3075074d6c9a9934f1838aaa0e60e99192f725de3071d141d29728396841e2aa83a526307693b8183983a83a83907907983b3071d0c1d822612d6eaf90c4f0c04461c0c1f0720f3073074d5d2226963073073074c7c60e60e60e02f8c1c340d083c83cc1cc1d983b3070dd6baf90c4f0c0445dc05e20f20f20f40f40f4d0c41e41e41e971883d03d03c83c83d907820f641ec83c4f9babe4313c30111770142
def S72 := M3 W V2 8 0xc718e13c2798750ea1d39b318e25aff5f2189e1116600acc713c4f61cc761d0f663896bfd0c3c088aa8046d0e50e51e50e90e11e11e50e51e51e9c98a1ca1ca1ca3ca1d21ca1c83c23c83c23d03d38f143907943947943947943a47a43a47943947907a526287651e0a1ca1d21ca1ca1d943947907943943b28f12d6eaf90c4f0d84461c0b171c6398f18e31c638c718e43c4790f11e83d38b18730e61d4398721e31d98f031c638c718e43c63987663c4f9babe2786c222ec03331e11e11e9c5823c23c23c23d03c23d03c23c23c23c23c23d28f207a07b08f0c23c23d847896b750c4f1e06c222ee02e11e23c47a0f11e23d07b11e047b11e27cdd278f0361116600b9a38a39a38a38a38a38a38a3927923923923923a238a39a38a39a38a39a38a39a38a39a38a3aa3aa3a70614734724724f147307990c1cc1cc1d41d37f123a83c8a28ecd1c0a38a38a38a39238a38a3b347060f320a3b96b757c863a93c2230e05ef9c339c70ce33c338670ce19da38670ce19c338670ce61e6861cc386760f1530ec1c22b0c7671c0c718e19c6394718e61e6831e5add4319c9e1117601d9
def d23 := M3 W V2 8 0x4eec81ec0e32303b03b03b928460740f40fb20a8c0e81ec0ec0ec303b03b039d181db0386076c0ed81c4b5ba86278f03a111770197c8340e150070375ae86278f03a11167007cce0ce0ce17d819c19c780ce0ce0ce746c0338338338338638c3863c48c31c063863863cb5e2dd5f2189e111770164c1c83cc1cc1cc1cc1cc1d41d41ce860ea0e60eda838507660e0c1cc1cc1e5add5f218de4f088bb809ce706724f06706706706706724f24f171c0ce49e0ce49e0ce49e0ce89e0ce89e0ce49e0ce49e0ce0ce0ce0ce0ce41e09e41e09e81e9d5819c93c83d3a7033907863b24f018e18e18e18e18ec93c033927863b20f0c796b757c974313c2230e05e53c13c13c5c3027827827827827827827827827827a74604f40f04f40f40f40f609e1827804f609f2d6ea5d0c4f1e0445dc061e0f20f5075075075074e8c41ea0ea0eb450720f20f4e7ca0ea0ea0e41ea0ed41c283a83a83cb5babe4313c68111770172c388f60e61d0798730e61cc3a73660ec1d987061e5add430f0681116600e4
def Y53 := M3 W V2 8 0x26415babe43100222ac00938e31c6384f09ea1d43a8750e95598c7031e5b065f218801116600cd9e9941d41d41d3cf207a83a07a83868a0ea0ea0e995941d41d41e4440f5076a0e1a83850750796b759286278f0222ee02f732706eb5d9286278f0222ce00b9a096b758a86278f0222ce00a9871874f1c30eb0e30e30e30e9e1861d23d21c61c23c61d61d21c61d41c61d41c61d41d3bf243a838c3a76e18758748748f1875875074ecc30eb0e30ed61c0c38c38c3b1875874871875071871876b0e25add5f2189e1d088c3816561c61c61c23c61d3bb0c38c38f061c61c61c2fb0c38478c38c830e30e30ec61d8c386eb5d7c8627874222ee02b5871871871875076c0c38c39d061c61d8c38630ec61c4b5bab34313c3a1117700f9
def C42 := M3 W V2 8 0xc70c70c70c70c71470c714704f0c78513f327c64f4c18e18ec31c063b6eb5d92be4313c222ee025f9c19c19c19c19d8338338338338338338338639489e7986380c70c70c70c796b758abe4313c222ee02813f3283a07a83a83a83868a0ea0ea0ea0e995903d41d41d41d68a0e1a4889f5941d41d41d41c22b207a83b5070a0ea0ea0ea0ea0f2d6eaf90c4f200445dc07ae64e0e27de92375aebe4313c8011167007a99056eaf90c4f088ab0024e38c709e13cc3a8750e95598c712d832f90c4f088b30056670ce9f183386758e19c3386749e19c338670ce19d2786758ea1c63a7b650e31d43a6560cea1c63b58e0638c718eb1c6386718ea1c63cb5babe43100222ec03e59c3386718e9ef93270c718e31dbad75f218801116600a9
def z39 := M3 W V2 8 0x188541a096b750c6a278f0222ce00d19c19c19c19c19c19d833833833833863a43a43b0c7018e18e18f2d6eb197c86278445dc046f0730720f307307307307307307072449a183907983b504d22281e20f660e0c1cc1cc1cc1e5add5f218e44f088bb80b7cb5babe431c87811167004ba394709e51ca394709ea058a3a80e651c14728f2d6ea18e43c088b3006ecddba86390f0222ac00852d6eaa0e43c088ab002163863a7fe0c74c70c74c70c74c70c74fec18e18e98e18e18e18e89e28e18e28e18e98e28e89e18e88e89e18e90e18e90e18e98e90f4a27ee4f9c18e90e9eb851d21c31da6380c70c70c7698e031d31c31d8a3863a43863cb5bac95f2189e111870303
def D49 := M3 W V2 8 0x62132886450ec64025af56eaa09e3c088b380465948a1b8096c55eaa81e04455801965af5520f02228a00738738718738718718718718718728f28718738728718708f18730718730718750bca158a1c83c61d41b0c39c39439478c39c3983a82e187387187670e061d8c39c38c38c39438c39838c38c3b38712d6eaf90c4f1084461c0aef20c8321882a282607034025add5f2189e3c108445e002b28728708f28728728708f509c50ea11823ca1ca1ca1d40f143a83e287650e1943943b28712d6ea189e3c108445dc05b2816026edd4313c7821088b3802fd01c04b5baa8278f04211167005f
def l97 := M3 W V2 8 0xa384f28e51d83b0728e83d947051e5add3e13c781116600b4a384f28e51ca3818e60ec1ca3a0f28ec1d947051e5add43114781116600e4c718f5831c638c718e06382784f09ea2986384f512c31e28a1d98c7031db18e25b157aa1878111660140c731c4f31c4f511c63ca286e6638663896bd5003c088aa805ce21328864512c64626ef56ea189e3c088b380465948a23989bc55ea861e04455801971377aa007811145003ea384f28e51d83b0728e83d947051e5add4313c6e1116600b4
def b11 := M3 W V2 8 0xc718e71c638c718e31c6394f28e31ca38c748e31cc38c730e31d43a8be28ea1c63b38e0638c718e31ca38c730e31e5add5f1f09e1117601b4c1c83cc1cc1cc1d8307307507507516c60ea0e60e60e60e60e0658c1cc1d41d41d443183a83b307060e60e60e60f2d6eaf90c4f228445dc06eb386738e19c338670ce19ca78670ce19c338670ce61c63a5b630e31d43a8e60cea1c63b38e0638c718e31c338c730e31e5add5f2188a1117601c2a384f28e51ca3a54e60ec1ca3a0f651c14796b750c451b844598033b1c31e5818e18e18e18e065831c31c31c13c13c13d46b0638278c3b10a448a2b986380c76c31c4b62af55f2189e11177017ec718e31c278c709e61e2924514cc638631c4b5eabe4013c222cc019f4413054312842903401a068520681a012d7ab757c86278f0222f001a94714714710cc28e28e5c04f14704f04f517c09e28e28e28e28ea2d851c51d457027a89e147890c4510c28ea1f98a38628e051d8a3cb5eadd4313c781117701f1
def K93 := M3 W V2 8 0x28e13ca394760ec1ca3b0741eca3828f2d73a189e3c088b3005fd1c2794728ec1d8394741eca3828f2d6ea509e3c088b3005a40f207903d40ea07503a81d493103d8503a81d64503903c81ea47940ea07503903c81ea07503903c81ea075038aaa07503a81cb4503a81d2933503b6db6db503b6a076d40ee5add5f2189e301384462009f61e21e21ec0e21e81ec0ec0e21e21ea45981c43c43c43c43d81d81d81d81d81d28f36076db6db6076e5add430f06027088bb80c7e1c61c23c23cc1d41d41d48b0c38c38c38c3847847983983b1876db6db72d7eaf90c4f138445dc04d70e23c47b0730ec1d0798730e23c47b0760ecc3b6db6e5afd430f04e1116600f2c71c70c71c71c7113c18e18e38e38e7c0c70c70c71c70c78d0b4520c18e18e18e29e28e18e38e28e29e29ea3f831c51c53c31c91c31c61c31c71c61e3451eca3b831d46f0c3863a8ce518c28e21e18ec71c063b1c7018e38e18ec31c31c51c31c61c31e5af56eaf90c4f088c381b2e70ce71c338670ce19c3394f0ce19c338670ce19cc38c730e31d43a8860cea1c63b38e0638c718e31c338c730e31e5add5aa189e1117601b3
def j88 := M3 W V2 8 0xa5d907b0752dcc1e8883d83b60e183b60e26edd4313c2c1116600ccdd6ca189e16088ab0020c62966026f156ea182c11156005f9bb750016088a2801cd2ac83d83a94e60f446c1c3076c1c4b5baa827858222cc016dbad75413c2c1115600418c528c04b62add54058222ac00bf2d6ea902c111450039
def q98 := M3 W V2 8 0x5114db1476535c34025b156ea18da3c088b380484b18d0096b75006d1e0445580177412d6ea18d63c088ab0025d33c81ec0ea63981d81d81d4bf508c0e81e81ea57854a1149f303a07a07a9366076c0e181db03b60712d6ea189e3c0b0445dc064699652ac1c2a450375ae86278f02c11167008680b750c4f0b044558010a18a6194b7294e1a450096c55ba861e058222ce01334b329463494025add400f02c111560075
def s98 := M3 W V2 8 0x53ec81ec0ea7b981d81d81e8450fca11903d03d81d81d81d333303b03b03a95e6c0edb6db03b6d81db96b75504f1e09c222ee0325318899794ab36db75aea8278f04e111670085a229e653bca1d94a736dcb62add540f04e11167009ca1b94a336e5add520f04e111560068a40c4b5baa81e08c222ac00a74e7207b03b0394866071514e3207a07b03a9be6076076076074cacc0ec0f42207b03b6070d81c303b60772d6ea18da4f1e0445dc067f8c44c9c1bad7431b49e3c088b38035e20d04b5ba863493c7811167005f
def X64 := M3 W V2 8 0xc398711e61d50b18753cc61cc3a8a630e23c47a9b6530ccc3b6cc3b6db96b75003c1384459804ab0e61c47987541c61d4ef18730e063847a9ae661c330ed98712d6ea187823088b30083d44c81ec0ea87981e8440f607513ca13903d03d81d81d81d33f303b03b03a97e6c0edb6db03b6d81db9bb750c4f1e09c222ee0325318899d94bb36db75b286278f04e111670085a22a16541ca2594b736dcde2add430f04e11167009ca2394b336e6edd400f04e111560068a40c4ddba861e08c222ac00a743847943943b03b03a07943943847847943943943a66e607607650edb6d943b6dcb60886278f04e111770151
def g66 := M3 W V2 8 0x190641904c5113d327764d5c1a068db6db6eb5d7c86278f04e1117800d9a1ca1d537047aa5e08f28708f28728754ac50ea918a1ca1d81d493303aa2e607287540cc0e81ea7f981ca1d463143a85608f4eac11e9c78a1d37f143a6a64ddc9a7981d4eb303a9a6287693f9943b287611ec23d943b48fcca1db03b60772d6ea189e3c1384461c0cea8708f28728708f28754cca7d8a1ca1cb850e50e50e2198a1c23c23ca1ca1ca1d34b29ce533cd943b6ca1db6ca1db6dbad74313c7827088bb80e1e213134729966db80b750c4f1e09c222ce010d1e11e11e11e81e11e81e11e11e11e11e11e9c5823c23c23d343207a07b08f6db08f6d847b6dcf9ba86278f04e111770179a1c23ca1ca1d527303b03943a07b0394394384784794394394381be607607650edb6d943b6dcb5ba86250f04e111770178c388f11ec1cc3b0741e61cc388f11ec1d83b30edb6db96c490c3c1384459803cb0e30f6418718708f08f08f547c30ea87861d4f70c38c38c3aa36187187515c30e11e11ea6f94c731876c61db6c61db6dcb62add430f04e1117701ce
def k46 := M3 W V2 8 0x61c30e187556c1870c3861c30e18799030e08f0c3823c11eaab830ed8849111523061c30e3a061c30eaa9830e18751bc1870c3861c11e08f1838c1d861db0c3b61876d861db6db72d8ab757c862789c22310051d8718708f187692489a41871873a0c38c38c3ab061c61c61c23c23cc1cc1db1876d8c3b6db6e16dd5f2189e27088bb80bb61c61c23c61dc49222a3e18718751ac30e30e30e11e11e60e60ec61db630edb6db96b757c802789c222ee02a58718708f187712488a8d861c61c0cb0c38c38c3847847983983b1870c61db18712d6eaf90c4f118445dc053f03903cc0ed86a07503981cc0e607503981d40e607303a81d40e40f207981cc0e6074d7c6073038e86073038e8cc0edb6db66076d981db303b96b757c862790c4e11188021ac3861c30e1870c3823c30e9076d20e030e1870c3861c740c3861d547061c30e08f0478c1c60ec30edb61876c30edb6db96b75a0be4313c4e1118801d4c3847b6a0e061c61c61c61c23d41cc1cc1d8c386d8c3896b757c862787c222ee01ff53f281d40ea07503a03d40ea075038646a070a07503a81d6450386490932281d01e80fa9140ea33942f281d40e9eb940ea074efc80f407a81d40ea074d6ca07503968a07503968d40edb6a076d40edb6a076da81db503b96b757c86278f04e11188030d
def j61 := M3 W V2 8 0x61c61c61c61c61ce1ca1ca1ca3c61c61c23c61cc1cc1c61c61d53f2a6e28720f1873873873e0c39c38c39c39c3889e1873871874ffc30e9e3861ca3ca1ca3c61ce1cc1d3670c3b187670ec61d8c3b387630ec61d943b187660ec61db75aebe4313c4e111870327c3861c30eabb830ed80c3861c11e187183861ca0e1870c38e81870c3aae60c3861c30e1870c3823c30e30761876c30ed861db6db6dcb650dd5f2189e27088c400fee1d847a838c38c39d061c61c61c61c61c61c23c61cc1db1876db6db7236eaf90c4f138445dc04a70ec61d41c61c61c61c61c23c61cc1c61d8c386d8c3896b757c8627894222ee01f3870c3b6030e1870c3a41c30e907483861d20e1870c3861c30e1874f0c1870c39681870c38e8187047861d20ec30edb61876d861db0c3b6db96b757cb34313c4e111880215c38c39478c38c38c38c3943943943a438c3907847907847a07aa5e28720f18728f18728f18748f18748f18728f28728f28f4e4c30e51e41e9b1861d947b187630ec61d8c3b287651ec61d907b18773e6eaf90c4f1384461c0afb03903cc0ec181d40ea0754ac607303981d563181d40ea07207a81cc0e607503a81c81e40f303981c74303981cc0e3a181cc0e0719981db6db6d981db303b660772d6eaf90c4f2509c2231004b38718708f08f307507507549c30e30e30e30e11e11e60e60ec61db6db6dcb624be4313c4e111770135
def H21 := M3 W V2 8 0xdb694f9dae9540f04e48a00a7b6d29b4b5da9c1e09c914014f1c31c31c31c31c31c13c31d21d21d21c31d21d21ea890e90e031c31c31db6db6db6c1a252e96b7586be4313c4e4ee02eb07907907a83a83a83a83ab1e20f50720f20f562ca0ea0ea0edb6db6d9444a4cdcb5babe4313c4e14277014d8f11e23d8388f41e23c47ab0e60edb6db662251e6e5add430f04e1426600e8c718e13c2798750ea1d58736db6db61a251696b957c862789c998034b1c4f13d8731d8743db6db6c68943a5ae5430f04e4aa015bc39c3aafe58758755ecab78a3d56b1479c3947ac3a479c3aace557caa7954b2a8654ec51ea4b8e1d4871c3a866587500cb0e9e58a3d3af147a72e3874e1c9bd936b1c3b4a0cce1d9c3b5876b0eca3d947b491cce1dcb5babe4313c4e1119702f5
def v21 := M3 W V2 8 0x31cc713d5af18f28add8c76db6db1a257e96bb4f43c1392a805fedb4aed2d76a8078272450053ad990f56bd48c3a1ec3b0edb6db6644add3776a18782725500c0db69599daeb430f04e48a00a7b6d2af4ddda7a1e09c914014f1c4f13d8743db6db6c68955a5b06430f04e4aa01338e2789ec3a1edb6db6344a9d2d76a186e272550099acf90f566cc3b0f48c3b0edb6db6644a8d2d76aa0782725500c0
def X72 := M3 W V2 8 0x18e31c6384f30f14922b7e18edb6db6d86896fa5aed5f1e89e2726600d9c718e13c27a8750ead39b6db6db0d12db4b5dabe431144e4cc018f8e31c638c718e13c278c750ea1c63a8741e31c63b6db6db61a25ae96bb57c861e09c998046e8e13c2794728e51ca394760ec1ca3b0741e51ca3b6db6db62a25a696bb50c4f1e09c99804731cc7572c27ab8613cc713d5bf30eadb98731d5ab30ead390f568cc398e6389e27b0ec3b6db6da6de4b3d2d76a187827265018ac713c4f31e515c72b3e31cc76db6db1a259676ba50c3c1392a8064edb4b1d0576a18782724500539e27a1e27a1e8789edb6db6154b0d3e76a18782725500ac
def K10 := M3 W V2 8 0x8c4c57ecdb6d2ff4b5dadd540f04e4ac00ffb6d2fb4b5ba9c1e09c914014f0750720f20f30730750750757cc60ecc1c283a83907a83b6db6db63112f7372d76af90c4f138609dc05130e23c47b0730ec1d07b0711ec1d83b076db6db1912f3372d76a1878270c133007de38c757ac31c638c718eaf3827abc609e31c27abbe18ea1cc398718e61d5db0c750eaeb95d32b9e30ea1c638c718e31c2784f30e61db6db6db4dcc977a5aed5f2189e272760227c718e13c279878a4915cb0c718edb6db6d8689759dae95f2189e2726600e4c709e13cc3a8750ead39b6db6db0d12e74b5dab44313c4e4cc018f3c2784f21e83d07ab8609edb6db6d82a971a7ced5f2189e2726600d1
def U62 := M3 W V2 8 0x670ce19c339274643161306718edb6db6d86898f9dad75f2189e2726600e3c718e13c639878a49160f0c76db6db6c344c6d2d6eaf8f44f13933006ce38c7b418e31c63ac2609e13c27ac1e18e13d6070c78a0c7322bfe18e31c63b6db6db61a262e96bb5ba861e09c99805c738ce33c4f13c4e63b6db6d8d13133b5ae861e09c95402b31cc713cc7580c63ac1631db6db6c68987a5add3d0f04e4aa0183b6d30b4b5baa01e09c914014e313160336db4c1d3776b750c3c1392b003fedb4c0d376e9e878272450053
def F68 := M3 W V2 8 0x163b20fa220f60ec1d83ac0ea22b6e60ec1d83b6db6d98899f9b9bb750c3c13860998043e3231b6d33b36eb650c3c1386095801c30e23d83a0f60e61cc3ab5660ec1db6db6c644cdcdcb608861e09c304cc01d362f20f60ec1e88c1d83abfea22b4660ec1d83b6db6d9889999b96b75503c13860998043e3231b6d32f36eb5d503c1386095801c2c4e41ec1d838d288ad5983b0760f4441ec1d83b076db6db6cc44cad2d6ea18803c13933008ff231b6da64e6eb5d0c401e09c95801b71c31c31c087063863863ac3e0c70c70c79a063863827863827827ac360c704f0c71871879a0638c38c3885224585c18e18e18e18edb6db6db60d13234b5dadd5f2189e27277022e
def j57 := M3 W V2 8 0x30720f307507307660e0c1cc1c283a83983983cd1b6db6db1889af9b96b757c862189c304ee0253657283a83a83a83a07a83a83a83a83ab24450740f40fa6283a83a83a8380d244575ca0ea0e141d41d41d41ea8db6db6d9444d6cdcb5babe430f04e1827701edb0580390c10c6db69ab9b75aebe430f04e18267009ca1c23ca1ca1ca1ca1ca1d81d81ca1d03d9438607287287574c50e11ec0ec0ec0edb6db6d8a44d4cdcb5ba86278f04e18277018cc3987592c23d64308f30e23d83ac7e60e61d63730741eb1998398730e23c47b070eb0730eb0b95f32b9e30e23d83ab1e60eb15983b6db6da6ee4d3cdcb5ba861e09c304ec04478711e61d6472c5e30e61c3861cc3ac2630e61ed047ac4e6db6db19134b36dd6ba1878270c1330099464636da68e7016ea1878270c12b003847a0f11e83c47a0f11e23d5c308f41edb6db612a6866e7cdd430f04e1826600f3
def N90 := M3 W V2 8 0x11e11e11eb3d823c23c23c23d03c23d03c23c23c047847847847847847ab1e40f40f6db6db6c12a71e6e5add4313c78270d93b80cb4788f11e83c4788f11e83db6db6c254e2cdcf9ba4f1e09c364cc019d4714734714714714714714724f24724724724744714734714734714734714734714734714754754759cc28e68e48e49e28e60f32183983983a83acde24750791451c51c51c51c51c91cc1dcc81b6db6db6c6a270e96b757c863a93c4e50e05e19c339c70ce33c338670ce19da38670ce19c338670ce61e6861cc386760f1530ec1c23b0c718e19c638c728e31cc3cd1b6db6db1d13834b5ba863393c4e4ec03e923827923923923923923827923923b03b03923a07b2470db6db6db625137f4b5ba863a93c78272770141c1cc1d667283a83983a83907acc620f30720f5075073071b0c1cc1cc1d65f183a83acb6594cb278c1c4d50730730750750720f20f3076360307588cafb95ef1838e8a0eacb941cb420f15541d59336db6db69bd936b372d6eaf90c4f13860a1c0bfb0720f307307595d222c96307307307660e0c1cc1d61f183983983810e3070d03420f20f6db6db6c6226ce6dbad75f2189e270c13b80d3c1e41e41e81e81eb21883c83d907820f20f578c41e81e81e41e41edb6db6d8854d8cdcf9babe4313c4e18277015f
def x23 := M3 W V2 8 0x4f04f04f5a6c09e09e09e09e09e09e09e09e09e09eb49813d03c13d03d03d03c13c13c027b6db6db6d8154ead2d6ea5d0c4f1e09c9dc06b6784f09e13d0784f41e13c27b6db6db60a8b869f3750c4f1e09c99803620f20f5075075075075a4c41ea0ea0eb450720f20f5a3ca0ea0ea0e41ea0ea0ea0ea0edb6db6db65113a74b5babe4313c6827277019ec388f60e61d0798730e61cc3ad1660ec1cc3b6db6db632274696b750c3c1a09c998042b1c6384f09e61d43a875a2cdb6db6d8689cfa5aff5f2189e2726600d2c713c4f61cc761d0f6db6db1a273696bfd0c3c1392a8056d0e50e51e50e90e11e11e50e51e51eb418a1ca1ca1ca3ca1d21ca1c83c23c83c23d03d67f143907943943943a43943947947828720f28728f28728f28748f48748f28728f20f564cdb6db6d8a54e5cdcb5babe4313c4e1b28702c7a714e63c538a714e29c5390f11e43c47a0f59ec29c538a714e29c8798730e61d4398721edb6db632a7266e7cdd5f13c4e1b2760198
def g12 := M3 W V2 8 0x61c61c61c23c61d6b30c38c3b187030e30e3c1871871870c0c30e11e30e320c3b6db6db61913c736dd6baf90c4f138749dc06270e30e30e30ea0ec61c0c3b030e30e741871876db6db6c3227866e5add59a189e270e93b808fdacc81ec0e32303b03b03b928460740f40fb2303b03b03815181d03d81d81d81c303b03b039d181db6db6db3089df9b96b750c4f1e09c3a4ee038d90580385401c6db69dd9b75ae86278f04e1d267009dce0ce0ce181819c19c780ce0ce0ce740676019c19c19c19c31c61c31e240c70c70c76db6db6db0689dba5af16eaf90c4f1393b80cce0e41e60e60e60e60e60ea0ea0e743075073073075075070a0e60e60e60edb6db6db63113b34b5babe431bc9e272770177ce0ce49e0ce0ce0ce0ce0ce49e49eb51819c93c19c93c19c93c19d13c19d13c19c93c19c93c19c19c19c19c19c83c13c83c13d03d69f033927907ad2e06720f0c70c70c70c724724f24f018e41edb6db6db62553af4b5babe4ba189e2728702f4ce19ca78670ce19c338670ce19c3386721e13c8784f41eb4d83390f18e31c638c70ce51ca78c721edb6db6d8aa2e3a7cdd5f2189e2727601b8
def R32 := M3 W V2 8 0x670ceb6d83386758e19c3386749e19c338670ce19d2786758ea1c63ada650e31d43ac560cea1c638c718e31d6386728e31d43b6db6db65a27ce96b757c862009c9d8083738670ce31d6d72c4e18e31c63b6db6db61a27c66eb5d7c862009c9980382636db4f7d056eaf90c401392b0033e38c718e13c27a8750ea1d43ab5618edb6db6d8689eda5b065f218802726600f3b65941d41d41d6c7207a83a07a83868a0ea0ea0eb15941d41d41e4440f5075075076db6db6db2889eba5add64a189e3c1393b80cad89cdb6da7a66eb5d9286278f04e4ce00f5a36db69e7a5add62a189e3c13933803961c61d6bf0c3ac38c38c38c3ad7618748f48718708f1875874871875071875071875075adc90ea0e30e30e30ed61c0c3a438c3a838c3ad5e18758748748f1875875075aac30eb0edb6db6d9644f2cdcb5babe4313c4e1d28702c3
def g76 := M3 W V2 8 0xdb6d4074b5baa8390f04e4ac00bf8e18eb7b831d31c31d31c31d31c31d6f3063863a63863863863a278a38638a3863a638a3a27863a23a27863a43863a43863a63a43d28b7796df063a43ad9e1474870c70c70c7698e031c51c31d21db6db6db6c9a280696b7592be4313c4e50e05f98e18e18e18e18e28e18e28e09e18f0a2dd65b6cb65831c31d86386db6db6db0689ff9bad764af90c4f1393b80af6706706706706760ce0ce0ce0ce0ce0ce0ce18e522d8e0c70c70c70c76db6db6db0689fda5add62af90c4f1393b80b65baca0e81ea0ea0ea0e1a283a83a83a83ac5640f5075075075a283869222dc650750750750708ec81ea0ea0ea0ea0ea0ea0edb6db6db65113f74b5babe4313c80272770217b13838b73a48db6da7e66eb5d7c86279004e4ce013731b6da7de82b757c862789c958019f1c6384f09e61d43a8756acdb6db6d8689f5a5b065f2189e2726600d2
def b47 := M3 W V2 8 0x5bfcdb6d423396b75504f1e09c424ce00f588541a36d71736a0fa5add431a89e3c13933804961896b750c4f1e09c082ce00ad9c19c19c19c19c19c19c19c19c19c19c31d21d21c31c31c31db6db6db6c1a283696b758cbe4313c4e4ee02a183983907983983983983983983839224d0c1c83cc1cc1d70b488b83883cc1cc1cc1cc1db6db6db6c62282e96b757c863913c4e4ee0349b6db504d2d6eaf90c721e09c99c01ae8e51c2794728e51c27ae0628eb7f8a39476db6db6c54503d2d6ea18e43c139330081edb6a05a6edd431c87827256005f
def u32 := M3 W V2 8 0x14709e51ca3b0760e51d079476db6db6c54510d2d6ea189e3713933006d6213288645cdc640db6da87e96bd5baa8278f04e4ce01556522e660db6d43b4b62af5540f04e4ac0101b6d4374b5eaa41e09c914014f0e70e30e70e30e30e30e30e30e51e50e30e70e50e30e11e30e60e30e60e30eb9597271439078c39c39c381871871872871873071875c4c30e70e50e51e30e70e60eb87861ce1db6db6db1c8a199b96b757c862789c4250e057b90641901882a2e16070346db6d42f396b757c86278f04e2127800cda1ca1c23ca1ca1ca1c23d723143ae3e287287050e11e50e50e50eb838a1d71b143b6db6db629142b372d6ea189e3c138849dc064ae066db6a139cddba86278f04e21267007a
def r38 := M3 W V2 8 0x147147147118c28e28e5c04f14704f04f5d6c09e28e28e28e28ebab851c51d753027ae96147890c45cfc28eb9d851c51c0a3b6db6db6d854518d2d7ab750c4f1e09c9dc085e8e13ca394760ec1ca3a0f28edb6db6d8a8a2fa5add3e13c782726600daa384f28e51ca3819e60ec1ca3a0f28ec1ca3b6db6db62a28b696b750c451e09c998042b1c63d60c718e31c63819e09e13c27ae9e18e13d7470c78a2e6e18e31c36db6db61a28ae96c55ea861e09c99805831cc713cc713d74318f28b999b6db6c68a29a5af5400f04e4aa0193884ca219174719036db6a27a6ef56ea189e3c1393380555948ba1836db512d378abd50c3c1392b00406db511d377aa0078272450053
def Q14 := M3 W V2 8 0x19c339c70ce19c338670ce53c338670ce19c3386730e31cc38c750eb9f833a8718e31c638c70ce51c639876db6db6c74520d2d6ead50c4f1393b00e7638c738e31c638c718e31ca794718e51c63a4718e61c6398718ea1d75b14750e31c638c718e31ca38c730edb6db6d8e8a3fa5add5f1f09e2727601cfc1c83cc1cc1cc1d83073075075075d5c60ea0e60e60e60e60e0698c1cc1d41d41d73f183a83983983983983b6db6db6d8c451ed2d6eaf90c4f2289c9dc079b386738e19c338670ce19ca78670ce19c338670ce61c63abb630e31d43aede0cea1c638c718e31c3394718e61db6db6db1d14774b5babe431144e4ec03bb4709e51ca3947569cc1d8394741e51db6db6db1514734b5ba86228dc4e4cc01e98e18f2c0c70c70c70c7034c18e18e18e09e09e09ebb3831c13c61d8852245d4c18e18e1b6db6db6c1a28de96c55eabe4313c4e4ee03498e31c6384f18e13cc3c5248ba79b6db6db0d146b4b5eabe4013c4e4cc01c94413054312842903401a068520681a06db6da8ce96bd5babe4313c782727800f5
def O65 := M3 W V2 8 0x36d920e9bbf5003c139228029e389e27b0e87b6db6d8d09034b614861e09c95402671c4f13d8743db6db6c6847fa5afd430e44e4aa013378f21ebc598761e918761db6db6cc847da5afd540f04e4aa0181b6c8f73f5f0a81e09c914014f6d91e696bf53c3c139228029e3863863863863863827827863a43a43a43863a43a43d5121d21c30c70c70c76db6db6db068477a5add65af90c4f1393b80c2638e38638e38e388fe0c70c71c71c73e0638638638e3863c685a2efe0c70c70c714f1470c71c714714f14f5dec18e28e29e18e48e18e30e18e38e30f1a2eee5dcc18ebb5861c31d7632ebe14710f0c71c71c7018e18e18e28e18e30edb6db6db61d14874b5eadd5f2189e272870367
def j96 := M3 W V2 8 0x6398ebdd84f5ecc2798e27af5e61d7a730e63af3661d79721ebc998731cc713c4f61d876db6db522c493a5afd430f04e4ca03158e2789e63ca2f6e5e3c6398edb6db634248cfd7c218782725500c9db648fa10fd430f04e48a00a73c4f43c4f43d0f13db6db6c2a48da7cfd430f04e4aa01598e6389ebcf8c7945eac63b6db6d8d09174b5fa801e09c95402ff6d922696bf5483c139228029de8c87af3ea461d0f61d876db6db32121e9bbf50c3c1392a80606db242cfd7d21878272450053
def k86 := M3 W V2 8 0x31c63afb618e31c638c75f5c13d7d304f18e13d7cf0c750e61cc38c730ebe5863a875f1cbe197bf18750e31c638c718e13c2798730edb6db6da91e251d2d7eaf90c4f1393b0113e38c709e13cc3c5248bdd8638c76db6db6c34250cfd7c2f90c4f1393300726384f09e61d43a875e5cdb6db6d86849fa5afd5ba189e2726600c79e13c2790f41e83d7b304f6db6db6c1524ed3e7eaf90c4f139330068e38c718e13cc3c5248bd7863b6db6db61a126e96bf57c802789c99803671c6384f09ea1d43af2e6db6db6c3424cd2d7eaf90c47139330063e38c718e31c6384f09e31d43a8718ea1d078c718edb6db6d868497a5afd5f2187827266011ba384f09e51ca394728e51d83b0728ec1d0794728edb6db6d8a8495a5afd4313c7827266011c
def s62 := M3 W V2 8 0x46262ff60db6c9674ddfadd430f04e4ac0105b6c9634ddba801e09c914014e31317f306db64afa5afd6eaa078272560082db64ada5add4f0f04e48a00a707a83907907a83a83a83a83afd620f6141d41d7e7283a83a83a83a83a83b6db6db6d944255d2d7eaf90c4f1809c9dc05de3c4788f60e23d83a0f60ec1d7e330760ec1d83b076db6db6cc4254d2d7ea18783013933008fe38c709e13d43a8750ebf19b6db6db0d094f4d5fabe4313c4e4cc01a58e2789ec398ec3a1edb6db634252d357ea18782725500ad
def T87 := M3 W V2 8 0x18e31c278c709e61d1924603c31c63b6db6db61a130e7c3757c862789c99803bf1c6384f09e61d1924602c31c63b6db6db61a13067eb5d7c862789c99803931c6384f18e61e2924601c31db6db6db0d097f4b5babe4013c4e4cc01b38e31d80f0c718e31d80b04f09e13d8070c709e13c2ffe18f1418e645fdc31c638c76db6db6c3425ed2d7eb750c3c1393300c363c4f13c644f1398edb6db63425dcf86ea18782725500ab9f1398f13c4f1398edb6db63425ccfd6ba18782725500acc731c4f31d7fb18ec018c76db6db1a12de96b75003c1392a8060edb25ad2d6ea9078272450053
def J89 := M3 W V2 8 0x11e23c47b0711e83c4788f5f8cc1d83b6db6db662134e9ab750c3c1809c99803cf386729e19c338670ce19ca78670ce19c338670cea1c63a8718ea1d83706750e31c638c718e19ca38c750edb6db6d9684d1a6add5f2189e2727601ce9e13d8384f60ec1c27a0f60edb6db6d9884cfa6add4313c782726600d883c83c83d41d41d41d41d82f107907907b0565075075075075075076db6db6db2884cda5add5f2189e2f1393b80b2c788f11ec1c47a0f11e23d82730760edb6db6d9884cba5add430f05e2726600f3c718e13c2798750ea1d82736db6db61a132696bf17c862789c998034b1c4f13d8731d8743db6db6c684c7a5afc430f04e4aa015b8e18e18ec0f831c31c31d81b063863863cd031c31c13c31c13c13d81706382782780c71871879a0638c38c3885224604c18e18e18e18edb6db6db60d098b4b5fadd5f2189e27277023d
def g60 := M3 W V2 8 0x11e23c47b0741ec1d8388f11ebcd983b076db6db6cc4271d2d82218783013933007f615c83d85330760f4460ec1d7f751179330760ec1db6db6db3109c34b5baa81e0c04e4cc023d1918db6c9bf375aea81e0c04e4ac00e17f336db26ed2d6ea6c78301392b0037612c83d84730760e34a22f3641ec1d83b07a220f60ec1d83b6db6db662136e96b750c421e09c99804e7918db6c9b3375ae86210f04e4ac00db80336db26bd2d6e9e4843c1392b003741e41e41ea0ea0ea0ea0ec1f883d820f20f5f9ca0ea0ea0ea0ea0ea0edb6db6db65109ab4d5babe4313c6027277016b
def G10 := M3 W V2 8 0x8c8c6db64f3a02dd430f060272560070c789e278c89e2731db6db6c684f19f2dd430f04e4aa01571e23d0788f41e23c47af6641e23c47b6db6db61293be9f3750c3c1809c99803ce3c4788f618c23d86f08f11e23c47811e23d807308e11e23db6db6db0949db4b5ba791e0c04e4cc027380336db275d2d6ea7c78301392b0037619c83d86351107b0760ec1d7ff5117a730760ec1d83b6db6db66213a69bb750c3c1809c99804a63231b6d939e6eb650c3c1809c95801c2ff66db64e5a6edd3c8f06027256006e
def a43 := M3 W V2 8 0x20f20f20f20f20f623d02b0e620f6083c83c83c83c06841e41ec0b883c83c83db6db6db6c42940e96b757c79278c04e4ee030b07907907a83a83907b0a0ea0e41e41e141d41d41e68a0ea0edb6db6db6510a034b5babe4310c6027277014dc49941d41d41d41d03d88f283a83a83a83a564450740f40f0a0ea0e1a488be3941d41c283a83a83d5141d41d41d41db6db6db6ca213fe96b757c861e0c04e4ee03ffc10c8608636db64fd9bad75f21878301393380497001148636db64fba5add5f1e4783013933804647847847b03b03847b03847b0c0e11e81ec0ec0ec1b981c23c23d7c3303b03b03b03b03b03b03b6db6db6d98427cd2d6ea189e3c1809c9dc06f63c47b10611ec3b84788f11ec39983b0d660e23d85f30741ec2d983b0760fcc1d82f08f604cbf597bf30760ec2798388f11e23c47b0760ec1d83ab1e6db6db6d49313de96b750c3c1809c9d809723c4788f11ec3f985708f11ec0584788f61ecc2584788f11edb6db6d84a4f59bad7430f06027266013a
def p41 := M3 W V2 8 0xa384f28e51d83b0728e83ca3b6db6db62a293696b75284f1e09c998036b3833927833833833833833927833927833927833927833927833a27a27b16e06724f06706706706744f067067287914a1ca1ca1d03d8b3107c8ac123923923a23833927923927833923923943c8adb6db6db6254a234b5babe56a189e2728702face19ca786749e19c338670ce53c338670ce19d278670ce61e4a61cc398750e11d833a879294728e51d2386728e51cc3c95b6db6db154a1f4b5ba994313c4e4ec03ff4714714714714704f14714704f6103c51d03c51c51c51db6db6db6c2a143696b755a86278f04e4ee028107907b15650750750750720f628c41e41e41ec4f941d41d41c5550720f507626ca0ea0ec4b988b310e20f15585072d1843307650760cc41ec1197ef2fbe5072d141d78728396841e41ea0ea0e41e41ea0e2aa83a83968a0eac99b6db6db6d497142e96b757c86278c04e50e06b907907907907907b126815883107b041e41ec0d883c83c83d8a71078681a107907907907907b6db6db6d885284cdd6baf90c4f1809c9dc06cf1c6384f18e13c87a320ac3d8638c76db6db6c34283cf96eaf90c4f139330077c1e41e41e41e81e81ec3b883d820f20f5f4c41e81e81e41e41e41e41edb6db6db6214a0b4f9babe4313c6027277016b
def S77 := M3 W V2 8 0x36da9766dd6ca189e270b12b002fca31ae6db52dce6f156ea184e162560077db52cce6edd4009c2c48a00a78cf20f60ec65983b07a236db6d988a579b96b75504f13858998032f6da9566dd6baa09e270b12b002fca318e6db529ce5b156eaa04e162560077db528ce5add5209c2c48a00a74709e51ca3b0760e51d83a0f28edb6db6d8a8a4fa5ae74313c782726600e5
def Q68 := M3 W V2 8 0xa231f68a06d812d8ab750c3c1380459c01fb604b5ba801e09c022ac009b8f3207b03b1d6607607607638d42303a07a07b1a660760760702a508c61981d03d03d8bf303b6db6db66114d3372d6ea189e3c138589dc06df1de633c038548a36db533cdbad74313c78270b1338053edb532ce02dd4313c4e16256005f8a31ce636cc6580d228db6d4c7396c55ba861e09c2c4ce016f8d7318e06928db6a619cb5ba801e09c2c4ac01218df20f60ec6d983b07a220f60edb6db662297e6e6edd4313c4e1626600e1
def n40 := M3 W V2 8 0x188346db6d4e34b5ba863493c7827267007da2322e644cc878690c0db6c7f9a9be96c55ba86368f04e4ce01877fb1a06db1f66a6da5add401b4782725600858c5fecdb6ca3b4de2add430f04e4ac00efa36d90b3535d2d6ea18d63c1392b0039625add430f04e031560047c81903d81d8ff303b03ba1103db03b03c5581d86d81db6db6076db0386c0e25add4313c7827008bb80a0e81b60375ae86278f04e011670063
def b39 := M3 W V2 8 0x8c64ecdb6caaf4de2add430b84e4ac00efb6caab4ddba801709c914014e8e13ca394760ec1ca3a0f28edb6db6d8a8553a68dd4313c782726600daa384f28e51d83b0728ec1d079476db6db6c542a8d2d7ba189e3c139330072e4ac81ec0ec0ec93981c54647c81e81ec0ec8d981d81d81d81d62b303b03d0881ec0ec0ec0f0d6076070db6d984641cdb66114eb4b5ba863693c782727701ebe3116270b036d90336a739bad7431b49e3c139338050e48c83d83b22660f4441ec1d83b076db6db6cc4290d376ea189e3c1393300766db651f9bad94313c7827256005f
def i78 := M3 W V2 8 0x6db2b3d2d8229078272450053cab903d81d94f303b03b03b28ea1181d03d03c303b03b26e6071528464ccc0ec0ec0ec0ec0edb6db6db6610acb4b5ba86278f05c2727701b4ca98150a8db6d958e6eb5d0c4f1e0b84e4ce011fb6d958680b750c4f1709c958017e18ca5993f01a0d1b6db2afd2d8ab750c3c1709c99c02a327606868db6cabb4b5ba801e0b84e4ac010394320f60ec9f983d1183b076db6db6cc42add376ea189e2e13933006b6db65599bad94313c5c27256005f
def O82 := M3 W V2 8 0x6db2bbd2d6ea9074272450053cbb997332de658c1b6db2bad2d82375504f1e09c99c02ab6db2b9d006eaa09e3c1392b002fedb6571a08d75413c7827256005f8c600cdb6cadf4b62add540f04e4ac00ef96720f60ecb1983b0760ec1d83b6db6db66215b696c11504f1e09c998038f6db2b5d04802a09e3c1392b002fc632be6db6569a5b15822a078272560077
def N39 := M3 W V2 8 0x36d961e96c29483c139228029e65c83d83b32660f4460ec1db6db6db310b0b4ddbaa8278f04e4cc01adb6d960e6eb65504f1e09c958017e3198f36db2c0d378ab75503c1392b003bedb2bfd376ea9078272450053cc3907b07660cc1e88c1d83b6db6db66215f696b75504f1d09c998035b6db2bdcdd6baa09e3a1392b002fc632fe6db6579a5b156eaa074272560077
def u26 := M3 W V2 8 0x291b6d4ef337696b75503c1388c95801d3625add540f04e13156004acd9907b35e60ec1d9ab5119a730760f4460ec1db6db6db310b274b5baa8210f04e4cc02271918db6cb23375aea8210f04e4ac00e180336db2c7d2d6ea6c843c1392b0037462630060db6cb1b4b614dd540f04e4ac01059a321eccf98761d876db6db32162e96c29503c1392a80576db2c4d0a83aa078272450053
def U46 := M3 W V2 8 0x36d968e85b75483c139228029e75c291b6d968696b7550a41e09c95801e76d967ea0b75483c139228029e73cce599c7333e663ccbf995f2e66631cdb6db6a798b3b4b5baa41e09c95403d76d966ea24b5483c139228029edb2cccdd6ba9078272450053db6597a80dd520f04e48a00a765206db6595a5b228aaa078272560071
def r85 := M3 W V2 8 0x522636db2d9d2d85b75503c1392b0038677cdb6cb6345616dd540f04e4ac00dd9f344f1913c4f43c4edb6db6a42d7d0b6eaa0782725500b1db65ada250b540f04e48a00a74819cf36db2d5d4496c55503c1392b003d672cdb6cb53455bad7540f04e4ac00dd18ceb9b6d969ea0c55baa81e09c95801df3be6db65a5a5b156ea907827256006e
def H18 := M3 W V2 8 0x460686cdb6cb874b624dd540f04e4ac00f5b6cb834b5baa21e09c914014f3e643da1330ec3d230ec3b6db6d990b7f4b624a81e09c95403036d96f696c49443c139228029e82cd03836db65bba5b156eaa09e3c1393380466db65b9a16dd5413c7827256005fdb6cb6f4b5baa4278f04e4ac00bf9ff33f667dccf799eb33ce678cced99d33386664ccc19963337e5cdcc659b6db6db53dc5b5a5b156eaa07827266016d
def w69 := M3 W V2 8 0x6db65d3a02dd5413c7827256005fd1b907b3ce41f0541e83d07b6db6db6429746a0b75504f1e09c998035b6db2e7cdd6daa09e3c1392b002fc61301919c336db65cda5b226eaa09e3c13933804c42b35e68acdb6d972e96b75509b278f04e4ce012580336db2e4d2d6eaa9503c1392b0037688c83da1f511a1730760ec1e88c1d83b0760edb6db6d9885c7a5add541287827266010f8c6db65c59bad75412878272560068
def V15 := M3 W V2 8 0x1b6cbc7505ba801e09c914014eca40db6cbc34b64315540f04e4ac00e3a53349e691c83da3b20f68ccd17983b07689cd079a0330741ec1d9b7307666cc1d98b32f665acc1d73b2e3e41e83d83b0758ccc1d83b1a66db6db6d4ff177e96b75504f1e09c9d808ee886467bc646db6cbbb5125add5413c78272670096d119a4b330e6db6cbb74b5bad75413c782726700988c6db65d9a5b0f6eaa078272560068988c67acd2199b332e668fc4c622c5e633cdb6db6da9f62ebcdd6baa09e3c139330084edb65d5a1edd6baa07827256005f
def D79 := M3 W V2 8 0x46132880c8d2d836db65f3a5b216eaa09e3c13933805242b08e68acdb6d97c696b755079278f04e4ce01250c69ccd37868d359a6334b60db6d97be96c55baa8430f04e4ce019918d2f9b6d97b6a0c55ba861e09c95801df4699c25036db2f5d2d6ea910c3c1392b0041c634ce6db65e9a7d156eaa078272560077db65e7a7cdd520f04e48a00a7a5f0a46db65e5a5add5420078272560079
def v75 := M3 W V2 8 0x2317f336db301d2d8ab754c3c1392b003bea5c81e81ed49903c546a2c81e81ed43903da7f34f640f69dc81e81e81ec27903d03d03d85b207a07c0a81e81e103d03d03d03d03d03db6db6db6c82980696b755086278f04e4ee0475c4613118c25985706db6cbff375aea84313c782726700add47907b4e641f0541e83d07a0f41edb6db6d90a5fda82dd4313c782726600ecdb6cbf7375b686278f04e4ac00bf0a28834614cdb6d97e696b753686278f04e4ce0131a8320f41e83da6b20f41e83e0a83d07a0f6db6db6c852fbd3e6eaa09e3c1393300816db65f59bada5413c7827256005f
def y83 := M3 W V2 8 0x118c919aa336db66139bad74313c7836139338049431ab706abcd4f9b6db308d2d8ab750c3c1b09c99c02975565fccdb6cc1f4b5ba801e0d84e4ac00fb92320f60ed57983b0760e5441ec1d83b076db6db6cc4306d366ea189e3c1393300814635566db660ba6d156ea1878272560077db6609a6cdd400f04e48a00a7aa320f60ed4f983b0760e5441ec1d83b076db6db6cc4303d2d6ea989e3c1393300816db66059bad75313c7827256005f
def G94 := M3 W V2 8 0x18e31dadb0c718e13c2784f6b5c31dacb32c618e31db6db6db0d0c474b62b04430f04e4cc02418f13c644e63b6db6d8d0c4342e08861e09c954025f1cc713cc76b1ccaf8c76db6db1a187e96c11003c1392a805beb3c83d83b59660e83d83b0760edb6db6d98861da6f044313c782726600e3db6cc374120286278f04e4ac00bf18d639b6d98669bc5608861e09c95801df6d985e9bc11003c139228029eafc81ec0ed5d981d81d81c54290207b03b03b03b56660740f40f6a9cc0ec0ec0ec0ec0edb6db6db6610c2b4b5ba86278f06c2727701a7
def y17 := M3 W V2 8 0x638c7b418e31c2784f09ec03863b22618ecb78638c76db6db6c34319d2d8ab750c3c1393300926bdc1c644cd65836db6631a6f046ea189e3c1393380526db662fa02dd4313c7827256005fa39476bbc13daeb04f28e13ca39476b9c51dadf14728ec1d85f3076b4cc1d07b2d660e51ca384f09e51ca3ac6e60ec1db6db6db540c62da5b044313c782727601fca384f28e51c27b59e659c51ca39476db6db6c54315d04802189e3c139330076cf09e13c27a0f41e13c27b6db6db60a98a69f4110c4f1e09c99803368e13ca39476b8cc1d83a0f60e51db6db6db150c4f4b60886250f04e4cc01d38e2789ec3a1edb6db634312d2d8a21878272550099
def Z44 := M3 W V2 8 0x1b6d990e6eb650c4f1d09c958017e31b1736db320d378ab750c3a1392b003bedb31fd376ea0074272450053a384f28e51d83b0728ec1d079476db6db6c5431ed2d81a189e3c139330072d1c2794728ec1d8394741e51db6db6db150c774b5baa7278f04e4cc01b5471471476c1c28e28e28ed81813c51c13c51c13c51c51c51daff0a38a38a3b5be14704f6bec320a8197b0a38a38a38a38a3b6db6db6d85431cd2d823750c4f1e09c9dc085e8e51c2794728e51c27b5ee28e4c65dc51ca39476db6db6c5431bd006ea189e3c13933008be70ce19c338676b3ccb983394728edb6db6d8a8635a08d74313c782726600eb
def y38 := M3 W V2 8 0x291b6d50736769bb750c3c1388c95801d3626edd430f04e13156004ad99903d81db2b303b03b03b646a1181d03d03d98b0a942362660740f40f6c3cc0ec0ec0ec0ec0edb6db6db6610c9f4b5ba86278f0742727701c0d979987070a9146db6cc9b375ae86278f0742726700a4db6cc97405ba86278e84e4ac00bf0c6c9cd8d99830d228db6d992696c55ba861e0e84e4ce0169b1732fe34946db6647a5add400f07427256008dd8f907b076c6cc1e8883d83b0760edb6db6d988645a6edd4313c742726600ec
def b77 := M3 W V2 8 0xdad9b6d99b69bc55ba801e09c95801bb6d99ae87375003c139228029e97c29193b36db334d376ea19003c1392b00446d3cda59b472f3e6b1ccc7993b2e86635cdb6db6a858ccf4ddba801e09c95403d76d9996a2cdd003c139228029edb331cdd6ca0078272450053db6661a80dd400f04e48a00a765206db665fa6f218aa1878272560071
def i59 := M3 W V2 8 0xdb6ccfb4ddba80278f04e4ac00bfb7736e66dbcdb39b6334e66d7cdab9b5336866b2ccc9993f367e5d1cc6d9b6db6db543c67ba6f156ea187827266016da46db6679a6f0e6ea1878272560068dad9b6d99de8ac39ba861e09c95801bb6d689e2789e27a1e276db6db5219d6873750c3c1392a8059edb339d148721878272450053a40da79b6d99c6a2cde2a861e09c95801eb6966db666fa2add6ca187827256006e
def V68 := M3 W V2 8 0x373641edcba88dc7983d1107b0760ec1db6db6db310d1b4ddba86268f04e4cc01f318db6cd17375b286268f04e4ac00d1181b9336db344d378a3750c3c1392b003d6db343d376e9fc78272450053db590f6e2c87b0ec3b6db6d990d0b4de28861e09c95402bb6d9a0e9bc50fe3c139228029ee0cdbf836db6681a6f156ea189e3c1393380466db667fa1cdd4313c7827256005f
def d88 := M3 W V2 8 0x510c8db39b6db34ed459bb750c4f1e09c99c02377366edcdb6d9a6e9bb75b286278f04e4ce011318db6cd334de1edd430f04e4ac00d13118db19baf30ce0e35ee665cca1898c458ecc6f9b6db6db544c6979bad94313c78272660121db6cd2b43dbad9430f04e4ac00bf184c0646d0c646db6cd274de42dd4313c782726700a185618cdd19b6db348d376ea18f24f1e09c99c024aff66db668fa6edd552187827256006e
def k55 := M3 W V2 8 0x1b6cd5b4de247e1e09c914014f7ae6f4c346f3cde59b1b36db66aba6f2d8ab750c3c13933805fc60344c6db66a9a5b0e6ea187827256007ba46db66a7a6f0b6ea1878272560068a40de39b6d9a96a24de2a861e09c95801eb46f1cd8b9b6d9a8e9bcb5ba801e09c95802136d9a86a24dd003c139228029eefcddd9bb320f6a4c83dbab374e60ec1db9f370e6decc1d07b0761acd7d9ad330741eccd983b28e5d2cb91907a0f60ec1d63f30760ec719b6db6db545c69fa6edd4313c7827276023b
def f70 := M3 W V2 8 0x37f641ec1d838d288d71983b0760f4441ec1d83b076db6db6cc435ed2d6ea189a3c13933008fc636db35dcdd6ba189a3c1392b00346fcc83dbef511be7307a220f60ec1d83b0760edb6db6d9886b9a6edd431287827266010f8c6db66b79bad943128782725600688c0df59b6d9ad69bc49ba861e09c95801eb6d9ace9bb74fc3c139228029ef8c87b7bea461d0f61d876db6db321ac69bc490c3c1392a80606db357d1286a1878272450053
def W88 := M3 W V2 8 0x18e2789ec398ec3a1edb6db634364d2d7ea18782725500adc398711e61db3f18766fc61cc380e18730e067847b21e6db6db19151b0c8e0ba5add430f04e232660140cc388f6d9d8c3b37630ec0719876cc3b6cc3896b750c3c1384c598035a4704f2472476181c91c91c91d81d81c91d03c91d81c91c91c91db6db6db6c4a1b1e96b750c4f218f04e4ee02b351c0b380e700c41e41e41e41e60e60e60edff8c1cc1cc1dbf737b63073073076c8d22107983983983b6db6db6d8c4362d3796b750c4f1e09c9dc073f10a8df9868d8f9b6db361d2d6eb650c4f1e09c99c029310510c8de78c8db6d9b06a24ddba86278f04e4ce0143bfb376e6db6cd7f4ddbad74313c78272670089
def l60 := M3 W V2 8 0xc770ec63b86e13dc2f09e63af5e13dbcb36a66c9c63b5ae6adce1599d3329631d74f18e2789ec8b98e736db6daa3e36cd2d6ea00782726501bcc713c4f31e51bc7339e6db6db1a1b5ea24b5003c1392a805ae389e63b866672c6398edb6db63436acdd6ba00782725500b7db66d3a02dd400f04e48a00a73c4f13db4709ee1384f13db6db6c2a6d1a7add400f04e4aa0181b471a384e5eac1b6d9b3e96b7548801e09c958025f6d9b369eb75483c139228029e38c718e31eb0638c7707c13c2784f0da1863c51a5b0c718edb6db6d8686cba5b218aa187827266013b
def t56 := M3 W V2 8 0x2784f70dc31c278c7716ccf58638c718edb6db6d8686e9a2add6ba18782726600fae199b6d9b9e8ac05ba861e09c95801ba784f714c13c2784f09ee21827b4e609ed3582784f09edb6db6d82a6e5a7d156ea187827266012a9e27c4f1913c4f23c8edb6db694371d106ea18782725500b4c718e31dc4b0c718e13c63b6be18ecf18638c718edb6db6d8686e1a5b156ea007827266011cc731c4f31db5b18ecef8c731db6db6c686dfa16dd400f04e4aa01973c2784f09ee2182784f09e02784f09e13c27b83e6d5c13da63329669bc13c2784f09edb6db6d82a6dda5add432007827266018d9e2789ed2f84f699c2789edb6db61536dd3e6ea00782725500c0
def q41 := M3 W V2 8 0xc718e0638c718ee3182784f09e31dbd3231bd70c767fc31c63b6db6db61a1be696c2dba861e09c998050b1c638c709e13dc4b04f18edb9863b3f618e31c638c76db6db6c3437bd1585b750c3c139330093e3b8e631c4f13e276c89dc6f36de89e276b6d13c4ecfba2731cc731ec731e4791e8789db6db6d686f5a16dd430f04e4ca03058e2789e63ca38d667cc6398edb6db634379d1285a18782725500c9d1c6b2636db378d0e85b750c3c1392b003eedb377d128721878272450053c718ee318638c7031c2784f09e13dc3b0c78a379e67bc31db6db6db0d0ddb5125b15430f04e4cc026f8e2789ec398ec3a1edb6db634375d2d89218782725500ad
def E74 := M3 W V2 8 0x9e27a1e27a1e8789edb6db615384d3e89218782725500acc731c4f6f7c63ca392e31db6db6c68707a5b123f0f04e4aa017fb6ce0b4b624a31e09c914014f1c4f13d8743db6db6c68703a5b12430ec4e4aa013347147147722c28e28e09e28e09e09ee43851c51c51c51d814704f6e1c28ed07851c51c51c51c51db6db6db6c2a1c0696c55ba86278f04e4ee03894728e13ca394728e51ca394709edc18a3b41628e51ca39476db6db6c5437fd0b6ea189e3c13933009d51ca384f28e51ca394728e51c27b6fe28ed038a394728edb6db6d8a86fda5add4013c7827266012fc718ee3f9c7b38ee18ee33863b8be09ee2b8278c709ee279c47387e18ee11827b7b66decd95863b5be6aecd3b9a03329e18e31dc1b0c75d4c31c2784f646cc759b6db6db548c6fba5b156ea1878272760280
def g68 := M3 W V2 8 0x28e13ca3947051ca3da04f28ee5d9a2337f628e51ca3b6db6db62a1c666eb5d0c4a1e09c99804a23036db38bd016ea18943c1392b0035cf09e13dc9f04f41e13d07a0f09e13db6db6db054e2b4f9ba86250f04e4cc01e58e31ed0638c718e02784f09ee5786384f6fbc31e2831cc8d0f8638c718edb6db6d868713a5b126ea1878272660165c731c4f31dbeb18ee558c76db6db1a1c4696b74fc3c1392a8060edb387d2d6ea8c78272450053a384f09e13d83b0728ec1d07b0760e51ca3b6db6db62a1c3696c490c4a1e09c998041b1cc771cc27b93e13cc713dc9b30edf398731dae330ee4990f685cc398e6389e27b0ec3b6db6daa4e385d2d892187827265018a
def Q84 := M3 W V2 8 0x4f04f04f04f04f04f009e09ee6d813c13c13c13c13d873027827b9ae04f6e9c09ed3d9cd3027827827827827827b6db6db6d815394d2d6ea18f24f1e09c9dc07d6784f09e13c2784f41e13d0784f09edb6db6d82a727a78dd4313c782726600eec718e31c6384f18e13c27b00e6e8c31da2b0c718edb6db6d868725a5add552187827266011c852a0a20d186f36db6723a5add4fa189e3c139338050d1c51c51c51c13c13c51d814730730714720f1476db6db6db0a8721a732d6ea189e3c1393b809448e09e48ec123923923b03923923b98e24704f60760724740f6076072472472472476db6db6db12871fa5add4313c943c1393b80cc51c2784f28e51ca394728ec1d8394760e83ca39476db6db6c5438ed2d892189e3c13933008e51ca3b97e09ee5b82794709e51dcb3394e728c51c27b0760bcc1dbf730728ed73983a0f689cc1d83b7fe60e51ca384f09e51ca381ce60ec1db6db6db54ac71ba5add431287827276023f
def Q39 := M3 W V2 8 0x4f09e13dcfb04f41e13d07a0f09e13db6db6db054e7b4f9ba86260f04e4cc01e53c4f43c4f43d0f13db6db6c2a73ba7d13430f04e4aa01593c13c13dcf3027827827827827827827827827b05e40f04f40f40f40f04f04f04f04f6db6db6db02a735a5add432109e3c1393b80cf4f09e13c27a0f09e83c2784f6db6db6c15399d3e6ea109e3c13933006c51c51c51dceb0a38a3d3013c13c13c0a38a38a38a3b9ce147147708c09edd5851e24311ce30a3b4fe1471471471476db6db6db0a8731a5b216ea189e3c1393b80fe51d1384f44e51d13a2728e89ca3a276db6db6c54397d1f6ea189e3c13933007851c2784f28e51ca3b83e60ec1ca3a0f28ec1ca3b6db6db62a1cb696b750c471e09c99804568e13ca394760ec1ca3a0f28edb6db6d8a872ba5add4313c722726600da
def a71 := M3 W V2 8 0xd67992323098e8d9c5b30fe6b3c4c68fcca99884c591cc779b6db6db54cc74da02dd4313c78272660140db6ce9743e02dd430f04e4ac00bf3c13c13c13c13c13dcf3027827827ba2604f04f04f72dc09e09e41e41e41e41e09e41e09e09edb6db6db6054e934fa5add4313c782727701b9a384f28e51ca3947743cc1d8394741ec1ca3b6db6db62a1d1e96b750c4c1e09c998042b1c4f13d8731d8743db6db6c68745a5b13430f04e4aa015b3c27ba0e09e13c2784f73fc13dc5704f09e13d87720f6a4c83c27b5d641e83da8720f09e13c2784f59ec13c27ac8641e83db6db6db54bc743a7cdd4313c782727602099e13c2784f09e13dd03350609e13c2784f6db6db6c153a0cdd6d2189e3c139330080edb673fa04dd4313c7827256005f
def F27 := M3 W V2 8 0x14709e51ca3b0760e51d079476db6db6c543aed2d6ea189e3b13933006d51c51c0278278a38278a38a38a38a3b97e14714714774dc28e09ee019b330a3ba66147693c28e28e28e28edb6db6db6150eb74b5bad74313c782727701dfc718f6831c638c709e13c63b76e18ed258638c76db6db6c343acd2d87b750c3c13933008ae2150151cbb0d1b2f36db6757a5b016ea189e3c13933805851d9813c27ba5628e51dc5f14728ee938a394709ec418a3b6066afce919d1f1476a5cd2399571472e14728e2318a384f09e51ca3ac9664acc799b6db6db54dc7559bad74313c7827276024b9e13d1384f44e89c27a2709e13d13b6db6db60a9d4e903750c4f1e09c99803bb1c278c709e31dd1b348618e31c63b6db6db61a1d4687b75ae861e09c99803b3834746c4c6db6ce9f405bad74313c78272670092
def Y76 := M3 W V2 8 0x131b6d9db685b757ca82789c958019f0066db676ba5add5f2909e27256006eea9907b0765bcc1d83b07a230760edb6db6d988769a5add5413c782726600ecdb6cecf375aea8278f04e4ac00bfd4b3a7674bce8b9d0b39ee73bce6f9ccf3996730ce479c83382662ccc459887381e6f0cd9b9b0b35e66b0cd4d9a5732b65d7cb93969f2cfe59bcb29964f325e63dcdb6db6daa763b2d2d6ea189e3c13943014551c51c0a3827827ba8e04f04f147147147750c28e28e28ee33813c51e24311d3f380e147694c28e28edb6db6db6150ec75125add4313c782727701cfa384f28e51d83b0728e83ca3b6db6db62a1d8696b750a4f1e09c998036a8e13ca394728ee31983b0728e83ca3b0728edb6db6d8a875fa5add431387827266010a
def L71 := M3 W V2 8 0xe071b6db3becdd6baf90c4f1b09c99c01ebaee50750750750740f50750750775cca0ea0e141d41d41d68a0e0e489345075075075075075076db6db6db28877ba5add5f2a09e3c1393b80dff038db6d9de66eb5d7ca8278f04e4ce00f50c06475bcdb6d9dde96c55babe540f04e4ce0121b6d9dd696b757ca41e09c958017f3867759c19c33ac70ce19c33a4f0ce19c338670ce93c33a87aa3ac650ea1d43baae0cea1e8a31c638c718eb1c3394718ea1ea8db6db6d968773a5add5f2a09e272760212ce19c33baa6860c718e31e28db6db6d8687719bad75f2a09e2726600d8eaf838ead832de6db6cedf4b62add5f2a09e2726700a4
def M45 := M3 W V2 8 0x670ce19e1819c63b6db6db61a1e368235d7c862789c99802d7b2e50750750750740f5075075070d141d41c283a83a83ad141d03d03ea8a0ea0ea0ea0ea0ea0edb6db6db6510f174b608be4313c782727701bee071b6db3c4d04802f90c4f1e09c99c01eb3867763c19c338670ceec5833a4f0ce19c338670ce19cc38c730e31d43bb0e0cea1c638c718e31c33a4718e61db6db6db2d0f0f4b608be4313c4e4ec03c39c33867920c718edb6db6d868785a09005f2189e2726600b5ce19d43b6db6db61a1e0e96c1172862789c998025a8e13ca394760ec1d079476db6db6c543c0d2d822189e3c139330067f5fca0ea0e81ea0ea0e1a283a83a83a83a83ad141d03d03ea8a0ea0ea0ea0ea0edb6db6db6510eff4b5babe4313c6c27277018b
def R56 := M3 W V2 8 0x76ec1c76dc191336db679da6f156eaf90c4f1393380524c6db679ba1cdd5f2189e272560067bfd9b6d9e669bb757c802789c95801bbb5e76ac2a1882a0a81a06801c0701c6db6d9e5e96c11babe4313c782727800f2e07038db6d9e56803757c86278f04e4ce0107c0e36db6793a08d75f2189e3c13933803d67067067768c0ce0ce0ceecf819c19c19e680ce0ce0ce019c19c19c19c19c31c61c31c61e240c70c70c70c76db6db6db068791a5b046eaf90c4f1393b80f2670ce19c33867920c718edb6db6d86878fa00dd5f2189e2726600cb
def R25 := M3 W V2 8 0x31c31c31c31c31c13d21d21d21c31d21d03c31c31db6db6db6db96b75a0be430f04e4ee02334714714714714704f14750714714750750714740f1471471476db6db6db0a87aba5add682189e3c1393b80a9774ca0ea0ea0ea0e81ea0ea0ea0eee7941d41c283839224d141d03d03ea8a0ea0ea0ea0ea0ea0edb6db6db6510f534ddbabe4313c782727701bfe07038db6d9e9e6eb657c86278f04e4ce01070c064772cdb6d9e969bc55babe430f04e4ce0121b6d9e8e9bb757c801e09c958017f3867770c19c33ac70ce19c33a4f0ce19c338670ce93c33a87aa3b7e50ea1d43b24e0cea1e8a31c638c718eb1c3394718ea1ea8db6db6d9687a1a6edd5f2189e272760212ce19c33b246860c718e31e28db6db6d86879f9bad95f2189e2726600d8
def Z73 := M3 W V2 8 0xc718e31c638c709e13c63a8750e31d43a0f18e31db6db6db0d0f774b624be430f04e4cc0237df70a8620a8ef98068edf834758cdb6db3dcd2d8ab757c86278f04e4f001d118edd868eaf9b6db3dbd0b6eaf90c4f1e09c99c026f476dc34756cdb6d9ed696b757c80278f04e4ce01338e18eef5831c31c31c31c31c31c063863863bbce0c704f04f04f778c18e18e09eee7831c5475cc18e18e18e18edb6db6db60d0f674b62add5f218782727701f1c718f09e13c2784f09e13c3213c2784e31c63c276db6db6c343d8d0b6eaf90c3c13933008ce38c718e31c278c709e61c878c76db6db6c343d7d2d944550c3c139330072638c718e31c638c709e31c6384f772c31ca8eb78638c718edb6db6d8687ada5add5f20078272660137
def y25 := M3 W V2 8 0xd1b6db3e5d2d6eb4d0c4f1e09c99c01cb08e785cdb6d9f2696b75ac79278f04e4ce011380336db3e3d2d6eb59543c1392b0037783c81ec0ec0ef05981c5460760705581d81d81c303b03b03a568460740f40f0c0ec0e556076076076076076db6db6db3087c5a5add431dc9e3c1393b80f24c4600e00e36db67c39bad7431dc9e3c13933804a51c2794728ec1d8394741e51db6db6db150f834edba86278f04e4cc01b5e03283a83a83a83a07a83a83869223bfe5075070a0ea0ea0ea0eb491141d03d03ea8a0ea0f545075075075076db6db6db2887bfa5add5f218943c1393b80f5430070390c6db6cf7b375aebe4312878272670093
def P65 := M3 W V2 8 0x31c638c709ea1d438c741e31db6db6db0d0fb74b5bacc430f04e4cc01b3e37207a07a07a07a07a07a0782a81e81e103d03d03d2a81e0e40b1540f40f40f2aa07a07a07a07a07a07a07b6db6db6d9053ecd3e6eaf90c4f1e09c9dc079f81c0e36db67d79bada5f2189e3c139338041c304c150c405206801c070a40701c6db6d9f5696c85babe4313c782727800ebf0d905310540c479e2b0380e0380e068db6db3e9d2d6eaf90c79278f04e4f001efe17451b6db3e8d2d6eaf954861e09c99c020fc46507507507787c81ef0d941c34507507507613c81ea0ea0ea0f22207a83a83a83a83a83b6db6db6d9443e7d2d6eb590c4f1e09c9dc06c30966db6cf9b375aed64313c7827267007a
def P56 := M3 W V2 8 0x2a0d1b6db3f5d2d6eb710c4f1e09c99c01f37f68636db67e9a86dd6ba189e3c139338041f94c2a283a07a07a83a83868a0ea0e141d41d41d41d6922283a83a839d141d03d03ea8a0ea0ea0ea0edb6db6db6510fcf4b5babb4313c782727701cf8c01c0e071b6db3f2cdd6baed0c4f1e09c99c024a8e28e28ef25851c13c51c13c51c51c51c0a38a38a3bbce30730714730720f1471471476db6db6db0a87e3a5b286ea189e3c1393b80d1d1d13a2728e89d1394744e89ca3a276db6db6c543f0d236ea189e3c139330078790ca0ea0e81e81ea0ea0e1a283a83bc7e507507507507070540a0ea0f3450740f5075075075075076db6db6db2887dfa5add59a189e3c1393b80e6680381c6db6cfbb375aeb34313c78272670087
def X33 := M3 W V2 8 0x796cf298c4151e033cf600e0680e0381a038db6db3fdd2d6eb5d7c86278f04e4f0020d0c4606db6cff34b61edd5f21878272670081a8f219e730a826218f119e0f068f378341503126071dab3b3e75fc0e3cd6799c1a038ebb9d6706826288b6596b32cae0d0346db6db6db54fc7f79bad75f2189e3c1393b810ec31b6db3fad266eb5d0c4f1e09c99c01d631b6db3f9d0f6eb5d7c861e09c99c01d381c6db6cfe3405babe4313c7827267007ace19c338670ce19c33b5ee860c718e31e28db6db6d8687efa02dd5f2189e272660104c1de5f3cb630720f20f3073073076ffc60e60e1a183983983c8841e60e60e60edb6db6db6310fdb50e5add4313c78272770188
def D62 := M3 W V2 8 0x63a2744e89d13818edb6db6d868807a56dd5f2189e2726600bbc709e61d43a870db6db6d868805a5add5f20c9e2726600b09e09e09e09e09e09e09e21e81e81e013c13c13db6db6db6c0aa00e9f375a0be4313c4e4ee02473c13c13da83a83ad141c13d41d41d41d41d41d41c35075075075076db6db6db288801a5add5f218f04f1393b80b163863863827a43a43863b6db6db6db72d6eb417c862189c9dc03170e11e60ea0ea0e1b18718718718708f5073073076db6db6c322a8e6e5add5f2189e270f93b8095fa0cf3f9e77283bcc6507795ca0ef27941de47207bc7640f78ccf17941de27283bc26507507781cefd9def283a83bbbe776c103d41d897283968eeb9dc7283968ed99da73b36764ca0eec1903c9575eceb5941cb45d8cb95941d6cf283ad6e40f40f507507596ca0e5a283968db6db6db6aa18fff4b5babe4313c782728703efa8625085206801c2901c0701c6db6d9ff6a24b5babe4313c782727800dc
def j76 := M3 W V2 8 0x20f20f20f6083d03c83c83c83c83d03c83c83c83c83c83c83db6db6db6c42a04e9f3757c862790c4e4ee029b8390798398385075073076141cc1cc1cc1e6860e60edb6db6db63110234b5babe4312886272770135c70c7b2063863863827827827bd662870c76db6db6db6e5b156eaf90c431393b8080e384f50edb6db6db72d6eaf9004313933004263863bd560c71d031dea7063bd460c71d031c31c31c31c13de970278638278638e890ef49831d21c61c61c31c61de8f243bbbe776c061d21c31c31c31c740c77a2c18e18e09e09e30e30edb6db6db6aa5901f4b5bad05f2189e2728702dfc70c70c70c70c704f0c704f18785224018e18e18e18edb6db6db60d101b375aed05f2189e272770138c70c70c7618e18e09e09e90ec61c61c61d21d21c063863b6db6db6d834405d2d6eb357c862789c9dc050b1c31c31de9f063827863827827bd36187287287018e18edb6db6db60d10134b658dd5f2189e272770142
def w49 := M3 W V2 8 0x6384f30f1492386e18e31db6db6db0d103f375aebe4013c4e4cc019d3c2784f21f0582b85e09e13db6db6db05503b4f5babe4013c4e4cc01b18e18e18e18f2c0c70c77b4c18e18e18e09e09e09e061d885224708c18e18edb6db6db60d10374b643155f2189e27277017dc718e13c2798750ea1dc1f36db6db61a206696bf57c862789c998034b0e30e11e30e60f12488e0d861c61c1838c38c381a618718718708f08f3073076db6db6c322aa60c8f65a5add5f2189e271193b80cde30e11edc4922382e18760c1d8c3b6c61c36db6c61c4b5babe4313c4e1317700f7c1cc1dec3283a83983a83907bd7e20f30720f5075073073077aec60ef5b983077a3ca0ee098c1d41d89b1838e860e3a183968a0eec18c1c555072d0c1cc1d41d41c83c83cc1cc1d65f1838e860e3a36db6db6daa9e40bd2d6eaf90c4f2189ca1c0c0b0720f30760c1cc1e4420f30730730775fc60e41e60e60e60e60e60edb6db6db631102b375aebe4313c86272770166
def x17 := M3 W V2 8 0x2784f09e13c2790f46415c5304f09e13db6db6db05505f441babe4313c4e4cc01f38e18e18ef7b831c31c31c31c31def30638278638c3b10a448e27831c31c31db6db6db6c1a20b696c55babe4013c4e4ee03018e31c278c730f1492389618e31db6db6db0d105742dbabe4013c4e4cc01c98e31c6384f18e61e2924601c31db6db6db0d10534b5bab94013c4e4cc01c93c13c13c13deeb027827827804f04f04f04f04f2a827827827bda604f04f04f20f81605711c41e41e41e41e09e09e09e09e09edb6db6db605504f4b5babe432009e2727702219e13c2790f82c15c4304f09edb6db6d82a825a7cdd5f2009e2726600d8c77b8c31dedf0c718e31c6384f7b6c13c63af9e09e31c2798730e31cc3bd6618eef99de3390e70fc61c878c75d9c31c638c709e13cc39876db6db6d557208e96b757c802789c9d808eb1c6384f09e61e292470ecdb6db6d868821a892d5f2009e2726600ce
def z56 := M3 W V2 8 0x18e31c2784f30ea1d43b8c66db6db6c3441fd2d892f90c4f13933006963863863cd031c31c13c13dedf0638278c3b10a448e2f831c31c31c31db6db6db6c1a20f68ab75aebe4313c4e4ee02dd8e18e18ef89831c31c31c13c31c13c13def30638c3b10a448d7f831c31c31db6db6db6c1a20ee96c55bab94313c4e4ee03018e31c6384f18e61d1924d418e31db6db6db0d107342dbab94313c4e4cc01d19c19c19c19d80670670670670679a033833833833833833863a43863a43863863863863b6db6db6d83441bd2d6eaf972862789c9dc069f386738e19c33867762c19c3394f0ce19c338670ce19cc38c730e31d4384760cea1c638c718e31c3394718e61db6db6db1d106b4b5bab94313c4e4ec03bb8e18e18e18e18f340c76013c31c13c61d8287287779c18edb6db6db60d10674b651155f2189e2727701459e09e09ef7f813c13c13c13c13e2a09e09e09e09ef75813c43d881605715c09e09e09e09edb6db6db60550634fa2add5f2189e2727701ac
def F18 := M3 W V2 8 0x31c6384f09ea1d43b9266db6db6c34427d2d892f90c4e139330063e3863863863863863827863a43a43b4870c7487487aa243a4380c70c70c76db6db6db06884da5add67af90c4f1393b80bc638e818ef999f2f3e560c77c8c18ef8d831c31c31dea3063be2e7c3cf85831df07063827be0604f0c71d013defb3dde7b9c18ef6b813c31c13c61c61c61deb73018eefd9def391e720c30e21e18e3a063bd9e0c75dac18e18e18e09e09e30e30edb6db6db6aaf90974b62add5f2189e27287038fc70c7018e18e18ef8f831c31c31c31c31c13c13c13c13c31c61c61c61c61c61e14891c7f063863863b6db6db6d834424d2d85b757c862789c9dc073b1c31c31c31c31df13063863827827bdee04f0c71876214891c7b063863863863b6db6db6d834423d1585b757c862789c9dc06331df270c73a0c718e31c6384f4e04f18eac09e31c2798730e31cc3ad063bbee77ace459c7718721e31ce831c63ab0638c718e13c2798730edb6db6daab6422d0b6eaf90c4f1393b011de38c709e13cc3c5248e398638c76db6db6c34421d1285af90c4f13933007263863be3e0c70c7018e18e18e18e09e09e09e09ef71861d885224719c18edb6db6db60d10835125b155f2189e272770177
def h21 := M3 W V2 8 0xc70c70c77d6c18e18e18e031c31c31e6818e18e09e18e09e09efab831c13c31c61c61e6818e30e30e214891cb3063863863863b6db6db6d83442fd2d893757c862789c9dc088b1c6384f18e61d1924d418e31db6db6db0d10bb42dbabe4313c4e4cc01bb8e31c278c730f1492395e18edb6db6d86885ba5add5f1f89e2726600d9c1d41c83c83cc1d8307507507729c60ea0ea0e41ea0e60e60e60edb6db6db63110b34b624be4313c9427277015cc718ef938638c718e31df4b04f7d1c13c6384f7d0c31d4398730e31cc3be7e18ea1ddff398e728c61d438c718e31c6384f09e61cc3b6db6db6ab190af4b624be4313c4e4ec044f8e13c2798750ea1dc9336db6db61a215696c4970862789c998031e784f09e43d07a0f727c13db6db6db0550a74fa24be4313c4e4cc01a38e31c6384f30f1492393618edb6db6d868851a5b125f1f89e2726600d9
def P92 := M3 W V2 8 0x33833833bef60670671e0338338339d019d80670670670670c71870c789031c31c31db6db6db6c1a21be96c79babe4313c4e4ee03339c3386744e31db6db6db0d10db471babe4313c4e4cc015943943943943943943a43a4395483d943a43943943a43a4384872872872876db6db6db14886ba5add5f2690c4f1393b80bd671c70671c70670671c70671c70672c72c77dbc0ce58e0ce0ce0ce0ce38e0ce29e0ce29e0ce0ce0ce0ce0ce30f1a3030e30e30e50ee67819ca1e250c70c70c70c70671470c71878d1b6db6db6c3a21a69ccb5babe4313c4e50e05959c339c70ceb1c338670ce19ca78670ce19c338670ce61e6861cc398750e11d833a87928c718e31c6386728e31cc3cd1b6db6db1d10cf4b5babc4313c4e4ec03e983983bece50750730750720f7d8c41e60e41ea0ea0e60e3a3060e60ef5d8c1d41de073996730c60e2aa83983bebe7d4cfa78c1c745077ceca0e5a1078aaa0ec198c1cc1d41d41c83c83cc1c743073071d0c1c0eb36db6db6daace432d2d6eaf90c4f2509ca1c0cbf0720f30730761e03488e5f8c1cc1cc1c183983983beb63070d03420f20f3073073073073076db6db6db1888639bad75f2189e4a1393b80d9c1e41ec107a07a07b96e20f20f20f7d1c41e81e81e41e41e41e41e41e41edb6db6db62150c34f9babe4313c94272770177
def T71 := M3 W V2 8 0x19c338670ce19c63b08e7e6c31c63b6db6db61a21fe96b757c792109c99803af0066db687da5add5f2908427256006ec718e31c2784f50ea1d43a875e6c83c63b6db6db61a21ee96c297c862109c99803fb3833bf1e06744f0670670677e1c0ce89e0ce0ce0ce0ced13c033a27a27bf0606744f0677dfc0ce89e0cea0e09ea0ea0ea0ef09819d41d41df7722396888e09e88e89e88e0ce88e88e89e88e89e88ea0edb6db6db64550f34b5babe431dc9e27287030ace0ce0ce0cec19c0338338f019c19c19df8b033bc1e1903404f04f04f04f04f6db6db6db02a8779bad75f218ee4f1393b80c2e70ce19d138c76db6db6c3443ad1d6eaf90c4f1393300566706706760ce019c19c19d80670673a283a83a83a83b6db6db6d944439d2d6eacd0c772789c9dc04d7386738e19c338670ce19ca78670ce19c338670ce61cc398730ea1de0b06750e31c638c718e19ca38c730edb6db6d8e8871a76dd5f2189e2727601ce
def u85 := M3 W V2 8 0xfdd941d03dfb3283a83a83868a0ea0ea0ea0ec27903d85075075075a283869223f5e50750750750708ec81e81f545075075075075075076db6db6db28888fa5add5f2189e421393b8120e12c038fdba481c6db6d11b375aebe4313c842726700a798db6d117425babe4313c4e4ac00cf84700ead9b6db444d2d6eaf8f24f2109c99c023f1c6384f09e61d43a875e6cdb6db6d868887a5b0a5f2189e2726600d2ce19dfa70670ceb1c338670ce93c338670cefcf83386749e19d27a8718efcb9438c750ec27833a4f50e31c638c718eb1c3394728ea1db6db6db2d110b4b5babe431084e4ec044f9c338670ce31dfa330960ce31c638c76db6db6c34441cdd6baf90c4213933007b4c6db6881a12dd5f21884272560067
def X45 := M3 W V2 8 0x670ce53c338670ce19c3394f0ce53c338670ce19c3390f09e43c27a0f736c19c878c718e31c6386728e53c6390f6db6db6c5544fd3c6eaf90c4f1393b00f2670670670670670670670670670670670c74874870c70c70c76db6db6db06889da5add6a2f90c4f1393b80a850e50e50e50e50e50e50e0e4491520f2877f0c50e41e41ec0b8a1ca1de2b448e6b883d82872872872876db6db6db14889ba5add5f2a90c4f1393b80ea670677f3c0ce98e0ce98e0ce98e0cefe5819c19d31c19c19c19d13c19c19c19dfc7033b44f00ce90e18e90e0ce98e90f4a3f7e7eac18e90ef13819d13d21c31c31c19d31c31d31c31c31d31c19c51c51d21db6db6db6c9a226696b75acbe4313c4e50e062d9c19c19c19c19c19c19d8338067831fbb3f4e788c0ce18e18e0ce18e18edb6db6db60d112f375aed65f2189e272770175ce0ce0ce0ce0cec19c19c19c19c19c19c19c31ca4787c18e18e18e18edb6db6db60d112b4b5bad35f2189e27277016cce0ce0ce0ce0ce0cee0c7eccfcf9e1b3f860c70c70c76db6db6db068893a5add6b2f8f24f1393b809cf56c03c2e6db6d1234b5bad65f2a89e27267008f
def x65 := M3 W V2 8 0x3386729e19c338670ce19c338670ce19c8784f21e13d07b9e60ce43c638c718e31c3394729e31c87b6db6db62aa2be9f3757c842789c9d806e338e38338e38e3bfee0670671c71c79e0338338338e3833c685a3fe606706706714f06706714f14f00ce0ce0ce30e0ce38e30f1a3fde7fac18ef6b861c31de3339de06710f0671c70c71c70c70c71c70c70c70671471471876db6db6db0e88ada5b216eaf90c4f1394381a5e70ce71c338670ce19c33a670ce19c3394f0ce19c33a2718e89d13a2773ac19d1386738e31c638c744e89c3394728e89db6db6db1d115747dbabe4313c4e4ec03f59c339c70ce19c338670ce53c338670ce19c3386730e31cc38c750ee71833a8718e31c638c70ce51c639876db6db6c74454d2d6eae90c4f1393b00e760e41e41e60e60e60ec183983a83a83b9ce3075073073073073077b4c60e60ea0ea0ee718c1d41cc1cc1cc1cc1db6db6db6c62229e96b757c862791c4e4ee03e59c339c70ce19c338670ce53c338670ce53c338670ce61c63af9630e31d43bfce0cea1c638c718e31c3394728e61db6db6db1d114b4b5babe4311c4e4ec03d14709e13ca394728ebcb983b0728e83ca3b6db6db62a228e96b750c471c89c99803ff392783392783383383383383392783392783392792780677f1c0ce0ce49e49efef819c93c19dfdb033927833907827907827bc5e737c0ce41ec4f883dfd712396848e49e48e48e09e0ce48e49e48e49e48e49e48e41edb6db6db62551434b5babe431e49e27287033a
def I75 := M3 W V2 8 0x14f29f00d927a4f805d0078a794f49e93ca7c0167c0cf5f9e973c76742c53d8a314f29e93d2794f29eb418a7acc66db6db6d56b23069f3757c862789ca1807af38670ce19c3394f0ce19ca78670ce19c2790f21e51c27bc6e741c19c878c729e31c6394f18e31c6386728e53c6390f6db6db6c5545fcdd6d2f90c4f1393b00f9e7067067804c0ce0cec033833827887827907863863827b6db6db6d83445ed3e943757c862789c9dc050738670ce89c6384f6db6db6c3445dd256eaf90c4f13933005be70670676019c19c19c19c19d03c13d03c31c31c31c13db6db6db6c1a22e69f3757cb34313c4e4ee027d07907b041e81e81ee7f883c83c83e007107a07a07907907907907907907b6db6db6d88545bd3e6eaf90c4f2609c9dc05de784f09e43d07a0f73ec13db6db6db05516b4fa26be4313c4e4cc01a39c19c93c19c19c19c19c19c93c93dfff033833927833833833927833927833a27833a27833907827907827a07b9ee06720f06724f20f60cc48e48e48e88e0ce49e48e0ce49e48e49e48e41edb6db6db62551634b5babe432109e2728702e5
def r43 := M3 W V2 8 0x19c19e03b033833c06e06780ccc0339680ce3a033c01e0670670670670677e1c0ce4a8338aa0ce90e18e90e18e90ef23831e02f243bb060674870c70c70c70c75aec18e5a0638e80ce09e18e90edb6db6db6ab7919f4b5babe59a189e2728702f5cec033833833833833833833833bc860c775fc18e18e18e18e18edb6db6db60d119b375aebe59a189e27277015cce0cec033b00ce0ce740670670670c74870c70c76db6db6db0688cba5add5dacd0c4f1393b8094e70678e0338338338c3943863b6db6db6db72d9437566862789c9dc03671c31c31c31c31d863863863cd013c31d21c61d21d21de3f063863b6db6db6d834464d2d6eb317c862789c9dc058338a78338a78338a78338a78339278339278339278339278338338338a78a7bffe06706706706706714f10f809c0ce29e21efb1813c43c13c83dd170338878638638638638338a38a7863887b6db6db6d855463d3e96b757c862789ca1c0ba20f20f5076141d41d41dd13107a83a83ad141c83c83e023283a83a83907a83a83a83a83b6db6db6d944462d2d6eaf90c4f2609c9dc06931c6384f09e61d43a87743cdb6db6d8688c3a5b135f2189e2726600d2
def W18 := M3 W V2 8 0x19c19c19c19c19c19c19c19c19c19c19c19c19c19c61c61c31ca1c31c31db6db6db6c1a236e96c8dbabe4313c4e4ee02e99c19d80670670670c71870c72870c70c70c76db6db6db0688d9a51236eaf90c4f1393b808d670ce740ce19c338674e0674e0670ce19c3386744e89c63a2744e89de4b06744e31ce831c638c718e31c3384f18e89db6db6db55dc8d7a46dd5f2189e2727601f7cec0338338338338638c3863c4818e18e18e18edb6db6db60d11ab4a1bad75f2189e272770124ce0ce0ce0ce0ce0ce0ce0ce5506706706706706740f20f20f20f04f04f04f6db6db6db02a8d3a5add5f219044f1393b80bee0ea0e41e60e60ec183a83a83983983983983cd0c1cc1d41d41c23b183a83983983983b6db6db6d8c4468d2d6eaf90c4f2489c9dc06870e30e30ea0e30e30e30e30e30e30e11e30e60e30edb6db6d86455cc1920434b5babe4313c4e252770142c38c38c3a838c38c3b1876db6db6c61c4b5babe4313c4e1217700cc
def x87 := M3 W V2 8 0x98db6d1d7439babe431344e4ac00cf8e31c6384f09ea1d43a8750ed71863b6db6db61a23a696c517c862689c99803cf3833c0e60674c76019c19e037033c0de0674c706744f0670670670674c706706744f0674c70674870c74870c7487795c90f033831d31c19d21c31c31c31d31c31c31d31c31d31c19d11c31d21db6db6db6c9a239e96b757cbb4313c4e50e05e39c19d806706700ce0ce0cf035819c19c19c19c19c19de530c818e18e18e18e18e18edb6db6db60d11cb375aebe5da189e272770199ce0ce0cf035819c19c0338338339d019d80670670670670c71870c789031c31c31db6db6db6c1a238e96c9dbabe4313c4e4ee03279c3386744e31db6db6db0d11c348dbabe4313c4e4cc015987187187187187630e90e90e7410f187487187187487487090e30e30e30edb6db6db61911bf4b5bace5f2189e272770179ce3a033c0be816d02b819c19e053033833833c0666019e0170338338e80cf027819c19c19c19c19c61c31dea30c3c0960c77c1c30e18e50ef27819ca1c31c740c7811c18e18e18e18e0ce09e18e30edb6db6db6abd91bb4b650dd5f2189e272870304
def o19 := M3 W V2 8 0x670670670670673a033b0c19c19c19c19c19c19c19c19c31ca4797c18e18e18e18edb6db6db60d11f74b5badc5f2189e272770193ce0cec19c19c19c19c19c19e0c823d041a0973cb60c70c70c76db6db6db0688f9a86dd6baf90c4f1393b80a8f6ec0131b6db47bd4387b757c862789c99c022608f283a07a83a83b0a0e1a283a83a83a83b7fe40f5075075075a28386922411650750750750708ec81ea0ea0ea0ea0ea0ea0edb6db6db65111eb4b5babe4313c9a27277021edfd83b769236db68f39bad75f2189e4d13933804ae38c709e13cc3a8750ed719b6db6db0d11e34b628be4313c4e4cc01a59c33c1060ce19d638670ce19d278670ce19c3386749e19d63a8718f03d9438c750edff833a8718e31c638c758e19ca38c750edb6db6d9688efa5add5f2189a27276020dce19c338c781fcdfd8638c718edb6db6d8688ed9bad75f2189a2726600e0
def B38 := M3 W V2 8 0x1871871877d6c30e30e30e30f04b861e240726821e30e21e30e30ec0c3bcf6891d370878c38c38c38c3b6db6db6d864485d2d87b757c862789c9dc074e053407682dc71ce3af0a794f82bc71dfcf3f1e7c6cf61a0ab1c77aacf3b9d2f14f62ac71cf871ce388fe38eb7b96bf14f29e71d66736db6db6abf9213375aebe4313c4e50c04539c19c19c19d80670670670670670c782cd0539e73063863863863863b6db6db6d834483d266eb5d7c862789c9dc05af81c9236db69059bad75f2189e48139338041e70ce53c338670ce19c3386729e19c3386744e13d13a2744ee95833a270ce53ca394728e89d1386728e53ca3a276db6db6c55481d206eaf90c4f1393b00f261c61c61e2407269053861c43c61c43c61c61d879bd123a4e10f1871871871871876db6db6db0c8901a1edd6baf90c4f1393b80ca7002636db68ffa4d0f6eaf90c4f139338040672c7067827c0ce0cf04d819cb1d80670670672c706724f06724f06706706706706724f0672c7287952093410e0672c72870c72870c7287798c0ce50e18e18e18e18e58e0ce28e18e50edb6db6db62d11fb50e5add5f2189e2728702d7
def P31 := M3 W V2 8 0x338e38e380671c70678d0b4836c0ce0ce0ce0ce0ce38e0ce29e29f06b819c53c19c19c19c53c19c19c19c71c61e34834d067819c61c31df230c3863bd06752c0ce21e18e18e38e18e18e0ce28e18e30edb6db6db61d12375125add5f2189e272870306ce19ce38670ce19c3386729e19c338670ce19c3398718e61c63a8774fc19d438c718e31c6386728e31cc3b6db6db63a246696b757a862789c9d8073b386738e19c338670ce19ca78670ce19c338670ce61c6398718ea1dd4706750e31c638c718e19ca38c730edb6db6d8e8917a5add5f2149e2727601cec1c83cc1cc1cc1d8307307507507750c60ea0e60e60e60e60ef8f8c1cc1d41d41dd3f183a83983983983983b6db6db6d8c448ad2d6eaf90c4f2709c9dc079b386738e19c338670ce19ca78670ce19c338670ce61c63be7e30e31d43c1960cea1c638c718e31c3394718e61db6db6db1d12274b5babe431384e4ec03bb4709e51ca3947724cc1d8394741e51db6db6db1512234b5ba86270ec4e4cc01e99c71c71c033c13606781cc0ce0ce0cf061819c71c19c53c19c53c19c71c19c19c53c19c71c19c19c19c71c61df670638c38c3c17e0c71c70c779fce9d819c43c31c71c31c31c71c31c71c31c31c19c51c31c61db6db6db6c3a243e96b75aebe4313c4e50e06499c19c19e06b033833833833b00ce0ce0ce0ce0ce0ce18e50e50e18e18e18edb6db6db60d121b4b64cdd5f2189e27277017d
def R49 := M3 W V2 8 0xa1c23ca1ca1ec850e11ec0e50e81e50ec143943943943847943943c1ee287607650e1b6db650e25add43198782d088bb80c0e0e41e60e60ea0ea0f07b8c1cc1d8307307307307507307507307307660e1983b307060f2d6eaf90c4f0d0445dc05a70e23d8398741ecc398760e61d9870d98712d6ea18781a088b30065e38639c38638638638638639478638638638638638639838c39838c3a83c1de0c7507187670e061c61c61c61c31c61cc1c61c31ce1d80c73870c73870c75870c73870c728f0c738730783ac18e70f2d6eaf90c4f0880061c0af68708f28728760760728740f650e0a1ca1d828728708f287287287839c50ec0e50f2d6ea189e3c088005dc05530720f3073073073073075075073a183a83983983a83a83c1ce307660e0c1cc1cc1e5add5f218a04f088bb80abd1c2794728ec1d8394741eca3828f2d6ea18a03c088b3005a41be831d05da0a340ee818d01fa02b403e800cffd9fe33fa67e4cfb99f6b3e6e7b1cf579e873a9e62ecc5797832e5e5becb6196a72d0e59dcb359b6db6db560c91da5add5f2189e27296024f
def l46 := M3 W V2 8 0x50e11e50e50ec0ec0e50e81e50e50e11e11e50e50e50e06f981d81d943b6db650edb72d6ea189e3c138445dc05768e28e28e28e28e28e28e88e28f08f08b851d11c51d51c51d51c51d51c51e51c51d51c51d51c51d51d11c1270a39838a3c238a3983a23c23983b707028ea8e28ea8e28f28e28e28ea8ea8f087851d11e941471476a8e1babe4313c5a11060c3817dd1c51c51e11c51c51c51c51c51c51c51c1230a3c238a3b507028e28e28e28f085851e11e11e11331470dd4313c782d088305dc06564f09c9392724e49c9392724e49e1392724e49c11f1276c1c3750c5d278b4222cc020b4e29c538a714e29c53a2714f09e10b0a744e29d538a754e29d538a794e29d538a754e29d53a27046c29cc38a784e29cc3a2784e61db870dd5f2449e2d088bb00fd538a714f09c538a714e29c538a714e08b853c2714ed4386ea449e3c1684459803e703903cc0e607840c607303981d40ea07390c0e40f303981d40ea0783fc607303b0607303981cc0ea07303903cc0e60783ec607303b30386db6d981db303896b757c863313c5a111880246c0f04f04f04f04f04ee48278278276078278278278278276209e09e09db827704ed81c3757c863193c5a111770164
def I14 := M3 W V2 8 0x43c43c43d81c43d03d81d81c43c43e137303b03b0c0ec0e21ec0e21ec0ec0ec0ec0ec0e00d9b0386db6db03b6d81c4b5ba861e0c05a1117701bfc38c3847847983a83a83c26e1876061c61c61c61c61c61c23c61cc1d8c386db6db630e25afd5f2189e2d088bb80b2e1c4788f60e61d83a0f30ec18730e61cc388f30ec1d9870db6db30e25afd430f05a11166011fce38e0ce38e0ce0ce38e0ce38e0ce58e0ce0ce0ce0ce0ce38e0ce29e0ce29e0ce0ce0ce0ce0ce0ce38e30f097819c61c31c61c31ca1e12b033943863b1c7618ec71c0638638638638338638c3863cce5add5f2189e1118702bcc1c83cc1cc1d41d41e127183983983983983983a83983a83b307060e60e60f2d6eaf90c4f258445dc050a8e28e28e28e09e09e28e28e28f093851c51cc1c51cc1cc1c51c83d8a3b628e051e672d6ea189e3c088bb80a9d1c2794728ec1d8394741e51d947051e5add4312c781116600bfc38c39c38c38c38c38c38c39479438c39438c3a438c39838c39838c3a83c23e28750718738718738718758718758718728f28728f187387307038c30ece1d8c3b187630ec61d943b187660ec61dcb5babe4313c4e1118702b8
def D42 := M3 W V2 8 0x215b20f60f0ab983b0760f446c1c3076c1c4b5baa82785c222cc019bbad75413c2e1115600418c854c04b62add5405c222ac00bf2d6ea902e111450039a384f28e51d83b0728e83d947051e5cdd4313c781116600b4a384f28e51d83b0728ec1d07b28e0a3cb5d086278f0222cc017f4709e51ca3b0760e51d07b28e0a3cb5ba95278f0222cc016903c81e40f503a81d40ea0784fc40f6140ea0759140e40f207c276503a81d40ea076140ea07207a81d40ea07207a81d40ea075038e8a07503803e6a070db6db6a076d40eda81db503896b757c86278c05a111880299
def E50 := M3 W V2 8 0x42f6856c1c2a451bad74313c7817088b38042405ba862785c222ac00850c85cd0b3a1570d06914025b156ea187817088b3805142c6854c68692804b5ba801e05c222ac00fd0b5907b07859cc1e8883d83b60e183b079bb750c4f0b844598031f75b2862785c222ac0083190b184de2add4305c222ac00b9376ea002e111450039
def F79 := M3 W V2 8 0xa1c23ca1ca1d81d81d03ca1d828728728728708f28728728704dc50ec0eca1c36db2876db650e25b044313c782d088bb80c0c32e40f607864cc0ec0ec0f42303b0c0ec0e1ef981d03d81d81d81c133303b03b03c2be6c0e1b6db03b6d81db6c0e25add5413c782d088bb80e04bd0ad8375aea8278f05a111670067a2431e10c5a15706d896c55baa81e0b4222ce01270a983625add520f05a11156005dc4b5baa81e090222ac008f23827923b048e48e48e48e09e48e48ec0e48e48e48e095981c91d03d9238648e091db96b750c6e278f0222ee02c10bf903d81e177303b03b03c2dea1181d03d03e15f303b03c29e60715284852cc0e81e81f0a3981db0386076c0ed81c303cb5ba86278f02e1117701d1
def Z30 := M3 W V2 8 0x30e30f6418718708f08f08f86ec30f0d5861e1930c3b030e30e30e30f0db861c61c61c23c61e17731870c61db6c61db6db18712d8ab750c3c168445dc07830e61c47987869c61e18f18760c398730e61c4798785cccc386cc3b6db661c4b5ba801e0b4222cc02738730e23cc3c34630f0c5998730e23cc3b30e19876cc3896b750c3c1204459803de1af207b03c356607a1103d81d81d86076070f8cc0e81ec0ec0ec0e09f981d81d81e16f36070c0ed81db6071376ea189e3c168445dc06a27685ac1bad94313c782d088b38033d121a70868d0b3809bc55ba861e0b4222ce01150b1809bb75003c16844558015e6edd430f048111560042
def A12 := M3 W V2 8 0x10ed940ea07503a81d01ea07503a81c3235038503a81d40eb2281c3248499140e80f407d48a07503b0a0750387d6503a81c35b281d40e18f940e80f503a81d40e0ad940ea071d140ea072d1a81c36d40eda81db6d40edb503b6a076d40e25add5f2189e3c168446200cfec0b06402a0636055c0e0681bad75f2189e3c168445e002c287287874c11f0e5823ca1c23ca1ca1e1c7143c37e28728760784fcc0f0d9981ca1e19f303a07c33660728784acc143c23e28710dc50e1f38a1c2b70478506287089c50e0a981bb029e287861cc0f0c18a1dc22e050eca1d847b08f650ee0ff32876c0ed81d943b83bc25add4313c782d088c381cbd0e11e50e50e11e50f0e7a197143943943b050e50e11e50e50e50e0a58a1e17f3287650e50eca1c375ae86278f05a111770187a3a17b080b750c4f1e0b4222ce00cf1e11e11e11e81e11e81e11ec04784784784784784784fe08f08f08f050c11e81ec23c047b08f611e27cdd4313c782d088bb80c750e11e50e50f0e1981d81ca1d03d81ca1d828728728728708f287287287037c50ec0eca1c36db2876db650e25add43128782d088bb80d461c4788f60e61d83a0f30ec18730e61cc388f30ec1d9870db6db30e25b12430f05a11166011f
def P88 := M3 W V2 8 0x18718708f08f307507507870c30ec0c38c38c38c38c38c38478c3983b1870db6db6c61c4b624be4313c5a111770165c3861c30f0fb830e1870c3861c30f32061c11e187047823e1f3061db109222437e0c3b01870c3861c740c3861e1ef061c30e1870c3861c11e187183b0c3861876c30edb0c3b6db6d861c4b62add5f2189e2d088c40152e1c61c23c61da492269061d818718718718718718708f187307630ec61db18710b6eaf90c4f168445dc05270e30e11e30ee249121bb0c3b030e30e30e30e30e30e11e30e60ec61c3630edb6db630e25add5f2009e2d088bb80b3e1c61c23c61dc4922436e1876061c61c61c61c61c61c23c61cc1d8c38630ed8c3818796b757c8627890222ee02bd81c81e6076c3503a81cc0e607303a81cc0ea07303b0607303981cc0ea07303903cc0e60730382be303981c74303981c7466070db6db303b6cc0ed981db303896b757c862790c5a11188024dc3861c30e1870c3823c30e9076d20e030ec061c30e1870c3861c740c3861e1e3061c30e187047861c60ec30e1b61876c30edb6db618712d6eb417c86278b422310040f8708f6d41c0c3b030e30e30e30e30e30ea0e30e60ec61c36c61c0c3cb5babe4313c40111770129
def l41 := M3 W V2 8 0x1c39c3c436587587885d1058a3e2071479c3947ac3a479c3c40687ed0f5a1e743be875c51f0a18e1e1333070f0918e1c4531c387de3870d9cb0e1958e1c2bb147851638708cc0df816b1c3b846c0e1d9c3b5876b0eca3d947b841cce1d9c3b83cc25add5f2189e2d088cb81a961c61c61c61c61ce1ca1ca1ca3c61c61c23c61cc1cc1c61c61e1db43a628720f1873871873871873876061ce1c61ce1c61c3270c39c39439478c39c398382ce187630e70e30ec61ce1c61c61ca1c61cc1c61c61d9c386eb5d7c86278b42230e05f5870c3861e213061db01870c3823c30e3070c3941c30ec061c30e1871d030e187883c1870c3861c30e187047861c60ec30e1861db0c3b6db6db618712d943757c86278b422310046187611ea0e30ec0c38c38c38c38c38c38478c3983b1876d8c3891b757c86278b4222ee022987630ea0e30ec0c38c38c38c38c38c38c38c38c3b1870db187030f2d6eaf90c4f130445dc048f0e1876c061c30e187483861d20e9070c3a41c30ec061c30e1870c3861c30e191830e1871d030e1871d030e08f0c3a41d861c36c30edb0c3b61876db6c30e25add5f2cd0c4f1684462009229c29ca3c29c29c29c29c29c29c29c29c29c83c23c83c23d03e1cb053907853947b014e51e14e51e14e51e14e51e14e91e14e51e14e51e51e143829ca3c83c1630c3b28f030e30e30e30e14e51e30ec83c61c61d94789f3757c86278b42230e05f381c81e60760c0ea07503c38e303981cc0f0ff8c0ea07503903d40e60760c0e607303981d40e607207981cc0e6073038e860730381c666070db6db66076cc0ed981db303896b757c86279285a111880275
def L46 := M3 W V2 8 0x61c61c23c23cc1d41d41e23b0c38c3818718718718718708f18730718718718718708f08f3073076db6db6db0c9113a5aed5f2189e2d1393b80e261c4788f60e61d83a0f30e61c18730e61c4798760e61cc388f11ec1d83b6db6db632444696bb50c3c1689c9980587071839c1c60e3071838c1c60e50f2838c1ca0e3074838c1cc0e3073038c1d40f1198a0ea071839c1d81839c1c60e7071839c1c60eb071839c1ca0e50f1839c1cc0e0b9860e7071839c1c60eb07183ac1c60e50f283943c60e707303c45e183b383b183b183b183b183b283b183b303b183b183b383b96b757c86278b44e111980402a0e10f283941d80ec07283a03ca0ec141ca0e507087941ca0e50705bc507603941ca0e10f087941ca0e50788acc07603b283b6db65076db650772d6ea189e3c1689c22310044781c81e607303a81d40f1158c0e60760c0e607303981d40e607207981cc0e607303c44e303a81d40e40f503b30386db6db303b66070cc0ee5add5f2189e2d0c044620083f0710f60730740f30760c1cc1cc1cc1c43cc1d81cc1cc1e223303b03b3070db6db3070cc1dcb5ba861e0b430111770172c38c3847847983a83a83c4461876061c61c61c61c61c61c23c61cc1d8c386db6db630e25aed5f2189e2d088bb80b2e1c4788f60e61d83a0f30ec18730e61cc388f30ec1d9870db6db30e25aed430f05a11166011f
def G77 := M3 W V2 8 0x60e41e60e60ea0ea0f12b8c1cc1cc1cc1cc1cc1d41cc1d41cc1cc1cc1db6db6db6c62425e96b757c862792c4e4ee02dd4714714714704f04f147147147895c28e28e60e28e60e60e28e41e28edb6db6db615212b4ce5add4313c7827277016da384f28e51d83b0728e83ca39476db6db6c54849d2d6ea18963c139330072d3853953853853853853853953853853853853853853913853913853a13c49e0a72270a70a72a70a70a70a72a70a70a72270a71870a74270a72872274276db6db6db6e66dd5f2189e2d13943813053853853853853853853a13853853853853a13b6db6db6db7336ea189e3c1689c9dc043609c51c51e09e09e09c51e09e09e09e09e09e09cd1c51cd1e09cd1e09cd1e09cd1e09d51d51de904e68f04e49f04e60f32413c13c13c13e83c13c13d078a38a39a3c138a38a3c138a3c13c139a38a39a39a3af209cc1dd8386db6db6db6e5add5f218ea4f16943819be07207981cc0ea07503c486303981cc0e0c0e607303a81cc0e40f303981cc0e607503a81c81e40f303981c6c303981e23f181d40ea07207a81db6db6db6c61222f372d6eaf90c4f1689c3051004c583887b03983a07983983830730730710f30760730730710f10f60760730730788ecc0ec0edb6db6d8c488acdcb5ba861e0b44e1827701ad
def D89 := M3 W V2 8 0x28e13ca394760ec1ca3a0f28edb6db6d8a90a3a5add4a93c782726600dac0ec0f01f01e81e81ec0f01ec0ec0ec0ec0ec560780f40f60760760760760746b03b03c3581d81c36db661227736db72d6ea18da4f1e0b49dc071b03c07b03b80f40f6c0ec0ec0f1560761b6db6c0edb6070d81c396b750c4f1e0b4022ee023303c81e40f503a81d40ea0789bc40f6140ea0759140e40f207c4d6503a81d40ea075038503903d40ea07503903d40ea07503a81c74503a81c027103c81ea07503903c81ea07503b48a07503a81cb4503a81d456db6db6db6ca121434b5babe4313c602d13944019743c43c43d81c43d03d81d81c43c43e267303b03b03860710f60710f607607607607607008c21e21e21e21ec0ec0ec0ec0ec0e956db6db6db30909fa5add430f0602d1393b811261c61c23c23cc1d41d41e2670c38c3818718718718718708f18730718718718718708f08f3073076db6db6db0c909da5afd5f2189e2d1393b80e261c4788f60e61d83a0f30e61c18730e61c4798760e61cc388f11ec1d83b6db6db632426e96bf50c3c1689c998058738e38338e38338338e38338e38339638338338338338338e38338a78338a78338338338338338338e38c3c4be0671870c71870c7287896c0ce50e18e18e18e18e0ce28e18e30edb6db6db61d21334ce5add5f2189e2728702be
def G54 := M3 W V2 8 0x25229b36dc2ce7378ab750c270b92b003bedc2c67376ea004e1724500538a4c83d83c51e60ec1d83b07a230760edb6db66242be6e5add5413c4e1726600f8db70ad9b75aea82789c2e4ac00bf291459b6e157396c55baa81385c95801df6e153396b7548270b9228029d1c2794728ec1d8394741e51db6db6db15214f4b9ba86278f04e4cc01b54709e51ca3b0760e51d83a0f28edb6db6d8a90a5a5ae84313c782726600e5
def C22 := M3 W V2 8 0x91c13c91c91c123923923923827923923b0392392392382ee60724740f24724736303b6db6db6d894861d2d6ea18dc4f1e09c9dc067a2b7207b03c55e6076076078a9d42303a07a07c52e6076076070c0ec0f143981c54a12283303a07a07c4fe60760760746b03b6db6db6612183372d6ea189e3c1385c9dc08622b345260e15228db6e17f36eb5d0c4f1e09c2e4ce014bb6e17b380b750c4f1385c958017e29155a29f451e0341a45038db6e177396c55ba861e09c2e4ce019314da28b03434941c6db85cce5add400f04e1725600a18a8c83d83c53e60ec1e8883d83b076db6db31216f37376ea189e270b9330076edb85acdbad94313c4e17256005f
def U27 := M3 W V2 8 0x114d836db869d376ea00782d1392b00396db868ce6edd430f04e24256005fa1c23ca1ca1d81d81d03ca1ca1c143943943847943943943830628760728728708f08f28728728762b03b03b6db6db6d8a4867d2d822189e3c1689c9dc079a2cf207b03c596607607607a1181d81c30387e660740f60760760705fcc0ec0ec0f14b90c51103d03d81d81d81d8ac0ec0ec0ee46db6db6db3090cda5add5413c782d1393b8113ded1498431b6db865cdd6baa09e3c1689c99c024689163845868a3cc446231b6db864d2d8ab75503c1689c99c030228b262636db863d2d6ea90782d1392b003fedb862ce5add540f04e24256005f
def p99 := M3 W V2 8 0x187187b20c38c3847847847c5f61878b8c30f165861c61c0c38c38c3c5ee18718718708f1878abc30e30e30f179861c61d2a30e11e11e82a18db6db6db61921bf4b62add430f05a27277024dc398711e61e2df1878b1c61cc3830e61cc388f30f1558c39875530e23c47a1518db6db6d8c90dda5add400f05a27266017cc398711e61e2db1878b0c61cc380e18730e61c4798730e61db6db6c6486dcdcb5ba861e09c484cc02778730e2c30f81cc398730e61cc3aae07c0edb6db6d8c9177a5add430f05a232660101d8b0c3e0730e61cc3b30e19876d98712d6ea18782d098b3005ec5ce40f6078b8cc0f42207b03b03b0386076070fdcc0e81ec0ec0ec0e0c5981d81d81e2a7303b03c5581d81c36db6db6d98486cd376ea189e3c1689c9dc07a70e8a8cdb6dc35e6eb650c4f1e0b44e4ce010b448b7c22db453e8a06db6e1ab4de2add430f05a2726700b1
def W26 := M3 W V2 8 0x118d940ea07503a81d01ea07503a81c32281d40e140ea07503ac8a070c921264503a03d01f52281d40ea070a070ffca0750386d6503a81c333281d01ea07503a81c1a7281d40e3a281d40e5a20c488a07503b0aa07503b8880f407a81d40ea0761540ea072d140ea072d1b6db6db6db284877d2d6eaf90c4f1e0b44e51007d1605832015032f03460703410636db6e1db375aebe4313c782d1393c006f50e50f189823e30b047943847943943c60e2878bfc50e50ec0f137981e2eb303943c5ae60740f8b4cc0e50f12da24f0287119c50e1fd8a1c2c7047852628708dc50e0cf81c303362878afcc0f15d8a1d1528755023d1508f454a1d5428761624301de60789ecc0ee236db6db6dc466875d2d6ea189e3c1689ca1c0f468708f28728708f2878c3d1678a1ca1ca1ca1c143943847943943943832e2878adc50e50e0a1ca1ea850edb6db6db62921d3375ae86278f05a2727701dac9a2b336db70e7a02dd4313c782d139338042c7847847847a07847a07847847808f08f08f08f08f08f0a3c11e11e11e0c7823d03c23c23c047b6db6db6d825872d3e6ea189e3c1689c9dc06f68708f2872878c0cc0ec0e50e81ec0e50e50e0a1ca1ca1c23ca1ca1ca1c0e7143b03943943847847943943943b1581d81db6db6db6c52438e96b750c4a1e0b44e4ee041b8711e23d8398760e83cc3987061cc398711e61d8398730e23c47b0760edb6db6d8c90e1a5b12430f05a272660161
def Y19 := M3 W V2 8 0xc38c38478c3983a492269061c61c0c38c38c38c38c38c38478c39838c38c39d061c61c183b6db6db6d86487dd0b6eaf90c4f1689c9dc06bb0e30e11e30e60f1248917d861c61c0c38c38c38c38c38478c39838c38c3a5461c61c61c23c23cc1cc1db6db6db6c3243e696b757c80278b44e4ee03ab8718708f187307892448bdc30e30e0c1c61c61c0c38c38c38c38c38c38478c39838c38c38f061db6db6db0c90f79b96b757c862789c484ee038187187307c07c078bcc30e30e30e30e30e95187187187c07c073073076db6db6db0c9197a5add5f2189e2d1193b80b56de03e03c5de187187187630e1b1870db6db18712d6eaf90c4f1684c5dc03a703903cc0e60760c0ea07503981cc0e607503981d40e6073038303981cc0ea07303903cc0e6073038356303981c74303981c74303981d40ea07207903cc0e607303b0a6073038e86073038e8db6db6db6d8c243d696b757c862790c5a2728802f6c3861c30e1870c3823c30e907183a41d20e030e18701870c3861c30e3a061c30f191830e1870c3823c30e3070c3861c30e1871d030e18761430e187047823c60e3076db6db6db6c1921e74b5bad05f2189e2d139440154e1c23cc1d41d41c3630e30e061c61c61c61c61c61d41c61cc1c61c61c7830edb6db6d864878cdcb5babe4313c4e20277017f
def p27 := M3 W V2 8 0x30e1870c3c6b60c3861d80c3861c11e187183861ca0e1870c380c3861c740c3861e357061c30e1870c3861c11e187183861c30e3a061c30e9a061c30e1870c3861c11e187183b6db6db6db60c910ba5b286eaf90c4f1689ca200b230e30e11ea0e30e30e061c61c61c61c61c61c23c61cc1c61c61ce830e30edb6db6db619221348dbabe4313c5a272770176c38c38c3a838c38c38c38c381871871871871871871871871871871871e0c3b6db6db619220f372d6eaf90c4f138989dc060b0e1870c3b01870c3861d20e187483a41c30e9070c3861c061c30e1870c3861c337061c30e3a061c30e3a061c11e187483861c30e1870c3861d340c3861cb40c3861c740c3823c30e9076db6db6db6c19220b4b5babe59a189e2d139440173d3853947853853853853853853853853853907847907847a07c6160a720f0a728f28f014e51e14e51e14e51e14e51e14e91e14e51e14e51e51e14b829ca3c83c1af0c38c38c38c3853943947947818720f6db6db6db14b103a7cdd5f2189e2d139438188607207981d8303a81d40f1838c0e607303c68e303a81d40e40f503981cc0e0c0e607303a81cc0e40f303981cc0e6071d0c0e60703ac607303a81d40e40f207981cc0e3a181cc0e6071d0c0e607615b6db6db6db184880d2d6eaf90c4f250b44e51006158718708f08f3075075078c0c30e30e061c61c61c61c61c23c61cc1c61c61c61c61c23c23cc1cc1db6db6db6c3243fe96c497c86278b44e4ee0389870c3861e33f061c30e1870c3861e640c3823c30e08f047c6760c38c1d88491122ff061c30e030e1871d030e1878cdc1870c3861c30e187047861c60e1870c38e81870c3c6660c3861d150c3861c30e08f0478c1c60edb6db6db6d83243f696c55babe4313c5a272880349
def T22 := M3 W V2 8 0x1b6db96c31baa81e0b4958014e606db6e672d6ea90782d256005ea0ea07283941ca0ea07503941ca0e507283941ca0f1b9940ec141ca0e3a141ca0ea2941ca0ea07503c6de283941ca0e5072838283941db6db6db6db6e672d6eaf90c4f180b4a2008da43a43a43a43a43a43983a43b03a43a43a43a54c1d21d21e36b18398398384876db6db6db6e672d6ea1878301693b80b9e3863863863863863a23a238638c38c3943943c6d60c70c70db6db6db6dcce5afd5f2189e2d2770137c718e31d23a4718e61c6398760e31c6386db6db6db99cb5fa861e0b499803ab873878d8cb0eb0f1afa353147c69e28f38728f58748f3878d2d1a1a32b464e8c7d18b8a3e2731c3c4c6894c0e1c4831c388063870ddcb0e19f8e1c2cb1478536387090c0e381b71c3aaa70eba2c3b2ab0eda147aaa51eaa9c3c496891c0799b6db6db6e237443e96b757c86278b44e52e070b8718718718718738728728728f18718708f1873073071871878c6d1898a1c83c61ce1c61ce1c61ce1ce1c0c39c38c39c38c3867618738728728f18738730706cc30e70e70e061c61ce1ce1ee830e30e30e30e50e30e60edb6db6db639221b375aebe4313c5a272870341
def M67 := M3 W V2 8 0x63863863c7360c70c70c70c70c74474474478e5c18e18e86063c7060c70c7018edb6db6db6dcce5b156ea18782d2770177c718e31e238c718e31e37f0c718e063b6db6db6dcb618dd430f05a4cc01c78e31c638c748e31c63a3063c6f618e31c36db6db6dcce5add400f05a4cc01d9471471474471471471475a0a38a3a238a3b038a38a381473076db6db6db6e752d6ea189e3c1693b809f51c51c51d11c51c51c51d6828e28e88e28e60ec0e28e28e051db6db6db6db99cb60886278f05a4ee027d83c70e30760730730730772183c70630730730730772183c8860e60e0c1cc1db6db6db6db99cb5baa8278f05a4ee02e1181b6db72d6eb61504f1e0b499c01ae37f46f64606db6dcce5b156eaa0782d267008a
def y76 := M3 W V2 8 0xa0f1dd8a0e507550a0e507710a0e507283941ca0ec07283941ca0e507283b485070685072838283941ca0e3a141ca0e5a141ca0e07222468507603b01cd4283941ca0e0a0e507283941ca0edb6db6db6db73396b757c86278f05a51005bf0c4310c00e038860381b6db6e5add6c2f90c4f1e0b49e002de8eaa0a3c7661471471470b6c88e8a8278278a3a238a3aa828f1d79548eac28e28f1d3851e39f0a38a3a23c6e61478e4c60ee21839838a3c71e3076078e2c60e28f12da24f0147147147447147147072c28e60edb6db6db6dcce5add4313c782d287030ea38a38a38a38a38a38a38a38a38a3ad051e11c51c51c51e3870a38a381471471471476db6db6db6e5add6c2189e3c1693b80c4d1c51c51d11c51c51d11c51cc1c51d81c51c51c51c0a3b6db6db6db73396b750c4b1e0b49dc04a61394709f09e13c2728f09f07c27a8f09e13c2789ec1e13c27a8f09e13e0f84f09ea3c2728e51e25742728e51e1394784f51ca3c276db6db6db96b750c4b1e0b49d808328e28e28e28ec0e28e28f1d18c1c51cc1cc1c51d81cc1c51c51c0a3b6db6db6db73396b750c4a1e0b49dc05431c638c748e91c6398718e61d838c718e1b6db6db6e672d89218782d26600ea
def m29 := M3 W V2 8 0x104e60f04f04f04f04e41f04f04f04f04f04e60e3a413c13c13d83c13c13e83e83c756827a0f8273071d209f03e09ec1e09ec1e09ec1e09f41e09e83e09e83cc1cc1e25f413983c13c13983c13983d83c13983d83c13d83b6db6db6db72d6eaf90c4f258b4a1c0cbf071838c1c60e507183b01c60e3071838c1c0c1ca0e5078e9c3071838c1e3d70c1ca0e507603941c60e3070307183b6db6db6db6dcce5add5f2189e4a1694400fbe3863863863863863a23a238638c38c3943943c7460c70c70db6db6db6dcce5b125f2189e2d2770137c7063a380c7063c79e063831c18e0c7063831c18e0c7063831e34063831d08e0c7423a11e3cb031c18e1870c3b105212473e063831c031c18edb6db6db6db73396c55babe4313c5a51004978e18e18e18e18e18e18e18f08e18e18e30e30f0a4491cd831c31c063863b6db6db6db72d863757c86278b49dc058f1c31c31c31c31c31d11c31c31c61c61e1489239706386386db6db6db6e672d6eaf9004f1693b8099e0e307183941c60ea071838c1c60eb20c1c60ec0c1ca0e5071838c1d1c1838c1c741838c1c60e507183941c60e30703071838c1db6db6db6db6e672d6eaf90c4f218b4a2008871c18e0c7063a380c7063a680c7063831c18e0c7063831d08e0c7423831c30e187243921c031c18e018e0c76db6db6db6db99cb5bad05f2189e2d28801de
def J11 := M3 W V2 8 0x44f13c4f13c4f13af1689db6db6db96bf53c3c1692a8056413863c13c27c13e07c13c27c13c27c13c13e07c13c13827c13c13c13c27c13c27c13c27c13c13c27c13c13c13c13e07c13c27c13e07e07f1609e09f03f03c413b8270c70c75e1d04e18f04f09f04f09f04f04f09e18f04f04f04edb6db6db6dcb5bacb5f2189e2d287034be3ae838f1f9871c71c71d742c76d0b1cb1e3ef47ce1c70b9ca8eaa8a78a78e3aa3963b238e3ae91f1a3df0e3c7b68f4d1e3a3c3477e8edca8f1bb871e26344a6038e38e38e58e38ea8e38e0e79b6db6db6db99cb5babe4313c5a52e05b79c71c19c19c71c19c71c19c19c19c19c19d1c0671c70670670671c70670671c70671c70670670671870c71870c74d031c71c31e3bb47660679070670c71c71c7018e38e18e18e38e18e38e18e18e0ce28e18e30edb6db6db6dcb5bad85f2189e2d2870315ce0674700ce0678fac067033819c0ce067033819d8033819c0ce067033861c18e1870638a1c18e0c700c7063b6db6db6db6dcce5b286eaf90c4f1694400f2e70670670670670670670670670c70c72870c70c7018e18edb6db6db6dcb648dd5f2189e2d2770133ce067033819c0ce8e019c0cec019c0ce8e019c0ce8e019c0ce067033819c0ce067033921c90e0c7243831c18e018e0c7063b6db6db6db6dcce5add5f2cd0c4f169440108e0e307183941c60ea071838c1c5c1838c1ca0e5078ebc3071838c1c60e307183941c60e5071838c1c0c1c60e3076db6db6db6db99cb5babe4313c962d28801ef
def Z23 := M3 W V2 8 0x44f13c4f13c4f13af5689db6db6db96bf5483c1692a805646482e21e43e41318730e24861c8798730e61cc3a698730ebd38c3b6db6db6dcde5afd430f05a4cc027d317a336db72d7ebe90c3c1692b00354c038bcf9b6db9bcb5fa801e0b495801d62731c4f89e2789e4f61e2789f0f89cc731d79b44e6398f1398f13b6db6db72d85218782d265012e89cc713e2789e2793d8789e27c3e2731cc75e5d1398e63c4e63c4edb6db6dcb5fa861c8b499404ba27900c87c4f13c4f1ff98789f0f89f1627c3d8761d79344f07b0f13b0f13e1edb6db6dcb5faa81e0b4994055262f1e6db6e5afd7c2a0782d256006a
def X62 := M3 W V2 8 0x42718f09e13c2784f13c27c2784f09e27c2784f09e13c2784f83f07c81684f09c638c75f2d09c63c2784e31e13c2784edb6db6db72d7eaf90c471693b00f242718f09e27c27c1f09e27c2789e13e13c2784f13e13c4f84f13d43c2784f13e13e0f84f83e138c718ebe3a138c784f13e13c4f18f09c63c276db6db6db96bf57c861e0b49d808b61394709f09e13c2789f09e27c27c1f09e27c2789f09e27c2789ec1e13c2789f09f07c27c1f09ca39475f0d09ca394784f09e27c2789e51e13b6db6db6dcb5fa86278f05a4ec045b27c85e909d27c9f27c846906d87c9f207b0f902d87c80ec3e36b44ce5efd27c9f27c9f27e1edb6db6dcb5fa861e0b49d4060f1c63818e13c2784f18f1490ac8c900c31c63af7618e31db6db6db6e5afd7c218782d266011e98bdb9b6db96c21fa861e0b495801aa784f09e13c04f21e43c2790f21e13c2784f4d09e13d7b304f6db6db6db9f4b5fa861e0b499804b22793cc713e27904d13c4f27c4f8b13c83e89cc731d7af44e6398f1398f13b6db6db72d7ea00782d265014a
def h15 := M3 W V2 8 0x109c4788f84f09e13c8f60f09e13c8f84f83e13e0f84ec1e45742791f09f07c27c1f21d83afd684f21e43c2790f09e43c8f84f23db6db6db6e5afd430f0602d2760205c70c70c70c70c70c70c704f04f04f04f287287287287287287915c18e18e18e8d0c70c75f9cdb6db6db6dcd65afd5f2189e2d27701a0c718e31c2784f09e13cc398730e31cc390f18e31c63a68c718ebf19b6db6db6e6b2d7ea18782d266014089f227a27e0f89f13e44b488e89f13e27c88689f13e87e0f89f43e43f44fc1f21da4374866a1f43e36f44d65f7d13e27c4f89f13e27c4fa1edb6db6db72d7eaf90c4f169430114e386380c70c70c70c704f04f04f1871871878522490bc18e18ebed831c31db6db6db6db96bf5f0be4313c5a4ee02cd09c63c2784e13e13c2784f13e13c2784f09e13c27a1f09e13e0fc1f205a13c2718e31d7d742718f09e138c784f09e13b6db6db6dcb5fab74313c5a4ec03c93c13c13c13c13c13c13c027887887887907907c84e04f04f04f46827827afa604f6db6db6db6e7d2d7eaf90c4f1693b80bf42789e31e13c2784f09e2784f84f09e13c2784f09e13d0f84f09f0b85908d09e138c718ebe7a138c784f09c63c2784f09db6db6db6e5afd5f2009e2d27601eb
def F22 := M3 W V2 8 0x113c4f13c4ec01a276db6db6e5add520f05a4aa013123b918c491cc00717ff36db6e6f2d7eb750c3c1693380574cc46db6e5afa6ea18782d2560063980717fb36db73796b75003c1692b003ac8d684ec484f09e46742784f09c42784f09e13c275fdd03e13c0f84edb6db6db72d7eb75503c1693300a24cc46db6e5af86eaa0782d256006389e2789e2789e275fcd13b6db6db72d6ea78782d25500ac82720f827827827827c0f20f827827827a0f827827827a0f827827827a0f827827c0fc0f917d04f41ec283c8b6827a0f827c0f827c0f5075075fbd04f10f04f04f10f04f04f04f10f41f04f41edb6db6db6dcb5fabe4313c602d28702dc
def o71 := M3 W V2 8 0x31c31c063863a5431c31c31c13c13c31c13c61c61c61e1489248f063863b03e0c70c76db6db6db6e5af86eaf90c4f1693b80c3e38638638638638278278278c38c38c3c2912490e0c70c7606c18e18edb6db6db6dcb5fad75f2189e2d277015784f13c63c2784f09e1384f84f09e27c2784f09e13c2784f09ec3c2784f94d2490684f09c638c7605d09c63c2784e31e13c2784edb6db6db72d6eaf9004f1693b0100c2718f247a13c4f18f243827c2784f09e27c4f920d09e27c2789f13c48f684f09e27c27c2c2789f09d8b09e46f42718e31d81342718f13e13c4f18f13c63c2718f09db6db6db6e5afd6ea18782d2760277c718e0638c75509e31c27c91618f2358638c7603c31db6db6db6e5af86ea18782d26601149988db6dcb610dd430f05a4ac00c73f03e0718f81f03e07c0e31c63b01618e31db6db6db6e5afd6ba18782d26600f589e4f31c4f89e2793e2791cd13c4f63c4f13c8fe89cc731d80744e6398f1398f13b6db6db72d6ea00782d2650160
def n28 := M3 W V2 8 0x23c23c23c23c23c23cc1cc1cc1c23c83cc1cc1c047847c8ae3073073073074a983983b07e3076db6db6db6e6b2d6ea1878301693b80d1e714f06714f0670670672c70672c70670672c706706706714f06714f06706714f0670670670670672c728761419ca1d940c72870c728792dc0ce50e0ce58e18e58e58ead0670c72c72c760ec18e18e18e18e0ce28e18e50edb6db6db6dcd65add5f2189e2d28703339e09e09e09e09e60e60e60e95307307009e60e60e60e60e09e41e60e60e60e8d30730760dc60edb6db6db6dcd65add4313c782d27701a882720f82782782782720f827827827a0f827827827a0f827827827a0f827827c0fc0f92bd04f41f04f04f41f41f255a09e83e09f03e09f03d41d41d833413c43c13c13c43c13c13c13c43d07c13d07b6db6db6db72d6eaf90c4f178b4a1c0bba1388f11f09e13c2791ec1e13c2791f09e13e0f84f09e47c8f929d09e13e0f84ec1d83b05e84f21e43c2760f09e43c2791edb6db6db72d6ea18782f1693b00f7c2718f09e13c2784f13c27c2784f09e27c2784f09e13c2784f43e13c27c1f83e4a742784e31c63b05684e31e13c2718f09e13c276db6db6db96bf17c86278b49d808162731c4f89e2789e4f61e2789e4f89f0f89f0f89cc731d82744e6398f1398f13b6db6db72d7e218782d265015682784f0c7927d04f09e18f24da09e09e09e13e09e13e13f6904f09f04f09e09f04f04f09f04f09f09f24ba09e13e09e13e13c413c13c13c13c13c27c13c87c87e9609e13e09e43e43c413c13e0b82c9268278270c70c7608d04f09e18f09f04f09e18f09f04f04e18f04f04f04edb6db6db6dcb5fadd5f2189e2d28703e0
def d68 := M3 W V2 8 0xc249b6615cdb6db96b75aea81e0c05a4ce010f3311b6db96be5baa81e0b4958018e13c2784f09e13c2784e213c27919d09d85342784edb6db6db72d6ea6c7830169330085c27933c83e13c2784f263983c27c1f09d2b85903d09e13e0f84f83d83c27c1f09f0b09e13e0f84f83d83b07613d09e07b0784ec1e13e0f60f09f07b6db6db6dcb5ba86210f05a4ec047da4996612cdb6db96b75ae86210f05a4ce01093311b6db96c25ba861e0b4958018e13c2784f09c42784f23fa13c2784ec23a13c276db6db6db96b74f2421e0b499804020f107941ca0e507107883c41e20f283941c55283941ca0e507283941e4bf083d8283941cb4107883e45b141ca0e507283941ca0ea2941ca0ec218a0e5076db6db6db6db9acb5babe4313c602d2880272
def U78 := M3 W V2 8 0x84f23c4788f84f275a13c2791f09e13c9f684e23e13c8f84f23e47884f09e47c8f920d09e13c98e84f21c47b0e684f21e43c2790f09e43c2791edb6db6db72d6e9e478301693b011ac2784f09e13c2784f09e13c27109e13c8fe84ec37a13c276db6db6db96b753e3c180b4998048619279883c83e4eb183983891083cc1cc1cc1cc1d2a60f23da44906c60e60e60e60e60e9530730761ac60e60edb6db6db6dcde5add430f0602d27701d6c249de619cdb6db96b75b2861e0c05a4ce010f3311b6db96bedba861e0b4958018e3023048e64a30c66db6dcde5add3c8f0602d267009e84e23c47c2784f09e47b0784f09f07c2760f09e47c2791f23e40f42784f83e13c8760ec2fa13c8790f09e43c2790f09e47b6db6db6dcb608861e0c05a4ec03df09e4df20f84f09e13c9ae60f09f07c27c2c2760f09f07c2791bd85901d09e13e0f84ec1d83b0b684f03d83c2760f09f07b0784f83db6db6db6e5add540f0602d276020d
def n35 := M3 W V2 8 0x218860380340d0418c499b6db6e5add6baf90c3c180b49e002f209e09e09e09e09e09e09c1c827827827827104f04f04e209e09c413c13c13e5209e09f18c47a09e09e09db6db6db6db96b757c791e0c05a4ee039304e11e11f04f04f04f11f04f11f04f81f04f11f04f11f04f11ec303c13c13c47c13c13e07c13b03c96e82788f82788f88f90dd04f11f04f81f04f81f10ec0ec45a09e21e21e09e09e23e09e23e21e09e21e23e09e23db6db6db6db96b750c4f1e0c05a50e064923e50f4a0691f23e47c9fe93dd83e47c9cec1f83e4e360f92fd23e4af48f924d22fa43348fc1f269b07c6e689bcc43a47c8f91f23e47e0f91f23c02b36db6db6dcb5ba861e0c05a50c04911e11e023c23c23c23c23e50b047c9be08f08f08f921c11e11f283823e4cf047847b10608f08f08f6db6db6db6e5add6ba1878301693b80d9464996c230fe6db6dcb602dd430f0602d267008fc718e31c63aa84f18e13e4cb0c7936c31c63b0f618edb6db6db72d7cb750c3c169330088c7847847847808f20f20f08f20f08f08f08f909c41e11e11e11e9508f08f61dc11e11edb6db6db6dcfa5add430f0602d277018b
def J84 := M3 W V2 8 0x507ca76c0fc0fa0fc0f94cd41f41f41f297b03f03e83e52b607d07d07ca4ea0fc0f948d28ba513507aaac498692ed41f259a83e4a348c6914d41eda607c7f6c0f6d237744e662bd41f41f41f81f41f41f41f41f41eba507805e6db6db6db6e5add5f2189e301694b81a041e20f083041e20f107883c41e20f107883c41ea2883e51f405943c20f6041e20f107883e49b083c41e20f94dc20f1078e80d01a083c41ec55841e20f107883db6db6db6db6e5add6baf90c4f180b4a200a071c31c31c31c31d2a18e18e18e09e09e18e09e21e21e21f0a40b283831c31d8a7063863b6db6db6db72d7cb757c86278b49dc06420f107903c81e20f1078107883c41e8e083c41e20f207903e503083d8107883c41e20f911c20f207903c41e20f107a8a20f107b146107883c41edb6db6db6db73e96b757c86278c05a51004a304f41e41f04f04f04f04e41f04f04f04f04f41f04f04f04f41f04f04f28db0593fd04f41ec413907c13d07c13d07d07882782745609e09e83e83e497413d03907b13e827887827827887827827827887827a0f6db6db6db6e5add5f1e49e301694381876706714f06706706706724f24f6a8338338338338338a78338338338338338a7833833833a13a87a13a87a13a13a138338a38a78338a38a7a138a38a3a13833a138a3a13a87b6db6db6db73996b757c86180b4a1c0a8609c83e09e09e09e09c83e09e09e09e83e09e09e09e83e09e09e09f03e09e83d8827507827a0f827a0fa0f104f04f81f04f04f41f41fa5827507507626d04f10f04f04f10f04f04f04f10f04f41edb6db6db6dcb5babe4310c602d28702e2827947d04f81f04f81f04f81f04f81e81f04f04f04f28da09f03e09f03d41c95827827c1609f03e09f03f03c413a83c13e07c13a2b82c876827827c0fc0f104f81f04f81f81fc5827507507625d04f10f04f81f04f81f10f04ea0f04f10f04f81edb6db6db6dcb5babe430f0602d287037c
def C77 := M3 W V2 8 0x21394709f09e13c2784f09f07c27a8f09e13c2789ec1e13c27a8f09f83c27c1f09ca39478a0d09ca394784f09e13d4728f09db6db6db6e5ae84313c782d27601f684e51c27c2784f09e13c27c1f09ea3c2784f09e27b0784f09ea3c2784f83e1394728f13fa1394788f09e13c27a8ec1e13b6db6db6dcb5ba95278f05a4ec03d727927a27a27c33c33c33d27927caa6867a4f867a4f867a4f867c4fc4f953c49e49f0cf0cf0cf89f0cf50f81f2a5aa1ea1ea1f03e543507e8ac523927b176a47a47a47c47867a4fa47a4fa47a47a47a87d15b6db6db6db96b757cad4313c5a52e06019c19c19c19c19c19c19cb1c19cb1c19d13c19d13c19c93c19c19c19c19c19c19c93c19c93c19dc13c13c13c13c13e07833927c13e07833c13833863963863863c13c13833963c13963833c13863c13b6db6db6db72d6eaf95686278b4a1c0bbe9e53d27e878cf19ca794f8cf19e33e4f8cf61f07ca8eb0f61ec3e87093d19e87e96a394f62dd51ea3d47c8f51ea3d47b0fa56db6db6db96b753286278b4a1807e33833833833833833833927833833833927833833a27a27ca8e06706706706706744f067827c1609e09e09c19e09f03c19c91c93c91c91e09e09c19e09c19e09c91e09f03db6db6db6db96b757cad431285a50e05339c338670ce19c338670ce19c3386749e19e13e1613c2784e19e13e0f0ce51ca794728e51e1386784e51e13e0f6db6db6db96b753286250b49d8072e09c51e09e51e09f03e09e51e09e51c13e09e09e09e09e09f03e09e51e09e09e13d840f827827947827827c0f82714714762cd04e28f04f28f04f28e28f04f04f04f28e28f04edb6db6db6dcb5baad4313c782d28702a6
def R46 := M3 W V2 8 0x9243257b453e0db6db9bcb62add430b42e4ce012714d836db73796b75002d0b92b003340f95cc83e23c4788f11e23e0f88f2b7a23c4788f83d83b078a5cc1e83b0788f11e23f0760f11f83c47e24476db6db6db96b75504f1685c9d807165229336db6e5add6baa09e2d0b933803bcad681f11e23cace88f147a43c4788edb6db6db72d8ab75502d0b933007054546db6e5b0b6eaa05a17256006383e478a2d83c8f23b6db6db72d6ea905a172550098a38a38278278a38a38a3a5451c51d3828e60e60e60e60e28e41e28e28e28e8d1471478a1c28edb6db6db6dcba5add4313c782d27701a4
def O13 := M3 W V2 8 0x101f2cd903e11e11e11e11e11f03e11e593423c23c23e07b03cb0e847847e1211f81e11f03f03e577423b03b03c576607a07607847847847e07607e07e070c0f2b1a11f81e11d54e1255f423f03c23e07e07cab6847e076db6db6db6e5add4313c782d0b94381954525974ae68adc0541510c851b6db6e5add6ba189e3c1685c9e003362b336db6e5b016ea189e2d0b9338037cb1e80f847847962d08f2bfa11e11e11e11e56f455e90790790701a423c23c23ad211e11e11f2908edb6db6db6dcb62add430f05a1727701b7944649256b29007068348a36db6e5b0b6ea18782d0b933805cc0f88f2bda23c4788f11e5674556c0f41e8381a44788f11dd223c4788fa911db6db6db6e5add400f05a17266015f960c41e60e60f6430730786cafe3073073073073078a9c60e60e60e24420f3076db6db6db6e6f2d6ea189e2d0b93b80bac5466db6dcb5bad94313c5a17267006f
def k13 := M3 W V2 8 0x32866db6dcb5bad94313c5c2d267006e92096dcc9f9b6db73796c55ba86170b499c022b2766db6e6f2d6ea005c2d2560062a38a38278278278a38a38a3a5451c51d3828e60e60e60e60e28e41e28e28e28e8d14714764dc28edb6db6db6dcd25add4313c782d27701b084e51c27c2784f09e13c27c1f09ea3c2784f09e27b0784f09ea3c27e0f09f07c2728e51d93342728e51e13c2784f51ca3c276db6db6db96bdd0c4f1e0b49d807da4724704fc072478472478e4c48f2d3891e91c91e91c91e13e11e13c91c91f03c91e91c91c91e11e13c91e91c91e91e91c1d3303b03923d23b03e03e07b03923923c57e247247247847247247a47a4776303f03f0386db6db6db6e5add431b89e3c16943818fc8e09e48e48e09e09e48e48ec0e48e48e48ec560724740f60760724724724724724708ec48e48e6c6076db6c4a4b466db6e5add431b09e3c1693b80ea50e11e50e50ec0ec0e50e81eca1ca1ca1ce8c0eca1c36db2876db650e1cb5ba86278f05a021770133
def t21 := M3 W V2 8 0x113c4f13b2be89db6db6db96c11483c1692a8047413cbae40f827827827827827c0f827973d04f04f04f81ec0f2e1a09e09f84827e07827c0fc0f0c0f2d9a09f81e09d54e125af413f03b03b03b2b6827887887827827827e07607827887e07827e076db6db6db6e5add4313c782e1694381744325d301505443195736db6dcb5bad74313c782e1693c005a654cdb6db96c05ba86278b85a4ce00dd2e5a09e09e09e5c7413cb7682782782782701a413c13c13ad209d94f443c43c13b6db6db6db72d8ab750c3c170b49dc05ee3049007068345236db6e5b0b6ea18782e16933804dc2784f2dba13c2784f09c0d213c2784ee909d94b48784edb6db6db72d6ea00782e16933008e4b7e20f30730772183b12dd8c1cc1e44307307307651c60e60edb6db6db6dcde5add4313c5c2d277013f
def U74 := M3 W V2 8 0x4623118cbb9b6db72d80375504f1e0b499c02263032e66db6dcb608d75413c782d267007a97cd09e13c2791fd09e13c2765bd21e13b6db6db6dcb62add540f05a4cc01d73151b6db96c2dbaa81e0b4958018e13cbd641f09e13c2784f09f07c27979d09e13c27c1ec1e13f0760ec1d96b427a0ec1e13c2784fc1d83c27e0edb6db6db72d822a09e3c1693b00e3c623196736db6e5b04802a09e3c1693380404bc684f09e13cbbe84f09d96348784edb6db6db72d8ac11503c1693300704c546db6e5b0b822a0782d2560063
def Y94 := M3 W V2 8 0x1188c983c646db6dd125add5413c742d26700898c661cdb6db96b75aea8278e85a4ce00ef309a60f42784f305a13c27660d21e13b6db6db6dcb62add540e85a4cc01c93151b6db96c2dbaa81d0b4958018e60981cdb6dd125b15540e85a4ac00db303a322789d97f44edb6db6dcb5baa41d0b4954026f6dba24b5483a169228023c13cbfe82797ed04f04f04f04f04f04f04f2fba09e09e09e5e7413c13c13c13c13865ed04f20f04f20f04f04edb6db6db6dcb608dd5413c782d27701d7
def X18 := M3 W V2 8 0x21931d883c83c83cc1cc1cc1d8a60e60f1c98dc60e60e60ee4910c1cc1cc1e62b183983b3363073076db6db6db6e6f2d6eaa09e3c1693b80dbc6332e6db6dcb5bad95413c782d267007798cc1c464c5e4661199336db6e6f2d8ab75503c169338058cc546db6e5b0e6eaa0782d2560063989988cc79b6db9bcb5baa41e0b495801eb0784f09d83c2760ec1d83b6db6db6624c4e96b75504f1e0a099803430784f09d83c27709d83cb5baa8278f01c2cc012330fa61b20f84f09e13c2784f83e13cc2e84f09e13e0f84fc484ec1d83b31660f41d83c2784f09f83b0784fc1db6db6db6e5add5413c742d27601c9
def D63 := M3 W V2 8 0x61265b33666db6dcb5bad754108782d26700879988db6dcb612dd540f05a4ac00c709e13c2784e213c2791fd09e13c2766bd09e13b6db6db6dcb5ba9b210f05a4cc0201327a13b1213c2791fd09e13c27109e13c2766ad03e13c0f84edb6db6db72d85375503c1693300974cc46db6e5b076eaa0782d256006389e64721f13c4f13cc8661e27c3d8761d9a744f07b0f13b0f13e1edb6db6dcb614a81e0b499404ba633466db6e5b0a83aa0782d256006a89e27667d13b6db6db72d85290782d2550084
def A55 := M3 W V2 8 0x44f33da6774ce689e27990d13cc5e89e60b44f2efa278ded16399d344f43e0f13d0f13cace6db6db6e5add520f05a4ca02fd2749d2749e60721ece790f6db6db6e892d520f05a4aa01619cb36db72d6eb5d483c1692b00314c09988ce39b6dba04b5baa41e0b495801f613ccd684f09f1613c27109d9c360784edb6db6db72d91455503c169330073e8db6dcb6450b540f05a4ac00b503e07d07a0f161a83d07a0f03e83e07a0f41db6db6db6e5add540f05a2426600f984f32f907c2784f09e65730784f83e13cca6c2cc9684ec1e13e0f84f8584ec1d83b36e84f03d83c2760f09f07b0784f83db6db6db6e5add54108782d27601ec
def Q87 := M3 W V2 8 0x89d13e293098113a2744e89e67b22744f307907b3de41e83db6db6db6e892d8aaa0782d266012899dccf59b6db72d8ab75aea81e0b499c01fa6932304d06c233ce6db6dd065b156eaa0782d26700a2989988db6dcb622dd540f05a4ac00d709e68b42784f09e13b3c684f21e13b6db6db6dcb62add520f05a4cc01b931319df36db72d85b75483c1692b00394279a0d09e13c27109e13c2784f8b09e13b3b6c0f09e13c276db6db6db96b7550a41e0b499804a6a33ae6db6e832d6ea90782d256006a
def Q40 := M3 W V2 8 0x44f13c4f13c4f13b42689db6db6db96c49443c1692a8056413cd6e8278278278279acd04f04f04f04ec413c13c13c13b41e8279078278278276db6db6db6e5b156eaa09e3c1693b80c04604623118d059b6db72d85b75504f1e0b499c025613c2784f09e13c2784f09e13c27681d09e13c276db6db6db96b75484f1e0b4998041213cd569a9d09e69f4d369a5d09e13c279a3d343a67f42799bd09e637427985d09e5e74278e0d1659a0342790f333a13c87a0f09e43c2795bcdb6db6db72d8ab75503c1693b0115cc464d164633f66db6dcb62b0b6eaa0782d26700978c2609a8c8cc5464cd60e4c2698cd309a5e333fe5233ee624ad66db6db6db96c2dbaa81e0b499804da633e66db6e5b1285aa0782d256006a
def X67 := M3 W V2 8 0x209e09e09e09c10b04f04f04f04f04f32ba09e09e6db413c13c13c13c13b45e827c078278278276db6db6db6e5add5426c9e3c1693b80d5c2784f09e13c2784f23fa13c2768ad09e13b6db6db6dcb5baaa540f05a4cc01e5369a6cf20f84f09e13c279b2d859b0d09e13c27c1ec1c7909f07c27c2c2784f83e13e0f60ec1da2730781ec1e13b0784f83d83c27c1edb6db6db72d6eaa0943c1693b010b4613118646db6dd125add54128782d26700838c97ccd119b6db72d6eb5d504a1e0b499c021a5f34274642784f363a13c2784f09e13c2784ed0fa07c2781f09db6db6db6e5b126eaa0782d266013689e2789e2789e27686d13b6db6db72d6ea88782d25500ac89e6a321f13c4f13cd7e61e27c3e27c589f0f61d87685d13c1ec3c4ec3c4f87b6db6db72d892a0782d2650154
def i54 := M3 W V2 8 0x4308c13719844326cf4d369bec864dee43265f4c3697ed37990c693d1679a47188a203b695ccdb6db6db6dcb5bad75413c782d27701a3d219b6db72d87b75aea81e0b499c01ba5f342784f09e13c2784ed25a43c276db6db6db96c3dbaa81e0b499803723118d1f9b6db72d80b75504f1e0b499c020219375883c83c107907907b1483e697107907c0a41e41e41ec520f20f68ec41e41e41edb6db6db6dd065add5413c782d277018a8c68dcdb6db96b75b6a8278f05a4ce00ef04e624dc6827827104f04f04f04ec582782799bd04f04f04ed19a09e03e03e09e09db6db6db6db96c89baa8278f05a4ee030918646db6dcb644d75413c782d2670071
def V96 := M3 W V2 8 0x109e71b42784f09c42784f09e13e2c2784f09e13b4c6c0f09e13c276db6db6db96b7550801e0b499804ff8d2f9b6dba0cb5ba801e0b495801a213ce2684f09f1613c2784f09c42784f09da5b60784edb6db6db72d90c55503c169330089e8db6dcb6430b540f05a4ac00b5385a6ff4ddec1f373a6df707c1f36ba6bb4d5ee0f83f07ccc698fdc1e6234c0697bdc1e38b45a6695dc1c40760fc1fc1f8383bee0fc1e57736db6db6dcb5baa8278f05a50c045118460427427427e2213a13a13a13b166d3213a13cd3e427427427427724c3e42742740f40f9c1cd29903d03d03db6db6db6dba24b5baa8278f05a4ee03c118c1e13c2760f09d83b0760edb6db6d989381a5add5413c782c26600d9d83c2784ec1e13b84ec1e5add5413c780d1660094
def u83 := M3 W V2 8 0x139da09e737413c13c13c13ce5e8278274ac13ce568278278278279c7d04f04f38ba09e09e09e09e09c34eea07a07827a078278276db6db6db6e5b156eaa10c3c1693b810b46230688c9c4c308db6db96c2dbaa8430f05a4ce013d39991938d838d399b6db74196c55ba861e0b499c027e6266236db72d88b750c3c1692b0035c2784f09e13aace4684f09e13884f09e13c27d484f09e13c2784e1a6f427c0f09e13b6db6db6dcb5baa4430f05a4cc02ed3939188c13919198469acdb6db9f4b62add540f05a4ce0169313311b6db96c41baa81e0b495801ae6262a34ce6db6e7d2d6ea90782d256007a
def B32 := M3 W V2 8 0x43275b107907907907b1483e737107907c0a41e41e41e41e41e8d20f20f6a4c41e41e41edb6db6db6dd065add4313c782d27701938c6a3cdb6db96b75b686278f05a4ce00ef04e42c13c13c13c138827827e2413c13c13c13c13ad209e09e09e4d7413c13c13c13c13c13b516c078278278278276db6db6db6e5add4da189e3c1693b80f543274f107907907e5083c83c107907907b1483e72b107907907907b9083e0520f20f20f62907907b50e20f20f20f6db6db6db6e7d2d6eaa09e3c1693b80f24635066db6dcb5bada5413c782d2670077827312747413c13c13f1209e09c413c13c13c13b1609e09e717413c13c13c13c13882769fd04f01f01f04f04edb6db6db6dcb642dd5413c782d27701d88c3236db6e5b216baa09e3c169338038c13c13c13c13821609e09e09e09e09e4c7413c13cdb682782782782782769ed04f80f04f04f04edb6db6db6dcb5baa83c93c782d27701ab
def g88 := M3 W V2 8 0x4c546db6e5b0d6ea18782d25600639898071aab36db73696b75003c1692b003ec279dcc83e13c2784f09e13e0f84f3b7a13c2784f83d83c27e0f09da909e13e0f84fc1d83b076a9d09e83b0784f09e13f0760f09f83b6db6db6dcb5baa6278f05a4ec042518d519b6db72d6eb5d4c4f1e0b499c01de76b42784f09e46742784f09e13c276a7d21e13b6db6db6dcb62add530f05a4cc02033151b6db96c2dbaa61e0b4958018e09e763207cebe827c0f82745609e757207cea6827c0f8279d2d04f3a1a09e09f03e09e73f413c13e07c13e07e07c9a6827c0f827c0fc0f938c81f04f81f04f82c13c13e07e078c0740f6a6d04f01f80f81f04f81f80f81f04f81f04f04f81f80f04f81edb6db6db6dcb5baa84313c782d2870392a8c22193a39844310c933d26f8352e6db6db96b75aea84313c782d27800e4
def M30 := M3 W V2 8 0x104f3cd903e09e09e09e09e09f03e09e797413c13c13e07b03c13f03c13aa8d20827c0f827e076079e2d04fc0f04f81f81f3bba09f81d81d81dac3413d03b03c13c13c13f03b03c13f03b03f03c13f03b6db6db6db72d6ea189e3c1b0b4a1c0bce180c4c127872193b99abf36db6dcb5bad74313c78361693c0061cf268278278279e3d04f04f04f04e209e09e783413c13c13cede8276aed20f04f20f04edb6db6db6dcb62add430f06c2d277018f8c08c9dfd3b5948db6db96c2dba861e0d85a4ce013709e13c2784f09c42784f3bda13c2784f233a13b56e84f41e13b6db6db6dcb5ba801e0d85a4cc02610c9e1cc2107907983983983b14c1cc1e393c18c1cc1cc1cc1dc860e60e05420f30730730730746983983b5663073076db6db6db6e6d2d6ea189e3c1693b80f74632466db6dcb5bad94313c782d26700779dfd0c464ef64600e355e6db6dcda5b156ea18782d26700b4
def W61 := M3 W V2 8 0x18e31c0c718eaa13c63a327a74bc618e31dadb0c76db6db6db96c2e08861e0b4998041e2793cc713e2789e4f89e7a344f13cbbe89cc731dad744e6398f1398f13b6db6db72d82200782d2650142864f669ebc41e41e60e60e60ec53073078e4f56307307307041e60e60e60e60e8d3073076b4c60e60edb6db6db6dcde5b044313c782d27701bc8c6b3cdb6db96c120286278f05a4ce00ef636db6e6f04802189e3c1693380334f4e862327a300e35966db6dcde5b1582218782d26700ab98a8db6dcb61d04430f05a4ac00c7300e358e6db6e6f2d82200782d2560075
def H25 := M3 W V2 8 0x27db07119239807191336db6e6f2d8ab750c3c169338055cc546db6e5b0e6ea18782d256006389f3e9a7cf44f89f13ea3e0f9f2d51e7c3547a8f13e4e74f6ee0f83e5ef7078e3d16b9af3547a8f13e27d47a8e0f1aa3f076db6db6db96c110c4f1e0b4a1807ca8e28e051c13c13c51c51c51c51d6828e09f3d7a7b32192f5851c51daef0a38a38a3b6db6db6db72d824010c4f1e0b49dc06127827827827804f04f04f4a827827827907907907827827827a3413c13daeb027827b6db6db6db73e96c110c4f1e0b49dc06128e51c27c2784f09e13a570b3e3a13c2784f83d838f213c27c1f09e13e0f84e51ca3b5ce28e51ca3c2728f09f0794784edb6db6db72d82218943c1693b00f3c4e6389f13c4f13c9ec3c4f13e1f1398e63b5c689cc731e2731e276db6db6e5b14430f05a4ca025d09c63cf7e84f13c6384f84f09e13c4f89f3dda13c4f84f3d5a13c27979d09c638c76b7d09c63cc784e31c63c2718f09db6db6db6e5b1582218782d27601e5
def O25 := M3 W V2 8 0x104f09e28f3fda09e13c51e7f7027c13c13c27c13c27c13c27c13c27c13c13cfe68279479479fbd04f28f04f28f28f3e1a09e51e09e09e13e7e7413c13ac8aa0827980d04e28e28ed85a09e51c51e51e09e51c51e51c51e09e09e09e51c51e09db6db6db6db96c11ba86278f05a50e06e947147028e28ed414704f04f1471471471475a0a38a38278393f190c1471925ff0a38a3b60e1471471476db6db6db6e5b006ea189e3c1693b80e151c51c13c13c51c51c51c51d6828e09f3d990c97ec28e28ed81851c51c51db6db6db6db96c11ae86278f05a4ee02cd471471471478278278278278278274ac13c13c13a5609e09c1c827827104f04e28e28e28e28e28f04edb6db6db6dcb608dd43128782d27701bd84e31e7eb42789e31c27c2784f09e27c4f920d09e27c279f7d09e13cc784f09e5f742718e31daff42718f31e138c718f09c63c276db6db6db96c55ba861e0b49d8081b1c63818e31d54278c70e4fb618f2f98638c75c18edb6db6db72d85b750c3c169330085c327e3038860a8860393efa7ab001635f66db6db9bcb608dd4313c782d27800f38c4635ee6db6dcb602dd4313c782d2670080
def E20 := M3 W V2 8 0x503686427a02d0c109e13c2784f305a13c277484f09e13ea4276c9d41e13b6db6db6dcb5ba801e0e85a4cc02ad3038b1b6dba24b5003c1d0b495801ae813107907983983b90c1d8a03c60f22107983983983983b6463073076db6db6db6e6f2d6ea189e3a1693b80abec7cdb6db96b75b286278e85a4ce00dd2414059b1b36db6e6f2d8ab750c3a1693380456c5cdb6dcde5add400e85a4ac00c509ca384f84f09e13c2784f83e13d4784f09e13c4f60f09e13d4784fc1e13e0f84e51ca3b62684e51ca3c2784f09ea394784edb6db6db72d81a189e3c1693b00fb42728e13e13c2784f09e13e0f84f51e13c2784f13d83c2784f51e13c27c1f09ca39476c3d09ca394784f09e13d4728f09db6db6db6e5add5393c782d27601eb
def n84 := M3 W V2 8 0x51c2794728eaac1d8394741ec1d947051e5add43128780e16600c7a0dd419903e09e09e09e09e09f03e09e82b413c13c13e07b03d02ee10413f0904fc0f04f81f81f311a09e09d54e12807413f03c13e07e07d006827e076076076cdcc0f40ec0f04f04f04fc0ec0f04ec0fc0f04fc0edb6db6db6dcb5ba86278f0742d287031c8621941190c130f88c230c46db6dba24b5ba86278f0742d27800c8860a0bd30d8541510c851b3336db6dcb5bad74313c783a1693c0066ecbcdb6db96c05ba86278e85a4ce00dd413a823413c13d03e827a03d060827827827827985d04f04eb4827827827ca413b6569079078276db6db6db6e5b156ea18783a1693b80d7460924c261a45148db6db96c2dba861e0e85a4ce013d18281b0983c4c6db6dd125b15430f0742d2670095
def O90 := M3 W V2 8 0xe2304b5bad94313c780e167005cc1e13c275584ee13c276d83b0796b750c4d1e03859802aa85307119427839bcb62add430f01c2ce0103c4c12d873750c3c070ab00294c0e6f2d6ea00780e156004f84e51c27c2784f09e13947a11d09e27c2784f09e27b0760f09e27c2784f315a1394728e11da1394788f09e1394789ec1d83b6db6db68ad08696b750c4f1e0a09d8081a8e13ca39475560ec1ca3a0f60e51ca39476db6db6c54a0fd2d6ea18943c141330081c2728e13e13c2784f09ca3d07e84f13e13c2784f13d83b0784f13e13c27989d09ca3947709ca3c4784f09e2794760ec1e5add4313c780e17601c3
def l72 := M3 W V2 8 0x3201a45b61a451b6db73796b750c3c1689099c02521943b883c83cc1cc1cc1e873183983c7286f183983983891083cc1cc1cc1d927183983b6db6db6d8c4a18d3796b750c4f1e0a09dc069388c0c919b6dba17d2d6eb650c4f1e0a099c02330784f09d5613b0784f09e13b0760ec1db6db6db31285b4b5ba86268f0504cc01f34358388ca19c191336db742ba6f2d8ab750c3c14133805771302a36dba14d2d873750c3c1412b003c4c0bfd9b6dd09e9bcb5ba801e0a095801e61942f883c83cc1cc1cc1e85b183983c72857183b307122107b660ecc1d983983cde5add4313c780e177014e
def U76 := M3 W V2 8 0x8c9c6c8c08c92096dc8c6d5cdb6db9bcb5ba86400f05a4ce017f44b918ab449a88f5116464826a02c8c13d1a62f4b6e1a50ce1a26b7968b7cda9a57b36db6db6dcde5add400f05a4cc02f1c6d3cdb6dd166f2d400f05a4ac00d1b4b36db72d6eb65003c1692b00314c038de39b6dba24de5a801e0b495801d6601c6d1cdb6dd025add400f05a4ac00eb19441839240038da19b6db73796c862a861e0b499c029f46db6e5b2187218782d256005a
def M46 := M3 W V2 8 0x1b6b36db72d8a4390c3c1692b00314607248038de99b6db73796c2dba861e0b499c02566070071b6db7378ac2dba861e0b499c01f2484c0e512e01c6d9cdb6dba2cde5b15430f05a4ce014b4499b6336db6e5b156eb650c3c16933803f46490981ca23c038de79b6db7449bcb62a861e0b499c02b6328a307118038daf9b6db73796c55ba801e0b499c0292636b66db6e5b0e6ea00782d256006a
def s43 := M3 W V2 8 0x8651b6a35c8651a64310c07000b1b8736db6dcde5b156ea189e3c1693c0074c623118dc19b6db72d873750c4f1e0b499c02278058db6db9bc2dba86278f05a4ce00e3188c460700b1b7f36db6e6f2d6ea009e3c16933804f4328cb518ea30d45da8b74728b321895a2bd455a737219453a89f5136a21d40790c13d5a6374b760d286f0688d6f6d1719b7b50fe95fcdb6db6db6dcde5b156ea18782d2770227e23248286b36ee6db6dcde5b0e6ea18782d26700988ca28cdb99b6db72d8ac39ba861e0b499c021b446517e462aa328831527a74c662a37ae5236de1a151b6db6db6e5b0e6ea18782d2660116
def l95 := M3 W V2 8 0xa947d81c07083c83c83c83e8f74894778c1cc1cc1c48841e60e60e60e60e60e60f4238c1cc1cc1dbf7183983b6db6db6db73796b750c4a1e0b49dc075b88c9dfcdf99b6db72d6eb650c4a1e0b499c023277f071188c14798071bef36db6e6f2d893750c3c16933805bcc038df59b6db9bcb5ba7e1e0b495801d6328eb0708790fa39c61cc389218721e61cc398730e9a61cc3b7ce30edb6db6db73796c490c3c1693300a3cc6f8cdb6dcb6250d430f05a4ac00d5300e37be6db6e6f2d891f8782d2560075ce19c338670ce19c33e14338670ce19c738670ce39c53c2784e19c638cf0ce19c33c2718f09f078c784f83db6db6db6e6edd43128782d27601c0
def Y13 := M3 W V2 8 0x8c9f6cdcd9b6db72d6eb650c4d1e0b499c021a7db071188ca45c038dcb9b6db73796c51ba861e0b499c02d2601c6e4cdb6dcde5add3f8f05a4ac00eb1945fa90f10f21f4858c3987043cc398730e61d34c39876e3c61db6db6db6e6f2d8a218782d2660139e36db7378a42d0c3c1692b002ccc038dc59b6db9bcb6287f1e0b495801d613d20641f09e13c2760f09f07c274ae167c742784f09f07b0784f83e13e1613c27c1f09f07b0760edffa13c0f60f09d83c27c1ec1e13e0f6db6db6db96b750c4d1e0b49d80892327db37f66db6dcb5bad743134782d2670086
def S63 := M3 W V2 8 0x10c3108c1220c846039455864032058e039b6db6e893796b750c4f1e0b49e003ce18290303949b8058e019b6db6e6f2d6eb5d0c4f1e0b49e002f27db07118038ddb9b6db73796c3dba861e0b499c02721862525e08603832510e032058dd59b6db6e6f2d90b750c4f1e0b49e0039230c8db6db96c85b286278f05a4ce00e30c43010a862180e49d6a49c10c6e9cdb6db73796b750c79278f05a4f001c9188c0e48e601c6e8cdb6db9bcb5baaa430f05a4ce01490ca47c41e41e60e60f1ca46d225226307307307122107983983983983d0e63073076e7c60e60edb6db6db6dcde5add43134782d27701a9
def r31 := M3 W V2 8 0x89cc713e2789e2793d8789e2793e27c3e27c3e2731cc7707d1398e63c4e63c4edb6db6dcb5fa861e0b4994055b0f23cc388f90e61e47c87a1fd41cc3d87a0f81e66748730e61e2f7187b0e61cc3c8730f61e8398730f1798c3d8730e61e43c8f30f61e83b6db6db6dcb5ba861e0b4484ec044304e48e09f04f04f04f04f04f81f04f48ec413c13c27c13c27c13f03c13c27c13f03b03c13c13d23c13c13e07c13c13d23c13f03923923b826827247247827827827a47827a47827a472478276db6db6db6e5add4313c863c16943816b529e45694b528ea4fd49d883e75f107a2a41e41f499a92b183aa860f491985a41c60e60f47f985a38d46fa8cf183907983c9ee307a05ce209f9d3db8c1c83e63f183cb863078e4c60f43d915a12c60e60ee07a2eb3786307102c60e41e60e60e0f58c1cc1e58736db6db6db73796b750c4f1e0b4a1c0ea632441908c0728b301902c6efcdb6db7459bcb5ba86278f05a4f001a30ca47c0e526e143b9bbb36db6dcde5add6ca189e3c1693c005f430c415292f3088651f6a2bd4a190c5a219279a8130a93f190c98ed2df9c0b45ce6ecc2a0a80f3a58336db6db6db72d6eb650c4f1e0b49dc06f775e6db6dcb61edd6ca18782d267006e
def Z76 := M3 W V2 8 0x24ea7a4ea789e93a4ea7a4f4b447a81b24f33d92749cc753cc731dc3b18e9398e87b6db6db74496a00782d2650162c718e06384f18e31e9770c799dc31c63b86e18e31db6db6db6e5add6ba00782d266010c98e199b6db96c05ba801e0b495801aa784f5509e13c2784f013e88b2311813e96b04f09e13d342784f70bc13db6db6db6e7b2d6ea00782d266014e84f445a13c2784eab09e96b42784f09e41f42784f09e13c270e15b03c27c0f09e13b6db6db6dcb5baa4400f05a4cc02e73130262662384e6db6e7b2d6ea90782d256008d84f13c63c2718f4b1a13c2789f13e95f04f84f09e13c4f89e288742784f13e13e1613ce2e84e31c63b84684e31e138c789e31e138c784edb6db6db72d90c550c3c1693b010ee38c718e13c3831e29441a7130c718e7831db6db6db6e5b2185a18782d26600f3
def W51 := M3 W V2 8 0x4652ee716cdb6db96c5602dd430f05a4ce010d3c13c13e997027827827a5413c13c13c13c027827d30e04f9cdc86027ce5604f04f04f46827827b8ae04f04f6db6db6db6e7d2d8ab750c3c1693b80eb4f09e13c27aa84f09e13f5027ce6609f39382784f714c13c27b6db6db6dcb620dd430f05a4cc025d09e638c7a63d09e278c709f09e13c4f84f453a13c2798f09e13cd1e84e31c63b89e84f31c63cc784e31c63c2718f09db6db6db6e5b156ea00782d27601e1c718e0638c75518e13c2784f18e1ca28c8c18f3458638c7712c31c63b6db6db6dcb616dd400f05a4cc028f09e2784f09f4c3a13c4f84f13e27884f13c27c2789f09e27c4fa57d09e89f42784f13e13c279c7d09e5c74279cbd09e2384f711d09e23c4789f09e27c4784f13e23c276db6db6db96b750c801e0b49d809fe784f013c2784f09f38d91813e72304f09e13d702784f710c13db6db6db6e7d2d6ea00782d266013293e97f52f6a5cd27c9f211a4fa26d40fac79eed3c7a96f4cfe971d1cba2fb387eb1ec793e4fb1e58b36db6db72d6ea00782d275019c
def F43 := M3 W V2 8 0x31e9a73300c718f4dd92b4d586384f09e13c27a5463d2c609f45d939413a9b75186a09c31e7bf4f269ced353a5cb0c718ee3f968e3b8638c78bcc31c638c709e31e58f36db6db6dcb616dd430f05a4ec04fb8e31c0c709e13c2787063c529b32326a30c718ee398638c76db6db6db96c4a16861e0b4998049f80694d98a8e379b6db72d8742dba861e0b499c0262638d66db6e5b1287218782d256006a89d13a4f49f4d59138c7a69d15089d27a2749e13d13a2744e93d27d2fe44e93d13d168ab504644f34f913a2718e93c638c7719c89c63a4f18e89c63a0f6db6db6dba24b62a861e0b49d8093a2731c4f89e2789e4f61e2789e4f89f0f89f0f89cc731dc6344e6398f1398f13b6db6db72d89218782d265015689d13a2744e89c3889d138c718e89db6db6db6e892d85a18782d26600dcc70c70c7009e09f4bd831c13c31c31e99f063cd360c70c7717c18e18e18edb6db6db6dcb62add6ba18782d2770164
def C54 := M3 W V2 8 0x89cc713e2789e2793d8789e27c3e2731cc7724d1398e63c4e63c4edb6db6dcb624861d8b499404ba09e51c51e9d7413c278a3827c13c13ca3c13c27c27d3a682784f827827947827a73d04f28ec413ca3c13c27d1be8278279478278279aed04e28e28ee47a09e51c51e51e09c51c51e09e09e51e09e51c51e09db6db6db6db96c55ba86278f05a50e061347147028e28e9514704f04f147147147028e28e28eb4147147628a38a38a3827d1aea36c860a3cd6e147147722c28e28e28e28edb6db6db6dcb616dd4313c782d277021184f13ca384f84f09e27c2784f51e13d39684f51e13d4784f51e13c4fa34d09e13d4784f09e6b342728e51dc8742728e51e13c27a8f09ea394784edb6db6db72d6ea009e3c1693b011cd1c51c51e09e09e09e9cb413c13c13a5609e09e09c1c8278278278271471471471478276db6db6db6e5b156ea18943c1693b80c851c27c2784f09d5613c2784e1c84f09e13c2728e51e13b6db6db6dcb5ba80250f05a4cc023531e9c3537e89f4d7a9a3533689f31e27d326a62d4c1a27d2ce89f467a82b4c79f0d3cba73f4d5e973d1cfa2ff390698f31e95b4c798f13e27cc7964cdb6db6db72d8ab750c3c1694301236386380c70c72a863863a5431c31c13c13e98f027827863d16ea31c86063cd560c70c771ec18e18e18e18edb6db6db6dcb62b0b6ea18782d27701cb
def Y22 := M3 W V2 8 0x89e4f31c4f89e2793e27a3cd13c4f63c4f13d3f689cc731dcaf44e6398f1398f13b6db6db72d6e9f8782d265016089e2789e2772ad13b6db6db72d6ea8c782d2550098a394709f09e13c27a7cd09f07c27c1ec1f0b09e13e1613e0f84f83e13c27c1f09f0794728ee538a394728f09ca3e0f84f83ca3c276db6db6db96c490c4a1e0b49d8082a8e13e13c270e42784f09e13c2728e51e13b6db6db6dcb6247e250f05a4cc01e327d376a7ad27c9f27d3cea3bd87c9f3e3b0fa77d87cd86c3e3a34606728d27c9f27c9f27e1edb6db6dcb624861e0b49d4060e784f09e13c04f21e43c2790f21e13c2784f4d09e13dc9f04f6db6db6db9f4b624861e0b499804b22793cc713e27a39d13c4f27c4f8b13d3c689cc731dc9b44e6398f1398f13b6db6db72d891f8782d265014a89e2789e2789e27725d13b6db6db72d8928c782d25500ac
def t65 := M3 W V2 8 0x147147028e09e28e28e28e951471479fac28e09e0e0a3d4361479b3d481851c51dcbf0a38a38a3b6db6db6db72d6eb5d0c4a1e0b49dc06af81193ed918e5d9b6db72d80b750c4a1e0b499c02627827827827827804f04fa7ac09e41e41e41e09e41e41e09e09e09ec504f04f72dc09e09edb6db6db6dcfa5add43128782d2770196827147147827827104f04f04ec58278274ac1383904f04f04ec58278278271478271471478276db6db6db6e5b216ea18943c1693b80d2cf827827827009e09e358278278274ac13c13a5609e09d2b04e0e413c13c13c13c13827c13e03c13c13b6db6db6db72d6ea18f24a1e0b49dc07068e28e28e28f04f04f04f503a09e09e09e09d2b04f04e0e413c13c13b1609e09e09e09e09c51c51c51c51c51c51e09db6db6db6db96c49ba86250f05a4ee03db4709f09e13c275584f09e1387213c2784f09ca394784edb6db6db72d6e9f8943c16933008d42718f3f5a13c4f18e9509f09e13c2789f13e9ff42789f09e27d1ee84f09e27c27c2c2789f09d8b09e6cb42718e31dcb342718f13e13c4f18f13c63c2718f09db6db6db6e5b126ea18782d2760263
def D32 := M3 W V2 8 0x84ea8e84ea8e84e28e84ea8e84e89e09e84e84e84e28e62b084ea8e84e84e84e89e60e84e84ea8e84e84ec1e84e84ea8e28ea8ea8f51d851c51dccf2138a38a3a13a138a3aa38a3a13b6db6db6db73996b750c4f1e0b4a1c0afa1394709f09e13c2784e51d8b09ea3c2784f09e27b0784f09ea3c2784f83e1394728e11da1394728f09e13947a8e51e13b6db6db6dcb5ba86278f0524ec03d323923827c13c13c13923b0ac413d39e827c0f827c0f827c0f82745705a8cd04f81f04f81f04f81ec0f82c13c13e0b04f04f81f04f04f81f04f81e48e48ee65891c91c91e09c91f03e09f03c91f03e09f03c91e09db6db6db6db96b750c4f250f05a50e063109ca384f84f09e13c4f84f13e13e0f84f13e13c4f84f13e13c4f60f09e13c4f84f83e13e0f84e51ca3b98e84e51ca3c2784f13e13c4f28f09db6db6db6e5b124313c782d276022da8ad50faa1760fa84d507aa0b5406a7dd4f7b07e0fc1f257a8ff51c6c1f3f9a7cb60fc1f36bb07e0fa41d83e3a7460e730d83c40f60fc1f83f0781dec1f83db6db6db6e5add43128782d286025ca38a3814704f04f628278278a38a395413c51e244318a0e0a3cda623051c51c51ea270a38a38a38a3b6db6db6db74496b750c4a1e0b49dc06ea8e13ca39475560ec1ca3a0f60e51ca39476db6db6c54a88d2d6ea18943c161330081d1c2794728eaac1d8394741ec1d947051e5add43128780d16600c7
def A11 := M3 W V2 8 0x230c8db6db96c860286278f05a4ce00e309ca384f84f09e13c4f84f09f07c2789f13e95f42784f09e27b0784f09e27c2784f83e13c2789f09f0794728ee73a1394728f09e13c2789e51e13b6db6db6dcb5ba86238f05a4ec047909ca384f84f09e13c2784f83e13d4784f09e13c4f60f09e13d4784f09f07c2728e51dce342728e51e13c2784f51ca3c276db6db6db96b750c4f1c8b49d807ae09e13c13c13e09e13e09e13e13c027d49e82784f827827a83d04f09f04f04f04f09f09f27fa09e13e13ea4b413c27d25682782784f8278279d0d04f04f521a09e13e11c13dcdf413c23c23c13c27c23c27c13c27c13c13c27c23c13b6db6db6db72d6ea18f24f1e0b4a1c0d527827827827827827e5013c13c027827827a5413c13e2a09e09e41e41e41e09e41e09e09e09e8d04f04f736c09e09edb6db6db6dcf25add4313c782d27701ea84f13c63c2784f523a13cc784e13e13c2789f09e13c2789f13e483524e84f09e63c2784f36da138c718ee6ba138c784f09e638c784e31e13b6db6db6dcb5baaa430f05a4ec044f8f09e13aac2784e1c84f09e138c784edb6db6db72d6eaa50c3c16933007141390b04f04f04ed4827827827827104f04fc48278278278278275a413c13c13c9f6827827827827827734d80f04f04f04f04edb6db6db6dcb5ba9f4313c782d277020b
def s79 := M3 W V2 8 0x44e6389f13c4f13c9ec3c4f13c9f13e1f13e1f1398e63ba1e89cc731e2731e276db6db6e5b13430f05a4ca02ad3c13c13c13c027827827a5413c13c13c83c83c13c83c13c13d69b027827b6db6db6db73e96b750c4f1e0a89dc058e1394709e13e13c2784f09f07c2789f09e13c2789ec1e13c2789f09e13e0f84e51ca3847684e51e23c4784f09e27b0784edb6db6db72d6ea189e3c1513b00f5c13827827d4de854413c13c27c13c27c13c27c13c13e07c13c27c13c13c13c27c13c27c13c27c27c95e40f82782784f827827c0f827827c0f827c0f04f04f73dd04f08f08f04f08f09f04f09f04f04f09f80f04edb6db6db6dcb5ba864213c782d28703139e09e09e09e09e41e09e41e09e09e09ee79813c13db6db6db6db9f4b5ba84278f05a4ee023704f09e28f533a09c51ea63027c13c13c27c278827827a84d04f09f04f09f09f52da09e13e13e967413c13c13c27d26682782784f827c15c4a95d04f09f04f04f3a5a09c51c51dcef413c278a3c27c138a3c278a3c13c13c13c278a3c13b6db6db6db72d90b750c4f1e0b4a1c0d7e8e28e28e09e09e09e09e28e28e28e28ec514730730730714720f14714773ac28e28e28edb6db6db6dcb63edd4313c782d2770192a38278a38a38a38a3ad013c51e24a97d3a3851c51ec828e28edb6db6db6dcb642d74313c782d277013c
def F90 := M3 W V2 8 0x118e8d9b6db72d87c05ba861e0b499c01de8e28e28f541471471478471471471471475a0a3c238a39838a3d038a38a381471476db6db6db6e5af46ea189e3c1693b80c1cf45413ea93027827827d4de454027827827aa809f545985aa0c09e09f50b813e99b027827827ca0620f9d7c41ee2107907827cf9e20f20f9d4c41e09e16d813ea7b22b53b813c13dd174616742c09e09e09e09e14f813c13c1ef027907b6db6db6db73e96b750c4f1e0b4a1c0d867827827827827827827827827827827ad013c13c13ea8f027ce9e04f04f741c09e09e09e09edb6db6db6dcb5bada4313c782d27701a28c463a066db6dcb604dd4313c782d26700809e09e09e09e013c13c13ea87027907907827907907827827827a3413c13dcff027827b6db6db6db73e96b750c4c1e0b49dc062a784f09e13c04f21e43c2790f21e13c2784f4d09e13dcfb04f6db6db6db9f4b626861e0b499804b21394709f09e13c2728f09f07c2789f13ea7f42784f09e27b0784f09e27c2784f83e13c27c1f09ca3947744d09ca394784e51e13c4f28f09db6db6db6e5add43130782d2760226
def K45 := M3 W V2 8 0x84e51da813e13c2784f09ca3d44e84f13e13c2784f13d83b0784f13e13c279c1d09ca394708ed09ca394784f09ca3c4f28ec1db6db6db456abb4b5ba86278f0584ec041f09ca3b09f09e13c2784e51ea2342789f09e13c2789ec1d83c2789f09e13ce0684e51ca3b84e51e23c2784f13ca3b0728f2d6ea189e3c068bb00e351d545500278278a3d4c604f04faacc28eaa0a38a3d43e147a68c28e28f557954aaac28ee20a3827ca1ea4ed419851e7f74f36aa9d551851d549d8d37fa5d70a38a3ba768c4ce97851c51c51ea9b0a3aa828e09e28e28e0fd851e59b36db6db6db72d6eb5d0c4f1e0b4a1c0d567827827827827827d03d03d03d03a5413e81e81e81c13e81c13c13dd2b503d03d03d03b6db6db6db72d903750c4f1e0b49dc06431c31c31c063827863827863863d53e0c79bec18e18ee93831c31c31db6db6db6db96c3dbad7430f05a4ee02ab09c63cfd684f13c63c2798f09c27c2784f09e27c2789f09e93742784f31e13c279bdd09c638c774dd09c63cc784e31c63c2718f09db6db6db6e5b0f6ea18782d276020da81a553e191d2336db6dcb602dd6ba189e3c1693c0052e20a8864f66431a93c3984432a5f5436aa7c862d10ca67d285a82f4f661926f34ba674cd1879d1f0a82a03ee965cdb6db6db6dcb602dd4313c782d27701e3
def s36 := M3 W V2 8 0x42784f09e13c2784f09e13c8fe84eeada13c276db6db6db96b757ca4278b499803f613d5ae41f09e13c2784f09f07c2797dd09e13c27c1ec1e13f0784fc484ec1d83baae84f41d83c2784f09f83b0784fc1db6db6db6e5add5413c782d27601e68c754cdb6db96b75aea8278f05a4ce00ef567aab7552ea9cd535aa53547ea8dd517a9db538ea55d2a1a5174a26a54d41da7ff4fae9e7d3b3a70f4bb68edd18b9d4f0936104c16f82a30496080c0ffa5ab4b3e6db6db6db96b750c4f1e0b4a5809ce8e6a1a8109d13d09d13d13eacb027a13a13a13a27a13a27a13a27a27d58e427147a8ac84e89e89f4d7909d09d09d13d09d13d09e85712ac3527ea0dc84e89e84e84f385909d09d13c51d13d13eabf0a38a3ba9642714744f14742742714744f14740f6db6db6db6e892d6ea189e3c1694381c5c2728e13e13c2784f09e13e0f84f51e13c2784f13d83c2784f51e13c27c1f09ca3947751d09ca394784f09e13d4728f09db6db6db6e5add4293c782d27601eb84e51c27c2784f09e13c27c1f09e27c4fa6ad09e13c2789ec1e13c2789f09e13e0f84f09e27c27c1e51ca3ba8684e51ca3c2784f09e2794784edb6db6db72d6ea189c3c1693b0118c2728e13e13c2784f09e13e0f84f51e13c2784f13d83c2784f51e13c27c1f09ca394774fd09ca394784f09e13d4728f09db6db6db6e5add4313c762d27601eb
def B41 := M3 W V2 8 0x213c2784f09e13c2784f09e13c2784eeb7a13c2784edb6db6db72d6eaf9483c169330087d5eeabccb1d63d5de8cf19d27a4f8cf19e33c67c9eb1f07d5d6ab9da1f43e87ab6d19f07f1563ac775acb1e63ac758fb1d63e4758fa1fa8db6db6db72d6eaf9504f1694301106706700ce0ce0ce9c067067067067aa033833833a13a13e320c4274274270670c70c72e063863863a07b6db6db6db74496b757ca8278b49dc0707383380670670670670670670678310c432ad741818e18eeb3831c31c31e146db6db6db6e5add6baf9504f1693b80b5e70ce19c338670ce19c338670cfa1c33c27c1f09e13c2784fa1c33c27c1e19c63ac718e31c63c2758e19e13c2784fa1db6db6db6e5add5daa09e2d27601e3ce19c3386758e19c338670ce19c338670ce93e13e1613c2784f83c33c27c1e19c63ac718e31e13c2758e19e138c784f83db6db6db6e5add5f2a0942d27601ec827ab8d04f04f04f04f04e9c827827827827ab7d04f04f04f04ec413c13cbee827758d04f10f04f04edb6db6db6dcb62add5f2a09e2d27701bc8c0e2325f33abe6db6dcb616dd5f2a09e2d2670098
def D25 := M3 W V2 8 0x670ce19c338670ce19c338670ce19e13c2784f09e13e870cf09c338c7762d09c63c2784e19e13c2784edb6db6db72d822e50c4f1693b00d842728e13e13c2784f09e13e0f84f51e13c2784f13d83c2784f83e1394728eec3a1394728f09e13c27a8e51e13b6db6db6dcb60886278f05a4ec039504f589a09e09f41e09f41e09d03e09e09e09e09e09f41e09e09f03e09d34827827d07827d07827827c0f5072d209f41e09f03f03fa904fa0ea0ea0eec1a09e41e09e09f41d41e09e09e09f41d41f41e09f41db6db6db6db96b757c86278d85a50e06110c4301c0710c071d7f36db6dcb5bad75f2189e361693c005b413d616827c0f827d07827d07827d0740f827827827827c0f827d07827827c0f827ac1d04f04fa0fa0e209e09f03d41cb4827d0782747344da413e83a83a83baf6827907827d07827d07507827827827d07507d07827d076db6db6db6e5add5f2a09e3c1694381984310c4300380e218ebb9b6db6e5add6baf9504f1e0b49e002e6b03413c13c13c13c13882782782772413c13c13d5fe82782782782782782775cd10f04f04f04edb6db6db6dcb62add5f2a0782d27701aa8c0946db6dcb616dd5f2a0782d2670074
def s92 := M3 W V2 8 0x10c4310c00e0380e3b566db6db96c11aebe4313c782d27800b9cf0ce0cf59b819e19c19eb33033833833c33833c33c33ed019e19c19e19e19c033833833c33833c33833c33833c33833833833c13c13c63c13cc3c13c63c13cc3c13c13e480cf04e0ce18eed3a09e31c31e31e09e31c31e31e09e09c19e09e09e09db6db6db6db96c11babe4313c5a50e07079c19c033833a7019c19c19c19c19c19c19c61c31e240c70c7768c18e18edb6db6db6dcb600dd5f2189e2d2770161ce0ce0ce0ce0ce0ce0ce30e18f12063863bb3e0c70c76db6db6db6e5b046baf90c4f1693b8092c13d656827c0f827d07827d07827d0740f827827827827c0f827d07827827c0f8274d209e09f41f41c413c13e07a8396904fa0f04f81f81fd4827d07507507766d04f20f04fa0f04fa0ea0f04f04f04fa0ea0fa0f04fa0edb6db6db6dcb608be4313c782d287032f862188600701c4301c765cdb6db72d824017c86278f05a4f0018719eb2346758f19e33d63e49f19e33c678cf19d63e0f98f61e63e87ac6d19e87ac758eec9963cc758eb1d63e4758f61db6db6db6e5b045f2189e2d28601e1ce0ce019c19c19c19c19c19c61c31e240c70c7763c18e18edb6db6db6dcb609005f2189e2d2770134
def Z98 := M3 W V2 8 0xce8e033d6b60670670672c70672c72c77a033833963963806706706724f06724f06706706706706706724f0672c728795185e2833943ca8c28ad5c50e50e50f5a5819ca1e450672c70c72c72c756833863963963bb8e0c70c70c70c72c70671470c7287951b6db6db6db9bcb5babe4313c5a50e07379c19c19c19c19c19c19c19c19c19e0c4310c9e1d06063863bb860c70c70c7851b6db6db6db96b75b2be4313c5a4ee02e9cad4c0e218860072b4f21804fbe071dbf36db6dcde5b156eaf90c4f1693c007946071193ed9dbb36db6e5b0e6eaf90c4f16933804c4623023048e60e3b6e6db6dcde5add5f2009e2d26700a7864f0e20f20f30730730762983983c727df183983983891083cc1cc1cc1cc1d1a60e60ec938c1cc1db6db6db6db9bcb5ba86278f05a4ee036f027ad0d027acfd027813c09e04eaa409e04ee2409e04eaa409e04eaa409e04f027813c09e04f027813c09d34813c09e04e9a409e04f0271027039027813c09d1c813c09d1c813bb66813c41e04f107813c09e04f107813b6db6db6db6dcb608dd5f2189e3c16944019f4310c4310c00e038860380e3b5e6db6db96c01babe4313c782d27800d7
def e22 := M3 W V2 8 0x209c51e09e51e09f03e09e51e09e51c13e09e09e09e09e51e09e13e09e09f03e09e51e09e09e09e13d41e09e09e51e09e09f03e09c51c51dddb4138a3c13ca3c13ca38a3c13c13c13ca38a3c13b6db6db6db72d6eb410c4f1e0b4a1c0b720caddc507283b0a507283b88507283941dc4283941c81e40f283941ca0e507283b0a507283b0b5b98a0e5070507283941da403911234283903c81f2a141ca0e507283d6ce283941ddd7141ca0e507283941db6db6db6db6e6f2d6eaf90c4f1e0b4a200c52188621801c0710c071dd336db6dcb5bad95f2189e3c1693c0061d6de0710c4310c0700c95b58038ee79b6db6e6f2d8ab757c861e0b49e0039630251b6db72d873757c861e0b499c01d231188c0e00e3b966db6dcde5add5f200782d267009e827507827827827827507827827827104ea0ea0f04f04e9c827827827aa413a83c13a83a83a83a83b6db6db6d944ad8d2d6eaf90c4f1e0a09dc072a09d41e09e09e09e09d41e09dc1388275075078278274e413c13c13d5209dc13a83c13a83a83cb5babe4313c780e177017a
def V52 := M3 W V2 8 0x209e09e09e09e09e09e09e09e09e09e09e09e09e09d6904f04f5a7a09e09e09d6904f04f04f56fa09ddf3413c13c13c13c83c13b6db6db6db72d6eaf9004f1e0b49dc084209c31eb97413c27863c13c27c13d7268278c78c7104f18f04f18f18f5c7a09e31c13e09e09e09e13e13eb8b413c27c13c13c27c13c27d6e68278278c782755209eb07413863863bbde8270c78c78270c78278c78278c70c78270c78276db6db6db6e5b156eaf90c3c1694381ade386380c70c74a86386386386380c70c70c704f0c70c704f072b6f0638a9581831c31ddeb063863863b6db6db6db72d85b757c861e0b49dc06f71c31e09e09c413c13c13ad209e09e09eb87413c13c1383904f04f04f04f04e18e18e18f04edb6db6db6dcb62add5da18782d277019e84f13c63c2718f09e13cc709f09e13c4f84f09e13c4f30f09e13d0f84e31c63bbce84e31e138c718f09c63c276db6db6db96ca22a861e0b49d8072a13c4f18f09e27c27ae1d09e63c2798e13e13c2789f09e13c4f84f13eb6b42784f31e13b5213d5fe84e31c63bbc684e31e13cc784f31c63c2718f09db6db6db6e5add5f200782d2760242c784f09dd21384f84f09e1387213c2784f09e138c718f09db6db6db6e5add5da00782d26601248270c7827827c0f8278c7827827827c878278c782704f82782782782782784f827827c874878278278c7827c87827c0f8270c70c7777d04e18f04f04f18f04f04f18e18f04e18f04edb6db6db6dcb5bad05f218782d28702b8
def n73 := M3 W V2 8 0x150544310c00e0071e0f36db6dcb5bad7431dc9e3c1693c005d51c51c13c13c13c51c51c51d2a28e28e60e60e60e28e41e28e28e28e8d147147782c28edb6db6db6dcee5add4313c782d277018faecd5d7a09f03e09f03e09f03e09f03d03e09e09e09e09f03e09f03e09d15c16bab413c13e07e078827c0f827827c0f5072d305104f04f82c13e07c13e07e07d5d6827827c0fc0fe2c13a83a83bc0e50780f827c0f827c0f507827507827c0f5078276db6db6db6e5add5f218943c1694381c4c310c4308c08600708c291b6db6e892d6eaf90c4a1e0b49e0030618862181a000e039063c066db6db96b75aebe43128782d27800c684e31e13c4f84f83e13c4f84f13c27c2784f09e27c2789f09e27a8784f09e27c27c1f09f07c2718e31ddff42718f09e27c2789e31e138c784edb6db6db72d892f90c3c1693b0116c09eba3409e04f027813c09d54813c09dc4813c09d54813c09e04f027ae7d027813c09e04f027813b1027813a69027813d6ae813c09e04e9a409e04f027ab9d02777ed027883c09e04f027813c41e04edb6db6db6db72d8ab757c86278f05a51006050c4310c0862181a0395a990c0d2ae33bee6db6db96c2dbabe4313c782d27800f5
def D51 := M3 W V2 8 0x813c09e04f027813c09e04f0271027813d796813905813c09e04ee2409e04eaa409e04f0278138813c09e51b409e04f5eda04e07204f027813a39027813c09d1c813c09e04e8e409e04e3a3c5e813c09e04f807813c09f00f0276db6db6db6db96b757c863c93c782d2880354827827827827827827827827827104f04f04f04f5e3a09e09e09f2904f04f04f04f04ef15a09e09e09e09db6db6db6db96b757caa430f05a4ee039704f5e9a09f03e09f03e09f03e09ebcf207c13c13c13d796827827c0f82745609e09f03e09f03f03e4d3413e07c13e07a83c13e07c13e0b04f04f81f04f81ea0ea0ef13a09e03e09f03e09f03d41e09e09e09f03d41e09f03db6db6db6db96b75ac86278f05a50e06710c4310c933cf119b6db6e5add6bb590c4f1e0b49e0029e09e09e09e09e09e09e09e09e09e09d6904f04f04f04f04f04f04f04ef0fa09e09e09e09db6db6db6db96b75a686278f05a4ee032b04f04f04f04f04f04f04f263a09e09ebc7413c13c13bc368278278276db6db6db6e5add6b1e49e3c1693b80ab42784f09e47f42784ef0ba13b6db6db6dcb5bad6550f05a4cc018d04f5df903e09e09e09d81ebbb413f03c13aa904fc0f04f04f81f04e8ac13c13c13e07c13f03f038827e0760725609e09f84827e07827c0fc0f104f04fc0fc0ed5827e07607607784d04f08f08f04f08fc0f04fc0f04f04fc0ec0f04edb6db6db6dcb5ba863b93c782d2870355
def e42 := M3 W V2 8 0x209ebfb413d7ee827d0740f827827827827c0f827d07827827c0f8274d209e09f41f41ebf3413e83c13c13e07a83c13e83c13a38aa0827827d07d07da413e83c13e07c13e83a83a83bc8e827907827d07827d07507827827827d07507827d076db6db6db6e5add59a189e3c1694381b7c6218862181a00701c790cdb6db72d6eb5d6686278f05a4f0018509d09c8c42742742742742762983a13a13a13a13a13b90c1d09d09d09d09cc1cc1d1a60e60e60edb6db6db6dd0a5add4313c782d27701ad84e31e13c27c1f09e63c2709f09e13c2784f09e27a8784f09e63c2784f83e138c718ef1fa138c784f09e638c784e31e13b6db6db6dcb5bacc430f05a4ec03d70657d6207903d85207903dc4207903c81e40f207903c103c81e40f207903d85207815207903c103c81e40f25481e40f2d081e40f03901615207903c81e2a903c81e40f207b0a40f207bc76207903c81e40f207903db6db6db6db6e7d2d6eaf90c4f1e0b4a200cae188621801c0710c071e3736db6dcb5bada5f2189e3c1693c0061c09ca257c6813c09e04f02745604f02771204f027813c09c409e04f027813c09e04ec2c09e04e8ac09e04e204e07204f027813a39027813b49027813a39027813c09d1c813bc66813c03e01f027813c09e01f0276db6db6db6db96c85babe4313c782d28803238600701c070a46db6db96c85aebe4313c782d27800a0
def C80 := M3 W V2 8 0xa40d60d82c796cdb6db74396b75ae86278f05a4f001473ed838546db6dd0e5b0f6ea18782d267008184e51c27c2784f09e13c27c1f09e27c2784f09e27b0784f09e27c2784f83e1394728e11da1394788f09e13c2789ec1e13b6db6db6dcb5ba86278f0564ec03d7607ac0b413aa904fa0e81f04f04f04f04f81f04fa0f04f04f81f04f5c9a09e09f41f41c413e83c13c13e07a83969a20827827d1209f41e09f41f41de904fa0f04f81f81f577a09d41d41de57283c83a83e83c13e83a83c13c13c13e83a83c13b6db6db6db72d6eaed0c4f1e0b4a1c0dce188606810c00e0385236db6dd125add5da189e3c1693c005bc30544310c001c0701c794cdb6db72d6eb5d7686278f05a4f0018d04f09e28f601a09c51c13e09e09e13e09e13e09e09e09e09e83e09e51e51c413ca3c13ca3ca3d71e82782782784f307827827947827b07827a0f827147147793d04f28e28f28f04e28e28f04f04f04f28e28f04edb6db6db6dcb650dd4313c782d2870315a38a38a38278278a38a38a3814714730730730730714730720f147147792c28e28e28edb6db6db6dcb646dd4313c782d277018c
def V70 := M3 W V2 8 0x2c37218f399b6db6e5b266eb5d0c4f1e0b49e00252c37218863cde6db6db96c3dbad75f218782d278009ea8db6db96c9a1edd430f05a4ce00cfa413c13d836827827827104f04f04f04f04f04f04f04f04f04f04f04ef3da21e21e09e09db6db6db6db96c3dbabe430f05a4ee03310c4310c4300380e3cd66db6db96c05babe4313c782d27800b9ce0ce0ce0ce0ce9c0670670670670674e033833833833833c18862193f1a0c0c70c7799c18e18e18f0a36db6db6db72d80b757c86278b49dc070a13b07a13d846427b07c84ec1e84ec1e41e84e84e84e84ec1e84ec1ec1f4838c1d09d83d09c9542742742760f30742760f427a1509d09d83d09d83d09d83cc1d83d83ec17183983bcc642740f30742730742760f30742760f6db6db6db6e872d6ea189e3c16943819bc13c138a904f04f04f04f04f04f04eb4827827827827827827827827797d04f20f04f04edb6db6db6dcb5badc4313c782d2770193
def b73 := M3 W V2 8 0x82704f82782782782704f82782782784f827704ea0e5a413c27c13c27c13c27c13c27c13c27c13c13c13c13d07c13c13e07e078827704f04f41f04f41f08ea0ef49a09e11e09e09e11e09e11e13e09e13e09e09db6db6db6db96b757c863c13c5a50e062704e18f04f04f81f04f18f04f04f04f04f04e09f04f04f04f04f04f09f04f04f04f04f04f04f90f04f04e18e18ef47a09c31e09e09e31e09e09c31e09e09e09db6db6db6db96b75a0be4310c5a50e04e18718718784784784708f847847847847847307847847847b07847847d07d07108f08e30e30f191861c61c61dc238c3c238c3b8471871d211f03e11e61e11e61e11e61e11e61e11e23e11e23e11e61e11ec1db6db6db6db96b757c86278b44050e0609627ac43607d84ed07b04da0f603b41ebff57dec0faf9d5efb03ebd7683d786d07c0faedd5d3ab9b683e83d706adfc303f03e52356f6ad7da0eda568eaced597ab27683d62ec0f656b0f55f6d076d23bf463e7a1da0e20bb41c37f683868ec0fc0fd07d07082da0eba683b68db6db6db6dcb5babe4313c782d29703d18610c0827413a2a827413b88827b03c827413a09d04e827e1104e827413a09d04e827616bb3209d04e4aa09d04e104e827413a38827413b480701a209d04e4e209d04e827abdc827413a03d01f6259e83203d04e80f407a03d01edb6db6db6db74496b757c86278f05a51006af0c827507827827827827507827827827104ea0ea0f04f04e9c827827827aa413a83c13a83a83a83a83b6db6db6d944b11d2d6eaf90c4f1e0b09dc074f827507827827827827507827704e209d41d41e09e09d3904f04f04f54827704ea0f04ea0ea0f2d6eaf90c4f1e0345dc05f20c2182c1f58160a95fdac3f20c7102a20c552be33044195e9abbf575e06961d90658664180d02a0947c0701a01cacfd599ab1301cb0bd61581a20c1d00e5616abcc0d1e7f463679dc511220540d0c10381a0346db6db6db6db96b75aebe4313c782d288031e
def q18 := M3 W V2 8 0xce38e0ce38e0ce0ce38e0ce38e0ce58e58ef40670670670670671c706714f0670670670670670670671c742750f50fd28338c3968c213b427427427a1419d09d43c19c71c31c71c71d5a0ce18e38e84e18e18e18e0ce84e84e30ea1edb6db6db6dce25add5f2189e2d287035484fb1dd18eba607d8e68c7b1bd18eba427e43c63c63d8c684f84f84f8c75d213ec5f427e43cc3e07c63cc3d8b6c87ae0d5bf84c3c87c7868c9cf57a31e31e31d748c7b15d18f18f09f09f18f30edb6db6db6dcb5bad05f2189e2d29702e0c70638063831c18e0c7063831d34063831c74063831c18e04f0c3831c09e1870c3861e0a42400c7063bd56063831c18e0c76db6db6db6db96b75aed05f2189e2d2880210c70c782745609f03c31dc13c13c13c13e07c13e07827c13c13c13c13e07c13e07c13c138c3b827827827c0f827c0f827c0f827827c0fc0f104f04e18e18ef53831c31c31f03e09f03c31e09c31e09c31e09db6db6db6db96b759abe4313c5a50e060704f18e18f635a09c31e09e09e09e09c13e09e09e31e09e13e13ec67413c13c13c13c13c13c13c13cc3c13c13d43d4388278270c70c77a8d04f18e18f18f04e18f04f04e18f04f04f04edb6db6db6dcb658dd5f2189e2d28702c1c70c70c70c70c70c704f04f187187187187287287018e18ef4f831c31db6db6db6db96cadbabe4313c5a4ee02b709c63c2784f09e1384f84f09e13c2784f09e13c2784f61e13c27d0fa1c42784e31c63bd3684e31e13c2718f09e13c276db6db6db96b757c83278b49d8078e7813c09e04f47009e04f61409e04f027813c09e04f027813c013c09e10f087843c81e40f004f027813d0d027813de97013c09e04f6db6db6db6db9f4b5bad05f2189e2d288022a
def g33 := M3 W V2 8 0x61e23c61c61c61c61c61c23e21c61e23e21c61e21cc1cc1c61cc1ec1c61e41f24d1295b183c438c38c3c66e1879871871871871878871879873071871d061e3330c3cc38c3cc38c3cc38c3cc38c3c47c43c478c3cc3983d83b6db6db6db72d6eaf90c4f16890a1c0ce683ec97607e83d83e83d926a0fa0fa0fc0fd07b07c0fb23d60f64598b07b16da0f4abac1e83e527507d8fed076d2c1db4d07ac5d41eaae83b691e3a32b3d8eb07b07b07d07a0fa0fb07b07083d60eba583ae8db6db6db6dcb5babe4313c862d2970306c1c60e1060c1c60e20f1838c1c60ec0c1c60eb20c1c60f11041e3071838e83071838c1d1c1838c1c74183d626183883c60e3077b0c3071838c1c60e3076db6db6db6db96b75aebe4313c862d288026c83c41e40f207883c41e041e20f107b0a20f107b020f207883c41e20f47041e20f2d041e20f107903c41e20f107883c41ea2883c41ef5f841e20f107883db6db6db6db6e7d2d6eaf90c4f218b4a2009bb0730782782782782720f82782782782782782745705104f04f81f04f04f04f81e60e3a3104f04f04f81f04f81f04f04f81f81fa58273073077aec60e60f04f04e60f04e60f04f81e60f04edb6db6db6dcb5babe43128862d28702ce8270c7b21d04e18f04f04f04f18f04f18f04f04e09f04f04f04f09f09f641a09e09e09e09e09e09e09e09ea1e09e09c31c31deb7413863c63c13863c13c13863c13c13c13b6db6db6db72d8ab757c86218b4a1c0a6b1c31c31c13c61c61ca1c31c31d6818edb6db6db6dcb616dd5f218862d27700f284e31e13c2784f09c27c2784f09e13c2784f09e13c27d0f09e138c718ef59a138c784f09c63c2784f09db6db6db6e5add5f200862d27601b4
def A80 := M3 W V2 8 0xc70c7018e18e18e09e30e30e30e30f0a4494bd831c31dedf063863b6db6db6db72d6eb5d7c80278b49dc053b1c31d88278278275a413827c13c13c13c13c13c13c13d70e8278270c70c78276db6db6db6e5add5f2ed004f1693b80b9cf04f4a827827827827827827827804f10f10f10f10f81605a5cc09e09e09e8d04f04f7b6c09edb6db6db6dcf65add5f2009e2d27701a782784f0c78270c7b2bd04f04f09f09f655a09e09e09e13e09e13e09e09e13c13e09e09e09e13e13c413c13c13c13c13c13c87b104f04f82e0b4b3a09e09c31c31ded7413863c13863c27c13c13863c13c13c13b6db6db6db72d90c557c86278b4a1c0c3b1c31c31c31c13c61c61c61e1489296306386397031db6db6db6db96c8616be4313c5a4ee024309c63c2784f09e13c4f09f09e13c2789f09e13c2784f09e13d0f84f09f07e0fa57d09e138c718ef69a138c784f09c63c2784f09db6db6db6e5afd5f2189e2d2760205c1c60e307813c09e04ec2c09e04f027813d9468138c1d8813b1027813d39e813c09e04e8ac09e04f027813c09c60e3071838c1e04edb6db6db6db72d8ab757c86279285a510045783907c13983b104f04f04f4e5a09e09e09d2b04f04f04f04f04e60e60f04edb6db6db6dcb5babe4013c942d2770169
def u66 := M3 W V2 8 0x4f04f04f04f04f4a827827827827827827827e5013c43c43c43e05816997027827bdfe04f04f04f6db6db6db6e5b106eaf90c4f1693b80d8413c63863d9ae82784f0c78278278278c78278c78c7b34d04f18f04e09f04f04f09f04f04f04f04f04f04f30ec413c13e299253268278270c70c77bed04f18e18f18f04e18f04f04e18f04f04f04edb6db6db6dcb62add5f2009e2d28702e7c70c7018e18e950c70c70c704f04f04f0c718718718718785224a63c18e18ef7b831c31db6db6db6db96c2dbabe4013c5a4ee032709e278c784f09e13cc784e13e13c2789f09e13c2784f09e13c27b0f09e13e5349241a13c2718e31def342718f09e138c784f09e13b6db6db6dcb5bab94013c5a4ec041904f09e09f04f04f04f04e09f665a09e13e09e13e13c413c27c13c27c13c278278ab04f09f04f09f09f655a09e13e09e13e09e13e09e09e09e09e83e09e09f05c1698b413d07c13d07c13d07c13d07c23827bdde82784782782784784f82784f84784f82784f8278276db6db6db6e5add5f219004f1694381dd4f04f009e09e09e09e09e09e21e21e21f02c0b4c3813c13c13d1a09e09ef75813db6db6db6db9f4b5babe4013c5a4ee02f513ecc3597e89f65da63cc7b2dd13e27c88689f13e27d87b28d31ec3d90698f5cfab8b53a6a60d61e87c7968cecf73a63cc798f31e27c4f98f61db6db6db6e5add5f2009e2d286023589d13a4f44e31d13a4f44e93c27a2744e89d13a2761e89cc3a2744f45a2d2fe44e89d138c749e31c63bdc644e31c63a2744e61db6db6db6e892d5f2009e2d2760200
def E86 := M3 W V2 8 0xc7063831c18e018e0c7063c680c7063831c18e04f027d97e063813c30e1876030e1878290929a3031c18ef8d818e0c7063831db6db6db6db6e5b156eb5d7c86278b4a20086a04e0c7063831d8813c09e04ed2409e04f027813a69027813969027813a69027813c09e04f65da04f027813c09e04ec409e04f5c9a04f027063c09c18e0c7813b6db6db6db6dcb62add5f2ed0c4f169440141c13c63863d9e682784f0c78278278278c782704f8278278c782784f84fb34d04f09f04f04f04f04f04f04f30ec413c13e29924fde8278270c70c77c5d04f18e18f18f04e18f04f04e18f04f04f04edb6db6db6dcb62add5ca189e2d28702e7c70c7018e18e950c70c70c70c70c704f04f0c7187187187187852249fac18e18ef89831c31db6db6db6db96c2dbab94313c5a4ee033f9c19c19e19c19f21c19e19d8067867067867067c87067867867da033c33833833833833833c33833c33833c33833c33833c13c13c13c13c63c13e43c13c63c13e43833c13833863be1e8270c78278c78278c78278c78278c70678278278276db6db6db6e5add5f2e50c4f1694381b546738f19f43c67ac7d19ca7c678cf19e33c6738f83e63d8798fa1c24f467a1e71ce3be1638e71ce3cc738f51ce3d876db6db6db96b757286278b4a18077609e13c31e09c31e09e09e31e31f6904f04f04f04f18ec027c13c13c27c13c13c13c27c13c13c13c13c13c13cc3b104f04f50f50f5c7a09e09c31c31df07413863c13863c13c13863c13c13c13b6db6db6db72d944557c86278b4a1c0b727813d1c027813ecdf013c09e04f027a2a04f027813c09e04f027813e15027813c09e009e04f027d996027843c21e10f6202c05a66c04f027813d0d027813df03013c09e04f6db6db6db6db9f4b62add5f2189e2d28802ae
def B97 := M3 W V2 8 0x209c31e09e13e09f03e09e13e09e13e09e09f03e09e09c13e09e09e09e09e13e09e13e09e09e13d21e09e09e09f03e09e13e09f03f03f8b04f04f81f81e209e09c31c31df3b413863c13c27c13c27c13c13c27863c13863c13b6db6db6db72d6eb3d7c86278b4a1c0cf231d74b45d689a13ed0b59fe84fb3ed18f637a31ecf759deb3ad18f673a31ece3427c63ae909f66daccf598e84fb2cd09f09f09f30f653a61ec8b3118f5d3ab9b53b6a71d30f21f1e9a3433e6e8c75d231ec9f463c63c63c63c27c27c63cc3b6db6db6db72d8ab757c86278b4a5c0db31c18e4e031c18e4a831c18e8a831c18e0c7063d9e6063831c18e0c7027813ecd7013c09e0c70c3861c30e187620a424a70c0c7063be5e063831c18e0c76db6db6db6db96c5616dd5f2189e2d288026ec7b40c8a80c70c7b43c8ada0e0c71d031c31c31d150c72d031c31c13c13c13d9404f45431ecaf0278638278c3a3830e30eb20c3b0a18e30f643831eba3572ea75d4df861c43c31c31df33467e7cac18e3a063c6660c70c70c70c70c704f0c71876db6db6db6e5b0b6eaf90c4f1694381bce386380c70c70c70c704f04f04f18718718718785224a6ec18e18ef93831c31db6db6db6db96c4a16be4313c5a4ee02e509d09d13d13ed07213863da06854213a27a13a27a13863a13a13a27a13a27a13a27827a13a13a13a27a27d98642742742742750f6109c61d09d09e85a169af213a13a13863a27863863be464270c744f4270c70c74274271876db6db6db6e892d8aaf90c4f16943819f42718f09e13c2784f13c27c2784f09e27c2784f09e13c2784f43e13c27c1f83e9ab42784e31c63be3e84e31e13c2718f09e13c276db6db6db96c497c86278b49d8081613a13a13a13a13b427427427a69c18e18e84edb6db6db6dd125b0b5f2189e2d277010a
def Z31 := M3 W V2 8 0x42789e31e13c2784f09c27c2784f13e13c2784f09e13c2784f61e13c27ca6929ff42784e31c63beae84e31e13c2718f09e13c276db6db6db96b757c7e278b49d8080707307827827827827c0f20f827827827b4dd04f04e60eb23104f04f81f04f04f81f81f4fba09f03e09e09f03e09f03e09f03e09f03cc1cc1df53183983c13c13983c13983c13983e07c13e07b6db6db6db72d892f90c4f250b4a1c0b630782720f3076209e09e09e9f3413c13c13c13c13983983c13b6db6db6db72d892f8fc4f250b49dc04f227da1e89f83e27c4fb4bd695a27c4f89f693a27c4fa1f83e27d0fb48d13f07d756a8cd4f7a87d0f8f5d1a39f4f44f89f13e27c4f89f13e87b6db6db6dcb624be4313c5a50c045309c63c2784e13e13c2784f13e13c2784f09e13c27a1f09e13e0fc1f4efa13c2718e31df4b42718f09e138c784f09e13b6db6db6dcb624b84313c5a4ec03c93c13c13c13c13c13c13c027887887887907907d3d604f04f04f46827827be8e04f6db6db6db6e7d2d892f90c4f1693b80bf42789e31e13c2784f09e2784f84f09e13c2784f09e13d0f84f09f0b85a79d09e138c718efa1a138c784f09c63c2784f09db6db6db6e5b125f1f89e2d27601eb84e31e13c2784f09e2784f84f09e13c4f84f09e13c2784f09f07e0fa77d09e138c718ef9fa138c784f09c63c2784f09db6db6db6e5b125f2189c2d27601e4
def R33 := M3 W V2 8 0xc1c60ec60e307283941d85283b183883c41ec60e307183941ca0e628c1ca0e30718398a307283941c41e5071838c1c60f6ad860e3076c60e3071838c1db6db6db6db6e732d6eaf90c4f250b4a2009ab0720f30760c1d41d41d8a60e60e60e9530750750720f5073073073073073076db6db6db6e5add5f2189e4a1493b80b7e70671c70670670670672c72c7b54c0ce0ce0ce0ce0ce38e0ce0ce0ce0ce0ce0ce0ce84eb0e84e84e84e0ce84ed0e0ce18e38e0ce18e38e84e18e18e84e0ce84e18e84eb0edb6db6db6dce65add5f218942d287029bce19c338670ce19c338670ce19c3386784f61e13c2784e19e13e870ce31ce3c2718e31e1386784e31e13d876db6db6db96b757886250b49d8070b071838c1c60f027813c09d85813c09e04f027813da96813c09c60ec409e04f02761604f027813b0b027813d416813c09e04e8ac09e04f0278138c1c60e3071838c1c60f0276db6db6db6db96c49babe4313c942d28802aec1c83e09cc1d8827827827a81d04f04f04e958278278278278273073078276db6db6db6e5add5f1f89e4a1693b80b4c13c27863da8682784f0c751609e09e09e13e09e13e13f6904f09f04f09e09f04f04f09f04f09f09f69fa09e13e09e13e09e09e09e09e09e13e09e43e43f4b04f09f04f21f21e209e09f05c16a03413c13863863bebe82784f0c784f82784f0c784f8278270c78278278276db6db6db6e5b126eaf90c4f1694381e66386380c70c74a8638638638278278638c38c38c38c3c29124fd60c70c77d6c18e18edb6db6db6dcb616dd5f2189e2d2770187
def v44 := M3 W V2 8 0x1838c1c0c1e2220c61460e20f107b0a20f1078c1c60e30761460ec0c1c60f5d9a2254561838c1c60e4a8c1c86034107883c60e307183daf61838c1c60e307183b6db6db6db6dd125add5f2189e4a16944014160e41e60ec183a83a83d44e3073073074a983a83a83907a83983983983983b6db6db6d8c4b5dd2d6eaf90c4f250b09dc05f70720f6c183a83a83d4463073073074a983a83a83907a83b307060e60f2d6eaf90c4f250345dc04c3071838418307183883c60e30718381838c1c60eb20c1ebaf444a87c3071838c1d451838c1c60f6a1860e3071d01a034107883c60e3077d9c3071838c1c60edb6db6db6db72d6eb5d7c86279285a51004f307883c41e40f207883c41e041e20f1d041e20f1078107903c81f50b841e20f107da56107903c81e20f107883c41e20f61441e20f7d8c20f107883db6db6db6db6e7d2d6eaf90c4f250b4a20096e04e307183c09e04f02761604f02703076204f027813b0b027813c09e04f509a04f027813a39027813b0b027813a2b027813c09e04f027183c09c60e307183c09db6db6db6db6e5b216eaf90c4f250b4a200a2207c09e04f0271027207903f05813c09e04e40f6204f027813d41e813c09e04f027b58d027813c09d15813c09e04f027813c09d45813c09d15813c09c74207c09f00f027c03c09db6db6db6db6e5add5f218f24f250b4a200af2872876209e09e09e2b04f04f04f04f04f04f04f04e50f04edb6db6db6dcb5babe55218942d2770136
def x11 := M3 W V2 8 0x209ca1e09e09e09e09e09ea1e09f03e09ea1e09ea1e09ea1e09f21f21daa41f04f04f04f04ee09e09ea1e09e83e09e09f03e09e09ea1e09e09f21f21c413c13d07943943beee827287827827827a87827a87287827827827a876db6db6db6e5add5f2690c4f16943819ff1d741c75d071c71c71d742c7b65cda5b262c72c75876871c75d053d5514f14f14f14f24f687b57d6ab98587587587687a8fcb0ea1f295871d741c7b63cba5b0e1c71c77dcc38e38e38e58e38e29e38eb0e1099b6db6db6db9ccb5babe4313c5a52e061d9c71c19c71c19c19c19c19c19c19c19c71c19c53c19c19c19c19c19c19c61cb46109d09d09d09da1c19d09d43c19c71c31c71c71ed8b0338638e3a13863863a13833a13a138c3ac3b6db6db6db73996b757886278b4a1c0adf8e71d63ac78cf19ca794f8cf19e33c6738f83ed53587b0f61f43849e8cf43f4a71ce3bede38e71ce3ac738f51ce3d87da36db6db6dcb5babc4313c5a50c03db9c71c19c71c19c19c19c71c19cb1cb1ed8b0338338338338338e38338a78338338338338338338c3968c213a13a13a13b43833a13a878338638e3a13863863a13833a13a138c3ac3b6db6db6db73996b757c86278a4a1c0adf38670ce19c338670ce19c338670ce19c339875a42784f09e13e870cf09e8786718e71e138c718f09c33c2784e61ec3b6db6db6dcb5babc4313c524ec03c319ce3c6758f19e3394f29f19e33c678ce71ed5b4c7b0f31f43d476b0f43ce39c7096c71ce39c758e71ea39c7b0edb6db6db72d6eaf90c4f1494300e95afeb5cd81f81f81f81f6b7b03ed6b5acec0fc0fb57d6ab98b29d81f647b03f03ebb7546ea8bd81f2a5b03ed4f5a8eb4ed699b03db4c0fb47d81eda607b2b81f259a3db46967dad81e20db03f03f03f03f03f03f03d74c0f03ccdb6db6db6dcb5babe4313c942d2970343
def s93 := M3 W V2 8 0x867b6ed0cf89fa0f0cf0cf6d9913e19e19e19e19de27844fb6bd0cf89f0cf6d5a19f13f41f03e13f41f41f41ebc3433e07e83db3ec476d311d13df93623c27e23e23e23e23e23e27e23e27e23e83b6db6db6db72d6eaf90c77278b4a5c0b9b3819c019c0ce067033a38067033819c0cec0ce00ce067033819eda3019c0ce067b6dc067033a3883106577e0c80d009e04f7e3c04f027813c09edb6db6db6db72d6eb5d7c863b93c5a51004ab9c19c19c19c19c19c19c19c19c61c61ca1c31c31df8b063863b6db6db6db72d8eb757c86278b49dc04ff3833833c33833833833833833833b86700ce0ce0cf0ce0cf0cec033833c33c33bd019c19e09e09e09e09e09f41c19e09e09e09f41c19d41df87413c23c13c13833c13c23c13e83c13c13b6db6db6db72d6eacd0c77278b4a1c0b2338e38338e38338338339638339638338339638338338338a78338a78338338a78338338338338338e38c3b0a0ce30e30e30e30e50f5dd819ca1c19c71c31c71c71d5a0ce18e38e38efc1831c31c31c31c19c51c31c61db6db6db6db9dcb5babe4313c5a50e06539e19c19eda7033833db460670670678670678678677a033833c33b00ce0ce0cf0ce0cf0ce0ce0cf0ce0ce0ce0cf04f04f18f04f30f04f18f04f04f04f92033c13833863befe8278c70c78c78270c78c78278270678278278276db6db6db6e5b1e6eaf90c4f16943819f670670670670670670670671870c72870c70c77dec18e18edb6db6db6dcb638dd5f2189e2d2770133ce0cec19c19c61e21c31c31cb818edb6db6db6dcb63cd75f2189e2d27700e8
def d90 := M3 W V2 8 0x827827827827827827827827827931d04ec413c13c13c138827827827827ab7cfd9a09e09e09e09db6db6db6db96b757c79279085a4ee036709c63c2784f09e13c4f09f09e13c2789f09e13c2784f09e13d0f84f09f07e0f903d09e138c718efd7a138c784f09c63c2784f09db6db6db6e5b0a5f2189e2d27602058cf6e9a33ac76ac678ce93e33c678cf6e5a33c67c9e93f07c4fb70d83e27e0f934d19f27e0f58eb1dfab2c789eb1d63e4f58f91d63e0f6db6db6db96b757c86210b4a18086b383380670670670670670670670670c7b73c86499e0670c70c77e9c18e18e18edb6db6db6dcb5bad75f218842d27701768c0e49967e8cdb6db96c25babe431085a4ce011f9e338670ce19d3819c338670ce19c3386784f09e27c2784f09e4c7427b71d09c338c77e7d09c63c2784f13c63c2718f09db6db6db6e5add5f1e4842d27601ed84f09e13c2784f09e13c2784f09e47f3f3684f09db6db6db6e5add5f290842d266010884e31e13c27c1f09e13c4f09f09e13c2789f09e13c4f50f09e13c27c1f83e40f427c1f09c638c77e5d09c63c2784f13c63c2718f09db6db6db6e5b0a5f218842d2760210
def p60 := M3 W V2 8 0x33833833a63833833833dbf6067067067067067067b7cc0ce0ce89e0cf04f04f04e0cf04f81f81fc5827827c0f06744f8270670c74c70c70c70678270c78274c70678278278276db6db6db6e5add6b2ed0c4f169438153e70676019c19c19c19c19e09e09c31e09db6db6db6db96b75a6bb4313c5a4ee01f59e19c19c19c19c55067867067067067b7cc0ce0ce0ce0ce0ce0cec19e09e09e09c19e09f0cb77d6e5a09e09ebcb413dbde8270670c77f1d04e18e0cf04f09f04f04f09e18f04f04f04edb6db6db6dcb5bad65f1e49e2d28702c1ce0ce0cf04f04f8c8278270c78276db6db6db6e5add6b2ecf24f1693b8072c13c13c13c13c13d5be704e209e09e09d8827827af1cfe1a09e09db6db6db6db96b75acbe5513c5a4ee029504f6f3a09e09f03e09e09d03e09e09e09eddf413c13e07c13e07c13e07c13a2b04f81f04f81f04f81f81f269a09f03d8827c0f5072d209f03e09d15c16ddb413e07c13e07c13e07e07849e827c0fc0fea413e07a83a83bf7e82780f827827c0f507827827c0f827c0f507c0f827c0f6db6db6db6e5add5f2189e421694381f74310c933c034b78c864480e3f766db6db96b75aebe4313c842d27800d78c0e2324cb3f6e6db6dcb612dd5f2189e2d2670098
def T99 := M3 W V2 8 0x19c53c19c53c19c19c53c19c93c19c93c19c19c93c19c19c19c53c19c53c53f680ce0ce29e29e019c19c19c19c19c53c43d8506710f61413c43c13c83ea4f0338878338a78638a78a7ab419c31c53c53dfdf0638638638638338a38a7863887b6db6db6db73c96b757c86278b4a1c0dbf3833833c33833e07833c33833c33833833e07833833c33833833833833833c33833c33833833c33833c13c13c13c13c63c13e43c13c13e43833c13833863bfb68270c78278c78278c78278278c70678278278276db6db6db6e5add6a2f90c4f169438189c13d07943c13c13c13c13c13d43c13dc26827a87827a87827a8782747324ca907c13c13d07c13c13dbde827827a87827a0fa0f925d04f04f6b1a09e09ea1e09e09ebdb649525a09e09e83d82872877f5d04e50f04f04f04f50f04f50e50f04f04f04f50edb6db6db6dcb5babe552189e2d2870393a1e09e09d2b04f04f04f04f04f04ee09e09e09ea47413c13943943c13b6db6db6db72d6eaf95286278b49dc056a19ee0b433e27a63dc0e867c4f867b80d0ce98f6ffa19e19d13e19e19e19edf7433bc4f089f81f09f81f0cf89f81fc2dbd6b75d09f81f5eba19f13f03d31d31dfd3263c27c33e27a63e27a63a63e27a63e23a63e07b6db6db6db72d6eb597c86278b4a5c0c733819c019c0ce067033819c0ce8e019c0ce3a019c0ce067033819c0ce0676067083106019e065bceb74d5e980ce0c7063bf9e063831c0ce0c7063b6db6db6db6dcb5bad76b2f90c4f16944012be706706714f06714f06760ce0ce0ce0ce98e0ce98e0ce29e0ce0ce0ce29e0ce29e0ce29e0ce0ce0cf04f04f04e0ce29f04f81f04f04f81e0cf04e0ce18e98e18e18e0ce98f04e98e18f04e0cf04f04f04edb6db6db6dcb5bad55f2189e2d28702fbcf0ce0ce0cf0ce0ce3a033833dbf606760ce0cf0ce0cf0ce0ce0ce0cf0ce0ce0cf0ce0cf0ce0ce0cf0ce0cf04f04f04f04f18f04ed2413c13d79e0678270670c77f2d04e18f04f18f04f18f04f04f18e0cf04f04f04edb6db6db6dcb5bad35f2189e2d2870324
def N55 := M3 W V2 8 0x671c70670670670670678d019c19c19c19c19c19c53c19c19c19c61c19c61e3418759051c31ebe354c606710f0670c71c71c7ae0338638638638e38638638338a38638c3b6db6db6db72d90b5d7c86278b4a1c0a573819c0ce067600ce067033968067033819d1c033819cb4033819c0ce0670067033819c0cf027813d29027813c09e04e0c7033831c18e0c7813b6db6db6db6dcb642dd5f2ed0c4f169440127c6738f19d63c678ce53e33c678cf19e339c7c1f31ec3cc7d0f52ba33d0f38e71dff31c738e71d639c7a8e71ec3b6db6db6dcb5baba4313c5a50c039d04e60f04f04f04f04e41f04f04f04f41f04f04f04f41f04f81f04f41ec413d07c13d07c13e07e07d4b6827a0f827a0f827a0f827c0f827a0fa0fb2ad04f41f04f41f04f81f81f52ba09e83e09e83cc1cc1dfef413983c13c13983c13c13d07c13d07c13d07c13d07b6db6db6db72d6eaf90c4f238b4a1c0ede339c78ceb1e33c6729f19e33c67a9f19e3394fc1f13e43f50f89f83ee2b467a1e71ce3bfd638e71ce3ac738f51ce3d0f6db6db6db96b757c86238b4a1807a21394709f09e13c2789f09e13e0f84f13e27c81684f09e13c4f60f09e13c4f84f09f07c2728e51dfe742728e51e13c2784f13ca3c276db6db6db96b750c471c8b49d8084219e93c93e19ee23433c33927c33d27c33d27d278867b7dd0ce49f70fa19e93e19ee1b433d27927dace84fa0f84faf7d529a19e83e52f507dc2ea476d291c93dfe3523d23d23c27d23d23d27d23d27d23d27d23d07b6db6db6db72d6eaf90c79278b4a5c0c733819d8033819c0ce8e019c0ce0670338033819edf3019c0ce8e019c0ce0674540ce067033b0a067033819d1c033819d1c813c09e04f027813c09c09f807813c09f00f0276db6db6db6db96b757cbb431e49e2d28802a6
def o36 := M3 W V2 8 0x109c63c2784f09e13c4f09f09e13c2789f09e13c2784f09e13d0f84f09f07e0fa9fd09e138c718f011a138c784f09c63c2784f09db6db6db6e5b135f2189e2d2760205ce29e0ce29e0ce0ce0ce49e0ce49e0ce0ce0ce0ce0ce29e29e019c19c19c19c19c53c43d8506710f04f10f04f20fa9ec0ce21e0ce18e29e29eb51831c31c31c31c19c51c53c31c43db6db6db6db9f4b5babe4313c5450e056f19ce3c6758f19e3394f29f19e33c678ce71f07c4fa1f13f07d4ee8cf43ce39c7096c71ce3ac758f51ea39c7a1edb6db6db72d6eaf90c4f1514300e7433927c33a27c33c33927dc9ea54433c33d27c33c33c33d27c33d27c33e27c33e27927e07c27d07c27e07d4e624fa0f24fb92d41f259893c93e003523d23e23e23d23d23d23d27d23d27927d07b6db6db6db72d6eaf90c84278b4a5c0b7738338a7833833833833833833833833833833833833833887833887827887827907d4de06710f0670c714f0670c714f14f7ffc18e18e18e18e0ce28e29e18e21edb6db6db6dcfa5add5f2109e2d287027ace0ce0ce0ce0ce0ce0cf50e0ce49e0cf50e0cf50e0cf50e0ce89e89ed5067067067067067067067a8706724f067827c0f827827827827c0f067827a0f06724724f827247827827067a87827a87067827827827a876db6db6db6e5add5f2b10c4f16943818cc33ca78e3dc868671c7b8fd0cf71da19e53e19f156d2e37433c338a7c33c33ca7ca7886786714fb5ad0cf29f21f92dc66b8bd09f659a43e13ebe754d686790f1c71c77fed0cf29e38f29e38e38f29e38f09e38f28e38f21edb6db6db6dcb642dd5f2189e2d2970333ce38e0ce0ce38e0ce38e0ce0ce0ce58e0ce58e0ce0ce0ce29e0ce0ce29e0ce29e0ce0ce29e0ce0ce0ce30e0ce29e30ec28638c3863943d4ce0672870670c71c71c77fdc0ce38e18e38e18e18e18e18e0ce28e18e30edb6db6db6dcb63edd5f2189e2d2870320
def s14 := M3 W V2 8 0x14f55453ee7b0a78a7927b2a49eda127927dceeb9bc29f727955029e29e49e49e29eba5cd6b98c29f6b7ace35926b18d5f7aa970a7ca6614f0b9c29f72d955b95c29e29f015a34f403e14f14f14f24f14f14f0a9c29e10b9b6db6db6db9f4b5babe4313c5a52e06619c53c19c19c53c19c53c19c19c19c19c19d1c06714f06706714f06714f06706714f06714f06706706710f04f10f10f59051cb404fafad549819c43c19c31c53c53e01b0638638638a78638a78638638338a38a7863887b6db6db6db72d6eb697c86278b4a1c0caf3819d1c033819ee73019c0ce067033819c0ce067600ce0670067033819c21e04f087813c41e067063831f0c063831e017031c18e8476db6db6db6db9f4b650dd5f2189e2d2880232ce0ce0ce0ce0ce0ce0ce0ce0ce0cf40f40f40e18e18f009831c31e11db6db6db6db96c95babe4313c5a4ee02af9c0ce067033819d1c033819d8033819d1c033819d1c033819c0ce0670067033819c0ce40f207813c81e067063831f0c063831e00f031c18e0c7423b6db6db6db6dcfa5add5f2cd0c4f16944012f41e20f207903c41e20f020f107a3820f107903c81f545841e20f107883c41f733841e40f207883c41e20f107883d85107883e00b083c41e20f6db6db6db6db9f4b5babe4313c982d288024b9e09e09e09e09e09e09e013c43c43c43c83c83ea87027827827a3413c13e007027b6db6db6db73e96c4d7c86278b49dc05fa09c83e09e09e09e09c83e09e09e09e09e09d41cb4827827827c0f827827c0fc0faa0d04f81f04ea0e5a413e07c13a2b82dcbe827c0f827c0f827c0f827c0f827c0f507507809d04e41f04f04ea0f04ea0f04ea0f81f04f81edb6db6db6dcb5babe4313c982d287033a
def B99 := M3 W V2 8 0x10cf74da19f21ee97433dd266219ee8b643dd0eb9bd0cf0cf0cf0cf0cf6d9a19d9586755721f03e31f21e31f21ebff463dd06c87ac5d0cf81f1f3a353407e8c78c78c78c70d2d18eba463ae909f09f18f90edb6db6db6dcb5babe59a189e2d2970301ce0670067033b0067033a38067033819c9c033819c0ce8e019c0ce3a019c0ce067033819c0ce83018f5fd818f589818e0c780ec0c7063831c18e0c76db6db6db6db96b75aebe59a189e2d2880260ce0ce0ce8e300ce0ce8e300ce0cf90f90ef4067067067067067067067c87067c0f067067827827827827827c87827827c870678270670c780dc18e18e18f04f90e18f04e0cf04f04f04edb6db6db6dcb5babb59a189e2d28702c4ce0cf747819c19c19c19c19c19c19c19e19c19c19c19c19c19e09e09e09e61e09e09e09e09ea1c19e09c19c31e033413863c63c13863c13c13833c13c13c13b6db6db6db72d943756686278b4a1c09bb3833833833833863943863863a7031db6db6db6db96c8dbab34313c5a4ee01e39d19c19d19c19c19c9c0674670674674677a033833963b00ce0ce0ce8ce0ce8ce0ce0ce0ce0ce0ce0ce8ce0ce8ce84f4630bc5067287427427427427afdc0ce84e0ce8ce18e58e58ead0670c72c74270c74270c72c70674270c72876db6db6db6e852d6eaf90c4f1694381a96706706706706706706706706706706706706724f0672c7067827827827827827c87827a878272c70678270670c72c70c70c70c78270c72c78272c70678278278276db6db6db6e5add5f2c90c4f169438140413863c13c63c13e07c13c63c13c63c13c13c13b8278278c78278c78c7da027c13c13c13c13c63c13c27c13c13c13c13c13c13cc3c13c13e43e43d7e68278270c70c780bd04e18f04f18f04f18f04f04e18f04f04f04edb6db6db6dcb5bacc5f2189e2d2870327
def G95 := M3 W V2 8 0x10ceaadd76badd0cf759a19eeaf433dd2662e77433c33aab0cf755a19e19e19e19e61e83e31ec6f4c3dd4e8c7b39d30f18f50f603a19e43e3ef46be818d18eba463dd468c78c78c78c784f84f8c79876db6db6db6e5b286eaf90c4f1694b8177670338b8067033819c0ce067033819d8033819c0ce067063861c30e0c70638a1c18e0c7816c0c7063831c18edb6db6db6db72d9448dbabe4313c5a51003c59c9c06706747019c7406717019c19d1c0672d019c19ee8f033833833b280ce8e0338338338338338c38c3ac818e5a0638c3863943d8060672870670c7817d1ada0570638e818e9a0638638638638338278638c3b6db6db6db72d91b757c86278b4a1c0c4f3819c0ce0670067600ce067033819c0ce067033831c30e0c70c3831e12031c18f029818e0c7063831db6db6db6db6e5b286eb5d7c86278b4a2007333819c0cec019d8033819c0ce067033819c0cf027813c09e04f027813831c18e0c7063c09db6db6db6db6e5b286eaf97686278b4a2006a33833833833833833c33833833c33833c33833833c338338338aa0cf0ce0cf0ce0cf0ce0cf0ce0cf0ce0cf04f04f04f04f04f81e0cf04f41f04f41f04f41e0ce09f027a09e11e09e09c19e09e13e11e13e09e13e09e09db6db6db6db96b757c864113c5a50e065304e60f04f04f04f04fa0e41f04f04f04f04f04f04f04f81f04f60ec413c13d83c13e83c13c13d07c13d07c13e83c13d83d83ed209ec1e09ec1e09f41f41c24f413d07c13e83983983c096827307827827307827827827b07827b07827b076db6db6db6e5add5f2189e491694381b361c61c61c61c61c61e61c61e21c61e21c61e21c61cc1c61cc1c61d41f41e21e21c61c61e3570c3cc38c38c3cc38c38c3c438c39838c38e830f30e30f30e30f30e30f30e30f30e30f11e30f30e30f30e30f30edb6db6db6dcb5babe4313c5a262870307
def Z92 := M3 W V2 8 0x8ce71e33ac78cf19ca7c678cf19e33c6738f83e27d0f89f83ec1714fa1e71ce384b638e71d63ac758f51ce3d0f6db6db6db96b757c86278aca18073aed75da64c76d18babd90f74baecf5d964c7ba1c89e89f71dae23263dbfec8744f55531db44c7c0fb3ed90f90f90f609b21eec3263b6889f81e98e98f03b931c41f263a63a63ae898eda263a27a63e43b6db6db6db72d6eaf97686278b4a5c0bd33819c019c0ce0672d00cec019c0ce067033819c0cf4a019c0ce067033819c0cf031065280c7b03c43018e067063831c9c033831c18e0c7063b6db6db6db6dd125add5f2ed0c4f169440125e70338033819c019c0ce0674700ce067033a38067033819eec7019c0ce3a019c0ce067033819c0ce83018f605832031c18e0c781cc0c7063831c18edb6db6db6db72d6eb5d7cbb4313c5a51004bd9c0ce067033b0067033819cb4033b60676c0ce067033819c0ce067813c09e04f027813c09c18e0c7063831c18f0276db6db6db6db96c9dbabe5da189e2d28801f9cf0ce0cf763819c19d1c0670670678670678678677a033833c33b00ce0ce0cf0ce0cf0ce0ce0cf0ce0ce0ce0cf04f04f18f04f30f04f18f04f04f04f92033c13833863c0de8278c70c78c78270c78c78278270678278278276db6db6db6e5b276eaf90c4f16943819ce70670670670670670670670671870c72870c70c781ac18e18edb6db6db6dcb646dd5f2189e2d277013f827187827987827c0f827987827987487827827827827987827c87c877a087c13c13c13c13cc3c13c87c13c13c13c13e07c13c13cc3c13c13e43e43882782790f187187819d04e30f04f30f04f30e30f04e30f04f04f04f30edb6db6db6dcb5bace5f2189e2d287033c
def S64 := M3 W V2 8 0xe56a600e21960d834825cdb6db74396c3dbabe4313c5a4f0017f04f77ba09e09f03e09e09d03e09e09e09e09e09f03d41d1c827c0f82745609f03e09f03e09f03f03e907413e07c13e07a8396904f81f04e8ae0b779a09f03e09f03e09f03f03c24f413e07c13e07a83a83c12682780f827827c0f507827507c0f827c0f507c0f827c0f6db6db6db6e5add5f2189e4d1694381e14310ca40c8656a643224823cdb6db72d6eb5d7c86279345a4f0019509c63c2784f09e13c4f09f09e13c2789f09e13c2784f09e13d0f84f09f07e0f9f1d09e138c718f045a138c784f09c63c2784f09db6db6db6e5b145f2189e2d27602058cf775a33ac77a4678ce93e33c678cf19e33e4f58f83e27ddc6c1f13f07d20e8cf83d63ac7821cb1e27ac758f93d63e4758f83db6db6db6e5add5f2189a2d2860200ce0ce019c19c19c19c19c19c19c31eee7063d2060c70c7820c18e18e18edb6db6db6dcb5bad75f2189a2d27701608c0e4fb681fcdb6db96c39babe431345a4ce011f09c63c2784f83e13c2789e13e13c2784f13e13c2789ea1e13c2784f83f07cf8e84f09c638c781ed09c63c2784f13c63c2718f09db6db6db6e5b145f2189a2d2760205
def p84 := M3 W V2 8 0x6714f06714f06706706714f06714f067067067a47067a4706706706706714f06706714f067067067a07067a47a0761413e81e81e81eab3033d038338a38a78a7c15e067a47147a47147147147247067147a47147a076db6db6db6e5b206eaf90c4f16943819061c30e1870c380c3861c30f0900e46978b830e187087861c21e1870c3861c30e1871d2c3b424aabc10f0c3861e0ab061c30e1870c3861db6db6db6db6e5b0f6eb5d7c86278b4a2008e6180e03886586e829cdb6db72d9343dbabe4313c5a4f0016304f30e30f6a1a09e43c61e09e61e09e61eeff413c13cc3c13e488e6d209e09c43e09e09e61e09e43e09e43e09e09e09e09c61d34827827987827827b0cd92555682782790f18718782fd04f30e30f30f04e30e30f04e30f04f04e30f30edb6db6db6dcb61edd5f2189e2d2870361c71c70c71c71c7ba0638638638e38638e38638638638e38639638638638638a38638e38a3ca38638a38639238638c38638e38c3ac818e30e18e50f54d851ca1c31c31c71c71c0638638e38638638638a38638c3b6db6db6db72d7a3757c86278b4a1c0c4a33b27a33de0e467bc0c58e7a308ce8ce8cec9e8cec9e49e8ce8ce8ce8ce8cec9e8cec9ec1f62ddf6bbbc58ec1e89ec1e89ec1f613893d83d19d93cb1d93d93eedf163963c1462c744f2c72c764f2c76472c760f6db6db6db6e872d6eaf90c4f1694b8189e78670670678670671d019c19d1c06760ce0cf0ce0cf0ce0ce0ce0cf0ce0ce0cf0ce0cf0ce0ce0cf0ce0cf04f04f04f04f18f04ed2413c13d8460678270670c7827d04e18f04f18e18f18f04e18f18e0cf04e18f04edb6db6db6dcb5badc5f2189e2d287031fce067033819c019c0ce00ce067033819c0ce067033819c0cf032ef75dd6bbfc0c7b07c067063831c3c063831e09b031c18e0c76db6db6db6dba1cb5bad75f2189e2d288021c
def Y93 := M3 W V2 8 0x8ce71e33ac78cf19ca7c678cf19e33c6738f83e27da46a1f13f07de768cf43ce39c7833c71ce39c758e71ea39c7a1edb6db6db72d6eaf90c4e1694300eec2728e13e13c2784f09e13e0f84f13e27d3be84f09e13c4f60f09e13c4f84f09f07c2728e51e0cb42728e51e13c2784f13ca3c276db6db6db96b750c4e1d8b49d80816339c77a46758f19e3394f8cf19e33c678ce71ed7b44fa1f13ec4b557e29f43ce39c7096c71ce39c758e71ea39c7a1edb6db6daab799a5add5f2189e2c28601f28ce71dc6758f19e3394f8cf19e33c678ce71ed7744fa1f13ec47557629f43ce39c7671ce3ac738f51ce3d0f38f2d6eaf90c4f068c300d4f1d745d05e06bb4d759ae9b5e56bc8c38f743853c53c71ee3f0a78a7de3e1c75d2e0b5b761c7b5cd67fac975e36bc4c38eda58eeb10d55b853e53b0e38e3c18e8d8d05d871c71c71ef0f0e3ae838e1a9871c53c71c21f36db6db6db72d6eb5d7c86278b4a5c0ca73819c0ce0670067033819c0ce067033a38067033819c0ce067033831ef275e2e063d87e063831e0b7031c18e0c7063831db6db6db6db6e5b266eb5d7c86278b4a20083218860380e2191241666db6db96b75aebe4313c902d27800b6cf0ce0cf763819c19c19e19c19e19c19c19d1c0670678670670670678670678670670670670678670678278278c7827a87827827827827a870678270670c7830d04f18e18f18f04e18f04e18f18e0cf04e18f04edb6db6db6dcb64cdd5f2189e2d2870314
def J35 := M3 W V2 5 0x17a7af2f5e16bb6d75fae9f5cfeb94d723ae275c1eb6fd6cdad835a36b26d63dac5355a6955d29fa3f746ce838c25d8423071e0d5c17582ab04c6088cdb6db6db72d6eaf90c4f16953012371cf43d0233aa7a33d2ada5e96467bb5c8ce8ce8cea9e8cea9ea9f7a3853d19d19d19d53d19d19d19d53d43ea5bd0d79f871ed7f227da1650f44fb13d567853d43d19d53c71d53d53ef370e38e3c1be1c71c754f1c744f1c75471c750f6db6db6db6e892d6eaf90c4f1694b81ae46738f19d63c678ce53e33c678cf19e339c7c1f31ec3cc7d0f561a33d0f38e71e0db1c738e71d639c7a8e71ec3b6db6db6dcb5babd4313c5a50c039d19ce3c6758f19e3394f8cf19e33c678ce71f07cc7b0f31f43d596b0f43ce39c7835c71ce39c758e71ea39c7b0edb6db6db72d6eaf90a4f1694300e7413983c13c13c13c13907c13c13c13c13c13c13d07c13e07c13d07b104f41f04f41f04f81f81f563a09e83e09e83e09e83e09f03e09e83e83ed07413d07c13d07c13e07e07d586827a0f827a0f307307834d04e60f04f04e60f04f04f41f04f41f04f41f04f41edb6db6db6dcb5babe4313c9c2d28703ab
def X : List (List (List (b7 × Nat))) := [[M90, o58, E77, x38, I74, F58, T28, N54, U12, q34, z37, R35, x77, g39, V26, m48],
 [i63, e25, h71, F36, M59, M70, j43, P11, T89, e18, P90, R37, N89, E23, v89, i50],
 [j56, E64, V44, H16, Q65, N15, o40, v81, O81, C39, w79, K67, l71, K30, t48, F12],
 [y70, j93, U24, H80, y43, R69, n98, N61, f72, Y61, k89, e65, z48, S33, k87, K54],
 [X94, X50, M73, C55, z89, E59, p52, w26, V82, C88, P64, B24, X12, O96, i80, u27],
 [b53, x21, x25, b94, q91, K71, O93, S78, d83, e79, n75, w82, d96, T74, l48, g57],
 [q19, P70, e69, Y90, q89, W46, X65, Q25, M93, b72, l62, W67, A50, Z33, y58, o29],
 [z54, W38, M95, w14, u18, q95, u87, B16, u78, V97, R72, R92, a20, a51, Q22, U53],
 [x75, O72, m86, B70, Q55, I71, w52, C23, p83, L53, Y89, s58, j34, H31, J77, L65],
 [v70, k42, e16, F48, a29, t87, B66, o86, k69, v47, r17, u29, S72, d23, Y53, C42],
 [z39, D49, l97, b11, K93, j88, q98, s98, X64, g66, k46, j61, H21, v21, X72, K10],
 [U62, F68, j57, N90, x23, g12, R32, g76, b47, u32, r38, Q14, O65, j96, k86, s62],
 [T87, J89, g60, G10, a43, p41, S77, Q68, n40, b39, i78, O82, N39, u26, U46, r85],
 [H18, w69, V15, D79, v75, y83, G94, y17, Z44, y38, b77, i59, V68, d88, k55, f70],
 [W88, l60, t56, q41, E74, g68, Q84, Q39, a71, F27, Y76, L71, M45, R56, R25, Z73],
 [y25, P65, P56, X33, D62, j76, w49, x17, z56, F18, h21, P92, T71, u85, X45, x65],
 [I75, r43, W18, x87, o19, B38, P31, R49, l46, I14, D42, E50, F79, Z30, A12, P88],
 [l41, L46, G77, D89, G54, C22, U27, p99, W26, Y19, p27, T22, M67, y76, m29, J11],
 [Z23, X62, h15, F22, o71, n28, d68, U78, n35, J84, C77, R46, O13, k13, t21, U74],
 [Y94, X18, D63, A55, Q87, Q40, X67, i54, V96, u83, B32, g88, M30, W61, H25, O25],
 [E20, n84, O90, l72, U76, M46, s43, l95, Y13, S63, r31, Z76, W51, F43, C54, Y22],
 [t65, D32, A11, s79, F90, K45, s36, B41, D25, s92, Z98, e22, V52, n73, D51, e42],
 [C80, V70, b73, q18, g33, A80, u66, E86, B97, Z31, R33, v44, x11, s93, d90, p60],
 [T99, N55, o36, s14, B99, G95, Z92, S64, p84, Y93, J35]]
def P1 : List (List (List b7)) := U1 X
def P : b7 × Nat → Bool := X2 T P1 F4
set_option maxHeartbeats 0 in
theorem w43 : M90.all P ∧ o58.all P ∧ E77.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem W1 : x38.all P ∧ I74.all P ∧ F58.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p3 : T28.all P ∧ N54.all P ∧ U12.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T0 : q34.all P ∧ z37.all P ∧ R35.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem G60 : x77.all P ∧ g39.all P ∧ V26.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o75 : m48.all P ∧ i63.all P ∧ e25.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem V98 : h71.all P ∧ F36.all P ∧ M59.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b66 : M70.all P ∧ j43.all P ∧ P11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem d86 : T89.all P ∧ e18.all P ∧ P90.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t14 : R37.all P ∧ N89.all P ∧ E23.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a64 : v89.all P ∧ i50.all P ∧ j56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q34 : E64.all P ∧ V44.all P ∧ H16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o55 : Q65.all P ∧ N15.all P ∧ o40.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Z64 : v81.all P ∧ O81.all P ∧ C39.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem V36 : w79.all P ∧ K67.all P ∧ l71.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t71 : K30.all P ∧ t48.all P ∧ F12.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g23 : y70.all P ∧ j93.all P ∧ U24.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m71 : H80.all P ∧ y43.all P ∧ R69.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem w44 : n98.all P ∧ N61.all P ∧ f72.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b92 : Y61.all P ∧ k89.all P ∧ e65.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g24 : z48.all P ∧ S33.all P ∧ k87.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem C70 : K54.all P ∧ X94.all P ∧ X50.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X83 : M73.all P ∧ C55.all P ∧ z89.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A34 : E59.all P ∧ p52.all P ∧ w26.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o32 : V82.all P ∧ C88.all P ∧ P64.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem i82 : B24.all P ∧ X12.all P ∧ O96.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g75 : i80.all P ∧ u27.all P ∧ b53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem e97 : x21.all P ∧ x25.all P ∧ b94.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x60 : q91.all P ∧ K71.all P ∧ O93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t34 : S78.all P ∧ d83.all P ∧ e79.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem q14 : n75.all P ∧ w82.all P ∧ d96.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem y47 : T74.all P ∧ l48.all P ∧ g57.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A18 : q19.all P ∧ P70.all P ∧ e69.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z79 : Y90.all P ∧ q89.all P ∧ W46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r69 : X65.all P ∧ Q25.all P ∧ M93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem w99 : b72.all P ∧ l62.all P ∧ W67.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b68 : A50.all P ∧ Z33.all P ∧ y58.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H96 : o29.all P ∧ z54.all P ∧ W38.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem w37 : M95.all P ∧ w14.all P ∧ u18.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem v94 : q95.all P ∧ u87.all P ∧ B16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k71 : u78.all P ∧ V97.all P ∧ R72.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o50 : R92.all P ∧ a20.all P ∧ a51.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n92 : Q22.all P ∧ U53.all P ∧ x75.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T60 : O72.all P ∧ m86.all P ∧ B70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o39 : Q55.all P ∧ I71.all P ∧ w52.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26 : C23.all P ∧ p83.all P ∧ L53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y92 : Y89.all P ∧ s58.all P ∧ j34.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M86 : H31.all P ∧ J77.all P ∧ L65.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y57 : v70.all P ∧ k42.all P ∧ e16.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem q36 : F48.all P ∧ a29.all P ∧ t87.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem F31 : B66.all P ∧ o86.all P ∧ k69.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r76 : v47.all P ∧ r17.all P ∧ u29.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem R62 : S72.all P ∧ d23.all P ∧ Y53.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t95 : C42.all P ∧ z39.all P ∧ D49.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b75 : l97.all P ∧ b11.all P ∧ K93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r12 : j88.all P ∧ q98.all P ∧ s98.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a33 : X64.all P ∧ g66.all P ∧ k46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E85 : j61.all P ∧ H21.all P ∧ v21.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A35 : X72.all P ∧ K10.all P ∧ U62.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f99 : F68.all P ∧ j57.all P ∧ N90.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem a47 : x23.all P ∧ g12.all P ∧ R32.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z93 : g76.all P ∧ b47.all P ∧ u32.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p33 : r38.all P ∧ Q14.all P ∧ O65.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m81 : j96.all P ∧ k86.all P ∧ s62.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem f59 : T87.all P ∧ J89.all P ∧ g60.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H68 : G10.all P ∧ a43.all P ∧ p41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M11 : S77.all P ∧ Q68.all P ∧ n40.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem i51 : b39.all P ∧ i78.all P ∧ O82.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M72 : N39.all P ∧ u26.all P ∧ U46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem G90 : r85.all P ∧ H18.all P ∧ w69.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g30 : V15.all P ∧ D79.all P ∧ v75.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m27 : y83.all P ∧ G94.all P ∧ y17.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t82 : Z44.all P ∧ y38.all P ∧ b77.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m26 : i59.all P ∧ V68.all P ∧ d88.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem U61 : k55.all P ∧ f70.all P ∧ W88.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem K64 : l60.all P ∧ t56.all P ∧ q41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J38 : E74.all P ∧ g68.all P ∧ Q84.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem T93 : Q39.all P ∧ a71.all P ∧ F27.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r35 : Y76.all P ∧ L71.all P ∧ M45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem v12 : R56.all P ∧ R25.all P ∧ Z73.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem l56 : y25.all P ∧ P65.all P ∧ P56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o67 : X33.all P ∧ D62.all P ∧ j76.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z24 : w49.all P ∧ x17.all P ∧ z56.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y67 : F18.all P ∧ h21.all P ∧ P92.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J10 : T71.all P ∧ u85.all P ∧ X45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t67 : x65.all P ∧ I75.all P ∧ r43.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem m83 : W18.all P ∧ x87.all P ∧ o19.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem k20 : B38.all P ∧ P31.all P ∧ R49.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g95 : l46.all P ∧ I14.all P ∧ D42.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem x44 : E50.all P ∧ F79.all P ∧ Z30.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem n41 : A12.all P ∧ P88.all P ∧ l41.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J86 : L46.all P ∧ G77.all P ∧ D89.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem R28 : G54.all P ∧ C22.all P ∧ U27.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem X16 : p99.all P ∧ W26.all P ∧ Y19.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem t74 : p27.all P ∧ T22.all P ∧ M67.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E66 : y76.all P ∧ m29.all P ∧ J11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem C98 : Z23.all P ∧ X62.all P ∧ h15.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem o80 : F22.all P ∧ o71.all P ∧ n28.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z81 : d68.all P ∧ U78.all P ∧ n35.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B43 : J84.all P ∧ C77.all P ∧ R46.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S76 : O13.all P ∧ k13.all P ∧ t21.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem H38 : U74.all P ∧ Y94.all P ∧ X18.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem N76 : D63.all P ∧ A55.all P ∧ Q87.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem q88 : Q40.all P ∧ X67.all P ∧ i54.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem g63 : V96.all P ∧ u83.all P ∧ B32.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r39 : g88.all P ∧ M30.all P ∧ W61.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E91 : H25.all P ∧ O25.all P ∧ E20.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem S14 : n84.all P ∧ O90.all P ∧ l72.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem W55 : U76.all P ∧ M46.all P ∧ s43.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17 : l95.all P ∧ Y13.all P ∧ S63.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Q93 : r31.all P ∧ Z76.all P ∧ W51.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem z41 : F43.all P ∧ C54.all P ∧ Y22.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A56 : t65.all P ∧ D32.all P ∧ A11.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem O45 : s79.all P ∧ F90.all P ∧ K45.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem J87 : s36.all P ∧ B41.all P ∧ D25.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem I62 : s92.all P ∧ Z98.all P ∧ e22.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem B13 : V52.all P ∧ n73.all P ∧ D51.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem p39 : e42.all P ∧ C80.all P ∧ V70.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem A64 : b73.all P ∧ q18.all P ∧ g33.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem b32 : A80.all P ∧ u66.all P ∧ E86.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem L94 : B97.all P ∧ Z31.all P ∧ R33.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem Y59 : v44.all P ∧ x11.all P ∧ s93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem r13 : d90.all P ∧ p60.all P ∧ T99.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E36 : N55.all P ∧ o36.all P ∧ s14.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem q56 : B99.all P ∧ G95.all P ∧ Z92.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem M24 : S64.all P ∧ p84.all P ∧ Y93.all P := by decide +kernel
set_option maxHeartbeats 0 in
theorem E29 : J35.all P := by decide +kernel
theorem B4 : X.all (fun p3 => p3.all (fun W1 => W1.all P)) = true := by
 simp only [X, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, w43, W1, p3, T0, G60, o75, V98, b66, d86, t14, a64, Q34, o55, Z64, V36, t71, g23, m71, w44, b92, g24, C70, X83, A34, o32, i82, g75, e97, x60, t34, q14, y47, A18, z79, r69, w99, b68, H96, w37, v94, k71, o50, n92, T60, o39, s26, Y92, M86, Y57, q36, F31, r76, R62, t95, b75, r12, a33, E85, A35, f99, a47, z93, p33, m81, f59, H68, M11, i51, M72, G90, g30, m27, t82, m26, U61, K64, J38, T93, r35, v12, l56, o67, z24, Y67, J10, t67, m83, k20, g95, x44, n41, J86, R28, X16, t74, E66, C98, o80, z81, B43, S76, H38, N76, q88, g63, r39, E91, S14, W55, s17, Q93, z41, A56, O45, J87, I62, B13, p39, A64, b32, L94, Y59, r13, E36, q56, M24, E29]
def K8 : Nat := 0xbd4cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E0 : y9 (mkD T) ((j4 X).map Prod.fst) ((G8 B).filter (fun k => Nat.ble k.2.2 G3)) K8 = true := by decide +kernel
theorem E97 (C : PEqualNP.CircuitLowerBounds.Circuit) (w4 : PEqualNP.MetaComplexity.FanInTwo C)
  (hs : C.size ≤ 12) (y7 : PEqualNP.NotBracket.notCount C ≤ 2)
  (K2 : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (8499794249291726847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) : False :=
 M12 T B G3 (by decide +kernel) (by decide +kernel) (by decide +kernel) X P1 rfl F4 B4 K8 E0
  C w4 hs y7 K2
end U
end PEqualNP.Outside.L_meta_135913_aux
theorem PEqualNP.Outside.L_meta_135913 :
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 12 ∧ PEqualNP.NotBracket.notCount C ≤ 2 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (8499794249291726847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  rintro ⟨C, w4, _, l0, hnot, K2⟩
  exact PEqualNP.Outside.L_meta_135913_aux.U.E97 C w4 (Nat.le_of_eq l0) hnot K2
