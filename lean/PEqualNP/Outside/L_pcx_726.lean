import Mathlib.Tactic
import PEqualNP.Defs

-- L-pcx-726: no RUP clause-learning run of length at most 7 refutes PHP(5,4).
-- Assembled deterministically from a modular development; see the PR description.
-- Inherited from the v1.0.0 release (credits there): robustness theory of
-- L_meta_9208 (maximedelboo, PR 14596), coverage semantics, symmetry and orbit
-- arguments, and the reduction AuditGlue; contributors of the release include
-- Mizuho T., GPT/Codex and Claude, building on PequalNP definitions.
-- New in this compression study (AI-derived, by Claude): Lemma R-cores, the
-- mask-based witness checkers and enumeration, and the compact verifier for the
-- released coverage DAG with its encoded certificate.

namespace PEqualNP.Outside.L_pcx_726
-- part: SourceRobustness
namespace L_meta_9208
open PEqualNP.ProofComplexity PEqualNP.Search
section generic
variable {W : Type}
def Closed (G : Set (Clause W)) (U : Set (Literal W)) : Prop :=
  ∀ D ∈ G, ∀ l ∈ D, (∀ l' ∈ D, l' ≠ l → negLit l' ∈ U) → l ∈ U
def Calm (G : Set (Clause W)) (U : Set (Literal W)) : Prop :=
  ∀ D ∈ G, ∃ l ∈ D, negLit l ∉ U
def Cons (U : Set (Literal W)) : Prop := ∀ l ∈ U, negLit l ∉ U
theorem negLit_negLit (l : Literal W) : negLit (negLit l) = l := by
  simp [negLit]
theorem shield {G : Set (Clause W)} {U A : Set (Literal W)} (hC : Closed G U) (hA : A ⊆ U)
    {l : Literal W} (h : UPForces G A l) : l ∈ U := by
  induction h with
  | hyp h => exact hA h
  | unit hD hl _ ih => exact hC _ hD _ hl (fun l' hl' hne => ih l' hl' hne)
theorem not_rup {G : Set (Clause W)} {U : Set (Literal W)} {C : Clause W} (hC : Closed G U)
    (hK : Calm G U) (hA : negLit '' (↑C : Set (Literal W)) ⊆ U) : ¬ IsRUP G C := by
  rintro ⟨D, hD, hall⟩
  obtain ⟨l, hl, hn⟩ := hK D hD
  exact hn (shield hC hA (hall l hl))
theorem up_mono {G G' : Set (Clause W)} {A A' : Set (Literal W)} (hG : G ⊆ G') (hA : A ⊆ A')
    {l : Literal W} (h : UPForces G A l) : UPForces G' A' l := by
  induction h with
  | hyp h => exact UPForces.hyp (hA h)
  | unit hD hl _ ih => exact UPForces.unit (hG hD) hl (fun l' hl' hne => ih l' hl' hne)
def RunOver (G0 : Set (Clause W)) : List (Clause W) → Prop
  | [] => True
  | C :: Cs => RunOver G0 Cs ∧ IsRUP (G0 ∪ {D | D ∈ Cs}) C
def RobS (G0 : Set (Clause W)) : ℕ → Set (Literal W) → Prop
  | 0, S => ∃ U, S ⊆ U ∧ Closed G0 U ∧ Calm G0 U ∧ Cons U
  | k+1, S => RobS G0 k S ∧ ∀ m : Literal W, RobS G0 k (S ∪ {negLit m}) ∨ RobS G0 k (S ∪ {m})
theorem robS_sound (G0 : Set (Clause W)) : ∀ (k : ℕ) (S : Set (Literal W)), RobS G0 k S →
    ∀ Cs : List (Clause W), Cs.length = k → RunOver G0 Cs →
    ∃ U, S ⊆ U ∧ Closed (G0 ∪ {D | D ∈ Cs}) U ∧ Calm (G0 ∪ {D | D ∈ Cs}) U ∧ Cons U := by
  intro k
  induction k with
  | zero =>
    intro S hS Cs hlen _
    obtain ⟨U, h1, h2, h3, h4⟩ := hS
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    refine ⟨U, h1, ?_, ?_, h4⟩
    · intro D hD; rcases hD with hD | hD
      · exact h2 D hD
      · exact absurd hD (List.not_mem_nil)
    · intro D hD; rcases hD with hD | hD
      · exact h3 D hD
      · exact absurd hD (List.not_mem_nil)
  | succ k ih =>
    intro S hS Cs hlen hrun
    obtain ⟨hS0, hSm⟩ := hS
    match Cs, hlen, hrun with
    | C :: Cs', hlen, ⟨hrun', hC⟩ =>
      have hlen' : Cs'.length = k := by simpa using hlen
      set Γ := G0 ∪ {D | D ∈ Cs'} with hΓ
      obtain ⟨U0, hU0S, hU0c, hU0k, hU0n⟩ := ih S hS0 Cs' hlen' hrun'
      let T : Set (Literal W) := {l | UPForces Γ S l}
      have hTU0 : T ⊆ U0 := fun l hl => shield hU0c hU0S hl
      have hST : S ⊆ T := fun l hl => UPForces.hyp hl
      have hTc : Closed Γ T := fun D hD l hl hrest => UPForces.unit hD hl hrest
      have hmem : ∀ D, D ∈ G0 ∪ {D | D ∈ C :: Cs'} ↔ D = C ∨ D ∈ Γ := by
        intro D
        simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, hΓ]
        tauto
      by_cases hfire : ∃ m ∈ C, m ∉ T ∧ ∀ l' ∈ C, l' ≠ m → negLit l' ∈ T
      · obtain ⟨m, hmC, hmT, hrest⟩ := hfire
        rcases hSm m with ha | hb
        · exfalso
          obtain ⟨U1, hU1S, hU1c, hU1k, _⟩ := ih _ ha Cs' hlen' hrun'
          have hTU1 : T ⊆ U1 := fun l hl =>
            shield hU1c (fun x hx => hU1S (Or.inl hx)) hl
          apply not_rup hU1c hU1k _ hC
          rintro _ ⟨x, hx, rfl⟩
          by_cases hxm : x = m
          · subst hxm; exact hU1S (Or.inr rfl)
          · exact hTU1 (hrest x hx hxm)
        · obtain ⟨U2, hU2S, hU2c, hU2k, hU2n⟩ := ih _ hb Cs' hlen' hrun'
          have hmU2 : m ∈ U2 := hU2S (Or.inr rfl)
          refine ⟨U2, fun x hx => hU2S (Or.inl hx), ?_, ?_, hU2n⟩
          · intro D hD l hl hr
            rcases (hmem D).1 hD with rfl | hD'
            · by_cases hlm : l = m
              · rw [hlm]; exact hmU2
              · exact absurd (hr m hmC (Ne.symm hlm)) (hU2n m hmU2)
            · exact hU2c D hD' l hl hr
          · intro D hD
            rcases (hmem D).1 hD with rfl | hD'
            · exact ⟨m, hmC, hU2n m hmU2⟩
            · exact hU2k D hD'
      · refine ⟨T, hST, ?_, ?_, fun l hl hn => hU0n l (hTU0 hl) (hTU0 hn)⟩
        · intro D hD l hl hr
          rcases (hmem D).1 hD with rfl | hD'
          · by_contra hlT
            exact hfire ⟨l, hl, hlT, hr⟩
          · exact hTc D hD' l hl hr
        · intro D hD
          rcases (hmem D).1 hD with rfl | hD'
          · by_contra hno
            simp only [not_exists, not_and, not_not] at hno
            apply not_rup hU0c hU0k _ hC
            rintro _ ⟨x, hx, rfl⟩
            exact hTU0 (hno x hx)
          · obtain ⟨l, hl, hn⟩ := hU0k D hD'
            exact ⟨l, hl, fun h => hn (hTU0 h)⟩
end generic
variable {W : Type}
theorem rob_formula_dom {strong weak : Set (Clause W)}
    (dom : ∀ D ∈ weak, ∃ E ∈ strong, E ⊆ D) :
    ∀ k S, RobS strong k S → RobS weak k S := by
  intro k
  induction k with
  | zero =>
    rintro S ⟨U, includes, closed, calm, consistent⟩
    refine ⟨U, includes, ?_, ?_, consistent⟩
    · intro D hd l hl others
      obtain ⟨E, he, subset⟩ := dom D hd
      by_cases present : l ∈ E
      · exact closed E he l present (fun k hk ne => others k (subset hk) ne)
      · obtain ⟨k, hk, not_false⟩ := calm E he
        exact False.elim (not_false (others k (subset hk) (fun eq => present (eq ▸ hk))))
    · intro D hd
      obtain ⟨E, he, subset⟩ := dom D hd
      obtain ⟨l, hl, alive⟩ := calm E he
      exact ⟨l, subset hl, alive⟩
  | succ k ih =>
    rintro S ⟨previous, branches⟩
    refine ⟨ih S previous, fun l => ?_⟩
    exact (branches l).imp (ih _) (ih _)
theorem neg_ne (l : Literal W) : negLit l ≠ l := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [negLit]
theorem taut_closed_calm {G : Set (Clause W)} {U : Set (Literal W)}
    {C : Clause W} (taut : ∃ l ∈ C, negLit l ∈ C)
    (closed : Closed G U) (calm : Calm G U) (consistent : Cons U) :
    Closed (insert C G) U ∧ Calm (insert C G) U := by
  obtain ⟨l, hl, hneg⟩ := taut
  constructor
  · intro D hd m hm others
    rcases hd with rfl | old
    · by_cases eq : m = l
      · subst m
        simpa [negLit_negLit] using others (negLit l) hneg (neg_ne l)
      · have neg_in := others l hl (Ne.symm eq)
        by_cases eqn : m = negLit l
        · exact eqn ▸ neg_in
        · have pos_in : l ∈ U := by
            simpa [negLit_negLit] using others (negLit l) hneg (Ne.symm eqn)
          exact False.elim (consistent l pos_in neg_in)
    · exact closed D old m hm others
  · intro D hd
    rcases hd with rfl | old
    · by_cases hn : negLit l ∈ U
      · exact ⟨negLit l, hneg, consistent (negLit l) hn⟩
      · exact ⟨l, hl, hn⟩
    · exact calm D old
theorem rob_add_taut {G : Set (Clause W)} {C : Clause W}
    (taut : ∃ l ∈ C, negLit l ∈ C) :
    ∀ k S, RobS G k S → RobS (insert C G) k S := by
  intro k
  induction k with
  | zero =>
    rintro S ⟨U, includes, closed, calm, consistent⟩
    have extended := taut_closed_calm taut closed calm consistent
    exact ⟨U, includes, extended.1, extended.2, consistent⟩
  | succ k ih =>
    rintro S ⟨previous, branches⟩
    exact ⟨ih S previous, fun l => (branches l).imp (ih _) (ih _)⟩
theorem rob_depth_mono {G : Set (Clause W)} {S : Set (Literal W)} :
    ∀ k j, j ≤ k → RobS G k S → RobS G j S := by
  intro k
  induction k with
  | zero =>
    intro j bound h
    have equal : j = 0 := by omega
    simpa [equal] using h
  | succ k ih =>
    intro j bound h
    by_cases equal : j = k+1
    · simpa [equal] using h
    · exact ih j (by omega) h.1
theorem runOver_of_run {F : Set (Clause W)} {cs : List (Clause W)}
    (run : IsRUPRun F cs) : RunOver F cs := by
  induction run with
  | nil => trivial
  | learn _ legal ih => exact ⟨ih, legal⟩
theorem no_short_completion {F : Set (Clause W)} {k : ℕ}
    (robust : RobS F k ∅) {cs : List (Clause W)} (run : IsRUPRun F cs)
    (length : cs.length ≤ k) : ¬ IsRUP (F ∪ {D | D ∈ cs}) (∅ : Clause W) := by
  have lower := rob_depth_mono k cs.length length robust
  obtain ⟨U, _, closed, calm, _⟩ := robS_sound F cs.length ∅ lower cs rfl (runOver_of_run run)
  exact not_rup closed calm (by simp)
theorem up_substitute {G : Set (Clause W)} {A B : Set (Literal W)}
    (derivable : ∀ l ∈ A, UPForces G B l) {l : Literal W}
    (proof : UPForces G A l) : UPForces G B l := by
  induction proof with
  | hyp member => exact derivable _ member
  | unit member literal _ ih => exact UPForces.unit member literal ih
theorem rup_delete_redundant [DecidableEq W] {G : Set (Clause W)} {C : Clause W} {l : Literal W}
    (redundant : UPForces G (negLit '' (↑(C.erase l) : Set (Literal W))) (negLit l))
    (legal : IsRUP G C) : IsRUP G (C.erase l) := by
  classical
  obtain ⟨D, member, conflict⟩ := legal
  refine ⟨D, member, fun m hm => up_substitute ?_ (conflict m hm)⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases same : x = l
  · simpa [same] using redundant
  · exact UPForces.hyp ⟨x, Finset.mem_erase.mpr ⟨same, hx⟩, rfl⟩
namespace Renaming
variable {Z : Type}
def literal (e : W ≃ Z) : Literal W ≃ Literal Z :=
  Equiv.prodCongr e (Equiv.refl Bool)
def clause (e : W ≃ Z) (C : Clause W) : Clause Z := C.map (literal e).toEmbedding
def formula (e : W ≃ Z) (G : Set (Clause W)) : Set (Clause Z) := clause e '' G
def assumptions (e : W ≃ Z) (A : Set (Literal W)) : Set (Literal Z) := literal e '' A
@[simp] theorem literal_neg (e : W ≃ Z) (l : Literal W) :
    literal e (negLit l) = negLit (literal e l) := by rfl
@[simp] theorem mem_assumptions (e : W ≃ Z) (A : Set (Literal W)) (l : Literal W) :
    literal e l ∈ assumptions e A ↔ l ∈ A := by
  simp [assumptions]
@[simp] theorem mem_clause (e : W ≃ Z) (C : Clause W) (l : Literal W) :
    literal e l ∈ clause e C ↔ l ∈ C := by
  simp [clause]
theorem closed (e : W ≃ Z) {G : Set (Clause W)} {U : Set (Literal W)}
    (old : Closed G U) : Closed (formula e G) (assumptions e U) := by
  rintro _ ⟨D, hd, rfl⟩ l hl others
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hl
  apply (mem_assumptions e U m).2
  apply old D hd m hm
  intro k hk ne
  apply (mem_assumptions e U (negLit k)).1
  rw [literal_neg]
  exact others (literal e k) ((mem_clause e D k).2 hk)
    (fun eq => ne ((literal e).injective eq))
theorem calm (e : W ≃ Z) {G : Set (Clause W)} {U : Set (Literal W)}
    (old : Calm G U) : Calm (formula e G) (assumptions e U) := by
  rintro _ ⟨D, hd, rfl⟩
  obtain ⟨l, hl, safe⟩ := old D hd
  refine ⟨literal e l, (mem_clause e D l).2 hl, ?_⟩
  simpa only [← literal_neg, mem_assumptions] using safe
theorem consistent (e : W ≃ Z) {U : Set (Literal W)} (old : Cons U) :
    Cons (assumptions e U) := by
  rintro _ ⟨l, hl, rfl⟩ negative
  apply old l hl
  apply (mem_assumptions e U (negLit l)).1
  simpa only [literal_neg] using negative
@[simp] theorem assumptions_union_singleton (e : W ≃ Z) (A : Set (Literal W))
    (l : Literal W) : assumptions e (A ∪ {l}) = assumptions e A ∪ {literal e l} := by
  simp [assumptions, Set.image_union]
theorem rob (e : W ≃ Z) (G : Set (Clause W)) :
    ∀ k A, RobS G k A → RobS (formula e G) k (assumptions e A) := by
  intro k
  induction k with
  | zero =>
    rintro A ⟨U, includes, hc, hk, hn⟩
    exact ⟨assumptions e U, Set.image_mono includes, closed e hc, calm e hk, consistent e hn⟩
  | succ k ih =>
    intro A robust
    refine ⟨ih A robust.1, ?_⟩
    intro l
    obtain ⟨m, rfl⟩ := (literal e).surjective l
    rcases robust.2 m with negative | positive
    · exact Or.inl (by simpa only [assumptions_union_singleton, literal_neg] using ih _ negative)
    · exact Or.inr (by simpa only [assumptions_union_singleton] using ih _ positive)
theorem grid_row {m n : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    (i : Fin m) :
    clause (Equiv.prodCongr ep eh) (Finset.univ.image (fun j : Fin n => ((i,j),true))) =
      Finset.univ.image (fun j : Fin n => ((ep i,j),true)) := by
  ext l
  constructor
  · intro member
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp member
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨eh j, Finset.mem_univ _, rfl⟩
  · intro member
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_map.mpr ⟨((i,eh.symm j),true), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨eh.symm j, Finset.mem_univ _, rfl⟩
    · simp [literal]
theorem grid_collision {m n : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    (i r : Fin m) (j : Fin n) :
    clause (Equiv.prodCongr ep eh) {((i,j),false),((r,j),false)} =
      {((ep i,eh j),false),((ep r,eh j),false)} := by
  simp [clause, literal]
theorem formula_php {m n : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n)) :
    formula (Equiv.prodCongr ep eh) (PHP m n) = PHP m n := by
  ext C
  constructor
  · rintro ⟨D, member, rfl⟩
    rcases member with ⟨i,rfl⟩ | ⟨i,r,j,ne,rfl⟩
    · exact Or.inl ⟨ep i, grid_row ep eh i⟩
    · exact Or.inr ⟨ep i,ep r,eh j,fun eq => ne (ep.injective eq),grid_collision ep eh i r j⟩
  · intro member
    rcases member with ⟨i,rfl⟩ | ⟨i,r,j,ne,rfl⟩
    · refine ⟨Finset.univ.image (fun h : Fin n => ((ep.symm i,h),true)),
        Or.inl ⟨ep.symm i,rfl⟩, ?_⟩
      simpa using grid_row ep eh (ep.symm i)
    · refine ⟨{((ep.symm i,eh.symm j),false),((ep.symm r,eh.symm j),false)},
        Or.inr ⟨ep.symm i,ep.symm r,eh.symm j,fun eq => ne (ep.symm.injective eq),rfl⟩, ?_⟩
      simpa using grid_collision ep eh (ep.symm i) (ep.symm r) (eh.symm j)
theorem rob_php_insert {m n k : ℕ} (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n))
    {C : Clause (Fin m × Fin n)} {A : Set (Literal (Fin m × Fin n))}
    (proof : RobS (insert C (PHP m n)) k A) :
    RobS (insert (clause (Equiv.prodCongr ep eh) C) (PHP m n)) k
      (assumptions (Equiv.prodCongr ep eh) A) := by
  have image_insert : formula (Equiv.prodCongr ep eh) (insert C (PHP m n)) =
      insert (clause (Equiv.prodCongr ep eh) C) (PHP m n) := by
    rw [formula, Set.image_insert_eq]
    rw [← formula, formula_php]
  simpa only [image_insert] using rob (Equiv.prodCongr ep eh) (insert C (PHP m n)) k A proof
end Renaming
end L_meta_9208

-- part: AuditReduction
namespace AuditGlue
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_pcx_726.L_meta_9208
variable {W : Type}
theorem db_concat (F : Set (Clause W)) (C : Clause W) (ρ : List (Clause W)) :
    F ∪ {D | D ∈ ρ ++ [C]} = (F ∪ {C}) ∪ {D | D ∈ ρ} := by
  ext D
  simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_append, List.mem_singleton,
    Set.mem_singleton_iff]
  tauto
theorem run_concat {F : Set (Clause W)} {C : Clause W} :
    ∀ {ρ : List (Clause W)}, IsRUPRun F (ρ ++ [C]) → IsRUP F C ∧ IsRUPRun (F ∪ {C}) ρ
  | [], h => by
      simp only [List.nil_append] at h
      cases h with
      | learn _ hC => exact ⟨by simpa using hC, IsRUPRun.nil⟩
  | D :: ρ, h => by
      rw [List.cons_append] at h
      cases h with
      | learn h' hD =>
        obtain ⟨hC, hρ⟩ := run_concat h'
        refine ⟨hC, IsRUPRun.learn hρ ?_⟩
        rwa [db_concat] at hD
theorem extract_empty {G : Set (Clause W)} {ρ : List (Clause W)} (run : IsRUPRun G ρ)
    (mem : (∅ : Clause W) ∈ ρ) :
    ∃ β, IsRUPRun G β ∧ IsRUP (G ∪ {D | D ∈ β}) ∅ ∧ β.length < ρ.length := by
  induction run with
  | nil => simp at mem
  | @learn ρ C hρ hC ih =>
    by_cases hin : (∅ : Clause W) ∈ ρ
    · obtain ⟨β, h1, h2, h3⟩ := ih hin
      exact ⟨β, h1, h2, by simp only [List.length_cons]; omega⟩
    · have hCe : C = ∅ := by
        rcases List.mem_cons.mp mem with h | h
        · exact h.symm
        · exact absurd h hin
      subst hCe
      exact ⟨ρ, hρ, hC, by simp⟩
theorem section_B (F : Set (Clause W))
    (base : RobS F 5 ∅)
    (first : ∀ C : Clause W, IsRUP F C → RobS (F ∪ {C}) 5 ∅) :
    ¬ ∃ ρ : List (Clause W), IsRUPRun F ρ ∧ (∅ : Clause W) ∈ ρ ∧ ρ.length ≤ 7 := by
  rintro ⟨ρ, run, mem, len⟩
  obtain ⟨β, hβ, hconf, hlen⟩ := extract_empty run mem
  rcases List.eq_nil_or_concat β with rfl | ⟨L, C, rfl⟩
  · exact no_short_completion base IsRUPRun.nil (by simp) hconf
  · rw [List.concat_eq_append] at hβ hconf hlen
    obtain ⟨hC, hL⟩ := run_concat hβ
    refine no_short_completion (first C hC) hL ?_ ?_
    · simp only [List.length_append, List.length_singleton] at hlen; omega
    · rwa [db_concat] at hconf
theorem section_E (F : Set (Clause W)) (Cat : Set (Clause W))
    (base : RobS F 5 ∅)
    (cover : ∀ C : Clause W, IsRUP F C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C)
    (certs : ∀ M ∈ Cat, RobS (F ∪ {M}) 5 ∅) :
    ∀ C : Clause W, IsRUP F C → RobS (F ∪ {C}) 5 ∅ := by
  intro C hC
  by_cases taut : ∃ l ∈ C, negLit l ∈ C
  · rw [Set.union_singleton]
    exact rob_add_taut taut 5 ∅ base
  · obtain ⟨M, hM, sub⟩ := cover C hC taut
    refine rob_formula_dom (strong := F ∪ {M}) ?_ 5 ∅ (certs M hM)
    intro D hD
    rcases hD with hD | hD
    · exact ⟨D, Or.inl hD, fun _ h => h⟩
    · rw [Set.mem_singleton_iff] at hD
      subst hD
      exact ⟨M, Or.inr rfl, sub⟩
theorem php54_ge8_conditional (Cat : Set (Clause (Fin 5 × Fin 4)))
    (base : RobS (PHP 5 4) 5 ∅)
    (cover : ∀ C, IsRUP (PHP 5 4) C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C)
    (certs : ∀ M ∈ Cat, RobS (PHP 5 4 ∪ {M}) 5 ∅) :
    ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)), IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7 :=
  section_B _ base (section_E _ Cat base cover certs)
end AuditGlue

-- part: CatalogCoverage
namespace RUPResearch.CatalogCoverage
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_pcx_726.L_meta_9208
variable {V : Type} [DecidableEq V]
def Minimal (G : Set (Clause V)) (C : Clause V) : Prop :=
  IsRUP G C ∧ ∀ l ∈ C, ¬ IsRUP G (C.erase l)
theorem minimal_subclause {G : Set (Clause V)} {C : Clause V} (legal : IsRUP G C) :
    ∃ M, M ⊆ C ∧ Minimal G M := by
  classical
  let P : ℕ → Prop := fun n => ∃ M, M ⊆ C ∧ IsRUP G M ∧ M.card = n
  have exists_n : ∃ n, P n := ⟨C.card,C,Finset.Subset.refl C,legal,rfl⟩
  obtain ⟨M, subset, proof, card⟩ := Nat.find_spec exists_n
  refine ⟨M, subset, proof, ?_⟩
  intro l member smaller
  have least := Nat.find_min' exists_n
    (show P (M.erase l).card from ⟨M.erase l,(Finset.erase_subset l M).trans subset,smaller,rfl⟩)
  have less := Finset.card_erase_lt_of_mem member
  omega
theorem prefix_independent {G : Set (Clause V)} {C A : Clause V}
    (minimal : Minimal G C) (subset : A ⊆ C) {l : Literal V} (member : l ∈ A) :
    ¬ UPForces G (negLit '' (↑(A.erase l) : Set (Literal V))) (negLit l) := by
  intro forced
  have small : A.erase l ⊆ C.erase l := Finset.erase_subset_erase l subset
  have lifted : UPForces G (negLit '' (↑(C.erase l) : Set (Literal V))) (negLit l) :=
    up_mono (Set.Subset.refl G) (Set.image_mono small) forced
  exact minimal.2 l (subset member) (rup_delete_redundant lifted minimal.1)
def Region (A : Clause V) (remaining : List V) (C : Clause V) : Prop :=
  A ⊆ C ∧ ∀ l ∈ C, l ∈ A ∨ l.1 ∈ remaining
theorem region_select {A C : Clause V} {remaining : List V} {v : V} {b : Bool}
    (region : Region A (v::remaining) C)
    (normalized : ¬ ∃ l ∈ C, negLit l ∈ C) (chosen : (v,b) ∈ C) :
    Region (insert (v,b) A) remaining C := by
  refine ⟨Finset.insert_subset chosen region.1, ?_⟩
  rintro ⟨w,s⟩ member
  rcases region.2 (w,s) member with old | allowed
  · exact Or.inl (Finset.mem_insert_of_mem old)
  · rcases List.mem_cons.mp allowed with equal | rest
    · change w = v at equal
      subst w
      by_cases same : s = b
      · subst s
        exact Or.inl (Finset.mem_insert_self _ _)
      · have opposite : s = !b := by cases s <;> cases b <;> simp_all
        exact False.elim (normalized ⟨(v,b),chosen,by simpa [negLit,opposite] using member⟩)
    · exact Or.inr rest
theorem region_skip {A C : Clause V} {remaining : List V} {v : V}
    (region : Region A (v::remaining) C) (negative : (v,false) ∉ C)
    (positive : (v,true) ∉ C) : Region A remaining C := by
  refine ⟨region.1, ?_⟩
  rintro ⟨w,s⟩ member
  rcases region.2 (w,s) member with old | allowed
  · exact Or.inl old
  · rcases List.mem_cons.mp allowed with equal | rest
    · change w = v at equal
      subst w
      cases s
      · exact False.elim (negative member)
      · exact False.elim (positive member)
    · exact Or.inr rest
end RUPResearch.CatalogCoverage

-- part: StateModel
namespace RUPResearch
open PEqualNP.ProofComplexity PEqualNP.Search
variable {V : Type}
theorem up_mono {Γ Δ : Set (Clause V)} {A B : Set (Literal V)}
    (clauses : Γ ⊆ Δ) (assumptions : A ⊆ B) {l : Literal V}
    (h : UPForces Γ A l) : UPForces Δ B l := by
  induction h with
  | hyp member => exact UPForces.hyp (assumptions member)
  | unit member literal _ ih => exact UPForces.unit (clauses member) literal ih
namespace Restriction
variable [DecidableEq V]
def Live (fixed : Set (Literal V)) (l : Literal V) : Prop :=
  l ∉ fixed ∧ negLit l ∉ fixed
def lift (fixed U : Set (Literal V)) : Set (Literal V) :=
  {l | l ∈ fixed ∨ (Live fixed l ∧ l ∈ U)}
end Restriction
namespace VariableMap
variable {W : Type}
def literal (f : V → W) (l : Literal V) : Literal W := (f l.1, l.2)
noncomputable def clause (f : V → W) (C : Clause V) : Clause W := by
  classical
  exact C.image (literal f)
noncomputable def state (f : V → W) (S : Set (Clause V)) : Set (Clause W) := clause f '' S
@[simp] theorem literal_neg (f : V → W) (l : Literal V) :
    literal f (negLit l) = negLit (literal f l) := rfl
@[simp] theorem mem_clause (f : V → W) (C : Clause V) (l : Literal W) :
    l ∈ clause f C ↔ ∃ k ∈ C, literal f k = l := by
  classical
  simp [clause]
theorem up_map (f : V → W) {S : Set (Clause V)} {A : Set (Literal V)}
    {l : Literal V} (h : UPForces S A l) :
    UPForces (state f S) (literal f '' A) (literal f l) := by
  induction h with
  | hyp member => exact UPForces.hyp ⟨_, member, rfl⟩
  | @unit C l member literal_member _ ih =>
    refine UPForces.unit (Γ := state f S) (A := literal f '' A)
      (D := clause f C) ?_ ((mem_clause _ _ _).mpr ⟨l, literal_member, rfl⟩) ?_
    · exact ⟨C, member, rfl⟩
    intro k hk different
    obtain ⟨original, original_member, equal⟩ := (mem_clause _ _ _).mp hk
    have ne : original ≠ l := by
      intro same
      exact different (same ▸ equal.symm)
    simpa [← equal] using ih original original_member ne
theorem assumptions_map (f : V → W) (C : Clause V) :
    literal f '' (negLit '' (C : Set (Literal V))) =
      negLit '' (clause f C : Set (Literal W)) := by
  ext l
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨literal f k, (mem_clause _ _ _).mpr ⟨k, hk, rfl⟩, rfl⟩
  · rintro ⟨_, hk, rfl⟩
    obtain ⟨k, original_member, rfl⟩ := (mem_clause _ _ _).mp hk
    exact ⟨negLit k, ⟨k, original_member, rfl⟩, rfl⟩
theorem rup_map (f : V → W) {S : Set (Clause V)} {C : Clause V}
    (h : IsRUP S C) : IsRUP (state f S) (clause f C) := by
  obtain ⟨D, member, falsified⟩ := h
  refine ⟨clause f D, ⟨D, member, rfl⟩, ?_⟩
  intro l hl
  obtain ⟨k, hk, rfl⟩ := (mem_clause _ _ _).mp hl
  simpa [assumptions_map] using up_map f (falsified k hk)
end VariableMap
namespace DynamicProgramming
end DynamicProgramming
namespace Compatibility
open Restriction
variable {Q : Type} [Fintype Q]
end Compatibility
namespace Restriction
end Restriction
namespace Potential
end Potential
namespace Guard
end Guard
namespace Restriction
end Restriction
namespace Potential
end Potential
end RUPResearch

-- part: CatalogRenaming
namespace RUPResearch.CatalogCoverage
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_pcx_726.L_meta_9208
variable {V W : Type} [DecidableEq V] [DecidableEq W]
theorem clause_variableMap (e : V ≃ W) (C : Clause V) :
    Renaming.clause e C = VariableMap.clause e C := by
  ext l
  rw [VariableMap.mem_clause]
  constructor
  · intro member
    obtain ⟨k,hk,eq⟩ := Finset.mem_map.mp member
    exact ⟨k,hk,eq⟩
  · rintro ⟨k,hk,eq⟩
    exact Finset.mem_map.mpr ⟨k,hk,eq⟩
theorem formula_variableMap (e : V ≃ W) (G : Set (Clause V)) :
    Renaming.formula e G = VariableMap.state e G := by
  unfold Renaming.formula VariableMap.state
  congr 1
  funext C
  exact clause_variableMap e C
theorem rup_rename (e : V ≃ W) {G : Set (Clause V)} {C : Clause V} (legal : IsRUP G C) :
    IsRUP (Renaming.formula e G) (Renaming.clause e C) := by
  rw [clause_variableMap, formula_variableMap]
  exact VariableMap.rup_map e legal
@[simp] theorem literal_inverse (e : V ≃ W) (l : Literal V) :
    Renaming.literal e.symm (Renaming.literal e l) = l := by
  rcases l with ⟨v,b⟩
  simp [Renaming.literal]
@[simp] theorem clause_inverse (e : V ≃ W) (C : Clause V) :
    Renaming.clause e.symm (Renaming.clause e C) = C := by
  ext l
  constructor
  · intro member
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hk
    change Renaming.literal e.symm (Renaming.literal e j) ∈ C
    simpa only [literal_inverse] using hj
  · intro member
    exact Finset.mem_map.mpr ⟨Renaming.literal e l,
      Finset.mem_map.mpr ⟨l,member,rfl⟩,literal_inverse e l⟩
theorem clause_erase (e : V ≃ W) (C : Clause V) (l : Literal V) :
    Renaming.clause e (C.erase l) = (Renaming.clause e C).erase (Renaming.literal e l) :=
  Finset.map_erase (Renaming.literal e).toEmbedding C l
@[simp] theorem formula_inverse (e : V ≃ W) (G : Set (Clause V)) :
    Renaming.formula e.symm (Renaming.formula e G) = G := by
  ext C
  constructor
  · rintro ⟨_,⟨D,hd,rfl⟩,eq⟩
    have equal : D = C := by simpa only [clause_inverse] using eq
    exact equal ▸ hd
  · intro member
    exact ⟨Renaming.clause e C,⟨C,member,rfl⟩,clause_inverse e C⟩
theorem minimal_rename (e : V ≃ W) {G : Set (Clause V)} {C : Clause V}
    (minimal : Minimal G C) : Minimal (Renaming.formula e G) (Renaming.clause e C) := by
  refine ⟨rup_rename e minimal.1, ?_⟩
  intro l member legal
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp member
  change IsRUP (Renaming.formula e G) ((Renaming.clause e C).erase (Renaming.literal e k)) at legal
  apply minimal.2 k hk
  have reverse := rup_rename e.symm legal
  simpa only [formula_inverse, clause_erase, clause_inverse, literal_inverse] using reverse
theorem normalized_rename (e : V ≃ W) {C : Clause V}
    (normalized : ¬ ∃ l ∈ C, negLit l ∈ C) :
    ¬ ∃ l ∈ Renaming.clause e C, negLit l ∈ Renaming.clause e C := by
  rintro ⟨l,member,opposite⟩
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp member
  change negLit (Renaming.literal e k) ∈ Renaming.clause e C at opposite
  apply normalized
  refine ⟨k,hk,?_⟩
  apply (Renaming.mem_clause e C (negLit k)).1
  simpa only [Renaming.literal_neg] using opposite
end RUPResearch.CatalogCoverage

-- part: CoverageSemantics
namespace RUPResearch.CatalogCoverage
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_pcx_726.L_meta_9208
variable {V : Type} [DecidableEq V]
def Sem (G Cat : Set (Clause V)) (remaining : List V) (A : Clause V) : Prop :=
  ∀ C, Region A remaining C → (¬ ∃ l ∈ C, negLit l ∈ C) →
    Minimal G C → ∃ M ∈ Cat, M ⊆ C
theorem sem_redundant {G Cat : Set (Clause V)} {remaining : List V} {A : Clause V}
    {l : Literal V} (member : l ∈ A)
    (forced : UPForces G (negLit '' (↑(A.erase l) : Set (Literal V))) (negLit l)) :
    Sem G Cat remaining A := by
  intro C region _ minimal
  exact False.elim (prefix_independent minimal region.1 member forced)
theorem sem_leaf {G Cat : Set (Clause V)} {A : Clause V} (safe : ¬ IsRUP G A) :
    Sem G Cat [] A := by
  intro C region _ minimal
  have equal : C = A := by
    apply Finset.Subset.antisymm _ region.1
    intro l member
    simpa using region.2 l member
  exact False.elim (safe (equal ▸ minimal.1))
theorem sem_split {G Cat : Set (Clause V)} {remaining : List V} {A : Clause V} {v : V}
    (skip : Sem G Cat remaining A)
    (negative : Sem G Cat remaining (insert (v,false) A))
    (positive : Sem G Cat remaining (insert (v,true) A)) : Sem G Cat (v::remaining) A := by
  intro C region normalized minimal
  by_cases hn : (v,false) ∈ C
  · exact negative C (region_select region normalized hn) normalized minimal
  · by_cases hp : (v,true) ∈ C
    · exact positive C (region_select region normalized hp) normalized minimal
    · exact skip C (region_skip region hn hp) normalized minimal
theorem region_rename (e : Equiv.Perm V) {A C : Clause V} {remaining : List V}
    (region : Region A remaining C) :
    Region (Renaming.clause e A) (remaining.map e) (Renaming.clause e C) := by
  refine ⟨Finset.map_subset_map.mpr region.1, ?_⟩
  intro l member
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp member
  rcases region.2 k hk with old | allowed
  · exact Or.inl ((Renaming.mem_clause e A k).2 old)
  · exact Or.inr (List.mem_map.mpr ⟨k.1,allowed,rfl⟩)
theorem region_remaining {A C : Clause V} {R T : List V}
    (same : R.toFinset = T.toFinset) (region : Region A R C) : Region A T C := by
  refine ⟨region.1, fun l member => ?_⟩
  rcases region.2 l member with old | allowed
  · exact Or.inl old
  · right
    have : l.1 ∈ R.toFinset := by simpa using allowed
    rw [same] at this
    simpa using this
theorem sem_rename {G Cat : Set (Clause V)} (e : Equiv.Perm V)
    (base : Renaming.formula e G = G)
    (catalog_back : ∀ M ∈ Cat, Renaming.clause e.symm M ∈ Cat)
    {A B : Clause V} {R T : List V}
    (mapped_A : Renaming.clause e A = B)
    (mapped_R : (R.map e).toFinset = T.toFinset)
    (child : Sem G Cat T B) : Sem G Cat R A := by
  intro C region normalized minimal
  have new_region := region_remaining mapped_R (region_rename e region)
  rw [mapped_A] at new_region
  have new_minimal : Minimal G (Renaming.clause e C) := by
    simpa only [base] using minimal_rename e minimal
  obtain ⟨M,member,subset⟩ := child _ new_region (normalized_rename e normalized) new_minimal
  refine ⟨Renaming.clause e.symm M,catalog_back M member,?_⟩
  have mapped : Renaming.clause e.symm M ⊆ Renaming.clause e.symm (Renaming.clause e C) :=
    Finset.map_subset_map.mpr subset
  simpa only [clause_inverse] using mapped
theorem semantic_catalog_cover [Fintype V] {G Cat : Set (Clause V)}
    (root : Sem G Cat (Finset.univ.toList) ∅) :
    ∀ C, IsRUP G C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C := by
  intro C legal normalized
  obtain ⟨M,subset,minimal⟩ := minimal_subclause legal
  have normalM : ¬ ∃ l ∈ M, negLit l ∈ M := by
    rintro ⟨l,hp,hn⟩
    exact normalized ⟨l,subset hp,subset hn⟩
  obtain ⟨N,member,sub⟩ := root M
    ⟨Finset.empty_subset _,fun l _ => Or.inr (by simp)⟩ normalM minimal
  exact ⟨N,member,sub.trans subset⟩
end RUPResearch.CatalogCoverage

-- part: OrbitCatalog
namespace RUPResearch.CatalogCoverage
open PEqualNP.ProofComplexity PEqualNP.Search PEqualNP.Outside.L_pcx_726.L_meta_9208
variable {V W Z : Type} [DecidableEq V] [DecidableEq W] [DecidableEq Z]
theorem clause_trans (e : V ≃ W) (f : W ≃ Z) (C : Clause V) :
    Renaming.clause f (Renaming.clause e C) = Renaming.clause (e.trans f) C := by
  simp only [Renaming.clause, Finset.map_map]
  congr 1
def OrbitCatalog {m n : ℕ} (reps : Finset (Clause (Fin m × Fin n))) :
    Set (Clause (Fin m × Fin n)) :=
  {C | ∃ M ∈ reps, ∃ ep : Equiv.Perm (Fin m), ∃ eh : Equiv.Perm (Fin n),
    C = Renaming.clause (Equiv.prodCongr ep eh) M}
theorem orbit_map {m n : ℕ} (reps : Finset (Clause (Fin m × Fin n)))
    (ep : Equiv.Perm (Fin m)) (eh : Equiv.Perm (Fin n)) {C : Clause (Fin m × Fin n)}
    (member : C ∈ OrbitCatalog reps) :
    Renaming.clause (Equiv.prodCongr ep eh) C ∈ OrbitCatalog reps := by
  obtain ⟨M,hm,rp,rh,rfl⟩ := member
  refine ⟨M,hm,rp.trans ep,rh.trans eh,?_⟩
  exact clause_trans (Equiv.prodCongr rp rh) (Equiv.prodCongr ep eh) M
theorem orbit_rob {m n k : ℕ} (reps : Finset (Clause (Fin m × Fin n)))
    (certs : ∀ M ∈ reps, RobS (insert M (PHP m n)) k ∅) :
    ∀ C ∈ OrbitCatalog reps, RobS (insert C (PHP m n)) k ∅ := by
  rintro C ⟨M,hm,ep,eh,rfl⟩
  simpa [Renaming.assumptions] using Renaming.rob_php_insert ep eh (certs M hm)
theorem sem_subhit {G Cat : Set (Clause V)} {remaining : List V} {A M : Clause V}
    (member : M ∈ Cat) (subset : M ⊆ A) : Sem G Cat remaining A := by
  intro C region _ _
  exact ⟨M,member,subset.trans region.1⟩
end RUPResearch.CatalogCoverage

-- part: RobDefs
section RobDefs
open PEqualNP.ProofComplexity PEqualNP.Search
section Robustness
variable {W : Type}
def Closed (G : Set (Clause W)) (U : Set (Literal W)) : Prop :=
  ∀ D ∈ G, ∀ l ∈ D, (∀ l' ∈ D, l' ≠ l → negLit l' ∈ U) → l ∈ U
def Calm (G : Set (Clause W)) (U : Set (Literal W)) : Prop :=
  ∀ D ∈ G, ∃ l ∈ D, negLit l ∉ U
def Cons (U : Set (Literal W)) : Prop := ∀ l ∈ U, negLit l ∉ U
def RobS (G0 : Set (Clause W)) : ℕ → Set (Literal W) → Prop
  | 0, S => ∃ U, S ⊆ U ∧ Closed G0 U ∧ Calm G0 U ∧ Cons U
  | k+1, S => RobS G0 k S ∧ ∀ m : Literal W, RobS G0 k (S ∪ {negLit m}) ∨ RobS G0 k (S ∪ {m})
end Robustness
end RobDefs

-- part: RCores
section RCores
open PEqualNP.ProofComplexity PEqualNP.Search
section RCores
variable {W : Type} [DecidableEq W]
theorem negLit_negLit' (l : Literal W) : negLit (negLit l) = l := by
  simp [negLit]
def Direct (G : Set (Clause W)) (X : Set (Literal W)) : Prop :=
  ∃ D ∈ G, ∀ l ∈ D, negLit l ∈ X
theorem rob_forced {G : Set (Clause W)} {l : Literal W} :
    ∀ (k : ℕ) (X : Set (Literal W)),
      (∃ D ∈ G, l ∈ D ∧ ∀ l' ∈ D, l' ≠ l → negLit l' ∈ X) →
      RobS G k X → RobS G k (X ∪ {l}) := by
  intro k
  induction k with
  | zero =>
    rintro X ⟨D, hD, hl, hf⟩ ⟨U, hXU, hc, hk, hn⟩
    refine ⟨U, Set.union_subset hXU ?_, hc, hk, hn⟩
    rw [Set.singleton_subset_iff]
    exact hc D hD l hl (fun l' hl' ne => hXU (hf l' hl' ne))
  | succ k ih =>
    rintro X hforce ⟨prev, br⟩
    refine ⟨ih X hforce prev, fun m => ?_⟩
    have lift : ∀ y : Literal W, RobS G k (X ∪ {y}) → RobS G k (X ∪ {l} ∪ {y}) := by
      intro y r
      obtain ⟨D, hD, hl, hf⟩ := hforce
      have r' := ih (X ∪ {y}) ⟨D, hD, hl, fun l' hl' ne => Set.mem_union_left _ (hf l' hl' ne)⟩ r
      have e : X ∪ {y} ∪ {l} = X ∪ {l} ∪ {y} := Set.union_right_comm _ _ _
      rwa [e] at r'
    exact (br m).imp (lift _) (lift _)
theorem forced_of_direct {G : Set (Clause W)} {X : Set (Literal W)} {x : Literal W}
    (h : Direct G (X ∪ {x})) (hn : ¬ Direct G X) :
    ∃ D ∈ G, negLit x ∈ D ∧ ∀ l' ∈ D, l' ≠ negLit x → negLit l' ∈ X := by
  obtain ⟨D, hD, hall⟩ := h
  have ex : ∃ l0 ∈ D, negLit l0 ∉ X := by
    by_contra hno
    push_neg at hno
    exact hn ⟨D, hD, hno⟩
  obtain ⟨l0, hl0, hnx⟩ := ex
  have e : negLit l0 = x := by
    rcases hall l0 hl0 with h1 | h1
    · exact absurd h1 hnx
    · exact Set.mem_singleton_iff.mp h1
  have e' : l0 = negLit x := by rw [← e, negLit_negLit']
  refine ⟨D, hD, e' ▸ hl0, fun l' hl' ne => ?_⟩
  rcases hall l' hl' with h1 | h1
  · exact h1
  · have h1' := Set.mem_singleton_iff.mp h1
    exact absurd (by rw [← h1', negLit_negLit']) ne
theorem rob_defaults_direct {G : Set (Clause W)} (L : Finset (Literal W))
    (cover : ∀ m : Literal W, m ∈ L ∨ negLit m ∈ L) :
    ∀ (k : ℕ) (S : Set (Literal W)), ¬ Direct G S →
      (∀ T : Finset (Literal W), T ⊆ L → T.card ≤ k → (∀ t ∈ T, negLit t ∉ S) →
        Direct G (S ∪ ↑T) ∨ RobS G 0 (S ∪ ↑T)) →
      RobS G k S := by
  intro k
  induction k with
  | zero =>
    intro S hS h
    rcases h ∅ (Finset.empty_subset _) (by simp) (by simp) with h1 | h1
    · exact absurd (by simpa using h1) hS
    · simpa using h1
  | succ k ih =>
    intro S hS h
    have base : RobS G k S := ih S hS (fun T hT hc hneg => h T hT (by omega) hneg)
    have step : ∀ n ∈ L, RobS G k (S ∪ {n}) ∨ RobS G k (S ∪ {negLit n}) := by
      intro n hnL
      by_cases h1 : n ∈ S
      · left; rwa [Set.union_singleton, Set.insert_eq_of_mem h1]
      by_cases h2 : negLit n ∈ S
      · right; rwa [Set.union_singleton, Set.insert_eq_of_mem h2]
      by_cases h3 : Direct G (S ∪ {n})
      · right; exact rob_forced k S (forced_of_direct h3 hS) base
      by_cases h4 : Direct G (S ∪ {negLit n})
      · left
        have f := forced_of_direct h4 hS
        rw [negLit_negLit'] at f
        exact rob_forced k S f base
      left
      apply ih (S ∪ {n}) h3
      intro T hT hc hneg
      have key := h (insert n T) (Finset.insert_subset hnL hT)
        (le_trans (Finset.card_insert_le n T) (by omega))
        (by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact h2
          · exact fun hx => hneg t ht (Set.mem_union_left _ hx))
      have e : S ∪ {n} ∪ ↑T = S ∪ ↑(insert n T) := by
        rw [Finset.coe_insert]
        ext x
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_coe]
        tauto
      rwa [e]
    refine ⟨base, fun m => ?_⟩
    rcases cover m with hm | hm
    · rcases step m hm with r | r
      · exact Or.inr r
      · exact Or.inl r
    · rcases step _ hm with r | r
      · exact Or.inl r
      · rw [negLit_negLit'] at r; exact Or.inr r
theorem rob_cores {G : Set (Clause W)} (L : Finset (Literal W))
    (cover : ∀ m : Literal W, m ∈ L ∨ negLit m ∈ L)
    (nocomp : ∀ t ∈ L, negLit t ∉ L)
    (Cores : Finset (Finset (Literal W))) (K : ℕ)
    (esc : ∀ B ∈ Cores, ∀ n ∈ B, ∀ T : Finset (Literal W), T ⊆ L → T.card + B.card ≤ K →
      (∀ t ∈ T, negLit t ∉ (↑(B.erase n) ∪ {negLit n} : Set (Literal W))) →
      Direct G (↑(B.erase n) ∪ {negLit n} ∪ ↑T) ∨
        RobS G 0 (↑(B.erase n) ∪ {negLit n} ∪ ↑T)) :
    ∀ (k : ℕ) (S : Finset (Literal W)), S ⊆ L → S.card + k ≤ K → ¬ Direct G ↑S →
      (∀ B ∈ Cores, ¬ B ⊆ S) →
      (∀ T : Finset (Literal W), T ⊆ L → T.card ≤ k →
        Direct G ↑(S ∪ T) ∨ (∃ B ∈ Cores, B ⊆ S ∪ T) ∨ RobS G 0 ↑(S ∪ T)) →
      RobS G k ↑S := by
  intro k
  induction k with
  | zero =>
    intro S _ _ hS hcore h
    rcases h ∅ (Finset.empty_subset _) (by simp) with h1 | ⟨B, hB, hsub⟩ | h1
    · exact absurd (by simpa using h1) hS
    · exact absurd (by simpa using hsub) (hcore B hB)
    · simpa using h1
  | succ k ih =>
    intro S hSL hK hS hcore h
    have base : RobS G k ↑S :=
      ih S hSL (by omega) hS hcore (fun T hT hc => h T hT (by omega))
    have step : ∀ n ∈ L, RobS G k (↑S ∪ {n}) ∨ RobS G k (↑S ∪ {negLit n}) := by
      intro n hnL
      by_cases h1 : n ∈ S
      · left; rwa [Set.union_singleton, Set.insert_eq_of_mem (Finset.mem_coe.mpr h1)]
      by_cases h3 : Direct G (↑S ∪ {n})
      · right; exact rob_forced k _ (forced_of_direct h3 hS) base
      by_cases h4 : Direct G (↑S ∪ {negLit n})
      · left
        have f := forced_of_direct h4 hS
        rw [negLit_negLit'] at f
        exact rob_forced k _ f base
      have eS : (↑(insert n S) : Set (Literal W)) = ↑S ∪ {n} := by
        rw [Finset.coe_insert, Set.union_singleton]
      by_cases h5 : ∃ B ∈ Cores, B ⊆ insert n S
      ·
        right
        obtain ⟨B, hB, hsub⟩ := h5
        have hnB : n ∈ B := by
          by_contra hn
          apply hcore B hB
          intro x hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
          · exact absurd hx hn
          · exact hx'
        have hBS : B.erase n ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase hx)) with rfl | hx'
          · exact absurd rfl (Finset.ne_of_mem_erase hx)
          · exact hx'
        have hBL : B ⊆ L := fun x hx => by
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
          · exact hnL
          · exact hSL hx'
        have eq : (↑S ∪ {negLit n} : Set (Literal W)) =
            ↑(B.erase n) ∪ {negLit n} ∪ ↑(S \ B.erase n) := by
          ext x
          simp only [Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_sdiff]
          constructor
          · rintro (hx | hx)
            · by_cases hxb : x ∈ B.erase n
              · exact Or.inl (Or.inl hxb)
              · exact Or.inr ⟨hx, hxb⟩
            · exact Or.inl (Or.inr hx)
          · rintro ((hx | hx) | ⟨hx, -⟩)
            · exact Or.inl (hBS hx)
            · exact Or.inr hx
            · exact Or.inl hx
        rw [eq]
        apply rob_defaults_direct L cover k
        · rw [← eq]; exact h4
        · intro T hT hc hneg
          have u1 := Finset.card_union_add_card_inter (S \ B.erase n) (B.erase n)
          have u2 : (S \ B.erase n) ∩ B.erase n = ∅ := Finset.sdiff_inter_self _ _
          have u3 : ((S \ B.erase n) ∪ B.erase n).card ≤ S.card :=
            Finset.card_le_card (Finset.union_subset (fun x hx => (Finset.mem_sdiff.mp hx).1) hBS)
          rw [u2, Finset.card_empty] at u1
          have u4 := Finset.card_erase_add_one hnB
          have u5 := Finset.card_union_le (S \ B.erase n) T
          have r := esc B hB n hnB ((S \ B.erase n) ∪ T)
            (Finset.union_subset (fun x hx => hSL (Finset.mem_sdiff.mp hx).1) hT)
            (by omega)
            (by
              intro t ht
              rcases Finset.mem_union.mp ht with ht | ht
              · have htS : t ∈ S := (Finset.mem_sdiff.mp ht).1
                rintro (hx | hx)
                · exact nocomp t (hSL htS) (hBL (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)))
                · have e1 : negLit t = negLit n := Set.mem_singleton_iff.mp hx
                  have e2 : t = n := by rw [← negLit_negLit' t, e1, negLit_negLit']
                  exact h1 (e2 ▸ htS)
              · exact fun hx => hneg t ht (Set.mem_union_left _ hx))
          have e : (↑(B.erase n) ∪ {negLit n} ∪ ↑((S \ B.erase n) ∪ T) : Set (Literal W)) =
              ↑(B.erase n) ∪ {negLit n} ∪ ↑(S \ B.erase n) ∪ ↑T := by
            rw [Finset.coe_union, Set.union_assoc (↑(B.erase n) ∪ {negLit n})]
          rwa [e] at r
      ·
        left
        rw [← eS]
        apply ih (insert n S) (Finset.insert_subset hnL hSL)
          (le_trans (Nat.add_le_add_right (Finset.card_insert_le n S) k) (by omega))
          (by rw [eS]; exact h3) (fun B hB hsub => h5 ⟨B, hB, hsub⟩)
        intro T hT hc
        have e : S ∪ insert n T = insert n S ∪ T := by
          rw [Finset.union_insert, Finset.insert_union]
        rcases h (insert n T) (Finset.insert_subset hnL hT)
            (le_trans (Finset.card_insert_le n T) (by omega)) with r | r | r
        · rw [e] at r; exact Or.inl r
        · rw [e] at r; exact Or.inr (Or.inl r)
        · rw [e] at r; exact Or.inr (Or.inr r)
    refine ⟨base, fun m => ?_⟩
    rcases cover m with hm | hm
    · rcases step m hm with r | r
      · exact Or.inr r
      · exact Or.inl r
    · rcases step _ hm with r | r
      · exact Or.inl r
      · rw [negLit_negLit'] at r; exact Or.inr r
theorem rob_cores_root {G : Set (Clause W)} (L : Finset (Literal W))
    (cover : ∀ m : Literal W, m ∈ L ∨ negLit m ∈ L)
    (nocomp : ∀ t ∈ L, negLit t ∉ L)
    (Cores : Finset (Finset (Literal W))) (K : ℕ)
    (esc : ∀ B ∈ Cores, ∀ n ∈ B, ∀ T : Finset (Literal W), T ⊆ L → T.card + B.card ≤ K →
      (∀ t ∈ T, negLit t ∉ (↑(B.erase n) ∪ {negLit n} : Set (Literal W))) →
      Direct G (↑(B.erase n) ∪ {negLit n} ∪ ↑T) ∨
        RobS G 0 (↑(B.erase n) ∪ {negLit n} ∪ ↑T))
    (nonempty : ∀ B ∈ Cores, B.Nonempty)
    (hne : ¬ Direct G ∅)
    (main : ∀ T : Finset (Literal W), T ⊆ L → T.card ≤ K →
      Direct G ↑T ∨ (∃ B ∈ Cores, B ⊆ T) ∨ RobS G 0 ↑T) :
    RobS G K ∅ := by
  have r := rob_cores L cover nocomp Cores K esc K ∅ (Finset.empty_subset _) (by simp)
    (by simpa using hne)
    (fun B hB hsub => by
      obtain ⟨x, hx⟩ := nonempty B hB
      exact absurd (hsub hx) (Finset.notMem_empty x))
    (fun T hT hc => by simpa using main T hT hc)
  simpa using r
end RCores
end RCores

-- part: MaskGeneric
section MaskGeneric
open PEqualNP.ProofComplexity PEqualNP.Search
section MaskGeneric
variable {W : Type} [DecidableEq W]
theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
def bsub (a b : ℕ) : Bool := Nat.beq (Nat.land a b) a
def bdisj (a b : ℕ) : Bool := Nat.beq (Nat.land a b) 0
def bnz (a : ℕ) : Bool := !(Nat.beq a 0)
theorem bsub_sound {a b : ℕ} (h : bsub a b = true) (i : ℕ) (hi : a.testBit i = true) :
    b.testBit i = true := by
  have e : a &&& b = a := by simpa [bsub, land_eq] using h
  have := congrArg (fun x => x.testBit i) e
  simp only [Nat.testBit_and, hi, Bool.true_and] at this
  exact this
theorem bdisj_sound {a b : ℕ} (h : bdisj a b = true) (i : ℕ) :
    ¬ (a.testBit i = true ∧ b.testBit i = true) := by
  have e : a &&& b = 0 := by simpa [bdisj, land_eq] using h
  rintro ⟨ha, hb⟩
  have := congrArg (fun x => x.testBit i) e
  simp [Nat.testBit_and, ha, hb] at this
theorem bnz_sound {a : ℕ} (h : bnz a = true) : a ≠ 0 := by
  intro e; subst e; simp [bnz] at h
def denP (iv : W → ℕ) (U : ℕ × ℕ) : Set (Literal W) :=
  {l | (bif l.2 then U.1 else U.2).testBit (iv l.1) = true}
def mP (iv : W → ℕ) : List (Literal W) → ℕ
  | [] => 0
  | l :: d => bif l.2 then mP iv d ||| (1 <<< iv l.1) else mP iv d
def mN (iv : W → ℕ) : List (Literal W) → ℕ
  | [] => 0
  | l :: d => bif l.2 then mN iv d else mN iv d ||| (1 <<< iv l.1)
theorem mP_testBit (iv : W → ℕ) (d : List (Literal W)) (i : ℕ) :
    (mP iv d).testBit i = true ↔ ∃ l ∈ d, l.2 = true ∧ iv l.1 = i := by
  induction d with
  | nil => simp [mP]
  | cons l d ih =>
    rcases l with ⟨v, b⟩
    cases b
    · simp only [mP, cond_false, ih, List.mem_cons]
      constructor
      · rintro ⟨l, hl, h⟩; exact ⟨l, Or.inr hl, h⟩
      · rintro ⟨l, rfl | hl, h⟩
        · simp at h
        · exact ⟨l, hl, h⟩
    · simp only [mP, cond_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (⟨l, hl, h⟩ | h)
        · exact ⟨l, Or.inr hl, h⟩
        · exact ⟨(v, true), Or.inl rfl, rfl, h⟩
      · rintro ⟨l, rfl | hl, h⟩
        · exact Or.inr h.2
        · exact Or.inl ⟨l, hl, h⟩
theorem mN_testBit (iv : W → ℕ) (d : List (Literal W)) (i : ℕ) :
    (mN iv d).testBit i = true ↔ ∃ l ∈ d, l.2 = false ∧ iv l.1 = i := by
  induction d with
  | nil => simp [mN]
  | cons l d ih =>
    rcases l with ⟨v, b⟩
    cases b
    · simp only [mN, cond_false, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (⟨l, hl, h⟩ | h)
        · exact ⟨l, Or.inr hl, h⟩
        · exact ⟨(v, false), Or.inl rfl, rfl, h⟩
      · rintro ⟨l, rfl | hl, h⟩
        · exact Or.inr h.2
        · exact Or.inl ⟨l, hl, h⟩
    · simp only [mN, cond_true, ih, List.mem_cons]
      constructor
      · rintro ⟨l, hl, h⟩; exact ⟨l, Or.inr hl, h⟩
      · rintro ⟨l, rfl | hl, h⟩
        · simp at h
        · exact ⟨l, hl, h⟩
def freeM (d u : ℕ) : ℕ := Nat.xor d (Nat.land d u)
theorem freeM_testBit (d u i : ℕ) : (freeM d u).testBit i = (d.testBit i && !u.testBit i) := by
  simp only [freeM, xor_eq, land_eq, Nat.testBit_xor, Nat.testBit_and]
  cases d.testBit i <;> cases u.testBit i <;> rfl
theorem two_bits {x : ℕ} (h : x &&& (x - 1) ≠ 0) :
    ∃ i j, i ≠ j ∧ x.testBit i = true ∧ x.testBit j = true := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Bool.and_eq_true] at hj
  have pos : x ≠ 0 := by intro e; subst e; simp at h
  have lt : x &&& (x - 1) < x := lt_of_le_of_lt Nat.and_le_right (by omega)
  have ne : x &&& (x - 1) ≠ x := ne_of_lt lt
  by_contra hno
  apply ne
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hx : x.testBit i
  · simp
  · by_cases e : i = j
    · subst e; simp [hj.2]
    · exact absurd ⟨i, j, e, hx, hj.1⟩ hno
def ClauseGood (D : Clause W) (X : Set (Literal W)) : Prop :=
  (∀ l ∈ D, (∀ l' ∈ D, l' ≠ l → negLit l' ∈ X) → l ∈ X) ∧ (∃ l ∈ D, negLit l ∉ X)
def clauseP (U c : ℕ × ℕ) : Bool :=
  let fp := freeM c.1 U.2
  let fn := freeM c.2 U.1
  bnz (Nat.lor fp fn) &&
  (bnz (Nat.land fp U.1) || bnz (Nat.land fn U.2) || bnz (Nat.land fp (fp - 1)) ||
    bnz (Nat.land fn (fn - 1)) || (bnz fp && bnz fn))
theorem clauseP_sound (iv : W → ℕ) (d : List (Literal W)) (U : ℕ × ℕ)
    (h : clauseP U (mP iv d, mN iv d) = true) : ClauseGood d.toFinset (denP iv U) := by
  have freeLit : ∀ i,
      ((freeM (mP iv d) U.2).testBit i = true →
        ∃ l ∈ d, l.2 = true ∧ iv l.1 = i ∧ negLit l ∉ denP iv U) ∧
      ((freeM (mN iv d) U.1).testBit i = true →
        ∃ l ∈ d, l.2 = false ∧ iv l.1 = i ∧ negLit l ∉ denP iv U) := by
    intro i
    constructor
    · intro hf
      rw [freeM_testBit, Bool.and_eq_true, mP_testBit] at hf
      obtain ⟨⟨l, hl, hp, hi⟩, hn⟩ := hf
      refine ⟨l, hl, hp, hi, ?_⟩
      simp only [denP, negLit, Set.mem_setOf_eq, hp, Bool.not_true, cond_false, hi]
      simpa using hn
    · intro hf
      rw [freeM_testBit, Bool.and_eq_true, mN_testBit] at hf
      obtain ⟨⟨l, hl, hp, hi⟩, hn⟩ := hf
      refine ⟨l, hl, hp, hi, ?_⟩
      simp only [denP, negLit, Set.mem_setOf_eq, hp, Bool.not_false, cond_true, hi]
      simpa using hn
  simp only [clauseP, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hcalm, hcl⟩ := h
  constructor
  · intro l hl hforce
    have bad : ∀ l' ∈ d, negLit l' ∉ denP iv U → l' = l := by
      intro l' hl' hfree
      by_contra ne
      exact hfree (hforce l' (List.mem_toFinset.mpr hl') ne)
    rcases hcl with ((((cA | cB) | cC) | cD) | ⟨cE1, cE2⟩)
    · have nz := bnz_sound cA
      rw [land_eq] at nz
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero nz
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      obtain ⟨l', hl'd, hp, hiv, hfree⟩ := (freeLit i).1 hi.1
      have e := bad l' hl'd hfree
      subst e
      show (bif l'.2 then U.1 else U.2).testBit (iv l'.1) = true
      rw [hp, hiv]; exact hi.2
    · have nz := bnz_sound cB
      rw [land_eq] at nz
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero nz
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      obtain ⟨l', hl'd, hp, hiv, hfree⟩ := (freeLit i).2 hi.1
      have e := bad l' hl'd hfree
      subst e
      show (bif l'.2 then U.1 else U.2).testBit (iv l'.1) = true
      rw [hp, hiv]; exact hi.2
    · have nz := bnz_sound cC
      rw [land_eq] at nz
      obtain ⟨i, j, ne, hi, hj⟩ := two_bits nz
      obtain ⟨a, ha, -, hia, fa⟩ := (freeLit i).1 hi
      obtain ⟨b, hb, -, hjb, fb⟩ := (freeLit j).1 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      exact absurd (hia.symm.trans (by rw [ea, ← eb, hjb])) ne
    · have nz := bnz_sound cD
      rw [land_eq] at nz
      obtain ⟨i, j, ne, hi, hj⟩ := two_bits nz
      obtain ⟨a, ha, -, hia, fa⟩ := (freeLit i).2 hi
      obtain ⟨b, hb, -, hjb, fb⟩ := (freeLit j).2 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      exact absurd (hia.symm.trans (by rw [ea, ← eb, hjb])) ne
    · obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (bnz_sound cE1)
      obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (bnz_sound cE2)
      obtain ⟨a, ha, pa, -, fa⟩ := (freeLit i).1 hi
      obtain ⟨b, hb, pb, -, fb⟩ := (freeLit j).2 hj
      have ea := bad a ha fa
      have eb := bad b hb fb
      rw [ea] at pa; rw [eb] at pb
      rw [pa] at pb; exact absurd pb (by decide)
  · have nz := bnz_sound hcalm
    rw [lor_eq] at nz
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero nz
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · obtain ⟨l, hl, -, -, hfree⟩ := (freeLit i).1 hi
      exact ⟨l, List.mem_toFinset.mpr hl, hfree⟩
    · obtain ⟨l, hl, -, -, hfree⟩ := (freeLit i).2 hi
      exact ⟨l, List.mem_toFinset.mpr hl, hfree⟩
theorem rob0_of_goods {G : Set (Clause W)} (iv : W → ℕ) (S U : ℕ × ℕ)
    (h1 : bsub S.1 U.1 = true) (h2 : bsub S.2 U.2 = true) (hc : bdisj U.1 U.2 = true)
    (hG : ∀ D ∈ G, ClauseGood D (denP iv U)) : RobS G 0 (denP iv S) := by
  refine ⟨denP iv U, ?_, fun D hD => (hG D hD).1, fun D hD => (hG D hD).2, ?_⟩
  · rintro ⟨v, b⟩ hl
    simp only [denP, Set.mem_setOf_eq] at hl ⊢
    cases b
    · exact bsub_sound h2 _ hl
    · exact bsub_sound h1 _ hl
  · rintro ⟨v, b⟩ hl hnl
    simp only [denP, negLit, Set.mem_setOf_eq] at hl hnl
    cases b
    · exact bdisj_sound hc (iv v) ⟨hnl, hl⟩
    · exact bdisj_sound hc (iv v) ⟨hl, hnl⟩
def falsB (M c : ℕ × ℕ) : Bool := bsub c.1 M.2 && bsub c.2 M.1
theorem falsB_sound (iv : W → ℕ) (d : List (Literal W)) (M : ℕ × ℕ)
    (h : falsB M (mP iv d, mN iv d) = true) : ∀ l ∈ d.toFinset, negLit l ∈ denP iv M := by
  simp only [falsB, Bool.and_eq_true] at h
  rintro ⟨v, b⟩ hl
  have hl' := List.mem_toFinset.mp hl
  simp only [denP, negLit, Set.mem_setOf_eq]
  cases b
  · exact bsub_sound h.2 _ ((mN_testBit iv d _).2 ⟨_, hl', rfl, rfl⟩)
  · exact bsub_sound h.1 _ ((mP_testBit iv d _).2 ⟨_, hl', rfl, rfl⟩)
def enum (leaf : ℕ × ℕ → ℕ × ℕ → Bool) (step : ℕ × ℕ → ℕ → ℕ × ℕ) :
    List ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | [], _, S, H => leaf S H
  | v :: vs, k, S, H =>
    match k with
    | 0 => leaf S H
    | k+1 => enum leaf step vs (k+1) S H &&
        enum leaf step vs k (S.1, Nat.lor S.2 (Nat.shiftLeft 1 v)) (step H v)
def Covered (iv : W → ℕ) (P : ℕ × ℕ → Prop) (L : List W) (k : ℕ) (S : ℕ × ℕ) : Prop :=
  ∀ V : Finset W, (∀ v ∈ V, v ∈ L) → V.card ≤ k →
    ∃ M, P M ∧ M.1 = S.1 ∧
      ∀ i, M.2.testBit i = true ↔ (S.2.testBit i = true ∨ ∃ v ∈ V, iv v = i)
theorem covered_base (iv : W → ℕ) (P : ℕ × ℕ → Prop) (L : List W) (k : ℕ) (S : ℕ × ℕ)
    (hP : P S) (hk : k = 0 ∨ L = []) : Covered iv P L k S := by
  intro V hV hc
  have hV0 : V = ∅ := by
    rcases hk with rfl | rfl
    · exact Finset.card_eq_zero.mp (by omega)
    · ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hv
      simpa using hV v hv
  subst hV0
  exact ⟨S, hP, rfl, fun i => by simp⟩
theorem covered_cons (iv : W → ℕ) (P : ℕ × ℕ → Prop) (v : W) (vs : List W) (k : ℕ)
    (S S' : ℕ × ℕ) (hS' : S' = (S.1, Nat.lor S.2 (Nat.shiftLeft 1 (iv v))))
    (h1 : Covered iv P vs (k+1) S) (h2 : Covered iv P vs k S') :
    Covered iv P (v :: vs) (k+1) S := by
  intro V hV hc
  by_cases hv : v ∈ V
  · obtain ⟨M, hP, hM1, hM2⟩ := h2 (V.erase v)
      (fun w hw => by
        have hne := Finset.ne_of_mem_erase hw
        rcases List.mem_cons.mp (hV w (Finset.mem_of_mem_erase hw)) with e | e
        · exact absurd e hne
        · exact e)
      (by rw [Finset.card_erase_of_mem hv]; omega)
    refine ⟨M, hP, by rw [hM1, hS'], fun i => ?_⟩
    rw [hM2 i, hS']
    simp only [lor_eq, Nat.testBit_or, Bool.or_eq_true, shl_eq, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | ⟨w, hw, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, hv, h⟩
      · exact Or.inr ⟨w, Finset.mem_of_mem_erase hw, e⟩
    · rintro (h | ⟨w, hw, e⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hwv : w = v
        · subst hwv; exact Or.inl (Or.inr e)
        · exact Or.inr ⟨w, Finset.mem_erase.mpr ⟨hwv, hw⟩, e⟩
  · exact h1 V (fun w hw => by
      rcases List.mem_cons.mp (hV w hw) with e | e
      · exact absurd (e ▸ hw) hv
      · exact e) hc
theorem covered_of_enum (iv : W → ℕ) (leaf : ℕ × ℕ → ℕ × ℕ → Bool)
    (step : ℕ × ℕ → ℕ → ℕ × ℕ) :
    ∀ (L : List W) (k : ℕ) (S H : ℕ × ℕ), enum leaf step (L.map iv) k S H = true →
      Covered iv (fun M => ∃ H, leaf M H = true) L k S := by
  intro L
  induction L with
  | nil =>
    intro k S H h
    simp only [List.map_nil, enum] at h
    exact covered_base iv _ [] k S ⟨H, h⟩ (Or.inr rfl)
  | cons v vs ih =>
    intro k S H h
    cases k with
    | zero =>
      simp only [List.map_cons, enum] at h
      exact covered_base iv _ _ 0 S ⟨H, h⟩ (Or.inl rfl)
    | succ k =>
      simp only [List.map_cons, enum, Bool.and_eq_true] at h
      exact covered_cons iv _ v vs k S _ rfl (ih (k+1) S H h.1) (ih k _ _ h.2)
end MaskGeneric
end MaskGeneric

-- part: MaskCores
section MaskCores
open PEqualNP.ProofComplexity PEqualNP.Search
section MaskCores
variable {W : Type} [DecidableEq W]
theorem denP_extend (iv : W → ℕ) (hinj : Function.Injective iv) (S M : ℕ × ℕ) (V : Finset W)
    (h1 : M.1 = S.1)
    (h2 : ∀ i, M.2.testBit i = true ↔ (S.2.testBit i = true ∨ ∃ v ∈ V, iv v = i)) :
    denP iv M = denP iv S ∪ {l | l.2 = false ∧ l.1 ∈ V} := by
  ext ⟨v, b⟩
  cases b
  · show M.2.testBit (iv v) = true ↔ S.2.testBit (iv v) = true ∨ (false = false ∧ v ∈ V)
    rw [h2]
    constructor
    · rintro (h | ⟨w, hw, e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, hinj e ▸ hw⟩
    · rintro (h | ⟨-, hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, hv, rfl⟩
  · show M.1.testBit (iv v) = true ↔ S.1.testBit (iv v) = true ∨ (true = false ∧ v ∈ V)
    rw [h1]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h (by decide)
theorem denP_masks (iv : W → ℕ) (hinj : Function.Injective iv) (d : List (Literal W)) :
    denP iv (mP iv d, mN iv d) = ↑d.toFinset := by
  ext ⟨v, b⟩
  simp only [Finset.mem_coe, List.mem_toFinset]
  cases b
  · show (mN iv d).testBit (iv v) = true ↔ (v, false) ∈ d
    rw [mN_testBit]
    constructor
    · rintro ⟨⟨w, c⟩, hl, hc, e⟩
      simp only at hc e
      subst hc
      rw [hinj e] at hl
      exact hl
    · intro h; exact ⟨(v, false), h, rfl, rfl⟩
  · show (mP iv d).testBit (iv v) = true ↔ (v, true) ∈ d
    rw [mP_testBit]
    constructor
    · rintro ⟨⟨w, c⟩, hl, hc, e⟩
      simp only at hc e
      subst hc
      rw [hinj e] at hl
      exact hl
    · intro h; exact ⟨(v, true), h, rfl, rfl⟩
theorem image_neg (T : Finset (Literal W)) (hneg : ∀ t ∈ T, t.2 = false) (x : Literal W) :
    (x.2 = false ∧ x.1 ∈ T.image Prod.fst) ↔ x ∈ T := by
  constructor
  · rintro ⟨hb, hv⟩
    obtain ⟨t, ht, e⟩ := Finset.mem_image.mp hv
    have : t = x := Prod.ext e (by rw [hneg t ht, hb])
    exact this ▸ ht
  · intro h
    exact ⟨hneg _ h, Finset.mem_image.mpr ⟨_, h, rfl⟩⟩
theorem main_of_covered (iv : W → ℕ) (hinj : Function.Injective iv) (L0 : List W)
    (hL0 : ∀ v, v ∈ L0) {G : Set (Clause W)} (D : Finset (Literal W))
    (hD : ∀ t ∈ D, t.2 = false) (Cores : Finset (Finset (Literal W))) (P : ℕ × ℕ → Prop)
    (K : ℕ) (hcov : Covered iv P L0 K (0, 0))
    (hleaf : ∀ M, P M → Direct G (denP iv M) ∨ (∃ B ∈ Cores, ↑B ⊆ denP iv M) ∨
      RobS G 0 (denP iv M)) :
    ∀ T : Finset (Literal W), T ⊆ D → T.card ≤ K →
      Direct G ↑T ∨ (∃ B ∈ Cores, B ⊆ T) ∨ RobS G 0 ↑T := by
  intro T hT hc
  have hneg : ∀ t ∈ T, t.2 = false := fun t ht => hD t (hT ht)
  obtain ⟨M, hP, hM1, hM2⟩ :=
    hcov (T.image Prod.fst) (fun v _ => hL0 v) (le_trans Finset.card_image_le hc)
  have eq : denP iv M = ↑T := by
    rw [denP_extend iv hinj (0, 0) M _ hM1 hM2]
    ext x
    have z : x ∉ denP iv ((0 : ℕ), (0 : ℕ)) := by
      rcases x with ⟨v, b⟩; cases b <;> simp [denP]
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, z, false_or]
    exact image_neg T hneg x
  rcases hleaf M hP with r | ⟨B, hB, hsub⟩ | r
  · left; rwa [eq] at r
  · right; left
    refine ⟨B, hB, ?_⟩
    rw [eq] at hsub
    exact Finset.coe_subset.mp hsub
  · right; right; rwa [eq] at r
def escRoot (bl : List (Literal W)) (n : Literal W) : List (Literal W) :=
  bl.filter (fun l => l ≠ n) ++ [negLit n]
theorem esc_of_covered (iv : W → ℕ) (hinj : Function.Injective iv) (L0 : List W)
    (hL0 : ∀ v, v ∈ L0) {G : Set (Clause W)} (D : Finset (Literal W))
    (hD : ∀ t ∈ D, t.2 = false) (P : ℕ × ℕ → Prop) (bl : List (Literal W))
    (hbl : ∀ l ∈ bl, l.2 = false) (n : Literal W) (hn : n ∈ bl) (k : ℕ)
    (hcov : Covered iv P (L0.erase n.1) k (mP iv (escRoot bl n), mN iv (escRoot bl n)))
    (hleaf : ∀ M, P M → Direct G (denP iv M) ∨ RobS G 0 (denP iv M)) :
    ∀ T : Finset (Literal W), T ⊆ D → T.card ≤ k →
      (∀ t ∈ T, negLit t ∉ (↑(bl.toFinset.erase n) ∪ {negLit n} : Set (Literal W))) →
      Direct G (↑(bl.toFinset.erase n) ∪ {negLit n} ∪ ↑T) ∨
        RobS G 0 (↑(bl.toFinset.erase n) ∪ {negLit n} ∪ ↑T) := by
  intro T hT hc hnegR
  have hneg : ∀ t ∈ T, t.2 = false := fun t ht => hD t (hT ht)
  have hn2 : n.2 = false := hbl n hn
  have hV : ∀ v ∈ T.image Prod.fst, v ∈ L0.erase n.1 := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    have hne : t.1 ≠ n.1 := by
      intro e
      have ht' : t = n := Prod.ext e (by rw [hneg t ht, hn2])
      exact hnegR t ht (Set.mem_union_right _ (by rw [ht']; rfl))
    exact (List.mem_erase_of_ne hne).mpr (hL0 _)
  obtain ⟨M, hP, hM1, hM2⟩ := hcov (T.image Prod.fst) hV (le_trans Finset.card_image_le hc)
  have eq : denP iv M = ↑(bl.toFinset.erase n) ∪ {negLit n} ∪ ↑T := by
    rw [denP_extend iv hinj _ M _ hM1 hM2, denP_masks iv hinj]
    ext x
    simp only [Set.mem_union, Finset.mem_coe, List.mem_toFinset, escRoot, List.mem_append,
      List.mem_filter, List.mem_singleton, Finset.mem_erase, Set.mem_singleton_iff,
      Set.mem_setOf_eq, decide_eq_true_eq]
    rw [← image_neg T hneg x]
    tauto
  rcases hleaf M hP with r | r
  · left; rwa [eq] at r
  · right; rwa [eq] at r
def escAllB (iv : W → ℕ) (leaf : ℕ × ℕ → ℕ × ℕ → Bool) (step : ℕ × ℕ → ℕ → ℕ × ℕ)
    (L0 : List W) (K : ℕ) (cores : List (List (Literal W))) : Bool :=
  cores.all (fun bl => bl.all (fun n =>
    enum leaf step ((L0.erase n.1).map iv) (K - bl.length)
      (mP iv (escRoot bl n), mN iv (escRoot bl n)) (mP iv (escRoot bl n), mN iv (escRoot bl n))))
theorem escAll_sound (iv : W → ℕ) (leaf : ℕ × ℕ → ℕ × ℕ → Bool) (step : ℕ × ℕ → ℕ → ℕ × ℕ)
    (L0 : List W) (K : ℕ) (cores : List (List (Literal W)))
    (h : escAllB iv leaf step L0 K cores = true) :
    ∀ bl ∈ cores, ∀ n ∈ bl, Covered iv (fun M => ∃ H, leaf M H = true) (L0.erase n.1)
      (K - bl.length) (mP iv (escRoot bl n), mN iv (escRoot bl n)) := by
  intro bl hbl n hn
  simp only [escAllB, List.all_eq_true] at h
  exact covered_of_enum iv leaf step _ _ _ _ (h bl hbl n hn)
def unitOne (c U : ℕ × ℕ) : ℕ × ℕ :=
  let fp := freeM c.1 U.2
  let fn := freeM c.2 U.1
  bif Nat.beq fn 0 && bnz fp && Nat.beq (Nat.land fp (fp - 1)) 0 then (Nat.lor U.1 fp, U.2)
  else bif Nat.beq fp 0 && bnz fn && Nat.beq (Nat.land fn (fn - 1)) 0 then (U.1, Nat.lor U.2 fn)
  else U
end MaskCores
end MaskCores

-- part: PHPFast
section PHPFast
open PEqualNP.ProofComplexity PEqualNP.Search
section PHP54
def iv54 (v : Fin 5 × Fin 4) : ℕ := 4 * v.1.val + v.2.val
theorem iv54_inj : Function.Injective iv54 := by
  rintro ⟨p, h⟩ ⟨q, g⟩ e
  simp only [iv54] at e
  have := h.isLt; have := g.isLt
  have e1 : p.val = q.val := by omega
  have e2 : h.val = g.val := by omega
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)
def rowLL : List (List (Literal (Fin 5 × Fin 4))) :=
  List.ofFn (fun i : Fin 5 => List.ofFn (fun j : Fin 4 => ((i, j), true)))
def rowsM : List (ℕ × ℕ) := [(15,0),(240,0),(3840,0),(61440,0),(983040,0)]
theorem rowsM_eq : rowsM = rowLL.map (fun d => (mP iv54 d, mN iv54 d)) := by decide +kernel
theorem row_mem (i : Fin 5) : ∃ d ∈ rowLL,
    Finset.univ.image (fun j : Fin 4 => ((i, j), true)) = d.toFinset := by
  refine ⟨List.ofFn (fun j : Fin 4 => ((i, j), true)), ?_, ?_⟩
  · simp only [rowLL, List.mem_ofFn]; exact ⟨i, rfl⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_ofFn]
theorem rowLL_php : ∀ d ∈ rowLL, d.toFinset ∈ PHP 5 4 := by
  intro d hd
  simp only [rowLL, List.mem_ofFn] at hd
  obtain ⟨i, rfl⟩ := hd
  refine Or.inl ⟨i, ?_⟩
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_ofFn]
def M20 : ℕ := 1048575
theorem M20_bit : ∀ i, i < 20 → M20.testBit i = true := by decide +kernel
def collOK (P N s : ℕ) : Bool :=
  bdisj P (Nat.shiftRight P s) && bsub (Nat.shiftRight P s) N &&
    bsub (Nat.land (Nat.shiftLeft P s) M20) N
def rob0F (S U : ℕ × ℕ) : Bool :=
  bsub S.1 U.1 && bsub S.2 U.2 && bdisj U.1 U.2 && rowsM.all (clauseP U) &&
    collOK U.1 U.2 4 && collOK U.1 U.2 8 && collOK U.1 U.2 12 && collOK U.1 U.2 16
theorem coll_good (U : ℕ × ℕ) (hc : ∀ s ∈ [4, 8, 12, 16], collOK U.1 U.2 s = true)
    (i i' : Fin 5) (j : Fin 4) (hlt : i < i') :
    ClauseGood ({((i, j), false), ((i', j), false)} : Clause (Fin 5 × Fin 4)) (denP iv54 U) := by
  have hlt' : i.val < i'.val := hlt
  have hi' := i'.isLt
  have hj := j.isLt
  have hb : iv54 (i', j) = 4 * (i'.val - i.val) + iv54 (i, j) := by simp only [iv54]; omega
  have hbound : 4 * (i'.val - i.val) + iv54 (i, j) < 20 := by simp only [iv54]; omega
  have hs : 4 * (i'.val - i.val) ∈ [4, 8, 12, 16] := by
    have : i'.val - i.val = 1 ∨ i'.val - i.val = 2 ∨ i'.val - i.val = 3 ∨ i'.val - i.val = 4 := by
      omega
    rcases this with h | h | h | h <;> simp [h]
  generalize 4 * (i'.val - i.val) = s at hb hbound hs
  generalize ha : iv54 (i, j) = a at hb hbound
  have c := hc s hs
  simp only [collOK, Bool.and_eq_true] at c
  obtain ⟨⟨c1, c2⟩, c3⟩ := c
  have calm : ¬ (U.1.testBit a = true ∧ U.1.testBit (s + a) = true) := by
    have := bdisj_sound c1 a
    rwa [shr_eq, Nat.testBit_shiftRight] at this
  have f1 : U.1.testBit (s + a) = true → U.2.testBit a = true := fun h =>
    bsub_sound c2 a (by rw [shr_eq, Nat.testBit_shiftRight]; exact h)
  have f2 : U.1.testBit a = true → U.2.testBit (s + a) = true := fun h =>
    bsub_sound c3 (s + a) (by
      rw [land_eq, shl_eq, Nat.testBit_and, Nat.testBit_shiftLeft, M20_bit (s + a) hbound]
      simp [h])
  have memA : ∀ b : Bool, ((i, j), b) ∈ denP iv54 U ↔
      (bif b then U.1 else U.2).testBit a = true := by
    intro b; simp only [denP, Set.mem_setOf_eq, ha]
  have memB : ∀ b : Bool, ((i', j), b) ∈ denP iv54 U ↔
      (bif b then U.1 else U.2).testBit (s + a) = true := by
    intro b; simp only [denP, Set.mem_setOf_eq, hb]
  have ne : ((i, j), false) ≠ ((i', j), false) := by
    intro e; simp at e; exact absurd (congrArg Fin.val e) (by omega)
  constructor
  · intro l hl hforce
    rcases Finset.mem_insert.mp hl with rfl | hl
    · have := hforce ((i', j), false) (by simp) (Ne.symm ne)
      simp only [negLit, Bool.not_false] at this
      rw [memB] at this
      rw [memA]; exact f1 this
    · rw [Finset.mem_singleton] at hl
      subst hl
      have := hforce ((i, j), false) (by simp) ne
      simp only [negLit, Bool.not_false] at this
      rw [memA] at this
      rw [memB]; exact f2 this
  · by_cases hA : U.1.testBit a = true
    · refine ⟨((i', j), false), by simp, ?_⟩
      simp only [negLit, Bool.not_false]
      rw [memB]
      exact fun hB => calm ⟨hA, hB⟩
    · refine ⟨((i, j), false), by simp, ?_⟩
      simp only [negLit, Bool.not_false]
      rw [memA]
      exact hA
theorem rob0F_sound (S U : ℕ × ℕ) (h : rob0F S U = true) :
    RobS (PHP 5 4) 0 (denP iv54 S) := by
  simp only [rob0F, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c4⟩, c8⟩, c12⟩, c16⟩ := h
  apply rob0_of_goods iv54 S U h1 h2 h3
  rintro D (⟨i, rfl⟩ | ⟨i, i', j, hne, rfl⟩)
  · obtain ⟨d, hd, e⟩ := row_mem i
    rw [e]
    apply clauseP_sound
    rw [List.all_eq_true] at h4
    apply h4
    rw [rowsM_eq]
    exact List.mem_map_of_mem hd
  · have hc : ∀ s ∈ [4, 8, 12, 16], collOK U.1 U.2 s = true := by
      simp [c4, c8, c12, c16]
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact coll_good U hc i i' j lt
    · rw [Finset.pair_comm]
      exact coll_good U hc i' i j gt
def leafBase (M H : ℕ × ℕ) : Bool := rob0F M H || rowsM.any (falsB M)
theorem leafBase_sound (M H : ℕ × ℕ) (h : leafBase M H = true) :
    Direct (PHP 5 4) (denP iv54 M) ∨ RobS (PHP 5 4) 0 (denP iv54 M) := by
  simp only [leafBase, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inr (rob0F_sound M H h)
  · left
    rw [List.any_eq_true, rowsM_eq] at h
    obtain ⟨c, hc, hf⟩ := h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact ⟨d.toFinset, rowLL_php d hd, falsB_sound iv54 d M hf⟩
def unitRows (U : ℕ × ℕ) : ℕ × ℕ :=
  rowsM.foldl (fun U c =>
    let fp := freeM c.1 U.2
    bif bnz fp && Nat.beq (Nat.land fp (fp - 1)) 0 then (Nat.lor U.1 fp, U.2) else U) U
def colsProp (U : ℕ × ℕ) : ℕ × ℕ :=
  (U.1, Nat.lor U.2
    (Nat.lor (Nat.lor (Nat.lor (Nat.shiftRight U.1 4) (Nat.shiftRight U.1 8))
        (Nat.lor (Nat.shiftRight U.1 12) (Nat.shiftRight U.1 16)))
      (Nat.land (Nat.lor (Nat.lor (Nat.shiftLeft U.1 4) (Nat.shiftLeft U.1 8))
        (Nat.lor (Nat.shiftLeft U.1 12) (Nat.shiftLeft U.1 16))) M20)))
def passF : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, U => U
  | f+1, U => passF f (colsProp (unitRows U))
def stepF (H : ℕ × ℕ) (v : ℕ) : ℕ × ℕ := passF 2 (H.1, Nat.lor H.2 (Nat.shiftLeft 1 v))
def vars54 : List (Fin 5 × Fin 4) :=
  (List.ofFn (fun i : Fin 5 => List.ofFn (fun j : Fin 4 => (i, j)))).flatten
theorem mem_vars54 : ∀ v : Fin 5 × Fin 4, v ∈ vars54 := by decide +kernel
def negF : Finset (Literal (Fin 5 × Fin 4)) := Finset.univ.filter (fun l => l.2 = false)
theorem negF_cover : ∀ m : Literal (Fin 5 × Fin 4), m ∈ negF ∨ negLit m ∈ negF := by
  decide +kernel
theorem negF_nocomp : ∀ t ∈ negF, negLit t ∉ negF := by decide +kernel
theorem php_not_direct_empty : ¬ Direct (PHP 5 4) ∅ := by
  rintro ⟨D, hD, h⟩
  rcases hD with ⟨i, rfl⟩ | ⟨i, i', j, -, rfl⟩
  · simpa using h ((i, 0), true) (by simp)
  · simpa using h ((i, j), false) (by simp)
def BaseLeaf (M : ℕ × ℕ) : Prop := ∃ H, leafBase M H = true
theorem base_main_of_covered (hcov : Covered iv54 BaseLeaf vars54 5 (0, 0)) :
    ∀ T : Finset (Literal (Fin 5 × Fin 4)), T ⊆ negF → T.card ≤ 5 →
      Direct (PHP 5 4) ↑T ∨
        (∃ B ∈ (∅ : Finset (Finset (Literal (Fin 5 × Fin 4)))), B ⊆ T) ∨
        RobS (PHP 5 4) 0 ↑T := by
  intro T hT hc
  have hneg : ∀ t ∈ T, t.2 = false := fun t ht => by
    have := hT ht; simpa [negF] using this
  obtain ⟨M, ⟨H, hleaf⟩, hM1, hM2⟩ :=
    hcov (T.image Prod.fst) (fun v _ => mem_vars54 v) (le_trans Finset.card_image_le hc)
  have eq : denP iv54 M = ↑T := by
    ext ⟨v, b⟩
    simp only [denP, Set.mem_setOf_eq, Finset.mem_coe]
    cases b
    · simp only [cond_false]
      rw [hM2]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨w, hw, e⟩
        have e' := iv54_inj e
        subst e'
        obtain ⟨t, ht, ht1⟩ := Finset.mem_image.mp hw
        have ht2 := hneg t ht
        have : t = (w, false) := Prod.ext ht1 ht2
        exact this ▸ ht
      · intro h
        exact ⟨v, Finset.mem_image.mpr ⟨(v, false), h, rfl⟩, rfl⟩
    · simp only [cond_true, hM1, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      intro h
      exact absurd (hneg _ h) (by simp)
  rcases leafBase_sound M H hleaf with r | r
  · left; rwa [eq] at r
  · right; right; rwa [eq] at r
theorem php54_rob5_of_covered (hcov : Covered iv54 BaseLeaf vars54 5 (0, 0)) :
    RobS (PHP 5 4) 5 ∅ :=
  rob_cores_root negF negF_cover negF_nocomp ∅ 5 (by simp) (by simp) php_not_direct_empty
    (base_main_of_covered hcov)
end PHP54
end PHPFast

-- part: PHPCat
section PHPCat
open PEqualNP.ProofComplexity PEqualNP.Search
section PHPCat
theorem drop54c (d : ℕ) (hd : d < vars54.length) :
    vars54.drop d = vars54[d] :: vars54.drop (d + 1) := List.drop_eq_getElem_cons hd
theorem negF_neg : ∀ t ∈ negF, t.2 = false := by
  intro t ht; simpa [negF] using ht
theorem rob0F_parts (S U : ℕ × ℕ) (h : rob0F S U = true) :
    bsub S.1 U.1 = true ∧ bsub S.2 U.2 = true ∧ bdisj U.1 U.2 = true ∧
      ∀ D ∈ PHP 5 4, ClauseGood D (denP iv54 U) := by
  simp only [rob0F, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c4⟩, c8⟩, c12⟩, c16⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  rintro D (⟨i, rfl⟩ | ⟨i, i', j, hne, rfl⟩)
  · obtain ⟨d, hd, e⟩ := row_mem i
    rw [e]
    apply clauseP_sound
    rw [List.all_eq_true] at h4
    apply h4
    rw [rowsM_eq]
    exact List.mem_map_of_mem hd
  · have hc : ∀ s ∈ [4, 8, 12, 16], collOK U.1 U.2 s = true := by
      simp [c4, c8, c12, c16]
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact coll_good U hc i i' j lt
    · rw [Finset.pair_comm]
      exact coll_good U hc i' i j gt
def witX (c M U : ℕ × ℕ) : Bool := rob0F M U && clauseP U c
theorem witX_sound (C : Clause (Fin 5 × Fin 4)) (cL : List (Literal (Fin 5 × Fin 4)))
    (hC : C = cL.toFinset) (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (M U : ℕ × ℕ)
    (h : witX c M U = true) : RobS (insert C (PHP 5 4)) 0 (denP iv54 M) := by
  simp only [witX, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, hG⟩ := rob0F_parts M U h.1
  apply rob0_of_goods iv54 M U h1 h2 h3
  intro D hD
  rcases hD with hD | hD
  · rw [hD, hC]
    have h' : clauseP U (mP iv54 cL, mN iv54 cL) = true := by rw [← hc]; exact h.2
    exact clauseP_sound iv54 cL U h'
  · exact hG D hD
def directX (c M : ℕ × ℕ) : Bool := falsB M c || rowsM.any (falsB M)
theorem directX_sound (C : Clause (Fin 5 × Fin 4)) (cL : List (Literal (Fin 5 × Fin 4)))
    (hC : C = cL.toFinset) (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (M : ℕ × ℕ)
    (h : directX c M = true) : Direct (insert C (PHP 5 4)) (denP iv54 M) := by
  simp only [directX, Bool.or_eq_true] at h
  rcases h with h | h
  · refine ⟨C, Set.mem_insert _ _, ?_⟩
    rw [hC]
    rw [hc] at h
    exact falsB_sound iv54 cL M h
  · rw [List.any_eq_true, rowsM_eq] at h
    obtain ⟨c', hc', hf⟩ := h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
    exact ⟨d.toFinset, Set.mem_insert_of_mem _ (rowLL_php d hd), falsB_sound iv54 d M hf⟩
def passX (c : ℕ × ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, U => U
  | f+1, U => passX c f (colsProp (unitRows (unitOne c U)))
def stepX (c H : ℕ × ℕ) (v : ℕ) : ℕ × ℕ := passX c 2 (H.1, Nat.lor H.2 (Nat.shiftLeft 1 v))
def coreOfMask (m : ℕ) : List (Literal (Fin 5 × Fin 4)) :=
  (vars54.filter (fun v => m.testBit (iv54 v))).map (fun v => (v, false))
theorem coreOfMask_neg (m : ℕ) : ∀ l ∈ coreOfMask m, l.2 = false := by
  intro l hl
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
  rfl
theorem vars54_nodup : vars54.Nodup := by decide +kernel
theorem coreOfMask_nodup (m : ℕ) : (coreOfMask m).Nodup :=
  List.Nodup.map (fun a b h => congrArg Prod.fst h) (vars54_nodup.filter _)
theorem coreOfMask_sub (m : ℕ) (M : ℕ × ℕ) (h : bsub m M.2 = true) :
    ∀ l ∈ coreOfMask m, l ∈ denP iv54 M := by
  intro l hl
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
  have hb : m.testBit (iv54 v) = true := by simpa using (List.mem_filter.mp hv).2
  show M.2.testBit (iv54 v) = true
  exact bsub_sound h _ hb
def coresOf (cores : List ℕ) : Finset (Finset (Literal (Fin 5 × Fin 4))) :=
  ((cores.map coreOfMask).map List.toFinset).toFinset
def leafX (c : ℕ × ℕ) (cores : List ℕ) (M H : ℕ × ℕ) : Bool :=
  witX c M H || witX c M (passX c 3 H) || directX c M || cores.any (fun m => bsub m M.2)
def leafE (c M H : ℕ × ℕ) : Bool :=
  witX c M H || witX c M (passX c 3 H) || directX c M
def leafCat (spec : List ((ℕ × ℕ) × List ℕ)) (M H : ℕ × ℕ) : Bool :=
  spec.all (fun e => leafX e.1 e.2 M H)
theorem leafX_sound (C : Clause (Fin 5 × Fin 4)) (cL : List (Literal (Fin 5 × Fin 4)))
    (hC : C = cL.toFinset) (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (cores : List ℕ)
    (M H : ℕ × ℕ) (h : leafX c cores M H = true) :
    Direct (insert C (PHP 5 4)) (denP iv54 M) ∨
      (∃ B ∈ coresOf cores, ↑B ⊆ denP iv54 M) ∨ RobS (insert C (PHP 5 4)) 0 (denP iv54 M) := by
  simp only [leafX, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inr (Or.inr (witX_sound C cL hC c hc M H h))
  · exact Or.inr (Or.inr (witX_sound C cL hC c hc M _ h))
  · exact Or.inl (directX_sound C cL hC c hc M h)
  · right; left
    rw [List.any_eq_true] at h
    obtain ⟨m, hm, hb⟩ := h
    refine ⟨(coreOfMask m).toFinset,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨coreOfMask m, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩),
      ?_⟩
    intro l hl
    exact coreOfMask_sub m M hb l (List.mem_toFinset.mp (Finset.mem_coe.mp hl))
theorem leafE_sound (C : Clause (Fin 5 × Fin 4)) (cL : List (Literal (Fin 5 × Fin 4)))
    (hC : C = cL.toFinset) (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL))
    (M H : ℕ × ℕ) (h : leafE c M H = true) :
    Direct (insert C (PHP 5 4)) (denP iv54 M) ∨ RobS (insert C (PHP 5 4)) 0 (denP iv54 M) := by
  simp only [leafE, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inr (witX_sound C cL hC c hc M H h)
  · exact Or.inr (witX_sound C cL hC c hc M _ h)
  · exact Or.inl (directX_sound C cL hC c hc M h)
theorem rob5_cat (spec : List ((ℕ × ℕ) × List ℕ)) (C : Clause (Fin 5 × Fin 4))
    (cL : List (Literal (Fin 5 × Fin 4))) (hC : C = cL.toFinset) (hcL : cL ≠ [])
    (c : ℕ × ℕ) (hc : c = (mP iv54 cL, mN iv54 cL)) (cores : List ℕ)
    (hmem : (c, cores) ∈ spec) (hnz : ∀ bl ∈ cores.map coreOfMask, bl ≠ [])
    (hcov : Covered iv54 (fun M => ∃ H, leafCat spec M H = true) vars54 5 (0, 0))
    (hesc : escAllB iv54 (leafE c) (stepX c) vars54 5 (cores.map coreOfMask) = true) :
    RobS (insert C (PHP 5 4)) 5 ∅ := by
  refine rob_cores_root negF negF_cover negF_nocomp (coresOf cores) 5 ?_ ?_ ?_ ?_
  · intro B hB n hn T hT hcard hneg
    unfold coresOf at hB
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    have hn' : n ∈ bl := List.mem_toFinset.mp hn
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hbl
    have hk : T.card ≤ 5 - (coreOfMask m).length := by
      rw [← List.toFinset_card_of_nodup (coreOfMask_nodup m)]; omega
    exact esc_of_covered iv54 iv54_inj vars54 mem_vars54 negF negF_neg _ (coreOfMask m)
      (coreOfMask_neg m) n hn' _
      (escAll_sound iv54 (leafE c) (stepX c) vars54 5 _ hesc _ hbl n hn')
      (fun M ⟨H, h⟩ => leafE_sound C cL hC c hc M H h) T hT hk hneg
  · intro B hB
    unfold coresOf at hB
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil bl (hnz bl hbl)
    exact ⟨l, List.mem_toFinset.mpr hl⟩
  · rintro ⟨D, hD, h⟩
    rcases hD with hD | hD
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil cL hcL
      have := h l (by rw [hD, hC]; exact List.mem_toFinset.mpr hl)
      simp at this
    · exact php_not_direct_empty ⟨D, hD, h⟩
  · apply main_of_covered iv54 iv54_inj vars54 mem_vars54 negF negF_neg (coresOf cores) _ 5 hcov
    rintro M ⟨H, h⟩
    simp only [leafCat, List.all_eq_true] at h
    exact leafX_sound C cL hC c hc cores M H (h (c, cores) hmem)
end PHPCat
end PHPCat

-- part: PHPBase
section PHPBase
open PEqualNP.ProofComplexity PEqualNP.Search
theorem drop54 (d : ℕ) (hd : d < vars54.length) :
    vars54.drop d = vars54[d] :: vars54.drop (d + 1) := List.drop_eq_getElem_cons hd
theorem b_8_5_0 : Covered iv54 BaseLeaf (vars54.drop 8) 5 (0, 0) :=
  covered_of_enum iv54 leafBase stepF _ 5 (0, 0) (0, 0)
    (by decide +kernel)
theorem b_8_4_128 : Covered iv54 BaseLeaf (vars54.drop 8) 4 (0, 128) :=
  covered_of_enum iv54 leafBase stepF _ 4 (0, 128) (0, 128)
    (by decide +kernel)
theorem b_7_5_0 : Covered iv54 BaseLeaf (vars54.drop 7) 5 (0, 0) := by
  rw [drop54 7 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 4 (0, 0) (0, 128)
    (by decide +kernel) b_8_5_0 b_8_4_128
theorem b_7_4_64 : Covered iv54 BaseLeaf (vars54.drop 7) 4 (0, 64) :=
  covered_of_enum iv54 leafBase stepF _ 4 (0, 64) (0, 64)
    (by decide +kernel)
theorem b_6_5_0 : Covered iv54 BaseLeaf (vars54.drop 6) 5 (0, 0) := by
  rw [drop54 6 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 4 (0, 0) (0, 64)
    (by decide +kernel) b_7_5_0 b_7_4_64
theorem b_6_4_32 : Covered iv54 BaseLeaf (vars54.drop 6) 4 (0, 32) :=
  covered_of_enum iv54 leafBase stepF _ 4 (0, 32) (0, 32)
    (by decide +kernel)
theorem b_5_5_0 : Covered iv54 BaseLeaf (vars54.drop 5) 5 (0, 0) := by
  rw [drop54 5 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 4 (0, 0) (0, 32)
    (by decide +kernel) b_6_5_0 b_6_4_32
theorem b_5_4_16 : Covered iv54 BaseLeaf (vars54.drop 5) 4 (0, 16) :=
  covered_of_enum iv54 leafBase stepF _ 4 (0, 16) (0, 16)
    (by decide +kernel)
theorem b_4_5_0 : Covered iv54 BaseLeaf (vars54.drop 4) 5 (0, 0) := by
  rw [drop54 4 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 4 (0, 0) (0, 16)
    (by decide +kernel) b_5_5_0 b_5_4_16
theorem b_5_4_8 : Covered iv54 BaseLeaf (vars54.drop 5) 4 (0, 8) :=
  covered_of_enum iv54 leafBase stepF _ 4 (0, 8) (0, 8)
    (by decide +kernel)
theorem b_5_3_24 : Covered iv54 BaseLeaf (vars54.drop 5) 3 (0, 24) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 24) (0, 24)
    (by decide +kernel)
theorem b_4_4_8 : Covered iv54 BaseLeaf (vars54.drop 4) 4 (0, 8) := by
  rw [drop54 4 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 8) (0, 24)
    (by decide +kernel) b_5_4_8 b_5_3_24
theorem b_3_5_0 : Covered iv54 BaseLeaf (vars54.drop 3) 5 (0, 0) := by
  rw [drop54 3 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 4 (0, 0) (0, 8)
    (by decide +kernel) b_4_5_0 b_4_4_8
theorem b_5_4_4 : Covered iv54 BaseLeaf (vars54.drop 5) 4 (0, 4) :=
  covered_of_enum iv54 leafBase stepF _ 4 (0, 4) (0, 4)
    (by decide +kernel)
theorem b_5_3_20 : Covered iv54 BaseLeaf (vars54.drop 5) 3 (0, 20) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 20) (0, 20)
    (by decide +kernel)
theorem b_4_4_4 : Covered iv54 BaseLeaf (vars54.drop 4) 4 (0, 4) := by
  rw [drop54 4 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 4) (0, 20)
    (by decide +kernel) b_5_4_4 b_5_3_20
theorem b_4_3_12 : Covered iv54 BaseLeaf (vars54.drop 4) 3 (0, 12) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 12) (0, 12)
    (by decide +kernel)
theorem b_3_4_4 : Covered iv54 BaseLeaf (vars54.drop 3) 4 (0, 4) := by
  rw [drop54 3 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 4) (0, 12)
    (by decide +kernel) b_4_4_4 b_4_3_12
theorem b_2_5_0 : Covered iv54 BaseLeaf (vars54.drop 2) 5 (0, 0) := by
  rw [drop54 2 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 4 (0, 0) (0, 4)
    (by decide +kernel) b_3_5_0 b_3_4_4
theorem b_5_4_2 : Covered iv54 BaseLeaf (vars54.drop 5) 4 (0, 2) :=
  covered_of_enum iv54 leafBase stepF _ 4 (0, 2) (0, 2)
    (by decide +kernel)
theorem b_5_3_18 : Covered iv54 BaseLeaf (vars54.drop 5) 3 (0, 18) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 18) (0, 18)
    (by decide +kernel)
theorem b_4_4_2 : Covered iv54 BaseLeaf (vars54.drop 4) 4 (0, 2) := by
  rw [drop54 4 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 2) (0, 18)
    (by decide +kernel) b_5_4_2 b_5_3_18
theorem b_4_3_10 : Covered iv54 BaseLeaf (vars54.drop 4) 3 (0, 10) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 10) (0, 10)
    (by decide +kernel)
theorem b_3_4_2 : Covered iv54 BaseLeaf (vars54.drop 3) 4 (0, 2) := by
  rw [drop54 3 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 2) (0, 10)
    (by decide +kernel) b_4_4_2 b_4_3_10
theorem b_3_3_6 : Covered iv54 BaseLeaf (vars54.drop 3) 3 (0, 6) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 6) (0, 6)
    (by decide +kernel)
theorem b_2_4_2 : Covered iv54 BaseLeaf (vars54.drop 2) 4 (0, 2) := by
  rw [drop54 2 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 2) (0, 6)
    (by decide +kernel) b_3_4_2 b_3_3_6
theorem b_1_5_0 : Covered iv54 BaseLeaf (vars54.drop 1) 5 (0, 0) := by
  rw [drop54 1 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 4 (0, 0) (0, 2)
    (by decide +kernel) b_2_5_0 b_2_4_2
theorem b_5_4_1 : Covered iv54 BaseLeaf (vars54.drop 5) 4 (0, 1) :=
  covered_of_enum iv54 leafBase stepF _ 4 (0, 1) (0, 1)
    (by decide +kernel)
theorem b_5_3_17 : Covered iv54 BaseLeaf (vars54.drop 5) 3 (0, 17) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 17) (0, 17)
    (by decide +kernel)
theorem b_4_4_1 : Covered iv54 BaseLeaf (vars54.drop 4) 4 (0, 1) := by
  rw [drop54 4 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 1) (0, 17)
    (by decide +kernel) b_5_4_1 b_5_3_17
theorem b_4_3_9 : Covered iv54 BaseLeaf (vars54.drop 4) 3 (0, 9) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 9) (0, 9)
    (by decide +kernel)
theorem b_3_4_1 : Covered iv54 BaseLeaf (vars54.drop 3) 4 (0, 1) := by
  rw [drop54 3 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 1) (0, 9)
    (by decide +kernel) b_4_4_1 b_4_3_9
theorem b_3_3_5 : Covered iv54 BaseLeaf (vars54.drop 3) 3 (0, 5) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 5) (0, 5)
    (by decide +kernel)
theorem b_2_4_1 : Covered iv54 BaseLeaf (vars54.drop 2) 4 (0, 1) := by
  rw [drop54 2 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 1) (0, 5)
    (by decide +kernel) b_3_4_1 b_3_3_5
theorem b_2_3_3 : Covered iv54 BaseLeaf (vars54.drop 2) 3 (0, 3) :=
  covered_of_enum iv54 leafBase stepF _ 3 (0, 3) (0, 3)
    (by decide +kernel)
theorem b_1_4_1 : Covered iv54 BaseLeaf (vars54.drop 1) 4 (0, 1) := by
  rw [drop54 1 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 3 (0, 1) (0, 3)
    (by decide +kernel) b_2_4_1 b_2_3_3
theorem b_0_5_0 : Covered iv54 BaseLeaf (vars54.drop 0) 5 (0, 0) := by
  rw [drop54 0 (by decide +kernel)]
  exact covered_cons iv54 BaseLeaf _ _ 4 (0, 0) (0, 1)
    (by decide +kernel) b_1_5_0 b_1_4_1
theorem php54_rob5_base_compact : RobS (PHP 5 4) 5 ∅ :=
  php54_rob5_of_covered (by simpa using b_0_5_0)
end PHPBase

-- part: PHPCatMain
section PHPCatMain
open PEqualNP.ProofComplexity PEqualNP.Search
def catSpec : List ((ℕ × ℕ) × List ℕ) :=
  [((0, 917504), []),
   ((32768, 393216), []),
   ((0, 425984), []),
   ((458752, 32768), []),
   ((974848, 0), []),
   ((968704, 0), [51, 775, 20487, 278535, 393223, 2819, 53253, 917510, 880, 20592, 278640, 393328, 2864, 53328, 917600, 39680, 559872, 658176, 55552, 920064, 579584, 837632, 952320, 839680, 966656]),
   ((51200, 131072), [51, 775, 24583, 278535, 327687, 2819, 851973, 57350, 880, 24688, 278640, 327792, 2864, 852048, 57440, 43776, 559872, 592640, 854272, 59904, 583680, 837632, 886784, 843776, 901120]),
   ((2048, 147456), [12295, 327687, 45059, 851973, 12400, 327792, 45104, 852048, 44544, 790016, 47616, 855040, 571392, 886784, 634880, 888832]),
   ((0, 149504), [14080, 329472, 45824, 853248, 634880, 888832])]
theorem m_10_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 10) 5 (0, 0) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 5 (0, 0) (0, 0)
    (by decide +kernel)
theorem m_10_4_512 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 10) 4 (0, 512) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 512) (0, 512)
    (by decide +kernel)
theorem m_9_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 9) 5 (0, 0) := by
  rw [drop54c 9 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 512)
    (by decide +kernel) m_10_5_0 m_10_4_512
theorem m_9_4_256 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 9) 4 (0, 256) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 256) (0, 256)
    (by decide +kernel)
theorem m_8_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 5 (0, 0) := by
  rw [drop54c 8 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 256)
    (by decide +kernel) m_9_5_0 m_9_4_256
theorem m_8_4_128 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 4 (0, 128) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 128) (0, 128)
    (by decide +kernel)
theorem m_7_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 5 (0, 0) := by
  rw [drop54c 7 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 128)
    (by decide +kernel) m_8_5_0 m_8_4_128
theorem m_8_4_64 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 4 (0, 64) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 64) (0, 64)
    (by decide +kernel)
theorem m_8_3_192 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 3 (0, 192) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 192) (0, 192)
    (by decide +kernel)
theorem m_7_4_64 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 4 (0, 64) := by
  rw [drop54c 7 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 64) (0, 192)
    (by decide +kernel) m_8_4_64 m_8_3_192
theorem m_6_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 5 (0, 0) := by
  rw [drop54c 6 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 64)
    (by decide +kernel) m_7_5_0 m_7_4_64
theorem m_8_4_32 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 4 (0, 32) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 32) (0, 32)
    (by decide +kernel)
theorem m_8_3_160 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 3 (0, 160) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 160) (0, 160)
    (by decide +kernel)
theorem m_7_4_32 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 4 (0, 32) := by
  rw [drop54c 7 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 32) (0, 160)
    (by decide +kernel) m_8_4_32 m_8_3_160
theorem m_7_3_96 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 3 (0, 96) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 96) (0, 96)
    (by decide +kernel)
theorem m_6_4_32 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 4 (0, 32) := by
  rw [drop54c 6 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 32) (0, 96)
    (by decide +kernel) m_7_4_32 m_7_3_96
theorem m_5_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 5 (0, 0) := by
  rw [drop54c 5 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 32)
    (by decide +kernel) m_6_5_0 m_6_4_32
theorem m_8_4_16 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 4 (0, 16) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 16) (0, 16)
    (by decide +kernel)
theorem m_8_3_144 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 3 (0, 144) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 144) (0, 144)
    (by decide +kernel)
theorem m_7_4_16 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 4 (0, 16) := by
  rw [drop54c 7 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 16) (0, 144)
    (by decide +kernel) m_8_4_16 m_8_3_144
theorem m_7_3_80 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 3 (0, 80) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 80) (0, 80)
    (by decide +kernel)
theorem m_6_4_16 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 4 (0, 16) := by
  rw [drop54c 6 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 16) (0, 80)
    (by decide +kernel) m_7_4_16 m_7_3_80
theorem m_6_3_48 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 3 (0, 48) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 48) (0, 48)
    (by decide +kernel)
theorem m_5_4_16 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 4 (0, 16) := by
  rw [drop54c 5 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 16) (0, 48)
    (by decide +kernel) m_6_4_16 m_6_3_48
theorem m_4_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 4) 5 (0, 0) := by
  rw [drop54c 4 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 16)
    (by decide +kernel) m_5_5_0 m_5_4_16
theorem m_8_4_8 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 4 (0, 8) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 8) (0, 8)
    (by decide +kernel)
theorem m_8_3_136 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 3 (0, 136) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 136) (0, 136)
    (by decide +kernel)
theorem m_7_4_8 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 4 (0, 8) := by
  rw [drop54c 7 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 8) (0, 136)
    (by decide +kernel) m_8_4_8 m_8_3_136
theorem m_7_3_72 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 3 (0, 72) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 72) (0, 72)
    (by decide +kernel)
theorem m_6_4_8 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 4 (0, 8) := by
  rw [drop54c 6 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 8) (0, 72)
    (by decide +kernel) m_7_4_8 m_7_3_72
theorem m_6_3_40 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 3 (0, 40) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 40) (0, 40)
    (by decide +kernel)
theorem m_5_4_8 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 4 (0, 8) := by
  rw [drop54c 5 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 8) (0, 40)
    (by decide +kernel) m_6_4_8 m_6_3_40
theorem m_5_3_24 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 3 (0, 24) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 24) (0, 24)
    (by decide +kernel)
theorem m_4_4_8 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 4) 4 (0, 8) := by
  rw [drop54c 4 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 8) (0, 24)
    (by decide +kernel) m_5_4_8 m_5_3_24
theorem m_3_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 3) 5 (0, 0) := by
  rw [drop54c 3 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 8)
    (by decide +kernel) m_4_5_0 m_4_4_8
theorem m_8_4_4 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 4 (0, 4) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 4) (0, 4)
    (by decide +kernel)
theorem m_8_3_132 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 3 (0, 132) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 132) (0, 132)
    (by decide +kernel)
theorem m_7_4_4 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 4 (0, 4) := by
  rw [drop54c 7 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 4) (0, 132)
    (by decide +kernel) m_8_4_4 m_8_3_132
theorem m_7_3_68 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 3 (0, 68) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 68) (0, 68)
    (by decide +kernel)
theorem m_6_4_4 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 4 (0, 4) := by
  rw [drop54c 6 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 4) (0, 68)
    (by decide +kernel) m_7_4_4 m_7_3_68
theorem m_6_3_36 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 3 (0, 36) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 36) (0, 36)
    (by decide +kernel)
theorem m_5_4_4 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 4 (0, 4) := by
  rw [drop54c 5 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 4) (0, 36)
    (by decide +kernel) m_6_4_4 m_6_3_36
theorem m_5_3_20 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 3 (0, 20) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 20) (0, 20)
    (by decide +kernel)
theorem m_4_4_4 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 4) 4 (0, 4) := by
  rw [drop54c 4 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 4) (0, 20)
    (by decide +kernel) m_5_4_4 m_5_3_20
theorem m_4_3_12 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 4) 3 (0, 12) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 12) (0, 12)
    (by decide +kernel)
theorem m_3_4_4 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 3) 4 (0, 4) := by
  rw [drop54c 3 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 4) (0, 12)
    (by decide +kernel) m_4_4_4 m_4_3_12
theorem m_2_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 2) 5 (0, 0) := by
  rw [drop54c 2 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 4)
    (by decide +kernel) m_3_5_0 m_3_4_4
theorem m_8_4_2 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 4 (0, 2) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 2) (0, 2)
    (by decide +kernel)
theorem m_8_3_130 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 3 (0, 130) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 130) (0, 130)
    (by decide +kernel)
theorem m_7_4_2 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 4 (0, 2) := by
  rw [drop54c 7 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 2) (0, 130)
    (by decide +kernel) m_8_4_2 m_8_3_130
theorem m_7_3_66 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 3 (0, 66) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 66) (0, 66)
    (by decide +kernel)
theorem m_6_4_2 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 4 (0, 2) := by
  rw [drop54c 6 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 2) (0, 66)
    (by decide +kernel) m_7_4_2 m_7_3_66
theorem m_6_3_34 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 3 (0, 34) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 34) (0, 34)
    (by decide +kernel)
theorem m_5_4_2 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 4 (0, 2) := by
  rw [drop54c 5 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 2) (0, 34)
    (by decide +kernel) m_6_4_2 m_6_3_34
theorem m_5_3_18 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 3 (0, 18) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 18) (0, 18)
    (by decide +kernel)
theorem m_4_4_2 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 4) 4 (0, 2) := by
  rw [drop54c 4 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 2) (0, 18)
    (by decide +kernel) m_5_4_2 m_5_3_18
theorem m_4_3_10 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 4) 3 (0, 10) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 10) (0, 10)
    (by decide +kernel)
theorem m_3_4_2 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 3) 4 (0, 2) := by
  rw [drop54c 3 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 2) (0, 10)
    (by decide +kernel) m_4_4_2 m_4_3_10
theorem m_3_3_6 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 3) 3 (0, 6) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 6) (0, 6)
    (by decide +kernel)
theorem m_2_4_2 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 2) 4 (0, 2) := by
  rw [drop54c 2 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 2) (0, 6)
    (by decide +kernel) m_3_4_2 m_3_3_6
theorem m_1_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 1) 5 (0, 0) := by
  rw [drop54c 1 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 2)
    (by decide +kernel) m_2_5_0 m_2_4_2
theorem m_8_4_1 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 4 (0, 1) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 4 (0, 1) (0, 1)
    (by decide +kernel)
theorem m_8_3_129 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 8) 3 (0, 129) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 129) (0, 129)
    (by decide +kernel)
theorem m_7_4_1 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 4 (0, 1) := by
  rw [drop54c 7 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 1) (0, 129)
    (by decide +kernel) m_8_4_1 m_8_3_129
theorem m_7_3_65 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 7) 3 (0, 65) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 65) (0, 65)
    (by decide +kernel)
theorem m_6_4_1 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 4 (0, 1) := by
  rw [drop54c 6 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 1) (0, 65)
    (by decide +kernel) m_7_4_1 m_7_3_65
theorem m_6_3_33 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 6) 3 (0, 33) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 33) (0, 33)
    (by decide +kernel)
theorem m_5_4_1 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 4 (0, 1) := by
  rw [drop54c 5 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 1) (0, 33)
    (by decide +kernel) m_6_4_1 m_6_3_33
theorem m_5_3_17 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 5) 3 (0, 17) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 17) (0, 17)
    (by decide +kernel)
theorem m_4_4_1 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 4) 4 (0, 1) := by
  rw [drop54c 4 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 1) (0, 17)
    (by decide +kernel) m_5_4_1 m_5_3_17
theorem m_4_3_9 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 4) 3 (0, 9) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 9) (0, 9)
    (by decide +kernel)
theorem m_3_4_1 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 3) 4 (0, 1) := by
  rw [drop54c 3 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 1) (0, 9)
    (by decide +kernel) m_4_4_1 m_4_3_9
theorem m_3_3_5 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 3) 3 (0, 5) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 5) (0, 5)
    (by decide +kernel)
theorem m_2_4_1 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 2) 4 (0, 1) := by
  rw [drop54c 2 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 1) (0, 5)
    (by decide +kernel) m_3_4_1 m_3_3_5
theorem m_2_3_3 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 2) 3 (0, 3) :=
  covered_of_enum iv54 (leafCat catSpec) stepF _ 3 (0, 3) (0, 3)
    (by decide +kernel)
theorem m_1_4_1 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 1) 4 (0, 1) := by
  rw [drop54c 1 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 3 (0, 1) (0, 3)
    (by decide +kernel) m_2_4_1 m_2_3_3
theorem m_0_5_0 : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) (vars54.drop 0) 5 (0, 0) := by
  rw [drop54c 0 (by decide +kernel)]
  exact covered_cons iv54 _ _ _ 4 (0, 0) (0, 1)
    (by decide +kernel) m_1_5_0 m_1_4_1
theorem cat_cov : Covered iv54 (fun M => ∃ H, leafCat catSpec M H = true) vars54 5 (0, 0) := by simpa using m_0_5_0
theorem esc_L1 : (escAllB iv54 (leafE (0, 917504)) (stepX (0, 917504)) vars54 5
      ([].map coreOfMask)) = true := by decide +kernel
theorem rob5_L1 : RobS (insert ({((4,1),false),((4,2),false),((4,3),false)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((4,1),false),((4,2),false),((4,3),false)] (by decide +kernel) (by simp)
    (0, 917504) (by decide +kernel) [] (by decide +kernel)
    (by decide +kernel) cat_cov esc_L1
theorem esc_D2 : (escAllB iv54 (leafE (32768, 393216)) (stepX (32768, 393216)) vars54 5
      ([].map coreOfMask)) = true := by decide +kernel
theorem rob5_D2 : RobS (insert ({((3,3),true),((4,1),false),((4,2),false)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((3,3),true),((4,1),false),((4,2),false)] (by decide +kernel) (by simp)
    (32768, 393216) (by decide +kernel) [] (by decide +kernel)
    (by decide +kernel) cat_cov esc_D2
theorem esc_D3 : (escAllB iv54 (leafE (0, 425984)) (stepX (0, 425984)) vars54 5
      ([].map coreOfMask)) = true := by decide +kernel
theorem rob5_D3 : RobS (insert ({((3,3),false),((4,1),false),((4,2),false)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((3,3),false),((4,1),false),((4,2),false)] (by decide +kernel) (by simp)
    (0, 425984) (by decide +kernel) [] (by decide +kernel)
    (by decide +kernel) cat_cov esc_D3
theorem esc_D4 : (escAllB iv54 (leafE (458752, 32768)) (stepX (458752, 32768)) vars54 5
      ([].map coreOfMask)) = true := by decide +kernel
theorem rob5_D4 : RobS (insert ({((3,3),false),((4,0),true),((4,1),true),((4,2),true)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((3,3),false),((4,0),true),((4,1),true),((4,2),true)] (by decide +kernel) (by simp)
    (458752, 32768) (by decide +kernel) [] (by decide +kernel)
    (by decide +kernel) cat_cov esc_D4
theorem esc_D5 : (escAllB iv54 (leafE (974848, 0)) (stepX (974848, 0)) vars54 5
      ([].map coreOfMask)) = true := by decide +kernel
theorem rob5_D5 : RobS (insert ({((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)] (by decide +kernel) (by simp)
    (974848, 0) (by decide +kernel) [] (by decide +kernel)
    (by decide +kernel) cat_cov esc_D5
theorem esc_D6 : (escAllB iv54 (leafE (968704, 0)) (stepX (968704, 0)) vars54 5
      ([51, 775, 20487, 278535, 393223, 2819, 53253, 917510, 880, 20592, 278640, 393328, 2864, 53328, 917600, 39680, 559872, 658176, 55552, 920064, 579584, 837632, 952320, 839680, 966656].map coreOfMask)) = true := by decide +kernel
theorem rob5_D6 : RobS (insert ({((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)] (by decide +kernel) (by simp)
    (968704, 0) (by decide +kernel) [51, 775, 20487, 278535, 393223, 2819, 53253, 917510, 880, 20592, 278640, 393328, 2864, 53328, 917600, 39680, 559872, 658176, 55552, 920064, 579584, 837632, 952320, 839680, 966656] (by decide +kernel)
    (by decide +kernel) cat_cov esc_D6
theorem esc_D7 : (escAllB iv54 (leafE (51200, 131072)) (stepX (51200, 131072)) vars54 5
      ([51, 775, 24583, 278535, 327687, 2819, 851973, 57350, 880, 24688, 278640, 327792, 2864, 852048, 57440, 43776, 559872, 592640, 854272, 59904, 583680, 837632, 886784, 843776, 901120].map coreOfMask)) = true := by decide +kernel
theorem rob5_D7 : RobS (insert ({((2,3),true),((3,2),true),((3,3),true),((4,1),false)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((2,3),true),((3,2),true),((3,3),true),((4,1),false)] (by decide +kernel) (by simp)
    (51200, 131072) (by decide +kernel) [51, 775, 24583, 278535, 327687, 2819, 851973, 57350, 880, 24688, 278640, 327792, 2864, 852048, 57440, 43776, 559872, 592640, 854272, 59904, 583680, 837632, 886784, 843776, 901120] (by decide +kernel)
    (by decide +kernel) cat_cov esc_D7
theorem esc_D8 : (escAllB iv54 (leafE (2048, 147456)) (stepX (2048, 147456)) vars54 5
      ([12295, 327687, 45059, 851973, 12400, 327792, 45104, 852048, 44544, 790016, 47616, 855040, 571392, 886784, 634880, 888832].map coreOfMask)) = true := by decide +kernel
theorem rob5_D8 : RobS (insert ({((2,3),true),((3,2),false),((4,1),false)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((2,3),true),((3,2),false),((4,1),false)] (by decide +kernel) (by simp)
    (2048, 147456) (by decide +kernel) [12295, 327687, 45059, 851973, 12400, 327792, 45104, 852048, 44544, 790016, 47616, 855040, 571392, 886784, 634880, 888832] (by decide +kernel)
    (by decide +kernel) cat_cov esc_D8
theorem esc_D9 : (escAllB iv54 (leafE (0, 149504)) (stepX (0, 149504)) vars54 5
      ([14080, 329472, 45824, 853248, 634880, 888832].map coreOfMask)) = true := by decide +kernel
theorem rob5_D9 : RobS (insert ({((2,3),false),((3,2),false),((4,1),false)} : Clause (Fin 5 × Fin 4)) (PHP 5 4)) 5 ∅ :=
  rob5_cat catSpec _ [((2,3),false),((3,2),false),((4,1),false)] (by decide +kernel) (by simp)
    (0, 149504) (by decide +kernel) [14080, 329472, 45824, 853248, 634880, 888832] (by decide +kernel)
    (by decide +kernel) cat_cov esc_D9
def remainingReps : Finset (Clause (Fin 5 × Fin 4)) := {{((3,3),true),((4,1),false),((4,2),false)},{((3,3),false),((4,1),false),((4,2),false)},{((3,3),false),((4,0),true),((4,1),true),((4,2),true)},{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),false)},{((2,3),true),((3,2),false),((4,1),false)},{((2,3),false),((3,2),false),((4,1),false)}}
theorem remaining_roots_compact : ∀ C ∈ remainingReps, RobS (insert C (PHP 5 4)) 5 ∅ := by
  intro C member
  simp only [remainingReps, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rob5_D2
  · exact rob5_D3
  · exact rob5_D4
  · exact rob5_D5
  · exact rob5_D6
  · exact rob5_D7
  · exact rob5_D8
  · exact rob5_D9
def learnedFirst : Clause (Fin 5 × Fin 4) := {((4,1),false),((4,2),false),((4,3),false)}
theorem learned_first_compact : RobS (insert learnedFirst (PHP 5 4)) 5 ∅ := rob5_L1
end PHPCatMain

-- part: CovGeneric
section CovGeneric
open PEqualNP.ProofComplexity PEqualNP.Search
def nth? {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => nth? l i
theorem nth?_mem {α : Type} : ∀ {l : List α} {i : ℕ} {a : α}, nth? l i = some a → a ∈ l
  | [], _, _, h => by cases h
  | b :: l, 0, a, h => by cases h; exact List.mem_cons_self
  | b :: l, i + 1, a, h => List.mem_cons_of_mem _ (nth?_mem (l := l) (i := i) h)
def pmA : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | t :: ts, m, acc =>
    bif Nat.beq m 0 then acc
    else pmA ts (Nat.shiftRight m 1)
      (bif Nat.beq (Nat.land m 1) 0 then acc else Nat.lor acc (Nat.shiftLeft 1 t))
def unpack (n k : ℕ) : ℕ × ℕ × ℕ :=
  (Nat.land k (Nat.shiftLeft 1 n - 1), Nat.land (Nat.shiftRight k n) (Nat.shiftLeft 1 n - 1),
    Nat.shiftRight k (2 * n))
def eqS (a b : ℕ × ℕ × ℕ) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2
abbrev CovSpec : Type :=
  ℕ × ℕ × ℕ × ℕ × (ℕ → Option (List ℕ)) × List (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ → Bool) ×
    List (List ℕ)
def CovSpec.n (sp : CovSpec) : ℕ := sp.1
def CovSpec.SR (sp : CovSpec) : ℕ := sp.2.1
def CovSpec.TR (sp : CovSpec) : ℕ := sp.2.2.1
def CovSpec.CR (sp : CovSpec) : ℕ := sp.2.2.2.1
def CovSpec.sym (sp : CovSpec) : ℕ → Option (List ℕ) := sp.2.2.2.2.1
def CovSpec.catM (sp : CovSpec) : List (ℕ × ℕ) := sp.2.2.2.2.2.1
def CovSpec.GLm (sp : CovSpec) : List (ℕ × ℕ) := sp.2.2.2.2.2.2.1
def CovSpec.leafB (sp : CovSpec) : ℕ × ℕ → Bool := sp.2.2.2.2.2.2.2.1
def CovSpec.tbl (sp : CovSpec) : List (List ℕ) := sp.2.2.2.2.2.2.2.2
def CovSpec.lookT (sp : CovSpec) (i : ℕ) : Option ℕ :=
  match nth? sp.tbl (Nat.div i 32) with
  | none => none
  | some b => nth? b (Nat.mod i 32)
def actS (tgt : List ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (pmA tgt s.1 0, pmA tgt s.2.1 0, pmA tgt s.2.2 0)
namespace CovSpec
variable (sp : CovSpec)
def stepU (t : ℕ) (U : ℕ × ℕ) : Option (ℕ × ℕ) :=
  match nth? sp.GLm (Nat.div t 64) with
  | none => none
  | some c =>
    bif Nat.testBit t 5 then
      bif Nat.testBit c.1 (Nat.mod t 32) && bsub (freeM c.1 (Nat.shiftLeft 1 (Nat.mod t 32))) U.2 &&
          bsub c.2 U.1
      then some (Nat.lor U.1 (Nat.shiftLeft 1 (Nat.mod t 32)), U.2) else none
    else
      bif Nat.testBit c.2 (Nat.mod t 32) && bsub c.1 U.2 &&
          bsub (freeM c.2 (Nat.shiftLeft 1 (Nat.mod t 32))) U.1
      then some (U.1, Nat.lor U.2 (Nat.shiftLeft 1 (Nat.mod t 32))) else none
def runTr : ℕ → ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, x, U => bif Nat.beq x 0 then some U else none
  | f + 1, x, U => bif Nat.beq x 0 then some U else
      match sp.stepU (Nat.mod x 4096 - 1) U with
      | none => none
      | some U' => runTr f (Nat.div x 4096) U'
def redB (s : ℕ × ℕ × ℕ) (x : ℕ) : Bool :=
  bif Nat.testBit x 5 then
    bif Nat.blt (Nat.mod x 32) sp.n && Nat.testBit s.1 (Nat.mod x 32) then
      match sp.runTr 16 (Nat.div x 64) (s.2.1, freeM s.1 (Nat.shiftLeft 1 (Nat.mod x 32))) with
      | some U => Nat.testBit U.2 (Nat.mod x 32)
      | none => false
    else false
  else
    bif Nat.blt (Nat.mod x 32) sp.n && Nat.testBit s.2.1 (Nat.mod x 32) then
      match sp.runTr 16 (Nat.div x 64) (freeM s.2.1 (Nat.shiftLeft 1 (Nat.mod x 32)), s.1) with
      | some U => Nat.testBit U.1 (Nat.mod x 32)
      | none => false
    else false
def subB (s : ℕ × ℕ × ℕ) (x : ℕ) : Bool :=
  match nth? sp.catM (Nat.mod x sp.CR) with
  | none => false
  | some m =>
    match sp.sym (Nat.div x sp.CR) with
    | none => false
    | some tgt => bsub (pmA tgt m.1 0) s.1 && bsub (pmA tgt m.2 0) s.2.1
def leafOK (s : ℕ × ℕ × ℕ) : Bool := Nat.beq s.2.2 0 && sp.leafB (s.1, s.2.1)
def edgeOf (fl : Bool) (x : ℕ) : (ℕ × Option ℕ) × ℕ :=
  bif fl then ((Nat.mod x sp.SR, some (Nat.mod (Nat.div x sp.SR) sp.TR)), Nat.div (Nat.div x sp.SR) sp.TR)
  else ((Nat.mod x sp.SR, none), Nat.div x sp.SR)
def edgeC (rec : ℕ × ℕ × ℕ → List ℕ → Option (List ℕ)) (j : ℕ) (e : ℕ × Option ℕ)
    (s : ℕ × ℕ × ℕ) (rs : List ℕ) : Option (List ℕ) :=
  match sp.sym e.1 with
  | none => none
  | some tgt =>
    match e.2 with
    | none => rec (actS tgt s) rs
    | some i =>
      bif Nat.blt i j then
        match sp.lookT i with
        | some k => bif eqS (unpack sp.n k) (actS tgt s) then some rs else none
        | none => none
      else none
def chk : ℕ → ℕ → ℕ × ℕ × ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => none
  | f + 1, j, s, r :: rs =>
    bif Nat.beq (Nat.mod r 4) 0 then
      bif Nat.blt (Nat.mod (Nat.div r 4) 32) sp.n then
        match sp.edgeC (chk f j) j (sp.edgeOf (Nat.testBit (Nat.div r 128) 0) (Nat.div r 1024)).1
            (s.1, s.2.1, freeM s.2.2 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32))) rs with
        | none => none
        | some rs1 =>
          match sp.edgeC (chk f j) j (sp.edgeOf (Nat.testBit (Nat.div r 128) 1)
              (sp.edgeOf (Nat.testBit (Nat.div r 128) 0) (Nat.div r 1024)).2).1
              (s.1, Nat.lor s.2.1 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32)),
                freeM s.2.2 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32))) rs1 with
          | none => none
          | some rs2 =>
            sp.edgeC (chk f j) j (sp.edgeOf (Nat.testBit (Nat.div r 128) 2)
              (sp.edgeOf (Nat.testBit (Nat.div r 128) 1)
                (sp.edgeOf (Nat.testBit (Nat.div r 128) 0) (Nat.div r 1024)).2).2).1
              (Nat.lor s.1 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32)), s.2.1,
                freeM s.2.2 (Nat.shiftLeft 1 (Nat.mod (Nat.div r 4) 32))) rs2
      else none
    else bif Nat.beq (Nat.mod r 4) 1 then (bif sp.subB s (Nat.div r 4) then some rs else none)
    else bif Nat.beq (Nat.mod r 4) 2 then (bif sp.redB s (Nat.div r 4) then some rs else none)
    else bif sp.leafOK s then some rs else none
def chkSeg (F : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, rs => rs.isEmpty
  | c + 1, j, rs =>
    match sp.lookT j with
    | none => false
    | some k =>
      match sp.chk F j (unpack sp.n k) rs with
      | none => false
      | some rs' => chkSeg F c (j + 1) rs'
end CovSpec
section CovSound
variable {W : Type} [DecidableEq W]
def remL (iv : W → ℕ) (L0 : List W) (R : ℕ) : List W := L0.filter (fun v => R.testBit (iv v))
def decC (iv : W → ℕ) (L0 : List W) (M : ℕ × ℕ) : Clause W :=
  ((L0.map (fun v => (v, true)) ++ L0.map (fun v => (v, false))).filter
    (fun l => (bif l.2 then M.1 else M.2).testBit (iv l.1))).toFinset
def SemS (G Cat : Set (Clause W)) (iv : W → ℕ) (L0 : List W) (s : ℕ × ℕ × ℕ) : Prop :=
  RUPResearch.CatalogCoverage.Sem G Cat (remL iv L0 s.2.2) (decC iv L0 (s.1, s.2.1))
def CovOK (sp : CovSpec) (G Cat : Set (Clause W)) (iv : W → ℕ) (L0 : List W) : Prop :=
  (∀ v, v ∈ L0) ∧ Function.Injective iv ∧ (∀ v, iv v < sp.n) ∧ (∀ i < sp.n, ∃ v, iv v = i) ∧
  (∀ c tgt, sp.sym c = some tgt → tgt.length = sp.n ∧ ∃ e : Equiv.Perm W,
    L_meta_9208.Renaming.formula e G = G ∧
    (∀ M ∈ Cat, L_meta_9208.Renaming.clause e M ∈ Cat ∧
      L_meta_9208.Renaming.clause e.symm M ∈ Cat) ∧
    ∀ v, tgt.getD (iv v) 0 = iv (e v)) ∧
  (∀ m ∈ sp.catM, decC iv L0 m ∈ Cat) ∧
  (∀ c ∈ sp.GLm, ∃ D ∈ G, ∀ l, l ∈ D ↔ l ∈ denP iv c) ∧
  (∀ A, sp.leafB A = true → ¬ IsRUP G (decC iv L0 A))
section CovOKParts
variable {sp : CovSpec} {G Cat : Set (Clause W)} {iv : W → ℕ} {L0 : List W}
theorem CovOK.hL0 (ok : CovOK sp G Cat iv L0) : ∀ v, v ∈ L0 := ok.1
theorem CovOK.hinj (ok : CovOK sp G Cat iv L0) : Function.Injective iv := ok.2.1
theorem CovOK.hlt (ok : CovOK sp G Cat iv L0) : ∀ v, iv v < sp.n := ok.2.2.1
theorem CovOK.hsurj (ok : CovOK sp G Cat iv L0) : ∀ i < sp.n, ∃ v, iv v = i := ok.2.2.2.1
theorem CovOK.hsym (ok : CovOK sp G Cat iv L0) :
    ∀ c tgt, sp.sym c = some tgt → tgt.length = sp.n ∧ ∃ e : Equiv.Perm W,
      L_meta_9208.Renaming.formula e G = G ∧
      (∀ M ∈ Cat, L_meta_9208.Renaming.clause e M ∈ Cat ∧
        L_meta_9208.Renaming.clause e.symm M ∈ Cat) ∧
      ∀ v, tgt.getD (iv v) 0 = iv (e v) := ok.2.2.2.2.1
theorem CovOK.hcat (ok : CovOK sp G Cat iv L0) : ∀ m ∈ sp.catM, decC iv L0 m ∈ Cat :=
  ok.2.2.2.2.2.1
theorem CovOK.hGL (ok : CovOK sp G Cat iv L0) : ∀ c ∈ sp.GLm, ∃ D ∈ G, ∀ l, l ∈ D ↔ l ∈ denP iv c :=
  ok.2.2.2.2.2.2.1
theorem CovOK.hleaf (ok : CovOK sp G Cat iv L0) :
    ∀ A, sp.leafB A = true → ¬ IsRUP G (decC iv L0 A) := ok.2.2.2.2.2.2.2
end CovOKParts
theorem mem_decC (iv : W → ℕ) {L0 : List W} (hL0 : ∀ v, v ∈ L0) (M : ℕ × ℕ) (l : Literal W) :
    l ∈ decC iv L0 M ↔ (bif l.2 then M.1 else M.2).testBit (iv l.1) = true := by
  rcases l with ⟨v, b⟩
  simp only [decC, List.mem_toFinset, List.mem_filter, List.mem_append, List.mem_map]
  cases b <;> simp [hL0]
theorem mem_remL (iv : W → ℕ) {L0 : List W} (hL0 : ∀ v, v ∈ L0) (R : ℕ) (v : W) :
    v ∈ remL iv L0 R ↔ R.testBit (iv v) = true := by
  simp [remL, hL0]
theorem bitAt_iff (b i : ℕ) : (Nat.shiftLeft 1 b).testBit i = true ↔ b = i := by
  rw [shl_eq, Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
theorem cond_bit (c : Bool) (acc t q : ℕ) :
    (bif c then Nat.lor acc (Nat.shiftLeft 1 t) else acc).testBit q = true ↔
      acc.testBit q = true ∨ (c = true ∧ t = q) := by
  cases c
  · simp
  · simp only [Bool.cond_true, lor_eq, Nat.testBit_or, Bool.or_eq_true, bitAt_iff, true_and]
theorem bit0_beq (m : ℕ) : Nat.beq (Nat.land m 1) 0 = !m.testBit 0 := by
  rw [land_eq, Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> rfl
theorem pmA_testBit : ∀ (tgt : List ℕ) (m acc q : ℕ),
    (pmA tgt m acc).testBit q = true ↔
      acc.testBit q = true ∨ ∃ i < tgt.length, m.testBit i = true ∧ tgt.getD i 0 = q
  | [], m, acc, q => by simp [pmA]
  | t :: ts, m, acc, q => by
    rw [pmA]
    cases hm : Nat.beq m 0
    swap
    · have := Nat.eq_of_beq_eq_true hm
      subst this
      simp
    rw [Bool.cond_false, pmA_testBit ts, bit0_beq, Bool.cond_not, cond_bit]
    simp only [shr_eq, Nat.testBit_shiftRight]
    constructor
    · rintro ((h | ⟨h0, rfl⟩) | ⟨i, hi, hb, he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, by simp, h0, rfl⟩
      · refine Or.inr ⟨i + 1, by simp; omega, by rwa [Nat.add_comm], by simpa using he⟩
    · rintro (h | ⟨i, hi, hb, he⟩)
      · exact Or.inl (Or.inl h)
      · cases i with
        | zero => exact Or.inl (Or.inr ⟨hb, by simpa using he⟩)
        | succ i =>
          refine Or.inr ⟨i, by simp at hi; omega, by rwa [Nat.add_comm], by simpa using he⟩
theorem pm_iv (iv : W → ℕ) (n : ℕ) (hinj : Function.Injective iv) (hlt : ∀ v, iv v < n)
    (hsurj : ∀ i < n, ∃ v, iv v = i) (e : Equiv.Perm W) (tgt : List ℕ) (hlen : tgt.length = n)
    (htgt : ∀ v, tgt.getD (iv v) 0 = iv (e v)) (m : ℕ) (w : W) :
    (pmA tgt m 0).testBit (iv w) = true ↔ m.testBit (iv (e.symm w)) = true := by
  rw [pmA_testBit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨i, hi, hb, he⟩
    obtain ⟨v, rfl⟩ := hsurj i (hlen ▸ hi)
    rw [htgt] at he
    have : e v = w := hinj he
    rw [← this, Equiv.symm_apply_apply]
    exact hb
  · intro h
    exact ⟨iv (e.symm w), hlen ▸ hlt _, h, by rw [htgt, Equiv.apply_symm_apply]⟩
theorem mem_clause_iff (e : Equiv.Perm W) (A : Clause W) (l : Literal W) :
    l ∈ L_meta_9208.Renaming.clause e A ↔ (e.symm l.1, l.2) ∈ A := by
  have h := L_meta_9208.Renaming.mem_clause e A (e.symm l.1, l.2)
  have hl : L_meta_9208.Renaming.literal e (e.symm l.1, l.2) = l := by
    simp [L_meta_9208.Renaming.literal]
  rw [hl] at h
  exact h
theorem sem_sub {G Cat : Set (Clause W)} {R T : List W} {A : Clause W} (h : ∀ x ∈ R, x ∈ T)
    (hs : RUPResearch.CatalogCoverage.Sem G Cat T A) : RUPResearch.CatalogCoverage.Sem G Cat R A := by
  intro C region normalized minimal
  exact hs C ⟨region.1, fun l hl => (region.2 l hl).imp id (h _)⟩ normalized minimal
theorem denP_swap (iv : W → ℕ) {L0 : List W} (hL0 : ∀ v, v ∈ L0) (M : ℕ × ℕ) :
    denP iv (M.2, M.1) = negLit '' (↑(decC iv L0 M) : Set (Literal W)) := by
  ext ⟨w, b⟩
  constructor
  · intro h
    refine ⟨(w, !b), ?_, by simp [negLit]⟩
    rw [Finset.mem_coe, mem_decC iv hL0]
    cases b <;> exact h
  · rintro ⟨⟨u, c⟩, hm, he⟩
    rw [Finset.mem_coe, mem_decC iv hL0] at hm
    simp only [negLit, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases c <;> exact hm
theorem not_rup_of_rob0 {G : Set (Clause W)} {C : Clause W}
    (h : RobS G 0 (negLit '' (↑C : Set (Literal W)))) : ¬ IsRUP G C := by
  obtain ⟨U, hS, hC, hK, -⟩ := h
  have shield : ∀ l, UPForces G (negLit '' (↑C : Set (Literal W))) l → l ∈ U := by
    intro l hl
    induction hl with
    | hyp h => exact hS h
    | unit hD hl _ ih => exact hC _ hD _ hl (fun l' hl' hne => ih l' hl' hne)
  rintro ⟨D, hD, hall⟩
  obtain ⟨l, hl, hn⟩ := hK D hD
  exact hn (shield _ (hall l hl))
variable {sp : CovSpec} {G Cat : Set (Clause W)} {iv : W → ℕ} {L0 : List W}
theorem decC_act (ok : CovOK sp G Cat iv L0) {e : Equiv.Perm W} {tgt : List ℕ}
    (hlen : tgt.length = sp.n) (htgt : ∀ v, tgt.getD (iv v) 0 = iv (e v)) (M : ℕ × ℕ) :
    decC iv L0 (pmA tgt M.1 0, pmA tgt M.2 0) = L_meta_9208.Renaming.clause e (decC iv L0 M) := by
  ext ⟨w, b⟩
  rw [mem_clause_iff, mem_decC iv ok.hL0, mem_decC iv ok.hL0]
  cases b
  · exact pm_iv iv sp.n ok.hinj ok.hlt ok.hsurj e tgt hlen htgt M.2 w
  · exact pm_iv iv sp.n ok.hinj ok.hlt ok.hsurj e tgt hlen htgt M.1 w
theorem remL_act (ok : CovOK sp G Cat iv L0) {e : Equiv.Perm W} {tgt : List ℕ}
    (hlen : tgt.length = sp.n) (htgt : ∀ v, tgt.getD (iv v) 0 = iv (e v)) (R : ℕ) :
    ((remL iv L0 R).map e).toFinset = (remL iv L0 (pmA tgt R 0)).toFinset := by
  ext w
  simp only [List.mem_toFinset, List.mem_map, mem_remL iv ok.hL0,
    pm_iv iv sp.n ok.hinj ok.hlt ok.hsurj e tgt hlen htgt]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hv
  · intro h
    exact ⟨e.symm w, h, Equiv.apply_symm_apply e w⟩
theorem sem_edge (ok : CovOK sp G Cat iv L0) {c : ℕ} {tgt : List ℕ} (h : sp.sym c = some tgt)
    (s : ℕ × ℕ × ℕ) (child : SemS G Cat iv L0 (actS tgt s)) : SemS G Cat iv L0 s := by
  obtain ⟨hlen, e, hG, hC, htgt⟩ := ok.hsym c tgt h
  exact RUPResearch.CatalogCoverage.sem_rename e hG (fun M hM => (hC M hM).2)
    (decC_act ok hlen htgt (s.1, s.2.1)).symm (remL_act ok hlen htgt s.2.2) child
theorem decC_insP (ok : CovOK sp G Cat iv L0) (P N : ℕ) (v : W) :
    decC iv L0 (Nat.lor P (Nat.shiftLeft 1 (iv v)), N) = insert (v, true) (decC iv L0 (P, N)) := by
  ext ⟨w, b⟩
  rw [Finset.mem_insert, mem_decC iv ok.hL0, mem_decC iv ok.hL0]
  cases b
  · simp
  · simp only [Bool.cond_true, lor_eq, Nat.testBit_or, Bool.or_eq_true, bitAt_iff, Prod.mk.injEq,
      and_true]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (ok.hinj h).symm
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h
theorem decC_insN (ok : CovOK sp G Cat iv L0) (P N : ℕ) (v : W) :
    decC iv L0 (P, Nat.lor N (Nat.shiftLeft 1 (iv v))) = insert (v, false) (decC iv L0 (P, N)) := by
  ext ⟨w, b⟩
  rw [Finset.mem_insert, mem_decC iv ok.hL0, mem_decC iv ok.hL0]
  cases b
  · simp only [Bool.cond_false, lor_eq, Nat.testBit_or, Bool.or_eq_true, bitAt_iff, Prod.mk.injEq,
      and_true]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (ok.hinj h).symm
    · rintro (rfl | h)
      · exact Or.inr rfl
      · exact Or.inl h
  · simp
theorem remL_split (ok : CovOK sp G Cat iv L0) (R : ℕ) (v : W) :
    ∀ x ∈ remL iv L0 R, x ∈ v :: remL iv L0 (freeM R (Nat.shiftLeft 1 (iv v))) := by
  intro x hx
  rw [mem_remL iv ok.hL0] at hx
  by_cases h : x = v
  · exact h ▸ List.mem_cons_self
  · apply List.mem_cons_of_mem
    rw [mem_remL iv ok.hL0, freeM_testBit, hx, Bool.true_and, Bool.not_eq_true']
    cases hb : (Nat.shiftLeft 1 (iv v)).testBit (iv x)
    · rfl
    · exact absurd (ok.hinj ((bitAt_iff _ _).mp hb)).symm h
theorem sem_splitM (ok : CovOK sp G Cat iv L0) (s : ℕ × ℕ × ℕ) (v : W)
    (h0 : SemS G Cat iv L0 (s.1, s.2.1, freeM s.2.2 (Nat.shiftLeft 1 (iv v))))
    (hN : SemS G Cat iv L0 (s.1, Nat.lor s.2.1 (Nat.shiftLeft 1 (iv v)),
      freeM s.2.2 (Nat.shiftLeft 1 (iv v))))
    (hP : SemS G Cat iv L0 (Nat.lor s.1 (Nat.shiftLeft 1 (iv v)), s.2.1,
      freeM s.2.2 (Nat.shiftLeft 1 (iv v)))) :
    SemS G Cat iv L0 s := by
  unfold SemS at *
  apply sem_sub (remL_split ok s.2.2 v)
  apply RUPResearch.CatalogCoverage.sem_split h0
  · rw [← decC_insN ok]; exact hN
  · rw [← decC_insP ok]; exact hP
theorem sem_subM (ok : CovOK sp G Cat iv L0) (s : ℕ × ℕ × ℕ) (x : ℕ) (h : sp.subB s x = true) :
    SemS G Cat iv L0 s := by
  unfold CovSpec.subB at h
  split at h
  · cases h
  · rename_i m hm
    split at h
    · cases h
    · rename_i tgt ht
      simp only [Bool.and_eq_true] at h
      obtain ⟨hlen, e, -, hC, htgt⟩ := ok.hsym _ tgt ht
      unfold SemS
      apply RUPResearch.CatalogCoverage.sem_subhit
        (M := decC iv L0 (pmA tgt m.1 0, pmA tgt m.2 0))
      · rw [decC_act ok hlen htgt]
        exact (hC _ (ok.hcat m (nth?_mem hm))).1
      · intro l hl
        rcases l with ⟨w, b⟩
        rw [mem_decC iv ok.hL0] at hl ⊢
        cases b
        · exact bsub_sound h.2 _ hl
        · exact bsub_sound h.1 _ hl
theorem stepU_sound (ok : CovOK sp G Cat iv L0) {X : Set (Literal W)} {t : ℕ} {U U' : ℕ × ℕ}
    (h : sp.stepU t U = some U') (hU : ∀ x ∈ denP iv U, UPForces G X x) :
    ∀ x ∈ denP iv U', UPForces G X x := by
  unfold CovSpec.stepU at h
  split at h
  · cases h
  · rename_i c hc
    obtain ⟨D, hD, hDc⟩ := ok.hGL c (nth?_mem hc)
    have negm : ∀ u (sb : Bool), (bif !sb then U.1 else U.2).testBit (iv u) = true →
        UPForces G X (negLit (u, sb)) := fun u sb hb => hU _ hb
    cases hs : Nat.testBit t 5
    · simp only [hs, Bool.cond_false] at h
      cases hcond : (Nat.testBit c.2 (Nat.mod t 32) && bsub c.1 U.2 &&
          bsub (freeM c.2 (Nat.shiftLeft 1 (Nat.mod t 32))) U.1)
      · simp only [hcond, Bool.cond_false] at h; cases h
      · simp only [hcond, Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hl, h1⟩, h2⟩ := hcond
        rintro ⟨w, b⟩ hx
        cases b
        · simp only [denP, Set.mem_ofPred_eq, Bool.cond_false, lor_eq, Nat.testBit_or,
            Bool.or_eq_true, bitAt_iff] at hx
          rcases hx with hx | hx
          · exact hU _ hx
          · apply UPForces.unit hD ((hDc _).mpr (by simp only [denP, Set.mem_ofPred_eq, Bool.cond_false]; rw [← hx]; exact hl))
            rintro ⟨u, sb⟩ hu hne
            have hu' := (hDc _).mp hu
            cases sb
            · simp only [denP, Set.mem_ofPred_eq, Bool.cond_false] at hu'
              apply negm u false
              simp only [Bool.not_false, Bool.cond_true]
              apply bsub_sound h2
              rw [freeM_testBit, hu', Bool.true_and, Bool.not_eq_true']
              cases hb : (Nat.shiftLeft 1 (Nat.mod t 32)).testBit (iv u)
              · rfl
              · exact (hne (by rw [ok.hinj (((bitAt_iff _ _).mp hb).symm.trans hx)])).elim
            · simp only [denP, Set.mem_ofPred_eq, Bool.cond_true] at hu'
              exact negm u true (by simpa using bsub_sound h1 _ hu')
        · simp only [denP, Set.mem_ofPred_eq, Bool.cond_true] at hx
          exact hU _ hx
    · simp only [hs, Bool.cond_true] at h
      cases hcond : (Nat.testBit c.1 (Nat.mod t 32) &&
          bsub (freeM c.1 (Nat.shiftLeft 1 (Nat.mod t 32))) U.2 && bsub c.2 U.1)
      · simp only [hcond, Bool.cond_false] at h; cases h
      · simp only [hcond, Bool.cond_true, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hl, h1⟩, h2⟩ := hcond
        rintro ⟨w, b⟩ hx
        cases b
        · simp only [denP, Set.mem_ofPred_eq, Bool.cond_false] at hx
          exact hU _ hx
        · simp only [denP, Set.mem_ofPred_eq, Bool.cond_true, lor_eq, Nat.testBit_or,
            Bool.or_eq_true, bitAt_iff] at hx
          rcases hx with hx | hx
          · exact hU _ hx
          · apply UPForces.unit hD ((hDc _).mpr (by simp only [denP, Set.mem_ofPred_eq, Bool.cond_true]; rw [← hx]; exact hl))
            rintro ⟨u, sb⟩ hu hne
            have hu' := (hDc _).mp hu
            cases sb
            · simp only [denP, Set.mem_ofPred_eq, Bool.cond_false] at hu'
              exact negm u false (by simpa using bsub_sound h2 _ hu')
            · simp only [denP, Set.mem_ofPred_eq, Bool.cond_true] at hu'
              apply negm u true
              simp only [Bool.not_true, Bool.cond_false]
              apply bsub_sound h1
              rw [freeM_testBit, hu', Bool.true_and, Bool.not_eq_true']
              cases hb : (Nat.shiftLeft 1 (Nat.mod t 32)).testBit (iv u)
              · rfl
              · exact (hne (by rw [ok.hinj (((bitAt_iff _ _).mp hb).symm.trans hx)])).elim
theorem runTr_sound (ok : CovOK sp G Cat iv L0) {X : Set (Literal W)} :
    ∀ (f x : ℕ) (U U' : ℕ × ℕ), sp.runTr f x U = some U' →
      (∀ y ∈ denP iv U, UPForces G X y) → ∀ y ∈ denP iv U', UPForces G X y
  | 0, x, U, U', h, hU => by
    simp only [CovSpec.runTr] at h
    cases hx : Nat.beq x 0
    · simp only [hx, Bool.cond_false] at h; cases h
    · simp only [hx, Bool.cond_true, Option.some.injEq] at h; subst h; exact hU
  | f + 1, x, U, U', h, hU => by
    simp only [CovSpec.runTr] at h
    cases hx : Nat.beq x 0
    · simp only [hx, Bool.cond_false] at h
      split at h
      · cases h
      · rename_i U1 hs
        exact runTr_sound ok f _ U1 U' h (stepU_sound ok hs hU)
    · simp only [hx, Bool.cond_true, Option.some.injEq] at h; subst h; exact hU
theorem sem_redM (ok : CovOK sp G Cat iv L0) (s : ℕ × ℕ × ℕ) (x : ℕ) (h : sp.redB s x = true) :
    SemS G Cat iv L0 s := by
  unfold CovSpec.redB at h
  unfold SemS
  cases hs : Nat.testBit x 5
  · simp only [hs, Bool.cond_false] at h
    cases hc : (Nat.blt (Nat.mod x 32) sp.n && Nat.testBit s.2.1 (Nat.mod x 32))
    · simp only [hc, Bool.cond_false] at h; cases h
    · simp only [hc, Bool.cond_true] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨v, hv⟩ := ok.hsurj _ hc.1
      split at h
      · rename_i U hr
        have hf := runTr_sound ok (X := denP iv (freeM s.2.1 (Nat.shiftLeft 1 (Nat.mod x 32)), s.1))
          16 _ _ U hr (fun y hy => UPForces.hyp hy) (v, true) (by simp only [denP, Set.mem_ofPred_eq, Bool.cond_true]; rw [hv]; exact h)
        apply RUPResearch.CatalogCoverage.sem_redundant (l := (v, false))
        · rw [mem_decC iv ok.hL0]; simp only [Bool.cond_false]; rw [hv]; exact hc.2
        · refine L_meta_9208.up_mono (Set.Subset.refl _) ?_ hf
          rintro ⟨w, b⟩ hw
          cases b
          · refine ⟨(w, true), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_decC iv ok.hL0]
            simp only [denP, Set.mem_ofPred_eq, Bool.cond_false] at hw
            exact ⟨by simp, hw⟩
          · refine ⟨(w, false), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_decC iv ok.hL0]
            simp only [denP, Set.mem_ofPred_eq, Bool.cond_true, freeM_testBit, Bool.and_eq_true,
              Bool.not_eq_true'] at hw
            refine ⟨fun e => ?_, hw.1⟩
            have : w = v := (Prod.mk.inj e).1
            subst this
            rw [hv, (bitAt_iff _ _).mpr rfl] at hw
            cases hw.2
      · cases h
  · simp only [hs, Bool.cond_true] at h
    cases hc : (Nat.blt (Nat.mod x 32) sp.n && Nat.testBit s.1 (Nat.mod x 32))
    · simp only [hc, Bool.cond_false] at h; cases h
    · simp only [hc, Bool.cond_true] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨v, hv⟩ := ok.hsurj _ hc.1
      split at h
      · rename_i U hr
        have hf := runTr_sound ok (X := denP iv (s.2.1, freeM s.1 (Nat.shiftLeft 1 (Nat.mod x 32))))
          16 _ _ U hr (fun y hy => UPForces.hyp hy) (v, false) (by simp only [denP, Set.mem_ofPred_eq, Bool.cond_false]; rw [hv]; exact h)
        apply RUPResearch.CatalogCoverage.sem_redundant (l := (v, true))
        · rw [mem_decC iv ok.hL0]; simp only [Bool.cond_true]; rw [hv]; exact hc.2
        · refine L_meta_9208.up_mono (Set.Subset.refl _) ?_ hf
          rintro ⟨w, b⟩ hw
          cases b
          · refine ⟨(w, true), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_decC iv ok.hL0]
            simp only [denP, Set.mem_ofPred_eq, Bool.cond_false, freeM_testBit, Bool.and_eq_true,
              Bool.not_eq_true'] at hw
            refine ⟨fun e => ?_, hw.1⟩
            have : w = v := (Prod.mk.inj e).1
            subst this
            rw [hv, (bitAt_iff _ _).mpr rfl] at hw
            cases hw.2
          · refine ⟨(w, false), ?_, rfl⟩
            rw [Finset.mem_coe, Finset.mem_erase, mem_decC iv ok.hL0]
            simp only [denP, Set.mem_ofPred_eq, Bool.cond_true] at hw
            exact ⟨by simp, hw⟩
      · cases h
theorem sem_leafM (ok : CovOK sp G Cat iv L0) (s : ℕ × ℕ × ℕ) (h : sp.leafOK s = true) :
    SemS G Cat iv L0 s := by
  simp only [CovSpec.leafOK, Bool.and_eq_true] at h
  have hR : s.2.2 = 0 := Nat.eq_of_beq_eq_true h.1
  unfold SemS
  rw [hR, show remL iv L0 0 = [] by simp [remL]]
  exact RUPResearch.CatalogCoverage.sem_leaf (ok.hleaf _ h.2)
theorem unpack_eq {n k : ℕ} {s : ℕ × ℕ × ℕ} (h : eqS (unpack n k) s = true) : unpack n k = s := by
  simp only [eqS, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases s with ⟨a, b, c⟩
  exact Prod.ext (Nat.eq_of_beq_eq_true h1) (Prod.ext (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3))
def TblOK (sp : CovSpec) (G Cat : Set (Clause W)) (iv : W → ℕ) (L0 : List W) (j : ℕ) : Prop :=
  ∀ i < j, ∀ k, sp.lookT i = some k → SemS G Cat iv L0 (unpack sp.n k)
theorem edgeC_sound (ok : CovOK sp G Cat iv L0) {j : ℕ} (htbl : TblOK sp G Cat iv L0 j)
    {rec : ℕ × ℕ × ℕ → List ℕ → Option (List ℕ)}
    (hrec : ∀ t rs rs', rec t rs = some rs' → SemS G Cat iv L0 t)
    {e : ℕ × Option ℕ} {s : ℕ × ℕ × ℕ} {rs rs' : List ℕ} (h : sp.edgeC rec j e s rs = some rs') :
    SemS G Cat iv L0 s := by
  unfold CovSpec.edgeC at h
  split at h
  · cases h
  · rename_i tgt ht
    apply sem_edge ok ht
    split at h
    · exact hrec _ _ _ h
    · rename_i i _
      cases hi : Nat.blt i j
      · simp only [hi, Bool.cond_false] at h; cases h
      · simp only [hi, Bool.cond_true] at h
        split at h
        · rename_i k hk
          cases he : eqS (unpack sp.n k) (actS tgt s)
          · simp only [he, Bool.cond_false] at h; cases h
          · rw [← unpack_eq he]
            exact htbl i (Nat.blt_eq.mp hi) k hk
        · cases h
theorem chk_sound (ok : CovOK sp G Cat iv L0) {j : ℕ} (htbl : TblOK sp G Cat iv L0 j) :
    ∀ (f : ℕ) (s : ℕ × ℕ × ℕ) (rs rs' : List ℕ), sp.chk f j s rs = some rs' → SemS G Cat iv L0 s
  | 0, s, rs, rs', h => by simp [CovSpec.chk] at h
  | f + 1, s, [], rs', h => by simp [CovSpec.chk] at h
  | f + 1, s, r :: rs, rs', h => by
    have ih : ∀ t rs rs', sp.chk f j t rs = some rs' → SemS G Cat iv L0 t :=
      fun t rs rs' h => chk_sound ok htbl f t rs rs' h
    simp only [CovSpec.chk] at h
    cases k0 : Nat.beq (Nat.mod r 4) 0
    · simp only [k0, Bool.cond_false] at h
      cases k1 : Nat.beq (Nat.mod r 4) 1
      · simp only [k1, Bool.cond_false] at h
        cases k2 : Nat.beq (Nat.mod r 4) 2
        · simp only [k2, Bool.cond_false] at h
          cases hl : sp.leafOK s
          · simp only [hl, Bool.cond_false] at h; cases h
          · exact sem_leafM ok s hl
        · simp only [k2, Bool.cond_true] at h
          cases hr : sp.redB s (Nat.div r 4)
          · simp only [hr, Bool.cond_false] at h; cases h
          · exact sem_redM ok s _ hr
      · simp only [k1, Bool.cond_true] at h
        cases hb : sp.subB s (Nat.div r 4)
        · simp only [hb, Bool.cond_false] at h; cases h
        · exact sem_subM ok s _ hb
    · simp only [k0, Bool.cond_true] at h
      cases hb : Nat.blt (Nat.mod (Nat.div r 4) 32) sp.n
      · simp only [hb, Bool.cond_false] at h; cases h
      · simp only [hb, Bool.cond_true] at h
        obtain ⟨v, hv⟩ := ok.hsurj _ (Nat.blt_eq.mp hb)
        split at h
        · cases h
        · rename_i rs1 h0
          split at h
          · cases h
          · rename_i rs2 h1
            apply sem_splitM ok s v
            · rw [hv]; exact edgeC_sound ok htbl ih h0
            · rw [hv]; exact edgeC_sound ok htbl ih h1
            · rw [hv]; exact edgeC_sound ok htbl ih h
theorem seg_sound (ok : CovOK sp G Cat iv L0) (F : ℕ) :
    ∀ (c j : ℕ) (rs : List ℕ), TblOK sp G Cat iv L0 j →
      sp.chkSeg F c j rs = true → TblOK sp G Cat iv L0 (j + c)
  | 0, j, rs, ht, _ => ht
  | c + 1, j, rs, ht, h => by
    simp only [CovSpec.chkSeg] at h
    split at h
    · cases h
    · rename_i k hk
      split at h
      · cases h
      · rename_i rs' hchk
        have hs := chk_sound ok ht F _ rs rs' hchk
        have ht' : TblOK sp G Cat iv L0 (j + 1) := by
          intro i hi k' hk'
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact ht i hi k' hk'
          · rw [hk] at hk'
            cases hk'
            exact hs
        have := seg_sound ok F c (j + 1) rs' ht' h
        rwa [Nat.add_assoc, Nat.add_comm 1 c] at this
theorem tbl_zero : TblOK sp G Cat iv L0 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)
theorem cov_root (ok : CovOK sp G Cat iv L0) {j jr kr : ℕ} (ht : TblOK sp G Cat iv L0 j)
    (hj : jr < j) (hk : sp.lookT jr = some kr)
    (hr : unpack sp.n kr = (0, 0, Nat.shiftLeft 1 sp.n - 1)) (L : List W) :
    RUPResearch.CatalogCoverage.Sem G Cat L ∅ := by
  have h := ht jr hj kr hk
  rw [hr] at h
  unfold SemS at h
  have e : decC iv L0 ((0 : ℕ), (0 : ℕ)) = ∅ := by
    ext ⟨w, b⟩
    rw [mem_decC iv ok.hL0]
    cases b <;> simp
  rw [e] at h
  refine sem_sub (fun x _ => ?_) h
  rw [mem_remL iv ok.hL0, shl_eq, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simpa using ok.hlt x
theorem cov_catalog [Fintype W] (ok : CovOK sp G Cat iv L0) {j jr kr : ℕ}
    (ht : TblOK sp G Cat iv L0 j) (hj : jr < j) (hk : sp.lookT jr = some kr)
    (hr : unpack sp.n kr = (0, 0, Nat.shiftLeft 1 sp.n - 1)) :
    ∀ C, IsRUP G C → (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ Cat, M ⊆ C :=
  RUPResearch.CatalogCoverage.semantic_catalog_cover (cov_root ok ht hj hk hr _)
end CovSound
end CovGeneric

-- part: CovPHP
section CovPHP
open PEqualNP.ProofComplexity PEqualNP.Search
section CovPHP
def reps : Finset (Clause (Fin 5 × Fin 4)) := {{((4,1),false),((4,2),false),((4,3),false)},{((3,3),true),((4,1),false),((4,2),false)},{((3,3),false),((4,1),false),((4,2),false)},{((3,3),false),((4,0),true),((4,1),true),((4,2),true)},{((3,1),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),true),((4,2),true),((4,3),true)},{((2,3),true),((3,2),true),((3,3),true),((4,1),false)},{((2,3),true),((3,2),false),((4,1),false)},{((2,3),false),((3,2),false),((4,1),false)},{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((0,0),false),((1,0),false)}}
def catM54 : List (ℕ × ℕ) :=
  [(0,917504),(32768,393216),(0,425984),(458752,32768),(974848,0),(968704,0),(51200,131072),
   (2048,147456),(0,149504),(15,0),(0,17)]
def collLL : List (List (Literal (Fin 5 × Fin 4))) :=
  (List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun r =>
    if i < r then (List.finRange 4).map fun j => [((i, j), false), ((r, j), false)] else []
def GLL : List (List (Literal (Fin 5 × Fin 4))) := rowLL ++ collLL
def GLm54 : List (ℕ × ℕ) :=
  [(15,0),(240,0),(3840,0),(61440,0),(983040,0),(0,17),(0,34),(0,68),(0,136),(0,257),(0,514),
   (0,1028),(0,2056),(0,4097),(0,8194),(0,16388),(0,32776),(0,65537),(0,131074),(0,262148),
   (0,524296),(0,272),(0,544),(0,1088),(0,2176),(0,4112),(0,8224),(0,16448),(0,32896),
   (0,65552),(0,131104),(0,262208),(0,524416),(0,4352),(0,8704),(0,17408),(0,34816),(0,65792),
   (0,131584),(0,263168),(0,526336),(0,69632),(0,139264),(0,278528),(0,557056)]
theorem GLm54_eq : GLm54 = GLL.map (fun d => (mP iv54 d, mN iv54 d)) := by decide +kernel
theorem GLL_php : ∀ d ∈ GLL, d.toFinset ∈ PHP 5 4 := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact rowLL_php d h
  · simp only [collLL, List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨i, r, hr⟩ := h
    split at hr
    · rename_i hir
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
      refine Or.inr ⟨i, r, j, ne_of_lt hir, ?_⟩
      simp
    · simp at hr
def fpc (pc p : ℕ) : ℕ := Nat.land (Nat.shiftRight pc (5 * p)) 31
def fhc (hc h : ℕ) : ℕ := Nat.land (Nat.shiftRight hc (2 * h)) 3
def tgtOf (pc hc : ℕ) : List ℕ :=
  [Nat.add (fpc pc 0) (fhc hc 0), Nat.add (fpc pc 0) (fhc hc 1), Nat.add (fpc pc 0) (fhc hc 2), Nat.add (fpc pc 0) (fhc hc 3),
   Nat.add (fpc pc 1) (fhc hc 0), Nat.add (fpc pc 1) (fhc hc 1), Nat.add (fpc pc 1) (fhc hc 2), Nat.add (fpc pc 1) (fhc hc 3),
   Nat.add (fpc pc 2) (fhc hc 0), Nat.add (fpc pc 2) (fhc hc 1), Nat.add (fpc pc 2) (fhc hc 2), Nat.add (fpc pc 2) (fhc hc 3),
   Nat.add (fpc pc 3) (fhc hc 0), Nat.add (fpc pc 3) (fhc hc 1), Nat.add (fpc pc 3) (fhc hc 2), Nat.add (fpc pc 3) (fhc hc 3),
   Nat.add (fpc pc 4) (fhc hc 0), Nat.add (fpc pc 4) (fhc hc 1), Nat.add (fpc pc 4) (fhc hc 2), Nat.add (fpc pc 4) (fhc hc 3)]
theorem tgtOf_getD (pc hc : ℕ) (p : Fin 5) (h : Fin 4) :
    (tgtOf pc hc).getD (iv54 (p, h)) 0 = fpc pc p + fhc hc h := by
  fin_cases p <;> fin_cases h <;> rfl
def sym54 (PT HT : List ℕ) (c : ℕ) : Option (List ℕ) :=
  match nth? PT (Nat.mod c 120) with
  | none => none
  | some pc =>
    match nth? HT (Nat.div c 120) with
    | none => none
    | some hc => some (tgtOf pc hc)
def leafB54 (A : ℕ × ℕ) : Bool := rob0F (A.2, A.1) (passF 2 (A.2, A.1))
def spec54 (PT HT : List ℕ) (TR : ℕ) (tbl : List (List ℕ)) : CovSpec :=
  (20, 2880, TR, 16, sym54 PT HT, catM54, GLm54, leafB54, tbl)
theorem iv54_lt (v : Fin 5 × Fin 4) : iv54 v < 20 := by
  have := v.1.isLt; have := v.2.isLt; simp only [iv54]; omega
theorem iv54_surj : ∀ i < 20, ∃ v : Fin 5 × Fin 4, iv54 v = i := by
  intro i hi
  exact ⟨(⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩), by simp only [iv54]; omega⟩
theorem perm_of_code {k : ℕ} (f : ℕ → ℕ) (h1 : ∀ i : Fin k, f i < k)
    (h2 : ∀ i j : Fin k, f i = f j → i = j) :
    ∃ e : Equiv.Perm (Fin k), ∀ i : Fin k, (e i).val = f i := by
  let g : Fin k → Fin k := fun i => ⟨f i, h1 i⟩
  have inj : Function.Injective g := fun i j e => h2 i j (congrArg Fin.val e)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), fun i => rfl⟩
theorem mem_orbit_self {M : Clause (Fin 5 × Fin 4)} (h : M ∈ reps) :
    M ∈ RUPResearch.CatalogCoverage.OrbitCatalog reps := by
  refine ⟨M, h, Equiv.refl _, Equiv.refl _, ?_⟩
  ext l
  rw [mem_clause_iff]
  simp
theorem ok54 (PT HT : List ℕ) (TR : ℕ) (tbl : List (List ℕ))
    (hPT : ∀ pc ∈ PT, (∀ i : Fin 5, fpc pc i % 4 = 0 ∧ fpc pc i / 4 < 5) ∧
      ∀ i j : Fin 5, fpc pc i = fpc pc j → i = j)
    (hHT : ∀ hc ∈ HT, (∀ i : Fin 4, fhc hc i < 4) ∧ ∀ i j : Fin 4, fhc hc i = fhc hc j → i = j) :
    CovOK (spec54 PT HT TR tbl) (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps)
      iv54 vars54 := by
  unfold CovOK
  refine ⟨mem_vars54, iv54_inj, iv54_lt, iv54_surj, ?_, ?_, ?_, ?_⟩
  · intro c tgt h
    simp only [CovSpec.sym, spec54, sym54] at h
    split at h
    · cases h
    · rename_i pc hpc
      split at h
      · cases h
      · rename_i hc hhc
        cases h
        have hP := hPT pc (nth?_mem hpc)
        obtain ⟨ep, hep⟩ := perm_of_code (fun i => fpc pc i / 4) (fun i => (hP.1 i).2)
          (fun i j e => hP.2 i j (by have := (hP.1 i).1; have := (hP.1 j).1; omega))
        obtain ⟨eh, heh⟩ := perm_of_code (fhc hc) (hHT hc (nth?_mem hhc)).1 (hHT hc (nth?_mem hhc)).2
        refine ⟨rfl, Equiv.prodCongr ep eh,
          L_meta_9208.Renaming.formula_php ep eh, fun M hM => ⟨?_, ?_⟩, ?_⟩
        · exact RUPResearch.CatalogCoverage.orbit_map reps ep eh hM
        · rw [Equiv.prodCongr_symm]
          exact RUPResearch.CatalogCoverage.orbit_map reps ep.symm eh.symm hM
        · rintro ⟨p, q⟩
          rw [tgtOf_getD]
          simp only [iv54, Equiv.prodCongr_apply, Prod.map_apply, hep, heh]
          have := (hP.1 p).1
          omega
  · have h : ∀ m ∈ catM54, decC iv54 vars54 m ∈ reps := by decide +kernel
    intro m hm
    exact mem_orbit_self (h m hm)
  · intro c hc
    simp only [CovSpec.GLm, spec54] at hc
    rw [GLm54_eq] at hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    refine ⟨d.toFinset, GLL_php d hd, fun l => ?_⟩
    rw [denP_masks iv54 iv54_inj d]
    simp
  · intro A h
    simp only [CovSpec.leafB, spec54, leafB54] at h
    apply not_rup_of_rob0
    rw [← denP_swap iv54 mem_vars54 A]
    exact rob0F_sound _ _ h
end CovPHP
end CovPHP

-- part: CovMain
section CovMain
open PEqualNP.ProofComplexity PEqualNP.Search
def covPT : List ℕ := [17178752,17051776,17174784,13115520,17178628,17043840,8520204,12861568,12849664,17174536,17170692,17043468,16908680,12849168,16920832,8782340,
  8536448,139788,4456972,8925312,8393228,8798336,16789764,4469248,13107460,8786432,12845572,4211080,12722688,4596224,13111552,17039748,
  266764,12714504,8917376,12587528,16916864,4588040,16781704,4718984,4731136,8913284,4203020,536836,8532480,16920584,147848,397832,
  4473216,4727168,8917004,8536076,12730624,4207112,8405380,12599556,16908556,528776,17051652,8401412,4206864,4718860,13111304,13115396,
  401552,4730888,8405132,8520080,12714256,532620,12861444,16785548,16785796,4202896,4210956,4726796,8925188,12730376,12845200,16789640,
  17039500,17170568,143880,147724,536712,4595728,8913036,12591248,12722192,16916492]
def covHT : List ℕ := [228,147,216,210,225,39,156,180,99,108,27,57,135,54,177,198,141,201,75,114,120,30,78,45]
theorem covPT_ok : ∀ pc ∈ covPT, (∀ i : Fin 5, fpc pc i % 4 = 0 ∧ fpc pc i / 4 < 5) ∧
    ∀ i j : Fin 5, fpc pc i = fpc pc j → i = j := by decide +kernel
theorem covHT_ok : ∀ hc ∈ covHT, (∀ i : Fin 4, fhc hc i < 4) ∧
    ∀ i j : Fin 4, fhc hc i = fhc hc j → i = j := by decide +kernel
def covTbl : List (List ℕ) :=
  [[65536,69632,69888,69904,68719476736,135168,135424,135440,
    135441,4295098368,139536,139537,268574720,16916992,1188384,196608,
    200704,200960,200976,200977,205056,205072,205073,205329,
    208896,209152,209168,209169,209424,209425,209664,209680],
   [209681,209697,209712,209713,68719607808,68719616000,68719616512,68719616544,
    68719616546,141733920768,206158430208,270592,270608,270609,268705792,270865,
    17048064,1319456,274432,274688,274704,274705,274960,274961,
    275200,275216,275217,275233,275248,275249,275251,4295237632],
   [4295238144,4295238176,4295238178,8858632192,12885164032,1327648,279296,279312,
    279313,279329,279344,279345,279347,268714496,268714528,268714530,
    279600,279601,279603,17056800,17056802,279619,1328194,339968,
    340224,340240,340241,340480,340496,340497,340512,340513],
   [340514,340736,340752,340753,340768,340769,340770,340784,
    340785,340786,340787,8590262272,8590262528,8590262544,8590262545,8590266368,
    8590266624,8590266640,8590266641,344864,344865,344866,344880,344881,
    344882,344883,345139,348976,348977,348978,348979,77309673472],
   [69256626176,68753310720,68721853504,414464,414480,414481,414497,414512,
    414513,414515,414771,415027,458752,462848,463104,463120,
    463121,467200,467216,467217,467473,471040,475664,475665,
    68719869952,68719878144,68719878656,68719878688,68719878690,68719886848,68719886880,68719886882],
   [68719887394,68719894528,141734199296,206158692352,287762808832,541200,541201,17318400,
    1589792,541440,541456,541457,541473,541488,541489,541491,
    268976640,268976672,268976674,541744,541745,541747,17318944,17318946,
    541763,1590338,545536,545552,545553,545568,545569,545570],
   [545584,545585,545586,545587,537415680,537415696,537415697,537415936,
    537415952,537415953,545842,545843,34100225,34100240,34100241,546099,
    4832378880,4329063424,4297606208,550192,550193,550195,552960,553216,
    553232,553233,553488,553489,553728,554017,4295516160,4295516672],
   [4295516704,4295516706,4295517216,4295517218,4295517696,8858911744,12885442560,558147,
    1606722,558384,558385,558386,558387,34112768,34112769,34112784,
    34112785,2655553,302547968,271090752,558675,268994048,268994080,268994082,
    268994114,559187,2656336,2656337,19433536,17336416,17336418,1607814],
   [611072,611088,611089,611104,611105,611106,611120,611121,
    611122,611123,611378,611379,611635,614400,614656,614672,
    614673,614928,614929,615168,615184,615185,615201,615216,
    615217,615219,615456,615457,615458,615472,615473,615474],
   [615475,615491,615728,615729,615730,615731,615936,615952,
    615953,615968,615969,615970,615984,615985,615986,615987,
    616002,616003,616019,616032,616033,616034,616035,616038,
    618496,618752,618768,618769,619008,619024,619025,619040],
   [619041,619042,619552,619553,619554,620032,8590540800,8590541056,
    8590541072,8590541073,8590541824,8590541840,8590541841,8590541888,8590541889,8590541892,
    8590544896,8590545152,8590545168,8590545169,8590545920,8590545936,8590545937,8590545984,
    8590545985,8590545988,624195,624211,624225,624227,624482,537494544],
   [537494545,537494593,537494784,537494800,537494801,537494848,537494849,537494852,
    34179152,34179153,34179156,2721925,628307,628320,628321,628323,
    628326,628582,77309952000,77309953024,77309953088,77309953092,69256905796,693840,
    693841,693843,693845,694117,17180590080,17180594176,17180602368,85900001280],
   [85900009472,223338823680,68720394240,68720402432,68720402944,68720402976,68720402978,68720411136,
    68720411168,68720411170,68720411682,68720418816,206159216640,206159233024,72057594038059008,72057731476881408,
    4503599627640832,4503608217567232,281474976989696,281475513860096,17592186324000,17592219878400,1099511907394,1099514004544,
    72057602628124672,72057594038321152,72057594038329344,72057594038329856,72057594038329888,72057594038329890,72057731477143552,72057731477159936],
   [72057731477160960,72057731477161024,72057731477161028,4503883095212032,72058006354788352,281474977251872,281474977251873,17592186586146,
    4503599661466624,4503599661466625,4503599627920416,4503599627920417,4503599627920418,4503608217845760,281475514139648,17592220158016,
    1099514284164,9007199255348480,9007199255348496,9007199255348497,9007199255348512,9007199255348513,9007199255348514,9007199255348528,
    9007199255348529,9007199255352576,9007199255352592,9007199255352593,9007199255352608,9007199255352609,9007199255352610,9007199255352624],
   [9007199255352625,562949954045012,562949954045268,562949954049109,562949954049365,17592186738245,1125899907535152,1125899907535154,
    1125899907535171,1125899907535203,1125899907535664,1125899907535665,1125899907535683,1125899907535699,18014398510206976,18014398510207488,
    18014398510207520,18014398510207522,18014398510215168,1125899907596577,18014467229622272,18014467229623296,18014467229623360,18014467229623364,
    1125968627008032,1125968627008066,72057748657274880,72057731477667840,72057731477684224,72057731477685248,72057731477685312,72057731477685316],
   [72058006355312640,216172782114045952,216173056991690752,13510798882653184,13510798882653200,13510798882653217,844424930690116,27021597764816896,
    27021597764817408,27021597764817440,27021597764817442,27021597764817952,27021597764817954,27021597764818432,27021597764818498,27021597764818528,
    27021597764818530,27021597764818534,1688849860886800,1688849860886817,1688849860890880,1688849860890912,1688849860890914,1688849860890946,
    1688849860890982,105553116895249,105553116895504,105553116895506,6597070395793,1407374884246064,1407374884246083,1407374884246112],
   [1407374884246117,105553116961043,105553116961045,22517998137581568,1407374884307488,1407374884307489,216173056992215040,1080863910568923136,
    1080863910568923392,1080863910568923408,1080863914863886336,1080863910568927488,1080863910568927504,1080863910568927505,1080863910837362688,1080863910585704960,
    1080863910569976352,1080863910568931328,1080863910568931584,1080863910568931600,1080863910568931601,1080863910568931856,1080863910568931857,1080863910568932096,
    1080863910568932112,1080863910568932113,1080863910568932129,1080863910568932144,1080863910568932145,1080863914863894528,1080863914863895040,1080863914863895072],
   [1080863914863895074,1080863919427289088,1080863923453820928,1080863910568935952,1080863910568935953,1080863910585713152,1080863910569984544,1080863910568936192,
    1080863910568936208,1080863910568936209,1080863910568936225,1080863910568936240,1080863910568936241,1080863910568936243,1080863910837371392,1080863910837371424,
    1080863910837371426,1080863911122583552,1080863911374241792,1080863910568936496,1080863910568936497,1080863910568936499,1080863910585713696,1080863910585713698,
    1080863910568936515,1080863910569985090,1080863910568940288,1080863910568940304,1080863910568940305,1080863910568940320,1080863910568940321,1080863910568940322],
   [1080863910568940336,1080863910568940337,1080863910568940338,1080863910568940339,1080863911105810432,1080863911105810448,1080863911105810449,1080863911105810688,
    1080863911105810704,1080863911105810705,1080863910568940594,1080863910568940595,1080863915400773632,1080863914897458176,1080863914866000960,1080863910568944944,
    1080863910568944945,1080863910568944947,1080863910568947712,1080863910568947968,1080863910568947984,1080863910568947985,1080863910568948240,1080863910568948241,
    1080863910568948480,1080863910568948769,1080863914863910912,1080863914863911424,1080863914863911456,1080863914863911458,1080863914863911968,1080863914863911970],
   [1080863914863912448,1080863919427306496,1080863923453837312,1080863928554094592,1080863910570001440,1080863910568952880,1080863910568952881,1080863910568952883,
    1080863910585730080,1080863910585730082,1080863910568952899,1080863910570001474,1080863910568953136,1080863910568953137,1080863910568953138,1080863910568953139,
    1080863910602507520,1080863910602507521,1080863910602507536,1080863910602507537,1080863910571050305,1080863910870942720,1080863910839485504,1080863910568953427,
    1080863910568953600,1080863910568953616,1080863910568953617,1080863910568953633,1080863910568953648,1080863910837388800,1080863910837388832,1080863910837388834],
   [1080863910837388866,1080863910837388896,1080863911122601024,1080863911374259200,1080863910568953939,1080863910571051088,1080863910571051089,1080863910587828288,
    1080863910585731168,1080863910585731170,1080863910570002566,1080863910568957232,1080863910568957233,1080863910568957234,1080863910568957235,1080863910568957440,
    1080863910568957456,1080863910568957457,1080863910568957473,1080863910568957488,1080863910568957489,1080863910568957491,1080863910568957506,1080863910568957507,
    1080863910568957523,1080863910568957536,1080863910568957537,1080863910568957538,1080863910568957539,1080863910568957542,1080863910568957696,1080863910568957712],
   [1080863910568957713,1080863910568957728,1080863910568957729,1080863910568957730,1080863910568957762,1080863910568957792,1080863911105827840,1080863911105827856,
    1080863911105827857,1080863911105827904,1080863911105827905,1080863911105827908,1080863911105828096,1080863911105828112,1080863911105828113,1080863911105828160,
    1080863911105828161,1080863911105828164,1080863910602512449,1080863910602512464,1080863910602512465,1080863910602512468,1080863910571055237,1080863915400791040,
    1080863915400791104,1080863915400791108,1080863911642705920,1080863911642706176,1080863911642706688,1080863915937669120,1080863915937669632,1080863924527595520],
   [1080863914863943680,1080863914863944192,1080863914863944224,1080863914863944226,1080863914863944736,1080863914863944738,1080863914863945216,1080863923453870080,
    1080863923453871104,1085367510196297728,1085367518786224128,1081145385545646592,1081145386082516992,1080881502754980896,1080881502788535296,1080865010080564290,
    1080865010082661440,1085367510733176832,1085367510196314112,1085367510196314624,1085367510196314656,1085367510196314658,1085367518786240512,1085367518786241536,
    1085367518786241600,1085367518786241604,1081145403262369792,1085367535966093312,1080881502754997282,1081145385547760704,1081145385545664066,1081145386082534400],
   [1080881502788552768,1080865010082678916,1081426860522378320,1081426860522378321,1081426860522378322,1081426860522378323,1081426860522378576,1081426860522378577,
    1081426860522378578,1081426860522378579,1080934279313139987,1080934279313140019,1081989810475806976,1081989810475807008,1081989810475807010,1081989810475807488,
    1081989814770770432,1081989814770770496,1081989814770770500,1080934283608107042,1085367519859998720,1085367518786273280,1085367518786274304,1085367518786274368,
    1085367518786274372,1085367535966126080,1094374709451046912,1094374726630899712,1081708335499084864,1081708335499084865,1082552760429220096,1082552760429220128],
   [1082552760429220130,1082552760429220162,1082552760429220192,1082552760429220198,1080969463685224465,1080969463685224720,1080969463685224722,1080870507638725009,
    1080951871499184419,1080951871499184422,1082271285452517888,1080951871499188258,1094374726630932480,1148417904979476736,1148417904979476752,1148417905247911936,
    1148417904979477008,1148417904979477009,1148417904996254208,1148417904980525600,1148417904979477248,1148417904979477264,1148417904979477265,1148417904979477281,
    1148417904979477296,1148417904979477297,1148417905247912448,1148417905247912480,1148417905247912482,1148417905533124608,1148417905784782848,1148417904979477537],
   [1148417904980526112,1148417904979477552,1148417904979477553,1148417904979477555,1148417904996254752,1148417904996254754,1148417905014080512,1148417905029809152,
    1148417904979477571,1148417904980526146,1148417904979477808,1148417904979477809,1148417904979477810,1148417904979477811,1148417905013032192,1148417905013032193,
    1148417905013032208,1148417905013032209,1148417905281467392,1148417905250010176,1148417904979478272,1148417904979478288,1148417904979478289,1148417904979478305,
    1148417904979478320,1148417905247913472,1148417905247913504,1148417905247913506,1148417905247913538,1148417905247913568,1148417905533125696,1148417905784783872],
   [1148417906103549952,1148417904979478595,1148417904980527170,1148417904979478611,1148417904981575760,1148417904981575761,1148417904998352960,1148417904979478640,
    1148417904979478641,1148417904979478643,1148417904996255840,1148417904996255842,1148417904996255846,1148417905014081604,1148417905029810240,1148417904980527238,
    1148417904979478880,1148417904979478881,1148417904979478883,1148417904979478886,1148417904979478896,1148417904979478897,1148417904979478898,1148417904979478902,
    1148417905013033280,1148417905013033281,1148417905013033284,1148417905013033296,1148417905013033297,1148417905013033300,1148417904981576069,1148417905281468480],
   [1148417905281468484,1148417905046588160,1148417905046588176,1148417905046588208,1148417905315023360,1148417905315023392,1148417905851893760,1148417905247915520,
    1148417905247915552,1148417905247915554,1148417905247915586,1148417905247915616,1148417905784785920,1148417905784785984,1148699379956187648,1148699380493058048,
    1148435497165521952,1148435497199076352,1148419004491105346,1148419004493202496,1148699379989742592,1148699379956188672,1148699379956188704,1148699379956188706,
    1148699380493059072,1148699380493059136,1148699380493059140,1148435498272817152,1148699381566799872,1148435497199077440,1148419004493203588,1148453089351567685],
   [1148453089351567701,1148488273723656976,1148488273723656978,1148488273723657008,1148488273992092192,1148488273992092196,1148699380560168960,1148699380493061120,
    1148699380493061184,1148699380493061188,1148699381566801920,1149262329909609472,1149262330983350272,1148470681537611844,1148523458095745296,1148523458095745298,
    1148523458095745302,1148424502049245585,1148505865909701408,1149262330983352320,1152640029630136336,1152640029646913536,1152640029630136353,1152640029631184928,
    1152640029630136368,1152640029630136369,1152640029646913568,1152640029646913570,1152640029664739328,1152640029680467968,1152640029630136387,1152640029631184962],
   [1152640029633282112,1152640029630136403,1152640029632233552,1152640029632233553,1152640029649010752,1152640029630136432,1152640029630136433,1152640029630136435,
    1152640029646913632,1152640029646913634,1152640029646913638,1152640029664739396,1152640029680468032,1152640029700390912,1152640029630136455,1152640029631185030,
    1152640029633282180,1152640029630136471,1152640029632233620,1152640029632233621,1152640029649010820,1152640029634330800,1152640029634330801,1152640029634330803,
    1152640029651108000,1152640029651108002,1152640029684662400,1152640029646913760,1152640029646913762,1152640029646913766,1152640029680468160,1152640029680468164],
   [1152657621816180768,1152657621849735168,1152641129141764162,1152641129143861312,1152657621818277952,1152657621816180832,1152657621816180834,1152657621849735232,
    1152657621849735236,1152641129210970112,1152657621916844032,1152641129143861380,1152644427676647601,1152644427676647603,1152644427693424802,1152657621853929600,
    1152657621849735360,1152657621849735364,1152657621916844160,1152692806188269632,1152692806255378432,1152646626699903121,1152645527188275378,1152692806255378560,
    1152903912420802561,1152903912421851136,1152903912420802563,1152903912421851138,1152903912423948288,1152903912420802567,1152903912421851142,1152903912423948292],
   [1152903912421851150,1152903912423948300,1152905011932430338,1152905011934527488,1152905011932430342,1152905011934527492,1152905011938721792,1152905011934527500,
    1152905011938721800,1152907210955685892,1152907210959880192,1152907210959880200,1152920405095219200]]
def covSp : CovSpec := spec54 covPT covHT 1005 covTbl
theorem covOK : CovOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 :=
  ok54 covPT covHT _ _ covPT_ok covHT_ok
def covS0 : List ℕ := [3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,9053,7877,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,38617,40345,39961,3,
  38617,40345,39961,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  7773,10013,10141,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,7881,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,837056791444174911673038,40025,39385,837056791444174911673038,
  40025,39385,3,3,40793,94041,40793,3,
  23517,9501,9949,3,3,3,2973823182,2973823182,
  2973823182,2973823182,2973823182,2973823182,2973823182,2973823182,3,3,
  3,3,3,3,12778346692867879447348305610190,24413,23237,3,
  3,3,3,3,3,2804935768116739636122259134,39577,2804935768116739636122259134,
  39577,94233,25885,8989,3,3,3,3,
  3,3,456896458073396469796526,456896458073396469796526,25757,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,3,
  2973823182,2973823182,2973823182,2973823182,2973823182,2973823182,2973823182,2973823182,
  2973823182,2973823182,2973823182,2973823182,2973823182,2883458392340663695562567874,3345743024038020548162651834,100057,
  101785,101401,3031422310938216962739046058,101785,101401,2407616588017068308590659226,101401,87843619556473341578,
  3345743024038020548162651834,100057,101785,101401,3031422310938216962739046058,101785,101401,2407616588017068308590659226,
  101401,87843619556473341578,3,3,3,3,61845,102041,
  102489,102489,116441,102041,102489,116441,102489,116441,
  118361,102361,118361,118873,3,3,3,3,
  3,62741,3,7709,7837,8349,9693,3,
  3,3,3,93461,53773,53773,53773,5369754617041730,
  5369754617041730,7689,78146,78146,78146,78146,78146,78146,
  78146,78146,78146,78146,3,7685,370596371295633900480,893548646158577664960,
  1235320751103949579184,1560621783296534815664,1729448955943079002016,1897025733954478752,9029,1976513049826711520144,2044526654953267856,10757,
  2100045096768529258368,2118277115454136960,10629,2643586340611451167680,3458897894814297662400,3487722041661503939520,3512428454464243016640,3537134867266982093760,
  3561841280069721170880,3759492573955727401920,3764346421357486784,7685,3788929908193075904,7749,3813513395028665024,8581,
  3838096881864254144,9093,3140828778148256195504,4010181289698632384,7681,4204207970261269341088,4228359735704135328,10159819568271746,
  4451272064144907756432,4882622084462291313584,5015031314354392752,9501,5389086359817449104304,5432950590521069232,3579932198274,5413792772620188181424,
  5488941444539536958384,6027051522029445792,24389,6223719416708260496,26117,6272886390382387840,25989,6762507503147828916,
  38873,6787090989983418036,38937,6811674476819007156,40089,7008359443629126324,38873,7032942930464715444,
  40089,7106761678558761652,38873,7129211182229705396,38937,7153794669065294516,40089,2048624189522100,
  38873,77269,2048624192471220,38937,77333,2048624195420340,40089,78485,
  2065696335552692,38873,80149,2065696338501812,40089,78933,2133983928735924,38873,
  80341,772920500,38937,78613,775869620,40089,78933,7047325977233083044,
  92569,2048624257351844,92569,138645,7465245253411564196,39705,2048624275046564,39705,
  78101,9292558023849552528,8857]
theorem covT0 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 454 :=
  seg_sound covOK 32 454 0 covS0 tbl_zero (by decide +kernel)
def covS1 : List ℕ := [7136441117045762728,79641,7185608090716949160,138649,8537776690138548904,80601,9267991608634015400,139545,
  398991528,79641,79637,401940648,77209,77205,629031080,80601,
  80597,864960680,78105,78101,7715633153849056175032,7775577631001028280,138457,7849328091502756536,
  140185,7898495065170985656,139801,3260726818775480,11885452800954,7947696182578916008,79449,8315792916437984748472,
  8717056889457753784,11149600600460626982494445163434,8864737065112920760,1819988890,8938513133433228984,4138546680714,8397369129246597800,61789,
  8815365229001327272,63453,9466673854564644742080,9540793161260390278080,9564470140552012555200,9541465827372688064,7749,9566049314208277184,
  8581,9590632801043866304,9093,9738133722060350144,7681,10109040614467037799360,10231543253505537516480,3059063316528,
  1264144897951155856304,5485190499721667248,8133,5315996554920348672944,10476664062407521968,427670,10501281704830291632,427670,
  3059063316512,1782979515593031721888,6075194183749264032,11141,4119842420112875936,9965133671614,2039140270132,2149458118700480840628,
  8262100199997850292,38597,7708400999316319519668,2039140277300,4595392892276199015332,2721860557977756572378125226,7809285517549509428148,2039140286516,
  5756594234253325517716,1819988890,7883404755957726659508,2039140297780,6151896804953401344900,1010488202,7932817581563204813748,2056133107764,
  4646279011870561956,6073757569686,568538025226300114523030,7915882760668209844,427670,2124104423476,5777119406201992852,1659344686726,
  20302697965736838,7967175181638465204,942048902,2039141506100,6760458879773986464,610754,2952765389524150744747004838,7989633221419255476,
  645281164341621750662822,2073125483572,7055460721802285716,405113478,20302697965736838,846689460,942048902,63125,
  2039139792948,7375046050661991060,363174,138803228815014941590,884996276,427670,63253,2039139801140,
  7497963484834284164,143488115923266867866,1010488202,2048624793614516,21446196180779658,63573,2039139801140,7620880919026729604,
  409244310,4956713833350,914495668,230022,63701,2039140270116,2263789164098273956,40601,
  86681,3030256461872548,9965133671614,2039140278308,4696320329180150907796,87129,2061922886564659620,9965133671614,
  2039140270116,2386706598273270436,39769,85849,287177892,101209,9965133671614,2039140278308,
  4722120775603077780,39897,85849,2048624251838628,101209,9965133671614,2039140276260,5803828340024033924,
  39513,85849,2048624263646372,101209,9965133671614,2073125942308,4992598882637180564,39897,
  85849,599838884,101209,9965133671614,2039141505060,9022139668659995264,62553,85849,
  9071306642326743716,101209,2039140270100,2485049081548554900,40793,86873,298975380,102233,
  1623222446,2039140270100,2534216055219733140,39897,85977,304873620,101337,1623222446,
  2039140283412,4795922451710362244,39513,85977,2048624260675732,101337,1623222446,2039140270084,
  2608009195394089604,39513,85593,313726084,100953,545268894,11259236970688515744,148121,
  11308403944359693984,148569,4102345154592,7377094674510697140,93977,62489,856113320,86105,
  41237,1338214560,8089,9317141510682389160,85465,1163284,7210191577555487400,78105,
  101017,410787992,79513,79509,2592788,7450845135020416692,40665,41113,
  866619544,85657,41109,11455904865373225648,46464543275500994,4076864472096,7800161117836617400,78745,
  148121,161621,1377734816,148121,163285,11738634425936552387520,1019569892416,3058709422128,
  9837495388157092656,123532098157412844464,10549390210894848688,197,4121397383528571312,5287172408073142395824,12165503913150,1020277678144,
  10082306063440651072,399420518142840177600,11702765468167496384,5,3092365061288878528,4121037450926285248,869,1019569908800,
  3058709422112,9886662378809303840,152416312364633457568,10573973697733386912,1349,4121405919467397536,2091303773921696,9965133671614,
  658606,1020277678144,10106889558766756672,424126930945579254720,11727348955003085504,69,3092373597224755648,4121045986862162368,
  869,1019569930304,3058709422096,9935829369461515024,177131303779965174672,10598557184571925136,3077,4121414455406223760,
  2159591266836880,1623222446,526494,1020277678144,10131473054092862272,448833343748318331840,11751932441838674624,901,
  3092382133160632768,4121054522798039488,869,1045050289216,1045758074928,10033164731548017456,226501458256736256944,11653624102312796848,
  201,4121781500533924288,9388436890647843103680,8105,12165503913150,1028066311232,11817809097893424,4078279188512,
  1062375776125467403168,4330790930485863072,9029,4175383823414063063968,39604148659475370,12165503913150,3074004270251200,2629488554,
  1020631572544,3585518259361343448000,9613167663976735424,7749,3091638083552993728,869,1138519711808,3058709430304,
  4078279188496,1091242824571569808272,4478291851487601296,10757,4422447917297696937872,1551487898,3059063316512,1758273102790292644768,
  6050610696913674912,8709,4119833884176998816,9965133671614,658606,1062745014336,3059063316528,1288851310753894933424,
  5509773986557256368,11013,5340702967723087750064,8553909374874,1020631572544,3610224672164082525120,9637751150812324544,8581,
  3091646619488870848,869,1206491040832,3058709435408,4078279188480,1116000709049864725376,4552042311988470400,10629,
  4545979964239514677120,7942680281010058,3059063316496,2005337196673926642576,6247278591592489616,9413,4119902171669914000,1623222446,
  526494,1113705813056,3059063316528,1313557723556634010544,5534357473392845488,11205,5365409380525826827184,21453428697517962,
  1020631572544,3634931084966821602240,9662334637647913664,9093,3091655155424747968,869,1079027104832,1181653531696,
  3067556782112,1140621480837540127648,1373,4842457011767612007344,11147965210406244290620747862954,8163636142144,2683742834693540783040,93,
  153817,8105,12165503913150,1087532367936,1360016318512,3076050247696,1183148591319982736,9181,
  1501,5855419876928269524896,1819988890,8197610004544,2708483561946650420160,2333,155545,8105,
  12165503913150,1130017395776,1385496726576,3093037178880,1207774757820211840,8797,1117,6176603217756043355024,
  16950108311180170,8248570798144,2733241446424945337280,2461,155161,8105,12165503913150,1019569892416,
  11912595111936560,2039140270132,1237405729545039299508,8016265331659653812,38597,6646025530484343893940,46464543275500994,12165503913150,
  3074004282535104,708538,1020631572544,3684343910572299756480,9711501611319091904,7685,3091672227296502208,869,
  1019569908800,615456,2039140270132,1262112142347778377652,84697,6670731943287082971060,610754,2039140270116,
  2239205677262684836,93401,131801,3021720525995428,9965133671614,658606,1020278172736,2039140270132,
  2174164531503219917748,84697,7733107412119058596788,708538,1020631572544,3072935928176832,61465,76821,
  53785,69141,1019569930304,619536,2039140270132,1286818555150517468084,86425,6695438356089822048180,
  32955975888948674,2039140270100,2312964673698330260,95321,133721,3072936132411796,1623222446,526494,
  1020278172736,2039140270132,2198870944305958994868,86425,7757813824921797673908,708538,1020631572544,3072935931125952,
  61593,76949,53913,69269]
theorem covT1 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 532 :=
  seg_sound covOK 32 78 454 covS1 covT0 (by decide +kernel)
def covS2 : List ℕ := [1019569933376,625664,2039140270132,1311524967953256553396,86041,6720144768892561125300,1158759874,2039140270084,
  2362174327031205508,95833,134233,3098543937099140,545268894,328846,1020278172736,2039140270132,
  2223577357108698071988,86041,7782520237724536751028,708538,1020631572544,3072935934075072,62105,77461,
  54425,69781,1036562753600,12181668102144544,2039140270116,1329616664455006884,40601,86681,
  6981681118794904174500,345490,658606,3074004315007168,2088356762,1020631572544,3072935937024192,61593,
  76949,53913,69269,1104534076480,671760,2039140270116,1354200151290604196,41049,
  87129,7031093935864446451620,337005954,2039140270100,2337548160535020180,40921,87001,3081472068288916,
  1623222446,526494,1096719411264,2039140270116,2288372650933863076,41049,87129,3038792397749668,
  9965133671614,5237653490570,1020631572544,3072935939973312,62105,77461,54425,69781,
  1019569908800,12230590464000544,2039140270116,1378783638132081316,39769,85849,7241945247811960484,101209,
  2228569522,658606,3074004320890048,641962,1020631572544,3072935942922432,61529,76885,
  53849,69205,1019569930304,616464,2039140270116,1403367124967672484,40025,86105,
  7315695708312829604,101465,413106,2039140270100,2460465594712965780,94041,132441,296026260,
  117081,1623222446,526494,1020278189120,2039140270116,2411290085108859556,40025,86105,
  290127012,101465,9965133671614,641962,1020631572544,3072935945871552,61785,77141,
  54105,69461,1019569933376,623616,2039140270116,1427950611803269796,39385,85465,
  7364862681981058724,100825,886130098,2039140270084,2509675248047687300,95193,133593,301929604,
  118233,545268894,328846,1020278189120,2039140270116,2435873571944448676,39385,85465,
  293076132,100825,9965133671614,641962,1020631572544,3072935948820672,63449,78805,
  55769,71125,1053555614784,12352896368640528,2039140270100,1452542634574729876,40793,86873,
  7487788652080136852,102233,82306,526494,3074004335682752,1278723978,1020631572544,3072935951769792,
  63449,78805,55769,71125,1019569930304,12377357549568528,2039140270100,1477126121413264020,
  39897,85977,7561539112581005972,101337,1418805666,526494,3074004338606272,509850,
  1020631572544,3072935954718912,63769,79125,56089,71445,1019569933376,618496,
  2039140270100,1501709608248857236,39577,85657,7610706086249235092,101017,613500322,2039140270084,
  2583425708555551364,94233,132633,310776964,117273,545268894,328846,1020278210624,
  2039140270100,2558799542055322260,39577,85657,307822740,101017,1623222446,509850,
  1020631572544,3072935957668032,62233,77589,54553,69909,1045050289216,1019216486448,
  2039140270132,1558589155732201391028,9097938752354796212,38601,8068728754266626584500,13078605989341290447284379993538,8180623073328,2757879494940928943024,
  9448279047621305008,7881,9417261037495058228160,8105,12165503913150,1045050289216,1019216487472,2039140270116,
  1583329882985311028132,30813,8167588699320187092900,152883986858473047458,8180623073328,2768740812437299888,7901,221,
  153817,8105,12165503913150,1045050289216,1019216500784,2039140270100,1608044874400642745236,33053,
  8241716499272089076628,411026,8180623073328,2793324299272889008,9629,1949,155545,8105,
  12165503913150,1045050289216,1019216508976,2039140270084,1632794180266345022340,33181,8291172209419413886852,60046576365978913922,
  8180623073328,2817907786108478128,9245,1565,155161,8105,12165503913150,1079027104832,
  3067203134512,1080085831712,1650226305292739232,9057,1377,1373,23849,11147965210406244290620747862954,
  8105,49829903832059070,1045050289216,48,16333642874932,1682121493615972762548,107529,197,
  425,13060041724380924764630246100146,8105,49829903823670462,1062051971136,11842287271654960,10302235450247712,4076558129523453911952,
  6073757569686,39604148659475370,12165503913150,3091082066788544,2629488554,4098671717384384,33887509547682454,1024312393851072,
  78146,869,1121526872128,3092695094304,10351157811990032,4105459483883993949056,1659344686726,1551487898,
  4098671708542112,673813126,3090417444931953056,9965133671614,658606,1113717609536,10472520941948464,4228914383064008418208,
  942048902,8553909374874,3151183168279744,4959226137222,1024312396800192,78146,869,1087532367936,
  1309061414960,10374718685558304,4109556620857959056,9181,1373,86429,4098671711486144,93,
  155801,8105,12165503913150,1130017395776,1351552333872,3143997985808,4133192619141489280,8797,
  1501,5895602106848189277088,86045,8630776763456,4907388547553178870704,2333,156249,8105,
  12165503913150,1028066311232,11937056292864560,2039140277300,4177451439767569122212,2721860557977756572378125226,6687228640910584524724,46464543275500994,
  12165503913150,3074004285484224,708538,1029125045312,5438499185422927258544,625318,11489016906145023683496743350718,1138519711808,
  628768,2039140277300,4202157852570308201380,86425,6746910057253516881844,610754,2039140278308,4671613916377411830676,
  131801,2061914350628782500,9965133671614,658606,1020278200384,2039140277300,4620099305078938092452,86425,
  7833991930352248505268,708538,1063098908736,3072936022302896,61977,77333,53785,69461,
  1206491040832,626704,2039140277300,4226864265373047286692,86041,6771616470056255958964,32955975888948674,2039140283412,
  4697588504363345540,95193,133721,2061957030299695508,1623222446,526494,1020278233152,2039140277300,
  4644805717881677169572,86041,7858698343154987582388,708538,1114059707456,3072936025252016,63129,78485,
  53913,71125,1401908603968,12206129283072544,2039140278308,4251605035305824506772,87129,7008986859749199192996,
  2480424699266,658606,3108159905183936,2088356762,1114059707456,3072936028201136,63129,78485,
  53913,71125,1138519711808,12255051644928544,2039140278308,4255034525779968660,39897,85849,
  7268577358600413860,101209,2228569522,658606,3074004323839168,641962,1063098908736,3072936031150256,
  63257,78613,53849,71445,1206491040832,624656,2039140278308,4279618012615561876,
  39577,85465,7342865582875746980,100825,413106,2039140283412,4771338964871824004,94233,
  132441,2048624257726612,117081,1623222446,526494,1020278247488,2039140278308,4746704262438666900,
  39577,85465,2048624254787748,100825,9965133671614,641962,1114059707456,3072936034099376,
  63577,78933,54105,69909]
theorem covT2 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 557 :=
  seg_sound covOK 32 25 532 covS2 covT1 (by decide +kernel)
def covS3 : List ℕ := [1206491040832,12401818730496528,2039140283412,4304252715054613124,39513,85977,7588171223363549844,101337,
  1418805666,526494,3074004341555392,509850,1114059707456,3072936037048496,63705,79061,
  56089,71573,1079027104832,1019216486448,2039140277300,4350396372066424996772,11149600600460626982494445163434,8095494034091637616564,
  146141,8316518530096,4932026485102010819488,10826022182899189250292473057190,16601,8105,12165503913150,1079027104832,
  1036203422768,2039140278308,4375137099319534633876,30813,8153582884587250340,8029,146141,8443920515120,
  4932070581923144352,9309,221,155801,8105,12165503913150,1079027104832,1104151154736,
  2039140283412,4399894983797829550980,33053,8268481787627105287060,146141,8579815969840,4956654068758733472,8669,
  1949,156249,8105,12165503913150,9181,9029,1062051971136,11961517473792560,
  2039140286516,4428693616741525832596,1819988890,6711935070785216021428,46464543275500994,12165503913150,3074004288433344,708538,
  1139540107328,3072936072437920,8953406626731252663962301977022,9965133671614,8273317760662,456896493035372126745006,1121526872128,636960,
  2039140286516,4453400029544264913812,86041,6786560430264527258548,610754,2039140276260,5808143134394371031940,131801,
  2061931422500536740,9965133671614,658606,1020278194240,2039140286516,5781300647056064594836,86041,7908111168760465736628,
  708538,1122553165888,3072936075387040,61849,77205,53785,69909,1121526872128,
  12279512825856544,2039140276260,4455867955763036804,39513,85849,7293160845456658084,101209,2228569522,
  658606,3074004326788288,641962,1122553165888,3072936078336160,62745,78101,53849,
  71573,1087532367936,1019216486448,2039140286516,4502812872221620716436,1819988890,8120200446894391460788,147869,
  8494881316912,5890835104367370896,24541,1751830422,18521,8105,12165503913150,1087532367936,
  1095657688112,2039140276260,4527562178087322993540,30813,8219060395483843612580,147869,8486387841072,5915418591202960016,
  8861,221,156121,8105,12165503913150,1113030464576,11985978654720560,2039140297780,
  4552268642105662587780,1010488202,6736641492123899826100,46464543275500994,12165503913150,3074004291382464,708538,1207487843392,
  3072936096030864,56205562479709146542,1623222446,1210748550,628652130036741488860279198,1130017395776,1019216486448,2039140297780,
  4576975063444340491140,4138546680714,8144906859697136439220,147485,8520361724976,6185854018242601600,24157,3859510120326,
  19033,8105,12165503913150,1019569908800,4103768943648,10593730481604148,4578734174367007396,39769,
  84697,116569,1278217376,24281,387195048,131929,9965133671614,658606,
  1028774591552,10789419929028148,6293372629416100516,39769,84697,130649,3074359811611840,53785,
  69205,1019569930304,4103768958992,10618191662532148,4603317661202598564,40025,86425,117081,
  1281181840,26201,390643864,132441,1623222446,526494,1028774591552,10813881109956148,
  6317956116251689636,40025,86425,130905,3074359814560960,53913,69461,1019569933376,
  4103768975360,10642652843460148,4627901148038195876,39385,86041,118233,1284147328,26713,
  393598088,133593,545268894,328846,1028774591552,10838342290884148,6342539603087278756,39385,
  86041,132569,3074359817510080,54425,71125,1019569908800,4103768974368,2039140278308,
  4652493170809651860,94041,86681,7022742490394544804,39449,116569,4102345133088,6801456965107140276,
  92697,148121,390144168,86105,9965133671614,658606,1139189653568,2039140278308,
  6369214393493176980,94041,86681,2048624251453604,39449,77845,130649,1063100260416,
  2048624198369460,92697,138773,53913,46421,1053555614784,4103768986640,2039140278308,
  4677076657645245076,40793,87129,7071909464062773924,38809,117081,4102345155600,6836257963657545396,
  40089,148441,397644952,86873,1623222446,526494,1402487123008,2039140278308,
  6393797880328766100,40793,87129,2048624254402724,38809,77205,130905,1063100260416,
  2048624201318580,40089,78485,54425,71125,1019569908800,4103768982560,2039140283412,
  4701702824148419204,95193,87001,7121084973664366228,40153,116569,4102345133088,6826040451945678516,
  93849,148569,393093288,85465,9965133671614,658606,1207137389632,2039140283412,
  6418432582764872324,95193,87001,2048624263250068,40153,78549,130649,1114061059136,
  2048624204267700,93849,139925,54425,48085,1019569930304,655376,2039140278308,
  4726243631325266580,39897,86105,7391494792893403812,41241,26201,2585620,6860841450504944308,
  40217,101337,400594072,85977,1623222446,526494,1139227992128,2039140278308,
  6442964854008791700,39897,86105,2048624266199204,41241,79637,132889,1063100260416,
  2048624207216820,40217,78613,54105,71445,1019569933376,680960,2039140278308,
  4750827118160859796,39577,85465,7440661766561632932,38809,26713,2591748,6885424937340533428,
  40537,117273,402445448,132633,545268894,328846,1139227992128,2039140278308,
  6467548340844380820,39577,85465,2048624269148324,38809,77205,131353,1063100260416,
  2048624210165940,40537,78933,55769,69909,1019569930304,700432,2039140283412,
  4775453284664033924,94233,86873,7514420762995453588,41817,26201,2585620,6899790912461306548,
  94297,101017,403543192,85657,1623222446,526494,1207175728192,2039140283412,
  6492183043280487044,94233,86873,2048624272472212,41817,80213,132889,1114061059136,
  2048624213115060,94297,140373,55769,46869,1019569933376,658432,2039140283412,
  4800036771505521284,39513,85657,7637338197161602708,41113,26713,2591748,6910008424184978100,
  40665,100953,406498440,85593,545268894,328846,1207199321152,2039140283412,
  6516766530121974404,39513,85657,2048624275421332,41113,79509,133017,1114061059136,
  2048624216064180,40665,79061,54553,71573,12234838674496,48,2047633245236,
  4824569042752389796,39773,23849,2721860557977756572378125226,23517,101081,101085,116569,
  40025,39385,1019569908800,32,2580516,4898320217553715876,39773,23517,
  146137,809,2224440738,147165,24409,40025,39385]
theorem covT3 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 586 :=
  seg_sound covOK 32 29 557 covS3 covT2 (by decide +kernel)
def covS4 : List ℕ := [1036562753600,4613553884192,10985109376461348,4972121179369390724,94233,86681,100825,1325460640,
  148121,396042408,85465,9965133671614,658606,1402655222848,11009570557389348,6545464336661299844,
  94233,86681,86489,3074359838152896,53913,46869,1104534076480,655376,
  2039140276260,4996704666210878084,39513,86105,7416078279737849508,92569,148441,2637844,
  7096492950907218596,39705,101337,409448600,156121,1623222446,526494,1139227992128,
  2039140276260,6570047823502787204,39513,86105,2048624272097444,92569,138645,85273,
  1122554517568,2048624260300964,39705,78101,54105,71573,12260319071296,1019216486448,
  2047633245236,5119570884803052196,7777,23849,11149600600460626982494445163434,23521,31965,8105,
  49829904028111550,9501,9949,1138519711808,12454844861156896,11105376141312544,5194345657264253608,79641,
  148121,101465,163609,3082543244591296,84825,4098671813853376,53913,71445,
  1206491040832,4103769355280,11129837322735136,5218929144099850920,77209,148569,102233,1342895248,
  148441,407838872,80217,80213,165913,1402487491648,11231784390331936,7161024603881351848,
  77209,148569,86489,3082895798370496,54425,69909,1206491040832,12548585816064528,
  1163284,5243512630941338280,78105,101017,7537134880571286168,79513,148441,163737,
  3193548914380992,85273,1122555254848,404889768,78105,78101,55769,71573,
  1019569892416,12601586457477680,11301065588736560,5294405527166406697912,46464543275500994,11623123551942,12165503913150,3074004365479104,
  708538,4098671837433024,2833877686,17,1019569908800,4078280049696,11325526770156080,5292645460892591800,
  77017,146137,116441,1366426784,24281,11489016906210021920860812686270,658606,1020278541376,
  4076863979568,7701827170494259896,77017,146137,161301,130585,107733,1019569930304,
  4078280053776,11349987951084080,5317228947728194232,78745,147865,118361,1369379984,26201,
  1871448007656369840519721902,2155933598,1020278541376,4076863979568,7726410657329849016,78745,147865,161429,
  130713,109461,1019569933376,4078280059904,11374449132012080,5341812434563791544,78361,147481,
  118873,1372335232,26713,628652195034978852929614750,5515747848078,1020278541376,4076863979568,7750994144165438136,
  78361,147481,161941,131225,109077,1036562753600,12626047638405664,984096,
  5366395921402321592,78745,148121,7923112695743326888,140441,116441,161433,3074004368459968,
  130585,109461,1104534076480,4078280106000,984096,5390979408237918904,78361,148569,
  7972279669412414120,140889,118361,4076864476176,7873911578340448952,78361,148441,162069,
  161945,1096719779904,4076864472096,7824744604672206520,78361,148569,163285,130713,
  109077,1019569908800,32,1106980,5415562895079384760,77273,101209,10826954940041689288542436537254,
  24281,99861,161305,115669,1096037673024,12650542804996640,11423371493376544,5440180525646695080,
  79449,148121,102489,161945,3108159958599872,85145,109461,1045050289216,
  1020632064048,11447832674304564,5492056786908666471352,195003651929413158598,3271732302544986184924925126,3072937236480176,3193019091311243576584359874,9409355193466675888,
  17111537296536603186,8105,12165503913150,1045050289216,1020632065072,1106980,5489313355589101240,61469,
  23133,8372785642411008680,30813,2643090876345379014077713574,1019218083888,8299001038172529336,61469,30941,
  53785,8105,12165503913150,1045050289216,1020632078384,1111060,5513896842424703672,61597,
  25373,8446544638846408344,33053,1751780502,1019218083888,8323584525008118456,61597,32669,
  53913,8105,12165503913150,1045050289216,1020632086576,1117188,5538480329260300984,62109,
  25501,8495754292179283592,33181,15809948571798662,1019218083888,8348168011843707576,62109,32285,
  54425,8105,12165503913150,1045050289216,1037624898608,11545677398016548,5563097959830530728,61789,
  23133,101789,3072937248281776,30941,53913,8105,12165503913150,1045050289216,
  1105596223536,1163284,5587681446666128040,63453,25373,8471128125683344024,62237,101405,
  1095659285552,8421952616082186920,63453,32669,54425,8105,12165503913150,1045050289216,
  1020632065072,36,5612264933507605160,61533,23133,145945,100061,130649,
  8105,12165503913150,12294295886912,1019216856112,32,5636848420343194280,7905,24285,
  9111309224610,23521,31965,8105,49829904028111550,1045050289216,48,6120967495732,
  5689708038114990367672,201,30725,425,13060041724380924764630246100146,8105,49829903823670462,9033,
  1130017395776,1444977513520,10399443175722528,4134208395511244432,9181,39389,86045,4132827301614784,
  40413,155801,8105,12165503913150,1062051971136,12010439835648560,2056133107764,4402612270504924836,
  6073757569686,568538025226300114523030,6932543287333508788,427670,46464543275500994,12165503913150,3074004294331584,708538,
  1063104806976,3090008230507696,411026,437711806064401045319850,7950768071312786949479535906450,1951478162,1121526872128,636960,
  2056133107764,4427195757340540580,39385,86041,6957126774169097908,101401,610754,2073125942308,
  4965864340700786324,94041,131801,596472996,116441,9965133671614,658606,1020278194240,
  2056133107764,4670862498706151076,39385,86041,7940466247503798964,101401,708538,1114071503936,
  3149759763958960,61977,78933,53785,69461,1121526872128,12303974006784544,2073125942308,
  4451762172316151444,39897,85849,8569530360539566756,101209,2228569522,658606,3074004329737408,
  641962,1114071503936,3149759766908080,63257,79061,53849,71445,1087532367936,
  1019216486448,2056133107764,4476362731023488676,23517,61597,8643306428839188148,7709,147869,
  8443926413360,5055098983544960672,24413,40349,16601,8105,12165503913150,1087532367936,
  1095657688112,2073125942308,4500929145993227924,9501,63453,8692452821424722596,8029,147869,
  8579827766320,5079947084301323936,9309,39965,155801,8105,12165503913150,1113030464576,
  12034901016576560,2124104423476,5680919442100483732,1659344686726,20302697965736838,6983835708312642228,942048902,46464543275500994,
  12165503913150,3074004297280704,708538,1122582657088,3107080119719072,10159819568271746,32786827646007815322,60061289879312174722,
  321423604558049179677058]
theorem covT4 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 619 :=
  seg_sound covOK 32 33 586 covS4 covT3 (by decide +kernel)
def covS5 : List ℕ := [1130017395776,1019216486448,2124104423476,5705502928941971092,25885,62109,8670203153504199348,7837,
  147485,8486417332272,5940070365805745808,24541,39965,18521,8105,12165503913150,
  1138519711808,4103768965152,10667131017221684,5734234879189410468,39769,84697,116569,1287064736,
  24281,623132840,131929,9965133671614,658606,1028774637632,10862820464645684,6367123090205991588,
  39769,84697,130649,3074359820459200,53785,69205,1206491040832,4103768964112,
  10691592198149684,5758818366025018020,39385,86041,117081,1290036368,26201,626633880,
  132441,1623222446,526494,1028774663232,10887281645573684,6391706577041580708,39385,86041,
  130905,3074359823472832,53913,69461,1138519711808,4103768994848,2073125942308,5783316493534262932,
  94041,86681,8507969212324412068,39449,116569,4102345191456,7057586168830862004,92697,
  148569,626081960,85465,9965133671614,658606,1402655238208,2073125942308,6539207498043324052,
  94041,86681,2082768233854116,39449,80277,130649,1063100260416,2125447871952052,
  92697,140373,53913,46421,1206491040832,658448,2073125942308,5807899980375750292,
  39897,86105,8596461228992300708,41241,26201,2585620,7082169655672348340,40217,
  101337,630689944,85977,1623222446,526494,1139228031040,2073125942308,6565942039982667412,
  39897,86105,2082768245650596,41241,80597,132889,1063100260416,2125447874901172,
  40217,79061,54105,71445,2804935768116739636122259134,39577,2804935768116739636122259134,39577,
  94233,25885,8989,1121526872128,12479306042084896,11154298503168544,6005677546373679784,80601,
  148569,100825,165913,3569260364826816,84825,4098671819790528,53913,71445,
  9965133671614,9965133671614,9965133671614,9965133671614,9965133671614,1079027104832,1020632064048,11472293855232564,
  6030286641037524664,11149600600460626982494445163434,7709,53981,3072937239429296,61661,626025818422703880243874,8105,
  12165503913150,1079027104832,1037619000368,1120292,6054870127873159864,61597,8029,8790781742165738152,
  30813,53981,1019218085936,8741640376293342904,61597,63389,53785,8105,
  12165503913150,1079027104832,1105566732336,1118228,6079453614708752056,62109,8477,8839863356506346136,
  33053,53981,1019218093104,8766223863128932024,62109,63005,53913,8105,
  12165503913150,1079027104832,1097085062192,11570138578944548,6104011493748476584,63453,8029,101405,
  3107080983019696,63389,53913,8105,12165503913150,36673153543670847286890485719323070,24541,24389,
  1121526872128,4103768968224,10716112853986868,6127664563912465060,39769,84697,116569,1292962976,
  24281,720451752,131929,9965133671614,658606,1028774640704,10911802301410868,6416290064009878180,
  39769,84697,130649,3074359826357440,53785,69205,1872027542132212622384402094,1872027542132212622384402094,
  25757,1087532367936,1020632064048,11496755036160564,6227133790357971640,1819988890,7837,55709,
  3072937242378416,63389,7950768071177060152200217070226,8105,12165503913150,1087532367936,1097073265712,1128484,
  6251717277193599672,62109,9693,8913793071656024744,30813,55709,1019218094128,8889320551948509880,
  62109,63005,53785,8105,12165503913150,1130017395776,1020632064048,11521216217088564,
  6276326371845639864,4138546680714,8349,55325,3072937245327536,63005,245875316551697440541314,8105,
  12165503913150,1019569930304,3118184833040,10740514560005684,6367140162274593444,40025,78617,132057,
  4107210653016208,116697,855875728,24921,1623222446,526494,1062760251456,10936204007429684,
  6440873550909606564,40025,78617,132889,3091437622894784,94489,69461,1019569933376,
  3118184868864,10764975740933684,6391723649110190756,39385,78937,132633,4107210656001152,117273,
  858860672,26073,545268894,328846,1062760251456,10960665188357684,6465457037745195684,39385,
  78937,131353,3091437625843904,92953,71125,1019569930304,3118184892432,2073125942308,
  6539241641978031764,40793,78105,8530469931711363748,38809,132057,3118521071632,7180503603200009908,
  40089,56281,4105784600141968,148313,1623222446,526494,1122214508608,2073125942308,
  6563790985081908884,40793,78105,788165796,38809,78101,132889,1114072855616,
  2125448077896884,40089,140373,94617,71125,1019569933376,642048,2073125942308,
  6566317621234495124,39577,78105,8948389207869556388,38809,26073,2064631428100,7205087090041478836,
  40537,85593,866969732,100953,545268894,328846,1122235152448,2073125942308,
  6588374471923396244,39577,78105,791114916,38809,78101,133017,1114072855616,
  2125448080846004,40537,79061,94617,69909,5097849449536,12059362197504560,2039141506100,
  6637541445606113952,610754,2952765389524150744747004838,7227545129594396340,645281164341621750662822,779541249070704025290178,10524121878825726534511944666290,3074004300229824,
  708538,1029125045312,7989633221475041968,779541249070704025290178,152838334575855439522,11327780237746,5114842310720,628768,
  2039141552180,6711291906108706448,63321,86425,7252128616434157236,101785,2185890289729309732412671422,2039141507108,
  7006293748134052496,9561,131801,842473636,116441,9965133671614,658606,1020278200384,
  2039141506100,6799408341727399584,63065,86425,814204084,101785,1631011243219907870566969490,111546990395714554798,
  1063098908736,875888816,61977,61973,53785,69461,5182813633600,626704,
  2039141555252,6750744988104871552,64473,86041,7276712103269746356,101401,56205562479709146542,2039141512212,
  7104627695470765696,10713,133721,854275220,118361,1623222446,526494,1020278233152,
  2039141506100,6823991828562988704,62425,86041,817153204,101401,170312559773113888338050,37470587456073616286,
  1114059707456,881787056,63129,63125,53913,71125,5174317230144,636960,
  2039139792948,6957126774442480276,102361,86041,7327927700839544500,101401,61849,2039141505060,
  8505886444928678528,9753,131801,8606269016172143268,116441,69913,1020278194240,2039139792948,
  7030877234943345300,102361,86041,2048624722822324,101401,61973,77593,1122553165888,
  8604220392303475360,61849,53785,69909]
theorem covT5 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 659 :=
  seg_sound covOK 32 40 619 covS5 covT4 (by decide +kernel)
def covS6 : List ℕ := [8173551978560,12503767223012896,22473109620768,7008359443882230420,93657,155801,9218807563081155216,64537,
  116569,178969,3082543251718336,130649,8167181529152,2048624725771444,93977,140053,
  53913,46421,8241523301440,4103770584080,1270816,7057586169082678916,94233,61849,
  9247513905522677416,156249,117081,4102345153552,7401678161347476148,40537,63193,863670424,
  86873,41813,181273,12613863312448,4102345154592,7426261648178926260,94297,61849,
  859062440,85465,38805,130905,8167205122112,2048624730447028,94297,140373,
  54425,48085,8241523301440,12573046996992528,10739470797844,7082169655922442884,39513,85657,
  9299779422847238804,41113,26201,179097,3193548917944512,132889,8201161270336,2048624731669684,
  40665,79061,55769,46869,5097849449536,12083823378432560,2073125483572,6981710261301416596,
  405113478,20302697965736838,7473379997960402612,942048902,63129,71129,3074004303178944,78809,
  1402849373248,1026293920,2480424699266,94858708245198464396418,14655310092996226,78472559705740882306,8233026897984,4103770571808,
  22473109648416,8507969212570345092,93273,155801,9265934448788442768,8857,116569,4102345154592,
  7500046252436356788,93977,8089,1024211112,86105,92565,123673,12350565843008,
  4102345184288,8581685529339521700,93465,62489,862011560,156249,41237,130649,
  8540894029888,2048624754040996,93465,139541,53913,46869,1104534076480,3118185261072,
  11178759684591136,8538015696490564264,78105,61849,85657,4107210707766416,56281,3132688287648912,
  64857,79509,163737,1122214877248,11280706752187936,8955695966526409384,78105,61849,
  85273,3569455836678336,94617,69909,5097849449536,12108284559360560,2039139792948,7301295590161121940,
  363174,138803228815014941590,7547130458496629428,427670,63257,71449,3074004306128064,79129,
  1139540107328,1076428960,2228569522,116230682626207296690,473902706574025546174098,10211088740770,5174317230144,636960,
  2039139792948,7325879076996715156,102361,86041,7571713945332218548,101401,62745,2039139788836,
  8579636905617654404,117977,131801,1029499044,116441,62741,71577,1020278194240,
  2039139792948,7399629537497580180,102361,86041,887945396,101401,63253,79257,
  1122553165888,1081114784,61849,61845,53785,69909,5097849449536,12132745740288560,
  2039139801140,7473379997998695044,143488115923266867866,1010488202,7598346056070527668,21446196180779658,63577,69913,
  3074004309077184,77593,1207487843392,1080002704,13722061152272814,1623222446,1210748550,37470586897590989214,
  8233026897984,4103768804384,1268768,7500046252474614404,93273,62745,9296680879372045992,156249,
  116569,4102345157664,7622929542912023220,94425,62745,1074346152,85465,39701,
  179097,3067207953472,1272848,9024188292371278500,93465,63193,904238232,156121,
  63189,130649,8167205125184,2048624796563636,94425,140501,54425,48085,
  5097849449536,12157206921216560,2039139801140,7596297432191140484,409244310,4956713833350,7645464405862587060,230022,
  63705,71577,3074004312026304,79257,1207487843392,1087002768,1418805666,10291571110996130,
  3577956961922,1951478162,9965133671614,9965133671614,9965133671614,9965133671614,9965133671614,9965133671614,
  9965133671614,1950550166369788201552358578,2721576264645515925294518954,101465,100825,8594654090331384230896063845018,100825,284244692985653030916746,
  2721576264645515925294518954,101465,100825,8594654090331384230896063845018,100825,284244692985653030916746,102233,117081,
  102233,117081,118233,5123329846336,1019216486448,2047633245236,9122522954195190436,7777,
  61469,11149600600460626982494445163434,23521,31965,8105,49829904028111550,8221,9373,
  54221,54221,54221,17090097149225063218,17090097149225063218,8137,60722,60722,
  60722,60722,60722,60722,60722,1045050289216,48,6120967495732,
  9759644273725932216,7689,201,30725,425,13060041724380924764630246100146,8105,49829903823670462,
  8133,13069692475080137933744,13370287103005917021104,13613233514060679783328,13790296112116509942688,13909710433549786036112,13918350796634235536,10757,
  14033242480491603775360,13992101257135104640,10629,14329719493875969270704,14675609273114283910064,14704433419961490187184,14729139832764229264304,14753846245566968341424,
  14877378309580675523504,14826915497534792368,8133,14851498984370381488,11013,14876082471205970608,11205,14530467803482851287968,
  14998999905375068848,7873,15173855220533864817552,15456983861508489339808,15691660472952090256288,15742102740604624036768,15934196717025485456,26117,
  15983363690699612800,25989,16202566448303065764,41241,16227149935138654884,38809,16300934539509924516,41241,
  16323435258799064740,38809,2048625602150564,41241,79637,2048625605099684,38809,77205,
  2082769472482468,41241,80597,1928979620,38809,78101,16330648121943863960,79513,
  1749688472,79513,79509,16560511438567426499496,16551865359723604648,139865,16601032333392691880,139225,
  5975154819932584,9668981223338,16913607158488311276456,17001649273616676520,26027955422905754,17075468021610468008,855376303312491524545463690,16927821989630976664,
  63581,17323313125836092990384,17397432406924007302064,17421109386215629579184,17359014641479312048,11013,17383598128314901168,11205,
  17481932075660206768,7873,17842147813188441908144,17939944039424205497264,3059063316512,13642057660907886060448,15687337536727081632,8709,
  15643277080857728902048,18048378007777822368,673813126,2039140270116,14082655408528284304292,16817153619148554916,39749,16553296697337948488612,
  2039140275236,15317975988913625580436,1551487898,16629474802768399319972,2039140282404,15910929862035596329860,3038907061130,16678887628373877474212,
  2073125940260,15290928811713095316,1659344686726,64711909425244918662,16618437100699741860,673813126,2039141504036,16200517824646104720,
  413106,8272082973002961140456049202070,16643020587640998564,6073757569686,2039139788836,16421769206167634564,1676264312470,15798807635284870,
  1970268324,673813126,62741,2039140270100,14113012747077796500,40793,86873,5906867280082324,
  6650777856174,2039140270100,14162179720748974740,39897,85977,1699804308,101337,6650777856174,
  2039140281364,15317637745674240644,39513,85977,2048625634971796,101337,6650777856174,2039140270084,
  14235981396856259204,39513,85593,1708657796,100953,545268894,18363864666182616720,148313,
  4085358204944,16423817830054657700,93465,64857,1959087256,85657,41109,18462198613519073952,
  9128220643762,4076864473104,16576448846559193768,77785,148313,163413,18705842827773127680944]
theorem covT6 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 781 :=
  seg_sound covOK 32 122 659 covS6 covT5 (by decide +kernel)
def covS7 : List ℕ := [1019569890352,3058709422112,17581296415880356640,12921453921440324813728,18071937182611661472,1349,4124009379933512096,15614452934010522624928,
  40751234898662574,1020277678128,17776940092018238256,13098516621927344210864,18635308755892101808,453,3094772195297649072,4123751878936289712,
  741,1019569903664,3058709422096,17630463406532567824,12950320961350494290832,18096520669450199696,3077,4124017915872338320,
  5531286197821840,6650777856174,7732019795102,1020277678128,17801523587344343856,13123223034730083287984,18659892242727690928,3333,
  3094780731233526192,4123760414872166832,741,1028063355952,1028771143712,17727781679766283040,12999699609080528733088,18586150318168597152,
  1353,4124188634542694832,17245076161919326741424,8489,40751234898662574,1036562723888,18691400938662432,4078279188496,
  13514407820170070631312,15147525138330870416,10757,15145031073686658540432,1551487898,40751234898662574,3074005098951856,1819988890,
  1020631572528,14777523224858590618544,17406132991247770288,11013,3094343975627121072,741,1104534048816,3058709433360,
  4078279188480,13543309174530610668416,15221275598831739520,10629,15268563120628477634432,7942680281010058,3059063316496,13869188637209764624,
  1121526872128,11891192640686624,4078279188480,1164401412016207012736,5707466193181532800,10629,5707181365968119330688,3038907061130,
  658606,3074004279097536,5238194622346,1020631572544,3659637497769560679360,9686918124483502784,9093,3091663691360625088,
  869,15957755891909714576,9413,4123273866600898960,6650777856174,7732019795102,1096718879792,3059063316512,
  13666764073710625137568,15711921023562670752,11141,15667983493660467979168,4137873494922,1020631572528,14802229637661329695664,17430716478083359408,
  11205,3094352511562998192,741,1062043120688,1139186201632,3076050247696,13567955622404533494672,1501,
  15416801631588627702688,6354894525594,8172129607728,14369884566570645627824,1821,155225,8489,40751234898662574,
  1113024564272,1207133933600,3093037178880,13524084590622843520,8797,1117,15935636274838291421072,208832090506710719599754,
  8231583866928,14394651029661533184944,2269,154585,8489,40751234898662574,1019569890352,18737264590848544,
  2039140270116,13615301147486048011172,16669652698143867556,39749,16182700582120247256996,9128220643762,40751234898662574,3074005105337520,
  39604148659475370,1020631572528,14826936050464068772784,17455299964918948528,8133,3094361047498875312,741,1019569903664,
  616464,2039140270116,13640007560288787090340,86105,16207406994922986334116,413106,2039140270100,14088429260242207380,
  94041,132441,5898331344205204,6650777856174,7732019795102,1020278170672,2039140270116,14107361821331023381412,
  86105,16578003110140687565732,39604148659475370,1020631572528,3072937435177136,61977,77333,54297,
  69653,1019569911856,623616,2039140270116,13664713973091526175652,85465,16232113407725725411236,3630406124978,
  2039140270084,14137647449509856900,95193,133593,5923939148893572,545268894,1078662286,1020278170672,
  2039140270116,14132068234133762458532,85465,16602709522943426642852,39604148659475370,1020631572528,3072937438126256,63129,
  78485,55449,70805,1053555594288,18884031676416528,2039140270100,13621343010422051476,40793,
  86873,16370100476637672044436,82306,7732019795102,3074005123077296,4137873494922,1020631572528,3072937441075376,
  63129,78485,55449,70805,1019569903664,18908492857344528,2039140270100,13645926497260585620,
  39897,85977,16362401792327153300,101337,1418805666,7732019795102,3074005125994672,1819988890,
  1020631572528,3072937444024496,63257,78613,55577,70933,1019569911856,618496,
  2039140270100,13670509984096178836,39577,85657,16411568765995382420,101017,2513714628002,2039140270084,
  14211397910017720964,94233,132633,1705708676,117273,545268894,1078662286,1020278183984,
  2039140270100,14186763207584563860,39577,85657,1702753428,101017,6650777856174,1819988890,
  1020631572528,3072937446973616,63577,78933,55897,71253,1028063355952,1019216486432,
  2039140270116,13788246045641169224612,17087571974322340516,39753,16765368673135829116836,37389192229638578,8163636142112,14419288967210362184608,
  17265810789853225632,9033,17273900308766538916784,8489,40751234898662574,1028063355952,1019216488480,2039140270100,
  13812986772894278861716,32541,16839522213916658694036,5796885254546,8163636142112,14372129527066829472,9309,1629,
  155225,8489,40751234898662574,1028063355952,1019216496672,2039140270084,13837744657372573778820,32989,
  16888986502679540010884,10155109548380546,8163636142112,14396713013902418592,8669,989,154585,8489,
  40751234898662574,1062043120688,3075696601120,1063098900496,13794451730237399696,9185,1505,1501,
  23721,6354894525594,8489,11470453143301194621187373026734,1028063355952,32,16316655943716,13887071859749145723812,
  107977,1349,809,9112599807394,8489,11470453369960728847564218451374,1096037633072,18715896105256480,
  17909662718857744,5223992565227904,1113030464576,11866807927492144,10326730616841760,4080858814704849552,337005954,6073757569686,
  39604148659475370,12165503913150,3150854347297984,2629488554,4132827307513024,33887509547682454,78512547861311336834,1659344686726,
  1551487898,40751234898662574,3108160689081520,1819988890,4098672625716400,942048902,1024313723904176,60722,
  741,1113024564272,1402495437856,17933189618451984,15049225334732022400,8797,1501,85469,
  4098672622767280,1821,155993,8489,40751234898662574,1036562723888,18761725771776544,2039140275236,
  15147107166221553255316,1551487898,16223886526785346083748,9128220643762,40751234898662574,3074005108286640,39604148659475370,1037618508848,
  15716366885754829333408,427670,7667824812661118756935512944046,1104534048816,624656,2039140275236,15171813579024292336532,85465,
  16258878696086660520868,413106,2039140281364,15369524889054671094660,132441,2064782425481626004,6650777856174,7732019795102,
  1020278229040,2039140275236,15342682401716364657556,85465,16654181215571138397092,39604148659475370,1097072774192,3072937493913760,
  61849,77205,54297,71253,1104534048816,18932954038272528,2039140281364,15120969851010171524,
  39513,85977,16389033903092011668,101337,1418805666,7732019795102,3074005128943792,1819988890,
  1097072774192,3072937496862880,62745,78101,55577,71381,1062043120688,1019216486432,
  2039140275236,15221226421701648139156,26027955422905754,16792133952960822451108,147549,8274051200032,15481673210981328937872,417385415847706744247190,
  17241,8489,40751234898662574,1062043120688,1053190358048,2039140281364,15245992884792535696260,32541,
  16782369692420149908,9821,147549,8537348639776,15429227996853166736,8861,1629,155993,
  8489,40751234898662574,8797,10757,1096037633072,18786186952704544,2039140282404,15274834308367997092740,
  3038907061130,16248592948124029893540,9128220643762,40751234898662574,3074005111235760,39604148659475370,1105566240816,3072937520455824,
  56205562479709146542,6650777856174,230022,37470585798351973790,1113024564272,1019216486432,2039140282404,15299540729706674996100,
  855376303312491524545463690,16816840365763567434660,146909,8341998932000,15896331318559826560,24157,46277924101848486790,18393,
  8489,40751234898662574]
theorem covT7 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 810 :=
  seg_sound covOK 32 29 781 covS7 covT6 (by decide +kernel)
def covS8 : List ℕ := [1019569903664,4086776109072,18054390664645156,15247950389291336340,39897,86105,116697,2177693840,
  24921,1743790232,132057,6650777856174,7732019795102,1037271004208,18152235388357156,16003849929733325460,
  39897,86105,132377,3074360699294896,54297,70933,1019569911856,4086776140800,
  18078851845573156,15272533876126929556,39577,85465,117273,2180674688,26073,1747242120,
  132633,545268894,1078662286,1037271004208,18176696569285156,16028433416568914580,39577,85465,
  132697,3074360702244016,55449,71253,1019569903664,4086776175632,2039140281364,15297168578563031684,
  94233,86873,16315283442655646356,41817,116697,4085358196752,16241498838393572004,92569,
  148313,1746739352,85657,6650777856174,7732019795102,1105218736176,2039140281364,16055142350706524804,
  94233,86873,2048625634590868,41817,80213,132377,1097074125872,2048625608048804,
  92569,138645,55449,48213,1019569911856,636928,2039140281364,15321752065404519044,
  39513,85657,16438200876822217364,41113,26073,2589700,16251733421983099556,39705,
  100953,1751295112,85593,545268894,1078662286,1105242329136,2039140281364,16079725837548012164,
  39513,85657,2038432481300,1019569933376,4214222343168,11034031738317348,5095038613556183684,39513,
  85465,100953,1331309696,26073,411292808,85593,545268894,328846,
  1122235152448,11058492919245348,6594631310350172804,39513,85465,86937,3074359844051136,55769,
  71573,41113,79509,132825,1097074125872,2048625610997924,39705,78101,
  55897,71381,12234838672432,32,2056126711844,15346284336651387540,39901,23721,
  1551487898,25885,101721,101725,116697,39577,1019569903664,16,
  2580500,15395452027580990100,39901,25885,147545,681,1415139730,147805,
  24537,39577,12243332138032,1019216486432,2056126711844,15469201770838180500,9505,23721,
  26027955422905754,25889,32605,8489,11470619953472244522277805657774,8989,1019569890352,19034877041541664,
  18296963334144544,15621668067892969022376,9128220643762,38532961194840758,40751234898662574,3074005141095600,39604148659475370,4098672677930160,
  38468141816645286,465,1019569903664,4078280050704,18321424515564064,15568525886409157288,78425,147545,
  117081,2209876112,24921,7667824812670488537233678725038,31666670398018718,1020278539312,4076863979552,16502698386052424360,
  78425,147545,161813,131097,109141,1019569911856,4078280057856,18345885696492064,
  15593109373244754600,77785,146905,118233,2212832384,26073,9148092371759006,1078662286,
  1020278539312,4076863979552,16527281872888013480,77785,146905,162965,132249,108501,
  1053555594288,19059338222469648,985104,15617692860083292840,77785,148313,16625649963962086040,140633,
  117081,162969,3074005144089776,131097,108501,1019569903664,16,1107988,
  15642276346921822888,79641,101337,7002565042874515990521903640470,24921,100373,161817,118037,
  1028063355952,1020632064032,18394808057856548,15745200114834807399336,10847547934614947006146256933558,646475813079353960010422,3072938074030240,627286521152002397492146,
  17226886935698596512,12216201534226466338,8489,40751234898662574,1028063355952,1020632066080,1107988,15691443320595950248,
  61981,24861,16903238502795387544,32541,101900736571271385750,1019218083872,16854037385392497320,61981,
  32349,54297,8489,40751234898662574,1028063355952,1020632074272,1115140,15716026807431547560,
  63133,25309,16952456692062791304,32989,11298601641284230,1019218083872,16878620872228086440,63133,
  31709,55449,8489,40751234898662574,1028063355952,1054617732128,18468191600640532,15740644438001791640,
  63581,24861,100829,3072938082886816,32349,55449,8489,40751234898662574,
  1028063355952,1020632066080,20,15765227924840325784,63261,24861,146457,101469,
  132377,8489,40751234898662574,12277311902768,1019216857120,16,15789811411675914904,9313,
  24925,5796412163730,25889,32605,8489,11470619953472244522277805657774,1028063355952,32,
  6120961597476,15893438557507516048296,1353,31173,809,9112599807394,8489,11470453369960728847564218451374,
  10761,1096037633072,18810648133632544,2073125940260,15194728847611586196,1659344686726,64711909425244918662,16274268285031415460,
  673813126,9128220643762,40751234898662574,3074005114184880,39604148659475370,1097084570672,3107081399878816,10159819568271746,
  134294846045813940989082,41580214230962111106,3579931848066,1113024564272,1019216486432,2073125940260,15219312334453073556,25885,
  63133,16977065786728316580,8221,146909,8537360436256,15453879771317585552,24541,39389,
  17241,8489,40751234898662574,1104534048816,4086776117264,18103347012167204,15838013824952659604,39897,
  86105,116697,2183592080,24921,1861766296,132057,6650777856174,7732019795102,
  1037271030832,18201191735879204,16053016903546072724,39897,86105,132377,3074360705193136,54297,
  70933,1872027542132212622384402094,1872027542132212622384402094,25757,6650777856174,6650777856174,6650777856174,1062043120688,
  1020632064032,18419269238784548,15937389156150687400,26027955422905754,8221,55389,3072938076979360,63069,
  6682807910376250343958155527826,8489,40751234898662574,1062043120688,1054605935648,1116180,15961972642986303144,63133,
  9821,17050799175422004888,32541,55389,1019218087968,17026232760452265640,63133,62429,
  54297,8489,40751234898662574,56205562479709146542,24157,26117,1113024564272,1020632064032,
  18443730419712548,15986624417311838888,855376303312491524545463690,9373,54749,3072938079928480,62429,170312557490020806985346,
  8489,40751234898662574,5097849447472,18835109314560544,2039141504036,16126767364143514256,413106,8272082973002961140456049202070,
  16348018745642194596,6073757569686,9128220643762,97495709276126778530,3074005117134000,2721444385699446966082786218,1037618508848,16643020587658445472,
  9128220643762,1631544899994201744130409106,2224090530,5131835151408,624656,2039141530660,16175934337813464704,63513,
  85465,16372602232479009444,100825,13722061152272814,2039141510164,16298851771992638080,9753,132441,
  1957244052,117081,6650777856174,31666077692531870,1020278229040,2039141504036,16239450214733661840,62617,
  85465,1946667172,100825,388618007427687307831979138,37470586356293620638,1097072774192,1967063200,61849,
  61845,54297,71253]
theorem covT8 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 850 :=
  seg_sound covOK 32 40 810 covS8 covT7 (by decide +kernel)
def covS9 : List ℕ := [8190544819248,19010424357029392,22507216204816,16300934539618468484,93273,155993,1955903616,66713,
  18734596721728,12528738188885536,11103388071476768,9243391050178560640,9753,85465,93465,125337,
  3569260371938496,140697,19387049954368,9317141510685883040,8089,101849,46869,116697,
  178905,3091082932973744,132377,8175680871472,2048625852336292,93465,139541,55449,
  48213,5097849447472,18859570495488544,2039139788836,16397185719332045444,1676264312470,15798807635284870,16446352693003479716,
  673813126,62745,71385,3074005120083120,79065,1105566240816,16,5097849465920,
  12328435187712544,2039141505060,8997556181822669440,62553,85849,9046723155492870820,101209,62745,
  71577,3074004332686528,79257,1122553165888,9071306642329436832,62745,53849,71573,
  1418805666,42154275272698914978,10151419489981058,115698899549709987218,6650777856174,6650777856174,6650777856174,172663934239415394658466,
  30010138335972156832249633365724826,101017,855376125349666163524013706,30010138335972156832249633365724826,101017,855376125349666163524013706,117273,5106342913072,
  1019216486432,2056126711844,17112156178725520020,9505,61981,26027955422905754,25889,32605,
  8489,11470619953472244522277805657774,8093,54797,54797,54797,2981683816484642,2981683816484642,
  8713,43298,43298,43298,43298,43298,1028063355952,32,
  6120961597476,17503442626936505000,8137,1353,31173,809,9112599807394,8489,
  11470453369960728847564218451374,8709,19468653339773970187168,19621009533562994197408,19789836680601749791632,19868073653054431273872,19962781553149041264512,19892138097732526720,
  10629,20111020055573258281888,20259258540925613876128,20288082687772820153248,20312789100575559230368,20386908347519712338848,20309033061959639712,8709,
  20333616548795228832,11141,20212951249902100194192,20431950496131687072,8897,20806917348094389904272,20826310597437481600,25989,
  20898012434042147476,41113,2048626301091988,41113,79509,21057087019239667016600,21001485013027926680,139417,
  7400656279511448,106617428968903584666,21237237909292920546200,21205391378870978200,2233941972356896532345539448714,21449284063893704663968,21523403327909732475808,21547080307201354752928,
  21464456943187845792,11141,21538207403697562272,8897,21869293091498984448928,21942382904932011910048,3059063316496,19818660827448956068752,
  20726952338143765136,9413,20757504513952978822032,2039140270100,20012194421434188350356,21119263815547699860,41477,21049863767685101077396,
  2039140279316,20629854707358898668420,545642930048096011040509834,21101335460312812831636,2039141508116,20895963810249525888,172722432645131132814754,46263974648352264070,
  21018881244414202516,1659344686726,2039140270084,19988500244574290564,39513,85593,2398749828,100953,
  545268894,22100554665189212816,5811427757474,22312979088437147198368,1019569891360,3058709422096,21637573144687780624,19369827654419293963152,
  21956128102655386256,3077,4125358057822740880,20728680367105772544912,1619661982,1020277678112,21784049821679985440,19497477486621176464288,
  22224497833935299232,1029,3096018441985843616,4125177380401766816,613,1036556822560,1037264609296,21734899936867492624,
  19423375448117820949392,22175347932141773456,3081,4125434881230889376,21371047099976950211488,8361,1619661982,1053555557408,
  22238272173224464,4078279188480,19740423837924411679616,20506725268586619520,10629,20580441873217484022656,7942680281010058,1619661982,
  3074005526578336,12447362236142474,1020631572512,20336466079867181507488,21486991806120714912,11141,3095760941156721056,613,
  1096022885408,1105212343312,3093037178880,19769282341901656105856,1117,20654561120161628283792,545453543186452922182848394,8189116538912,
  20151202285493119919008,1309,154777,8361,1619661982,1019569891360,22259674644480528,2039140270100,
  19791912790208509625236,21045513355043881620,41477,20951038125010063322004,5811427757474,1619661982,3074005530011808,1551487898,
  1020631572512,20361172492669920584608,21511575292956304032,8709,3095769477092598176,613,1019569899552,618496,
  2039140270100,19816619203011248706452,85657,20975744537812802399124,10295059242108322,2039140270084,19963916757735752324,94233,
  132633,7357976579736964,545268894,810161294,1020278171680,2039140270100,20036900834236927427476,85657,
  21074570180487840154516,1551487898,1020631572512,3072938193100960,61849,77205,54169,69525,
  1036556822560,1019216486416,2039140270100,19866032037152668631956,21217597762884158100,41481,21163118645276848745364,97521088449959316898,
  8172129607696,20175891626430023639952,21371261627488789136,10761,21399871246824159437728,8361,1619661982,1036556822560,
  1019216490512,2039140270084,19890798500243556189060,32029,21212591517640508508036,1381390241154,8172129607696,20100090495751004816,
  8861,1181,154777,8361,1619661982,1096022885408,3092683534352,1097072762880,
  19817440148709089920,8801,1121,1117,23081,545453543186452922182848394,8361,6631770952862,
  1036556822560,16,16325149409300,19940151370173406495636,108553,3077,681,23738492904936594,
  8361,6633931019422,1053555557408,22284135825408528,2039140279316,20582535071761960551300,545642930048096011040509834,20992232639751807110036,
  5811427757474,1619661982,3074005532960928,1551487898,1054605444128,20781181493244601099152,673813126,628652204670323061221796254,
  1096022885408,1019216486416,2039140279316,20607241493100638454660,2233941972356896532345539448714,21189883925101833227156,147101,8240077341712,
  20694743401297099285376,27839183373345394310,17433,8361,1619661982,10629,1019569899552,4095272519680,
  21894796070343188,20533434202748437124,39513,85657,116313,2640701568,25113,860168,
  1104534048816,18985963176101392,18248040972288528,15519393056463794840,79513,148313,101017,163545,
  3091082928795824,86617,4098672666144944,55449,71381,131673,545268894,810161294,
  1054263837728,21919257251271188,2392473732,39513,1019569911856,3101191999488,18127808193095204,16053051047365513876,
  39577,78105,131673,4115750440439936,116313,1958842496,25113,545268894,
  1078662286,1096745913392,18225652916807204,16077600390469390996,39577,78105,132825,3108516295322800,
  94425,71253,85657,131865,3074361153463456,54169,70421,12234838673440,
  16,2073113645076,20558017689592873604,39517,23081,545642930048096011040509834,25757,101913,
  101917,116313,1019569899552,0,2580484,20582601899614618244,39517,25757,
  147097,41,337005954,147997,24153,12251825604640,1019216486416,2073113645076,
  20607184663269950084,8993,23081,2233941972356896532345539448714,25761,32797,8361,1619661982,
  1019569891360,22361597647749648,21941679292416528,20735903755235289539480,5811427757474,1487310502,1619661982,3074005542176928,
  1551487898,4098673114400928,6073757569686,1041,1019569899552,4078280052736,21966140473836048,20657316197365068440,
  77977,147097,117273,2649297024,25113,628652158141622596452527006,55663706115472495758,1020278540320,
  4076863979536,20976901526192333464,77977,147097,161685,130969,108693,1019569899552,
  0,1110020,20681899684206555800,79513,100953,466675578075004124328405894,25113,100245,
  161689,117909]
theorem covT9 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 936 :=
  seg_sound covOK 32 86 850 covS9 covT8 (by decide +kernel)
def covS10 : List ℕ := [1036556822560,1020632064016,22015062835200532,20810022993643512669080,102215057537538363046,102191256146597778598,3072938510499984,23813029897850274,
  21332337773334160016,7316349959025562130,8361,1619661982,1036556822560,1020632068112,1110020,20731066657877734040,
  61853,24349,21180799356061164168,32029,27827819099456148614,1019218083856,21156156117695079064,61853,
  31901,54169,8361,1619661982,1036556822560,1020632068112,4,20755709896249713288,
  62749,24349,146329,101021,131865,8361,1619661982,12311291667488,
  1019216859152,0,20780293383085302408,8865,25117,1380376482434,25761,32797,
  8361,1619661982,1036556822560,16,6120964546580,20908848627782609019800,3081,31749,
  681,23738492904936594,8361,6633931019422,10633,2234200892574,1096022885408,1020632064016,
  22039524016128532,20829468892718909080,2233941972356896532345539448714,8093,54941,3072938513449104,62621,6518642936623058049878784435917442,
  8361,1619661982,25989,2234200892574,2235665746999286297299454758538,2235665746999286297299454758538,5114836379680,1019216486416,
  2073113645076,21242181973032223364,8993,61853,2233941972356896532345539448714,25761,32797,8361,
  1619661982,55501,55501,55501,7290400715614441234,7290400715614441234,9417,25874,
  25874,25874,1036556822560,16,6120964546580,21559717954808709784,8713,3081,
  31749,681,23738492904936594,8361,6633931019422,9413,22729899795591805502352,22783430363777680835472,
  22878138263872295117696,22906962410719501394816,22976963923619175506832,23051083170563319767952,23079907317410526045072,23129320151551934178192,23037800100760167056,9413,
  23029499423959913964416,23111550561263985296,10241,23302265015563302790016,23354800490296249099144,8117674972815752,7942680280590218,23411419359015480730504,
  23524622739323875615632,23598741986268028724112,23622418965559651001232,23554053324295496336,10241,23845806107182183588752,23894189507812474921872,2039140270084,
  22952257510816445154180,23282610657159168644,41349,23347560115660247286660,23919732691025756800,83346,24116547214501184594832,1019569893392,
  3058709422080,23653419761428439808,22680486961450400318336,23873640075843134080,2949,4126023860832952704,23273440868716096512896,2217826849934,
  1020277678096,23750729439274967824,22645496460136121104,1019569899552,3058709422080,21686740135339991808,19398729008779834000256,21980711589493924480,
  2949,4125366593761567104,7229937573028224,545268894,810161294,1020277678112,21808633317006091040,19425058606390149920,
  1019569911856,3058709422080,17679630397184779008,12975078845828789207936,18121104156288737920,2949,4124026451811164544,5548358078423424,
  545268894,1078662286,1020277678128,17826107082670449456,13082516863215698736,1019569933376,3058709422080,9984996360113726208,
  201880609645667451776,10623140671410463360,2949,4121422991345049984,2176663147438464,545268894,328846,1020277678144,
  10156056549418967872,471183837364716352,3,11776515928674263744,1413,3092390669096509888,4121063058733916608,869,
  18684475729563280048,3525,3094789267169403312,4123768950808043952,741,22249081320770888352,3461,3096026977921720736,
  4125185916337643936,613,24019092372950999696,1733,3096641565325517200,4125894399100969360,293,1053543755792,
  1054251540480,23701596617834865408,22709345456891708867456,23969959543020380800,2953,4126058004570562960,23446385775407127061392,7721,
  2217826849934,1019569893392,23996418490368512,2039140270084,22880231470952703837060,23258027170323579524,41349,8074995281883524,
  5097849448480,22308597006336528,2039141508116,20871380323412214400,172722432645131132814754,46263974648352264070,20920547297082418836,1659344686726,
  5811427757474,95965223466309129999506,3074005535910048,1551487898,1054605444128,21018881244416901776,5811427757474,1591465560698988781708688069250,
  23742103075989906,83346,2217826849934,3074005739401360,7942680281010058,1020631572496,22988641091243582224,1019569899552,
  22333058187264512,2039140270084,19742665376244941444,39513,85593,20934964487661291140,100953,83346,
  810161294,3074005538867360,3038907061130,1020631572512,3057647984672,1019569911856,18957415219200512,2039140270084,
  13695144686535230084,39513,85593,16460786955261185668,100953,83346,1078662286,3074005131901104,
  1010488202,1020631572528,3057647984688,1019569933376,12426279911424512,2039140270084,1526335774754980484,39513,
  85593,7659915739582109316,100953,83346,328846,3074004344507584,312202,1020631572544,
  3057647984704,3,63897,79253,56217,71573,63705,79061,
  56025,71381,62745,78101,55065,70421,23527421213554238096,9413,
  3096469423920046480,293,1053543755792,1019216486400,2039140270084,22904937892291378791300,23307194143994757764,41353,
  23386712912068983649156,83346,8189116538880,23017146204754643559296,23436291593617859200,10633,23475209922254333338512,7721,
  2217826849934,1053543755792,0,16342136340484,22929644374104770397060,109257,2949,41,
  337005954,7721,152393840238865700769166,1019569893392,24024957950853632,23776267862016512,23280681268959903622024,83346,
  6865978350866070,2217826849934,3074005742719120,7942680281010058,4098673332637840,1659344686726,1745,1053543755792,
  1020632064000,23825190223872516,23305387698834514453384,1933451124715233939955046043030,471633450287601779542070422,3072938728734848,341233554,23397367739463230080,
  2411995919150386690,7721,2217826849934,1053543755792,0,6120970444804,23330094120173195305864,2953,
  32453,41,337005954,7721,152393840238865700769166,8450,1053543755792,0,
  6120970444804,23575563875327017608,9417,2953,32453,41,337005954,7721,
  152393840238865700769166,24360523032036657562496,24389347178883863839616,24434642270444871721856,24463466417292077998976,24365308389914419840,10433,24512879242897558856576,
  24414475363588301440,10433,24611704895531170898816,24635381874822793175936,24684794700428271084416,1019569889280,24611151766841303808,24440091611863941888,
  24190159409381376768,1019569889296,24070314869666980624,23604252770776351504,22518481727206195984,1019569889312,22300303206187377440,21588406154035692320,
  19199709866675405600,1019569889328,18735696383902065456,17532129425228268336,12758834099729204016,1019569889344,11827734197266391872,9788328397505004352,
  33973863232,3,12735271559672095424,11801099415512801984,1,3092723215017370048,4121790036469801408,3294870523208128,
  869,19176145110652478128,18709059216401818288,193,3094959630273208752,4124197170478571952,6009298533212592,741,
  22494915833486500512,22273664807609426592,1217,3096111981646111136,4125443417166766496,7434799998689696,613,24166592938318357136,
  24043675859789537936,2561,3096692425297551760,4126066540506440080,8151818697892240,293,24658262675036037760,24584512570190193280,
  2753,3096863144020992384,4126262867055206784,8467648381378944,37]
theorem covT10 : TblOK covSp (PHP 5 4) (RUPResearch.CatalogCoverage.OrbitCatalog reps) iv54 vars54 1005 :=
  seg_sound covOK 32 69 936 covS10 covT9 (by decide +kernel)
theorem php54_catalog_cover_compact : ∀ C, IsRUP (PHP 5 4) C →
    (¬ ∃ l ∈ C, negLit l ∈ C) → ∃ M ∈ RUPResearch.CatalogCoverage.OrbitCatalog reps, M ⊆ C :=
  cov_catalog covOK covT10 (by decide : 1004 < 1005) (rfl : covSp.lookT 1004 = some 1152920405095219200) rfl
end CovMain

-- part: Final
section Final
open PEqualNP.ProofComplexity PEqualNP.Search
section FinalGlue
theorem robS_iff {W : Type} (G : Set (Clause W)) :
    ∀ (k : ℕ) (S : Set (Literal W)), RobS G k S ↔ L_meta_9208.RobS G k S
  | 0, _ => Iff.rfl
  | k + 1, S => by
    simp only [RobS, L_meta_9208.RobS, robS_iff G k]
theorem rob_bridge {G : Set (Clause (Fin 5 × Fin 4))} (h : RobS G 5 ∅) :
    L_meta_9208.RobS G 5 ∅ :=
  (robS_iff G 5 ∅).mp h
def originals : Finset (Clause (Fin 5 × Fin 4)) := {{((0,0),true),((0,1),true),((0,2),true),((0,3),true)},{((0,0),false),((1,0),false)}}
theorem original_member : ∀ C ∈ originals, C ∈ PHP 5 4 := by
  intro C member
  simp only [originals,Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl
  · exact Or.inl ⟨0,by decide +kernel⟩
  · exact Or.inr ⟨0,1,0,by decide +kernel,by decide +kernel⟩
theorem reps_split : reps = insert learnedFirst (remainingReps ∪ originals) := by
  decide +kernel
theorem reps_certs : ∀ M ∈ reps, L_meta_9208.RobS (insert M (PHP 5 4)) 5 ∅ := by
  intro M hM
  rw [reps_split] at hM
  rcases Finset.mem_insert.mp hM with rfl | rest
  · exact rob_bridge learned_first_compact
  · rcases Finset.mem_union.mp rest with h | h
    · exact rob_bridge (remaining_roots_compact M h)
    · rw [Set.insert_eq_of_mem (original_member M h)]
      exact rob_bridge php54_rob5_base_compact
theorem orbit_roots_compact : ∀ C ∈ RUPResearch.CatalogCoverage.OrbitCatalog reps,
    L_meta_9208.RobS (insert C (PHP 5 4)) 5 ∅ :=
  RUPResearch.CatalogCoverage.orbit_rob reps reps_certs
theorem php54_ge8_compact : ¬ ∃ ρ : List (Clause (Fin 5 × Fin 4)),
    IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 7 := by
  apply AuditGlue.php54_ge8_conditional (RUPResearch.CatalogCoverage.OrbitCatalog reps)
    (rob_bridge php54_rob5_base_compact) php54_catalog_cover_compact
  intro C member
  simpa only [Set.union_singleton] using orbit_roots_compact C member
end FinalGlue
end Final

end PEqualNP.Outside.L_pcx_726

theorem PEqualNP.Outside.L_pcx_726 : ¬ (∃ ρ : List (PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)), PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP (4 + 1) 4) ρ ∧ (∅ : PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)) ∈ ρ ∧ ρ.length ≤ 7) := by
  exact PEqualNP.Outside.L_pcx_726.php54_ge8_compact
