import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Defs

namespace PEqualNP.Outside.L_meta_109265_aux

abbrev Incidence (u v : Fin 13) : Prop := (u.val + v.val) % 13 ∈ [0, 1, 3, 9]

def activeEdge (z : Fin 26 → Bool) : Prop :=
  ∃ u v : Fin 13, Incidence u v ∧
    z (Fin.castAdd 13 u) = true ∧ z (Fin.natAdd 13 v) = true

def generators : List (List ℕ) := [
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 25, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24],
  [0, 3, 6, 9, 12, 2, 5, 8, 11, 1, 4, 7, 10, 13, 16, 19, 22, 25, 15, 18, 21, 24, 14, 17, 20, 23],
  [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 2, 9, 10, 6, 5, 11, 8, 3, 4, 7, 12, 13, 14, 15, 22, 23, 19, 18, 24, 21, 16, 17, 20, 25]
]

def inverseGenerators : List (List ℕ) := [
  [12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 13],
  [0, 9, 5, 1, 10, 6, 2, 11, 7, 3, 12, 8, 4, 13, 22, 18, 14, 23, 19, 15, 24, 20, 16, 25, 21, 17],
  [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 2, 9, 10, 6, 5, 11, 8, 3, 4, 7, 12, 13, 14, 15, 22, 23, 19, 18, 24, 21, 16, 17, 20, 25]
]

def perm (k : Fin 4) (i : Fin 26) : Fin 26 :=
  Fin.ofNat 26 ((generators.getD k.val []).getD i.val 0)

def inversePerm (k : Fin 4) (i : Fin 26) : Fin 26 :=
  Fin.ofNat 26 ((inverseGenerators.getD k.val []).getD i.val 0)

lemma inverse_left : ∀ (k : Fin 4) (i : Fin 26), inversePerm k (perm k i) = i := by
  decide +kernel

lemma inverse_right : ∀ (k : Fin 4) (i : Fin 26), perm k (inversePerm k i) = i := by
  decide +kernel

lemma bijective (k : Fin 4) : Function.Bijective (perm k) :=
  ⟨(show Function.LeftInverse (inversePerm k) (perm k) from inverse_left k).injective,
    (show Function.RightInverse (inversePerm k) (perm k) from inverse_right k).surjective⟩

def pointOf (a b : Fin 26) : Fin 13 :=
  Fin.ofNat 13 (if a.val < 13 then a.val else b.val)

def lineOf (a b : Fin 26) : Fin 13 :=
  Fin.ofNat 13 (if a.val < 13 then b.val else a.val)

abbrev OrientedEdge (a b : Fin 26) : Prop :=
  Incidence (pointOf a b) (lineOf a b) ∧
    ((a = Fin.castAdd 13 (pointOf a b) ∧ b = Fin.natAdd 13 (lineOf a b)) ∨
     (b = Fin.castAdd 13 (pointOf a b) ∧ a = Fin.natAdd 13 (lineOf a b)))

abbrev PreservesEdges (p : Fin 26 → Fin 26) : Prop :=
  ∀ (u v : Fin 13), Incidence u v →
    OrientedEdge (p (Fin.castAdd 13 u)) (p (Fin.natAdd 13 v))

set_option maxHeartbeats 0 in
lemma perm_preserves : ∀ k : Fin 4, PreservesEdges (perm k) := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma inverse_preserves : ∀ k : Fin 4, PreservesEdges (inversePerm k) := by
  decide +kernel

lemma transfer {p : Fin 26 → Fin 26} (hp : PreservesEdges p) (z : Fin 26 → Bool) :
    activeEdge (z ∘ p) → activeEdge z := by
  rintro ⟨u, v, hinc, hpoint, hline⟩
  obtain ⟨himage, horder⟩ := hp u v hinc
  refine ⟨_, _, himage, ?_, ?_⟩
  · rcases horder with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [← ha]
      exact hpoint
    · rw [← ha]
      exact hline
  · rcases horder with ⟨_, hb⟩ | ⟨_, hb⟩
    · rw [← hb]
      exact hline
    · rw [← hb]
      exact hpoint

lemma invariant (k : Fin 4) (z : Fin 26 → Bool) :
    activeEdge (z ∘ perm k) ↔ activeEdge z := by
  constructor
  · exact transfer (perm_preserves k) z
  · intro hz
    apply transfer (inverse_preserves k) (z ∘ perm k)
    have cancel : (z ∘ perm k) ∘ inversePerm k = z := by
      funext i
      simp only [Function.comp_apply, inverse_right]
    rwa [cancel]

def orbitWords : List (List (List (Fin 4))) := [
  [[], [1, 1, 0, 0, 3, 0, 1], [1, 1], [0, 1], [0, 1, 0, 0, 3, 0, 0], [1, 1, 0, 0, 3, 0], [0, 0, 2, 3, 0, 1, 2], [0, 0, 2, 3, 0, 2], [1], [0, 1, 1], [0, 0, 3, 1, 0, 1, 0], [0], [], [0, 0, 2, 3, 0, 0, 1, 1], [], [0, 0, 2, 3, 0, 0, 1], [1, 0, 2, 3, 0, 2], [1], [1, 1], [0, 1, 0, 1, 3, 0], [0, 2, 3, 0, 2], [0, 0, 2, 3, 0, 0], [0, 0, 3, 1, 0, 2], [0, 1, 2, 3, 0], [0, 0, 0, 3, 0, 1, 0]],
  [[2, 0, 2], [0, 0, 1, 1, 0, 3, 0, 0], [0, 1, 0, 1], [0, 1, 2, 0, 2], [0, 1, 0, 0, 3, 0], [1, 1, 0, 0, 3], [2, 0, 0, 2, 3, 0], [0, 0, 2, 3, 0, 0, 2], [1, 2, 0, 2], [1, 1, 0, 0], [0, 0, 3, 1, 0, 1], [0, 0, 2, 3, 1, 0, 0, 1], [2, 0], [0, 0, 3, 0, 1, 0], [0, 0, 1, 2, 3, 0, 1], [0, 1, 2], [0, 1, 0, 1], [0, 1, 0, 1, 3], [0, 2, 3, 0, 0, 2], [0, 0, 2, 3, 0], [0, 0, 3, 0, 1, 0], [0, 1, 2, 3], [0, 0, 0, 3, 0, 1], [0, 2]],
  [[2, 0, 0, 2], [0, 0, 1, 1, 0, 3, 0], [1, 0, 1, 0, 0], [0, 0, 1, 0, 0], [0, 1, 0, 0, 3], [0, 0, 3, 0, 1], [2, 0, 0, 2, 3], [0, 0, 1, 3, 0, 1, 0], [0, 1, 0, 0], [1, 1, 0], [2], [0, 0, 3, 0, 1], [0, 0, 1, 3, 0, 0, 1], [0, 1, 0, 0], [1, 0, 1, 2], [0, 2, 3, 1, 0], [0, 0, 0, 0, 3, 0], [0, 0, 2, 3], [0, 0, 3, 0, 1], [0, 1, 0, 0, 3], [1, 0, 1, 2, 3], [0, 0, 2], [0, 0, 3, 0, 0, 1, 1]],
  [[0, 0, 0, 0, 3], [0, 0, 1, 1, 0, 3], [1, 0, 1, 0], [0, 0, 1, 0], [0, 0, 0, 0, 0, 3], [0, 0, 2, 3, 0, 0, 1, 2], [0, 0, 3, 1, 0], [0, 0, 1, 3, 0, 1], [0, 1, 0], [0, 0, 2, 3, 1, 0, 0], [1, 0, 1, 3, 0, 1], [0, 1, 0], [1, 0, 1, 0], [0, 2, 3, 1], [0, 0, 0, 0, 3], [0, 0, 3, 0, 2], [0, 0, 0, 3, 0], [0, 0, 2, 3, 0, 3], [0, 0, 1, 2, 3, 0], [0, 1, 0], [0, 0, 2, 3, 0, 1, 1], [0, 2]],
  [[1, 1, 0, 1], [0, 0, 3, 0, 0, 3], [1, 0, 1], [0, 0, 1], [0, 0, 3, 0, 0, 0], [0, 1, 0, 0, 3, 1, 0], [0, 0, 3, 1], [0, 1, 0, 0, 3, 0, 0, 0], [1, 0, 2, 3, 0], [0, 1], [1, 0, 1], [0, 3, 1], [0, 0, 0, 0, 2, 3, 0], [0, 0, 3, 0, 0, 0], [0, 0, 0, 3], [0, 3, 0, 0, 3], [0, 0, 1, 2, 3], [0, 1], [0, 0, 3, 0, 3, 0], [0, 0, 2], [0, 0, 2, 3, 1, 0]],
  [[1, 0, 1, 0, 0, 1], [0, 0, 3, 0, 3], [0, 1, 0, 0, 1], [2, 0, 1, 2], [0, 0, 3, 0, 0], [0, 1, 0, 0, 3, 1], [0, 0, 2, 3, 1, 0, 2], [1, 2], [1, 1, 2, 0], [0, 2, 3, 1, 0, 2], [0, 0, 0, 0, 2, 3], [0, 0, 3, 0, 0], [0, 0, 0, 2, 3, 0], [0, 2, 3, 1, 0, 1], [0, 0, 3, 0, 3], [0, 0, 1, 2], [0, 0, 3, 0, 3], [0, 0, 0, 2], [0, 0, 2, 3, 1], [1, 0, 2, 3]],
  [[0, 1, 0, 0, 1, 1], [0, 0, 1, 3, 0, 0], [0, 0, 1, 1, 0], [1, 0, 0, 0], [0, 0, 3, 0], [0, 0, 3, 0, 0, 1], [1, 1, 2], [1, 1, 2, 0, 3], [0, 2, 3, 0, 0, 0], [0, 0, 3, 0], [0, 0, 0, 2, 3], [0, 3, 0, 3, 0], [0, 0, 1, 3, 0, 0], [0, 0, 1, 0, 0], [0, 0, 1, 2, 3], [0, 0, 0, 0, 2], [0, 0, 3, 0, 0, 1], [0, 0, 3, 0], [1, 0, 2]],
  [[1, 0, 0, 1, 1], [0, 0, 1, 3, 0], [0, 0, 1, 1], [1, 0, 0], [0, 0, 3], [0, 2, 3, 0, 1], [0, 2, 3, 0, 0], [0, 0, 3], [0, 0, 0, 3, 0, 2], [0, 3, 0, 3], [0, 0, 1, 3, 0], [0, 0, 1, 0], [0, 0, 1, 3, 0], [1, 0, 0, 1, 1], [0, 0, 2, 3, 0, 1, 2], [0, 0, 3], [0, 0, 1, 0], [0, 0, 1, 1]],
  [[0, 0, 0, 0, 0], [0, 0, 1, 3], [1, 0, 0, 1], [1, 0], [0, 2, 3, 0], [0, 0, 2, 3, 0, 2], [1, 0, 3, 0, 1], [0, 1, 0, 3, 0], [0, 0, 1, 3], [0, 0, 1], [0, 0, 1, 3], [0, 0, 0, 0, 0], [0, 0, 1, 3, 0, 1, 1], [0, 0, 2, 3, 0, 0], [0, 0, 1], [1, 0, 0, 1], [0, 3, 0, 1]],
  [[0, 0, 0, 0], [0, 0, 1, 0, 3], [0, 1, 0, 3], [0, 0, 2, 3, 0, 0, 2], [0, 0, 3, 1, 0, 0], [0, 1, 0, 3], [1, 0, 1, 3, 0], [0, 1, 2], [0, 0, 3, 0, 2, 3], [0, 0, 0, 0], [0, 0, 2, 3, 0, 1], [0, 0, 2, 3, 0], [2, 0, 1], [0, 1, 1, 0], [0, 0, 0, 3, 0, 3], [0, 2, 3]],
  [[0, 0, 0], [0, 0, 1, 0, 2, 3, 0, 2], [0, 0, 3, 1, 0], [0, 1, 3], [1, 0, 1, 3], [0, 0, 0], [0, 0, 2, 3, 1, 0, 1], [0, 0, 0], [0, 0, 3, 1, 0], [0, 0, 2, 3], [0, 0, 1, 2], [0, 1, 1], [0, 2, 3, 0, 0, 1, 0], [0, 3, 0, 0], [0, 0, 1, 3, 0, 1, 0]],
  [[0, 0], [0, 1, 2, 3, 0, 2], [0, 2, 3, 0, 0, 3], [0, 0], [0, 0, 3, 1, 0, 1, 0], [0, 0], [0, 0, 3, 1], [1, 0, 3, 0], [1, 0, 0], [1, 1, 0, 0], [0, 2, 3, 0, 0, 1], [0, 3, 0], [0, 0, 1, 3, 0, 1], [0, 0, 3, 1]],
  [[0, 0, 3, 1, 0, 1], [0], [0, 0, 3, 1, 0, 1], [0], [0, 0, 2, 3, 1, 0, 2], [1, 0, 3], [1, 0], [1, 1, 0], [0, 3, 0, 0, 1], [0, 3], [0, 0, 2, 3, 0, 0, 0], [1, 1, 0, 3], [0, 1, 2, 3, 0, 0]],
  [[2], [2, 0, 0, 3, 0, 1, 0], [1, 1, 2], [0, 1, 2], [0, 0, 2, 3, 1, 0, 0, 3], [0, 0, 2, 3, 1, 0, 0], [0, 0, 2, 3, 0, 1], [0, 0, 2, 3, 0], [1, 2], [0, 1, 1, 2], [0, 0, 2, 3, 0, 1, 1], [0, 2]],
  [[2, 0], [0, 0, 2, 3, 0, 0, 3], [1, 1, 2, 0], [0, 1, 2, 0], [0, 1, 2, 0, 3], [0, 1, 1, 2, 0, 3], [0, 0, 2, 3, 0, 1, 0], [0, 0, 2, 3, 0, 0], [1, 2, 0], [0, 1, 1, 2, 0], [2, 0, 0, 3, 0, 1]],
  [[2, 0, 0], [0, 0, 1, 1, 0, 3, 0, 2], [1, 1, 2, 0, 0], [0, 1, 2, 0, 0], [1, 2, 0, 0, 3], [0, 0, 3, 0, 1, 2], [2, 0, 0, 3], [0, 0, 2, 3, 0, 0, 0], [1, 2, 0, 0], [1, 1, 0, 2]],
  [[2, 0, 0, 0], [2, 0, 0, 3, 1], [2, 0, 1, 1], [0, 0, 1, 0, 2], [1, 2, 0, 0, 3, 0], [0, 0, 2, 3, 0, 0, 1], [2, 0, 0, 3, 0], [0, 0, 1, 3, 0, 1, 2], [0, 1, 0, 2]],
  [[1, 1, 0, 1, 2], [2, 0, 0, 3, 1, 0], [1, 0, 1, 2], [0, 0, 1, 2], [2, 0, 0, 3, 0, 3], [0, 0, 2, 3, 0, 0, 1, 0], [0, 0, 2, 3, 1], [0, 0, 1, 0, 2, 3, 0, 1]],
  [[1, 1, 0, 1, 2, 0], [0, 0, 3, 0, 2, 3], [1, 0, 1, 2, 0], [2, 0, 1], [0, 0, 3, 0, 0, 2], [1, 2, 0, 0, 3, 1], [0, 0, 2, 3, 1, 0]],
  [[1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 0, 3], [0, 1, 2, 0, 1], [2, 0, 1, 0], [0, 0, 3, 0, 2], [0, 0, 2, 3, 1, 0, 3]],
  [[1, 0, 0, 1, 1, 2], [0, 0, 1, 3, 0, 2], [0, 0, 1, 1, 2], [1, 0, 0, 2], [0, 0, 2, 3]],
  [[0, 0, 0, 0, 0, 2], [0, 0, 1, 2, 3], [1, 0, 0, 1, 2], [1, 0, 2]],
  [[0, 0, 0, 0, 2], [0, 0, 1, 0, 2, 3], [1, 2, 0, 1]],
  [[0, 0, 0, 2], [0, 0, 1, 0, 2, 3, 0]],
  [[0, 0, 2]],
  []
]

def orbitWord (i j : Fin 26) : List (Fin 4) :=
  let a := min i.val j.val
  let b := max i.val j.val
  (orbitWords.getD a []).getD (b - a - 1) []

def wordAction (w : List (Fin 4)) : Fin 26 → Fin 26 :=
  w.foldr (fun k acc => perm k ∘ acc) id

abbrev ReachesRepresentative (w : List (Fin 4)) (i j : Fin 26) : Prop :=
  let g := wordAction w
  ({g i, g j} : Finset (Fin 26)) = {0, 1} ∨
    ({g i, g j} : Finset (Fin 26)) = {0, 13} ∨
    ({g i, g j} : Finset (Fin 26)) = {0, 15}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma orbit_words_correct :
    ∀ i j : Fin 26, i ≠ j → ReachesRepresentative (orbitWord i j) i j := by
  decide +kernel

end PEqualNP.Outside.L_meta_109265_aux

open PEqualNP.Outside.L_meta_109265_aux in
theorem PEqualNP.Outside.L_meta_109265 :
  (let I : Fin 13 → Fin 13 → Prop := fun u v => (u.val + v.val) % 13 ∈ [0, 1, 3, 9]
   let f : (Fin 26 → Bool) → Prop := fun z =>
     ∃ u v : Fin 13, I u v ∧ z (Fin.castAdd 13 u) = true ∧ z (Fin.natAdd 13 v) = true
   let P : List (List ℕ) := [
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 25, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24],
  [0, 3, 6, 9, 12, 2, 5, 8, 11, 1, 4, 7, 10, 13, 16, 19, 22, 25, 15, 18, 21, 24, 14, 17, 20, 23],
  [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  [0, 1, 2, 9, 10, 6, 5, 11, 8, 3, 4, 7, 12, 13, 14, 15, 22, 23, 19, 18, 24, 21, 16, 17, 20, 25]
]
   let σ : Fin 4 → Fin 26 → Fin 26 := fun k i => Fin.ofNat 26 ((P.getD k.val []).getD i.val 0)
   (∀ k : Fin 4, Function.Bijective (σ k)) ∧
     (∀ (k : Fin 4) (z : Fin 26 → Bool), f (z ∘ σ k) ↔ f z) ∧
     ∀ i j : Fin 26, i ≠ j → ∃ w : List (Fin 4),
       let g : Fin 26 → Fin 26 := w.foldr (fun k acc => σ k ∘ acc) id
       ({g i, g j} : Finset (Fin 26)) = {0, 1} ∨ ({g i, g j} : Finset (Fin 26)) = {0, 13} ∨
         ({g i, g j} : Finset (Fin 26)) = {0, 15}) := by
  change (∀ k, Function.Bijective (perm k)) ∧
    (∀ k z, activeEdge (z ∘ perm k) ↔ activeEdge z) ∧
    ∀ i j, i ≠ j → ∃ w, ReachesRepresentative w i j
  exact ⟨bijective, invariant, fun i j h => ⟨orbitWord i j, orbit_words_correct i j h⟩⟩
