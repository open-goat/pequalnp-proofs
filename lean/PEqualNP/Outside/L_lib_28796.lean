import PEqualNP.Defs
import Mathlib.Data.Fin.VecNotation

namespace PEqualNP.Outside.L_lib_28796

def base : List (List Nat) := [[7, 8, 9], [2, 10], [3, 4], [4, 11], [12, 13], [14, 15], [0, 16], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6, 15], [0, 6], [0, 1]]

def next (route : List Nat) (loop vertex : Nat) : Nat :=
  ((route.zip (route.tail ++ [loop])).lookup vertex).getD 0

def orbit (step : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | index + 1 => step (orbit step start index)

def Allowed (added : List (Nat × Nat)) (source target : Nat) : Prop :=
  source < 17 ∧ (target ∈ base.getD source [] ∨ (source, target) ∈ added)

def LeafValid (added : List (Nat × Nat)) (left right : List Nat)
    (leftLoop rightLoop : Nat) : Prop :=
  0 ∈ left ∧ 5 ∈ right ∧ (∀ vertex ∈ left, vertex ∉ right) ∧
    (∀ vertex ∈ left, next left leftLoop vertex ∈ left ∧
      Allowed added vertex (next left leftLoop vertex)) ∧
    (∀ vertex ∈ right, next right rightLoop vertex ∈ right ∧
      Allowed added vertex (next right rightLoop vertex))

inductive Certificate where
  | dead
  | leaf (left right : List Nat) (leftLoop rightLoop : Nat)
  | split (vertex : Nat) (children : Fin 17 → Certificate)

def Valid : Certificate → List (Nat × Nat) → Prop
  | .dead, _ => False
  | .leaf left right leftLoop rightLoop, added =>
      LeafValid added left right leftLoop rightLoop
  | .split vertex children, added =>
      vertex < 17 ∧ (base.getD vertex []).toFinset.card < 3 ∧
        ∀ target : Fin 17, target.val ≠ vertex → target.val ∉ base.getD vertex [] →
          Valid (children target) ((vertex, target.val) :: added)

set_option synthInstance.maxSize 10000 in
def validityDecidable : (tree : Certificate) → (added : List (Nat × Nat)) →
    Decidable (Valid tree added)
  | .dead, _ => isFalse (fun invalid => invalid)
  | .leaf left right leftLoop rightLoop, added => by
      unfold Valid LeafValid Allowed
      infer_instance
  | .split vertex children, added => by
      change Decidable (vertex < 17 ∧ (base.getD vertex []).toFinset.card < 3 ∧
        ∀ target : Fin 17, target.val ≠ vertex → target.val ∉ base.getD vertex [] →
          Valid (children target) ((vertex, target.val) :: added))
      letI (target : Fin 17) :
          Decidable (Valid (children target) ((vertex, target.val) :: added)) :=
        validityDecidable (children target) ((vertex, target.val) :: added)
      infer_instance

instance (tree : Certificate) (added : List (Nat × Nat)) : Decidable (Valid tree added) :=
  validityDecidable tree added

def Walks (graph : List (List Nat)) : Prop :=
  ∃ left right : Nat → Nat, left 0 = 0 ∧ right 0 = 5 ∧
    (∀ index : Nat, left (index + 1) ∈ graph.getD (left index) [] ∧
      right (index + 1) ∈ graph.getD (right index) []) ∧
    (∀ first second : Nat, left first ≠ right second)

theorem allowed_sound (graph : List (List Nat))
    (hypothesis : ∀ vertex : Nat, vertex < 17 →
      (∀ target ∈ base.getD vertex [], target ∈ graph.getD vertex []) ∧
      (∀ target ∈ graph.getD vertex [], target < 17 ∧ target ≠ vertex) ∧
      3 ≤ (graph.getD vertex []).toFinset.card)
    (added : List (Nat × Nat))
    (newEdges : ∀ edge ∈ added, edge.2 ∈ graph.getD edge.1 [])
    (source target : Nat) (valid : Allowed added source target) :
    target ∈ graph.getD source [] := by
  rcases valid with ⟨bound, oldEdge | newEdge⟩
  · exact (hypothesis source bound).1 target oldEdge
  · exact newEdges (source, target) newEdge

theorem sound (tree : Certificate) (added : List (Nat × Nat))
    (valid : Valid tree added) (graph : List (List Nat))
    (hypothesis : ∀ vertex : Nat, vertex < 17 →
      (∀ target ∈ base.getD vertex [], target ∈ graph.getD vertex []) ∧
      (∀ target ∈ graph.getD vertex [], target < 17 ∧ target ≠ vertex) ∧
      3 ≤ (graph.getD vertex []).toFinset.card)
    (newEdges : ∀ edge ∈ added, edge.2 ∈ graph.getD edge.1 []) : Walks graph := by
  induction tree generalizing added with
  | dead => exact False.elim valid
  | leaf left right leftLoop rightLoop =>
      rcases valid with ⟨leftStart, rightStart, disjoint, leftStep, rightStep⟩
      let leftWalk := orbit (next left leftLoop) 0
      let rightWalk := orbit (next right rightLoop) 5
      have leftMem : ∀ index, leftWalk index ∈ left := by
        intro index
        induction index with
        | zero => exact leftStart
        | succ index inductionHypothesis => exact (leftStep _ inductionHypothesis).1
      have rightMem : ∀ index, rightWalk index ∈ right := by
        intro index
        induction index with
        | zero => exact rightStart
        | succ index inductionHypothesis => exact (rightStep _ inductionHypothesis).1
      refine ⟨leftWalk, rightWalk, rfl, rfl, ?_, ?_⟩
      · intro index
        exact ⟨allowed_sound graph hypothesis added newEdges _ _
          (leftStep _ (leftMem index)).2,
          allowed_sound graph hypothesis added newEdges _ _ (rightStep _ (rightMem index)).2⟩
      · intro first second equal
        exact disjoint _ (leftMem first) (equal.symm ▸ rightMem second)
  | split vertex children inductionHypothesis =>
      rcases valid with ⟨bound, small, childrenValid⟩
      have fresh : ∃ target, target ∈ graph.getD vertex [] ∧ target ∉ base.getD vertex [] := by
        by_contra none
        have subset : (graph.getD vertex []).toFinset ⊆ (base.getD vertex []).toFinset := by
          intro target member
          apply List.mem_toFinset.mpr
          by_contra missing
          exact none ⟨target, List.mem_toFinset.mp member, missing⟩
        have cardinality := Finset.card_le_card subset
        have large := (hypothesis vertex bound).2.2
        omega
      obtain ⟨target, member, missing⟩ := fresh
      have targetBounds := (hypothesis vertex bound).2.1 target member
      apply inductionHypothesis ⟨target, targetBounds.1⟩ ((vertex, target) :: added)
        (childrenValid ⟨target, targetBounds.1⟩ targetBounds.2 missing)
      intro edge edgeMember
      rcases List.mem_cons.mp edgeMember with same | previous
      · cases same
        exact member
      · exact newEdges edge previous

def leaf0 : Certificate := .leaf [0, 7, 2, 4, 12, 6] [5, 14, 15, 1, 10, 3, 11] 0 5

def leaf1 : Certificate := .leaf [0, 7, 1, 10, 3, 11] [5, 14, 15, 2, 4, 12] 0 5

def leaf2 : Certificate := .leaf [0, 7, 1, 10, 3, 11] [5, 14, 15, 2, 4, 12] 1 5

def leaf3 : Certificate := .leaf [0, 7, 1, 10] [5, 14, 15, 2, 3, 4, 12] 0 5

def leaf4 : Certificate := .leaf [0, 7, 1, 10] [5, 14, 15, 2, 3, 4, 12] 1 5

def leaf5 : Certificate := .leaf [0, 7, 1, 10, 4, 12, 6] [5, 14, 15, 2, 3, 11] 0 5

def leaf6 : Certificate := .leaf [0, 7, 2, 3, 11] [5, 14, 6, 16, 1, 10] 2 5

def leaf7 : Certificate := .leaf [0, 7, 1, 10, 6] [5, 14, 15, 2, 3, 4, 12] 0 5

def leaf8 : Certificate := .leaf [0, 7, 1, 10] [5, 14, 15, 2, 3, 4, 12] 7 5

def leaf9 : Certificate := .leaf [0, 7, 1, 10, 8] [5, 14, 15, 2, 3, 4, 12] 1 5

def leaf10 : Certificate := .leaf [0, 7, 1, 10, 9] [5, 14, 15, 2, 3, 4, 12] 1 5

def leaf11 : Certificate := .leaf [0, 7, 1, 10, 3] [5, 14, 15, 2, 4, 12] 0 5

def leaf12 : Certificate := .leaf [0, 7, 1, 10, 3] [5, 14, 15, 2, 4, 12] 1 5

def leaf13 : Certificate := .leaf [0, 7, 1, 10, 11, 4, 12, 6] [5, 14, 15, 2, 3] 0 2

def leaf14 : Certificate := .leaf [0, 7, 1, 10, 11, 4, 12, 6] [5, 14, 15, 2, 3] 0 5

def leaf15 : Certificate := .leaf [0, 7, 1, 10, 3, 6] [5, 14, 15, 2, 4, 12] 0 5

def leaf16 : Certificate := .leaf [0, 7, 1, 10, 3] [5, 14, 15, 2, 4, 12] 7 5

def leaf17 : Certificate := .leaf [0, 7, 1, 10, 3, 8] [5, 14, 15, 2, 4, 12] 1 5

def leaf18 : Certificate := .leaf [0, 7, 1, 10, 3, 9] [5, 14, 15, 2, 4, 12] 1 5

def leaf19 : Certificate := .leaf [0, 7, 1, 10, 3] [5, 14, 15, 2, 4, 12] 10 5

def leaf20 : Certificate := .leaf [0, 7, 1, 10, 3, 12, 6] [5, 14, 15, 2, 4, 13] 0 5

def leaf21 : Certificate := .leaf [0, 7, 1, 10, 3, 13, 6] [5, 14, 15, 2, 4, 12] 0 5

def leaf22 : Certificate := .leaf [0, 7, 1, 10, 3, 14] [5, 15, 2, 4, 12] 0 5

def leaf23 : Certificate := .leaf [0, 7, 1, 10, 11, 4, 12, 6] [5, 14, 15, 2, 3] 0 15

def leaf24 : Certificate := .leaf [0, 7, 1, 10, 3, 16] [5, 14, 15, 2, 4, 12] 0 5

def tree0 : Certificate := .split 3 ![leaf11, leaf12, leaf13, .dead, .dead, leaf14, leaf15, leaf16, leaf17, leaf18, leaf19, .dead, leaf20, leaf21, leaf22, leaf23, leaf24]

def leaf25 : Certificate := .leaf [0, 7, 1, 10, 12, 6] [5, 14, 15, 2, 3, 4, 13] 0 5

def leaf26 : Certificate := .leaf [0, 7, 1, 10, 13, 6] [5, 14, 15, 2, 3, 4, 12] 0 5

def leaf27 : Certificate := .leaf [0, 7, 1, 10, 14] [5, 15, 2, 3, 4, 12] 0 5

def leaf28 : Certificate := .leaf [0, 7, 2, 3, 11] [5, 14, 6, 16, 1, 10, 15] 2 6

def leaf29 : Certificate := .leaf [0, 7, 1, 10, 16] [5, 14, 15, 2, 3, 4, 12] 0 5

def tree1 : Certificate := .split 10 ![leaf3, leaf4, .dead, .dead, leaf5, leaf6, leaf7, leaf8, leaf9, leaf10, .dead, tree0, leaf25, leaf26, leaf27, leaf28, leaf29]

def leaf30 : Certificate := .leaf [0, 7, 1, 10, 3, 11] [5, 14, 15, 2, 4, 12] 3 5

def leaf31 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 6] [5, 14, 15, 2, 4, 12] 0 5

def leaf32 : Certificate := .leaf [0, 7, 1, 10, 3, 11] [5, 14, 15, 2, 4, 12] 7 5

def leaf33 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 8] [5, 14, 15, 2, 4, 12] 1 5

def leaf34 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 9] [5, 14, 15, 2, 4, 12] 1 5

def leaf35 : Certificate := .leaf [0, 7, 1, 10, 3, 11] [5, 14, 15, 2, 4, 12] 10 5

def leaf36 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 12, 6] [5, 14, 15, 2, 4, 13] 0 5

def leaf37 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 13, 6] [5, 14, 15, 2, 4, 12] 0 5

def leaf38 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 14] [5, 15, 2, 4, 12] 0 5

def leaf39 : Certificate := .leaf [0, 7, 8, 9] [5, 14, 6, 16, 1, 2, 3, 4, 12] 0 5

def leaf40 : Certificate := .leaf [0, 7, 8, 9, 3, 11, 15] [5, 14, 6, 16, 1, 2, 4, 12] 0 5

def leaf41 : Certificate := .leaf [0, 7, 8, 9, 4, 12, 6] [5, 14, 15, 2, 3, 11] 0 5

def leaf42 : Certificate := .leaf [0, 7, 2, 3, 11, 15] [5, 14, 6, 16, 1, 10] 0 5

def tree2 : Certificate := .split 3 ![leaf11, leaf12, leaf13, .dead, .dead, leaf14, leaf15, leaf16, leaf17, leaf18, leaf19, .dead, leaf20, leaf21, leaf22, leaf23, leaf24]

def leaf43 : Certificate := .leaf [0, 7, 2, 3] [5, 14, 6, 16, 1, 10, 15] 2 6

def leaf44 : Certificate := .leaf [0, 7, 1] [5, 14, 15, 2, 3, 4, 12] 0 5

def leaf45 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 15] [5, 14, 6, 16, 2, 4, 12] 0 5

def leaf46 : Certificate := .leaf [0, 7, 1, 10, 15] [5, 14, 6, 16, 3, 4, 12] 0 5

def leaf47 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16, 4, 12] 0 5

def leaf48 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16] 0 5

def leaf49 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16] 0 6

def leaf50 : Certificate := .leaf [0, 8, 1, 2, 3, 11, 15] [5, 14, 6, 16, 7, 9] 0 5

def leaf51 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16, 8, 9] 0 5

def leaf52 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16, 9] 0 5

def leaf53 : Certificate := .leaf [0, 7, 1, 3, 11, 15] [5, 14, 6, 16, 10, 2, 4, 12] 0 5

def leaf54 : Certificate := .leaf [0, 7, 1, 10, 15] [5, 14, 6, 16, 11, 4, 12] 0 5

def leaf55 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16, 12] 0 5

def leaf56 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16, 13] 0 5

def leaf57 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16] 0 14

def leaf58 : Certificate := .leaf [0, 7, 2] [5, 14, 6, 16, 1, 10, 3, 4, 12] 0 5

def leaf59 : Certificate := .leaf [0, 7, 1, 2] [5, 14, 6, 16, 15] 1 6

def leaf60 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 6] [5, 14, 15, 2] 0 5

def leaf61 : Certificate := .leaf [0, 7, 2, 4, 12, 13] [5, 14, 6, 16, 1, 10, 3, 11] 0 5

def leaf62 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16, 15] 1 6

def leaf63 : Certificate := .leaf [0, 7, 2, 4, 12, 13] [5, 14, 6, 16, 1, 10, 3, 11] 2 5

def leaf64 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16, 15] 3 6

def leaf65 : Certificate := .leaf [0, 7, 2, 4, 12, 13] [5, 14, 6, 16, 1, 10, 3, 11] 4 5

def leaf66 : Certificate := .leaf [0, 7, 2, 4, 12, 13] [5, 14, 6, 16, 1, 10, 3, 11] 7 5

def leaf67 : Certificate := .leaf [0, 7, 2, 4, 12, 13, 8] [5, 14, 6, 16, 1, 10, 3, 11] 2 5

def leaf68 : Certificate := .leaf [0, 7, 2, 4, 12, 13, 9] [5, 14, 6, 16, 1, 10, 3, 11] 2 5

def leaf69 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 10] [5, 14, 6, 16, 15] 2 6

def leaf70 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 11] [5, 14, 6, 16, 15] 4 6

def leaf71 : Certificate := .leaf [0, 7, 2, 4, 12, 13] [5, 14, 6, 16, 1, 10, 3, 11] 12 5

def leaf72 : Certificate := .leaf [0, 7, 2, 4, 12, 13, 14] [5, 15, 6, 16, 1, 10, 3, 11] 0 5

def leaf73 : Certificate := .leaf [0, 7, 2, 4, 12, 13, 15] [5, 14, 6, 16, 1, 10, 3, 11] 0 5

def leaf74 : Certificate := .leaf [0, 7, 2, 3, 4, 12, 13, 16] [5, 14, 6, 1, 10, 15] 0 6

def leaf75 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 13, 16] [5, 14, 6, 2] 0 6

def leaf76 : Certificate := .leaf [0, 7, 1, 2, 4, 12, 13, 16] [5, 14, 6, 3, 11] 0 5

def leaf77 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 4, 12] 0 5

def leaf78 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6] 0 5

def leaf79 : Certificate := .leaf [0, 8, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6, 7, 9] 0 5

def leaf80 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6, 8, 9] 0 5

def leaf81 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6, 9] 0 5

def leaf82 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6, 10, 15] 0 6

def leaf83 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6, 11] 0 5

def leaf84 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 13, 16] [5, 14, 6, 12] 0 5

def leaf85 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 13] 0 5

def leaf86 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6] 0 14

def leaf87 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6, 15] 0 6

def tree3 : Certificate := .split 6 ![.dead, leaf74, leaf75, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree4 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree3]

def leaf88 : Certificate := .leaf [0, 7, 2] [5, 14, 6, 16, 1, 10, 3, 4, 12] 7 5

def leaf89 : Certificate := .leaf [0, 7, 2, 8] [5, 14, 6, 16, 1, 10, 3, 4, 12] 2 5

def leaf90 : Certificate := .leaf [0, 7, 2, 9] [5, 14, 6, 16, 1, 10, 3, 4, 12] 2 5

def leaf91 : Certificate := .leaf [0, 7, 1, 2, 10] [5, 14, 6, 16, 15] 2 6

def leaf92 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 6] [5, 14, 15, 2, 11] 0 5

def leaf93 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 13, 6] [5, 14, 15, 2, 12] 0 5

def leaf94 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 6] [5, 14, 15, 2, 13] 0 5

def leaf95 : Certificate := .leaf [0, 7, 2, 14] [5, 15, 6, 16, 1, 10, 3, 4, 12] 0 5

def leaf96 : Certificate := .leaf [0, 7, 2, 15] [5, 14, 6, 16, 1, 10, 3, 4, 12] 0 5

def leaf97 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 6] [5, 14, 15, 2, 16] 0 15

def tree5 : Certificate := .split 2 ![leaf58, leaf59, .dead, .dead, .dead, leaf60, tree4, leaf88, leaf89, leaf90, leaf91, leaf92, leaf93, leaf94, leaf95, leaf96, leaf97]

def tree6 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf53, leaf54, leaf55, leaf56, leaf57, tree5, .dead]

def leaf98 : Certificate := .leaf [0, 7, 1, 4, 12, 6] [5, 14, 15, 2, 3, 11] 0 5

def leaf99 : Certificate := .leaf [0, 7, 2, 3, 11, 15] [5, 14, 6, 16, 1] 0 5

def leaf100 : Certificate := .leaf [0, 7, 1, 6] [5, 14, 15, 2, 3, 4, 12] 0 5

def leaf101 : Certificate := .leaf [0, 7, 1] [5, 14, 15, 2, 3, 4, 12] 7 5

def leaf102 : Certificate := .leaf [0, 7, 1, 8] [5, 14, 15, 2, 3, 4, 12] 1 5

def leaf103 : Certificate := .leaf [0, 7, 1, 9] [5, 14, 15, 2, 3, 4, 12] 1 5

def leaf104 : Certificate := .leaf [0, 7, 1, 11, 4, 12, 6] [5, 14, 15, 2, 3] 0 5

def leaf105 : Certificate := .leaf [0, 7, 1, 12, 6] [5, 14, 15, 2, 3, 4, 13] 0 5

def leaf106 : Certificate := .leaf [0, 7, 1, 13, 6] [5, 14, 15, 2, 3, 4, 12] 0 5

def leaf107 : Certificate := .leaf [0, 7, 1, 14] [5, 15, 2, 3, 4, 12] 0 5

def leaf108 : Certificate := .leaf [0, 7, 1, 15] [5, 14, 6, 16, 10, 2, 3, 4, 12] 0 5

def tree7 : Certificate := .split 6 ![.dead, leaf74, leaf75, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree8 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree7]

def tree9 : Certificate := .split 2 ![leaf58, leaf59, .dead, .dead, .dead, leaf60, tree8, leaf88, leaf89, leaf90, leaf91, leaf92, leaf93, leaf94, leaf95, leaf96, leaf97]

def tree10 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf108, leaf54, leaf55, leaf56, leaf57, tree9, .dead]

def leaf109 : Certificate := .leaf [0, 7, 1, 16] [5, 14, 15, 2, 3, 4, 12] 0 5

def tree11 : Certificate := .split 1 ![leaf44, .dead, .dead, tree6, leaf98, leaf99, leaf100, leaf101, leaf102, leaf103, .dead, leaf104, leaf105, leaf106, leaf107, tree10, leaf109]

def leaf110 : Certificate := .leaf [0, 7, 1, 2, 3, 15] [5, 14, 6, 16, 11, 4, 12] 0 5

def tree12 : Certificate := .split 6 ![.dead, leaf74, leaf75, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree13 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree12]

def tree14 : Certificate := .split 2 ![leaf58, leaf59, .dead, .dead, .dead, leaf60, tree13, leaf88, leaf89, leaf90, leaf91, leaf92, leaf93, leaf94, leaf95, leaf96, leaf97]

def tree15 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf53, leaf110, leaf55, leaf56, leaf57, tree14, .dead]

def leaf111 : Certificate := .leaf [0, 7, 1, 11, 4, 12, 6] [5, 14, 15, 2, 3] 0 15

def tree16 : Certificate := .split 6 ![.dead, leaf74, leaf75, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree17 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree16]

def tree18 : Certificate := .split 2 ![leaf58, leaf59, .dead, .dead, .dead, leaf60, tree17, leaf88, leaf89, leaf90, leaf91, leaf92, leaf93, leaf94, leaf95, leaf96, leaf97]

def tree19 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf108, leaf110, leaf55, leaf56, leaf57, tree18, .dead]

def tree20 : Certificate := .split 1 ![leaf44, .dead, .dead, tree15, leaf98, leaf99, leaf100, leaf101, leaf102, leaf103, .dead, leaf111, leaf105, leaf106, leaf107, tree19, leaf109]

def tree21 : Certificate := .split 3 ![leaf11, leaf12, leaf43, .dead, .dead, tree11, leaf15, leaf16, leaf17, leaf18, leaf19, .dead, leaf20, leaf21, leaf22, tree20, leaf24]

def tree22 : Certificate := .split 10 ![leaf3, leaf4, .dead, .dead, leaf5, leaf42, leaf7, leaf8, leaf9, leaf10, .dead, tree2, leaf25, leaf26, leaf27, tree21, leaf29]

def leaf112 : Certificate := .leaf [0, 7, 2, 4, 12, 6] [5, 1, 10, 3, 11] 0 5

def leaf113 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 15] [5, 2, 4, 12] 0 5

def leaf114 : Certificate := .leaf [0, 7, 1, 2, 4, 12, 6] [5, 3, 11] 0 5

def leaf115 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 4, 12] 0 5

def tree23 : Certificate := .split 3 ![leaf11, leaf12, leaf13, .dead, .dead, leaf14, leaf15, leaf16, leaf17, leaf18, leaf19, .dead, leaf20, leaf21, leaf22, leaf23, leaf24]

def tree24 : Certificate := .split 6 ![.dead, leaf74, leaf75, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree25 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree24]

def tree26 : Certificate := .split 2 ![leaf58, leaf59, .dead, .dead, .dead, leaf60, tree25, leaf88, leaf89, leaf90, leaf91, leaf92, leaf93, leaf94, leaf95, leaf96, leaf97]

def tree27 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf53, leaf54, leaf55, leaf56, leaf57, tree26, .dead]

def tree28 : Certificate := .split 6 ![.dead, leaf74, leaf75, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree29 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree28]

def tree30 : Certificate := .split 2 ![leaf58, leaf59, .dead, .dead, .dead, leaf60, tree29, leaf88, leaf89, leaf90, leaf91, leaf92, leaf93, leaf94, leaf95, leaf96, leaf97]

def tree31 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf108, leaf54, leaf55, leaf56, leaf57, tree30, .dead]

def tree32 : Certificate := .split 1 ![leaf44, .dead, .dead, tree27, leaf98, leaf99, leaf100, leaf101, leaf102, leaf103, .dead, leaf104, leaf105, leaf106, leaf107, tree31, leaf109]

def tree33 : Certificate := .split 6 ![.dead, leaf74, leaf75, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree34 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree33]

def tree35 : Certificate := .split 2 ![leaf58, leaf59, .dead, .dead, .dead, leaf60, tree34, leaf88, leaf89, leaf90, leaf91, leaf92, leaf93, leaf94, leaf95, leaf96, leaf97]

def tree36 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf53, leaf110, leaf55, leaf56, leaf57, tree35, .dead]

def tree37 : Certificate := .split 6 ![.dead, leaf74, leaf75, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree38 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree37]

def tree39 : Certificate := .split 2 ![leaf58, leaf59, .dead, .dead, .dead, leaf60, tree38, leaf88, leaf89, leaf90, leaf91, leaf92, leaf93, leaf94, leaf95, leaf96, leaf97]

def tree40 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf108, leaf110, leaf55, leaf56, leaf57, tree39, .dead]

def tree41 : Certificate := .split 1 ![leaf44, .dead, .dead, tree36, leaf98, leaf99, leaf100, leaf101, leaf102, leaf103, .dead, leaf111, leaf105, leaf106, leaf107, tree40, leaf109]

def tree42 : Certificate := .split 3 ![leaf11, leaf12, leaf43, .dead, .dead, tree32, leaf15, leaf16, leaf17, leaf18, leaf19, .dead, leaf20, leaf21, leaf22, tree41, leaf24]

def tree43 : Certificate := .split 10 ![leaf3, leaf4, .dead, .dead, leaf5, leaf42, leaf7, leaf8, leaf9, leaf10, .dead, tree23, leaf25, leaf26, leaf27, tree42, leaf29]

def leaf116 : Certificate := .leaf [0, 8, 2, 4, 12, 6] [5, 7, 1, 10, 3, 11] 0 5

def leaf117 : Certificate := .leaf [0, 7, 2, 4, 12, 6] [5, 8, 1, 10, 3, 11] 0 5

def leaf118 : Certificate := .leaf [0, 7, 2, 4, 12, 6] [5, 9, 1, 10, 3, 11] 0 5

def leaf119 : Certificate := .leaf [0, 7, 1, 2, 4, 12, 6] [5, 10, 3, 11] 0 5

def leaf120 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 6] [5, 11] 0 5

def leaf121 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 13, 6] [5, 12] 0 5

def leaf122 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 6] [5, 13] 0 5

def leaf123 : Certificate := .leaf [0, 7, 2, 4, 12, 6] [5, 16, 1, 10, 3, 11] 0 5

def tree44 : Certificate := .split 5 ![tree22, leaf112, leaf113, leaf114, leaf115, .dead, tree43, leaf116, leaf117, leaf118, leaf119, leaf120, leaf121, leaf122, .dead, .dead, leaf123]

def leaf124 : Certificate := .leaf [0, 7, 8, 9, 6] [5, 14, 15, 2, 3, 4, 12] 0 5

def leaf125 : Certificate := .leaf [0, 7, 8, 9] [5, 14, 6, 16, 1, 2, 3, 4, 12] 7 5

def leaf126 : Certificate := .leaf [0, 7, 8, 9] [5, 14, 6, 16, 1, 2, 3, 4, 12] 8 5

def leaf127 : Certificate := .leaf [0, 7, 8, 9, 10, 3, 11, 15] [5, 14, 6, 16, 1, 2, 4, 12] 0 5

def leaf128 : Certificate := .leaf [0, 7, 8, 9, 11, 15] [5, 14, 6, 16, 1, 2, 3, 4, 12] 0 5

def leaf129 : Certificate := .leaf [0, 7, 8, 9, 12, 6] [5, 14, 15, 2, 3, 4, 13] 0 5

def leaf130 : Certificate := .leaf [0, 7, 8, 9, 13, 6] [5, 14, 15, 2, 3, 4, 12] 0 5

def leaf131 : Certificate := .leaf [0, 7, 8, 9, 14] [5, 15, 6, 16, 1, 2, 3, 4, 12] 0 5

def leaf132 : Certificate := .leaf [0, 7, 8, 9, 15] [5, 14, 6, 16, 1, 2, 3, 4, 12] 0 5

def leaf133 : Certificate := .leaf [0, 7, 8, 9, 16] [5, 14, 15, 2, 3, 4, 12] 0 5

def tree45 : Certificate := .split 9 ![leaf39, .dead, .dead, leaf40, leaf41, tree44, leaf124, leaf125, leaf126, .dead, leaf127, leaf128, leaf129, leaf130, leaf131, leaf132, leaf133]

def leaf134 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 16] [5, 14, 15, 2, 4, 12] 0 5

def tree46 : Certificate := .split 11 ![leaf1, leaf2, tree1, leaf30, .dead, .dead, leaf31, leaf32, leaf33, leaf34, leaf35, .dead, leaf36, leaf37, leaf38, tree45, leaf134]

def leaf135 : Certificate := .leaf [0, 7, 1, 2, 4, 12, 6] [5, 14, 15, 3, 11] 0 5

def leaf136 : Certificate := .leaf [0, 7, 1, 2, 3, 11] [5, 14, 15, 4, 12] 0 5

def leaf137 : Certificate := .leaf [0, 7, 1, 2, 3, 11] [5, 14, 15, 4, 12] 1 5

def leaf138 : Certificate := .leaf [0, 7, 1, 2, 3, 11] [5, 14, 15, 4, 12] 2 5

def leaf139 : Certificate := .leaf [0, 7, 1, 2, 3, 11] [5, 14, 15, 4, 12] 3 5

def leaf140 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 6] [5, 14, 15, 4, 12] 0 5

def leaf141 : Certificate := .leaf [0, 7, 1, 2, 3, 11] [5, 14, 15, 4, 12] 7 5

def leaf142 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 8] [5, 14, 15, 4, 12] 1 5

def leaf143 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 9] [5, 14, 15, 4, 12] 1 5

def leaf144 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 10] [5, 14, 15, 4, 12] 2 5

def leaf145 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 12, 6] [5, 14, 15, 4, 13] 0 5

def leaf146 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 13, 6] [5, 14, 15, 4, 12] 0 5

def leaf147 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 14] [5, 15, 4, 12] 0 5

def leaf148 : Certificate := .leaf [0, 7, 1, 2] [5, 14, 15, 4, 12] 1 5

def leaf149 : Certificate := .leaf [0, 7, 1, 2, 3] [5, 14, 15, 4, 12] 0 5

def leaf150 : Certificate := .leaf [0, 7, 1, 2, 3] [5, 14, 15, 4, 12] 1 5

def leaf151 : Certificate := .leaf [0, 7, 1, 2, 3] [5, 14, 15, 4, 12] 2 5

def leaf152 : Certificate := .leaf [0, 7, 1, 10] [5, 14, 15, 4, 12] 0 5

def leaf153 : Certificate := .leaf [0, 7, 1, 10] [5, 14, 15, 4, 12] 1 5

def leaf154 : Certificate := .leaf [0, 7, 2, 3, 11, 15] [5, 14, 6, 16, 1, 10, 4, 12] 0 5

def leaf155 : Certificate := .leaf [0, 7, 1, 10, 6] [5, 14, 15, 4, 12] 0 5

def leaf156 : Certificate := .leaf [0, 7, 1, 10] [5, 14, 15, 4, 12] 7 5

def leaf157 : Certificate := .leaf [0, 7, 1, 10, 8] [5, 14, 15, 4, 12] 1 5

def leaf158 : Certificate := .leaf [0, 7, 1, 10, 9] [5, 14, 15, 4, 12] 1 5

def leaf159 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 13] [5, 14, 6, 16, 2] 1 5

def leaf160 : Certificate := .leaf [0, 7, 1, 2, 4, 12, 13] [5, 14, 6, 16, 3, 11] 1 5

def leaf161 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16] 1 5

def leaf162 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16] 1 6

def leaf163 : Certificate := .leaf [0, 8, 1, 2, 3, 11, 15] [5, 14, 6, 16, 7, 9, 4, 12] 0 5

def leaf164 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16, 8, 9, 4, 12] 0 5

def leaf165 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 16, 9, 4, 12] 0 5

def leaf166 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16, 10, 11] 1 5

def leaf167 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16, 11] 1 5

def leaf168 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 13] [5, 14, 6, 16, 12] 1 5

def leaf169 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16] 1 14

def tree47 : Certificate := .split 16 ![.dead, .dead, leaf159, leaf160, leaf47, leaf161, leaf162, leaf163, leaf164, leaf165, leaf166, leaf167, leaf168, leaf56, leaf169, leaf62, .dead]

def leaf170 : Certificate := .leaf [0, 7, 2, 3, 4, 12, 13] [5, 14, 6, 16, 1, 10, 11] 3 5

def leaf171 : Certificate := .leaf [0, 7, 8, 9, 4, 12, 13, 10, 3] [5, 14, 6, 16, 1, 2] 4 5

def leaf172 : Certificate := .leaf [0, 7, 2, 4, 12, 13, 11] [5, 14, 6, 16, 1, 10, 3] 4 5

def leaf173 : Certificate := .leaf [0, 7, 2, 3, 4, 12, 13, 16] [5, 14, 6, 1, 10, 11] 0 5

def leaf174 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 13, 16] [5, 14, 6, 2] 0 5

def leaf175 : Certificate := .leaf [0, 8, 1, 2, 3, 11, 15] [5, 14, 6, 7, 9, 4, 12] 0 5

def leaf176 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 8, 9, 4, 12] 0 5

def leaf177 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 15] [5, 14, 6, 9, 4, 12] 0 5

def leaf178 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13, 16] [5, 14, 6, 10, 11] 0 5

def tree48 : Certificate := .split 6 ![.dead, leaf173, leaf174, leaf76, leaf77, leaf78, .dead, leaf175, leaf176, leaf177, leaf178, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree49 : Certificate := .split 13 ![leaf61, tree47, leaf63, leaf170, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf171, leaf172, leaf71, .dead, leaf72, leaf73, tree48]

def leaf179 : Certificate := .leaf [0, 7, 1, 10, 12, 6] [5, 14, 15, 4, 13] 0 5

def leaf180 : Certificate := .leaf [0, 7, 1, 10, 13, 6] [5, 14, 15, 4, 12] 0 5

def leaf181 : Certificate := .leaf [0, 7, 1, 10, 14] [5, 15, 4, 12] 0 5

def leaf182 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16, 10, 15] 1 6

def tree50 : Certificate := .split 16 ![.dead, .dead, leaf159, leaf160, leaf47, leaf161, leaf162, leaf163, leaf164, leaf165, leaf182, leaf167, leaf168, leaf56, leaf169, leaf62, .dead]

def leaf183 : Certificate := .leaf [0, 7, 2, 3, 4, 12, 13] [5, 14, 6, 16, 1, 10, 15] 3 6

def leaf184 : Certificate := .leaf [0, 7, 2, 3, 4, 12, 13, 11] [5, 14, 6, 16, 1, 10, 15] 4 6

def tree51 : Certificate := .split 6 ![.dead, leaf74, leaf174, leaf76, leaf77, leaf78, .dead, leaf175, leaf176, leaf177, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree52 : Certificate := .split 13 ![leaf61, tree50, leaf63, leaf183, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf171, leaf184, leaf71, .dead, leaf72, leaf73, tree51]

def leaf185 : Certificate := .leaf [0, 7, 1, 10, 16] [5, 14, 15, 4, 12] 0 5

def tree53 : Certificate := .split 10 ![leaf152, leaf153, .dead, .dead, leaf154, leaf42, leaf155, leaf156, leaf157, leaf158, .dead, tree49, leaf179, leaf180, leaf181, tree52, leaf185]

def leaf186 : Certificate := .leaf [0, 7, 1] [5, 14, 15, 4, 12] 0 5

def leaf187 : Certificate := .leaf [0, 8, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16, 7, 9] 1 5

def leaf188 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16, 8, 9] 1 5

def leaf189 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 13] [5, 14, 6, 16, 9] 1 5

def tree54 : Certificate := .split 16 ![.dead, .dead, leaf159, leaf160, leaf47, leaf161, leaf162, leaf187, leaf188, leaf189, leaf166, leaf167, leaf168, leaf56, leaf169, leaf62, .dead]

def leaf190 : Certificate := .leaf [0, 7, 2, 4, 12, 13, 10] [5, 14, 6, 16, 1, 3, 11] 2 5

def tree55 : Certificate := .split 6 ![.dead, leaf173, leaf174, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf178, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree56 : Certificate := .split 13 ![leaf61, tree54, leaf63, leaf170, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf190, leaf172, leaf71, .dead, leaf72, leaf73, tree55]

def leaf191 : Certificate := .leaf [0, 7, 2, 3, 11, 15] [5, 14, 6, 16, 1, 4, 12] 0 5

def leaf192 : Certificate := .leaf [0, 7, 1, 6] [5, 14, 15, 4, 12] 0 5

def leaf193 : Certificate := .leaf [0, 7, 1] [5, 14, 15, 4, 12] 7 5

def leaf194 : Certificate := .leaf [0, 7, 1, 8] [5, 14, 15, 4, 12] 1 5

def leaf195 : Certificate := .leaf [0, 7, 1, 9] [5, 14, 15, 4, 12] 1 5

def tree57 : Certificate := .split 16 ![.dead, .dead, leaf159, leaf160, leaf47, leaf161, leaf162, leaf187, leaf188, leaf189, leaf166, leaf167, leaf168, leaf56, leaf169, leaf62, .dead]

def leaf196 : Certificate := .leaf [0, 7, 2, 3, 4, 12, 13, 10] [5, 14, 6, 16, 1, 11] 2 5

def tree58 : Certificate := .split 6 ![.dead, leaf173, leaf174, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf178, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree59 : Certificate := .split 13 ![leaf61, tree57, leaf63, leaf170, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf196, leaf172, leaf71, .dead, leaf72, leaf73, tree58]

def leaf197 : Certificate := .leaf [0, 7, 1, 12, 6] [5, 14, 15, 4, 13] 0 5

def leaf198 : Certificate := .leaf [0, 7, 1, 13, 6] [5, 14, 15, 4, 12] 0 5

def leaf199 : Certificate := .leaf [0, 7, 1, 14] [5, 15, 4, 12] 0 5

def leaf200 : Certificate := .leaf [0, 7, 1, 10, 11, 15] [5, 14, 6, 16, 3, 4, 12] 0 5

def leaf201 : Certificate := .leaf [0, 7, 1, 15] [5, 14, 6, 16, 11, 4, 12] 0 5

def tree60 : Certificate := .split 6 ![.dead, leaf173, leaf174, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf178, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree61 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree60]

def tree62 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf200, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf108, leaf201, leaf55, leaf56, leaf57, tree61, .dead]

def leaf202 : Certificate := .leaf [0, 7, 1, 16] [5, 14, 15, 4, 12] 0 5

def tree63 : Certificate := .split 1 ![leaf186, .dead, .dead, tree56, leaf191, leaf99, leaf192, leaf193, leaf194, leaf195, .dead, tree59, leaf197, leaf198, leaf199, tree62, leaf202]

def leaf203 : Certificate := .leaf [0, 7, 1] [5, 14, 6, 16, 10, 2, 3, 4, 12] 0 5

def leaf204 : Certificate := .leaf [0, 7, 1] [5, 14, 6, 16, 10, 2, 3, 4, 12] 7 5

def leaf205 : Certificate := .leaf [0, 7, 1, 8] [5, 14, 6, 16, 10, 2, 3, 4, 12] 1 5

def leaf206 : Certificate := .leaf [0, 7, 1, 9] [5, 14, 6, 16, 10, 2, 3, 4, 12] 1 5

def leaf207 : Certificate := .leaf [0, 7, 1, 11, 15] [5, 14, 6, 16, 10, 2, 3, 4, 12] 0 5

def leaf208 : Certificate := .leaf [0, 7, 1, 14] [5, 15, 6, 16, 10, 2, 3, 4, 12] 0 5

def tree64 : Certificate := .split 1 ![leaf203, .dead, .dead, leaf53, leaf191, leaf99, leaf192, leaf204, leaf205, leaf206, .dead, leaf207, leaf197, leaf198, leaf208, leaf108, leaf202]

def tree65 : Certificate := .split 6 ![.dead, leaf74, leaf174, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree66 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree65]

def tree67 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, tree64, leaf54, leaf55, leaf56, leaf57, tree66, .dead]

def tree68 : Certificate := .split 10 ![leaf152, leaf153, .dead, .dead, leaf154, leaf42, leaf155, leaf156, leaf157, leaf158, .dead, tree63, leaf179, leaf180, leaf181, tree67, leaf185]

def leaf209 : Certificate := .leaf [0, 7, 8, 9, 6] [5, 14, 15, 4, 12] 0 5

def leaf210 : Certificate := .leaf [0, 7, 8, 9, 12, 6] [5, 14, 15, 4, 13] 0 5

def leaf211 : Certificate := .leaf [0, 7, 8, 9, 13, 6] [5, 14, 15, 4, 12] 0 5

def leaf212 : Certificate := .leaf [0, 7, 8, 9, 16] [5, 14, 15, 4, 12] 0 5

def tree69 : Certificate := .split 9 ![leaf39, .dead, .dead, leaf40, tree53, tree68, leaf209, leaf125, leaf126, .dead, leaf127, leaf128, leaf210, leaf211, leaf131, leaf132, leaf212]

def leaf213 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 6] [5, 2] 0 5

def tree70 : Certificate := .split 16 ![.dead, .dead, leaf159, leaf160, leaf47, leaf161, leaf162, leaf163, leaf164, leaf165, leaf166, leaf167, leaf168, leaf56, leaf169, leaf62, .dead]

def tree71 : Certificate := .split 6 ![.dead, leaf173, leaf174, leaf76, leaf77, leaf78, .dead, leaf175, leaf176, leaf177, leaf178, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree72 : Certificate := .split 13 ![leaf61, tree70, leaf63, leaf170, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf171, leaf172, leaf71, .dead, leaf72, leaf73, tree71]

def tree73 : Certificate := .split 16 ![.dead, .dead, leaf159, leaf160, leaf47, leaf161, leaf162, leaf163, leaf164, leaf165, leaf182, leaf167, leaf168, leaf56, leaf169, leaf62, .dead]

def tree74 : Certificate := .split 6 ![.dead, leaf74, leaf174, leaf76, leaf77, leaf78, .dead, leaf175, leaf176, leaf177, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree75 : Certificate := .split 13 ![leaf61, tree73, leaf63, leaf183, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf171, leaf184, leaf71, .dead, leaf72, leaf73, tree74]

def tree76 : Certificate := .split 10 ![leaf152, leaf153, .dead, .dead, leaf154, leaf42, leaf155, leaf156, leaf157, leaf158, .dead, tree72, leaf179, leaf180, leaf181, tree75, leaf185]

def tree77 : Certificate := .split 16 ![.dead, .dead, leaf159, leaf160, leaf47, leaf161, leaf162, leaf187, leaf188, leaf189, leaf166, leaf167, leaf168, leaf56, leaf169, leaf62, .dead]

def tree78 : Certificate := .split 6 ![.dead, leaf173, leaf174, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf178, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree79 : Certificate := .split 13 ![leaf61, tree77, leaf63, leaf170, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf190, leaf172, leaf71, .dead, leaf72, leaf73, tree78]

def tree80 : Certificate := .split 16 ![.dead, .dead, leaf159, leaf160, leaf47, leaf161, leaf162, leaf187, leaf188, leaf189, leaf166, leaf167, leaf168, leaf56, leaf169, leaf62, .dead]

def tree81 : Certificate := .split 6 ![.dead, leaf173, leaf174, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf178, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree82 : Certificate := .split 13 ![leaf61, tree80, leaf63, leaf170, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf196, leaf172, leaf71, .dead, leaf72, leaf73, tree81]

def tree83 : Certificate := .split 6 ![.dead, leaf173, leaf174, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf178, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree84 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree83]

def tree85 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf200, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf108, leaf201, leaf55, leaf56, leaf57, tree84, .dead]

def tree86 : Certificate := .split 1 ![leaf186, .dead, .dead, tree79, leaf191, leaf99, leaf192, leaf193, leaf194, leaf195, .dead, tree82, leaf197, leaf198, leaf199, tree85, leaf202]

def tree87 : Certificate := .split 1 ![leaf203, .dead, .dead, leaf53, leaf191, leaf99, leaf192, leaf204, leaf205, leaf206, .dead, leaf207, leaf197, leaf198, leaf208, leaf108, leaf202]

def tree88 : Certificate := .split 6 ![.dead, leaf74, leaf174, leaf76, leaf77, leaf78, .dead, leaf79, leaf80, leaf81, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree89 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree88]

def tree90 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, tree87, leaf54, leaf55, leaf56, leaf57, tree89, .dead]

def tree91 : Certificate := .split 10 ![leaf152, leaf153, .dead, .dead, leaf154, leaf42, leaf155, leaf156, leaf157, leaf158, .dead, tree86, leaf179, leaf180, leaf181, tree90, leaf185]

def tree92 : Certificate := .split 9 ![leaf39, .dead, .dead, leaf40, tree76, tree91, leaf209, leaf125, leaf126, .dead, leaf127, leaf128, leaf210, leaf211, leaf131, leaf132, leaf212]

def tree93 : Certificate := .split 5 ![tree69, leaf112, leaf213, leaf114, leaf115, .dead, tree92, leaf116, leaf117, leaf118, leaf119, leaf120, leaf121, leaf122, .dead, .dead, leaf123]

def leaf214 : Certificate := .leaf [0, 7, 1, 2, 3, 6] [5, 14, 15, 4, 12] 0 5

def leaf215 : Certificate := .leaf [0, 7, 1, 2, 3] [5, 14, 15, 4, 12] 7 5

def leaf216 : Certificate := .leaf [0, 7, 1, 2, 3, 8] [5, 14, 15, 4, 12] 1 5

def leaf217 : Certificate := .leaf [0, 7, 1, 2, 3, 9] [5, 14, 15, 4, 12] 1 5

def leaf218 : Certificate := .leaf [0, 7, 1, 2, 3, 10] [5, 14, 15, 4, 12] 2 5

def leaf219 : Certificate := .leaf [0, 7, 1, 2, 3, 12, 6] [5, 14, 15, 4, 13] 0 5

def leaf220 : Certificate := .leaf [0, 7, 1, 2, 3, 13, 6] [5, 14, 15, 4, 12] 0 5

def leaf221 : Certificate := .leaf [0, 7, 1, 2, 3, 14] [5, 15, 4, 12] 0 5

def leaf222 : Certificate := .leaf [0, 7, 2, 3, 15] [5, 14, 6, 16, 1, 10, 11, 4, 12] 0 5

def leaf223 : Certificate := .leaf [0, 8, 1, 10, 3, 11, 15] [5, 14, 6, 16, 7, 2, 4, 12] 0 5

def leaf224 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 15] [5, 14, 6, 16, 8, 2, 4, 12] 0 5

def leaf225 : Certificate := .leaf [0, 7, 1, 10, 3, 11, 15] [5, 14, 6, 16, 9, 2, 4, 12] 0 5

def leaf226 : Certificate := .leaf [0, 8, 1, 10, 3, 4, 12, 13, 16] [5, 14, 6, 7, 2] 0 5

def leaf227 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 13, 16] [5, 14, 6, 8, 2] 0 5

def leaf228 : Certificate := .leaf [0, 7, 1, 10, 3, 4, 12, 13, 16] [5, 14, 6, 9, 2] 0 5

def tree94 : Certificate := .split 6 ![.dead, leaf74, leaf174, leaf76, leaf77, leaf78, .dead, leaf226, leaf227, leaf228, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree95 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree94]

def tree96 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf223, leaf224, leaf225, leaf53, leaf110, leaf55, leaf56, leaf57, tree95, .dead]

def leaf229 : Certificate := .leaf [0, 7, 2, 3, 15] [5, 14, 6, 16, 1, 11, 4, 12] 0 5

def tree97 : Certificate := .split 6 ![.dead, leaf74, leaf174, leaf76, leaf77, leaf78, .dead, leaf226, leaf227, leaf228, leaf82, leaf83, leaf84, leaf85, leaf86, leaf87, .dead]

def tree98 : Certificate := .split 13 ![leaf61, leaf62, leaf63, leaf64, leaf65, .dead, .dead, leaf66, leaf67, leaf68, leaf69, leaf70, leaf71, .dead, leaf72, leaf73, tree97]

def tree99 : Certificate := .split 16 ![.dead, .dead, leaf45, leaf46, leaf47, leaf48, leaf49, leaf223, leaf224, leaf225, leaf108, leaf110, leaf55, leaf56, leaf57, tree98, .dead]

def tree100 : Certificate := .split 1 ![leaf186, .dead, .dead, tree96, leaf191, leaf99, leaf192, leaf193, leaf194, leaf195, .dead, leaf229, leaf197, leaf198, leaf199, tree99, leaf202]

def tree101 : Certificate := .split 10 ![leaf152, leaf153, .dead, .dead, leaf154, leaf42, leaf155, leaf156, leaf157, leaf158, .dead, leaf222, leaf179, leaf180, leaf181, tree100, leaf185]

def leaf230 : Certificate := .leaf [0, 7, 1, 2, 3, 16] [5, 14, 15, 4, 12] 0 5

def tree102 : Certificate := .split 3 ![leaf149, leaf150, leaf151, .dead, .dead, tree93, leaf214, leaf215, leaf216, leaf217, leaf218, .dead, leaf219, leaf220, leaf221, tree101, leaf230]

def leaf231 : Certificate := .leaf [0, 7, 1, 2, 6] [5, 14, 15, 4, 12] 0 5

def leaf232 : Certificate := .leaf [0, 7, 1, 2, 10] [5, 14, 15, 4, 12] 2 5

def leaf233 : Certificate := .leaf [0, 7, 2, 11, 15] [5, 14, 6, 16, 1, 10, 3, 4, 12] 0 5

def leaf234 : Certificate := .leaf [0, 7, 1, 2, 12, 6] [5, 14, 15, 4, 13] 0 5

def leaf235 : Certificate := .leaf [0, 7, 1, 2, 13, 6] [5, 14, 15, 4, 12] 0 5

def leaf236 : Certificate := .leaf [0, 7, 1, 2, 16] [5, 14, 15, 4, 12] 0 5

def tree103 : Certificate := .split 2 ![leaf58, leaf148, .dead, .dead, .dead, tree102, leaf231, leaf88, leaf89, leaf90, leaf232, leaf233, leaf234, leaf235, leaf95, leaf96, leaf236]

def leaf237 : Certificate := .leaf [0, 7, 1, 2, 3, 11, 16] [5, 14, 15, 4, 12] 0 5

def tree104 : Certificate := .split 11 ![leaf136, leaf137, leaf138, leaf139, .dead, .dead, leaf140, leaf141, leaf142, leaf143, leaf144, .dead, leaf145, leaf146, leaf147, tree103, leaf237]

def leaf238 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 6] [5, 14, 15] 0 5

def leaf239 : Certificate := .leaf [0, 8, 2, 4, 12, 6] [5, 14, 15, 7, 1, 10, 3, 11] 0 5

def leaf240 : Certificate := .leaf [0, 7, 2, 4, 12, 6] [5, 14, 15, 8, 1, 10, 3, 11] 0 5

def leaf241 : Certificate := .leaf [0, 7, 2, 4, 12, 6] [5, 14, 15, 9, 1, 10, 3, 11] 0 5

def leaf242 : Certificate := .leaf [0, 7, 1, 2, 4, 12, 6] [5, 14, 15, 10, 3, 11] 0 5

def leaf243 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 6] [5, 14, 15, 11] 0 5

def leaf244 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 13, 6] [5, 14, 15, 12] 0 5

def leaf245 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 6] [5, 14, 15, 13] 0 5

def leaf246 : Certificate := .leaf [0, 7, 1, 2, 3, 4, 12, 6] [5, 14, 15] 0 14

def leaf247 : Certificate := .leaf [0, 7, 2, 4, 12, 6] [5, 14, 15, 16, 1, 10, 3, 11] 0 5

def tree105 : Certificate := .split 15 ![.dead, leaf0, tree46, leaf135, tree104, leaf238, .dead, leaf239, leaf240, leaf241, leaf242, leaf243, leaf244, leaf245, leaf246, .dead, leaf247]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate_valid : Valid tree105 [] := by
  decide

end PEqualNP.Outside.L_lib_28796

theorem PEqualNP.Outside.L_lib_28796 :
let N : List (List ℕ) := [[7, 8, 9], [2, 10], [3, 4], [4, 11], [12, 13], [14, 15], [0, 16], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [4, 5], [5, 6, 13], [5, 6], [0, 6, 15], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 17 →
  (∀ v : ℕ, v < 17 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 17 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro graph length hypothesis
  exact PEqualNP.Outside.L_lib_28796.sound
    PEqualNP.Outside.L_lib_28796.tree105 []
    PEqualNP.Outside.L_lib_28796.certificate_valid graph hypothesis (by simp)
