import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135871

-- Finite witness verification adapted from lean/PEqualNP/Outside/L_meta_135859.lean
-- at e6ab5323d9a96576fa69887fd1617379132078a8, with a new circuit and table.
open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [10, 12]⟩,
    ⟨.and, [8, 13]⟩], 14⟩

def fromBits (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => b5

lemma fin6_eta (x : Fin 6 → Bool) :
    x = fromBits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl

lemma fan_ok : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

lemma readsBack_aux :
    ∀ j : Fin 9, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs,
      i < 6 + j.val := by
  decide

lemma readsBack_ok : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  intro j hj
  exact readsBack_aux ⟨j, hj⟩

lemma eval_ok (b0 b1 b2 b3 b4 b5 : Bool) :
    witness.eval (List.ofFn (fromBits b0 b1 b2 b3 b4 b5)) =
      (18446199892762169616 : Nat).testBit
        (PEqualNP.MetaComplexity.tableIndex (fromBits b0 b1 b2 b3 b4 b5)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide +kernel

end PEqualNP.Outside.L_meta_135871

theorem PEqualNP.Outside.L_meta_135871 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18446199892762169616 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨PEqualNP.Outside.L_meta_135871.witness,
    PEqualNP.Outside.L_meta_135871.fan_ok,
    PEqualNP.Outside.L_meta_135871.readsBack_ok,
    rfl,
    by simp [PEqualNP.NotBracket.notCount, PEqualNP.Outside.L_meta_135871.witness],
    fun x => ?_⟩
  rw [PEqualNP.Outside.L_meta_135871.fin6_eta x]
  exact PEqualNP.Outside.L_meta_135871.eval_ok (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
