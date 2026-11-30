import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_109266_aux

open PEqualNP.CircuitLowerBounds

def gates : List Gate :=
  [⟨.or, [1, 6]⟩,
   ⟨.or, [4, 6]⟩,
   ⟨.or, [2, 9]⟩,
   ⟨.or, [10, 5]⟩,
   ⟨.or, [0, 7]⟩,
   ⟨.and, [11, 12]⟩,
   ⟨.and, [3, 8]⟩,
   ⟨.and, [1, 4]⟩,
   ⟨.and, [2, 9]⟩,
   ⟨.or, [0, 8]⟩,
   ⟨.or, [17, 3]⟩,
   ⟨.or, [5, 7]⟩,
   ⟨.and, [18, 19]⟩,
   ⟨.or, [13, 14]⟩,
   ⟨.or, [21, 15]⟩,
   ⟨.or, [22, 16]⟩,
   ⟨.or, [23, 20]⟩]

lemma gates_ok :
    ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  have h : gates.all (fun g =>
      (match g.op with | .and => true | .or => true | _ => false) &&
        Nat.ble g.inputs.length 2) = true := by decide
  intro g hg
  have hg' := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at hg'
  refine ⟨?_, hg'.2⟩
  cases hop : g.op <;> simp [hop] at hg' ⊢

end PEqualNP.Outside.L_meta_109266_aux

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_109266 :
    ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ),
      (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
        g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧
      gates.length ≤ 17 ∧ ∀ x : Fin 8 → Bool,
      PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide
        (∃ i < ([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 2, 6,
                     3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2,
          (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6,
                          2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0)
            false = true ∧
          (List.ofFn x).getD (([0, 2, 1, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6,
                          2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0)
            false = true) := by
  refine ⟨PEqualNP.Outside.L_meta_109266_aux.gates, 24,
    PEqualNP.Outside.L_meta_109266_aux.gates_ok, by decide, ?_⟩
  decide +kernel
