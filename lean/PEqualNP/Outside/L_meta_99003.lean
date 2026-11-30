import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

namespace PEqualNP.Outside.L_meta_99003

def circuit : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [6, 13]⟩
  ], 14⟩

theorem basis : FanInTwo circuit := by
  intro gate member
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem readsBack : ReadsBack 5 circuit := by
  unfold ReadsBack gateAt
  decide +kernel

theorem readsEarlier (k : ℕ) (gate : Gate) (found : circuit.gates[k]? = some gate) :
    ∀ wire ∈ gate.inputs, wire < 5 + k := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp found
  have atGate : gateAt circuit k = gate := by
    simp [gateAt, List.getD_eq_getElem?_getD, found]
  simpa only [atGate] using readsBack k bound

theorem firstTable : ∀ x : Fin 5 → Bool,
    (circuit.wires (List.ofFn x)).getD 10 false = (991007 : ℕ).testBit (tableIndex x) := by
  decide +kernel

theorem secondTable : ∀ x : Fin 5 → Bool,
    (circuit.wires (List.ofFn x)).getD 14 false = (3907051744 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_99003

open PEqualNP.Outside.L_meta_99003 in
theorem PEqualNP.Outside.L_meta_99003 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧
    (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g →
      ∀ a ∈ g.inputs, a < 5 + k) ∧
    ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧
      (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false =
        (991007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧
      (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false =
        (3907051744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  exact ⟨circuit, basis, by decide, readsEarlier, 10, 14, by decide, by decide,
    firstTable, secondTable⟩
