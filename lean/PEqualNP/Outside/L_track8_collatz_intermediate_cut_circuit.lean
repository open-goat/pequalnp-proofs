import PEqualNP.Defs.CircuitLowerBounds

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_track8_collatz_intermediate_cut_circuit_aux

/-- Track-8 helper. This checkout has no project `collatzStep`, so Track-8 carries its own
    Collatz step. Not a new data type; a plain definition inside the namespace. -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

end PEqualNP.Outside.L_track8_collatz_intermediate_cut_circuit_aux

/-- Track-8: Collatz on an odd input lands on an even number, AND
    intermediate-cut padding: a `SIZE` circuit class is monotone in its size bound.
    The padding half is a genuine circuit fact; nothing here claims novelty or P vs NP. -/
theorem PEqualNP.Outside.L_track8_collatz_intermediate_cut_circuit :
    (∀ k : ℕ, PEqualNP.Outside.L_track8_collatz_intermediate_cut_circuit_aux.collatzStep (2 * k + 1) % 2 = 0) ∧
    (∀ (s : ℕ → ℕ) (L : Language Bool), L ∈ SIZE s → L ∈ SIZE (fun n => s n + 1)) := by
  constructor
  · intro k
    unfold PEqualNP.Outside.L_track8_collatz_intermediate_cut_circuit_aux.collatzStep
    simp [Nat.add_mod, Nat.mul_mod]
  · intro s L h n
    simp only [SIZE, Set.mem_ofPred_eq] at h
    rcases h n with ⟨C, hb, hs, hd⟩
    exact ⟨C, hb, Nat.le_succ_of_le hs, hd⟩
