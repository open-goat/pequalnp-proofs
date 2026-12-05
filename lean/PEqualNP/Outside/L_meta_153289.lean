import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153289

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 3]⟩, ⟨.or, [9, 0]⟩], 10⟩

theorem fan : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 8192 in
theorem rows : ∀ a b c d e f : Bool,
    let x : Fin 6 → Bool := ![a, b, c, d, e, f]
    circuit.eval (List.ofFn x) = (18422818335611682730 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_153289

theorem PEqualNP.Outside.L_meta_153289 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335611682730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_153289.circuit, PEqualNP.Outside.L_meta_153289.fan, by decide, ?_⟩
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5] := by
    funext i
    fin_cases i <;> rfl
  have h := PEqualNP.Outside.L_meta_153289.rows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  change PEqualNP.Outside.L_meta_153289.circuit.eval (List.ofFn _) = _ at h
  simpa only [← hx] using h
