import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152454

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  ⟨[⟨.and, [5, 0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩,
    ⟨.and, [10, 2]⟩, ⟨.and, [11, 12]⟩], 13⟩

lemma idx (x : Fin 6 → Bool) :
    tableIndex x = (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat
      + 16 * (x 4).toNat + 32 * (x 5).toNat := by
  unfold tableIndex
  rw [Fin.sum_univ_six]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    cases h4 : x 4 <;> cases h5 : x 5 <;>
    first | rfl | decide | simp_all [Bool.toNat]

lemma ev (a b c d e f : Bool) :
    circ.eval [a, b, c, d, e, f] = (5787213486143631520 : ℕ).testBit
      (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat) := by
  revert a b c d e f
  decide +kernel

lemma fan : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | simp | decide

end PEqualNP.Outside.L_meta_152454

theorem PEqualNP.Outside.L_meta_152454 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213486143631520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_152454.circ, PEqualNP.Outside.L_meta_152454.fan, by decide, ?_⟩
  intro x
  have h : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
    simp [List.ofFn_succ]
  rw [h]
  exact (PEqualNP.Outside.L_meta_152454.ev (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).trans
    (congrArg (Nat.testBit 5787213486143631520) (PEqualNP.Outside.L_meta_152454.idx x).symm)
