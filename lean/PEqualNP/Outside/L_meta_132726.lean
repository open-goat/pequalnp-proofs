import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

-- Adapted from lean/PEqualNP/Outside/L_meta_132337.lean at
-- bcea3db50003007d8a0b55893ebabec9a063b690, using the new table and its chain.
namespace PEqualNP.Outside.L_meta_132726_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.Helpers.PermInputs

def emb : Fin 6 → Fin 8 := fun i => ⟨i.1, by omega⟩

lemma rel_pad (x : Fin 6 → Bool) :
    Rel 6 8 emb (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, fun w => ?_⟩
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_append _ _ _ _ (by simp [emb]; omega)]
    simp [emb]
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

lemma relabel_fan (C : Circuit) (hf : FanInTwo C) : FanInTwo (relabel 6 8 emb C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(hf g0 hg0).1, by simpa [relGate] using (hf g0 hg0).2⟩

lemma relabel_notCount (C : Circuit) :
    PEqualNP.NotBracket.notCount (relabel 6 8 emb C) = PEqualNP.NotBracket.notCount C := by
  unfold PEqualNP.NotBracket.notCount relabel
  simp only [List.filter_map]
  rw [List.length_map]
  rfl

lemma eval_relabel_pad (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 emb C).wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb C.output) false =
      C.eval (List.ofFn x) :=
  (rel_fold 6 8 emb C.gates _ _ (rel_pad x)).2.2 C.output

def mkPt (n : Nat) : Fin 6 → Bool := fun i => n.testBit i.1

end PEqualNP.Outside.L_meta_132726_aux

open PEqualNP.Outside.L_meta_132726_aux PEqualNP.MetaComplexity.Helpers.PermInputs

theorem PEqualNP.Outside.L_meta_132726 : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (12153149409936902401 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C hf hev
  let C' := relabel 6 8 emb C
  obtain ⟨h, hmono, hlt, hstep⟩ :=
    PEqualNP.MarkedInversionRank.circuit_rank (n := 6) C' (relabel_fan C hf)
  have hval (x : Fin 6 → Bool) :
      (C'.wires (List.ofFn x ++ [false, true])).getD (wmap 6 8 emb C.output) false =
        (12153149409936902401 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) :=
    (eval_relabel_pad C x).trans (hev x)
  have fall {x y : Fin 6 → Bool} (hxy : x ≤ y)
      (hx : (12153149409936902401 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x) = true)
      (hy : (12153149409936902401 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex y) = false) :
      h x < h y := by
    apply Nat.lt_of_le_of_ne (hmono hxy)
    intro heq
    have hout := hstep x y hxy heq _ ((hval x).trans hx)
    rw [hval y, hy] at hout
    exact Bool.false_ne_true hout
  have h01 : h (mkPt 0) < h (mkPt 1) := fall (by decide) (by decide) (by decide)
  have h12 : h (mkPt 1) ≤ h (mkPt 33) := hmono (by decide)
  have h23 : h (mkPt 33) < h (mkPt 41) := fall (by decide) (by decide) (by decide)
  have hbd := hlt (mkPt 41)
  change h (mkPt 41) < 2 ^ PEqualNP.NotBracket.notCount (relabel 6 8 emb C) at hbd
  rw [relabel_notCount] at hbd
  by_contra hlt2
  have hle1 : PEqualNP.NotBracket.notCount C ≤ 1 := by omega
  have hpow : 2 ^ PEqualNP.NotBracket.notCount C ≤ 2 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hle1
  omega
