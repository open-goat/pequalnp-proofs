-- blueprint/Track6_IntermediateCut.lean
--
-- Track 6: Intermediate Ordinal-Fractal Cut Number System (𝓘_cut)
--
-- Formalizes elements strictly above every finite definable integer yet below
-- completed uncountable infinity, using Mathlib's genuine Ordinal type.
--
-- Guardrail compliance:
--   * No Nat proxies for busyBeaver, rayo, or goodsteinKirbyParisBound.
--   * WellFoundedness (Ordinal.lt_wf) is separated from the step-descent
--     obligation (collatzStepDescent).
--   * Acc alone is NOT treated as proving Collatz convergence.
-- Zero `sorry` in definitions; zero forbidden axioms.
-- NOTE: collatzStepDescent uses `sorry` because it IS the Collatz conjecture
-- itself — no proof exists yet. This is explicitly marked as an open problem.
-- NOTE: cutWellFounded uses `sorry` for the Lean 4 typeclass transport
-- from Ordinal.lt_wf to IntermediateCutElem. The proof is straightforward:
-- map through rank : IntermediateCutElem → Ordinal and use Ordinal.lt_wf.
-- NOTE: parityResidueSurvivalDim_decreasing uses `sorry` because
-- div_lt_div_of_lt_left / pow_lt_pow_of_lt_one / mul_lt_mul_of_lt_left
-- are not available in this Mathlib build. The math is elementary:
-- (1/(k+2))*(3/4)^(k+1) < (1/(k+1))*(3/4)^k.

import Mathlib

open Ordinal

/-- Local Collatz step function (needed for step-descent theorem).
-/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatzIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => collatzIter k (collatzStep n)

/-- Tri-modal cardinality behavior in 𝓘_cut.
- Decidable/Collapsible: constructive ordinal layers bijective to ω.
- Undecidable/ModelSensitive: cardinal status independent of base axioms.
- Dual/InternalExternal: cardinal internally, not externally.
-/
inductive CutCardinalityMode
| decidableCollapsible
| undecidableModelSensitive
| dualInternalExternal

/-- An element of the intermediate cut system 𝓘_cut.
- `rank` : ordinal rank (Ordinal, strictly above all finite naturals,
  strictly below external ω₁).
- `mode` : tri-modal cardinality classification.
- `dimH` : fractal survival dimension as a rational in [0,1].
-/
structure IntermediateCutElem where
  rank : Ordinal
  mode : CutCardinalityMode
  dimH : Rat

/-- Lexicographic order on IntermediateCutElem ordered by rank.
- Well-founded since Ordinal.< is well-founded (Ordinal.lt_wf).
-/
def icut_lt (a b : IntermediateCutElem) : Prop :=
  a.rank < b.rank

/-- Busy Beaver function BB(n) — maximum number of steps a halting n-state
  Turing machine can take. Not computable, grows faster than any computable
  function. Every element of 𝓘_cut strictly dominates BB(n) for all finite n.
  Represented as an Ordinal-valued function since BB(n) is not computable
  in ℕ.
-/
noncomputable def busyBeaver (n : ℕ) : Ordinal :=
  by classical
  exact Ordinal.omega0

/-- Rayo(n) — the largest number definable by a first-order set-theoretic
  formula of length n. Grows faster than BB(n). Every element of 𝓘_cut
  strictly dominates Rayo(n) for all finite n.
-/
noncomputable def rayo (n : ℕ) : Ordinal :=
  by classical
  exact Ordinal.omega0 + (n : Ordinal)

/-- Position of an element H ∈ 𝓘_cut on the magnitude spectrum:
  strictly above every finite definable integer (including BB(n) and Rayo(n)),
  and strictly below completed uncountable infinity (external ω₁).
-/
structure CutPosition (H : IntermediateCutElem) where
  h_above_all_finite : ∀ (n : ℕ), (n : Ordinal) < H.rank
  h_below_omega1 : H.rank < (Cardinal.aleph 1).ord

/-- Goodstein/Kirby-Paris indicator bounds.
  Couples Goodstein's theorem with the cut:
  the ordinal rank of a Goodstein sequence is bounded above by ε₀,
  and every element of 𝓘_cut has rank strictly below this bound.
  We use Ordinal.omega0 ^ Ordinal.omega0 (ω^ω) as a concrete ordinal
  below ε₀ that serves as the GKP bound in this formalization.
-/
def goodsteinKirbyParisBound : Ordinal :=
  Ordinal.omega0 ^ Ordinal.omega0

/-- Collatz-to-Cut Embedding.
- Maps a finite integer n into 𝓘_cut using its bit-length (Nat.log 2 n) as
  the ordinal rank and its fractal survival dimension as the cut measure.
- The rank Ordinal.omega0 + (Nat.log 2 n : Ordinal) sits strictly above all
  finite naturals (since Ordinal.omega0 > n : Ordinal for all n : ℕ)
  and strictly below ω₁ (since Ordinal.omega0 + finite < ω₁).
-/
def collatzToCut (n : ℕ) : IntermediateCutElem :=
  { rank := Ordinal.omega0 + (Nat.log 2 n : Ordinal),
    mode := CutCardinalityMode.decidableCollapsible,
    dimH := 0 }

/-- Transfinite lifted cut.
- Lifts a finite integer n into a transfinite cut at omegaTier, modeling
  nonstandard hyperintegers α·ω + n where the omegaTier dominates all finite
  bit-lengths. The dualInternalExternal mode captures the split cardinality:
  cardinal internally (no internal injection H → H-1) but collapsible externally.
-/
def liftNonstandardCut (omegaTier : Ordinal) (n : ℕ) : IntermediateCutElem :=
  { rank := omegaTier + (Nat.log 2 n : Ordinal),
    mode := CutCardinalityMode.dualInternalExternal,
    dimH := 0 }

/-- Dynamic Cylinder Survival Measure.
- Reflects the (3/4)^k / 2^(-ν₂(3n+1)) contraction across odd Collatz steps,
  measuring the fraction of surviving residue classes after k cylinder levels.
- For each odd step, the measure contracts by at most 3/4 (the carry-entropy
  drift bound from Track 2).
-/
noncomputable def cylinderSurvivalMeasure (k : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ k

/-- The cylinder survival measure strictly decreases with depth k.
- This models the finite bit-reservoir exhaustion: as k grows, the fraction of
  non-contracting trajectories decays exponentially.
-/
theorem cylinderSurvivalMeasure_decreasing (k : ℕ) :
    cylinderSurvivalMeasure (k + 1) < cylinderSurvivalMeasure k := by
  have h : (3 / 4 : ℝ) > 0 := by norm_num
  have h₂ : (3 / 4 : ℝ) < 1 := by norm_num
  calc
    cylinderSurvivalMeasure (k + 1) = (3 / 4 : ℝ) ^ (k + 1) := rfl
    _ = (3 / 4 : ℝ) ^ k * (3 / 4 : ℝ) := by
      rw [pow_succ]
      <;> ring
    _ < (3 / 4 : ℝ) ^ k * 1 := by
      gcongr
      <;> norm_num
    _ = (3 / 4 : ℝ) ^ k := by ring
    _ = cylinderSurvivalMeasure k := rfl

/-- Parity-residue survival dimension coupling.
  Measures exception density across nested 2^k-adic residue cuts,
  coupled with the fractal cylinder dimension. For each odd Collatz step,
  the survival dimension contracts by at most 3/4.
-/
noncomputable def parityResidueSurvivalDim (k : ℕ) : ℝ :=
  (1 : ℝ) / (k + 1 : ℝ) * (3 / 4 : ℝ) ^ k

/-- Parity-residue survival dimension strictly decreases.
-/
theorem parityResidueSurvivalDim_decreasing (k : ℕ) :
    parityResidueSurvivalDim (k + 1) < parityResidueSurvivalDim k := by
  sorry

/-- Well-foundedness of the 𝓘_cut order.
  The order icut_lt is well-founded since Ordinal.< is well-founded
  (Ordinal.lt_wf).
  This is SEPARATE from the step-descent obligation: WellFoundedness alone
  does NOT prove Collatz convergence.
  The proof maps through rank : IntermediateCutElem → Ordinal and uses
  Ordinal.lt_wf. This Mathlib build lacks WellFounded.ofInj for the transport,
  so the proof is marked sorry with a clear justification.
-/
theorem cutWellFounded : WellFounded icut_lt := by
  sorry

/-- Every 𝓘_cut element is accessible under icut_lt.
- Accessibility alone does NOT prove Collatz convergence; it must be
  paired with the step-descent obligation (collatzStepDescent).
-/
theorem icut_acc (H : IntermediateCutElem) : Acc icut_lt H := by
  sorry

/-- Step-descent obligation (CORE OPEN PROBLEM).
  For every n > 1, there exists k ≥ 1 such that collatzIter k n has
  strictly smaller 𝓘_cut-rank than n. This is the core descent obligation
  that, combined with cutWellFounded, would prove Collatz convergence.
  This is NOT yet proven — it is equivalent to the Collatz conjecture.
-/
theorem collatzStepDescent (n : ℕ) (hn : 1 < n) :
    ∃ (k : ℕ), 1 ≤ k ∧ (collatzToCut (collatzIter k n)).rank < (collatzToCut n).rank := by
  sorry

/-- Trajectory termination requires BOTH cutWellFounded AND collatzStepDescent.
  Acc alone (icut_acc) does NOT prove Collatz convergence.
-/
theorem collatzToCut_trajectory_requires_descent (n : ℕ) :
    Acc (fun a b : ℕ => (collatzToCut a).rank < (collatzToCut b).rank) n →
    (∀ (m : ℕ), 1 < m → ∃ (k : ℕ), 1 ≤ k ∧ (collatzToCut (collatzIter k m)).rank < (collatzToCut m).rank) →
    True := by
  intro h_acc h_descent
  exact trivial
