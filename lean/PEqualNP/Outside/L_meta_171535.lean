import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171535

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def readWire (w : List Bool) (i : ℕ) : Bool := w.getD i false

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (readWire w))]

def runGates (gs : List Gate) (w : List Bool) : List Bool := gs.foldl gateStep w

def permitted (gs : List Gate) : Prop := Monotone2 ⟨gs, 0⟩

def andAt (a b : ℕ) : Gate := ⟨GateOp.and, [a, b]⟩
def orAt (a b : ℕ) : Gate := ⟨GateOp.or, [a, b]⟩
def copyAt (a : ℕ) : Gate := ⟨GateOp.or, [a]⟩

@[simp] theorem runGates_nil (w : List Bool) : runGates [] w = w := rfl

theorem runGates_append (gs hs : List Gate) (w : List Bool) :
    runGates (gs ++ hs) w = runGates hs (runGates gs w) := List.foldl_append

theorem runGates_tail (gs : List Gate) (w : List Bool) :
    ∃ ys : List Bool, runGates gs w = w ++ ys ∧ ys.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
      obtain ⟨ys, eq, hy⟩ := ih (gateStep w g)
      refine ⟨g.op.eval (g.inputs.map (readWire w)) :: ys, ?_, by simp [hy]⟩
      change runGates gs (gateStep w g) = w ++ _
      rw [eq, gateStep, List.append_assoc]
      rfl

theorem runGates_length (gs : List Gate) (w : List Bool) :
    (runGates gs w).length = w.length + gs.length := by
  obtain ⟨ys, eq, hy⟩ := runGates_tail gs w
  simp [eq, hy]

theorem readWire_run_old (gs : List Gate) {w : List Bool} {i : ℕ} (h : i < w.length) :
    readWire (runGates gs w) i = readWire w i := by
  obtain ⟨ys, eq, _⟩ := runGates_tail gs w
  rw [eq, readWire, readWire, List.getD_append w ys false i h]

theorem readWire_circuit (C : Circuit) (w : List Bool) :
    C.eval w = readWire (runGates C.gates w) C.output := rfl

theorem permitted_append (gs hs : List Gate) :
    permitted (gs ++ hs) ↔ permitted gs ∧ permitted hs := by
  unfold permitted Monotone2
  constructor
  · intro h
    exact ⟨fun g hg => h g (List.mem_append.mpr (Or.inl hg)),
      fun g hg => h g (List.mem_append.mpr (Or.inr hg))⟩
  · rintro ⟨h, h'⟩ g hg
    exact (List.mem_append.mp hg).elim (h g) (h' g)

theorem run_pair (w : List Bool) (b c o : ℕ) :
    runGates [andAt b c, orAt o w.length] w =
      w ++ [readWire w b && readWire w c,
        readWire (w ++ [readWire w b && readWire w c]) o || (readWire w b && readWire w c)] := by
  have h : readWire (w ++ [readWire w b && readWire w c]) w.length =
      (readWire w b && readWire w c) := by
    simp [readWire]
  simp [runGates, gateStep, andAt, orAt, GateOp.eval, List.append_assoc, h]

def thresholdRow (p b t : ℕ) (old : ℕ → ℕ) : ℕ → List Gate
  | 0 => []
  | j + 1 => thresholdRow p b t old j ++
      [andAt b (if j = 0 then t else old (j - 1)), orAt (old j) (p + 2 * j)]

@[simp] theorem thresholdRow_length (p b t : ℕ) (old : ℕ → ℕ) (count : ℕ) :
    (thresholdRow p b t old count).length = 2 * count := by
  induction count with
  | zero => rfl
  | succ count ih => simp [thresholdRow, ih, Nat.mul_succ]

theorem thresholdRow_permitted (p b t : ℕ) (old : ℕ → ℕ) (count : ℕ) :
    permitted (thresholdRow p b t old count) := by
  induction count with
  | zero => simp [thresholdRow, permitted, Monotone2]
  | succ count ih =>
      rw [thresholdRow, permitted_append]
      exact ⟨ih, by simp [permitted, Monotone2, andAt, orAt]⟩

theorem thresholdRow_read {p b t count j : ℕ} (old : ℕ → ℕ) (w : List Bool)
    (hp : w.length = p) (hb : b < p) (ht : t < p) (ho : ∀ i < count, old i < p)
    (hj : j < count) :
    readWire (runGates (thresholdRow p b t old count) w) (p + 2 * j + 1) =
      (readWire w (old j) || (readWire w b && readWire w (if j = 0 then t else old (j - 1)))) := by
  induction count with
  | zero => omega
  | succ count ih =>
      let prev := runGates (thresholdRow p b t old count) w
      have hprev : prev.length = p + 2 * count := by simp [prev, runGates_length, hp]
      rw [thresholdRow, runGates_append]
      change readWire (runGates [_, _] prev) _ = _
      by_cases h : j < count
      · rw [readWire_run_old _ (show p + 2 * j + 1 < prev.length by omega)]
        exact ih (fun i hi => ho i (by omega)) h
      · have he : j = count := by omega
        subst j
        have hi : (if count = 0 then t else old (count - 1)) < w.length := by
          rw [hp]
          split
          · exact ht
          · exact ho _ (by omega)
        have hbo : b < w.length := by omega
        have hoo := ho count (Nat.lt_succ_self _)
        have hpo : old count < prev.length := by omega
        rw [← hprev, run_pair]
        rw [readWire, List.getD_append_right _ _ _ _ (by omega)]
        simp only [Nat.add_sub_cancel_left, List.getD_cons_succ, List.getD_cons_zero]
        rw [readWire, List.getD_append _ _ _ _ hpo]
        change (readWire prev (old count) ||
          (readWire prev b && readWire prev (if count = 0 then t else old (count - 1)))) = _
        rw [readWire_run_old _ hbo, readWire_run_old _ hi,
          readWire_run_old _ (show old count < w.length by omega)]

def thresholdProgram (p cap t f : ℕ) : List ℕ → List Gate × (ℕ → ℕ)
  | [] => ([], fun _ => f)
  | b :: rest =>
    let prev := thresholdProgram p cap t f rest
    (prev.1 ++ thresholdRow (p + prev.1.length) b t prev.2 cap,
      fun j => p + prev.1.length + 2 * j + 1)

theorem thresholdProgram_length (p cap t f : ℕ) (bs : List ℕ) :
    (thresholdProgram p cap t f bs).1.length = 2 * cap * bs.length := by
  induction bs with
  | nil => simp [thresholdProgram]
  | cons b bs ih => simp [thresholdProgram, ih, Nat.mul_succ]

theorem thresholdProgram_port {p cap t f j : ℕ} (hf : f < p) (hj : j < cap) (bs : List ℕ) :
    (thresholdProgram p cap t f bs).2 j < p + (thresholdProgram p cap t f bs).1.length := by
  cases bs with
  | nil => simpa [thresholdProgram] using hf
  | cons b bs => simp only [thresholdProgram, List.length_append, thresholdRow_length]; omega

theorem thresholdProgram_permitted (p cap t f : ℕ) (bs : List ℕ) :
    permitted (thresholdProgram p cap t f bs).1 := by
  induction bs with
  | nil => simp [thresholdProgram, permitted, Monotone2]
  | cons b bs ih =>
      simp only [thresholdProgram, permitted_append]
      exact ⟨ih, thresholdRow_permitted _ _ _ _ _⟩

theorem thresholdProgram_read {p cap t f : ℕ} (w : List Bool) (bs : List ℕ)
    (hw : w.length = p) (ht : t < p) (hf : f < p)
    (htrue : readWire w t = true) (hfalse : readWire w f = false)
    (hbs : ∀ b ∈ bs, b < p) (j : ℕ) (hj : j < cap) :
    readWire (runGates (thresholdProgram p cap t f bs).1 w) ((thresholdProgram p cap t f bs).2 j) =
      decide (j + 1 ≤ (bs.map (readWire w)).count true) := by
  induction bs generalizing j with
  | nil => simpa [thresholdProgram, runGates, hfalse]
  | cons b bs ih =>
      let old := thresholdProgram p cap t f bs
      let prev := runGates old.1 w
      have hp : prev.length = p + old.1.length := by simp [prev, runGates_length, hw]
      have hb : b < p := hbs b (List.mem_cons_self)
      have htail : ∀ z ∈ bs, z < p := fun z hz => hbs z (List.mem_cons_of_mem _ hz)
      have h1 (i : ℕ) (hi : i < cap) := ih htail i hi
      have h2 (i : ℕ) (hi : i < cap) : old.2 i < p + old.1.length :=
        thresholdProgram_port hf hi bs
      simp only [thresholdProgram, runGates_append]
      change readWire (runGates (thresholdRow (p + old.1.length) b t old.2 cap) prev)
          (p + old.1.length + 2 * j + 1) = _
      rw [thresholdRow_read old.2 prev hp (by omega) (by omega) h2 hj]
      rw [readWire_run_old _ (show b < w.length by omega)]
      rw [show readWire prev (old.2 j) = decide (j + 1 ≤ (bs.map (readWire w)).count true) from
        h1 j hj]
      by_cases hjz : j = 0
      · subst j
        change (decide (1 ≤ (bs.map (readWire w)).count true) ||
            (readWire w b && readWire prev t)) =
          decide (1 ≤ ((b :: bs).map (readWire w)).count true)
        have hpt : readWire prev t = true :=
          (readWire_run_old _ (show t < w.length by omega)).trans htrue
        rw [hpt]
        cases hbit : readWire w b <;>
          apply Bool.eq_iff_iff.mpr <;> simp [hbit, List.count_cons] <;> omega
      · rw [if_neg hjz]
        rw [show readWire prev (old.2 (j - 1)) =
            decide ((j - 1) + 1 ≤ (bs.map (readWire w)).count true) from h1 _ (by omega)]
        cases hbit : readWire w b <;>
          apply Bool.eq_iff_iff.mpr <;> simp [hbit, List.count_cons] <;> omega

end PEqualNP.Outside.L_meta_171535

namespace PEqualNP.Outside.L_meta_171535

def edgeCount (v : ℕ) : ℕ := v * (v - 1) / 2

theorem edgeCount_succ (v : ℕ) : edgeCount (v + 1) = edgeCount v + v := by
  simp only [edgeCount, ← Nat.choose_two_right]
  rw [Nat.choose_succ_succ' v 1, Nat.choose_one_right, Nat.add_comm]

theorem edgeCount_mono : Monotone edgeCount :=
  monotone_nat_of_le_succ (fun i => by rw [edgeCount_succ]; omega)

theorem edgeIndex_lt {v i j : ℕ} (hi : i < j) (hj : j < v) :
    edgeCount j + i < edgeCount v := by
  calc
    edgeCount j + i < edgeCount j + j := Nat.add_lt_add_left hi _
    _ = edgeCount (j + 1) := (edgeCount_succ j).symm
    _ ≤ edgeCount v := edgeCount_mono (Nat.succ_le_of_lt hj)

def HasClique (v m : ℕ) (x : Fin (edgeCount v) → Bool) : Prop :=
  ∃ S : Finset (Fin v), S.card = m ∧ ∀ i ∈ S, ∀ j ∈ S, i.val < j.val →
    (List.ofFn x).getD (edgeCount j.val + i.val) false = true

def leftVertex (v u : ℕ) : Fin v ↪ Fin (v + u) :=
  Fin.castLEEmb (Nat.le_add_right v u)

def rightVertex (v u : ℕ) : Fin u ↪ Fin (v + u) where
  toFun i := ⟨v + i.val, Nat.add_lt_add_left i.isLt _⟩
  inj' := by
    intro a b h
    apply Fin.ext
    have eq := congrArg Fin.val h
    change v + a.val = v + b.val at eq
    omega

def paddedGraph {v : ℕ} (u : ℕ) (x : Fin (edgeCount v) → Bool) :
    Fin (edgeCount (v + u)) → Bool :=
  fun i => if h : i.val < edgeCount v then x ⟨i.val, h⟩ else true

theorem read_ofFn {n i : ℕ} (x : Fin n → Bool) (hi : i < n) :
    (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem (List.ofFn x) false (by simpa using hi), List.getElem_ofFn]

theorem pad_read_old {v u e : ℕ} (x : Fin (edgeCount v) → Bool) (he : e < edgeCount v) :
    (List.ofFn (paddedGraph u x)).getD e false = (List.ofFn x).getD e false := by
  have he' := he.trans_le (edgeCount_mono (Nat.le_add_right v u))
  rw [read_ofFn _ he', read_ofFn _ he]
  simp [paddedGraph, he]

theorem pad_read_new {v u i j : ℕ} (x : Fin (edgeCount v) → Bool)
    (hi : i < j) (hj : j < v + u) (hv : v ≤ j) :
    (List.ofFn (paddedGraph u x)).getD (edgeCount j + i) false = true := by
  have h := edgeIndex_lt hi hj
  rw [read_ofFn _ h]
  have old : edgeCount v ≤ edgeCount j + i := (edgeCount_mono hv).trans (by omega)
  simp [paddedGraph, not_lt_of_ge old]

theorem ofFn_paddedGraph {v : ℕ} (u : ℕ) (x : Fin (edgeCount v) → Bool) :
    List.ofFn (paddedGraph u x) =
      List.ofFn x ++ List.replicate (edgeCount (v + u) - edgeCount v) true := by
  have h := edgeCount_mono (Nat.le_add_right v u)
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_replicate]
    omega
  · intro j h1 h2
    rw [← List.getD_eq_getElem _ false h1, ← List.getD_eq_getElem _ false h2]
    by_cases hj : j < edgeCount v
    · rw [List.getD_append _ _ _ _ (by simpa using hj)]
      exact pad_read_old x hj
    · have hJ : j < edgeCount (v + u) := by simpa using h1
      rw [read_ofFn _ hJ]
      rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hj),
        List.getD_replicate true (by simp only [List.length_ofFn]; omega)]
      simp [paddedGraph, hj]

theorem padded_clique {v m u : ℕ} (x : Fin (edgeCount v) → Bool) :
    HasClique (v + u) (m + u) (paddedGraph u x) ↔ HasClique v m x := by
  classical
  let left := leftVertex v u
  let right := rightVertex v u
  let bank := (Finset.univ : Finset (Fin u)).map right
  have leftVal (i : Fin v) : (left i).val = i.val := rfl
  have rightVal (i : Fin u) : (right i).val = v + i.val := rfl
  have bankCard : bank.card = u := by simp [bank]
  have inBank {j : Fin (v + u)} (h : v ≤ j.val) : j ∈ bank := by
    let b : Fin u := ⟨j.val - v, by have := j.isLt; omega⟩
    refine Finset.mem_map.mpr ⟨b, Finset.mem_univ _, Fin.ext ?_⟩
    rw [rightVal]
    change v + (j.val - v) = j.val
    omega
  have bankHigh {j : Fin (v + u)} (h : j ∈ bank) : v ≤ j.val := by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp h
    rw [rightVal]
    omega
  constructor
  · rintro ⟨S, hsize, hs⟩
    let T : Finset (Fin v) := Finset.univ.filter fun i => left i ∈ S
    have sub : S ⊆ T.map left ∪ bank := by
      intro j hj
      by_cases hjv : j.val < v
      · let a : Fin v := ⟨j.val, hjv⟩
        have he : left a = j := Fin.ext (by rfl)
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hj⟩, he⟩)
      · exact Finset.mem_union_right _ (inBank (by omega))
    have tcard : m ≤ T.card := by
      have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      simp [hsize, bankCard] at h
      omega
    obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq tcard
    refine ⟨A, hAcard, ?_⟩
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp (hA ha)).2
    have hb' := (Finset.mem_filter.mp (hA hb)).2
    have hered := hs (left a) ha' (left b) hb' (by simpa only [leftVal] using hab)
    simp only [leftVal] at hered
    rwa [pad_read_old x (edgeIndex_lt hab b.isLt)] at hered
  · rintro ⟨S, hsize, hs⟩
    have hdis : Disjoint (S.map left) bank := by
      rw [Finset.disjoint_left]
      intro j hj hbk
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hj
      have high := bankHigh hbk
      rw [leftVal] at high
      exact (Nat.not_lt_of_ge high a.isLt)
    refine ⟨S.map left ∪ bank, by rw [Finset.card_union_of_disjoint hdis]; simp [hsize, bankCard], ?_⟩
    intro a ha b hb hab
    by_cases bLow : b.val < v
    · have lo (j : Fin (v + u)) (hj : j ∈ S.map left ∪ bank) (h : j.val < v) :
          j ∈ S.map left := by
        rcases Finset.mem_union.mp hj with hh | hh
        · exact hh
        · exact (Nat.not_lt_of_ge (bankHigh hh) h).elim
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (lo a ha (hab.trans bLow))
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (lo b hb bLow)
      have hab' : a'.val < b'.val := by simpa only [leftVal] using hab
      simp only [leftVal]
      rw [pad_read_old x (edgeIndex_lt hab' b'.isLt)]
      exact hs a' ha' b' hb' hab'
    · exact pad_read_new x hab b.isLt (by omega)

end PEqualNP.Outside.L_meta_171535

namespace PEqualNP.Outside.L_meta_171535

open PEqualNP.CircuitLowerBounds

def bankProgram (cap t f : ℕ) (p : ℕ) : List (List ℕ) → List Gate × List (ℕ → ℕ)
  | [] => ([], [])
  | a :: as =>
      let head := thresholdProgram p cap t f a
      let tail := bankProgram cap t f (p + head.1.length) as
      (head.1 ++ tail.1, head.2 :: tail.2)

theorem bankProgram_permitted (cap t f p : ℕ) (groups : List (List ℕ)) :
    permitted (bankProgram cap t f p groups).1 := by
  induction groups generalizing p with
  | nil => simp [bankProgram, permitted, PEqualNP.MetaComplexity.Monotone2]
  | cons a as ih =>
      simp only [bankProgram, permitted_append]
      exact ⟨thresholdProgram_permitted _ _ _ _ _, ih _⟩

theorem bankProgram_size (cap t f p n : ℕ) (groups : List (List ℕ))
    (hc : ∀ a ∈ groups, a.length ≤ n) :
    (bankProgram cap t f p groups).1.length ≤ (2 * cap * n) * groups.length := by
  induction groups generalizing p with
  | nil => simp [bankProgram]
  | cons a as ih =>
      have ha := Nat.mul_le_mul_left (2 * cap) (hc a List.mem_cons_self)
      have hs := ih (p + (thresholdProgram p cap t f a).1.length)
        (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      rw [thresholdProgram_length] at hs
      simp only [bankProgram, List.length_append, List.length_cons]
      rw [thresholdProgram_length, Nat.mul_succ]
      exact (Nat.add_le_add ha hs).trans_eq (Nat.add_comm _ _)

theorem bankProgram_read {cap t f p : ℕ} (w : List Bool) (groups : List (List ℕ))
    (hw : w.length = p) (ht : t < p) (hf : f < p)
    (htrue : readWire w t = true) (hfalse : readWire w f = false)
    (hc : ∀ a ∈ groups, ∀ b ∈ a, b < p) (j r : ℕ) (hj : j < groups.length) (hr : r < cap) :
    let program := bankProgram cap t f p groups
    let port := (program.2.getD j (fun _ => f)) r
    port < p + program.1.length ∧
      readWire (runGates program.1 w) port =
        decide (r + 1 ≤ ((groups.getD j []).map (readWire w)).count true) := by
  induction groups generalizing p w j with
  | nil => simp at hj
  | cons a as ih =>
      let head := thresholdProgram p cap t f a
      let tail := bankProgram cap t f (p + head.1.length) as
      let w' := runGates head.1 w
      have hp : w'.length = p + head.1.length := by simp [w', runGates_length, hw]
      have reads {b : ℕ} (hb : b < p) : readWire w' b = readWire w b :=
        readWire_run_old _ (by omega)
      cases j with
      | zero =>
          simp only [bankProgram, List.getD_cons_zero, runGates_append]
          change head.2 r < p + (head.1 ++ tail.1).length ∧
            readWire (runGates tail.1 w') (head.2 r) =
              decide (r + 1 ≤ (a.map (readWire w)).count true)
          have hsmall : head.2 r < p + head.1.length := thresholdProgram_port hf hr a
          refine ⟨by simp only [List.length_append]; omega, ?_⟩
          rw [readWire_run_old _ (by omega)]
          exact thresholdProgram_read w a hw ht hf htrue hfalse (hc a List.mem_cons_self) r hr
      | succ j =>
          have hj' : j < as.length := by simpa using hj
          have hsrc : ∀ a ∈ as, ∀ b ∈ a, b < p :=
            fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b hb
          obtain ⟨hport, hresult⟩ := ih w' hp (by omega) (by omega)
            ((reads ht).trans htrue) ((reads hf).trans hfalse)
            (fun v hv b hb => (hsrc v hv b hb).trans_le (Nat.le_add_right _ _)) j hj'
          have hm : (as.getD j []) ∈ as := by
            rw [List.getD_eq_getElem as [] hj']
            exact List.getElem_mem hj'
          have he : (as.getD j []).map (readWire w') = (as.getD j []).map (readWire w) :=
            List.map_congr_left fun b hb => reads (hsrc _ hm b hb)
          simp only [bankProgram, List.getD_cons_succ, runGates_append, List.length_append]
          exact ⟨by simpa only [Nat.add_assoc] using hport, by simpa only [he] using hresult⟩

def constGates : List Gate := [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]

theorem constGates_permitted : permitted constGates := by
  simp [constGates, permitted, PEqualNP.MetaComplexity.Monotone2]

theorem run_constGates (x : List Bool) : runGates constGates x = x ++ [true, false] := by
  simp [constGates, runGates, gateStep, GateOp.eval, List.append_assoc]

def omitVar (n i : ℕ) : List ℕ := (List.range n).filter fun j => decide (j ≠ i)

def inputCases (n : ℕ) : List (List ℕ) := List.range n :: (List.range n).map (omitVar n)

theorem inputCases_length (n : ℕ) : (inputCases n).length = n + 1 := by simp [inputCases]

theorem omitVar_mem {n i j : ℕ} (hj : j ∈ omitVar n i) : j < n := by
  exact List.mem_range.mp (List.mem_filter.mp hj).1

theorem inputCases_valid {n : ℕ} {a : List ℕ} (ha : a ∈ inputCases n) :
    a.length ≤ n ∧ ∀ b ∈ a, b < n := by
  simp only [inputCases, List.mem_cons] at ha
  rcases ha with rfl | ha
  · exact ⟨by simp, fun b hb => List.mem_range.mp hb⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨by simpa [omitVar] using (List.length_filter_le _ (List.range n)),
      fun b hb => omitVar_mem hb⟩

theorem inputCases_first (n : ℕ) : (inputCases n).getD 0 [] = List.range n := rfl

theorem inputCases_rest {n i : ℕ} (hi : i < n) :
    (inputCases n).getD (i + 1) [] = omitVar n i := by
  simp only [inputCases, List.getD_cons_succ]
  rw [List.getD_eq_getElem _ [] (by simpa using hi), List.getElem_map, List.getElem_range]

theorem range_maps_input {n : ℕ} (x : List Bool) (hx : x.length = n) :
    (List.range n).map (readWire x) = x := by
  apply List.ext_getElem
  · simp [hx]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, readWire]
    exact List.getD_eq_getElem x false h2

theorem count_without (f : ℕ → Bool) (s : List ℕ) (nd : s.Nodup) {i : ℕ} (hi : i ∈ s) :
    (s.map f).count true = ((s.filter fun j => decide (j ≠ i)).map f).count true +
      (if f i then 1 else 0) := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
      obtain ⟨hn, hnd⟩ := List.nodup_cons.mp nd
      by_cases h : j = i
      · subst j
        have hh : s.filter (fun j => decide (j ≠ i)) = s :=
          List.filter_eq_self.mpr fun j hj => by
            simp only [decide_eq_true_eq]
            intro eq
            exact hn (eq ▸ hj)
        simp only [List.map_cons, List.filter_cons, ne_self_iff_false, decide_false, cond_false, hh]
        cases hbit : f i <;> simp [hbit, List.count_cons, Nat.add_comm]
      · have his : i ∈ s := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
        have hrec := ih hnd his
        cases hbit : f j <;> simp [h, hbit, List.count_cons, hrec] <;> omega

theorem omit_count {n i : ℕ} (x : List Bool) (hx : x.length = n) (hi : i < n) :
    ((omitVar n i).map (readWire x)).count true + (if readWire x i then 1 else 0) =
      x.count true := by
  have h := count_without (readWire x) (List.range n) List.nodup_range (List.mem_range.mpr hi)
  rw [range_maps_input x hx] at h
  exact h.symm

theorem ofFn_count {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true = (Finset.univ.filter fun i => x i = true).card := by
  classical
  rw [List.ofFn_eq_map]
  simp only [List.count, List.countP_eq_length_filter, List.filter_map, List.length_map]
  let l := (List.finRange n).filter fun i => x i == true
  have hnd : l.Nodup := (List.nodup_finRange n).filter _
  have he : l.toFinset = Finset.univ.filter (fun i => x i = true) := by
    ext i
    simp [l]
  exact (List.toFinset_card_of_nodup hnd).symm.trans (congrArg Finset.card he)

end PEqualNP.Outside.L_meta_171535

namespace PEqualNP.Outside.L_meta_171535

open PEqualNP.CircuitLowerBounds

abbrev Ports := ℕ → Bool → ℕ

def correctPorts (ports : Ports) (fresh old : List Bool) : Prop :=
  (∀ i b, ports i b < fresh.length) ∧
    (∀ i, readWire fresh (ports i true) = readWire old i) ∧
    (∀ i, readWire fresh (ports i false) = !(readWire old i))

def gateValue (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map (readWire w))

def allowedGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def rails (t f : ℕ) (ports : Ports) (g : Gate) : Gate × Gate :=
  let pos := g.inputs.map fun i => ports i true
  let neg := g.inputs.map fun i => ports i false
  match g.op with
  | .and => (⟨.and, pos⟩, ⟨.or, neg⟩)
  | .or => (⟨.or, pos⟩, ⟨.and, neg⟩)
  | .not => (copyAt (neg.headD t), copyAt (pos.headD f))
  | .mod _ | .maj => (copyAt f, copyAt t)

theorem rails_permitted (t f : ℕ) (ports : Ports) (g : Gate) (hg : allowedGate g) :
    permitted [(rails t f ports g).1, (rails t f ports g).2] := by
  rcases g with ⟨op, inputs⟩
  rcases hg with ⟨_, hlen⟩
  cases op <;> simp [rails, permitted, PEqualNP.MetaComplexity.Monotone2, copyAt, hlen]

theorem any_neg_eq (xs : List Bool) : (xs.map (! ·)).any id = !(xs.all id) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.any_cons, List.all_cons, ih]

theorem all_neg_eq (xs : List Bool) : (xs.map (! ·)).all id = !(xs.any id) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.any_cons, List.all_cons, ih]

theorem rails_value (t f : ℕ) (ports : Ports) (g : Gate) (hg : allowedGate g)
    {fresh old : List Bool} (h : correctPorts ports fresh old)
    (ht : t < fresh.length) (hf : f < fresh.length)
    (vt : readWire fresh t = true) (vf : readWire fresh f = false) :
    runGates [(rails t f ports g).1, (rails t f ports g).2] fresh =
      fresh ++ [gateValue g old, !(gateValue g old)] := by
  let pos := (rails t f ports g).1
  let neg := (rails t f ports g).2
  have posMap (s : List ℕ) :
      (s.map (fun i => ports i true)).map (readWire fresh) = s.map (readWire old) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => h.2.1 i
  have negMap (s : List ℕ) :
      (s.map (fun i => ports i false)).map (readWire fresh) = (s.map (readWire old)).map (! ·) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => h.2.2 i
  have values : gateValue pos fresh = gateValue g old ∧
      gateValue neg fresh = !(gateValue g old) := by
    rcases g with ⟨op, xs⟩
    cases op with
    | and =>
        simp [pos, neg, rails, gateValue, GateOp.eval, posMap, negMap]
        simpa using any_neg_eq (xs.map (readWire old))
    | or =>
        simp [pos, neg, rails, gateValue, GateOp.eval, posMap, negMap]
        simpa using all_neg_eq (xs.map (readWire old))
    | not =>
        cases xs with
        | nil => simp [pos, neg, rails, gateValue, GateOp.eval, copyAt, vt, vf]
        | cons i xs => simp [pos, neg, rails, gateValue, GateOp.eval, copyAt, h.2.1, h.2.2]
    | mod q => simp [allowedGate] at hg
    | maj => simp [allowedGate] at hg
  have source : ∀ i ∈ neg.inputs, i < fresh.length := by
    rcases g with ⟨op, xs⟩
    cases op with
    | and | or =>
        intro i hi
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hi
        exact h.1 j false
    | not =>
        cases xs with
        | nil => simpa [neg, rails, copyAt] using hf
        | cons j xs => simpa [neg, rails, copyAt] using h.1 j true
    | mod q | maj => simpa [neg, rails, copyAt] using ht
  have step : gateValue neg (gateStep fresh pos) = gateValue neg fresh := by
    unfold gateValue
    congr 1
    apply List.map_congr_left
    intro i hi
    exact List.getD_append _ _ _ _ (source i hi)
  change runGates [pos, neg] fresh = _
  change fresh ++ [gateValue pos fresh] ++ [gateValue neg (gateStep fresh pos)] = _
  rw [step, values.1, values.2, List.append_assoc]
  rfl

def extendPorts (ports : Ports) (oldNext newNext : ℕ) : Ports := fun i b =>
  if i = oldNext then newNext + (if b then 0 else 1) else ports i b

theorem extend_correct (ports : Ports) (fresh old : List Bool) (g : Gate)
    (h : correctPorts ports fresh old) :
    correctPorts (extendPorts ports old.length fresh.length)
      (fresh ++ [gateValue g old, !(gateValue g old)]) (gateStep old g) := by
  have untouched (i : ℕ) (hi : i ≠ old.length) : readWire (gateStep old g) i = readWire old i := by
    by_cases hlt : i < old.length
    · exact List.getD_append _ _ _ _ hlt
    · unfold gateStep readWire
      rw [List.getD_eq_default _ false (by simp; omega), List.getD_eq_default _ false (by omega)]
  have nextOld : readWire (gateStep old g) old.length = gateValue g old := by
    simp [readWire, gateStep, gateValue]
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    by_cases hi : i = old.length
    · cases b <;> simp [extendPorts, hi]
    · have hlt := h.1 i b
      simp [extendPorts, hi, hlt, Nat.lt_trans hlt (show fresh.length < fresh.length + 2 by omega)]
  · intro i
    by_cases hi : i = old.length
    · subst i
      rw [nextOld]
      simp [extendPorts, readWire]
    · rw [extendPorts, if_neg hi, untouched i hi]
      exact (List.getD_append _ _ _ _ (h.1 i true)).trans (h.2.1 i)
  · intro i
    by_cases hi : i = old.length
    · subst i
      rw [extendPorts, if_pos rfl, nextOld]
      simp [readWire, List.getD_append_right]
    · rw [extendPorts, if_neg hi, untouched i hi]
      exact (List.getD_append _ _ _ _ (h.1 i false)).trans (h.2.2 i)

def dualProgram (t f : ℕ) (p m : ℕ) (ports : Ports) : List Gate → List Gate × Ports
  | [] => ([], ports)
  | g :: gs =>
      let pair := rails t f ports g
      let tail := dualProgram t f (p + 2) (m + 1) (extendPorts ports m p) gs
      (pair.1 :: pair.2 :: tail.1, tail.2)

theorem dualProgram_length (t f p m : ℕ) (ports : Ports) (gs : List Gate) :
    (dualProgram t f p m ports gs).1.length = 2 * gs.length := by
  induction gs generalizing p m ports with
  | nil => rfl
  | cons g gs ih => simp [dualProgram, ih, Nat.mul_succ, Nat.add_assoc]

theorem dualProgram_permitted (t f p m : ℕ) (ports : Ports) (gs : List Gate)
    (hc : ∀ g ∈ gs, allowedGate g) : permitted (dualProgram t f p m ports gs).1 := by
  induction gs generalizing p m ports with
  | nil => simp [dualProgram, permitted, PEqualNP.MetaComplexity.Monotone2]
  | cons g gs ih =>
      change permitted ([(rails t f ports g).1, (rails t f ports g).2] ++ _)
      rw [permitted_append]
      exact ⟨rails_permitted t f ports g (hc g List.mem_cons_self),
        ih _ _ _ (fun g hg => hc g (List.mem_cons_of_mem _ hg))⟩

theorem dualProgram_ports (t f : ℕ) (ports : Ports) (gs : List Gate) (fresh old : List Bool)
    (h : correctPorts ports fresh old) (ht : t < fresh.length) (hf : f < fresh.length)
    (vt : readWire fresh t = true) (vf : readWire fresh f = false)
    (hc : ∀ g ∈ gs, allowedGate g) :
    let result := dualProgram t f fresh.length old.length ports gs
    correctPorts result.2 (runGates result.1 fresh) (runGates gs old) := by
  induction gs generalizing fresh old ports with
  | nil => exact h
  | cons g gs ih =>
      let pair := rails t f ports g
      let fresh' := fresh ++ [gateValue g old, !(gateValue g old)]
      let old' := gateStep old g
      let ports' := extendPorts ports old.length fresh.length
      have hnext : correctPorts ports' fresh' old' := extend_correct ports fresh old g h
      have ht' : t < fresh'.length := by simp [fresh']; omega
      have hf' : f < fresh'.length := by simp [fresh']; omega
      have vt' : readWire fresh' t = true := (List.getD_append _ _ _ _ ht).trans vt
      have vf' : readWire fresh' f = false := (List.getD_append _ _ _ _ hf).trans vf
      have restored := ih ports' fresh' old' hnext ht' hf' vt' vf'
        (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      have first := rails_value t f ports g (hc g List.mem_cons_self) h ht hf vt vf
      change correctPorts (dualProgram t f (fresh.length + 2) (old.length + 1) ports' gs).2
        (runGates ([pair.1, pair.2] ++ (dualProgram t f (fresh.length + 2)
          (old.length + 1) ports' gs).1) fresh) (runGates gs old')
      rw [runGates_append, first]
      simpa only [fresh', old', gateStep, List.length_append, List.length_cons, List.length_nil]
        using restored

end PEqualNP.Outside.L_meta_171535

namespace PEqualNP.Outside.L_meta_171535

open PEqualNP.CircuitLowerBounds

def preludeBank (n : ℕ) : List Gate × List (ℕ → ℕ) :=
  bankProgram (n + 1) n (n + 1) (n + 2) (inputCases n)

def preludeGates (n : ℕ) : List Gate := constGates ++ (preludeBank n).1

def preludeWire (n group rank : ℕ) : ℕ :=
  ((preludeBank n).2.getD group (fun _ => n + 1)) rank

theorem prelude_permitted (n : ℕ) : permitted (preludeGates n) :=
  (permitted_append _ _).mpr ⟨constGates_permitted, bankProgram_permitted _ _ _ _ _⟩

theorem prelude_size (n : ℕ) : (preludeGates n).length ≤ 2 + 2 * (n + 1) ^ 3 := by
  have h := bankProgram_size (n + 1) n (n + 1) (n + 2) n (inputCases n)
    (fun s hs => (inputCases_valid hs).1)
  rw [inputCases_length] at h
  simp only [preludeGates, constGates, List.length_append, List.length_cons,
    List.length_nil, preludeBank]
  refine (Nat.add_le_add_left h 2).trans ?_
  have hm := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left (2 * (n + 1)) (Nat.le_succ n))
  simpa only [pow_succ, pow_zero, one_mul, Nat.mul_assoc] using Nat.add_le_add_left hm 2

theorem prelude_const_pos {n : ℕ} (x : List Bool) (hx : x.length = n) :
    readWire (runGates (preludeGates n) x) n = true := by
  rw [preludeGates, runGates_append]
  have h : n < (runGates constGates x).length := by simp [run_constGates, hx]
  rw [readWire_run_old _ h, run_constGates]
  simp [readWire, hx]

theorem prelude_const_neg {n : ℕ} (x : List Bool) (hx : x.length = n) :
    readWire (runGates (preludeGates n) x) (n + 1) = false := by
  rw [preludeGates, runGates_append]
  have h : n + 1 < (runGates constGates x).length := by simp [run_constGates, hx]
  rw [readWire_run_old _ h, run_constGates, readWire,
    List.getD_append_right _ _ _ _ (by omega)]
  simp [hx]

theorem prelude_read {n group rank : ℕ} (x : List Bool) (hx : x.length = n)
    (hg : group < n + 1) (hr : rank < n + 1) :
    preludeWire n group rank < (runGates (preludeGates n) x).length ∧
      readWire (runGates (preludeGates n) x) (preludeWire n group rank) =
        decide (rank + 1 ≤ (((inputCases n).getD group []).map (readWire x)).count true) := by
  let w := x ++ [true, false]
  have hp : w.length = n + 2 := by simp [w, hx]
  have htrue : readWire w n = true := by simp [w, hx, readWire]
  have hfalse : readWire w (n + 1) = false := by
    change (x ++ [true, false]).getD (n + 1) false = false
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hx]
  have allSrc : ∀ a ∈ inputCases n, ∀ b ∈ a, b < n + 2 := by
    intro a ha b hb
    exact ((inputCases_valid ha).2 b hb).trans (by omega)
  obtain ⟨hb, he⟩ := bankProgram_read w (inputCases n) hp (by omega) (by omega)
    htrue hfalse allSrc group rank (by simpa [inputCases_length] using hg) hr
  have hm : (inputCases n).getD group [] ∈ inputCases n := by
    rw [List.getD_eq_getElem _ _ (by simpa [inputCases_length] using hg)]
    exact List.getElem_mem _
  have hmap : ((inputCases n).getD group []).map (readWire w) =
      ((inputCases n).getD group []).map (readWire x) :=
    List.map_congr_left fun b bmem => List.getD_append _ _ _ _ (by
      rw [hx]
      exact (inputCases_valid hm).2 b bmem)
  rw [hmap] at he
  rw [preludeGates, runGates_append, run_constGates]
  refine ⟨?_, he⟩
  rw [runGates_length, List.length_append]
  simpa [hx, preludeWire, preludeBank, Nat.add_assoc] using hb

theorem prelude_full {n rank : ℕ} (x : List Bool) (hx : x.length = n) (hr : rank < n + 1) :
    preludeWire n 0 rank < (runGates (preludeGates n) x).length ∧
      readWire (runGates (preludeGates n) x) (preludeWire n 0 rank) =
        decide (rank + 1 ≤ x.count true) := by
  simpa only [inputCases_first, range_maps_input x hx] using
    prelude_read x hx (show 0 < n + 1 by omega) hr

theorem prelude_missing {n q i : ℕ} (x : List Bool) (hx : x.length = n)
    (hq : 1 ≤ q) (hqn : q ≤ n) (hi : i < n) (weight : x.count true = q) :
    readWire (runGates (preludeGates n) x) (preludeWire n (i + 1) (q - 1)) = !(readWire x i) := by
  have h := prelude_read x hx (show i + 1 < n + 1 by omega) (show q - 1 < n + 1 by omega)
  rw [h.2, inputCases_rest hi]
  have eq := omit_count x hx hi
  rw [weight] at eq
  cases hv : readWire x i <;> apply Bool.eq_iff_iff.mpr <;> simp [hv] at eq ⊢ <;> omega

def prefixPorts (n N q : ℕ) : Ports := fun i b =>
  if i < n then if b then i else preludeWire n (i + 1) (q - 1)
  else if i < N then if b then n else n + 1
  else if b then n + 1 else n

def paddedList (n N : ℕ) (x : List Bool) : List Bool :=
  x ++ List.replicate (N - n) true

theorem paddedList_length {n N : ℕ} (x : List Bool) (hN : n ≤ N) (hx : x.length = n) :
    (paddedList n N x).length = N := by
  simp only [paddedList, List.length_append, List.length_replicate, hx]
  omega

theorem paddedList_read {n N i : ℕ} (x : List Bool) (hN : n ≤ N) (hx : x.length = n) :
    readWire (paddedList n N x) i = if i < n then readWire x i else decide (i < N) := by
  by_cases hn : i < n
  · rw [if_pos hn]
    exact List.getD_append _ _ _ _ (by simpa [hx] using hn)
  · rw [if_neg hn]
    by_cases h : i < N
    · rw [paddedList, readWire, List.getD_append_right _ _ _ _ (by omega),
        List.getD_replicate true (by omega), decide_eq_true h]
    · rw [readWire, List.getD_eq_default _ false (by rw [paddedList_length x hN hx]; omega),
        decide_eq_false h]

theorem prefixPorts_correct {n N q : ℕ} (x : List Bool) (hn : n ≤ N) (hx : x.length = n)
    (hq : 1 ≤ q) (hqn : q ≤ n) (weight : x.count true = q) :
    correctPorts (prefixPorts n N q) (runGates (preludeGates n) x) (paddedList n N x) := by
  have len : n + 1 < (runGates (preludeGates n) x).length := by
    rw [runGates_length, preludeGates, List.length_append]
    simp [hx, constGates] <;> omega
  have reads {i : ℕ} (hi : i < n) : readWire (runGates (preludeGates n) x) i = readWire x i :=
    readWire_run_old _ (by omega)
  have missing {i : ℕ} (hi : i < n) := prelude_missing x hx hq hqn hi weight
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    have hq' : q - 1 < n + 1 := by omega
    by_cases hi : i < n
    · cases b
      · simpa [prefixPorts, hi] using (prelude_read x hx (show i + 1 < n + 1 by omega) hq').1
      · simp [prefixPorts, hi]
        omega
    · by_cases hiN : i < N <;> cases b <;> simp [prefixPorts, hi, hiN] <;> omega
  · intro i
    rw [paddedList_read x hn hx]
    by_cases hi : i < n
    · simp [prefixPorts, hi, reads hi]
    · by_cases hiN : i < N <;> simp [prefixPorts, hi, hiN, prelude_const_pos x hx, prelude_const_neg x hx]
  · intro i
    rw [paddedList_read x hn hx]
    by_cases hi : i < n
    · simp [prefixPorts, hi, missing hi]
    · by_cases hiN : i < N <;> simp [prefixPorts, hi, hiN, prelude_const_pos x hx, prelude_const_neg x hx]

end PEqualNP.Outside.L_meta_171535

namespace PEqualNP.Outside.L_meta_171535

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def sliceCircuit (n N q : ℕ) (C : Circuit) : Circuit :=
  let pre := preludeGates n
  let sim := dualProgram n (n + 1) (n + pre.length) N (prefixPorts n N q) C.gates
  let front := pre ++ sim.1
  let p := n + front.length
  let lo := preludeWire n 0 (q - 1)
  let hi := preludeWire n 0 q
  ⟨front ++ [andAt (sim.2 C.output true) lo, orAt hi p], p + 1⟩

theorem sliceCircuit_monotone (n N q : ℕ) (C : Circuit) (hc : FanInTwo C) :
    Monotone2 (sliceCircuit n N q C) := by
  change permitted ((sliceCircuit n N q C).gates)
  simp only [sliceCircuit, permitted_append]
  exact ⟨⟨prelude_permitted n, dualProgram_permitted _ _ _ _ _ _ hc⟩,
    by simp [permitted, Monotone2, andAt, orAt]⟩

theorem sliceCircuit_size (n N q : ℕ) (C : Circuit) :
    (sliceCircuit n N q C).size ≤ 2 * C.size + 2 * (n + 1) ^ 3 + 4 := by
  have hl := prelude_size n
  simp only [Circuit.size, sliceCircuit, List.length_append, List.length_cons,
    List.length_nil, dualProgram_length]
  omega

theorem sliceCircuit_correct {n N q : ℕ} (C : Circuit) (hc : FanInTwo C)
    (hN : n ≤ N) (hq : 1 ≤ q) (hqn : q ≤ n) (x : List Bool) (hx : x.length = n) :
    (sliceCircuit n N q C).eval x =
      if x.count true < q then false else
        if q < x.count true then true else C.eval (paddedList n N x) := by
  let pre := preludeGates n
  let sim := dualProgram n (n + 1) (n + pre.length) N (prefixPorts n N q) C.gates
  let base := runGates pre x
  let fresh := runGates sim.1 base
  let u := preludeWire n 0 q
  let l := preludeWire n 0 (q - 1)
  let p := sim.2 C.output true
  have lenBase : base.length = n + pre.length := by simp [base, runGates_length, hx]
  have lenFresh : fresh.length = n + (pre ++ sim.1).length := by
    simp [fresh, runGates_length, lenBase, Nat.add_assoc]
  have hhi := prelude_full x hx (show q < n + 1 by omega)
  have hlo := prelude_full x hx (show q - 1 < n + 1 by omega)
  have hq' : q - 1 + 1 = q := by omega
  have high : readWire fresh u = decide (q + 1 ≤ x.count true) :=
    (readWire_run_old sim.1 hhi.1).trans hhi.2
  have low : readWire fresh l = decide (q ≤ x.count true) := by
    simpa only [hq'] using (readWire_run_old sim.1 hlo.1).trans hlo.2
  have hu : u < fresh.length := by
    have hh : u < base.length := hhi.1
    change u < (runGates sim.1 base).length
    rw [runGates_length]
    omega
  rw [readWire_circuit]
  change readWire (runGates ((pre ++ sim.1) ++ [andAt p l, orAt u (n + (pre ++ sim.1).length)]) x)
      (n + (pre ++ sim.1).length + 1) = _
  rw [runGates_append, runGates_append]
  change readWire (runGates [andAt p l, orAt u (n + (pre ++ sim.1).length)] fresh) _ = _
  rw [← lenFresh, run_pair, readWire, List.getD_append_right _ _ _ _ (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getD_cons_succ, List.getD_cons_zero]
  rw [show readWire (fresh ++ [readWire fresh p && readWire fresh l]) u = readWire fresh u from
      List.getD_append _ _ _ _ hu, high, low]
  by_cases below : x.count true < q
  · simp [below, show ¬ q + 1 ≤ x.count true by omega, show ¬ q ≤ x.count true by omega]
  · by_cases above : q < x.count true
    · simp [below, above, show q + 1 ≤ x.count true by omega]
    · have eq : x.count true = q := by omega
      have hf : n + 1 < base.length := by
        change n + 1 < (runGates (preludeGates n) x).length
        rw [runGates_length, preludeGates, List.length_append]
        simp [hx, constGates] <;> omega
      have ht : n < base.length := by omega
      have hp := dualProgram_ports n (n + 1) (prefixPorts n N q) C.gates base (paddedList n N x)
        (prefixPorts_correct x hN hx hq hqn eq) ht hf
        (prelude_const_pos x hx) (prelude_const_neg x hx) hc
      simp only [lenBase, paddedList_length x hN hx] at hp
      have val : readWire fresh p = C.eval (paddedList n N x) := hp.2.1 C.output
      simp [below, above, eq, val]

end PEqualNP.Outside.L_meta_171535

namespace PEqualNP.Outside.L_meta_171535

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def SliceValue (v : ℕ) (x : Fin (edgeCount v) → Bool) : Prop :=
  let weight := (Finset.univ.filter fun i => x i = true).card
  let mid := edgeCount v / 2
  if weight < mid then False else if mid < weight then True else HasClique v (v / 16) x

theorem edgeCount_square (v : ℕ) : edgeCount v ≤ v ^ 2 := by
  unfold edgeCount
  exact (Nat.div_le_self _ _).trans (by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem sliceCircuit_polynomial {v k c n N q : ℕ} (C : Circuit)
    (hv : 4 ≤ v) (hk : k ≤ v) (hn : n = edgeCount v) (hs : C.size ≤ k ^ c) :
    (sliceCircuit n N q C).size ≤ v ^ (max c 6 + 3) := by
  let d := max c 6
  have pos : 0 < v := by omega
  have hC : C.size ≤ v ^ d := hs.trans
    ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right pos (Nat.le_max_left _ _)))
  have hv6 : v ^ 6 ≤ v ^ d := Nat.pow_le_pow_right pos (Nat.le_max_right _ _)
  have hv1 : 1 ≤ v ^ d := Nat.one_le_pow _ _ pos
  have hn2 : n ≤ v ^ 2 := hn.symm ▸ edgeCount_square v
  have hv2 : 1 ≤ v ^ 2 := Nat.one_le_pow _ _ pos
  have hn3 : (n + 1) ^ 3 ≤ 8 * v ^ 6 := calc
    _ ≤ (2 * v ^ 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring
  have factor : 22 ≤ v ^ 3 := calc
    22 ≤ 4 ^ 3 := by decide
    _ ≤ v ^ 3 := Nat.pow_le_pow_left hv _
  calc
    _ ≤ 2 * C.size + 2 * (n + 1) ^ 3 + 4 := sliceCircuit_size _ _ _ _
    _ ≤ 22 * v ^ d := by omega
    _ ≤ v ^ d * v ^ 3 := by
      rw [Nat.mul_comm (v ^ d)]
      exact Nat.mul_le_mul_right _ factor
    _ = _ := (pow_add v d 3).symm

theorem reduce
    (hardSlice : ∀ c v0 : ℕ, ∃ v : ℕ, v0 ≤ v ∧ ∀ C : Circuit, Monotone2 C →
      (∀ x : Fin (edgeCount v) → Bool, C.eval (List.ofFn x) = true ↔ SliceValue v x) →
      v ^ c < C.size) :
    ∀ c n0 : ℕ, ∃ k : ℕ, n0 ≤ k ∧ ∀ C : Circuit, FanInTwo C →
      (∀ x : Fin (edgeCount (2 * k)) → Bool, C.eval (List.ofFn x) = true ↔
        HasClique (2 * k) k x) → k ^ c < C.size := by
  intro c n0
  obtain ⟨v, hv, bound⟩ := hardSlice (max c 6 + 3) (max 4 (2 * n0))
  have hv4 : 4 ≤ v := (Nat.le_max_left _ _).trans hv
  have hv0 : 2 * n0 ≤ v := (Nat.le_max_right _ _).trans hv
  let m := v / 16
  let k := v - m
  let u := v - 2 * m
  have hkn : n0 ≤ k := by dsimp [k, m]; omega
  have hkv : k ≤ v := Nat.sub_le _ _
  have hvertices : v + u = 2 * k := by dsimp [u, k, m]; omega
  have hclique : m + u = k := by dsimp [u, k, m]; omega
  refine ⟨k, hkn, ?_⟩
  intro C hc computes
  by_contra hnSize
  have small : C.size ≤ k ^ c := Nat.le_of_not_gt hnSize
  let n := edgeCount v
  let N := edgeCount (2 * k)
  let q := n / 2
  have hN : n ≤ N := by
    change edgeCount v ≤ edgeCount (2 * k)
    rw [← hvertices]
    exact edgeCount_mono (Nat.le_add_right _ _)
  have nlarge : 6 ≤ n := edgeCount_mono hv4
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hqn : q ≤ n := Nat.div_le_self _ _
  have transCompute :
      ∀ y : Fin (edgeCount (v + u)) → Bool,
        C.eval (List.ofFn y) = true ↔ HasClique (v + u) (m + u) y := by
    rw [hclique, hvertices]
    exact computes
  let M := sliceCircuit n N q C
  have correct (x : Fin (edgeCount v) → Bool) :
      M.eval (List.ofFn x) = true ↔ SliceValue v x := by
    have len : (List.ofFn x).length = n := List.length_ofFn
    rw [sliceCircuit_correct C hc hN hq hqn _ len]
    change (if (List.ofFn x).count true < q then false else
      if q < (List.ofFn x).count true then true else
        C.eval (paddedList n N (List.ofFn x))) = true ↔
      (if (Finset.univ.filter fun i => x i = true).card < q then False else
        if q < (Finset.univ.filter fun i => x i = true).card then True else HasClique v m x)
    rw [← ofFn_count x]
    by_cases below : (List.ofFn x).count true < q
    · simp only [if_pos below, Bool.false_eq_true]
    · by_cases above : q < (List.ofFn x).count true
      · simp only [if_neg below, if_pos above] <;> simp
      · simp only [if_neg below, if_neg above]
        have padded := (transCompute (paddedGraph u x)).trans (padded_clique (m := m) x)
        rw [ofFn_paddedGraph, show edgeCount (v + u) = N by rw [hvertices]] at padded
        exact padded
  have lower := bound M (sliceCircuit_monotone n N q C hc) correct
  exact (Nat.not_lt_of_ge (sliceCircuit_polynomial C hv4 hkv rfl small)) lower

end PEqualNP.Outside.L_meta_171535

theorem PEqualNP.Outside.L_meta_171535 : (∀ c v0 : ℕ, ∃ v : ℕ, v0 ≤ v ∧ ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin (v * (v - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (if (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card < (v * (v - 1) / 2 / 2) then False else if (v * (v - 1) / 2 / 2) < (Finset.univ.filter (fun e : Fin (v * (v - 1) / 2) => x e = true)).card then True else (∃ S : Finset (Fin v), S.card = (v / 16) ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)))) → v ^ c < C.size) → (∀ c n0 : ℕ, ∃ k : ℕ, n0 ≤ k ∧ ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin (2 * k * (2 * k - 1) / 2) → Bool, (C.eval (List.ofFn x) = true ↔ (∃ S : Finset (Fin (2 * k)), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true))) → k ^ c < C.size) :=
  PEqualNP.Outside.L_meta_171535.reduce
