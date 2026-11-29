import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_48780_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Generic monotonicity library for Monotone2 circuits, adapted verbatim
-- (namespace renamed only) from the Apache-2.0 merged proof
--   lean/PEqualNP/Outside/L_meta_18912.lean, section Helpers,
--   upstream revision refs/remotes/upstream/main of the pinned public mirror.
-- Source module: PEqualNP.Outside.L_meta_18912; license: Apache-2.0.

def run (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma append_mono (x y : List Bool) (a b : Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true)
    (hab : a = true → b = true) :
    ∀ i, (x ++ [a]).getD i false = true → (y ++ [b]).getD i false = true := by
  intro i
  by_cases hi : i < x.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]
    exact h i
  · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega), hl]
    cases he : i - y.length <;> simp_all

lemma gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : ℕ → Bool) (h : ∀ i, x i = true → y i = true) :
    g.op.eval (g.inputs.map x) = true → g.op.eval (g.inputs.map y) = true := by
  rcases hg with hg | hg
  · simp only [hg, GateOp.eval, List.all_map, Function.comp_def, id_eq, List.all_eq_true]
    intro hx i hi
    exact h i (hx i hi)
  · simp only [hg, GateOp.eval, List.any_map, Function.comp_def, id_eq, List.any_eq_true]
    rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, h i hx⟩

lemma run_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (run gs x).getD i false = true → (run gs y).getD i false = true := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    change ∀ i, (run gs (x ++ [_])).getD i false = true →
      (run gs (y ++ [_])).getD i false = true
    apply ih (fun q hq => hm q (List.mem_cons_of_mem g hq)) _ _ (by simp [hl])
    exact append_mono x y _ _ hl h (gate_mono g (hm g (by simp)) _ _ h)

lemma eval_mono {n : ℕ} (C : Circuit) (hm : Monotone2 C) (x y : Fin n → Bool)
    (h : ∀ i, x i = true → y i = true) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  apply run_mono C.gates (fun g hg => (hm g hg).1) _ _ (by simp) _ C.output
  intro i
  by_cases hi : i < n
  · simpa [List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩
  · simp [List.getD_eq_getElem?_getD, hi]

lemma impossible {n : ℕ} (f : (Fin n → Bool) → Bool) (x y : Fin n → Bool)
    (hxy : ∀ i, x i = true → y i = true) (hx : f x = true) (hy : f y = false) :
    ¬ ∃ C : Circuit, Monotone2 C ∧ ∀ z : Fin n → Bool, C.eval (List.ofFn z) = f z := by
  rintro ⟨C, hm, hf⟩
  have h := eval_mono C hm x y hxy
  rw [hf, hf, hx, hy] at h
  exact Bool.false_ne_true (h rfl)

lemma wires_mono {n : ℕ} (C : Circuit) (hm : Monotone2 C) (x y : Fin n → Bool)
    (h : ∀ i, x i = true → y i = true) :
    ∀ i, (C.wires (List.ofFn x)).getD i false = true →
      (C.wires (List.ofFn y)).getD i false = true := by
  apply run_mono C.gates (fun g hg => (hm g hg).1) _ _ (by simp)
  intro i
  by_cases hi : i < n
  · simpa [List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩
  · simp [List.getD_eq_getElem?_getD, hi]


lemma wire_monotone (C : Circuit) (n w : ℕ) (hC : PEqualNP.TopForm.IsAO2 n C) :
    Monotone (fun x : Fin n → Bool => PEqualNP.BlindGate.wireValue C n x w) := by
  have hm : Monotone2 C := fun g hg => ⟨hC.1 g hg, (hC.2.2 g hg).le⟩
  intro x y hxy
  have hi : ∀ i,x i = true → y i = true := by
    intro i he
    exact Bool.le_iff_imp.mp (hxy i) he
  have he := wires_mono C hm x y hi w
  change (C.wires (List.ofFn x)).getD w false ≤ (C.wires (List.ofFn y)).getD w false
  exact Bool.le_iff_imp.mpr he

lemma eval_list_monotone (C : Circuit) (hm : Monotone2 C) (x y : List Bool)
    (h : List.Forall₂ (· ≤ ·) x y) : C.eval x ≤ C.eval y := by
  have hi : ∀ i,x.getD i false ≤ y.getD i false := by
    induction h with
    | nil => intro i; simp
    | @cons a b xs ys hab h ih =>
      intro i
      cases i with
      | zero => simpa using hab
      | succ i => simpa using ih i
  have he := run_mono C.gates (fun g hg => (hm g hg).1) x y h.length_eq
    (fun i hh => Bool.le_iff_imp.mp (hi i) hh) C.output
  change (run C.gates x).getD C.output false ≤ (run C.gates y).getD C.output false
  exact Bool.le_iff_imp.mpr he


lemma wires_list_monotone (C : Circuit) (hm : Monotone2 C) (x y : List Bool)
    (h : List.Forall₂ (· ≤ ·) x y) :
    ∀ i : ℕ, (C.wires x).getD i false ≤ (C.wires y).getD i false := by
  have hi : ∀ i,x.getD i false ≤ y.getD i false := by
    induction h with
    | nil => intro i; simp
    | @cons a b xs ys hab h ih =>
      intro i
      cases i with
      | zero => simpa using hab
      | succ i => simpa using ih i
  intro i
  exact Bool.le_iff_imp.mpr (run_mono C.gates (fun g hg => (hm g hg).1) x y h.length_eq
    (fun k hh => Bool.le_iff_imp.mp (hi k) hh) i)

lemma zip_implies (a b : List Bool) (hl : a.length=b.length)
    (h : (a.zipWith (fun x y => !x || y) b).all id = true) :
    List.Forall₂ (· ≤ ·) a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp_all
    | cons b bs =>
      simp only [List.zipWith_cons_cons,List.all_cons,id_eq,Bool.and_eq_true] at h
      apply List.Forall₂.cons
      · cases a <;> cases b <;> simp_all
      · exact ih bs (by simpa using hl) h.2

lemma downward (C : Circuit) (hm : Monotone2 C) (a b : List Bool)
    (ha : a.length=21) (hb : b.length=21)
    (h : (a.zipWith (fun x y => !x || y) b).all id = true)
    (he : C.eval b=false) : C.eval a=false := by
  have m := eval_list_monotone C hm a b (zip_implies a b (ha.trans hb.symm) h)
  rw [he] at m
  exact le_antisymm m (Bool.false_le _)
end PEqualNP.Outside.L_meta_48780_aux

namespace PEqualNP.Outside.L_meta_48780_aux

def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276677288 * 2 ^ 32 + 3939016704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  PEqualNP.CircuitLowerBounds.Circuit.mk [
    Gate.mk .not [1, 1],
    Gate.mk .not [4, 4],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 6],
    Gate.mk .and [9, 2],
    Gate.mk .and [10, 3],
    Gate.mk .and [11, 7],
    Gate.mk .and [12, 8],
    Gate.mk .not [4, 4],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [16, 2],
    Gate.mk .and [17, 3],
    Gate.mk .and [18, 14],
    Gate.mk .and [19, 15],
    Gate.mk .not [2, 2],
    Gate.mk .not [3, 3],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [24, 21],
    Gate.mk .and [25, 22],
    Gate.mk .and [26, 4],
    Gate.mk .and [27, 23],
    Gate.mk .not [0, 0],
    Gate.mk .not [3, 3],
    Gate.mk .not [5, 5],
    Gate.mk .and [29, 1],
    Gate.mk .and [32, 2],
    Gate.mk .and [33, 30],
    Gate.mk .and [34, 4],
    Gate.mk .and [35, 31],
    Gate.mk .not [3, 3],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [39, 2],
    Gate.mk .and [40, 37],
    Gate.mk .and [41, 4],
    Gate.mk .and [42, 38],
    Gate.mk .not [1, 1],
    Gate.mk .not [2, 2],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 44],
    Gate.mk .and [47, 45],
    Gate.mk .and [48, 3],
    Gate.mk .and [49, 4],
    Gate.mk .and [50, 46],
    Gate.mk .not [2, 2],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [54, 52],
    Gate.mk .and [55, 3],
    Gate.mk .and [56, 4],
    Gate.mk .and [57, 53],
    Gate.mk .not [1, 1],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 59],
    Gate.mk .and [61, 2],
    Gate.mk .and [62, 3],
    Gate.mk .and [63, 4],
    Gate.mk .and [64, 60],
    Gate.mk .not [0, 0],
    Gate.mk .not [5, 5],
    Gate.mk .and [66, 1],
    Gate.mk .and [68, 2],
    Gate.mk .and [69, 3],
    Gate.mk .and [70, 4],
    Gate.mk .and [71, 67],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [74, 2],
    Gate.mk .and [75, 3],
    Gate.mk .and [76, 4],
    Gate.mk .and [77, 73],
    Gate.mk .not [2, 2],
    Gate.mk .not [3, 3],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 1],
    Gate.mk .and [82, 79],
    Gate.mk .and [83, 80],
    Gate.mk .and [84, 81],
    Gate.mk .and [85, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [3, 3],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 87],
    Gate.mk .and [90, 2],
    Gate.mk .and [91, 88],
    Gate.mk .and [92, 89],
    Gate.mk .and [93, 5],
    Gate.mk .not [3, 3],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 1],
    Gate.mk .and [97, 2],
    Gate.mk .and [98, 95],
    Gate.mk .and [99, 96],
    Gate.mk .and [100, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [2, 2],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 102],
    Gate.mk .and [105, 103],
    Gate.mk .and [106, 3],
    Gate.mk .and [107, 104],
    Gate.mk .and [108, 5],
    Gate.mk .not [2, 2],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 1],
    Gate.mk .and [112, 110],
    Gate.mk .and [113, 3],
    Gate.mk .and [114, 111],
    Gate.mk .and [115, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 117],
    Gate.mk .and [119, 2],
    Gate.mk .and [120, 3],
    Gate.mk .and [121, 118],
    Gate.mk .and [122, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [4, 4],
    Gate.mk .and [124, 1],
    Gate.mk .and [126, 2],
    Gate.mk .and [127, 3],
    Gate.mk .and [128, 125],
    Gate.mk .and [129, 5],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 1],
    Gate.mk .and [132, 2],
    Gate.mk .and [133, 3],
    Gate.mk .and [134, 131],
    Gate.mk .and [135, 5],
    Gate.mk .not [2, 2],
    Gate.mk .not [3, 3],
    Gate.mk .and [0, 1],
    Gate.mk .and [139, 137],
    Gate.mk .and [140, 138],
    Gate.mk .and [141, 4],
    Gate.mk .and [142, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [3, 3],
    Gate.mk .and [0, 144],
    Gate.mk .and [146, 2],
    Gate.mk .and [147, 145],
    Gate.mk .and [148, 4],
    Gate.mk .and [149, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [3, 3],
    Gate.mk .and [151, 1],
    Gate.mk .and [153, 2],
    Gate.mk .and [154, 152],
    Gate.mk .and [155, 4],
    Gate.mk .and [156, 5],
    Gate.mk .not [3, 3],
    Gate.mk .and [0, 1],
    Gate.mk .and [159, 2],
    Gate.mk .and [160, 158],
    Gate.mk .and [161, 4],
    Gate.mk .and [162, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [2, 2],
    Gate.mk .and [0, 164],
    Gate.mk .and [166, 165],
    Gate.mk .and [167, 3],
    Gate.mk .and [168, 4],
    Gate.mk .and [169, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [2, 2],
    Gate.mk .and [171, 1],
    Gate.mk .and [173, 172],
    Gate.mk .and [174, 3],
    Gate.mk .and [175, 4],
    Gate.mk .and [176, 5],
    Gate.mk .not [2, 2],
    Gate.mk .and [0, 1],
    Gate.mk .and [179, 178],
    Gate.mk .and [180, 3],
    Gate.mk .and [181, 4],
    Gate.mk .and [182, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [1, 1],
    Gate.mk .and [184, 185],
    Gate.mk .and [186, 2],
    Gate.mk .and [187, 3],
    Gate.mk .and [188, 4],
    Gate.mk .and [189, 5],
    Gate.mk .not [1, 1],
    Gate.mk .and [0, 191],
    Gate.mk .and [192, 2],
    Gate.mk .and [193, 3],
    Gate.mk .and [194, 4],
    Gate.mk .and [195, 5],
    Gate.mk .not [0, 0],
    Gate.mk .and [197, 1],
    Gate.mk .and [198, 2],
    Gate.mk .and [199, 3],
    Gate.mk .and [200, 4],
    Gate.mk .and [201, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [203, 2],
    Gate.mk .and [204, 3],
    Gate.mk .and [205, 4],
    Gate.mk .and [206, 5],
    Gate.mk .or [13, 20],
    Gate.mk .or [208, 28],
    Gate.mk .or [209, 36],
    Gate.mk .or [210, 43],
    Gate.mk .or [211, 51],
    Gate.mk .or [212, 58],
    Gate.mk .or [213, 65],
    Gate.mk .or [214, 72],
    Gate.mk .or [215, 78],
    Gate.mk .or [216, 86],
    Gate.mk .or [217, 94],
    Gate.mk .or [218, 101],
    Gate.mk .or [219, 109],
    Gate.mk .or [220, 116],
    Gate.mk .or [221, 123],
    Gate.mk .or [222, 130],
    Gate.mk .or [223, 136],
    Gate.mk .or [224, 143],
    Gate.mk .or [225, 150],
    Gate.mk .or [226, 157],
    Gate.mk .or [227, 163],
    Gate.mk .or [228, 170],
    Gate.mk .or [229, 177],
    Gate.mk .or [230, 183],
    Gate.mk .or [231, 190],
    Gate.mk .or [232, 196],
    Gate.mk .or [233, 202],
    Gate.mk .or [234, 207]
  ] 235

lemma fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma evalw : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

end PEqualNP.Outside.L_meta_48780_aux

theorem PEqualNP.Outside.L_meta_48780 : ¬ (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677288 * 2 ^ 32 + 3939016704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677288 * 2 ^ 32 + 3939016704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro h
  let xv : Fin 6 → Bool := ![true, false, true, true, false, false]
  let yv : Fin 6 → Bool := ![false, false, false, false, false, false]
  have hhas : PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => Nat.testBit (4276677288 * 2 ^ 32 + 3939016704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) PEqualNP.Outside.L_meta_48780_aux.witness.size := by
    refine ⟨PEqualNP.Outside.L_meta_48780_aux.witness, ?_, le_rfl, ?_⟩
    · exact PEqualNP.Outside.L_meta_48780_aux.fan
    · intro x
      exact PEqualNP.Outside.L_meta_48780_aux.evalw x
  obtain ⟨C, hm, _hs, hc⟩ := h PEqualNP.Outside.L_meta_48780_aux.witness.size hhas
  have hmono := PEqualNP.Outside.L_meta_48780_aux.eval_mono C hm xv yv (by decide)
  have hx : (fun x : Fin 6 → Bool => Nat.testBit (4276677288 * 2 ^ 32 + 3939016704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) xv = true := by decide
  have hy : (fun x : Fin 6 → Bool => Nat.testBit (4276677288 * 2 ^ 32 + 3939016704) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) yv = false := by decide
  rw [hc xv, hc yv, hx, hy] at hmono
  exact Bool.false_ne_true hmono
