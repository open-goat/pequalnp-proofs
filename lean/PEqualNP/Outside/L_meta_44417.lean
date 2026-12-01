import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_44417_aux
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
end PEqualNP.Outside.L_meta_44417_aux

namespace PEqualNP.Outside.L_meta_44417_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool := Nat.testBit (4276808928 * 2 ^ 32 + 4176013312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  PEqualNP.CircuitLowerBounds.Circuit.mk [
    Gate.mk .not [2, 2],
    Gate.mk .not [4, 4],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [9, 6],
    Gate.mk .and [10, 3],
    Gate.mk .and [11, 7],
    Gate.mk .and [12, 8],
    Gate.mk .not [1, 1],
    Gate.mk .not [4, 4],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 14],
    Gate.mk .and [17, 2],
    Gate.mk .and [18, 3],
    Gate.mk .and [19, 15],
    Gate.mk .and [20, 16],
    Gate.mk .not [0, 0],
    Gate.mk .not [4, 4],
    Gate.mk .not [5, 5],
    Gate.mk .and [22, 1],
    Gate.mk .and [25, 2],
    Gate.mk .and [26, 3],
    Gate.mk .and [27, 23],
    Gate.mk .and [28, 24],
    Gate.mk .not [4, 4],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [32, 2],
    Gate.mk .and [33, 3],
    Gate.mk .and [34, 30],
    Gate.mk .and [35, 31],
    Gate.mk .not [2, 2],
    Gate.mk .not [3, 3],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [40, 37],
    Gate.mk .and [41, 38],
    Gate.mk .and [42, 4],
    Gate.mk .and [43, 39],
    Gate.mk .not [1, 1],
    Gate.mk .not [3, 3],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 45],
    Gate.mk .and [48, 2],
    Gate.mk .and [49, 46],
    Gate.mk .and [50, 4],
    Gate.mk .and [51, 47],
    Gate.mk .not [0, 0],
    Gate.mk .not [3, 3],
    Gate.mk .not [5, 5],
    Gate.mk .and [53, 1],
    Gate.mk .and [56, 2],
    Gate.mk .and [57, 54],
    Gate.mk .and [58, 4],
    Gate.mk .and [59, 55],
    Gate.mk .not [3, 3],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [63, 2],
    Gate.mk .and [64, 61],
    Gate.mk .and [65, 4],
    Gate.mk .and [66, 62],
    Gate.mk .not [2, 2],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [70, 68],
    Gate.mk .and [71, 3],
    Gate.mk .and [72, 4],
    Gate.mk .and [73, 69],
    Gate.mk .not [0, 0],
    Gate.mk .not [1, 1],
    Gate.mk .not [5, 5],
    Gate.mk .and [75, 76],
    Gate.mk .and [78, 2],
    Gate.mk .and [79, 3],
    Gate.mk .and [80, 4],
    Gate.mk .and [81, 77],
    Gate.mk .not [1, 1],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 83],
    Gate.mk .and [85, 2],
    Gate.mk .and [86, 3],
    Gate.mk .and [87, 4],
    Gate.mk .and [88, 84],
    Gate.mk .not [0, 0],
    Gate.mk .not [5, 5],
    Gate.mk .and [90, 1],
    Gate.mk .and [92, 2],
    Gate.mk .and [93, 3],
    Gate.mk .and [94, 4],
    Gate.mk .and [95, 91],
    Gate.mk .not [5, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [98, 2],
    Gate.mk .and [99, 3],
    Gate.mk .and [100, 4],
    Gate.mk .and [101, 97],
    Gate.mk .not [1, 1],
    Gate.mk .not [3, 3],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 103],
    Gate.mk .and [106, 2],
    Gate.mk .and [107, 104],
    Gate.mk .and [108, 105],
    Gate.mk .and [109, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [3, 3],
    Gate.mk .not [4, 4],
    Gate.mk .and [111, 1],
    Gate.mk .and [114, 2],
    Gate.mk .and [115, 112],
    Gate.mk .and [116, 113],
    Gate.mk .and [117, 5],
    Gate.mk .not [3, 3],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 1],
    Gate.mk .and [121, 2],
    Gate.mk .and [122, 119],
    Gate.mk .and [123, 120],
    Gate.mk .and [124, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [2, 2],
    Gate.mk .not [4, 4],
    Gate.mk .and [126, 1],
    Gate.mk .and [129, 127],
    Gate.mk .and [130, 3],
    Gate.mk .and [131, 128],
    Gate.mk .and [132, 5],
    Gate.mk .not [2, 2],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 1],
    Gate.mk .and [136, 134],
    Gate.mk .and [137, 3],
    Gate.mk .and [138, 135],
    Gate.mk .and [139, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 141],
    Gate.mk .and [143, 2],
    Gate.mk .and [144, 3],
    Gate.mk .and [145, 142],
    Gate.mk .and [146, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [4, 4],
    Gate.mk .and [148, 1],
    Gate.mk .and [150, 2],
    Gate.mk .and [151, 3],
    Gate.mk .and [152, 149],
    Gate.mk .and [153, 5],
    Gate.mk .not [4, 4],
    Gate.mk .and [0, 1],
    Gate.mk .and [156, 2],
    Gate.mk .and [157, 3],
    Gate.mk .and [158, 155],
    Gate.mk .and [159, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [2, 2],
    Gate.mk .not [3, 3],
    Gate.mk .and [0, 161],
    Gate.mk .and [164, 162],
    Gate.mk .and [165, 163],
    Gate.mk .and [166, 4],
    Gate.mk .and [167, 5],
    Gate.mk .not [2, 2],
    Gate.mk .not [3, 3],
    Gate.mk .and [0, 1],
    Gate.mk .and [171, 169],
    Gate.mk .and [172, 170],
    Gate.mk .and [173, 4],
    Gate.mk .and [174, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [3, 3],
    Gate.mk .and [0, 176],
    Gate.mk .and [178, 2],
    Gate.mk .and [179, 177],
    Gate.mk .and [180, 4],
    Gate.mk .and [181, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [3, 3],
    Gate.mk .and [183, 1],
    Gate.mk .and [185, 2],
    Gate.mk .and [186, 184],
    Gate.mk .and [187, 4],
    Gate.mk .and [188, 5],
    Gate.mk .not [3, 3],
    Gate.mk .and [0, 1],
    Gate.mk .and [191, 2],
    Gate.mk .and [192, 190],
    Gate.mk .and [193, 4],
    Gate.mk .and [194, 5],
    Gate.mk .not [1, 1],
    Gate.mk .not [2, 2],
    Gate.mk .and [0, 196],
    Gate.mk .and [198, 197],
    Gate.mk .and [199, 3],
    Gate.mk .and [200, 4],
    Gate.mk .and [201, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [2, 2],
    Gate.mk .and [203, 1],
    Gate.mk .and [205, 204],
    Gate.mk .and [206, 3],
    Gate.mk .and [207, 4],
    Gate.mk .and [208, 5],
    Gate.mk .not [2, 2],
    Gate.mk .and [0, 1],
    Gate.mk .and [211, 210],
    Gate.mk .and [212, 3],
    Gate.mk .and [213, 4],
    Gate.mk .and [214, 5],
    Gate.mk .not [0, 0],
    Gate.mk .not [1, 1],
    Gate.mk .and [216, 217],
    Gate.mk .and [218, 2],
    Gate.mk .and [219, 3],
    Gate.mk .and [220, 4],
    Gate.mk .and [221, 5],
    Gate.mk .not [1, 1],
    Gate.mk .and [0, 223],
    Gate.mk .and [224, 2],
    Gate.mk .and [225, 3],
    Gate.mk .and [226, 4],
    Gate.mk .and [227, 5],
    Gate.mk .not [0, 0],
    Gate.mk .and [229, 1],
    Gate.mk .and [230, 2],
    Gate.mk .and [231, 3],
    Gate.mk .and [232, 4],
    Gate.mk .and [233, 5],
    Gate.mk .and [0, 1],
    Gate.mk .and [235, 2],
    Gate.mk .and [236, 3],
    Gate.mk .and [237, 4],
    Gate.mk .and [238, 5],
    Gate.mk .or [13, 21],
    Gate.mk .or [240, 29],
    Gate.mk .or [241, 36],
    Gate.mk .or [242, 44],
    Gate.mk .or [243, 52],
    Gate.mk .or [244, 60],
    Gate.mk .or [245, 67],
    Gate.mk .or [246, 74],
    Gate.mk .or [247, 82],
    Gate.mk .or [248, 89],
    Gate.mk .or [249, 96],
    Gate.mk .or [250, 102],
    Gate.mk .or [251, 110],
    Gate.mk .or [252, 118],
    Gate.mk .or [253, 125],
    Gate.mk .or [254, 133],
    Gate.mk .or [255, 140],
    Gate.mk .or [256, 147],
    Gate.mk .or [257, 154],
    Gate.mk .or [258, 160],
    Gate.mk .or [259, 168],
    Gate.mk .or [260, 175],
    Gate.mk .or [261, 182],
    Gate.mk .or [262, 189],
    Gate.mk .or [263, 195],
    Gate.mk .or [264, 202],
    Gate.mk .or [265, 209],
    Gate.mk .or [266, 215],
    Gate.mk .or [267, 222],
    Gate.mk .or [268, 228],
    Gate.mk .or [269, 234],
    Gate.mk .or [270, 239]
  ] 271

lemma fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma evalw : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

end PEqualNP.Outside.L_meta_44417_aux

theorem PEqualNP.Outside.L_meta_44417 : ¬ (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808928 * 2 ^ 32 + 4176013312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808928 * 2 ^ 32 + 4176013312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro h
  let xv : Fin 6 → Bool := ![true, true, false, true, false, false]
  let yv : Fin 6 → Bool := ![false, false, false, false, false, false]
  have hhas : PEqualNP.MetaComplexity.HasCircuitSize 6
      (fun x : Fin 6 → Bool => Nat.testBit (4276808928 * 2 ^ 32 + 4176013312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) PEqualNP.Outside.L_meta_44417_aux.witness.size := by
    refine ⟨PEqualNP.Outside.L_meta_44417_aux.witness, ?_, le_rfl, ?_⟩
    · exact PEqualNP.Outside.L_meta_44417_aux.fan
    · intro x
      exact PEqualNP.Outside.L_meta_44417_aux.evalw x
  obtain ⟨C, hm, _hs, hc⟩ := h PEqualNP.Outside.L_meta_44417_aux.witness.size hhas
  have hmono := PEqualNP.Outside.L_meta_44417_aux.eval_mono C hm yv xv (by decide)
  have hx : (fun x : Fin 6 → Bool => Nat.testBit (4276808928 * 2 ^ 32 + 4176013312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) xv = true := by decide
  have hy : (fun x : Fin 6 → Bool => Nat.testBit (4276808928 * 2 ^ 32 + 4176013312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) yv = false := by decide
  rw [hc xv, hc yv, hx, hy] at hmono
  exact Bool.false_ne_true hmono
