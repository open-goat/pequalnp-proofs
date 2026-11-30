import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93716

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

def hcsBitsNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, x => (if x 0 then 1 else 0) + 2 * hcsBitsNat (fun i : Fin k => x i.succ)

theorem hcsBitsNat_lt : ∀ {k : Nat} (x : Fin k → Bool), hcsBitsNat x < 2 ^ k
  | 0, _ => by simp [hcsBitsNat]
  | k + 1, x => by
    have ih := hcsBitsNat_lt (fun i : Fin k => x i.succ)
    simp only [hcsBitsNat, Nat.pow_succ]
    cases x 0
    · simp; omega
    · simp; omega

theorem hcsBitsNat_testBit : ∀ {k : Nat} (x : Fin k → Bool) (i : Fin k),
    (hcsBitsNat x).testBit i.val = x i
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [hcsBitsNat, Fin.val_zero]
      cases x 0
      · simp [Nat.testBit_zero]
      · have hmod : (1 + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hmod]
    · intro j
      have ih := hcsBitsNat_testBit (fun m : Fin k => x m.succ) j
      have hdiv : ((if x 0 then 1 else 0) + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) / 2 =
          hcsBitsNat (fun m : Fin k => x m.succ) := by
        cases x 0
        · simp
        · simp; omega
      simpa only [hcsBitsNat, Fin.val_succ, Nat.testBit_succ, hdiv] using ih

theorem hcsWitnessEval {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (C : PEqualNP.CircuitLowerBounds.Circuit) (f : (Fin n → Bool) → Bool)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hEval : (C.gates.foldl hcsStep raw).getD C.output 0 = goal) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro x
  let r := hcsBitsNat x
  have hr : r < 2 ^ n := hcsBitsNat_lt x
  have hx : x = fun j : Fin n => r.testBit j.val := by
    funext j
    exact (hcsBitsNat_testBit x j).symm
  rw [hx]
  have hbank : raw.map (fun v => v.getLsbD r) = List.ofFn fun j : Fin n => r.testBit j.val :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hfg : goal.getLsbD r = f (fun j : Fin n => r.testBit j.val) :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hbits := hcsFoldBits raw ⟨r, hr⟩ C.gates hfan
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn fun j : Fin n => r.testBit j.val)).getD C.output false =
      f (fun j : Fin n => r.testBit j.val)
  rw [← hbank, ← hbits, ← hcsGetDBit, hEval, hfg]


def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 6]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [14, 2]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.and, [13, 17]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [20, 18]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [9, 22]⟩,
    ⟨.and, [13, 16]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [5, 16]⟩,
    ⟨.or, [7, 26]⟩,
    ⟨.or, [21, 27]⟩,
    ⟨.or, [23, 30]⟩,
    ⟨.and, [21, 27]⟩,
    ⟨.or, [33, 32]⟩,
    ⟨.and, [8, 17]⟩,
    ⟨.or, [21, 20]⟩,
    ⟨.and, [2, 33]⟩,
    ⟨.or, [17, 28]⟩,
    ⟨.and, [38, 31]⟩,
    ⟨.or, [19, 6]⟩,
    ⟨.and, [28, 38]⟩,
    ⟨.or, [23, 20]⟩,
    ⟨.or, [6, 25]⟩,
    ⟨.and, [40, 39]⟩,
    ⟨.and, [39, 21]⟩,
    ⟨.and, [34, 44]⟩,
    ⟨.or, [7, 7]⟩,
    ⟨.and, [32, 41]⟩,
    ⟨.and, [48, 19]⟩], 46⟩

theorem basis (o : ℕ) : FanInTwo ⟨witness.gates, o⟩ := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp

def inputTables : List (BitVec 1024) := [
  BitVec.ofNat 1024 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
  BitVec.ofNat 1024 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
  BitVec.ofNat 1024 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
  BitVec.ofNat 1024 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
  BitVec.ofNat 1024 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
  BitVec.ofNat 1024 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
  BitVec.ofNat 1024 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
  BitVec.ofNat 1024 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,
  BitVec.ofNat 1024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,
  BitVec.ofNat 1024 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

def out1 : BitVec 1024 := BitVec.ofNat 1024 0xfffefffefffefffefffefffefffeaaa8fffefffefffefffefffefffefffeaaa8fffefffefffefffefffefffefffeaaa8fffeccc8fffeccc8fffeccc8eee08880fffefffefffefffefffefffefffeaaa8fffefffef0e0f0e0fffefac8f0e0a080fffefffefffefca8fe00fe00fe00a800fffeccc8f0e0c080fe00c800e0008000

def out2 : BitVec 1024 := BitVec.ofNat 1024 0xfefefefefefea8a8fefefefefefea8a8fefec8c8e0e08080fefec8c8e0e08080fefefefefefea8a8fefefefefefea8a8fefec8c8e0e08080fefec8c8e0e08080fefefefefefea8a8fefefefefefea8a8fefec8c8e0e08080fefec8c8e0e08080fefefefefefea8a8fefefefefefea8a8fefec8c8e0e08080fefec8c8e0e08080

theorem reads : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g → ∀ a ∈ g.inputs, a < 10 + k := by
  have H : ∀ k : Fin witness.gates.length, ∀ a ∈ (witness.gates.get k).inputs, a < 10 + k.val := by decide
  intro k g h a ha
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact H ⟨k, hk⟩ a ha

end PEqualNP.Outside.L_meta_93716

open PEqualNP.Outside.L_meta_93716 in
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_93716 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 43 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 10 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 || x 1 || x 2 || x 3) && (x 1 || x 2 || x 3 || x 4 || x 5 || x 6) && (x 0 || x 2 || x 3 || x 4 || x 7 || x 8) && (x 2 || x 3 || x 5 || x 6 || x 7 || x 8) && (x 0 || x 1 || x 3 || x 5 || x 7 || x 9) && (x 1 || x 3 || x 4 || x 6 || x 7 || x 9) && (x 0 || x 3 || x 4 || x 8 || x 5 || x 9) && (x 3 || x 6 || x 8 || x 9) && (x 0 || x 1 || x 2 || x 6 || x 8 || x 9) && (x 1 || x 2 || x 4 || x 5 || x 8 || x 9) && (x 0 || x 2 || x 4 || x 7 || x 6 || x 9) && (x 2 || x 5 || x 7 || x 9) && (x 0 || x 1 || x 5 || x 7 || x 6 || x 8) && (x 1 || x 4 || x 7 || x 8) && (x 0 || x 4 || x 5 || x 6))) ∧ (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 || x 1 || x 2) && (x 1 || x 2 || x 4 || x 5) && (x 0 || x 2 || x 4 || x 7) && (x 2 || x 5 || x 7) && (x 0 || x 1 || x 5 || x 7) && (x 1 || x 4 || x 7) && (x 0 || x 4 || x 5)))) := by
  refine ⟨witness, basis 46, by decide, reads, 46, 49, ?_, ?_⟩
  · exact hcsWitnessEval (n := 10) inputTables out1 ⟨witness.gates, 46⟩ (fun x => ((x 0 || x 1 || x 2 || x 3) && (x 1 || x 2 || x 3 || x 4 || x 5 || x 6) && (x 0 || x 2 || x 3 || x 4 || x 7 || x 8) && (x 2 || x 3 || x 5 || x 6 || x 7 || x 8) && (x 0 || x 1 || x 3 || x 5 || x 7 || x 9) && (x 1 || x 3 || x 4 || x 6 || x 7 || x 9) && (x 0 || x 3 || x 4 || x 8 || x 5 || x 9) && (x 3 || x 6 || x 8 || x 9) && (x 0 || x 1 || x 2 || x 6 || x 8 || x 9) && (x 1 || x 2 || x 4 || x 5 || x 8 || x 9) && (x 0 || x 2 || x 4 || x 7 || x 6 || x 9) && (x 2 || x 5 || x 7 || x 9) && (x 0 || x 1 || x 5 || x 7 || x 6 || x 8) && (x 1 || x 4 || x 7 || x 8) && (x 0 || x 4 || x 5 || x 6))) (basis _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hcsWitnessEval (n := 10) inputTables out2 ⟨witness.gates, 49⟩ (fun x => ((x 0 || x 1 || x 2) && (x 1 || x 2 || x 4 || x 5) && (x 0 || x 2 || x 4 || x 7) && (x 2 || x 5 || x 7) && (x 0 || x 1 || x 5 || x 7) && (x 1 || x 4 || x 7) && (x 0 || x 4 || x 5))) (basis _)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
