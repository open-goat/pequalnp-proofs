import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1552

open PEqualNP.CircuitLowerBounds

-- Expand a frontier of wires backwards. A gate can add at most one wire, and
-- only if it is charged. Erasing before inserting handles fanout and repetition.
lemma frontierBound {α : Type*} [DecidableEq α] (F : Nat → Finset α) (n : Nat)
    (gs : List Gate) (charge : Gate → Bool) (hraw : ∀ i < n, (F i).card ≤ 1)
    (hdep : ∀ (j : Nat) (hj : j < gs.length), ∃ D : Finset Nat,
      (∀ i ∈ D, i < n+j) ∧ D.card ≤ 1 + (if charge gs[j] then 1 else 0) ∧
        F (n+j) ⊆ D.biUnion F) :
    ∀ k ≤ gs.length, ∀ W : Finset Nat, (∀ i ∈ W, i < n+k) →
      (W.biUnion F).card ≤ W.card + ((gs.take k).filter charge).length := by
  intro k
  induction k with
  | zero =>
      intro _ W hW
      calc
        (W.biUnion F).card ≤ ∑ w ∈ W, (F w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ W, 1 := Finset.sum_le_sum fun w hw => hraw w (by simpa using hW w hw)
        _ = W.card + ((gs.take 0).filter charge).length := by simp
  | succ k ih =>
      intro hk W hW
      have hj : k < gs.length := by omega
      have hc : ((gs.take (k+1)).filter charge).length =
          ((gs.take k).filter charge).length + (if charge gs[k] then 1 else 0) := by
        rw [← List.take_concat_get' gs k hj, List.filter_append, List.length_append]
        cases h : charge gs[k] <;> simp [h]
      rw [hc]
      by_cases hw : n+k ∈ W
      · obtain ⟨D, hDlt, hDcard, hcover⟩ := hdep k hj
        let W' := W.erase (n+k) ∪ D
        have hW' : ∀ i ∈ W', i < n+k := by
          intro i hi
          rcases Finset.mem_union.mp hi with hi | hi
          · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
            have := hW i hmem
            omega
          · exact hDlt i hi
        have hs : W.biUnion F ⊆ W'.biUnion F := by
          intro a ha
          obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
          by_cases h : i = n+k
          · subst i
            obtain ⟨v, hv, hav⟩ := Finset.mem_biUnion.mp (hcover hai)
            exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_right _ hv, hav⟩
          · exact Finset.mem_biUnion.mpr ⟨i,
                Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hi⟩), hai⟩
        have hcard : W'.card ≤ W.card + (if charge gs[k] then 1 else 0) := by
          have h₁ : W'.card ≤ (W.erase (n+k)).card + D.card := Finset.card_union_le _ _
          have h₂ := Finset.card_erase_of_mem hw
          have h₃ : 0 < W.card := Finset.card_pos.mpr ⟨_, hw⟩
          omega
        have h₁ := Finset.card_le_card hs
        have h₂ := ih (by omega) W' hW'
        omega
      · have h₁ := ih (by omega) W (fun i hi => by
            have := hW i hi
            have hne : i ≠ n+k := fun e => hw (e ▸ hi)
            omega)
        omega

open PEqualNP.CircuitLowerBounds

def inputBlock {m : Nat} (x y : Fin m → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn y ++ [false, true]

lemma inputLength {m : Nat} (x y : Fin m → Bool) :
    (inputBlock x y).length = 2*m+2 := by
  simp only [inputBlock, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  omega

lemma inputRead (m i : Nat) :
    (∃ j : Fin m, ∀ x y : Fin m → Bool, (inputBlock x y).getD i false = x j) ∨
    (∃ j : Fin m, ∀ x y : Fin m → Bool, (inputBlock x y).getD i false = y j) ∨
    (∃ c : Bool, ∀ x y : Fin m → Bool, (inputBlock x y).getD i false = c) := by
  by_cases h₁ : i < m
  · left
    refine ⟨⟨i,h₁⟩, ?_⟩
    intro x y
    have hx : i < (List.ofFn x).length := by simpa using h₁
    rw [inputBlock, List.append_assoc, List.getD_append _ _ _ _ hx,
      List.getD_eq_getElem _ _ hx, List.getElem_ofFn]
  · have hmx : ∀ x : Fin m → Bool, (List.ofFn x).length ≤ i := by simpa using Nat.le_of_not_lt h₁
    by_cases h₂ : i-m < m
    · right; left
      refine ⟨⟨i-m, h₂⟩, ?_⟩
      intro x y
      have hy : i-m < (List.ofFn y).length := by simpa using h₂
      rw [inputBlock, List.append_assoc, List.getD_append_right _ _ _ _ (hmx x), List.length_ofFn,
        List.getD_append _ _ _ _ hy, List.getD_eq_getElem _ _ hy, List.getElem_ofFn]
    · right; right
      refine ⟨([false, true] : List Bool).getD (i-m-m) false, ?_⟩
      intro x y
      have hy : (List.ofFn y).length ≤ i-m := by simpa using Nat.le_of_not_lt h₂
      rw [inputBlock, List.append_assoc, List.getD_append_right _ _ _ _ (hmx x), List.length_ofFn,
        List.getD_append_right _ _ _ _ hy, List.length_ofFn]

lemma inputDirection {α : Type*} {m : Nat} (d : Bool) (x y : α → Fin m → Bool) :
    ∀ a i, (inputBlock (x a) (y a)).getD i false = d →
      (inputBlock (fun _ : Fin m => d) (fun _ => d)).getD i false = d := by
  intro a i ha
  rcases inputRead m i with ⟨j,h⟩ | ⟨j,h⟩ | ⟨c,h⟩
  · exact h _ _
  · exact h _ _
  · exact (h _ _).trans ((h _ _).symm.trans ha)

lemma inputUnique {α : Type*} {m : Nat} (d : Bool) (x y : α → Fin m → Bool)
    (hx : ∀ a a' j, x a j ≠ d → x a' j ≠ d → a = a')
    (hy : ∀ a a' j, y a j ≠ d → y a' j ≠ d → a = a') :
    ∀ a a' i, (inputBlock (fun _ : Fin m => d) (fun _ => d)).getD i false = d →
      (inputBlock (x a) (y a)).getD i false ≠ d →
      (inputBlock (x a') (y a')).getD i false ≠ d → a = a' := by
  intro a a' i hb ha ha'
  rcases inputRead m i with ⟨j,h⟩ | ⟨j,h⟩ | ⟨c,h⟩
  · exact hx a a' j (by simpa only [h] using ha) (by simpa only [h] using ha')
  · exact hy a a' j (by simpa only [h] using ha) (by simpa only [h] using ha')
  · exact (ha ((h _ _).trans ((h _ _).symm.trans hb))).elim

def oneMiss {m : Nat} (s : Bool) (a : Fin m × Bool) (j : Fin m) : Bool :=
  !(decide (a = (j,s)))

lemma oneMissUnique {m : Nat} (s : Bool) (a a' : Fin m × Bool) (j : Fin m)
    (h : oneMiss s a j ≠ true) (h' : oneMiss s a' j ≠ true) : a = a' := by
  have h₁ : a = (j,s) := by by_contra hn; exact h (by simp [oneMiss, hn])
  have h₂ : a' = (j,s) := by by_contra hn; exact h' (by simp [oneMiss, hn])
  exact h₁.trans h₂.symm

lemma oneMissWitness {m : Nat} (a : Fin m × Bool) :
    ¬ ∀ j, oneMiss false a j = true ∧ oneMiss true a j = true := by
  intro h
  cases a with
  | mk j s => cases s <;> simpa [oneMiss] using h j

def oneHit {m : Nat} (a j : Fin m) : Bool := decide (a = j)

lemma oneHitUnique {m : Nat} (a a' j : Fin m) (h : oneHit a j ≠ false)
    (h' : oneHit a' j ≠ false) : a = a' := by
  have h₁ : a = j := by by_contra hn; exact h (by simp [oneHit, hn])
  have h₂ : a' = j := by by_contra hn; exact h' (by simp [oneHit, hn])
  exact h₁.trans h₂.symm

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
  PEqualNP.MetaComplexity.NestedCover

def branchOp (d : Bool) : GateOp := if d then .and else .or

def isBranch (d : Bool) (g : Gate) : Bool :=
  match d with
  | true =>
    match g.op with
    | .and => g.inputs.length == 2
    | _ => false
  | false =>
    match g.op with
    | .or => g.inputs.length == 2
    | _ => false

def eventSet {α : Type*} [Fintype α] (C : Circuit) (b : List Bool)
    (alt : α → List Bool) (d : Bool) (i : Nat) : Finset α :=
  Finset.univ.filter (fun a =>
    (C.wires b).getD i false = d ∧ (C.wires (alt a)).getD i false ≠ d)

-- Adapted from lean/PEqualNP/Outside/L_meta_5274.lean at
-- b1f08da33c2380ec57e28a98afcec2c456188a4c, lines 11–85, for arbitrary input length.
private def wireProofStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private lemma wireProof_fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl wireProofStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons, ih, wireProofStep, List.length_append,
      List.length_nil]
    omega

private lemma wireProof_fold_getD (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (gs.foldl wireProofStep w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (wireProofStep w g).length := by
      simp only [wireProofStep, List.length_append]
      omega
    rw [ih (wireProofStep w g) hlt, List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hi]
    simp only [wireProofStep, List.getElem_append_left hi]

lemma wire_input (C : Circuit) (z : List Bool) (i : Nat) (hi : i < z.length) :
    (C.wires z).getD i false = z.getD i false :=
  wireProof_fold_getD C.gates z i hi

private lemma wireProof_gate_split (C : Circuit) (j : Nat) (hj : j < C.gates.length) :
    C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
  have hdrop : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) :=
    List.drop_eq_getElem_cons hj
  rw [← hdrop, List.take_append_drop]

private lemma wireProof_gate_eq (C : Circuit) (j : Nat) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp only [gateAt, List.getD_eq_getElem _ _ hj]

private lemma wireProof_wire_gate (C : Circuit) {n : Nat} (hR : ReadsBack n C)
    (z : List Bool) (hz : z.length = n) (j : Nat) (hj : j < C.gates.length) :
    (C.wires z).getD (n + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires z).getD i false) := by
  have hsplit := wireProof_gate_split C j hj
  let pref := (C.gates.take j).foldl wireProofStep z
  have hplen : pref.length = n + j := by
    simp only [pref, wireProof_fold_length, hz, List.length_take]
    omega
  have hpref_get : ∀ i < n + j,
      (C.gates.foldl wireProofStep z).getD i false = pref.getD i false := by
    intro i hi
    conv_lhs => rw [hsplit]
    rw [List.foldl_append]
    exact wireProof_fold_getD _ pref i (by omega)
  have hval : (C.gates.foldl wireProofStep z).getD (n + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun i => pref.getD i false) := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
    have hlt : n + j < (wireProofStep pref C.gates[j]).length := by
      simp only [wireProofStep, List.length_append, List.length_singleton, hplen]
      omega
    rw [wireProof_fold_getD _ (wireProofStep pref C.gates[j]) (n + j) hlt,
      List.getD_eq_getElem _ _ hlt]
    have hidx : n + j = pref.length := hplen.symm
    simp only [wireProofStep, hidx, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  change (C.gates.foldl wireProofStep z).getD (n + j) false =
    (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      (C.gates.foldl wireProofStep z).getD i false)
  have hgate_eq := wireProof_gate_eq C j hj
  rw [hval, hgate_eq]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < n + j := hR j hj i (hgate_eq ▸ hi)
  exact (hpref_get i hilt).symm

private lemma wireProof_gate_shape (C : Circuit) (hF : FanInTwo C) (j : Nat)
    (hj : j < C.gates.length) :
    ((gateAt C j).op = .and ∨ (gateAt C j).op = .or ∨ (gateAt C j).op = .not) ∧
      (gateAt C j).inputs.length ≤ 2 := by
  have hm : gateAt C j ∈ C.gates := by
    rw [wireProof_gate_eq C j hj]
    exact List.getElem_mem hj
  have h := hF _ hm
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h.1, h.2⟩

private lemma wireProof_ao_cases (op : GateOp) (d : Bool) (h : op = .and ∨ op = .or) :
    op = branchOp d ∨ op = branchOp (!d) := by
  rcases h with rfl | rfl <;> cases d <;> simp [branchOp]

private lemma wireProof_branch_length (d : Bool) (g : Gate) (h : g.op = branchOp d) :
    isBranch d g = (g.inputs.length == 2) := by
  rcases g with ⟨op, xs⟩
  cases d <;> cases op <;> simp_all [branchOp, isBranch]

private lemma wireProof_wire_all (C : Circuit) {n : Nat} (hR : ReadsBack n C)
    (z : List Bool) (hz : z.length = n) (d : Bool) (j : Nat) (hj : j < C.gates.length)
    (h : (gateAt C j).op = branchOp d) :
    (C.wires z).getD (n + j) false = d ↔
      ∀ i ∈ (gateAt C j).inputs, (C.wires z).getD i false = d := by
  rw [wireProof_wire_gate C hR z hz j hj, h]
  cases d
  · change ((gateAt C j).inputs.map (fun i => (C.wires z).getD i false)).any id = false ↔ _
    rw [List.any_map, List.any_eq_false]
    simp only [Function.comp_apply, id, Bool.eq_false_iff]
  · simp [branchOp, GateOp.eval, Function.comp_def]

private lemma wireProof_wire_any (C : Circuit) {n : Nat} (hR : ReadsBack n C)
    (z : List Bool) (hz : z.length = n) (d : Bool) (j : Nat) (hj : j < C.gates.length)
    (h : (gateAt C j).op = branchOp (!d)) :
    (C.wires z).getD (n + j) false = d ↔
      ∃ i ∈ (gateAt C j).inputs, (C.wires z).getD i false = d := by
  rw [wireProof_wire_gate C hR z hz j hj, h]
  cases d
  · change ((gateAt C j).inputs.map (fun i => (C.wires z).getD i false)).all id = false ↔ _
    rw [List.all_map, List.all_eq_false]
    simp only [Function.comp_apply, id, Bool.eq_false_iff]
  · simp [branchOp, GateOp.eval, Function.comp_def]

private lemma wireProof_no_prior_not (C : Circuit) (hN : PEqualNP.NotBracket.notCount C ≤ 1)
    (j : Nat) (hj : j < C.gates.length) (hnot : (gateAt C j).op = .not) :
    ∀ k < j, (gateAt C k).op ≠ .not := by
  intro k hk hknot
  have hklen : k < C.gates.length := lt_trans hk hj
  have hkp : k < (C.gates.take j).length := by
    simp only [List.length_take, Nat.lt_min]
    exact ⟨hk, hklen⟩
  have hkg : (C.gates.take j)[k].op = .not := by
    rw [List.getElem_take, ← wireProof_gate_eq C k hklen]
    exact hknot
  let p : Gate → Bool := fun g => @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op .not)
  have hp (g : Gate) (h : g.op = GateOp.not) : p g = true :=
    @decide_eq_true _ (lineDegreeGateOpDecEq g.op .not) h
  have hm : (C.gates.take j)[k] ∈ (C.gates.take j).filter p :=
    List.mem_filter.mpr ⟨List.getElem_mem hkp, hp _ hkg⟩
  have hpos := List.length_pos_of_mem hm
  have hjg : C.gates[j].op = .not := by
    rwa [wireProof_gate_eq C j hj] at hnot
  change (C.gates.filter p).length ≤ 1 at hN
  rw [wireProof_gate_split C j hj, List.filter_append, List.length_append,
    List.filter_cons_of_pos (p := p) (a := C.gates[j]) (hp _ hjg), List.length_cons] at hN
  omega

private lemma wireProof_mono_before (C : Circuit) {n j : Nat} (hF : FanInTwo C)
    (hR : ReadsBack n C) (hj : j < C.gates.length)
    (hprev : ∀ k < j, (gateAt C k).op ≠ .not) (b z : List Bool) (d : Bool)
    (hb : b.length = n) (hz : z.length = n)
    (hdir : ∀ i, z.getD i false = d → b.getD i false = d) :
    ∀ i < n + j, (C.wires z).getD i false = d → (C.wires b).getD i false = d := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi h
    by_cases hin : i < n
    · rw [wire_input C z i (by omega)] at h
      rw [wire_input C b i (by omega)]
      exact hdir i h
    · let k := i - n
      have hik : i = n + k := by dsimp [k]; omega
      have hkj : k < j := by omega
      have hk : k < C.gates.length := lt_trans hkj hj
      have hi' : ∀ w ∈ (gateAt C k).inputs, w < i := by
        intro w hw
        rw [hik]
        exact hR k hk w hw
      rw [hik] at h ⊢
      have hao : (gateAt C k).op = .and ∨ (gateAt C k).op = .or := by
        rcases (wireProof_gate_shape C hF k hk).1 with ha | ho | hn
        · exact Or.inl ha
        · exact Or.inr ho
        · exact False.elim (hprev k hkj hn)
      rcases wireProof_ao_cases _ d hao with hall | hany
      · apply (wireProof_wire_all C hR b hb d k hk hall).mpr
        intro w hw
        have hwlt := hi' w hw
        exact ih w hwlt (lt_trans hwlt hi) ((wireProof_wire_all C hR z hz d k hk hall).mp h w hw)
      · obtain ⟨w, hw, hv⟩ := (wireProof_wire_any C hR z hz d k hk hany).mp h
        have hwlt := hi' w hw
        exact (wireProof_wire_any C hR b hb d k hk hany).mpr
          ⟨w, hw, ih w hwlt (lt_trans hwlt hi) hv⟩

private lemma wireProof_not_flip (d x y : Bool) (h : y = d → x = d) :
    (!x) = d → (!y) = d := by
  cases d <;> cases x <;> cases y <;> simp_all

private lemma wireProof_mem_eventSet {α : Type*} [Fintype α] (C : Circuit) (b : List Bool)
    (alt : α → List Bool) (d : Bool) (i : Nat) (a : α) :
    a ∈ eventSet C b alt d i ↔
      (C.wires b).getD i false = d ∧ (C.wires (alt a)).getD i false ≠ d := by
  simp [eventSet]

lemma eventDependencies {α : Type*} [Fintype α] [DecidableEq α] (C : Circuit) {n : Nat}
    (hF : FanInTwo C) (hR : ReadsBack n C) (hN : PEqualNP.NotBracket.notCount C ≤ 1)
    (b : List Bool) (alt : α → List Bool) (d : Bool) (hb : b.length = n)
    (ha : ∀ a, (alt a).length = n)
    (hdir : ∀ a i, (alt a).getD i false = d → b.getD i false = d)
    (j : Nat) (hj : j < C.size) :
    ∃ D : Finset Nat, (∀ i ∈ D, i < n+j) ∧
      D.card ≤ 1 + (if isBranch d (gateAt C j) then 1 else 0) ∧
      eventSet C b alt d (n+j) ⊆ D.biUnion (eventSet C b alt d) := by
  classical
  have hempty (h : ∀ a : α, a ∉ eventSet C b alt d (n + j)) :
      ∃ D : Finset Nat, (∀ i ∈ D, i < n+j) ∧
        D.card ≤ 1 + (if isBranch d (gateAt C j) then 1 else 0) ∧
        eventSet C b alt d (n+j) ⊆ D.biUnion (eventSet C b alt d) := by
    refine ⟨∅, by simp, by simp, ?_⟩
    intro a hm
    exact False.elim (h a hm)
  have hshape := wireProof_gate_shape C hF j hj
  by_cases hnot : (gateAt C j).op = .not
  · apply hempty
    intro a hm
    obtain ⟨hbase, halt⟩ := (wireProof_mem_eventSet C b alt d _ a).mp hm
    -- Gates before the unique NOT preserve the signed implication.
    have hprev := wireProof_no_prior_not C hN j hj hnot
    cases hxs : (gateAt C j).inputs with
    | nil =>
      rw [wireProof_wire_gate C hR b hb j hj, hnot, hxs] at hbase
      rw [wireProof_wire_gate C hR (alt a) (ha a) j hj, hnot, hxs] at halt
      exact halt hbase
    | cons i xs =>
      have hi : i < n + j := hR j hj i (by rw [hxs]; exact List.mem_cons_self)
      have hm := wireProof_mono_before C hF hR hj hprev b (alt a) d hb (ha a) (hdir a) i hi
      rw [wireProof_wire_gate C hR b hb j hj, hnot, hxs] at hbase
      rw [wireProof_wire_gate C hR (alt a) (ha a) j hj, hnot, hxs] at halt
      exact halt (wireProof_not_flip d _ _ hm hbase)
  have hao : (gateAt C j).op = .and ∨ (gateAt C j).op = .or :=
    hshape.1.elim Or.inl (fun h => h.elim Or.inr (fun hn => False.elim (hnot hn)))
  rcases wireProof_ao_cases _ d hao with hall | hany
  · refine ⟨(gateAt C j).inputs.toFinset, ?_, ?_, ?_⟩
    · intro i hi
      exact hR j hj i (List.mem_toFinset.mp hi)
    · refine le_trans (List.toFinset_card_le _) ?_
      rw [wireProof_branch_length d _ hall]
      by_cases htwo : (gateAt C j).inputs.length = 2
      · simp [htwo]
      · have hle : (gateAt C j).inputs.length ≤ 1 := by have := hshape.2; omega
        simpa [htwo] using hle
    · intro a hm
      obtain ⟨hbase, halt⟩ := (wireProof_mem_eventSet C b alt d _ a).mp hm
      have hbase' := (wireProof_wire_all C hR b hb d j hj hall).mp hbase
      have halt' : ∃ i ∈ (gateAt C j).inputs, (C.wires (alt a)).getD i false ≠ d := by
        by_contra h
        refine halt ((wireProof_wire_all C hR (alt a) (ha a) d j hj hall).mpr ?_)
        intro i hi
        by_contra hne
        exact h ⟨i, hi, hne⟩
      obtain ⟨i, hi, hva⟩ := halt'
      exact Finset.mem_biUnion.mpr ⟨i, List.mem_toFinset.mpr hi,
        (wireProof_mem_eventSet C b alt d i a).mpr ⟨hbase' i hi, hva⟩⟩
  · by_cases hbase : (C.wires b).getD (n + j) false = d
    · obtain ⟨i, hi, hvb⟩ := (wireProof_wire_any C hR b hb d j hj hany).mp hbase
      refine ⟨{i}, ?_, ?_, ?_⟩
      · intro w hw
        rw [Finset.mem_singleton] at hw
        subst w
        exact hR j hj i hi
      · simpa only [Finset.card_singleton] using Nat.le_add_right 1
          (if isBranch d (gateAt C j) then 1 else 0)
      · intro a hm
        have halt := ((wireProof_mem_eventSet C b alt d _ a).mp hm).2
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_singleton_self i,
          (wireProof_mem_eventSet C b alt d i a).mpr ⟨hvb, ?_⟩⟩
        intro hva
        exact halt ((wireProof_wire_any C hR (alt a) (ha a) d j hj hany).mpr ⟨i, hi, hva⟩)
    · apply hempty
      intro a hm
      exact hbase ((wireProof_mem_eventSet C b alt d _ a).mp hm).1

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

-- The fold/append and snoc invariants below are adapted from
-- lean/PEqualNP/Outside/L_lib_1211.lean at b1f08da33c2380ec57e28a98afcec2c456188a4c.
-- The wire helpers allow arbitrary input lists, and gate validity excludes NOT.
private def buildWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma buildWiresAppend (gs ext : List Gate) (w : List Bool) :
    buildWires (gs ++ ext) w = buildWires ext (buildWires gs w) := by
  simp [buildWires, List.foldl_append]

private lemma buildWiresFront (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, buildWires gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [buildWires], rfl⟩
  | cons g gs ih =>
    intro w
    let b := g.op.eval (g.inputs.map fun i => w.getD i false)
    obtain ⟨t, ht, hl⟩ := ih (w ++ [b])
    refine ⟨b :: t, ?_, by simp [hl]⟩
    change buildWires gs (w ++ [b]) = w ++ b :: t
    rw [ht]
    simp

private lemma buildWiresLength (gs : List Gate) (w : List Bool) :
    (buildWires gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := buildWiresFront gs w
  rw [ht, List.length_append, hl]

private lemma buildWiresGetD (gs : List Gate) (w : List Bool) (i : Nat)
    (hi : i < w.length) : (buildWires gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := buildWiresFront gs w
  rw [ht, List.getD_append _ _ _ _ hi]

private def buildVal (gs : List Gate) (w : List Bool) (i : Nat) : Bool :=
  (buildWires gs w).getD i false

private lemma buildValOld (gs ext : List Gate) (w : List Bool) (i : Nat)
    {n : Nat} (hw : w.length = n) (hi : i < n + gs.length) :
    buildVal (gs ++ ext) w i = buildVal gs w i := by
  unfold buildVal
  rw [buildWiresAppend, buildWiresGetD _ _ _ (by rwa [buildWiresLength, hw])]

private lemma buildValNew (gs : List Gate) (g : Gate) (w : List Bool)
    {n : Nat} (hw : w.length = n) :
    buildVal (gs ++ [g]) w (n + gs.length) = g.op.eval (g.inputs.map (buildVal gs w)) := by
  have hl : (buildWires gs w).length = n + gs.length := by rw [buildWiresLength, hw]
  unfold buildVal
  rw [buildWiresAppend]
  change (buildWires gs w ++ [_]).getD _ false = _
  rw [← hl]
  simp [List.getD_append_right]

private def buildGate (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

private def buildGood (n : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, buildGate g) ∧ ∀ j g, gs[j]? = some g → ∀ i ∈ g.inputs, i < n + j

private lemma buildGoodNil (n : Nat) : buildGood n [] :=
  ⟨fun g hg => by simp at hg, fun j g hg => by simp at hg⟩

private lemma buildGoodSnoc {n : Nat} {gs : List Gate} (hG : buildGood n gs)
    (g : Gate) (hg : buildGate g) (hi : ∀ i ∈ g.inputs, i < n + gs.length) :
    buildGood n (gs ++ [g]) := by
  refine ⟨fun g' hg' => ?_, fun j g' hj => ?_⟩
  · rcases List.mem_append.1 hg' with h | h
    · exact hG.1 g' h
    · simp at h
      subst g'
      exact hg
  · by_cases hlt : j < gs.length
    · rw [List.getElem?_append_left hlt] at hj
      exact hG.2 j g' hj
    · rw [List.getElem?_append_right (by omega)] at hj
      have hp0 : j - gs.length = 0 := by
        have h := (List.getElem?_eq_some_iff.1 hj).1
        simp at h
        omega
      rw [hp0] at hj
      simp at hj
      subst g'
      have h : j = gs.length := by omega
      rw [h]
      exact hi

private def buildInput {m : Nat} (x y : Fin m → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn y ++ [false, true]

private lemma buildInputLength {m : Nat} (x y : Fin m → Bool) :
    (buildInput x y).length = 2*m+2 := by
  simp only [buildInput, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
  omega

private lemma buildX {m : Nat} (gs : List Gate) (x y : Fin m → Bool) (i : Fin m) :
    buildVal gs (buildInput x y) i.val = x i := by
  have hi := i.isLt
  unfold buildVal
  rw [buildWiresGetD _ _ _ (by rw [buildInputLength]; omega)]
  unfold buildInput
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, List.length_ofFn]; omega)]
  rw [List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using hi)]
  simp [List.getD_eq_getElem?_getD]

private lemma buildY {m : Nat} (gs : List Gate) (x y : Fin m → Bool) (i : Fin m) :
    buildVal gs (buildInput x y) (m + i.val) = y i := by
  have hi := i.isLt
  unfold buildVal
  rw [buildWiresGetD _ _ _ (by rw [buildInputLength]; omega)]
  unfold buildInput
  rw [List.getD_append _ _ _ _ (by simp only [List.length_append, List.length_ofFn]; omega)]
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_ofFn]; omega)]
  simp [List.getD_eq_getElem?_getD]

-- The first k gates compute the pair products in their original order.
private lemma buildPairs (m k : Nat) (hk : k ≤ m) :
    ∃ gs : List Gate, buildGood (2*m+2) gs ∧ gs.length = k ∧
      ∀ (x y : Fin m → Bool) (i : Fin m), i.val < k →
        buildVal gs (buildInput x y) (2*m+2+i.val) = (x i && y i) := by
  induction k with
  | zero => exact ⟨[], buildGoodNil _, rfl, fun _ _ _ hi => by omega⟩
  | succ k ih =>
    obtain ⟨gs, hgs, hlen, hval⟩ := ih (by omega)
    let g : Gate := ⟨.and, [k, m+k]⟩
    refine ⟨gs ++ [g], buildGoodSnoc hgs g (by simp [g, buildGate]) ?_,
      by simp [hlen], ?_⟩
    · intro i hi
      change i ∈ [k, m+k] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · intro x y i hi
      by_cases hlt : i.val < k
      · rw [buildValOld gs [g] _ _ (buildInputLength x y) (by omega)]
        exact hval x y i hlt
      · have heq : i.val = k := by omega
        have hnew : 2*m+2+i.val = 2*m+2+gs.length := by rw [heq, hlen]
        rw [hnew, buildValNew gs g _ (buildInputLength x y)]
        change GateOp.and.eval [buildVal gs (buildInput x y) k,
          buildVal gs (buildInput x y) (m+k)] = (x i && y i)
        rw [← heq, buildX, buildY]
        simp [GateOp.eval]

private def buildOp (η : Bool) : GateOp := if η then .and else .or

private lemma buildCombine (η a b : Bool) :
    (buildOp η).eval [a, b] = η ↔ a = η ∧ b = η := by
  cases η <;> cases a <;> cases b <;> decide

-- For η = true the chain is an AND reduction; for η = false it is an OR reduction.
private lemma buildFold (n : Nat) (gs : List Gate) (hgs : buildGood n gs)
    (η : Bool) (k : Nat) (a : Fin (k+1) → Nat) (ha : ∀ i, a i < n + gs.length) :
    ∃ (ext : List Gate) (r : Nat), buildGood n (gs ++ ext) ∧ ext.length = k ∧
      r < n + (gs ++ ext).length ∧ ∀ w : List Bool, w.length = n →
        (buildVal (gs ++ ext) w r = η ↔ ∀ i, buildVal gs w (a i) = η) := by
  induction k with
  | zero =>
    refine ⟨[], a 0, by simpa using hgs, rfl, by simpa using ha 0, ?_⟩
    intro w _
    rw [List.append_nil]
    constructor
    · intro h i
      have hi : i = 0 := by
        apply Fin.ext
        have hlt := i.isLt
        change i.val < 1 at hlt
        change i.val = 0
        omega
      simpa only [hi] using h
    · exact fun h => h 0
  | succ k ih =>
    obtain ⟨ext, r, hgood, hlen, hr, hval⟩ := ih (fun i => a i.succ) (fun i => ha i.succ)
    let g : Gate := ⟨buildOp η, [a 0, r]⟩
    refine ⟨ext ++ [g], n + (gs ++ ext).length, ?_, by simp [hlen], ?_, ?_⟩
    · rw [← List.append_assoc]
      refine buildGoodSnoc hgood g (by cases η <;> simp [g, buildGate, buildOp]) ?_
      intro j hj
      change j ∈ [a 0, r] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · have h := ha 0
        simp only [List.length_append]
        omega
      · exact hr
    · simp only [List.length_append, List.length_singleton]
      omega
    · intro w hw
      rw [← List.append_assoc, buildValNew (gs ++ ext) g w hw]
      change (buildOp η).eval [buildVal (gs ++ ext) w (a 0), buildVal (gs ++ ext) w r] = η ↔ _
      rw [buildCombine, buildValOld gs ext w (a 0) hw (ha 0), hval w hw,
        Fin.forall_fin_succ (n := k+1)]

lemma construction (m : Nat) (hm : 2 ≤ m) :
    ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (2*m+2) C ∧
      ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
        let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true]);
        z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
        z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)) ∧
      PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2 := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, m = k+1 := ⟨m-1, by omega⟩
  subst m
  let n := 2*(k+1)+2
  obtain ⟨gs, hgs, hlen, hpair⟩ := buildPairs (k+1) (k+1) (Nat.le_refl _)
  let a : Fin (k+1) → Nat := fun i => n+i.val
  have ha (i : Fin (k+1)) : a i < n + gs.length := by
    rw [hlen]
    exact Nat.add_lt_add_left i.isLt n
  obtain ⟨ext, p, hgood, hext, hp, hAND⟩ := buildFold n gs hgs true k a ha
  have ha' (i : Fin (k+1)) : a i < n + (gs ++ ext).length := by
    have h := ha i
    simp only [List.length_append]
    omega
  obtain ⟨ext', q, hgood', hext', hq, hOR⟩ := buildFold n (gs ++ ext) hgood false k a ha'
  let C : Circuit := ⟨(gs ++ ext) ++ ext', p⟩
  have hp' : p < n + C.size := by
    change p < n + ((gs ++ ext) ++ ext').length
    simp only [List.length_append] at hp ⊢
    omega
  refine ⟨C, ⟨?_, ?_, ⟨⟨p, hp'⟩, ⟨q, hq⟩, ?_⟩⟩, ?_, ?_⟩
  · intro g hg
    obtain ⟨hop, hle⟩ := hgood'.1 g hg
    refine ⟨?_, hle⟩
    rcases hop with h | h <;> simp [h]
  · intro j hj i hi
    have hget : C.gates[j]? = some (gateAt C j) := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact hgood'.2 j _ hget i hi
  · intro x y
    let w := buildInput x y
    have hw : w.length = n := buildInputLength x y
    have hpair₀ (i : Fin (k+1)) : buildVal gs w (a i) = (x i && y i) :=
      hpair x y i i.isLt
    have hpair₁ (i : Fin (k+1)) : buildVal (gs ++ ext) w (a i) = (x i && y i) := by
      rw [buildValOld gs ext w (a i) hw (ha i), hpair₀]
    change buildVal ((gs ++ ext) ++ ext') w p = decide (∀ i, x i = true ∧ y i = true) ∧
      buildVal ((gs ++ ext) ++ ext') w q = decide (∃ i, x i = true ∧ y i = true)
    constructor
    · rw [buildValOld (gs ++ ext) ext' w p hw hp]
      apply Bool.eq_iff_iff.2
      simpa only [decide_eq_true_eq, hpair₀, Bool.and_eq_true] using hAND w hw
    · apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq]
      have hqval := hOR w hw
      simp only [hpair₁, Bool.eq_false_iff, Bool.and_eq_true] at hqval
      simpa only [ne_eq, Classical.not_not, Bool.and_eq_true] using
        (not_congr hqval).trans Classical.not_forall_not
  · unfold PEqualNP.NotBracket.notCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro g hg
    rcases (hgood'.1 g hg).1 with h | h <;> simp [h]
  · change ((gs ++ ext) ++ ext').length = 3*(k+1)-2
    simp only [List.length_append, hlen, hext, hext']
    omega

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket (notCount)

lemma tapBound {α : Type*} [Fintype α] [DecidableEq α] {m : Nat}
    (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (2*m+2) C) (hN : notCount C ≤ 1)
    (d : Bool) (x y : α → Fin m → Bool)
    (hx : ∀ a a' j, x a j ≠ d → x a' j ≠ d → a = a')
    (hy : ∀ a a' j, y a j ≠ d → y a' j ≠ d → a = a')
    (p : Fin (2*m+2+C.size))
    (hbase : (C.wires (inputBlock (fun _ : Fin m => d) (fun _ => d))).getD p.val false = d)
    (hflip : ∀ a, (C.wires (inputBlock (x a) (y a))).getD p.val false ≠ d) :
    Fintype.card α ≤ 1 + (C.gates.filter (isBranch d)).length := by
  let b := inputBlock (fun _ : Fin m => d) (fun _ => d)
  let alt := fun a => inputBlock (x a) (y a)
  let F := eventSet C b alt d
  have hb : b.length = 2*m+2 := inputLength _ _
  have ha : ∀ a, (alt a).length = 2*m+2 := fun _ => inputLength _ _
  have hraw : ∀ i < 2*m+2, (F i).card ≤ 1 := by
    intro i hi
    apply Finset.card_le_one_iff.mpr
    intro a a' h₁ h₂
    simp only [F, eventSet, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    apply inputUnique d x y hx hy a a' i
    · rw [← wire_input C b i (by rw [hb]; exact hi)]
      exact h₁.1
    · rw [← wire_input C (alt a) i (by rw [ha]; exact hi)]
      exact h₁.2
    · rw [← wire_input C (alt a') i (by rw [ha]; exact hi)]
      exact h₂.2
  have hd : ∀ (j : Nat) (hj : j < C.gates.length), ∃ D : Finset Nat,
      (∀ i ∈ D, i < 2*m+2+j) ∧
        D.card ≤ 1 + (if isBranch d C.gates[j] then 1 else 0) ∧
        F (2*m+2+j) ⊆ D.biUnion F := by
    have hdir := inputDirection d x y
    intro j hj
    have h := eventDependencies C hF hR hN b alt d hb ha hdir j hj
    simpa only [gateAt, List.getD_eq_getElem _ _ hj] using h
  have hfront := frontierBound F (2*m+2) C.gates (isBranch d) hraw hd
    C.gates.length (le_refl _) {p.val} (fun i hi => by
      rw [Finset.mem_singleton] at hi
      subst i
      exact p.isLt)
  have hfull : F p.val = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbase, hflip a⟩
  simpa only [Finset.singleton_biUnion, Finset.card_singleton, List.take_length, hfull,
    Finset.card_univ] using hfront

lemma tapAndBound {m : Nat} (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (2*m+2) C)
    (hN : notCount C ≤ 1) (p : Fin (2*m+2+C.size))
    (hp : ∀ x y : Fin m → Bool, (C.wires (inputBlock x y)).getD p.val false =
      decide (∀ i, x i = true ∧ y i = true)) :
    2*m-1 ≤ (C.gates.filter (isBranch true)).length := by
  have hc := tapBound C hF hR hN true (oneMiss false) (oneMiss true)
    (oneMissUnique false) (oneMissUnique true) p (by rw [hp]; simp) (fun a => by
      rw [hp]
      simp [oneMissWitness a])
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
  omega

lemma tapOrBound {m : Nat} (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack (2*m+2) C)
    (hN : notCount C ≤ 1) (q : Fin (2*m+2+C.size))
    (hq : ∀ x y : Fin m → Bool, (C.wires (inputBlock x y)).getD q.val false =
      decide (∃ i, x i = true ∧ y i = true)) :
    m-1 ≤ (C.gates.filter (isBranch false)).length := by
  have hc := tapBound C hF hR hN false oneHit oneHit oneHitUnique oneHitUnique q
    (by rw [hq]; simp) (fun a => by
      rw [hq]
      have h : ∃ i, oneHit a i = true ∧ oneHit a i = true := ⟨a, by simp [oneHit]⟩
      rw [decide_eq_true h]
      decide)
  simp only [Fintype.card_fin] at hc
  omega

lemma gateBudget (gs : List Gate) :
    (gs.filter (isBranch true)).length + (gs.filter (isBranch false)).length +
        (gs.filter (fun g => @decide (g.op = GateOp.not)
          (lineDegreeGateOpDecEq g.op .not))).length ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      rcases g with ⟨op, ins⟩
      cases op <;> by_cases hs : ins.length = 2 <;>
        simp [isBranch, hs] at * <;> omega

end PEqualNP.Outside.L_lib_1552

theorem PEqualNP.Outside.L_lib_1552 :
∀ m : Nat, 2 ≤ m →
  let realizes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*m+2) C ∧
    ∃ p q : Fin (2*m+2+C.size), ∀ x y : Fin m → Bool,
      let z := C.wires (List.ofFn x ++ List.ofFn y ++ [false,true])
      z.getD p.val false = decide (∀ i, x i = true ∧ y i = true) ∧
      z.getD q.val false = decide (∃ i, x i = true ∧ y i = true)
  let nAnd := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .and => g.inputs.length == 2
      | _ => false)).length
  let nOr := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    (C.gates.filter (fun g => match g.op with
      | .or => g.inputs.length == 2
      | _ => false)).length
  (∃ C, realizes C ∧ PEqualNP.NotBracket.notCount C = 0 ∧ C.size = 3*m-2) ∧
  ∀ C, realizes C → PEqualNP.NotBracket.notCount C ≤ 1 →
    2*m-1 ≤ nAnd C ∧ m-1 ≤ nOr C ∧
    3*m-2 + PEqualNP.NotBracket.notCount C ≤ C.size := by
  intro m hm
  constructor
  · exact PEqualNP.Outside.L_lib_1552.construction m hm
  · intro C hreal hN
    obtain ⟨hF, hR, p, q, hw⟩ := hreal
    have hA := PEqualNP.Outside.L_lib_1552.tapAndBound C hF hR hN p (fun x y => (hw x y).1)
    have hO := PEqualNP.Outside.L_lib_1552.tapOrBound C hF hR hN q (fun x y => (hw x y).2)
    have hB := PEqualNP.Outside.L_lib_1552.gateBudget C.gates
    change _ + _ + PEqualNP.NotBracket.notCount C ≤ C.size at hB
    refine ⟨hA, hO, ?_⟩
    omega
