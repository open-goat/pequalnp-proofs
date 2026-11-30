import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3414

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def applyGate (values : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => values.getD i false)

private def run (gates : List Gate) (values : List Bool) : List Bool :=
  gates.foldl (fun current g => current ++ [applyGate current g]) values

private theorem run_append (a b : List Gate) (xs : List Bool) :
    run (a ++ b) xs = run b (run a xs) := by
  simp [run, List.foldl_append]

private theorem run_push (gates : List Gate) (g : Gate) (xs : List Bool) :
    run (gates ++ [g]) xs = run gates xs ++ [applyGate (run gates xs) g] := by
  rw [run_append]
  rfl

private theorem run_length (gates : List Gate) (xs : List Bool) :
    (run gates xs).length = xs.length + gates.length := by
  induction gates generalizing xs with
  | nil => simp [run]
  | cons g tail ih =>
    change (run tail (xs ++ [applyGate xs g])).length = _
    rw [ih]
    simp
    omega

private theorem getD_append_before (a b : List Bool) {i : ℕ} (h : i < a.length) :
    (a ++ b).getD i false = a.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

private theorem run_preserve (a b : List Gate) (xs : List Bool) {i : ℕ}
    (h : i < xs.length + a.length) :
    (run (a ++ b) xs).getD i false = (run a xs).getD i false := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton tail g ih =>
    rw [← List.append_assoc, run_push, getD_append_before, ih]
    rw [run_length]
    simp
    omega

private theorem run_get_new (a : List Gate) (g : Gate) (xs : List Bool) :
    (run (a ++ [g]) xs).getD (xs.length + a.length) false = applyGate (run a xs) g := by
  rw [run_push, ← run_length a xs]
  simp [List.getD]

private def represents {n : ℕ} (gs : List Gate) (f : (Fin n → Bool) → Bool) : Prop :=
  (∃ b, ∀ x, f x = b) ∨
  ∃ i < n + gs.length, ∀ x, f x = (run gs (List.ofFn x)).getD i false

private theorem represents_append {n : ℕ} {gs : List Gate} (g : Gate)
    {f : (Fin n → Bool) → Bool} (h : represents gs f) :
    represents (gs ++ [g]) f := by
  rcases h with h | ⟨i, hi, heq⟩
  · exact Or.inl h
  · right
    refine ⟨i, by simp; omega, fun x => ?_⟩
    rw [heq, run_preserve]
    simpa using hi

private def basis (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
  g.inputs.length ≤ 2

private theorem appendGateRep {n : ℕ} (gs : List Gate) (g : Gate) :
    represents (gs ++ [g]) fun x : Fin n → Bool =>
      applyGate (run gs (List.ofFn x)) g := by
  right
  refine ⟨n + gs.length, by simp, fun x => ?_⟩
  simpa using (run_get_new gs g (List.ofFn x)).symm

private theorem andExtend {n : ℕ} (gs : List Gate) (f g : (Fin n → Bool) → Bool)
    (hf : represents gs f) (hg : represents gs g) :
    represents gs (fun x => f x && g x) ∨
      ∃ gate, basis gate ∧ represents (gs ++ [gate]) (fun x => f x && g x) := by
  rcases hf with ⟨b, hb⟩ | ⟨i, hi, heq⟩
  · cases b
    · exact Or.inl (Or.inl ⟨false, fun x => by simp [hb x]⟩)
    · exact Or.inl (by simpa only [hb, Bool.true_and] using hg)
  · rcases hg with ⟨b, hb⟩ | ⟨j, hj, heq'⟩
    · cases b
      · exact Or.inl (Or.inl ⟨false, fun x => by simp [hb x]⟩)
      · exact Or.inl (Or.inr ⟨i, hi, fun x => by simp [hb x, heq x]⟩)
    · right
      refine ⟨⟨.and, [i, j]⟩, by simp [basis], ?_⟩
      have h := appendGateRep (n := n) gs ⟨.and, [i, j]⟩
      simpa only [applyGate, List.map_cons, List.map_nil, GateOp.eval, List.all_cons,
        List.all_nil, id_eq, Bool.and_true, heq, heq'] using h

private theorem orExtend {n : ℕ} (gs : List Gate) (f g : (Fin n → Bool) → Bool)
    (hf : represents gs f) (hg : represents gs g) :
    represents gs (fun x => f x || g x) ∨
      ∃ gate, basis gate ∧ represents (gs ++ [gate]) (fun x => f x || g x) := by
  rcases hf with ⟨b, hb⟩ | ⟨i, hi, heq⟩
  · cases b
    · exact Or.inl (by simpa only [hb, Bool.false_or] using hg)
    · exact Or.inl (Or.inl ⟨true, fun x => by simp [hb x]⟩)
  · rcases hg with ⟨b, hb⟩ | ⟨j, hj, heq'⟩
    · cases b
      · exact Or.inl (Or.inr ⟨i, hi, fun x => by simp [hb x, heq x]⟩)
      · exact Or.inl (Or.inl ⟨true, fun x => by simp [hb x]⟩)
    · right
      refine ⟨⟨.or, [i, j]⟩, by simp [basis], ?_⟩
      have h := appendGateRep (n := n) gs ⟨.or, [i, j]⟩
      simpa only [applyGate, List.map_cons, List.map_nil, GateOp.eval, List.any_cons,
        List.any_nil, id_eq, Bool.or_false, heq, heq'] using h

private theorem notExtend {n : ℕ} (gs : List Gate) (f : (Fin n → Bool) → Bool)
    (hf : represents gs f) :
    represents gs (fun x => !(f x)) ∨
      ∃ gate, basis gate ∧ represents (gs ++ [gate]) (fun x => !(f x)) := by
  rcases hf with ⟨b, hb⟩ | ⟨i, hi, heq⟩
  · exact Or.inl (Or.inl ⟨!b, fun x => by simp [hb x]⟩)
  · right
    refine ⟨⟨.not, [i]⟩, by simp [basis], ?_⟩
    have h := appendGateRep (n := n) gs ⟨.not, [i]⟩
    simpa only [applyGate, List.map_cons, List.map_nil, GateOp.eval, List.headD_cons,
      heq] using h


private def gateFun {n : ℕ} (f : ℕ → (Fin n → Bool) → Bool) (g : Gate) :
    (Fin n → Bool) → Bool :=
  fun x => g.op.eval (g.inputs.map fun i => f i x)


private theorem gateAndOne {n : ℕ} (f : ℕ → (Fin n → Bool) → Bool) (i : ℕ) :
    gateFun f ⟨.and, [i]⟩ = f i := by
  funext x
  simp [gateFun, GateOp.eval]

private theorem gateOrOne {n : ℕ} (f : ℕ → (Fin n → Bool) → Bool) (i : ℕ) :
    gateFun f ⟨.or, [i]⟩ = f i := by
  funext x
  simp [gateFun, GateOp.eval]

private theorem gateAndTwo {n : ℕ} (f : ℕ → (Fin n → Bool) → Bool) (i j : ℕ) :
    gateFun f ⟨.and, [i, j]⟩ = fun x => f i x && f j x := by
  funext x
  simp [gateFun, GateOp.eval]

private theorem gateOrTwo {n : ℕ} (f : ℕ → (Fin n → Bool) → Bool) (i j : ℕ) :
    gateFun f ⟨.or, [i, j]⟩ = fun x => f i x || f j x := by
  funext x
  simp [gateFun, GateOp.eval]

private theorem gateNotOne {n : ℕ} (f : ℕ → (Fin n → Bool) → Bool) (i : ℕ) :
    gateFun f ⟨.not, [i]⟩ = fun x => !(f i x) := by
  funext x
  rfl

private def hasExtension {n : ℕ} (gs : List Gate) (f : (Fin n → Bool) → Bool) : Prop :=
  represents gs f ∨ ∃ gate, basis gate ∧ represents (gs ++ [gate]) f

private theorem constantRep {n : ℕ} (gs : List Gate) (b : Bool) :
    represents gs (fun _ : Fin n → Bool => b) :=
  Or.inl ⟨b, fun _ => rfl⟩

private theorem applyGateExtend {n : ℕ} (gs : List Gate) (g : Gate)
    (f : ℕ → (Fin n → Bool) → Bool) (hb : basis g)
    (hn : g.op = .not → g.inputs.length = 1)
    (hr : ∀ i ∈ g.inputs, represents gs (f i)) :
    hasExtension gs (gateFun f g) := by
  rcases g with ⟨op, is⟩
  obtain ⟨hop, hlen⟩ := hb
  change is.length ≤ 2 at hlen
  rcases hop with ho | ho | ho
  · change op = .and at ho
    subst op
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩
    · exact Or.inl (constantRep gs true)
    · exact Or.inl (by simpa only [gateAndOne] using hr i (by simp))
    · simpa only [gateAndTwo, hasExtension] using
        andExtend gs (f i) (f j) (hr i (by simp)) (hr j (by simp))
    · simp at hlen
  · change op = .or at ho
    subst op
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩
    · exact Or.inl (constantRep gs false)
    · exact Or.inl (by simpa only [gateOrOne] using hr i (by simp))
    · simpa only [gateOrTwo, hasExtension] using
        orExtend gs (f i) (f j) (hr i (by simp)) (hr j (by simp))
    · simp at hlen
  · change op = .not at ho
    subst op
    have one : is.length = 1 := hn rfl
    rcases is with _ | ⟨i, _ | ⟨j, tail⟩⟩
    · simp at one
    · simpa only [gateNotOne, hasExtension] using
        notExtend gs (f i) (hr i (by simp))
    · simp at one

private theorem constantOperandRep {n : ℕ} (gs : List Gate) (g : Gate)
    (f : ℕ → (Fin n → Bool) → Bool) (hb : basis g)
    (hn : g.op = .not → g.inputs.length = 1)
    (hr : ∀ i ∈ g.inputs, represents gs (f i))
    (w : ℕ) (hw : w ∈ g.inputs) (c : Bool) (hc : ∀ x, f w x = c) :
    represents gs (gateFun f g) := by
  rcases g with ⟨op, is⟩
  obtain ⟨hop, hlen⟩ := hb
  change is.length ≤ 2 at hlen
  rcases hop with ho | ho | ho
  · change op = .and at ho
    subst op
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩
    · simp at hw
    · simpa only [gateAndOne] using hr i (by simp)
    · change w ∈ [i, j] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases c
      · exact Or.inl ⟨false, by simp [gateFun, GateOp.eval, hc]⟩
      · simpa only [gateAndTwo, hc, Bool.true_and] using hr j (by simp)
      · exact Or.inl ⟨false, by simp [gateFun, GateOp.eval, hc]⟩
      · simpa only [gateAndTwo, hc, Bool.and_true] using hr i (by simp)
    · simp at hlen
  · change op = .or at ho
    subst op
    rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨k, tail⟩⟩⟩
    · simp at hw
    · simpa only [gateOrOne] using hr i (by simp)
    · change w ∈ [i, j] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases c
      · simpa only [gateOrTwo, hc, Bool.false_or] using hr j (by simp)
      · exact Or.inl ⟨true, by simp [gateFun, GateOp.eval, hc]⟩
      · simpa only [gateOrTwo, hc, Bool.or_false] using hr i (by simp)
      · exact Or.inl ⟨true, by simp [gateFun, GateOp.eval, hc]⟩
    · simp at hlen
  · change op = .not at ho
    subst op
    have one : is.length = 1 := hn rfl
    rcases is with _ | ⟨i, _ | ⟨j, tail⟩⟩
    · simp at one
    · change w ∈ [i] at hw
      simp only [List.mem_singleton] at hw
      subst w
      exact Or.inl ⟨!c, by simp [gateFun, GateOp.eval, hc]⟩
    · simp at one

private def foldRead {n : ℕ} (C : Circuit) (restrict : (Fin n → Bool) → Fin n → Bool)
    (w : ℕ) (x : Fin n → Bool) : Bool :=
  (run C.gates (List.ofFn (restrict x))).getD w false

private def readBefore {n : ℕ} (C : Circuit) (restrict : (Fin n → Bool) → Fin n → Bool)
    (j w : ℕ) : (Fin n → Bool) → Bool :=
  if w < n + j then foldRead C restrict w else fun _ => false

private theorem readBefore_prefix {n : ℕ} (C : Circuit)
    (restrict : (Fin n → Bool) → Fin n → Bool) (j w : ℕ) (hj : j ≤ C.size) (x : Fin n → Bool) :
    readBefore C restrict j w x = (run (C.gates.take j) (List.ofFn (restrict x))).getD w false := by
  have hlen : (C.gates.take j).length = j := by
    simp [List.length_take, min_eq_left (show j ≤ C.gates.length from hj)]
  have full := List.take_append_drop j C.gates
  by_cases hw : w < n + j
  · simp only [readBefore, ite_eq_left hw, foldRead]
    rw (occs := .pos [1]) [← full]
    apply run_preserve
    simpa [hlen] using hw
  · simp only [readBefore, ite_eq_right hw]
    have h : (run (C.gates.take j) (List.ofFn (restrict x))).length ≤ w := by
      rw [run_length, List.length_ofFn, hlen]
      omega
    simp [List.getD, List.getElem?_eq_none h]

private theorem run_at_gate {n : ℕ} (C : Circuit) (restrict : (Fin n → Bool) → Fin n → Bool)
    (j : Fin C.size) :
    foldRead C restrict (n + j.val) = gateFun (readBefore C restrict j.val) (C.gates.get j) := by
  funext x
  change (run C.gates (List.ofFn (restrict x))).getD (n + j.val) false = _
  have hlen : (C.gates.take j.val).length = j.val := by
    simp [List.length_take, min_eq_left (show j.val ≤ C.gates.length from Nat.le_of_lt j.isLt)]
  have hx : j.val < C.gates.length := j.isLt
  have hp : C.gates.take (j.val + 1) = C.gates.take j.val ++ [C.gates.get j] := by
    rw [List.take_succ_eq_append_getElem hx]
    rfl
  have he : (List.ofFn (restrict x)).length + (C.gates.take j.val).length = n + j.val := by
    simp [hlen]
  have he' : n + j.val < (List.ofFn (restrict x)).length + (C.gates.take (j.val + 1)).length := by
    rw [hp]
    simp [hlen]
  have hpres := run_preserve (C.gates.take (j.val + 1)) (C.gates.drop (j.val + 1))
    (List.ofFn (restrict x)) he'
  rw [List.take_append_drop] at hpres
  rw [hpres, hp, ← he, run_get_new]
  simp only [gateFun, applyGate]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact (readBefore_prefix C restrict j.val i (Nat.le_of_lt j.isLt) x).symm

private theorem repReadBefore {n : ℕ} {C : Circuit}
    {restrict : (Fin n → Bool) → Fin n → Bool} {j : ℕ} {gs : List Gate} {w : ℕ}
    (h : w < n + j → represents gs (foldRead C restrict w)) :
    represents gs (readBefore C restrict j w) := by
  by_cases hw : w < n + j
  · simpa only [readBefore, ite_eq_left hw] using h hw
  · simpa only [readBefore, ite_eq_right hw] using constantRep (n := n) gs false

private theorem constantReadBefore {n : ℕ} {C : Circuit}
    {restrict : (Fin n → Bool) → Fin n → Bool} {j w : ℕ}
    (h : ∃ c, ∀ x, foldRead C restrict w x = c) :
    ∃ c, ∀ x, readBefore C restrict j w x = c := by
  by_cases hw : w < n + j
  · simpa only [readBefore, ite_eq_left hw] using h
  · exact ⟨false, fun x => by simp [readBefore, hw]⟩

private theorem cardPrefix_next {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (S.filter fun i => i.val < j.val + 1).card =
      (S.filter fun i => i.val < j.val).card + (if j ∈ S then 1 else 0) := by
  classical
  by_cases hj : j ∈ S
  · have he : (S.filter fun i => i.val < j.val + 1) = insert j (S.filter fun i => i.val < j.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hi, h⟩
        by_cases e : i = j
        · exact Or.inl e
        · exact Or.inr ⟨hi, by
            have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
            omega⟩
      · rintro (rfl | ⟨hi, h⟩)
        · exact ⟨hj, by omega⟩
        · exact ⟨hi, by omega⟩
    rw [he, Finset.card_insert_of_notMem (by simp), ite_eq_left hj]
  · have he : (S.filter fun i => i.val < j.val + 1) = S.filter fun i => i.val < j.val := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, h⟩
        refine ⟨hi, ?_⟩
        have ne : i.val ≠ j.val := fun h => hj (Fin.ext h ▸ hi)
        omega
      · rintro ⟨hi, h⟩
        exact ⟨hi, by omega⟩
    rw [he, ite_eq_right hj, Nat.add_zero]

private theorem sweep {n : ℕ} (C : Circuit) (restrict : (Fin n → Bool) → Fin n → Bool)
    (K P : Finset (Fin C.size)) (hk : Disjoint K P) (hBasis : FanInTwo C)
    (hNot : ∀ g ∈ C.gates, g.op = .not → g.inputs.length = 1)
    (hInput : ∀ w < n, represents [] (foldRead C restrict w))
    (hK : ∀ j ∈ K,
      (∃ c, ∀ x, foldRead C restrict (n + j.val) x = c) ∨
      (∃ w ∈ (C.gates.get j).inputs, ∃ c, ∀ x, foldRead C restrict w x = c) ∨
      ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧
        ∀ x, foldRead C restrict (n + j.val) x = foldRead C restrict w x)
    (hP : ∀ p ∈ P, ∀ k : Fin C.size, n + p.val ∈ (C.gates.get k).inputs →
      k ∈ P ∨ (k ∈ K ∧
        ((∃ c, ∀ x, foldRead C restrict (n + k.val) x = c) ∨
        ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧
          (w < n ∨ ∀ q ∈ P, w ≠ n + q.val) ∧
          ∀ x, foldRead C restrict (n + k.val) x = foldRead C restrict w x))) :
    ∀ j ≤ C.size, ∃ gs : List Gate, (∀ g ∈ gs, basis g) ∧
      gs.length + (K.filter fun i => i.val < j).card + (P.filter fun i => i.val < j).card ≤ j ∧
      ∀ w < n + j, (∀ p ∈ P, w ≠ n + p.val) → represents gs (foldRead C restrict w) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨[], by simp, by simp, ?_⟩
    intro w hw _
    exact hInput w (by simpa using hw)
  | succ j ih =>
    intro hj
    let i : Fin C.size := ⟨j, by omega⟩
    obtain ⟨gs, gsBasis, gsCost, gsRep⟩ := ih (by omega)
    have countK := cardPrefix_next K i
    have countP := cardPrefix_next P i
    change (K.filter fun t => t.val < j + 1).card =
      (K.filter fun t => t.val < j).card + (if i ∈ K then 1 else 0) at countK
    change (P.filter fun t => t.val < j + 1).card =
      (P.filter fun t => t.val < j).card + (if i ∈ P then 1 else 0) at countP
    have gl : C.gates.get i ∈ C.gates := List.get_mem ..
    by_cases hip : i ∈ P
    · have hik : i ∉ K := fun h => Finset.disjoint_left.mp hk h hip
      refine ⟨gs, gsBasis, ?_, ?_⟩
      · rw [countK, countP, ite_eq_right hik, ite_eq_left hip]
        omega
      · intro w hw hLive
        have ne : w ≠ n + j := hLive i hip
        exact gsRep w (by omega) hLive
    have gateBasis : basis (C.gates.get i) := hBasis _ gl
    have hnot : (C.gates.get i).op = .not → (C.gates.get i).inputs.length = 1 := hNot _ gl
    have readsLive (noneDead : ∀ p ∈ P, n + p.val ∉ (C.gates.get i).inputs)
        (w : ℕ) (hw : w ∈ (C.gates.get i).inputs) :
        represents gs (readBefore C restrict j w) := by
      apply repReadBefore
      intro hlt
      apply gsRep w hlt
      intro p hp he
      exact noneDead p hp (he ▸ hw)
    have nextRep (hik : i ∈ K) : represents gs (foldRead C restrict (n + j)) := by
      by_cases hDeadRead : ∃ p ∈ P, n + p.val ∈ (C.gates.get i).inputs
      · obtain ⟨p, hp, hread⟩ := hDeadRead
        rcases hP p hp i hread with h | ⟨_, constant | ⟨w, _, hw, _, live, he⟩⟩
        · exact False.elim (hip h)
        · exact Or.inl constant
        · have eq : foldRead C restrict (n + j) = foldRead C restrict w := funext he
          rw [eq]
          exact gsRep w hw (by
            intro q hq hc
            rcases live with h | h
            · omega
            · exact h q hq hc)
      · have noneDead : ∀ p ∈ P, n + p.val ∉ (C.gates.get i).inputs :=
          fun p hp hin => hDeadRead ⟨p, hp, hin⟩
        rcases hK i hik with constant | ⟨w, hw, c, hc⟩ | ⟨w, hw, hlt, he⟩
        · exact Or.inl constant
        · rw [run_at_gate C restrict i]
          obtain ⟨d, hd⟩ := constantReadBefore (j := j) ⟨c, hc⟩
          exact constantOperandRep gs _ _ gateBasis hnot (readsLive noneDead) w hw d hd
        · have eq : foldRead C restrict (n + j) = foldRead C restrict w := funext he
          rw [eq]
          exact gsRep w hlt (fun p hp hc => noneDead p hp (hc ▸ hw))
    have stay (h : represents gs (foldRead C restrict (n + j))) :
        ∀ w < n + (j + 1), (∀ p ∈ P, w ≠ n + p.val) → represents gs (foldRead C restrict w) := by
      intro w hw hLive
      by_cases he : w = n + j
      · simpa [he] using h
      · exact gsRep w (by omega) hLive
    by_cases hik : i ∈ K
    · refine ⟨gs, gsBasis, ?_, stay (nextRep hik)⟩
      rw [countK, countP, ite_eq_left hik, ite_eq_right hip]
      omega
    · have noneDead : ∀ p ∈ P, n + p.val ∉ (C.gates.get i).inputs := by
        intro p hp hread
        rcases hP p hp i hread with h | ⟨h, _⟩
        · exact hip h
        · exact hik h
      have hExt : hasExtension gs (foldRead C restrict (n + j)) := by
        rw [run_at_gate C restrict i]
        exact applyGateExtend gs _ _ gateBasis hnot (readsLive noneDead)
      rcases hExt with h | ⟨g, hg, h⟩
      · refine ⟨gs, gsBasis, ?_, stay h⟩
        rw [countK, countP, ite_eq_right hik, ite_eq_right hip]
        omega
      · refine ⟨gs ++ [g], ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_append.mp hr with hr | hr
          · exact gsBasis r hr
          · simpa using (show r = g from List.mem_singleton.mp hr) ▸ hg
        · rw [countK, countP, ite_eq_right hik, ite_eq_right hip]
          simp
          omega
        · intro w hw hLive
          by_cases he : w = n + j
          · simpa [he] using h
          · exact represents_append g (gsRep w (by omega) hLive)

private theorem finishes {n : ℕ} (C : Circuit) (v : Fin n) (b : Bool)
    (K P : Finset (Fin C.size)) (hk : Disjoint K P) (hBasis : FanInTwo C)
    (hNot : ∀ g ∈ C.gates, g.op = .not → g.inputs.length = 1)
    (hFalse : ∃ y : Fin n → Bool, foldRead C (fun x => Function.update x v b) C.output y = false)
    (hK : ∀ j ∈ K,
      (∃ c, ∀ x, foldRead C (fun x => Function.update x v b) (n + j.val) x = c) ∨
      (∃ w ∈ (C.gates.get j).inputs, ∃ c, ∀ x,
        foldRead C (fun x => Function.update x v b) w x = c) ∨
      ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x,
        foldRead C (fun x => Function.update x v b) (n + j.val) x =
        foldRead C (fun x => Function.update x v b) w x)
    (hP : ∀ p ∈ P, n + p.val ≠ C.output ∧
      ∀ k : Fin C.size, n + p.val ∈ (C.gates.get k).inputs →
        k ∈ P ∨ (k ∈ K ∧
        ((∃ c, ∀ x, foldRead C (fun x => Function.update x v b) (n + k.val) x = c) ∨
        ∃ w ∈ (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧
          (w < n ∨ ∀ q ∈ P, w ≠ n + q.val) ∧ ∀ x,
            foldRead C (fun x => Function.update x v b) (n + k.val) x =
            foldRead C (fun x => Function.update x v b) w x))) :
    ∃ D : Circuit, FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn x) =
        foldRead C (fun x => Function.update x v b) C.output x := by
  let restrict (x : Fin n → Bool) := Function.update x v b
  have inputs (w : ℕ) (hw : w < n) : represents [] (foldRead C restrict w) := by
    let i : Fin n := ⟨w, hw⟩
    have read (x : Fin n → Bool) : foldRead C restrict w x = restrict x i := by
      have h := run_preserve [] C.gates (List.ofFn (restrict x)) (i := w) (by simpa using hw)
      simp only [List.nil_append, run, List.foldl_nil] at h
      rw [foldRead]
      change (run C.gates (List.ofFn (restrict x))).getD w false = restrict x i
      change (run C.gates (List.ofFn (restrict x))).getD w false =
        (List.ofFn (restrict x)).getD w false at h
      rw [h]
      simp [List.getD, hw, i]
    by_cases hi : i = v
    · left
      refine ⟨b, fun x => ?_⟩
      rw [read, hi]
      simp [restrict]
    · right
      refine ⟨w, by simpa using hw, fun x => ?_⟩
      rw [read]
      simp [restrict, Function.update_of_ne hi, run, List.getD, hw, i]
  obtain ⟨gs, gsBasis, gsCost, gsRep⟩ :=
    sweep C restrict K P hk hBasis hNot inputs hK (fun p hp => (hP p hp).2) C.size (by omega)
  have count (S : Finset (Fin C.size)) :
      S.filter (fun i => i.val < C.size) = S := by
    ext i
    simp
  rw [count K, count P] at gsCost
  have outputRep : represents gs (foldRead C restrict C.output) := by
    by_cases ho : C.output < n + C.size
    · exact gsRep C.output ho (fun p hp h => (hP p hp).1 h.symm)
    · left
      refine ⟨false, fun x => ?_⟩
      have h : (run C.gates (List.ofFn (restrict x))).length ≤ C.output := by
        rw [run_length, List.length_ofFn]
        exact Nat.le_of_not_gt ho
      simp [foldRead, List.getD, List.getElem?_eq_none h]
  rcases outputRep with ⟨c, hc⟩ | ⟨i, _, hi⟩
  · obtain ⟨x, hx⟩ := hFalse
    have cfalse : c = false := (hc x).symm.trans hx
    refine ⟨⟨gs, n + gs.length⟩, gsBasis, gsCost, fun y => ?_⟩
    have h : (run gs (List.ofFn y)).length ≤ n + gs.length := by simp [run_length]
    change (run gs (List.ofFn y)).getD (n + gs.length) false = _
    rw [hc y, cfalse]
    simp [List.getD, List.getElem?_eq_none h]
  · exact ⟨⟨gs, i⟩, gsBasis, gsCost, fun x => (hi x).symm⟩
end PEqualNP.Outside.L_lib_3414

open PEqualNP.Outside.L_lib_3414 in
theorem PEqualNP.Outside.L_lib_3414 :
    (∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (v : Fin n) (b : Bool) (K P : Finset (Fin
    C.gates.length)), PEqualNP.MetaComplexity.FanInTwo C → (∀ g ∈ C.gates, g.op =
    PEqualNP.CircuitLowerBounds.GateOp.not → g.inputs.length = 1) → (∃ y : Fin n → Bool, C.eval
    (List.ofFn (Function.update y v b)) = false) → Disjoint K P → (∀ j ∈ K, (∃ c : Bool, ∀ x : Fin n →
    Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = c) ∨ (∃ w ∈
    (C.gates.get j).inputs, ∃ c : Bool, ∀ x : Fin n → Bool, (C.wires (List.ofFn (Function.update x v
    b))).getD w false = c) ∨ ∃ w ∈ (C.gates.get j).inputs, w < n + j.val ∧ ∀ x : Fin n → Bool,
    (C.wires (List.ofFn (Function.update x v b))).getD (n + j.val) false = (C.wires (List.ofFn
    (Function.update x v b))).getD w false) → (∀ p ∈ P, n + p.val ≠ C.output ∧ ∀ k : Fin
    C.gates.length, n + p.val ∈ (C.gates.get k).inputs → k ∈ P ∨ (k ∈ K ∧ ((∃ c : Bool, ∀ x : Fin n →
    Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = c) ∨ ∃ w ∈
    (C.gates.get k).inputs, w < n + k.val ∧ w ≠ n + p.val ∧ (w < n ∨ ∀ q ∈ P, w ≠ n + q.val) ∧ ∀ x :
    Fin n → Bool, (C.wires (List.ofFn (Function.update x v b))).getD (n + k.val) false = (C.wires
    (List.ofFn (Function.update x v b))).getD w false))) → ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo D ∧ D.size + K.card + P.card ≤ C.size ∧ ∀ x : Fin n → Bool,
    D.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x v b))) := by
  intro n C v b K P hBasis hNot hFalse hk hK hP
  exact finishes C v b K P hk hBasis hNot hFalse hK hP
