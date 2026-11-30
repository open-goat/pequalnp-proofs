import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114904

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def hcsStep (l : List Bool) (g : Gate) : List Bool :=
  l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]

private def hcsBits (u : Nat) (i : Fin 7) : Bool := u.testBit i

private theorem hcsKeep (a : List Bool) (v : Bool) (j : Nat) (hne : j ≠ a.length) :
    (a ++ [v]).getD j false = a.getD j false := by
  by_cases h : j < a.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]
  · have h₁ : a.length + 1 ≤ j := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa using h₁), List.getElem?_eq_none (by omega)]

private def hcsMoves {m : Nat} (W : List (BitVec m)) : List (BitVec m) :=
  ((W.flatMap fun a => (~~~a) :: W.flatMap (fun b => [a &&& b, a ||| b])).eraseDups).filter
    (fun c => !W.contains c)

private def hcsCan {m : Nat} (t : BitVec m) : Nat → List (BitVec m) → Bool
  | 0, W => W.contains t
  | d + 1, W => W.contains t || (hcsMoves W).any (fun c => hcsCan t d (c :: W))

private theorem hcsCanStep {m : Nat} (t : BitVec m) (d : Nat) (W : List (BitVec m)) :
    hcsCan t d W = true → hcsCan t (d + 1) W = true := by
  induction d generalizing W with
  | zero =>
    intro h
    simp only [hcsCan, Bool.or_eq_true] at *
    exact Or.inl h
  | succ d ih =>
    intro h
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨c, hc, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, ih _ h⟩

private theorem hcsCanLe {m : Nat} (t : BitVec m) (W : List (BitVec m)) {i j : Nat}
    (hi : i ≤ j) (h : hcsCan t i W = true) : hcsCan t j W = true := by
  induction hi with
  | refl => exact h
  | step h ih => exact hcsCanStep t _ _ ih

private def hcsModels {m : Nat} (W : List (BitVec m)) (a : Fin m → List Bool) : Prop :=
  ∀ j : Nat, ∃ v ∈ W, ∀ r : Fin m, v.getLsbD r = (a r).getD j false

private def hcsMade {m : Nat} (W : List (BitVec m)) (v : BitVec m) : Prop :=
  v ∈ W ∨ (∃ x ∈ W, v = ~~~x) ∨ ∃ x ∈ W, ∃ y ∈ W, v = x &&& y ∨ v = x ||| y

private theorem hcsMadeMove {m : Nat} (W : List (BitVec m)) (v : BitVec m)
    (made : hcsMade W v) (notmem : v ∉ W) : v ∈ hcsMoves W := by
  simp only [hcsMoves, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨?_, notmem⟩
  rcases made with hm | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact False.elim (notmem hm)
  · exact ⟨x, hx, Or.inl rfl⟩
  · exact ⟨x, hx, Or.inr ⟨y, hy, hv⟩⟩

private theorem hcsMoveMade {m : Nat} (W : List (BitVec m)) (v : BitVec m)
    (h : v ∈ hcsMoves W) : hcsMade W v := by
  simp only [hcsMoves, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at h
  obtain ⟨x, hx, hh⟩ := h.1
  rcases hh with hh | ⟨y, hy, hv⟩
  · exact Or.inr (Or.inl ⟨x, hx, hh⟩)
  · exact Or.inr (Or.inr ⟨x, hx, y, hy, hv⟩)

private theorem hcsGateColumn {m : Nat} (g : Gate) (W : List (BitVec m)) (z : 0 ∈ W)
    (a : Fin m → List Bool) (model : hcsModels W a)
    (allowed : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ c, hcsMade W c ∧ ∀ r : Fin m, c.getLsbD r =
      g.op.eval (g.inputs.map fun i => (a r).getD i false) := by
  have ho : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := allowed.1
  have l := allowed.2
  rcases g with ⟨o, I⟩
  change o = GateOp.and ∨ o = GateOp.or ∨ o = GateOp.not at ho
  cases I with
  | nil =>
    rcases ho with h | h | h
    · exact ⟨~~~(0 : BitVec m), Or.inr (Or.inl ⟨0, z, rfl⟩), fun r => by simp [h, r.isLt, GateOp.eval]⟩
    · exact ⟨0, Or.inl z, fun r => by simp [h, GateOp.eval]⟩
    · exact ⟨~~~(0 : BitVec m), Or.inr (Or.inl ⟨0, z, rfl⟩), fun r => by simp [h, r.isLt, GateOp.eval]⟩
  | cons i I =>
    obtain ⟨x, hx, ex⟩ := model i
    cases I with
    | nil =>
      rcases ho with h | h | h
      · exact ⟨x, Or.inl hx, fun r => by simpa [h, GateOp.eval] using ex r⟩
      · exact ⟨x, Or.inl hx, fun r => by simpa [h, GateOp.eval] using ex r⟩
      · exact ⟨~~~x, Or.inr (Or.inl ⟨x, hx, rfl⟩), fun r => by
          simp only [BitVec.getLsbD_not, decide_eq_true r.isLt, Bool.true_and, ex]
          simp [h, GateOp.eval]⟩
    | cons j J =>
      have he : J = [] := by simpa using l
      subst J
      obtain ⟨y, hy, ey⟩ := model j
      rcases ho with h | h | h
      · exact ⟨x &&& y, Or.inr (Or.inr ⟨x, hx, y, hy, Or.inl rfl⟩), fun r => by
          simp only [BitVec.getLsbD_and, ex, ey]
          simp [h, GateOp.eval]⟩
      · exact ⟨x ||| y, Or.inr (Or.inr ⟨x, hx, y, hy, Or.inr rfl⟩), fun r => by
          simp only [BitVec.getLsbD_or, ex, ey]
          simp [h, GateOp.eval]⟩
      · exact ⟨~~~x, Or.inr (Or.inl ⟨x, hx, rfl⟩), fun r => by
          simp only [BitVec.getLsbD_not, decide_eq_true r.isLt, Bool.true_and, ex]
          simp [h, GateOp.eval]⟩

private theorem hcsModelStep {m : Nat} (g : Gate) (n : Nat) (a : Fin m → List Bool)
    (hn : ∀ r, (a r).length = n) (W : List (BitVec m)) (model : hcsModels W a)
    (c : BitVec m) (ec : ∀ r : Fin m, c.getLsbD r = g.op.eval (g.inputs.map fun i => (a r).getD i false))
    (T : List (BitVec m)) (inc : ∀ x ∈ W, x ∈ T) (hc : c ∈ T) :
    hcsModels T (fun r => hcsStep (a r) g) := by
  intro j
  by_cases h : j = n
  · subst j
    exact ⟨c, hc, fun r => by simpa [hcsStep, ← hn r] using ec r⟩
  · obtain ⟨v, hv, he⟩ := model j
    exact ⟨v, inc v hv, fun r => by simpa only [hcsStep, hcsKeep _ _ _ (hn r ▸ h)] using he r⟩

private theorem hcsComplete {m : Nat} (t : BitVec m) (gs : List Gate) (o n : Nat)
    (a : Fin m → List Bool) (hn : ∀ r, (a r).length = n) (W : List (BitVec m))
    (hz : 0 ∈ W) (hm : hcsModels W a)
    (ha : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (ht : ∀ r : Fin m, t.getLsbD r = (gs.foldl hcsStep (a r)).getD o false) :
    hcsCan t gs.length W = true := by
  induction gs generalizing W a n with
  | nil =>
    obtain ⟨v, hv, he⟩ := hm o
    have eq : t = v := BitVec.eq_of_getLsbD_eq fun i hi => (ht ⟨i, hi⟩).trans (he ⟨i, hi⟩).symm
    simpa [eq, hcsCan] using hv
  | cons g gs ih =>
    obtain ⟨c, made, ec⟩ := hcsGateColumn g W hz a hm (ha g List.mem_cons_self)
    have hl : ∀ r, (hcsStep (a r) g).length = n + 1 := fun r => by simp [hcsStep, hn]
    have ha' := fun g' (hg : g' ∈ gs) => ha g' (List.mem_cons_of_mem _ hg)
    by_cases hc : c ∈ W
    · have h := ih (n + 1) _ hl W hz (hcsModelStep g n a hn W hm c ec W (fun _ => id) hc) ha' ht
      exact hcsCanStep t gs.length W h
    · have inW := fun x (hx : x ∈ W) => List.mem_cons_of_mem c hx
      have h := ih (n + 1) _ hl (c :: W) (inW _ hz)
        (hcsModelStep g n a hn W hm c ec _ inW List.mem_cons_self) ha' ht
      rw [List.length_cons, hcsCan, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨c, hcsMadeMove W c made hc, h⟩

private def hcsBound {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat) : Prop :=
  ∀ d, hcsCan t d W = true → k ≤ d

private theorem hcsNo {m : Nat} (t : BitVec m) (W : List (BitVec m)) (d : Nat)
    (none : hcsCan t d W = false) : hcsBound t W (d + 1) := by
  intro j hj
  by_contra! h
  rw [hcsCanLe t W (show j ≤ d by omega) hj] at none
  contradiction

private theorem hcsBridge {m : Nat} (t : BitVec m) (f : (Fin 7 → Bool) → Bool)
    (rows : Fin m → Nat) (cols : Fin 7 → BitVec m) (W : List (BitVec m))
    (hz : 0 ∈ W) (hc : ∀ j : Fin 7, cols j ∈ W)
    (ec : ∀ (j : Fin 7) (r : Fin m), (cols j).getLsbD r = hcsBits (rows r) j)
    (et : ∀ r : Fin m, t.getLsbD r = f (hcsBits (rows r)))
    (k : Nat) (bound : hcsBound t W k) :
    ∀ s, HasCircuitSize 7 f s → k ≤ s := by
  intro s ⟨C, fan, size, correct⟩
  let a := fun r : Fin m => List.ofFn (hcsBits (rows r))
  have hm : hcsModels W a := by
    intro j
    by_cases hj : j < 7
    · exact ⟨cols ⟨j, hj⟩, hc _, fun r => by
        simpa only [a, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj,
          Option.getD_some] using ec ⟨j, hj⟩ r⟩
    · exact ⟨0, hz, fun r => by
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_right hj,
          Option.getD_none]
        simp⟩
  have yes := hcsComplete t C.gates C.output 7 a (fun r => by simp [a]) W hz hm fan
    (fun r => (et r).trans (correct (hcsBits (rows r))).symm)
  exact (bound _ yes).trans size

private def hcsOne {m : Nat} (t : BitVec m) (W : List (BitVec m)) : Bool :=
  W.contains t || W.contains (~~~t) || W.any fun x =>
    ((x &&& t == t) && W.any (fun y => x &&& y == t)) ||
    ((x ||| t == t) && W.any (fun y => x ||| y == t))

private theorem hcsOneMade {m : Nat} (t : BitVec m) (W : List (BitVec m)) (h : hcsMade W t) :
    hcsOne t W = true := by
  simp only [hcsOne, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  rcases h with hw | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact Or.inl (Or.inl hw)
  · exact Or.inl (Or.inr (by simpa only [BitVec.not_not] using hx))
  · rcases hv with rfl | rfl
    · exact Or.inr ⟨x, hx, Or.inl ⟨by simp [← BitVec.and_assoc], y, hy, rfl⟩⟩
    · exact Or.inr ⟨x, hx, Or.inr ⟨by simp [← BitVec.or_assoc], y, hy, rfl⟩⟩

private def hcsPairs {m : Nat} : List (BitVec m) → List (BitVec m)
  | [] => []
  | x :: W => ~~~x :: ((W.flatMap (fun y => [x &&& y, x ||| y])) ++ hcsPairs W)

private theorem hcsPairsNot {m : Nat} (W : List (BitVec m)) (x : BitVec m)
    (h : x ∈ W) : ~~~x ∈ hcsPairs W := by
  induction W with
  | nil => simp at h
  | cons a W ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih h))

private theorem hcsPairsBin {m : Nat} (W : List (BitVec m)) (x y : BitVec m)
    (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) :
    x &&& y ∈ hcsPairs W ∧ x ||| y ∈ hcsPairs W := by
  induction W with
  | nil => simp at hx
  | cons a W ih =>
    have head (b : BitVec m) (hb : b ∈ W) : a &&& b ∈ hcsPairs (a :: W) ∧
        a ||| b ∈ hcsPairs (a :: W) := by
      constructor <;> apply List.mem_cons_of_mem <;> apply List.mem_append_left <;>
        apply List.mem_flatMap.mpr <;> exact ⟨b, hb, by simp⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · exact False.elim (hne rfl)
      · exact head y hyt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · simpa only [BitVec.and_comm x y, BitVec.or_comm x y] using head x hxt
      · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (ih hxt hyt).1),
          List.mem_cons_of_mem _ (List.mem_append_right _ (ih hxt hyt).2)⟩

private def hcsQuick {m : Nat} (W : List (BitVec m)) : List (BitVec m) :=
  (hcsPairs W).filter fun c => !W.contains c

private theorem hcsQuickIn {m : Nat} (W : List (BitVec m)) (x : BitVec m)
    (hx : x ∈ hcsMoves W) : x ∈ hcsQuick W := by
  have no := (List.mem_filter.mp hx).2
  have notmem : x ∉ W := by simpa using no
  apply List.mem_filter.mpr
  refine ⟨?_, no⟩
  rcases hcsMoveMade W x hx with hm | ⟨v, hv, rfl⟩ | ⟨u, hu, v, hv, h⟩
  · exact False.elim (notmem hm)
  · exact hcsPairsNot _ _ hv
  · by_cases eq : u = v
    · subst v
      rcases h with rfl | rfl <;> simp [hu] at notmem
    · rcases h with rfl | rfl
      · exact (hcsPairsBin _ _ _ hu hv eq).1
      · exact (hcsPairsBin _ _ _ hu hv eq).2

private def hcsFast {m : Nat} (t : BitVec m) : Nat → List (BitVec m) → Bool
  | 0, W => W.contains t
  | 1, W => hcsOne t W
  | d + 2, W => W.contains t || (hcsQuick W).any (fun c => hcsFast t (d + 1) (c :: W))

private theorem hcsFaster {m : Nat} (t : BitVec m) (d : Nat) (W : List (BitVec m))
    (h : hcsCan t d W = true) : hcsFast t d W = true := by
  induction d generalizing W with
  | zero => exact h
  | succ d ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    cases d with
    | zero =>
      apply hcsOneMade
      rcases h with hm | ⟨c, hc, h⟩
      · exact Or.inl (List.contains_iff_mem.mp hm)
      · have ht : t ∈ c :: W := List.contains_iff_mem.mp h
        rcases List.mem_cons.mp ht with rfl | hw
        · exact hcsMoveMade W t hc
        · exact Or.inl hw
    | succ d =>
      rw [hcsFast, Bool.or_eq_true, List.any_eq_true]
      exact h.elim Or.inl (fun ⟨x, hx, h⟩ => Or.inr ⟨x, hcsQuickIn W x hx, ih _ h⟩)

private theorem hcsNegative {m : Nat} (t : BitVec m) (W : List (BitVec m)) (d : Nat)
    (none : hcsFast t d W = false) : hcsBound t W (d + 1) := by
  intro j hj
  by_contra! h
  rw [hcsFaster _ _ _ (hcsCanLe t W (show j ≤ d by omega) hj)] at none
  contradiction

private structure HcsNet (m e : Nat) where
  row : Fin e → Fin m
  run : Nat → Nat
  law : ∀ (v : Nat) (i : Fin e), (run v).testBit i = v.testBit (row i)

private def hcsIdent {m : Nat} : HcsNet m m := ⟨id, id, fun _ _ => rfl⟩

private def hcsCompose {m e n : Nat} (a : HcsNet m e) (b : HcsNet e n) : HcsNet m n :=
  ⟨fun i => a.row (b.row i), fun v => b.run (a.run v),
    fun v i => (b.law (a.run v) i).trans (a.law v (b.row i))⟩

private def hcsSlice {m e : Nat} (d : Nat) (ok : d + e ≤ m) : HcsNet m e :=
  ⟨fun i => ⟨d + i.val, by have := i.isLt; omega⟩, fun v => v >>> d, by
    intro v i
    exact Nat.testBit_shiftRight _⟩

private def hcsDelta {m : Nat} (d lo : Nat)
    (valid : ∀ i : Fin m, lo.testBit i = true →
      d + i.val < m ∧ (lo <<< d).testBit i = false) : HcsNet m m := by
  let addr (i : Fin m) : Fin m := if h : lo.testBit i then ⟨d + i.val, (valid i h).1⟩ else
    if (lo <<< d).testBit i then ⟨i.val - d, Nat.sub_lt_of_lt i.isLt⟩ else i
  let diff (v : Nat) := (v ^^^ (v >>> d)) &&& lo
  refine ⟨addr, fun v => v ^^^ diff v ^^^ (diff v <<< d), ?_⟩
  intro v i
  have f (j : Nat) : (diff v).testBit j = ((v.testBit j ^^ v.testBit (d+j)) && lo.testBit j) := by
    simp only [diff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, f]
  by_cases a : lo.testBit i = true
  · have b := (valid i a).2
    simp only [Nat.testBit_shiftLeft] at b
    simp only [addr, a, dite_true, Bool.and_true]
    by_cases h : d ≤ i.val
    · simp [h] at b
      simp [h, b]
    · simp [h]
  · have na : lo.testBit i = false := Bool.eq_false_iff.mpr a
    simp only [addr, na, Bool.false_eq_true, dite_false, Bool.and_false, Bool.xor_false,
      Nat.testBit_shiftLeft]
    by_cases h : d ≤ i.val
    · have eq : d + (i.val - d) = i.val := by omega
      cases hb : lo.testBit (i.val - d) <;> simp [h, eq]
      cases v.testBit i <;> cases v.testBit (i.val - d) <;> rfl
    · simp [h]

private def hcsPull {m e : Nat} (p : HcsNet m e) (v : BitVec m) : BitVec e :=
  BitVec.ofNat e (p.run v.toNat)

private theorem hcsPullBit {m e : Nat} (p : HcsNet m e) (v : BitVec m) (i : Fin e) :
    (hcsPull p v).getLsbD i = v.getLsbD (p.row i) := by
  rw [hcsPull, BitVec.getLsbD_ofNat, decide_eq_true i.isLt, Bool.true_and, ← BitVec.testBit_toNat]
  exact p.law v.toNat i

private theorem hcsPullNot {m e : Nat} (p : HcsNet m e) (v : BitVec m) :
    hcsPull p (~~~v) = ~~~(hcsPull p v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hcsPullBit p _ ⟨j, hj⟩, BitVec.getLsbD_not, BitVec.getLsbD_not, hcsPullBit p _ ⟨j, hj⟩]
  simp [hj]

private theorem hcsPullAnd {m e : Nat} (p : HcsNet m e) (v w : BitVec m) :
    hcsPull p (v &&& w) = hcsPull p v &&& hcsPull p w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hcsPullBit p _ ⟨j, hj⟩, BitVec.getLsbD_and, BitVec.getLsbD_and,
    hcsPullBit p _ ⟨j, hj⟩, hcsPullBit p _ ⟨j, hj⟩]

private theorem hcsPullOr {m e : Nat} (p : HcsNet m e) (v w : BitVec m) :
    hcsPull p (v ||| w) = hcsPull p v ||| hcsPull p w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hcsPullBit p _ ⟨j, hj⟩, BitVec.getLsbD_or, BitVec.getLsbD_or,
    hcsPullBit p _ ⟨j, hj⟩, hcsPullBit p _ ⟨j, hj⟩]

private theorem hcsLiftMade {m e : Nat} (p : HcsNet m e) (W : List (BitVec m))
    (T : List (BitVec e)) (sub : ∀ x ∈ W, hcsPull p x ∈ T)
    (c : BitVec m) (h : hcsMade W c) : hcsMade T (hcsPull p c) := by
  rcases h with hw | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact Or.inl (sub _ hw)
  · exact Or.inr (Or.inl ⟨_, sub _ hx, hcsPullNot p x⟩)
  · exact Or.inr (Or.inr ⟨_, sub _ hx, _, sub _ hy,
      hv.elim (fun h => Or.inl (h ▸ hcsPullAnd p x y)) (fun h => Or.inr (h ▸ hcsPullOr p x y))⟩)

private theorem hcsMapCan {m e : Nat} (p : HcsNet m e) (t : BitVec m) (d : Nat)
    (W : List (BitVec m)) (T : List (BitVec e)) (sub : ∀ x ∈ W, hcsPull p x ∈ T)
    (h : hcsCan t d W = true) : hcsCan (hcsPull p t) d T = true := by
  induction d generalizing W T with
  | zero =>
    simp only [hcsCan, List.contains_iff_mem] at h ⊢
    exact sub t h
  | succ d ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with ht | ⟨c, hc, h⟩
    · exact Or.inl (List.contains_iff_mem.mpr (sub _ (List.contains_iff_mem.mp ht)))
    · have hmade := hcsLiftMade p W T sub c (hcsMoveMade W c hc)
      by_cases hmem : hcsPull p c ∈ T
      · have prog := ih (c :: W) T (by simpa using And.intro hmem sub) h
        have step := hcsCanStep (hcsPull p t) d T prog
        rwa [hcsCan, Bool.or_eq_true, List.any_eq_true] at step
      · apply Or.inr
        refine ⟨_, hcsMadeMove T _ hmade hmem, ih (c :: W) _ ?_ h⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (sub x hx)

private def hcsFlat {e : Nat} (v : BitVec e) : Prop := v = 0 ∨ v = BitVec.allOnes e

private theorem hcsFlatten {m e : Nat} (p : HcsNet m e) (a b : Fin m)
    (W : List (BitVec m)) (T : List (BitVec e)) (z : 0 ∈ T) (o : BitVec.allOnes e ∈ T)
    (sub : ∀ x ∈ W, hcsPull p x ∈ T)
    (flat : ∀ x ∈ W, x.getLsbD a ≠ x.getLsbD b → hcsFlat (hcsPull p x))
    (c : BitVec m) (made : hcsMade W c) (diff : c.getLsbD a ≠ c.getLsbD b) :
    hcsPull p c ∈ T := by
  rcases made with hw | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact sub c hw
  · have ne : x.getLsbD a ≠ x.getLsbD b := by
      intro he
      apply diff
      simp only [BitVec.getLsbD_not, decide_eq_true a.isLt, decide_eq_true b.isLt,
        Bool.true_and, he]
    rw [hcsPullNot]
    rcases flat x hx ne with h | h <;> simp [h] <;> first | exact z | exact o
  · have common : x.getLsbD a ≠ x.getLsbD b ∨ y.getLsbD a ≠ y.getLsbD b := by
      by_contra! h
      apply diff
      rcases hv with rfl | rfl <;> simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, h.1, h.2]
    have xmem := sub x hx
    have ymem := sub y hy
    rcases hv with rfl | rfl
    · rw [hcsPullAnd]
      rcases common with h | h
      · rcases flat x hx h with he | he <;> simp [he] <;> first | exact z | exact ymem
      · rcases flat y hy h with he | he <;> simp [he] <;> first | exact z | exact xmem
    · rw [hcsPullOr]
      rcases common with h | h
      · rcases flat x hx h with he | he <;> simp [he, o, ymem]
      · rcases flat y hy h with he | he <;> simp [he, o, xmem]

private theorem hcsDropCan {m e : Nat} (p : HcsNet m e) (a b : Fin m) (t : BitVec m)
    (diff : t.getLsbD a ≠ t.getLsbD b) (nc : ¬ hcsFlat (hcsPull p t))
    (d : Nat) (W : List (BitVec m)) (T : List (BitVec e)) (z : 0 ∈ T) (o : BitVec.allOnes e ∈ T)
    (sub : ∀ x ∈ W, hcsPull p x ∈ T)
    (flat : ∀ x ∈ W, x.getLsbD a ≠ x.getLsbD b → hcsFlat (hcsPull p x))
    (h : hcsCan t d W = true) : ∃ j < d, hcsCan (hcsPull p t) j T = true := by
  induction d generalizing W T with
  | zero =>
    have ht : t ∈ W := List.contains_iff_mem.mp h
    exact False.elim (nc (flat t ht diff))
  | succ d ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ht | ⟨c, hc, h⟩
    · exact False.elim (nc (flat t (List.contains_iff_mem.mp ht) diff))
    · have made := hcsMoveMade W c hc
      by_cases hm : hcsPull p c ∈ T
      · exact ⟨d, by omega, hcsMapCan p t d (c :: W) T (by simpa using And.intro hm sub) h⟩
      · have eq : c.getLsbD a = c.getLsbD b :=
          by_contra fun ne => hm (hcsFlatten p a b W T z o sub flat c made ne)
        have sub' : ∀ x ∈ c :: W, hcsPull p x ∈ hcsPull p c :: T := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (sub x hx)
        have flat' : ∀ x ∈ c :: W, x.getLsbD a ≠ x.getLsbD b → hcsFlat (hcsPull p x) := by
          intro x hx hne
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hne eq)
          · exact flat _ hx hne
        obtain ⟨j, hj, hjc⟩ := ih (c :: W) (hcsPull p c :: T) (List.mem_cons_of_mem _ z)
          (List.mem_cons_of_mem _ o) sub' flat' h
        refine ⟨j + 1, by omega, ?_⟩
        rw [hcsCan, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨_, hcsMadeMove T _ (hcsLiftMade p W T sub c made) hm, hjc⟩

private theorem hcsPeelBound {m e : Nat} (p : HcsNet m e) (a b : Fin m)
    (t : BitVec m) (W : List (BitVec m)) (u : BitVec e) (T : List (BitVec e)) (k : Nat)
    (target : hcsPull p t = u) (vals : t.getLsbD a ≠ t.getLsbD b ∧ u ≠ 0 ∧ u ≠ BitVec.allOnes e)
    (bases : 0 ∈ T ∧ BitVec.allOnes e ∈ T)
    (wires : W.all (fun v =>
      let x := hcsPull p v
      T.contains x && (v.getLsbD a == v.getLsbD b || x == 0 || x == BitVec.allOnes e)) = true)
    (low : hcsBound u T k) : hcsBound t W (k + 1) := by
  intro d h
  have nc : ¬ hcsFlat (hcsPull p t) := by
    rw [target]
    exact fun hh => hh.elim vals.2.1 vals.2.2
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true,
    beq_iff_eq] at wires
  obtain ⟨j, hj, hjc⟩ := hcsDropCan p a b t vals.1 nc d W T bases.1 bases.2
    (fun v hv => (wires v hv).1) (fun v hv ne => by
      rcases (wires v hv).2 with (he | hv) | hv
      · exact False.elim (ne he)
      · exact Or.inl hv
      · exact Or.inr hv) h
  rw [target] at hjc
  have := low j hjc
  omega

private theorem hcsSplitBound {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat)
    (nt : t ∉ W) (all : ∀ c ∈ hcsMoves W, hcsBound t (c :: W) k) : hcsBound t W (k + 1) := by
  intro d h
  cases d with
  | zero => exact False.elim (nt (List.contains_iff_mem.mp h))
  | succ d =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with hm | ⟨c, hc, h⟩
    · exact False.elim (nt (List.contains_iff_mem.mp hm))
    · exact Nat.succ_le_succ (all c hc d h)

private theorem hcsLookBound {m e : Nat} (p : HcsNet m e)
    (t : BitVec m) (W : List (BitVec m)) (u : BitVec e) (T : List (BitVec e)) (k : Nat)
    (target : hcsPull p t = u)
    (wires : W.all (fun v => T.contains (hcsPull p v)) = true)
    (low : hcsBound u T k) : hcsBound t W k := by
  intro d h
  rw [← target] at low
  exact low d (hcsMapCan p t d W T (fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp wires x hx)) h)

private theorem hcsOrderBound {m : Nat} (t : BitVec m) (W T : List (BitVec m)) (k : Nat)
    (wires : W.all T.contains = true) (low : hcsBound t T k) : hcsBound t W k := by
  have eq (x : BitVec m) : hcsPull hcsIdent x = x :=
    BitVec.eq_of_getLsbD_eq fun i hi => hcsPullBit hcsIdent x ⟨i, hi⟩
  apply hcsLookBound hcsIdent t W t T k (eq t) _ low
  simpa only [eq] using wires

private def hcsTwo {m : Nat} (t : BitVec m) (W : List (BitVec m)) : Bool :=
  let ms := hcsQuick W
  let need := W.filter (fun x => x &&& t == t || x ||| t == t)
  hcsOne t W || ms.contains (~~~t) || ms.any (fun c =>
    need.any (fun x => c &&& x == t || c ||| x == t))

private theorem hcsTwoGood {m : Nat} (t : BitVec m) (W : List (BitVec m))
    (h : hcsCan t 2 W = true) : hcsTwo t W = true := by
  have done (a : hcsMade W t) : hcsTwo t W = true := by
    simp only [hcsTwo, Bool.or_eq_true]
    exact Or.inl (Or.inl (hcsOneMade _ _ a))
  rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with hh | ⟨c, hc, h⟩
  · exact done (Or.inl (List.contains_iff_mem.mp hh))
  have hq := hcsQuickIn W c hc
  have made : hcsMade (c :: W) t := by
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with hh | ⟨x, hx, hh⟩
    · exact Or.inl (List.contains_iff_mem.mp hh)
    · have ht : t ∈ x :: c :: W := List.contains_iff_mem.mp hh
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hcsMoveMade _ _ hx
      · exact Or.inl ht
  have new (x : BitVec m) (hx : x ∈ W) (he : c &&& x = t ∨ c ||| x = t) :
      hcsTwo t W = true := by
    simp only [hcsTwo, Bool.or_eq_true, List.any_eq_true, List.mem_filter, beq_iff_eq]
    apply Or.inr
    refine ⟨c, hq, x, ⟨hx, ?_⟩, he⟩
    rcases he with rfl | rfl
    · exact Or.inl (by rw [BitVec.and_comm c x, ← BitVec.and_assoc, BitVec.and_self])
    · exact Or.inr (by rw [BitVec.or_comm c x, ← BitVec.or_assoc, BitVec.or_self])
  rcases made with hm | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact done (hcsMoveMade _ _ hc)
    · exact done (Or.inl hm)
  · rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hcsTwo, Bool.or_eq_true, BitVec.not_not, List.contains_iff_mem]
      exact Or.inl (Or.inr hq)
    · exact done (Or.inr (Or.inl ⟨x, hx, rfl⟩))
  · rcases List.mem_cons.mp hx with hx | hxx
    · subst x
      rcases List.mem_cons.mp hy with hy | hyy
      · subst y
        have eq : t = c := by simpa only [BitVec.and_self, BitVec.or_self, or_self] using hv
        subst t
        exact done (hcsMoveMade _ _ hc)
      · exact new y hyy (hv.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    · rcases List.mem_cons.mp hy with hy | hyy
      · subst y
        apply new x hxx
        rcases hv with rfl | rfl
        · exact Or.inl (BitVec.and_comm ..)
        · exact Or.inr (BitVec.or_comm ..)
      · exact done (Or.inr (Or.inr ⟨x, hxx, y, hyy, hv⟩))

private def hcsThree {m : Nat} (t : BitVec m) (W : List (BitVec m)) : Bool :=
  W.contains t || (hcsQuick W).any (fun c => hcsTwo t (c :: W))

private theorem hcsThreeNeg {m : Nat} (t : BitVec m) (W : List (BitVec m))
    (none : hcsThree t W = false) : hcsBound t W 4 := by
  apply hcsNo _ _ 3
  cases he : hcsCan t 3 W with
  | false => rfl
  | true =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at he
    have yes : hcsThree t W = true := by
      rw [hcsThree, Bool.or_eq_true, List.any_eq_true]
      exact he.elim Or.inl fun ⟨x, hx, h⟩ => Or.inr ⟨_, hcsQuickIn _ _ hx, hcsTwoGood _ _ h⟩
    rw [none] at yes
    contradiction

private theorem hcsPermGroup {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat)
    (u : BitVec m) (U : List (BitVec m)) (ps : List (HcsNet m m)) (S : List (BitVec m))
    (matchRows : S.all (fun c => ps.any (fun q =>
       hcsPull q t == u && (c :: W).all (fun v => U.contains (hcsPull q v)))) = true)
    (low : hcsBound u U k) : ∀ c ∈ S, hcsBound t (c :: W) k := by
  intro c hc
  obtain ⟨q, _, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp matchRows c hc)
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact hcsLookBound q t (c :: W) u U k he.1 he.2 low

private def hcsRouteOK {m e : Nat} (t : BitVec m) (W : List (BitVec m)) (u : BitVec e)
    (U : List (BitVec e)) (S : List (BitVec m)) (r : (HcsNet m e) × Fin m × Fin m) : Bool :=
  let gateOK := fun v : BitVec m =>
    let y := hcsPull r.1 v
    U.contains y && (v.getLsbD r.2.1 == v.getLsbD r.2.2 || y == 0 || y == BitVec.allOnes e)
  (t.getLsbD r.2.1 != t.getLsbD r.2.2) && hcsPull r.1 t == u && W.all gateOK && S.all gateOK

private theorem hcsRouteBatches {m e : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat)
    (u : BitVec e) (U : List (BitVec e)) (S : List (BitVec m))
    (blocks : List (((HcsNet m e) × Fin m × Fin m) × List (BitVec m)))
    (val : u ≠ 0 ∧ u ≠ BitVec.allOnes e) (bases : 0 ∈ U ∧ BitVec.allOnes e ∈ U)
    (verified : blocks.all (fun s => hcsRouteOK t W u U s.2 s.1) = true)
    (cover : S.all (fun c => blocks.any (fun s => s.2.contains c)) = true)
    (low : hcsBound u U k) : ∀ c ∈ S, hcsBound t (c :: W) (k + 1) := by
  intro c hc
  obtain ⟨b, hb, hmem⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover c hc)
  have he := List.all_eq_true.mp verified b hb
  simp only [hcsRouteOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he
  refine hcsPeelBound b.1.1 b.1.2.1 b.1.2.2 t (c :: W) u U k he.1.1.2 ⟨he.1.1.1, val⟩ bases ?_ low
  simp only [List.all_cons, Bool.and_eq_true]
  have now := List.all_eq_true.mp he.2 c (List.contains_iff_mem.mp hmem)
  exact ⟨by simpa only [Bool.and_eq_true] using now, he.1.2⟩

private theorem hcsRoute {m e : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat)
    (u : BitVec e) (U : List (BitVec e)) (S : List (BitVec m))
    (routes : List ((HcsNet m e) × Fin m × Fin m))
    (val : u ≠ 0 ∧ u ≠ BitVec.allOnes e) (bases : 0 ∈ U ∧ BitVec.allOnes e ∈ U)
    (verified : S.all (fun c => routes.any (fun r =>
      let a := r.2.1
      let b := r.2.2
      (t.getLsbD a != t.getLsbD b) && hcsPull r.1 t == u &&
        (c :: W).all (fun v =>
          let y := hcsPull r.1 v
          U.contains y && (v.getLsbD a == v.getLsbD b || y == 0 || y == BitVec.allOnes e)))) = true)
    (low : hcsBound u U k) : ∀ c ∈ S, hcsBound t (c :: W) (k + 1) := by
  intro c hc
  obtain ⟨r, _, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp verified c hc)
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at he
  exact hcsPeelBound r.1 r.2.1 r.2.2 t (c :: W) u U k he.1.2 ⟨he.1.1, val⟩ bases he.2 low

private def hw0 : List (BitVec 64) := [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615]

private def hw1 : List (BitVec 32) := [0, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295]

private def hw2 : List (BitVec 16) := [0, 3855, 43690, 52428, 61680, 65280, 65535]

private def hw3 : List (BitVec 8) := [0, 15, 170, 204, 240, 255]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr1 : hcsBound (232 : BitVec 8) hw3 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hcsP16_3_1 : HcsNet 16 8 := (hcsSlice 8 (by decide +kernel))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr2 : hcsBound (59560 : BitVec 16) hw2 5 :=
  hcsPeelBound hcsP16_3_1 6 14 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr1

private def hw4 : List (BitVec 32) := [1431655765, 858993459]

private def hcsSwap32_0_2 : HcsNet 32 32 := hcsDelta 3 168430090 (by decide +kernel)

private def hcsSwap32_3_4 : HcsNet 32 32 := hcsDelta 8 65280 (by decide +kernel)

private def hd0 : HcsNet 32 16 := (hcsCompose (hcsCompose hcsSwap32_0_2 hcsSwap32_3_4) (hcsSlice 16 (by decide +kernel)))

private def hw5 : List (BitVec 32) := [1431655765]

private def hcsSwap32_1_2 : HcsNet 32 32 := hcsDelta 2 202116108 (by decide +kernel)

private def hd1 : HcsNet 32 16 := (hcsCompose (hcsCompose (hcsCompose hcsSwap32_0_2 hcsSwap32_1_2) hcsSwap32_3_4) (hcsSlice 16 (by decide +kernel)))

private def hw6 : List (BitVec 32) := [858993459]

private def hw7 : List (BitVec 32) := [0, 2290649224, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295]

private def hw8 : List (BitVec 16) := [0, 13107, 43690, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr3 : hcsBound (60104 : BitVec 16) hw8 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw9 : List (BitVec 32) := [2004318071, 252645135]

private def hcsSwap32_2_4 : HcsNet 32 32 := hcsDelta 12 61680 (by decide +kernel)

private def hd2 : HcsNet 32 16 := (hcsCompose (hcsCompose hcsSwap32_0_2 hcsSwap32_2_4) (hcsSlice 16 (by decide +kernel)))

private def hw10 : List (BitVec 32) := [2004318071]

private def hcsSwap32_0_1 : HcsNet 32 32 := hcsDelta 1 572662306 (by decide +kernel)

private def hcsSwap32_2_3 : HcsNet 32 32 := hcsDelta 4 15728880 (by decide +kernel)

private def hd3 : HcsNet 32 16 := (hcsCompose (hcsCompose (hcsCompose (hcsCompose hcsSwap32_0_1 hcsSwap32_1_2) hcsSwap32_2_3) hcsSwap32_3_4) (hcsSlice 16 (by decide +kernel)))

private def hw11 : List (BitVec 32) := [252645135]

private def hw12 : List (BitVec 16) := [0, 34952, 43690, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr4 : hcsBound (60104 : BitVec 16) hw12 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw13 : List (BitVec 32) := [2155905152, 2694881440, 3233857728]

private def hw14 : List (BitVec 32) := [2155905152, 3233857728]

private def hd4 : HcsNet 32 16 := (hcsCompose (hcsCompose (hcsCompose hcsSwap32_1_2 hcsSwap32_2_3) hcsSwap32_3_4) (hcsSlice 16 (by decide +kernel)))

private def hw15 : List (BitVec 32) := [2694881440]

private def hw16 : List (BitVec 16) := [0, 43690, 52428, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr5 : hcsBound (60104 : BitVec 16) hw16 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw17 : List (BitVec 32) := [4177066232]

private def hw18 : List (BitVec 16) := [0, 41120, 43690, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr6 : hcsBound (60104 : BitVec 16) hw18 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw19 : List (BitVec 32) := [2281736192, 2852170240, 3422604288, 4042260480]

private def hw20 : List (BitVec 32) := [2281736192, 3422604288]

private def hw21 : List (BitVec 32) := [2852170240]

private def hw22 : List (BitVec 32) := [4042260480]

private def hw23 : List (BitVec 16) := [0, 43690, 49344, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr7 : hcsBound (59560 : BitVec 16) hw23 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw24 : List (BitVec 32) := [4287168392]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr8 : hcsBound (43136 : BitVec 16) hw23 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw25 : List (BitVec 32) := [2290614272]

private def hd5 : HcsNet 32 16 := (hcsCompose (hcsCompose hcsSwap32_0_2 hcsSwap32_1_2) (hcsSlice 0 (by decide +kernel)))

private def hw26 : List (BitVec 16) := [0, 43690, 52428, 61680, 64764, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr9 : hcsBound (60104 : BitVec 16) hw26 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw27 : List (BitVec 32) := [4294936712, 4293984240]

private def hw28 : List (BitVec 32) := [4294936712]

private def hw29 : List (BitVec 32) := [4293984240]

private def hw30 : List (BitVec 16) := [0, 43690, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr10 : hcsBound (60104 : BitVec 16) hw30 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw31 : List (BitVec 32) := [1431655765, 4008636142, 4210752250, 4289396650, 2863267840, 4294945450, 858993459, 4244438268, 4291624908, 3435921408, 4294954188]

private def hw32 : List (BitVec 32) := [1431655765, 4008636142, 4210752250, 4289396650, 2863267840, 4294945450]

private def hw33 : List (BitVec 32) := [858993459, 4244438268, 4291624908, 3435921408, 4294954188]

private def hw34 : List (BitVec 16) := [0, 34952, 43690, 52428, 61440, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr11 : hcsBound (43136 : BitVec 16) hw34 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw35 : List (BitVec 32) := [4026593280]

private def hcsSwap32_1_3 : HcsNet 32 32 := hcsDelta 6 13369548 (by decide +kernel)

private def hd6 : HcsNet 32 16 := (hcsCompose (hcsCompose hcsSwap32_0_2 hcsSwap32_1_3) (hcsSlice 0 (by decide +kernel)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr12 : hcsBound (59528 : BitVec 16) hw12 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw36 : List (BitVec 32) := [4294963440]

private def hd7 : HcsNet 32 16 := (hcsSlice 16 (by decide +kernel))

private def hw37 : List (BitVec 16) := [0, 255, 43690, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr13 : hcsBound (60104 : BitVec 16) hw37 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw38 : List (BitVec 32) := [16711935, 65535]

private def hw39 : List (BitVec 32) := [16711935]

private def hw40 : List (BitVec 32) := [65535]

private def hw41 : List (BitVec 16) := [0, 43690, 52428, 61440, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr14 : hcsBound (60104 : BitVec 16) hw41 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw42 : List (BitVec 32) := [4278190080]

private def hw43 : List (BitVec 16) := [0, 43690, 52428, 61680, 65280, 65520, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr15 : hcsBound (60104 : BitVec 16) hw43 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw44 : List (BitVec 32) := [4294967040]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr16 : hcsBound (3901284480 : BitVec 32) hw7 6 :=
  by
  apply hcsSplitBound _ _ 5 (by decide +kernel)
  intro c hc
  have cover : (hcsMoves hw7).all (fun c => hw9.contains c || (hw13.contains c || (hw17.contains c || (hw19.contains c || (hw24.contains c || (hw25.contains c || (hw27.contains c || (hw31.contains c || (hw35.contains c || (hw36.contains c || (hw38.contains c || (hw42.contains c || (hw44.contains c))))))))))))) = true := by decide +kernel
  have hh := List.all_eq_true.mp cover c hc
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact hcsRouteBatches _ hw7 _ _ hw8 hw9 [((hd2, 12, 13), hw10), ((hd3, 12, 13), hw11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr3 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw12 hw13 [((hd3, 12, 13), hw14), ((hd4, 12, 14), hw15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr4 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw16 hw17 [((hd3, 12, 13), hw17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr5 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw18 hw19 [((hd3, 12, 13), hw20), ((hd4, 12, 14), hw21), ((hd2, 12, 13), hw22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr6 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw23 hw24 [((hd1, 5, 13), hw24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr7 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw23 hw25 [((hd5, 3, 19), hw25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr8 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw26 hw27 [((hd2, 12, 13), hw28), ((hd3, 12, 13), hw29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr9 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw30 hw31 [((hd3, 12, 13), hw32), ((hd4, 12, 14), hw33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr10 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw34 hw35 [((hd6, 3, 19), hw35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr11 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw12 hw36 [((hd7, 3, 19), hw36)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr12 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw37 hw38 [((hd2, 12, 13), hw39), ((hd3, 12, 13), hw40)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr13 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw41 hw42 [((hd3, 12, 13), hw42)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr14 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw43 hw44 [((hd3, 12, 13), hw44)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr15 c hh

private def hw45 : List (BitVec 32) := [2290649224]

private def hw46 : List (BitVec 32) := [0, 2863311530, 3435973836, 4008636142, 4042322160, 4278255360, 4294901760, 4294967295]

private def hw47 : List (BitVec 32) := [1431655765, 2290649224, 2694881440, 4210752250, 2852170240, 4289396650, 2863267840, 4294945450, 858993459, 3233857728, 4244438268, 3422604288, 4291624908, 3435921408, 4294954188, 286331153, 3772834016, 4278124286, 3993038336, 4293853166, 4008574976, 4294962926]

private def hw48 : List (BitVec 32) := [1431655765, 4210752250, 2852170240, 4289396650, 2863267840, 4294945450, 286331153, 3772834016, 4278124286, 3993038336, 4293853166, 4008574976, 4294962926]

private def hw49 : List (BitVec 32) := [858993459, 4244438268, 3422604288, 4291624908, 3435921408, 4294954188]

private def hw50 : List (BitVec 32) := [3233857728]

private def hw51 : List (BitVec 16) := [0, 34952, 43690, 52428, 61680, 65280, 65520, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr17 : hcsBound (43136 : BitVec 16) hw51 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr18 : hcsBound (59528 : BitVec 16) hw16 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr19 : hcsBound (3901284480 : BitVec 32) hw46 6 :=
  by
  apply hcsSplitBound _ _ 5 (by decide +kernel)
  intro c hc
  have cover : (hcsMoves hw46).all (fun c => hw47.contains c || (hw11.contains c || (hw35.contains c || (hw29.contains c || (hw22.contains c || (hw36.contains c || (hw38.contains c || (hw42.contains c || (hw44.contains c))))))))) = true := by decide +kernel
  have hh := List.all_eq_true.mp cover c hc
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact hcsRouteBatches _ hw46 _ _ hw30 hw47 [((hd3, 6, 7), hw48), ((hd3, 12, 13), hw45), ((hd3, 18, 19), hw15), ((hd4, 5, 7), hw49), ((hd4, 17, 19), hw50)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr10 c hh
  · exact hcsRouteBatches _ hw46 _ _ hw8 hw11 [((hd3, 6, 7), hw11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr3 c hh
  · exact hcsRouteBatches _ hw46 _ _ hw51 hw35 [((hd6, 3, 19), hw35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr17 c hh
  · exact hcsRouteBatches _ hw46 _ _ hw26 hw29 [((hd3, 6, 7), hw29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr9 c hh
  · exact hcsRouteBatches _ hw46 _ _ hw18 hw22 [((hd2, 6, 7), hw22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr6 c hh
  · exact hcsRouteBatches _ hw46 _ _ hw16 hw36 [((hd7, 3, 19), hw36)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr18 c hh
  · exact hcsRouteBatches _ hw46 _ _ hw37 hw38 [((hd2, 6, 7), hw39), ((hd3, 6, 7), hw40)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr13 c hh
  · exact hcsRouteBatches _ hw46 _ _ hw41 hw42 [((hd3, 6, 7), hw42)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr14 c hh
  · exact hcsRouteBatches _ hw46 _ _ hw43 hw44 [((hd3, 6, 7), hw44)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr15 c hh

private def hw52 : List (BitVec 32) := [4008636142]

private def hw53 : List (BitVec 8) := [0, 170, 204, 240, 255]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr20 : hcsBound (232 : BitVec 8) hw53 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hcsSwap16_2_3 : HcsNet 16 16 := hcsDelta 4 240 (by decide +kernel)

private def hcsP16_2_1 : HcsNet 16 8 := (hcsCompose hcsSwap16_2_3 (hcsSlice 8 (by decide +kernel)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr21 : hcsBound (59528 : BitVec 16) hw18 5 :=
  hcsPeelBound hcsP16_2_1 10 14 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

private def hw54 : List (BitVec 32) := [2694881440, 3233857728]

private def hd8 : HcsNet 32 16 := (hcsCompose hcsSwap32_0_1 (hcsSlice 16 (by decide +kernel)))

private def hw55 : List (BitVec 16) := [0, 21845, 43690, 52428, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr22 : hcsBound (59560 : BitVec 16) hw55 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw56 : List (BitVec 16) := [21845]

private def hw57 : List (BitVec 16) := [0, 34952, 43690, 52428, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr23 : hcsBound (59560 : BitVec 16) hw57 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw58 : List (BitVec 16) := [34952]

private def hw59 : List (BitVec 16) := [0, 34952, 43690, 52428, 61680, 64250, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr24 : hcsBound (59560 : BitVec 16) hw59 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw60 : List (BitVec 16) := [41120]

private def hcsSwap16_1_2 : HcsNet 16 16 := hcsDelta 2 3084 (by decide +kernel)

private def hp16i2 : HcsNet 16 16 := hcsSwap16_1_2

private def hw61 : List (BitVec 16) := [0, 43690, 52428, 61166, 61680, 64250, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr25 : hcsBound (59560 : BitVec 16) hw61 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw62 : List (BitVec 16) := [64250]

private def hw63 : List (BitVec 16) := [0, 43520, 43690, 52428, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr26 : hcsBound (59560 : BitVec 16) hw63 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw64 : List (BitVec 16) := [43520]

private def hw65 : List (BitVec 16) := [0, 43690, 52428, 61166, 61680, 65280, 65450, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr27 : hcsBound (59560 : BitVec 16) hw65 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw66 : List (BitVec 16) := [65450]

private def hw67 : List (BitVec 16) := [0, 3855, 43690, 52428, 61680, 64250, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr28 : hcsBound (59560 : BitVec 16) hw67 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw68 : List (BitVec 16) := [13107]

private def hw69 : List (BitVec 16) := [0, 43690, 49344, 52428, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr29 : hcsBound (59560 : BitVec 16) hw69 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw70 : List (BitVec 16) := [49344]

private def hw71 : List (BitVec 16) := [0, 43690, 52428, 61166, 61680, 64764, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr30 : hcsBound (59560 : BitVec 16) hw71 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw72 : List (BitVec 16) := [64764]

private def hw73 : List (BitVec 16) := [0, 43690, 52224, 52428, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr31 : hcsBound (59560 : BitVec 16) hw73 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw74 : List (BitVec 16) := [52224]

private def hw75 : List (BitVec 16) := [0, 43690, 52428, 61166, 61680, 65280, 65484, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr32 : hcsBound (59560 : BitVec 16) hw75 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw76 : List (BitVec 16) := [65484]

private def hw77 : List (BitVec 16) := [0, 1285, 43690, 52428, 61680, 64250, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr33 : hcsBound (59560 : BitVec 16) hw77 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw78 : List (BitVec 16) := [4369]

private def hw79 : List (BitVec 16) := [0, 43690, 51400, 52428, 61680, 64250, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr34 : hcsBound (59560 : BitVec 16) hw79 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw80 : List (BitVec 16) := [57568]

private def hw81 : List (BitVec 16) := [0, 43690, 52428, 61166, 61680, 65278, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr35 : hcsBound (59560 : BitVec 16) hw81 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw82 : List (BitVec 16) := [65278]

private def hw83 : List (BitVec 16) := [0, 43690, 52428, 60928, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr36 : hcsBound (59560 : BitVec 16) hw83 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw84 : List (BitVec 16) := [60928]

private def hw85 : List (BitVec 16) := [0, 43690, 52428, 61166, 61680, 65280, 65518, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr37 : hcsBound (59560 : BitVec 16) hw85 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw86 : List (BitVec 16) := [65518]

private def hw87 : List (BitVec 16) := [0, 3855, 43690, 52428, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr38 : hcsBound (59560 : BitVec 16) hw87 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw88 : List (BitVec 16) := [3855]

private def hw89 : List (BitVec 16) := [0, 43690, 52224, 52428, 61680, 64250, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr39 : hcsBound (59560 : BitVec 16) hw89 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw90 : List (BitVec 16) := [61440]

private def hw91 : List (BitVec 16) := [0, 43690, 52428, 61166, 61680, 65280, 65520, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr40 : hcsBound (59560 : BitVec 16) hw91 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw92 : List (BitVec 16) := [65520]

private def hw93 : List (BitVec 16) := [0, 255, 43690, 52428, 61166, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr41 : hcsBound (59560 : BitVec 16) hw93 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw94 : List (BitVec 16) := [255]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr42 : hcsBound (59560 : BitVec 16) hw16 5 :=
  by
  apply hcsSplitBound _ _ 4 (by decide +kernel)
  intro c hc
  have cover : (hcsMoves hw16).all (fun c => hw56.contains c || (hw58.contains c || (hw60.contains c || (hw62.contains c || (hw64.contains c || (hw66.contains c || (hw68.contains c || (hw70.contains c || (hw72.contains c || (hw74.contains c || (hw76.contains c || (hw78.contains c || (hw80.contains c || (hw82.contains c || (hw84.contains c || (hw86.contains c || (hw88.contains c || (hw90.contains c || (hw92.contains c || (hw94.contains c)))))))))))))))))))) = true := by decide +kernel
  have hh := List.all_eq_true.mp cover c hc
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact hcsPermGroup _ hw16 _ _ hw55 [hcsIdent] hw56 (by decide +kernel) hr22 c hh
  · exact hcsPermGroup _ hw16 _ _ hw57 [hcsIdent] hw58 (by decide +kernel) hr23 c hh
  · exact hcsPermGroup _ hw16 _ _ hw59 [hp16i2] hw60 (by decide +kernel) hr24 c hh
  · exact hcsPermGroup _ hw16 _ _ hw61 [hcsIdent] hw62 (by decide +kernel) hr25 c hh
  · exact hcsPermGroup _ hw16 _ _ hw63 [hcsIdent] hw64 (by decide +kernel) hr26 c hh
  · exact hcsPermGroup _ hw16 _ _ hw65 [hcsIdent] hw66 (by decide +kernel) hr27 c hh
  · exact hcsPermGroup _ hw16 _ _ hw67 [hp16i2] hw68 (by decide +kernel) hr28 c hh
  · exact hcsPermGroup _ hw16 _ _ hw69 [hcsIdent] hw70 (by decide +kernel) hr29 c hh
  · exact hcsPermGroup _ hw16 _ _ hw71 [hcsIdent] hw72 (by decide +kernel) hr30 c hh
  · exact hcsPermGroup _ hw16 _ _ hw73 [hcsIdent] hw74 (by decide +kernel) hr31 c hh
  · exact hcsPermGroup _ hw16 _ _ hw75 [hcsIdent] hw76 (by decide +kernel) hr32 c hh
  · exact hcsPermGroup _ hw16 _ _ hw77 [hp16i2] hw78 (by decide +kernel) hr33 c hh
  · exact hcsPermGroup _ hw16 _ _ hw79 [hp16i2] hw80 (by decide +kernel) hr34 c hh
  · exact hcsPermGroup _ hw16 _ _ hw81 [hcsIdent] hw82 (by decide +kernel) hr35 c hh
  · exact hcsPermGroup _ hw16 _ _ hw83 [hcsIdent] hw84 (by decide +kernel) hr36 c hh
  · exact hcsPermGroup _ hw16 _ _ hw85 [hcsIdent] hw86 (by decide +kernel) hr37 c hh
  · exact hcsPermGroup _ hw16 _ _ hw87 [hcsIdent] hw88 (by decide +kernel) hr38 c hh
  · exact hcsPermGroup _ hw16 _ _ hw89 [hp16i2] hw90 (by decide +kernel) hr39 c hh
  · exact hcsPermGroup _ hw16 _ _ hw91 [hcsIdent] hw92 (by decide +kernel) hr40 c hh
  · exact hcsPermGroup _ hw16 _ _ hw93 [hcsIdent] hw94 (by decide +kernel) hr41 c hh

private def hw95 : List (BitVec 32) := [4210752250, 4244438268]

private def hw96 : List (BitVec 32) := [4210752250]

private def hw97 : List (BitVec 32) := [4244438268]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr43 : hcsBound (59560 : BitVec 16) hw30 5 :=
  hcsPeelBound hcsP16_3_1 6 14 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

private def hw98 : List (BitVec 32) := [2852170240, 4289396650, 3422604288, 4291624908, 4293984240, 16711935, 4278190080, 4294967040]

private def hw99 : List (BitVec 32) := [4289396650, 4293984240, 16711935, 4278190080, 4294967040]

private def hw100 : List (BitVec 32) := [3422604288]

private def hw101 : List (BitVec 32) := [4291624908]

private def hcsSwap16_0_1 : HcsNet 16 16 := hcsDelta 1 8738 (by decide +kernel)

private def hcsP16_0_1 : HcsNet 16 8 := (hcsCompose (hcsCompose (hcsCompose hcsSwap16_0_1 hcsSwap16_1_2) hcsSwap16_2_3) (hcsSlice 8 (by decide +kernel)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr44 : hcsBound (43136 : BitVec 16) hw30 5 :=
  hcsPeelBound hcsP16_0_1 6 7 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

private def hw102 : List (BitVec 32) := [2863267840, 3435921408]

private def hw103 : List (BitVec 32) := [2863267840]

private def hd10 : HcsNet 32 16 := (hcsCompose hcsSwap32_0_2 (hcsSlice 0 (by decide +kernel)))

private def hw104 : List (BitVec 32) := [3435921408]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr45 : hcsBound (59528 : BitVec 16) hw30 5 :=
  hcsPeelBound hcsP16_2_1 9 13 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

private def hw105 : List (BitVec 32) := [4294945450, 4294954188, 4042260480, 4294963440, 65535]

private def hw106 : List (BitVec 32) := [4294945450, 4042260480, 4294963440, 65535]

private def hw107 : List (BitVec 32) := [4294954188]

private def hw108 : List (BitVec 16) := [0, 21845, 43690, 52428, 61680, 65280, 65535]

private def hw109 : List (BitVec 8) := [0, 85, 170, 204, 240, 255]

private def hcsSwap8_0_1 : HcsNet 8 8 := hcsDelta 1 34 (by decide +kernel)

private def hcsSwap8_1_2 : HcsNet 8 8 := hcsDelta 2 12 (by decide +kernel)

private def hp8i3 : HcsNet 8 8 := (hcsCompose hcsSwap8_0_1 hcsSwap8_1_2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr46 : hcsBound (232 : BitVec 8) hw109 4 :=
  hcsLookBound hp8i3 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) hr1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr47 : hcsBound (59560 : BitVec 16) hw108 5 :=
  hcsPeelBound hcsP16_3_1 6 14 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr46

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr48 : hcsBound (43136 : BitVec 16) hw12 5 :=
  hcsPeelBound hcsP16_0_1 12 13 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr49 : hcsBound (3901284480 : BitVec 32) hw1 7 :=
  by
  apply hcsSplitBound _ _ 6 (by decide +kernel)
  intro c hc
  have cover : (hcsMoves hw1).all (fun c => hw4.contains c || (hw45.contains c || (hw52.contains c || (hw54.contains c || (hw95.contains c || (hw98.contains c || (hw102.contains c || (hw105.contains c || (hw11.contains c || (hw35.contains c)))))))))) = true := by decide +kernel
  have hh := List.all_eq_true.mp cover c hc
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact hcsRouteBatches _ hw1 _ _ hw2 hw4 [((hd0, 6, 14), hw5), ((hd1, 5, 13), hw6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr2 c hh
  · exact hcsPermGroup _ hw1 _ _ hw7 [hcsIdent] hw45 (by decide +kernel) hr16 c hh
  · exact hcsPermGroup _ hw1 _ _ hw46 [hcsIdent] hw52 (by decide +kernel) hr19 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw18 hw54 [((hd7, 3, 19), hw15), ((hd8, 3, 19), hw50)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr21 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw16 hw95 [((hd1, 5, 13), hw96), ((hd0, 6, 14), hw97)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr42 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw30 hw98 [((hd1, 6, 14), hw21), ((hd1, 5, 13), hw99), ((hd0, 5, 13), hw100), ((hd0, 6, 14), hw101)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr43 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw30 hw102 [((hd5, 3, 19), hw103), ((hd10, 3, 19), hw104)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr44 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw30 hw105 [((hd7, 3, 19), hw106), ((hd8, 3, 19), hw107)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr45 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw108 hw11 [((hd1, 5, 13), hw11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr47 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw12 hw35 [((hd6, 3, 19), hw35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr48 c hh

private def hp32i34 : HcsNet 32 32 := (hcsCompose (hcsCompose (hcsCompose hcsSwap32_0_1 hcsSwap32_1_2) hcsSwap32_2_4) hcsSwap32_3_4)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr50 : hcsBound (3907567616 : BitVec 32) hw1 7 :=
  hcsLookBound hp32i34 _ _ _ _ 7 (by decide +kernel) (by decide +kernel) hr49

private def hcsSwap64_4_5 : HcsNet 64 64 := hcsDelta 16 4294901760 (by decide +kernel)

private def hcsP64_4_0 : HcsNet 64 32 := (hcsCompose hcsSwap64_4_5 (hcsSlice 0 (by decide +kernel)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr51 : hcsBound (16927035286527983616 : BitVec 64) hw0 8 :=
  hcsPeelBound hcsP64_4_0 9 25 _ _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr50

private def hw110 : List (BitVec 32) := [2004318071, 1431655765, 16711935]

private def hcsSwap32_0_3 : HcsNet 32 32 := hcsDelta 7 11141290 (by decide +kernel)

private def hd13 : HcsNet 32 16 := (hcsCompose (hcsCompose (hcsCompose (hcsCompose hcsSwap32_0_3 hcsSwap32_1_3) hcsSwap32_2_4) hcsSwap32_3_4) (hcsSlice 16 (by decide +kernel)))

private def hw111 : List (BitVec 32) := [2004318071, 1431655765]

private def hd14 : HcsNet 32 16 := (hcsCompose (hcsCompose hcsSwap32_1_3 hcsSwap32_3_4) (hcsSlice 16 (by decide +kernel)))

private def hw112 : List (BitVec 32) := [2155905152, 4177066232, 2694881440, 4210752250, 3233857728, 4026593280, 4278190080]

private def hw113 : List (BitVec 32) := [2155905152, 2694881440]

private def hd15 : HcsNet 32 16 := (hcsCompose (hcsCompose (hcsCompose hcsSwap32_1_3 hcsSwap32_2_3) hcsSwap32_3_4) (hcsSlice 16 (by decide +kernel)))

private def hw114 : List (BitVec 32) := [4177066232, 4210752250, 3233857728]

private def hw115 : List (BitVec 32) := [2281736192, 2852170240]

private def hw116 : List (BitVec 32) := [4287168392, 4289396650]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr52 : hcsBound (59560 : BitVec 16) hw12 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw117 : List (BitVec 32) := [2290614272, 4294967040]

private def hw118 : List (BitVec 32) := [4294936712, 4294945450, 4293984240]

private def hw119 : List (BitVec 32) := [4294936712, 4294945450]

private def hw120 : List (BitVec 32) := [4008636142, 858993459, 4244438268, 4291624908, 3435921408, 4294954188]

private def hd16 : HcsNet 32 16 := (hcsCompose (hcsCompose (hcsCompose hcsSwap32_0_3 hcsSwap32_1_3) hcsSwap32_2_3) (hcsSlice 0 (by decide +kernel)))

private def hw121 : List (BitVec 16) := [0, 34952, 43690, 49344, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr53 : hcsBound (43136 : BitVec 16) hw121 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hd17 : HcsNet 32 16 := (hcsCompose (hcsCompose hcsSwap32_0_3 hcsSwap32_2_3) (hcsSlice 0 (by decide +kernel)))

private def hw122 : List (BitVec 32) := [252645135, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr54 : hcsBound (3903383552 : BitVec 32) hw7 6 :=
  by
  apply hcsSplitBound _ _ 5 (by decide +kernel)
  intro c hc
  have cover : (hcsMoves hw7).all (fun c => hw110.contains c || (hw112.contains c || (hw115.contains c || (hw116.contains c || (hw117.contains c || (hw118.contains c || (hw120.contains c || (hw103.contains c || (hw100.contains c || (hw122.contains c || (hw22.contains c || (hw36.contains c)))))))))))) = true := by decide +kernel
  have hh := List.all_eq_true.mp cover c hc
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact hcsRouteBatches _ hw7 _ _ hw8 hw110 [((hd13, 12, 14), hw111), ((hd14, 12, 14), hw39)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr3 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw18 hw112 [((hd14, 12, 14), hw113), ((hd15, 9, 13), hw114), ((hd15, 17, 21), hw35), ((hd13, 12, 14), hw42)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr6 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw12 hw115 [((hd14, 12, 14), hw115)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr4 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw16 hw116 [((hd14, 12, 14), hw116)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr5 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw12 hw117 [((hd7, 5, 21), hw25), ((hd7, 3, 19), hw44)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr52 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw26 hw118 [((hd13, 12, 14), hw119), ((hd14, 12, 14), hw29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr9 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw30 hw120 [((hd14, 12, 14), hw120)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr10 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw23 hw103 [((hd16, 3, 19), hw103)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr8 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw121 hw100 [((hd17, 3, 19), hw100)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr53 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw37 hw122 [((hd13, 12, 14), hw11), ((hd14, 12, 14), hw40)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr13 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw41 hw22 [((hd14, 12, 14), hw22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr14 c hh
  · exact hcsRouteBatches _ hw7 _ _ hw43 hw36 [((hd14, 12, 14), hw36)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr15 c hh

private def hw123 : List (BitVec 32) := [2290649224, 2694881440]

private def hp32i6 : HcsNet 32 32 := hcsSwap32_1_2

private def hw124 : List (BitVec 32) := [4008636142, 4210752250]

private def hd19 : HcsNet 32 16 := (hcsCompose hcsSwap32_1_2 (hcsSlice 16 (by decide +kernel)))

private def hw125 : List (BitVec 16) := [0, 43520, 43690, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr55 : hcsBound (59560 : BitVec 16) hw125 5 :=
  hcsPeelBound hcsP16_3_1 6 14 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

private def hw126 : List (BitVec 16) := [0, 43690, 52428, 61680, 65280, 65450, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr56 : hcsBound (59560 : BitVec 16) hw126 5 :=
  hcsPeelBound hcsP16_3_1 6 14 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

private def hw127 : List (BitVec 32) := [4289396650]

private def hw128 : List (BitVec 32) := [4294945450, 3435921408, 4294954188, 4042260480, 4294963440, 4278190080, 4294967040, 65535]

private def hw129 : List (BitVec 32) := [4294945450, 4294954188, 4278190080, 4294967040, 65535]

private def hw130 : List (BitVec 32) := [858993459, 252645135]

private def hw131 : List (BitVec 32) := [0, 2863311530, 3233857728, 3435973836, 4042322160, 4278255360, 4294901760, 4294967295]

private def hw132 : List (BitVec 32) := [1431655765, 16711935]

private def hw133 : List (BitVec 32) := [2155905152, 2290649224, 2694881440, 4278190080]

private def hw134 : List (BitVec 16) := [0, 43690, 49344, 52428, 60138, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr57 : hcsBound (59560 : BitVec 16) hw134 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw135 : List (BitVec 32) := [3941264106]

private def hw136 : List (BitVec 32) := [4008636142, 4210752250, 858993459, 4244438268, 3422604288, 4291624908, 3435921408, 4294954188, 252645135, 4026593280, 4293984240, 4042260480, 4294963440]

private def hw137 : List (BitVec 32) := [4210752250, 252645135, 4293984240, 4042260480, 4294963440]

private def hd20 : HcsNet 32 16 := (hcsCompose hcsSwap32_0_3 (hcsSlice 0 (by decide +kernel)))

private def hw138 : List (BitVec 32) := [4294945450, 4290838464]

private def hw139 : List (BitVec 32) := [4294945450]

private def hw140 : List (BitVec 32) := [4290838464]

private def hw141 : List (BitVec 32) := [1061109567, 65535]

private def hw142 : List (BitVec 32) := [1061109567]

private def hw143 : List (BitVec 16) := [0, 32896, 43690, 49344, 52428, 61680, 65280, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr58 : hcsBound (43136 : BitVec 16) hw143 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

private def hw144 : List (BitVec 32) := [3221274624]

private def hw145 : List (BitVec 32) := [3233808384]

private def hw146 : List (BitVec 32) := [4294951104]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr59 : hcsBound (3903383552 : BitVec 32) hw131 6 :=
  by
  apply hcsSplitBound _ _ 5 (by decide +kernel)
  intro c hc
  have cover : (hcsMoves hw131).all (fun c => hw132.contains c || (hw133.contains c || (hw135.contains c || (hw136.contains c || (hw21.contains c || (hw127.contains c || (hw103.contains c || (hw138.contains c || (hw141.contains c || (hw144.contains c || (hw145.contains c || (hw146.contains c || (hw44.contains c))))))))))))) = true := by decide +kernel
  have hh := List.all_eq_true.mp cover c hc
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact hcsRouteBatches _ hw131 _ _ hw8 hw132 [((hd13, 9, 11), hw5), ((hd14, 9, 11), hw39)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr3 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw18 hw133 [((hd14, 9, 11), hw113), ((hd15, 9, 13), hw45), ((hd13, 9, 11), hw42)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr6 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw134 hw135 [((hd7, 3, 19), hw135)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr57 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw30 hw136 [((hd14, 9, 11), hw120), ((hd15, 9, 13), hw137), ((hd14, 17, 19), hw100), ((hd15, 17, 21), hw35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr10 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw12 hw21 [((hd14, 9, 11), hw21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr4 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw16 hw127 [((hd14, 9, 11), hw127)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr5 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw23 hw103 [((hd20, 3, 19), hw103)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr8 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw26 hw138 [((hd13, 9, 11), hw139), ((hd14, 9, 11), hw140)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr9 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw37 hw141 [((hd13, 9, 11), hw142), ((hd14, 9, 11), hw40)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr13 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw143 hw144 [((hd20, 3, 19), hw144)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr58 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw41 hw145 [((hd14, 9, 11), hw145)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr14 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw43 hw146 [((hd14, 9, 11), hw146)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr15 c hh
  · exact hcsRouteBatches _ hw131 _ _ hw23 hw44 [((hd7, 3, 19), hw44)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr7 c hh

private def hw147 : List (BitVec 32) := [0, 2863311530, 3435973836, 4042322160, 4244438268, 4278255360, 4294901760, 4294967295]

private def hw148 : List (BitVec 32) := [2290649224, 4008636142, 2694881440, 4210752250, 2829625512, 4278124286, 858993459, 3233857728, 3422604288, 4291624908, 3435921408, 4294954188, 252645135, 4026593280, 4293984240, 4042260480, 4294963440, 50529027, 4227922944, 4294770684, 4244373504, 4294966524]

private def hw149 : List (BitVec 32) := [2290649224, 2829625512, 4227922944]

private def hw150 : List (BitVec 32) := [4008636142, 4278124286, 858993459, 3233857728, 4291624908, 3435921408, 4294954188, 50529027, 4294770684, 4244373504, 4294966524]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr60 : hcsBound (43136 : BitVec 16) hw26 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr61 : hcsBound (59560 : BitVec 16) hw26 4 :=
  hcsThreeNeg _ _ (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr62 : hcsBound (3903383552 : BitVec 32) hw147 6 :=
  by
  apply hcsSplitBound _ _ 5 (by decide +kernel)
  intro c hc
  have cover : (hcsMoves hw147).all (fun c => hw132.contains c || (hw148.contains c || (hw21.contains c || (hw127.contains c || (hw103.contains c || (hw139.contains c || (hw42.contains c || (hw44.contains c || (hw40.contains c))))))))) = true := by decide +kernel
  have hh := List.all_eq_true.mp cover c hc
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact hcsRouteBatches _ hw147 _ _ hw8 hw132 [((hd13, 9, 11), hw5), ((hd14, 9, 11), hw39)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr3 c hh
  · exact hcsRouteBatches _ hw147 _ _ hw30 hw148 [((hd14, 12, 14), hw149), ((hd14, 9, 11), hw150), ((hd15, 10, 14), hw15), ((hd15, 9, 13), hw137), ((hd14, 17, 19), hw100), ((hd15, 17, 21), hw35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr10 c hh
  · exact hcsRouteBatches _ hw147 _ _ hw12 hw21 [((hd14, 9, 11), hw21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr4 c hh
  · exact hcsRouteBatches _ hw147 _ _ hw16 hw127 [((hd14, 9, 11), hw127)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr5 c hh
  · exact hcsRouteBatches _ hw147 _ _ hw26 hw103 [((hd20, 3, 19), hw103)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr60 c hh
  · exact hcsRouteBatches _ hw147 _ _ hw26 hw139 [((hd13, 9, 11), hw139)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr9 c hh
  · exact hcsRouteBatches _ hw147 _ _ hw18 hw42 [((hd13, 9, 11), hw42)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr6 c hh
  · exact hcsRouteBatches _ hw147 _ _ hw26 hw44 [((hd7, 3, 19), hw44)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr61 c hh
  · exact hcsRouteBatches _ hw147 _ _ hw37 hw40 [((hd14, 9, 11), hw40)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr13 c hh

private def hw151 : List (BitVec 32) := [3422604288, 4026593280]

private def hd21 : HcsNet 32 16 := (hcsCompose (hcsCompose (hcsCompose hcsSwap32_0_3 hcsSwap32_1_2) hcsSwap32_2_3) (hcsSlice 0 (by decide +kernel)))

private def hw152 : List (BitVec 16) := [0, 43690, 52428, 61680, 65280, 65484, 65535]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr63 : hcsBound (59560 : BitVec 16) hw152 5 :=
  hcsPeelBound hcsP16_3_1 6 14 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

private def hw153 : List (BitVec 32) := [4291624908, 4293984240]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr64 : hcsBound (59560 : BitVec 16) hw37 5 :=
  hcsPeelBound hcsP16_3_1 6 14 _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr20

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr65 : hcsBound (3903383552 : BitVec 32) hw1 7 :=
  by
  apply hcsSplitBound _ _ 6 (by decide +kernel)
  intro c hc
  have cover : (hcsMoves hw1).all (fun c => hw5.contains c || (hw123.contains c || (hw124.contains c || (hw21.contains c || (hw127.contains c || (hw103.contains c || (hw128.contains c || (hw130.contains c || (hw50.contains c || (hw97.contains c || (hw151.contains c || (hw153.contains c || (hw39.contains c))))))))))))) = true := by decide +kernel
  have hh := List.all_eq_true.mp cover c hc
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hh
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact hcsRouteBatches _ hw1 _ _ hw108 hw5 [((hd7, 3, 19), hw5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr47 c hh
  · exact hcsPermGroup _ hw1 _ _ hw7 [hcsIdent, hp32i6] hw123 (by decide +kernel) hr54 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw16 hw124 [((hd7, 3, 19), hw52), ((hd19, 5, 21), hw96)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr42 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw125 hw21 [((hd7, 3, 19), hw21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr55 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw126 hw127 [((hd7, 3, 19), hw127)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr56 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw30 hw103 [((hd16, 3, 19), hw103)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr44 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw30 hw128 [((hd7, 3, 19), hw129), ((hd7, 5, 21), hw104), ((hd19, 3, 19), hw22), ((hd19, 5, 21), hw36)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr43 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw2 hw130 [((hd19, 5, 21), hw6), ((hd7, 3, 19), hw11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr2 c hh
  · exact hcsPermGroup _ hw1 _ _ hw131 [hcsIdent] hw50 (by decide +kernel) hr59 c hh
  · exact hcsPermGroup _ hw1 _ _ hw147 [hcsIdent] hw97 (by decide +kernel) hr62 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw12 hw151 [((hd17, 3, 19), hw100), ((hd21, 5, 21), hw35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr48 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw152 hw153 [((hd7, 3, 19), hw101), ((hd19, 5, 21), hw29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr63 c hh
  · exact hcsRouteBatches _ hw1 _ _ hw37 hw39 [((hd7, 3, 19), hw39)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr64 c hh

private def hp32i25 : HcsNet 32 32 := (hcsCompose hcsSwap32_0_1 hcsSwap32_3_4)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr66 : hcsBound (3907569664 : BitVec 32) hw1 7 :=
  hcsLookBound hp32i25 _ _ _ _ 7 (by decide +kernel) (by decide +kernel) hr65

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem hr67 : hcsBound (16927035286527985664 : BitVec 64) hw0 8 :=
  hcsPeelBound hcsP64_4_0 9 25 _ _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr66

private theorem flatSide {m e : Nat} (p : Bool → HcsNet m e) (a b : Fin m)
    (W : List (BitVec m)) (sep : ∀ x ∈ W, x.getLsbD a ≠ x.getLsbD b →
      hcsPull (p false) x = 0 ∧ hcsPull (p true) x = BitVec.allOnes e)
    (c : BitVec m) (hc : hcsMade W c) (diff : c.getLsbD a ≠ c.getLsbD b) :
    ∃ i, hcsFlat (hcsPull (p i) c) := by
  rcases hc with hw | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact ⟨false, Or.inl (sep c hw diff).1⟩
  · have ne : x.getLsbD a ≠ x.getLsbD b := by
      intro eq
      apply diff
      simp only [BitVec.getLsbD_not, decide_eq_true a.isLt, decide_eq_true b.isLt,
        Bool.true_and, eq]
    exact ⟨false, Or.inr (by simp [hcsPullNot, (sep x hx ne).1])⟩
  · have ne : x.getLsbD a ≠ x.getLsbD b ∨ y.getLsbD a ≠ y.getLsbD b := by
      by_contra! h
      apply diff
      rcases hv with rfl | rfl <;> simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, h.1, h.2]
    rcases hv with rfl | rfl
    · refine ⟨false, Or.inl ?_⟩
      rcases ne with n | n
      · simp [hcsPullAnd, (sep x hx n).1]
      · simp [hcsPullAnd, (sep y hy n).1]
    · refine ⟨true, Or.inr ?_⟩
      rcases ne with n | n
      · simp [hcsPullOr, (sep x hx n).2]
      · simp [hcsPullOr, (sep y hy n).2]

private theorem addMade {m : Nat} (t v : BitVec m) (d : Nat) (W : List (BitVec m))
    (hc : hcsMade W v) (can : hcsCan t d (v :: W) = true) : hcsCan t (d+1) W = true := by
  by_cases hv : v ∈ W
  · have eq (x : BitVec m) : hcsPull hcsIdent x = x :=
      BitVec.eq_of_getLsbD_eq fun i hi => hcsPullBit hcsIdent x ⟨i,hi⟩
    apply hcsCanStep
    simpa only [eq] using hcsMapCan hcsIdent t d (v :: W) W (by
      intro x hx
      rw [eq]
      rcases List.mem_cons.mp hx with rfl | h
      · exact hv
      · exact h) can
  · rw [hcsCan, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨v, hcsMadeMove _ _ hc hv, can⟩

private theorem saveTwo {m e : Nat} (p : Bool → HcsNet m e) (a b : Fin m)
    (t : BitVec m) (diff : t.getLsbD a ≠ t.getLsbD b)
    (nc : ∀ i, ¬ hcsFlat (hcsPull (p i) t)) (d : Nat) (W : List (BitVec m))
    (T : Bool → List (BitVec e)) (base : ∀ i, 0 ∈ T i ∧ BitVec.allOnes e ∈ T i)
    (sub : ∀ i x, x ∈ W → hcsPull (p i) x ∈ T i)
    (sep : ∀ x ∈ W, x.getLsbD a ≠ x.getLsbD b →
      hcsPull (p false) x = 0 ∧ hcsPull (p true) x = BitVec.allOnes e)
    (can : hcsCan t d W = true) :
    ∃ i j, j + 2 ≤ d ∧ hcsCan (hcsPull (p i) t) j (T i) = true := by
  induction d generalizing W T with
  | zero =>
    exact False.elim (nc false (Or.inl (sep t (List.contains_iff_mem.mp can) diff).1))
  | succ d ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at can
    rcases can with h | ⟨c, hc, h⟩
    · exact False.elim (nc false (Or.inl (sep t (List.contains_iff_mem.mp h) diff).1))
    · have made := hcsMoveMade _ _ hc
      by_cases ds : c.getLsbD a ≠ c.getLsbD b
      · obtain ⟨i, fc⟩ := flatSide p a b W sep c made ds
        have fl (x : BitVec m) (hx : x ∈ W) (ne : x.getLsbD a ≠ x.getLsbD b) :
            hcsFlat (hcsPull (p i) x) := by
          cases i
          · exact Or.inl (sep x hx ne).1
          · exact Or.inr (sep x hx ne).2
        obtain ⟨j, hj, hjc⟩ := hcsDropCan (p i) a b t diff (nc i) d (c :: W) (T i)
          (base i).1 (base i).2 (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact fc.elim (fun eq => eq ▸ (base i).1) (fun eq => eq ▸ (base i).2)
            · exact sub i x hx) (by
            intro x hx ne
            rcases List.mem_cons.mp hx with rfl | hx
            · exact fc
            · exact fl x hx ne) h
        exact ⟨i, j, by omega, hjc⟩
      · let U := fun i => hcsPull (p i) c :: T i
        obtain ⟨i, j, hj, hjc⟩ := ih (c :: W) U
          (fun i => ⟨List.mem_cons_of_mem _ (base i).1, List.mem_cons_of_mem _ (base i).2⟩)
          (by
            intro i x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (sub i x hx)) (by
            intro x hx ne
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (ds ne)
            · exact sep x hx ne) h
        exact ⟨i, j+1, by omega, addMade _ _ _ _ (hcsLiftMade (p i) W (T i) (sub i) c made) hjc⟩

private def pr : Bool → HcsNet 128 64
  | false => hcsSlice 0 (by decide)
  | true => hcsSlice 64 (by decide)

private def full : BitVec 128 := BitVec.ofNat 128 (((16927035286527985664 : Nat) <<< 64) + 16927035286527983616)
private def original : List (BitVec 128) := [0, (NatCast.natCast (((12297829382473034410 : Nat) <<< 64) + 12297829382473034410)), (NatCast.natCast (((14757395258967641292 : Nat) <<< 64) + 14757395258967641292)), (NatCast.natCast (((17361641481138401520 : Nat) <<< 64) + 17361641481138401520)), (NatCast.natCast (((18374966859414961920 : Nat) <<< 64) + 18374966859414961920)), (NatCast.natCast (((18446462603027742720 : Nat) <<< 64) + 18446462603027742720)), (NatCast.natCast (((18446744069414584320 : Nat) <<< 64) + 18446744069414584320)), (NatCast.natCast (((18446744073709551615 : Nat) <<< 64) + 0))]
private def reduced : List (BitVec 64) := [0, 12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 18446744073709551615]
private def cols (i : Fin 7) : BitVec 128 := original.getD (i.val+1) 0
private abbrev target := fun x : Fin 7 → Bool => ((((16927035286527985664 : Nat) <<< 64) + 16927035286527983616) : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

private theorem floorSize : ∀ s, HasCircuitSize 7 target s → 10 ≤ s := by
  apply hcsBridge full target (fun i => i.val) cols original (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro d can
  have nf : ∀ i, hcsPull (pr i) full ≠ 0 ∧ hcsPull (pr i) full ≠ BitVec.allOnes 64 := by
    decide +kernel
  have sb : ∀ i, original.all (fun x => reduced.contains (hcsPull (pr i) x)) = true := by
    decide +kernel
  have sp : original.all (fun x => (x.getLsbD 11 == x.getLsbD 75) ||
      (hcsPull (pr false) x == 0 && hcsPull (pr true) x == BitVec.allOnes 64)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.contains_iff_mem] at sb
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at sp
  obtain ⟨i, j, hj, h⟩ := saveTwo pr 11 75 full (by decide +kernel)
    (fun i hh => hh.elim (nf i).1 (nf i).2) d original (fun _ => reduced)
    (fun _ => by decide +kernel) sb (fun x hx ne => (sp x hx).resolve_left ne) can
  have low : 8 ≤ j := by
    cases i
    · exact hr51 j h
    · exact hr67 j h
  omega

private def witness : Circuit := ⟨[⟨.and, [1,2]⟩, ⟨.and, [1,6]⟩, ⟨.or, [4,8]⟩,
  ⟨.or, [9,7]⟩, ⟨.or, [0,7]⟩, ⟨.or, [1,2]⟩, ⟨.and, [5,12]⟩, ⟨.and, [3,10]⟩,
  ⟨.or, [13,14]⟩, ⟨.and, [11,15]⟩], 16⟩

private theorem mono : Monotone2 witness := by
  intro g h
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_114904

open PEqualNP.Outside.L_meta_114904 in
theorem PEqualNP.Outside.L_meta_114904 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248687857232581554592960015644016640 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248687857232581554592960015644016640 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s hs
  exact ⟨witness, mono, floorSize s hs, by decide +kernel⟩
