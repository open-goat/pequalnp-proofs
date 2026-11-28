import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54111_not
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

inductive PExpr where
  | var (w : Nat)
  | lit (b : Bool)
  | both (a b : PExpr)
  | either (a b : PExpr)
  | neg (a : PExpr)
  deriving DecidableEq

def support : PExpr → Finset Nat
  | .var w => {w}
  | .lit _ => ∅
  | .both a b | .either a b => support a ∪ support b
  | .neg a => support a

def ev : PExpr → Finset Nat → Bool
  | .var w, x => decide (w ∈ x)
  | .lit b, _ => b
  | .both a b, x => ev a x && ev b x
  | .either a b, x => ev a x || ev b x
  | .neg a, x => !ev a x

def replace : PExpr → Nat → PExpr → PExpr
  | .var w, k, r => if w = k then r else .var w
  | .lit b, _, _ => .lit b
  | .both a b, k, r => .both (replace a k r) (replace b k r)
  | .either a b, k, r => .either (replace a k r) (replace b k r)
  | .neg a, k, r => .neg (replace a k r)

def pos : PExpr → Prop
  | .var _ | .lit _ => True
  | .both a b | .either a b => pos a ∧ pos b
  | .neg _ => False

def linear : PExpr → Prop
  | .var _ | .lit _ => True
  | .both a b | .either a b => linear a ∧ linear b ∧ Disjoint (support a) (support b)
  | .neg a => linear a

def nots : PExpr → Nat
  | .var _ | .lit _ => 0
  | .both a b | .either a b => nots a + nots b
  | .neg a => nots a + 1

def wireExpr (n w : Nat) : PExpr := if w < n then .var w else .lit false

def gateExpr (n : Nat) (g : Gate) : PExpr :=
  match g.op, g.inputs with
  | .and, [] => .lit true
  | .or, [] => .lit false
  | .and, [a] | .or, [a] => wireExpr n a
  | .and, a :: b :: _ => .both (wireExpr n a) (wireExpr n b)
  | .or, a :: b :: _ => .either (wireExpr n a) (wireExpr n b)
  | .not, [] => .lit true
  | .not, a :: _ => .neg (wireExpr n a)
  | _, _ => .lit false

def unroll (n : Nat) : List Gate → PExpr → PExpr
  | [], e => e
  | g :: gs, e => replace (unroll (n+1) gs e) n (gateExpr n g)

def outputExpr (n : Nat) (C : Circuit) : PExpr :=
  unroll n C.gates (wireExpr (n + C.size) C.output)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def evalWith : PExpr → (Nat → Bool) → Bool
  | .var w, f => f w
  | .lit b, _ => b
  | .both a b, f => evalWith a f && evalWith b f
  | .either a b, f => evalWith a f || evalWith b f
  | .neg a, f => !evalWith a f

theorem ev_eq_evalWith (e : PExpr) (x : Finset Nat) :
    ev e x = evalWith e (fun w => decide (w ∈ x)) := by
  induction e <;> simp_all [ev, evalWith]

theorem evalWith_replace (e : PExpr) (k : Nat) (r : PExpr) (f : Nat → Bool) :
    evalWith (replace e k r) f =
      evalWith e (fun w => if w = k then evalWith r f else f w) := by
  induction e with
  | var w => by_cases h : w = k <;> simp [replace, evalWith, h]
  | _ => simp_all [replace, evalWith]

theorem bridge_getD_ge (xs : List Bool) (w : Nat) (h : xs.length ≤ w) :
    xs.getD w false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem evalWith_wireExpr (xs : List Bool) (w : Nat) :
    evalWith (wireExpr xs.length w) (fun t => xs.getD t false) = xs.getD w false := by
  by_cases h : w < xs.length
  · simp [wireExpr, evalWith, h]
  · simp [wireExpr, evalWith, h]

def bridgeStep (xs : List Bool) (g : Gate) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map (fun t => xs.getD t false))]

theorem evalWith_gateExpr (xs : List Bool) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hsize : g.inputs.length ≤ 2) :
    evalWith (gateExpr xs.length g) (fun t => xs.getD t false) =
      g.op.eval (g.inputs.map (fun t => xs.getD t false)) := by
  rcases g with ⟨o, ins⟩
  change o = .and ∨ o = .or ∨ o = .not at hop
  change ins.length ≤ 2 at hsize
  rcases ins with _ | ⟨a, ins⟩
  · rcases hop with rfl | rfl | rfl <;> rfl
  rcases ins with _ | ⟨b, tail⟩
  · rcases hop with rfl | rfl | rfl <;>
      simp only [gateExpr, evalWith, evalWith_wireExpr, GateOp.eval, List.map_cons, List.map_nil] <;> simp
  have ht : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hsize; omega)
  subst tail
  rcases hop with rfl | rfl | rfl <;>
    simp only [gateExpr, evalWith, evalWith_wireExpr, GateOp.eval, List.map_cons, List.map_nil] <;> simp

theorem bridge_snoc (xs : List Bool) (b : Bool) (w : Nat) :
    (xs ++ [b]).getD w false = if w = xs.length then b else xs.getD w false := by
  by_cases he : w = xs.length
  · subst w
    simp [List.getD_eq_getElem?_getD]
  · simp only [he, ↓reduceIte]
    by_cases h : w < xs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · rw [bridge_getD_ge (xs ++ [b]) w (by simp; omega), bridge_getD_ge xs w (by omega)]

theorem evalWith_unroll (gs : List Gate) (xs : List Bool) (e : PExpr)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    evalWith (unroll xs.length gs e) (fun t => xs.getD t false) =
      evalWith e (fun t => (gs.foldl bridgeStep xs).getD t false) := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    have hg0 := hg g (by simp)
    have hrest : ∀ a ∈ gs, (a.op = .and ∨ a.op = .or ∨ a.op = .not) ∧ a.inputs.length ≤ 2 :=
      fun a ha => hg a (by simp [ha])
    have hlen : (bridgeStep xs g).length = xs.length + 1 := by simp [bridgeStep]
    have hfun : (fun w => if w = xs.length then evalWith (gateExpr xs.length g)
                    (fun t => xs.getD t false) else xs.getD w false) =
                (fun w => (bridgeStep xs g).getD w false) := by
      funext w
      rw [evalWith_gateExpr xs g hg0.1 hg0.2, bridgeStep, bridge_snoc]
    simp only [unroll, evalWith_replace, hfun, List.foldl_cons]
    rw [← hlen]
    exact ih (bridgeStep xs g) hrest

theorem bridge_fold_len (gs : List Gate) (xs : List Bool) :
    (gs.foldl bridgeStep xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih => simp [ih, bridgeStep, Nat.add_comm, Nat.add_left_comm]

theorem bridge_oneEach_lookup {n m : Nat} (i : Fin n) (j : Fin m) (w : Nat) :
    (oneEach i j).getD w false = true ↔ w = i.val ∨ w = n + j.val := by
  simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
    List.getElem?_ofFn]
  split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega

theorem outputExpr_oneEach {n m : Nat} (C : Circuit) (hC : FanInTwo C) (i : Fin n) (j : Fin m) :
    ev (outputExpr (n+m) C) {i.val, n+j.val} = C.eval (oneEach i j) := by
  let xs := oneEach i j
  have hlen : xs.length = n+m := by simp [xs, oneEach]
  have hfun : (fun w : Nat => decide (w ∈ ({i.val,n+j.val} : Finset Nat))) =
              (fun w : Nat => xs.getD w false) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    change _ ↔ (oneEach i j).getD w false = true
    rw [bridge_oneEach_lookup i j w]
    simp
  have hg : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hm
    obtain ⟨ho, hs⟩ := hC g hm
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ho, hs⟩
  rw [ev_eq_evalWith, hfun, outputExpr, ← hlen, evalWith_unroll C.gates xs _ hg]
  change evalWith (wireExpr (xs.length + C.gates.length) C.output) _ = _
  rw [← bridge_fold_len C.gates xs, evalWith_wireExpr]
  rfl

def atPair {n m : Nat} (i : Fin n) (j : Fin m) : Finset Nat := {i.val, n+j.val}

def supported (S : Finset Nat) (f : Finset Nat → Bool) : Prop :=
  ∀ x y, x ∩ S = y ∩ S → f x = f y

theorem omitted_eq {w t : Nat} (s : Finset Nat) (hw : w ∉ s) :
    ({w,t} : Finset Nat) ∩ s = {t} ∩ s := by
  ext i
  by_cases he : i = w <;> simp_all

def increasing (f : Finset Nat → Bool) : Prop :=
  ∀ x y, x ⊆ y → f x = true → f y = true

theorem expr_agree (e : PExpr) (x y : Finset Nat)
    (h : ∀ w ∈ support e, w ∈ x ↔ w ∈ y) : ev e x = ev e y := by
  induction e with
  | var w => simpa [ev] using (propext (h w (by simp [support])))
  | lit => rfl
  | both a b ia ib =>
    simp only [ev, ia (fun w hw => h w (Finset.mem_union_left _ hw)),
      ib (fun w hw => h w (Finset.mem_union_right _ hw))]
  | either a b ia ib =>
    simp only [ev, ia (fun w hw => h w (Finset.mem_union_left _ hw)),
      ib (fun w hw => h w (Finset.mem_union_right _ hw))]
  | neg a ia => simp only [ev, ia h]

theorem expr_supported (e : PExpr) : supported (support e) (ev e) := by
  intro x y hx
  apply expr_agree
  intro w hw
  have hiff : w ∈ x ∩ support e ↔ w ∈ y ∩ support e := by rw [hx]
  simpa [hw] using hiff

theorem expr_pos_mono (e : PExpr) (h : pos e) : increasing (ev e) := by
  induction e with
  | var w =>
    intro x y hsub hx
    simp only [ev, decide_eq_true_eq] at hx ⊢
    exact hsub hx
  | lit =>
    intro x y _ hx
    exact hx
  | both a b ia ib =>
    intro x y hsub hx
    simp only [ev, Bool.and_eq_true] at hx ⊢
    exact ⟨ia h.1 x y hsub hx.1, ib h.2 x y hsub hx.2⟩
  | either a b ia ib =>
    intro x y hsub hx
    simp only [ev, Bool.or_eq_true] at hx ⊢
    exact hx.imp (ia h.1 x y hsub) (ib h.2 x y hsub)
  | neg => exact h.elim

open PEqualNP.CircuitLowerBounds

private theorem cone_distribute {p a b c d z : Prop} :
    (((p ∧ a) ∨ (c ∧ z)) ∨ ((p ∧ b) ∨ (d ∧ z))) ↔
    ((p ∧ (a ∨ b)) ∨ ((c ∨ d) ∧ z)) := by tauto

theorem cone_mem_replace (e r : PExpr) (k i : Nat) :
    i ∈ support (replace e k r) ↔
      (i ≠ k ∧ i ∈ support e) ∨ (k ∈ support e ∧ i ∈ support r) := by
  induction e with
  | var w =>
    by_cases h : w = k
    · subst w; simp [replace, support]
    · simp [replace, support, h, Ne.symm h]; rintro rfl; exact h
  | lit b => simp [replace, support]
  | neg e he => simpa [replace, support] using he
  | both a b ha hb =>
    simp only [replace, support, Finset.mem_union, ha, hb]; exact cone_distribute
  | either a b ha hb =>
    simp only [replace, support, Finset.mem_union, ha, hb]; exact cone_distribute

theorem cone_replace_miss (e r : PExpr) (k : Nat) (h : k ∉ support e) :
    replace e k r = e := by
  induction e with
  | var w => have hn : w ≠ k := by simpa [support, eq_comm] using h
             simp [replace, hn]
  | lit b => rfl
  | neg e ih => simp [replace, ih h]
  | both a b ha hb =>
    have hh := Finset.notMem_union.mp h
    simp [replace, ha hh.1, hb hh.2]
  | either a b ha hb =>
    have hh := Finset.notMem_union.mp h
    simp [replace, ha hh.1, hb hh.2]

theorem cone_support_hit {e r : PExpr} {k : Nat} (h : k ∈ support e) :
    support (replace e k r) = (support e).erase k ∪ support r := by
  ext i
  simp [cone_mem_replace, Finset.mem_erase, h]

theorem cone_pos_replace {e r : PExpr} {k : Nat} (he : pos e) (hr : pos r) :
    pos (replace e k r) := by
  induction e with
  | var w => by_cases h : w = k <;> simp [replace, h, pos, hr]
  | lit b => simp [replace, pos]
  | neg _ _ => exact False.elim he
  | both a b ha hb => exact ⟨ha he.1, hb he.2⟩
  | either a b ha hb => exact ⟨ha he.1, hb he.2⟩

theorem cone_zero_nots {e : PExpr} (he : pos e) : nots e = 0 := by
  induction e with
  | var w => rfl
  | lit b => rfl
  | neg e _ => exact False.elim he
  | both a b ha hb => simp [nots, ha he.1, hb he.2]
  | either a b ha hb => simp [nots, ha he.1, hb he.2]

private theorem cone_pair_disjoint {a b r : PExpr} {k : Nat}
    (hab : Disjoint (support a) (support b))
    (hd : Disjoint ((support a ∪ support b).erase k) (support r)) :
    Disjoint (support (replace a k r)) (support (replace b k r)) := by
  apply Finset.disjoint_left.mpr
  intro i ha hb
  rw [cone_mem_replace] at ha hb
  have H := Finset.disjoint_left.mp hab
  have D := Finset.disjoint_left.mp hd
  rcases ha with ⟨iak, ia⟩ | ⟨ka, ir⟩ <;> rcases hb with ⟨ibk, ib⟩ | ⟨kb, ir'⟩
  · exact H ia ib
  · exact D (Finset.mem_erase.mpr ⟨iak, Finset.mem_union_left _ ia⟩) ir'
  · exact D (Finset.mem_erase.mpr ⟨ibk, Finset.mem_union_right _ ib⟩) ir
  · exact H ka kb

theorem cone_linear_replace {e r : PExpr} {k : Nat} (he : linear e) (hr : linear r)
    (hd : Disjoint ((support e).erase k) (support r)) : linear (replace e k r) := by
  induction e with
  | var w => by_cases h : w = k <;> simp [replace, h, linear, hr]
  | lit b => trivial
  | neg a ha => exact ha he hd
  | both a b ha hb | either a b ha hb =>
    obtain ⟨la,lb,d⟩ := he
    exact ⟨ha la (hd.mono_left (Finset.erase_subset_erase _ Finset.subset_union_left)),
      hb lb (hd.mono_left (Finset.erase_subset_erase _ Finset.subset_union_right)),
      cone_pair_disjoint d hd⟩

theorem cone_nots_replace {e r : PExpr} {k : Nat} (he : linear e) :
    nots (replace e k r) = nots e + (if k ∈ support e then nots r else 0) := by
  induction e with
  | var w => by_cases h : w = k <;> simp [replace, h, Ne.symm, support, nots]
  | lit b => simp [replace, support, nots]
  | neg a ha =>
    by_cases h : k ∈ support a <;> simp [replace, nots, support, ha he, h, Nat.add_right_comm]
  | both a b ha hb | either a b ha hb =>
    obtain ⟨la,lb,d⟩ := he
    have hh := Finset.disjoint_left.mp d
    simp only [replace, nots, support, Finset.mem_union, ha la, hb lb]
    by_cases h1 : k ∈ support a <;> by_cases h2 : k ∈ support b <;> simp_all <;> omega

structure ConeBudget (e : PExpr) (s : Nat) : Prop where
  cap : (support e).card ≤ s+1
  full : (support e).card = s+1 → pos e ∧ linear e
  tight : (support e).card = s → pos e ∨ (linear e ∧ nots e = 1)

structure ConeGateShape (r : PExpr) : Prop where
  cap : (support r).card ≤ 2
  full : (support r).card = 2 → pos r ∧ linear r
  neg : ¬ pos r → (support r).card ≤ 1 ∧ linear r ∧ nots r = 1

theorem cone_budget_step {e r : PExpr} {k s : Nat}
    (he : ConeBudget e s) (hr : ConeGateShape r) : ConeBudget (replace e k r) (s+1) := by
  by_cases hk : k ∈ support e
  · have hs := cone_support_hit (r := r) hk
    have hcard : ((support e).erase k).card + 1 = (support e).card :=
      Finset.card_erase_add_one hk
    have hu := Finset.card_union_le ((support e).erase k) (support r)
    have hCap := he.cap
    have rCap := hr.cap
    have dis : (support (replace e k r)).card = ((support e).erase k).card + (support r).card →
        Disjoint ((support e).erase k) (support r) := by
      rw [hs]; exact Finset.card_union_eq_card_add_card.mp
    refine ⟨?_, ?_, ?_⟩
    · rw [hs]; omega
    · intro h
      have h' := h; rw [hs] at h'
      have eqe : (support e).card=s+1 := by omega
      have eqr : (support r).card=2 := by omega
      obtain ⟨pe,le⟩ := he.full eqe
      obtain ⟨pr,lr⟩ := hr.full eqr
      exact ⟨cone_pos_replace pe pr, cone_linear_replace le lr (dis (by omega))⟩
    · intro h
      have h' := h; rw [hs] at h'
      by_cases eqe : (support e).card = s+1
      · obtain ⟨pe,le⟩ := he.full eqe
        by_cases pr : pos r
        · exact Or.inl (cone_pos_replace pe pr)
        · obtain ⟨cr,lr,nr⟩ := hr.neg pr
          exact Or.inr ⟨cone_linear_replace le lr (dis (by omega)), by
            rw [cone_nots_replace le, ite_eq_left hk, cone_zero_nots pe, nr]⟩
      · have es : (support e).card=s := by omega
        obtain ⟨pr,lr⟩ := hr.full (by omega)
        rcases he.tight es with pe | ⟨le,ne⟩
        · exact Or.inl (cone_pos_replace pe pr)
        · exact Or.inr ⟨cone_linear_replace le lr (dis (by omega)), by
            rw [cone_nots_replace le, ite_eq_left hk, ne, cone_zero_nots pr]⟩
  · rw [cone_replace_miss e r k hk]
    have hc := he.cap
    exact ⟨by omega, by omega, fun h => Or.inl (he.full h).1⟩

private def ConeAtom (e : PExpr) : Prop := (support e).card ≤ 1 ∧ pos e ∧ linear e

private theorem cone_lit_atom (b : Bool) : ConeAtom (.lit b) := by
  simp [ConeAtom, support, pos, linear]

private theorem cone_wire_atom (n i : Nat) : ConeAtom (wireExpr n i) := by
  by_cases h : i < n <;> simp [ConeAtom, wireExpr, h, support, pos, linear]

private theorem cone_atom_shape {e : PExpr} (h : ConeAtom e) : ConeGateShape e :=
  ⟨by have := h.1; omega, fun _ => h.2, fun bad => False.elim (bad h.2.1)⟩

private theorem cone_neg_shape {e : PExpr} (h : ConeAtom e) : ConeGateShape (.neg e) := by
  have hc := h.1
  refine ⟨by change (support e).card ≤ 2; omega, ?_, ?_⟩
  · intro hbad; change (support e).card = 2 at hbad; omega
  · intro _; exact ⟨hc, h.2.2, by simp [nots, cone_zero_nots h.2.1]⟩

private theorem cone_atoms_union {a b : PExpr} (ha : ConeAtom a) (hb : ConeAtom b) :
    (support a ∪ support b).card ≤ 2 ∧
    ((support a ∪ support b).card = 2 → Disjoint (support a) (support b)) := by
  have h := Finset.card_union_le (support a) (support b)
  have a' := ha.1
  have b' := hb.1
  exact ⟨by omega, fun eq => Finset.card_union_eq_card_add_card.mp (by omega)⟩

private theorem cone_both_shape {a b : PExpr} (ha : ConeAtom a) (hb : ConeAtom b) :
    ConeGateShape (.both a b) :=
  ⟨(cone_atoms_union ha hb).1,
    fun eq => ⟨⟨ha.2.1,hb.2.1⟩, ha.2.2, hb.2.2, (cone_atoms_union ha hb).2 eq⟩,
    fun bad => False.elim (bad ⟨ha.2.1,hb.2.1⟩)⟩

private theorem cone_either_shape {a b : PExpr} (ha : ConeAtom a) (hb : ConeAtom b) :
    ConeGateShape (.either a b) :=
  ⟨(cone_atoms_union ha hb).1,
    fun eq => ⟨⟨ha.2.1,hb.2.1⟩, ha.2.2, hb.2.2, (cone_atoms_union ha hb).2 eq⟩,
    fun bad => False.elim (bad ⟨ha.2.1,hb.2.1⟩)⟩

private theorem cone_gate_shape (n : Nat) (g : Gate) : ConeGateShape (gateExpr n g) := by
  rcases g with ⟨op, xs⟩
  cases op <;> rcases xs with _ | ⟨a, _ | ⟨b,t⟩⟩ <;>
    first
    | exact cone_atom_shape (cone_lit_atom _)
    | exact cone_atom_shape (cone_wire_atom _ _)
    | exact cone_neg_shape (cone_wire_atom _ _)
    | exact cone_both_shape (cone_wire_atom _ _) (cone_wire_atom _ _)
    | exact cone_either_shape (cone_wire_atom _ _) (cone_wire_atom _ _)

private theorem cone_unroll_budget (n : Nat) (gs : List Gate) (e : PExpr) (t : Nat)
    (he : ConeBudget e t) : ConeBudget (unroll n gs e) (t + gs.length) := by
  induction gs generalizing n with
  | nil => simpa [unroll] using he
  | cons g gs ih =>
    have hh := cone_budget_step (k := n) (ih (n+1)) (cone_gate_shape n g)
    simpa [unroll, Nat.add_assoc] using hh

theorem cone_output_budget (n : Nat) (C : Circuit) : ConeBudget (outputExpr n C) C.size := by
  let e := wireExpr (n+C.size) C.output
  have h : ConeAtom e := cone_wire_atom _ _
  have he : ConeBudget e 0 := ⟨h.1, fun _ => h.2, fun _ => Or.inl h.2.1⟩
  simpa [outputExpr, e, Circuit.size] using cone_unroll_budget n C.gates e 0 he

abbrev State := BitVec 4 × BitVec 8

def pack {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem pack_bit {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (pack f).getLsbD i.val = f i := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem pack_and {n : Nat} (f g : Fin n → Bool) :
    pack (fun i => f i && g i) = pack f &&& pack g := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and]
  exact (pack_bit _ ⟨j,hj⟩).trans (congrArg₂ Bool.and (pack_bit f ⟨j,hj⟩).symm (pack_bit g ⟨j,hj⟩).symm)

theorem pack_or {n : Nat} (f g : Fin n → Bool) :
    pack (fun i => f i || g i) = pack f ||| pack g := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_or]
  exact (pack_bit _ ⟨j,hj⟩).trans (congrArg₂ Bool.or (pack_bit f ⟨j,hj⟩).symm (pack_bit g ⟨j,hj⟩).symm)

def tests : Fin 8 → Finset (Fin 4) := ![{0}, {1}, {2}, {3}, {0,2}, {0,3}, {1,2}, {1,3}]
def corner : Fin 8 → Bool := ![false,false,false,false,true,true,true,false]
def profile (w : Fin 4 → Nat) (e : PExpr) : State :=
  (pack fun j => decide (w j ∈ support e), pack fun i => ev e ((tests i).image w))
def varState (j : Fin 4) : State := (pack fun k => decide (k=j), pack fun i => decide (j ∈ tests i))
def constState (b : Bool) : State := (pack fun _ => false, pack fun _ => b)
def both (a b : State) : State := (a.1 ||| b.1, a.2 &&& b.2)
def either (a b : State) : State := (a.1 ||| b.1, a.2 ||| b.2)

def tables (s : BitVec 4) : List (BitVec 8) :=
  match s.toNat with
  | 0 => [0, 255]
  | 1 => [0, 49, 255]
  | 2 => [0, 194, 255]
  | 3 => [0, 49, 194, 243, 255]
  | 4 => [0, 84, 255]
  | 5 => [0, 16, 49, 84, 117, 255]
  | 6 => [0, 64, 84, 194, 214, 255]
  | 7 => [0, 16, 49, 64, 80, 84, 113, 117, 194, 210, 214, 243, 247, 255]
  | 8 => [0, 168, 255]
  | 9 => [0, 32, 49, 168, 185, 255]
  | 10 => [0, 128, 168, 194, 234, 255]
  | 11 => [0, 32, 49, 128, 160, 168, 177, 185, 194, 226, 234, 243, 251, 255]
  | 12 => [0, 84, 168, 252, 255]
  | 13 => [0, 16, 32, 48, 49, 84, 116, 117, 168, 184, 185, 252, 253, 255]
  | 14 => [0, 64, 84, 128, 168, 192, 194, 212, 214, 232, 234, 252, 254, 255]
  | 15 => [0, 16, 32, 48, 49, 64, 80, 84, 96, 113, 116, 117, 128, 144, 160, 168, 177, 184, 185, 192, 194, 210, 212, 214, 226, 232, 234, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
  | _ => []

def Known (a : State) : Prop := a.2 ∈ tables a.1
theorem vars_ok : ∀ i, Known (varState i) := by unfold Known; decide +kernel
theorem const_ok : ∀ b, Known (constState b) := by unfold Known; decide +kernel

def block (s t : BitVec 4) : Bool :=
  (s &&& t != 0) || (tables s).all fun x => (tables t).all fun y =>
    decide (x &&& y ∈ tables (s ||| t)) && decide (x ||| y ∈ tables (s ||| t))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem blocks : ∀ s t : BitVec 4, block s t = true := by decide +kernel
theorem corner_absent : ∀ s : BitVec 4, pack corner ∉ tables s := by decide +kernel

theorem combine_ok {a b : State} (ha : Known a) (hb : Known b) (hd : a.1 &&& b.1 = 0) :
    Known (both a b) ∧ Known (either a b) := by
  have proven := blocks a.1 b.1
  simp only [block, hd, bne_self_eq_false, Bool.false_or] at proven
  have checked := List.all_eq_true.mp (List.all_eq_true.mp proven a.2 ha) b.2 hb
  simpa [Known, both, either] using checked

theorem profile_both (w : Fin 4 → Nat) (a b : PExpr) :
    profile w (.both a b) = both (profile w a) (profile w b) := by
  apply Prod.ext
  · simpa only [profile, support, both, Finset.mem_union, Bool.decide_or] using
      (pack_or (fun j => decide (w j ∈ support a)) (fun j => decide (w j ∈ support b)))
  · exact pack_and _ _

theorem profile_either (w : Fin 4 → Nat) (a b : PExpr) :
    profile w (.either a b) = either (profile w a) (profile w b) := by
  apply Prod.ext
  · simpa only [profile, support, either, Finset.mem_union, Bool.decide_or] using
      (pack_or (fun j => decide (w j ∈ support a)) (fun j => decide (w j ∈ support b)))
  · exact pack_or _ _

theorem profile_disjoint (w : Fin 4 → Nat) {a b : PExpr} (hd : Disjoint (support a) (support b)) :
    (profile w a).1 &&& (profile w b).1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change ((_ &&& _ : BitVec 4).getLsbD j) = (0#4).getLsbD j
  rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  change ((pack (fun i => decide (w i ∈ support a))).getLsbD j &&
    (pack (fun i => decide (w i ∈ support b))).getLsbD j) = false
  rw [pack_bit _ (⟨j,hj⟩ : Fin 4), pack_bit _ (⟨j,hj⟩ : Fin 4)]
  by_cases ha : w ⟨j,hj⟩ ∈ support a
  · simp [ha, Finset.disjoint_left.mp hd ha]
  · simp [ha]

theorem profile_mem (w : Fin 4 → Nat) (hw : Function.Injective w) (e : PExpr)
    (hp : pos e) (hl : linear e) : Known (profile w e) := by
  induction e with
  | lit b => simpa [profile, support, ev, constState] using const_ok b
  | var t =>
    by_cases h : ∃ j, w j = t
    · obtain ⟨j,rfl⟩ := h
      simpa [profile, support, ev, varState, hw.eq_iff, Finset.mem_image,
        show (∀ i, (∃ a ∈ tests i, w a = w j) ↔ j ∈ tests i) by simp [hw.eq_iff]] using vars_ok j
    · have hn (j) : w j ≠ t := fun eq => h ⟨j,eq⟩
      simpa [profile, support, ev, constState, hn, Finset.mem_image] using const_ok false
  | neg _ _ => exact hp.elim
  | both a b ia ib =>
    rw [profile_both]
    exact (combine_ok (ia hp.1 hl.1) (ib hp.2 hl.2.1) (profile_disjoint w hl.2.2)).1
  | either a b ia ib =>
    rw [profile_either]
    exact (combine_ok (ia hp.1 hl.1) (ib hp.2 hl.2.1) (profile_disjoint w hl.2.2)).2

theorem not_corner (w : Fin 4 → Nat) (hw : Function.Injective w) (e : PExpr)
    (hp : pos e) (hl : linear e) (h : ∀ i, ev e ((tests i).image w) = corner i) : False := by
  have possible : (profile w e).2 ∈ tables (profile w e).1 := profile_mem w hw e hp hl
  have eq : (profile w e).2 = pack corner := congrArg pack (funext h)
  exact corner_absent _ (eq ▸ possible)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem monotone_fan {C : Circuit} (h : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨ho,sz⟩ := h g hg
  refine ⟨?_,sz⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
  tauto

theorem pos_wire (n i : Nat) : pos (wireExpr n i) := by
  unfold wireExpr
  split <;> trivial

theorem pos_gate (n : Nat) (g : Gate) (op : g.op = .and ∨ g.op = .or) : pos (gateExpr n g) := by
  obtain ⟨o,is⟩ := g
  change o = .and ∨ o = .or at op
  rcases op with rfl | rfl <;> rcases is with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;>
    simp [gateExpr, pos, pos_wire]

theorem pos_unroll (n : Nat) (gs : List Gate) (e : PExpr)
    (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) (he : pos e) : pos (unroll n gs e) := by
  induction gs generalizing n e with
  | nil => exact he
  | cons g gs ih =>
    exact cone_pos_replace (ih (n+1) e (fun k hk => hg k (List.mem_cons_of_mem _ hk)) he)
      (pos_gate n g (hg g (List.mem_cons_self ..)))

theorem monotone_expr {C : Circuit} (h : Monotone2 C) (n : Nat) : pos (outputExpr n C) := by
  apply pos_unroll _ _ _ _ (pos_wire _ _)
  intro g hg
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (h g hg).1

def NeedsRows {n m : Nat} (A : Fin n → Fin m → Bool) : Prop :=
  ∀ i, ∃ j k, A i j = true ∧ A k j = false
def NeedsCols {n m : Nat} (A : Fin n → Fin m → Bool) : Prop :=
  ∀ j, ∃ i k, A i j = true ∧ A i k = false

theorem input_count {n m : Nat} (A : Fin n → Fin m → Bool)
    (hr : NeedsRows A) (hc : NeedsCols A) (e : PExpr) (hp : pos e)
    (eqs : ∀ i j, ev e (atPair i j) = A i j) : n + m ≤ (support e).card := by
  have inc := expr_pos_mono e hp
  have observes := expr_supported e
  have rows (i : Fin n) : i.val ∈ support e := by
    by_contra absent
    obtain ⟨j,k,hij,hkj⟩ := hr i
    have he : ev e (atPair i j) = ev e {n+j.val} := observes _ _ (omitted_eq _ absent)
    have yes := inc _ (atPair k j) (by simp [atPair]) (he.symm.trans ((eqs i j).trans hij))
    rw [eqs,hkj] at yes
    contradiction
  have cols (j : Fin m) : n+j.val ∈ support e := by
    by_contra absent
    obtain ⟨i,k,hij,hik⟩ := hc j
    have he : ev e (atPair i j) = ev e {i.val} := by
      apply observes
      simpa only [atPair, Finset.pair_comm i.val] using omitted_eq (t := i.val) _ absent
    have yes := inc _ (atPair i k) (by simp [atPair]) (he.symm.trans ((eqs i j).trans hij))
    rw [eqs,hik] at yes
    contradiction
  have incl : Finset.range (n+m) ⊆ support e := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    by_cases h : t < n
    · exact rows ⟨t,h⟩
    · have hj : t-n < m := by omega
      have hsub : n+(t-n)=t := by omega
      simpa only [hsub] using cols ⟨t-n,hj⟩
  simpa using Finset.card_le_card incl

def HasCorner {n m : Nat} (A : Fin n → Fin m → Bool) : Prop :=
  ∃ (r s : Fin n) (c d : Fin m), r ≠ s ∧ c ≠ d ∧
    A r c = true ∧ A r d = true ∧ A s c = true ∧ A s d = false ∧
    (∃ j, A r j = false) ∧ (∃ i, A i c = false)

theorem row_single_false {n m : Nat} {A : Fin n → Fin m → Bool} (e : PExpr)
    (hp : pos e) (eqs : ∀ i j, ev e (atPair i j) = A i j)
    (i : Fin n) (j : Fin m) (h : A i j = false) : ev e {i.val} = false := by
  cases hx : ev e {i.val} with
  | false => rfl
  | true =>
    have y := expr_pos_mono e hp _ (atPair i j) (by simp [atPair]) hx
    rw [eqs,h] at y
    contradiction

theorem col_single_false {n m : Nat} {A : Fin n → Fin m → Bool} (e : PExpr)
    (hp : pos e) (eqs : ∀ i j, ev e (atPair i j) = A i j)
    (i : Fin n) (j : Fin m) (h : A i j = false) : ev e {n+j.val} = false := by
  cases hx : ev e {n+j.val} with
  | false => rfl
  | true =>
    have y := expr_pos_mono e hp _ (atPair i j) (by simp [atPair]) hx
    rw [eqs,h] at y
    contradiction

theorem corner_forbids_linear {n m : Nat} {A : Fin n → Fin m → Bool} (hcorner : HasCorner A)
    (e : PExpr) (hp : pos e) (hl : linear e) (eqs : ∀ i j, ev e (atPair i j) = A i j) : False := by
  obtain ⟨r,s,c,d,hrs,hcd,rc,rd,sc,sd,⟨j,hj⟩,⟨i,hi⟩⟩ := hcorner
  let w : Fin 4 → Nat := ![r.val,s.val,n+c.val,n+d.val]
  have rne : r.val ≠ s.val := fun h => hrs (Fin.ext h)
  have cne : c.val ≠ d.val := fun h => hcd (Fin.ext h)
  have rlt := r.isLt
  have slt := s.isLt
  have inj : Function.Injective w := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp [w] at hxy ⊢ <;> omega
  have r0 := row_single_false e hp eqs r j hj
  have s0 := row_single_false e hp eqs s d sd
  have c0 := col_single_false e hp eqs i c hi
  have d0 := col_single_false e hp eqs s d sd
  have rc' := (eqs r c).trans rc
  have rd' := (eqs r d).trans rd
  have sc' := (eqs s c).trans sc
  have sd' := (eqs s d).trans sd
  simp only [atPair] at rc' rd' sc' sd'
  apply not_corner w inj e hp hl
  intro k
  fin_cases k <;> simp [tests, w, corner, r0, s0, c0, d0, rc', rd', sc', sd']

theorem gate_floor {n m : Nat} (A : Fin n → Fin m → Bool)
    (hr : NeedsRows A) (hc : NeedsCols A) (hcorner : HasCorner A)
    (C : Circuit) (hAO : Monotone2 C) (rep : Represents A C) : n+m ≤ C.size := by
  let e := outputExpr (n+m) C
  have eqs (i : Fin n) (j : Fin m) : ev e (atPair i j) = A i j :=
    (outputExpr_oneEach C (monotone_fan hAO) i j).trans (rep i j)
  have hp : pos e := monotone_expr hAO _
  have lower := input_count A hr hc e hp eqs
  have structureBound : ConeBudget e C.size := cone_output_budget (n+m) C
  have cap := structureBound.cap
  by_contra! bad
  have saturated : (support e).card = C.size+1 := by omega
  exact corner_forbids_linear hcorner e hp (structureBound.full saturated).2 eqs

theorem target_floor (C : Circuit) (hAO : Monotone2 C) (rep : Represents (fun (u : Fin 4) (v : Fin 6) => (1883639 : ℕ).testBit (6 * u.val + v.val)) C) : 10 ≤ C.size := by
  apply gate_floor (fun (u : Fin 4) (v : Fin 6) => (1883639 : ℕ).testBit (6 * u.val + v.val))
  · unfold NeedsRows
    decide +kernel
  · unfold NeedsCols
    decide +kernel
  · unfold HasCorner
    decide +kernel
  · exact hAO
  · exact rep

end PEqualNP.Outside.L_meta_54111_not

open PEqualNP.Outside.L_meta_54111_not in
theorem PEqualNP.Outside.L_meta_54111_not : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1883639 : ℕ).testBit (6 * u.val + v.val)) 9) := by
  rintro ⟨C, hao, size, rep⟩
  have lower := target_floor C hao rep
  omega
