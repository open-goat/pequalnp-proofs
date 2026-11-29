import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_75645_aux

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem input_support {n w : ℕ} (h : w < n) :
    (inputSupps n).getD w ∅ = {⟨w, h⟩} := by
  simp [inputSupps, h]

theorem input_bit {n w : ℕ} (x : Fin n → Bool) (h : w < n) :
    (List.ofFn x).getD w false = x ⟨w, h⟩ := by
  simp [h]

abbrev Support := Finset (Fin 10)
abbrev Trace := Bool × Bool × Bool × Bool

def quiet (v : Trace) : Prop := v.1 = v.2.1 ∧ v.2.2.1 = v.2.2.2

def oneSign (v : Trace) : Prop :=
  (v.1 = true ∧ v.2.1 = false → ¬ (v.2.2.1 = false ∧ v.2.2.2 = true)) ∧
  (v.1 = false ∧ v.2.1 = true → ¬ (v.2.2.1 = true ∧ v.2.2.2 = false))

instance (v : Trace) : Decidable (quiet v) := by unfold quiet; infer_instance
instance (v : Trace) : Decidable (oneSign v) := by unfold oneSign; infer_instance

def traceNot (a : Trace) : Trace := (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2)

def traceBin (b : Bool) (a c : Trace) : Trace :=
  let f := if b then (· && ·) else (· || ·)
  (f a.1 c.1, f a.2.1 c.2.1, f a.2.2.1 c.2.2.1, f a.2.2.2 c.2.2.2)

theorem quiet_not : ∀ a, quiet a → quiet (traceNot a) := by decide +kernel
theorem sign_not : ∀ a, oneSign a → oneSign (traceNot a) := by decide +kernel
theorem quiet_bin : ∀ b a c, quiet a → quiet c → quiet (traceBin b a c) := by decide +kernel
theorem sign_bin : ∀ b a c, oneSign a → oneSign c → (quiet a ∨ quiet c) →
    oneSign (traceBin b a c) := by decide +kernel

def joint (S : ℕ → Support) (W : Finset ℕ) : Support := W.biUnion S

def pairwise (S : ℕ → Support) (W : Finset ℕ) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a ≠ b → Disjoint (S a) (S b)

def Stable (k : Fin 10) (S : ℕ → Support) (v : ℕ → Trace) : Prop :=
  ∀ a, k ∉ S a → quiet (v a)

def Tight (t : ℕ) (S : ℕ → Support) (v : ℕ → Trace) : Prop :=
  ∀ W, (joint S W).card ≤ t + W.card ∧
    ((joint S W).card = t + W.card → pairwise S W ∧ ∀ a ∈ W, oneSign (v a))

theorem tight_step {t i d : ℕ} {S : ℕ → Support} {v : ℕ → Trace}
    (old : Tight t S v) (R : Finset ℕ) (w : Trace) (hr : R.card ≤ d + 1)
    (one : (∀ a ∈ R, oneSign (v a)) → pairwise S R → oneSign w) :
    Tight (t + d) (Function.update S i (joint S R)) (Function.update v i w) := by
  intro W
  by_cases hi : i ∈ W
  · let E := W.erase i ∪ R
    have covered : joint (Function.update S i (joint S R)) W ⊆ joint S E := by
      intro a ha
      unfold joint at ha ⊢
      rcases Finset.mem_biUnion.mp ha with ⟨j, hj, haj⟩
      by_cases hij : j = i
      · subst j
        rw [Function.update_self] at haj
        obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp haj
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_union_right _ hb, hab⟩
      · rw [Function.update_of_ne hij] at haj
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hij, hj⟩), haj⟩
    have cardSub := Finset.card_le_card covered
    have cardE : E.card ≤ (W.erase i).card + R.card := Finset.card_union_le _ _
    have eraseCard := Finset.card_erase_of_mem hi
    have pos := Finset.card_pos.mpr ⟨_, hi⟩
    obtain ⟨bound, eqGood⟩ := old E
    refine ⟨by omega, ?_⟩
    intro he
    have ec : E.card = (W.erase i).card + R.card := by omega
    have disj : Disjoint (W.erase i) R := by
      change (W.erase i ∪ R).card = _ at ec
      have eq := Finset.card_union_add_card_inter (W.erase i) R
      have hz : ((W.erase i) ∩ R).card = 0 := by omega
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
    obtain ⟨apart, allOne⟩ := eqGood (by omega)
    have exR {a : ℕ} (ha : a ∈ R) : a ∈ E := Finset.mem_union_right _ ha
    have exOld {a : ℕ} (ha : a ∈ W) (hne : a ≠ i) : a ∈ E :=
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, ha⟩)
    have joined {a : ℕ} (ha : a ∈ W) (hna : a ≠ i) : Disjoint (joint S R) (S a) := by
      apply Finset.disjoint_left.mpr
      intro k hK hk
      obtain ⟨b, hb, hkb⟩ := Finset.mem_biUnion.mp hK
      have hne : b ≠ a := fun e => Finset.disjoint_left.mp disj
        (Finset.mem_erase.mpr ⟨hna, ha⟩) (e ▸ hb)
      exact Finset.disjoint_left.mp (apart b (exR hb) a (exOld ha hna) hne) hkb hk
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      by_cases ai : a = i
      · subst a
        simpa [Function.update_of_ne hab.symm] using joined hb hab.symm
      by_cases bi : b = i
      · subst b
        simpa [Function.update_of_ne ai] using (joined ha ai).symm
      simpa [Function.update_of_ne ai, Function.update_of_ne bi] using
        apart a (exOld ha ai) b (exOld hb bi) hab
    · intro a ha
      by_cases ai : a = i
      · subst a
        simpa using one (fun a ha => allOne a (exR ha))
          (fun a ha b hb => apart a (exR ha) b (exR hb))
      · simpa [Function.update_of_ne ai] using allOne a (exOld ha ai)
  · have hEq : joint (Function.update S i (joint S R)) W = joint S W := by
      unfold joint
      apply Finset.biUnion_congr rfl
      intro j hj
      have ne : j ≠ i := by
        intro h
        subst j
        exact hi hj
      exact Function.update_of_ne ne _ _
    rw [hEq]
    obtain ⟨bound, good⟩ := old W
    refine ⟨by omega, ?_⟩
    intro eq
    obtain ⟨apart, each⟩ := good (by omega)
    have ne {a : ℕ} (ha : a ∈ W) : a ≠ i := fun e => hi (e ▸ ha)
    exact ⟨fun a ha b hb h => by simpa [Function.update_of_ne (ne ha), Function.update_of_ne (ne hb)] using apart a ha b hb h,
      fun a ha => by simpa [Function.update_of_ne (ne ha)] using each a ha⟩

theorem stable_step {k : Fin 10} {i : ℕ} {S : ℕ → Support} {v : ℕ → Trace}
    (old : Stable k S v) (R : Finset ℕ) (w : Trace)
    (quietOut : (∀ a ∈ R, quiet (v a)) → quiet w) :
    Stable k (Function.update S i (joint S R)) (Function.update v i w) := by
  intro a ha
  by_cases e : a = i
  · subst a
    simp only [Function.update_self] at ha ⊢
    apply quietOut
    intro b hb
    exact old b (fun h => ha (Finset.mem_biUnion.mpr ⟨b, hb, h⟩))
  · simp only [Function.update_of_ne e] at ha ⊢
    exact old a ha

def gateTrace (g : Gate) (v : ℕ → Trace) : Trace :=
  (g.op.eval (g.inputs.map fun i => (v i).1),
   g.op.eval (g.inputs.map fun i => (v i).2.1),
   g.op.eval (g.inputs.map fun i => (v i).2.2.1),
   g.op.eval (g.inputs.map fun i => (v i).2.2.2))

def weight (g : Gate) : ℕ := if g.inputs.length = 2 then 1 else 0

def normal (g : Gate) : Prop :=
  ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∨
    (g.op = .not ∧ g.inputs.length ≤ 1)

def trim (g : Gate) : Gate :=
  match g.op with
  | .not => ⟨.not, g.inputs.take 1⟩
  | _ => g

theorem trim_eval (g : Gate) (w : List Bool) :
    (trim g).op.eval ((trim g).inputs.map fun i => w.getD i false) =
      g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rcases g with ⟨op, ix⟩
  cases op <;> cases ix <;> rfl

theorem wires_trim (gs : List Gate) (w : List Bool) :
    wiresFrom (gs.map trim) w = wiresFrom gs w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change wiresFrom (gs.map trim)
      (w ++ [(trim g).op.eval ((trim g).inputs.map fun i => w.getD i false)]) =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    rw [trim_eval, ih]

theorem trim_normal {C : Circuit} (fan : FanInTwo C) :
    ∀ g ∈ C.gates.map trim, normal g := by
  intro g hg
  obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hop, bound⟩ := fan orig ho
  rcases orig with ⟨op, ix⟩
  change op = .and ∨ op = .or ∨ op = .not at hop
  rcases hop with rfl | rfl | rfl
  · exact Or.inl ⟨Or.inl rfl, bound⟩
  · exact Or.inl ⟨Or.inr rfl, bound⟩
  · exact Or.inr ⟨rfl, by simp [trim, List.length_take]⟩

theorem normal_length (g : Gate) (h : normal g) : g.inputs.length ≤ 2 := by
  rcases h with h | h <;> have := h.2 <;> omega

theorem trace_gate_info {k : Fin 10} {S : ℕ → Support} {v : ℕ → Trace} (st : Stable k S v)
    (g : Gate) (ok : normal g) :
    g.inputs.toFinset.card ≤ weight g + 1 ∧
    ((∀ a ∈ g.inputs.toFinset, quiet (v a)) → quiet (gateTrace g v)) ∧
    ((∀ a ∈ g.inputs.toFinset, oneSign (v a)) → pairwise S g.inputs.toFinset → oneSign (gateTrace g v)) := by
  have hle := normal_length g ok
  refine ⟨le_trans (List.toFinset_card_le _) (by
    unfold weight
    split <;> omega), ?_⟩
  rcases g with ⟨op, xs⟩
  change ((op = .and ∨ op = .or) ∧ xs.length ≤ 2) ∨ (op = .not ∧ xs.length ≤ 1) at ok
  cases xs with
  | nil =>
    rcases ok with ⟨h | h, _⟩ | ⟨h, _⟩ <;> subst op <;>
      exact ⟨fun _ => by simp [gateTrace, GateOp.eval, quiet], fun _ _ => by simp [gateTrace, GateOp.eval, oneSign]⟩
  | cons a rest =>
    cases rest with
    | nil =>
      rcases ok with ⟨h | h, _⟩ | ⟨h, _⟩ <;> subst op
      · simp [gateTrace, GateOp.eval, pairwise]
      · simp [gateTrace, GateOp.eval, pairwise]
      · exact ⟨fun h => quiet_not _ (h a (by simp)),
          fun h _ => sign_not _ (h a (by simp))⟩
    | cons b rest =>
      have hr : rest = [] := by
        change (a :: b :: rest).length ≤ 2 at hle
        simp only [List.length_cons] at hle
        exact List.length_eq_zero_iff.mp (by omega)
      subst rest
      have good : ∀ c : Bool,
          ((∀ w ∈ ([a, b] : List ℕ).toFinset, quiet (v w)) → quiet (traceBin c (v a) (v b))) ∧
          ((∀ w ∈ ([a, b] : List ℕ).toFinset, oneSign (v w)) →
            pairwise S [a, b].toFinset → oneSign (traceBin c (v a) (v b))) := by
        intro c
        have ha : a ∈ ([a, b] : List ℕ).toFinset := by simp
        have hb : b ∈ ([a, b] : List ℕ).toFinset := by simp
        refine ⟨fun h => quiet_bin c _ _ (h a ha) (h b hb), ?_⟩
        intro hn apart
        by_cases e : a = b
        · subst b
          cases c <;> simpa [traceBin] using hn a ha
        · apply sign_bin c _ _ (hn a ha) (hn b hb)
          by_cases ak : k ∈ S a
          · exact Or.inr (st b (Finset.disjoint_left.mp (apart a ha b hb e) ak))
          · exact Or.inl (st a ak)
      rcases ok with ⟨h | h, _⟩ | ⟨h, hn⟩ <;> subst op
      · simpa [gateTrace, GateOp.eval, traceBin] using good true
      · simpa [gateTrace, GateOp.eval, traceBin] using good false
      · simp at hn

def lookup (L : List Support) (w : ℕ) : Support := L.getD w ∅

def observe (a b c d : List Bool) (w : ℕ) : Trace :=
  (a.getD w false, b.getD w false, c.getD w false, d.getD w false)

def addGate (g : Gate) (a : List Bool) : List Bool :=
  a ++ [g.op.eval (g.inputs.map fun w => a.getD w false)]

theorem support_push (L : List Support) (g : Gate) :
    lookup (L ++ [gateSupp L g]) = Function.update (lookup L) L.length (joint (lookup L) g.inputs.toFinset) := by
  have eq : gateSupp L g = joint (lookup L) g.inputs.toFinset := by
    ext i
    simp only [mem_gateSupp, joint, Finset.mem_biUnion, List.mem_toFinset, lookup]
  funext n
  by_cases e : n = L.length
  · subst n
    rw [Function.update_self]
    change (L ++ [gateSupp L g]).getD L.length ∅ = _
    rw [getD_snoc_eq, eq]
  · rw [Function.update_of_ne e]
    exact getD_snoc_ne _ _ _ _ e

theorem observe_push (g : Gate) (l : ℕ) (a b c d : List Bool)
    (ha : a.length = l) (hb : b.length = l) (hc : c.length = l) (hd : d.length = l) :
    observe (addGate g a) (addGate g b) (addGate g c) (addGate g d) =
      Function.update (observe a b c d) l (gateTrace g (observe a b c d)) := by
  funext w
  by_cases e : w = l
  · subst w
    rw [Function.update_self]
    have read (z : List Bool) (hz : z.length = l) :
        (addGate g z).getD l false = g.op.eval (g.inputs.map fun w => z.getD w false) := by
      rw [← hz, addGate, getD_snoc_eq]
    simp only [observe, gateTrace, read a ha, read b hb, read c hc, read d hd]
  · rw [Function.update_of_ne e]
    have read (z : List Bool) (hz : z.length = l) :
        (addGate g z).getD w false = z.getD w false :=
      getD_snoc_ne _ _ _ _ (by omega)
    simp only [observe, read a ha, read b hb, read c hc, read d hd]

def count (gs : List Gate) : ℕ := (gs.map weight).sum

theorem run_tight (gs : List Gate) (ok : ∀ g ∈ gs, normal g)
    (L : List Support) (a b c d : List Bool) (k : Fin 10) (t : ℕ)
    (ha : a.length = L.length) (hb : b.length = L.length)
    (hc : c.length = L.length) (hd : d.length = L.length)
    (stable : Stable k (lookup L) (observe a b c d)) (tight : Tight t (lookup L) (observe a b c d)) :
    Tight (t + count gs) (lookup (suppsFrom gs L))
      (observe (wiresFrom gs a) (wiresFrom gs b) (wiresFrom gs c) (wiresFrom gs d)) := by
  induction gs generalizing L a b c d t with
  | nil => simpa [count, wiresFrom, suppsFrom] using tight
  | cons g gs ih =>
    have more : ∀ g' ∈ gs, normal g' := fun g' hg' => ok g' (List.mem_cons_of_mem _ hg')
    obtain ⟨small, still, sign⟩ := trace_gate_info stable g (ok g List.mem_cons_self)
    have st := stable_step (i := L.length) stable g.inputs.toFinset _ still
    have ti := tight_step (i := L.length) tight g.inputs.toFinset _ small sign
    rw [← support_push, ← observe_push g _ a b c d ha hb hc hd] at st ti
    have a' : (addGate g a).length = (L ++ [gateSupp L g]).length := by simp [addGate, ha]
    have b' : (addGate g b).length = (L ++ [gateSupp L g]).length := by simp [addGate, hb]
    have c' : (addGate g c).length = (L ++ [gateSupp L g]).length := by simp [addGate, hc]
    have d' : (addGate g d).length = (L ++ [gateSupp L g]).length := by simp [addGate, hd]
    have result := ih more _ _ _ _ _ (t + weight g) a' b' c' d' st ti
    have eq : t + count (g :: gs) = (t + weight g) + count gs := by
      simp [count, Nat.add_assoc]
    rw [eq]
    exact result

def target (i j : Fin 5) : Bool := Nat.testBit 9739489 (5 * i.val + j.val)

def row : Fin 5 ↪ Fin 10 :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (fun a : Fin 10 => a.val) h)⟩

def col : Fin 5 ↪ Fin 10 :=
  ⟨fun i => ⟨5 + i.val, by omega⟩, fun _ _ h => Fin.ext (by
    have hv := congrArg (fun a : Fin 10 => a.val) h
    change 5 + _ = 5 + _ at hv
    omega)⟩

def sample (i j : Fin 5) (k : Fin 10) : Bool := decide (k = row i ∨ k = col j)

theorem sample_list : ∀ i j : Fin 5, List.ofFn (sample i j) = oneEach i j := by
  decide +kernel

def rowWord (i : Fin 5) : ℕ := (![1, 7, 7, 9, 9] : Fin 5 → ℕ) i

def colWord (j : Fin 5) : ℕ := (![31, 6, 6, 24, 0] : Fin 5 → ℕ) j

theorem row_dist : ∀ i i' : Fin 5, rowWord i ≠ rowWord i' → ∃ j, target i j ≠ target i' j := by
  decide +kernel

theorem col_dist : ∀ j j' : Fin 5, colWord j ≠ colWord j' → ∃ i, target i j ≠ target i j' := by
  decide +kernel

theorem row_bound : ∀ U : Finset (Fin 5),
    (∀ i i' : Fin 5, rowWord i ≠ rowWord i' → i ∈ U ∨ i' ∈ U) → 3 ≤ U.card := by
  decide +kernel

theorem col_bound : ∀ U : Finset (Fin 5),
    (∀ j j' : Fin 5, colWord j ≠ colWord j' → j ∈ U ∨ j' ∈ U) →
    3 ≤ U.card ∧ (U.card ≤ 3 → (1 : Fin 5) ∉ U) := by
  decide +kernel

theorem support_min (S : Support)
    (agree : ∀ (i i' j j' : Fin 5), (∀ k ∈ S, sample i j k = sample i' j' k) →
      target i j = target i' j') : 6 ≤ S.card ∧ (S.card ≤ 6 → (6 : Fin 10) ∉ S) := by
  let R := Finset.univ.filter (fun i : Fin 5 => row i ∈ S)
  let Q := Finset.univ.filter (fun j : Fin 5 => col j ∈ S)
  have hR : 3 ≤ R.card := by
    apply row_bound
    intro i i' hij
    by_contra! h
    obtain ⟨j, hj⟩ := row_dist i i' hij
    apply hj (agree i i' j j ?_)
    intro k hk
    have hi : k ≠ row i := fun e => h.1 (by simpa [R] using e ▸ hk)
    have hi' : k ≠ row i' := fun e => h.2 (by simpa [R] using e ▸ hk)
    simp [sample, hi, hi']
  have hQ : 3 ≤ Q.card ∧ (Q.card ≤ 3 → (1 : Fin 5) ∉ Q) := by
    apply col_bound
    intro j j' hjj
    by_contra! h
    obtain ⟨i, hi⟩ := col_dist j j' hjj
    apply hi (agree i i j j' ?_)
    intro k hk
    have hj : k ≠ col j := fun e => h.1 (by simpa [Q] using e ▸ hk)
    have hj' : k ≠ col j' := fun e => h.2 (by simpa [Q] using e ▸ hk)
    simp [sample, hj, hj']
  have sub : R.map row ∪ Q.map col ⊆ S := by
    intro k hk
    rcases Finset.mem_union.mp hk with hr | hq
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hr
      simpa [R] using hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hq
      simpa [Q] using hj
  have dis : Disjoint (R.map row) (Q.map col) := by
    apply Finset.disjoint_left.mpr
    intro k hr hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp hq
    have hv := congrArg Fin.val eq
    change 5 + j.val = i.val at hv
    omega
  have hc := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_map, Finset.card_map] at hc
  refine ⟨by have := hQ.1; omega, fun hS hm => ?_⟩
  have cap : Q.card ≤ 3 := by omega
  apply hQ.2 cap
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hm

def clear (i j : Fin 5) : Fin 10 → Bool := Function.update (sample i j) (6 : Fin 10) false

def traceInput : ℕ → Trace :=
  observe (List.ofFn (clear 3 1)) (List.ofFn (sample 3 3))
    (List.ofFn (clear 1 1)) (List.ofFn (sample 1 3))

theorem input_sign : ∀ i : Fin 10, oneSign (traceInput i.val) := by
  decide +kernel

theorem input_quiet : ∀ i : Fin 10, i ≠ 8 → quiet (traceInput i.val) := by
  decide +kernel

theorem beyond_input {w : ℕ} (hw : 10 ≤ w) : traceInput w = (false, false, false, false) := by
  have off (f : Fin 10 → Bool) : (List.ofFn f).getD w false = false :=
    List.getD_eq_default _ _ (by simpa using hw)
  simp only [traceInput, observe, off]

theorem start_stable : Stable (8 : Fin 10) (lookup (inputSupps 10)) traceInput := by
  intro w hw
  by_cases h : w < 10
  · let i : Fin 10 := ⟨w, h⟩
    have hsup : lookup (inputSupps 10) w = {i} := input_support h
    exact input_quiet i (by simpa [hsup, eq_comm] using hw)
  · rw [beyond_input (by omega)]
    decide

theorem start_tight : Tight 0 (lookup (inputSupps 10)) traceInput := by
  intro W
  refine ⟨cnt_inputs W, ?_⟩
  intro _
  refine ⟨?_, ?_⟩
  · intro a _ b _ ne
    by_cases ha : a < 10 <;> by_cases hb : b < 10
    · change Disjoint ((inputSupps 10).getD a ∅) ((inputSupps 10).getD b ∅)
      rw [input_support ha, input_support hb]
      simpa [Fin.ext_iff] using ne
    · have z : lookup (inputSupps 10) b = ∅ := by
        exact List.getD_eq_default _ _ (by simp [inputSupps]; omega)
      simp [z]
    · have z : lookup (inputSupps 10) a = ∅ := by
        exact List.getD_eq_default _ _ (by simp [inputSupps]; omega)
      simp [z]
    · have z : lookup (inputSupps 10) a = ∅ := by
        exact List.getD_eq_default _ _ (by simp [inputSupps]; omega)
      simp [z]
  · intro w _
    by_cases h : w < 10
    · exact input_sign ⟨w, h⟩
    · rw [beyond_input (by omega)]
      decide

theorem count_is_countP (gs : List Gate) :
    count gs = gs.countP (fun g => decide (g.inputs.length = 2)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : g.inputs.length = 2 <;> simp [count, weight, h, ← ih, Nat.add_comm]

theorem not_weight (g : Gate) (h : g.op = .not) : weight (trim g) = 0 := by
  rcases g with ⟨op, ix⟩
  change op = GateOp.not at h
  subst op
  simp [weight, trim, List.length_take, show min 1 ix.length ≠ 2 by omega]

theorem signed_case (C : Circuit) (fan : FanInTwo C) (sz : C.size ≤ 6) (rep : Represents target C)
    (neg : ∃ g ∈ C.gates, g.op = .not) : False := by
  let gs := C.gates.map trim
  let L := inputSupps 10
  let S := lookup (suppsFrom gs L) C.output
  have gslen : gs.length ≤ 6 := by simpa [gs, Circuit.size] using sz
  obtain ⟨g, hg, ng⟩ := neg
  have small : count gs < gs.length := by
    rw [count_is_countP]
    apply List.countP_lt_length_iff.mpr
    refine ⟨trim g, List.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
    have z := not_weight g ng
    unfold weight at z
    by_cases h : (trim g).inputs.length = 2 <;> simp_all
  have certain (x y : Fin 10 → Bool) (h : ∀ i ∈ S, x i = y i) :
      (wiresFrom gs (List.ofFn x)).getD C.output false = (wiresFrom gs (List.ofFn y)).getD C.output false :=
    (agree_wiresFrom x y gs L _ _ (agree_inputs _ _)).2.2 C.output h
  have eval (i j : Fin 5) :
      (wiresFrom gs (List.ofFn (sample i j))).getD C.output false = target i j := by
    rw [sample_list, show gs = C.gates.map trim from rfl, wires_trim]
    exact rep i j
  have bounds := support_min S (fun i i' j j' h => by rw [← eval i j, ← eval i' j']; exact certain _ _ h)
  have tested := run_tight gs (trim_normal fan) L (List.ofFn (clear 3 1)) (List.ofFn (sample 3 3))
    (List.ofFn (clear 1 1)) (List.ofFn (sample 1 3)) 8 0
    (by simp [L, inputSupps]) (by simp [L, inputSupps]) (by simp [L, inputSupps]) (by simp [L, inputSupps])
    start_stable start_tight {C.output}
  simp only [joint, Finset.singleton_biUnion, Finset.card_singleton, zero_add] at tested
  have hl := tested.1
  change S.card ≤ count gs + 1 at hl
  have absent := bounds.2 (by omega)
  have tight := tested.2 (show S.card = count gs + 1 by have := bounds.1; omega)
  have hs := tight.2 C.output (Finset.mem_singleton_self _)
  have clearEval (i j : Fin 5) :
      (wiresFrom gs (List.ofFn (clear i j))).getD C.output false = target i j := by
    rw [← eval i j]
    apply certain
    intro k hk
    have ne : k ≠ (6 : Fin 10) := by
      intro eq
      subst k
      exact absent hk
    exact Function.update_of_ne ne _ _
  simp only [observe, clearEval, eval] at hs
  exact (by decide +kernel : ¬ oneSign (target 3 1, target 3 3, target 1 1, target 1 3)) hs

theorem gate_mono (g : Gate) (op : g.op = .and ∨ g.op = .or)
    (a b : List Bool) (le : ∀ w, a.getD w false = true → b.getD w false = true) :
    g.op.eval (g.inputs.map fun w => a.getD w false) = true →
        g.op.eval (g.inputs.map fun w => b.getD w false) = true := by
  rcases op with h | h
  · rw [h]
    induction g.inputs with
    | nil => exact id
    | cons w ws ih =>
      simp only [GateOp.eval, List.map_cons, List.all_cons, id_eq, Bool.and_eq_true]
      exact fun ⟨hw, ht⟩ => ⟨le w hw, ih ht⟩
  · rw [h]
    induction g.inputs with
    | nil => exact id
    | cons w ws ih =>
      simp only [GateOp.eval, List.map_cons, List.any_cons, id_eq, Bool.or_eq_true]
      exact fun ht => ht.elim (fun hw => Or.inl (le w hw)) (fun hws => Or.inr (ih hws))

theorem wires_mono (gs : List Gate) (op : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (a b : List Bool) (len : a.length = b.length)
    (le : ∀ w, a.getD w false = true → b.getD w false = true) :
    ∀ w, (wiresFrom gs a).getD w false = true → (wiresFrom gs b).getD w false = true := by
  induction gs generalizing a b with
  | nil => exact le
  | cons g gs ih =>
    change ∀ w, (wiresFrom gs (addGate g a)).getD w false = true →
      (wiresFrom gs (addGate g b)).getD w false = true
    apply ih (fun h hh => op h (List.mem_cons_of_mem _ hh))
    · simp [addGate, len]
    · intro w
      by_cases eq : w = a.length
      · subst w
        unfold addGate
        rw [getD_snoc_eq]
        have read : (b ++ [g.op.eval (g.inputs.map fun i => b.getD i false)]).getD a.length false =
            g.op.eval (g.inputs.map fun i => b.getD i false) := by rw [len, getD_snoc_eq]
        rw [read]
        exact gate_mono g (op g List.mem_cons_self) a b le
      · unfold addGate
        rw [getD_snoc_ne _ _ _ _ eq, getD_snoc_ne _ _ _ _ (fun h => eq (h.trans len.symm))]
        exact le w

def mustRead : Support := {1, 2, 3, 4, 5, 6, 7, 8}

theorem mustRead_card : mustRead.card = 8 := by decide +kernel

theorem force_support : ∀ k : Fin 10, k ∈ mustRead →
    ∃ i j i' j' : Fin 5,
      target i j = true ∧ target i' j' = false ∧
        ∀ v : Fin 10, v ≠ k → sample i j v = true → sample i' j' v = true := by
  decide +kernel

def restrict (S : Support) (x : Fin 10 → Bool) (i : Fin 10) : Bool :=
  if i ∈ S then x i else false

theorem monotone_case (C : Circuit) (fan : FanInTwo C) (sz : C.size ≤ 6) (rep : Represents target C)
    (non : ¬ ∃ g ∈ C.gates, g.op = .not) : False := by
  let gs := C.gates
  let L := inputSupps 10
  let S := lookup (suppsFrom gs L) C.output
  have mono : ∀ g ∈ gs, g.op = .and ∨ g.op = .or := by
    intro g hg
    have hop := (fan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact hop.imp_right (fun h => h.resolve_right (fun e => non ⟨g, hg, e⟩))
  have normalGs : ∀ g ∈ gs, normal g :=
    fun g hg => Or.inl ⟨mono g hg, (fan g hg).2⟩
  have tested := run_tight gs normalGs L (List.ofFn (clear 3 1)) (List.ofFn (sample 3 3))
    (List.ofFn (clear 1 1)) (List.ofFn (sample 1 3)) 8 0
    (by simp [L, inputSupps]) (by simp [L, inputSupps]) (by simp [L, inputSupps]) (by simp [L, inputSupps])
    start_stable start_tight {C.output}
  simp only [joint, Finset.singleton_biUnion, Finset.card_singleton, zero_add] at tested
  have bound := tested.1
  change S.card ≤ count gs + 1 at bound
  have cb : count gs ≤ C.size := by rw [count_is_countP]; exact List.countP_le_length
  have restrictEval (i j : Fin 5) :
      (wiresFrom gs (List.ofFn (restrict S (sample i j)))).getD C.output false = target i j := by
    have equal := (agree_wiresFrom (restrict S (sample i j)) (sample i j) gs L _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have hs : k ∈ S := hk
        simp [restrict, hs])
    rw [sample_list] at equal
    exact equal.trans (rep i j)
  have each : mustRead ⊆ S := by
    intro k hk
    by_contra absent
    obtain ⟨i, j, i', j', yes, no, otherwise⟩ := force_support k hk
    have compare (w : ℕ) : (List.ofFn (restrict S (sample i j))).getD w false = true →
        (List.ofFn (restrict S (sample i' j'))).getD w false = true := by
      by_cases hw : w < 10
      · rw [input_bit _ hw, input_bit _ hw]
        let v : Fin 10 := ⟨w, hw⟩
        change restrict S (sample i j) v = true → restrict S (sample i' j') v = true
        by_cases mem : v ∈ S
        · have ne : v ≠ k := fun e => absent (e ▸ mem)
          simpa [restrict, mem] using otherwise v ne
        · simp [restrict, mem]
      · rw [List.getD_eq_default _ _ (by simp; omega)]
        simp
    have cannot := wires_mono gs mono _ _ (by simp) compare C.output
    rw [restrictEval, restrictEval, yes, no] at cannot
    exact Bool.false_ne_true (cannot rfl)
  have card := Finset.card_le_card each
  rw [mustRead_card] at card
  omega

theorem exclude (C : Circuit) (fan : FanInTwo C)
    (sz : C.size ≤ 6) (rep : Represents target C) : False := by
  by_cases h : ∃ g ∈ C.gates, g.op = .not
  · exact signed_case C fan sz rep h
  · exact monotone_case C fan sz rep h

end PEqualNP.Outside.L_meta_75645_aux

theorem PEqualNP.Outside.L_meta_75645 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739489 (5 * i.val + j.val)) C)) := by
  rintro ⟨C, fan, _, sz, rep⟩
  exact PEqualNP.Outside.L_meta_75645_aux.exclude C fan sz rep
