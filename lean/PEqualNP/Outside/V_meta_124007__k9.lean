import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124007__k9
namespace From11165
namespace Basis1868
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Sig := Nat × Nat
def top : Nat := 0xffffffff
def bnot (x : Nat) : Nat := x ^^^ top
def zero : Sig := (0, 0)
def one : Sig := (top, top)
def target : Sig := (top, 0)
def neg (a : Sig) : Sig := (bnot a.1, bnot a.2)
def bin (isOr : Bool) (a b : Sig) : Sig :=
  if isOr then (a.1 ||| b.1, a.2 ||| b.2) else (a.1 &&& b.1, a.2 &&& b.2)
def sep (d : Bool) (a : Sig) : Nat :=
  if d then a.1 ^^^ a.2 else a.1 &&& bnot a.2
def Valid1 (x : Nat) : Prop := ∀ j, 32 ≤ j → x.testBit j = false
def Valid (a : Sig) : Prop := Valid1 a.1 ∧ Valid1 a.2
def proper (a : Sig) : Prop := Valid a ∧ a ≠ zero ∧ a ≠ one
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma top_eq_pow : top = 2 ^ 16 * 2 ^ 16 - 1 := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma pow_add_testBit (a b j : Nat) : (2 ^ a * 2 ^ b - 1).testBit j = decide (j < a + b) := by
  rw [← Nat.pow_add, Nat.testBit_two_pow_sub_one]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma testBit_top (j : Nat) : top.testBit j = decide (j < 32) := by
  rw [top_eq_pow]; exact pow_add_testBit 16 16 j
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma testBit_bnot {x : Nat} (hx : Valid1 x) (j : Nat) :
    (bnot x).testBit j = if j < 32 then !(x.testBit j) else false := by
  simp only [bnot, Nat.testBit_xor, testBit_top]
  by_cases hj : j < 32
  · simp [hj]
  · simp [hj, hx j (by omega)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_zero : Valid1 0 := fun _ _ => Nat.zero_testBit _
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_top : Valid1 top := fun j hj => by rw [testBit_top]; simp [show ¬ j < 32 by omega]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_bnot {x : Nat} (hx : Valid1 x) : Valid1 (bnot x) := fun j hj => by
  rw [testBit_bnot hx]; simp [show ¬ j < 32 by omega]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_and {x y : Nat} (hx : Valid1 x) : Valid1 (x &&& y) := fun j hj => by
  rw [Nat.testBit_and, hx j hj]; rfl
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_or {x y : Nat} (hx : Valid1 x) (hy : Valid1 y) : Valid1 (x ||| y) := fun j hj => by
  rw [Nat.testBit_or, hx j hj, hy j hj]; rfl
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lt_pow_mul_testBit {a b x j : Nat} (hx : x < 2 ^ a * 2 ^ b) (hj : a + b ≤ j) :
    x.testBit j = false := by
  rw [← Nat.pow_add] at hx
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_of_le_top {x : Nat} (h : x ≤ top) : Valid1 x := fun j hj => by
  have hlt : x < 2 ^ 16 * 2 ^ 16 := by
    have hp : 0 < 2 ^ 16 * 2 ^ 16 := by decide
    rw [top_eq_pow] at h; omega
  exact lt_pow_mul_testBit hlt hj
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_zero : Valid zero := ⟨valid1_zero, valid1_zero⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_one : Valid one := ⟨valid1_top, valid1_top⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_target : Valid target := ⟨valid1_top, valid1_zero⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_neg {a : Sig} (ha : Valid a) : Valid (neg a) := ⟨valid1_bnot ha.1, valid1_bnot ha.2⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_bin {d : Bool} {a b : Sig} (ha : Valid a) (hb : Valid b) : Valid (bin d a b) := by
  cases d
  · exact ⟨valid1_and ha.1, valid1_and ha.2⟩
  · exact ⟨valid1_or ha.1 hb.1, valid1_or ha.2 hb.2⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bin_comm (d : Bool) (a b : Sig) : bin d a b = bin d b a := by
  cases d
  · simp [bin, Nat.and_comm]
  · simp [bin, Nat.or_comm]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bin_laws {a : Sig} (ha : Valid a) :
    bin false a one = a ∧ bin true a zero = a ∧
    bin false a zero = zero ∧ bin true a one = one ∧
    bin false a a = a ∧ bin true a a = a := by
  obtain ⟨p, n⟩ := a
  obtain ⟨hp, hn⟩ := ha
  have land_top {x : Nat} (hx : Valid1 x) : x &&& top = x := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, testBit_top]
    by_cases hj : j < 32 <;> simp [hj]
    exact hx j (by omega)
  have lor_top {x : Nat} (hx : Valid1 x) : x ||| top = top := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, testBit_top]
    by_cases hj : j < 32 <;> simp [hj]
    exact hx j (by omega)
  simp [bin, one, zero, land_top hp, land_top hn, lor_top hp, lor_top hn]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma neg_laws : neg zero = one ∧ neg one = zero := by
  have h1 : bnot 0 = top := by simp [bnot]
  have h2 : bnot top = 0 := by simp [bnot]
  exact ⟨Prod.ext h1 h1, Prod.ext h2 h2⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma target_proper : proper target :=
  ⟨valid_target, by unfold target zero top; decide, by unfold target one top; decide⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
inductive Live : Nat → Nat → Finset Sig → Prop
  | stop : Live 0 0 {target}
  | unary {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)) :
      Live (k + 1) (t + 1) (insert a U)
  | binary {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)) :
      Live (k + 1) t (insert a (insert b U))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h with
  | stop => simpa using target_proper
  | unary ha _ _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h with
  | stop => simp
  | @unary k t U a _ hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d _ _ _ hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
open PEqualNP.CircuitLowerBounds
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin false) one
  | .or => xs.foldr (bin true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_getD {w : List Sig} (hw : ∀ a ∈ w, Valid a) (i : Nat) : Valid (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact valid_zero
  | some a => exact hw a (List.mem_of_getElem? h)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma gv_valid {w : List Sig} (hw : ∀ a ∈ w, Valid a) (g : Gate) : Valid (gv w g) := by
  obtain ⟨o, l⟩ := g
  cases o with
  | and =>
    change Valid ((l.map (fun i => w.getD i zero)).foldr (bin false) one)
    induction l with
    | nil => exact valid_one
    | cons i l ih => exact valid_bin (valid_getD hw i) ih
  | or =>
    change Valid ((l.map (fun i => w.getD i zero)).foldr (bin true) zero)
    induction l with
    | nil => exact valid_zero
    | cons i l ih => exact valid_bin (valid_getD hw i) ih
  | not =>
    cases l with
    | nil => exact valid_neg valid_zero
    | cons i _ => exact valid_neg (valid_getD hw i)
  | mod _ => exact valid_zero
  | maj => exact valid_zero
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬ proper v
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma get_rep (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.2.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma operand_cases {w : List Sig} {a : Sig} (hva : Valid a) (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hva, hz, ho⟩), hva, hz, ho⟩)
def witness (w : List Sig) (z : Sig) : Prop :=
  (∃ a ∈ w, proper a ∧ z = neg a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bin_rep {w a b} (d : Bool) (hva : Valid a) (hvb : Valid b)
    (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witness w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.2.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2.2 rfl)
  obtain ⟨a1, a0, az, ao, aa, aa'⟩ := bin_laws hva
  obtain ⟨b1, b0, bz, bo, bb, bb'⟩ := bin_laws hvb
  rcases operand_cases hva ha with rfl | rfl | ⟨ham, hap⟩
  · rw [bin_comm]; cases d <;> simp_all
  · rw [bin_comm]; cases d <;> simp_all
  rcases operand_cases hvb hb with rfl | rfl | ⟨hbm, hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a = b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d, a, b, ham, hbm, hap, hbp, he, rfl⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma gate_rep {w : List Sig} (hw : ∀ a ∈ w, Valid a) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witness w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.2.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2.2 rfl)
  have nx (a : Sig) (hva : Valid a) (ha : represented w a) :
      represented w (neg a) ∨ witness w (neg a) := by
    rcases operand_cases hva ha with rfl | rfl | ⟨hm, hp⟩
    · exact Or.inl (neg_laws.1 ▸ ro)
    · exact Or.inl (neg_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ valid_zero rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (bin_laws (valid_getD hw i)).1] using Or.inl (b := witness w (w.getD i zero)) (get_rep w i)
      · simpa only [gv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (bin_laws (valid_getD hw i)).2.1] using Or.inl (b := witness w (w.getD i zero)) (get_rep w i)
      · exact nx _ (valid_getD hw i) (get_rep w i)
    | cons j l =>
      cases l with
      | cons _ _ => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (bin_laws (valid_getD hw j)).1] using
            bin_rep false (valid_getD hw i) (valid_getD hw j) (get_rep w i) (get_rep w j)
        · simpa only [gv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (bin_laws (valid_getD hw j)).2.1] using
            bin_rep true (valid_getD hw i) (valid_getD hw j) (get_rep w i) (get_rep w j)
        · exact nx _ (valid_getD hw i) (get_rep w i)
def bit (side : Bool) (i : Fin 32) (a : Sig) : Bool :=
  (if side then a.1 else a.2).testBit i.val
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit, zero]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bit_one (s i) : bit s i one = true := by
  cases s <;> simp [bit, one, testBit_top, i.isLt]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bit_neg (s i) {a : Sig} (ha : Valid a) : bit s i (neg a) = !(bit s i a) := by
  cases s
  · simp [bit, neg, testBit_bnot ha.2, i.isLt]
  · simp [bit, neg, testBit_bnot ha.1, i.isLt]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bit_bin (s i d) (a b : Sig) : bit s i (bin d a b) =
    (if d then bit s i a || bit s i b else bit s i a && bit s i b) := by
  cases s <;> cases d <;> simp [bit, bin, Nat.testBit_and, Nat.testBit_or]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma b_read (s i) (w : List Sig) (j : Nat) :
    (w.map (bit s i)).getD j false = bit s i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _ _).symm
  | some a => rfl
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma run_bit (s i) (g : Gate) (w : List Sig) (hw : ∀ a ∈ w, Valid a)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit s i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit s i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _ _
    | cons a l ih =>
      change bit s i (bin false _ _) = (_ && _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _ _
    | cons a l ih =>
      change bit s i (bin true _ _) = (_ || _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) || x) ih
  · cases l with
    | nil => exact (bit_neg s i valid_zero).trans (by rw [bit_zero]; rfl)
    | cons a l => exact bit_neg s i (valid_getD hw a)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma execute_bits (gs : List Gate) (s i) (w : List Sig) (hw : ∀ a ∈ w, Valid a)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit s i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
      (w.map (bit s i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hw' : ∀ a ∈ w ++ [gv w g], Valid a := by
      intro a ha; rcases List.mem_append.mp ha with ha | ha
      · exact hw a ha
      · simp only [List.mem_singleton] at ha; exact ha ▸ gv_valid hw g
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ hw' (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit s i g w hw (hg g (by simp))]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma execute_valid (gs : List Gate) (w : List Sig) (hw : ∀ a ∈ w, Valid a) :
    ∀ a ∈ execute gs w, Valid a := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g])
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha
    · simp only [List.mem_singleton] at ha; exact ha ▸ gv_valid hw g
def scanPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => false
  | a :: t => t.any (p a) || scanPairs p t
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma scanPairs_complete {α : Type} (p : α → α → Bool) {a b : α} {v : List α}
    (ha : a ∈ v) (hb : b ∈ v) (hne : a ≠ b)
    (hab : p a b = true) (hba : p b a = true) : scanPairs p v = true := by
  induction v with
  | nil => simp at ha
  | cons h v ih =>
    simp only [scanPairs, Bool.or_eq_true]
    by_cases eqA : a = h
    · subst h; exact Or.inl (List.any_eq_true.mpr ⟨b, (List.mem_cons.mp hb).resolve_left (Ne.symm hne), hab⟩)
    · have ha' := (List.mem_cons.mp ha).resolve_left eqA
      by_cases eqB : b = h
      · subst h; exact Or.inl (List.any_eq_true.mpr ⟨a, ha', hba⟩)
      · exact Or.inr (ih ha' ((List.mem_cons.mp hb).resolve_left eqB))
end Basis1868
namespace Conflict1868
open Basis1868

abbrev I := Fin 32
abbrev P (a : Sig) (p : I) := bit true p a
abbrev N (a : Sig) (n : I) := bit false n a
def D (p n : I) (a : Sig) : Prop := P a p ≠ N a n
def op (d x y : Bool) : Bool := if d then x || y else x && y

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bop (s i d a b) : bit s i (bin d a b) = op d (bit s i a) (bit s i b) := bit_bin s i d a b
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma d_bin {d p n a b} (hd : D p n (bin d a b)) : D p n a ∨ D p n b := by
  by_contra! hn
  apply hd
  unfold P N
  rw [bop,bop]
  exact congrArg₂ (op d) (not_ne_iff.mp hn.1) (not_ne_iff.mp hn.2)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma d_neg {p n a} (hv : Valid a) : D p n (neg a) ↔ D p n a := by
  unfold D P N
  rw [bit_neg _ _ hv,bit_neg _ _ hv]
  cases bit true p a <;> cases bit false n a <;> decide

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma pair_sep {k t S} (hl : Live k t S) (p n : I) : ∃ a ∈ S, D p n a := by
  induction hl with
  | stop =>
    refine ⟨target, by simp, ?_⟩
    simp [D,P,N,bit,target,testBit_top,p.isLt]
  | unary ha _ _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨_, Finset.mem_insert_self _ _, (d_neg ha.1).mp h⟩
    · exact ⟨_, Finset.mem_insert_of_mem hc, h⟩
  | binary ha hb _ _ _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    rcases Finset.mem_insert.mp hc with rfl | hc
    · rcases d_bin h with h | h
      · exact ⟨_, Finset.mem_insert_self _ _, h⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
    · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc),h⟩

end Conflict1868
namespace FreeSearch1868
open Basis1868
def keep (a b : Sig) (u v : Bool) (c : Sig) := (c != a || u) && (c != b || v)
def next (v : List Sig) (a b z : Sig) (l r : Bool) := z :: v.filter (keep a b l r)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma tailState {a b z : Sig} {U : Finset Sig} {v : List Sig} (nd : v.Nodup)
    (rep : v.toFinset = insert a (insert b U)) (fresh : z ∉ insert a (insert b U)) :
    let w := next v a b z (decide (a ∈ U)) (decide (b ∈ U))
    w.Nodup ∧ w.toFinset = insert z U := by
  classical
  dsimp only
  have ff : (v.filter (keep a b (decide (a ∈ U)) (decide (b ∈ U)))).toFinset = U := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,keep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
    have mem : c ∈ v ↔ c = a ∨ c = b ∨ c ∈ U := by rw [← List.mem_toFinset,rep]; simp
    rw [mem]
    by_cases ea : c = a <;> by_cases eb : c = b <;> simp_all
  constructor
  · apply List.nodup_cons.mpr
    exact ⟨fun h => fresh (rep ▸ List.mem_toFinset.mpr (List.mem_of_mem_filter h)),nd.filter _⟩
  · simpa only [next,List.toFinset_cons,ff]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma anyBool {f : Bool → Bool} (a) (h : f a = true) : [false,true].any f = true :=
  List.any_eq_true.mpr ⟨a,by cases a <;> simp,h⟩

end FreeSearch1868
end From11165
namespace MonoFrontier
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open From11165
open Basis1868 FreeSearch1868
def Sep (p n : Fin 32) (a : Sig) := bit true p a = true ∧ bit false n a = false
theorem directed {k t S} (h : Live k t S) (noNot : t=0) (p n : Fin 32) : ∃ a ∈ S, Sep p n a := by
  induction h with
  | stop => exact ⟨target,Finset.mem_singleton_self _,by simp [Sep,bit,target,testBit_top,p.isLt]⟩
  | unary ha hf h ih => omega
  | binary ha hb ne fr h ih =>
    obtain ⟨c,hc,sep⟩ := ih noNot
    rcases Finset.mem_insert.mp hc with rfl|hc
    · have bp (d : Bool) (a b : Sig) : Sep p n (bin d a b) → Sep p n a ∨ Sep p n b := by
        simp only [Sep,bit_bin]
        cases d <;> cases bit true p a <;> cases bit true p b <;> cases bit false n a <;> cases bit false n b <;> decide
      rcases bp _ _ _ sep with h|h
      · exact ⟨_,Finset.mem_insert_self ..,h⟩
      · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),h⟩
    · exact ⟨c,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc),sep⟩
def productMove (v : List Sig) (go : List Sig → Bool) (a b : Sig) :=
  [false,true].any fun d =>
    let z := bin d a b
    z != zero && z != one && !(v.contains z) && ([false,true].any fun ka => [false,true].any fun kb => go (next v a b z ka kb))
def atEnd (v : List Sig) := v == [target]
def mark (p : Nat) (a : Sig) := if a.1.testBit p then bnot a.2 else 0
def covered (p : Nat) (v : List Sig) := v.foldr (fun a m => mark p a ||| m) 0
theorem markMem (p n : Fin 32) {a : Sig} {v : List Sig} (hm : a ∈ v) (val : Valid a)
    (sep : Sep p n a) : (covered p v).testBit n = true := by
  have pos : a.1.testBit p = true := sep.1
  have negB : a.2.testBit n = false := sep.2
  have mb : (mark p a).testBit n = true := by simp [mark,pos,testBit_bnot val.2,n.isLt,negB]
  induction v with
  | nil => simp at hm
  | cons b v ih =>
    simp only [List.mem_cons] at hm
    simp only [covered,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases hm with rfl|h
    · exact Or.inl mb
    · exact Or.inr (ih h)
def needed (P k : Nat) (v : List Sig) :=
  decide (v.length ≤ k+1) && (List.range P).all fun p => (covered p v &&& top) == top
theorem necessary {k j v P} (nd : List.Nodup v) (run : Live j 0 v.toFinset)
    (cap : j ≤ k) (lp : P ≤ 32) : needed P k v = true := by
  have size := (live_size run).2
  rw [List.toFinset_card_of_nodup nd] at size
  simp only [needed,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,List.all_eq_true.mpr ?_⟩
  intro p hp;apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro n
  rw [Nat.testBit_and,testBit_top]
  by_cases hn : n < 32
  · have hp' : p < 32 := by have := List.mem_range.mp hp; omega
    obtain ⟨a,ha,hs⟩ := directed run rfl ⟨p,hp'⟩ ⟨n,hn⟩
    have hm := markMem ⟨p,hp'⟩ ⟨n,hn⟩ (List.mem_toFinset.mp ha) (live_proper run a ha).1 hs
    simp [hn,hm]
  · simp [hn]
lemma pullGate {w : List Sig} {z : Sig} {k t S} (h : Live k t S)
    (hz : represented w z ∨ (∃ a ∈ w, proper a ∧ z=neg a) ∨ (∃ d a b, a∈w ∧ b∈w ∧ proper a ∧ proper b ∧ a≠b ∧ z=bin d a b)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ Live k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ w ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨a, ha, hp', eq⟩ | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (neg a)
        have ht : Live k t (insert (neg a) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv; obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv; simpa [hne] using sub v hm
        have hf : neg a ∉ insert a U := by
          intro hh; rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨k+1, t+1, _, by omega, Live.unary hp' hf ht, by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live k t (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv; obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv; simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh; rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨k+1, t, _, by omega, Live.binary pa pb hab hf ht,
          by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, t, S, by omega, h, ?_⟩
    intro a ha; have hn : a ≠ z := fun hh => hm (hh ▸ ha); simpa [hn] using sub a ha
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma extractGates (gs : List Gate) (w : List Sig) (hw : ∀ a ∈ w, Valid a)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ Live k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, by simp, Live.stop, by simpa [execute] using hout⟩
  | cons g gs ih =>
    have hw' : ∀ a ∈ w ++ [gv w g], Valid a := by
      intro a ha; rcases List.mem_append.mp ha with ha | ha
      · exact hw a ha
      · simp only [List.mem_singleton] at ha; exact ha ▸ gv_valid hw g
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) hw' (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l, u, T, hl, hu, hT⟩ := pullGate ht (Basis1868.gate_rep hw g (legal g (by simp))) hs
    exact ⟨l,u,T,by simp only [List.length_cons]; omega,hu,hT⟩

def unaryMove (v : List Sig) (go : List Sig → Bool) (a : Sig) :=
  let z := neg a
  !(v.contains z) && ([false,true].any fun keep => go (z :: v.filter fun c => c != a || keep))
theorem unaryState {a z : Sig} {U : Finset Sig} {v : List Sig} (nd : v.Nodup)
    (rep : v.toFinset = insert a U) (fresh : z ∉ insert a U) :
    let w := z :: v.filter fun c => c != a || decide (a ∈ U)
    w.Nodup ∧ w.toFinset = insert z U := by
  classical
  dsimp only
  have ff : (v.filter fun c => c != a || decide (a ∈ U)).toFinset = U := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
    have mem : c ∈ v ↔ c = a ∨ c ∈ U := by rw [← List.mem_toFinset,rep]; simp
    rw [mem]; by_cases e : c = a <;> simp_all
  constructor
  · apply List.nodup_cons.mpr
    exact ⟨fun h => fresh (rep ▸ List.mem_toFinset.mpr (List.mem_of_mem_filter h)),nd.filter _⟩
  · simp only [List.toFinset_cons,ff]
def continuations (t : Nat) (v : List Sig) (go : Nat → List Sig → Bool) :=
  ((t == 0 && atEnd v) || scanPairs (productMove v (go t)) v) ||
    (t != 0 && v.any (unaryMove v (go (t-1))))
theorem stepMixed {j t S} (run : Live j t S) (k : Nat) (lim : j ≤ k+1)
    (v : List Sig) (nd : v.Nodup) (eq : v.toFinset = S) (go : Nat → List Sig → Bool)
    (ih : ∀ t w, w.Nodup → ∀ h ≤ k, Live h t w.toFinset → go t w = true) :
    continuations t v go = true := by
  cases run with
  | stop =>
    have hv : v = [target] := List.perm_singleton.mp
      (List.perm_of_nodup_nodup_toFinset_eq nd (by simp) (by simpa using eq))
    subst v; simp [continuations,atEnd]
  | @unary j t U a ha fr run =>
    apply Bool.or_eq_true_iff.mpr; right
    simp only [bne_iff_ne,Nat.add_one_ne_zero,Bool.and_eq_true,true_and,Nat.add_sub_cancel] 
    have va : a ∈ v := List.mem_toFinset.mp (eq ▸ Finset.mem_insert_self ..)
    refine ⟨by omega, List.any_eq_true.mpr ⟨a,va,?_⟩⟩
    have nv : neg a ∉ v := fun h => fr (eq ▸ List.mem_toFinset.mpr h)
    simp only [unaryMove,Bool.and_eq_true]
    refine ⟨by simpa using nv,?_⟩
    apply anyBool (decide (a ∈ U))
    obtain ⟨nw,ew⟩ := unaryState nd eq fr
    exact ih _ _ nw j (by omega) (ew ▸ run)
  | @binary j t U a b d ha hb ne fr run =>
    apply Bool.or_eq_true_iff.mpr; left
    apply Bool.or_eq_true_iff.mpr; right
    have va : a ∈ v := List.mem_toFinset.mp (eq ▸ Finset.mem_insert_self ..)
    have vb : b ∈ v := List.mem_toFinset.mp (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have yes (x y : Sig) (rep : v.toFinset = insert x (insert y U))
        (id : bin d x y = bin d a b) : productMove v (go t) x y = true := by
      apply anyBool d
      have fresh : bin d a b ∉ insert x (insert y U) := rep ▸ (eq ▸ fr)
      have nv : bin d a b ∉ v := fun h => fresh (rep ▸ List.mem_toFinset.mpr h)
      simp only [id,Bool.and_eq_true]
      have pp := (live_proper run _ (Finset.mem_insert_self ..)).2
      refine ⟨⟨⟨by simpa using pp.1,by simpa using pp.2⟩,by simpa using nv⟩,?_⟩
      apply anyBool (decide (x ∈ U)); apply anyBool (decide (y ∈ U))
      obtain ⟨ndw,ew⟩ := tailState nd rep fresh
      exact ih _ _ ndw j (by omega) (ew ▸ run)
    apply scanPairs_complete _ va vb ne
    · exact yes a b eq rfl
    · exact yes b a (by rwa [Finset.insert_comm b a]) (bin_comm d b a)


namespace Mixed
open Conflict1868
def key (x : Sig) : ℕ := x.1 * 2^32 + x.2

def insertSignal (x : Sig) : List Sig → List Sig
  | [] => [x]
  | a::as => if key x ≤ key a then x::a::as else a::insertSignal x as

def sortSignals : List Sig → List Sig
  | [] => []
  | a::as => insertSignal a (sortSignals as)

lemma insert_perm (a : Sig) (w : List Sig) : (insertSignal a w).Perm (a::w) := by
  induction w with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : key a ≤ key b
    · simp [insertSignal,h]
    · simpa [insertSignal,h] using (List.Perm.cons b ih).trans (.swap a b bs)

lemma sorted_perm (v : List Sig) : (sortSignals v).Perm v := by
  induction v with
  | nil => exact .refl _
  | cons a bs ih => exact (insert_perm a (sortSignals bs)).trans (.cons a ih)

lemma sorted_set (v : List Sig) : (sortSignals v).toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (sorted_perm v).mem_iff (a:=a)


def markAt (p : Nat) (a : Sig) := if a.1.testBit p then bnot a.2 else a.2
def markAll (p : Nat) (v : List Sig) := v.foldr (fun a m => markAt p a ||| m) 0
theorem markBit (p n : Fin 32) {a : Sig} (hv : Valid a) (hd : D p n a) :
    (markAt p a).testBit n = true := by
  change a.1.testBit p.val ≠ a.2.testBit n.val at hd
  unfold markAt
  cases h : a.1.testBit p.val <;> simp [h, testBit_bnot hv.2 n.val,n.isLt] at *
  all_goals assumption
theorem markMem (p i : Nat) {a : Sig} {v : List Sig} (h : a ∈ v)
    (m : (markAt p a).testBit i = true) : (markAll p v).testBit i = true := by
  induction v with
  | nil => simp at h
  | cons b v ih =>
    simp only [List.mem_cons] at h
    simp only [markAll,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases h with rfl|h
    · exact Or.inl m
    · exact Or.inr (ih h)
def guardS (P : Nat) (v : List Sig) : Bool := (List.range P).all fun p => (markAll p v &&& top) == top
theorem mustGuard {k t v P} (hl : Live k t (List.toFinset v)) (lp : P ≤ 32) : guardS P v = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq; intro n
  rw [Nat.testBit_and,testBit_top]
  by_cases hn : n < 32
  · have hp' : p < 32 := by have := List.mem_range.mp hp; omega
    obtain ⟨a,ha,hd⟩ := pair_sep hl ⟨p,hp'⟩ ⟨n,hn⟩
    have hv := (live_proper hl a ha).1
    have hm := markMem p n (List.mem_toFinset.mp ha) (markBit ⟨p,hp'⟩ ⟨n,hn⟩ hv hd)
    simp [hn,hm]
  · simp [hn]

def eligible (P k t : Nat) (v : List Sig) : Bool :=
  decide (t ≤ k ∧ v.length+t ≤ k+1) && (if t=0 then needed P k v else guardS P v)
theorem eligibleYes {P k t j v} (lp : P ≤ 32) (nd : List.Nodup v) (r : Live j t v.toFinset)
    (hj : j ≤ k) : eligible P k t v = true := by
  obtain ⟨bt,bs⟩ := live_size r
  rw [List.toFinset_card_of_nodup nd] at bs
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  by_cases hz : t=0
  · subst t; simpa using necessary nd r hj lp
  · simpa [hz] using mustGuard r lp
abbrev State := Nat × List Sig
def slot (t : Nat) (v : List Sig) : Nat :=
  (v.foldl (fun v a => (v*17 + a.1 + a.2*13) % 59) t)
def refused (k t : Nat) (v : List Sig) := ∀ j ≤ k, ¬ Live j t v.toFinset
def holds (P k : Nat) (prev : Nat → List State) (a : State) :=
  !(continuations a.1 a.2 (fun t w => eligible P k t w &&
    !(prev (slot t (sortSignals w))).contains (t,sortSignals w)))
theorem certify {P k : Nat} {prev : Nat → List State} {cur : List State} (lp : P ≤ 32)
    (old : ∀ t w, (t,w) ∈ prev (slot t w) → w.Nodup → refused k t w)
    (check : cur.all (holds P k prev) = true) :
    ∀ t v, (t,v) ∈ cur → v.Nodup → refused (k+1) t v := by
  intro t v mem nd j hj r
  have h := stepMixed r k hj v nd rfl (fun u w => eligible P k u w && !(prev (slot u (sortSignals w))).contains (u,sortSignals w)) (by
    intro u w nw i hi h
    have inc : (u,sortSignals w) ∉ prev (slot u (sortSignals w)) := by
      intro hm
      exact old u _ hm ((sorted_perm w).nodup_iff.mpr nw) i hi ((sorted_set w).symm ▸ h)
    simp [eligibleYes lp nw h hi,inc])
  have bad := List.all_eq_true.mp check (t,v) mem
  change !(continuations t v (fun u w => eligible P k u w && !(prev (slot u (sortSignals w))).contains (u,sortSignals w))) = true at bad
  rw [h] at bad
  contradiction
end Mixed
end MonoFrontier

namespace ValueNext
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open From11165 Basis1868 MonoFrontier MonoFrontier.Mixed
def A (u v : Fin 5) := (24611905 : Nat).testBit (5*u.val+v.val)
def circ : Circuit := ⟨[⟨.or,[0, 8]⟩,⟨.not,[10]⟩,⟨.or,[1, 9]⟩,⟨.not,[12]⟩,⟨.or,[6, 4]⟩,⟨.or,[3, 5]⟩,⟨.and,[11, 14]⟩,⟨.and,[15, 13]⟩,⟨.or,[17, 16]⟩],18⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 9 ∧ Represents A C := by
  refine ⟨circ, ?_, ?_, by decide, by decide +kernel⟩
  · intro g h
    simp [circ] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> subst g <;> simp
  · intro j hj
    change j < 9 at hj
    have all : ∀ z : Fin 9, ∀ i ∈ (NestedCover.gateAt circ z.val).inputs, i < 10 + z.val := by decide +kernel
    exact all ⟨j,hj⟩
def raw : List Sig := [(16781313, 1006755855),(33562626, 3223191792),(201375756, 14681856),(4027515120, 16779264),(15732480, 33558528),(353456405, 1073872912),(706912810, 67117057),(1078199360, 2284077346),(2148008064, 306745924),(8390656, 563154056)]
def which (s : Bool) (i : Fin 32) : Fin 5 × Fin 5 := (if s then #[(0, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (4, 4)] else #[(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 4), (4, 3)]).getD (i.val % (if s then 12 else 13)) (0,0)
theorem vals : ∀a∈raw,Valid a := by
  have h : raw.all (fun a => decide (a.1 ≤ top ∧ a.2 ≤ top)) = true := by decide +kernel
  intro a ha
  have e := of_decide_eq_true (List.all_eq_true.mp h a ha)
  exact ⟨valid1_of_le_top e.1,valid1_of_le_top e.2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem good : ∀(s : Bool) (i : Fin 32), A (which s i).1 (which s i).2 = s ∧
    oneEach (which s i).1 (which s i).2 = raw.map (bit s i) := by decide +kernel
theorem output {C : Circuit} (fan : FanInTwo C) (spec : Represents A C) : target ∈ execute C.gates raw := by
  let w:=execute C.gates raw
  have hwv:=execute_valid C.gates raw vals
  have hp (s : Bool) (i : Fin 32) : bit s i (w.getD C.output zero)=s := by
    rw [←b_read]
    change ((execute C.gates raw).map _).getD C.output false=s
    rw [execute_bits _ _ _ _ vals (fun g hg=>(fan g hg).1)]
    have h:=spec (which s i).1 (which s i).2
    rw [(good s i).1,(good s i).2] at h
    exact h
  have hvout:=valid_getD hwv C.output
  have et : w.getD C.output zero=target := by
    apply Prod.ext
    · apply Nat.eq_of_testBit_eq;intro j
      rw [target,testBit_top]
      by_cases hi : j<32
      · simpa [bit,hi] using hp true ⟨j,hi⟩
      · rw [hvout.1 j (by omega)];simp [hi]
    · apply Nat.eq_of_testBit_eq;intro j
      by_cases hi : j<32
      · simpa [bit,target] using hp false ⟨j,hi⟩
      · rw [hvout.2 j (by omega)];exact (Nat.zero_testBit j).symm
  have rep:=get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun h=>h target_proper)

def w1 : Sig := (16781313, 1006755855)
def w2 : Sig := (33562626, 3223191792)
def w3 : Sig := (201375756, 14681856)
def w4 : Sig := (4027515120, 16779264)
def w5 : Sig := (353456405, 1073872912)
def w6 : Sig := (487706909, 1088554768)
def w7 : Sig := (4112470517, 1090652176)
def w8 : Sig := (706912810, 67117057)
def w9 : Sig := (774038062, 81798913)
def w10 : Sig := (4197425914, 83896321)
def w11 : Sig := (1078199360, 2284077346)
def w12 : Sig := (1094980673, 3156599087)
def w13 : Sig := (1111761986, 3359523314)
def w14 : Sig := (1279575116, 2296661794)
def w15 : Sig := (4031710448, 2300856610)
def w16 : Sig := (2148008064, 306745924)
def w17 : Sig := (2164789377, 1045033551)
def w18 : Sig := (2181570690, 3529413364)
def w19 : Sig := (2349383820, 317232964)
def w20 : Sig := (8390656, 563154056)
def w21 : Sig := (25171969, 1032973455)
def w22 : Sig := (41953282, 3785297144)
def w23 : Sig := (209766412, 569446280)
def w24 : Sig := (15732480, 33558528)
def w25 : Sig := (368140053, 1107431440)
def w26 : Sig := (720547626, 100675585)
def w27 : Sig := (1089736512, 2317635874)
theorem joinOK {X : Type} {p : X → Bool} {x y : List X} (a : x.all p = true) (b : y.all p = true) : (x ++ y).all p = true := by simp [a,b]
theorem consOK {X : Type} {p : X → Bool} {x : X} {y : List X} (a : p x = true) (b : y.all p = true) : (x :: y).all p = true := by simp [a,b]
def atBucket (L : List (List State)) (i : Nat) := L.getD i []
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem eachBucket (P : State → Bool) (L : List (List State))
    (h : L.all (fun b => b.all P) = true) (i : Nat) : (atBucket L i).all P = true := by
  induction L generalizing i with
  | nil => cases i <;> rfl
  | cons b bs ih =>
    have hh := Bool.and_eq_true_iff.mp (show b.all P && bs.all (fun z => z.all P) from h)
    cases i with
    | zero => exact hh.1
    | succ i => exact ih hh.2 i
def prev0 (_ : Nat) : List State := []
theorem done0 : ∀ t w, (t,w) ∈ prev0 (slot t w) → w.Nodup → refused 0 t w := by simp [prev0]
def table1 : List (List State) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def prev1 := atBucket table1
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid1 : table1.all (fun b => b.all (holds 12 0 prev0)) = true := by
  exact (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done1 : ∀ t w, (t,w) ∈ prev1 (slot t w) → w.Nodup → refused 1 t w :=
  fun t w => certify (by decide) done0 (eachBucket _ _ valid1 (slot t w)) t w
def table2 : List (List State) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def prev2 := atBucket table2
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid2 : table2.all (fun b => b.all (holds 12 1 prev1)) = true := by
  exact (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done2 : ∀ t w, (t,w) ∈ prev2 (slot t w) → w.Nodup → refused 2 t w :=
  fun t w => certify (by decide) done1 (eachBucket _ _ valid2 (slot t w)) t w
def table3 : List (List State) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def prev3 := atBucket table3
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid3 : table3.all (fun b => b.all (holds 12 2 prev2)) = true := by
  exact (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done3 : ∀ t w, (t,w) ∈ prev3 (slot t w) → w.Nodup → refused 3 t w :=
  fun t w => certify (by decide) done2 (eachBucket _ _ valid3 (slot t w)) t w
def b4_15_0 : List State := [(1,[w21,w25,w18,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_15_0 : b4_15_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_47_0 : List State := [(1,[w22,w26,w17,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_47_0 : b4_47_0.all (holds 12 3 prev3) = true := by decide +kernel
def table4 : List (List State) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],(b4_15_0),[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],(b4_47_0),[],[],[],[],[],[],[],[],[],[],[]]
def prev4 := atBucket table4
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid4 : table4.all (fun b => b.all (holds 12 3 prev3)) = true := by
  exact (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb4_15_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb4_47_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done4 : ∀ t w, (t,w) ∈ prev4 (slot t w) → w.Nodup → refused 4 t w :=
  fun t w => certify (by decide) done3 (eachBucket _ _ valid4 (slot t w)) t w
def b5_1_0 : List State := [(1,[w24,w22,w8,w14,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_0 : b5_1_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_2_0 : List State := [(1,[w20,w1,w25,w18,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_0 : b5_2_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_7_0 : List State := [(1,[w1,w22,w26,w16,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_0 : b5_7_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_8_0 : List State := [(1,[w24,w21,w5,w14,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_0 : b5_8_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_12_0 : List State := [(1,[w21,w2,w25,w16,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_0 : b5_12_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_14_0 : List State := [(1,[w5,w26,w14,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_0 : b5_14_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_20_0 : List State := [(1,[w21,w25,w8,w18,w4]),(1,[w24,w22,w8,w12,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_0 : b5_20_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_22_0 : List State := [(1,[w24,w22,w8,w19,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_0 : b5_22_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_23_0 : List State := [(1,[w25,w8,w12,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_0 : b5_23_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_29_0 : List State := [(1,[w24,w21,w5,w19,w10]),(1,[w24,w22,w8,w17,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_0 : b5_29_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_31_0 : List State := [(1,[w23,w5,w26,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_0 : b5_31_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_37_0 : List State := [(1,[w5,w26,w13,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_0 : b5_37_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_41_0 : List State := [(1,[w20,w2,w26,w17,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_0 : b5_41_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_49_0 : List State := [(1,[w24,w21,w5,w18,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_0 : b5_49_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_51_0 : List State := [(1,[w24,w21,w5,w13,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_0 : b5_51_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_54_0 : List State := [(1,[w25,w8,w14,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_0 : b5_54_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_55_0 : List State := [(1,[w22,w5,w26,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_0 : b5_55_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_56_0 : List State := [(1,[w23,w25,w8,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_0 : b5_56_0.all (holds 12 4 prev4) = true := by decide +kernel
def table5 : List (List State) := [[],(b5_1_0),(b5_2_0),[],[],[],[],(b5_7_0),(b5_8_0),[],[],[],(b5_12_0),[],(b5_14_0),[],[],[],[],[],(b5_20_0),[],(b5_22_0),(b5_23_0),[],[],[],[],[],(b5_29_0),[],(b5_31_0),[],[],[],[],[],(b5_37_0),[],[],[],(b5_41_0),[],[],[],[],[],[],[],(b5_49_0),[],(b5_51_0),[],[],(b5_54_0),(b5_55_0),(b5_56_0),[],[]]
def prev5 := atBucket table5
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid5 : table5.all (fun b => b.all (holds 12 4 prev4)) = true := by
  exact (consOK rfl (consOK cb5_1_0 (consOK cb5_2_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb5_7_0 (consOK cb5_8_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb5_12_0 (consOK rfl (consOK cb5_14_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb5_20_0 (consOK rfl (consOK cb5_22_0 (consOK cb5_23_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb5_29_0 (consOK rfl (consOK cb5_31_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb5_37_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb5_41_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb5_49_0 (consOK rfl (consOK cb5_51_0 (consOK rfl (consOK rfl (consOK cb5_54_0 (consOK cb5_55_0 (consOK cb5_56_0 (consOK rfl (consOK rfl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done5 : ∀ t w, (t,w) ∈ prev5 (slot t w) → w.Nodup → refused 5 t w :=
  fun t w => certify (by decide) done4 (eachBucket _ _ valid5 (slot t w)) t w
def b6_0_0 : List State := [(1,[w2,w25,w8,w12,w16,w4]),(1,[w20,w24,w1,w5,w14,w10]),(1,[w20,w24,w2,w8,w14,w7]),(1,[w24,w21,w3,w5,w16,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_0 : b6_0_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_2_0 : List State := [(1,[w20,w2,w3,w11,w17,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_0 : b6_2_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_3_0 : List State := [(1,[w24,w5,w8,w14,w17,w4]),(1,[w24,w21,w2,w5,w11,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_0 : b6_3_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_5_0 : List State := [(1,[w24,w1,w22,w8,w11,w7]),(1,[w24,w21,w2,w5,w16,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_0 : b6_5_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_6_0 : List State := [(1,[w20,w1,w2,w26,w16,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_0 : b6_6_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_7_0 : List State := [(1,[w24,w1,w22,w8,w16,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_0 : b6_7_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_8_0 : List State := [(1,[w20,w24,w1,w13,w16,w10]),(1,[w24,w21,w5,w8,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_0 : b6_8_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_10_0 : List State := [(1,[w24,w21,w5,w8,w13,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_0 : b6_10_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_11_0 : List State := [(1,[w1,w22,w5,w26,w16,w4]),(1,[w20,w3,w25,w8,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_0 : b6_11_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_12_0 : List State := [(1,[w20,w2,w5,w26,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_0 : b6_12_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_16_0 : List State := [(1,[w1,w22,w3,w26,w11,w16]),(1,[w24,w5,w8,w14,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_0 : b6_16_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_17_0 : List State := [(1,[w3,w5,w26,w11,w17,w4]),(1,[w21,w2,w25,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_0 : b6_17_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_18_0 : List State := [(1,[w21,w2,w3,w25,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_0 : b6_18_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_19_0 : List State := [(1,[w20,w24,w2,w8,w12,w7]),(1,[w24,w5,w8,w13,w19,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_0 : b6_19_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_21_0 : List State := [(1,[w20,w24,w1,w5,w19,w10]),(1,[w20,w24,w2,w8,w19,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_0 : b6_21_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_22_0 : List State := [(1,[w24,w23,w5,w8,w12,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_0 : b6_22_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_24_0 : List State := [(1,[w24,w5,w8,w12,w19,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_0 : b6_24_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_26_0 : List State := [(1,[w24,w5,w8,w13,w17,w4]),(1,[w24,w21,w5,w8,w14,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_0 : b6_26_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_27_0 : List State := [(1,[w1,w2,w23,w5,w26,w16]),(1,[w20,w1,w2,w8,w19,w7]),(1,[w20,w1,w2,w25,w16,w10]),(1,[w24,w22,w5,w8,w14,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_0 : b6_27_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_28_0 : List State := [(1,[w20,w24,w2,w8,w17,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_0 : b6_28_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_29_0 : List State := [(1,[w1,w5,w26,w14,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_0 : b6_29_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_31_0 : List State := [(1,[w2,w25,w8,w14,w16,w4]),(1,[w20,w2,w3,w8,w17,w7]),(1,[w24,w23,w5,w8,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_0 : b6_31_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_33_0 : List State := [(1,[w2,w23,w25,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_0 : b6_33_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_35_0 : List State := [(1,[w20,w1,w25,w8,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_0 : b6_35_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_36_0 : List State := [(1,[w20,w1,w26,w13,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_0 : b6_36_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_40_0 : List State := [(1,[w20,w2,w25,w12,w16,w4]),(1,[w20,w24,w1,w11,w18,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_0 : b6_40_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_41_0 : List State := [(1,[w20,w1,w2,w5,w19,w10]),(1,[w20,w24,w1,w5,w18,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_0 : b6_41_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_43_0 : List State := [(1,[w20,w24,w1,w5,w13,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_0 : b6_43_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_44_0 : List State := [(1,[w20,w24,w2,w12,w16,w7]),(1,[w21,w2,w3,w25,w8,w16]),(1,[w24,w5,w8,w12,w18,w4]),(1,[w24,w22,w3,w8,w11,w7]),(1,[w24,w23,w5,w8,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_0 : b6_44_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_45_0 : List State := [(1,[w20,w3,w5,w26,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_0 : b6_45_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_46_0 : List State := [(1,[w1,w23,w5,w26,w16,w4]),(1,[w2,w5,w26,w11,w17,w4]),(1,[w21,w2,w25,w8,w16,w4]),(1,[w24,w22,w3,w8,w16,w7]),(1,[w24,w22,w5,w8,w12,w4]),(1,[w24,w23,w5,w8,w13,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_0 : b6_46_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_47_0 : List State := [(1,[w24,w21,w5,w8,w19,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_0 : b6_47_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_48_0 : List State := [(1,[w24,w22,w5,w8,w19,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_0 : b6_48_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_52_0 : List State := [(1,[w1,w2,w23,w25,w8,w16]),(1,[w1,w5,w26,w13,w16,w4]),(1,[w1,w25,w8,w11,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_0 : b6_52_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_55_0 : List State := [(1,[w1,w22,w3,w5,w26,w16]),(1,[w20,w1,w3,w11,w18,w10]),(1,[w24,w22,w5,w8,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_55_0 : b6_55_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_56_0 : List State := [(1,[w1,w22,w26,w11,w16,w4]),(1,[w20,w1,w3,w5,w18,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_0 : b6_56_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_57_0 : List State := [(1,[w3,w25,w8,w11,w18,w4]),(1,[w24,w21,w3,w5,w11,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_0 : b6_57_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_58_0 : List State := [(1,[w20,w24,w2,w11,w17,w7])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_0 : b6_58_0.all (holds 12 5 prev5) = true := by decide +kernel
def table6 : List (List State) := [(b6_0_0),[],(b6_2_0),(b6_3_0),[],(b6_5_0),(b6_6_0),(b6_7_0),(b6_8_0),[],(b6_10_0),(b6_11_0),(b6_12_0),[],[],[],(b6_16_0),(b6_17_0),(b6_18_0),(b6_19_0),[],(b6_21_0),(b6_22_0),[],(b6_24_0),[],(b6_26_0),(b6_27_0),(b6_28_0),(b6_29_0),[],(b6_31_0),[],(b6_33_0),[],(b6_35_0),(b6_36_0),[],[],[],(b6_40_0),(b6_41_0),[],(b6_43_0),(b6_44_0),(b6_45_0),(b6_46_0),(b6_47_0),(b6_48_0),[],[],[],(b6_52_0),[],[],(b6_55_0),(b6_56_0),(b6_57_0),(b6_58_0)]
def prev6 := atBucket table6
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid6 : table6.all (fun b => b.all (holds 12 5 prev5)) = true := by
  exact (consOK cb6_0_0 (consOK rfl (consOK cb6_2_0 (consOK cb6_3_0 (consOK rfl (consOK cb6_5_0 (consOK cb6_6_0 (consOK cb6_7_0 (consOK cb6_8_0 (consOK rfl (consOK cb6_10_0 (consOK cb6_11_0 (consOK cb6_12_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb6_16_0 (consOK cb6_17_0 (consOK cb6_18_0 (consOK cb6_19_0 (consOK rfl (consOK cb6_21_0 (consOK cb6_22_0 (consOK rfl (consOK cb6_24_0 (consOK rfl (consOK cb6_26_0 (consOK cb6_27_0 (consOK cb6_28_0 (consOK cb6_29_0 (consOK rfl (consOK cb6_31_0 (consOK rfl (consOK cb6_33_0 (consOK rfl (consOK cb6_35_0 (consOK cb6_36_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb6_40_0 (consOK cb6_41_0 (consOK rfl (consOK cb6_43_0 (consOK cb6_44_0 (consOK cb6_45_0 (consOK cb6_46_0 (consOK cb6_47_0 (consOK cb6_48_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb6_52_0 (consOK rfl (consOK rfl (consOK cb6_55_0 (consOK cb6_56_0 (consOK cb6_57_0 (consOK cb6_58_0 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done6 : ∀ t w, (t,w) ∈ prev6 (slot t w) → w.Nodup → refused 6 t w :=
  fun t w => certify (by decide) done5 (eachBucket _ _ valid6 (slot t w)) t w
def b7_0_0 : List State := [(1,[w20,w24,w2,w3,w11,w16,w7]),(1,[w20,w24,w3,w8,w11,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_0_0 : b7_0_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_1_0 : List State := [(1,[w20,w1,w2,w3,w8,w27,w16]),(1,[w20,w2,w3,w5,w11,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_1_0 : b7_1_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_3_0 : List State := [(1,[w1,w2,w5,w8,w11,w19,w4]),(1,[w20,w24,w1,w2,w11,w16,w7]),(1,[w20,w24,w3,w5,w8,w12,w4]),(1,[w24,w3,w5,w8,w12,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_3_0 : b7_3_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_4_0 : List State := [(1,[w20,w1,w2,w3,w25,w8,w16]),(1,[w24,w2,w5,w8,w14,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_4_0 : b7_4_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_5_0 : List State := [(1,[w24,w1,w5,w8,w11,w19,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_5_0 : b7_5_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_6_0 : List State := [(1,[w20,w1,w2,w25,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_6_0 : b7_6_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_7_0 : List State := [(1,[w1,w2,w3,w5,w26,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_7_0 : b7_7_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_8_0 : List State := [(1,[w20,w24,w1,w5,w8,w14,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_8_0 : b7_8_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_9_0 : List State := [(1,[w1,w2,w3,w5,w8,w27,w16]),(1,[w20,w1,w3,w5,w8,w18,w4]),(1,[w20,w24,w2,w5,w11,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_9_0 : b7_9_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_10_0 : List State := [(1,[w20,w24,w2,w5,w8,w14,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_10_0 : b7_10_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_11_0 : List State := [(1,[w20,w1,w2,w3,w8,w11,w7]),(1,[w24,w1,w22,w3,w5,w8,w11]),(1,[w24,w22,w3,w8,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_11_0 : b7_11_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_12_0 : List State := [(1,[w20,w24,w3,w5,w8,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_12_0 : b7_12_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_13_0 : List State := [(1,[w20,w1,w2,w3,w8,w16,w7]),(1,[w20,w1,w2,w9,w11,w16,w4]),(1,[w20,w1,w3,w26,w11,w16,w4]),(1,[w20,w24,w1,w2,w9,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_13_0 : b7_13_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_14_0 : List State := [(1,[w20,w2,w3,w25,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_14_0 : b7_14_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_15_0 : List State := [(1,[w20,w1,w2,w5,w8,w19,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_15_0 : b7_15_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_16_0 : List State := [(1,[w24,w21,w2,w5,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_16_0 : b7_16_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_17_0 : List State := [(1,[w20,w1,w2,w3,w5,w16,w15]),(1,[w24,w3,w5,w8,w11,w17,w4]),(1,[w24,w21,w3,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_17_0 : b7_17_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_19_0 : List State := [(1,[w1,w2,w3,w25,w8,w11,w16]),(1,[w20,w1,w2,w6,w11,w16,w4]),(1,[w24,w21,w3,w5,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_19_0 : b7_19_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_20_0 : List State := [(1,[w1,w2,w25,w8,w11,w16,w4]),(1,[w24,w1,w22,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_20_0 : b7_20_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_22_0 : List State := [(1,[w24,w1,w22,w5,w8,w16,w4]),(1,[w24,w21,w2,w3,w5,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_22_0 : b7_22_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_23_0 : List State := [(1,[w1,w3,w5,w26,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_23_0 : b7_23_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_24_0 : List State := [(1,[w20,w24,w1,w8,w11,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_24_0 : b7_24_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_25_0 : List State := [(1,[w20,w1,w2,w3,w5,w11,w10]),(1,[w20,w24,w3,w5,w8,w18,w4]),(1,[w24,w1,w5,w8,w11,w18,w4]),(1,[w24,w1,w22,w3,w5,w8,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_25_0 : b7_25_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_26_0 : List State := [(1,[w20,w1,w2,w3,w11,w16,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_26_0 : b7_26_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_27_0 : List State := [(1,[w20,w1,w2,w3,w5,w16,w10]),(1,[w20,w1,w3,w5,w26,w16,w4]),(1,[w20,w24,w1,w9,w11,w16,w4]),(1,[w20,w24,w2,w3,w8,w11,w7]),(1,[w20,w24,w3,w5,w8,w13,w4]),(1,[w20,w24,w3,w8,w13,w16,w4]),(1,[w24,w1,w22,w3,w8,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_27_0 : b7_27_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_28_0 : List State := [(1,[w2,w3,w5,w8,w11,w17,w4]),(1,[w20,w24,w3,w5,w12,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_28_0 : b7_28_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_29_0 : List State := [(1,[w20,w24,w1,w5,w8,w19,w4]),(1,[w20,w24,w2,w3,w8,w16,w7]),(1,[w20,w24,w2,w5,w8,w12,w4]),(1,[w24,w1,w5,w8,w14,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_29_0 : b7_29_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_30_0 : List State := [(1,[w20,w2,w3,w5,w8,w17,w4]),(1,[w20,w24,w1,w2,w8,w11,w7]),(1,[w24,w2,w23,w5,w8,w11,w4]),(1,[w24,w3,w5,w8,w11,w18,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_30_0 : b7_30_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_31_0 : List State := [(1,[w20,w24,w2,w5,w8,w19,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_31_0 : b7_31_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_32_0 : List State := [(1,[w20,w1,w2,w3,w5,w27,w16]),(1,[w20,w24,w1,w2,w8,w16,w7]),(1,[w24,w2,w5,w8,w12,w16,w4]),(1,[w24,w2,w23,w5,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_32_0 : b7_32_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_34_0 : List State := [(1,[w24,w21,w2,w3,w5,w8,w11]),(1,[w24,w22,w3,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_34_0 : b7_34_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_35_0 : List State := [(1,[w20,w24,w2,w6,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_35_0 : b7_35_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_36_0 : List State := [(1,[w20,w1,w2,w25,w11,w16,w4]),(1,[w24,w22,w3,w5,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_36_0 : b7_36_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_37_0 : List State := [(1,[w20,w1,w2,w3,w25,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_37_0 : b7_37_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_38_0 : List State := [(1,[w2,w3,w25,w8,w11,w16,w4]),(1,[w20,w1,w2,w3,w5,w26,w16]),(1,[w20,w24,w2,w5,w8,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_38_0 : b7_38_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_39_0 : List State := [(1,[w20,w1,w2,w26,w11,w16,w4]),(1,[w20,w24,w1,w3,w5,w11,w10]),(1,[w24,w2,w5,w8,w11,w19,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_39_0 : b7_39_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_40_0 : List State := [(1,[w20,w24,w1,w3,w11,w16,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_40_0 : b7_40_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_41_0 : List State := [(1,[w20,w1,w2,w3,w5,w8,w15]),(1,[w20,w24,w1,w3,w5,w16,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_41_0 : b7_41_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_42_0 : List State := [(1,[w20,w24,w3,w5,w11,w17,w4]),(1,[w24,w1,w2,w23,w5,w8,w11])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_42_0 : b7_42_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_43_0 : List State := [(1,[w20,w1,w2,w3,w11,w16,w7]),(1,[w20,w1,w3,w8,w11,w18,w4]),(1,[w24,w21,w2,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_43_0 : b7_43_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_44_0 : List State := [(1,[w20,w2,w3,w25,w11,w16,w4]),(1,[w20,w24,w1,w2,w5,w11,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_44_0 : b7_44_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_45_0 : List State := [(1,[w20,w1,w2,w3,w8,w16,w15]),(1,[w20,w24,w1,w2,w11,w16,w10]),(1,[w24,w21,w2,w5,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_45_0 : b7_45_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_46_0 : List State := [(1,[w20,w24,w1,w2,w5,w16,w10]),(1,[w24,w2,w5,w8,w11,w17,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_46_0 : b7_46_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_48_0 : List State := [(1,[w24,w21,w2,w3,w5,w8,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_48_0 : b7_48_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_49_0 : List State := [(1,[w20,w24,w1,w5,w8,w18,w4]),(1,[w24,w21,w3,w5,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_49_0 : b7_49_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_51_0 : List State := [(1,[w20,w24,w1,w5,w8,w13,w4]),(1,[w20,w24,w1,w8,w13,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_51_0 : b7_51_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_52_0 : List State := [(1,[w1,w2,w5,w26,w11,w16,w4]),(1,[w24,w1,w5,w8,w13,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_52_0 : b7_52_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_53_0 : List State := [(1,[w1,w3,w5,w8,w11,w18,w4]),(1,[w20,w1,w2,w5,w26,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_53_0 : b7_53_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_54_0 : List State := [(1,[w20,w24,w2,w5,w12,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_54_0 : b7_54_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_55_0 : List State := [(1,[w20,w24,w1,w2,w6,w11,w16]),(1,[w24,w1,w23,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_55_0 : b7_55_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_56_0 : List State := [(1,[w24,w1,w2,w23,w5,w8,w16]),(1,[w24,w1,w22,w8,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_56_0 : b7_56_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_57_0 : List State := [(1,[w24,w1,w23,w5,w8,w16,w4]),(1,[w24,w3,w5,w8,w13,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_57_0 : b7_57_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_58_0 : List State := [(1,[w20,w1,w2,w3,w26,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_58_0 : b7_58_0.all (holds 12 6 prev6) = true := by decide +kernel
def table7 : List (List State) := [(b7_0_0),(b7_1_0),[],(b7_3_0),(b7_4_0),(b7_5_0),(b7_6_0),(b7_7_0),(b7_8_0),(b7_9_0),(b7_10_0),(b7_11_0),(b7_12_0),(b7_13_0),(b7_14_0),(b7_15_0),(b7_16_0),(b7_17_0),[],(b7_19_0),(b7_20_0),[],(b7_22_0),(b7_23_0),(b7_24_0),(b7_25_0),(b7_26_0),(b7_27_0),(b7_28_0),(b7_29_0),(b7_30_0),(b7_31_0),(b7_32_0),[],(b7_34_0),(b7_35_0),(b7_36_0),(b7_37_0),(b7_38_0),(b7_39_0),(b7_40_0),(b7_41_0),(b7_42_0),(b7_43_0),(b7_44_0),(b7_45_0),(b7_46_0),[],(b7_48_0),(b7_49_0),[],(b7_51_0),(b7_52_0),(b7_53_0),(b7_54_0),(b7_55_0),(b7_56_0),(b7_57_0),(b7_58_0)]
def prev7 := atBucket table7
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid7 : table7.all (fun b => b.all (holds 12 6 prev6)) = true := by
  exact (consOK cb7_0_0 (consOK cb7_1_0 (consOK rfl (consOK cb7_3_0 (consOK cb7_4_0 (consOK cb7_5_0 (consOK cb7_6_0 (consOK cb7_7_0 (consOK cb7_8_0 (consOK cb7_9_0 (consOK cb7_10_0 (consOK cb7_11_0 (consOK cb7_12_0 (consOK cb7_13_0 (consOK cb7_14_0 (consOK cb7_15_0 (consOK cb7_16_0 (consOK cb7_17_0 (consOK rfl (consOK cb7_19_0 (consOK cb7_20_0 (consOK rfl (consOK cb7_22_0 (consOK cb7_23_0 (consOK cb7_24_0 (consOK cb7_25_0 (consOK cb7_26_0 (consOK cb7_27_0 (consOK cb7_28_0 (consOK cb7_29_0 (consOK cb7_30_0 (consOK cb7_31_0 (consOK cb7_32_0 (consOK rfl (consOK cb7_34_0 (consOK cb7_35_0 (consOK cb7_36_0 (consOK cb7_37_0 (consOK cb7_38_0 (consOK cb7_39_0 (consOK cb7_40_0 (consOK cb7_41_0 (consOK cb7_42_0 (consOK cb7_43_0 (consOK cb7_44_0 (consOK cb7_45_0 (consOK cb7_46_0 (consOK rfl (consOK cb7_48_0 (consOK cb7_49_0 (consOK rfl (consOK cb7_51_0 (consOK cb7_52_0 (consOK cb7_53_0 (consOK cb7_54_0 (consOK cb7_55_0 (consOK cb7_56_0 (consOK cb7_57_0 (consOK cb7_58_0 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done7 : ∀ t w, (t,w) ∈ prev7 (slot t w) → w.Nodup → refused 7 t w :=
  fun t w => certify (by decide) done6 (eachBucket _ _ valid7 (slot t w)) t w
def b8_3_0 : List State := [(1,[w24,w1,w2,w5,w8,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_3_0 : b8_3_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_4_0 : List State := [(1,[w20,w1,w2,w3,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_4_0 : b8_4_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_5_0 : List State := [(1,[w20,w24,w1,w2,w5,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_5_0 : b8_5_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_6_0 : List State := [(1,[w20,w1,w2,w3,w5,w8,w16,w4]),(1,[w20,w24,w1,w3,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_6_0 : b8_6_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_8_0 : List State := [(1,[w20,w24,w1,w3,w5,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_8_0 : b8_8_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_9_0 : List State := [(1,[w20,w24,w1,w2,w8,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_9_0 : b8_9_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_11_0 : List State := [(1,[w20,w24,w1,w2,w3,w5,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_11_0 : b8_11_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_13_0 : List State := [(1,[w20,w24,w2,w3,w5,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_13_0 : b8_13_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_17_0 : List State := [(1,[w20,w24,w2,w3,w8,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_17_0 : b8_17_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_21_0 : List State := [(1,[w24,w2,w3,w5,w8,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_21_0 : b8_21_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_23_0 : List State := [(1,[w20,w24,w1,w2,w3,w5,w8,w11])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_23_0 : b8_23_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_28_0 : List State := [(1,[w24,w1,w2,w3,w5,w8,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_28_0 : b8_28_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_32_0 : List State := [(1,[w20,w24,w1,w2,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_32_0 : b8_32_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_33_0 : List State := [(1,[w24,w1,w3,w5,w8,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_33_0 : b8_33_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_34_0 : List State := [(1,[w20,w24,w1,w2,w5,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_34_0 : b8_34_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_36_0 : List State := [(1,[w20,w1,w2,w3,w5,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_36_0 : b8_36_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_37_0 : List State := [(1,[w20,w24,w1,w2,w3,w5,w8,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_37_0 : b8_37_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_38_0 : List State := [(1,[w20,w24,w1,w3,w5,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_38_0 : b8_38_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_39_0 : List State := [(1,[w20,w24,w1,w2,w3,w8,w11,w16])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_39_0 : b8_39_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_40_0 : List State := [(1,[w20,w1,w2,w3,w8,w11,w16,w4]),(1,[w20,w24,w2,w3,w5,w8,w11,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_40_0 : b8_40_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_42_0 : List State := [(1,[w20,w24,w1,w3,w8,w11,w16,w4]),(1,[w20,w24,w2,w3,w5,w8,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_42_0 : b8_42_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_58_0 : List State := [(1,[w1,w2,w3,w5,w8,w11,w16,w4])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_58_0 : b8_58_0.all (holds 12 7 prev7) = true := by decide +kernel
def table8 : List (List State) := [[],[],[],(b8_3_0),(b8_4_0),(b8_5_0),(b8_6_0),[],(b8_8_0),(b8_9_0),[],(b8_11_0),[],(b8_13_0),[],[],[],(b8_17_0),[],[],[],(b8_21_0),[],(b8_23_0),[],[],[],[],(b8_28_0),[],[],[],(b8_32_0),(b8_33_0),(b8_34_0),[],(b8_36_0),(b8_37_0),(b8_38_0),(b8_39_0),(b8_40_0),[],(b8_42_0),[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],(b8_58_0)]
def prev8 := atBucket table8
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid8 : table8.all (fun b => b.all (holds 12 7 prev7)) = true := by
  exact (consOK rfl (consOK rfl (consOK rfl (consOK cb8_3_0 (consOK cb8_4_0 (consOK cb8_5_0 (consOK cb8_6_0 (consOK rfl (consOK cb8_8_0 (consOK cb8_9_0 (consOK rfl (consOK cb8_11_0 (consOK rfl (consOK cb8_13_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb8_17_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb8_21_0 (consOK rfl (consOK cb8_23_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb8_28_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb8_32_0 (consOK cb8_33_0 (consOK cb8_34_0 (consOK rfl (consOK cb8_36_0 (consOK cb8_37_0 (consOK cb8_38_0 (consOK cb8_39_0 (consOK cb8_40_0 (consOK rfl (consOK cb8_42_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb8_58_0 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done8 : ∀ t w, (t,w) ∈ prev8 (slot t w) → w.Nodup → refused 8 t w :=
  fun t w => certify (by decide) done7 (eachBucket _ _ valid8 (slot t w)) t w
theorem initialND : raw.Nodup := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem initialOK : raw.sublists.all (fun v => (List.range 9).all (fun t =>
  !eligible 12 8 t v || (prev8 (slot t (sortSignals v))).contains (t,sortSignals v))) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem lower (C : Circuit) (fan : FanInTwo C) (spec : Represents A C) : 9 ≤ C.size := by
  obtain ⟨k,t,S,cap,r,inc⟩ := extractGates C.gates raw vals fan (output fan spec)
  by_contra! small
  change C.gates.length < 9 at small
  let v := raw.filter fun a => decide (a ∈ S)
  have eq : v.toFinset = S := by ext a; simp [v]; exact fun h => inc a h
  have hv : v.Nodup := initialND.filter _
  have mem : v ∈ raw.sublists := List.mem_sublists.mpr (List.filter_sublist ..)
  have rk : Live k t v.toFinset := eq.symm ▸ r
  have lim : k ≤ 8 := by omega
  have ok := eligibleYes (P:=12) (by decide) hv rk lim
  have lt := (live_size r).1
  have belongs := List.all_eq_true.mp (List.all_eq_true.mp initialOK v mem) t (List.mem_range.mpr (by omega))
  have hh : (t,sortSignals v) ∈ prev8 (slot t (sortSignals v)) := by simpa [ok] using belongs
  exact done8 t _ hh ((sorted_perm v).nodup_iff.mpr hv) k lim ((sorted_set v).symm ▸ rk)
end ValueNext

end PEqualNP.Outside.V_meta_124007__k9

theorem PEqualNP.Outside.V_meta_124007__k9 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24611905 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24611905 (5 * i.val + j.val)) C →
  9 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124007__k9.ValueNext.upper, fun C h _ r => PEqualNP.Outside.V_meta_124007__k9.ValueNext.lower C h r⟩
