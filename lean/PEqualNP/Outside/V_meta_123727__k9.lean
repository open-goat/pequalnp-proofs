import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123727__k9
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
def A (u v : Fin 5) := (11771011 : Nat).testBit (5*u.val+v.val)
def circ : Circuit := ⟨[⟨.or,[0, 4]⟩,⟨.and,[7, 10]⟩,⟨.or,[9, 11]⟩,⟨.not,[12]⟩,⟨.or,[1, 8]⟩,⟨.not,[14]⟩,⟨.or,[7, 15]⟩,⟨.or,[4, 16]⟩,⟨.and,[13, 17]⟩],18⟩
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
def raw : List Sig := [(50343939, 469819399),(67125252, 3759079544),(939753528, 3146112),(3223060928, 12584448),(14683648, 50337792),(1227133513, 536936456),(2454267026, 1073872912),(605176100, 83896321),(8390656, 2287223458),(0, 313038148)]
def which (s : Bool) (i : Fin 32) : Fin 5 × Fin 5 := (if s then #[(0, 0), (0, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 3)] else #[(0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 3), (1, 4), (2, 3), (2, 4), (3, 3), (3, 4), (4, 2), (4, 4)]).getD (i.val % (if s then 12 else 13)) (0,0)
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

def w1 : Sig := (16781313, 0)
def w2 : Sig := (33562626, 0)
def w3 : Sig := (0, 67117057)
def w4 : Sig := (16781313, 67117057)
def w5 : Sig := (33562626, 67117057)
def w6 : Sig := (0, 134234114)
def w7 : Sig := (0, 201351171)
def w8 : Sig := (50343939, 201351171)
def w9 : Sig := (0, 268468228)
def w10 : Sig := (0, 335585285)
def w11 : Sig := (50343939, 335585285)
def w12 : Sig := (16781313, 469819399)
def w13 : Sig := (33562626, 469819399)
def w14 : Sig := (50343939, 469819399)
def w15 : Sig := (0, 536936456)
def w16 : Sig := (50343939, 1006755855)
def w17 : Sig := (0, 1073872912)
def w18 : Sig := (50343939, 1543692311)
def w19 : Sig := (0, 1610809368)
def w20 : Sig := (67125252, 0)
def w21 : Sig := (67125252, 67117057)
def w22 : Sig := (117469191, 469819399)
def w23 : Sig := (0, 2147745824)
def w24 : Sig := (50343939, 2617565223)
def w25 : Sig := (67125252, 3758555192)
def w26 : Sig := (0, 524352)
def w27 : Sig := (50343939, 470343751)
def w28 : Sig := (67125252, 1611333720)
def w29 : Sig := (0, 3759079544)
def w30 : Sig := (67125252, 3759079544)
def w31 : Sig := (83906565, 3759079544)
def w32 : Sig := (100687878, 3759079544)
def w33 : Sig := (67125252, 3826196601)
def w34 : Sig := (67125252, 3893313658)
def w35 : Sig := (67125252, 4027547772)
def w36 : Sig := (117469191, 4228898943)
def w37 : Sig := (134250504, 0)
def w38 : Sig := (184594443, 469819399)
def w39 : Sig := (268501008, 0)
def w40 : Sig := (318844947, 469819399)
def w41 : Sig := (537002016, 0)
def w42 : Sig := (604127268, 3759079544)
def w43 : Sig := (0, 1048704)
def w44 : Sig := (50343939, 470868103)
def w45 : Sig := (67125252, 3760128248)
def w46 : Sig := (0, 2097408)
def w47 : Sig := (50343939, 471916807)
def w48 : Sig := (67125252, 3761176952)
def w49 : Sig := (939753528, 3146112)
def w50 : Sig := (939753528, 137380226)
def w51 : Sig := (990097467, 472965511)
def w52 : Sig := (1006878780, 3762225656)
def w53 : Sig := (1074004032, 0)
def w54 : Sig := (1124347971, 469819399)
def w55 : Sig := (2148008064, 0)
def w56 : Sig := (2198352003, 469819399)
def w57 : Sig := (1048832, 0)
def w58 : Sig := (68174084, 3759079544)
def w59 : Sig := (538050848, 0)
def w60 : Sig := (605176100, 3759079544)
def w61 : Sig := (940802360, 3146112)
def w62 : Sig := (0, 4194816)
def w63 : Sig := (50343939, 474014215)
def w64 : Sig := (67125252, 3763274360)
def w65 : Sig := (0, 139477634)
def w66 : Sig := (0, 2287223458)
def w67 : Sig := (67125252, 3898557178)
def w68 : Sig := (605176100, 2354340515)
def w69 : Sig := (605176100, 3965674235)
def w70 : Sig := (4213158395, 206594691)
def w71 : Sig := (4280283647, 3965149883)
def w72 : Sig := (0, 8389632)
def w73 : Sig := (50343939, 478209031)
def w74 : Sig := (67125252, 3767469176)
def w75 : Sig := (4213158395, 346072325)
def w76 : Sig := (4280283647, 1957406045)
def w77 : Sig := (605176100, 2633820135)
def w78 : Sig := (605176100, 4244629503)
def w79 : Sig := (1830211949, 3170756591)
def w80 : Sig := (3055247798, 3707693047)
def w81 : Sig := (3223060928, 12584448)
def w82 : Sig := (3223060928, 146818562)
def w83 : Sig := (3273404867, 482403847)
def w84 : Sig := (3290186180, 3771663992)
def w85 : Sig := (3760062944, 12584448)
def w86 : Sig := (4162814456, 15730560)
def w87 : Sig := (4162814456, 149964674)
def w88 : Sig := (4213158395, 485549959)
def w89 : Sig := (4229939708, 3774810104)
def w90 : Sig := (4280283647, 4177512446)
def w91 : Sig := (4280283647, 4244629503)
def w92 : Sig := (2097664, 0)
def w93 : Sig := (52441603, 469819399)
def w94 : Sig := (69222916, 3759079544)
def w95 : Sig := (1227133513, 536936456)
def w96 : Sig := (1227133513, 604053513)
def w97 : Sig := (1260696139, 1006755855)
def w98 : Sig := (1294258765, 3759079544)
def w99 : Sig := (1327821391, 4228898943)
def w100 : Sig := (2032636537, 540082568)
def w101 : Sig := (3376190409, 549520904)
def w102 : Sig := (4181693433, 552667016)
def w103 : Sig := (4282381311, 4244629503)
def w104 : Sig := (4195328, 0)
def w105 : Sig := (54539267, 469819399)
def w106 : Sig := (71320580, 3759079544)
def w107 : Sig := (2454267026, 1073872912)
def w108 : Sig := (2454267026, 1140989969)
def w109 : Sig := (2471048339, 1543692311)
def w110 : Sig := (2521392278, 3759079544)
def w111 : Sig := (2538173591, 4228898943)
def w112 : Sig := (3125519546, 1077019024)
def w113 : Sig := (3529319890, 1086457360)
def w114 : Sig := (4200572410, 1089603472)
def w115 : Sig := (4284478975, 4244629503)
def w116 : Sig := (3681400539, 0)
def w117 : Sig := (3681400539, 1610809368)
def w118 : Sig := (3681400539, 1677926425)
def w119 : Sig := (3681400539, 2080628767)
def w120 : Sig := (3748525791, 3759079544)
def w121 : Sig := (4218402555, 1613955480)
def w122 : Sig := (3682449371, 1623393816)
def w123 : Sig := (4219451387, 1626539928)
def w124 : Sig := (0, 16779264)
def w125 : Sig := (0, 83896321)
def w126 : Sig := (50343939, 486598663)
def w127 : Sig := (67125252, 83896321)
def w128 : Sig := (67125252, 3775858808)
def w129 : Sig := (604127268, 83896321)
def w130 : Sig := (68174084, 83896321)
def w131 : Sig := (605176100, 16779264)
def w132 : Sig := (605176100, 83896321)
def w133 : Sig := (605176100, 218130435)
def w134 : Sig := (605176100, 352364549)
def w135 : Sig := (655520039, 486598663)
def w136 : Sig := (605176100, 1694705689)
def w137 : Sig := (605176100, 2231642145)
def w138 : Sig := (605176100, 84420673)
def w139 : Sig := (605176100, 3775858808)
def w140 : Sig := (605176100, 3842975865)
def w141 : Sig := (655520039, 4245678207)
def w142 : Sig := (739426604, 83896321)
def w143 : Sig := (873677108, 83896321)
def w144 : Sig := (605176100, 84945025)
def w145 : Sig := (605176100, 85993729)
def w146 : Sig := (1007927612, 87042433)
def w147 : Sig := (1007927612, 3846121977)
def w148 : Sig := (1679180132, 83896321)
def w149 : Sig := (2753184164, 83896321)
def w150 : Sig := (605176100, 88091137)
def w151 : Sig := (605176100, 92285953)
def w152 : Sig := (3827188196, 96480769)
def w153 : Sig := (3827188196, 3855560313)
def w154 : Sig := (4229939708, 99626881)
def w155 : Sig := (1832309613, 620832777)
def w156 : Sig := (3059443126, 1157769233)
def w157 : Sig := (4219451387, 83896321)
def w158 : Sig := (4286576639, 1694705689)
def w159 : Sig := (8390656, 0)
def w160 : Sig := (58734595, 469819399)
def w161 : Sig := (75515908, 3759079544)
def w162 : Sig := (8390656, 139477634)
def w163 : Sig := (8390656, 2287223458)
def w164 : Sig := (8390656, 2354340515)
def w165 : Sig := (8390656, 2555691686)
def w166 : Sig := (8390656, 2622808743)
def w167 : Sig := (58734595, 2622808743)
def w168 : Sig := (8390656, 2824159914)
def w169 : Sig := (8390656, 3361096370)
def w170 : Sig := (8390656, 3898032826)
def w171 : Sig := (75515908, 2287223458)
def w172 : Sig := (75515908, 2354340515)
def w173 : Sig := (75515908, 3898032826)
def w174 : Sig := (8390656, 2287747810)
def w175 : Sig := (8390656, 3898557178)
def w176 : Sig := (75515908, 3898557178)
def w177 : Sig := (75515908, 3965674235)
def w178 : Sig := (75515908, 4167025406)
def w179 : Sig := (125859847, 4234142463)
def w180 : Sig := (545392672, 2287223458)
def w181 : Sig := (612517924, 3898557178)
def w182 : Sig := (8390656, 2289320866)
def w183 : Sig := (75515908, 3900654586)
def w184 : Sig := (948144184, 2289320866)
def w185 : Sig := (1015269436, 3900654586)
def w186 : Sig := (9439488, 2287223458)
def w187 : Sig := (76564740, 3898557178)
def w188 : Sig := (546441504, 2287223458)
def w189 : Sig := (613566756, 3898557178)
def w190 : Sig := (8390656, 2295613090)
def w191 : Sig := (75515908, 3906946810)
def w192 : Sig := (3231451584, 2295613090)
def w193 : Sig := (3298576836, 3906946810)
def w194 : Sig := (4171205112, 2297710498)
def w195 : Sig := (4238330364, 3909044218)
def w196 : Sig := (1235524169, 536936456)
def w197 : Sig := (10488320, 2287223458)
def w198 : Sig := (77613572, 3898557178)
def w199 : Sig := (1235524169, 2824159914)
def w200 : Sig := (1269086795, 3159745199)
def w201 : Sig := (1302649421, 3898557178)
def w202 : Sig := (1336212047, 4234142463)
def w203 : Sig := (2462657682, 1073872912)
def w204 : Sig := (12585984, 2287223458)
def w205 : Sig := (79711236, 3898557178)
def w206 : Sig := (2462657682, 3361096370)
def w207 : Sig := (2479438995, 3696681655)
def w208 : Sig := (2529782934, 3898557178)
def w209 : Sig := (2546564247, 4234142463)
def w210 : Sig := (3689791195, 1610809368)
def w211 : Sig := (3689791195, 139477634)
def w212 : Sig := (3689791195, 3898032826)
def w213 : Sig := (3689791195, 4233618111)
def w214 : Sig := (3756916447, 3898557178)
def w215 : Sig := (8390656, 16779264)
def w216 : Sig := (613566756, 83896321)
def w217 : Sig := (8390656, 2304002722)
def w218 : Sig := (8390656, 2371119779)
def w219 : Sig := (75515908, 3915336442)
def w220 : Sig := (613566756, 2304002722)
def w221 : Sig := (613566756, 2371119779)
def w222 : Sig := (663910695, 2639588007)
def w223 : Sig := (613566756, 3915336442)
def w224 : Sig := (613566756, 3982453499)
def w225 : Sig := (1016318268, 2373217187)
def w226 : Sig := (3835578852, 2379509411)
def w227 : Sig := (4238330364, 2381606819)
def w228 : Sig := (1235524169, 553715720)
def w229 : Sig := (2462657682, 1090652176)
def w230 : Sig := (14683648, 16779264)
def w231 : Sig := (1239719497, 553715720)
def w232 : Sig := (2464755346, 1090652176)
def w233 : Sig := (3689791195, 16779264)
def w234 : Sig := (3689791195, 1627588632)
def w235 : Sig := (4177498104, 22022784)
def w236 : Sig := (4227842043, 223373955)
def w237 : Sig := (4294967295, 223373955)
def w238 : Sig := (4227842043, 2371119779)
def w239 : Sig := (4244623356, 3780577976)
def w240 : Sig := (4294967295, 3914812090)
def w241 : Sig := (4294967295, 3981929147)
def w242 : Sig := (4294967295, 3982453499)
def w243 : Sig := (0, 33558528)
def w244 : Sig := (50343939, 503377927)
def w245 : Sig := (0, 1644367896)
def w246 : Sig := (67125252, 3792638072)
def w247 : Sig := (0, 312513796)
def w248 : Sig := (0, 313038148)
def w249 : Sig := (0, 380155205)
def w250 : Sig := (0, 447272262)
def w251 : Sig := (0, 514389319)
def w252 : Sig := (50343939, 514389319)
def w253 : Sig := (0, 849974604)
def w254 : Sig := (0, 1386911060)
def w255 : Sig := (0, 1923847516)
def w256 : Sig := (67125252, 313038148)
def w257 : Sig := (67125252, 380155205)
def w258 : Sig := (67125252, 1923847516)
def w259 : Sig := (0, 2460783972)
def w260 : Sig := (0, 4071593340)
def w261 : Sig := (67125252, 4071593340)
def w262 : Sig := (67125252, 4138710397)
def w263 : Sig := (67125252, 4205827454)
def w264 : Sig := (117469191, 4272944511)
def w265 : Sig := (537002016, 313038148)
def w266 : Sig := (604127268, 4071593340)
def w267 : Sig := (0, 314086852)
def w268 : Sig := (67125252, 4072642044)
def w269 : Sig := (939753528, 314086852)
def w270 : Sig := (1006878780, 4072642044)
def w271 : Sig := (1048832, 313038148)
def w272 : Sig := (68174084, 4071593340)
def w273 : Sig := (538050848, 313038148)
def w274 : Sig := (605176100, 4071593340)
def w275 : Sig := (0, 317232964)
def w276 : Sig := (67125252, 4075788156)
def w277 : Sig := (0, 452515782)
def w278 : Sig := (0, 2600261606)
def w279 : Sig := (67125252, 4211070974)
def w280 : Sig := (605176100, 2667378663)
def w281 : Sig := (605176100, 4278188031)
def w282 : Sig := (1830211949, 3204315119)
def w283 : Sig := (3055247798, 3741251575)
def w284 : Sig := (3223060928, 317232964)
def w285 : Sig := (3290186180, 4075788156)
def w286 : Sig := (4162814456, 318281668)
def w287 : Sig := (4229939708, 4076836860)
def w288 : Sig := (4280283647, 4278188031)
def w289 : Sig := (1227133513, 849974604)
def w290 : Sig := (1260696139, 1051325775)
def w291 : Sig := (1294258765, 4071593340)
def w292 : Sig := (1327821391, 4272944511)
def w293 : Sig := (2454267026, 1386911060)
def w294 : Sig := (2471048339, 1588262231)
def w295 : Sig := (2521392278, 4071593340)
def w296 : Sig := (2538173591, 4272944511)
def w297 : Sig := (3681400539, 312513796)
def w298 : Sig := (3681400539, 1923847516)
def w299 : Sig := (3681400539, 2125198687)
def w300 : Sig := (3748525791, 4071593340)
def w301 : Sig := (605176100, 117454849)
def w302 : Sig := (605176100, 1728264217)
def w303 : Sig := (0, 329817412)
def w304 : Sig := (0, 396934469)
def w305 : Sig := (67125252, 4088372604)
def w306 : Sig := (605176100, 329817412)
def w307 : Sig := (605176100, 396934469)
def w308 : Sig := (655520039, 531168583)
def w309 : Sig := (605176100, 4088372604)
def w310 : Sig := (605176100, 4155489661)
def w311 : Sig := (1007927612, 397983173)
def w312 : Sig := (3827188196, 401129285)
def w313 : Sig := (4229939708, 402177989)
def w314 : Sig := (4169107448, 60824832)
def w315 : Sig := (4219451387, 396410117)
def w316 : Sig := (4286576639, 396410117)
def w317 : Sig := (4219451387, 396934469)
def w318 : Sig := (4236232700, 1672158552)
def w319 : Sig := (4286576639, 1940626780)
def w320 : Sig := (4286576639, 2007743837)
def w321 : Sig := (4286576639, 4155489661)
def w322 : Sig := (8390656, 2320781986)
def w323 : Sig := (75515908, 3932115706)
def w324 : Sig := (8390656, 313038148)
def w325 : Sig := (75515908, 4071593340)
def w326 : Sig := (8390656, 2600261606)
def w327 : Sig := (8390656, 2667378663)
def w328 : Sig := (58734595, 2667378663)
def w329 : Sig := (75515908, 4211070974)
def w330 : Sig := (75515908, 4278188031)
def w331 : Sig := (125859847, 4278188031)
def w332 : Sig := (65027587, 4195340414)
def w333 : Sig := (467779099, 4198486526)
def w334 : Sig := (3287039683, 4207924862)
def w335 : Sig := (3689791195, 451991430)
def w336 : Sig := (3689791195, 519108487)
def w337 : Sig := (3689791195, 4211070974)
def w338 : Sig := (3689791195, 4278188031)
def w339 : Sig := (4226793211, 4211070974)
def w340 : Sig := (3690840027, 4211070974)
def w341 : Sig := (4227842043, 4211070974)
def w342 : Sig := (8390656, 329817412)
def w343 : Sig := (613566756, 2684157927)
def w344 : Sig := (613566756, 4294967295)
def w345 : Sig := (10488320, 50337792)
def w346 : Sig := (1823918956, 2751274984)
def w347 : Sig := (1840700269, 3221094383)
def w348 : Sig := (12585984, 50337792)
def w349 : Sig := (3034271156, 3288211440)
def w350 : Sig := (3067833782, 3758030839)
def w351 : Sig := (14683648, 50337792)
def w352 : Sig := (31464961, 50337792)
def w353 : Sig := (48246274, 50337792)
def w354 : Sig := (14683648, 117454849)
def w355 : Sig := (31464961, 117454849)
def w356 : Sig := (48246274, 117454849)
def w357 : Sig := (14683648, 184571906)
def w358 : Sig := (14683648, 318806020)
def w359 : Sig := (14683648, 385923077)
def w360 : Sig := (65027587, 385923077)
def w361 : Sig := (65027587, 520157191)
def w362 : Sig := (14683648, 587274248)
def w363 : Sig := (14683648, 1124210704)
def w364 : Sig := (81808900, 50337792)
def w365 : Sig := (81808900, 117454849)
def w366 : Sig := (14683648, 2198083616)
def w367 : Sig := (14683648, 50862144)
def w368 : Sig := (81808900, 3809417336)
def w369 : Sig := (81808900, 3876534393)
def w370 : Sig := (132152839, 4279236735)
def w371 : Sig := (148934152, 50337792)
def w372 : Sig := (283184656, 50337792)
def w373 : Sig := (14683648, 52435200)
def w374 : Sig := (954437176, 53483904)
def w375 : Sig := (1071906367, 4282382847)
def w376 : Sig := (1088687680, 50337792)
def w377 : Sig := (1239719497, 587274248)
def w378 : Sig := (1239719497, 654391305)
def w379 : Sig := (1273282123, 1057093647)
def w380 : Sig := (1306844749, 3809417336)
def w381 : Sig := (2162691712, 50337792)
def w382 : Sig := (2464755346, 1124210704)
def w383 : Sig := (2464755346, 1191327761)
def w384 : Sig := (2481536659, 1594030103)
def w385 : Sig := (2531880598, 3809417336)
def w386 : Sig := (3689791195, 50337792)
def w387 : Sig := (3689791195, 1661147160)
def w388 : Sig := (3689791195, 1728264217)
def w389 : Sig := (3689791195, 2130966559)
def w390 : Sig := (3756916447, 3809417336)
def w391 : Sig := (619859748, 117454849)
def w392 : Sig := (619859748, 3876534393)
def w393 : Sig := (14683648, 2337561250)
def w394 : Sig := (14683648, 2404678307)
def w395 : Sig := (65027587, 2673146535)
def w396 : Sig := (81808900, 3948894970)
def w397 : Sig := (81808900, 4016012027)
def w398 : Sig := (132152839, 4284480255)
def w399 : Sig := (1239719497, 2874497706)
def w400 : Sig := (2464755346, 3411434162)
def w401 : Sig := (619859748, 2404678307)
def w402 : Sig := (619859748, 4016012027)
def w403 : Sig := (14683648, 58727424)
def w404 : Sig := (14683648, 329817412)
def w405 : Sig := (14683648, 396934469)
def w406 : Sig := (65027587, 531168583)
def w407 : Sig := (81808900, 4088372604)
def w408 : Sig := (81808900, 4155489661)
def w409 : Sig := (132152839, 4289723775)
def w410 : Sig := (1239719497, 866753868)
def w411 : Sig := (1306844749, 4088372604)
def w412 : Sig := (2464755346, 1403690324)
def w413 : Sig := (2531880598, 4088372604)
def w414 : Sig := (3689791195, 329293060)
def w415 : Sig := (3689791195, 1940626780)
def w416 : Sig := (3756916447, 4088372604)
def w417 : Sig := (4227842043, 396410117)
def w418 : Sig := (4294967295, 2007743837)
def w419 : Sig := (14683648, 2617040870)
def w420 : Sig := (81808900, 4227850238)
def w421 : Sig := (3237744576, 62922240)
def w422 : Sig := (3355213767, 4291821183)
def w423 : Sig := (4177498104, 66068352)
def w424 : Sig := (4227842043, 535887751)
def w425 : Sig := (4294967295, 535887751)
def w426 : Sig := (4227842043, 2683633575)
def w427 : Sig := (4227842043, 536412103)
def w428 : Sig := (4244623356, 3825147896)
def w429 : Sig := (4261404669, 3825147896)
def w430 : Sig := (4278185982, 3825147896)
def w431 : Sig := (4244623356, 3959382010)
def w432 : Sig := (4244623356, 4093616124)
def w433 : Sig := (4294967295, 4227850238)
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
def b3_8_0 : List State := [(1,[w261,w132,w388])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_8_0 : b3_8_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_9_0 : List State := [(1,[w405,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_9_0 : b3_9_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_11_0 : List State := [(1,[w361,w279,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_11_0 : b3_11_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_19_0 : List State := [(1,[w14,w132,w233])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_19_0 : b3_19_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_20_0 : List State := [(1,[w361,w329,w216])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_20_0 : b3_20_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_24_0 : List State := [(1,[w261,w387,w338])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_24_0 : b3_24_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_30_0 : List State := [(1,[w329,w216,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_30_0 : b3_30_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_36_0 : List State := [(1,[w261,w131,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_36_0 : b3_36_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_37_0 : List State := [(1,[w14,w132,w281]),(1,[w304,w176,w391])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_37_0 : b3_37_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_42_0 : List State := [(1,[w14,w302,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_42_0 : b3_42_0.all (holds 12 2 prev2) = true := by decide +kernel
def b3_54_0 : List State := [(1,[w279,w132,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_54_0 : b3_54_0.all (holds 12 2 prev2) = true := by decide +kernel
def table3 : List (List State) := [[],[],[],[],[],[],[],[],(b3_8_0),(b3_9_0),[],(b3_11_0),[],[],[],[],[],[],[],(b3_19_0),(b3_20_0),[],[],[],(b3_24_0),[],[],[],[],[],(b3_30_0),[],[],[],[],[],(b3_36_0),(b3_37_0),[],[],[],[],(b3_42_0),[],[],[],[],[],[],[],[],[],[],[],(b3_54_0),[],[],[],[]]
def prev3 := atBucket table3
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid3 : table3.all (fun b => b.all (holds 12 2 prev2)) = true := by
  exact (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb3_8_0 (consOK cb3_9_0 (consOK rfl (consOK cb3_11_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb3_19_0 (consOK cb3_20_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb3_24_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb3_30_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb3_36_0 (consOK cb3_37_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb3_42_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb3_54_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done3 : ∀ t w, (t,w) ∈ prev3 (slot t w) → w.Nodup → refused 3 t w :=
  fun t w => certify (by decide) done2 (eachBucket _ _ valid3 (slot t w)) t w
def b4_0_0 : List State := [(1,[w14,w176,w307,w71]),(1,[w65,w261,w132,w86]),(1,[w163,w261,w365,w132]),(1,[w163,w261,w408,w132]),(1,[w218,w351,w261,w132]),(1,[w248,w354,w176,w307]),(1,[w255,w351,w167,w117]),(1,[w326,w361,w36,w307]),(1,[w342,w167,w30,w221]),(1,[w351,w167,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_0_0 : b4_0_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_0_1 : List State := [(1,[w351,w328,w264,w117]),(1,[w404,w167,w368,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_0_1 : b4_0_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_1_0 : List State := [(1,[w14,w329,w132,w288]),(1,[w163,w264,w132,w70]),(1,[w163,w407,w132,w235]),(1,[w164,w404,w261,w132]),(1,[w167,w261,w221,w91]),(1,[w215,w167,w261,w221]),(1,[w248,w14,w132,w78]),(1,[w351,w14,w329,w216]),(1,[w404,w14,w396,w307]),(1,[w404,w328,w30,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_1_0 : b4_1_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_2_0 : List State := [(1,[w163,w360,w261,w132]),(1,[w164,w354,w261,w132]),(1,[w167,w261,w221,w382]),(1,[w215,w14,w132,w344]),(1,[w252,w361,w176,w307]),(1,[w261,w132,w387,w428]),(1,[w351,w176,w307,w338]),(1,[w351,w329,w132,w294]),(1,[w354,w176,w132,w241]),(1,[w404,w252,w132,w224])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_2_0 : b4_2_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_2_1 : List State := [(1,[w404,w361,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_2_1 : b4_2_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_3_0 : List State := [(1,[w163,w262,w407,w132]),(1,[w170,w351,w252,w117]),(1,[w248,w354,w132,w315]),(1,[w326,w361,w264,w132]),(1,[w359,w176,w132,w307]),(1,[w404,w176,w307,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_3_0 : b4_3_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_4_0 : List State := [(1,[w163,w127,w261,w368]),(1,[w167,w261,w368,w221]),(1,[w248,w354,w396,w132]),(1,[w252,w261,w132,w387]),(1,[w326,w361,w36,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_4_0 : b4_4_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_5_0 : List State := [(1,[w125,w248,w176,w391]),(1,[w245,w14,w132,w387]),(1,[w326,w361,w368,w307]),(1,[w329,w264,w132,w86]),(1,[w351,w176,w273,w132]),(1,[w351,w329,w132,w318]),(1,[w361,w261,w135,w117]),(1,[w404,w14,w176,w212])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_5_0 : b4_5_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_6_0 : List State := [(1,[w163,w351,w310,w338]),(1,[w261,w132,w109,w387]),(1,[w351,w167,w221,w236]),(1,[w351,w179,w132,w157]),(1,[w351,w261,w221,w200]),(1,[w351,w328,w176,w307]),(1,[w351,w328,w179,w117]),(1,[w351,w328,w329,w307]),(1,[w354,w394,w261,w132]),(1,[w404,w167,w261,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_6_0 : b4_6_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_6_1 : List State := [(1,[w404,w167,w261,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_6_1 : b4_6_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_7_0 : List State := [(1,[w163,w354,w262,w132]),(1,[w163,w407,w264,w337]),(1,[w170,w404,w14,w117]),(1,[w176,w407,w264,w132]),(1,[w249,w351,w177,w132]),(1,[w249,w351,w330,w132]),(1,[w261,w132,w95,w383]),(1,[w329,w407,w264,w132]),(1,[w351,w252,w329,w337]),(1,[w354,w30,w307,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_7_0 : b4_7_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_7_1 : List State := [(1,[w361,w261,w132,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_7_1 : b4_7_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_8_0 : List State := [(1,[w14,w279,w132,w91]),(1,[w163,w127,w261,w407]),(1,[w261,w132,w86,w418]),(1,[w304,w351,w176,w132]),(1,[w326,w351,w14,w227]),(1,[w351,w252,w307,w224]),(1,[w351,w252,w307,w344]),(1,[w351,w328,w261,w343]),(1,[w406,w30,w308,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_8_0 : b4_8_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_9_0 : List State := [(1,[w163,w405,w261,w132]),(1,[w249,w404,w176,w132]),(1,[w252,w30,w387,w212]),(1,[w255,w14,w132,w387]),(1,[w326,w30,w216,w86]),(1,[w326,w351,w252,w154]),(1,[w326,w361,w368,w221]),(1,[w351,w261,w131,w117]),(1,[w351,w261,w131,w221]),(1,[w351,w329,w132,w287])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_9_0 : b4_9_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_9_1 : List State := [(1,[w361,w368,w307,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_9_1 : b4_9_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_10_0 : List State := [(1,[w163,w261,w216,w86]),(1,[w248,w360,w176,w132]),(1,[w249,w354,w176,w132]),(1,[w329,w264,w409,w132]),(1,[w351,w167,w310,w221]),(1,[w351,w328,w176,w117]),(1,[w351,w328,w329,w221]),(1,[w404,w14,w420,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_10_0 : b4_10_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_11_0 : List State := [(1,[w163,w351,w127,w261]),(1,[w163,w361,w261,w133]),(1,[w166,w351,w132,w310]),(1,[w248,w14,w136,w387]),(1,[w326,w351,w167,w154]),(1,[w327,w351,w177,w132]),(1,[w351,w176,w117,w338]),(1,[w351,w176,w132,w306]),(1,[w404,w252,w176,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_11_0 : b4_11_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_12_0 : List State := [(1,[w163,w261,w132,w90]),(1,[w164,w351,w330,w132]),(1,[w164,w404,w30,w307]),(1,[w261,w132,w387,w389]),(1,[w326,w351,w14,w313]),(1,[w351,w176,w307,w294]),(1,[w351,w329,w132,w194]),(1,[w351,w329,w132,w202]),(1,[w404,w176,w179,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_12_0 : b4_12_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_13_0 : List State := [(1,[w30,w391,w117,w194]),(1,[w167,w261,w407,w221]),(1,[w249,w351,w132,w224]),(1,[w351,w167,w261,w298]),(1,[w354,w261,w132,w320]),(1,[w361,w30,w132,w210]),(1,[w406,w264,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_13_0 : b4_13_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_14_0 : List State := [(1,[w163,w261,w132,w378]),(1,[w164,w351,w261,w337]),(1,[w248,w67,w132,w86]),(1,[w248,w351,w224,w338]),(1,[w252,w30,w307,w387]),(1,[w351,w167,w132,w157]),(1,[w351,w257,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_14_0 : b4_14_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_15_0 : List State := [(1,[w14,w132,w310,w387]),(1,[w248,w354,w177,w132]),(1,[w351,w167,w329,w221]),(1,[w404,w167,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_15_0 : b4_15_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_16_0 : List State := [(1,[w163,w356,w261,w132]),(1,[w164,w404,w30,w117]),(1,[w351,w329,w132,w207]),(1,[w351,w329,w132,w209]),(1,[w351,w329,w132,w286]),(1,[w360,w261,w132,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_16_0 : b4_16_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_17_0 : List State := [(1,[w248,w405,w176,w132]),(1,[w261,w221,w135,w86]),(1,[w324,w361,w176,w132]),(1,[w351,w167,w132,w116]),(1,[w351,w329,w132,w290]),(1,[w404,w14,w307,w224]),(1,[w404,w14,w307,w344])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_17_0 : b4_17_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_18_0 : List State := [(1,[w159,w361,w329,w132]),(1,[w167,w329,w132,w377]),(1,[w249,w176,w132,w91]),(1,[w261,w36,w132,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_18_0 : b4_18_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_19_0 : List State := [(1,[w163,w351,w132,w309]),(1,[w248,w361,w176,w133]),(1,[w261,w132,w377,w108]),(1,[w351,w30,w306,w221]),(1,[w351,w252,w136,w117]),(1,[w351,w329,w132,w239]),(1,[w404,w167,w176,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_19_0 : b4_19_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_20_0 : List State := [(1,[w159,w329,w132,w86]),(1,[w163,w405,w30,w307]),(1,[w261,w264,w132,w387]),(1,[w404,w176,w132,w286])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_20_0 : b4_20_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_21_0 : List State := [(1,[w3,w404,w176,w307]),(1,[w14,w30,w301,w387]),(1,[w163,w351,w132,w274]),(1,[w248,w354,w132,w224]),(1,[w252,w406,w329,w132]),(1,[w351,w328,w176,w343])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_21_0 : b4_21_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_22_0 : List State := [(1,[w14,w264,w132,w387]),(1,[w163,w354,w261,w337]),(1,[w249,w351,w176,w337]),(1,[w278,w30,w132,w86]),(1,[w351,w264,w132,w157]),(1,[w354,w176,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_22_0 : b4_22_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_23_0 : List State := [(1,[w66,w261,w132,w86]),(1,[w163,w261,w132,w383]),(1,[w251,w351,w176,w132]),(1,[w252,w176,w132,w71]),(1,[w361,w261,w221,w135]),(1,[w404,w176,w132,w239])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_23_0 : b4_23_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_24_0 : List State := [(1,[w30,w132,w210,w86]),(1,[w163,w261,w133,w86]),(1,[w163,w405,w30,w117]),(1,[w248,w126,w176,w391]),(1,[w248,w356,w176,w132]),(1,[w248,w360,w132,w315]),(1,[w326,w407,w264,w132]),(1,[w404,w176,w307,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_24_0 : b4_24_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_25_0 : List State := [(1,[w163,w407,w264,w132]),(1,[w248,w351,w127,w396]),(1,[w248,w351,w131,w224]),(1,[w261,w132,w97,w387]),(1,[w261,w377,w107,w338]),(1,[w351,w176,w132,w118]),(1,[w351,w252,w329,w132]),(1,[w404,w176,w307,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_25_0 : b4_25_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_26_0 : List State := [(1,[w167,w329,w132,w91]),(1,[w252,w30,w135,w387]),(1,[w304,w163,w30,w391]),(1,[w351,w14,w329,w301]),(1,[w351,w261,w117,w338]),(1,[w351,w261,w221,w338]),(1,[w351,w329,w132,w235])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_26_0 : b4_26_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_27_0 : List State := [(1,[w167,w329,w132,w382]),(1,[w176,w132,w119,w387]),(1,[w248,w30,w132,w388]),(1,[w351,w160,w329,w132]),(1,[w351,w176,w307,w290]),(1,[w351,w176,w330,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_27_0 : b4_27_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_28_0 : List State := [(1,[w163,w355,w261,w132]),(1,[w163,w361,w310,w391]),(1,[w176,w307,w391,w86]),(1,[w261,w132,w96,w382]),(1,[w351,w406,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_28_0 : b4_28_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_29_0 : List State := [(1,[w215,w14,w329,w132]),(1,[w351,w176,w307,w239]),(1,[w351,w261,w188,w132]),(1,[w351,w329,w132,w292]),(1,[w361,w261,w132,w418]),(1,[w404,w252,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_29_0 : b4_29_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_30_0 : List State := [(1,[w14,w261,w132,w387]),(1,[w163,w263,w132,w86]),(1,[w164,w261,w132,w377]),(1,[w176,w391,w117,w86]),(1,[w248,w351,w167,w227]),(1,[w248,w354,w176,w337]),(1,[w248,w354,w397,w132]),(1,[w248,w361,w67,w132]),(1,[w326,w361,w30,w216]),(1,[w351,w177,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_30_0 : b4_30_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_30_1 : List State := [(1,[w351,w261,w132,w220])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_30_1 : b4_30_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_31_0 : List State := [(1,[w163,w361,w261,w216]),(1,[w163,w406,w36,w307]),(1,[w327,w351,w261,w132]),(1,[w329,w368,w264,w132]),(1,[w351,w329,w132,w200])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_31_0 : b4_31_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_32_0 : List State := [(1,[w14,w261,w132,w390]),(1,[w164,w351,w132,w236]),(1,[w164,w351,w261,w132]),(1,[w252,w406,w176,w307]),(1,[w261,w131,w95,w382]),(1,[w351,w167,w132,w344]),(1,[w351,w329,w264,w337]),(1,[w359,w30,w307,w221]),(1,[w368,w264,w132,w117]),(1,[w404,w406,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_32_0 : b4_32_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_33_0 : List State := [(1,[w326,w406,w264,w132]),(1,[w351,w329,w132,w195]),(1,[w351,w329,w132,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_33_0 : b4_33_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_34_0 : List State := [(1,[w14,w30,w132,w234]),(1,[w248,w14,w132,w386]),(1,[w329,w179,w132,w91]),(1,[w361,w264,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_34_0 : b4_34_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_35_0 : List State := [(1,[w163,w405,w262,w132]),(1,[w163,w406,w36,w117]),(1,[w230,w14,w329,w132]),(1,[w351,w176,w132,w240])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_35_0 : b4_35_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_36_0 : List State := [(1,[w14,w261,w132,w416]),(1,[w163,w406,w368,w307]),(1,[w248,w355,w176,w132]),(1,[w351,w252,w329,w307]),(1,[w354,w393,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_36_0 : b4_36_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_37_0 : List State := [(0,[w14,w30,w391,w117,w194]),(1,[w14,w261,w132,w68]),(1,[w163,w351,w252,w313]),(1,[w166,w404,w30,w307]),(1,[w354,w176,w132,w307]),(1,[w354,w261,w176,w132]),(1,[w354,w261,w329,w132]),(1,[w407,w264,w132,w117]),(1,[w407,w264,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_37_0 : b4_37_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_38_0 : List State := [(1,[w163,w359,w261,w132]),(1,[w163,w404,w252,w154]),(1,[w164,w261,w132,w91]),(1,[w248,w14,w132,w414]),(1,[w248,w351,w127,w176]),(1,[w249,w405,w176,w132]),(1,[w252,w329,w132,w91]),(1,[w326,w361,w161,w132]),(1,[w351,w329,w179,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_38_0 : b4_38_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_39_0 : List State := [(1,[w14,w329,w132,w287]),(1,[w163,w361,w325,w132]),(1,[w164,w261,w132,w382]),(1,[w248,w176,w365,w132]),(1,[w248,w361,w176,w216]),(1,[w261,w132,w379,w387]),(1,[w303,w14,w176,w391]),(1,[w326,w354,w261,w132]),(1,[w351,w252,w132,w157]),(1,[w351,w261,w221,w318])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_39_0 : b4_39_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_39_1 : List State := [(1,[w361,w161,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_39_1 : b4_39_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_40_0 : List State := [(1,[w163,w354,w132,w236]),(1,[w163,w354,w261,w132]),(1,[w163,w406,w368,w117]),(1,[w163,w407,w264,w221]),(1,[w248,w132,w86,w417]),(1,[w249,w351,w176,w132]),(1,[w249,w351,w329,w132]),(1,[w261,w132,w378,w107]),(1,[w261,w132,w384,w387]),(1,[w261,w132,w387,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_40_0 : b4_40_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_40_1 : List State := [(1,[w351,w30,w307,w220]),(1,[w351,w261,w132,w118]),(1,[w368,w36,w307,w221]),(1,[w393,w14,w310,w391]),(1,[w404,w176,w307,w97]),(1,[w404,w252,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_40_1 : b4_40_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_41_0 : List State := [(1,[w14,w132,w387,w236]),(1,[w163,w261,w132,w87]),(1,[w163,w404,w14,w313]),(1,[w351,w167,w329,w337]),(1,[w354,w176,w132,w117]),(1,[w361,w176,w307,w391])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_41_0 : b4_41_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_42_0 : List State := [(1,[w327,w351,w30,w307]),(1,[w329,w264,w132,w377]),(1,[w351,w252,w132,w116]),(1,[w351,w261,w177,w132]),(1,[w351,w261,w330,w132]),(1,[w361,w36,w307,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_42_0 : b4_42_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_43_0 : List State := [(1,[w163,w264,w132,w287]),(1,[w163,w407,w132,w287]),(1,[w248,w30,w387,w338]),(1,[w249,w30,w132,w387]),(1,[w351,w329,w132,w314]),(1,[w404,w252,w132,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_43_0 : b4_43_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_44_0 : List State := [(0,[w163,w351,w135,w120,w86]),(1,[w3,w261,w132,w387]),(1,[w261,w131,w377,w107]),(1,[w327,w351,w176,w132]),(1,[w351,w394,w261,w132]),(1,[w404,w252,w396,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_44_0 : b4_44_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_45_0 : List State := [(1,[w14,w261,w132,w415]),(1,[w163,w361,w310,w135]),(1,[w163,w406,w264,w307]),(1,[w163,w406,w407,w307]),(1,[w164,w261,w368,w132]),(1,[w164,w351,w132,w310]),(1,[w164,w351,w329,w132]),(1,[w326,w368,w36,w307]),(1,[w351,w262,w176,w132]),(1,[w351,w262,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_45_0 : b4_45_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_45_1 : List State := [(1,[w351,w420,w264,w132]),(1,[w404,w14,w329,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_45_1 : b4_45_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_46_0 : List State := [(1,[w10,w404,w176,w307]),(1,[w14,w261,w387,w337]),(1,[w163,w351,w261,w341]),(1,[w248,w351,w132,w223]),(1,[w248,w359,w176,w132]),(1,[w261,w132,w119,w387]),(1,[w327,w351,w30,w221]),(1,[w351,w261,w132,w319])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_46_0 : b4_46_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_47_0 : List State := [(1,[w14,w30,w307,w68]),(1,[w164,w351,w261,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_47_0 : b4_47_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_48_0 : List State := [(1,[w14,w30,w132,w280]),(1,[w248,w351,w132,w189]),(1,[w248,w354,w176,w132]),(1,[w248,w354,w329,w132]),(1,[w252,w176,w307,w91]),(1,[w279,w132,w49,w81]),(1,[w326,w359,w30,w307]),(1,[w326,w368,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_48_0 : b4_48_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_49_0 : List State := [(1,[w163,w406,w264,w117]),(1,[w163,w406,w407,w117]),(1,[w248,w176,w216,w86]),(1,[w326,w368,w36,w221]),(1,[w351,w176,w131,w307]),(1,[w351,w252,w307,w315]),(1,[w351,w252,w420,w132]),(1,[w361,w176,w135,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_49_0 : b4_49_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_50_0 : List State := [(1,[w163,w261,w369,w132]),(1,[w252,w361,w329,w132]),(1,[w326,w354,w30,w307]),(1,[w329,w264,w132,w91]),(1,[w351,w261,w221,w207]),(1,[w351,w329,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_50_0 : b4_50_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_51_0 : List State := [(1,[w163,w359,w132,w310]),(1,[w167,w261,w132,w387]),(1,[w248,w176,w132,w90]),(1,[w249,w351,w176,w307]),(1,[w250,w361,w176,w132]),(1,[w278,w361,w30,w132]),(1,[w329,w264,w132,w382]),(1,[w351,w14,w279,w132]),(1,[w351,w167,w221,w344]),(1,[w351,w252,w396,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_51_0 : b4_51_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_51_1 : List State := [(1,[w404,w176,w36,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_51_1 : b4_51_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_52_0 : List State := [(1,[w14,w261,w132,w77]),(1,[w14,w261,w135,w387]),(1,[w30,w132,w387,w213]),(1,[w66,w361,w261,w132]),(1,[w167,w261,w221,w377]),(1,[w248,w30,w387,w213]),(1,[w326,w354,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_52_0 : b4_52_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_53_0 : List State := [(1,[w163,w262,w368,w132]),(1,[w163,w354,w132,w310]),(1,[w163,w354,w329,w132]),(1,[w163,w361,w263,w132]),(1,[w248,w361,w132,w417]),(1,[w248,w361,w224,w135]),(1,[w252,w36,w132,w387]),(1,[w329,w216,w49,w81]),(1,[w351,w167,w136,w117]),(1,[w351,w176,w131,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_53_0 : b4_53_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_53_1 : List State := [(1,[w393,w407,w264,w132]),(1,[w404,w252,w420,w132]),(1,[w407,w264,w132,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_53_1 : b4_53_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_54_0 : List State := [(0,[w14,w176,w391,w117,w86]),(1,[w14,w30,w415,w212]),(1,[w14,w246,w132,w387]),(1,[w164,w261,w407,w132]),(1,[w248,w351,w176,w341]),(1,[w249,w351,w132,w315]),(1,[w326,w354,w30,w221]),(1,[w351,w244,w329,w132]),(1,[w404,w167,w36,w117]),(1,[w404,w176,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_54_0 : b4_54_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_54_1 : List State := [(1,[w404,w329,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_54_1 : b4_54_1.all (holds 12 3 prev3) = true := by decide +kernel
def b4_55_0 : List State := [(1,[w14,w30,w307,w415]),(1,[w163,w354,w261,w221]),(1,[w248,w30,w131,w387]),(1,[w249,w351,w396,w132]),(1,[w251,w351,w132,w224]),(1,[w351,w252,w176,w212]),(1,[w361,w176,w391,w117]),(1,[w407,w420,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_55_0 : b4_55_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_56_0 : List State := [(1,[w248,w14,w132,w69]),(1,[w248,w167,w140,w387]),(1,[w351,w328,w261,w117]),(1,[w351,w328,w261,w221]),(1,[w351,w329,w179,w132]),(1,[w354,w261,w132,w117]),(1,[w354,w261,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_56_0 : b4_56_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_57_0 : List State := [(1,[w163,w351,w131,w310]),(1,[w166,w351,w261,w132]),(1,[w248,w359,w176,w307]),(1,[w261,w95,w382,w338]),(1,[w327,w351,w262,w132]),(1,[w351,w252,w132,w344]),(1,[w351,w261,w172,w132]),(1,[w361,w329,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_57_0 : b4_57_0.all (holds 12 3 prev3) = true := by decide +kernel
def b4_58_0 : List State := [(0,[w163,w14,w391,w120,w86]),(1,[w14,w406,w176,w307]),(1,[w164,w351,w262,w132]),(1,[w277,w30,w132,w86]),(1,[w361,w176,w307,w135]),(1,[w404,w14,w307,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_58_0 : b4_58_0.all (holds 12 3 prev3) = true := by decide +kernel
def table4 : List (List State) := [(b4_0_0 ++ b4_0_1),(b4_1_0),(b4_2_0 ++ b4_2_1),(b4_3_0),(b4_4_0),(b4_5_0),(b4_6_0 ++ b4_6_1),(b4_7_0 ++ b4_7_1),(b4_8_0),(b4_9_0 ++ b4_9_1),(b4_10_0),(b4_11_0),(b4_12_0),(b4_13_0),(b4_14_0),(b4_15_0),(b4_16_0),(b4_17_0),(b4_18_0),(b4_19_0),(b4_20_0),(b4_21_0),(b4_22_0),(b4_23_0),(b4_24_0),(b4_25_0),(b4_26_0),(b4_27_0),(b4_28_0),(b4_29_0),(b4_30_0 ++ b4_30_1),(b4_31_0),(b4_32_0),(b4_33_0),(b4_34_0),(b4_35_0),(b4_36_0),(b4_37_0),(b4_38_0),(b4_39_0 ++ b4_39_1),(b4_40_0 ++ b4_40_1),(b4_41_0),(b4_42_0),(b4_43_0),(b4_44_0),(b4_45_0 ++ b4_45_1),(b4_46_0),(b4_47_0),(b4_48_0),(b4_49_0),(b4_50_0),(b4_51_0 ++ b4_51_1),(b4_52_0),(b4_53_0 ++ b4_53_1),(b4_54_0 ++ b4_54_1),(b4_55_0),(b4_56_0),(b4_57_0),(b4_58_0)]
def prev4 := atBucket table4
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid4 : table4.all (fun b => b.all (holds 12 3 prev3)) = true := by
  exact (consOK (joinOK cb4_0_0 cb4_0_1) (consOK cb4_1_0 (consOK (joinOK cb4_2_0 cb4_2_1) (consOK cb4_3_0 (consOK cb4_4_0 (consOK cb4_5_0 (consOK (joinOK cb4_6_0 cb4_6_1) (consOK (joinOK cb4_7_0 cb4_7_1) (consOK cb4_8_0 (consOK (joinOK cb4_9_0 cb4_9_1) (consOK cb4_10_0 (consOK cb4_11_0 (consOK cb4_12_0 (consOK cb4_13_0 (consOK cb4_14_0 (consOK cb4_15_0 (consOK cb4_16_0 (consOK cb4_17_0 (consOK cb4_18_0 (consOK cb4_19_0 (consOK cb4_20_0 (consOK cb4_21_0 (consOK cb4_22_0 (consOK cb4_23_0 (consOK cb4_24_0 (consOK cb4_25_0 (consOK cb4_26_0 (consOK cb4_27_0 (consOK cb4_28_0 (consOK cb4_29_0 (consOK (joinOK cb4_30_0 cb4_30_1) (consOK cb4_31_0 (consOK cb4_32_0 (consOK cb4_33_0 (consOK cb4_34_0 (consOK cb4_35_0 (consOK cb4_36_0 (consOK cb4_37_0 (consOK cb4_38_0 (consOK (joinOK cb4_39_0 cb4_39_1) (consOK (joinOK cb4_40_0 cb4_40_1) (consOK cb4_41_0 (consOK cb4_42_0 (consOK cb4_43_0 (consOK cb4_44_0 (consOK (joinOK cb4_45_0 cb4_45_1) (consOK cb4_46_0 (consOK cb4_47_0 (consOK cb4_48_0 (consOK cb4_49_0 (consOK cb4_50_0 (consOK (joinOK cb4_51_0 cb4_51_1) (consOK cb4_52_0 (consOK (joinOK cb4_53_0 cb4_53_1) (consOK (joinOK cb4_54_0 cb4_54_1) (consOK cb4_55_0 (consOK cb4_56_0 (consOK cb4_57_0 (consOK cb4_58_0 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done4 : ∀ t w, (t,w) ∈ prev4 (slot t w) → w.Nodup → refused 4 t w :=
  fun t w => certify (by decide) done3 (eachBucket _ _ valid4 (slot t w)) t w
def b5_0_0 : List State := [(1,[w3,w163,w351,w132,w236]),(1,[w3,w163,w351,w261,w132]),(1,[w14,w30,w132,w117,w286]),(1,[w14,w261,w132,w49,w387]),(1,[w163,w14,w30,w117,w415]),(1,[w163,w14,w132,w310,w91]),(1,[w163,w14,w261,w132,w71]),(1,[w163,w14,w329,w132,w91]),(1,[w163,w252,w30,w307,w382]),(1,[w163,w261,w132,w374,w51])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_0 : b5_0_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_0_1 : List State := [(1,[w163,w261,w132,w382,w86]),(1,[w163,w351,w30,w131,w307]),(1,[w163,w351,w261,w97,w337]),(1,[w163,w351,w261,w132,w61]),(1,[w163,w351,w261,w132,w99]),(1,[w163,w361,w30,w135,w117]),(1,[w163,w361,w261,w132,w51]),(1,[w163,w404,w252,w36,w132]),(1,[w163,w407,w264,w132,w81]),(1,[w164,w351,w261,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_1 : b5_0_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_0_2 : List State := [(1,[w248,w14,w361,w132,w315]),(1,[w248,w163,w361,w30,w216]),(1,[w248,w163,w361,w36,w337]),(1,[w248,w163,w368,w36,w146]),(1,[w248,w164,w351,w30,w152]),(1,[w248,w327,w351,w30,w132]),(1,[w248,w351,w11,w176,w132]),(1,[w248,w351,w167,w30,w226]),(1,[w248,w351,w176,w132,w200]),(1,[w248,w351,w176,w152,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_2 : b5_0_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_0_3 : List State := [(1,[w248,w351,w396,w398,w132]),(1,[w248,w361,w176,w132,w391]),(1,[w252,w361,w30,w132,w117]),(1,[w326,w14,w30,w307,w377]),(1,[w326,w230,w14,w30,w132]),(1,[w326,w351,w14,w221,w224]),(1,[w326,w351,w14,w368,w307]),(1,[w351,w14,w261,w117,w337]),(1,[w351,w14,w261,w221,w337]),(1,[w351,w167,w30,w117,w158])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_3 : b5_0_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_0_4 : List State := [(1,[w351,w167,w329,w132]),(1,[w351,w252,w329,w132,w81]),(1,[w404,w14,w30,w199,w206])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_4 : b5_0_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_1_0 : List State := [(1,[w6,w248,w361,w176,w132]),(1,[w30,w132,w377,w200,w107]),(1,[w159,w329,w132,w49,w81]),(1,[w163,w14,w132,w310,w382]),(1,[w163,w14,w132,w382,w236]),(1,[w163,w14,w329,w132,w382]),(1,[w163,w30,w135,w117,w86]),(1,[w163,w261,w132,w51,w86]),(1,[w163,w351,w14,w337,w236]),(1,[w163,w351,w261,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_0 : b5_1_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_1_1 : List State := [(1,[w163,w351,w395,w261,w132]),(1,[w163,w404,w167,w30,w117]),(1,[w164,w351,w30,w261,w132]),(1,[w164,w351,w261,w132,w81]),(1,[w169,w351,w14,w261,w132]),(1,[w248,w14,w30,w132,w390]),(1,[w248,w14,w361,w396,w132]),(1,[w248,w30,w131,w95,w382]),(1,[w248,w30,w377,w200,w107]),(1,[w248,w163,w14,w140,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_1 : b5_1_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_1_2 : List State := [(1,[w248,w164,w351,w30,w132]),(1,[w248,w164,w351,w132,w424]),(1,[w248,w164,w351,w261,w132]),(1,[w248,w351,w8,w176,w132]),(1,[w248,w351,w167,w132,w224]),(1,[w248,w351,w176,w36,w146]),(1,[w248,w361,w36,w132,w117]),(1,[w248,w361,w36,w132,w221]),(1,[w326,w351,w14,w184,w152]),(1,[w326,w351,w30,w221,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_2 : b5_1_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_1_3 : List State := [(1,[w326,w351,w252,w30,w307]),(1,[w351,w14,w176,w132,w120]),(1,[w351,w14,w261,w132,w418]),(1,[w351,w167,w176,w329,w132]),(1,[w351,w167,w329,w132,w49]),(1,[w351,w261,w132,w117,w119]),(1,[w351,w361,w30,w307,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_3 : b5_1_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_2_0 : List State := [(1,[w163,w261,w132,w86,w423]),(1,[w163,w261,w132,w377,w97]),(1,[w163,w261,w132,w421,w83]),(1,[w163,w351,w14,w272,w132]),(1,[w163,w351,w14,w310,w337]),(1,[w163,w351,w261,w36,w221]),(1,[w163,w351,w261,w132,w54]),(1,[w163,w351,w261,w132,w96]),(1,[w163,w351,w261,w132,w338]),(1,[w163,w404,w30,w36,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_0 : b5_2_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_2_1 : List State := [(1,[w163,w404,w252,w146,w81]),(1,[w248,w163,w361,w132,w392]),(1,[w248,w163,w361,w146,w83]),(1,[w248,w351,w14,w337,w315]),(1,[w248,w351,w63,w176,w132]),(1,[w248,w351,w176,w132,w195]),(1,[w248,w361,w176,w132,w97]),(1,[w248,w361,w176,w132,w377]),(1,[w249,w351,w14,w176,w132]),(1,[w351,w14,w261,w221,w206])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_1 : b5_2_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_2_2 : List State := [(1,[w351,w167,w261,w221]),(1,[w351,w261,w36,w132,w117]),(1,[w351,w261,w36,w132,w221]),(1,[w351,w261,w180,w132,w81]),(2,[w163,w407,w264,w132]),(2,[w351,w252,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_2 : b5_2_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_3_0 : List State := [(1,[w3,w261,w132,w377,w107]),(1,[w14,w30,w307,w221,w377]),(1,[w14,w261,w132,w377,w382]),(1,[w14,w261,w368,w396,w132]),(1,[w163,w14,w261,w132,w413]),(1,[w163,w252,w261,w132,w86]),(1,[w163,w252,w406,w261,w132]),(1,[w163,w261,w36,w132,w91]),(1,[w163,w351,w21,w261,w132]),(1,[w163,w351,w252,w261,w146])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_0 : b5_3_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_3_1 : List State := [(1,[w163,w351,w261,w132,w85]),(1,[w163,w351,w261,w132,w89]),(1,[w163,w351,w328,w30,w343]),(1,[w163,w362,w14,w261,w132]),(1,[w163,w404,w261,w132,w86]),(1,[w163,w404,w406,w261,w132]),(1,[w182,w351,w14,w261,w132]),(1,[w248,w163,w354,w368,w132]),(1,[w248,w163,w368,w36,w152]),(1,[w248,w163,w406,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_1 : b5_3_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_3_2 : List State := [(1,[w248,w163,w406,w407,w132]),(1,[w248,w176,w179,w132,w91]),(1,[w248,w326,w368,w36,w132]),(1,[w248,w351,w395,w396,w132]),(1,[w248,w404,w14,w329,w132]),(1,[w249,w327,w351,w30,w132]),(1,[w252,w30,w132,w117,w86]),(1,[w326,w351,w252,w132,w140]),(1,[w326,w351,w252,w176,w132]),(1,[w326,w351,w252,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_2 : b5_3_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_3_3 : List State := [(1,[w326,w351,w261,w132,w428]),(1,[w351,w14,w261,w132,w401]),(1,[w351,w176,w36,w132,w241]),(1,[w351,w176,w132,w307,w97]),(1,[w351,w252,w30,w155,w117]),(1,[w351,w261,w176,w132,w97]),(1,[w351,w261,w329,w132,w97]),(1,[w351,w328,w264,w95,w107]),(1,[w351,w393,w14,w261,w337]),(1,[w393,w14,w361,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_3 : b5_3_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_3_4 : List State := [(1,[w404,w167,w368,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_4 : b5_3_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_4_0 : List State := [(1,[w3,w351,w393,w261,w132]),(1,[w14,w176,w132,w382,w117]),(1,[w14,w261,w132,w95,w412]),(1,[w14,w261,w132,w377,w320]),(1,[w14,w261,w176,w132,w86]),(1,[w14,w261,w329,w132,w86]),(1,[w30,w391,w49,w192,w117]),(1,[w159,w326,w361,w30,w132]),(1,[w163,w14,w261,w86,w154]),(1,[w163,w14,w261,w337,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_0 : b5_4_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_4_1 : List State := [(1,[w163,w14,w261,w368,w337]),(1,[w163,w261,w36,w132,w382]),(1,[w163,w261,w132,w50,w81]),(1,[w163,w351,w18,w261,w132]),(1,[w163,w351,w30,w131,w117]),(1,[w163,w351,w261,w132,w111]),(1,[w163,w351,w261,w409,w132]),(1,[w167,w261,w132,w377,w107]),(1,[w248,w14,w30,w387,w212]),(1,[w248,w176,w132,w391,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_1 : b5_4_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_4_2 : List State := [(1,[w248,w230,w14,w176,w132]),(1,[w248,w351,w30,w117,w213]),(1,[w248,w351,w167,w30,w225]),(1,[w248,w351,w176,w36,w152]),(1,[w248,w353,w14,w176,w132]),(1,[w249,w164,w351,w30,w132]),(1,[w251,w163,w351,w30,w221]),(1,[w326,w351,w14,w176,w146]),(1,[w326,w351,w14,w179,w132]),(1,[w326,w351,w14,w368,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_2 : b5_4_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_4_3 : List State := [(1,[w326,w351,w176,w132,w97]),(1,[w326,w351,w261,w132,w109]),(1,[w351,w14,w176,w132,w158]),(1,[w351,w14,w252,w329,w132]),(1,[w351,w30,w264,w132,w117]),(1,[w351,w167,w30,w391,w117]),(1,[w351,w252,w132,w98,w110]),(1,[w351,w252,w261,w132,w320]),(1,[w351,w252,w368,w132,w117]),(1,[w351,w261,w264,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_3 : b5_4_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_4_4 : List State := [(1,[w351,w261,w264,w132,w221]),(1,[w351,w329,w132,w184,w81]),(1,[w404,w14,w176,w132,w307]),(1,[w404,w14,w261,w176,w132]),(1,[w404,w14,w261,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_4 : b5_4_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_5_0 : List State := [(1,[w3,w351,w176,w132,w307]),(1,[w3,w351,w261,w176,w132]),(1,[w3,w351,w261,w329,w132]),(1,[w14,w30,w307,w377,w293]),(1,[w14,w261,w95,w155,w382]),(1,[w159,w163,w361,w261,w132]),(1,[w163,w252,w30,w407,w132]),(1,[w163,w252,w261,w407,w132]),(1,[w163,w261,w132,w109,w86]),(1,[w163,w261,w264,w132,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_0 : b5_5_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_5_1 : List State := [(1,[w163,w261,w368,w132,w428]),(1,[w163,w351,w14,w263,w132]),(1,[w163,w351,w27,w261,w132]),(1,[w163,w351,w132,w310,w428]),(1,[w163,w351,w261,w59,w132]),(1,[w163,w351,w329,w132,w428]),(1,[w163,w354,w261,w132,w107]),(1,[w163,w404,w30,w264,w132]),(1,[w163,w404,w252,w368,w132]),(1,[w163,w404,w261,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_1 : b5_5_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_5_2 : List State := [(1,[w248,w163,w354,w30,w146]),(1,[w248,w163,w361,w368,w337]),(1,[w248,w176,w132,w109,w91]),(1,[w248,w351,w73,w176,w132]),(1,[w248,w351,w167,w225,w81]),(1,[w248,w351,w176,w307,w97]),(1,[w248,w351,w252,w176,w307]),(1,[w248,w351,w329,w36,w132]),(1,[w248,w354,w393,w30,w132]),(1,[w248,w361,w176,w132,w83])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_2 : b5_5_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_5_3 : List State := [(1,[w249,w351,w176,w132,w107]),(1,[w250,w351,w14,w176,w132]),(1,[w326,w14,w261,w368,w132]),(1,[w326,w351,w14,w307,w424]),(1,[w326,w351,w30,w132,w194]),(1,[w326,w351,w252,w30,w117]),(1,[w326,w351,w252,w30,w221]),(1,[w351,w14,w30,w301,w117]),(1,[w351,w14,w261,w221,w155])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_3 : b5_5_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_6_0 : List State := [(1,[w3,w163,w261,w132,w91]),(1,[w7,w163,w351,w261,w132]),(1,[w14,w261,w132,w377,w156]),(1,[w14,w261,w176,w407,w132]),(1,[w14,w261,w329,w407,w132]),(1,[w163,w14,w261,w132,w80]),(1,[w163,w14,w261,w382,w337]),(1,[w163,w261,w132,w86,w428]),(1,[w163,w261,w132,w374,w86]),(1,[w163,w261,w264,w132,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_0 : b5_6_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_6_1 : List State := [(1,[w163,w261,w368,w132,w109]),(1,[w163,w351,w14,w258,w132]),(1,[w163,w351,w132,w310,w109]),(1,[w163,w351,w252,w261,w152]),(1,[w163,w351,w261,w132,w119]),(1,[w163,w351,w329,w132,w109]),(1,[w163,w351,w329,w331,w132]),(1,[w163,w361,w30,w391,w117]),(1,[w163,w404,w30,w36,w117]),(1,[w176,w132,w377,w97,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_1 : b5_6_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_6_2 : List State := [(1,[w248,w14,w30,w132,w68]),(1,[w248,w163,w351,w14,w332]),(1,[w248,w351,w176,w337,w86]),(1,[w248,w354,w30,w176,w132]),(1,[w250,w163,w30,w132,w86]),(1,[w326,w351,w14,w30,w312]),(1,[w326,w351,w14,w261,w307]),(1,[w326,w351,w14,w307,w86]),(1,[w326,w351,w167,w30,w337]),(1,[w351,w14,w264,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_2 : b5_6_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_6_3 : List State := [(1,[w351,w14,w329,w132,w269]),(1,[w351,w30,w132,w117,w213]),(1,[w351,w167,w30,w117,w298]),(1,[w351,w167,w30,w156,w117]),(1,[w351,w167,w30,w221,w343]),(1,[w351,w176,w329,w132,w86]),(1,[w351,w261,w132,w109,w320]),(2,[w404,w252,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_3 : b5_6_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_7_0 : List State := [(1,[w3,w163,w261,w132,w382]),(1,[w14,w176,w132,w91,w241]),(1,[w14,w261,w368,w132,w117]),(1,[w14,w261,w368,w132,w221]),(1,[w14,w261,w377,w107,w337]),(1,[w163,w14,w261,w132,w70]),(1,[w163,w252,w30,w368,w307]),(1,[w163,w261,w407,w36,w132]),(1,[w163,w351,w14,w261,w130]),(1,[w163,w351,w14,w329,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_0 : b5_7_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_7_1 : List State := [(1,[w163,w351,w252,w36,w307]),(1,[w163,w351,w252,w132,w236]),(1,[w163,w351,w261,w179,w132]),(1,[w163,w404,w252,w30,w146]),(1,[w215,w14,w30,w307,w221]),(1,[w248,w163,w359,w30,w132]),(1,[w248,w164,w30,w132,w91]),(1,[w248,w170,w351,w14,w117]),(1,[w248,w252,w176,w132,w91]),(1,[w248,w351,w176,w131,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_1 : b5_7_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_7_2 : List State := [(1,[w248,w351,w176,w132,w108]),(1,[w248,w351,w176,w179,w337]),(1,[w249,w351,w30,w132,w117]),(1,[w249,w351,w30,w132,w221]),(1,[w326,w351,w14,w176,w152]),(1,[w351,w176,w265,w132,w81]),(1,[w351,w329,w132,w185,w81]),(1,[w351,w361,w261,w132,w320]),(1,[w404,w176,w307,w49,w81]),(2,[w14,w261,w132,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_2 : b5_7_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_8_0 : List State := [(1,[w3,w248,w351,w176,w132]),(1,[w3,w248,w351,w329,w132]),(1,[w14,w30,w307,w155,w382]),(1,[w14,w261,w132,w382,w350]),(1,[w163,w14,w261,w132,w376]),(1,[w163,w252,w30,w117,w91]),(1,[w163,w261,w216,w49,w81]),(1,[w163,w345,w14,w261,w132]),(1,[w163,w351,w14,w261,w301]),(1,[w163,w351,w16,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_0 : b5_8_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_8_1 : List State := [(1,[w163,w351,w261,w81,w339]),(1,[w163,w351,w354,w261,w132]),(1,[w163,w361,w261,w264,w132]),(1,[w163,w361,w261,w407,w132]),(1,[w163,w373,w14,w261,w132]),(1,[w163,w406,w36,w95,w107]),(1,[w164,w326,w351,w30,w132]),(1,[w215,w14,w30,w132,w343]),(1,[w248,w14,w176,w371,w132]),(1,[w248,w30,w132,w379,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_1 : b5_8_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_8_2 : List State := [(1,[w248,w163,w140,w97,w382]),(1,[w248,w163,w351,w361,w154]),(1,[w248,w163,w354,w30,w152]),(1,[w248,w163,w361,w161,w132]),(1,[w248,w164,w30,w132,w382]),(1,[w248,w326,w354,w30,w132]),(1,[w248,w351,w14,w130,w176]),(1,[w248,w351,w14,w154,w320]),(1,[w248,w351,w30,w117,w318]),(1,[w248,w351,w30,w221,w318])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_2 : b5_8_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_8_3 : List State := [(1,[w248,w351,w132,w224,w97]),(1,[w248,w351,w167,w49,w226]),(1,[w248,w351,w176,w146,w86]),(1,[w248,w351,w252,w132,w315]),(1,[w261,w264,w132,w377,w107]),(1,[w326,w14,w30,w307,w91]),(1,[w326,w351,w14,w132,w310]),(1,[w351,w14,w176,w337,w241]),(1,[w351,w30,w307,w221,w428]),(1,[w351,w167,w261,w221,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_3 : b5_8_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_8_4 : List State := [(1,[w351,w393,w261,w132,w86]),(1,[w404,w252,w176,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_4 : b5_8_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_9_0 : List State := [(1,[w3,w351,w176,w132,w117]),(1,[w14,w30,w377,w293,w156]),(1,[w14,w176,w132,w117,w387]),(1,[w14,w261,w135,w95,w382]),(1,[w163,w351,w160,w261,w132]),(1,[w163,w351,w261,w337,w428]),(1,[w163,w361,w30,w307,w135]),(1,[w248,w14,w30,w307,w387]),(1,[w248,w30,w132,w378,w107]),(1,[w248,w30,w132,w384,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_0 : b5_9_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_9_1 : List State := [(1,[w248,w30,w132,w387,w86]),(1,[w248,w163,w354,w30,w132]),(1,[w248,w163,w354,w132,w424]),(1,[w248,w163,w354,w261,w132]),(1,[w248,w176,w36,w132,w377]),(1,[w248,w249,w351,w176,w132]),(1,[w248,w351,w14,w176,w133]),(1,[w248,w351,w14,w176,w148]),(1,[w248,w351,w30,w132,w118]),(1,[w248,w351,w176,w40,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_1 : b5_9_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_9_2 : List State := [(1,[w248,w351,w176,w132,w346]),(1,[w248,w351,w176,w337,w338]),(1,[w248,w351,w252,w396,w132]),(1,[w248,w393,w14,w140,w391]),(1,[w248,w404,w176,w36,w132]),(1,[w249,w163,w351,w33,w132]),(1,[w249,w163,w351,w262,w132]),(1,[w261,w221,w135,w49,w81]),(1,[w326,w14,w30,w221,w377]),(1,[w326,w14,w30,w307,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_2 : b5_9_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_9_3 : List State := [(1,[w326,w351,w30,w132,w207]),(1,[w326,w351,w30,w132,w286]),(1,[w351,w14,w176,w307,w221]),(1,[w351,w14,w261,w132,w157]),(1,[w351,w14,w261,w132,w315]),(1,[w351,w30,w307,w221,w109]),(1,[w351,w167,w30,w155,w156]),(1,[w351,w167,w261,w132,w184]),(1,[w351,w244,w30,w132,w117]),(1,[w351,w252,w30,w307,w343])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_3 : b5_9_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_9_4 : List State := [(1,[w351,w252,w176,w307,w95]),(1,[w351,w252,w328,w30,w117]),(1,[w351,w261,w132,w97,w117]),(1,[w351,w261,w132,w184,w192]),(1,[w351,w329,w179,w132,w49]),(1,[w393,w14,w261,w132,w391]),(1,[w404,w252,w176,w132,w81]),(2,[w164,w351,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_4 : b5_9_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_10_0 : List State := [(1,[w3,w326,w351,w30,w307]),(1,[w14,w30,w132,w231,w107]),(1,[w14,w261,w132,w221,w377]),(1,[w14,w361,w176,w132,w307]),(1,[w14,w361,w261,w176,w132]),(1,[w14,w361,w261,w329,w132]),(1,[w163,w14,w30,w307,w71]),(1,[w163,w14,w261,w132,w114]),(1,[w163,w261,w132,w97,w91]),(1,[w163,w261,w133,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_0 : b5_10_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_10_1 : List State := [(1,[w163,w348,w14,w261,w132]),(1,[w163,w351,w252,w146,w284]),(1,[w163,w351,w252,w407,w132]),(1,[w163,w351,w361,w261,w337]),(1,[w163,w351,w406,w30,w307]),(1,[w163,w404,w252,w30,w152]),(1,[w163,w406,w264,w95,w107]),(1,[w163,w406,w407,w95,w107]),(1,[w167,w30,w368,w132,w117]),(1,[w248,w14,w132,w387,w424])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_1 : b5_10_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_10_2 : List State := [(1,[w248,w163,w30,w132,w87]),(1,[w248,w163,w132,w88,w89]),(1,[w248,w351,w14,w176,w129]),(1,[w248,w351,w14,w176,w138]),(1,[w248,w351,w14,w329,w307]),(1,[w248,w351,w167,w176,w337]),(1,[w248,w361,w176,w132,w91]),(1,[w260,w163,w351,w14,w132]),(1,[w326,w351,w14,w261,w117]),(1,[w326,w351,w14,w261,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_2 : b5_10_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_10_3 : List State := [(1,[w326,w351,w30,w132,w290]),(1,[w326,w404,w14,w30,w307]),(1,[w351,w14,w132,w310,w343]),(1,[w351,w14,w176,w132,w343]),(1,[w351,w14,w261,w171,w132]),(1,[w351,w14,w261,w396,w132]),(1,[w351,w30,w132,w117,w318]),(1,[w351,w176,w132,w97,w241]),(1,[w351,w252,w30,w135,w117]),(1,[w351,w252,w176,w307,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_3 : b5_10_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_10_4 : List State := [(1,[w351,w329,w132,w49,w285]),(1,[w351,w393,w261,w264,w132]),(1,[w351,w393,w395,w261,w132]),(1,[w361,w176,w135,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_4 : b5_10_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_11_0 : List State := [(0,[w351,w14,w176,w132,w117,w86]),(1,[w3,w248,w30,w132,w387]),(1,[w14,w30,w307,w221,w91]),(1,[w163,w14,w261,w132,w88]),(1,[w163,w14,w261,w132,w288]),(1,[w163,w14,w261,w370,w132]),(1,[w163,w252,w30,w368,w117]),(1,[w163,w261,w132,w97,w382]),(1,[w163,w351,w252,w36,w117]),(1,[w163,w367,w14,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_11_0 : b5_11_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_11_1 : List State := [(1,[w163,w404,w252,w132,w424]),(1,[w163,w404,w252,w261,w132]),(1,[w248,w14,w176,w132,w103]),(1,[w248,w351,w13,w176,w132]),(1,[w248,w351,w30,w177,w132]),(1,[w248,w351,w126,w176,w132]),(1,[w248,w361,w176,w132,w382]),(1,[w249,w163,w404,w30,w132]),(1,[w326,w167,w30,w132,w377]),(1,[w326,w351,w361,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_11_1 : b5_11_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_11_2 : List State := [(1,[w351,w14,w161,w132,w117]),(1,[w351,w167,w179,w132,w117]),(1,[w351,w252,w30,w206,w117]),(1,[w351,w328,w261,w95,w107]),(1,[w351,w329,w264,w132,w95]),(1,[w354,w261,w132,w95,w107]),(1,[w361,w261,w132,w95,w382]),(1,[w393,w14,w261,w132,w377])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_11_2 : b5_11_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_12_0 : List State := [(1,[w3,w326,w351,w176,w132]),(1,[w10,w163,w351,w261,w132]),(1,[w14,w30,w307,w221,w382]),(1,[w14,w261,w132,w377,w293]),(1,[w14,w261,w132,w377,w387]),(1,[w14,w329,w132,w270,w81]),(1,[w163,w14,w261,w152,w86]),(1,[w163,w14,w361,w132,w310]),(1,[w163,w14,w361,w329,w132]),(1,[w163,w351,w14,w132,w236])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_0 : b5_12_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_12_1 : List State := [(1,[w163,w351,w14,w261,w132]),(1,[w163,w351,w30,w307,w338]),(1,[w163,w351,w252,w368,w307]),(1,[w163,w351,w261,w132,w56]),(1,[w163,w351,w261,w132,w294]),(1,[w163,w354,w30,w132,w241]),(1,[w163,w404,w14,w261,w146]),(1,[w163,w404,w252,w132,w86]),(1,[w248,w163,w361,w132,w88]),(1,[w248,w164,w351,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_1 : b5_12_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_12_2 : List State := [(1,[w248,w351,w176,w132,w314]),(1,[w248,w361,w176,w36,w132]),(1,[w249,w163,w354,w30,w132]),(1,[w252,w30,w307,w95,w382]),(1,[w261,w132,w377,w107,w428]),(1,[w326,w14,w261,w132,w86]),(1,[w326,w351,w30,w132,w239]),(1,[w351,w14,w132,w224,w117]),(1,[w351,w14,w132,w310,w224]),(1,[w351,w14,w132,w310,w344])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_2 : b5_12_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_12_3 : List State := [(1,[w351,w14,w176,w132,w344]),(1,[w351,w14,w329,w132,w192]),(1,[w351,w14,w329,w132,w224]),(1,[w351,w30,w36,w307,w221]),(1,[w351,w176,w95,w107,w338]),(1,[w351,w252,w30,w117,w158]),(1,[w351,w252,w30,w132,w387]),(1,[w351,w252,w176,w132,w284]),(1,[w351,w329,w132,w49,w193]),(1,[w351,w329,w264,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_3 : b5_12_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_13_0 : List State := [(1,[w3,w163,w261,w368,w132]),(1,[w3,w163,w351,w132,w310]),(1,[w3,w163,w351,w329,w132]),(1,[w14,w30,w301,w95,w382]),(1,[w14,w30,w307,w410,w107]),(1,[w14,w261,w132,w107,w387]),(1,[w125,w248,w163,w30,w391]),(1,[w163,w14,w261,w407,w337]),(1,[w163,w252,w30,w307,w86]),(1,[w163,w252,w30,w382,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_0 : b5_13_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_13_1 : List State := [(1,[w163,w351,w11,w261,w132]),(1,[w163,w359,w30,w132,w307]),(1,[w163,w404,w30,w307,w86]),(1,[w163,w407,w264,w132,w49]),(1,[w248,w30,w131,w377,w107]),(1,[w248,w176,w36,w370,w132]),(1,[w248,w326,w351,w14,w154]),(1,[w248,w351,w14,w132,w157]),(1,[w248,w351,w14,w132,w315]),(1,[w248,w351,w93,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_1 : b5_13_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_13_2 : List State := [(1,[w248,w351,w394,w30,w132]),(1,[w251,w351,w30,w132,w221]),(1,[w261,w132,w377,w107,w109]),(1,[w326,w351,w30,w307,w428]),(1,[w326,w351,w167,w36,w132]),(1,[w351,w14,w30,w307,w401]),(1,[w351,w14,w132,w307,w315]),(1,[w351,w14,w176,w307,w391]),(1,[w351,w14,w261,w132,w321]),(1,[w351,w252,w176,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_2 : b5_13_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_13_3 : List State := [(1,[w351,w252,w329,w132,w49]),(1,[w351,w261,w132,w95,w108]),(1,[w351,w261,w176,w36,w132]),(1,[w351,w261,w329,w36,w132]),(1,[w404,w14,w252,w176,w132]),(1,[w404,w252,w30,w132,w320]),(2,[w351,w252,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_3 : b5_13_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_14_0 : List State := [(1,[w3,w326,w351,w30,w221]),(1,[w7,w248,w351,w176,w132]),(1,[w14,w30,w132,w117,w288]),(1,[w14,w30,w132,w387,w212]),(1,[w14,w361,w176,w132,w117]),(1,[w163,w14,w361,w261,w221]),(1,[w163,w252,w406,w30,w307]),(1,[w163,w351,w8,w132,w236]),(1,[w163,w351,w8,w261,w132]),(1,[w163,w351,w261,w38,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_0 : b5_14_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_14_1 : List State := [(1,[w163,w351,w406,w30,w117]),(1,[w163,w361,w368,w132,w241]),(1,[w163,w404,w252,w264,w132]),(1,[w163,w404,w252,w407,w132]),(1,[w163,w404,w406,w30,w307]),(1,[w164,w351,w261,w132,w49]),(1,[w248,w14,w30,w132,w415]),(1,[w248,w163,w351,w14,w154]),(1,[w248,w163,w361,w36,w146]),(1,[w248,w163,w361,w140,w135])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_1 : b5_14_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_14_2 : List State := [(1,[w248,w164,w30,w368,w132]),(1,[w248,w164,w351,w132,w140]),(1,[w248,w164,w351,w176,w132]),(1,[w248,w176,w132,w374,w51]),(1,[w248,w351,w5,w176,w132]),(1,[w248,w351,w11,w132,w315]),(1,[w248,w351,w14,w396,w132]),(1,[w248,w351,w30,w207,w117]),(1,[w248,w351,w33,w176,w132]),(1,[w248,w351,w176,w22,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_2 : b5_14_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_14_3 : List State := [(1,[w248,w351,w179,w132,w193]),(1,[w248,w351,w396,w132,w97]),(1,[w248,w404,w14,w176,w307]),(1,[w326,w14,w261,w407,w132]),(1,[w326,w351,w14,w49,w312]),(1,[w326,w351,w14,w221,w424]),(1,[w326,w351,w30,w307,w109]),(1,[w326,w351,w176,w36,w132]),(1,[w326,w404,w14,w30,w221]),(1,[w351,w14,w36,w307,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_3 : b5_14_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_14_4 : List State := [(1,[w351,w14,w176,w132,w212]),(1,[w351,w14,w176,w155,w117]),(1,[w351,w14,w396,w132,w307]),(1,[w351,w30,w132,w294,w117]),(1,[w351,w176,w329,w179,w132]),(1,[w351,w252,w30,w307,w320]),(1,[w351,w252,w167,w30,w117]),(1,[w351,w404,w167,w30,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_4 : b5_14_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_15_0 : List State := [(1,[w3,w163,w351,w261,w221]),(1,[w14,w30,w132,w95,w229]),(1,[w14,w30,w261,w132,w387]),(1,[w14,w261,w132,w81,w387]),(1,[w14,w261,w132,w155,w382]),(1,[w163,w14,w132,w236,w91]),(1,[w163,w351,w14,w132,w211]),(1,[w163,w351,w30,w273,w132]),(1,[w163,w351,w63,w261,w132]),(1,[w163,w351,w132,w86,w236])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_0 : b5_15_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_15_1 : List State := [(1,[w163,w351,w261,w132,w318]),(1,[w163,w404,w14,w261,w152]),(1,[w164,w351,w14,w261,w132]),(1,[w248,w14,w30,w387,w337]),(1,[w248,w30,w132,w119,w387]),(1,[w248,w163,w132,w423,w89]),(1,[w248,w163,w351,w30,w341]),(1,[w248,w163,w368,w36,w307]),(1,[w248,w351,w14,w176,w142]),(1,[w248,w351,w30,w132,w319])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_1 : b5_15_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_15_2 : List State := [(1,[w248,w351,w176,w132,w433]),(1,[w248,w351,w361,w329,w132]),(1,[w248,w368,w36,w132,w320]),(1,[w326,w252,w361,w30,w132]),(1,[w326,w351,w14,w221,w86]),(1,[w326,w351,w14,w311,w81]),(1,[w326,w351,w167,w146,w81]),(1,[w351,w14,w132,w310,w320]),(1,[w351,w14,w252,w176,w307]),(1,[w351,w14,w261,w221,w199])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_2 : b5_15_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_15_3 : List State := [(1,[w351,w14,w329,w132,w320]),(1,[w351,w167,w30,w117,w241]),(1,[w351,w167,w30,w221,w241]),(1,[w351,w176,w132,w96,w107]),(1,[w351,w261,w132,w117,w428]),(1,[w351,w261,w132,w221,w428]),(1,[w404,w14,w30,w176,w307]),(1,[w404,w14,w176,w132,w269])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_3 : b5_15_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_16_0 : List State := [(0,[w14,w30,w391,w95,w107,w194]),(1,[w163,w261,w132,w83,w86]),(1,[w163,w351,w30,w117,w299]),(1,[w163,w351,w132,w270,w285]),(1,[w163,w351,w252,w368,w117]),(1,[w163,w351,w261,w132,w379]),(1,[w163,w351,w261,w132,w423]),(1,[w163,w351,w261,w264,w221]),(1,[w163,w404,w14,w36,w307]),(1,[w163,w404,w14,w132,w236])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_0 : b5_16_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_16_1 : List State := [(1,[w247,w351,w14,w176,w132]),(1,[w248,w14,w406,w176,w132]),(1,[w248,w164,w351,w30,w117]),(1,[w248,w164,w351,w30,w221]),(1,[w248,w176,w132,w86,w423]),(1,[w248,w176,w132,w377,w97]),(1,[w248,w176,w132,w421,w83]),(1,[w248,w351,w14,w132,w116]),(1,[w248,w351,w14,w132,w297]),(1,[w248,w351,w132,w86,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_1 : b5_16_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_16_2 : List State := [(1,[w248,w351,w176,w36,w307]),(1,[w271,w351,w14,w176,w132]),(1,[w326,w14,w30,w368,w307]),(1,[w326,w351,w252,w30,w343]),(1,[w351,w14,w132,w201,w208]),(1,[w351,w14,w261,w132,w120]),(1,[w351,w14,w261,w132,w300]),(1,[w351,w30,w132,w207,w117]),(1,[w351,w167,w30,w329,w132]),(1,[w351,w167,w132,w117,w424])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_2 : b5_16_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_16_3 : List State := [(1,[w351,w167,w176,w132,w307]),(1,[w351,w167,w261,w176,w132]),(1,[w351,w167,w261,w329,w132]),(1,[w351,w261,w132,w221,w109]),(1,[w351,w361,w176,w329,w132]),(1,[w351,w393,w252,w261,w132]),(1,[w368,w264,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_3 : b5_16_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_17_0 : List State := [(1,[w10,w351,w176,w132,w307]),(1,[w14,w30,w368,w307,w221]),(1,[w163,w230,w14,w132,w236]),(1,[w163,w230,w14,w261,w132]),(1,[w163,w261,w36,w132,w86]),(1,[w163,w351,w14,w221,w344]),(1,[w163,w351,w252,w307,w424]),(1,[w163,w353,w14,w261,w132]),(1,[w176,w132,w95,w382,w109]),(1,[w248,w67,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_17_0 : b5_17_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_17_1 : List State := [(1,[w248,w163,w361,w36,w152]),(1,[w248,w176,w36,w132,w91]),(1,[w248,w326,w361,w36,w132]),(1,[w248,w351,w329,w132,w86]),(1,[w248,w361,w36,w132,w320]),(1,[w248,w361,w176,w132,w135]),(1,[w248,w361,w176,w368,w132]),(1,[w248,w404,w14,w132,w315]),(1,[w324,w351,w14,w176,w132]),(1,[w326,w14,w30,w221,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_17_1 : b5_17_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_17_2 : List State := [(1,[w326,w351,w14,w30,w311]),(1,[w351,w30,w132,w117,w194]),(1,[w351,w167,w132,w117,w86]),(1,[w351,w329,w132,w49,w284]),(1,[w361,w161,w132,w95,w107]),(2,[w163,w354,w261,w132]),(2,[w249,w351,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_17_2 : b5_17_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_18_0 : List State := [(1,[w14,w261,w132,w117,w91]),(1,[w14,w261,w132,w221,w91]),(1,[w19,w351,w167,w132,w117]),(1,[w163,w14,w261,w132,w381]),(1,[w163,w14,w261,w337,w86]),(1,[w163,w14,w261,w368,w146]),(1,[w163,w252,w30,w117,w387]),(1,[w163,w252,w406,w30,w117]),(1,[w163,w351,w73,w261,w132]),(1,[w163,w351,w252,w30,w312])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_0 : b5_18_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_18_1 : List State := [(1,[w163,w351,w252,w261,w307]),(1,[w163,w351,w252,w307,w86]),(1,[w163,w351,w261,w221,w86]),(1,[w163,w351,w272,w132,w49]),(1,[w163,w354,w261,w132,w95]),(1,[w163,w404,w30,w109,w117]),(1,[w163,w404,w252,w49,w152]),(1,[w163,w404,w406,w30,w117]),(1,[w248,w14,w176,w132,w71]),(1,[w248,w14,w361,w132,w224])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_1 : b5_18_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_18_2 : List State := [(1,[w248,w163,w351,w154,w89]),(1,[w248,w163,w359,w30,w307]),(1,[w248,w163,w368,w264,w132]),(1,[w248,w167,w140,w95,w382]),(1,[w248,w176,w36,w132,w382]),(1,[w248,w351,w14,w205,w132]),(1,[w248,w351,w176,w97,w337]),(1,[w248,w351,w176,w132,w61]),(1,[w248,w351,w176,w132,w99]),(1,[w248,w351,w393,w14,w154])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_2 : b5_18_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_18_3 : List State := [(1,[w248,w351,w396,w370,w132]),(1,[w248,w361,w176,w132,w51]),(1,[w248,w404,w14,w396,w132]),(1,[w249,w351,w176,w132,w95]),(1,[w252,w30,w132,w377,w117]),(1,[w324,w163,w30,w132,w86]),(1,[w326,w14,w30,w221,w382]),(1,[w326,w351,w14,w140,w221]),(1,[w326,w351,w14,w307,w140]),(1,[w326,w351,w14,w307,w310])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_3 : b5_18_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_18_4 : List State := [(1,[w326,w351,w167,w368,w132]),(1,[w342,w163,w14,w30,w132]),(1,[w351,w14,w261,w180,w132]),(1,[w351,w167,w30,w261,w221]),(1,[w351,w252,w30,w156,w117]),(1,[w351,w261,w36,w132,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_4 : b5_18_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_19_0 : List State := [(1,[w3,w248,w351,w176,w307]),(1,[w14,w30,w132,w307,w387]),(1,[w14,w30,w132,w387,w241]),(1,[w14,w261,w132,w221,w382]),(1,[w163,w14,w30,w117,w71]),(1,[w163,w261,w264,w132,w86]),(1,[w163,w261,w407,w132,w86]),(1,[w163,w351,w14,w136,w117]),(1,[w163,w351,w261,w132,w102]),(1,[w163,w351,w261,w132,w287])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_0 : b5_19_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_19_1 : List State := [(1,[w163,w354,w30,w261,w132]),(1,[w163,w354,w261,w132,w81]),(1,[w163,w404,w14,w146,w284]),(1,[w163,w404,w14,w264,w132]),(1,[w176,w307,w391,w49,w81]),(1,[w248,w163,w30,w369,w132]),(1,[w248,w163,w361,w132,w141]),(1,[w248,w163,w361,w368,w146]),(1,[w248,w163,w368,w36,w117]),(1,[w248,w163,w368,w36,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_1 : b5_19_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_19_2 : List State := [(1,[w248,w252,w361,w176,w132]),(1,[w248,w351,w14,w176,w134]),(1,[w248,w351,w14,w176,w149]),(1,[w248,w351,w30,w221,w207]),(1,[w248,w351,w167,w36,w117]),(1,[w248,w351,w167,w36,w221]),(1,[w248,w351,w176,w264,w132]),(1,[w248,w351,w329,w264,w132]),(1,[w248,w404,w361,w176,w132]),(1,[w249,w163,w351,w30,w135])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_2 : b5_19_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_19_3 : List State := [(1,[w249,w351,w176,w132,w81]),(1,[w252,w261,w132,w95,w382]),(1,[w303,w163,w14,w30,w391]),(1,[w326,w167,w30,w132,w91]),(1,[w326,w351,w14,w132,w194]),(1,[w326,w351,w14,w176,w307]),(1,[w326,w351,w14,w329,w307]),(1,[w326,w351,w244,w30,w132]),(1,[w326,w351,w261,w132,w97]),(1,[w326,w351,w328,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_3 : b5_19_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_19_4 : List State := [(1,[w351,w14,w132,w117,w194]),(1,[w351,w14,w261,w132,w158]),(1,[w351,w14,w261,w337,w320]),(1,[w351,w14,w261,w420,w132]),(1,[w351,w14,w329,w132,w241]),(1,[w351,w176,w131,w95,w107]),(1,[w393,w14,w30,w307,w391]),(1,[w393,w14,w261,w132,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_4 : b5_19_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_20_0 : List State := [(1,[w7,w326,w351,w30,w221]),(1,[w14,w261,w132,w410,w107]),(1,[w163,w14,w261,w146,w86]),(1,[w163,w14,w407,w132,w236]),(1,[w163,w351,w14,w132,w237]),(1,[w163,w351,w132,w236,w428]),(1,[w163,w351,w252,w132,w310]),(1,[w163,w351,w252,w329,w132]),(1,[w163,w404,w14,w36,w117]),(1,[w248,w163,w30,w119,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_0 : b5_20_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_20_1 : List State := [(1,[w248,w163,w354,w30,w307]),(1,[w248,w163,w368,w132,w89]),(1,[w248,w167,w30,w132,w387]),(1,[w248,w176,w132,w374,w86]),(1,[w248,w351,w14,w67,w132]),(1,[w248,w351,w14,w132,w402]),(1,[w248,w351,w167,w221,w224]),(1,[w248,w351,w176,w132,w54]),(1,[w248,w351,w176,w132,w96]),(1,[w248,w351,w176,w132,w338])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_1 : b5_20_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_20_2 : List State := [(1,[w248,w354,w14,w176,w132]),(1,[w326,w14,w30,w368,w221]),(1,[w326,w167,w30,w132,w382]),(1,[w326,w351,w167,w30,w146]),(1,[w351,w167,w132,w140,w117]),(1,[w351,w167,w176,w132,w117]),(1,[w351,w261,w264,w132,w320]),(1,[w351,w419,w252,w30,w132]),(1,[w393,w14,w261,w132,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_2 : b5_20_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_21_0 : List State := [(1,[w3,w164,w351,w261,w132]),(1,[w7,w163,w351,w261,w221]),(1,[w14,w261,w135,w377,w107]),(1,[w30,w391,w95,w107,w194]),(1,[w163,w14,w261,w368,w152]),(1,[w163,w30,w407,w264,w132]),(1,[w163,w261,w132,w49,w82]),(1,[w163,w261,w132,w382,w428]),(1,[w163,w261,w132,w421,w86]),(1,[w163,w261,w368,w132,w97])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_0 : b5_21_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_21_1 : List State := [(1,[w163,w261,w407,w264,w132]),(1,[w163,w264,w132,w270,w81]),(1,[w163,w351,w30,w117,w338]),(1,[w163,w351,w30,w132,w306]),(1,[w163,w351,w132,w310,w97]),(1,[w163,w351,w252,w264,w307]),(1,[w163,w351,w261,w129,w49]),(1,[w163,w351,w261,w331,w132]),(1,[w163,w351,w329,w132,w97]),(1,[w163,w368,w36,w132,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_1 : b5_21_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_21_2 : List State := [(1,[w163,w404,w14,w368,w307]),(1,[w163,w407,w132,w270,w81]),(1,[w167,w30,w132,w117,w91]),(1,[w204,w351,w14,w261,w132]),(1,[w248,w14,w30,w132,w77]),(1,[w248,w14,w30,w135,w387]),(1,[w248,w66,w361,w30,w132]),(1,[w248,w167,w30,w221,w377]),(1,[w248,w351,w14,w132,w316]),(1,[w248,w351,w167,w184,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_2 : b5_21_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_21_3 : List State := [(1,[w248,w351,w176,w132,w85]),(1,[w248,w351,w176,w132,w89]),(1,[w248,w404,w176,w132,w86]),(1,[w261,w36,w132,w95,w382]),(1,[w261,w132,w49,w81,w387]),(1,[w326,w351,w14,w30,w298]),(1,[w326,w351,w14,w261,w343]),(1,[w351,w14,w132,w315,w241]),(1,[w351,w14,w176,w135,w117]),(1,[w351,w14,w176,w329,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_3 : b5_21_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_21_4 : List State := [(1,[w351,w14,w329,w132,w201]),(1,[w351,w30,w132,w117,w286]),(1,[w351,w167,w30,w117,w337]),(1,[w351,w167,w261,w221,w95]),(1,[w351,w252,w30,w155,w156]),(1,[w351,w393,w14,w132,w236]),(1,[w406,w30,w308,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_4 : b5_21_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_22_0 : List State := [(1,[w3,w163,w261,w407,w132]),(1,[w3,w248,w351,w132,w315]),(1,[w10,w326,w351,w30,w307]),(1,[w14,w261,w132,w91,w320]),(1,[w163,w14,w261,w132,w410]),(1,[w163,w252,w30,w117,w86]),(1,[w163,w261,w132,w374,w421]),(1,[w163,w261,w132,w382,w109]),(1,[w163,w351,w14,w261,w133]),(1,[w163,w351,w14,w261,w148])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_0 : b5_22_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_22_1 : List State := [(1,[w163,w351,w30,w307,w294]),(1,[w163,w351,w252,w261,w117]),(1,[w163,w351,w252,w261,w221]),(1,[w163,w351,w261,w132,w194]),(1,[w163,w351,w261,w132,w429]),(1,[w163,w351,w264,w132,w270]),(1,[w163,w361,w261,w132,w421]),(1,[w163,w404,w30,w117,w86]),(1,[w163,w404,w252,w30,w307]),(1,[w248,w14,w176,w337,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_1 : b5_22_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_22_2 : List State := [(1,[w248,w163,w33,w368,w132]),(1,[w248,w163,w354,w132,w140]),(1,[w248,w163,w354,w176,w132]),(1,[w248,w163,w361,w34,w132]),(1,[w248,w163,w361,w368,w152]),(1,[w248,w176,w216,w49,w81]),(1,[w248,w326,w361,w368,w132]),(1,[w248,w351,w176,w132,w111]),(1,[w326,w14,w30,w307,w86]),(1,[w326,w351,w14,w132,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_2 : b5_22_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_22_3 : List State := [(1,[w326,w351,w30,w221,w428]),(1,[w326,w351,w361,w30,w307]),(1,[w351,w14,w132,w117,w315]),(1,[w351,w160,w30,w132,w117]),(1,[w351,w167,w261,w221,w81]),(1,[w351,w252,w30,w117,w212]),(1,[w404,w252,w176,w132,w49]),(2,[w404,w14,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_3 : b5_22_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_23_0 : List State := [(0,[w163,w351,w135,w98,w107,w86]),(1,[w3,w248,w351,w396,w132]),(1,[w6,w163,w261,w132,w86]),(1,[w14,w261,w132,w206,w382]),(1,[w14,w261,w132,w382,w117]),(1,[w14,w261,w132,w382,w400]),(1,[w14,w261,w368,w132,w320]),(1,[w163,w14,w30,w410,w117]),(1,[w163,w14,w407,w264,w132]),(1,[w163,w351,w14,w261,w129])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_0 : b5_23_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_23_1 : List State := [(1,[w163,w351,w167,w261,w337]),(1,[w163,w351,w261,w132,w384]),(1,[w163,w361,w36,w132,w307]),(1,[w248,w351,w12,w176,w132]),(1,[w248,w351,w14,w307,w315]),(1,[w248,w351,w14,w420,w132]),(1,[w248,w351,w176,w59,w132]),(1,[w248,w351,w244,w176,w132]),(1,[w248,w351,w328,w176,w132]),(1,[w248,w351,w328,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_1 : b5_23_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_23_2 : List State := [(1,[w248,w354,w176,w132,w107]),(1,[w248,w361,w368,w396,w132]),(1,[w249,w351,w30,w132,w320]),(1,[w253,w351,w14,w176,w132]),(1,[w261,w132,w95,w382,w86]),(1,[w326,w252,w30,w132,w377]),(1,[w326,w351,w14,w132,w286]),(1,[w326,w351,w14,w176,w117]),(1,[w326,w351,w14,w176,w221]),(1,[w326,w351,w14,w329,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_2 : b5_23_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_23_3 : List State := [(1,[w326,w351,w30,w221,w109]),(1,[w326,w351,w167,w30,w152]),(1,[w351,w14,w132,w117,w286]),(1,[w351,w14,w176,w117,w158]),(1,[w351,w14,w256,w176,w132]),(1,[w351,w14,w329,w132,w293]),(1,[w351,w252,w30,w117,w320]),(1,[w351,w252,w176,w307,w49]),(1,[w361,w261,w132,w377,w107]),(1,[w404,w14,w261,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_3 : b5_23_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_23_4 : List State := [(1,[w404,w14,w261,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_4 : b5_23_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_24_0 : List State := [(0,[w14,w176,w391,w95,w107,w86]),(1,[w3,w351,w261,w132,w117]),(1,[w3,w351,w261,w132,w221]),(1,[w14,w132,w377,w107,w236]),(1,[w14,w261,w132,w86,w320]),(1,[w163,w261,w132,w97,w86]),(1,[w163,w261,w132,w377,w86]),(1,[w163,w261,w132,w382,w384]),(1,[w163,w261,w264,w409,w132]),(1,[w163,w261,w407,w409,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_0 : b5_24_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_24_1 : List State := [(1,[w163,w351,w13,w261,w132]),(1,[w163,w351,w30,w262,w132]),(1,[w163,w351,w126,w261,w132]),(1,[w163,w351,w261,w132,w430]),(1,[w163,w351,w261,w262,w132]),(1,[w163,w404,w252,w132,w140]),(1,[w163,w404,w252,w176,w132]),(1,[w163,w404,w261,w132,w428]),(1,[w165,w351,w14,w261,w132]),(1,[w248,w163,w351,w30,w123])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_1 : b5_24_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_24_2 : List State := [(1,[w248,w163,w354,w30,w117]),(1,[w248,w163,w354,w30,w221]),(1,[w248,w176,w132,w97,w91]),(1,[w248,w351,w14,w132,w317]),(1,[w248,w351,w14,w219,w132]),(1,[w248,w351,w167,w176,w146]),(1,[w248,w351,w167,w368,w117]),(1,[w248,w351,w167,w368,w221]),(1,[w248,w351,w176,w132,w119]),(1,[w248,w351,w396,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_2 : b5_24_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_24_3 : List State := [(1,[w248,w358,w14,w176,w132]),(1,[w249,w163,w351,w30,w337]),(1,[w252,w30,w307,w377,w107]),(1,[w267,w351,w14,w176,w132]),(1,[w326,w351,w30,w132,w200]),(1,[w326,w351,w167,w132,w424]),(1,[w326,w351,w167,w261,w132]),(1,[w326,w351,w361,w176,w132]),(1,[w351,w14,w261,w307,w221]),(1,[w351,w30,w132,w117,w239])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_3 : b5_24_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_24_4 : List State := [(1,[w351,w30,w307,w221,w97]),(1,[w351,w167,w30,w222,w117]),(1,[w351,w176,w179,w132,w307]),(1,[w351,w252,w30,w199,w206])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_4 : b5_24_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_25_0 : List State := [(0,[w163,w14,w391,w98,w107,w86]),(1,[w10,w163,w351,w132,w310]),(1,[w14,w30,w132,w95,w282]),(1,[w14,w30,w301,w377,w107]),(1,[w14,w30,w307,w221,w86]),(1,[w65,w248,w30,w132,w86]),(1,[w163,w14,w132,w377,w236]),(1,[w163,w14,w261,w132,w387]),(1,[w163,w14,w407,w132,w285]),(1,[w163,w261,w368,w370,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_0 : b5_25_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_25_1 : List State := [(1,[w163,w351,w14,w132,w310]),(1,[w163,w351,w14,w329,w132]),(1,[w163,w351,w252,w264,w117]),(1,[w163,w368,w36,w132,w117]),(1,[w163,w404,w14,w368,w117]),(1,[w163,w404,w261,w132,w109]),(1,[w163,w407,w264,w132]),(1,[w248,w163,w361,w51,w152]),(1,[w248,w351,w14,w177,w132]),(1,[w248,w351,w14,w396,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_1 : b5_25_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_25_2 : List State := [(1,[w248,w351,w132,w185,w193]),(1,[w248,w351,w176,w179,w132]),(1,[w248,w351,w328,w30,w117]),(1,[w248,w351,w328,w30,w221]),(1,[w248,w351,w329,w179,w132]),(1,[w248,w354,w30,w132,w117]),(1,[w248,w354,w30,w132,w221]),(1,[w326,w351,w14,w30,w212]),(1,[w326,w351,w14,w30,w216]),(1,[w326,w351,w167,w132,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_2 : b5_25_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_25_3 : List State := [(1,[w351,w14,w132,w224,w344]),(1,[w351,w14,w261,w132,w298]),(1,[w351,w14,w261,w132,w343]),(1,[w351,w167,w36,w132,w117]),(1,[w351,w176,w132,w307,w86]),(1,[w351,w252,w329,w132]),(1,[w351,w261,w132,w97,w320]),(1,[w351,w261,w176,w132,w86]),(1,[w351,w261,w329,w132,w86]),(1,[w351,w329,w264,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_3 : b5_25_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_25_4 : List State := [(1,[w351,w419,w14,w261,w132]),(1,[w404,w14,w176,w95,w206]),(1,[w404,w393,w252,w30,w132]),(2,[w248,w354,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_4 : b5_25_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_26_0 : List State := [(1,[w3,w163,w351,w262,w132]),(1,[w14,w261,w132,w98,w382]),(1,[w14,w261,w132,w291,w382]),(1,[w163,w14,w261,w221,w377]),(1,[w163,w14,w261,w372,w132]),(1,[w163,w261,w132,w86,w88]),(1,[w163,w327,w351,w30,w132]),(1,[w163,w351,w93,w261,w132]),(1,[w163,w351,w252,w49,w312]),(1,[w163,w351,w252,w117,w424])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_0 : b5_26_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_26_1 : List State := [(1,[w163,w351,w261,w132,w207]),(1,[w163,w351,w261,w132,w286]),(1,[w163,w404,w14,w307,w424]),(1,[w163,w404,w252,w30,w117]),(1,[w163,w404,w252,w30,w221]),(1,[w167,w30,w132,w382,w117]),(1,[w248,w14,w176,w132,w376]),(1,[w248,w30,w95,w382,w338]),(1,[w248,w163,w351,w131,w140]),(1,[w248,w166,w351,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_1 : b5_26_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_26_2 : List State := [(1,[w248,w351,w4,w176,w132]),(1,[w248,w351,w14,w132,w75]),(1,[w248,w351,w30,w172,w132]),(1,[w248,w351,w176,w81,w339]),(1,[w248,w351,w252,w132,w224]),(1,[w248,w351,w361,w176,w307]),(1,[w252,w36,w132,w95,w382]),(1,[w326,w167,w30,w368,w132]),(1,[w326,w351,w176,w132,w86]),(1,[w326,w351,w361,w30,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_2 : b5_26_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_26_3 : List State := [(1,[w351,w14,w173,w132,w241]),(1,[w351,w14,w176,w132,w236]),(1,[w351,w14,w329,w132,w236]),(1,[w393,w14,w261,w368,w132]),(1,[w404,w176,w132,w49,w284])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_3 : b5_26_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_27_0 : List State := [(0,[w163,w351,w30,w135,w117,w86]),(1,[w30,w132,w49,w81,w210]),(1,[w30,w132,w95,w203,w86]),(1,[w163,w164,w351,w261,w132]),(1,[w163,w351,w5,w261,w132]),(1,[w163,w351,w33,w261,w132]),(1,[w163,w351,w252,w117,w86]),(1,[w163,w351,w252,w311,w81]),(1,[w163,w351,w261,w132,w290]),(1,[w163,w351,w266,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_0 : b5_27_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_27_1 : List State := [(1,[w163,w361,w36,w132,w117]),(1,[w163,w361,w261,w132,w428]),(1,[w163,w404,w14,w30,w312]),(1,[w163,w404,w14,w261,w307]),(1,[w163,w404,w14,w307,w86]),(1,[w248,w14,w361,w176,w337]),(1,[w248,w164,w351,w33,w132]),(1,[w248,w351,w105,w176,w132]),(1,[w248,w351,w167,w176,w152]),(1,[w248,w351,w176,w307,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_1 : b5_27_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_27_2 : List State := [(1,[w248,w351,w176,w337,w428]),(1,[w248,w361,w368,w132,w117]),(1,[w248,w361,w368,w132,w221]),(1,[w248,w404,w14,w420,w132]),(1,[w351,w14,w176,w307,w156]),(1,[w351,w14,w176,w391,w117]),(1,[w351,w14,w261,w132,w224]),(1,[w351,w14,w261,w132,w344]),(1,[w351,w14,w329,w132,w206]),(1,[w351,w14,w329,w132,w208])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_2 : b5_27_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_27_3 : List State := [(1,[w351,w30,w329,w264,w132]),(1,[w351,w176,w329,w132,w428]),(1,[w351,w261,w176,w264,w132]),(1,[w351,w261,w329,w264,w132]),(1,[w351,w393,w252,w30,w307]),(2,[w351,w329,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_3 : b5_27_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_28_0 : List State := [(1,[w3,w163,w404,w261,w132]),(1,[w14,w30,w95,w206,w412]),(1,[w14,w176,w132,w377,w117]),(1,[w14,w261,w132,w117,w387]),(1,[w163,w167,w261,w132,w377]),(1,[w163,w351,w14,w261,w142]),(1,[w163,w351,w261,w36,w337]),(1,[w163,w351,w361,w132,w236]),(1,[w163,w361,w261,w132,w109]),(1,[w186,w351,w261,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_0 : b5_28_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_28_1 : List State := [(1,[w248,w163,w30,w365,w132]),(1,[w248,w218,w351,w30,w132]),(1,[w248,w351,w167,w329,w132]),(1,[w351,w176,w179,w132,w117]),(1,[w351,w176,w329,w132,w109]),(1,[w351,w176,w329,w331,w132]),(1,[w351,w252,w30,w329,w132]),(1,[w351,w252,w132,w117,w424]),(1,[w351,w252,w176,w132,w307]),(1,[w351,w252,w261,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_1 : b5_28_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_28_2 : List State := [(1,[w351,w252,w261,w329,w132]),(1,[w404,w14,w176,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_2 : b5_28_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_29_0 : List State := [(1,[w3,w163,w354,w261,w132]),(1,[w3,w249,w351,w176,w132]),(1,[w3,w351,w176,w132,w241]),(1,[w14,w132,w310,w95,w382]),(1,[w14,w261,w132,w95,w79]),(1,[w14,w361,w261,w132,w117]),(1,[w14,w361,w261,w132,w221]),(1,[w19,w163,w351,w252,w117]),(1,[w163,w14,w406,w261,w132]),(1,[w163,w261,w132,w109,w384])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_0 : b5_29_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_29_1 : List State := [(1,[w163,w326,w368,w36,w132]),(1,[w163,w351,w252,w30,w311]),(1,[w163,w351,w261,w132,w239]),(1,[w163,w404,w14,w132,w310]),(1,[w163,w404,w14,w329,w132]),(1,[w163,w404,w30,w117,w119]),(1,[w164,w327,w351,w30,w132]),(1,[w164,w351,w30,w132,w307]),(1,[w176,w391,w95,w107,w86]),(1,[w186,w351,w14,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_1 : b5_29_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_29_2 : List State := [(1,[w248,w14,w176,w132,w288]),(1,[w248,w19,w351,w167,w117]),(1,[w248,w163,w354,w369,w132]),(1,[w248,w163,w361,w36,w307]),(1,[w248,w163,w374,w51,w152]),(1,[w248,w164,w404,w30,w132]),(1,[w248,w167,w30,w117,w91]),(1,[w248,w167,w30,w221,w91]),(1,[w248,w215,w167,w30,w221]),(1,[w248,w351,w14,w176,w212])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_2 : b5_29_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_29_3 : List State := [(1,[w248,w351,w14,w176,w216]),(1,[w248,w351,w14,w176,w340]),(1,[w248,w351,w361,w132,w315]),(1,[w248,w368,w396,w36,w132]),(1,[w248,w404,w176,w179,w132]),(1,[w304,w163,w351,w30,w132]),(1,[w326,w351,w30,w307,w97]),(1,[w326,w351,w261,w36,w132]),(1,[w351,w14,w30,w307,w158]),(1,[w351,w14,w176,w156,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_3 : b5_29_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_29_4 : List State := [(1,[w351,w14,w176,w289,w155]),(1,[w351,w14,w176,w307,w241]),(1,[w351,w14,w261,w155,w117]),(1,[w351,w14,w329,w264,w132]),(1,[w351,w252,w132,w117,w86]),(1,[w351,w393,w261,w132,w428]),(1,[w361,w261,w135,w95,w107]),(1,[w404,w14,w176,w199,w107]),(1,[w404,w252,w176,w132]),(1,[w404,w419,w252,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_4 : b5_29_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_30_0 : List State := [(1,[w7,w351,w261,w132,w221]),(1,[w14,w176,w329,w132,w91]),(1,[w14,w261,w132,w387]),(1,[w14,w264,w132,w95,w382]),(1,[w163,w14,w261,w132,w115]),(1,[w163,w14,w261,w132,w380]),(1,[w163,w14,w261,w377,w337]),(1,[w163,w252,w30,w132,w286]),(1,[w163,w261,w132,w86,w91]),(1,[w163,w351,w252,w140,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_0 : b5_30_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_30_1 : List State := [(1,[w163,w351,w252,w307,w140]),(1,[w163,w351,w252,w307,w310]),(1,[w163,w351,w261,w132,w431]),(1,[w163,w404,w14,w407,w307]),(1,[w163,w404,w30,w132,w286]),(1,[w247,w351,w14,w132,w315]),(1,[w248,w30,w132,w387,w428]),(1,[w248,w163,w360,w30,w132]),(1,[w248,w163,w361,w374,w152]),(1,[w248,w164,w354,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_1 : b5_30_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_30_2 : List State := [(1,[w248,w167,w30,w221,w382]),(1,[w248,w167,w140,w377,w107]),(1,[w248,w215,w14,w132,w224]),(1,[w248,w351,w47,w176,w132]),(1,[w248,w351,w167,w261,w117]),(1,[w248,w351,w167,w261,w221]),(1,[w248,w351,w176,w132,w56]),(1,[w248,w351,w176,w132,w294]),(1,[w248,w351,w361,w396,w132]),(1,[w326,w351,w328,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_2 : b5_30_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_30_3 : List State := [(1,[w351,w14,w132,w236,w320]),(1,[w351,w14,w132,w291,w295]),(1,[w351,w14,w176,w132,w242]),(1,[w351,w14,w176,w307,w135]),(1,[w351,w176,w132,w86,w241]),(1,[w351,w176,w132,w109,w117]),(1,[w351,w393,w261,w132,w109]),(1,[w404,w393,w14,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_3 : b5_30_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_31_0 : List State := [(1,[w14,w261,w132,w95,w385]),(1,[w163,w14,w261,w132,w412]),(1,[w163,w14,w261,w364,w132]),(1,[w163,w14,w261,w407,w132]),(1,[w163,w261,w368,w36,w132]),(1,[w163,w351,w14,w221,w236]),(1,[w163,w351,w252,w176,w307]),(1,[w163,w351,w261,w130,w81]),(1,[w163,w351,w329,w36,w132]),(1,[w163,w404,w14,w261,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_0 : b5_31_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_31_1 : List State := [(1,[w163,w404,w14,w261,w221]),(1,[w167,w30,w132,w117,w387]),(1,[w248,w163,w36,w132,w88]),(1,[w248,w176,w36,w132,w86]),(1,[w248,w351,w14,w132,w224]),(1,[w248,w351,w14,w132,w344]),(1,[w248,w351,w14,w176,w143]),(1,[w248,w352,w14,w176,w132]),(1,[w252,w261,w132,w377,w107]),(1,[w255,w351,w14,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_1 : b5_31_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_31_2 : List State := [(1,[w326,w14,w30,w221,w86]),(1,[w326,w252,w30,w132,w91]),(1,[w326,w351,w14,w146,w192]),(1,[w326,w351,w14,w269,w152]),(1,[w326,w351,w167,w49,w152]),(1,[w326,w351,w252,w30,w337]),(1,[w351,w14,w132,w307,w224]),(1,[w351,w14,w132,w307,w344]),(1,[w351,w14,w176,w293,w156]),(1,[w351,w14,w329,w132,w285])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_2 : b5_31_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_31_3 : List State := [(1,[w351,w261,w95,w107,w338]),(1,[w351,w261,w132,w221,w97]),(1,[w351,w361,w176,w132,w307]),(1,[w351,w361,w261,w176,w132]),(1,[w351,w361,w261,w329,w132]),(1,[w404,w14,w30,w199,w117]),(1,[w404,w14,w176,w307,w107]),(1,[w404,w167,w176,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_3 : b5_31_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_32_0 : List State := [(0,[w14,w176,w391,w49,w81,w117]),(1,[w14,w261,w132,w117,w86]),(1,[w14,w261,w132,w221,w86]),(1,[w163,w14,w30,w307,w410]),(1,[w163,w252,w361,w261,w132]),(1,[w163,w351,w14,w261,w134]),(1,[w163,w351,w14,w261,w149]),(1,[w163,w351,w14,w268,w132]),(1,[w163,w354,w261,w132,w49]),(1,[w163,w404,w361,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_32_0 : b5_32_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_32_1 : List State := [(1,[w164,w351,w261,w132]),(1,[w248,w163,w127,w30,w368]),(1,[w248,w163,w361,w264,w132]),(1,[w248,w163,w361,w407,w132]),(1,[w248,w167,w30,w368,w117]),(1,[w248,w167,w30,w368,w221]),(1,[w248,w175,w351,w14,w337]),(1,[w248,w252,w30,w132,w387]),(1,[w248,w351,w176,w38,w132]),(1,[w248,w393,w368,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_32_1 : b5_32_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_32_2 : List State := [(1,[w248,w404,w167,w176,w132]),(1,[w249,w351,w176,w132,w49]),(1,[w255,w163,w351,w14,w132]),(1,[w326,w252,w30,w132,w382]),(1,[w326,w351,w328,w176,w132]),(1,[w351,w14,w132,w224,w241]),(1,[w351,w14,w176,w155,w156]),(1,[w351,w14,w329,w132,w184]),(1,[w351,w252,w132,w140,w117]),(1,[w351,w252,w176,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_32_2 : b5_32_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_33_0 : List State := [(0,[w351,w167,w30,w132,w117,w86]),(1,[w19,w163,w404,w14,w117]),(1,[w163,w14,w261,w132,w89]),(1,[w163,w252,w30,w132,w71]),(1,[w163,w261,w132,w428,w91]),(1,[w163,w351,w14,w276,w132]),(1,[w163,w351,w252,w30,w343]),(1,[w163,w351,w261,w86,w154]),(1,[w163,w354,w14,w261,w132]),(1,[w163,w404,w30,w132,w239])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_0 : b5_33_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_33_1 : List State := [(1,[w164,w351,w30,w132,w117]),(1,[w248,w14,w329,w132,w91]),(1,[w248,w163,w14,w154,w91]),(1,[w248,w163,w361,w36,w117]),(1,[w248,w163,w361,w36,w221]),(1,[w248,w163,w368,w132,w423]),(1,[w248,w351,w30,w200,w117]),(1,[w248,w351,w176,w132,w318]),(1,[w248,w361,w30,w135,w117]),(1,[w249,w30,w132,w95,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_1 : b5_33_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_33_2 : List State := [(1,[w252,w30,w132,w377,w382]),(1,[w261,w36,w132,w377,w107]),(1,[w326,w351,w14,w161,w132]),(1,[w326,w351,w167,w179,w132]),(1,[w342,w163,w14,w30,w221]),(1,[w351,w14,w176,w132,w214]),(1,[w351,w14,w176,w307,w293]),(1,[w351,w14,w307,w221,w224]),(1,[w351,w14,w329,w132,w193]),(1,[w351,w30,w132,w290,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_2 : b5_33_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_33_3 : List State := [(1,[w351,w30,w329,w179,w132]),(1,[w351,w167,w329,w132,w107]),(1,[w351,w176,w132,w428,w241]),(1,[w351,w252,w30,w117,w337]),(1,[w351,w261,w176,w179,w132]),(1,[w351,w329,w132,w270,w81]),(1,[w393,w14,w261,w132,w86]),(1,[w404,w14,w30,w307,w117]),(1,[w404,w14,w30,w307,w221]),(2,[w351,w329,w179,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_3 : b5_33_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_34_0 : List State := [(1,[w3,w248,w351,w177,w132]),(1,[w3,w351,w30,w307,w221]),(1,[w14,w361,w176,w132,w241]),(1,[w159,w326,w30,w132,w86]),(1,[w159,w351,w14,w329,w132]),(1,[w162,w351,w14,w132,w236]),(1,[w162,w351,w14,w261,w132]),(1,[w163,w14,w261,w132,w411]),(1,[w163,w14,w261,w221,w91]),(1,[w163,w14,w261,w409,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_0 : b5_34_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_34_1 : List State := [(1,[w163,w326,w354,w30,w132]),(1,[w163,w351,w14,w261,w144]),(1,[w163,w404,w14,w407,w117]),(1,[w163,w404,w30,w307,w428]),(1,[w163,w406,w368,w95,w107]),(1,[w215,w326,w14,w30,w132]),(1,[w248,w30,w132,w109,w387]),(1,[w248,w30,w135,w117,w86]),(1,[w248,w163,w351,w140,w338]),(1,[w248,w163,w361,w368,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_1 : b5_34_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_34_2 : List State := [(1,[w248,w167,w30,w382,w117]),(1,[w248,w351,w30,w221,w200]),(1,[w248,w351,w167,w117,w424]),(1,[w248,w351,w167,w221,w424]),(1,[w248,w351,w176,w132,w379]),(1,[w248,w351,w176,w132,w423]),(1,[w248,w351,w179,w132,w185]),(1,[w248,w351,w179,w132,w315]),(1,[w248,w354,w394,w30,w132]),(1,[w248,w404,w167,w30,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_2 : b5_34_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_34_3 : List State := [(1,[w248,w404,w167,w30,w221]),(1,[w261,w132,w95,w97,w382]),(1,[w261,w132,w377,w97,w107]),(1,[w326,w14,w176,w132,w377]),(1,[w326,w351,w14,w176,w343]),(1,[w326,w351,w176,w179,w132]),(1,[w326,w351,w328,w30,w221]),(1,[w351,w167,w30,w289,w117]),(1,[w351,w176,w132,w117,w86]),(1,[w351,w252,w30,w308,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_3 : b5_34_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_34_4 : List State := [(1,[w351,w261,w132,w96,w107]),(1,[w351,w329,w132,w269,w81]),(1,[w351,w393,w14,w132,w310]),(1,[w404,w419,w14,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_4 : b5_34_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_35_0 : List State := [(1,[w14,w261,w132,w95,w413]),(1,[w159,w163,w261,w132,w86]),(1,[w163,w14,w261,w221,w382]),(1,[w163,w351,w14,w310,w221]),(1,[w163,w351,w30,w132,w118]),(1,[w163,w351,w132,w109,w236]),(1,[w163,w351,w252,w132,w286]),(1,[w163,w351,w252,w176,w117]),(1,[w163,w351,w261,w132,w349]),(1,[w163,w361,w261,w132,w374])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_0 : b5_35_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_35_1 : List State := [(1,[w163,w366,w14,w261,w132]),(1,[w163,w404,w14,w49,w312]),(1,[w163,w404,w14,w117,w424]),(1,[w163,w404,w30,w307,w109]),(1,[w190,w351,w14,w261,w132]),(1,[w215,w163,w14,w261,w132]),(1,[w248,w10,w351,w176,w132]),(1,[w248,w14,w132,w315,w91]),(1,[w248,w30,w132,w95,w383]),(1,[w248,w163,w351,w154,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_1 : b5_35_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_35_2 : List State := [(1,[w248,w163,w354,w33,w132]),(1,[w248,w176,w132,w421,w86]),(1,[w248,w351,w167,w117,w86]),(1,[w248,w351,w167,w221,w86]),(1,[w248,w351,w252,w176,w337]),(1,[w248,w361,w30,w132,w387]),(1,[w248,w404,w14,w132,w224]),(1,[w250,w163,w361,w30,w132]),(1,[w278,w30,w132,w49,w81]),(1,[w326,w351,w167,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_2 : b5_35_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_35_3 : List State := [(1,[w351,w14,w30,w307,w298]),(1,[w351,w14,w176,w307,w337]),(1,[w351,w14,w329,w179,w132]),(1,[w351,w30,w132,w200,w117]),(1,[w351,w167,w261,w132,w117]),(1,[w351,w167,w261,w132,w221]),(1,[w351,w167,w261,w221,w49]),(1,[w351,w361,w176,w132,w117]),(1,[w393,w14,w261,w407,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_3 : b5_35_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_36_0 : List State := [(1,[w3,w248,w404,w176,w132]),(1,[w163,w30,w307,w135,w86]),(1,[w163,w167,w261,w132,w91]),(1,[w163,w351,w12,w261,w132]),(1,[w163,w351,w244,w261,w132]),(1,[w163,w351,w261,w49,w340]),(1,[w163,w351,w261,w132,w235]),(1,[w163,w351,w328,w261,w132]),(1,[w163,w404,w14,w117,w86]),(1,[w163,w404,w14,w311,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_0 : b5_36_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_36_1 : List State := [(1,[w168,w351,w14,w261,w132]),(1,[w248,w14,w67,w132,w91]),(1,[w248,w14,w176,w132,w381]),(1,[w248,w30,w132,w86,w418]),(1,[w248,w176,w132,w374,w421]),(1,[w248,w176,w132,w382,w109]),(1,[w248,w351,w132,w109,w315]),(1,[w248,w351,w176,w179,w307]),(1,[w248,w351,w187,w132,w49]),(1,[w248,w351,w328,w30,w343])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_1 : b5_36_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_36_2 : List State := [(1,[w248,w351,w396,w132,w86]),(1,[w248,w354,w176,w132,w95]),(1,[w248,w393,w14,w30,w154]),(1,[w249,w163,w351,w368,w132]),(1,[w259,w351,w14,w176,w132]),(1,[w278,w351,w14,w30,w132]),(1,[w326,w351,w14,w261,w337]),(1,[w351,w14,w261,w135,w117]),(1,[w351,w14,w261,w176,w337]),(1,[w351,w14,w261,w329,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_2 : b5_36_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_36_3 : List State := [(1,[w351,w14,w329,w132,w289]),(1,[w351,w252,w176,w307]),(1,[w351,w419,w14,w30,w307]),(1,[w404,w167,w36,w95,w107]),(2,[w351,w167,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_3 : b5_36_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_37_0 : List State := [(1,[w3,w248,w354,w176,w132]),(1,[w163,w14,w261,w368,w221]),(1,[w163,w167,w261,w132,w382]),(1,[w163,w252,w30,w377,w117]),(1,[w163,w351,w14,w305,w132]),(1,[w163,w351,w30,w307,w290]),(1,[w163,w351,w252,w30,w212]),(1,[w163,w358,w14,w261,w132]),(1,[w163,w404,w30,w97,w117]),(1,[w176,w391,w49,w81,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_0 : b5_37_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_37_1 : List State := [(1,[w248,w163,w351,w14,w227]),(1,[w248,w163,w361,w146,w421]),(1,[w248,w163,w405,w30,w132]),(1,[w248,w164,w351,w30,w135]),(1,[w248,w166,w351,w30,w307]),(1,[w248,w351,w30,w131,w117]),(1,[w248,w351,w30,w131,w221]),(1,[w248,w351,w176,w132,w102]),(1,[w248,w354,w176,w132,w81]),(1,[w252,w30,w368,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_1 : b5_37_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_37_2 : List State := [(1,[w326,w351,w167,w132,w140]),(1,[w326,w351,w167,w176,w132]),(1,[w326,w351,w167,w329,w132]),(1,[w351,w167,w30,w132,w120]),(1,[w351,w252,w36,w132,w117]),(1,[w351,w393,w361,w261,w132]),(1,[w351,w404,w252,w176,w132]),(1,[w404,w252,w30,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_2 : b5_37_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_38_0 : List State := [(1,[w14,w30,w199,w410,w107]),(1,[w14,w261,w132,w377,w399]),(1,[w14,w261,w132,w380,w107]),(1,[w163,w351,w14,w154,w241]),(1,[w163,w351,w14,w261,w298]),(1,[w163,w351,w14,w262,w132]),(1,[w163,w351,w14,w266,w132]),(1,[w163,w351,w30,w294,w117]),(1,[w163,w404,w14,w30,w311]),(1,[w248,w19,w14,w132,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_0 : b5_38_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_38_1 : List State := [(1,[w248,w132,w49,w81,w417]),(1,[w248,w163,w30,w216,w86]),(1,[w248,w163,w351,w140,w119]),(1,[w248,w163,w351,w252,w154]),(1,[w248,w163,w361,w368,w117]),(1,[w248,w163,w361,w368,w221]),(1,[w248,w351,w14,w198,w132]),(1,[w248,w351,w167,w140,w117]),(1,[w248,w351,w167,w140,w221]),(1,[w248,w351,w329,w132,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_1 : b5_38_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_38_2 : List State := [(1,[w249,w163,w351,w30,w146]),(1,[w252,w36,w132,w377,w107]),(1,[w252,w406,w30,w132,w117]),(1,[w326,w252,w30,w368,w132]),(1,[w326,w351,w30,w221,w97]),(1,[w326,w351,w252,w36,w132]),(1,[w351,w14,w30,w221,w158]),(1,[w351,w14,w167,w329,w132]),(1,[w351,w14,w246,w132,w117]),(1,[w351,w14,w261,w117,w158])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_2 : b5_38_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_38_3 : List State := [(1,[w351,w14,w261,w132,w387]),(1,[w351,w14,w329,w132,w284]),(1,[w351,w14,w396,w132,w241]),(1,[w351,w176,w36,w132,w307]),(1,[w351,w261,w131,w95,w107]),(2,[w351,w167,w261,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_3 : b5_38_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_39_0 : List State := [(1,[w3,w163,w404,w30,w307]),(1,[w14,w261,w95,w382,w337]),(1,[w14,w261,w132,w382,w320]),(1,[w14,w361,w30,w307,w221]),(1,[w163,w326,w351,w14,w154]),(1,[w163,w351,w4,w261,w132]),(1,[w163,w351,w14,w132,w157]),(1,[w163,w351,w14,w310,w391]),(1,[w163,w351,w30,w307,w239]),(1,[w163,w351,w261,w132,w114])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_0 : b5_39_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_39_1 : List State := [(1,[w163,w351,w261,w132,w292]),(1,[w163,w351,w261,w221,w428]),(1,[w163,w404,w14,w140,w117]),(1,[w163,w404,w14,w307,w140]),(1,[w163,w404,w14,w307,w310]),(1,[w164,w404,w30,w95,w107]),(1,[w248,w163,w351,w127,w30]),(1,[w248,w163,w361,w30,w133]),(1,[w248,w163,w407,w36,w132]),(1,[w248,w167,w30,w117,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_1 : b5_39_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_39_2 : List State := [(1,[w248,w351,w14,w132,w181]),(1,[w248,w351,w14,w183,w132]),(1,[w248,w351,w167,w132,w194]),(1,[w248,w351,w167,w176,w307]),(1,[w248,w351,w167,w179,w117]),(1,[w248,w351,w167,w179,w221]),(1,[w248,w351,w176,w129,w49]),(1,[w248,w351,w176,w331,w132]),(1,[w248,w351,w329,w132,w109]),(1,[w248,w351,w329,w331,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_2 : b5_39_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_39_3 : List State := [(1,[w252,w30,w135,w95,w382]),(1,[w278,w14,w30,w132,w91]),(1,[w326,w14,w30,w132,w286]),(1,[w326,w351,w14,w30,w226]),(1,[w326,w351,w167,w30,w117]),(1,[w326,w351,w167,w30,w221]),(1,[w342,w14,w30,w132,w221]),(1,[w351,w14,w176,w132,w310]),(1,[w351,w14,w176,w329,w132]),(1,[w351,w14,w329,w132,w310])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_3 : b5_39_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_39_4 : List State := [(1,[w351,w252,w30,w176,w307]),(1,[w351,w252,w176,w132,w269]),(1,[w351,w252,w264,w132,w117]),(1,[w361,w30,w132,w95,w203]),(1,[w404,w14,w261,w132,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_4 : b5_39_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_40_0 : List State := [(1,[w3,w248,w351,w132,w224]),(1,[w3,w351,w261,w132,w320]),(1,[w7,w351,w30,w307,w221]),(1,[w163,w14,w361,w261,w337]),(1,[w163,w14,w406,w30,w307]),(1,[w163,w252,w261,w132,w377]),(1,[w163,w261,w407,w132,w428]),(1,[w163,w351,w14,w329,w221]),(1,[w163,w351,w105,w261,w132]),(1,[w163,w351,w261,w109,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_0 : b5_40_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_40_1 : List State := [(1,[w163,w351,w261,w132,w432]),(1,[w163,w351,w261,w221,w109]),(1,[w163,w351,w261,w370,w132]),(1,[w163,w354,w261,w132]),(1,[w163,w404,w14,w176,w307]),(1,[w163,w404,w261,w132,w97]),(1,[w163,w404,w328,w30,w132]),(1,[w230,w14,w30,w132,w117]),(1,[w248,w30,w132,w387,w389]),(1,[w248,w163,w30,w132,w90])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_1 : b5_40_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_40_2 : List State := [(1,[w248,w163,w351,w167,w154]),(1,[w248,w164,w351,w177,w132]),(1,[w248,w351,w14,w329,w337]),(1,[w248,w351,w132,w315,w428]),(1,[w248,w351,w176,w132,w194]),(1,[w248,w351,w176,w132,w202]),(1,[w248,w351,w176,w132,w429]),(1,[w248,w351,w176,w398,w132]),(1,[w248,w361,w176,w132,w421]),(1,[w249,w163,w30,w132,w377])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_2 : b5_40_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_40_3 : List State := [(1,[w249,w163,w405,w30,w132]),(1,[w249,w351,w176,w132]),(1,[w275,w351,w14,w176,w132]),(1,[w326,w351,w14,w132,w224]),(1,[w326,w351,w30,w36,w307]),(1,[w326,w351,w252,w146,w81]),(1,[w351,w14,w132,w221,w344]),(1,[w351,w14,w167,w261,w221]),(1,[w351,w14,w176,w307,w155]),(1,[w351,w14,w329,w132,w199])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_3 : b5_40_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_40_4 : List State := [(1,[w351,w14,w368,w307,w221]),(1,[w351,w167,w30,w132,w158]),(1,[w351,w167,w176,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_4 : b5_40_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_41_0 : List State := [(1,[w3,w163,w351,w261,w337]),(1,[w14,w132,w310,w377,w107]),(1,[w14,w261,w176,w132,w377]),(1,[w14,w261,w329,w132,w377]),(1,[w163,w14,w30,w307,w412]),(1,[w163,w30,w132,w119,w387]),(1,[w163,w261,w132,w51,w83]),(1,[w163,w261,w132,w97,w379]),(1,[w163,w261,w132,w377,w379]),(1,[w163,w261,w407,w132,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_0 : b5_41_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_41_1 : List State := [(1,[w163,w351,w14,w261,w150]),(1,[w163,w351,w167,w132,w236]),(1,[w163,w351,w261,w132,w200]),(1,[w163,w351,w261,w152,w86]),(1,[w163,w351,w361,w132,w310]),(1,[w163,w351,w361,w329,w132]),(1,[w163,w361,w261,w132,w391]),(1,[w166,w351,w30,w132,w307]),(1,[w248,w163,w14,w361,w154]),(1,[w248,w163,w351,w14,w313])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_1 : b5_41_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_41_2 : List State := [(1,[w248,w351,w14,w191,w132]),(1,[w248,w351,w14,w307,w224]),(1,[w248,w351,w14,w307,w344]),(1,[w248,w351,w167,w30,w298]),(1,[w248,w351,w167,w30,w343]),(1,[w248,w351,w176,w132,w384]),(1,[w248,w354,w30,w132,w320]),(1,[w248,w357,w14,w176,w132]),(1,[w249,w163,w351,w30,w152]),(1,[w249,w326,w351,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_2 : b5_41_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_41_3 : List State := [(1,[w326,w14,w361,w261,w132]),(1,[w326,w351,w261,w132,w86]),(1,[w329,w264,w132,w49,w81]),(1,[w351,w176,w132,w117,w119]),(1,[w351,w329,w179,w132,w107]),(1,[w404,w393,w14,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_3 : b5_41_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_42_0 : List State := [(1,[w14,w261,w407,w132,w117]),(1,[w14,w261,w407,w132,w221]),(1,[w14,w264,w132,w377,w107]),(1,[w163,w30,w307,w391,w86]),(1,[w163,w351,w14,w132,w116]),(1,[w163,w351,w14,w261,w216]),(1,[w163,w351,w14,w261,w340]),(1,[w163,w351,w261,w36,w146]),(1,[w163,w351,w261,w264,w337]),(1,[w163,w404,w14,w30,w343])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_0 : b5_42_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_42_1 : List State := [(1,[w248,w163,w30,w132,w378]),(1,[w248,w163,w404,w14,w154]),(1,[w248,w164,w351,w30,w337]),(1,[w248,w351,w24,w176,w132]),(1,[w248,w351,w167,w132,w315]),(1,[w248,w351,w176,w132,w430]),(1,[w248,w403,w14,w176,w132]),(1,[w248,w404,w176,w132,w428]),(1,[w249,w163,w351,w30,w132]),(1,[w249,w163,w351,w132,w424])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_1 : b5_42_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_42_2 : List State := [(1,[w249,w163,w351,w261,w132]),(1,[w326,w14,w176,w132,w91]),(1,[w351,w176,w36,w132,w117]),(1,[w407,w264,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_2 : b5_42_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_43_0 : List State := [(0,[w14,w30,w391,w184,w81,w117]),(0,[w163,w351,w14,w132,w120,w86]),(1,[w3,w163,w404,w30,w117]),(1,[w14,w246,w132,w95,w382]),(1,[w14,w261,w132,w377,w110]),(1,[w14,w261,w132,w377,w295]),(1,[w19,w351,w252,w132,w117]),(1,[w163,w167,w261,w368,w132]),(1,[w163,w252,w361,w30,w307]),(1,[w163,w261,w132,w135,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_0 : b5_43_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_43_1 : List State := [(1,[w163,w261,w368,w132,w86]),(1,[w163,w326,w361,w36,w132]),(1,[w163,w351,w47,w261,w132]),(1,[w163,w351,w252,w269,w152]),(1,[w163,w351,w261,w132,w296]),(1,[w163,w351,w329,w132,w86]),(1,[w163,w351,w361,w261,w221]),(1,[w163,w361,w261,w132,w97]),(1,[w163,w361,w261,w132,w377]),(1,[w163,w404,w30,w117,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_1 : b5_43_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_43_2 : List State := [(1,[w163,w404,w361,w30,w307]),(1,[w248,w14,w132,w140,w387]),(1,[w248,w14,w176,w307,w91]),(1,[w248,w163,w140,w377,w109]),(1,[w248,w176,w132,w109,w384]),(1,[w248,w351,w14,w132,w417]),(1,[w248,w351,w14,w176,w145]),(1,[w248,w351,w14,w224,w135]),(1,[w248,w351,w167,w176,w117]),(1,[w248,w351,w167,w176,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_2 : b5_43_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_43_3 : List State := [(1,[w248,w351,w167,w396,w132]),(1,[w248,w361,w368,w132,w320]),(1,[w248,w404,w176,w132,w109]),(1,[w252,w30,w95,w206,w382]),(1,[w261,w132,w49,w81,w418]),(1,[w326,w14,w176,w132,w382]),(1,[w326,w351,w14,w30,w225]),(1,[w326,w351,w30,w264,w132]),(1,[w326,w351,w252,w368,w132]),(1,[w326,w351,w261,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_3 : b5_43_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_43_4 : List State := [(1,[w351,w14,w261,w132,w76]),(1,[w351,w176,w329,w132,w97]),(1,[w404,w176,w132,w269,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_4 : b5_43_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_44_0 : List State := [(1,[w124,w248,w14,w176,w391]),(1,[w163,w14,w368,w132,w236]),(1,[w163,w14,w406,w30,w117]),(1,[w163,w30,w391,w117,w86]),(1,[w163,w351,w14,w261,w143]),(1,[w163,w352,w14,w261,w132]),(1,[w163,w404,w14,w132,w286]),(1,[w163,w404,w14,w176,w117]),(1,[w248,w14,w176,w372,w132]),(1,[w248,w163,w126,w30,w391])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_0 : b5_44_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_44_1 : List State := [(1,[w248,w163,w356,w30,w132]),(1,[w248,w176,w132,w86,w91]),(1,[w248,w351,w14,w178,w132]),(1,[w248,w351,w44,w176,w132]),(1,[w248,w351,w176,w132,w207]),(1,[w248,w351,w176,w132,w209]),(1,[w248,w351,w176,w132,w286]),(1,[w248,w351,w396,w179,w132]),(1,[w248,w360,w30,w132,w320]),(1,[w248,w404,w14,w176,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_1 : b5_44_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_44_2 : List State := [(1,[w261,w132,w95,w382,w428]),(1,[w326,w351,w14,w225,w81]),(1,[w326,w351,w30,w36,w221]),(1,[w351,w14,w30,w132,w210]),(1,[w351,w14,w176,w117,w337]),(1,[w351,w14,w261,w156,w117]),(1,[w404,w14,w30,w307,w343]),(1,[w404,w14,w176,w307,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_2 : b5_44_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_45_0 : List State := [(1,[w3,w248,w176,w132,w91]),(1,[w14,w261,w132,w377,w347]),(1,[w14,w361,w261,w132,w320]),(1,[w30,w132,w196,w107,w86]),(1,[w163,w14,w132,w86,w236]),(1,[w163,w261,w132,w377,w428]),(1,[w163,w261,w368,w264,w132]),(1,[w163,w351,w30,w132,w240]),(1,[w163,w351,w261,w36,w152]),(1,[w163,w351,w329,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_0 : b5_45_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_45_1 : List State := [(1,[w163,w368,w36,w132,w241]),(1,[w163,w404,w167,w261,w132]),(1,[w163,w407,w264,w132,w107]),(1,[w230,w14,w176,w132,w241]),(1,[w248,w14,w361,w329,w132]),(1,[w248,w30,w221,w135,w86]),(1,[w248,w163,w354,w30,w135]),(1,[w248,w163,w368,w36,w337]),(1,[w248,w176,w368,w36,w132]),(1,[w248,w351,w14,w176,w339])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_1 : b5_45_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_45_2 : List State := [(1,[w248,w351,w176,w132,w290]),(1,[w248,w351,w406,w176,w132]),(1,[w248,w361,w176,w132,w428]),(1,[w249,w30,w132,w377,w107]),(1,[w261,w132,w95,w382,w109]),(1,[w303,w351,w14,w176,w132]),(1,[w322,w351,w14,w261,w132]),(1,[w326,w252,w30,w132,w86]),(1,[w326,w252,w406,w30,w132]),(1,[w326,w351,w14,w246,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_2 : b5_45_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_45_3 : List State := [(1,[w326,w351,w252,w30,w146]),(1,[w351,w167,w30,w307,w221]),(1,[w351,w252,w329,w132,w107]),(1,[w351,w261,w132,w86,w320]),(1,[w351,w393,w261,w132,w97]),(1,[w404,w14,w176,w307]),(1,[w404,w14,w176,w307,w81]),(1,[w404,w419,w14,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_3 : b5_45_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_46_0 : List State := [(1,[w7,w248,w351,w132,w224]),(1,[w10,w351,w30,w307,w221]),(1,[w125,w163,w351,w261,w132]),(1,[w159,w361,w30,w132,w117]),(1,[w163,w14,w132,w270,w285]),(1,[w163,w14,w261,w132,w379]),(1,[w163,w14,w261,w407,w221]),(1,[w163,w261,w132,w377,w109]),(1,[w163,w361,w261,w132,w83]),(1,[w163,w404,w14,w30,w212])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_0 : b5_46_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_46_1 : List State := [(1,[w164,w351,w261,w132,w107]),(1,[w197,w351,w14,w261,w132]),(1,[w248,w10,w351,w176,w307]),(1,[w248,w14,w132,w224,w91]),(1,[w248,w30,w36,w132,w387]),(1,[w248,w159,w361,w176,w132]),(1,[w248,w167,w176,w132,w377]),(1,[w248,w351,w176,w36,w337]),(1,[w248,w361,w176,w132,w109]),(1,[w248,w393,w361,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_1 : b5_46_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_46_2 : List State := [(1,[w249,w351,w393,w30,w132]),(1,[w271,w351,w176,w132,w49]),(1,[w351,w14,w176,w307,w289]),(1,[w351,w14,w258,w132,w320]),(1,[w351,w30,w307,w221,w86]),(1,[w351,w167,w30,w132,w343]),(1,[w351,w167,w329,w132,w95]),(1,[w351,w176,w132,w269,w284]),(1,[w351,w176,w132,w307,w428]),(1,[w351,w261,w176,w132,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_2 : b5_46_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_46_3 : List State := [(1,[w351,w261,w329,w132,w428]),(1,[w351,w328,w179,w95,w107]),(1,[w404,w14,w30,w206,w117]),(1,[w404,w167,w261,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_3 : b5_46_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_47_0 : List State := [(1,[w14,w261,w132,w377,w117]),(1,[w14,w261,w132,w382,w387]),(1,[w14,w261,w132,w411,w107]),(1,[w14,w261,w407,w420,w132]),(1,[w163,w252,w361,w30,w117]),(1,[w163,w351,w36,w132,w236]),(1,[w163,w351,w261,w337,w86]),(1,[w163,w351,w328,w30,w307]),(1,[w163,w354,w30,w132,w307]),(1,[w163,w361,w36,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_0 : b5_47_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_47_1 : List State := [(1,[w163,w404,w361,w30,w117]),(1,[w248,w30,w132,w377,w108]),(1,[w248,w163,w351,w132,w139]),(1,[w248,w163,w351,w132,w336]),(1,[w248,w163,w361,w132,w423]),(1,[w248,w176,w132,w428,w91]),(1,[w248,w351,w132,w181,w81]),(1,[w248,w351,w176,w132,w239]),(1,[w248,w351,w361,w132,w224]),(1,[w248,w351,w395,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_1 : b5_47_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_47_2 : List State := [(1,[w249,w351,w30,w176,w132]),(1,[w254,w351,w14,w176,w132]),(1,[w255,w163,w351,w14,w117]),(1,[w261,w132,w95,w382,w384]),(1,[w324,w163,w361,w30,w132]),(1,[w326,w351,w14,w49,w226]),(1,[w326,w351,w176,w132,w428]),(1,[w351,w11,w261,w132,w320]),(1,[w351,w14,w261,w155,w156]),(1,[w351,w14,w307,w221,w424])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_2 : b5_47_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_47_3 : List State := [(1,[w351,w30,w179,w132,w117]),(1,[w351,w167,w261,w289,w107]),(1,[w351,w167,w329,w132,w81]),(1,[w351,w176,w132,w307,w109]),(1,[w351,w252,w261,w132,w117]),(1,[w351,w252,w261,w132,w221]),(1,[w351,w261,w176,w132,w109]),(1,[w351,w261,w329,w132,w109]),(1,[w351,w261,w329,w331,w132]),(1,[w361,w30,w132,w196,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_3 : b5_47_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_47_4 : List State := [(1,[w404,w14,w176,w132,w284]),(1,[w406,w264,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_4 : b5_47_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_48_0 : List State := [(1,[w14,w329,w132,w49,w285]),(1,[w30,w391,w184,w81,w117]),(1,[w163,w14,w261,w221,w86]),(1,[w163,w252,w261,w132,w91]),(1,[w163,w326,w361,w368,w132]),(1,[w163,w351,w30,w117,w239]),(1,[w163,w351,w252,w261,w337]),(1,[w163,w351,w261,w131,w132]),(1,[w163,w351,w261,w132,w108]),(1,[w248,w14,w36,w132,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_0 : b5_48_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_48_1 : List State := [(1,[w248,w14,w176,w132,w115]),(1,[w248,w159,w176,w132,w86]),(1,[w248,w163,w406,w36,w132]),(1,[w248,w351,w14,w173,w132]),(1,[w248,w351,w14,w187,w132]),(1,[w248,w351,w14,w224,w337]),(1,[w248,w351,w36,w132,w315]),(1,[w248,w351,w176,w132,w431]),(1,[w248,w351,w176,w307,w428]),(1,[w248,w354,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_1 : b5_48_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_48_2 : List State := [(1,[w249,w163,w30,w132,w91]),(1,[w251,w163,w351,w30,w132]),(1,[w252,w30,w132,w117,w91]),(1,[w261,w132,w377,w379,w107]),(1,[w326,w351,w176,w132,w109]),(1,[w326,w351,w252,w30,w152]),(1,[w351,w14,w30,w221,w212]),(1,[w351,w14,w30,w298,w158]),(1,[w351,w14,w307,w221,w86]),(1,[w351,w14,w329,w132,w291])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_2 : b5_48_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_48_3 : List State := [(1,[w351,w167,w261,w95,w293]),(1,[w351,w167,w261,w132,w192]),(1,[w351,w176,w179,w132,w241]),(1,[w351,w261,w132,w428,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_3 : b5_48_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_49_0 : List State := [(0,[w163,w14,w30,w391,w117,w86]),(0,[w163,w351,w135,w95,w110,w86]),(1,[w3,w248,w351,w176,w337]),(1,[w3,w351,w176,w329,w132]),(1,[w14,w30,w132,w107,w283]),(1,[w14,w176,w132,w307,w91]),(1,[w14,w261,w176,w132,w91]),(1,[w14,w261,w329,w132,w91]),(1,[w159,w30,w132,w117,w86]),(1,[w163,w14,w261,w132,w102])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_0 : b5_49_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_49_1 : List State := [(1,[w163,w14,w261,w132,w287]),(1,[w163,w14,w261,w371,w132]),(1,[w163,w252,w261,w132,w382]),(1,[w163,w261,w132,w391,w86]),(1,[w163,w351,w261,w146,w86]),(1,[w163,w351,w264,w132,w236]),(1,[w163,w351,w328,w329,w132]),(1,[w163,w361,w368,w132,w307]),(1,[w215,w326,w14,w30,w221]),(1,[w243,w14,w30,w132,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_1 : b5_49_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_49_2 : List State := [(1,[w243,w351,w14,w329,w132]),(1,[w248,w14,w176,w364,w132]),(1,[w248,w163,w351,w132,w60]),(1,[w248,w252,w406,w176,w132]),(1,[w248,w351,w14,w323,w132]),(1,[w248,w351,w21,w176,w132]),(1,[w248,w351,w176,w307,w109]),(1,[w248,w404,w406,w176,w132]),(1,[w249,w163,w30,w132,w382]),(1,[w252,w30,w199,w377,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_2 : b5_49_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_49_3 : List State := [(1,[w326,w14,w261,w132,w377]),(1,[w326,w351,w14,w176,w337]),(1,[w326,w351,w30,w179,w132]),(1,[w326,w351,w252,w132,w424]),(1,[w326,w351,w252,w261,w132]),(1,[w351,w14,w179,w132,w117]),(1,[w351,w14,w261,w221,w320]),(1,[w351,w167,w30,w293,w117]),(1,[w351,w176,w132,w97,w117]),(1,[w351,w252,w30,w132,w120])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_3 : b5_49_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_49_4 : List State := [(1,[w351,w252,w176,w95,w206]),(1,[w351,w261,w132,w109,w117]),(1,[w404,w14,w30,w307,w320]),(1,[w404,w14,w167,w30,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_4 : b5_49_4.all (holds 12 4 prev4) = true := by decide +kernel
def b5_50_0 : List State := [(1,[w3,w261,w132,w95,w382]),(1,[w14,w30,w132,w228,w107]),(1,[w14,w252,w30,w132,w387]),(1,[w14,w261,w176,w132,w382]),(1,[w14,w261,w329,w132,w382]),(1,[w30,w132,w95,w382,w207]),(1,[w163,w252,w30,w307,w377]),(1,[w163,w261,w132,w109,w91]),(1,[w163,w351,w14,w325,w132]),(1,[w163,w351,w261,w40,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_0 : b5_50_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_50_1 : List State := [(1,[w163,w351,w261,w132,w346]),(1,[w163,w351,w261,w337,w338]),(1,[w163,w404,w30,w307,w97]),(1,[w163,w404,w261,w36,w132]),(1,[w167,w30,w132,w377,w117]),(1,[w215,w163,w14,w261,w221]),(1,[w248,w30,w95,w382,w207]),(1,[w248,w163,w354,w30,w337]),(1,[w248,w175,w351,w14,w132]),(1,[w248,w351,w18,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_1 : b5_50_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_50_2 : List State := [(1,[w248,w354,w176,w132,w49]),(1,[w261,w132,w377,w107,w86]),(1,[w326,w30,w216,w49,w81]),(1,[w326,w351,w14,w30,w301]),(1,[w326,w351,w14,w261,w146]),(1,[w326,w351,w167,w30,w343]),(1,[w326,w351,w252,w132,w86]),(1,[w351,w14,w132,w343,w224]),(1,[w351,w14,w261,w176,w146]),(1,[w351,w167,w30,w155,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_2 : b5_50_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_50_3 : List State := [(1,[w351,w176,w132,w109,w241]),(1,[w351,w329,w132,w49,w192]),(1,[w351,w329,w264,w132]),(1,[w351,w361,w261,w132,w117]),(1,[w351,w361,w261,w132,w221]),(1,[w351,w393,w167,w261,w132]),(1,[w361,w264,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_3 : b5_50_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_51_0 : List State := [(0,[w163,w14,w391,w95,w110,w86]),(1,[w10,w163,w404,w30,w307]),(1,[w14,w30,w307,w289,w382]),(1,[w163,w14,w132,w310,w377]),(1,[w163,w14,w329,w132,w377]),(1,[w163,w351,w328,w30,w117]),(1,[w163,w351,w329,w179,w132]),(1,[w163,w354,w30,w132,w117]),(1,[w163,w361,w30,w307,w391]),(1,[w163,w361,w261,w132,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_0 : b5_51_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_51_1 : List State := [(1,[w167,w261,w132,w95,w382]),(1,[w248,w14,w176,w132,w89]),(1,[w248,w66,w30,w132,w86]),(1,[w248,w163,w14,w154,w89]),(1,[w248,w163,w30,w132,w383]),(1,[w248,w170,w351,w14,w132]),(1,[w248,w351,w27,w176,w132]),(1,[w248,w351,w130,w176,w81]),(1,[w248,w351,w132,w224,w428]),(1,[w248,w351,w167,w146,w192])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_1 : b5_51_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_51_2 : List State := [(1,[w248,w351,w176,w86,w154]),(1,[w248,w361,w30,w221,w135]),(1,[w248,w393,w361,w368,w132]),(1,[w252,w30,w135,w377,w107]),(1,[w260,w163,w351,w14,w337]),(1,[w326,w351,w30,w307,w86]),(1,[w326,w351,w160,w30,w132]),(1,[w351,w14,w261,w221,w156]),(1,[w351,w14,w307,w140,w221]),(1,[w351,w14,w307,w310,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_2 : b5_51_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_51_3 : List State := [(1,[w351,w30,w132,w117,w299]),(1,[w351,w167,w132,w98,w110]),(1,[w351,w167,w261,w132,w320]),(1,[w351,w167,w368,w132,w117]),(1,[w354,w176,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_3 : b5_51_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_52_0 : List State := [(1,[w6,w163,w361,w261,w132]),(1,[w14,w30,w132,w95,w232]),(1,[w66,w261,w132,w49,w81]),(1,[w163,w14,w261,w132,w103]),(1,[w163,w14,w407,w132,w270]),(1,[w163,w167,w261,w407,w132]),(1,[w163,w351,w407,w264,w132]),(1,[w163,w361,w261,w132,w382]),(1,[w163,w404,w14,w269,w152]),(1,[w163,w404,w252,w30,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_0 : b5_52_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_52_1 : List State := [(1,[w248,w14,w396,w132,w91]),(1,[w248,w163,w30,w133,w86]),(1,[w248,w163,w132,w423,w88]),(1,[w248,w351,w14,w136,w117]),(1,[w248,w351,w132,w224,w109]),(1,[w326,w14,w361,w30,w307]),(1,[w326,w351,w252,w264,w132]),(1,[w351,w252,w30,w132,w158]),(1,[w351,w252,w176,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_1 : b5_52_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_53_0 : List State := [(0,[w163,w351,w135,w49,w81,w120]),(0,[w351,w14,w30,w132,w117,w194]),(1,[w14,w261,w132,w107,w80]),(1,[w66,w351,w14,w261,w132]),(1,[w163,w14,w261,w132,w384]),(1,[w163,w263,w132,w49,w81]),(1,[w163,w361,w261,w36,w132]),(1,[w163,w361,w368,w132,w117]),(1,[w163,w363,w14,w261,w132]),(1,[w164,w351,w30,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_0 : b5_53_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_53_1 : List State := [(1,[w248,w30,w132,w97,w387]),(1,[w248,w30,w377,w107,w338]),(1,[w248,w163,w36,w132,w89]),(1,[w248,w163,w406,w368,w132]),(1,[w248,w163,w407,w264,w132]),(1,[w248,w351,w176,w132,w349]),(1,[w248,w351,w252,w329,w132]),(1,[w248,w361,w176,w132,w374]),(1,[w249,w163,w351,w30,w307]),(1,[w252,w30,w132,w382,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_1 : b5_53_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_53_2 : List State := [(1,[w326,w14,w30,w132,w288]),(1,[w326,w351,w14,w261,w152]),(1,[w326,w404,w252,w30,w132]),(1,[w351,w8,w176,w132,w241]),(1,[w351,w14,w176,w132,w157]),(1,[w351,w14,w176,w265,w132]),(1,[w351,w14,w261,w176,w152]),(1,[w351,w14,w261,w199,w155]),(1,[w351,w14,w329,w132,w185]),(1,[w351,w14,w329,w132,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_2 : b5_53_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_53_3 : List State := [(1,[w351,w176,w132,w95,w108]),(1,[w351,w176,w329,w36,w132]),(1,[w351,w252,w176,w199,w107]),(1,[w351,w261,w132,w117,w86]),(1,[w351,w261,w132,w221,w86]),(1,[w351,w404,w14,w176,w307]),(1,[w361,w176,w391,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_3 : b5_53_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_54_0 : List State := [(1,[w14,w361,w176,w329,w132]),(1,[w125,w248,w351,w176,w132]),(1,[w163,w261,w36,w132,w377]),(1,[w163,w351,w14,w132,w238]),(1,[w163,w351,w14,w261,w137]),(1,[w163,w351,w132,w97,w236]),(1,[w163,w351,w167,w132,w310]),(1,[w163,w351,w167,w329,w132]),(1,[w163,w351,w264,w132,w285]),(1,[w163,w357,w14,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_0 : b5_54_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_54_1 : List State := [(1,[w174,w351,w14,w261,w132]),(1,[w248,w164,w351,w368,w132]),(1,[w248,w167,w176,w132,w91]),(1,[w248,w345,w14,w176,w132]),(1,[w248,w351,w14,w176,w301]),(1,[w248,w351,w16,w176,w132]),(1,[w248,w351,w30,w117,w338]),(1,[w248,w351,w30,w221,w338]),(1,[w248,w351,w176,w49,w340]),(1,[w248,w351,w329,w132,w97])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_1 : b5_54_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_54_2 : List State := [(1,[w248,w351,w354,w176,w132]),(1,[w248,w373,w14,w176,w132]),(1,[w326,w14,w361,w176,w132]),(1,[w326,w351,w14,w36,w307]),(1,[w326,w351,w14,w132,w236]),(1,[w326,w351,w30,w132,w294]),(1,[w351,w14,w132,w117,w236]),(1,[w351,w14,w132,w221,w236]),(1,[w351,w14,w261,w221,w135]),(1,[w351,w14,w261,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_2 : b5_54_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_54_3 : List State := [(1,[w351,w14,w329,w132,w295]),(1,[w351,w14,w329,w132,w307]),(1,[w351,w167,w30,w221,w117]),(1,[w351,w329,w179,w132,w95]),(1,[w404,w252,w176,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_3 : b5_54_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_55_0 : List State := [(0,[w163,w14,w391,w49,w81,w120]),(1,[w14,w246,w132,w377,w107]),(1,[w163,w252,w261,w368,w132]),(1,[w163,w351,w24,w261,w132]),(1,[w163,w351,w257,w30,w132]),(1,[w163,w351,w261,w22,w132]),(1,[w163,w351,w261,w221,w97]),(1,[w163,w403,w14,w261,w132]),(1,[w248,w167,w176,w132,w382]),(1,[w248,w176,w132,w97,w379])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_0 : b5_55_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_55_1 : List State := [(1,[w248,w351,w14,w396,w337]),(1,[w248,w351,w132,w97,w315]),(1,[w248,w351,w160,w176,w132]),(1,[w248,w351,w176,w177,w132]),(1,[w249,w163,w30,w368,w132]),(1,[w249,w163,w351,w132,w140]),(1,[w249,w163,w351,w176,w132]),(1,[w261,w264,w132,w95,w382]),(1,[w351,w14,w261,w206,w156]),(1,[w351,w176,w132,w117,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_1 : b5_55_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_55_2 : List State := [(1,[w351,w252,w30,w199,w117]),(1,[w351,w252,w176,w307,w107]),(1,[w351,w328,w176,w95,w107]),(1,[w351,w329,w179,w132,w81]),(1,[w351,w361,w176,w132,w241]),(1,[w351,w393,w261,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_2 : b5_55_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_56_0 : List State := [(1,[w14,w30,w307,w95,w412]),(1,[w14,w132,w95,w382,w236]),(1,[w14,w261,w176,w368,w132]),(1,[w14,w261,w329,w368,w132]),(1,[w66,w14,w261,w132,w91]),(1,[w163,w14,w261,w132,w79]),(1,[w163,w14,w261,w132,w286]),(1,[w163,w261,w264,w132,w377]),(1,[w163,w261,w407,w132,w97]),(1,[w163,w351,w14,w310,w135])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_0 : b5_56_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_56_1 : List State := [(1,[w163,w351,w167,w261,w221]),(1,[w163,w351,w261,w132,w433]),(1,[w163,w404,w167,w30,w307]),(1,[w215,w14,w30,w132,w117]),(1,[w215,w14,w261,w132,w221]),(1,[w248,w14,w361,w176,w307]),(1,[w248,w30,w132,w96,w382]),(1,[w248,w163,w351,w127,w368]),(1,[w248,w163,w355,w30,w132]),(1,[w248,w163,w361,w140,w391])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_1 : b5_56_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_56_2 : List State := [(1,[w248,w164,w351,w30,w146]),(1,[w248,w348,w14,w176,w132]),(1,[w248,w351,w361,w176,w337]),(1,[w326,w14,w361,w30,w221]),(1,[w326,w351,w252,w49,w152]),(1,[w351,w167,w328,w30,w117]),(1,[w351,w329,w179,w132]),(1,[w404,w252,w30,w132,w117]),(1,[w404,w252,w30,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_2 : b5_56_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_57_0 : List State := [(1,[w3,w163,w261,w132,w377]),(1,[w14,w30,w289,w155,w382]),(1,[w14,w261,w132,w95,w387]),(1,[w163,w264,w132,w49,w285]),(1,[w163,w351,w14,w132,w344]),(1,[w163,w351,w30,w290,w117]),(1,[w163,w351,w44,w261,w132]),(1,[w163,w404,w14,w261,w337]),(1,[w163,w405,w30,w95,w107]),(1,[w163,w407,w132,w49,w285])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_0 : b5_57_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_57_1 : List State := [(1,[w170,w351,w14,w132,w117]),(1,[w248,w163,w14,w30,w123]),(1,[w248,w215,w14,w176,w132]),(1,[w248,w351,w14,w176,w151]),(1,[w248,w351,w30,w188,w132]),(1,[w248,w351,w176,w132,w114]),(1,[w248,w351,w396,w132,w428]),(1,[w248,w361,w30,w132,w418]),(1,[w248,w367,w14,w176,w132]),(1,[w248,w404,w252,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_1 : b5_57_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_57_2 : List State := [(1,[w249,w163,w351,w30,w117]),(1,[w249,w163,w351,w30,w221]),(1,[w326,w14,w261,w132,w91]),(1,[w326,w351,w14,w146,w284]),(1,[w326,w351,w14,w264,w132]),(1,[w326,w351,w30,w132,w318]),(1,[w351,w14,w30,w212,w158]),(1,[w351,w167,w30,w135,w117]),(1,[w351,w252,w30,w307,w117]),(1,[w351,w252,w30,w307,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_2 : b5_57_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_57_3 : List State := [(1,[w351,w329,w264,w132,w107]),(1,[w404,w14,w30,w117,w212])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_3 : b5_57_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_58_0 : List State := [(0,[w14,w30,w391,w49,w192,w117]),(1,[w3,w326,w351,w261,w132]),(1,[w14,w30,w307,w377,w156]),(1,[w14,w176,w132,w117,w91]),(1,[w14,w261,w132,w199,w377]),(1,[w14,w261,w132,w289,w382]),(1,[w14,w261,w377,w107,w156]),(1,[w14,w261,w407,w132,w320]),(1,[w163,w14,w30,w412,w117]),(1,[w163,w14,w261,w132,w385])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_0 : b5_58_0.all (holds 12 4 prev4) = true := by decide +kernel
def b5_58_1 : List State := [(1,[w163,w14,w361,w132,w236]),(1,[w163,w252,w30,w307,w91]),(1,[w163,w261,w36,w370,w132]),(1,[w163,w351,w14,w261,w339]),(1,[w163,w351,w406,w261,w132]),(1,[w163,w361,w261,w132,w135]),(1,[w163,w361,w261,w368,w132]),(1,[w163,w407,w264,w132,w95]),(1,[w217,w351,w14,w261,w132]),(1,[w248,w14,w30,w132,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_1 : b5_58_1.all (holds 12 4 prev4) = true := by decide +kernel
def b5_58_2 : List State := [(1,[w248,w14,w261,w132,w387]),(1,[w248,w163,w34,w132,w86]),(1,[w248,w163,w146,w421,w83]),(1,[w248,w164,w30,w132,w377]),(1,[w248,w167,w30,w377,w117]),(1,[w248,w351,w14,w176,w132]),(1,[w248,w351,w14,w329,w132]),(1,[w248,w351,w30,w132,w220]),(1,[w248,w351,w176,w109,w337]),(1,[w248,w351,w176,w132,w432])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_2 : b5_58_2.all (holds 12 4 prev4) = true := by decide +kernel
def b5_58_3 : List State := [(1,[w248,w351,w176,w370,w132]),(1,[w248,w351,w396,w132,w109]),(1,[w248,w368,w36,w132,w117]),(1,[w248,w368,w36,w132,w221]),(1,[w248,w404,w176,w132,w97]),(1,[w252,w30,w132,w117,w387]),(1,[w326,w14,w261,w132,w382]),(1,[w326,w351,w14,w36,w221]),(1,[w326,w404,w14,w261,w132]),(1,[w351,w14,w30,w298,w212])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_3 : b5_58_3.all (holds 12 4 prev4) = true := by decide +kernel
def b5_58_4 : List State := [(1,[w351,w14,w132,w310,w117]),(1,[w351,w14,w132,w310,w221]),(1,[w351,w14,w329,w132,w221]),(1,[w351,w14,w329,w132,w270]),(1,[w351,w167,w30,w289,w293]),(1,[w351,w252,w30,w132,w343]),(1,[w351,w252,w329,w132,w95]),(1,[w404,w14,w30,w117,w320]),(1,[w404,w14,w176,w307,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_4 : b5_58_4.all (holds 12 4 prev4) = true := by decide +kernel
def table5 : List (List State) := [(b5_0_0 ++ b5_0_1 ++ b5_0_2 ++ b5_0_3 ++ b5_0_4),(b5_1_0 ++ b5_1_1 ++ b5_1_2 ++ b5_1_3),(b5_2_0 ++ b5_2_1 ++ b5_2_2),(b5_3_0 ++ b5_3_1 ++ b5_3_2 ++ b5_3_3 ++ b5_3_4),(b5_4_0 ++ b5_4_1 ++ b5_4_2 ++ b5_4_3 ++ b5_4_4),(b5_5_0 ++ b5_5_1 ++ b5_5_2 ++ b5_5_3),(b5_6_0 ++ b5_6_1 ++ b5_6_2 ++ b5_6_3),(b5_7_0 ++ b5_7_1 ++ b5_7_2),(b5_8_0 ++ b5_8_1 ++ b5_8_2 ++ b5_8_3 ++ b5_8_4),(b5_9_0 ++ b5_9_1 ++ b5_9_2 ++ b5_9_3 ++ b5_9_4),(b5_10_0 ++ b5_10_1 ++ b5_10_2 ++ b5_10_3 ++ b5_10_4),(b5_11_0 ++ b5_11_1 ++ b5_11_2),(b5_12_0 ++ b5_12_1 ++ b5_12_2 ++ b5_12_3),(b5_13_0 ++ b5_13_1 ++ b5_13_2 ++ b5_13_3),(b5_14_0 ++ b5_14_1 ++ b5_14_2 ++ b5_14_3 ++ b5_14_4),(b5_15_0 ++ b5_15_1 ++ b5_15_2 ++ b5_15_3),(b5_16_0 ++ b5_16_1 ++ b5_16_2 ++ b5_16_3),(b5_17_0 ++ b5_17_1 ++ b5_17_2),(b5_18_0 ++ b5_18_1 ++ b5_18_2 ++ b5_18_3 ++ b5_18_4),(b5_19_0 ++ b5_19_1 ++ b5_19_2 ++ b5_19_3 ++ b5_19_4),(b5_20_0 ++ b5_20_1 ++ b5_20_2),(b5_21_0 ++ b5_21_1 ++ b5_21_2 ++ b5_21_3 ++ b5_21_4),(b5_22_0 ++ b5_22_1 ++ b5_22_2 ++ b5_22_3),(b5_23_0 ++ b5_23_1 ++ b5_23_2 ++ b5_23_3 ++ b5_23_4),(b5_24_0 ++ b5_24_1 ++ b5_24_2 ++ b5_24_3 ++ b5_24_4),(b5_25_0 ++ b5_25_1 ++ b5_25_2 ++ b5_25_3 ++ b5_25_4),(b5_26_0 ++ b5_26_1 ++ b5_26_2 ++ b5_26_3),(b5_27_0 ++ b5_27_1 ++ b5_27_2 ++ b5_27_3),(b5_28_0 ++ b5_28_1 ++ b5_28_2),(b5_29_0 ++ b5_29_1 ++ b5_29_2 ++ b5_29_3 ++ b5_29_4),(b5_30_0 ++ b5_30_1 ++ b5_30_2 ++ b5_30_3),(b5_31_0 ++ b5_31_1 ++ b5_31_2 ++ b5_31_3),(b5_32_0 ++ b5_32_1 ++ b5_32_2),(b5_33_0 ++ b5_33_1 ++ b5_33_2 ++ b5_33_3),(b5_34_0 ++ b5_34_1 ++ b5_34_2 ++ b5_34_3 ++ b5_34_4),(b5_35_0 ++ b5_35_1 ++ b5_35_2 ++ b5_35_3),(b5_36_0 ++ b5_36_1 ++ b5_36_2 ++ b5_36_3),(b5_37_0 ++ b5_37_1 ++ b5_37_2),(b5_38_0 ++ b5_38_1 ++ b5_38_2 ++ b5_38_3),(b5_39_0 ++ b5_39_1 ++ b5_39_2 ++ b5_39_3 ++ b5_39_4),(b5_40_0 ++ b5_40_1 ++ b5_40_2 ++ b5_40_3 ++ b5_40_4),(b5_41_0 ++ b5_41_1 ++ b5_41_2 ++ b5_41_3),(b5_42_0 ++ b5_42_1 ++ b5_42_2),(b5_43_0 ++ b5_43_1 ++ b5_43_2 ++ b5_43_3 ++ b5_43_4),(b5_44_0 ++ b5_44_1 ++ b5_44_2),(b5_45_0 ++ b5_45_1 ++ b5_45_2 ++ b5_45_3),(b5_46_0 ++ b5_46_1 ++ b5_46_2 ++ b5_46_3),(b5_47_0 ++ b5_47_1 ++ b5_47_2 ++ b5_47_3 ++ b5_47_4),(b5_48_0 ++ b5_48_1 ++ b5_48_2 ++ b5_48_3),(b5_49_0 ++ b5_49_1 ++ b5_49_2 ++ b5_49_3 ++ b5_49_4),(b5_50_0 ++ b5_50_1 ++ b5_50_2 ++ b5_50_3),(b5_51_0 ++ b5_51_1 ++ b5_51_2 ++ b5_51_3),(b5_52_0 ++ b5_52_1),(b5_53_0 ++ b5_53_1 ++ b5_53_2 ++ b5_53_3),(b5_54_0 ++ b5_54_1 ++ b5_54_2 ++ b5_54_3),(b5_55_0 ++ b5_55_1 ++ b5_55_2),(b5_56_0 ++ b5_56_1 ++ b5_56_2),(b5_57_0 ++ b5_57_1 ++ b5_57_2 ++ b5_57_3),(b5_58_0 ++ b5_58_1 ++ b5_58_2 ++ b5_58_3 ++ b5_58_4)]
def prev5 := atBucket table5
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid5 : table5.all (fun b => b.all (holds 12 4 prev4)) = true := by
  exact (consOK (joinOK (joinOK (joinOK (joinOK cb5_0_0 cb5_0_1) cb5_0_2) cb5_0_3) cb5_0_4) (consOK (joinOK (joinOK (joinOK cb5_1_0 cb5_1_1) cb5_1_2) cb5_1_3) (consOK (joinOK (joinOK cb5_2_0 cb5_2_1) cb5_2_2) (consOK (joinOK (joinOK (joinOK (joinOK cb5_3_0 cb5_3_1) cb5_3_2) cb5_3_3) cb5_3_4) (consOK (joinOK (joinOK (joinOK (joinOK cb5_4_0 cb5_4_1) cb5_4_2) cb5_4_3) cb5_4_4) (consOK (joinOK (joinOK (joinOK cb5_5_0 cb5_5_1) cb5_5_2) cb5_5_3) (consOK (joinOK (joinOK (joinOK cb5_6_0 cb5_6_1) cb5_6_2) cb5_6_3) (consOK (joinOK (joinOK cb5_7_0 cb5_7_1) cb5_7_2) (consOK (joinOK (joinOK (joinOK (joinOK cb5_8_0 cb5_8_1) cb5_8_2) cb5_8_3) cb5_8_4) (consOK (joinOK (joinOK (joinOK (joinOK cb5_9_0 cb5_9_1) cb5_9_2) cb5_9_3) cb5_9_4) (consOK (joinOK (joinOK (joinOK (joinOK cb5_10_0 cb5_10_1) cb5_10_2) cb5_10_3) cb5_10_4) (consOK (joinOK (joinOK cb5_11_0 cb5_11_1) cb5_11_2) (consOK (joinOK (joinOK (joinOK cb5_12_0 cb5_12_1) cb5_12_2) cb5_12_3) (consOK (joinOK (joinOK (joinOK cb5_13_0 cb5_13_1) cb5_13_2) cb5_13_3) (consOK (joinOK (joinOK (joinOK (joinOK cb5_14_0 cb5_14_1) cb5_14_2) cb5_14_3) cb5_14_4) (consOK (joinOK (joinOK (joinOK cb5_15_0 cb5_15_1) cb5_15_2) cb5_15_3) (consOK (joinOK (joinOK (joinOK cb5_16_0 cb5_16_1) cb5_16_2) cb5_16_3) (consOK (joinOK (joinOK cb5_17_0 cb5_17_1) cb5_17_2) (consOK (joinOK (joinOK (joinOK (joinOK cb5_18_0 cb5_18_1) cb5_18_2) cb5_18_3) cb5_18_4) (consOK (joinOK (joinOK (joinOK (joinOK cb5_19_0 cb5_19_1) cb5_19_2) cb5_19_3) cb5_19_4) (consOK (joinOK (joinOK cb5_20_0 cb5_20_1) cb5_20_2) (consOK (joinOK (joinOK (joinOK (joinOK cb5_21_0 cb5_21_1) cb5_21_2) cb5_21_3) cb5_21_4) (consOK (joinOK (joinOK (joinOK cb5_22_0 cb5_22_1) cb5_22_2) cb5_22_3) (consOK (joinOK (joinOK (joinOK (joinOK cb5_23_0 cb5_23_1) cb5_23_2) cb5_23_3) cb5_23_4) (consOK (joinOK (joinOK (joinOK (joinOK cb5_24_0 cb5_24_1) cb5_24_2) cb5_24_3) cb5_24_4) (consOK (joinOK (joinOK (joinOK (joinOK cb5_25_0 cb5_25_1) cb5_25_2) cb5_25_3) cb5_25_4) (consOK (joinOK (joinOK (joinOK cb5_26_0 cb5_26_1) cb5_26_2) cb5_26_3) (consOK (joinOK (joinOK (joinOK cb5_27_0 cb5_27_1) cb5_27_2) cb5_27_3) (consOK (joinOK (joinOK cb5_28_0 cb5_28_1) cb5_28_2) (consOK (joinOK (joinOK (joinOK (joinOK cb5_29_0 cb5_29_1) cb5_29_2) cb5_29_3) cb5_29_4) (consOK (joinOK (joinOK (joinOK cb5_30_0 cb5_30_1) cb5_30_2) cb5_30_3) (consOK (joinOK (joinOK (joinOK cb5_31_0 cb5_31_1) cb5_31_2) cb5_31_3) (consOK (joinOK (joinOK cb5_32_0 cb5_32_1) cb5_32_2) (consOK (joinOK (joinOK (joinOK cb5_33_0 cb5_33_1) cb5_33_2) cb5_33_3) (consOK (joinOK (joinOK (joinOK (joinOK cb5_34_0 cb5_34_1) cb5_34_2) cb5_34_3) cb5_34_4) (consOK (joinOK (joinOK (joinOK cb5_35_0 cb5_35_1) cb5_35_2) cb5_35_3) (consOK (joinOK (joinOK (joinOK cb5_36_0 cb5_36_1) cb5_36_2) cb5_36_3) (consOK (joinOK (joinOK cb5_37_0 cb5_37_1) cb5_37_2) (consOK (joinOK (joinOK (joinOK cb5_38_0 cb5_38_1) cb5_38_2) cb5_38_3) (consOK (joinOK (joinOK (joinOK (joinOK cb5_39_0 cb5_39_1) cb5_39_2) cb5_39_3) cb5_39_4) (consOK (joinOK (joinOK (joinOK (joinOK cb5_40_0 cb5_40_1) cb5_40_2) cb5_40_3) cb5_40_4) (consOK (joinOK (joinOK (joinOK cb5_41_0 cb5_41_1) cb5_41_2) cb5_41_3) (consOK (joinOK (joinOK cb5_42_0 cb5_42_1) cb5_42_2) (consOK (joinOK (joinOK (joinOK (joinOK cb5_43_0 cb5_43_1) cb5_43_2) cb5_43_3) cb5_43_4) (consOK (joinOK (joinOK cb5_44_0 cb5_44_1) cb5_44_2) (consOK (joinOK (joinOK (joinOK cb5_45_0 cb5_45_1) cb5_45_2) cb5_45_3) (consOK (joinOK (joinOK (joinOK cb5_46_0 cb5_46_1) cb5_46_2) cb5_46_3) (consOK (joinOK (joinOK (joinOK (joinOK cb5_47_0 cb5_47_1) cb5_47_2) cb5_47_3) cb5_47_4) (consOK (joinOK (joinOK (joinOK cb5_48_0 cb5_48_1) cb5_48_2) cb5_48_3) (consOK (joinOK (joinOK (joinOK (joinOK cb5_49_0 cb5_49_1) cb5_49_2) cb5_49_3) cb5_49_4) (consOK (joinOK (joinOK (joinOK cb5_50_0 cb5_50_1) cb5_50_2) cb5_50_3) (consOK (joinOK (joinOK (joinOK cb5_51_0 cb5_51_1) cb5_51_2) cb5_51_3) (consOK (joinOK cb5_52_0 cb5_52_1) (consOK (joinOK (joinOK (joinOK cb5_53_0 cb5_53_1) cb5_53_2) cb5_53_3) (consOK (joinOK (joinOK (joinOK cb5_54_0 cb5_54_1) cb5_54_2) cb5_54_3) (consOK (joinOK (joinOK cb5_55_0 cb5_55_1) cb5_55_2) (consOK (joinOK (joinOK cb5_56_0 cb5_56_1) cb5_56_2) (consOK (joinOK (joinOK (joinOK cb5_57_0 cb5_57_1) cb5_57_2) cb5_57_3) (consOK (joinOK (joinOK (joinOK (joinOK cb5_58_0 cb5_58_1) cb5_58_2) cb5_58_3) cb5_58_4) rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done5 : ∀ t w, (t,w) ∈ prev5 (slot t w) → w.Nodup → refused 5 t w :=
  fun t w => certify (by decide) done4 (eachBucket _ _ valid5 (slot t w)) t w
def b6_0_0 : List State := [(0,[w163,w351,w135,w49,w98,w107,w81]),(1,[w3,w163,w351,w261,w132]),(1,[w17,w163,w351,w14,w261,w132]),(1,[w163,w14,w30,w132,w91,w241]),(1,[w163,w252,w30,w307,w49,w81]),(1,[w163,w351,w14,w132,w49,w236]),(1,[w163,w351,w14,w132,w310,w81]),(1,[w163,w351,w14,w261,w289,w107]),(1,[w163,w351,w14,w329,w132,w81]),(1,[w163,w351,w14,w368,w132,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_0 : b6_0_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_0_1 : List State := [(1,[w163,w351,w30,w265,w132,w81]),(1,[w163,w404,w30,w307,w49,w81]),(1,[w248,w14,w36,w132,w95,w382]),(1,[w248,w163,w252,w30,w368,w132]),(1,[w248,w163,w351,w14,w152,w86]),(1,[w248,w163,w351,w24,w30,w132]),(1,[w248,w163,w351,w30,w22,w132]),(1,[w248,w163,w351,w30,w221,w97]),(1,[w248,w163,w351,w132,w52,w84]),(1,[w248,w163,w351,w252,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_1 : b6_0_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_0_2 : List State := [(1,[w248,w163,w361,w368,w95,w107]),(1,[w248,w163,w403,w14,w30,w132]),(1,[w248,w167,w30,w95,w107,w91]),(1,[w248,w326,w351,w14,w132,w86]),(1,[w248,w351,w14,w30,w206,w156]),(1,[w248,w351,w14,w132,w117,w86]),(1,[w248,w351,w14,w132,w221,w86]),(1,[w248,w351,w30,w95,w107,w207]),(1,[w248,w351,w167,w140,w95,w107]),(1,[w248,w351,w176,w36,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_2 : b6_0_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_0_3 : List State := [(1,[w248,w351,w176,w179,w132,w81]),(1,[w248,w351,w393,w30,w36,w132]),(1,[w250,w163,w351,w14,w30,w132]),(1,[w252,w406,w30,w132,w95,w107]),(1,[w351,w14,w30,w221,w155,w107]),(1,[w351,w14,w246,w132,w95,w107]),(1,[w351,w176,w132,w95,w107,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_3 : b6_0_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_1_0 : List State := [(0,[w163,w14,w391,w49,w95,w110,w81]),(0,[w351,w14,w176,w132,w95,w107,w86]),(1,[w3,w163,w351,w261,w132,w49]),(1,[w14,w261,w132,w377,w107]),(1,[w163,w14,w30,w368,w132,w241]),(1,[w163,w14,w261,w49,w146,w81]),(1,[w163,w351,w14,w261,w95,w293]),(1,[w163,w351,w14,w261,w132,w192]),(1,[w163,w351,w252,w30,w132,w284]),(1,[w163,w351,w261,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_0 : b6_1_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_1_1 : List State := [(1,[w163,w404,w14,w30,w107,w117]),(1,[w248,w14,w30,w176,w368,w132]),(1,[w248,w14,w132,w95,w382,w424]),(1,[w248,w66,w14,w30,w132,w91]),(1,[w248,w163,w14,w30,w132,w79]),(1,[w248,w163,w14,w30,w132,w286]),(1,[w248,w163,w14,w36,w132,w377]),(1,[w248,w163,w132,w374,w51,w81]),(1,[w248,w163,w351,w14,w30,w145]),(1,[w248,w163,w351,w14,w30,w226])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_1 : b6_1_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_1_2 : List State := [(1,[w248,w163,w351,w14,w36,w146]),(1,[w248,w163,w351,w14,w140,w135]),(1,[w248,w163,w351,w30,w132,w433]),(1,[w248,w163,w351,w167,w30,w117]),(1,[w248,w163,w351,w167,w30,w221]),(1,[w248,w163,w351,w368,w370,w132]),(1,[w248,w163,w368,w132,w52,w81]),(1,[w248,w164,w351,w30,w132]),(1,[w248,w167,w30,w95,w107,w382]),(1,[w248,w215,w14,w30,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_2 : b6_1_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_1_3 : List State := [(1,[w248,w351,w14,w176,w132,w347]),(1,[w248,w351,w14,w176,w132,w374]),(1,[w326,w351,w14,w30,w132,w269]),(1,[w351,w14,w176,w132,w95,w206]),(1,[w351,w14,w176,w132,w95,w208]),(1,[w351,w14,w176,w329,w132,w95]),(1,[w351,w176,w132,w95,w107,w109]),(1,[w404,w14,w30,w95,w107,w206]),(2,[w248,w351,w176,w132,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_3 : b6_1_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_2_0 : List State := [(0,[w14,w30,w391,w184,w95,w107,w81]),(1,[w3,w163,w351,w14,w261,w132]),(1,[w14,w30,w132,w377,w107,w293]),(1,[w163,w14,w30,w132,w86,w241]),(1,[w163,w14,w30,w132,w117,w387]),(1,[w163,w351,w14,w30,w293,w117]),(1,[w163,w351,w14,w30,w307,w391]),(1,[w163,w351,w14,w261,w132,w91]),(1,[w163,w351,w30,w261,w36,w132]),(1,[w163,w351,w252,w261,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_0 : b6_2_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_2_1 : List State := [(1,[w163,w351,w261,w36,w132,w95]),(1,[w163,w351,w261,w132,w49,w84]),(1,[w163,w404,w14,w307,w49,w81]),(1,[w248,w14,w30,w132,w95,w387]),(1,[w248,w163,w14,w30,w152,w91]),(1,[w248,w163,w14,w361,w30,w152]),(1,[w248,w163,w351,w14,w30,w334]),(1,[w248,w163,w351,w14,w35,w132]),(1,[w248,w163,w351,w14,w132,w224]),(1,[w248,w163,w351,w30,w36,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_1 : b6_2_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_2_2 : List State := [(1,[w248,w163,w351,w44,w30,w132]),(1,[w248,w163,w351,w132,w86,w88]),(1,[w248,w163,w351,w252,w146,w81]),(1,[w248,w163,w404,w14,w30,w337]),(1,[w248,w326,w14,w30,w132,w91]),(1,[w248,w351,w176,w132,w109,w81]),(1,[w248,w351,w176,w307,w49,w81]),(1,[w351,w14,w30,w132,w289,w117]),(1,[w351,w14,w176,w95,w155,w107]),(1,[w351,w14,w176,w329,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_2 : b6_2_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_2_3 : List State := [(1,[w351,w252,w30,w132,w155,w107]),(2,[w248,w351,w176,w132,w109]),(2,[w351,w14,w176,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_3 : b6_2_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_3_0 : List State := [(1,[w26,w248,w351,w14,w176,w132]),(1,[w57,w163,w351,w261,w132,w49]),(1,[w159,w326,w30,w132,w49,w81]),(1,[w163,w14,w361,w30,w132,w117]),(1,[w163,w326,w351,w30,w36,w132]),(1,[w163,w351,w14,w30,w132,w212]),(1,[w163,w351,w14,w30,w155,w117]),(1,[w163,w351,w14,w261,w95,w337]),(1,[w163,w351,w14,w261,w132,w382]),(1,[w163,w351,w30,w132,w97,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_0 : b6_3_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_3_1 : List State := [(1,[w163,w351,w252,w132,w269,w81]),(1,[w163,w351,w261,w36,w132,w81]),(1,[w163,w351,w261,w132,w49,w285]),(1,[w163,w351,w404,w14,w261,w132]),(1,[w163,w361,w30,w135,w95,w107]),(1,[w163,w404,w14,w30,w81,w117]),(1,[w248,w14,w30,w132,w199,w377]),(1,[w248,w14,w30,w132,w289,w382]),(1,[w248,w14,w30,w377,w107,w156]),(1,[w248,w163,w14,w30,w95,w114])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_1 : b6_3_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_3_2 : List State := [(1,[w248,w163,w14,w30,w132,w385]),(1,[w248,w163,w14,w361,w132,w424]),(1,[w248,w163,w14,w361,w261,w132]),(1,[w248,w163,w30,w36,w370,w132]),(1,[w248,w163,w351,w14,w30,w339]),(1,[w248,w163,w351,w261,w132,w86]),(1,[w248,w163,w351,w406,w30,w132]),(1,[w248,w163,w361,w30,w132,w135]),(1,[w248,w163,w361,w30,w368,w132]),(1,[w248,w217,w351,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_2 : b6_3_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_3_3 : List State := [(1,[w248,w326,w14,w30,w132,w382]),(1,[w248,w326,w404,w14,w30,w132]),(1,[w248,w351,w14,w132,w140,w117]),(1,[w248,w351,w14,w132,w140,w221]),(1,[w248,w351,w14,w176,w132,w55]),(1,[w248,w351,w14,w176,w132,w117]),(1,[w248,w351,w14,w176,w132,w221]),(1,[w248,w351,w14,w396,w132,w49]),(1,[w248,w351,w176,w132,w374,w81]),(1,[w248,w351,w252,w176,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_3 : b6_3_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_3_4 : List State := [(1,[w248,w404,w14,w176,w132]),(1,[w252,w361,w30,w132,w95,w107]),(1,[w326,w351,w30,w132,w184,w81]),(1,[w351,w14,w30,w307,w95,w156]),(1,[w351,w14,w261,w132,w221,w49]),(2,[w248,w351,w14,w176,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_4 : b6_3_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_4_0 : List State := [(1,[w14,w261,w132,w95,w107,w86]),(1,[w14,w261,w368,w132,w95,w107]),(1,[w57,w163,w351,w14,w261,w132]),(1,[w159,w326,w351,w14,w30,w132]),(1,[w163,w351,w14,w132,w98,w110]),(1,[w163,w351,w14,w261,w36,w132]),(1,[w163,w351,w14,w261,w132,w320]),(1,[w163,w351,w14,w368,w132,w117]),(1,[w163,w351,w261,w264,w132,w95]),(1,[w163,w404,w14,w30,w132,w269])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_4_0 : b6_4_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_4_1 : List State := [(1,[w248,w14,w30,w132,w49,w387]),(1,[w248,w163,w14,w30,w132,w71]),(1,[w248,w163,w14,w132,w140,w91]),(1,[w248,w163,w14,w176,w132,w91]),(1,[w248,w163,w14,w361,w132,w86]),(1,[w248,w163,w30,w132,w374,w51]),(1,[w248,w163,w30,w132,w382,w86]),(1,[w248,w163,w36,w132,w49,w83]),(1,[w248,w163,w132,w49,w83,w84]),(1,[w248,w163,w351,w14,w36,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_4_1 : b6_4_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_4_2 : List State := [(1,[w248,w163,w351,w30,w97,w337]),(1,[w248,w163,w351,w30,w132,w61]),(1,[w248,w163,w351,w30,w132,w99]),(1,[w248,w163,w361,w30,w132,w51]),(1,[w248,w163,w368,w36,w132]),(1,[w248,w164,w351,w30,w132,w95]),(1,[w248,w351,w14,w30,w117,w337]),(1,[w248,w351,w14,w30,w221,w337]),(1,[w248,w351,w167,w49,w81,w117]),(1,[w248,w351,w176,w132,w49,w51])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_4_2 : b6_4_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_4_3 : List State := [(1,[w248,w351,w252,w176,w132,w81]),(1,[w249,w351,w30,w132,w95,w107]),(1,[w326,w351,w261,w132,w49,w81]),(1,[w351,w14,w176,w95,w107,w337]),(1,[w351,w393,w14,w261,w132,w49]),(2,[w163,w351,w167,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_4_3 : b6_4_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_5_0 : List State := [(1,[w3,w248,w351,w176,w132,w95]),(1,[w14,w261,w132,w377,w107,w81]),(1,[w14,w361,w176,w132,w95,w107]),(1,[w15,w163,w351,w14,w261,w132]),(1,[w163,w14,w261,w132,w270,w81]),(1,[w163,w14,w261,w221,w49,w81]),(1,[w163,w351,w14,w261,w49,w337]),(1,[w163,w351,w30,w95,w107,w338]),(1,[w163,w351,w167,w30,w132,w307]),(1,[w163,w351,w261,w264,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_0 : b6_5_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_5_1 : List State := [(1,[w163,w351,w361,w261,w132,w49]),(1,[w163,w351,w406,w30,w95,w107]),(1,[w248,w14,w261,w132,w377,w107]),(1,[w248,w159,w176,w132,w49,w81]),(1,[w248,w163,w14,w36,w370,w132]),(1,[w248,w163,w14,w132,w140,w382]),(1,[w248,w163,w14,w132,w382,w424]),(1,[w248,w163,w14,w176,w132,w382]),(1,[w248,w163,w30,w132,w51,w86]),(1,[w248,w163,w30,w377,w97,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_1 : b6_5_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_5_2 : List State := [(1,[w248,w163,w351,w14,w30,w225]),(1,[w248,w163,w351,w14,w337,w424]),(1,[w248,w163,w351,w30,w264,w132]),(1,[w248,w163,w351,w252,w368,w132]),(1,[w248,w163,w351,w261,w264,w132]),(1,[w248,w163,w351,w395,w30,w132]),(1,[w248,w164,w351,w30,w132,w81]),(1,[w248,w169,w351,w14,w30,w132]),(1,[w248,w351,w14,w30,w132,w418]),(1,[w248,w351,w30,w132,w117,w119])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_2 : b6_5_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_5_3 : List State := [(1,[w248,w351,w167,w176,w132,w49]),(1,[w248,w351,w176,w36,w132]),(1,[w248,w351,w176,w49,w81,w152]),(1,[w275,w163,w351,w14,w30,w132]),(1,[w326,w351,w14,w132,w184,w81]),(1,[w326,w351,w14,w167,w30,w132]),(1,[w326,w351,w14,w176,w132,w95]),(1,[w351,w14,w132,w95,w107,w194]),(1,[w351,w14,w176,w132,w199,w107]),(1,[w351,w14,w307,w221,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_3 : b6_5_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_5_4 : List State := [(1,[w351,w252,w167,w30,w95,w107]),(1,[w351,w404,w167,w30,w95,w107]),(2,[w249,w163,w351,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_4 : b6_5_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_6_0 : List State := [(0,[w163,w14,w30,w391,w49,w81,w117]),(0,[w163,w351,w14,w132,w98,w107,w86]),(1,[w3,w248,w163,w351,w30,w135]),(1,[w3,w248,w351,w176,w132,w81]),(1,[w159,w30,w132,w49,w81,w117]),(1,[w163,w14,w30,w132,w117,w86]),(1,[w163,w14,w261,w132,w269,w81]),(1,[w163,w351,w14,w261,w132,w156]),(1,[w248,w163,w14,w368,w132,w52]),(1,[w248,w163,w14,w368,w132,w421])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_0 : b6_6_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_6_1 : List State := [(1,[w248,w163,w30,w132,w86,w423]),(1,[w248,w163,w30,w132,w377,w97]),(1,[w248,w163,w30,w132,w421,w83]),(1,[w248,w163,w351,w14,w25,w132]),(1,[w248,w163,w351,w14,w58,w132]),(1,[w248,w163,w351,w14,w132,w141]),(1,[w248,w163,w351,w14,w140,w337]),(1,[w248,w163,w351,w14,w225,w81]),(1,[w248,w163,w351,w14,w337,w86]),(1,[w248,w163,w351,w14,w368,w146])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_1 : b6_6_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_6_2 : List State := [(1,[w248,w163,w351,w30,w36,w117]),(1,[w248,w163,w351,w30,w36,w221]),(1,[w248,w163,w351,w30,w132,w54]),(1,[w248,w163,w351,w30,w132,w96]),(1,[w248,w163,w351,w30,w132,w338]),(1,[w248,w326,w351,w14,w49,w152]),(1,[w248,w351,w14,w30,w221,w206]),(1,[w248,w351,w30,w36,w132,w117]),(1,[w248,w351,w30,w36,w132,w221]),(1,[w248,w351,w30,w180,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_2 : b6_6_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_6_3 : List State := [(1,[w248,w351,w176,w132,w81,w83]),(1,[w248,w351,w361,w176,w132,w95]),(1,[w254,w163,w351,w14,w30,w132]),(1,[w326,w351,w14,w30,w289,w107]),(1,[w326,w351,w14,w30,w307]),(1,[w326,w351,w14,w176,w132,w81]),(1,[w351,w14,w176,w135,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_3 : b6_6_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_7_0 : List State := [(1,[w163,w14,w261,w132,w49,w374]),(1,[w163,w14,w261,w132,w377]),(1,[w163,w14,w261,w368,w132,w95]),(1,[w163,w252,w261,w132,w49,w81]),(1,[w163,w351,w14,w30,w221,w117]),(1,[w163,w351,w252,w261,w132]),(1,[w163,w351,w261,w41,w132,w81]),(1,[w163,w351,w261,w132,w52,w81]),(1,[w163,w404,w261,w132,w49,w81]),(1,[w248,w14,w30,w132,w377,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_0 : b6_7_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_7_1 : List State := [(1,[w248,w14,w30,w368,w396,w132]),(1,[w248,w163,w30,w36,w132,w91]),(1,[w248,w163,w252,w30,w132,w86]),(1,[w248,w163,w252,w406,w30,w132]),(1,[w248,w163,w351,w14,w146,w424]),(1,[w248,w163,w351,w14,w246,w132]),(1,[w248,w163,w351,w21,w30,w132]),(1,[w248,w163,w351,w30,w132,w85]),(1,[w248,w163,w351,w30,w132,w89]),(1,[w248,w163,w351,w30,w152,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_1 : b6_7_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_7_2 : List State := [(1,[w248,w163,w351,w252,w30,w146]),(1,[w248,w163,w351,w368,w36,w132]),(1,[w248,w163,w362,w14,w30,w132]),(1,[w248,w163,w404,w30,w132,w86]),(1,[w248,w163,w404,w406,w30,w132]),(1,[w248,w182,w351,w14,w30,w132]),(1,[w248,w326,w351,w30,w132,w428]),(1,[w248,w351,w14,w30,w132,w401]),(1,[w248,w351,w14,w176,w132,w101]),(1,[w248,w351,w14,w176,w132,w391])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_2 : b6_7_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_7_3 : List State := [(1,[w248,w351,w30,w176,w132,w97]),(1,[w248,w351,w176,w132,w97,w107]),(1,[w248,w351,w361,w176,w132,w81]),(1,[w248,w351,w393,w14,w30,w337]),(1,[w248,w393,w14,w361,w30,w132]),(1,[w249,w163,w351,w30,w132,w49]),(1,[w326,w351,w14,w30,w95,w293]),(1,[w326,w351,w14,w30,w132,w192]),(1,[w326,w351,w14,w261,w132,w107]),(1,[w351,w14,w30,w132,w192,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_3 : b6_7_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_7_4 : List State := [(1,[w351,w14,w30,w289,w199,w107]),(1,[w351,w14,w176,w132,w307,w107]),(1,[w351,w14,w261,w132,w95,w382]),(1,[w351,w14,w261,w132,w107,w117]),(1,[w351,w14,w261,w176,w132,w107]),(1,[w351,w14,w261,w329,w132,w107]),(1,[w351,w176,w132,w49,w81,w241]),(1,[w351,w176,w179,w132,w95,w107]),(1,[w351,w261,w132,w95,w107,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_4 : b6_7_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_8_0 : List State := [(1,[w3,w248,w351,w176,w132]),(1,[w30,w391,w49,w95,w107,w192]),(1,[w163,w14,w261,w368,w132,w81]),(1,[w163,w30,w132,w377,w97,w107]),(1,[w163,w30,w135,w95,w107,w86]),(1,[w163,w351,w14,w132,w424,w241]),(1,[w163,w351,w14,w261,w95,w155]),(1,[w163,w351,w14,w261,w132,w241]),(1,[w163,w351,w30,w132,w96,w107]),(1,[w163,w351,w252,w30,w95,w347])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_0 : b6_8_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_8_1 : List State := [(1,[w163,w351,w252,w176,w95,w107]),(1,[w248,w14,w30,w132,w95,w412]),(1,[w248,w14,w30,w132,w377,w320]),(1,[w248,w14,w30,w176,w132,w86]),(1,[w248,w57,w351,w176,w132,w49]),(1,[w248,w163,w14,w30,w86,w154]),(1,[w248,w163,w14,w30,w337,w91]),(1,[w248,w163,w14,w30,w368,w337]),(1,[w248,w163,w14,w30,w377,w117]),(1,[w248,w163,w14,w132,w86,w423])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_1 : b6_8_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_8_2 : List State := [(1,[w248,w163,w30,w36,w132,w382]),(1,[w248,w163,w30,w132,w50,w81]),(1,[w248,w163,w351,w14,w146,w86]),(1,[w248,w163,w351,w18,w30,w132]),(1,[w248,w163,w351,w30,w132,w111]),(1,[w248,w163,w351,w146,w81,w83]),(1,[w248,w167,w30,w132,w377,w107]),(1,[w248,w326,w351,w30,w132,w109]),(1,[w248,w351,w14,w36,w132,w117]),(1,[w248,w351,w14,w36,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_2 : b6_8_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_8_3 : List State := [(1,[w248,w351,w14,w252,w176,w132]),(1,[w248,w351,w176,w132,w95,w86]),(1,[w248,w351,w176,w132,w184,w81]),(1,[w248,w351,w252,w30,w132,w320]),(1,[w248,w404,w14,w30,w176,w132]),(1,[w249,w163,w351,w14,w30,w132]),(1,[w326,w351,w14,w176,w132]),(1,[w326,w351,w252,w30,w132,w49]),(1,[w351,w14,w30,w307,w289,w107]),(1,[w351,w14,w132,w95,w107,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_3 : b6_8_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_8_4 : List State := [(1,[w351,w14,w176,w132,w107,w241]),(1,[w351,w14,w261,w132,w95,w320]),(1,[w351,w167,w30,w95,w289,w107]),(1,[w351,w167,w261,w132,w95,w107]),(1,[w351,w361,w176,w132,w95,w107]),(2,[w248,w14,w361,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_4 : b6_8_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_9_0 : List State := [(0,[w351,w14,w176,w132,w49,w81,w117]),(1,[w14,w261,w407,w132,w95,w107]),(1,[w43,w248,w351,w14,w176,w132]),(1,[w163,w14,w261,w132,w81,w421]),(1,[w163,w261,w36,w132,w49,w81]),(1,[w163,w351,w14,w49,w152,w241]),(1,[w163,w351,w14,w261,w132,w135]),(1,[w163,w351,w14,w261,w368,w132]),(1,[w163,w351,w167,w30,w132,w117]),(1,[w248,w14,w30,w95,w155,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_0 : b6_9_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_9_1 : List State := [(1,[w248,w17,w351,w14,w176,w132]),(1,[w248,w19,w163,w351,w14,w117]),(1,[w248,w159,w163,w361,w30,w132]),(1,[w248,w163,w14,w36,w132,w91]),(1,[w248,w163,w30,w132,w109,w86]),(1,[w248,w163,w30,w368,w132,w428]),(1,[w248,w163,w132,w49,w421,w84]),(1,[w248,w163,w351,w14,w34,w132]),(1,[w248,w163,w351,w14,w49,w226]),(1,[w248,w163,w351,w14,w368,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_1 : b6_9_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_9_2 : List State := [(1,[w248,w163,w351,w27,w30,w132]),(1,[w248,w163,w351,w30,w59,w132]),(1,[w248,w163,w351,w36,w132,w52]),(1,[w248,w163,w351,w132,w140,w428]),(1,[w248,w163,w351,w140,w97,w107]),(1,[w248,w163,w351,w176,w132,w428]),(1,[w248,w163,w354,w30,w132]),(1,[w248,w163,w354,w30,w132,w107]),(1,[w248,w163,w368,w132,w49,w421]),(1,[w248,w163,w404,w14,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_2 : b6_9_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_9_3 : List State := [(1,[w248,w326,w14,w30,w368,w132]),(1,[w248,w351,w14,w30,w221,w155]),(1,[w248,w351,w14,w176,w132,w97]),(1,[w248,w351,w14,w176,w132,w377]),(1,[w248,w351,w329,w132,w49,w81]),(1,[w271,w163,w351,w30,w132,w49]),(1,[w351,w14,w30,w261,w132,w117]),(1,[w351,w14,w30,w261,w132,w221]),(1,[w351,w14,w30,w307,w95,w293]),(1,[w351,w14,w132,w95,w107,w286])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_3 : b6_9_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_9_4 : List State := [(1,[w351,w14,w261,w132,w81,w117]),(1,[w351,w176,w36,w132,w95,w107]),(2,[w163,w351,w261,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_4 : b6_9_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_10_0 : List State := [(1,[w3,w248,w351,w30,w132,w320]),(1,[w14,w30,w132,w95,w206,w382]),(1,[w14,w261,w132,w49,w95,w382]),(1,[w163,w326,w351,w14,w30,w337]),(1,[w163,w351,w14,w30,w135,w117]),(1,[w163,w351,w14,w261,w107,w156]),(1,[w163,w351,w14,w261,w132,w51]),(1,[w163,w351,w30,w95,w290,w107]),(1,[w163,w351,w252,w30,w95,w117]),(1,[w163,w351,w252,w30,w107,w350])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_0 : b6_10_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_10_1 : List State := [(1,[w163,w351,w261,w132,w49,w284]),(1,[w163,w351,w261,w132,w97,w81]),(1,[w163,w404,w14,w261,w132,w107]),(1,[w247,w163,w351,w14,w30,w132]),(1,[w247,w163,w351,w14,w132,w424]),(1,[w248,w14,w30,w132,w377,w156]),(1,[w248,w163,w14,w30,w132,w80]),(1,[w248,w163,w14,w30,w146,w91]),(1,[w248,w163,w14,w30,w382,w337]),(1,[w248,w163,w14,w36,w132,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_1 : b6_10_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_10_2 : List State := [(1,[w248,w163,w14,w361,w49,w152]),(1,[w248,w163,w30,w132,w86,w428]),(1,[w248,w163,w30,w132,w374,w86]),(1,[w248,w163,w30,w368,w132,w109]),(1,[w248,w163,w351,w14,w28,w132]),(1,[w248,w163,w351,w30,w132,w119]),(1,[w248,w163,w351,w132,w140,w109]),(1,[w248,w163,w351,w176,w132,w109]),(1,[w248,w163,w351,w252,w30,w152]),(1,[w248,w163,w368,w36,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_2 : b6_10_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_10_3 : List State := [(1,[w248,w326,w351,w14,w30,w307]),(1,[w248,w351,w14,w30,w176,w307]),(1,[w248,w351,w14,w176,w132,w269]),(1,[w248,w351,w14,w176,w307]),(1,[w248,w351,w30,w132,w109,w320]),(1,[w248,w351,w176,w132,w49,w86]),(1,[w271,w163,w351,w14,w30,w132]),(1,[w326,w351,w14,w30,w132,w320]),(1,[w326,w351,w14,w30,w221]),(1,[w351,w14,w176,w132,w81,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_3 : b6_10_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_10_4 : List State := [(1,[w351,w14,w176,w132,w95,w289]),(1,[w351,w14,w179,w132,w95,w107]),(1,[w351,w14,w261,w132,w49,w320]),(1,[w351,w14,w261,w132,w95,w156]),(1,[w351,w167,w30,w132,w107,w117]),(1,[w404,w14,w167,w30,w95,w107]),(2,[w351,w252,w30,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_4 : b6_10_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_11_0 : List State := [(1,[w3,w248,w163,w351,w30,w337]),(1,[w6,w248,w163,w361,w30,w132]),(1,[w163,w14,w30,w95,w107,w71]),(1,[w163,w252,w30,w95,w107,w86]),(1,[w163,w351,w14,w30,w261,w146]),(1,[w163,w351,w14,w30,w289,w293]),(1,[w163,w351,w261,w132,w49,w113]),(1,[w163,w404,w30,w95,w107,w86]),(1,[w163,w404,w252,w30,w132]),(1,[w163,w404,w252,w30,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_0 : b6_11_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_11_1 : List State := [(1,[w215,w14,w30,w132,w95,w107]),(1,[w248,w14,w30,w368,w132,w117]),(1,[w248,w14,w30,w368,w132,w221]),(1,[w248,w14,w30,w377,w107,w337]),(1,[w248,w163,w14,w261,w132,w377]),(1,[w248,w163,w36,w132,w51,w81]),(1,[w248,w163,w351,w14,w30,w130]),(1,[w248,w163,w351,w14,w30,w154]),(1,[w248,w163,w351,w14,w152,w153]),(1,[w248,w163,w351,w14,w152,w154])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_1 : b6_11_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_11_2 : List State := [(1,[w248,w163,w351,w14,w176,w337]),(1,[w248,w163,w351,w30,w179,w132]),(1,[w248,w163,w351,w252,w132,w424]),(1,[w248,w163,w351,w252,w261,w132]),(1,[w248,w163,w361,w132,w49,w421]),(1,[w248,w163,w361,w368,w132,w107]),(1,[w248,w163,w404,w14,w146,w81]),(1,[w248,w176,w36,w132,w49,w81]),(1,[w248,w351,w2,w14,w176,w132]),(1,[w248,w351,w14,w132,w107,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_2 : b6_11_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_11_3 : List State := [(1,[w248,w351,w176,w132,w185,w81]),(1,[w248,w351,w361,w30,w132,w320]),(1,[w253,w163,w351,w14,w30,w132]),(1,[w326,w14,w30,w221,w49,w81]),(1,[w326,w351,w14,w30,w95,w206]),(1,[w351,w14,w30,w132,w199,w117]),(1,[w351,w14,w132,w269,w81,w117]),(1,[w351,w167,w328,w30,w95,w107]),(1,[w351,w252,w132,w95,w107,w424]),(1,[w404,w252,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_3 : b6_11_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_11_4 : List State := [(2,[w14,w261,w132,w95,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_4 : b6_11_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_12_0 : List State := [(1,[w14,w261,w132,w49,w81,w117]),(1,[w124,w248,w351,w14,w176,w132]),(1,[w163,w351,w14,w30,w117,w158]),(1,[w163,w351,w14,w132,w236]),(1,[w163,w351,w14,w261,w132,w293]),(1,[w163,w351,w30,w131,w95,w107]),(1,[w163,w351,w252,w30,w49,w117]),(1,[w163,w351,w252,w30,w307,w49]),(1,[w163,w351,w261,w132,w107,w86]),(1,[w163,w404,w14,w95,w107,w424])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_0 : b6_12_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_12_1 : List State := [(1,[w248,w14,w30,w132,w382,w350]),(1,[w248,w14,w36,w132,w377,w107]),(1,[w248,w163,w14,w30,w132,w376]),(1,[w248,w163,w14,w132,w374,w86]),(1,[w248,w163,w30,w216,w49,w81]),(1,[w248,w163,w345,w14,w30,w132]),(1,[w248,w163,w351,w14,w30,w301]),(1,[w248,w163,w351,w14,w51,w152]),(1,[w248,w163,w351,w14,w261,w146]),(1,[w248,w163,w351,w16,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_1 : b6_12_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_12_2 : List State := [(1,[w248,w163,w351,w30,w81,w339]),(1,[w248,w163,w351,w132,w84,w86]),(1,[w248,w163,w351,w252,w132,w86]),(1,[w248,w163,w351,w354,w30,w132]),(1,[w248,w163,w361,w36,w132,w49]),(1,[w248,w163,w373,w14,w30,w132]),(1,[w248,w326,w351,w14,w132,w140]),(1,[w248,w326,w351,w14,w176,w132]),(1,[w248,w326,w351,w14,w329,w132]),(1,[w248,w351,w14,w176,w132,w83])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_2 : b6_12_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_12_3 : List State := [(1,[w248,w351,w167,w30,w221,w107]),(1,[w248,w351,w393,w30,w132,w86]),(1,[w326,w14,w30,w132,w269,w81]),(1,[w351,w14,w176,w132,w107,w293]),(1,[w351,w14,w176,w132,w155,w107]),(1,[w351,w30,w264,w132,w95,w107]),(1,[w351,w167,w30,w132,w81,w117]),(1,[w351,w167,w30,w391,w95,w107]),(1,[w351,w252,w132,w95,w107,w86]),(1,[w351,w252,w368,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_3 : b6_12_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_12_4 : List State := [(1,[w351,w261,w264,w132,w95,w107]),(2,[w326,w351,w252,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_4 : b6_12_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_13_0 : List State := [(1,[w7,w248,w163,w351,w30,w132]),(1,[w163,w14,w261,w132,w49,w101]),(1,[w163,w14,w261,w132,w95,w377]),(1,[w163,w252,w30,w368,w95,w107]),(1,[w163,w351,w14,w132,w107,w236]),(1,[w163,w351,w14,w132,w140,w310]),(1,[w163,w351,w14,w132,w310,w49]),(1,[w163,w351,w14,w176,w329,w132]),(1,[w163,w351,w14,w329,w132,w49]),(1,[w163,w351,w252,w36,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_0 : b6_13_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_13_1 : List State := [(1,[w163,w404,w14,w95,w107,w86]),(1,[w248,w14,w30,w135,w95,w382]),(1,[w248,w30,w221,w135,w49,w81]),(1,[w248,w163,w14,w30,w49,w122]),(1,[w248,w163,w351,w30,w307,w86]),(1,[w248,w163,w351,w30,w337,w428]),(1,[w248,w163,w351,w160,w30,w132]),(1,[w248,w351,w14,w30,w132,w315]),(1,[w248,w351,w14,w132,w81,w315]),(1,[w248,w351,w14,w132,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_1 : b6_13_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_13_2 : List State := [(1,[w248,w351,w30,w132,w97,w117]),(1,[w248,w351,w30,w132,w184,w192]),(1,[w248,w351,w167,w30,w132,w184]),(1,[w248,w351,w176,w36,w132,w95]),(1,[w248,w351,w176,w132,w49,w84]),(1,[w248,w351,w176,w179,w132,w49]),(1,[w248,w393,w14,w30,w132,w391]),(1,[w326,w252,w30,w132,w49,w81]),(1,[w351,w14,w30,w132,w307,w117]),(1,[w351,w14,w30,w132,w307,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_2 : b6_13_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_13_3 : List State := [(1,[w351,w14,w161,w132,w95,w107]),(1,[w351,w30,w132,w49,w192,w117]),(1,[w351,w167,w30,w132,w95,w156]),(1,[w351,w167,w179,w132,w95,w107]),(1,[w351,w252,w30,w132,w98,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_3 : b6_13_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_14_0 : List State := [(1,[w163,w252,w406,w30,w95,w107]),(1,[w163,w351,w14,w30,w261,w152]),(1,[w163,w351,w14,w261,w132,w337]),(1,[w163,w351,w30,w261,w132,w86]),(1,[w163,w351,w261,w132,w49,w375]),(1,[w163,w351,w261,w132,w81,w86]),(1,[w163,w351,w404,w14,w30,w307]),(1,[w163,w404,w14,w30,w95,w206]),(1,[w163,w404,w406,w30,w95,w107]),(1,[w248,w14,w30,w132,w221,w377])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_0 : b6_14_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_14_1 : List State := [(1,[w248,w14,w361,w30,w176,w132]),(1,[w248,w29,w163,w351,w14,w132]),(1,[w248,w163,w14,w30,w132,w114]),(1,[w248,w163,w14,w146,w81,w421]),(1,[w248,w163,w14,w361,w30,w307]),(1,[w248,w163,w30,w132,w97,w91]),(1,[w248,w163,w30,w133,w49,w81]),(1,[w248,w163,w348,w14,w30,w132]),(1,[w248,w163,w351,w14,w154]),(1,[w248,w163,w351,w36,w132,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_1 : b6_14_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_14_2 : List State := [(1,[w248,w163,w351,w252,w264,w132]),(1,[w248,w163,w351,w361,w30,w337]),(1,[w248,w163,w404,w14,w368,w132]),(1,[w248,w326,w351,w14,w30,w117]),(1,[w248,w326,w351,w14,w30,w221]),(1,[w248,w351,w14,w30,w171,w132]),(1,[w248,w351,w14,w30,w396,w132]),(1,[w248,w351,w14,w176,w132,w100]),(1,[w248,w351,w14,w396,w132]),(1,[w248,w351,w176,w36,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_2 : b6_14_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_14_3 : List State := [(1,[w248,w351,w393,w14,w36,w132]),(1,[w248,w351,w393,w395,w30,w132]),(1,[w326,w351,w14,w30,w132,w241]),(1,[w351,w14,w30,w176,w132,w241]),(1,[w351,w14,w30,w289,w155,w107]),(1,[w351,w14,w261,w132,w117]),(1,[w351,w14,w261,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_3 : b6_14_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_15_0 : List State := [(1,[w163,w14,w261,w49,w81,w337]),(1,[w163,w14,w261,w132,w49,w377]),(1,[w163,w14,w261,w132,w91]),(1,[w163,w14,w261,w132,w100,w81]),(1,[w163,w261,w132,w49,w81,w421]),(1,[w163,w326,w14,w361,w30,w132]),(1,[w163,w326,w351,w30,w132,w86]),(1,[w163,w351,w14,w25,w132,w241]),(1,[w163,w351,w14,w30,w132,w236]),(1,[w163,w351,w14,w132,w81,w236])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_0 : b6_15_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_15_1 : List State := [(1,[w163,w351,w14,w261,w132,w236]),(1,[w163,w351,w14,w261,w132,w424]),(1,[w163,w351,w30,w95,w107,w294]),(1,[w163,w351,w252,w264,w95,w107]),(1,[w163,w351,w261,w132,w49,w421]),(1,[w163,w351,w261,w132,w112,w81]),(1,[w163,w368,w36,w132,w95,w107]),(1,[w163,w404,w14,w368,w95,w107]),(1,[w248,w163,w14,w30,w100,w113]),(1,[w248,w163,w14,w30,w132,w88])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_1 : b6_15_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_15_2 : List State := [(1,[w248,w163,w14,w30,w132,w288]),(1,[w248,w163,w14,w30,w370,w132]),(1,[w248,w163,w30,w132,w97,w382]),(1,[w248,w163,w351,w14,w30,w151]),(1,[w248,w163,w351,w14,w261,w152]),(1,[w248,w163,w351,w30,w146,w428]),(1,[w248,w163,w351,w361,w370,w132]),(1,[w248,w163,w367,w14,w30,w132]),(1,[w248,w163,w404,w252,w30,w132]),(1,[w248,w326,w351,w361,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_2 : b6_15_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_15_3 : List State := [(1,[w248,w351,w14,w132,w184,w192]),(1,[w248,w351,w328,w30,w95,w107]),(1,[w248,w351,w361,w176,w132]),(1,[w248,w354,w30,w132,w95,w107]),(1,[w248,w361,w30,w132,w95,w382]),(1,[w248,w393,w14,w30,w132,w377]),(1,[w326,w351,w14,w30,w199,w107]),(1,[w351,w14,w176,w329,w132,w49]),(1,[w351,w14,w261,w95,w107,w156]),(1,[w351,w14,w261,w132,w289,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_3 : b6_15_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_15_4 : List State := [(1,[w351,w30,w132,w95,w290,w107]),(1,[w351,w167,w36,w132,w95,w107]),(1,[w351,w261,w132,w49,w81,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_4 : b6_15_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_16_0 : List State := [(1,[w3,w163,w351,w30,w132,w307]),(1,[w14,w30,w132,w199,w377,w107]),(1,[w26,w163,w351,w14,w261,w132]),(1,[w163,w14,w261,w132,w382]),(1,[w163,w14,w361,w261,w132,w107]),(1,[w163,w30,w135,w49,w81,w117]),(1,[w163,w351,w14,w30,w307,w156]),(1,[w163,w351,w14,w30,w391,w117]),(1,[w163,w351,w14,w261,w132,w86]),(1,[w163,w351,w14,w261,w132,w206])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_0 : b6_16_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_16_1 : List State := [(1,[w163,w351,w30,w261,w264,w132]),(1,[w163,w351,w261,w36,w132,w49]),(1,[w163,w351,w261,w132,w81,w422]),(1,[w163,w404,w14,w261,w132]),(1,[w248,w10,w163,w351,w30,w132]),(1,[w248,w14,w30,w132,w377,w293]),(1,[w248,w14,w30,w132,w377,w387]),(1,[w248,w30,w132,w377,w107,w428]),(1,[w248,w163,w14,w30,w152,w86]),(1,[w248,w163,w14,w361,w132,w140])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_1 : b6_16_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_16_2 : List State := [(1,[w248,w163,w14,w361,w176,w132]),(1,[w248,w163,w30,w95,w382,w109]),(1,[w248,w163,w351,w14,w30,w132]),(1,[w248,w163,w351,w14,w36,w307]),(1,[w248,w163,w351,w14,w132,w236]),(1,[w248,w163,w351,w14,w146,w147]),(1,[w248,w163,w351,w30,w132,w56]),(1,[w248,w163,w351,w30,w132,w294]),(1,[w248,w163,w351,w49,w51,w152]),(1,[w248,w163,w404,w14,w30,w146])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_2 : b6_16_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_16_3 : List State := [(1,[w248,w167,w30,w368,w95,w107]),(1,[w248,w326,w14,w30,w132,w86]),(1,[w248,w351,w14,w132,w140,w224]),(1,[w248,w351,w14,w176,w132,w192]),(1,[w248,w351,w14,w176,w132,w224]),(1,[w248,w351,w14,w329,w132,w107]),(1,[w248,w351,w176,w132,w49,w193]),(1,[w248,w351,w393,w14,w146,w81]),(1,[w326,w351,w30,w132,w49,w284]),(1,[w351,w14,w261,w132,w95,w293])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_3 : b6_16_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_16_4 : List State := [(1,[w351,w252,w132,w140,w95,w107]),(1,[w351,w252,w176,w132,w95,w107]),(2,[w163,w351,w14,w261,w337]),(2,[w248,w351,w252,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_4 : b6_16_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_17_0 : List State := [(1,[w163,w14,w30,w132,w382,w241]),(1,[w163,w326,w351,w14,w36,w132]),(1,[w163,w351,w252,w30,w132,w307]),(1,[w163,w404,w14,w30,w132,w241]),(1,[w163,w404,w14,w140,w95,w107]),(1,[w243,w14,w30,w132,w95,w382]),(1,[w248,w14,w30,w95,w206,w382]),(1,[w248,w14,w30,w132,w107,w387]),(1,[w248,w30,w132,w377,w107,w109]),(1,[w248,w163,w14,w30,w112,w101])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_0 : b6_17_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_17_1 : List State := [(1,[w248,w163,w14,w52,w146,w81]),(1,[w248,w163,w351,w11,w30,w132]),(1,[w248,w163,w351,w14,w95,w154]),(1,[w248,w163,w351,w14,w374,w152]),(1,[w248,w163,w351,w132,w51,w83]),(1,[w248,w176,w132,w49,w81,w421]),(1,[w248,w351,w14,w30,w132,w321]),(1,[w248,w351,w14,w30,w152,w320]),(1,[w248,w351,w14,w176,w132,w91]),(1,[w248,w351,w30,w132,w95,w108])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_1 : b6_17_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_17_2 : List State := [(1,[w248,w351,w30,w176,w36,w132]),(1,[w248,w351,w167,w179,w95,w107]),(1,[w248,w351,w176,w132,w86]),(1,[w248,w351,w252,w176,w132,w49]),(1,[w326,w351,w14,w30,w307,w107]),(1,[w326,w351,w167,w30,w95,w107]),(1,[w351,w14,w30,w132,w293,w117]),(1,[w351,w14,w132,w49,w284,w117]),(1,[w351,w30,w132,w95,w200,w107]),(1,[w351,w252,w264,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_2 : b6_17_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_17_3 : List State := [(2,[w248,w351,w176,w132,w97]),(2,[w326,w351,w14,w261,w132]),(2,[w351,w14,w176,w132,w307]),(2,[w351,w14,w261,w176,w132]),(2,[w351,w14,w261,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_3 : b6_17_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_18_0 : List State := [(1,[w159,w361,w30,w132,w95,w107]),(1,[w163,w14,w30,w132,w269,w284]),(1,[w163,w14,w261,w132,w49,w83]),(1,[w163,w351,w14,w30,w117,w298]),(1,[w163,w351,w14,w30,w156,w117]),(1,[w163,w351,w14,w30,w221,w343]),(1,[w163,w351,w14,w30,w289,w155]),(1,[w163,w351,w14,w30,w307,w241]),(1,[w163,w351,w14,w261,w107,w337]),(1,[w163,w351,w14,w261,w132,w422])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_0 : b6_18_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_18_1 : List State := [(1,[w163,w351,w14,w261,w264,w132]),(1,[w163,w351,w14,w261,w407,w132]),(1,[w163,w351,w30,w132,w307,w86]),(1,[w163,w351,w252,w30,w307]),(1,[w163,w351,w261,w132,w95,w428]),(1,[w163,w351,w261,w264,w132,w49]),(1,[w163,w351,w404,w14,w30,w117]),(1,[w163,w404,w14,w30,w199,w107]),(1,[w176,w391,w49,w95,w107,w81]),(1,[w248,w14,w176,w132,w49,w374])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_1 : b6_18_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_18_2 : List State := [(1,[w248,w163,w14,w361,w30,w117]),(1,[w248,w163,w14,w361,w30,w221]),(1,[w248,w163,w351,w8,w30,w132]),(1,[w248,w163,w351,w30,w38,w132]),(1,[w248,w163,w351,w30,w109,w117]),(1,[w248,w163,w351,w252,w49,w152]),(1,[w248,w163,w361,w36,w132]),(1,[w248,w164,w351,w30,w132,w49]),(1,[w248,w351,w14,w176,w95,w337]),(1,[w248,w351,w14,w176,w132,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_2 : b6_18_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_18_3 : List State := [(1,[w248,w351,w14,w261,w132,w117]),(1,[w248,w351,w14,w261,w132,w221]),(1,[w248,w351,w176,w41,w132,w81]),(1,[w248,w351,w176,w132,w52,w81]),(1,[w248,w404,w176,w132,w49,w81]),(1,[w326,w351,w14,w30,w132,w293]),(1,[w326,w351,w14,w132,w49,w284]),(1,[w351,w167,w30,w95,w107,w156]),(1,[w351,w252,w30,w132,w95,w110])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_3 : b6_18_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_19_0 : List State := [(1,[w3,w248,w351,w176,w132,w49]),(1,[w14,w176,w132,w95,w377,w107]),(1,[w163,w30,w132,w95,w382,w109]),(1,[w163,w252,w30,w49,w81,w117]),(1,[w163,w252,w30,w132,w49,w284]),(1,[w163,w326,w351,w14,w146,w81]),(1,[w163,w351,w14,w30,w132,w242]),(1,[w163,w351,w14,w30,w307,w135]),(1,[w163,w351,w14,w132,w307,w424]),(1,[w163,w351,w14,w261,w39,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_0 : b6_19_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_19_1 : List State := [(1,[w163,w351,w14,w261,w49,w146]),(1,[w163,w351,w14,w261,w132,w84]),(1,[w163,w351,w14,w261,w132,w155]),(1,[w163,w351,w261,w132,w95,w109]),(1,[w163,w361,w368,w132,w95,w107]),(1,[w163,w404,w30,w49,w81,w117]),(1,[w163,w404,w30,w132,w49,w284]),(1,[w248,w14,w30,w132,w81,w387]),(1,[w248,w14,w30,w132,w155,w382]),(1,[w248,w163,w14,w132,w424,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_1 : b6_19_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_19_2 : List State := [(1,[w248,w163,w14,w261,w132,w91]),(1,[w248,w163,w14,w368,w132,w374]),(1,[w248,w163,w351,w14,w49,w154]),(1,[w248,w163,w351,w14,w132,w335]),(1,[w248,w163,w351,w14,w146,w154]),(1,[w248,w163,w351,w14,w146,w284]),(1,[w248,w163,w351,w14,w264,w132]),(1,[w248,w163,w351,w14,w407,w132]),(1,[w248,w163,w351,w30,w132,w318]),(1,[w248,w163,w351,w63,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_2 : b6_19_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_19_3 : List State := [(1,[w248,w163,w351,w132,w86,w424]),(1,[w248,w163,w351,w368,w132,w86]),(1,[w248,w163,w404,w14,w30,w152]),(1,[w248,w164,w351,w14,w30,w132]),(1,[w248,w351,w14,w30,w221,w199]),(1,[w248,w351,w14,w132,w140,w320]),(1,[w248,w351,w14,w176,w36,w132]),(1,[w248,w351,w14,w176,w132,w320]),(1,[w248,w351,w30,w132,w117,w428]),(1,[w248,w351,w30,w132,w221,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_3 : b6_19_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_19_4 : List State := [(1,[w248,w351,w393,w14,w368,w132]),(1,[w326,w351,w14,w176,w132,w49]),(1,[w351,w14,w30,w132,w320,w241]),(1,[w351,w14,w176,w132,w241]),(1,[w351,w14,w261,w132,w377,w107]),(1,[w351,w393,w14,w30,w132,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_4 : b6_19_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_20_0 : List State := [(0,[w351,w14,w30,w132,w184,w81,w117]),(1,[w3,w163,w351,w30,w132,w117]),(1,[w3,w248,w30,w132,w95,w382]),(1,[w159,w163,w261,w132,w49,w81]),(1,[w163,w261,w132,w49,w81,w428]),(1,[w163,w351,w14,w30,w293,w156]),(1,[w163,w351,w14,w132,w307,w86]),(1,[w163,w351,w14,w261,w81,w337]),(1,[w163,w351,w14,w261,w132,w285]),(1,[w163,w351,w14,w261,w221,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_0 : b6_20_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_20_1 : List State := [(1,[w163,w351,w261,w132,w49,w428]),(1,[w163,w351,w261,w132,w428]),(1,[w163,w351,w361,w30,w132,w307]),(1,[w163,w404,w14,w30,w307,w107]),(1,[w163,w404,w167,w30,w95,w107]),(1,[w248,w14,w176,w132,w81,w421]),(1,[w248,w163,w14,w49,w152,w91]),(1,[w248,w163,w14,w261,w132,w382]),(1,[w248,w163,w30,w132,w83,w86]),(1,[w248,w163,w351,w14,w36,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_1 : b6_20_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_20_2 : List State := [(1,[w248,w163,w351,w14,w36,w221]),(1,[w248,w163,w351,w14,w140,w146]),(1,[w248,w163,w351,w30,w132,w379]),(1,[w248,w163,w351,w30,w132,w423]),(1,[w248,w163,w404,w14,w132,w424]),(1,[w248,w163,w404,w14,w261,w132]),(1,[w248,w351,w14,w30,w132,w120]),(1,[w248,w351,w14,w176,w49,w337]),(1,[w248,w351,w14,w176,w95,w206]),(1,[w248,w351,w30,w132,w221,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_2 : b6_20_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_20_3 : List State := [(1,[w248,w351,w167,w30,w176,w132]),(1,[w248,w351,w167,w221,w49,w81]),(1,[w248,w351,w361,w176,w132,w49]),(1,[w248,w351,w393,w252,w30,w132]),(1,[w248,w361,w36,w132,w95,w107]),(1,[w326,w351,w14,w261,w132,w95]),(1,[w351,w14,w176,w132,w307,w95]),(1,[w351,w14,w261,w176,w132,w95]),(1,[w351,w14,w261,w329,w132,w95]),(1,[w351,w30,w132,w95,w107,w294])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_3 : b6_20_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_20_4 : List State := [(1,[w351,w167,w30,w95,w107,w241]),(1,[w351,w252,w30,w132,w95,w347]),(1,[w351,w252,w132,w49,w81,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_4 : b6_20_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_21_0 : List State := [(0,[w351,w167,w30,w132,w95,w107,w86]),(1,[w14,w176,w132,w95,w107,w91]),(1,[w46,w248,w351,w14,w176,w132]),(1,[w159,w163,w351,w14,w261,w132]),(1,[w163,w14,w30,w132,w377,w117]),(1,[w163,w14,w261,w132,w95,w91]),(1,[w163,w14,w261,w368,w132,w49]),(1,[w163,w30,w307,w391,w49,w81]),(1,[w163,w351,w14,w30,w155,w156]),(1,[w163,w351,w14,w261,w132,w184])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_0 : b6_21_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_21_1 : List State := [(1,[w163,w351,w252,w30,w132,w117]),(1,[w163,w351,w261,w132,w49,w109]),(1,[w163,w351,w261,w132,w109]),(1,[w163,w404,w14,w49,w81,w117]),(1,[w163,w404,w14,w132,w49,w284]),(1,[w248,w163,w14,w30,w307,w377]),(1,[w248,w163,w30,w36,w132,w86]),(1,[w248,w163,w132,w374,w52,w81]),(1,[w248,w163,w230,w14,w30,w132]),(1,[w248,w163,w351,w14,w221,w224])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_1 : b6_21_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_21_2 : List State := [(1,[w248,w163,w351,w14,w368,w307]),(1,[w248,w163,w351,w361,w36,w132]),(1,[w248,w163,w353,w14,w30,w132]),(1,[w248,w163,w404,w14,w132,w86]),(1,[w248,w351,w14,w176,w132,w156]),(1,[w248,w351,w176,w132,w49,w284]),(1,[w248,w351,w176,w132,w97,w81]),(1,[w248,w351,w393,w14,w30,w146]),(1,[w261,w132,w49,w95,w382,w81]),(1,[w326,w351,w14,w30,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_2 : b6_21_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_21_3 : List State := [(1,[w326,w351,w14,w261,w132,w81]),(1,[w351,w14,w176,w132,w307,w81]),(1,[w351,w14,w261,w95,w155,w107]),(1,[w351,w14,w261,w176,w132,w81]),(1,[w351,w14,w261,w329,w132,w81]),(1,[w351,w393,w14,w261,w132]),(2,[w163,w14,w361,w261,w132]),(2,[w163,w351,w261,w132,w86]),(2,[w248,w14,w30,w132,w387]),(2,[w248,w351,w14,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_3 : b6_21_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_21_4 : List State := [(2,[w351,w14,w176,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_4 : b6_21_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_22_0 : List State := [(1,[w14,w176,w132,w95,w107,w382]),(1,[w14,w261,w132,w49,w377,w107]),(1,[w43,w163,w351,w14,w261,w132]),(1,[w163,w14,w261,w132,w95,w382]),(1,[w163,w14,w261,w368,w132]),(1,[w163,w261,w132,w391,w49,w81]),(1,[w163,w326,w351,w14,w368,w132]),(1,[w163,w351,w14,w30,w307,w293]),(1,[w163,w351,w167,w261,w132,w107]),(1,[w163,w351,w252,w30,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_0 : b6_22_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_22_1 : List State := [(1,[w163,w351,w261,w49,w146,w81]),(1,[w248,w14,w30,w132,w117,w91]),(1,[w248,w14,w30,w132,w221,w91]),(1,[w248,w163,w14,w30,w132,w381]),(1,[w248,w163,w14,w30,w337,w86]),(1,[w248,w163,w14,w30,w368,w146]),(1,[w248,w163,w14,w49,w84,w152]),(1,[w248,w163,w351,w14,w184,w152]),(1,[w248,w163,w351,w30,w117,w86]),(1,[w248,w163,w351,w30,w221,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_1 : b6_22_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_22_2 : List State := [(1,[w248,w163,w351,w58,w132,w49]),(1,[w248,w163,w351,w73,w30,w132]),(1,[w248,w163,w351,w252,w30,w307]),(1,[w248,w163,w354,w30,w132,w95]),(1,[w248,w351,w14,w30,w180,w132]),(1,[w248,w351,w30,w36,w132,w320]),(1,[w248,w351,w176,w132,w49,w113]),(1,[w326,w351,w14,w30,w132,w206]),(1,[w351,w14,w30,w132,w221,w117]),(1,[w351,w176,w132,w95,w97,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_2 : b6_22_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_22_3 : List State := [(1,[w351,w252,w30,w132,w95,w117]),(1,[w351,w252,w30,w132,w107,w350]),(2,[w3,w163,w351,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_3 : b6_22_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_23_0 : List State := [(1,[w3,w248,w163,w351,w368,w132]),(1,[w159,w351,w14,w30,w132,w117]),(1,[w163,w14,w261,w132,w49,w91]),(1,[w163,w14,w361,w30,w132,w241]),(1,[w163,w326,w14,w30,w132,w377]),(1,[w163,w326,w351,w252,w30,w132]),(1,[w163,w351,w30,w132,w86,w241]),(1,[w163,w351,w30,w132,w109,w117]),(1,[w163,w351,w252,w261,w95,w107]),(1,[w163,w404,w14,w261,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_0 : b6_23_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_23_1 : List State := [(1,[w243,w326,w351,w14,w30,w132]),(1,[w248,w14,w30,w132,w221,w382]),(1,[w248,w14,w30,w199,w377,w107]),(1,[w248,w163,w14,w30,w81,w121]),(1,[w248,w163,w14,w36,w132,w86]),(1,[w248,w163,w351,w14,w140,w152]),(1,[w248,w163,w351,w14,w146,w152]),(1,[w248,w163,w351,w14,w146,w375]),(1,[w248,w163,w351,w30,w132,w102]),(1,[w248,w163,w351,w361,w146,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_1 : b6_23_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_23_2 : List State := [(1,[w248,w163,w354,w30,w132,w81]),(1,[w248,w163,w361,w368,w132]),(1,[w248,w163,w404,w14,w407,w132]),(1,[w248,w252,w30,w132,w95,w382]),(1,[w248,w326,w351,w30,w132,w97]),(1,[w248,w326,w351,w328,w30,w132]),(1,[w248,w351,w14,w30,w132,w158]),(1,[w248,w351,w14,w30,w337,w320]),(1,[w248,w351,w14,w176,w95,w155]),(1,[w248,w351,w14,w176,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_2 : b6_23_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_23_3 : List State := [(1,[w248,w351,w176,w132,w107,w86]),(1,[w248,w393,w14,w30,w132,w91]),(1,[w351,w14,w30,w132,w269,w117]),(1,[w351,w14,w176,w132,w98,w107]),(1,[w351,w14,w261,w95,w107,w337]),(1,[w351,w14,w261,w132,w107,w320]),(1,[w351,w30,w132,w95,w107,w318]),(1,[w351,w160,w30,w132,w95,w107]),(2,[w14,w261,w132,w377,w107]),(2,[w163,w351,w261,w264,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_3 : b6_23_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_23_4 : List State := [(2,[w248,w164,w351,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_4 : b6_23_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_24_0 : List State := [(1,[w9,w248,w351,w14,w176,w132]),(1,[w14,w261,w176,w132,w49,w81]),(1,[w14,w261,w329,w132,w49,w81]),(1,[w14,w361,w261,w132,w95,w107]),(1,[w163,w14,w261,w132,w49,w382]),(1,[w163,w14,w261,w132,w382,w81]),(1,[w163,w326,w351,w14,w30,w146]),(1,[w163,w351,w14,w30,w307,w337]),(1,[w163,w351,w14,w252,w261,w132]),(1,[w163,w351,w14,w368,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_0 : b6_24_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_24_1 : List State := [(1,[w163,w351,w361,w30,w132,w117]),(1,[w163,w404,w14,w30,w261,w132]),(1,[w163,w404,w14,w261,w132,w81]),(1,[w248,w14,w30,w132,w410,w107]),(1,[w248,w14,w176,w132,w95,w377]),(1,[w248,w163,w14,w30,w146,w86]),(1,[w248,w163,w351,w14,w132,w425]),(1,[w248,w163,w351,w14,w146,w421]),(1,[w248,w163,w351,w132,w86,w89]),(1,[w248,w163,w351,w132,w424,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_1 : b6_24_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_24_2 : List State := [(1,[w248,w163,w351,w252,w132,w140]),(1,[w248,w163,w351,w252,w176,w132]),(1,[w248,w163,w351,w261,w132,w428]),(1,[w248,w163,w361,w368,w132,w95]),(1,[w248,w176,w132,w391,w49,w81]),(1,[w248,w351,w14,w36,w132,w320]),(1,[w248,w351,w14,w176,w132,w135]),(1,[w248,w351,w14,w176,w199,w107]),(1,[w248,w351,w14,w176,w368,w132]),(1,[w248,w351,w393,w14,w30,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_2 : b6_24_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_24_3 : List State := [(1,[w248,w393,w14,w30,w132,w382]),(1,[w326,w351,w167,w30,w132]),(1,[w351,w14,w30,w132,w307,w343]),(1,[w351,w14,w30,w307,w155,w107]),(1,[w351,w14,w30,w307,w221]),(1,[w351,w167,w30,w95,w107,w293]),(1,[w351,w167,w30,w95,w155,w107]),(1,[w351,w252,w30,w132,w49,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_3 : b6_24_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_25_0 : List State := [(1,[w3,w248,w163,w351,w30,w146]),(1,[w30,w132,w49,w95,w203,w81]),(1,[w124,w163,w351,w14,w261,w132]),(1,[w163,w14,w261,w132,w51,w81]),(1,[w163,w351,w14,w132,w86,w241]),(1,[w163,w351,w14,w132,w310]),(1,[w163,w351,w14,w261,w132,w289]),(1,[w163,w351,w14,w329,w132]),(1,[w163,w351,w252,w30,w107,w117]),(1,[w248,w14,w30,w135,w377,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_0 : b6_25_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_25_1 : List State := [(1,[w248,w30,w36,w132,w95,w382]),(1,[w248,w30,w132,w49,w81,w387]),(1,[w248,w163,w14,w30,w368,w152]),(1,[w248,w163,w30,w132,w49,w82]),(1,[w248,w163,w30,w132,w382,w428]),(1,[w248,w163,w30,w132,w421,w86]),(1,[w248,w163,w30,w368,w132,w97]),(1,[w248,w163,w351,w14,w32,w132]),(1,[w248,w163,w351,w14,w81,w334]),(1,[w248,w163,w351,w14,w176,w146])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_1 : b6_25_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_25_2 : List State := [(1,[w248,w163,w351,w14,w179,w132]),(1,[w248,w163,w351,w14,w368,w117]),(1,[w248,w163,w351,w14,w368,w221]),(1,[w248,w163,w351,w30,w129,w49]),(1,[w248,w163,w351,w49,w152,w428]),(1,[w248,w163,w351,w132,w140,w97]),(1,[w248,w163,w351,w176,w132,w97]),(1,[w248,w163,w351,w261,w132,w109]),(1,[w248,w163,w361,w368,w132,w81]),(1,[w248,w204,w351,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_2 : b6_25_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_25_3 : List State := [(1,[w248,w326,w351,w14,w30,w343]),(1,[w248,w351,w14,w30,w146,w320]),(1,[w248,w351,w14,w176,w107,w156]),(1,[w248,w351,w14,w176,w132,w51]),(1,[w248,w351,w14,w176,w132,w201]),(1,[w248,w351,w167,w30,w221,w95]),(1,[w248,w351,w176,w132,w49,w375]),(1,[w248,w351,w176,w132,w81,w86]),(1,[w248,w351,w176,w179,w132]),(1,[w248,w351,w393,w14,w132,w424])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_3 : b6_25_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_25_4 : List State := [(1,[w248,w351,w393,w14,w261,w132]),(1,[w248,w404,w14,w176,w132,w107]),(1,[w351,w14,w30,w95,w293,w156]),(1,[w351,w14,w30,w261,w132,w320]),(1,[w351,w14,w261,w132,w81,w320]),(1,[w351,w14,w261,w135,w95,w107]),(2,[w248,w404,w14,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_4 : b6_25_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_26_0 : List State := [(0,[w163,w351,w135,w49,w95,w110,w81]),(1,[w3,w163,w404,w30,w95,w107]),(1,[w163,w351,w30,w132,w428,w241]),(1,[w163,w351,w252,w307,w49,w81]),(1,[w163,w351,w261,w132,w270,w81]),(1,[w163,w351,w261,w221,w49,w81]),(1,[w248,w14,w30,w132,w91,w320]),(1,[w248,w163,w14,w30,w132,w410]),(1,[w248,w163,w14,w261,w368,w132]),(1,[w248,w163,w30,w132,w374,w421])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_0 : b6_26_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_26_1 : List State := [(1,[w248,w163,w30,w132,w382,w109]),(1,[w248,w163,w36,w132,w49,w84]),(1,[w248,w163,w351,w14,w30,w133]),(1,[w248,w163,w351,w14,w30,w148]),(1,[w248,w163,w351,w14,w307,w424]),(1,[w248,w163,w351,w30,w132,w194]),(1,[w248,w163,w351,w30,w132,w429]),(1,[w248,w163,w351,w252,w30,w117]),(1,[w248,w163,w351,w252,w30,w221]),(1,[w248,w163,w351,w361,w368,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_1 : b6_26_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_26_2 : List State := [(1,[w248,w163,w361,w30,w132,w421]),(1,[w248,w351,w14,w30,w199,w117]),(1,[w248,w351,w14,w176,w307,w107]),(1,[w248,w351,w167,w30,w95,w347]),(1,[w248,w351,w167,w30,w221,w81]),(1,[w248,w351,w167,w176,w95,w107]),(1,[w248,w351,w176,w132,w49,w421]),(1,[w248,w351,w176,w132,w112,w81]),(1,[w248,w351,w393,w14,w132,w86]),(1,[w252,w30,w132,w95,w377,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_2 : b6_26_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_26_3 : List State := [(1,[w324,w163,w30,w132,w49,w81]),(1,[w326,w351,w14,w30,w221,w107]),(1,[w351,w14,w30,w132,w206,w117]),(1,[w351,w14,w30,w132,w289,w293]),(1,[w351,w167,w30,w95,w107,w337]),(2,[w248,w163,w368,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_3 : b6_26_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_27_0 : List State := [(1,[w3,w248,w163,w30,w132,w377]),(1,[w14,w30,w307,w221,w49,w81]),(1,[w19,w163,w351,w14,w132,w117]),(1,[w163,w326,w351,w14,w30,w152]),(1,[w163,w351,w2,w14,w261,w132]),(1,[w163,w351,w14,w30,w117,w241]),(1,[w163,w351,w14,w30,w221,w241]),(1,[w163,w351,w14,w261,w132,w284]),(1,[w163,w351,w14,w261,w221]),(1,[w163,w351,w30,w132,w117,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_0 : b6_27_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_27_1 : List State := [(1,[w163,w351,w252,w30,w81,w117]),(1,[w163,w351,w261,w132,w269,w81]),(1,[w163,w404,w14,w30,w307]),(1,[w243,w248,w351,w14,w176,w132]),(1,[w248,w10,w163,w351,w30,w307]),(1,[w248,w14,w30,w132,w206,w382]),(1,[w248,w14,w30,w132,w382,w117]),(1,[w248,w14,w30,w132,w382,w400]),(1,[w248,w14,w30,w368,w132,w320]),(1,[w248,w30,w132,w95,w382,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_1 : b6_27_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_27_2 : List State := [(1,[w248,w163,w14,w132,w52,w86]),(1,[w248,w163,w14,w132,w421,w86]),(1,[w248,w163,w14,w140,w95,w382]),(1,[w248,w163,w351,w14,w30,w129]),(1,[w248,w163,w351,w14,w30,w138]),(1,[w248,w163,w351,w14,w30,w312]),(1,[w248,w163,w351,w14,w132,w427]),(1,[w248,w163,w351,w14,w261,w307]),(1,[w248,w163,w351,w14,w307,w86]),(1,[w248,w163,w351,w30,w107,w102])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_2 : b6_27_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_27_3 : List State := [(1,[w248,w163,w351,w30,w132,w384]),(1,[w248,w163,w351,w167,w30,w337]),(1,[w248,w163,w404,w14,w49,w152]),(1,[w248,w351,w14,w176,w132,w293]),(1,[w248,w351,w176,w36,w132,w49]),(1,[w248,w351,w176,w132,w81,w422]),(1,[w248,w361,w30,w132,w377,w107]),(1,[w248,w393,w14,w30,w146,w81]),(1,[w248,w404,w14,w30,w132,w117]),(1,[w248,w404,w14,w30,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_3 : b6_27_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_27_4 : List State := [(1,[w324,w163,w351,w14,w30,w132]),(1,[w326,w351,w14,w30,w132,w184]),(1,[w326,w351,w167,w132,w49,w81]),(1,[w351,w176,w132,w307,w49,w81]),(1,[w351,w261,w176,w132,w49,w81]),(1,[w351,w261,w329,w132,w49,w81]),(1,[w351,w361,w261,w132,w95,w107]),(2,[w248,w351,w176,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_4 : b6_27_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_28_0 : List State := [(1,[w3,w248,w163,w351,w30,w152]),(1,[w3,w248,w326,w351,w30,w132]),(1,[w7,w248,w163,w351,w30,w221]),(1,[w14,w261,w132,w49,w81,w320]),(1,[w14,w261,w132,w221,w49,w81]),(1,[w30,w391,w184,w95,w107,w81]),(1,[w163,w326,w351,w14,w132,w424]),(1,[w163,w326,w351,w14,w261,w132]),(1,[w163,w351,w14,w30,w132,w310]),(1,[w163,w351,w14,w30,w329,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_0 : b6_28_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_28_1 : List State := [(1,[w163,w351,w14,w132,w117,w424]),(1,[w163,w351,w14,w176,w132,w307]),(1,[w163,w351,w14,w261,w132,w113]),(1,[w163,w351,w14,w261,w132,w140]),(1,[w163,w351,w14,w261,w132,w146]),(1,[w163,w351,w14,w261,w132,w310]),(1,[w163,w351,w14,w261,w176,w132]),(1,[w163,w351,w14,w261,w329,w132]),(1,[w163,w351,w252,w30,w132,w269]),(1,[w163,w351,w361,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_1 : b6_28_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_28_2 : List State := [(1,[w248,w14,w30,w132,w86,w320]),(1,[w248,w14,w132,w377,w107,w424]),(1,[w248,w163,w14,w132,w374,w52]),(1,[w248,w163,w14,w132,w374,w421]),(1,[w248,w163,w30,w132,w97,w86]),(1,[w248,w163,w30,w132,w377,w86]),(1,[w248,w163,w30,w132,w382,w384]),(1,[w248,w163,w351,w13,w30,w132]),(1,[w248,w163,w351,w14,w132,w154]),(1,[w248,w163,w351,w14,w176,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_2 : b6_28_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_28_3 : List State := [(1,[w248,w163,w351,w30,w33,w132]),(1,[w248,w163,w351,w30,w132,w430]),(1,[w248,w163,w351,w126,w30,w132]),(1,[w248,w163,w351,w361,w30,w146]),(1,[w248,w163,w404,w30,w132,w428]),(1,[w248,w165,w351,w14,w30,w132]),(1,[w248,w326,w351,w167,w30,w132]),(1,[w248,w351,w14,w30,w307,w117]),(1,[w248,w351,w14,w30,w307,w221]),(1,[w248,w351,w167,w30,w95,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_3 : b6_28_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_28_4 : List State := [(1,[w248,w351,w167,w30,w107,w350]),(1,[w248,w351,w167,w176,w132]),(1,[w249,w163,w351,w30,w95,w107]),(1,[w252,w30,w132,w95,w107,w91]),(1,[w267,w163,w351,w14,w30,w132]),(1,[w326,w351,w167,w30,w132,w107]),(1,[w351,w14,w30,w307,w221,w107]),(1,[w351,w14,w176,w132,w95,w110]),(1,[w351,w167,w30,w135,w95,w107]),(1,[w351,w252,w30,w307,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_4 : b6_28_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_28_5 : List State := [(1,[w351,w261,w132,w95,w107,w428]),(2,[w326,w351,w14,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_5 : b6_28_5.all (holds 12 5 prev5) = true := by decide +kernel
def b6_29_0 : List State := [(0,[w351,w167,w30,w132,w49,w81,w117]),(1,[w3,w248,w163,w351,w30,w132]),(1,[w3,w248,w163,w351,w132,w424]),(1,[w3,w248,w163,w351,w261,w132]),(1,[w14,w30,w261,w132,w95,w382]),(1,[w163,w14,w261,w132,w86]),(1,[w163,w14,w261,w407,w132,w107]),(1,[w163,w14,w361,w261,w132,w95]),(1,[w163,w326,w351,w14,w132,w86]),(1,[w163,w351,w14,w30,w307,w155])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_0 : b6_29_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_29_1 : List State := [(1,[w163,w351,w14,w132,w117,w86]),(1,[w163,w351,w14,w261,w132,w112]),(1,[w163,w351,w14,w261,w132,w199]),(1,[w163,w351,w167,w30,w132,w241]),(1,[w243,w14,w30,w132,w377,w107]),(1,[w248,w104,w351,w14,w176,w132]),(1,[w248,w163,w14,w30,w132,w387]),(1,[w248,w163,w14,w30,w307,w91]),(1,[w248,w163,w14,w132,w377,w424]),(1,[w248,w163,w30,w368,w370,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_1 : b6_29_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_29_2 : List State := [(1,[w248,w163,w351,w14,w52,w146]),(1,[w248,w163,w351,w14,w132,w310]),(1,[w248,w163,w351,w14,w329,w132]),(1,[w248,w163,w351,w30,w117,w119]),(1,[w248,w163,w404,w30,w132,w109]),(1,[w248,w351,w14,w30,w132,w298]),(1,[w248,w351,w14,w30,w132,w343]),(1,[w248,w351,w14,w132,w224,w107]),(1,[w248,w351,w14,w176,w132,w337]),(1,[w248,w351,w14,w329,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_2 : b6_29_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_29_3 : List State := [(1,[w248,w351,w14,w361,w176,w132]),(1,[w248,w351,w30,w132,w97,w320]),(1,[w248,w351,w30,w176,w132,w86]),(1,[w248,w351,w176,w132,w95,w428]),(1,[w248,w351,w419,w14,w30,w132]),(1,[w252,w30,w132,w95,w107,w382]),(1,[w326,w351,w252,w30,w95,w107]),(1,[w351,w14,w30,w132,w307,w320]),(1,[w351,w14,w30,w301,w95,w107]),(1,[w351,w261,w132,w95,w107,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_3 : b6_29_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_29_4 : List State := [(2,[w163,w14,w261,w132,w377]),(2,[w163,w351,w252,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_4 : b6_29_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_30_0 : List State := [(1,[w14,w30,w132,w95,w382,w241]),(1,[w163,w14,w30,w261,w132,w377]),(1,[w163,w14,w361,w30,w261,w132]),(1,[w163,w14,w361,w261,w132,w81]),(1,[w163,w261,w132,w49,w382,w81]),(1,[w163,w351,w14,w30,w261,w221]),(1,[w248,w14,w30,w132,w98,w382]),(1,[w248,w163,w14,w30,w221,w377]),(1,[w248,w163,w14,w30,w307,w382]),(1,[w248,w163,w14,w30,w372,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_0 : b6_30_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_30_1 : List State := [(1,[w248,w163,w14,w132,w52,w84]),(1,[w248,w163,w14,w132,w421,w84]),(1,[w248,w163,w30,w132,w86,w88]),(1,[w248,w163,w351,w14,w422,w152]),(1,[w248,w163,w351,w30,w132,w207]),(1,[w248,w163,w351,w30,w132,w286]),(1,[w248,w163,w351,w93,w30,w132]),(1,[w248,w351,w14,w176,w132,w424]),(1,[w248,w351,w14,w329,w132,w81]),(1,[w248,w351,w14,w368,w396,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_1 : b6_30_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_30_2 : List State := [(1,[w248,w351,w167,w30,w49,w117]),(1,[w248,w351,w167,w30,w117]),(1,[w248,w351,w167,w30,w221]),(1,[w248,w351,w176,w132,w95,w109]),(1,[w248,w393,w14,w30,w368,w132]),(1,[w326,w351,w14,w30,w307,w95]),(1,[w326,w351,w14,w252,w30,w132]),(1,[w351,w14,w132,w224,w95,w107]),(1,[w351,w14,w176,w132,w95,w347]),(1,[w351,w14,w261,w132,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_2 : b6_30_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_30_3 : List State := [(1,[w351,w30,w132,w95,w107,w194]),(1,[w351,w30,w307,w221,w49,w81]),(2,[w3,w248,w351,w176,w132]),(2,[w326,w351,w14,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_3 : b6_30_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_31_0 : List State := [(1,[w14,w30,w132,w95,w107,w286]),(1,[w163,w14,w261,w407,w132]),(1,[w163,w30,w391,w95,w107,w86]),(1,[w163,w261,w132,w49,w51,w81]),(1,[w163,w326,w14,w30,w132,w91]),(1,[w163,w351,w14,w261,w132,w152]),(1,[w163,w351,w14,w261,w132,w375]),(1,[w163,w351,w30,w36,w132,w307]),(1,[w163,w404,w14,w30,w117]),(1,[w248,w14,w361,w176,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_0 : b6_31_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_31_1 : List State := [(1,[w248,w163,w36,w132,w52,w81]),(1,[w248,w163,w164,w351,w30,w132]),(1,[w248,w163,w351,w5,w30,w132]),(1,[w248,w163,w351,w14,w261,w117]),(1,[w248,w163,w351,w14,w261,w221]),(1,[w248,w163,w351,w30,w132,w290]),(1,[w248,w163,w351,w42,w132,w81]),(1,[w248,w163,w351,w361,w30,w152]),(1,[w248,w163,w361,w30,w132,w428]),(1,[w248,w163,w368,w36,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_1 : b6_31_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_31_2 : List State := [(1,[w248,w163,w404,w14,w30,w307]),(1,[w248,w351,w14,w30,w132,w224]),(1,[w248,w351,w14,w132,w224]),(1,[w248,w351,w14,w176,w132,w86]),(1,[w248,w351,w14,w176,w132,w206]),(1,[w248,w351,w14,w176,w132,w208]),(1,[w248,w351,w167,w36,w95,w107]),(1,[w248,w351,w176,w132,w49,w428]),(1,[w303,w163,w351,w14,w30,w132]),(1,[w326,w351,w14,w30,w132,w289])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_2 : b6_31_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_31_3 : List State := [(1,[w326,w351,w14,w30,w307,w81]),(1,[w351,w14,w261,w132,w155,w107]),(1,[w351,w261,w132,w49,w81,w320]),(1,[w351,w261,w132,w221,w49,w81]),(2,[w248,w163,w354,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_3 : b6_31_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_32_0 : List State := [(0,[w163,w351,w14,w132,w95,w110,w86]),(1,[w3,w248,w30,w132,w377,w107]),(1,[w3,w249,w163,w351,w30,w132]),(1,[w163,w14,w132,w49,w81,w236]),(1,[w163,w14,w261,w49,w81,w152]),(1,[w163,w326,w14,w30,w132,w382]),(1,[w163,w326,w404,w14,w30,w132]),(1,[w163,w351,w14,w132,w140,w117]),(1,[w163,w351,w14,w132,w307,w140]),(1,[w163,w351,w14,w132,w307,w310])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_0 : b6_32_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_32_1 : List State := [(1,[w163,w351,w14,w146,w81,w241]),(1,[w163,w351,w14,w176,w132,w117]),(1,[w163,w351,w14,w261,w41,w132]),(1,[w163,w351,w14,w261,w132,w52]),(1,[w163,w351,w14,w261,w132,w350]),(1,[w163,w351,w14,w261,w132,w421]),(1,[w163,w351,w30,w95,w107,w239]),(1,[w163,w404,w30,w95,w107,w428]),(1,[w163,w404,w252,w30,w95,w107]),(1,[w248,w14,w30,w132,w117,w387])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_1 : b6_32_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_32_2 : List State := [(1,[w248,w14,w176,w132,w95,w91]),(1,[w248,w163,w167,w30,w132,w377]),(1,[w248,w163,w351,w14,w30,w142]),(1,[w248,w163,w351,w14,w107,w154]),(1,[w248,w163,w351,w30,w36,w337]),(1,[w248,w163,w351,w30,w95,w114]),(1,[w248,w163,w351,w140,w95,w109]),(1,[w248,w163,w351,w361,w132,w424]),(1,[w248,w163,w351,w361,w261,w132]),(1,[w248,w163,w361,w30,w132,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_2 : b6_32_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_32_3 : List State := [(1,[w248,w186,w351,w30,w132,w49]),(1,[w248,w351,w176,w132,w49,w109]),(1,[w248,w351,w252,w30,w176,w132]),(1,[w248,w351,w393,w14,w49,w152]),(1,[w326,w351,w30,w221,w49,w81]),(1,[w351,w14,w132,w184,w81,w117]),(1,[w351,w14,w167,w30,w132,w117]),(1,[w351,w14,w176,w132,w95,w117]),(1,[w351,w14,w176,w132,w107,w350]),(2,[w248,w351,w14,w176,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_3 : b6_32_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_32_4 : List State := [(2,[w326,w351,w14,w30,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_4 : b6_32_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_33_0 : List State := [(1,[w3,w163,w351,w261,w132,w107]),(1,[w3,w248,w351,w393,w30,w132]),(1,[w14,w30,w132,w269,w81,w117]),(1,[w163,w351,w14,w30,w117,w337]),(1,[w163,w351,w14,w36,w132,w307]),(1,[w163,w351,w14,w261,w221,w95]),(1,[w163,w351,w261,w132,w107,w428]),(1,[w163,w404,w14,w30,w307,w95]),(1,[w163,w404,w14,w252,w30,w132]),(1,[w163,w404,w30,w95,w107,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_0 : b6_33_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_33_1 : List State := [(1,[w164,w351,w30,w132,w95,w107]),(1,[w248,w14,w30,w132,w95,w79]),(1,[w248,w14,w132,w140,w95,w382]),(1,[w248,w14,w176,w132,w91]),(1,[w248,w14,w361,w30,w132,w117]),(1,[w248,w14,w361,w30,w132,w221]),(1,[w248,w163,w14,w261,w132,w86]),(1,[w248,w163,w14,w406,w30,w132]),(1,[w248,w163,w30,w132,w109,w384]),(1,[w248,w163,w351,w30,w132,w239])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_1 : b6_33_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_33_2 : List State := [(1,[w248,w163,w351,w36,w132,w83]),(1,[w248,w163,w351,w361,w132,w86]),(1,[w248,w163,w361,w36,w95,w107]),(1,[w248,w163,w404,w14,w132,w140]),(1,[w248,w163,w404,w14,w176,w132]),(1,[w248,w186,w351,w14,w30,w132]),(1,[w248,w326,w351,w30,w36,w132]),(1,[w248,w351,w14,w30,w155,w117]),(1,[w248,w351,w14,w176,w107,w337]),(1,[w248,w351,w14,w176,w132,w422])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_2 : b6_33_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_33_3 : List State := [(1,[w248,w351,w176,w49,w146,w81]),(1,[w248,w351,w393,w30,w132,w428]),(1,[w248,w361,w30,w135,w95,w107]),(1,[w326,w351,w14,w30,w132,w284]),(1,[w326,w351,w30,w132,w269,w81]),(1,[w351,w14,w30,w132,w117,w298]),(1,[w351,w14,w30,w132,w221,w343]),(1,[w351,w14,w261,w132,w95,w199]),(1,[w351,w393,w261,w132,w49,w81]),(1,[w404,w14,w30,w307,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_3 : b6_33_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_33_4 : List State := [(2,[w163,w404,w252,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_4 : b6_33_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_34_0 : List State := [(0,[w163,w14,w391,w49,w98,w107,w81]),(1,[w3,w248,w351,w30,w176,w132]),(1,[w14,w252,w30,w132,w95,w382]),(1,[w46,w163,w351,w14,w261,w132]),(1,[w72,w248,w351,w14,w176,w132]),(1,[w163,w14,w30,w132,w307,w377]),(1,[w163,w14,w261,w132,w377,w107]),(1,[w163,w230,w14,w30,w132,w241]),(1,[w163,w351,w14,w261,w221,w81]),(1,[w163,w351,w30,w132,w117,w119])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_0 : b6_34_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_34_1 : List State := [(1,[w163,w351,w252,w261,w132,w107]),(1,[w163,w351,w261,w132,w49,w101]),(1,[w163,w351,w261,w132,w95,w97]),(1,[w163,w351,w261,w132,w107,w109]),(1,[w163,w404,w14,w30,w307,w81]),(1,[w230,w14,w30,w132,w95,w107]),(1,[w248,w14,w176,w132,w49,w91]),(1,[w248,w163,w14,w30,w132,w115]),(1,[w248,w163,w14,w30,w132,w380]),(1,[w248,w163,w14,w30,w377,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_1 : b6_34_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_34_2 : List State := [(1,[w248,w163,w30,w132,w86,w91]),(1,[w248,w163,w351,w14,w81,w154]),(1,[w248,w163,w351,w14,w132,w423]),(1,[w248,w163,w351,w30,w132,w431]),(1,[w248,w163,w351,w30,w307,w428]),(1,[w248,w163,w351,w167,w36,w132]),(1,[w248,w351,w14,w20,w176,w132]),(1,[w248,w351,w14,w132,w98,w110]),(1,[w248,w351,w14,w132,w424,w320]),(1,[w248,w351,w14,w176,w39,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_2 : b6_34_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_34_3 : List State := [(1,[w248,w351,w14,w176,w49,w146]),(1,[w248,w351,w14,w176,w132,w84]),(1,[w248,w351,w14,w176,w132,w155]),(1,[w248,w351,w14,w261,w132,w320]),(1,[w248,w351,w14,w368,w132,w117]),(1,[w248,w351,w14,w368,w132,w221]),(1,[w248,w351,w393,w30,w132,w109]),(1,[w248,w404,w393,w14,w30,w132]),(1,[w326,w351,w14,w30,w176,w132]),(1,[w326,w351,w14,w221,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_3 : b6_34_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_34_4 : List State := [(1,[w326,w351,w14,w261,w132,w49]),(1,[w351,w14,w30,w95,w206,w156]),(1,[w351,w14,w30,w176,w329,w132]),(1,[w351,w14,w176,w132,w49,w117]),(1,[w351,w14,w176,w132,w307,w49]),(1,[w351,w14,w261,w176,w132,w49]),(1,[w351,w14,w261,w329,w132,w49]),(1,[w351,w30,w132,w95,w107,w207]),(1,[w351,w30,w132,w95,w107,w286]),(1,[w351,w167,w30,w132,w155,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_4 : b6_34_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_34_5 : List State := [(2,[w163,w351,w14,w132,w236])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_5 : b6_34_5.all (holds 12 5 prev5) = true := by decide +kernel
def b6_35_0 : List State := [(0,[w163,w351,w14,w30,w132,w117,w86]),(0,[w351,w14,w30,w132,w49,w192,w117]),(1,[w3,w248,w163,w30,w132,w91]),(1,[w163,w14,w261,w132,w95,w86]),(1,[w163,w252,w361,w30,w95,w107]),(1,[w163,w261,w132,w49,w109,w81]),(1,[w163,w326,w351,w14,w49,w152]),(1,[w163,w351,w14,w30,w307,w289]),(1,[w163,w351,w14,w252,w30,w307]),(1,[w163,w351,w30,w36,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_0 : b6_35_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_35_1 : List State := [(1,[w163,w351,w30,w261,w132,w428]),(1,[w163,w351,w167,w261,w132,w95]),(1,[w163,w351,w261,w132,w81,w428]),(1,[w163,w404,w361,w30,w95,w107]),(1,[w248,w14,w30,w132,w95,w385]),(1,[w248,w163,w14,w30,w132,w412]),(1,[w248,w163,w14,w30,w364,w132]),(1,[w248,w163,w14,w30,w407,w132]),(1,[w248,w163,w14,w261,w407,w132]),(1,[w248,w163,w14,w368,w132,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_1 : b6_35_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_35_2 : List State := [(1,[w248,w163,w30,w368,w36,w132]),(1,[w248,w163,w351,w14,w49,w312]),(1,[w248,w163,w351,w14,w106,w132]),(1,[w248,w163,w351,w14,w117,w424]),(1,[w248,w163,w351,w14,w221,w424]),(1,[w248,w163,w351,w14,w333,w49]),(1,[w248,w163,w351,w30,w130,w81]),(1,[w248,w163,w351,w30,w307,w109]),(1,[w248,w163,w351,w176,w36,w132]),(1,[w248,w163,w361,w132,w49,w83])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_2 : b6_35_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_35_3 : List State := [(1,[w248,w163,w404,w14,w30,w117]),(1,[w248,w163,w404,w14,w30,w221]),(1,[w248,w252,w30,w132,w377,w107]),(1,[w248,w351,w14,w49,w152,w320]),(1,[w248,w351,w14,w176,w81,w337]),(1,[w248,w351,w14,w396,w132,w107]),(1,[w248,w351,w30,w95,w107,w338]),(1,[w248,w351,w30,w132,w221,w97]),(1,[w248,w351,w361,w30,w176,w132]),(1,[w326,w14,w30,w307,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_3 : b6_35_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_35_4 : List State := [(1,[w326,w351,w14,w30,w132,w199]),(1,[w326,w351,w14,w132,w269,w81]),(1,[w351,w14,w30,w95,w293,w206]),(1,[w351,w14,w30,w132,w95,w203]),(1,[w351,w14,w261,w132,w107,w206]),(1,[w351,w14,w261,w132,w221,w107]),(1,[w351,w30,w179,w132,w95,w107]),(1,[w351,w167,w30,w132,w117]),(1,[w351,w252,w261,w132,w95,w107]),(2,[w248,w351,w14,w132,w315])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_4 : b6_35_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_36_0 : List State := [(0,[w163,w351,w14,w132,w49,w81,w120]),(1,[w3,w248,w163,w30,w132,w382]),(1,[w163,w14,w30,w368,w132,w307]),(1,[w163,w14,w261,w132,w107,w91]),(1,[w163,w252,w30,w132,w269,w81]),(1,[w163,w261,w132,w49,w374,w81]),(1,[w163,w326,w351,w30,w132,w428]),(1,[w163,w351,w30,w261,w132,w109]),(1,[w163,w351,w167,w30,w261,w132]),(1,[w163,w351,w167,w261,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_0 : b6_36_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_36_1 : List State := [(1,[w163,w351,w252,w95,w107,w424]),(1,[w163,w351,w261,w49,w81,w337]),(1,[w163,w351,w261,w132,w49,w97]),(1,[w163,w351,w261,w132,w97]),(1,[w163,w351,w261,w132,w100,w81]),(1,[w163,w404,w14,w30,w132,w284]),(1,[w163,w404,w30,w132,w269,w81]),(1,[w248,w14,w30,w132,w117,w86]),(1,[w248,w14,w30,w132,w221,w86]),(1,[w248,w163,w14,w132,w86,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_1 : b6_36_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_36_2 : List State := [(1,[w248,w163,w252,w361,w30,w132]),(1,[w248,w163,w351,w14,w30,w134]),(1,[w248,w163,w351,w14,w30,w149]),(1,[w248,w163,w351,w14,w45,w132]),(1,[w248,w163,w351,w14,w117,w86]),(1,[w248,w163,w351,w14,w221,w86]),(1,[w248,w163,w351,w14,w311,w81]),(1,[w248,w163,w351,w132,w51,w86]),(1,[w248,w163,w351,w167,w146,w81]),(1,[w248,w163,w354,w30,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_2 : b6_36_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_36_3 : List State := [(1,[w248,w163,w404,w361,w30,w132]),(1,[w248,w351,w14,w176,w132,w184]),(1,[w248,w351,w393,w14,w30,w307]),(1,[w351,w14,w30,w132,w284,w117]),(1,[w351,w14,w176,w132,w201,w107]),(1,[w351,w30,w132,w269,w81,w117]),(1,[w351,w167,w30,w221,w95,w107]),(1,[w351,w393,w14,w261,w132,w107]),(2,[w248,w163,w351,w14,w154]),(2,[w248,w351,w14,w396,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_3 : b6_36_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_36_4 : List State := [(2,[w351,w14,w261,w132,w117]),(2,[w351,w14,w261,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_4 : b6_36_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_37_0 : List State := [(0,[w163,w351,w30,w135,w95,w107,w86]),(1,[w7,w248,w351,w30,w132,w221]),(1,[w9,w163,w351,w14,w261,w132]),(1,[w14,w261,w132,w95,w382,w81]),(1,[w163,w14,w261,w132,w49,w86]),(1,[w163,w14,w261,w132,w107,w382]),(1,[w163,w30,w307,w135,w49,w81]),(1,[w163,w326,w351,w30,w132,w109]),(1,[w163,w351,w14,w36,w132,w117]),(1,[w163,w351,w14,w261,w81,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_0 : b6_37_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_37_1 : List State := [(1,[w163,w351,w14,w261,w132,w53]),(1,[w163,w351,w14,w261,w132,w98]),(1,[w163,w351,w14,w261,w132,w291]),(1,[w163,w351,w14,w261,w132,w428]),(1,[w163,w351,w252,w95,w107,w86]),(1,[w163,w351,w361,w261,w132,w107]),(1,[w163,w404,w14,w261,w132,w49]),(1,[w248,w30,w36,w132,w377,w107]),(1,[w248,w57,w351,w14,w176,w132]),(1,[w248,w163,w14,w30,w132,w89])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_1 : b6_37_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_37_2 : List State := [(1,[w248,w163,w14,w30,w368,w307]),(1,[w248,w163,w14,w368,w36,w132]),(1,[w248,w163,w30,w132,w428,w91]),(1,[w248,w163,w351,w14,w64,w132]),(1,[w248,w163,w351,w30,w86,w154]),(1,[w248,w163,w351,w30,w97,w117]),(1,[w248,w163,w354,w14,w30,w132]),(1,[w248,w351,w14,w176,w132,w193]),(1,[w248,w351,w30,w176,w179,w132]),(1,[w248,w351,w167,w132,w49,w192])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_2 : b6_37_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_37_3 : List State := [(1,[w248,w351,w167,w176,w132,w107]),(1,[w248,w351,w396,w132,w49,w81]),(1,[w248,w393,w14,w30,w132,w86]),(1,[w351,w14,w30,w132,w117,w212]),(1,[w351,w30,w132,w95,w107,w239]),(1,[w351,w252,w30,w132,w95,w382]),(1,[w351,w252,w30,w132,w107,w117]),(1,[w351,w261,w36,w132,w95,w107]),(2,[w163,w14,w261,w132,w91]),(2,[w248,w351,w361,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_3 : b6_37_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_38_0 : List State := [(1,[w3,w351,w176,w132,w95,w107]),(1,[w14,w30,w132,w307,w95,w382]),(1,[w163,w14,w30,w261,w132,w91]),(1,[w163,w14,w261,w132,w81,w91]),(1,[w163,w261,w132,w135,w49,w81]),(1,[w163,w261,w368,w132,w49,w81]),(1,[w163,w326,w14,w30,w368,w132]),(1,[w163,w351,w14,w261,w132,w109]),(1,[w163,w351,w252,w30,w95,w206]),(1,[w163,w351,w329,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_38_0 : b6_38_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_38_1 : List State := [(1,[w163,w404,w14,w132,w269,w81]),(1,[w248,w30,w132,w95,w97,w382]),(1,[w248,w30,w132,w377,w97,w107]),(1,[w248,w30,w135,w95,w107,w86]),(1,[w248,w159,w351,w14,w176,w132]),(1,[w248,w162,w351,w14,w30,w132]),(1,[w248,w162,w351,w14,w132,w424]),(1,[w248,w163,w14,w30,w117,w91]),(1,[w248,w163,w14,w30,w221,w91]),(1,[w248,w163,w351,w14,w30,w144])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_38_1 : b6_38_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_38_2 : List State := [(1,[w248,w163,w351,w14,w30,w311]),(1,[w248,w163,w361,w368,w132,w49]),(1,[w248,w176,w132,w49,w374,w81]),(1,[w248,w351,w1,w14,w176,w132]),(1,[w248,w351,w30,w132,w96,w107]),(1,[w248,w351,w176,w132,w269,w81]),(1,[w248,w351,w176,w132,w428]),(1,[w248,w351,w393,w14,w132,w140]),(1,[w248,w351,w393,w14,w176,w132]),(1,[w248,w404,w14,w176,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_38_2 : b6_38_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_38_3 : List State := [(1,[w248,w404,w419,w14,w30,w132]),(1,[w351,w14,w30,w132,w117,w320]),(1,[w351,w14,w30,w221,w95,w156]),(1,[w351,w176,w132,w95,w107,w86]),(1,[w351,w244,w30,w132,w95,w107]),(1,[w351,w252,w328,w30,w95,w107]),(2,[w163,w14,w261,w132,w382]),(2,[w163,w404,w14,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_38_3 : b6_38_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_39_0 : List State := [(1,[w14,w30,w132,w49,w284,w117]),(1,[w163,w14,w30,w261,w132,w382]),(1,[w163,w30,w391,w49,w81,w117]),(1,[w163,w261,w132,w49,w81,w83]),(1,[w163,w326,w351,w14,w30,w307]),(1,[w163,w351,w14,w252,w30,w117]),(1,[w163,w351,w30,w132,w269,w284]),(1,[w163,w351,w30,w132,w307,w428]),(1,[w163,w351,w252,w368,w95,w107]),(1,[w167,w30,w132,w95,w377,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_0 : b6_39_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_39_1 : List State := [(1,[w248,w159,w163,w30,w132,w86]),(1,[w248,w163,w14,w30,w221,w382]),(1,[w248,w163,w14,w140,w377,w107]),(1,[w248,w163,w351,w14,w140,w117]),(1,[w248,w163,w351,w14,w140,w221]),(1,[w248,w163,w351,w14,w307,w140]),(1,[w248,w163,w351,w14,w307,w310]),(1,[w248,w163,w351,w30,w132,w349]),(1,[w248,w163,w351,w132,w109,w424]),(1,[w248,w163,w351,w167,w368,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_1 : b6_39_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_39_2 : List State := [(1,[w248,w163,w351,w361,w49,w152]),(1,[w248,w163,w361,w30,w132,w374]),(1,[w248,w163,w366,w14,w30,w132]),(1,[w248,w164,w351,w30,w95,w107]),(1,[w248,w190,w351,w14,w30,w132]),(1,[w248,w215,w163,w14,w30,w132]),(1,[w248,w351,w14,w30,w307,w343]),(1,[w248,w351,w14,w176,w179,w132]),(1,[w248,w351,w14,w176,w307,w95]),(1,[w248,w351,w167,w30,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_2 : b6_39_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_39_3 : List State := [(1,[w248,w351,w167,w30,w132,w221]),(1,[w248,w351,w167,w30,w221,w49]),(1,[w248,w351,w176,w132,w109]),(1,[w248,w404,w14,w176,w132,w81]),(1,[w249,w163,w351,w30,w132,w107]),(1,[w326,w351,w14,w30,w221,w95]),(1,[w326,w351,w252,w132,w49,w81]),(1,[w351,w14,w30,w132,w199,w206]),(1,[w351,w14,w176,w329,w132]),(1,[w351,w252,w30,w132,w81,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_3 : b6_39_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_39_4 : List State := [(2,[w248,w351,w176,w132,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_4 : b6_39_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_40_0 : List State := [(1,[w3,w163,w351,w30,w132,w241]),(1,[w3,w248,w163,w351,w30,w307]),(1,[w6,w248,w351,w14,w176,w132]),(1,[w163,w14,w30,w368,w132,w117]),(1,[w163,w14,w261,w132,w49,w84]),(1,[w163,w351,w30,w132,w307,w109]),(1,[w243,w163,w351,w14,w261,w132]),(1,[w248,w163,w167,w30,w132,w91]),(1,[w248,w163,w351,w12,w30,w132]),(1,[w248,w163,w351,w14,w132,w194])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_0 : b6_40_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_40_1 : List State := [(1,[w248,w163,w351,w14,w176,w307]),(1,[w248,w163,w351,w30,w49,w340]),(1,[w248,w163,w351,w244,w30,w132]),(1,[w248,w163,w351,w261,w132,w97]),(1,[w248,w163,w351,w328,w30,w132]),(1,[w248,w163,w351,w368,w132,w428]),(1,[w248,w168,w351,w14,w30,w132]),(1,[w248,w326,w351,w14,w30,w337]),(1,[w248,w351,w14,w30,w135,w117]),(1,[w248,w351,w14,w30,w176,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_1 : b6_40_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_40_2 : List State := [(1,[w248,w351,w14,w176,w132,w289]),(1,[w248,w351,w14,w176,w307,w81]),(1,[w248,w351,w14,w176,w337]),(1,[w326,w351,w14,w30,w221,w81]),(1,[w326,w351,w14,w176,w95,w107]),(1,[w326,w351,w252,w30,w132,w107]),(1,[w351,w14,w132,w95,w107,w236]),(1,[w351,w252,w30,w132,w95,w156]),(1,[w404,w14,w261,w132,w95,w107]),(2,[w163,w351,w252,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_2 : b6_40_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_40_3 : List State := [(2,[w248,w163,w361,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_3 : b6_40_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_41_0 : List State := [(0,[w14,w30,w391,w49,w95,w107,w192]),(1,[w6,w248,w163,w30,w132,w86]),(1,[w14,w30,w261,w132,w377,w107]),(1,[w163,w14,w30,w132,w377,w241]),(1,[w163,w14,w261,w132,w49,w285]),(1,[w163,w326,w351,w14,w132,w140]),(1,[w163,w326,w351,w14,w176,w132]),(1,[w163,w326,w351,w14,w329,w132]),(1,[w163,w351,w14,w132,w269,w284]),(1,[w163,w351,w167,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_0 : b6_41_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_41_1 : List State := [(1,[w163,w351,w252,w30,w132,w241]),(1,[w163,w351,w252,w140,w95,w107]),(1,[w167,w30,w132,w95,w107,w91]),(1,[w248,w163,w14,w30,w368,w117]),(1,[w248,w163,w14,w30,w368,w221]),(1,[w248,w163,w167,w30,w132,w382]),(1,[w248,w163,w351,w14,w128,w132]),(1,[w248,w163,w351,w132,w86,w428]),(1,[w248,w163,w351,w167,w30,w146]),(1,[w248,w163,w351,w368,w132,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_1 : b6_41_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_41_2 : List State := [(1,[w248,w163,w358,w14,w30,w132]),(1,[w248,w351,w14,w30,w206,w117]),(1,[w248,w351,w167,w261,w95,w107]),(1,[w248,w351,w393,w361,w30,w132]),(1,[w326,w351,w167,w30,w132,w95]),(1,[w351,w14,w30,w307,w221,w95]),(2,[w351,w14,w176,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_2 : b6_41_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_42_0 : List State := [(1,[w3,w248,w163,w30,w368,w132]),(1,[w3,w248,w163,w351,w132,w140]),(1,[w3,w248,w163,w351,w176,w132]),(1,[w163,w14,w30,w95,w107,w412]),(1,[w163,w14,w30,w132,w307,w91]),(1,[w163,w14,w261,w407,w132,w95]),(1,[w163,w351,w8,w30,w132,w241]),(1,[w163,w351,w14,w30,w265,w132]),(1,[w163,w351,w14,w261,w37,w132]),(1,[w163,w351,w30,w132,w97,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_0 : b6_42_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_42_1 : List State := [(1,[w163,w351,w252,w30,w199,w107]),(1,[w163,w404,w252,w132,w49,w81]),(1,[w167,w30,w132,w95,w107,w382]),(1,[w243,w351,w14,w30,w132,w117]),(1,[w248,w14,w30,w132,w377,w399]),(1,[w248,w14,w30,w132,w380,w107]),(1,[w248,w163,w14,w132,w84,w86]),(1,[w248,w163,w351,w14,w30,w298]),(1,[w248,w163,w351,w14,w30,w343]),(1,[w248,w163,w351,w14,w33,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_1 : b6_42_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_42_2 : List State := [(1,[w248,w163,w351,w14,w42,w132]),(1,[w248,w163,w351,w30,w49,w122]),(1,[w248,w163,w361,w132,w51,w81]),(1,[w248,w163,w368,w36,w132,w107]),(1,[w248,w351,w14,w30,w117,w158]),(1,[w248,w351,w14,w30,w132,w387]),(1,[w248,w351,w14,w132,w224,w95]),(1,[w248,w351,w14,w167,w176,w132]),(1,[w248,w351,w14,w176,w132,w284]),(1,[w248,w351,w30,w95,w200,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_2 : b6_42_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_42_3 : List State := [(1,[w248,w351,w30,w131,w95,w107]),(1,[w249,w163,w351,w30,w132]),(1,[w252,w30,w132,w95,w107,w86]),(1,[w252,w30,w368,w132,w95,w107]),(1,[w326,w14,w261,w132,w49,w81]),(1,[w326,w351,w167,w30,w132,w81]),(1,[w351,w14,w30,w132,w117,w241]),(1,[w351,w14,w30,w132,w221,w241]),(1,[w351,w14,w30,w307,w221,w81]),(1,[w351,w14,w261,w132,w98,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_3 : b6_42_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_42_4 : List State := [(1,[w351,w14,w261,w132,w291,w107]),(1,[w351,w30,w132,w49,w284,w117]),(1,[w351,w252,w36,w132,w95,w107]),(2,[w163,w351,w261,w132,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_4 : b6_42_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_43_0 : List State := [(1,[w10,w163,w351,w30,w132,w307]),(1,[w30,w132,w49,w196,w107,w81]),(1,[w163,w14,w30,w95,w410,w107]),(1,[w163,w14,w30,w132,w307,w382]),(1,[w163,w14,w261,w407,w132,w81]),(1,[w163,w14,w361,w261,w132,w49]),(1,[w163,w14,w406,w30,w95,w107]),(1,[w163,w261,w264,w132,w49,w81]),(1,[w163,w261,w407,w132,w49,w81]),(1,[w163,w326,w351,w14,w30,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_0 : b6_43_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_43_1 : List State := [(1,[w163,w326,w351,w14,w30,w221]),(1,[w163,w351,w14,w256,w30,w132]),(1,[w163,w351,w14,w261,w132,w110]),(1,[w163,w351,w14,w261,w132,w295]),(1,[w163,w351,w14,w261,w132,w307]),(1,[w163,w351,w30,w132,w109,w241]),(1,[w163,w351,w261,w132,w49,w192]),(1,[w163,w404,w14,w30,w95,w347]),(1,[w163,w404,w14,w176,w95,w107]),(1,[w163,w404,w252,w30,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_1 : b6_43_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_43_2 : List State := [(1,[w248,w14,w30,w95,w382,w337]),(1,[w248,w14,w30,w132,w382,w320]),(1,[w248,w163,w14,w30,w307,w86]),(1,[w248,w163,w14,w30,w382,w117]),(1,[w248,w163,w14,w146,w81,w91]),(1,[w248,w163,w351,w4,w30,w132]),(1,[w248,w163,w351,w14,w30,w121]),(1,[w248,w163,w351,w14,w132,w315]),(1,[w248,w163,w351,w14,w140,w391]),(1,[w248,w163,w351,w30,w117,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_2 : b6_43_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_43_3 : List State := [(1,[w248,w163,w351,w30,w132,w114]),(1,[w248,w163,w351,w30,w221,w428]),(1,[w248,w163,w351,w361,w30,w307]),(1,[w248,w351,w14,w132,w224,w81]),(1,[w248,w351,w14,w176,w132,w113]),(1,[w248,w351,w14,w176,w132,w140]),(1,[w248,w351,w14,w176,w132,w146]),(1,[w248,w351,w14,w176,w329,w132]),(1,[w248,w351,w14,w329,w132,w49]),(1,[w248,w351,w167,w30,w107,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_3 : b6_43_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_43_4 : List State := [(1,[w248,w393,w14,w30,w49,w152]),(1,[w248,w404,w14,w30,w132,w320]),(1,[w351,w14,w30,w132,w196,w107]),(1,[w351,w14,w30,w132,w289,w199]),(1,[w351,w167,w132,w95,w107,w424]),(1,[w351,w252,w30,w95,w107,w320]),(1,[w351,w393,w14,w30,w132,w241]),(2,[w163,w351,w261,w132,w109]),(2,[w351,w393,w14,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_4 : b6_43_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_44_0 : List State := [(1,[w3,w248,w163,w351,w30,w117]),(1,[w3,w248,w163,w351,w30,w221]),(1,[w125,w248,w163,w351,w30,w132]),(1,[w163,w261,w132,w49,w81,w91]),(1,[w163,w326,w351,w361,w30,w132]),(1,[w163,w351,w252,w30,w307,w107]),(1,[w163,w351,w328,w30,w95,w107]),(1,[w163,w351,w361,w30,w132,w241]),(1,[w163,w354,w30,w132,w95,w107]),(1,[w248,w14,w361,w176,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_0 : b6_44_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_44_1 : List State := [(1,[w248,w15,w351,w14,w176,w132]),(1,[w248,w163,w14,w361,w30,w337]),(1,[w248,w163,w252,w30,w132,w377]),(1,[w248,w163,w351,w14,w132,w286]),(1,[w248,w163,w351,w14,w176,w117]),(1,[w248,w163,w351,w14,w176,w221]),(1,[w248,w163,w351,w14,w396,w132]),(1,[w248,w163,w351,w30,w100,w113]),(1,[w248,w163,w351,w30,w109,w337]),(1,[w248,w163,w351,w30,w132,w432])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_1 : b6_44_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_44_2 : List State := [(1,[w248,w163,w351,w30,w221,w109]),(1,[w248,w163,w351,w30,w370,w132]),(1,[w248,w163,w351,w105,w30,w132]),(1,[w248,w163,w351,w167,w30,w152]),(1,[w248,w163,w361,w36,w132,w107]),(1,[w248,w163,w404,w30,w132,w97]),(1,[w248,w351,w14,w30,w307,w320]),(1,[w248,w351,w14,w132,w221,w224]),(1,[w248,w351,w14,w167,w30,w117]),(1,[w248,w351,w14,w167,w30,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_2 : b6_44_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_44_3 : List State := [(1,[w248,w351,w14,w176,w132,w112]),(1,[w248,w351,w14,w176,w132,w199]),(1,[w248,w351,w176,w132,w107,w428]),(1,[w326,w351,w14,w30,w307,w49]),(1,[w326,w351,w176,w132,w49,w81]),(1,[w351,w14,w252,w30,w132,w117]),(1,[w351,w167,w132,w95,w107,w86]),(1,[w351,w167,w368,w132,w95,w107]),(1,[w351,w252,w30,w95,w199,w107]),(2,[w163,w14,w261,w368,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_3 : b6_44_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_44_4 : List State := [(2,[w163,w351,w252,w30,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_4 : b6_44_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_45_0 : List State := [(0,[w163,w351,w30,w135,w49,w81,w117]),(1,[w14,w30,w132,w95,w107,w288]),(1,[w14,w30,w132,w95,w289,w382]),(1,[w62,w248,w351,w14,w176,w132]),(1,[w104,w163,w351,w14,w261,w132]),(1,[w124,w248,w163,w14,w30,w391]),(1,[w163,w14,w30,w261,w368,w132]),(1,[w163,w14,w261,w132,w52,w81]),(1,[w163,w326,w14,w30,w132,w86]),(1,[w163,w351,w14,w132,w310,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_0 : b6_45_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_45_1 : List State := [(1,[w163,w351,w14,w261,w132,w347]),(1,[w163,w351,w14,w261,w132,w374]),(1,[w163,w351,w14,w329,w132,w107]),(1,[w163,w351,w14,w361,w261,w132]),(1,[w163,w351,w252,w49,w81,w117]),(1,[w163,w351,w252,w132,w49,w284]),(1,[w163,w404,w14,w30,w95,w117]),(1,[w163,w404,w14,w30,w107,w350]),(1,[w248,w14,w30,w176,w132,w377]),(1,[w248,w14,w30,w307,w95,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_1 : b6_45_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_45_2 : List State := [(1,[w248,w14,w132,w140,w377,w107]),(1,[w248,w14,w361,w176,w132]),(1,[w248,w14,w361,w176,w132,w81]),(1,[w248,w163,w14,w361,w370,w132]),(1,[w248,w163,w30,w132,w51,w83]),(1,[w248,w163,w30,w132,w97,w379]),(1,[w248,w163,w30,w132,w377,w379]),(1,[w248,w163,w351,w14,w30,w150]),(1,[w248,w163,w351,w30,w132,w200]),(1,[w248,w163,w351,w30,w152,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_2 : b6_45_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_45_3 : List State := [(1,[w248,w163,w351,w167,w132,w424]),(1,[w248,w163,w351,w167,w261,w132]),(1,[w248,w163,w351,w361,w132,w140]),(1,[w248,w163,w351,w361,w176,w132]),(1,[w248,w163,w361,w30,w132,w391]),(1,[w248,w163,w368,w132,w374,w81]),(1,[w248,w326,w14,w361,w30,w132]),(1,[w248,w326,w351,w30,w132,w86]),(1,[w248,w351,w167,w30,w81,w117]),(1,[w248,w351,w176,w132,w49,w101])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_3 : b6_45_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_45_4 : List State := [(1,[w248,w351,w176,w132,w95,w97]),(1,[w248,w351,w176,w132,w107,w109]),(1,[w248,w351,w176,w179,w132,w107]),(1,[w248,w368,w36,w132,w95,w107]),(1,[w351,w14,w30,w132,w293,w206]),(1,[w351,w14,w132,w310,w95,w107]),(1,[w351,w167,w30,w132,w98,w107]),(1,[w351,w252,w30,w95,w107,w156]),(1,[w393,w14,w261,w132,w49,w81]),(2,[w248,w163,w361,w368,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_4 : b6_45_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_46_0 : List State := [(1,[w3,w163,w351,w261,w132,w95]),(1,[w14,w252,w30,w132,w377,w107]),(1,[w163,w351,w14,w30,w289,w117]),(1,[w163,w351,w30,w132,w95,w108]),(1,[w163,w351,w261,w36,w132]),(1,[w163,w361,w30,w391,w95,w107]),(1,[w163,w404,w30,w36,w95,w107]),(1,[w248,w30,w135,w49,w81,w117]),(1,[w248,w163,w132,w49,w421,w83]),(1,[w248,w163,w351,w14,w30,w212])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_0 : b6_46_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_46_1 : List State := [(1,[w248,w163,w351,w14,w30,w216]),(1,[w248,w163,w351,w14,w30,w340]),(1,[w248,w163,w351,w14,w36,w337]),(1,[w248,w163,w351,w30,w36,w146]),(1,[w248,w163,w351,w30,w112,w101]),(1,[w248,w163,w351,w36,w132,w51]),(1,[w248,w163,w351,w52,w146,w81]),(1,[w248,w163,w351,w167,w132,w86]),(1,[w248,w176,w132,w49,w81,w91]),(1,[w248,w249,w163,w351,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_1 : b6_46_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_46_2 : List State := [(1,[w248,w351,w14,w176,w132,w152]),(1,[w248,w351,w14,w176,w132,w375]),(1,[w248,w351,w176,w132,w81,w428]),(1,[w248,w351,w404,w14,w176,w132]),(1,[w351,w14,w264,w132,w95,w107]),(1,[w351,w176,w132,w49,w81,w117]),(2,[w326,w351,w167,w30,w132]),(2,[w351,w14,w30,w307,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_2 : b6_46_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_47_0 : List State := [(1,[w3,w163,w351,w30,w261,w132]),(1,[w3,w163,w351,w261,w132,w81]),(1,[w14,w261,w132,w95,w377,w107]),(1,[w72,w163,w351,w14,w261,w132]),(1,[w163,w351,w14,w261,w132,w55]),(1,[w163,w351,w14,w261,w132,w117]),(1,[w163,w351,w14,w261,w132,w221]),(1,[w163,w351,w14,w261,w132,w270]),(1,[w163,w351,w14,w261,w221,w49]),(1,[w163,w351,w252,w261,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_0 : b6_47_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_47_1 : List State := [(1,[w163,w404,w14,w30,w49,w117]),(1,[w163,w404,w14,w30,w307,w49]),(1,[w248,w14,w30,w132,w377,w110]),(1,[w248,w14,w176,w132,w107,w91]),(1,[w248,w30,w132,w49,w81,w418]),(1,[w248,w163,w30,w132,w135,w86]),(1,[w248,w163,w30,w368,w132,w86]),(1,[w248,w163,w167,w30,w368,w132]),(1,[w248,w163,w351,w14,w84,w152]),(1,[w248,w163,w351,w47,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_1 : b6_47_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_47_2 : List State := [(1,[w248,w163,w351,w176,w132,w86]),(1,[w248,w163,w351,w361,w30,w117]),(1,[w248,w163,w351,w361,w30,w221]),(1,[w248,w163,w361,w30,w132,w97]),(1,[w248,w163,w361,w30,w132,w377]),(1,[w248,w163,w361,w132,w374,w81]),(1,[w248,w326,w351,w14,w36,w132]),(1,[w248,w351,w14,w30,w132,w76]),(1,[w248,w351,w14,w176,w41,w132]),(1,[w248,w351,w14,w176,w132,w52])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_2 : b6_47_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_47_3 : List State := [(1,[w248,w351,w14,w176,w132,w350]),(1,[w248,w351,w14,w176,w132,w421]),(1,[w248,w351,w176,w49,w81,w337]),(1,[w248,w351,w176,w132,w49,w97]),(1,[w248,w351,w176,w132,w100,w81]),(1,[w351,w14,w132,w49,w192,w117]),(1,[w351,w14,w176,w132,w107,w117]),(1,[w351,w14,w176,w329,w132,w107]),(1,[w351,w14,w261,w132,w95,w110]),(1,[w351,w14,w261,w132,w95,w295])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_3 : b6_47_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_47_4 : List State := [(1,[w351,w252,w30,w132,w117]),(2,[w163,w351,w14,w132,w310]),(2,[w163,w351,w14,w329,w132]),(2,[w248,w351,w176,w179,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_4 : b6_47_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_48_0 : List State := [(1,[w3,w248,w351,w14,w176,w132]),(1,[w14,w261,w132,w95,w382]),(1,[w163,w14,w261,w132,w49,w284]),(1,[w163,w14,w261,w132,w377,w81]),(1,[w163,w351,w30,w132,w117,w428]),(1,[w163,w351,w252,w30,w261,w132]),(1,[w163,w351,w252,w261,w132,w81]),(1,[w163,w351,w261,w36,w132,w107]),(1,[w163,w404,w14,w36,w95,w107]),(1,[w248,w14,w176,w132,w107,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_0 : b6_48_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_48_1 : List State := [(1,[w248,w30,w132,w95,w382,w428]),(1,[w248,w163,w14,w30,w117,w387]),(1,[w248,w163,w14,w368,w132,w424]),(1,[w248,w163,w351,w14,w30,w122]),(1,[w248,w163,w351,w14,w30,w143]),(1,[w248,w163,w351,w14,w132,w392]),(1,[w248,w163,w351,w14,w146,w83]),(1,[w248,w163,w351,w146,w81,w428]),(1,[w248,w163,w352,w14,w30,w132]),(1,[w248,w351,w14,w30,w156,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_1 : b6_48_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_48_2 : List State := [(1,[w248,w351,w14,w396,w132,w95]),(1,[w248,w351,w30,w95,w107,w318]),(1,[w261,w132,w49,w377,w107,w81]),(1,[w351,w14,w30,w221,w95,w206]),(1,[w351,w14,w261,w132,w221,w95]),(1,[w351,w167,w132,w140,w95,w107]),(1,[w351,w167,w176,w132,w95,w107]),(1,[w404,w14,w30,w95,w107,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_2 : b6_48_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_49_0 : List State := [(1,[w14,w261,w132,w95,w107,w91]),(1,[w23,w163,w351,w14,w261,w132]),(1,[w163,w14,w261,w132,w49,w113]),(1,[w163,w351,w14,w30,w132,w120]),(1,[w163,w351,w167,w261,w132,w49]),(1,[w163,w361,w36,w132,w95,w107]),(1,[w248,w14,w30,w132,w377,w347]),(1,[w248,w14,w176,w132,w81,w91]),(1,[w248,w14,w361,w30,w132,w320]),(1,[w248,w30,w132,w95,w382,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_0 : b6_49_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_49_1 : List State := [(1,[w248,w163,w14,w132,w86,w424]),(1,[w248,w163,w30,w132,w377,w428]),(1,[w248,w163,w351,w30,w36,w152]),(1,[w248,w163,w404,w167,w30,w132]),(1,[w248,w322,w351,w14,w30,w132]),(1,[w248,w326,w351,w14,w146,w81]),(1,[w248,w351,w14,w396,w132,w81]),(1,[w248,w351,w30,w132,w86,w320]),(1,[w248,w351,w252,w176,w132,w107]),(1,[w248,w351,w393,w30,w132,w97])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_1 : b6_49_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_49_2 : List State := [(1,[w248,w361,w368,w132,w95,w107]),(1,[w326,w351,w14,w30,w132,w307]),(1,[w326,w351,w30,w132,w49,w192]),(1,[w326,w351,w252,w30,w132]),(1,[w351,w14,w30,w176,w132,w307]),(1,[w351,w14,w30,w199,w155,w107]),(1,[w351,w14,w30,w261,w176,w132]),(1,[w351,w14,w30,w261,w329,w132]),(1,[w351,w14,w176,w132,w81,w117]),(1,[w351,w14,w176,w391,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_2 : b6_49_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_49_3 : List State := [(1,[w351,w14,w261,w132,w95,w347]),(1,[w351,w14,w261,w132,w221,w81]),(1,[w351,w252,w30,w132,w377,w107]),(1,[w351,w393,w14,w261,w132,w95]),(1,[w404,w14,w30,w95,w199,w107]),(2,[w163,w351,w14,w261,w221]),(2,[w163,w404,w14,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_3 : b6_49_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_50_0 : List State := [(1,[w3,w248,w164,w351,w30,w132]),(1,[w14,w30,w132,w307,w377,w107]),(1,[w14,w261,w132,w95,w107,w382]),(1,[w163,w14,w261,w132,w107,w86]),(1,[w163,w351,w14,w20,w261,w132]),(1,[w163,w351,w14,w30,w152,w241]),(1,[w163,w351,w261,w132,w109,w81]),(1,[w163,w351,w261,w264,w132,w107]),(1,[w163,w351,w361,w261,w132,w95]),(1,[w163,w404,w14,w407,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_0 : b6_50_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_50_1 : List State := [(1,[w248,w163,w14,w30,w132,w379]),(1,[w248,w163,w30,w132,w377,w109]),(1,[w248,w163,w351,w14,w31,w132]),(1,[w248,w163,w351,w30,w307,w97]),(1,[w248,w163,w351,w261,w36,w132]),(1,[w248,w163,w361,w30,w132,w83]),(1,[w248,w164,w351,w30,w132,w107]),(1,[w248,w197,w351,w14,w30,w132]),(1,[w248,w351,w14,w28,w132,w320]),(1,[w248,w351,w14,w368,w132,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_1 : b6_50_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_50_2 : List State := [(1,[w248,w351,w30,w176,w132,w428]),(1,[w248,w351,w167,w132,w184,w81]),(1,[w248,w351,w167,w176,w132,w95]),(1,[w248,w404,w167,w30,w95,w107]),(1,[w252,w30,w132,w49,w81,w117]),(1,[w351,w14,w176,w132,w95,w156]),(1,[w351,w167,w30,w132,w95,w110]),(1,[w351,w252,w30,w308,w95,w107]),(1,[w351,w261,w132,w95,w97,w107]),(1,[w351,w393,w14,w30,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_2 : b6_50_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_50_3 : List State := [(1,[w351,w393,w14,w261,w132,w81]),(2,[w163,w351,w361,w261,w132]),(2,[w248,w351,w167,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_3 : b6_50_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_51_0 : List State := [(0,[w14,w176,w391,w49,w95,w107,w81]),(1,[w3,w248,w351,w176,w132,w107]),(1,[w163,w14,w30,w132,w117,w91]),(1,[w163,w351,w14,w261,w132,w101]),(1,[w163,w351,w14,w261,w132,w391]),(1,[w163,w351,w30,w261,w132,w97]),(1,[w163,w351,w261,w132,w374,w81]),(1,[w163,w351,w361,w30,w261,w132]),(1,[w163,w351,w361,w261,w132,w81]),(1,[w248,w14,w30,w132,w377,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_0 : b6_51_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_51_1 : List State := [(1,[w248,w14,w30,w132,w382,w387]),(1,[w248,w14,w176,w132,w49,w84]),(1,[w248,w30,w132,w95,w382,w384]),(1,[w248,w163,w14,w49,w374,w152]),(1,[w248,w163,w14,w361,w36,w132]),(1,[w248,w163,w351,w14,w86,w154]),(1,[w248,w163,w351,w14,w368,w337]),(1,[w248,w163,w351,w30,w337,w86]),(1,[w248,w163,w351,w36,w132,w424]),(1,[w248,w163,w351,w49,w84,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_1 : b6_51_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_51_2 : List State := [(1,[w248,w163,w351,w132,w83,w86]),(1,[w248,w351,w11,w30,w132,w320]),(1,[w248,w351,w14,w30,w155,w156]),(1,[w248,w351,w14,w132,w86,w320]),(1,[w248,w351,w30,w176,w132,w109]),(1,[w248,w351,w132,w49,w81,w315]),(1,[w248,w351,w167,w30,w289,w107]),(1,[w248,w351,w167,w176,w132,w81]),(1,[w248,w351,w252,w30,w132,w117]),(1,[w248,w351,w252,w30,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_2 : b6_51_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_51_3 : List State := [(1,[w326,w351,w14,w132,w49,w192]),(1,[w326,w351,w14,w176,w132,w107]),(1,[w351,w14,w261,w132,w95,w117]),(1,[w351,w14,w261,w132,w107,w350]),(1,[w351,w252,w30,w95,w155,w107]),(2,[w163,w14,w261,w132,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_3 : b6_51_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_52_0 : List State := [(0,[w351,w14,w30,w132,w95,w107,w194]),(1,[w6,w163,w261,w132,w49,w81]),(1,[w163,w14,w30,w261,w132,w86]),(1,[w163,w14,w261,w132,w49,w375]),(1,[w163,w14,w261,w132,w81,w86]),(1,[w163,w326,w351,w30,w132,w97]),(1,[w163,w326,w351,w328,w30,w132]),(1,[w163,w351,w14,w30,w132,w158]),(1,[w163,w351,w14,w132,w140,w241]),(1,[w163,w351,w14,w176,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_0 : b6_52_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_52_1 : List State := [(1,[w163,w351,w261,w132,w49,w51]),(1,[w163,w404,w14,w30,w132,w307]),(1,[w248,w14,w261,w132,w95,w382]),(1,[w248,w19,w351,w14,w132,w117]),(1,[w248,w30,w132,w377,w379,w107]),(1,[w248,w163,w14,w30,w117,w86]),(1,[w248,w163,w14,w30,w221,w86]),(1,[w248,w163,w14,w368,w132,w84]),(1,[w248,w163,w252,w30,w132,w91]),(1,[w248,w163,w351,w14,w146,w192])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_1 : b6_52_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_52_2 : List State := [(1,[w248,w163,w351,w14,w269,w152]),(1,[w248,w163,w351,w30,w81,w121]),(1,[w248,w163,w351,w30,w131,w132]),(1,[w248,w163,w351,w30,w132,w108]),(1,[w248,w163,w351,w132,w51,w52]),(1,[w248,w163,w351,w167,w49,w152]),(1,[w248,w163,w351,w252,w30,w337]),(1,[w248,w326,w351,w14,w368,w132]),(1,[w248,w351,w14,w30,w117,w212]),(1,[w248,w351,w14,w176,w81,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_2 : b6_52_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_52_3 : List State := [(1,[w248,w351,w14,w176,w132,w53]),(1,[w248,w351,w14,w176,w132,w98]),(1,[w248,w351,w14,w176,w132,w428]),(1,[w248,w351,w30,w132,w428,w320]),(1,[w248,w351,w167,w30,w95,w293]),(1,[w248,w351,w167,w30,w132,w192]),(1,[w248,w351,w361,w176,w132,w107]),(1,[w248,w404,w14,w176,w132,w49]),(1,[w249,w163,w351,w30,w132,w95]),(1,[w351,w14,w30,w132,w184,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_3 : b6_52_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_52_4 : List State := [(1,[w351,w14,w30,w221,w199,w107]),(1,[w351,w14,w176,w132,w95,w241]),(1,[w351,w167,w30,w132,w95,w347]),(1,[w351,w167,w132,w49,w81,w117]),(2,[w248,w351,w167,w30,w117]),(2,[w248,w351,w167,w30,w221]),(2,[w351,w14,w261,w132,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_4 : b6_52_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_53_0 : List State := [(1,[w3,w248,w351,w30,w132,w117]),(1,[w3,w248,w351,w30,w132,w221]),(1,[w6,w163,w351,w14,w261,w132]),(1,[w163,w14,w261,w132,w112,w81]),(1,[w163,w14,w261,w368,w132,w107]),(1,[w163,w351,w14,w261,w132,w97]),(1,[w163,w351,w14,w261,w132,w377]),(1,[w163,w351,w14,w261,w337]),(1,[w163,w351,w132,w49,w81,w236]),(1,[w163,w351,w261,w49,w81,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_0 : b6_53_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_53_1 : List State := [(1,[w248,w14,w30,w176,w132,w91]),(1,[w248,w19,w163,w351,w14,w132]),(1,[w248,w163,w14,w30,w132,w102]),(1,[w248,w163,w14,w30,w371,w132]),(1,[w248,w163,w14,w361,w146,w81]),(1,[w248,w163,w30,w132,w391,w86]),(1,[w248,w163,w252,w30,w132,w382]),(1,[w248,w163,w351,w30,w146,w86]),(1,[w248,w326,w14,w30,w132,w377]),(1,[w248,w326,w351,w252,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_1 : b6_53_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_53_2 : List State := [(1,[w248,w351,w14,w30,w117,w320]),(1,[w248,w351,w14,w30,w221,w320]),(1,[w248,w351,w14,w176,w132,w109]),(1,[w248,w351,w14,w176,w307,w49]),(1,[w248,w351,w30,w132,w109,w117]),(1,[w248,w351,w252,w176,w132]),(1,[w248,w351,w393,w14,w396,w132]),(1,[w249,w163,w351,w30,w132,w81]),(1,[w326,w351,w14,w30,w132,w221]),(1,[w326,w351,w14,w30,w221,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_2 : b6_53_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_53_3 : List State := [(1,[w326,w351,w252,w30,w132,w95]),(1,[w351,w14,w30,w176,w132,w117]),(1,[w351,w14,w261,w132,w49,w117]),(1,[w351,w252,w30,w95,w107,w337]),(2,[w163,w14,w261,w407,w132]),(2,[w163,w404,w14,w30,w117]),(2,[w248,w351,w14,w132,w224])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_3 : b6_53_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_54_0 : List State := [(1,[w3,w163,w326,w351,w30,w132]),(1,[w163,w14,w30,w261,w407,w132]),(1,[w163,w14,w261,w132,w81,w422]),(1,[w163,w252,w30,w95,w377,w107]),(1,[w163,w261,w132,w49,w97,w81]),(1,[w163,w261,w132,w49,w377,w81]),(1,[w163,w326,w351,w14,w30,w343]),(1,[w163,w351,w1,w14,w261,w132]),(1,[w163,w351,w14,w261,w132,w269]),(1,[w163,w351,w261,w132,w81,w83])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_0 : b6_54_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_54_1 : List State := [(1,[w163,w351,w393,w14,w261,w132]),(1,[w163,w404,w30,w95,w97,w107]),(1,[w248,w14,w30,w176,w132,w382]),(1,[w248,w30,w132,w377,w107,w86]),(1,[w248,w92,w351,w14,w176,w132]),(1,[w248,w163,w14,w132,w86,w89]),(1,[w248,w163,w30,w132,w109,w91]),(1,[w248,w163,w132,w51,w52,w81]),(1,[w248,w163,w351,w14,w161,w132]),(1,[w248,w163,w351,w30,w40,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_1 : b6_54_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_54_2 : List State := [(1,[w248,w163,w351,w30,w132,w346]),(1,[w248,w163,w351,w30,w337,w338]),(1,[w248,w163,w351,w132,w83,w84]),(1,[w248,w163,w351,w167,w179,w132]),(1,[w248,w163,w404,w30,w36,w132]),(1,[w248,w215,w163,w14,w30,w221]),(1,[w248,w326,w351,w14,w30,w146]),(1,[w248,w351,w14,w30,w176,w146]),(1,[w248,w351,w14,w30,w199,w206]),(1,[w248,w351,w167,w95,w107,w424])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_2 : b6_54_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_54_3 : List State := [(1,[w248,w351,w176,w132,w49,w192]),(1,[w248,w351,w176,w132,w97]),(1,[w248,w351,w361,w30,w132,w117]),(1,[w248,w351,w361,w30,w132,w221]),(1,[w248,w351,w393,w167,w30,w132]),(1,[w326,w14,w30,w132,w49,w284]),(1,[w326,w351,w14,w261,w132]),(1,[w326,w351,w252,w30,w132,w81]),(1,[w351,w14,w176,w132,w49,w241]),(1,[w351,w14,w176,w132,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_3 : b6_54_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_54_4 : List State := [(1,[w351,w14,w261,w176,w132]),(1,[w351,w14,w261,w329,w132]),(1,[w351,w167,w30,w132,w95,w117]),(1,[w351,w167,w30,w132,w107,w350])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_4 : b6_54_4.all (holds 12 5 prev5) = true := by decide +kernel
def b6_55_0 : List State := [(1,[w3,w248,w163,w351,w33,w132]),(1,[w163,w351,w30,w36,w132,w241]),(1,[w163,w351,w30,w132,w307,w97]),(1,[w163,w351,w261,w132,w97,w107]),(1,[w167,w30,w368,w132,w95,w107]),(1,[w248,w29,w163,w351,w14,w337]),(1,[w248,w163,w14,w132,w140,w377]),(1,[w248,w163,w14,w176,w132,w377]),(1,[w248,w163,w351,w14,w94,w132]),(1,[w248,w163,w351,w36,w132,w84])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_55_0 : b6_55_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_55_1 : List State := [(1,[w248,w163,w351,w176,w179,w132]),(1,[w248,w163,w361,w30,w132,w91]),(1,[w248,w163,w368,w36,w132,w95]),(1,[w248,w163,w368,w132,w49,w84]),(1,[w248,w167,w30,w132,w95,w382]),(1,[w248,w351,w14,w30,w221,w156]),(1,[w248,w351,w14,w132,w95,w315]),(1,[w248,w351,w167,w30,w132,w320]),(1,[w248,w351,w167,w95,w107,w86]),(1,[w259,w163,w351,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_55_1 : b6_55_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_55_2 : List State := [(1,[w326,w351,w14,w261,w95,w107]),(1,[w326,w351,w167,w30,w132,w49]),(1,[w351,w14,w30,w307,w221,w49]),(1,[w351,w14,w176,w95,w107,w156]),(1,[w351,w252,w30,w95,w107,w206]),(1,[w351,w252,w30,w135,w95,w107]),(2,[w248,w14,w176,w132,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_55_2 : b6_55_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_56_0 : List State := [(1,[w163,w14,w30,w132,w307,w86]),(1,[w163,w14,w30,w132,w382,w117]),(1,[w163,w14,w261,w407,w132,w49]),(1,[w163,w252,w30,w95,w107,w91]),(1,[w163,w351,w14,w30,w261,w337]),(1,[w163,w351,w14,w30,w337,w241]),(1,[w163,w351,w14,w261,w132,w83]),(1,[w163,w351,w261,w132,w95,w86]),(1,[w163,w351,w261,w132,w184,w81]),(1,[w163,w404,w14,w30,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_0 : b6_56_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_56_1 : List State := [(1,[w163,w404,w252,w30,w132,w95]),(1,[w248,w14,w176,w132,w52,w81]),(1,[w248,w66,w30,w132,w49,w81]),(1,[w248,w163,w14,w30,w132,w103]),(1,[w248,w163,w14,w361,w368,w132]),(1,[w248,w163,w351,w14,w48,w132]),(1,[w248,w163,w351,w132,w52,w86]),(1,[w248,w163,w351,w167,w30,w307]),(1,[w248,w163,w351,w368,w132,w97]),(1,[w248,w163,w361,w30,w132,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_1 : b6_56_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_56_2 : List State := [(1,[w248,w163,w368,w36,w132,w81]),(1,[w248,w351,w14,w132,w224,w49]),(1,[w326,w351,w30,w307,w49,w81]),(1,[w351,w167,w30,w132,w49,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_2 : b6_56_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_57_0 : List State := [(0,[w163,w14,w30,w391,w95,w107,w86]),(1,[w3,w248,w163,w404,w30,w132]),(1,[w3,w351,w261,w132,w95,w107]),(1,[w14,w30,w132,w377,w107,w241]),(1,[w92,w163,w351,w14,w261,w132]),(1,[w159,w30,w132,w95,w107,w86]),(1,[w163,w252,w30,w95,w107,w382]),(1,[w163,w326,w351,w167,w30,w132]),(1,[w163,w351,w14,w30,w307,w221]),(1,[w163,w351,w14,w36,w132,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_0 : b6_57_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_57_1 : List State := [(1,[w163,w351,w14,w132,w95,w236]),(1,[w163,w351,w252,w30,w307,w95]),(1,[w163,w351,w404,w252,w30,w132]),(1,[w163,w404,w252,w30,w132,w81]),(1,[w248,w14,w30,w132,w107,w80]),(1,[w248,w14,w30,w307,w377,w107]),(1,[w248,w23,w351,w14,w176,w132]),(1,[w248,w66,w351,w14,w30,w132]),(1,[w248,w163,w14,w30,w107,w102]),(1,[w248,w163,w14,w30,w132,w384])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_1 : b6_57_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_57_2 : List State := [(1,[w248,w163,w34,w132,w49,w81]),(1,[w248,w163,w351,w14,w261,w337]),(1,[w248,w163,w354,w30,w95,w107]),(1,[w248,w163,w361,w30,w36,w132]),(1,[w248,w163,w361,w36,w132,w95]),(1,[w248,w163,w363,w14,w30,w132]),(1,[w248,w167,w30,w95,w377,w107]),(1,[w248,w326,w351,w14,w30,w152]),(1,[w248,w351,w14,w30,w176,w152]),(1,[w248,w351,w14,w30,w199,w155])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_2 : b6_57_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_57_3 : List State := [(1,[w248,w351,w14,w132,w49,w315]),(1,[w248,w351,w14,w176,w37,w132]),(1,[w248,w351,w14,w176,w132,w185]),(1,[w248,w351,w14,w176,w132,w315]),(1,[w248,w351,w30,w132,w117,w86]),(1,[w248,w351,w30,w132,w221,w86]),(1,[w248,w351,w167,w368,w95,w107]),(1,[w351,w30,w132,w184,w81,w117]),(1,[w351,w167,w30,w222,w95,w107]),(2,[w351,w167,w30,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_3 : b6_57_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_58_0 : List State := [(1,[w3,w248,w163,w354,w30,w132]),(1,[w62,w163,w351,w14,w261,w132]),(1,[w163,w14,w361,w30,w132,w307]),(1,[w163,w14,w361,w261,w132]),(1,[w163,w351,w14,w30,w132,w343]),(1,[w163,w351,w14,w30,w146,w241]),(1,[w163,w351,w14,w132,w310,w95]),(1,[w163,w351,w14,w167,w261,w132]),(1,[w163,w351,w14,w261,w132,w100]),(1,[w163,w351,w14,w329,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_0 : b6_58_0.all (holds 12 5 prev5) = true := by decide +kernel
def b6_58_1 : List State := [(1,[w163,w351,w252,w30,w307,w81]),(1,[w163,w351,w261,w132,w49,w86]),(1,[w163,w351,w261,w132,w86]),(1,[w163,w404,w14,w261,w95,w107]),(1,[w248,w14,w30,w132,w387]),(1,[w248,w14,w361,w176,w132,w49]),(1,[w248,w163,w14,w361,w30,w146]),(1,[w248,w163,w30,w36,w132,w377]),(1,[w248,w163,w351,w14,w30,w137]),(1,[w248,w163,w351,w14,w30,w333])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_1 : b6_58_1.all (holds 12 5 prev5) = true := by decide +kernel
def b6_58_2 : List State := [(1,[w248,w163,w351,w14,w74,w132]),(1,[w248,w163,w351,w14,w132,w88]),(1,[w248,w163,w351,w14,w132,w426]),(1,[w248,w163,w351,w14,w152,w424]),(1,[w248,w163,w351,w14,w370,w132]),(1,[w248,w163,w351,w132,w97,w424]),(1,[w248,w163,w351,w167,w132,w140]),(1,[w248,w163,w351,w167,w176,w132]),(1,[w248,w163,w357,w14,w30,w132]),(1,[w248,w163,w361,w36,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_2 : b6_58_2.all (holds 12 5 prev5) = true := by decide +kernel
def b6_58_3 : List State := [(1,[w248,w174,w351,w14,w30,w132]),(1,[w248,w326,w351,w14,w132,w424]),(1,[w248,w326,w351,w14,w261,w132]),(1,[w248,w351,w14,w30,w221,w135]),(1,[w248,w351,w14,w30,w329,w132]),(1,[w248,w351,w14,w132,w117,w424]),(1,[w248,w351,w14,w132,w221,w424]),(1,[w248,w351,w14,w146,w81,w320]),(1,[w248,w351,w14,w176,w132,w110]),(1,[w248,w351,w14,w176,w132,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_3 : b6_58_3.all (holds 12 5 prev5) = true := by decide +kernel
def b6_58_4 : List State := [(1,[w248,w351,w14,w176,w396,w132]),(1,[w248,w351,w14,w261,w176,w132]),(1,[w248,w351,w14,w261,w329,w132]),(1,[w248,w351,w14,w329,w132]),(1,[w248,w351,w176,w179,w132,w95]),(1,[w250,w163,w30,w132,w49,w81]),(1,[w326,w351,w14,w307,w49,w81]),(1,[w351,w14,w176,w132,w117]),(1,[w351,w176,w329,w132,w49,w81]),(2,[w163,w351,w261,w132,w97])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_4 : b6_58_4.all (holds 12 5 prev5) = true := by decide +kernel
def table6 : List (List State) := [(b6_0_0 ++ b6_0_1 ++ b6_0_2 ++ b6_0_3),(b6_1_0 ++ b6_1_1 ++ b6_1_2 ++ b6_1_3),(b6_2_0 ++ b6_2_1 ++ b6_2_2 ++ b6_2_3),(b6_3_0 ++ b6_3_1 ++ b6_3_2 ++ b6_3_3 ++ b6_3_4),(b6_4_0 ++ b6_4_1 ++ b6_4_2 ++ b6_4_3),(b6_5_0 ++ b6_5_1 ++ b6_5_2 ++ b6_5_3 ++ b6_5_4),(b6_6_0 ++ b6_6_1 ++ b6_6_2 ++ b6_6_3),(b6_7_0 ++ b6_7_1 ++ b6_7_2 ++ b6_7_3 ++ b6_7_4),(b6_8_0 ++ b6_8_1 ++ b6_8_2 ++ b6_8_3 ++ b6_8_4),(b6_9_0 ++ b6_9_1 ++ b6_9_2 ++ b6_9_3 ++ b6_9_4),(b6_10_0 ++ b6_10_1 ++ b6_10_2 ++ b6_10_3 ++ b6_10_4),(b6_11_0 ++ b6_11_1 ++ b6_11_2 ++ b6_11_3 ++ b6_11_4),(b6_12_0 ++ b6_12_1 ++ b6_12_2 ++ b6_12_3 ++ b6_12_4),(b6_13_0 ++ b6_13_1 ++ b6_13_2 ++ b6_13_3),(b6_14_0 ++ b6_14_1 ++ b6_14_2 ++ b6_14_3),(b6_15_0 ++ b6_15_1 ++ b6_15_2 ++ b6_15_3 ++ b6_15_4),(b6_16_0 ++ b6_16_1 ++ b6_16_2 ++ b6_16_3 ++ b6_16_4),(b6_17_0 ++ b6_17_1 ++ b6_17_2 ++ b6_17_3),(b6_18_0 ++ b6_18_1 ++ b6_18_2 ++ b6_18_3),(b6_19_0 ++ b6_19_1 ++ b6_19_2 ++ b6_19_3 ++ b6_19_4),(b6_20_0 ++ b6_20_1 ++ b6_20_2 ++ b6_20_3 ++ b6_20_4),(b6_21_0 ++ b6_21_1 ++ b6_21_2 ++ b6_21_3 ++ b6_21_4),(b6_22_0 ++ b6_22_1 ++ b6_22_2 ++ b6_22_3),(b6_23_0 ++ b6_23_1 ++ b6_23_2 ++ b6_23_3 ++ b6_23_4),(b6_24_0 ++ b6_24_1 ++ b6_24_2 ++ b6_24_3),(b6_25_0 ++ b6_25_1 ++ b6_25_2 ++ b6_25_3 ++ b6_25_4),(b6_26_0 ++ b6_26_1 ++ b6_26_2 ++ b6_26_3),(b6_27_0 ++ b6_27_1 ++ b6_27_2 ++ b6_27_3 ++ b6_27_4),(b6_28_0 ++ b6_28_1 ++ b6_28_2 ++ b6_28_3 ++ b6_28_4 ++ b6_28_5),(b6_29_0 ++ b6_29_1 ++ b6_29_2 ++ b6_29_3 ++ b6_29_4),(b6_30_0 ++ b6_30_1 ++ b6_30_2 ++ b6_30_3),(b6_31_0 ++ b6_31_1 ++ b6_31_2 ++ b6_31_3),(b6_32_0 ++ b6_32_1 ++ b6_32_2 ++ b6_32_3 ++ b6_32_4),(b6_33_0 ++ b6_33_1 ++ b6_33_2 ++ b6_33_3 ++ b6_33_4),(b6_34_0 ++ b6_34_1 ++ b6_34_2 ++ b6_34_3 ++ b6_34_4 ++ b6_34_5),(b6_35_0 ++ b6_35_1 ++ b6_35_2 ++ b6_35_3 ++ b6_35_4),(b6_36_0 ++ b6_36_1 ++ b6_36_2 ++ b6_36_3 ++ b6_36_4),(b6_37_0 ++ b6_37_1 ++ b6_37_2 ++ b6_37_3),(b6_38_0 ++ b6_38_1 ++ b6_38_2 ++ b6_38_3),(b6_39_0 ++ b6_39_1 ++ b6_39_2 ++ b6_39_3 ++ b6_39_4),(b6_40_0 ++ b6_40_1 ++ b6_40_2 ++ b6_40_3),(b6_41_0 ++ b6_41_1 ++ b6_41_2),(b6_42_0 ++ b6_42_1 ++ b6_42_2 ++ b6_42_3 ++ b6_42_4),(b6_43_0 ++ b6_43_1 ++ b6_43_2 ++ b6_43_3 ++ b6_43_4),(b6_44_0 ++ b6_44_1 ++ b6_44_2 ++ b6_44_3 ++ b6_44_4),(b6_45_0 ++ b6_45_1 ++ b6_45_2 ++ b6_45_3 ++ b6_45_4),(b6_46_0 ++ b6_46_1 ++ b6_46_2),(b6_47_0 ++ b6_47_1 ++ b6_47_2 ++ b6_47_3 ++ b6_47_4),(b6_48_0 ++ b6_48_1 ++ b6_48_2),(b6_49_0 ++ b6_49_1 ++ b6_49_2 ++ b6_49_3),(b6_50_0 ++ b6_50_1 ++ b6_50_2 ++ b6_50_3),(b6_51_0 ++ b6_51_1 ++ b6_51_2 ++ b6_51_3),(b6_52_0 ++ b6_52_1 ++ b6_52_2 ++ b6_52_3 ++ b6_52_4),(b6_53_0 ++ b6_53_1 ++ b6_53_2 ++ b6_53_3),(b6_54_0 ++ b6_54_1 ++ b6_54_2 ++ b6_54_3 ++ b6_54_4),(b6_55_0 ++ b6_55_1 ++ b6_55_2),(b6_56_0 ++ b6_56_1 ++ b6_56_2),(b6_57_0 ++ b6_57_1 ++ b6_57_2 ++ b6_57_3),(b6_58_0 ++ b6_58_1 ++ b6_58_2 ++ b6_58_3 ++ b6_58_4)]
def prev6 := atBucket table6
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid6 : table6.all (fun b => b.all (holds 12 5 prev5)) = true := by
  exact (consOK (joinOK (joinOK (joinOK cb6_0_0 cb6_0_1) cb6_0_2) cb6_0_3) (consOK (joinOK (joinOK (joinOK cb6_1_0 cb6_1_1) cb6_1_2) cb6_1_3) (consOK (joinOK (joinOK (joinOK cb6_2_0 cb6_2_1) cb6_2_2) cb6_2_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_3_0 cb6_3_1) cb6_3_2) cb6_3_3) cb6_3_4) (consOK (joinOK (joinOK (joinOK cb6_4_0 cb6_4_1) cb6_4_2) cb6_4_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_5_0 cb6_5_1) cb6_5_2) cb6_5_3) cb6_5_4) (consOK (joinOK (joinOK (joinOK cb6_6_0 cb6_6_1) cb6_6_2) cb6_6_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_7_0 cb6_7_1) cb6_7_2) cb6_7_3) cb6_7_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_8_0 cb6_8_1) cb6_8_2) cb6_8_3) cb6_8_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_9_0 cb6_9_1) cb6_9_2) cb6_9_3) cb6_9_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_10_0 cb6_10_1) cb6_10_2) cb6_10_3) cb6_10_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_11_0 cb6_11_1) cb6_11_2) cb6_11_3) cb6_11_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_12_0 cb6_12_1) cb6_12_2) cb6_12_3) cb6_12_4) (consOK (joinOK (joinOK (joinOK cb6_13_0 cb6_13_1) cb6_13_2) cb6_13_3) (consOK (joinOK (joinOK (joinOK cb6_14_0 cb6_14_1) cb6_14_2) cb6_14_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_15_0 cb6_15_1) cb6_15_2) cb6_15_3) cb6_15_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_16_0 cb6_16_1) cb6_16_2) cb6_16_3) cb6_16_4) (consOK (joinOK (joinOK (joinOK cb6_17_0 cb6_17_1) cb6_17_2) cb6_17_3) (consOK (joinOK (joinOK (joinOK cb6_18_0 cb6_18_1) cb6_18_2) cb6_18_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_19_0 cb6_19_1) cb6_19_2) cb6_19_3) cb6_19_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_20_0 cb6_20_1) cb6_20_2) cb6_20_3) cb6_20_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_21_0 cb6_21_1) cb6_21_2) cb6_21_3) cb6_21_4) (consOK (joinOK (joinOK (joinOK cb6_22_0 cb6_22_1) cb6_22_2) cb6_22_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_23_0 cb6_23_1) cb6_23_2) cb6_23_3) cb6_23_4) (consOK (joinOK (joinOK (joinOK cb6_24_0 cb6_24_1) cb6_24_2) cb6_24_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_25_0 cb6_25_1) cb6_25_2) cb6_25_3) cb6_25_4) (consOK (joinOK (joinOK (joinOK cb6_26_0 cb6_26_1) cb6_26_2) cb6_26_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_27_0 cb6_27_1) cb6_27_2) cb6_27_3) cb6_27_4) (consOK (joinOK (joinOK (joinOK (joinOK (joinOK cb6_28_0 cb6_28_1) cb6_28_2) cb6_28_3) cb6_28_4) cb6_28_5) (consOK (joinOK (joinOK (joinOK (joinOK cb6_29_0 cb6_29_1) cb6_29_2) cb6_29_3) cb6_29_4) (consOK (joinOK (joinOK (joinOK cb6_30_0 cb6_30_1) cb6_30_2) cb6_30_3) (consOK (joinOK (joinOK (joinOK cb6_31_0 cb6_31_1) cb6_31_2) cb6_31_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_32_0 cb6_32_1) cb6_32_2) cb6_32_3) cb6_32_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_33_0 cb6_33_1) cb6_33_2) cb6_33_3) cb6_33_4) (consOK (joinOK (joinOK (joinOK (joinOK (joinOK cb6_34_0 cb6_34_1) cb6_34_2) cb6_34_3) cb6_34_4) cb6_34_5) (consOK (joinOK (joinOK (joinOK (joinOK cb6_35_0 cb6_35_1) cb6_35_2) cb6_35_3) cb6_35_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_36_0 cb6_36_1) cb6_36_2) cb6_36_3) cb6_36_4) (consOK (joinOK (joinOK (joinOK cb6_37_0 cb6_37_1) cb6_37_2) cb6_37_3) (consOK (joinOK (joinOK (joinOK cb6_38_0 cb6_38_1) cb6_38_2) cb6_38_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_39_0 cb6_39_1) cb6_39_2) cb6_39_3) cb6_39_4) (consOK (joinOK (joinOK (joinOK cb6_40_0 cb6_40_1) cb6_40_2) cb6_40_3) (consOK (joinOK (joinOK cb6_41_0 cb6_41_1) cb6_41_2) (consOK (joinOK (joinOK (joinOK (joinOK cb6_42_0 cb6_42_1) cb6_42_2) cb6_42_3) cb6_42_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_43_0 cb6_43_1) cb6_43_2) cb6_43_3) cb6_43_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_44_0 cb6_44_1) cb6_44_2) cb6_44_3) cb6_44_4) (consOK (joinOK (joinOK (joinOK (joinOK cb6_45_0 cb6_45_1) cb6_45_2) cb6_45_3) cb6_45_4) (consOK (joinOK (joinOK cb6_46_0 cb6_46_1) cb6_46_2) (consOK (joinOK (joinOK (joinOK (joinOK cb6_47_0 cb6_47_1) cb6_47_2) cb6_47_3) cb6_47_4) (consOK (joinOK (joinOK cb6_48_0 cb6_48_1) cb6_48_2) (consOK (joinOK (joinOK (joinOK cb6_49_0 cb6_49_1) cb6_49_2) cb6_49_3) (consOK (joinOK (joinOK (joinOK cb6_50_0 cb6_50_1) cb6_50_2) cb6_50_3) (consOK (joinOK (joinOK (joinOK cb6_51_0 cb6_51_1) cb6_51_2) cb6_51_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_52_0 cb6_52_1) cb6_52_2) cb6_52_3) cb6_52_4) (consOK (joinOK (joinOK (joinOK cb6_53_0 cb6_53_1) cb6_53_2) cb6_53_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_54_0 cb6_54_1) cb6_54_2) cb6_54_3) cb6_54_4) (consOK (joinOK (joinOK cb6_55_0 cb6_55_1) cb6_55_2) (consOK (joinOK (joinOK cb6_56_0 cb6_56_1) cb6_56_2) (consOK (joinOK (joinOK (joinOK cb6_57_0 cb6_57_1) cb6_57_2) cb6_57_3) (consOK (joinOK (joinOK (joinOK (joinOK cb6_58_0 cb6_58_1) cb6_58_2) cb6_58_3) cb6_58_4) rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done6 : ∀ t w, (t,w) ∈ prev6 (slot t w) → w.Nodup → refused 6 t w :=
  fun t w => certify (by decide) done5 (eachBucket _ _ valid6 (slot t w)) t w
def b7_0_0 : List State := [(0,[w351,w167,w30,w132,w49,w95,w107,w81]),(1,[w163,w351,w14,w30,w132,w81,w241]),(1,[w163,w351,w14,w30,w132,w95,w289]),(1,[w163,w351,w30,w132,w95,w107,w109]),(1,[w248,w14,w30,w132,w95,w107,w382]),(1,[w248,w163,w14,w30,w49,w107,w101]),(1,[w248,w163,w14,w30,w132,w107,w86]),(1,[w248,w163,w351,w14,w20,w30,w132]),(1,[w248,w163,w351,w14,w36,w132,w107]),(1,[w248,w163,w351,w30,w132,w109,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_0_0 : b7_0_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_0_1 : List State := [(1,[w248,w163,w351,w30,w307,w49,w81]),(1,[w248,w163,w351,w361,w30,w132,w95]),(1,[w248,w351,w30,w132,w95,w97,w107]),(1,[w248,w351,w393,w14,w30,w132,w81]),(1,[w351,w14,w30,w132,w95,w107,w192])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_0_1 : b7_0_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_1_0 : List State := [(1,[w124,w248,w163,w351,w14,w30,w132]),(1,[w163,w351,w14,w132,w307,w49,w81]),(1,[w163,w351,w14,w261,w132,w107]),(1,[w248,w163,w351,w14,w30,w107,w117]),(1,[w248,w163,w351,w14,w30,w132,w101]),(1,[w248,w163,w351,w14,w30,w132,w391]),(1,[w248,w163,w351,w14,w30,w146,w107]),(1,[w248,w163,w351,w30,w132,w374,w81]),(1,[w248,w163,w351,w361,w30,w132,w81]),(1,[w248,w351,w14,w30,w132,w95,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_1_0 : b7_1_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_1_1 : List State := [(1,[w248,w351,w14,w30,w132,w107,w350]),(1,[w351,w30,w132,w269,w95,w107,w81]),(2,[w248,w163,w351,w30,w132,w97])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_1_1 : b7_1_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_2_0 : List State := [(1,[w163,w351,w14,w30,w132,w107,w293]),(1,[w163,w351,w14,w30,w132,w155,w107]),(1,[w248,w163,w14,w30,w132,w49,w375]),(1,[w248,w163,w14,w30,w132,w81,w86]),(1,[w248,w163,w351,w14,w307,w49,w81]),(1,[w248,w163,w351,w30,w132,w49,w51]),(1,[w351,w14,w30,w132,w184,w95,w107]),(2,[w248,w351,w167,w30,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_2_0 : b7_2_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_3_0 : List State := [(1,[w163,w14,w30,w132,w49,w81,w241]),(1,[w248,w163,w14,w30,w132,w112,w81]),(1,[w248,w163,w14,w30,w368,w132,w107]),(1,[w248,w163,w14,w361,w30,w132]),(1,[w248,w163,w351,w14,w30,w81,w117]),(1,[w248,w163,w351,w14,w30,w132,w97]),(1,[w248,w163,w351,w14,w30,w132,w377]),(1,[w248,w163,w351,w14,w49,w107,w152]),(1,[w248,w163,w351,w14,w132,w374,w81]),(1,[w248,w163,w351,w30,w49,w81,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_3_0 : b7_3_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_3_1 : List State := [(1,[w248,w163,w351,w30,w132,w86]),(1,[w248,w163,w351,w132,w49,w81,w424]),(1,[w248,w351,w14,w30,w132,w49,w117]),(1,[w252,w30,w132,w49,w95,w107,w81]),(1,[w351,w14,w30,w132,w95,w107,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_3_1 : b7_3_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_4_0 : List State := [(0,[w163,w351,w14,w30,w132,w49,w81,w117]),(0,[w351,w14,w30,w132,w49,w95,w107,w192]),(1,[w6,w248,w163,w30,w132,w49,w81]),(1,[w163,w351,w14,w30,w221,w95,w107]),(1,[w248,w163,w14,w30,w132,w81,w422]),(1,[w248,w163,w30,w132,w49,w97,w81]),(1,[w248,w163,w30,w132,w49,w377,w81]),(1,[w248,w163,w351,w1,w14,w30,w132]),(1,[w248,w163,w351,w14,w30,w132,w269]),(1,[w248,w163,w351,w30,w132,w81,w83])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_4_0 : b7_4_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_4_1 : List State := [(1,[w248,w163,w351,w393,w14,w30,w132]),(1,[w351,w14,w30,w132,w95,w199,w107]),(1,[w351,w30,w132,w184,w95,w107,w81]),(2,[w163,w351,w14,w30,w132,w307]),(2,[w248,w351,w14,w176,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_4_1 : b7_4_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_5_0 : List State := [(1,[w6,w248,w163,w351,w14,w30,w132]),(1,[w163,w326,w351,w14,w30,w132,w49]),(1,[w163,w351,w14,w261,w132,w107,w81]),(1,[w248,w14,w30,w132,w377,w107]),(1,[w248,w163,w351,w14,w30,w107,w101]),(1,[w248,w163,w351,w14,w36,w132]),(1,[w248,w163,w351,w14,w49,w81,w152]),(1,[w248,w163,w351,w30,w132,w97,w107]),(1,[w248,w326,w351,w14,w30,w95,w107]),(1,[w351,w14,w261,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_5_0 : b7_5_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_6_0 : List State := [(0,[w163,w351,w14,w132,w49,w98,w107,w81]),(1,[w14,w261,w132,w49,w95,w107,w81]),(1,[w163,w351,w14,w30,w261,w132,w95]),(1,[w163,w351,w30,w132,w49,w81,w241]),(1,[w163,w351,w252,w30,w132,w95,w107]),(1,[w248,w163,w351,w14,w30,w132,w83]),(1,[w248,w163,w351,w30,w132,w95,w86]),(1,[w248,w163,w351,w30,w132,w184,w81]),(1,[w248,w351,w176,w132,w49,w95,w81]),(1,[w351,w167,w30,w132,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_6_0 : b7_6_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_6_1 : List State := [(2,[w248,w163,w351,w167,w30,w132]),(2,[w351,w14,w176,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_6_1 : b7_6_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_7_0 : List State := [(1,[w163,w252,w30,w49,w95,w107,w81]),(1,[w163,w351,w14,w30,w261,w132,w81]),(1,[w163,w404,w30,w49,w95,w107,w81]),(1,[w248,w92,w163,w351,w14,w30,w132]),(1,[w248,w163,w351,w14,w132,w95,w424]),(1,[w248,w163,w351,w14,w146,w81]),(1,[w248,w163,w351,w132,w49,w81,w84]),(1,[w248,w163,w351,w261,w132,w49,w81]),(1,[w248,w351,w14,w30,w307,w95,w107]),(1,[w351,w14,w30,w132,w95,w107,w241])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_7_0 : b7_7_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_8_0 : List State := [(1,[w3,w248,w163,w351,w30,w132,w95]),(1,[w163,w14,w261,w132,w49,w107,w81]),(1,[w163,w351,w14,w30,w132,w241]),(1,[w163,w351,w30,w36,w132,w95,w107]),(1,[w248,w163,w351,w14,w30,w132,w100]),(1,[w248,w163,w351,w14,w132,w95,w86]),(1,[w248,w163,w351,w14,w132,w140,w95]),(1,[w248,w163,w351,w14,w132,w184,w81]),(1,[w248,w163,w351,w14,w167,w30,w132]),(1,[w248,w163,w351,w14,w176,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_8_0 : b7_8_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_8_1 : List State := [(1,[w248,w163,w351,w30,w132,w49,w86]),(1,[w248,w163,w404,w14,w30,w95,w107]),(1,[w351,w167,w30,w132,w95,w107]),(2,[w163,w351,w14,w30,w132,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_8_1 : b7_8_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_9_0 : List State := [(1,[w3,w248,w163,w351,w30,w132,w81]),(1,[w14,w30,w132,w269,w95,w107,w81]),(1,[w43,w248,w163,w351,w14,w30,w132]),(1,[w243,w351,w14,w30,w132,w95,w107]),(1,[w248,w17,w163,w351,w14,w30,w132]),(1,[w248,w163,w351,w14,w30,w289,w107]),(1,[w248,w163,w351,w14,w132,w49,w424]),(1,[w248,w163,w351,w14,w132,w140,w81]),(1,[w248,w163,w351,w14,w132,w146,w81]),(1,[w248,w163,w351,w14,w176,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_9_0 : b7_9_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_9_1 : List State := [(1,[w248,w351,w14,w176,w132,w95,w81]),(1,[w248,w351,w176,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_9_1 : b7_9_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_10_0 : List State := [(1,[w163,w351,w14,w30,w132,w307,w95]),(1,[w248,w163,w14,w30,w49,w146,w81]),(1,[w248,w163,w351,w14,w30,w95,w293]),(1,[w248,w163,w351,w14,w30,w132,w192]),(1,[w248,w163,w351,w14,w132,w49,w86]),(1,[w248,w163,w351,w14,w261,w132,w107]),(1,[w248,w163,w351,w14,w368,w132]),(1,[w248,w351,w14,w176,w132,w49,w95]),(1,[w351,w30,w132,w49,w95,w107,w284])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_10_0 : b7_10_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_11_0 : List State := [(1,[w163,w351,w14,w30,w132,w307,w81]),(1,[w163,w351,w14,w132,w95,w107,w424]),(1,[w163,w351,w261,w132,w49,w107,w81]),(1,[w163,w404,w14,w30,w132,w95,w107]),(1,[w248,w163,w14,w30,w132,w377]),(1,[w248,w163,w351,w14,w30,w132,w91]),(1,[w248,w163,w351,w30,w36,w132,w95]),(1,[w248,w163,w351,w30,w95,w107,w86]),(1,[w248,w163,w351,w30,w132,w49,w84]),(1,[w248,w163,w351,w252,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_11_0 : b7_11_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_11_1 : List State := [(1,[w248,w163,w351,w252,w30,w132,w49]),(1,[w248,w351,w14,w176,w132,w49,w81]),(1,[w351,w14,w30,w132,w95,w107,w293]),(1,[w351,w167,w30,w132,w49,w95,w107]),(2,[w248,w163,w351,w30,w36,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_11_1 : b7_11_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_12_0 : List State := [(1,[w163,w351,w14,w132,w95,w107,w86]),(1,[w163,w351,w14,w261,w132]),(1,[w163,w351,w14,w368,w132,w95,w107]),(1,[w248,w57,w163,w351,w30,w132,w49]),(1,[w248,w163,w351,w14,w30,w95,w337]),(1,[w248,w163,w351,w14,w30,w132,w382]),(1,[w248,w163,w351,w14,w30,w146]),(1,[w248,w163,w351,w14,w95,w107,w424]),(1,[w248,w163,w351,w30,w36,w132,w81]),(1,[w248,w163,w351,w404,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_12_0 : b7_12_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_12_1 : List State := [(1,[w248,w351,w14,w30,w132,w221,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_12_1 : b7_12_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_13_0 : List State := [(1,[w163,w326,w14,w30,w132,w49,w81]),(1,[w163,w351,w14,w30,w132,w98,w107]),(1,[w248,w14,w30,w132,w95,w107,w86]),(1,[w248,w14,w30,w368,w132,w95,w107]),(1,[w248,w57,w163,w351,w14,w30,w132]),(1,[w248,w163,w351,w14,w30,w36,w132]),(1,[w248,w163,w351,w14,w30,w132,w320]),(1,[w248,w163,w351,w14,w36,w132,w95]),(1,[w248,w163,w351,w14,w95,w107,w86]),(1,[w248,w326,w351,w30,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_13_0 : b7_13_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_13_1 : List State := [(1,[w248,w351,w393,w14,w30,w132,w49]),(2,[w248,w14,w30,w132,w95,w382])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_13_1 : b7_13_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_14_0 : List State := [(0,[w351,w14,w176,w132,w49,w95,w107,w81]),(1,[w163,w14,w30,w261,w132,w49,w81]),(1,[w163,w351,w14,w261,w132,w95]),(1,[w163,w351,w404,w14,w30,w95,w107]),(1,[w248,w14,w30,w132,w377,w107,w81]),(1,[w248,w15,w163,w351,w14,w30,w132]),(1,[w248,w163,w14,w30,w221,w49,w81]),(1,[w248,w163,w14,w361,w30,w95,w107]),(1,[w248,w163,w351,w14,w30,w49,w337]),(1,[w248,w163,w351,w14,w30,w95,w206])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_14_0 : b7_14_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_14_1 : List State := [(1,[w248,w163,w351,w14,w30,w146,w95]),(1,[w248,w163,w351,w14,w36,w132,w81]),(1,[w248,w163,w351,w30,w95,w112,w81]),(1,[w248,w163,w351,w361,w30,w132,w49]),(1,[w248,w351,w14,w261,w132,w95,w107]),(1,[w351,w14,w261,w132,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_14_1 : b7_14_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_15_0 : List State := [(1,[w163,w30,w135,w49,w95,w107,w81]),(1,[w163,w351,w14,w30,w261,w132]),(1,[w163,w351,w14,w261,w132,w81]),(1,[w248,w163,w14,w30,w132,w269,w81]),(1,[w248,w163,w351,w14,w30,w132,w156]),(1,[w248,w163,w351,w14,w30,w146,w81]),(1,[w248,w163,w351,w14,w30,w152]),(1,[w248,w163,w351,w14,w368,w95,w107]),(1,[w248,w326,w351,w14,w132,w49,w81]),(1,[w248,w351,w14,w132,w49,w81,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_15_0 : b7_15_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_15_1 : List State := [(1,[w248,w351,w14,w132,w221,w49,w81]),(1,[w351,w14,w30,w132,w95,w107,w206])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_15_1 : b7_15_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_16_0 : List State := [(1,[w163,w351,w14,w132,w140,w95,w107]),(1,[w163,w351,w14,w176,w132,w95,w107]),(1,[w248,w163,w14,w30,w132,w49,w374]),(1,[w248,w163,w14,w30,w368,w132,w95]),(1,[w248,w163,w252,w30,w132,w49,w81]),(1,[w248,w163,w351,w14,w132,w424]),(1,[w248,w163,w351,w14,w261,w132]),(1,[w248,w163,w351,w30,w41,w132,w81]),(1,[w248,w163,w351,w30,w132,w52,w81]),(1,[w248,w163,w404,w30,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_16_0 : b7_16_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_16_1 : List State := [(1,[w248,w326,w351,w14,w30,w132,w107]),(1,[w248,w351,w14,w30,w132,w95,w382]),(1,[w248,w351,w14,w30,w132,w107,w117]),(1,[w248,w351,w14,w30,w176,w132,w107]),(1,[w248,w351,w14,w176,w132,w107]),(1,[w248,w351,w30,w132,w95,w107,w86]),(1,[w351,w14,w167,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_16_1 : b7_16_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_17_0 : List State := [(1,[w163,w351,w14,w252,w30,w95,w107]),(1,[w163,w351,w30,w261,w132,w49,w81]),(1,[w248,w163,w14,w30,w368,w132,w81]),(1,[w248,w163,w351,w14,w30,w95,w155]),(1,[w248,w163,w351,w14,w30,w132,w241]),(1,[w248,w163,w351,w14,w132,w86]),(1,[w248,w163,w351,w14,w140,w95,w107]),(1,[w248,w351,w14,w30,w132,w95,w320]),(1,[w248,w351,w167,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_17_0 : b7_17_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_18_0 : List State := [(1,[w14,w30,w132,w49,w95,w107,w284]),(1,[w163,w14,w30,w132,w95,w377,w107]),(1,[w163,w351,w14,w30,w132,w95,w110]),(1,[w248,w163,w14,w30,w132,w81,w421]),(1,[w248,w163,w30,w36,w132,w49,w81]),(1,[w248,w163,w351,w14,w30,w132,w135]),(1,[w248,w163,w351,w14,w30,w199,w107]),(1,[w248,w163,w351,w14,w30,w368,w132]),(1,[w248,w163,w404,w14,w132,w49,w81]),(1,[w248,w351,w14,w30,w132,w81,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_18_0 : b7_18_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_18_1 : List State := [(1,[w248,w351,w14,w30,w132,w117]),(1,[w248,w351,w14,w30,w132,w221]),(2,[w163,w351,w261,w132,w49,w81]),(2,[w248,w163,w351,w14,w30,w337])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_18_1 : b7_18_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_19_0 : List State := [(1,[w3,w248,w351,w30,w132,w95,w107]),(1,[w248,w14,w30,w132,w49,w95,w382]),(1,[w248,w163,w14,w30,w132,w91]),(1,[w248,w163,w351,w14,w30,w107,w156]),(1,[w248,w163,w351,w14,w30,w132,w51]),(1,[w248,w163,w351,w30,w49,w81,w117]),(1,[w248,w163,w351,w30,w132,w49,w284]),(1,[w248,w163,w351,w30,w132,w97,w81]),(1,[w248,w163,w404,w14,w30,w132,w107]),(1,[w248,w351,w14,w30,w132,w49,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_19_0 : b7_19_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_19_1 : List State := [(1,[w248,w351,w14,w30,w132,w95,w156]),(1,[w351,w14,w30,w176,w132,w95,w107]),(1,[w351,w14,w261,w132,w49,w95,w107]),(2,[w163,w404,w14,w30,w95,w107]),(2,[w248,w326,w351,w14,w30,w132]),(2,[w248,w351,w14,w30,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_19_1 : b7_19_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_20_0 : List State := [(1,[w163,w14,w30,w132,w95,w107,w91]),(1,[w163,w351,w14,w30,w132,w95,w347]),(1,[w163,w351,w14,w30,w261,w132,w49]),(1,[w163,w351,w14,w132,w49,w81,w117]),(1,[w243,w248,w163,w351,w14,w30,w132]),(1,[w248,w163,w14,w30,w100,w107,w81]),(1,[w248,w163,w14,w30,w132,w382]),(1,[w248,w163,w14,w132,w49,w374,w81]),(1,[w248,w163,w351,w14,w30,w307,w107]),(1,[w248,w163,w351,w30,w132,w49,w113])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_20_0 : b7_20_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_20_1 : List State := [(1,[w248,w163,w351,w167,w30,w95,w107]),(1,[w248,w163,w404,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_20_1 : b7_20_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_21_0 : List State := [(1,[w72,w248,w163,w351,w14,w30,w132]),(1,[w163,w14,w30,w132,w95,w107,w382]),(1,[w163,w351,w30,w132,w95,w97,w107]),(1,[w248,w14,w30,w132,w49,w81,w117]),(1,[w248,w163,w14,w30,w49,w95,w113]),(1,[w248,w163,w351,w14,w30,w132,w293]),(1,[w248,w163,w351,w14,w49,w81,w117]),(1,[w248,w163,w351,w14,w132,w49,w284]),(1,[w248,w163,w351,w30,w49,w107,w101]),(1,[w248,w163,w351,w30,w132,w107,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_21_0 : b7_21_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_21_1 : List State := [(1,[w248,w351,w14,w36,w132,w95,w107]),(1,[w248,w351,w176,w132,w49,w107,w81]),(2,[w163,w351,w14,w261,w132,w107]),(2,[w248,w351,w14,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_21_1 : b7_21_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_22_0 : List State := [(0,[w163,w14,w30,w391,w49,w95,w107,w81]),(1,[w3,w248,w163,w351,w30,w132,w49]),(1,[w159,w30,w132,w49,w95,w107,w81]),(1,[w163,w351,w14,w30,w132,w95,w117]),(1,[w163,w351,w14,w30,w132,w107,w350]),(1,[w248,w163,w14,w30,w132,w49,w101]),(1,[w248,w163,w14,w30,w132,w95,w377]),(1,[w248,w163,w351,w14,w132,w107,w424]),(1,[w248,w163,w351,w14,w132,w140,w49]),(1,[w248,w163,w351,w14,w176,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_22_0 : b7_22_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_22_1 : List State := [(1,[w248,w351,w14,w30,w95,w107,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_22_1 : b7_22_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_23_0 : List State := [(1,[w3,w248,w163,w351,w14,w30,w132]),(1,[w163,w14,w30,w132,w307,w49,w81]),(1,[w163,w351,w252,w30,w95,w107]),(1,[w248,w163,w351,w14,w30,w132,w337]),(1,[w248,w163,w351,w14,w49,w152]),(1,[w248,w163,w351,w14,w132,w107,w86]),(1,[w248,w163,w351,w14,w261,w132,w95]),(1,[w248,w163,w351,w30,w132,w49,w375]),(1,[w248,w163,w351,w30,w132,w81,w86]),(1,[w248,w351,w14,w30,w95,w199,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_23_0 : b7_23_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_23_1 : List State := [(1,[w351,w14,w30,w132,w221,w95,w107]),(2,[w248,w163,w14,w361,w30,w132]),(2,[w248,w163,w351,w30,w132,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_23_1 : b7_23_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_24_0 : List State := [(0,[w351,w14,w30,w132,w184,w95,w107,w81]),(1,[w163,w351,w14,w30,w132,w49,w117]),(1,[w163,w351,w14,w30,w132,w307,w49]),(1,[w248,w163,w14,w30,w49,w81,w337]),(1,[w248,w163,w14,w30,w132,w49,w377]),(1,[w248,w163,w14,w30,w132,w100,w81]),(1,[w248,w163,w14,w361,w132,w49,w81]),(1,[w248,w163,w30,w132,w49,w81,w421]),(1,[w248,w163,w351,w14,w30,w132,w424]),(1,[w248,w163,w351,w14,w30,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_24_0 : b7_24_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_24_1 : List State := [(1,[w248,w163,w351,w14,w132,w81,w424]),(1,[w248,w163,w351,w14,w261,w132,w81]),(1,[w248,w163,w351,w30,w132,w49,w421]),(1,[w248,w163,w351,w30,w132,w112,w81]),(1,[w248,w163,w351,w30,w132,w428]),(1,[w248,w351,w14,w30,w95,w107,w156]),(1,[w248,w351,w14,w30,w132,w289,w107]),(1,[w248,w351,w14,w176,w132,w107,w81]),(1,[w248,w351,w30,w132,w49,w81,w117]),(1,[w351,w252,w132,w49,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_24_1 : b7_24_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_25_0 : List State := [(1,[w26,w248,w163,w351,w14,w30,w132]),(1,[w163,w351,w252,w30,w95,w107,w81]),(1,[w248,w163,w14,w361,w30,w132,w107]),(1,[w248,w163,w351,w14,w30,w132,w86]),(1,[w248,w163,w351,w14,w30,w132,w206]),(1,[w248,w163,w351,w14,w132,w49,w152]),(1,[w248,w163,w351,w14,w132,w49,w375]),(1,[w248,w163,w351,w14,w132,w81,w86]),(1,[w248,w163,w351,w30,w36,w132,w49]),(1,[w248,w163,w351,w30,w132,w81,w422])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_25_0 : b7_25_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_25_1 : List State := [(1,[w248,w163,w351,w30,w132,w109]),(1,[w248,w163,w351,w132,w49,w81,w428]),(1,[w248,w351,w14,w30,w132,w95,w293]),(1,[w248,w351,w393,w14,w30,w132]),(2,[w248,w14,w30,w132,w377,w107]),(2,[w248,w163,w351,w14,w36,w132]),(2,[w351,w14,w261,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_25_1 : b7_25_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_26_0 : List State := [(1,[w163,w326,w351,w14,w30,w95,w107]),(1,[w163,w351,w30,w132,w307,w49,w81]),(1,[w248,w163,w14,w30,w368,w132]),(1,[w248,w163,w351,w14,w30,w95,w113]),(1,[w248,w163,w351,w14,w132,w49,w52]),(1,[w248,w163,w351,w14,w132,w49,w421]),(1,[w248,w163,w351,w14,w368,w132,w107]),(1,[w351,w14,w30,w132,w95,w107,w284])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_26_0 : b7_26_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_27_0 : List State := [(1,[w248,w163,w14,w30,w132,w49,w83]),(1,[w248,w163,w351,w14,w30,w95,w112]),(1,[w248,w163,w351,w14,w30,w107,w337]),(1,[w248,w163,w351,w14,w30,w132,w422]),(1,[w248,w163,w351,w14,w30,w307]),(1,[w248,w163,w351,w14,w36,w132,w49]),(1,[w248,w163,w351,w14,w132,w81,w422]),(1,[w248,w163,w351,w30,w132,w95,w428]),(2,[w248,w163,w351,w14,w146,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_27_0 : b7_27_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_28_0 : List State := [(1,[w9,w248,w163,w351,w14,w30,w132]),(1,[w163,w326,w351,w14,w30,w132]),(1,[w163,w351,w14,w261,w132,w49]),(1,[w248,w163,w14,w132,w49,w81,w91]),(1,[w248,w163,w351,w14,w30,w39,w132]),(1,[w248,w163,w351,w14,w30,w49,w146]),(1,[w248,w163,w351,w14,w30,w132,w84]),(1,[w248,w163,w351,w14,w30,w132,w155]),(1,[w248,w163,w351,w14,w132,w81,w84]),(1,[w248,w163,w351,w30,w132,w95,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_28_0 : b7_28_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_28_1 : List State := [(1,[w248,w351,w14,w30,w132,w377,w107]),(2,[w163,w351,w14,w30,w132,w241]),(2,[w351,w167,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_28_1 : b7_28_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_29_0 : List State := [(1,[w3,w248,w163,w351,w30,w132]),(1,[w248,w159,w163,w30,w132,w49,w81]),(1,[w248,w163,w30,w132,w49,w81,w428]),(1,[w248,w163,w351,w14,w30,w81,w337]),(1,[w248,w163,w351,w14,w30,w95,w152]),(1,[w248,w163,w351,w14,w30,w221,w107]),(1,[w248,w163,w351,w14,w132,w140]),(1,[w248,w163,w351,w14,w176,w132]),(1,[w248,w163,w351,w30,w132,w49,w428]),(1,[w248,w326,w351,w14,w30,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_29_0 : b7_29_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_29_1 : List State := [(1,[w248,w351,w14,w30,w176,w132,w95]),(1,[w248,w351,w14,w176,w132,w95]),(2,[w248,w351,w176,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_29_1 : b7_29_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_30_0 : List State := [(1,[w163,w351,w252,w30,w49,w95,w107]),(1,[w163,w404,w14,w30,w95,w107,w81]),(1,[w248,w30,w132,w49,w95,w382,w81]),(1,[w248,w159,w163,w351,w14,w30,w132]),(1,[w248,w163,w14,w30,w132,w95,w91]),(1,[w248,w163,w14,w30,w368,w132,w49]),(1,[w248,w163,w351,w14,w30,w132,w184]),(1,[w248,w163,w351,w30,w132,w49,w109]),(1,[w248,w163,w351,w167,w132,w49,w81]),(1,[w248,w326,w351,w14,w30,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_30_0 : b7_30_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_30_1 : List State := [(1,[w248,w351,w14,w30,w95,w155,w107]),(1,[w248,w351,w14,w30,w176,w132,w81]),(1,[w248,w351,w14,w176,w132,w81]),(2,[w248,w163,w351,w14,w368,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_30_1 : b7_30_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_31_0 : List State := [(1,[w62,w248,w163,w351,w14,w30,w132]),(1,[w248,w14,w30,w132,w49,w377,w107]),(1,[w248,w163,w14,w30,w132,w95,w382]),(1,[w248,w163,w30,w132,w391,w49,w81]),(1,[w248,w163,w351,w14,w30,w49,w152]),(1,[w248,w163,w351,w14,w30,w117]),(1,[w248,w163,w351,w14,w30,w221]),(1,[w248,w163,w351,w14,w146,w95,w81]),(1,[w248,w163,w351,w30,w49,w146,w81]),(1,[w248,w163,w351,w167,w30,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_31_0 : b7_31_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_31_1 : List State := [(1,[w351,w14,w132,w49,w95,w107,w192]),(2,[w248,w163,w14,w30,w132,w377]),(2,[w248,w163,w351,w252,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_31_1 : b7_31_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_32_0 : List State := [(0,[w163,w351,w14,w132,w49,w95,w110,w81]),(1,[w248,w163,w14,w30,w132,w49,w91]),(1,[w248,w163,w351,w30,w95,w107,w428]),(1,[w248,w163,w351,w252,w30,w95,w107]),(1,[w248,w163,w351,w361,w30,w132]),(1,[w248,w163,w404,w14,w30,w132,w95]),(1,[w248,w351,w14,w30,w95,w107,w337]),(1,[w248,w351,w14,w30,w132,w107,w320]),(2,[w248,w163,w351,w14,w30,w146])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_32_0 : b7_32_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_33_0 : List State := [(1,[w248,w14,w30,w176,w132,w49,w81]),(1,[w248,w14,w361,w30,w132,w95,w107]),(1,[w248,w163,w14,w30,w95,w377,w107]),(1,[w248,w163,w14,w30,w132,w49,w382]),(1,[w248,w163,w14,w30,w132,w86]),(1,[w248,w163,w14,w30,w132,w382,w81]),(1,[w248,w163,w351,w14,w30,w307,w95]),(1,[w248,w163,w351,w14,w49,w146,w81]),(1,[w248,w163,w351,w14,w252,w30,w132]),(1,[w248,w163,w351,w30,w95,w107,w109])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_33_0 : b7_33_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_33_1 : List State := [(1,[w248,w163,w404,w14,w30,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_33_1 : b7_33_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_34_0 : List State := [(1,[w163,w14,w30,w132,w95,w107,w86]),(1,[w163,w14,w30,w368,w132,w95,w107]),(1,[w163,w326,w351,w30,w132,w49,w81]),(1,[w248,w163,w14,w30,w132,w51,w81]),(1,[w248,w163,w351,w14,w30,w132,w289]),(1,[w248,w163,w351,w14,w30,w307,w81]),(1,[w248,w351,w14,w30,w95,w107,w206]),(1,[w248,w351,w14,w30,w132,w81,w320]),(1,[w248,w351,w14,w30,w132,w320]),(1,[w248,w351,w14,w30,w135,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_34_0 : b7_34_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_34_1 : List State := [(2,[w163,w351,w14,w261,w132]),(2,[w163,w351,w14,w261,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_34_1 : b7_34_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_35_0 : List State := [(1,[w163,w351,w14,w30,w95,w289,w107]),(1,[w163,w351,w14,w261,w132,w95,w107]),(1,[w163,w404,w14,w30,w49,w95,w107]),(1,[w248,w163,w14,w30,w95,w107,w91]),(1,[w248,w163,w14,w132,w49,w52,w81]),(1,[w248,w163,w351,w30,w221,w49,w81]),(1,[w248,w163,w351,w361,w30,w95,w107]),(1,[w351,w252,w30,w132,w95,w107]),(2,[w163,w351,w14,w30,w261,w132]),(2,[w163,w351,w14,w261,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_35_0 : b7_35_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_35_1 : List State := [(2,[w248,w163,w351,w14,w30,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_35_1 : b7_35_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_36_0 : List State := [(0,[w163,w351,w30,w135,w49,w95,w107,w81]),(1,[w46,w248,w163,w351,w14,w30,w132]),(1,[w163,w14,w261,w132,w49,w81]),(1,[w163,w326,w351,w14,w132,w49,w81]),(1,[w163,w351,w252,w49,w95,w107,w81]),(1,[w248,w163,w14,w30,w95,w107,w382]),(1,[w248,w163,w351,w2,w14,w30,w132]),(1,[w248,w163,w351,w14,w30,w132,w284]),(1,[w248,w163,w351,w30,w132,w269,w81]),(1,[w248,w163,w351,w132,w49,w51,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_36_0 : b7_36_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_36_1 : List State := [(1,[w248,w351,w30,w176,w132,w49,w81]),(1,[w248,w351,w167,w30,w95,w107,w81]),(1,[w248,w351,w361,w30,w132,w95,w107]),(2,[w248,w163,w351,w14,w132,w424]),(2,[w248,w163,w351,w14,w261,w132]),(2,[w248,w351,w14,w176,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_36_1 : b7_36_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_37_0 : List State := [(1,[w163,w326,w351,w14,w30,w132,w107]),(1,[w163,w351,w14,w30,w132,w107,w117]),(1,[w163,w351,w14,w261,w132,w49,w107]),(1,[w163,w351,w30,w132,w95,w107,w86]),(1,[w248,w14,w30,w132,w49,w81,w320]),(1,[w248,w14,w30,w132,w221,w49,w81]),(1,[w248,w163,w326,w351,w14,w30,w132]),(1,[w248,w163,w351,w14,w30,w132,w113]),(1,[w248,w163,w351,w14,w30,w132,w140]),(1,[w248,w163,w351,w14,w30,w132,w146])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_37_0 : b7_37_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_37_1 : List State := [(1,[w248,w163,w351,w14,w30,w176,w132]),(1,[w248,w163,w351,w14,w221,w49,w81]),(1,[w248,w163,w351,w14,w261,w132,w49]),(1,[w248,w351,w30,w132,w95,w107,w428]),(1,[w351,w167,w132,w49,w95,w107,w81]),(2,[w248,w163,w351,w14,w132,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_37_1 : b7_37_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_38_0 : List State := [(1,[w163,w351,w167,w30,w132,w95,w107]),(1,[w248,w163,w14,w30,w307,w49,w81]),(1,[w248,w163,w14,w361,w30,w132,w95]),(1,[w248,w163,w351,w14,w30,w132,w112]),(1,[w248,w163,w351,w14,w30,w132,w199]),(1,[w248,w163,w351,w14,w132,w269,w81]),(1,[w248,w351,w30,w132,w95,w107,w109]),(1,[w351,w14,w30,w261,w132,w95,w107]),(2,[w248,w351,w14,w30,w132,w117]),(2,[w248,w351,w14,w30,w132,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_38_0 : b7_38_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_39_0 : List State := [(1,[w163,w351,w14,w30,w132,w81,w117]),(1,[w163,w351,w14,w30,w391,w95,w107]),(1,[w248,w163,w14,w361,w30,w132,w81]),(1,[w248,w163,w30,w132,w49,w382,w81]),(1,[w248,w163,w351,w14,w30,w100,w107]),(1,[w248,w163,w351,w14,w368,w132,w95]),(2,[w248,w163,w14,w30,w132,w91])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_39_0 : b7_39_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_40_0 : List State := [(1,[w159,w351,w14,w30,w132,w95,w107]),(1,[w163,w351,w14,w30,w132,w95,w156]),(1,[w163,w351,w14,w132,w49,w81,w241]),(1,[w248,w163,w30,w132,w49,w51,w81]),(1,[w248,w163,w351,w14,w30,w132,w152]),(1,[w248,w163,w351,w14,w30,w132,w375]),(1,[w248,w163,w351,w14,w368,w132,w81]),(1,[w248,w163,w351,w30,w132,w97]),(1,[w248,w351,w14,w30,w132,w155,w107]),(1,[w248,w351,w30,w132,w49,w81,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_40_0 : b7_40_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_40_1 : List State := [(1,[w248,w351,w30,w132,w221,w49,w81]),(1,[w351,w14,w30,w132,w269,w95,w107]),(2,[w248,w163,w14,w30,w132,w382]),(2,[w248,w163,w404,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_40_1 : b7_40_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_41_0 : List State := [(1,[w163,w404,w14,w49,w95,w107,w81]),(1,[w248,w163,w14,w30,w49,w81,w152]),(1,[w248,w163,w14,w132,w49,w81,w424]),(1,[w248,w163,w351,w14,w30,w41,w132]),(1,[w248,w163,w351,w14,w30,w132,w52]),(1,[w248,w163,w351,w14,w30,w132,w350]),(1,[w248,w163,w351,w14,w30,w132,w421]),(1,[w248,w163,w351,w30,w100,w107,w81]),(1,[w248,w351,w167,w30,w49,w95,w107]),(1,[w248,w351,w167,w30,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_41_0 : b7_41_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_42_0 : List State := [(1,[w163,w14,w30,w132,w49,w81,w117]),(1,[w163,w351,w14,w30,w132,w95,w241]),(1,[w163,w351,w14,w36,w132,w95,w107]),(1,[w248,w163,w351,w14,w30,w221,w95]),(1,[w248,w163,w351,w30,w49,w95,w113]),(1,[w248,w163,w351,w30,w132,w107,w428]),(1,[w248,w163,w351,w252,w132,w49,w81]),(1,[w248,w351,w14,w30,w132,w95,w199]),(1,[w248,w351,w393,w30,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_42_0 : b7_42_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_43_0 : List State := [(1,[w3,w248,w163,w351,w30,w95,w107]),(1,[w163,w351,w14,w30,w132,w307]),(1,[w248,w163,w14,w30,w132,w377,w107]),(1,[w248,w163,w351,w14,w30,w95,w347]),(1,[w248,w163,w351,w14,w30,w221,w81]),(1,[w248,w163,w351,w14,w176,w95,w107]),(1,[w248,w163,w351,w30,w132,w49,w101]),(1,[w248,w163,w351,w30,w132,w95,w97]),(1,[w248,w163,w351,w30,w132,w107,w109]),(1,[w248,w163,w351,w252,w30,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_43_0 : b7_43_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_43_1 : List State := [(1,[w248,w163,w351,w368,w132,w49,w81]),(1,[w248,w326,w351,w14,w30,w132,w49]),(1,[w248,w351,w14,w30,w176,w132,w49]),(1,[w248,w351,w14,w167,w30,w95,w107]),(1,[w248,w351,w14,w176,w132,w49]),(1,[w351,w14,w252,w30,w132,w95,w107]),(1,[w351,w30,w132,w49,w95,w107,w192]),(2,[w163,w351,w252,w30,w95,w107]),(2,[w248,w163,w351,w14,w49,w152]),(3,[w248,w351,w14,w176,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_43_1 : b7_43_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_44_0 : List State := [(1,[w163,w351,w14,w30,w132,w49,w241]),(1,[w248,w163,w14,w30,w132,w95,w86]),(1,[w248,w163,w30,w132,w49,w109,w81]),(1,[w248,w163,w351,w14,w30,w107,w152]),(1,[w248,w163,w351,w30,w132,w81,w428]),(1,[w248,w163,w351,w132,w49,w81,w83]),(1,[w248,w163,w351,w167,w30,w132,w95]),(1,[w248,w351,w14,w30,w132,w107,w206]),(1,[w248,w351,w14,w30,w132,w221,w107]),(1,[w248,w351,w252,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_44_0 : b7_44_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_44_1 : List State := [(1,[w248,w351,w393,w14,w132,w49,w81]),(2,[w248,w163,w351,w30,w132,w428])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_44_1 : b7_44_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_45_0 : List State := [(1,[w163,w351,w14,w30,w95,w107,w156]),(1,[w163,w351,w30,w132,w49,w81,w117]),(1,[w248,w163,w14,w30,w132,w107,w91]),(1,[w248,w163,w14,w132,w49,w81,w84]),(1,[w248,w163,w14,w261,w132,w49,w81]),(1,[w248,w163,w30,w132,w49,w374,w81]),(1,[w248,w163,w351,w14,w30,w95,w117]),(1,[w248,w163,w351,w14,w30,w107,w350]),(1,[w248,w163,w351,w30,w49,w81,w337]),(1,[w248,w163,w351,w30,w132,w49,w97])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_45_0 : b7_45_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_45_1 : List State := [(1,[w248,w163,w351,w30,w132,w100,w81]),(1,[w248,w163,w351,w167,w30,w132]),(1,[w248,w163,w351,w167,w30,w132,w81]),(1,[w248,w163,w351,w361,w132,w49,w81]),(1,[w248,w351,w393,w14,w30,w132,w107]),(1,[w351,w14,w176,w132,w95,w107]),(1,[w351,w14,w176,w132,w95,w107,w81]),(2,[w248,w163,w351,w30,w132,w109]),(2,[w248,w351,w393,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_45_1 : b7_45_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_46_0 : List State := [(1,[w248,w14,w30,w132,w95,w382,w81]),(1,[w248,w163,w14,w30,w132,w49,w86]),(1,[w248,w163,w14,w30,w132,w107,w382]),(1,[w248,w163,w351,w14,w30,w81,w152]),(1,[w248,w163,w351,w14,w30,w132,w53]),(1,[w248,w163,w351,w14,w30,w132,w98]),(1,[w248,w163,w351,w14,w30,w132,w428]),(1,[w248,w163,w351,w14,w146,w107,w81]),(1,[w248,w163,w351,w30,w36,w95,w107]),(1,[w248,w163,w351,w361,w30,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_46_0 : b7_46_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_46_1 : List State := [(1,[w248,w163,w404,w14,w30,w132,w49]),(1,[w248,w351,w30,w36,w132,w95,w107]),(2,[w248,w163,w14,w30,w368,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_46_1 : b7_46_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_47_0 : List State := [(1,[w163,w351,w14,w30,w95,w107,w241]),(1,[w163,w351,w14,w30,w132,w117]),(1,[w248,w163,w14,w30,w132,w81,w91]),(1,[w248,w163,w30,w132,w135,w49,w81]),(1,[w248,w163,w30,w368,w132,w49,w81]),(1,[w248,w163,w351,w14,w30,w49,w117]),(1,[w248,w163,w351,w14,w30,w132,w109]),(1,[w248,w163,w351,w14,w30,w307,w49]),(1,[w248,w163,w351,w14,w49,w81,w337]),(1,[w248,w163,w351,w14,w49,w95,w152])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_47_0 : b7_47_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_47_1 : List State := [(1,[w248,w163,w351,w176,w132,w49,w81]),(1,[w248,w351,w167,w49,w95,w107,w81]),(1,[w351,w14,w30,w132,w307,w95,w107]),(2,[w248,w163,w351,w14,w30,w307])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_47_1 : b7_47_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_48_0 : List State := [(1,[w3,w163,w351,w30,w132,w95,w107]),(1,[w248,w163,w30,w132,w49,w81,w83]),(1,[w248,w163,w351,w14,w36,w95,w107]),(1,[w351,w14,w132,w269,w95,w107,w81]),(2,[w163,w326,w351,w14,w30,w132]),(2,[w163,w351,w14,w261,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_48_0 : b7_48_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_49_0 : List State := [(1,[w163,w351,w14,w261,w132,w95,w81]),(1,[w248,w163,w14,w30,w95,w107,w86]),(1,[w248,w163,w14,w30,w132,w49,w84]),(1,[w248,w351,w14,w132,w95,w107,w424]),(1,[w248,w404,w14,w30,w132,w95,w107]),(2,[w3,w248,w163,w351,w30,w132]),(2,[w248,w163,w351,w14,w132,w140]),(2,[w248,w163,w351,w14,w176,w132]),(2,[w248,w351,w14,w176,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_49_0 : b7_49_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_50_0 : List State := [(1,[w163,w326,w351,w14,w30,w132,w95]),(1,[w163,w351,w14,w30,w132,w95,w206]),(1,[w163,w351,w14,w261,w132,w49,w95]),(1,[w248,w163,w351,w14,w132,w49,w83]),(1,[w248,w163,w351,w30,w36,w132]),(1,[w248,w351,w14,w132,w95,w107,w86]),(1,[w248,w351,w14,w368,w132,w95,w107]),(1,[w351,w14,w176,w132,w49,w95,w107]),(2,[w248,w351,w14,w176,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_50_0 : b7_50_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_51_0 : List State := [(1,[w163,w326,w351,w14,w30,w132,w81]),(1,[w163,w351,w14,w30,w95,w107,w293]),(1,[w163,w351,w14,w30,w95,w155,w107]),(1,[w163,w351,w14,w261,w132,w49,w81]),(1,[w248,w163,w14,w30,w368,w95,w107]),(1,[w248,w163,w351,w14,w30,w37,w132]),(1,[w248,w326,w14,w30,w132,w49,w81]),(1,[w248,w351,w14,w30,w132,w98,w107]),(1,[w351,w14,w132,w184,w95,w107,w81]),(2,[w248,w163,w351,w14,w30,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_51_0 : b7_51_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_51_1 : List State := [(2,[w248,w163,w351,w14,w30,w221])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_51_1 : b7_51_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_52_0 : List State := [(1,[w163,w14,w261,w132,w49,w95,w81]),(1,[w163,w30,w391,w49,w95,w107,w81]),(1,[w163,w351,w14,w30,w261,w132,w107]),(1,[w248,w14,w30,w132,w95,w382]),(1,[w248,w163,w14,w30,w95,w112,w81]),(1,[w248,w163,w14,w36,w132,w49,w81]),(1,[w248,w163,w14,w361,w30,w132,w49]),(1,[w248,w163,w351,w14,w30,w132,w110]),(1,[w248,w163,w351,w14,w30,w132,w307]),(1,[w248,w163,w351,w30,w132,w49,w192])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_52_0 : b7_52_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_52_1 : List State := [(1,[w351,w252,w30,w132,w95,w107,w81]),(2,[w248,w163,w351,w361,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_52_1 : b7_52_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_53_0 : List State := [(1,[w163,w351,w14,w30,w95,w107,w337]),(1,[w248,w30,w135,w49,w95,w107,w81]),(1,[w248,w163,w30,w132,w49,w81,w91]),(1,[w248,w163,w351,w14,w368,w132,w49]),(1,[w351,w176,w132,w49,w95,w107,w81]),(2,[w248,w163,w14,w30,w132,w86])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_53_0 : b7_53_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_54_0 : List State := [(1,[w3,w248,w163,w351,w30,w132,w107]),(1,[w163,w14,w361,w30,w132,w95,w107]),(1,[w163,w351,w14,w30,w132,w199,w107]),(1,[w248,w104,w163,w351,w14,w30,w132]),(1,[w248,w163,w14,w30,w132,w52,w81]),(1,[w248,w163,w351,w14,w30,w132,w347]),(1,[w248,w163,w351,w14,w30,w132,w374]),(1,[w248,w163,w351,w14,w132,w49,w192]),(1,[w248,w163,w351,w14,w132,w140,w107]),(1,[w248,w163,w351,w14,w176,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_54_0 : b7_54_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_54_1 : List State := [(1,[w248,w163,w351,w14,w361,w30,w132]),(1,[w248,w163,w351,w30,w95,w97,w107]),(1,[w248,w351,w14,w132,w140,w95,w107]),(1,[w248,w351,w14,w176,w132,w95,w107]),(1,[w248,w393,w14,w30,w132,w49,w81]),(1,[w351,w14,w30,w132,w95,w289,w107]),(2,[w248,w351,w14,w30,w132,w320])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_54_1 : b7_54_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_55_0 : List State := [(0,[w163,w351,w14,w30,w132,w95,w107,w86]),(1,[w163,w351,w14,w30,w135,w95,w107]),(1,[w163,w351,w261,w132,w49,w95,w81]),(2,[w351,w252,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_55_0 : b7_55_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_56_0 : List State := [(1,[w163,w351,w14,w30,w132,w307,w107]),(1,[w248,w14,w30,w132,w95,w377,w107]),(1,[w248,w163,w351,w14,w30,w132,w55]),(1,[w248,w163,w351,w14,w30,w132,w117]),(1,[w248,w163,w351,w14,w30,w132,w221]),(1,[w248,w163,w351,w14,w30,w221,w49]),(1,[w248,w163,w351,w132,w49,w52,w81]),(1,[w248,w163,w351,w252,w30,w132,w95]),(1,[w248,w351,w14,w30,w132,w95,w110]),(1,[w248,w351,w14,w176,w132,w49,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_56_0 : b7_56_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_56_1 : List State := [(2,[w163,w14,w261,w132,w49,w81]),(3,[w163,w351,w14,w261,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_56_1 : b7_56_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_57_0 : List State := [(1,[w163,w351,w14,w30,w132,w107,w241]),(1,[w163,w351,w261,w132,w49,w81]),(1,[w163,w351,w361,w30,w132,w95,w107]),(1,[w248,w30,w132,w49,w377,w107,w81]),(1,[w248,w163,w14,w30,w49,w81,w117]),(1,[w248,w163,w14,w30,w132,w49,w284]),(1,[w248,w163,w14,w30,w132,w377,w81]),(1,[w248,w163,w351,w14,w30,w337]),(1,[w248,w163,w351,w14,w132,w51,w81]),(1,[w248,w163,w351,w30,w36,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_57_0 : b7_57_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_57_1 : List State := [(1,[w248,w163,w351,w252,w30,w132,w81]),(1,[w248,w351,w14,w30,w132,w221,w95]),(1,[w351,w14,w132,w49,w95,w107,w284]),(1,[w351,w252,w30,w132,w49,w95,w107]),(1,[w351,w261,w132,w49,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_57_1 : b7_57_1.all (holds 12 6 prev6) = true := by decide +kernel
def b7_58_0 : List State := [(1,[w163,w351,w30,w132,w95,w107,w428]),(1,[w163,w404,w14,w30,w95,w107]),(1,[w248,w14,w30,w132,w95,w107,w91]),(1,[w248,w23,w163,w351,w14,w30,w132]),(1,[w248,w163,w14,w30,w132,w49,w113]),(1,[w248,w163,w14,w132,w49,w81,w421]),(1,[w248,w163,w351,w14,w261,w95,w107]),(1,[w248,w163,w351,w167,w30,w132,w49]),(1,[w248,w326,w351,w14,w30,w132]),(1,[w248,w351,w14,w30,w132,w95,w347])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_58_0 : b7_58_0.all (holds 12 6 prev6) = true := by decide +kernel
def b7_58_1 : List State := [(1,[w248,w351,w14,w30,w132,w221,w81]),(1,[w248,w351,w14,w30,w176,w132]),(1,[w248,w351,w14,w132,w49,w81,w117]),(1,[w248,w351,w14,w176,w132]),(1,[w248,w351,w393,w14,w30,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_58_1 : b7_58_1.all (holds 12 6 prev6) = true := by decide +kernel
def table7 : List (List State) := [(b7_0_0 ++ b7_0_1),(b7_1_0 ++ b7_1_1),(b7_2_0),(b7_3_0 ++ b7_3_1),(b7_4_0 ++ b7_4_1),(b7_5_0),(b7_6_0 ++ b7_6_1),(b7_7_0),(b7_8_0 ++ b7_8_1),(b7_9_0 ++ b7_9_1),(b7_10_0),(b7_11_0 ++ b7_11_1),(b7_12_0 ++ b7_12_1),(b7_13_0 ++ b7_13_1),(b7_14_0 ++ b7_14_1),(b7_15_0 ++ b7_15_1),(b7_16_0 ++ b7_16_1),(b7_17_0),(b7_18_0 ++ b7_18_1),(b7_19_0 ++ b7_19_1),(b7_20_0 ++ b7_20_1),(b7_21_0 ++ b7_21_1),(b7_22_0 ++ b7_22_1),(b7_23_0 ++ b7_23_1),(b7_24_0 ++ b7_24_1),(b7_25_0 ++ b7_25_1),(b7_26_0),(b7_27_0),(b7_28_0 ++ b7_28_1),(b7_29_0 ++ b7_29_1),(b7_30_0 ++ b7_30_1),(b7_31_0 ++ b7_31_1),(b7_32_0),(b7_33_0 ++ b7_33_1),(b7_34_0 ++ b7_34_1),(b7_35_0 ++ b7_35_1),(b7_36_0 ++ b7_36_1),(b7_37_0 ++ b7_37_1),(b7_38_0),(b7_39_0),(b7_40_0 ++ b7_40_1),(b7_41_0),(b7_42_0),(b7_43_0 ++ b7_43_1),(b7_44_0 ++ b7_44_1),(b7_45_0 ++ b7_45_1),(b7_46_0 ++ b7_46_1),(b7_47_0 ++ b7_47_1),(b7_48_0),(b7_49_0),(b7_50_0),(b7_51_0 ++ b7_51_1),(b7_52_0 ++ b7_52_1),(b7_53_0),(b7_54_0 ++ b7_54_1),(b7_55_0),(b7_56_0 ++ b7_56_1),(b7_57_0 ++ b7_57_1),(b7_58_0 ++ b7_58_1)]
def prev7 := atBucket table7
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid7 : table7.all (fun b => b.all (holds 12 6 prev6)) = true := by
  exact (consOK (joinOK cb7_0_0 cb7_0_1) (consOK (joinOK cb7_1_0 cb7_1_1) (consOK cb7_2_0 (consOK (joinOK cb7_3_0 cb7_3_1) (consOK (joinOK cb7_4_0 cb7_4_1) (consOK cb7_5_0 (consOK (joinOK cb7_6_0 cb7_6_1) (consOK cb7_7_0 (consOK (joinOK cb7_8_0 cb7_8_1) (consOK (joinOK cb7_9_0 cb7_9_1) (consOK cb7_10_0 (consOK (joinOK cb7_11_0 cb7_11_1) (consOK (joinOK cb7_12_0 cb7_12_1) (consOK (joinOK cb7_13_0 cb7_13_1) (consOK (joinOK cb7_14_0 cb7_14_1) (consOK (joinOK cb7_15_0 cb7_15_1) (consOK (joinOK cb7_16_0 cb7_16_1) (consOK cb7_17_0 (consOK (joinOK cb7_18_0 cb7_18_1) (consOK (joinOK cb7_19_0 cb7_19_1) (consOK (joinOK cb7_20_0 cb7_20_1) (consOK (joinOK cb7_21_0 cb7_21_1) (consOK (joinOK cb7_22_0 cb7_22_1) (consOK (joinOK cb7_23_0 cb7_23_1) (consOK (joinOK cb7_24_0 cb7_24_1) (consOK (joinOK cb7_25_0 cb7_25_1) (consOK cb7_26_0 (consOK cb7_27_0 (consOK (joinOK cb7_28_0 cb7_28_1) (consOK (joinOK cb7_29_0 cb7_29_1) (consOK (joinOK cb7_30_0 cb7_30_1) (consOK (joinOK cb7_31_0 cb7_31_1) (consOK cb7_32_0 (consOK (joinOK cb7_33_0 cb7_33_1) (consOK (joinOK cb7_34_0 cb7_34_1) (consOK (joinOK cb7_35_0 cb7_35_1) (consOK (joinOK cb7_36_0 cb7_36_1) (consOK (joinOK cb7_37_0 cb7_37_1) (consOK cb7_38_0 (consOK cb7_39_0 (consOK (joinOK cb7_40_0 cb7_40_1) (consOK cb7_41_0 (consOK cb7_42_0 (consOK (joinOK cb7_43_0 cb7_43_1) (consOK (joinOK cb7_44_0 cb7_44_1) (consOK (joinOK cb7_45_0 cb7_45_1) (consOK (joinOK cb7_46_0 cb7_46_1) (consOK (joinOK cb7_47_0 cb7_47_1) (consOK cb7_48_0 (consOK cb7_49_0 (consOK cb7_50_0 (consOK (joinOK cb7_51_0 cb7_51_1) (consOK (joinOK cb7_52_0 cb7_52_1) (consOK cb7_53_0 (consOK (joinOK cb7_54_0 cb7_54_1) (consOK cb7_55_0 (consOK (joinOK cb7_56_0 cb7_56_1) (consOK (joinOK cb7_57_0 cb7_57_1) (consOK (joinOK cb7_58_0 cb7_58_1) rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done7 : ∀ t w, (t,w) ∈ prev7 (slot t w) → w.Nodup → refused 7 t w :=
  fun t w => certify (by decide) done6 (eachBucket _ _ valid7 (slot t w)) t w
def b8_0_0 : List State := [(2,[w248,w351,w14,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_0_0 : b8_0_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_4_0 : List State := [(1,[w248,w163,w14,w30,w49,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_4_0 : b8_4_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_6_0 : List State := [(1,[w248,w163,w351,w14,w132,w49,w95,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_6_0 : b8_6_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_7_0 : List State := [(1,[w248,w163,w351,w30,w49,w95,w107,w81]),(1,[w248,w163,w351,w30,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_7_0 : b8_7_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_9_0 : List State := [(1,[w248,w163,w351,w14,w132,w49,w81]),(2,[w248,w163,w351,w14,w30,w132,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_9_0 : b8_9_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_10_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w107]),(2,[w248,w163,w351,w14,w30,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_10_0 : b8_10_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_11_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_11_0 : b8_11_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_13_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w49,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_13_0 : b8_13_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_14_0 : List State := [(1,[w248,w351,w14,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_14_0 : b8_14_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_16_0 : List State := [(1,[w248,w163,w351,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_16_0 : b8_16_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_21_0 : List State := [(1,[w248,w163,w351,w14,w132,w49,w107,w81]),(1,[w248,w351,w14,w132,w49,w95,w107,w81]),(2,[w163,w351,w14,w30,w132,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_21_0 : b8_21_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_23_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w95]),(2,[w248,w163,w351,w14,w30,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_23_0 : b8_23_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_24_0 : List State := [(1,[w163,w351,w14,w132,w49,w95,w107,w81]),(1,[w248,w163,w351,w14,w30,w132,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_24_0 : b8_24_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_25_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w95,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_25_0 : b8_25_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_26_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w49,w95])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_26_0 : b8_26_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_27_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_27_0 : b8_27_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_28_0 : List State := [(1,[w248,w163,w14,w30,w132,w49,w95,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_28_0 : b8_28_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_30_0 : List State := [(1,[w248,w163,w351,w14,w30,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_30_0 : b8_30_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_31_0 : List State := [(1,[w248,w163,w351,w30,w132,w49,w95,w81]),(2,[w248,w163,w14,w30,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_31_0 : b8_31_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_33_0 : List State := [(1,[w248,w351,w30,w132,w49,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_33_0 : b8_33_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_35_0 : List State := [(1,[w163,w351,w14,w30,w132,w95,w107]),(1,[w248,w163,w351,w14,w30,w49,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_35_0 : b8_35_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_36_0 : List State := [(1,[w163,w351,w30,w132,w49,w95,w107,w81]),(2,[w248,w163,w351,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_36_0 : b8_36_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_37_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w49])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_37_0 : b8_37_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_40_0 : List State := [(1,[w248,w163,w351,w14,w30,w132,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_40_0 : b8_40_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_41_0 : List State := [(1,[w248,w14,w30,w132,w49,w95,w107,w81]),(1,[w248,w163,w351,w14,w49,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_41_0 : b8_41_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_43_0 : List State := [(1,[w248,w163,w14,w30,w132,w49,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_43_0 : b8_43_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_44_0 : List State := [(1,[w163,w14,w30,w132,w49,w95,w107,w81]),(2,[w248,w163,w351,w14,w30,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_44_0 : b8_44_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_45_0 : List State := [(1,[w248,w163,w14,w30,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_45_0 : b8_45_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_46_0 : List State := [(1,[w248,w163,w351,w30,w132,w49,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_46_0 : b8_46_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_47_0 : List State := [(0,[w163,w351,w14,w30,w132,w49,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_47_0 : b8_47_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_49_0 : List State := [(1,[w248,w351,w14,w30,w132,w95,w107,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_49_0 : b8_49_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_52_0 : List State := [(1,[w163,w351,w14,w30,w132,w95,w107,w81]),(2,[w248,w163,w351,w30,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_52_0 : b8_52_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_54_0 : List State := [(1,[w248,w351,w14,w30,w132,w49,w95,w107]),(2,[w248,w163,w351,w14,w132,w49,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_54_0 : b8_54_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_55_0 : List State := [(2,[w248,w163,w351,w14,w30,w132,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_55_0 : b8_55_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_56_0 : List State := [(3,[w248,w163,w351,w14,w30,w132])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_56_0 : b8_56_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_57_0 : List State := [(1,[w163,w351,w14,w30,w132,w49,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_57_0 : b8_57_0.all (holds 12 7 prev7) = true := by decide +kernel
def b8_58_0 : List State := [(1,[w248,w163,w351,w14,w30,w95,w107])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_58_0 : b8_58_0.all (holds 12 7 prev7) = true := by decide +kernel
def table8 : List (List State) := [(b8_0_0),[],[],[],(b8_4_0),[],(b8_6_0),(b8_7_0),[],(b8_9_0),(b8_10_0),(b8_11_0),[],(b8_13_0),(b8_14_0),[],(b8_16_0),[],[],[],[],(b8_21_0),[],(b8_23_0),(b8_24_0),(b8_25_0),(b8_26_0),(b8_27_0),(b8_28_0),[],(b8_30_0),(b8_31_0),[],(b8_33_0),[],(b8_35_0),(b8_36_0),(b8_37_0),[],[],(b8_40_0),(b8_41_0),[],(b8_43_0),(b8_44_0),(b8_45_0),(b8_46_0),(b8_47_0),[],(b8_49_0),[],[],(b8_52_0),[],(b8_54_0),(b8_55_0),(b8_56_0),(b8_57_0),(b8_58_0)]
def prev8 := atBucket table8
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid8 : table8.all (fun b => b.all (holds 12 7 prev7)) = true := by
  exact (consOK cb8_0_0 (consOK rfl (consOK rfl (consOK rfl (consOK cb8_4_0 (consOK rfl (consOK cb8_6_0 (consOK cb8_7_0 (consOK rfl (consOK cb8_9_0 (consOK cb8_10_0 (consOK cb8_11_0 (consOK rfl (consOK cb8_13_0 (consOK cb8_14_0 (consOK rfl (consOK cb8_16_0 (consOK rfl (consOK rfl (consOK rfl (consOK rfl (consOK cb8_21_0 (consOK rfl (consOK cb8_23_0 (consOK cb8_24_0 (consOK cb8_25_0 (consOK cb8_26_0 (consOK cb8_27_0 (consOK cb8_28_0 (consOK rfl (consOK cb8_30_0 (consOK cb8_31_0 (consOK rfl (consOK cb8_33_0 (consOK rfl (consOK cb8_35_0 (consOK cb8_36_0 (consOK cb8_37_0 (consOK rfl (consOK rfl (consOK cb8_40_0 (consOK cb8_41_0 (consOK rfl (consOK cb8_43_0 (consOK cb8_44_0 (consOK cb8_45_0 (consOK cb8_46_0 (consOK cb8_47_0 (consOK rfl (consOK cb8_49_0 (consOK rfl (consOK rfl (consOK cb8_52_0 (consOK rfl (consOK cb8_54_0 (consOK cb8_55_0 (consOK cb8_56_0 (consOK cb8_57_0 (consOK cb8_58_0 rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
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

end PEqualNP.Outside.V_meta_123727__k9

theorem PEqualNP.Outside.V_meta_123727__k9 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771011 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11771011 (5 * i.val + j.val)) C →
  9 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_123727__k9.ValueNext.upper, fun C h _ r => PEqualNP.Outside.V_meta_123727__k9.ValueNext.lower C h r⟩
