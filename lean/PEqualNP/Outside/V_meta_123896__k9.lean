import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123896__k9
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
def A (u v : Fin 5) := (16096484 : Nat).testBit (5*u.val+v.val)
def circ : Circuit := ⟨[⟨.or,[1, 7]⟩,⟨.or,[2, 10]⟩,⟨.or,[3, 4]⟩,⟨.or,[3, 8]⟩,⟨.and,[11, 13]⟩,⟨.or,[9, 14]⟩,⟨.or,[11, 12]⟩,⟨.not,[15]⟩,⟨.and,[16, 17]⟩],18⟩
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
def raw : List Sig := [(268451841, 62945295),(3758325774, 201424944),(1835120, 805699776),(14680960, 3222799104),(251673600, 2098176),(556041362, 4196353),(1112082724, 8392706),(2484228169, 1074266368),(142615040, 352493652),(0, 2855618216)]
def which (s : Bool) (i : Fin 32) : Fin 5 × Fin 5 := (if s then #[(0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 3), (4, 0), (4, 1), (4, 2), (4, 3)] else #[(0, 0), (0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (3, 2), (3, 4), (4, 4)]).getD (i.val % (if s then 14 else 11)) (0,0)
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

def w1 : Sig := (0, 4196353)
def w2 : Sig := (0, 8392706)
def w3 : Sig := (0, 12589059)
def w4 : Sig := (268451841, 0)
def w5 : Sig := (0, 16785412)
def w6 : Sig := (268451841, 29374471)
def w7 : Sig := (0, 33570824)
def w8 : Sig := (268451841, 46159883)
def w9 : Sig := (0, 62945295)
def w10 : Sig := (268451841, 62945295)
def w11 : Sig := (536903682, 0)
def w12 : Sig := (1073807364, 0)
def w13 : Sig := (2147614728, 0)
def w14 : Sig := (2416066569, 62945295)
def w15 : Sig := (0, 67141648)
def w16 : Sig := (268451841, 130086943)
def w17 : Sig := (0, 134283296)
def w18 : Sig := (268451841, 197228591)
def w19 : Sig := (3758325774, 201424944)
def w20 : Sig := (4026777615, 264370239)
def w21 : Sig := (262160, 0)
def w22 : Sig := (524320, 0)
def w23 : Sig := (1611497526, 0)
def w24 : Sig := (1048640, 0)
def w25 : Sig := (269500481, 62945295)
def w26 : Sig := (0, 268566592)
def w27 : Sig := (268451841, 331511887)
def w28 : Sig := (0, 335708240)
def w29 : Sig := (0, 352493652)
def w30 : Sig := (268451841, 398653535)
def w31 : Sig := (3758325774, 469991536)
def w32 : Sig := (2148663368, 335708240)
def w33 : Sig := (2417115209, 398653535)
def w34 : Sig := (0, 537133184)
def w35 : Sig := (268451841, 600078479)
def w36 : Sig := (3760160894, 671416480)
def w37 : Sig := (0, 1007124720)
def w38 : Sig := (268451841, 1070070015)
def w39 : Sig := (1835120, 805699776)
def w40 : Sig := (270286961, 868645071)
def w41 : Sig := (1835120, 872841424)
def w42 : Sig := (3760160894, 1007124720)
def w43 : Sig := (4028612735, 1070070015)
def w44 : Sig := (2097280, 0)
def w45 : Sig := (270549121, 62945295)
def w46 : Sig := (4194560, 0)
def w47 : Sig := (272646401, 62945295)
def w48 : Sig := (6291840, 12589059)
def w49 : Sig := (0, 1074266368)
def w50 : Sig := (268451841, 1074266368)
def w51 : Sig := (268451841, 1137211663)
def w52 : Sig := (2417115209, 1074266368)
def w53 : Sig := (0, 1409974608)
def w54 : Sig := (268451841, 1409974608)
def w55 : Sig := (8389120, 0)
def w56 : Sig := (276840961, 62945295)
def w57 : Sig := (8389120, 335708240)
def w58 : Sig := (8389120, 352493652)
def w59 : Sig := (276840961, 365082711)
def w60 : Sig := (8389120, 398653535)
def w61 : Sig := (276840961, 398653535)
def w62 : Sig := (1626178486, 365082711)
def w63 : Sig := (8389120, 1074266368)
def w64 : Sig := (276840961, 1091051780)
def w65 : Sig := (2425504329, 1426760020)
def w66 : Sig := (2425504329, 1472919903)
def w67 : Sig := (14680960, 1074266368)
def w68 : Sig := (3774841854, 1409974608)
def w69 : Sig := (4043293695, 1439349079)
def w70 : Sig := (0, 2148532736)
def w71 : Sig := (268451841, 2211478031)
def w72 : Sig := (1617789366, 2819949216)
def w73 : Sig := (1617789366, 2866109099)
def w74 : Sig := (3766452734, 3894215584)
def w75 : Sig := (4034904575, 3940375467)
def w76 : Sig := (8389120, 3206013692)
def w77 : Sig := (276840961, 3218602751)
def w78 : Sig := (14680960, 2211478031)
def w79 : Sig := (14680960, 2547186271)
def w80 : Sig := (1626178486, 3155657456)
def w81 : Sig := (1626178486, 3218602751)
def w82 : Sig := (3773793214, 3218602751)
def w83 : Sig := (1627227126, 3218602751)
def w84 : Sig := (2425504329, 4280280060)
def w85 : Sig := (2425504329, 4292869119)
def w86 : Sig := (10486400, 3222799104)
def w87 : Sig := (2964767451, 4284476413)
def w88 : Sig := (12583680, 3222799104)
def w89 : Sig := (3504030573, 4288672766)
def w90 : Sig := (14680960, 3222799104)
def w91 : Sig := (14680960, 3226995457)
def w92 : Sig := (14680960, 3231191810)
def w93 : Sig := (283132801, 3222799104)
def w94 : Sig := (14680960, 3239584516)
def w95 : Sig := (14680960, 3256369928)
def w96 : Sig := (283132801, 3285744399)
def w97 : Sig := (551584642, 3222799104)
def w98 : Sig := (1088488324, 3222799104)
def w99 : Sig := (14680960, 3357082400)
def w100 : Sig := (3773006734, 3424224048)
def w101 : Sig := (14943120, 3222799104)
def w102 : Sig := (15205280, 3222799104)
def w103 : Sig := (1626178486, 3222799104)
def w104 : Sig := (14680960, 3558507344)
def w105 : Sig := (14680960, 3575292756)
def w106 : Sig := (283132801, 3621452639)
def w107 : Sig := (14680960, 3759932288)
def w108 : Sig := (1626178486, 3894215584)
def w109 : Sig := (1626178486, 3940375467)
def w110 : Sig := (16516080, 4028498880)
def w111 : Sig := (3774841854, 4229923824)
def w112 : Sig := (4043293695, 4292869119)
def w113 : Sig := (16778240, 0)
def w114 : Sig := (285230081, 62945295)
def w115 : Sig := (556041362, 4196353)
def w116 : Sig := (824493203, 62945295)
def w117 : Sig := (3777463454, 205621297)
def w118 : Sig := (557614322, 809896129)
def w119 : Sig := (3779036414, 1011321073)
def w120 : Sig := (1642956726, 3218602751)
def w121 : Sig := (31459200, 3222799104)
def w122 : Sig := (568625042, 3226995457)
def w123 : Sig := (837076883, 3285744399)
def w124 : Sig := (4060071935, 4292869119)
def w125 : Sig := (33556480, 0)
def w126 : Sig := (302008321, 62945295)
def w127 : Sig := (1112082724, 8392706)
def w128 : Sig := (1380534565, 62945295)
def w129 : Sig := (3796601134, 209817650)
def w130 : Sig := (1113393524, 814092482)
def w131 : Sig := (3797911934, 1015517426)
def w132 : Sig := (1659734966, 3218602751)
def w133 : Sig := (48237440, 3222799104)
def w134 : Sig := (1122569124, 3231191810)
def w135 : Sig := (1391020965, 3285744399)
def w136 : Sig := (4076850175, 4292869119)
def w137 : Sig := (1668124086, 0)
def w138 : Sig := (1668124086, 12589059)
def w139 : Sig := (1936575927, 62945295)
def w140 : Sig := (3815738814, 214014003)
def w141 : Sig := (1669172726, 818288835)
def w142 : Sig := (3816787454, 1019713779)
def w143 : Sig := (1676513206, 3222799104)
def w144 : Sig := (1676513206, 3235388163)
def w145 : Sig := (1944965047, 3285744399)
def w146 : Sig := (67112960, 0)
def w147 : Sig := (335564801, 62945295)
def w148 : Sig := (3825438734, 201424944)
def w149 : Sig := (68948080, 805699776)
def w150 : Sig := (3827273854, 1007124720)
def w151 : Sig := (2483179529, 1074266368)
def w152 : Sig := (336613441, 1074266368)
def w153 : Sig := (2484228169, 1074266368)
def w154 : Sig := (2484228169, 1086855427)
def w155 : Sig := (2484228169, 1091051780)
def w156 : Sig := (2484228169, 1107837192)
def w157 : Sig := (2484228169, 1137211663)
def w158 : Sig := (3021131851, 1074266368)
def w159 : Sig := (3558035533, 1074266368)
def w160 : Sig := (2484228169, 1141408016)
def w161 : Sig := (2484228169, 1208549664)
def w162 : Sig := (4094939215, 1275691312)
def w163 : Sig := (4094939215, 1338636607)
def w164 : Sig := (2484490329, 1074266368)
def w165 : Sig := (2484752489, 1074266368)
def w166 : Sig := (4095725695, 1074266368)
def w167 : Sig := (2484228169, 1342832960)
def w168 : Sig := (2484228169, 1409974608)
def w169 : Sig := (2484228169, 1472919903)
def w170 : Sig := (4094939215, 1544257904)
def w171 : Sig := (2484228169, 1611399552)
def w172 : Sig := (4095725695, 1745682848)
def w173 : Sig := (2485014649, 1879966144)
def w174 : Sig := (2485014649, 1942911439)
def w175 : Sig := (2485014649, 1947107792)
def w176 : Sig := (4095725695, 2081391088)
def w177 : Sig := (4095725695, 2144336383)
def w178 : Sig := (2492617289, 1074266368)
def w179 : Sig := (2492617289, 1426760020)
def w180 : Sig := (2492617289, 1472919903)
def w181 : Sig := (2484228169, 3222799104)
def w182 : Sig := (81793920, 3222799104)
def w183 : Sig := (2498909129, 3222799104)
def w184 : Sig := (2498909129, 3285744399)
def w185 : Sig := (4110406655, 4292869119)
def w186 : Sig := (2501006409, 1074266368)
def w187 : Sig := (3040269531, 1078462721)
def w188 : Sig := (2517784649, 1074266368)
def w189 : Sig := (3596310893, 1082659074)
def w190 : Sig := (3883900414, 1074266368)
def w191 : Sig := (4152352255, 1086855427)
def w192 : Sig := (4160741375, 1439349079)
def w193 : Sig := (134225920, 0)
def w194 : Sig := (402677761, 0)
def w195 : Sig := (134225920, 16785412)
def w196 : Sig := (134225920, 33570824)
def w197 : Sig := (402677761, 62945295)
def w198 : Sig := (134225920, 352493652)
def w199 : Sig := (402677761, 398653535)
def w200 : Sig := (402677761, 1074266368)
def w201 : Sig := (142615040, 0)
def w202 : Sig := (142615040, 335708240)
def w203 : Sig := (142615040, 352493652)
def w204 : Sig := (142615040, 356690005)
def w205 : Sig := (142615040, 360886358)
def w206 : Sig := (142615040, 365082711)
def w207 : Sig := (411066881, 352493652)
def w208 : Sig := (411066881, 365082711)
def w209 : Sig := (142615040, 386064476)
def w210 : Sig := (142615040, 398653535)
def w211 : Sig := (411066881, 398653535)
def w212 : Sig := (2290229768, 352493652)
def w213 : Sig := (2558681609, 398653535)
def w214 : Sig := (142615040, 486776948)
def w215 : Sig := (411066881, 532936831)
def w216 : Sig := (3900940814, 486776948)
def w217 : Sig := (4169392655, 532936831)
def w218 : Sig := (143663680, 352493652)
def w219 : Sig := (412115521, 398653535)
def w220 : Sig := (142615040, 889626836)
def w221 : Sig := (411066881, 935786719)
def w222 : Sig := (144450160, 889626836)
def w223 : Sig := (412902001, 935786719)
def w224 : Sig := (3902775934, 1023910132)
def w225 : Sig := (144712320, 352493652)
def w226 : Sig := (413164161, 398653535)
def w227 : Sig := (146809600, 352493652)
def w228 : Sig := (415261441, 398653535)
def w229 : Sig := (148906880, 365082711)
def w230 : Sig := (142615040, 1426760020)
def w231 : Sig := (411066881, 1472919903)
def w232 : Sig := (142615040, 2501026388)
def w233 : Sig := (411066881, 2547186271)
def w234 : Sig := (148906880, 2547186271)
def w235 : Sig := (148906880, 3222799104)
def w236 : Sig := (417358721, 3222799104)
def w237 : Sig := (148906880, 3239584516)
def w238 : Sig := (148906880, 3256369928)
def w239 : Sig := (417358721, 3285744399)
def w240 : Sig := (148906880, 3575292756)
def w241 : Sig := (417358721, 3621452639)
def w242 : Sig := (151004160, 0)
def w243 : Sig := (690267282, 4196353)
def w244 : Sig := (159393280, 352493652)
def w245 : Sig := (427845121, 398653535)
def w246 : Sig := (698656402, 4196353)
def w247 : Sig := (698656402, 356690005)
def w248 : Sig := (967108243, 398653535)
def w249 : Sig := (165685120, 3222799104)
def w250 : Sig := (702850962, 3226995457)
def w251 : Sig := (702850962, 3579489109)
def w252 : Sig := (167782400, 0)
def w253 : Sig := (1246308644, 8392706)
def w254 : Sig := (176171520, 352493652)
def w255 : Sig := (444623361, 398653535)
def w256 : Sig := (1254697764, 8392706)
def w257 : Sig := (1254697764, 360886358)
def w258 : Sig := (1523149605, 398653535)
def w259 : Sig := (182463360, 3222799104)
def w260 : Sig := (1256795044, 3231191810)
def w261 : Sig := (1256795044, 3583685462)
def w262 : Sig := (1802350006, 12589059)
def w263 : Sig := (1810739126, 12589059)
def w264 : Sig := (1810739126, 335708240)
def w265 : Sig := (1810739126, 365082711)
def w266 : Sig := (2079190967, 398653535)
def w267 : Sig := (1810739126, 3235388163)
def w268 : Sig := (201338880, 0)
def w269 : Sig := (2618454089, 352493652)
def w270 : Sig := (2618454089, 398653535)
def w271 : Sig := (2618454089, 1074266368)
def w272 : Sig := (2618454089, 1091051780)
def w273 : Sig := (2618454089, 1107837192)
def w274 : Sig := (2618454089, 1137211663)
def w275 : Sig := (209728000, 352493652)
def w276 : Sig := (478179841, 398653535)
def w277 : Sig := (2626843209, 1074266368)
def w278 : Sig := (2626843209, 1426760020)
def w279 : Sig := (2626843209, 1472919903)
def w280 : Sig := (4237554255, 1561043316)
def w281 : Sig := (2627629689, 1963893204)
def w282 : Sig := (4238340735, 2098176500)
def w283 : Sig := (2633135049, 3575292756)
def w284 : Sig := (2633135049, 3621452639)
def w285 : Sig := (2635232329, 1074266368)
def w286 : Sig := (2652010569, 1074266368)
def w287 : Sig := (251673600, 0)
def w288 : Sig := (4011834494, 335708240)
def w289 : Sig := (4280286335, 365082711)
def w290 : Sig := (2668788809, 1074266368)
def w291 : Sig := (4026515454, 1074266368)
def w292 : Sig := (4294967295, 1103640839)
def w293 : Sig := (4026515454, 1409974608)
def w294 : Sig := (4294967295, 1409974608)
def w295 : Sig := (4026515454, 1426760020)
def w296 : Sig := (4294967295, 1439349079)
def w297 : Sig := (4294967295, 1472919903)
def w298 : Sig := (0, 2098176)
def w299 : Sig := (268451841, 65043471)
def w300 : Sig := (0, 2822047392)
def w301 : Sig := (0, 2855618216)
def w302 : Sig := (0, 2859814569)
def w303 : Sig := (0, 2864010922)
def w304 : Sig := (0, 2868207275)
def w305 : Sig := (268451841, 2855618216)
def w306 : Sig := (268451841, 2868207275)
def w307 : Sig := (0, 2872403628)
def w308 : Sig := (0, 2884992687)
def w309 : Sig := (268451841, 2884992687)
def w310 : Sig := (2147614728, 2855618216)
def w311 : Sig := (2416066569, 2884992687)
def w312 : Sig := (0, 2922759864)
def w313 : Sig := (268451841, 2952134335)
def w314 : Sig := (3758325774, 2922759864)
def w315 : Sig := (4026777615, 2952134335)
def w316 : Sig := (1048640, 2855618216)
def w317 : Sig := (269500481, 2884992687)
def w318 : Sig := (0, 3124184808)
def w319 : Sig := (268451841, 3153559279)
def w320 : Sig := (0, 3191326456)
def w321 : Sig := (0, 3208111868)
def w322 : Sig := (268451841, 3220700927)
def w323 : Sig := (2148663368, 3191326456)
def w324 : Sig := (2417115209, 3220700927)
def w325 : Sig := (1835120, 3124184808)
def w326 : Sig := (270286961, 3153559279)
def w327 : Sig := (3760160894, 3191326456)
def w328 : Sig := (4028612735, 3220700927)
def w329 : Sig := (0, 3929884584)
def w330 : Sig := (268451841, 3959259055)
def w331 : Sig := (0, 4265592824)
def w332 : Sig := (8389120, 2855618216)
def w333 : Sig := (276840961, 2884992687)
def w334 : Sig := (8389120, 3208111868)
def w335 : Sig := (276840961, 3220700927)
def w336 : Sig := (1626178486, 3220700927)
def w337 : Sig := (8389120, 3929884584)
def w338 : Sig := (14680960, 3224897280)
def w339 : Sig := (14680960, 3929884584)
def w340 : Sig := (283132801, 3959259055)
def w341 : Sig := (14680960, 4265592824)
def w342 : Sig := (283132801, 4294967295)
def w343 : Sig := (4043293695, 4294967295)
def w344 : Sig := (556041362, 2859814569)
def w345 : Sig := (824493203, 2884992687)
def w346 : Sig := (568625042, 3934080937)
def w347 : Sig := (837076883, 3959259055)
def w348 : Sig := (1112082724, 2864010922)
def w349 : Sig := (1380534565, 2884992687)
def w350 : Sig := (1122569124, 3938277290)
def w351 : Sig := (1391020965, 3959259055)
def w352 : Sig := (1668124086, 2822047392)
def w353 : Sig := (1668124086, 2868207275)
def w354 : Sig := (1936575927, 2884992687)
def w355 : Sig := (1676513206, 3220700927)
def w356 : Sig := (1676513206, 3896313760)
def w357 : Sig := (1676513206, 3942473643)
def w358 : Sig := (1944965047, 3959259055)
def w359 : Sig := (2484228169, 1076364544)
def w360 : Sig := (67112960, 2855618216)
def w361 : Sig := (335564801, 2884992687)
def w362 : Sig := (2484228169, 3929884584)
def w363 : Sig := (2484228169, 3959259055)
def w364 : Sig := (4094939215, 3997026232)
def w365 : Sig := (2484228169, 4265592824)
def w366 : Sig := (2484228169, 4294967295)
def w367 : Sig := (2485014649, 4198451176)
def w368 : Sig := (4095725695, 4265592824)
def w369 : Sig := (3877608574, 673514656)
def w370 : Sig := (4146060415, 719674539)
def w371 : Sig := (4146060415, 1072168191)
def w372 : Sig := (4146060415, 1747781024)
def w373 : Sig := (3883900414, 3896313760)
def w374 : Sig := (4152352255, 3896313760)
def w375 : Sig := (3883900414, 3929884584)
def w376 : Sig := (4152352255, 3942473643)
def w377 : Sig := (4152352255, 3959259055)
def w378 : Sig := (3892289534, 3896313760)
def w379 : Sig := (4160741375, 3942473643)
def w380 : Sig := (4160741375, 4294967295)
def w381 : Sig := (134225920, 2098176)
def w382 : Sig := (142615040, 354591828)
def w383 : Sig := (411066881, 400751711)
def w384 : Sig := (134225920, 2855618216)
def w385 : Sig := (402677761, 2855618216)
def w386 : Sig := (134225920, 2872403628)
def w387 : Sig := (402677761, 2884992687)
def w388 : Sig := (142615040, 2855618216)
def w389 : Sig := (142615040, 3208111868)
def w390 : Sig := (411066881, 3220700927)
def w391 : Sig := (148906880, 3224897280)
def w392 : Sig := (148906880, 3929884584)
def w393 : Sig := (417358721, 3959259055)
def w394 : Sig := (148906880, 4282378236)
def w395 : Sig := (417358721, 4294967295)
def w396 : Sig := (184560640, 2098176)
def w397 : Sig := (199241600, 2213576207)
def w398 : Sig := (1809952646, 2415001151)
def w399 : Sig := (199241600, 2549284447)
def w400 : Sig := (200028080, 3019275983)
def w401 : Sig := (1810739126, 3157755632)
def w402 : Sig := (1810739126, 3220700927)
def w403 : Sig := (3958353854, 3220700927)
def w404 : Sig := (1811787766, 3220700927)
def w405 : Sig := (199241600, 3224897280)
def w406 : Sig := (2618454089, 1059579132)
def w407 : Sig := (2618454089, 1072168191)
def w408 : Sig := (2618454089, 1076364544)
def w409 : Sig := (201338880, 2855618216)
def w410 : Sig := (2618454089, 3929884584)
def w411 : Sig := (2618454089, 3959259055)
def w412 : Sig := (2626843209, 4282378236)
def w413 : Sig := (2626843209, 4294967295)
def w414 : Sig := (218117120, 2098176)
def w415 : Sig := (3172398171, 1063775485)
def w416 : Sig := (2635232329, 1076364544)
def w417 : Sig := (3182884571, 4286574589)
def w418 : Sig := (234895360, 2098176)
def w419 : Sig := (3726342253, 1067971838)
def w420 : Sig := (2652010569, 1076364544)
def w421 : Sig := (3738925933, 4290770942)
def w422 : Sig := (251673600, 2098176)
def w423 : Sig := (251673600, 6294529)
def w424 : Sig := (251673600, 10490882)
def w425 : Sig := (520125441, 2098176)
def w426 : Sig := (251673600, 18883588)
def w427 : Sig := (251673600, 35669000)
def w428 : Sig := (520125441, 65043471)
def w429 : Sig := (788577282, 2098176)
def w430 : Sig := (1325480964, 2098176)
def w431 : Sig := (2399288328, 2098176)
def w432 : Sig := (251673600, 136381472)
def w433 : Sig := (4009999374, 203523120)
def w434 : Sig := (251935760, 2098176)
def w435 : Sig := (252197920, 2098176)
def w436 : Sig := (1863171126, 2098176)
def w437 : Sig := (252722240, 2098176)
def w438 : Sig := (251673600, 337806416)
def w439 : Sig := (2668788809, 354591828)
def w440 : Sig := (2668788809, 400751711)
def w441 : Sig := (251673600, 539231360)
def w442 : Sig := (4011834494, 673514656)
def w443 : Sig := (4280286335, 719674539)
def w444 : Sig := (253508720, 807797952)
def w445 : Sig := (4011834494, 1009222896)
def w446 : Sig := (4280286335, 1072168191)
def w447 : Sig := (253770880, 2098176)
def w448 : Sig := (790936722, 6294529)
def w449 : Sig := (1059388563, 65043471)
def w450 : Sig := (4282383615, 1072168191)
def w451 : Sig := (255868160, 2098176)
def w452 : Sig := (1330199844, 10490882)
def w453 : Sig := (1598651685, 65043471)
def w454 : Sig := (4284480895, 1072168191)
def w455 : Sig := (1869462966, 2098176)
def w456 : Sig := (1869462966, 14687235)
def w457 : Sig := (2137914807, 65043471)
def w458 : Sig := (251673600, 1076364544)
def w459 : Sig := (520125441, 1076364544)
def w460 : Sig := (2667740169, 1076364544)
def w461 : Sig := (521174081, 1076364544)
def w462 : Sig := (2668788809, 1076364544)
def w463 : Sig := (2668788809, 1093149956)
def w464 : Sig := (2668788809, 1109935368)
def w465 : Sig := (2668788809, 1139309839)
def w466 : Sig := (3205692491, 1076364544)
def w467 : Sig := (3742596173, 1076364544)
def w468 : Sig := (2668788809, 1210647840)
def w469 : Sig := (4279499855, 1277789488)
def w470 : Sig := (2669050969, 1076364544)
def w471 : Sig := (2669313129, 1076364544)
def w472 : Sig := (4280286335, 1076364544)
def w473 : Sig := (2668788809, 1613497728)
def w474 : Sig := (4280286335, 1747781024)
def w475 : Sig := (2669575289, 1882064320)
def w476 : Sig := (4280286335, 2083489264)
def w477 : Sig := (3208051931, 1080560897)
def w478 : Sig := (3747315053, 1084757250)
def w479 : Sig := (4018126334, 1076364544)
def w480 : Sig := (4286578175, 1088953603)
def w481 : Sig := (260062720, 2098176)
def w482 : Sig := (260062720, 354591828)
def w483 : Sig := (528514561, 400751711)
def w484 : Sig := (799325842, 358788181)
def w485 : Sig := (1338588964, 362984534)
def w486 : Sig := (1877852086, 367180887)
def w487 : Sig := (2677177929, 1076364544)
def w488 : Sig := (2677177929, 1428858196)
def w489 : Sig := (2677177929, 1475018079)
def w490 : Sig := (251673600, 2150630912)
def w491 : Sig := (251673600, 2855618216)
def w492 : Sig := (520125441, 2884992687)
def w493 : Sig := (4280286335, 3220700927)
def w494 : Sig := (790936722, 2859814569)
def w495 : Sig := (1059388563, 2884992687)
def w496 : Sig := (1330199844, 2864010922)
def w497 : Sig := (1598651685, 2884992687)
def w498 : Sig := (1869462966, 2822047392)
def w499 : Sig := (1869462966, 2868207275)
def w500 : Sig := (2137914807, 2884992687)
def w501 : Sig := (2668788809, 3224897280)
def w502 : Sig := (2668788809, 3929884584)
def w503 : Sig := (2668788809, 3959259055)
def w504 : Sig := (4018126334, 3896313760)
def w505 : Sig := (4286578175, 3896313760)
def w506 : Sig := (4018126334, 3929884584)
def w507 : Sig := (4286578175, 3942473643)
def w508 : Sig := (4286578175, 3959259055)
def w509 : Sig := (260062720, 3208111868)
def w510 : Sig := (528514561, 3220700927)
def w511 : Sig := (1877852086, 3220700927)
def w512 : Sig := (2677177929, 4282378236)
def w513 : Sig := (2677177929, 4294967295)
def w514 : Sig := (266354560, 3224897280)
def w515 : Sig := (534806401, 3287842575)
def w516 : Sig := (4293132175, 3489267519)
def w517 : Sig := (803520402, 3229093633)
def w518 : Sig := (1340686244, 3233289986)
def w519 : Sig := (1877852086, 3237486339)
def w520 : Sig := (2683469769, 3224897280)
def w521 : Sig := (2683469769, 3287842575)
def w522 : Sig := (266354560, 3577390932)
def w523 : Sig := (534806401, 3623550815)
def w524 : Sig := (2683469769, 3577390932)
def w525 : Sig := (2683469769, 3623550815)
def w526 : Sig := (266354560, 3929884584)
def w527 : Sig := (534806401, 3959259055)
def w528 : Sig := (4026515454, 3896313760)
def w529 : Sig := (4294967295, 3942473643)
def w530 : Sig := (4294967295, 3959259055)
def w531 : Sig := (536641521, 4093542351)
def w532 : Sig := (4026515454, 4232022000)
def w533 : Sig := (4294967295, 4232022000)
def w534 : Sig := (4026515454, 4248807412)
def w535 : Sig := (4026515454, 4265592824)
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
theorem valid1 : table1.all (fun b => b.all (holds 14 0 prev0)) = true := by
  simp only [table1,List.all_cons,List.all_nil,List.all_append,Bool.and_self,Bool.and_self]
theorem done1 : ∀ t w, (t,w) ∈ prev1 (slot t w) → w.Nodup → refused 1 t w :=
  fun t w => certify (by decide) done0 (eachBucket _ _ valid1 (slot t w)) t w
def b2_23_0 : List State := [(1,[w50,w322])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb2_23_0 : b2_23_0.all (holds 14 1 prev1) = true := by decide +kernel
def b2_38_0 : List State := [(1,[w54,w309])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb2_38_0 : b2_38_0.all (holds 14 1 prev1) = true := by decide +kernel
def table2 : List (List State) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],(b2_23_0),[],[],[],[],[],[],[],[],[],[],[],[],[],[],(b2_38_0),[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def prev2 := atBucket table2
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid2 : table2.all (fun b => b.all (holds 14 1 prev1)) = true := by
  simp only [table2,List.all_cons,List.all_nil,List.all_append,cb2_23_0,cb2_38_0,Bool.and_self]
theorem done2 : ∀ t w, (t,w) ∈ prev2 (slot t w) → w.Nodup → refused 2 t w :=
  fun t w => certify (by decide) done1 (eachBucket _ _ valid2 (slot t w)) t w
def b3_0_0 : List State := [(1,[w301,w108,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_0_0 : b3_0_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_1_0 : List State := [(1,[w104,w309,w168]),(1,[w322,w106,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_1_0 : b3_1_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_2_0 : List State := [(1,[w394,w309,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_2_0 : b3_2_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_3_0 : List State := [(1,[w240,w322,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_3_0 : b3_3_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_5_0 : List State := [(1,[w49,w322,w153]),(1,[w301,w103,w462]),(1,[w341,w10,w365])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_5_0 : b3_5_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_6_0 : List State := [(1,[w90,w153,w291])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_6_0 : b3_6_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_8_0 : List State := [(1,[w339,w395,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_8_0 : b3_8_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_9_0 : List State := [(1,[w339,w211,w502]),(1,[w392,w211,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_9_0 : b3_9_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_10_0 : List State := [(1,[w301,w30,w50]),(1,[w322,w153,w446]),(1,[w331,w10,w153]),(1,[w331,w10,w176]),(1,[w339,w510,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_10_0 : b3_10_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_11_0 : List State := [(1,[w301,w440,w462]),(1,[w395,w153,w328])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_11_0 : b3_11_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_13_0 : List State := [(1,[w339,w390,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_13_0 : b3_13_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_14_0 : List State := [(1,[w320,w90,w476])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_14_0 : b3_14_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_15_0 : List State := [(1,[w301,w90,w474]),(1,[w339,w502,w373]),(1,[w394,w10,w368])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_15_0 : b3_15_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_16_0 : List State := [(1,[w104,w322,w153]),(1,[w339,w211,w62]),(1,[w339,w502,w513]),(1,[w526,w395,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_16_0 : b3_16_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_17_0 : List State := [(1,[w301,w79,w90])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_17_0 : b3_17_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_18_0 : List State := [(1,[w339,w211,w410])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_18_0 : b3_18_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_19_0 : List State := [(1,[w211,w502,w289]),(1,[w309,w241,w176]),(1,[w309,w267,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_19_0 : b3_19_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_20_0 : List State := [(1,[w28,w50,w309]),(1,[w329,w211,w520]),(1,[w422,w324,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_20_0 : b3_20_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_21_0 : List State := [(1,[w322,w342,w153]),(1,[w339,w362,w504])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_21_0 : b3_21_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_24_0 : List State := [(1,[w53,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_24_0 : b3_24_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_28_0 : List State := [(1,[w322,w122,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_28_0 : b3_28_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_29_0 : List State := [(1,[w90,w322,w153]),(1,[w320,w10,w50])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_29_0 : b3_29_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_31_0 : List State := [(1,[w339,w483,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_31_0 : b3_31_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_33_0 : List State := [(1,[w322,w96,w153]),(1,[w339,w30,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_33_0 : b3_33_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_36_0 : List State := [(1,[w90,w153,w366])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_36_0 : b3_36_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_37_0 : List State := [(1,[w331,w10,w173]),(1,[w339,w61,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_37_0 : b3_37_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_39_0 : List State := [(1,[w90,w324,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_39_0 : b3_39_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_40_0 : List State := [(1,[w322,w153,w445])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_40_0 : b3_40_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_42_0 : List State := [(1,[w90,w390,w277]),(1,[w331,w10,w162]),(1,[w341,w322,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_42_0 : b3_42_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_43_0 : List State := [(1,[w339,w279,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_43_0 : b3_43_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_44_0 : List State := [(1,[w322,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_44_0 : b3_44_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_45_0 : List State := [(1,[w339,w502,w489]),(1,[w510,w153,w328])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_45_0 : b3_45_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_47_0 : List State := [(1,[w240,w309,w168]),(1,[w339,w241,w502]),(1,[w339,w413,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_47_0 : b3_47_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_49_0 : List State := [(1,[w309,w144,w271]),(1,[w339,w229,w422])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_49_0 : b3_49_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_50_0 : List State := [(1,[w301,w90,w472]),(1,[w329,w30,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_50_0 : b3_50_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_51_0 : List State := [(1,[w90,w168,w363])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_51_0 : b3_51_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_52_0 : List State := [(1,[w90,w322,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_52_0 : b3_52_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_53_0 : List State := [(1,[w322,w340,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_53_0 : b3_53_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_54_0 : List State := [(1,[w301,w10,w54]),(1,[w301,w104,w476])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_54_0 : b3_54_0.all (holds 14 2 prev2) = true := by decide +kernel
def b3_55_0 : List State := [(1,[w339,w322,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb3_55_0 : b3_55_0.all (holds 14 2 prev2) = true := by decide +kernel
def table3 : List (List State) := [(b3_0_0),(b3_1_0),(b3_2_0),(b3_3_0),[],(b3_5_0),(b3_6_0),[],(b3_8_0),(b3_9_0),(b3_10_0),(b3_11_0),[],(b3_13_0),(b3_14_0),(b3_15_0),(b3_16_0),(b3_17_0),(b3_18_0),(b3_19_0),(b3_20_0),(b3_21_0),[],[],(b3_24_0),[],[],[],(b3_28_0),(b3_29_0),[],(b3_31_0),[],(b3_33_0),[],[],(b3_36_0),(b3_37_0),[],(b3_39_0),(b3_40_0),[],(b3_42_0),(b3_43_0),(b3_44_0),(b3_45_0),[],(b3_47_0),[],(b3_49_0),(b3_50_0),(b3_51_0),(b3_52_0),(b3_53_0),(b3_54_0),(b3_55_0),[],[],[]]
def prev3 := atBucket table3
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid3 : table3.all (fun b => b.all (holds 14 2 prev2)) = true := by
  simp only [table3,List.all_cons,List.all_nil,List.all_append,cb3_0_0,cb3_1_0,cb3_2_0,cb3_3_0,cb3_5_0,cb3_6_0,cb3_8_0,cb3_9_0,cb3_10_0,cb3_11_0,cb3_13_0,cb3_14_0,cb3_15_0,cb3_16_0,cb3_17_0,cb3_18_0,cb3_19_0,cb3_20_0,cb3_21_0,cb3_24_0,cb3_28_0,cb3_29_0,cb3_31_0,cb3_33_0,cb3_36_0,cb3_37_0,cb3_39_0,cb3_40_0,cb3_42_0,cb3_43_0,cb3_44_0,cb3_45_0,cb3_47_0,cb3_49_0,cb3_50_0,cb3_51_0,cb3_52_0,cb3_53_0,cb3_54_0,cb3_55_0,Bool.and_self]
theorem done3 : ∀ t w, (t,w) ∈ prev3 (slot t w) → w.Nodup → refused 3 t w :=
  fun t w => certify (by decide) done2 (eachBucket _ _ valid3 (slot t w)) t w
def b4_0_0 : List State := [(1,[w28,w90,w153,w363]),(1,[w90,w203,w309,w179]),(1,[w90,w211,w462,w191]),(1,[w90,w363,w278,w462]),(1,[w90,w385,w211,w462]),(1,[w96,w428,w362,w278]),(1,[w203,w235,w387,w153]),(1,[w203,w309,w134,w271]),(1,[w240,w309,w42,w162]),(1,[w275,w514,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_0_0 : b4_0_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_0_1 : List State := [(1,[w301,w90,w200,w211]),(1,[w301,w153,w504,w446]),(1,[w301,w339,w153,w504]),(1,[w301,w514,w211,w511]),(1,[w309,w122,w462,w189]),(1,[w309,w134,w153,w507]),(1,[w309,w510,w153,w42]),(1,[w339,w394,w309,w462]),(1,[w340,w395,w492,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_0_1 : b4_0_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_1_0 : List State := [(1,[w28,w90,w309,w402]),(1,[w90,w211,w390,w81]),(1,[w90,w309,w153,w168]),(1,[w90,w462,w489,w296]),(1,[w104,w309,w153,w42]),(1,[w240,w309,w153,w31]),(1,[w301,w90,w211,w81]),(1,[w301,w90,w279,w462]),(1,[w301,w90,w335,w153]),(1,[w301,w514,w211,w52])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_1_0 : b4_1_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_1_1 : List State := [(1,[w309,w134,w153,w89]),(1,[w309,w448,w350,w153]),(1,[w309,w517,w144,w153]),(1,[w339,w203,w96,w456]),(1,[w482,w326,w153,w315]),(1,[w514,w309,w510,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_1_1 : b4_1_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_2_0 : List State := [(1,[w90,w279,w412,w462]),(1,[w90,w390,w462,w296]),(1,[w90,w482,w309,w81]),(1,[w203,w405,w309,w153]),(1,[w300,w90,w153,w504]),(1,[w301,w90,w153,w528]),(1,[w301,w104,w153,w445]),(1,[w301,w526,w395,w153]),(1,[w309,w250,w127,w153]),(1,[w332,w90,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_2_0 : b4_2_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_2_1 : List State := [(1,[w389,w235,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_2_1 : b4_2_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_3_0 : List State := [(1,[w28,w301,w90,w476]),(1,[w58,w339,w10,w362]),(1,[w90,w211,w271,w296]),(1,[w235,w309,w153,w376]),(1,[w240,w309,w173,w42]),(1,[w301,w30,w134,w153]),(1,[w301,w67,w211,w462]),(1,[w301,w90,w33,w153]),(1,[w301,w90,w153,w442]),(1,[w301,w90,w153,w479])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_3_0 : b4_3_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_3_1 : List State := [(1,[w301,w90,w271,w373]),(1,[w301,w211,w236,w462]),(1,[w301,w240,w309,w176]),(1,[w309,w115,w134,w271]),(1,[w309,w134,w278,w462]),(1,[w309,w452,w153,w419]),(1,[w309,w483,w153,w42]),(1,[w340,w492,w138,w153]),(1,[w389,w391,w10,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_3_1 : b4_3_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_4_0 : List State := [(1,[w26,w90,w313,w153]),(1,[w28,w339,w309,w153]),(1,[w58,w309,w340,w153]),(1,[w90,w10,w323,w153]),(1,[w90,w203,w271,w293]),(1,[w90,w389,w211,w81]),(1,[w90,w389,w279,w462]),(1,[w193,w309,w144,w153]),(1,[w230,w514,w309,w153]),(1,[w301,w40,w241,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_4_0 : b4_4_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_4_1 : List State := [(1,[w301,w90,w153,w180]),(1,[w301,w235,w211,w271]),(1,[w301,w339,w211,w271]),(1,[w301,w526,w510,w153]),(1,[w320,w90,w10,w402]),(1,[w337,w10,w462,w488]),(1,[w339,w203,w502,w42]),(1,[w339,w491,w153,w279]),(1,[w422,w322,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_4_1 : b4_4_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_5_0 : List State := [(1,[w28,w90,w322,w153]),(1,[w90,w309,w499,w153]),(1,[w90,w509,w309,w462]),(1,[w301,w90,w241,w462]),(1,[w301,w90,w390,w81]),(1,[w301,w90,w413,w462]),(1,[w301,w90,w462,w374]),(1,[w301,w211,w462,w493]),(1,[w301,w259,w211,w153]),(1,[w301,w422,w103,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_5_0 : b4_5_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_5_1 : List State := [(1,[w320,w90,w10,w462]),(1,[w339,w10,w412,w502]),(1,[w339,w491,w241,w153]),(1,[w389,w211,w462,w446]),(1,[w389,w309,w340,w462]),(1,[w482,w309,w42,w176]),(1,[w482,w340,w492,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_5_1 : b4_5_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_6_0 : List State := [(1,[w39,w90,w322,w153]),(1,[w53,w301,w10,w153]),(1,[w53,w301,w10,w176]),(1,[w90,w203,w462,w294]),(1,[w90,w211,w462,w297]),(1,[w90,w309,w153,w179]),(1,[w90,w309,w456,w462]),(1,[w90,w389,w309,w408]),(1,[w90,w390,w279,w462]),(1,[w203,w392,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_6_0 : b4_6_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_6_1 : List State := [(1,[w211,w462,w446,w296]),(1,[w240,w10,w176,w296]),(1,[w301,w90,w23,w462]),(1,[w301,w90,w211,w277]),(1,[w301,w90,w213,w462]),(1,[w301,w90,w462,w375]),(1,[w301,w101,w211,w462]),(1,[w301,w211,w462,w450]),(1,[w301,w235,w153,w279]),(1,[w309,w96,w462,w488])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_6_1 : b4_6_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_6_2 : List State := [(1,[w309,w448,w135,w153]),(1,[w334,w90,w309,w153]),(1,[w339,w389,w10,w502]),(1,[w340,w492,w153,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_6_2 : b4_6_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_7_0 : List State := [(1,[w10,w448,w350,w362]),(1,[w203,w391,w309,w153]),(1,[w203,w514,w330,w153]),(1,[w301,w95,w211,w462]),(1,[w301,w235,w241,w153]),(1,[w301,w462,w489,w446]),(1,[w308,w90,w203,w81]),(1,[w309,w448,w518,w153]),(1,[w318,w90,w16,w153]),(1,[w320,w339,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_7_0 : b4_7_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_7_1 : List State := [(1,[w339,w10,w138,w502]),(1,[w394,w526,w309,w153]),(1,[w482,w153,w42,w293])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_7_1 : b4_7_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_8_0 : List State := [(1,[w37,w90,w309,w153]),(1,[w90,w30,w153,w362]),(1,[w90,w309,w278,w507]),(1,[w90,w322,w127,w153]),(1,[w90,w389,w309,w271]),(1,[w235,w309,w138,w153]),(1,[w301,w10,w144,w271]),(1,[w301,w63,w462,w489]),(1,[w301,w90,w422,w372]),(1,[w301,w390,w462,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_8_0 : b4_8_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_8_1 : List State := [(1,[w301,w514,w153,w74]),(1,[w309,w134,w153,w477]),(1,[w309,w340,w456,w153]),(1,[w320,w90,w10,w173]),(1,[w320,w90,w30,w153]),(1,[w339,w10,w265,w456]),(1,[w339,w491,w211,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_8_1 : b4_8_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_9_0 : List State := [(1,[w90,w203,w309,w290]),(1,[w90,w309,w153,w507]),(1,[w203,w309,w340,w271]),(1,[w203,w309,w462,w289]),(1,[w235,w240,w309,w153]),(1,[w301,w88,w211,w462]),(1,[w301,w90,w61,w52]),(1,[w301,w90,w399,w422]),(1,[w301,w90,w436,w153]),(1,[w301,w99,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_9_0 : b4_9_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_9_1 : List State := [(1,[w301,w211,w271,w446]),(1,[w301,w238,w211,w153]),(1,[w301,w240,w43,w176]),(1,[w301,w514,w241,w362]),(1,[w309,w96,w462,w376]),(1,[w309,w144,w456,w153]),(1,[w339,w10,w502,w488]),(1,[w339,w211,w502]),(1,[w339,w422,w241,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_9_1 : b4_9_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_10_0 : List State := [(1,[w58,w339,w10,w138]),(1,[w90,w203,w322,w153]),(1,[w90,w309,w65,w153]),(1,[w90,w309,w456,w477]),(1,[w203,w526,w340,w362]),(1,[w301,w90,w211,w502]),(1,[w301,w90,w233,w462]),(1,[w301,w235,w211,w362]),(1,[w309,w122,w452,w402]),(1,[w309,w122,w496,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_10_0 : b4_10_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_10_1 : List State := [(1,[w339,w193,w211,w362]),(1,[w340,w492,w510,w153]),(1,[w514,w241,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_10_1 : b4_10_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_11_0 : List State := [(1,[w28,w240,w309,w153]),(1,[w39,w394,w309,w162]),(1,[w58,w90,w309,w52]),(1,[w203,w235,w153,w293]),(1,[w235,w309,w153,w278]),(1,[w301,w63,w211,w462]),(1,[w301,w90,w81,w489]),(1,[w301,w90,w402,w504]),(1,[w301,w90,w510,w502]),(1,[w301,w240,w10,w168])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_11_0 : b4_11_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_11_1 : List State := [(1,[w301,w422,w153,w407]),(1,[w301,w482,w514,w176]),(1,[w301,w514,w483,w153]),(1,[w309,w122,w127,w271]),(1,[w309,w122,w452,w462]),(1,[w309,w153,w42,w75]),(1,[w309,w278,w462,w446]),(1,[w329,w203,w10,w520]),(1,[w339,w203,w309,w81]),(1,[w339,w203,w363,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_11_1 : b4_11_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_11_2 : List State := [(1,[w339,w211,w462,w314]),(1,[w339,w309,w456,w153]),(1,[w394,w10,w173,w314]),(1,[w482,w309,w153,w327])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_11_2 : b4_11_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_12_0 : List State := [(1,[w90,w201,w390,w153]),(1,[w90,w203,w309,w65]),(1,[w90,w203,w309,w286]),(1,[w90,w208,w462,w296]),(1,[w203,w309,w96,w81]),(1,[w203,w340,w492,w278]),(1,[w301,w10,w109,w462]),(1,[w301,w90,w59,w153]),(1,[w301,w90,w157,w168]),(1,[w301,w90,w455,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_12_0 : b4_12_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_12_1 : List State := [(1,[w301,w104,w10,w176]),(1,[w301,w483,w153,w43]),(1,[w301,w514,w50,w241]),(1,[w307,w90,w211,w462]),(1,[w309,w134,w519,w153]),(1,[w309,w153,w446,w507]),(1,[w309,w241,w515,w153]),(1,[w309,w448,w144,w153]),(1,[w320,w90,w322,w153]),(1,[w339,w10,w502,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_12_1 : b4_12_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_12_2 : List State := [(1,[w339,w203,w309,w176]),(1,[w339,w211,w127,w502]),(1,[w448,w134,w153,w293]),(1,[w514,w309,w153,w75])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_12_2 : b4_12_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_13_0 : List State := [(1,[w28,w49,w309,w153]),(1,[w57,w90,w309,w153]),(1,[w90,w105,w309,w153]),(1,[w90,w138,w279,w462]),(1,[w90,w339,w211,w502]),(1,[w90,w384,w211,w462]),(1,[w90,w390,w248,w462]),(1,[w90,w483,w462,w296]),(1,[w203,w249,w309,w153]),(1,[w203,w309,w96,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_13_0 : b4_13_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_13_1 : List State := [(1,[w203,w309,w250,w153]),(1,[w211,w390,w462,w446]),(1,[w235,w211,w153,w362]),(1,[w240,w309,w167,w19]),(1,[w301,w90,w211,w471]),(1,[w301,w93,w211,w462]),(1,[w301,w211,w462,w454]),(1,[w309,w144,w153,w42]),(1,[w309,w346,w452,w153]),(1,[w320,w90,w10,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_13_1 : b4_13_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_13_2 : List State := [(1,[w320,w90,w462,w42]),(1,[w339,w10,w211,w502]),(1,[w339,w203,w390,w462]),(1,[w339,w211,w153,w69]),(1,[w339,w240,w10,w502]),(1,[w422,w309,w144,w402]),(1,[w422,w390,w153,w328]),(1,[w482,w309,w517,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_13_2 : b4_13_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_14_0 : List State := [(1,[w90,w203,w335,w153]),(1,[w90,w309,w138,w271]),(1,[w90,w309,w153,w530]),(1,[w90,w309,w456,w478]),(1,[w90,w422,w322,w153]),(1,[w90,w482,w462,w293]),(1,[w203,w309,w153,w371]),(1,[w235,w309,w211,w153]),(1,[w301,w90,w206,w462]),(1,[w301,w90,w390,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_14_0 : b4_14_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_14_1 : List State := [(1,[w301,w144,w157,w462]),(1,[w301,w514,w153,w369]),(1,[w320,w240,w10,w153]),(1,[w339,w509,w10,w502]),(1,[w389,w391,w309,w153]),(1,[w422,w309,w144,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_14_1 : b4_14_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_15_0 : List State := [(1,[w41,w240,w309,w153]),(1,[w58,w90,w153,w293]),(1,[w67,w211,w462,w296]),(1,[w90,w203,w309,w285]),(1,[w90,w240,w309,w271]),(1,[w90,w389,w211,w456]),(1,[w90,w389,w363,w502]),(1,[w90,w389,w422,w282]),(1,[w203,w237,w309,w153]),(1,[w203,w309,w462,w445])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_15_0 : b4_15_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_15_1 : List State := [(1,[w203,w422,w309,w64]),(1,[w301,w90,w211,w459]),(1,[w301,w90,w211,w467]),(1,[w301,w339,w483,w462]),(1,[w309,w448,w519,w153]),(1,[w309,w484,w517,w153]),(1,[w309,w517,w452,w153]),(1,[w320,w10,w122,w153]),(1,[w329,w90,w211,w462]),(1,[w339,w203,w502,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_15_1 : b4_15_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_15_2 : List State := [(1,[w339,w422,w362,w279]),(1,[w394,w10,w367,w19]),(1,[w482,w526,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_15_2 : b4_15_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_16_0 : List State := [(1,[w58,w90,w309,w179]),(1,[w90,w211,w502,w296]),(1,[w90,w309,w153,w504]),(1,[w90,w309,w278,w477]),(1,[w90,w309,w457,w153]),(1,[w203,w492,w153,w328]),(1,[w301,w90,w30,w402]),(1,[w301,w90,w241,w271]),(1,[w301,w90,w462,w74]),(1,[w301,w90,w502,w373])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_16_0 : b4_16_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_16_1 : List State := [(1,[w301,w240,w10,w368]),(1,[w301,w240,w40,w176]),(1,[w326,w395,w153,w19]),(1,[w339,w10,w278,w502]),(1,[w339,w203,w10,w502]),(1,[w491,w211,w153,w289])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_16_1 : b4_16_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_17_0 : List State := [(0,[w422,w211,w138,w183,w42]),(1,[w28,w309,w122,w153]),(1,[w90,w30,w322,w153]),(1,[w90,w61,w153,w362]),(1,[w203,w50,w309,w515]),(1,[w203,w235,w153,w363]),(1,[w203,w526,w340,w138]),(1,[w301,w10,w176,w370]),(1,[w301,w60,w90,w462]),(1,[w301,w90,w30,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_17_0 : b4_17_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_17_1 : List State := [(1,[w301,w90,w211,w62]),(1,[w301,w90,w502,w513]),(1,[w301,w107,w211,w462]),(1,[w301,w240,w10,w170]),(1,[w309,w153,w42,w370]),(1,[w340,w211,w492,w153]),(1,[w422,w309,w153,w406]),(1,[w482,w514,w153,w293])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_17_1 : b4_17_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_18_0 : List State := [(1,[w28,w301,w10,w50]),(1,[w39,w395,w153,w315]),(1,[w49,w301,w30,w153]),(1,[w90,w203,w309,w271]),(1,[w90,w309,w77,w153]),(1,[w90,w309,w456,w480]),(1,[w90,w389,w462,w327]),(1,[w203,w235,w309,w402]),(1,[w203,w309,w239,w153]),(1,[w203,w309,w511,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_18_0 : b4_18_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_18_1 : List State := [(1,[w235,w309,w390,w153]),(1,[w301,w90,w231,w462]),(1,[w301,w104,w422,w176]),(1,[w304,w90,w456,w153]),(1,[w339,w10,w362,w507]),(1,[w339,w206,w422,w138]),(1,[w339,w384,w211,w153]),(1,[w448,w134,w153,w363]),(1,[w482,w309,w122,w462]),(1,[w514,w309,w153,w370])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_18_1 : b4_18_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_19_0 : List State := [(1,[w10,w346,w452,w362]),(1,[w90,w382,w309,w462]),(1,[w203,w340,w153,w68]),(1,[w203,w340,w492,w153]),(1,[w240,w309,w153,w176]),(1,[w301,w30,w106,w153]),(1,[w301,w90,w211,w410]),(1,[w301,w90,w211,w468]),(1,[w301,w90,w234,w422]),(1,[w301,w90,w422,w172])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_19_0 : b4_19_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_19_1 : List State := [(1,[w301,w339,w30,w153]),(1,[w301,w339,w462,w373]),(1,[w301,w483,w462,w446]),(1,[w303,w90,w211,w462]),(1,[w309,w122,w452,w478]),(1,[w309,w211,w462,w446]),(1,[w309,w448,w134,w402]),(1,[w309,w518,w144,w153]),(1,[w334,w90,w10,w179]),(1,[w339,w10,w138,w507])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_19_1 : b4_19_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_19_2 : List State := [(1,[w339,w203,w340,w502]),(1,[w339,w203,w502,w503]),(1,[w514,w483,w153,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_19_2 : b4_19_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_20_0 : List State := [(1,[w58,w309,w153,w446]),(1,[w90,w211,w462,w190]),(1,[w90,w309,w211,w271]),(1,[w90,w309,w278,w478]),(1,[w301,w10,w439,w462]),(1,[w301,w90,w61,w402]),(1,[w301,w211,w98,w462]),(1,[w301,w240,w174,w176]),(1,[w309,w122,w153,w87]),(1,[w309,w448,w134,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_20_0 : b4_20_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_20_1 : List State := [(1,[w320,w10,w96,w153]),(1,[w339,w203,w309,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_20_1 : b4_20_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_21_0 : List State := [(1,[w48,w339,w203,w422]),(1,[w58,w90,w153,w363]),(1,[w90,w309,w519,w153]),(1,[w90,w390,w462,w217]),(1,[w203,w361,w153,w42]),(1,[w203,w392,w309,w153]),(1,[w235,w211,w138,w153]),(1,[w300,w90,w462,w373]),(1,[w301,w90,w61,w462]),(1,[w301,w90,w462,w378])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_21_0 : b4_21_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_21_1 : List State := [(1,[w301,w514,w276,w153]),(1,[w422,w10,w362,w269]),(1,[w482,w309,w518,w153]),(1,[w482,w309,w527,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_21_1 : b4_21_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_22_0 : List State := [(1,[w28,w309,w96,w153]),(1,[w58,w90,w309,w402]),(1,[w90,w30,w153,w296]),(1,[w90,w462,w373,w296]),(1,[w203,w340,w387,w153]),(1,[w301,w90,w81,w279]),(1,[w301,w90,w199,w462]),(1,[w301,w90,w221,w462]),(1,[w301,w90,w362,w504]),(1,[w301,w90,w462,w369])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_22_0 : b4_22_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_22_1 : List State := [(1,[w301,w211,w502,w446]),(1,[w309,w96,w456,w153]),(1,[w320,w90,w10,w362]),(1,[w325,w90,w390,w462]),(1,[w339,w203,w309,w456]),(1,[w339,w203,w492,w502]),(1,[w339,w211,w462,w296]),(1,[w339,w491,w153,w373]),(1,[w514,w309,w483,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_22_1 : b4_22_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_23_0 : List State := [(1,[w15,w90,w319,w153]),(1,[w29,w90,w309,w153]),(1,[w90,w10,w153,w292]),(1,[w90,w203,w387,w271]),(1,[w203,w10,w502,w289]),(1,[w240,w326,w153,w315]),(1,[w301,w90,w462,w489]),(1,[w301,w90,w483,w81]),(1,[w301,w211,w462,w289]),(1,[w301,w339,w61,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_23_0 : b4_23_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_23_1 : List State := [(1,[w309,w122,w153,w507]),(1,[w320,w90,w96,w153]),(1,[w339,w203,w10,w62]),(1,[w339,w203,w462,w293]),(1,[w482,w309,w96,w462]),(1,[w482,w309,w153,w43]),(1,[w482,w514,w153,w363]),(1,[w514,w428,w362,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_23_1 : b4_23_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_24_0 : List State := [(1,[w28,w104,w309,w153]),(1,[w90,w211,w271,w410]),(1,[w90,w309,w32,w153]),(1,[w90,w309,w81,w278]),(1,[w90,w309,w390,w271]),(1,[w90,w384,w211,w271]),(1,[w90,w522,w309,w462]),(1,[w203,w340,w153,w328]),(1,[w301,w90,w462,w190]),(1,[w301,w104,w10,w168])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_24_0 : b4_24_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_24_1 : List State := [(1,[w301,w235,w153,w373]),(1,[w309,w448,w134,w477]),(1,[w309,w517,w456,w153]),(1,[w422,w309,w145,w153]),(1,[w482,w514,w309,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_24_1 : b4_24_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_25_0 : List State := [(1,[w58,w339,w309,w153]),(1,[w90,w309,w153,w480]),(1,[w203,w405,w309,w402]),(1,[w301,w90,w215,w462]),(1,[w301,w90,w395,w462]),(1,[w301,w211,w97,w462]),(1,[w301,w394,w10,w176]),(1,[w301,w526,w483,w153]),(1,[w309,w241,w173,w19]),(1,[w309,w395,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_25_0 : b4_25_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_25_1 : List State := [(1,[w339,w203,w10,w368]),(1,[w339,w203,w10,w410]),(1,[w339,w491,w395,w153]),(1,[w394,w10,w362,w42]),(1,[w422,w211,w362,w289]),(1,[w482,w514,w309,w462]),(2,[w339,w211,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_25_1 : b4_25_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_26_0 : List State := [(1,[w90,w10,w410,w278]),(1,[w90,w211,w362,w271]),(1,[w90,w211,w390,w462]),(1,[w203,w309,w96,w459]),(1,[w203,w392,w387,w153]),(1,[w203,w514,w309,w511]),(1,[w301,w90,w211,w462]),(1,[w301,w240,w30,w153]),(1,[w309,w122,w278,w462]),(1,[w309,w448,w351,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_26_0 : b4_26_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_26_1 : List State := [(1,[w309,w456,w519,w153]),(1,[w312,w90,w27,w153]),(1,[w321,w90,w10,w153]),(1,[w339,w389,w309,w462]),(1,[w340,w390,w492,w153]),(1,[w389,w340,w492,w153]),(1,[w482,w309,w515,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_26_1 : b4_26_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_27_0 : List State := [(1,[w90,w153,w362,w504]),(1,[w90,w211,w138,w271]),(1,[w90,w211,w290,w296]),(1,[w203,w514,w309,w52]),(1,[w235,w211,w153,w296]),(1,[w240,w309,w42,w176]),(1,[w240,w340,w492,w153]),(1,[w301,w90,w226,w462]),(1,[w301,w90,w510,w462]),(1,[w301,w90,w523,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_27_0 : b4_27_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_27_1 : List State := [(1,[w301,w339,w211,w81]),(1,[w301,w339,w279,w462]),(1,[w301,w514,w241,w153]),(1,[w309,w122,w518,w153]),(1,[w309,w510,w527,w153]),(1,[w320,w10,w153,w445]),(1,[w320,w104,w10,w153]),(1,[w325,w240,w309,w162]),(1,[w329,w422,w211,w183]),(1,[w339,w491,w510,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_27_1 : b4_27_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_27_2 : List State := [(1,[w389,w514,w428,w362]),(1,[w422,w10,w357,w265]),(1,[w422,w10,w357,w362]),(1,[w482,w309,w153,w328])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_27_2 : b4_27_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_28_0 : List State := [(1,[w39,w309,w241,w162]),(1,[w90,w203,w290,w293]),(1,[w90,w278,w462,w293]),(1,[w240,w309,w40,w162]),(1,[w301,w30,w153,w446]),(1,[w301,w90,w211,w290]),(1,[w301,w90,w228,w462]),(1,[w301,w90,w462,w504]),(1,[w301,w211,w153,w371]),(1,[w301,w235,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_28_0 : b4_28_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_28_1 : List State := [(1,[w301,w462,w373,w446]),(1,[w309,w96,w241,w462]),(1,[w339,w211,w362,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_28_1 : b4_28_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_29_0 : List State := [(1,[w28,w309,w153,w445]),(1,[w90,w153,w363,w507]),(1,[w90,w322,w153]),(1,[w203,w309,w260,w153]),(1,[w240,w153,w42,w293]),(1,[w301,w90,w211,w420]),(1,[w301,w240,w27,w162]),(1,[w301,w422,w143,w153]),(1,[w312,w90,w211,w462]),(1,[w312,w240,w10,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_29_0 : b4_29_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_29_1 : List State := [(1,[w320,w90,w153,w532]),(1,[w339,w422,w395,w362]),(1,[w491,w309,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_29_1 : b4_29_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_30_0 : List State := [(1,[w58,w90,w335,w153]),(1,[w90,w10,w322,w153]),(1,[w90,w61,w335,w153]),(1,[w90,w203,w309,w355]),(1,[w90,w384,w211,w362]),(1,[w90,w394,w309,w462]),(1,[w203,w235,w309,w271]),(1,[w301,w90,w200,w241]),(1,[w301,w90,w390,w462]),(1,[w309,w347,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_30_0 : b4_30_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_30_1 : List State := [(1,[w320,w90,w153,w445]),(1,[w339,w422,w211,w265]),(1,[w339,w491,w390,w153]),(1,[w394,w514,w10,w362]),(1,[w482,w309,w462,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_30_1 : b4_30_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_31_0 : List State := [(1,[w90,w61,w153,w296]),(1,[w90,w322,w153,w19]),(1,[w90,w363,w279,w462]),(1,[w90,w389,w309,w81]),(1,[w90,w389,w363,w462]),(1,[w203,w235,w390,w153]),(1,[w203,w259,w309,w153]),(1,[w235,w211,w390,w153]),(1,[w240,w309,w173,w20]),(1,[w301,w90,w211,w286])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_31_0 : b4_31_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_31_1 : List State := [(1,[w301,w339,w241,w462]),(1,[w320,w10,w134,w153]),(1,[w339,w203,w422,w368]),(1,[w394,w309,w173,w19]),(1,[w482,w309,w402,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_31_1 : b4_31_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_32_0 : List State := [(0,[w203,w422,w139,w183,w42]),(1,[w90,w322,w153,w42]),(1,[w90,w389,w10,w277]),(1,[w90,w389,w309,w176]),(1,[w203,w492,w153,w288]),(1,[w301,w90,w211,w416]),(1,[w301,w90,w211,w501]),(1,[w301,w90,w483,w502]),(1,[w301,w235,w390,w153]),(1,[w301,w240,w397,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_32_0 : b4_32_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_32_1 : List State := [(1,[w301,w482,w43,w176]),(1,[w304,w90,w203,w456]),(1,[w308,w90,w203,w462]),(1,[w309,w115,w260,w153]),(1,[w309,w134,w456,w153]),(1,[w309,w456,w153,w446]),(1,[w339,w203,w10,w262]),(1,[w339,w309,w138,w462]),(1,[w438,w309,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_32_1 : b4_32_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_33_0 : List State := [(1,[w28,w309,w134,w153]),(1,[w53,w301,w10,w173]),(1,[w90,w10,w153,w365]),(1,[w90,w305,w211,w462]),(1,[w90,w309,w84,w153]),(1,[w240,w10,w309,w176]),(1,[w240,w309,w153,w327]),(1,[w301,w90,w137,w462]),(1,[w301,w90,w153,w504]),(1,[w301,w90,w210,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_33_0 : b4_33_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_33_1 : List State := [(1,[w301,w240,w157,w176]),(1,[w309,w448,w153,w415]),(1,[w309,w494,w134,w153]),(1,[w334,w90,w61,w153]),(1,[w339,w240,w309,w462]),(1,[w339,w422,w362,w373]),(1,[w360,w514,w211,w153]),(1,[w509,w309,w153,w42]),(1,[w514,w309,w144,w153]),(1,[w514,w483,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_33_1 : b4_33_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_34_0 : List State := [(1,[w90,w390,w278,w462]),(1,[w203,w392,w10,w410]),(1,[w240,w309,w183,w462]),(1,[w301,w90,w30,w362]),(1,[w301,w90,w211,w83]),(1,[w301,w90,w211,w285]),(1,[w301,w90,w245,w462]),(1,[w301,w241,w173,w20]),(1,[w301,w514,w483,w402]),(1,[w320,w90,w10,w365])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_34_0 : b4_34_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_34_1 : List State := [(1,[w338,w203,w309,w462]),(1,[w339,w211,w462,w502]),(1,[w339,w422,w390,w362]),(1,[w339,w491,w211,w502]),(1,[w389,w235,w211,w153]),(1,[w482,w309,w134,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_34_1 : b4_34_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_35_0 : List State := [(1,[w90,w211,w390,w408]),(1,[w90,w309,w462,w373]),(1,[w203,w309,w52,w42]),(1,[w240,w309,w517,w153]),(1,[w301,w90,w77,w153]),(1,[w301,w90,w106,w153]),(1,[w301,w90,w153,w169]),(1,[w301,w90,w211,w408]),(1,[w301,w405,w211,w153]),(1,[w301,w514,w483,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_35_0 : b4_35_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_35_1 : List State := [(1,[w304,w422,w144,w153]),(1,[w309,w122,w153,w478]),(1,[w309,w122,w497,w153]),(1,[w309,w122,w519,w153]),(1,[w309,w134,w462,w187]),(1,[w309,w340,w153,w507]),(1,[w309,w340,w211,w462]),(1,[w309,w483,w515,w153]),(1,[w422,w10,w323,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_35_1 : b4_35_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_36_0 : List State := [(1,[w90,w203,w309,w499]),(1,[w90,w211,w462,w293]),(1,[w90,w309,w402,w456]),(1,[w122,w452,w153,w293]),(1,[w203,w96,w387,w153]),(1,[w240,w153,w363,w42]),(1,[w301,w339,w211,w502]),(1,[w309,w492,w144,w153]),(1,[w339,w482,w10,w502]),(1,[w339,w514,w211,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_36_0 : b4_36_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_37_0 : List State := [(0,[w422,w10,w138,w183,w224]),(1,[w28,w90,w309,w153]),(1,[w49,w320,w10,w153]),(1,[w90,w211,w390,w271]),(1,[w90,w309,w139,w462]),(1,[w90,w309,w153,w529]),(1,[w90,w309,w207,w462]),(1,[w240,w526,w309,w153]),(1,[w301,w10,w241,w176]),(1,[w301,w10,w267,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_37_0 : b4_37_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_37_1 : List State := [(1,[w301,w10,w486,w519]),(1,[w301,w61,w153,w446]),(1,[w301,w90,w85,w153]),(1,[w301,w90,w211,w271]),(1,[w301,w90,w352,w462]),(1,[w309,w261,w518,w153]),(1,[w329,w514,w211,w153]),(1,[w339,w203,w491,w176]),(1,[w482,w309,w42,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_37_1 : b4_37_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_38_0 : List State := [(1,[w39,w240,w309,w160]),(1,[w53,w301,w10,w162]),(1,[w58,w309,w122,w153]),(1,[w76,w90,w309,w153]),(1,[w90,w10,w263,w153]),(1,[w90,w309,w153,w443]),(1,[w90,w309,w187,w478]),(1,[w90,w309,w271,w376]),(1,[w90,w389,w211,w408]),(1,[w203,w309,w393,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_38_0 : b4_38_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_38_1 : List State := [(1,[w240,w309,w173,w162]),(1,[w301,w90,w61,w362]),(1,[w301,w90,w211,w82]),(1,[w301,w211,w236,w153]),(1,[w301,w338,w211,w462]),(1,[w309,w340,w278,w462]),(1,[w318,w90,w211,w462]),(1,[w320,w90,w153,w157]),(1,[w339,w203,w492,w462]),(1,[w339,w309,w153,w507])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_38_1 : b4_38_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_38_2 : List State := [(1,[w339,w309,w211,w462]),(1,[w339,w482,w10,w456]),(1,[w389,w514,w428,w278]),(1,[w514,w309,w241,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_38_2 : b4_38_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_39_0 : List State := [(1,[w90,w203,w309,w336]),(1,[w90,w309,w61,w153]),(1,[w90,w309,w322,w153]),(1,[w90,w390,w344,w462]),(1,[w240,w309,w153,w520]),(1,[w240,w514,w153,w293]),(1,[w301,w90,w211,w464]),(1,[w301,w90,w241,w81]),(1,[w301,w90,w390,w408]),(1,[w301,w104,w30,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_39_0 : b4_39_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_39_1 : List State := [(1,[w304,w90,w138,w462]),(1,[w309,w241,w153,w42]),(1,[w309,w428,w144,w153]),(1,[w339,w211,w153,w502]),(1,[w339,w394,w10,w502]),(1,[w389,w235,w10,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_39_1 : b4_39_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_40_0 : List State := [(1,[w90,w211,w81,w296]),(1,[w90,w279,w462,w296]),(1,[w90,w335,w211,w153]),(1,[w90,w389,w211,w271]),(1,[w90,w389,w309,w502]),(1,[w240,w319,w153,w19]),(1,[w301,w90,w81,w373]),(1,[w301,w90,w462,w505]),(1,[w301,w391,w211,w153]),(1,[w301,w514,w231,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_40_0 : b4_40_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_40_1 : List State := [(1,[w309,w122,w253,w153]),(1,[w309,w144,w153,w462]),(1,[w320,w90,w10,w153]),(1,[w320,w90,w10,w176]),(1,[w482,w309,w173,w42]),(1,[w509,w514,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_40_1 : b4_40_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_41_0 : List State := [(1,[w28,w339,w10,w362]),(1,[w39,w240,w313,w153]),(1,[w90,w309,w456,w153]),(1,[w90,w389,w462,w224]),(1,[w90,w390,w153,w328]),(1,[w203,w50,w309,w527]),(1,[w301,w90,w208,w462]),(1,[w301,w90,w390,w271]),(1,[w301,w514,w50,w211]),(1,[w301,w526,w241,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_41_0 : b4_41_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_41_1 : List State := [(1,[w309,w144,w153,w112]),(1,[w339,w309,w278,w462]),(1,[w422,w309,w153,w269]),(1,[w509,w10,w153,w327])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_41_1 : b4_41_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_42_0 : List State := [(1,[w28,w309,w340,w153]),(1,[w90,w309,w456,w187]),(1,[w90,w389,w309,w456]),(1,[w90,w491,w390,w362]),(1,[w122,w452,w153,w363]),(1,[w203,w96,w462,w293]),(1,[w203,w340,w492,w402]),(1,[w301,w90,w255,w462]),(1,[w309,w518,w456,w153]),(1,[w339,w309,w390,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_42_0 : b4_42_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_42_1 : List State := [(1,[w389,w514,w96,w362]),(1,[w482,w309,w488,w42]),(1,[w482,w514,w309,w488]),(1,[w514,w96,w362,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_42_1 : b4_42_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_43_0 : List State := [(1,[w58,w309,w96,w153]),(1,[w90,w309,w211,w81]),(1,[w90,w309,w262,w153]),(1,[w90,w309,w279,w462]),(1,[w90,w309,w335,w153]),(1,[w90,w309,w456,w189]),(1,[w90,w363,w278,w502]),(1,[w90,w389,w462,w293]),(1,[w203,w309,w93,w462]),(1,[w203,w309,w122,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_43_0 : b4_43_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_43_1 : List State := [(1,[w203,w391,w390,w153]),(1,[w240,w309,w518,w153]),(1,[w240,w309,w527,w153]),(1,[w301,w230,w10,w176]),(1,[w301,w422,w33,w153]),(1,[w301,w422,w144,w154]),(1,[w301,w428,w144,w462]),(1,[w309,w96,w138,w462]),(1,[w318,w240,w10,w162]),(1,[w334,w90,w10,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_43_1 : b4_43_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_43_2 : List State := [(1,[w339,w10,w456,w362]),(1,[w339,w203,w428,w502]),(1,[w339,w422,w362,w413]),(1,[w389,w96,w428,w362]),(1,[w422,w144,w153,w293]),(1,[w482,w309,w340,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_43_2 : b4_43_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_44_0 : List State := [(1,[w90,w309,w211,w176]),(1,[w90,w309,w456,w191]),(1,[w301,w90,w271,w279]),(1,[w301,w90,w279,w502]),(1,[w301,w104,w462,w42]),(1,[w301,w391,w390,w153]),(1,[w309,w123,w452,w153]),(1,[w309,w517,w134,w153]),(1,[w320,w90,w309,w153]),(1,[w325,w339,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_44_0 : b4_44_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_44_1 : List State := [(1,[w339,w211,w362,w462]),(1,[w389,w309,w96,w462]),(1,[w394,w526,w10,w362]),(1,[w422,w309,w358,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_44_1 : b4_44_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_45_0 : List State := [(1,[w39,w339,w211,w502]),(1,[w90,w10,w362,w179]),(1,[w90,w153,w293,w507]),(1,[w90,w203,w271,w411]),(1,[w90,w309,w153,w479]),(1,[w90,w309,w153,w508]),(1,[w90,w309,w484,w477]),(1,[w90,w389,w10,w368]),(1,[w240,w309,w96,w462]),(1,[w240,w309,w153,w43])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_45_0 : b4_45_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_45_1 : List State := [(1,[w240,w514,w153,w363]),(1,[w301,w63,w279,w462]),(1,[w301,w90,w153,w505]),(1,[w301,w90,w462,w36]),(1,[w301,w102,w211,w462]),(1,[w339,w203,w465,w502]),(1,[w339,w211,w362,w112]),(1,[w339,w211,w502,w19]),(1,[w391,w309,w390,w153]),(1,[w394,w309,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_45_1 : b4_45_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_45_2 : List State := [(2,[w90,w322,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_45_2 : b4_45_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_46_0 : List State := [(1,[w90,w203,w309,w277]),(1,[w90,w309,w271,w278]),(1,[w90,w309,w402,w507]),(1,[w90,w309,w462,w191]),(1,[w203,w309,w445,w176]),(1,[w240,w514,w309,w402]),(1,[w301,w30,w122,w153]),(1,[w301,w90,w153,w506]),(1,[w301,w90,w502,w489]),(1,[w301,w211,w81,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_46_0 : b4_46_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_46_1 : List State := [(1,[w301,w240,w163,w176]),(1,[w301,w249,w211,w153]),(1,[w301,w279,w462,w446]),(1,[w304,w90,w203,w462]),(1,[w320,w90,w422,w176]),(1,[w389,w391,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_46_1 : b4_46_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_47_0 : List State := [(1,[w49,w301,w211,w520]),(1,[w90,w309,w241,w462]),(1,[w203,w50,w309,w42]),(1,[w203,w50,w340,w492]),(1,[w203,w235,w309,w278]),(1,[w203,w514,w361,w153]),(1,[w240,w422,w363,w183]),(1,[w301,w90,w38,w153]),(1,[w301,w90,w72,w462]),(1,[w301,w90,w284,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_47_0 : b4_47_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_47_1 : List State := [(1,[w301,w240,w514,w176]),(1,[w301,w514,w395,w153]),(1,[w309,w452,w144,w153]),(1,[w339,w203,w309,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_47_1 : b4_47_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_48_0 : List State := [(1,[w90,w10,w168,w362]),(1,[w90,w279,w413,w462]),(1,[w90,w306,w153,w507]),(1,[w90,w509,w309,w502]),(1,[w203,w309,w96,w271]),(1,[w240,w309,w515,w153]),(1,[w301,w90,w211,w461]),(1,[w301,w90,w241,w502]),(1,[w301,w90,w413,w502]),(1,[w301,w90,w483,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_48_0 : b4_48_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_48_1 : List State := [(1,[w301,w241,w153,w43]),(1,[w301,w422,w153,w270]),(1,[w309,w122,w452,w189]),(1,[w309,w144,w519,w153]),(1,[w339,w491,w483,w153]),(1,[w482,w309,w462,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_48_1 : b4_48_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_49_0 : List State := [(1,[w28,w90,w309,w168]),(1,[w90,w30,w309,w153]),(1,[w90,w241,w462,w296]),(1,[w90,w456,w153,w293]),(1,[w240,w309,w153,w328]),(1,[w301,w90,w211,w355]),(1,[w301,w90,w211,w470]),(1,[w301,w199,w462,w446]),(1,[w301,w339,w462,w489]),(1,[w301,w422,w356,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_49_0 : b4_49_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_49_1 : List State := [(1,[w301,w514,w510,w153]),(1,[w309,w96,w153,w507]),(1,[w309,w96,w211,w462]),(1,[w325,w394,w10,w162]),(1,[w339,w491,w211,w402]),(1,[w422,w144,w153,w363]),(1,[w422,w309,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_49_1 : b4_49_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_50_0 : List State := [(1,[w90,w322,w115,w153]),(1,[w90,w390,w223,w462]),(1,[w90,w390,w462,w314]),(1,[w235,w10,w362,w278]),(1,[w240,w309,w173,w314]),(1,[w301,w90,w211,w273]),(1,[w301,w90,w211,w466]),(1,[w301,w90,w229,w422]),(1,[w301,w90,w462,w525]),(1,[w301,w90,w498,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_50_0 : b4_50_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_50_1 : List State := [(1,[w301,w514,w241,w402]),(1,[w309,w452,w519,w153]),(1,[w309,w456,w153,w42]),(1,[w309,w495,w134,w153]),(1,[w326,w510,w153,w19]),(1,[w329,w203,w10,w176]),(1,[w337,w10,w278,w462]),(1,[w337,w203,w10,w462]),(1,[w339,w203,w157,w502]),(1,[w339,w491,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_50_1 : b4_50_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_50_2 : List State := [(1,[w339,w526,w211,w362]),(1,[w389,w235,w10,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_50_2 : b4_50_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_51_0 : List State := [(1,[w58,w90,w309,w278]),(1,[w90,w309,w353,w462]),(1,[w90,w309,w462,w75]),(1,[w90,w389,w422,w368]),(1,[w301,w30,w96,w153]),(1,[w301,w60,w90,w81]),(1,[w301,w86,w211,w462]),(1,[w301,w90,w383,w462]),(1,[w301,w235,w211,w402]),(1,[w301,w240,w20,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_51_0 : b4_51_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_51_1 : List State := [(1,[w301,w339,w395,w462]),(1,[w389,w309,w462,w446]),(1,[w389,w391,w10,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_51_1 : b4_51_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_52_0 : List State := [(1,[w39,w510,w153,w315]),(1,[w63,w309,w278,w462]),(1,[w90,w104,w309,w153]),(1,[w90,w203,w363,w271]),(1,[w90,w278,w413,w462]),(1,[w203,w514,w50,w309]),(1,[w275,w309,w153,w42]),(1,[w301,w60,w90,w153]),(1,[w301,w90,w30,w153]),(1,[w301,w90,w211,w460])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_52_0 : b4_52_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_52_1 : List State := [(1,[w301,w90,w462,w373]),(1,[w301,w235,w211,w462]),(1,[w301,w240,w10,w175]),(1,[w301,w514,w483,w362]),(1,[w302,w90,w211,w462]),(1,[w309,w96,w278,w462]),(1,[w309,w251,w517,w153]),(1,[w309,w395,w527,w153]),(1,[w320,w90,w10,w168]),(1,[w339,w10,w502,w512])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_52_1 : b4_52_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_52_2 : List State := [(1,[w339,w203,w211,w502]),(1,[w339,w422,w483,w362]),(1,[w394,w514,w309,w153]),(1,[w422,w309,w519,w153]),(1,[w482,w309,w278,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_52_2 : b4_52_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_53_0 : List State := [(1,[w28,w90,w153,w293]),(1,[w90,w153,w504,w296]),(1,[w211,w144,w456,w153]),(1,[w240,w309,w402,w42]),(1,[w301,w90,w241,w459]),(1,[w301,w90,w462,w513]),(1,[w301,w240,w157,w520]),(1,[w309,w96,w390,w462]),(1,[w309,w243,w134,w153]),(1,[w309,w449,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_53_0 : b4_53_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_53_1 : List State := [(1,[w320,w341,w10,w153]),(1,[w389,w514,w96,w278]),(1,[w394,w10,w153,w327]),(1,[w482,w514,w309,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_53_1 : b4_53_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_54_0 : List State := [(1,[w58,w309,w134,w153]),(1,[w90,w203,w309,w168]),(1,[w90,w203,w309,w272]),(1,[w90,w203,w390,w271]),(1,[w90,w309,w477,w189]),(1,[w90,w309,w500,w153]),(1,[w90,w390,w258,w462]),(1,[w203,w235,w309,w153]),(1,[w203,w309,w271,w446]),(1,[w300,w90,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_54_0 : b4_54_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_54_1 : List State := [(1,[w301,w90,w211,w132]),(1,[w301,w90,w211,w487]),(1,[w301,w90,w422,w166]),(1,[w301,w104,w96,w153]),(1,[w301,w392,w211,w153]),(1,[w334,w90,w10,w278]),(1,[w339,w203,w363,w502]),(1,[w339,w211,w115,w502]),(1,[w339,w309,w462,w488]),(1,[w389,w96,w428,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_54_1 : b4_54_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_54_2 : List State := [(1,[w422,w309,w357,w153]),(1,[w509,w526,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_54_2 : b4_54_2.all (holds 14 3 prev3) = true := by decide +kernel
def b4_55_0 : List State := [(1,[w39,w394,w10,w364]),(1,[w90,w309,w278,w502]),(1,[w90,w362,w279,w462]),(1,[w90,w389,w462,w373]),(1,[w90,w456,w153,w363]),(1,[w203,w309,w153,w150]),(1,[w301,w90,w61,w81]),(1,[w301,w240,w16,w173]),(1,[w301,w241,w462,w446]),(1,[w309,w122,w456,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_55_0 : b4_55_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_55_1 : List State := [(1,[w339,w203,w462,w503]),(1,[w422,w309,w32,w153]),(1,[w514,w241,w153,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_55_1 : b4_55_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_56_0 : List State := [(1,[w90,w390,w348,w462]),(1,[w230,w309,w153,w42]),(1,[w301,w90,w61,w153]),(1,[w301,w90,w219,w462]),(1,[w301,w90,w322,w153]),(1,[w301,w240,w176,w177]),(1,[w301,w339,w390,w462]),(1,[w309,w122,w453,w153]),(1,[w309,w448,w134,w187]),(1,[w320,w10,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_56_0 : b4_56_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_56_1 : List State := [(1,[w339,w422,w211,w502]),(1,[w339,w482,w309,w462]),(1,[w514,w309,w456,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_56_1 : b4_56_1.all (holds 14 3 prev3) = true := by decide +kernel
def b4_57_0 : List State := [(1,[w90,w211,w456,w191]),(1,[w90,w390,w462,w373]),(1,[w301,w90,w211,w120]),(1,[w301,w90,w211,w473]),(1,[w301,w240,w532,w176]),(1,[w339,w203,w462,w327]),(1,[w339,w309,w462,w376]),(1,[w340,w492,w153,w376]),(1,[w384,w235,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_57_0 : b4_57_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_58_0 : List State := [(1,[w28,w309,w153,w446]),(1,[w28,w329,w10,w153]),(1,[w58,w90,w309,w153]),(1,[w90,w309,w283,w462]),(1,[w90,w309,w485,w478]),(1,[w203,w392,w10,w362]),(1,[w301,w30,w153,w445]),(1,[w301,w90,w66,w153]),(1,[w301,w90,w210,w462]),(1,[w301,w90,w211,w336])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_58_0 : b4_58_0.all (holds 14 3 prev3) = true := by decide +kernel
def b4_58_1 : List State := [(1,[w301,w90,w276,w462]),(1,[w301,w240,w10,w176]),(1,[w301,w405,w211,w402]),(1,[w309,w485,w518,w153]),(1,[w339,w203,w96,w502]),(1,[w391,w211,w390,w153]),(1,[w514,w309,w395,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb4_58_1 : b4_58_1.all (holds 14 3 prev3) = true := by decide +kernel
def table4 : List (List State) := [(b4_0_0 ++ b4_0_1),(b4_1_0 ++ b4_1_1),(b4_2_0 ++ b4_2_1),(b4_3_0 ++ b4_3_1),(b4_4_0 ++ b4_4_1),(b4_5_0 ++ b4_5_1),(b4_6_0 ++ b4_6_1 ++ b4_6_2),(b4_7_0 ++ b4_7_1),(b4_8_0 ++ b4_8_1),(b4_9_0 ++ b4_9_1),(b4_10_0 ++ b4_10_1),(b4_11_0 ++ b4_11_1 ++ b4_11_2),(b4_12_0 ++ b4_12_1 ++ b4_12_2),(b4_13_0 ++ b4_13_1 ++ b4_13_2),(b4_14_0 ++ b4_14_1),(b4_15_0 ++ b4_15_1 ++ b4_15_2),(b4_16_0 ++ b4_16_1),(b4_17_0 ++ b4_17_1),(b4_18_0 ++ b4_18_1),(b4_19_0 ++ b4_19_1 ++ b4_19_2),(b4_20_0 ++ b4_20_1),(b4_21_0 ++ b4_21_1),(b4_22_0 ++ b4_22_1),(b4_23_0 ++ b4_23_1),(b4_24_0 ++ b4_24_1),(b4_25_0 ++ b4_25_1),(b4_26_0 ++ b4_26_1),(b4_27_0 ++ b4_27_1 ++ b4_27_2),(b4_28_0 ++ b4_28_1),(b4_29_0 ++ b4_29_1),(b4_30_0 ++ b4_30_1),(b4_31_0 ++ b4_31_1),(b4_32_0 ++ b4_32_1),(b4_33_0 ++ b4_33_1),(b4_34_0 ++ b4_34_1),(b4_35_0 ++ b4_35_1),(b4_36_0),(b4_37_0 ++ b4_37_1),(b4_38_0 ++ b4_38_1 ++ b4_38_2),(b4_39_0 ++ b4_39_1),(b4_40_0 ++ b4_40_1),(b4_41_0 ++ b4_41_1),(b4_42_0 ++ b4_42_1),(b4_43_0 ++ b4_43_1 ++ b4_43_2),(b4_44_0 ++ b4_44_1),(b4_45_0 ++ b4_45_1 ++ b4_45_2),(b4_46_0 ++ b4_46_1),(b4_47_0 ++ b4_47_1),(b4_48_0 ++ b4_48_1),(b4_49_0 ++ b4_49_1),(b4_50_0 ++ b4_50_1 ++ b4_50_2),(b4_51_0 ++ b4_51_1),(b4_52_0 ++ b4_52_1 ++ b4_52_2),(b4_53_0 ++ b4_53_1),(b4_54_0 ++ b4_54_1 ++ b4_54_2),(b4_55_0 ++ b4_55_1),(b4_56_0 ++ b4_56_1),(b4_57_0),(b4_58_0 ++ b4_58_1)]
def prev4 := atBucket table4
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid4 : table4.all (fun b => b.all (holds 14 3 prev3)) = true := by
  simp only [table4,List.all_cons,List.all_nil,List.all_append,cb4_0_0,cb4_0_1,cb4_1_0,cb4_1_1,cb4_2_0,cb4_2_1,cb4_3_0,cb4_3_1,cb4_4_0,cb4_4_1,cb4_5_0,cb4_5_1,cb4_6_0,cb4_6_1,cb4_6_2,cb4_7_0,cb4_7_1,cb4_8_0,cb4_8_1,cb4_9_0,cb4_9_1,cb4_10_0,cb4_10_1,cb4_11_0,cb4_11_1,cb4_11_2,cb4_12_0,cb4_12_1,cb4_12_2,cb4_13_0,cb4_13_1,cb4_13_2,cb4_14_0,cb4_14_1,cb4_15_0,cb4_15_1,cb4_15_2,cb4_16_0,cb4_16_1,cb4_17_0,cb4_17_1,cb4_18_0,cb4_18_1,cb4_19_0,cb4_19_1,cb4_19_2,cb4_20_0,cb4_20_1,cb4_21_0,cb4_21_1,cb4_22_0,cb4_22_1,cb4_23_0,cb4_23_1,cb4_24_0,cb4_24_1,cb4_25_0,cb4_25_1,cb4_26_0,cb4_26_1,cb4_27_0,cb4_27_1,cb4_27_2,cb4_28_0,cb4_28_1,cb4_29_0,cb4_29_1,cb4_30_0,cb4_30_1,cb4_31_0,cb4_31_1,cb4_32_0,cb4_32_1,cb4_33_0,cb4_33_1,cb4_34_0,cb4_34_1,cb4_35_0,cb4_35_1,cb4_36_0,cb4_37_0,cb4_37_1,cb4_38_0,cb4_38_1,cb4_38_2,cb4_39_0,cb4_39_1,cb4_40_0,cb4_40_1,cb4_41_0,cb4_41_1,cb4_42_0,cb4_42_1,cb4_43_0,cb4_43_1,cb4_43_2,cb4_44_0,cb4_44_1,cb4_45_0,cb4_45_1,cb4_45_2,cb4_46_0,cb4_46_1,cb4_47_0,cb4_47_1,cb4_48_0,cb4_48_1,cb4_49_0,cb4_49_1,cb4_50_0,cb4_50_1,cb4_50_2,cb4_51_0,cb4_51_1,cb4_52_0,cb4_52_1,cb4_52_2,cb4_53_0,cb4_53_1,cb4_54_0,cb4_54_1,cb4_54_2,cb4_55_0,cb4_55_1,cb4_56_0,cb4_56_1,cb4_57_0,cb4_58_0,cb4_58_1,Bool.and_self]
theorem done4 : ∀ t w, (t,w) ∈ prev4 (slot t w) → w.Nodup → refused 4 t w :=
  fun t w => certify (by decide) done3 (eachBucket _ _ valid4 (slot t w)) t w
def b5_0_0 : List State := [(1,[w39,w203,w309,w96,w462]),(1,[w90,w193,w203,w153,w363]),(1,[w90,w193,w389,w211,w153]),(1,[w90,w201,w10,w138,w153]),(1,[w90,w203,w10,w456,w296]),(1,[w90,w203,w309,w428,w278]),(1,[w90,w203,w309,w462,w314]),(1,[w90,w203,w389,w10,w176]),(1,[w90,w203,w418,w309,w153]),(1,[w90,w203,w422,w309,w488])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_0 : b5_0_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_0_1 : List State := [(1,[w90,w203,w458,w309,w153]),(1,[w90,w309,w153,w278,w42]),(1,[w90,w389,w422,w309,w412]),(1,[w90,w422,w309,w402,w278]),(1,[w90,w422,w482,w153,w293]),(1,[w203,w10,w309,w462,w446]),(1,[w203,w422,w122,w153,w293]),(1,[w203,w422,w153,w42,w293]),(1,[w203,w422,w309,w153,w119]),(1,[w301,w10,w122,w452,w189])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_1 : b5_0_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_0_2 : List State := [(1,[w301,w10,w144,w519,w153]),(1,[w301,w44,w90,w211,w462]),(1,[w301,w90,w10,w162,w507]),(1,[w301,w90,w203,w157,w176]),(1,[w301,w90,w203,w515,w462]),(1,[w301,w90,w205,w10,w462]),(1,[w301,w90,w211,w173,w462]),(1,[w301,w90,w211,w428,w462]),(1,[w301,w90,w211,w531,w462]),(1,[w301,w90,w309,w390,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_2 : b5_0_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_0_3 : List State := [(1,[w301,w90,w422,w211,w188]),(1,[w301,w90,w483,w462,w19]),(1,[w301,w211,w153,w462,w446]),(1,[w301,w240,w173,w19,w20]),(1,[w301,w240,w422,w10,w176]),(1,[w301,w339,w422,w211,w462]),(1,[w301,w444,w514,w211,w153]),(1,[w301,w514,w10,w483,w153]),(1,[w304,w90,w203,w422,w153]),(1,[w339,w203,w96,w115,w452])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_3 : b5_0_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_0_4 : List State := [(1,[w339,w203,w422,w96,w362]),(1,[w339,w203,w526,w309,w153]),(1,[w339,w422,w211,w115,w257]),(1,[w339,w422,w211,w153,w296]),(1,[w422,w309,w122,w251,w153]),(2,[w240,w514,w309,w153]),(2,[w301,w90,w462,w489])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_0_4 : b5_0_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_1_0 : List State := [(1,[w15,w301,w90,w27,w153]),(1,[w39,w309,w241,w153,w19]),(1,[w90,w115,w127,w279,w462]),(1,[w90,w193,w203,w309,w402]),(1,[w90,w203,w309,w42,w162]),(1,[w90,w203,w389,w211,w462]),(1,[w90,w203,w432,w309,w153]),(1,[w90,w203,w462,w465,w296]),(1,[w90,w203,w514,w390,w153]),(1,[w90,w268,w10,w362,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_0 : b5_1_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_1_1 : List State := [(1,[w90,w309,w115,w253,w153]),(1,[w90,w309,w153,w112,w376]),(1,[w90,w309,w390,w153,w42]),(1,[w90,w309,w492,w153,w376]),(1,[w90,w491,w509,w309,w153]),(1,[w110,w203,w514,w309,w153]),(1,[w203,w309,w492,w527,w153]),(1,[w203,w514,w428,w138,w153]),(1,[w240,w309,w40,w153,w19]),(1,[w301,w10,w96,w153,w507])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_1 : b5_1_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_1_2 : List State := [(1,[w301,w10,w96,w211,w462]),(1,[w301,w39,w90,w241,w462]),(1,[w301,w90,w10,w456,w362]),(1,[w301,w90,w203,w10,w271]),(1,[w301,w90,w203,w211,w81]),(1,[w301,w90,w203,w279,w462]),(1,[w301,w90,w203,w428,w502]),(1,[w301,w90,w203,w462,w176]),(1,[w301,w90,w211,w12,w462]),(1,[w301,w90,w211,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_2 : b5_1_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_1_3 : List State := [(1,[w301,w90,w211,w173,w20]),(1,[w301,w90,w279,w462]),(1,[w301,w90,w422,w61,w153]),(1,[w301,w90,w422,w362,w413]),(1,[w301,w122,w452,w153,w157]),(1,[w301,w203,w10,w96,w456]),(1,[w301,w203,w235,w10,w402]),(1,[w301,w203,w514,w340,w153]),(1,[w301,w339,w203,w422,w176]),(1,[w301,w482,w10,w96,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_3 : b5_1_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_1_4 : List State := [(1,[w301,w482,w10,w153,w43]),(1,[w301,w514,w211,w122,w153]),(1,[w309,w448,w134,w153,w19]),(1,[w320,w90,w10,w115,w153]),(1,[w325,w339,w203,w10,w462]),(1,[w325,w482,w10,w153,w314]),(1,[w339,w203,w10,w428,w362]),(1,[w339,w203,w96,w448,w127]),(1,[w339,w203,w422,w211,w138]),(1,[w339,w422,w211,w115,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_4 : b5_1_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_1_5 : List State := [(1,[w389,w422,w211,w122,w153]),(1,[w422,w10,w346,w247,w127]),(1,[w422,w309,w122,w153,w278]),(1,[w422,w309,w448,w134,w153]),(1,[w482,w514,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_1_5 : b5_1_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_2_0 : List State := [(1,[w39,w482,w309,w173,w19]),(1,[w49,w301,w90,w211,w462]),(1,[w88,w203,w422,w309,w153]),(1,[w90,w10,w278,w462,w296]),(1,[w90,w115,w452,w153,w363]),(1,[w90,w203,w309,w153,w31]),(1,[w90,w203,w309,w153,w69]),(1,[w90,w203,w309,w153,w465]),(1,[w90,w211,w153,w362,w462]),(1,[w90,w211,w452,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_0 : b5_2_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_2_1 : List State := [(1,[w90,w309,w494,w127,w153]),(1,[w90,w389,w211,w115,w452]),(1,[w90,w389,w309,w448,w153]),(1,[w90,w422,w10,w265,w278]),(1,[w90,w422,w10,w353,w191]),(1,[w90,w422,w211,w187,w189]),(1,[w90,w422,w211,w402,w362]),(1,[w90,w491,w309,w153,w278]),(1,[w99,w203,w422,w309,w153]),(1,[w193,w203,w235,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_1 : b5_2_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_2_2 : List State := [(1,[w203,w235,w10,w309,w153]),(1,[w235,w211,w115,w127,w153]),(1,[w301,w10,w452,w519,w153]),(1,[w301,w10,w456,w153,w42]),(1,[w301,w39,w240,w157,w162]),(1,[w301,w86,w203,w10,w462]),(1,[w301,w90,w10,w32,w153]),(1,[w301,w90,w10,w81,w278]),(1,[w301,w90,w113,w211,w462]),(1,[w301,w90,w203,w10,w82])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_2 : b5_2_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_2_3 : List State := [(1,[w301,w90,w203,w10,w142]),(1,[w301,w90,w211,w153,w185]),(1,[w301,w90,w211,w362,w462]),(1,[w301,w90,w240,w241,w462]),(1,[w301,w90,w381,w390,w153]),(1,[w301,w90,w382,w10,w462]),(1,[w301,w90,w422,w152,w211]),(1,[w301,w90,w422,w153,w373]),(1,[w301,w90,w422,w199,w153]),(1,[w301,w90,w422,w221,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_3 : b5_2_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_2_4 : List State := [(1,[w301,w90,w462,w465,w488]),(1,[w301,w203,w235,w10,w462]),(1,[w301,w203,w422,w43,w176]),(1,[w301,w203,w428,w153,w43]),(1,[w301,w240,w153,w42,w20]),(1,[w301,w339,w203,w96,w462]),(1,[w301,w422,w10,w145,w153]),(1,[w339,w10,w115,w127,w507]),(1,[w339,w203,w422,w153,w363]),(1,[w339,w203,w422,w362,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_4 : b5_2_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_2_5 : List State := [(1,[w339,w203,w491,w10,w138]),(1,[w339,w203,w491,w153,w532]),(1,[w339,w384,w203,w10,w153]),(1,[w339,w422,w10,w257,w138]),(1,[w422,w514,w309,w153,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_2_5 : b5_2_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_3_0 : List State := [(1,[w28,w301,w90,w10,w162]),(1,[w28,w301,w90,w462,w42]),(1,[w90,w10,w344,w452,w362]),(1,[w90,w203,w309,w81,w153]),(1,[w90,w211,w153,w362,w112]),(1,[w90,w240,w309,w448,w153]),(1,[w90,w275,w422,w309,w153]),(1,[w90,w389,w211,w448,w127]),(1,[w90,w389,w422,w10,w265]),(1,[w90,w389,w491,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_0 : b5_3_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_3_1 : List State := [(1,[w90,w422,w309,w153,w279]),(1,[w90,w422,w309,w257,w189]),(1,[w90,w482,w309,w127,w462]),(1,[w90,w482,w309,w153,w42]),(1,[w90,w514,w309,w138,w153]),(1,[w203,w10,w144,w456,w153]),(1,[w203,w235,w309,w115,w153]),(1,[w203,w444,w309,w153,w42]),(1,[w301,w24,w90,w211,w462]),(1,[w301,w90,w10,w153,w480])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_1 : b5_3_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_3_2 : List State := [(1,[w301,w90,w10,w462,w488]),(1,[w301,w90,w10,w477,w478]),(1,[w301,w90,w203,w10,w464]),(1,[w301,w90,w203,w176,w469]),(1,[w301,w90,w203,w465,w502]),(1,[w301,w90,w211,w115,w81]),(1,[w301,w90,w211,w138,w462]),(1,[w301,w90,w211,w362,w112]),(1,[w301,w90,w211,w502,w19]),(1,[w301,w90,w275,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_2 : b5_3_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_3_3 : List State := [(1,[w301,w90,w422,w211,w186]),(1,[w301,w90,w422,w211,w404]),(1,[w301,w90,w482,w462,w465]),(1,[w301,w110,w203,w514,w162]),(1,[w301,w203,w10,w50,w42]),(1,[w301,w240,w153,w42,w43]),(1,[w301,w240,w309,w153,w42]),(1,[w301,w339,w203,w10,w502]),(1,[w309,w122,w127,w452,w153]),(1,[w339,w203,w309,w115,w452])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_3 : b5_3_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_3_4 : List State := [(1,[w339,w203,w422,w138,w42]),(1,[w339,w203,w422,w309,w402]),(1,[w422,w309,w115,w351,w153]),(2,[w90,w211,w390,w462]),(2,[w339,w491,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_3_4 : b5_3_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_4_0 : List State := [(0,[w90,w422,w211,w138,w153,w42]),(0,[w422,w211,w115,w127,w183,w42]),(1,[w15,w301,w90,w211,w462]),(1,[w15,w301,w240,w10,w173]),(1,[w28,w301,w240,w10,w153]),(1,[w39,w90,w309,w456,w153]),(1,[w39,w482,w309,w153,w314]),(1,[w39,w482,w309,w488,w19]),(1,[w90,w203,w235,w309,w153]),(1,[w90,w203,w268,w309,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_0 : b5_4_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_4_1 : List State := [(1,[w90,w203,w309,w173,w42]),(1,[w90,w203,w422,w309,w167]),(1,[w90,w203,w491,w173,w314]),(1,[w90,w203,w491,w309,w502]),(1,[w90,w206,w422,w138,w153]),(1,[w90,w240,w491,w309,w153]),(1,[w90,w309,w138,w456,w153]),(1,[w90,w309,w428,w153,w376]),(1,[w90,w309,w452,w153,w421]),(1,[w90,w384,w203,w10,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_1 : b5_4_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_4_2 : List State := [(1,[w90,w389,w10,w348,w462]),(1,[w90,w389,w10,w362,w42]),(1,[w90,w389,w514,w211,w153]),(1,[w90,w422,w309,w153,w412]),(1,[w90,w422,w309,w241,w153]),(1,[w90,w491,w211,w153,w362]),(1,[w203,w422,w309,w153,w327]),(1,[w240,w422,w309,w153,w183]),(1,[w301,w10,w96,w278,w462]),(1,[w301,w10,w251,w517,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_2 : b5_4_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_4_3 : List State := [(1,[w301,w90,w10,w456,w376]),(1,[w301,w90,w115,w462,w373]),(1,[w301,w90,w203,w271,w274]),(1,[w301,w90,w211,w183,w462]),(1,[w301,w90,w211,w430,w153]),(1,[w301,w90,w211,w448,w257]),(1,[w301,w90,w211,w462,w520]),(1,[w301,w90,w242,w211,w153]),(1,[w301,w90,w422,w211,w359]),(1,[w301,w101,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_3 : b5_4_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_4_4 : List State := [(1,[w301,w203,w10,w96,w459]),(1,[w301,w203,w392,w10,w153]),(1,[w301,w203,w514,w96,w402]),(1,[w301,w203,w514,w492,w153]),(1,[w301,w240,w514,w153,w157]),(1,[w301,w482,w10,w515,w153]),(1,[w307,w90,w422,w211,w153]),(1,[w309,w115,w452,w518,w153]),(1,[w325,w394,w10,w153,w19]),(1,[w339,w203,w10,w173,w314])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_4 : b5_4_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_4_5 : List State := [(1,[w339,w203,w309,w448,w127]),(1,[w339,w203,w422,w309,w462]),(1,[w389,w422,w309,w134,w153]),(1,[w422,w309,w122,w127,w402]),(1,[w422,w309,w138,w153,w42]),(1,[w422,w309,w211,w134,w153]),(1,[w422,w482,w309,w96,w153]),(1,[w422,w514,w211,w153,w362]),(1,[w482,w514,w10,w153,w362]),(1,[w482,w514,w309,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_5 : b5_4_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_4_6 : List State := [(1,[w514,w309,w122,w127,w153]),(2,[w90,w482,w309,w462]),(2,[w301,w514,w241,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_4_6 : b5_4_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_5_0 : List State := [(1,[w28,w301,w10,w122,w153]),(1,[w39,w240,w309,w19,w162]),(1,[w90,w193,w389,w10,w362]),(1,[w90,w203,w153,w363,w462]),(1,[w90,w203,w389,w390,w462]),(1,[w90,w203,w396,w309,w153]),(1,[w90,w203,w422,w309,w165]),(1,[w90,w211,w115,w462,w189]),(1,[w90,w309,w116,w452,w153]),(1,[w90,w309,w153,w376,w507])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_0 : b5_5_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_5_1 : List State := [(1,[w90,w309,w448,w134,w153]),(1,[w90,w309,w452,w485,w153]),(1,[w90,w381,w203,w309,w153]),(1,[w90,w384,w203,w10,w462]),(1,[w90,w389,w211,w153,w462]),(1,[w90,w422,w345,w349,w153]),(1,[w90,w491,w309,w211,w153]),(1,[w203,w389,w10,w96,w462]),(1,[w203,w422,w153,w293,w446]),(1,[w203,w422,w309,w340,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_1 : b5_5_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_5_2 : List State := [(1,[w240,w422,w309,w122,w153]),(1,[w240,w422,w309,w153,w42]),(1,[w301,w10,w134,w138,w462]),(1,[w301,w10,w243,w134,w153]),(1,[w301,w10,w449,w134,w153]),(1,[w301,w58,w90,w10,w402]),(1,[w301,w90,w10,w484,w456]),(1,[w301,w90,w153,w373,w112]),(1,[w301,w90,w203,w6,w462]),(1,[w301,w90,w203,w241,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_2 : b5_5_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_5_3 : List State := [(1,[w301,w90,w203,w309,w271]),(1,[w301,w90,w241,w462]),(1,[w301,w90,w422,w211,w81]),(1,[w301,w90,w422,w215,w153]),(1,[w301,w90,w422,w279,w462]),(1,[w301,w90,w422,w395,w153]),(1,[w301,w90,w456,w153,w532]),(1,[w301,w90,w462,w465,w376]),(1,[w301,w203,w96,w428,w402]),(1,[w301,w203,w235,w10,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_3 : b5_5_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_5_4 : List State := [(1,[w301,w203,w514,w96,w462]),(1,[w301,w240,w10,w42,w176]),(1,[w301,w325,w90,w211,w462]),(1,[w301,w339,w203,w10,w456]),(1,[w301,w422,w211,w153,w493]),(1,[w303,w90,w422,w211,w153]),(1,[w338,w203,w422,w309,w153]),(1,[w339,w203,w10,w452,w138]),(1,[w339,w422,w10,w362,w412]),(1,[w339,w422,w482,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_4 : b5_5_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_5_5 : List State := [(1,[w422,w309,w122,w127,w462]),(1,[w422,w309,w340,w153,w376]),(1,[w422,w514,w309,w211,w153]),(2,[w301,w235,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_5_5 : b5_5_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_6_0 : List State := [(1,[w10,w122,w452,w153,w362]),(1,[w39,w422,w390,w153,w315]),(1,[w39,w482,w309,w531,w153]),(1,[w90,w203,w10,w262,w153]),(1,[w90,w203,w153,w363,w112]),(1,[w90,w203,w287,w309,w153]),(1,[w90,w203,w309,w348,w462]),(1,[w90,w203,w309,w452,w189]),(1,[w90,w203,w309,w494,w127]),(1,[w90,w203,w389,w422,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_0 : b5_6_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_6_1 : List State := [(1,[w90,w227,w422,w309,w153]),(1,[w90,w309,w492,w138,w153]),(1,[w90,w389,w10,w309,w462]),(1,[w90,w389,w211,w153,w112]),(1,[w90,w422,w211,w153,w190]),(1,[w90,w422,w211,w348,w189]),(1,[w90,w422,w211,w390,w402]),(1,[w90,w422,w309,w212,w153]),(1,[w90,w422,w309,w462,w488]),(1,[w90,w422,w390,w247,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_1 : b5_6_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_6_2 : List State := [(1,[w90,w422,w482,w153,w363]),(1,[w90,w514,w309,w153,w278]),(1,[w203,w309,w134,w153,w42]),(1,[w203,w309,w153,w100,w433]),(1,[w203,w422,w50,w309,w340]),(1,[w203,w422,w122,w153,w363]),(1,[w203,w422,w309,w402,w446]),(1,[w203,w422,w309,w517,w153]),(1,[w240,w514,w10,w309,w153]),(1,[w300,w90,w422,w153,w373])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_2 : b5_6_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_6_3 : List State := [(1,[w301,w39,w10,w241,w162]),(1,[w301,w39,w90,w211,w502]),(1,[w301,w40,w241,w153,w19]),(1,[w301,w58,w90,w10,w462]),(1,[w301,w90,w127,w279,w462]),(1,[w301,w90,w203,w81,w157]),(1,[w301,w90,w203,w126,w462]),(1,[w301,w90,w203,w197,w271]),(1,[w301,w90,w211,w11,w462]),(1,[w301,w90,w211,w462,w216])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_3 : b5_6_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_6_4 : List State := [(1,[w301,w90,w211,w462,w489]),(1,[w301,w90,w240,w462,w532]),(1,[w301,w90,w422,w211,w153]),(1,[w301,w90,w483,w127,w462]),(1,[w301,w90,w491,w483,w153]),(1,[w301,w203,w96,w428,w462]),(1,[w301,w203,w340,w492,w153]),(1,[w301,w240,w10,w40,w162]),(1,[w301,w422,w211,w153,w450]),(1,[w301,w422,w514,w483,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_4 : b5_6_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_6_5 : List State := [(1,[w339,w203,w309,w153,w462]),(1,[w339,w203,w491,w10,w278]),(1,[w339,w422,w211,w247,w127]),(1,[w339,w491,w10,w153,w376]),(1,[w422,w482,w514,w309,w153]),(2,[w90,w389,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_6_5 : b5_6_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_7_0 : List State := [(1,[w34,w301,w90,w211,w462]),(1,[w39,w240,w309,w153,w20]),(1,[w39,w339,w203,w309,w162]),(1,[w39,w394,w309,w153,w19]),(1,[w90,w10,w448,w362,w189]),(1,[w90,w203,w10,w176,w296]),(1,[w90,w203,w10,w456,w191]),(1,[w90,w203,w389,w96,w462]),(1,[w90,w203,w390,w153,w462]),(1,[w90,w203,w422,w309,w159])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_0 : b5_7_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_7_1 : List State := [(1,[w90,w230,w422,w309,w153]),(1,[w90,w240,w10,w309,w462]),(1,[w90,w389,w268,w10,w278]),(1,[w90,w389,w309,w115,w462]),(1,[w90,w389,w422,w309,w362]),(1,[w90,w422,w211,w139,w153]),(1,[w90,w422,w211,w390,w462]),(1,[w90,w422,w390,w153,w217]),(1,[w90,w422,w390,w223,w153]),(1,[w90,w422,w482,w309,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_1 : b5_7_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_7_2 : List State := [(1,[w90,w491,w211,w153,w314]),(1,[w203,w309,w122,w448,w153]),(1,[w203,w514,w428,w153,w296]),(1,[w211,w122,w448,w127,w153]),(1,[w240,w514,w309,w115,w153]),(1,[w301,w10,w122,w456,w153]),(1,[w301,w10,w138,w144,w462]),(1,[w301,w10,w462,w488,w446]),(1,[w301,w39,w483,w153,w20]),(1,[w301,w39,w514,w483,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_2 : b5_7_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_7_3 : List State := [(1,[w301,w90,w153,w373,w504]),(1,[w301,w90,w203,w96,w81]),(1,[w301,w90,w203,w456,w532]),(1,[w301,w90,w211,w157,w462]),(1,[w301,w90,w225,w10,w462]),(1,[w301,w90,w389,w428,w462]),(1,[w301,w90,w422,w211,w403]),(1,[w301,w90,w422,w226,w153]),(1,[w301,w90,w422,w510,w153]),(1,[w301,w90,w422,w523,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_3 : b5_7_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_7_4 : List State := [(1,[w301,w90,w491,w211,w402]),(1,[w301,w90,w522,w10,w462]),(1,[w301,w203,w10,w260,w153]),(1,[w301,w203,w96,w173,w20]),(1,[w301,w203,w444,w514,w162]),(1,[w301,w203,w514,w428,w362]),(1,[w301,w211,w115,w122,w462]),(1,[w301,w422,w514,w211,w402]),(1,[w301,w482,w514,w10,w402]),(1,[w301,w482,w514,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_4 : b5_7_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_7_5 : List State := [(1,[w301,w491,w10,w144,w153]),(1,[w339,w203,w309,w153,w112]),(1,[w339,w203,w309,w492,w153]),(1,[w339,w203,w422,w96,w138]),(1,[w339,w203,w422,w309,w173]),(1,[w384,w203,w10,w122,w153]),(1,[w422,w309,w346,w127,w153]),(2,[w301,w90,w390,w462]),(2,[w339,w422,w211,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_7_5 : b5_7_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_8_0 : List State := [(1,[w7,w301,w90,w211,w462]),(1,[w26,w301,w90,w16,w153]),(1,[w28,w90,w10,w309,w153]),(1,[w39,w203,w309,w96,w162]),(1,[w90,w203,w96,w462,w296]),(1,[w90,w203,w138,w157,w462]),(1,[w90,w203,w389,w10,w502]),(1,[w90,w203,w390,w153,w112]),(1,[w90,w309,w115,w452,w187]),(1,[w90,w309,w138,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_0 : b5_8_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_8_1 : List State := [(1,[w90,w384,w203,w10,w173]),(1,[w90,w422,w96,w362,w278]),(1,[w90,w422,w309,w353,w153]),(1,[w90,w422,w482,w309,w462]),(1,[w90,w514,w211,w153,w362]),(1,[w203,w422,w309,w350,w153]),(1,[w203,w422,w526,w309,w153]),(1,[w203,w491,w309,w153,w446]),(1,[w203,w514,w309,w448,w153]),(1,[w301,w10,w122,w453,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_1 : b5_8_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_8_2 : List State := [(1,[w301,w10,w448,w134,w187]),(1,[w301,w58,w339,w10,w153]),(1,[w301,w90,w10,w257,w456]),(1,[w301,w90,w138,w462,w532]),(1,[w301,w90,w203,w96,w176]),(1,[w301,w90,w203,w157,w502]),(1,[w301,w90,w211,w118,w462]),(1,[w301,w90,w211,w153,w136]),(1,[w301,w90,w244,w10,w462]),(1,[w301,w90,w422,w228,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_2 : b5_8_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_8_3 : List State := [(1,[w301,w90,w422,w241,w402]),(1,[w301,w90,w491,w211,w462]),(1,[w301,w90,w514,w153,w373]),(1,[w301,w203,w405,w10,w402]),(1,[w301,w203,w514,w10,w456]),(1,[w301,w203,w514,w96,w173]),(1,[w301,w211,w153,w100,w433]),(1,[w301,w422,w144,w153,w157]),(1,[w301,w422,w390,w153,w446]),(1,[w301,w422,w514,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_3 : b5_8_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_8_4 : List State := [(1,[w301,w482,w10,w462,w446]),(1,[w301,w482,w514,w10,w462]),(1,[w309,w115,w122,w452,w153]),(1,[w325,w339,w203,w462,w19]),(1,[w339,w203,w10,w367,w19]),(1,[w339,w203,w10,w428,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_8_4 : b5_8_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_9_0 : List State := [(1,[w28,w90,w309,w115,w153]),(1,[w37,w301,w90,w10,w153]),(1,[w39,w203,w50,w309,w19]),(1,[w39,w203,w492,w153,w315]),(1,[w39,w309,w122,w452,w153]),(1,[w90,w10,w456,w153,w362]),(1,[w90,w203,w10,w462,w191]),(1,[w90,w203,w309,w492,w402]),(1,[w90,w203,w441,w309,w153]),(1,[w90,w211,w462,w19,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_0 : b5_9_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_9_1 : List State := [(1,[w90,w309,w115,w348,w462]),(1,[w90,w309,w115,w452,w189]),(1,[w90,w309,w153,w507]),(1,[w90,w309,w211,w462]),(1,[w90,w309,w428,w138,w153]),(1,[w90,w309,w492,w153,w278]),(1,[w90,w389,w10,w462,w296]),(1,[w90,w389,w422,w278,w532]),(1,[w90,w389,w514,w10,w362]),(1,[w90,w422,w211,w310,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_1 : b5_9_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_9_2 : List State := [(1,[w90,w422,w309,w462,w376]),(1,[w90,w491,w309,w390,w153]),(1,[w90,w514,w309,w211,w153]),(1,[w203,w309,w340,w153,w462]),(1,[w203,w309,w340,w527,w153]),(1,[w203,w309,w428,w515,w153]),(1,[w203,w309,w448,w153,w42]),(1,[w203,w422,w390,w122,w153]),(1,[w240,w10,w173,w19,w296]),(1,[w301,w58,w90,w10,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_2 : b5_9_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_9_3 : List State := [(1,[w301,w90,w10,w247,w477]),(1,[w301,w90,w10,w483,w462]),(1,[w301,w90,w30,w153,w19]),(1,[w301,w90,w96,w462,w488]),(1,[w301,w90,w157,w279,w462]),(1,[w301,w90,w193,w211,w402]),(1,[w301,w90,w211,w153,w520]),(1,[w301,w90,w211,w247,w452]),(1,[w301,w90,w211,w429,w153]),(1,[w301,w90,w211,w462,w20])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_3 : b5_9_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_9_4 : List State := [(1,[w301,w90,w211,w462,w112]),(1,[w301,w90,w422,w241,w462]),(1,[w301,w90,w482,w483,w462]),(1,[w301,w203,w40,w96,w462]),(1,[w301,w203,w96,w428,w173]),(1,[w301,w203,w428,w462,w446]),(1,[w301,w203,w514,w10,w511]),(1,[w301,w211,w122,w448,w153]),(1,[w301,w240,w10,w173,w20]),(1,[w301,w339,w211,w462,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_4 : b5_9_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_9_5 : List State := [(1,[w301,w339,w389,w10,w462]),(1,[w301,w394,w10,w173,w19]),(1,[w301,w422,w10,w144,w265]),(1,[w301,w422,w10,w144,w362]),(1,[w301,w482,w10,w402,w42]),(1,[w325,w90,w203,w491,w162]),(1,[w325,w339,w203,w10,w162]),(1,[w389,w422,w10,w362,w446]),(1,[w422,w309,w96,w241,w153]),(1,[w422,w309,w517,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_5 : b5_9_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_9_6 : List State := [(1,[w422,w514,w309,w390,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_9_6 : b5_9_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_10_0 : List State := [(1,[w5,w301,w90,w211,w462]),(1,[w9,w301,w90,w203,w81]),(1,[w28,w301,w10,w96,w153]),(1,[w39,w482,w309,w462,w19]),(1,[w58,w334,w90,w10,w153]),(1,[w90,w10,w153,w507,w296]),(1,[w90,w10,w211,w462,w296]),(1,[w90,w203,w10,w309,w271]),(1,[w90,w203,w389,w10,w456]),(1,[w90,w203,w422,w330,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_0 : b5_10_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_10_1 : List State := [(1,[w90,w203,w448,w153,w293]),(1,[w90,w211,w448,w127,w187]),(1,[w90,w240,w10,w462,w296]),(1,[w90,w309,w127,w456,w153]),(1,[w90,w309,w344,w127,w462]),(1,[w90,w389,w222,w10,w462]),(1,[w90,w389,w309,w173,w19]),(1,[w90,w482,w514,w309,w153]),(1,[w149,w203,w309,w153,w19]),(1,[w203,w309,w340,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_1 : b5_10_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_10_2 : List State := [(1,[w203,w309,w340,w492,w153]),(1,[w203,w422,w309,w122,w402]),(1,[w203,w422,w514,w153,w293]),(1,[w203,w444,w514,w309,w153]),(1,[w240,w309,w153,w19,w516]),(1,[w240,w422,w309,w96,w153]),(1,[w300,w90,w422,w211,w153]),(1,[w301,w10,w485,w518,w153]),(1,[w301,w90,w10,w502,w512]),(1,[w301,w90,w30,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_2 : b5_10_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_10_3 : List State := [(1,[w301,w90,w193,w211,w462]),(1,[w301,w90,w203,w163,w469]),(1,[w301,w90,w203,w211,w502]),(1,[w301,w90,w203,w462,w445]),(1,[w301,w90,w211,w122,w462]),(1,[w301,w90,w211,w502]),(1,[w301,w90,w241,w153,w462]),(1,[w301,w90,w422,w390,w153]),(1,[w301,w90,w422,w483,w362]),(1,[w301,w203,w10,w81,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_3 : b5_10_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_10_4 : List State := [(1,[w301,w203,w157,w462,w446]),(1,[w301,w203,w235,w10,w162]),(1,[w301,w203,w514,w10,w52]),(1,[w301,w203,w514,w50,w96]),(1,[w301,w240,w10,w162,w176]),(1,[w301,w240,w514,w309,w153]),(1,[w301,w325,w240,w10,w162]),(1,[w301,w339,w10,w138,w462]),(1,[w301,w438,w10,w153,w42]),(1,[w339,w203,w422,w10,w412])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_4 : b5_10_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_10_5 : List State := [(1,[w422,w10,w362,w278,w42]),(1,[w422,w309,w115,w153,w415]),(1,[w422,w309,w122,w153,w189]),(1,[w422,w309,w340,w138,w153]),(1,[w482,w309,w153,w19,w42]),(2,[w301,w90,w153,w504])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_10_5 : b5_10_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_11_0 : List State := [(1,[w2,w301,w90,w211,w462]),(1,[w39,w90,w389,w462,w314]),(1,[w58,w90,w10,w309,w153]),(1,[w90,w10,w265,w456,w153]),(1,[w90,w203,w268,w309,w153]),(1,[w90,w203,w309,w115,w271]),(1,[w90,w203,w309,w433,w162]),(1,[w90,w203,w309,w462,w296]),(1,[w90,w203,w422,w153,w295]),(1,[w90,w205,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_11_0 : b5_11_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_11_1 : List State := [(1,[w90,w287,w211,w153,w296]),(1,[w90,w381,w309,w390,w153]),(1,[w90,w389,w309,w452,w153]),(1,[w90,w389,w422,w173,w216]),(1,[w90,w422,w309,w153,w488]),(1,[w90,w422,w309,w362,w278]),(1,[w90,w422,w390,w258,w153]),(1,[w203,w309,w153,w42,w446]),(1,[w203,w392,w10,w115,w127]),(1,[w203,w422,w309,w122,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_11_1 : b5_11_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_11_2 : List State := [(1,[w240,w10,w153,w42,w296]),(1,[w301,w10,w122,w462,w189]),(1,[w301,w10,w134,w153,w507]),(1,[w301,w90,w10,w84,w153]),(1,[w301,w90,w10,w176,w376]),(1,[w301,w90,w203,w42,w469]),(1,[w301,w90,w211,w153,w124]),(1,[w301,w90,w241,w153,w112]),(1,[w301,w90,w422,w153,w284]),(1,[w301,w203,w422,w176,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_11_2 : b5_11_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_11_3 : List State := [(1,[w301,w240,w10,w153,w327]),(1,[w301,w240,w10,w531,w173]),(1,[w301,w482,w40,w173,w19]),(1,[w301,w482,w514,w10,w173]),(1,[w301,w482,w514,w428,w153]),(1,[w301,w509,w10,w153,w42]),(1,[w301,w514,w10,w144,w153]),(1,[w301,w514,w483,w153]),(1,[w332,w90,w422,w211,w153]),(1,[w339,w203,w10,w115,w253])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_11_3 : b5_11_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_11_4 : List State := [(1,[w339,w203,w491,w153,w157]),(1,[w339,w491,w10,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_11_4 : b5_11_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_12_0 : List State := [(1,[w15,w26,w90,w309,w153]),(1,[w28,w301,w90,w10,w362]),(1,[w39,w90,w389,w10,w364]),(1,[w39,w309,w456,w153,w19]),(1,[w39,w422,w309,w144,w153]),(1,[w39,w482,w153,w19,w293]),(1,[w58,w90,w309,w115,w153]),(1,[w90,w203,w10,w271,w296]),(1,[w90,w203,w157,w362,w462]),(1,[w90,w203,w422,w138,w154])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_0 : b5_12_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_12_1 : List State := [(1,[w90,w203,w422,w309,w188]),(1,[w90,w203,w422,w402,w293]),(1,[w90,w203,w491,w153,w293]),(1,[w90,w225,w422,w309,w153]),(1,[w90,w240,w309,w452,w153]),(1,[w90,w309,w278,w462]),(1,[w90,w309,w428,w153,w278]),(1,[w90,w309,w452,w153,w376]),(1,[w90,w422,w10,w265,w191]),(1,[w90,w422,w10,w362,w191])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_1 : b5_12_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_12_2 : List State := [(1,[w203,w309,w452,w518,w153]),(1,[w203,w389,w10,w462,w446]),(1,[w203,w422,w309,w340,w153]),(1,[w203,w422,w340,w153,w293]),(1,[w203,w514,w96,w153,w362]),(1,[w203,w514,w309,w153,w446]),(1,[w240,w422,w514,w309,w153]),(1,[w301,w10,w134,w153,w89]),(1,[w301,w10,w448,w350,w153]),(1,[w301,w10,w517,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_2 : b5_12_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_12_3 : List State := [(1,[w301,w39,w230,w10,w162]),(1,[w301,w67,w203,w10,w462]),(1,[w301,w78,w90,w203,w422]),(1,[w301,w88,w422,w211,w153]),(1,[w301,w90,w96,w462,w376]),(1,[w301,w90,w115,w279,w462]),(1,[w301,w90,w153,w157,w507]),(1,[w301,w90,w203,w10,w461]),(1,[w301,w90,w203,w211,w456]),(1,[w301,w90,w203,w363,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_3 : b5_12_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_12_4 : List State := [(1,[w301,w90,w203,w422,w282]),(1,[w301,w90,w211,w115,w502]),(1,[w301,w90,w211,w153,w343]),(1,[w301,w90,w211,w278,w462]),(1,[w301,w90,w211,w462,w477]),(1,[w301,w90,w309,w462,w488]),(1,[w301,w90,w422,w153,w413]),(1,[w301,w90,w422,w211,w181]),(1,[w301,w99,w422,w211,w153]),(1,[w301,w110,w203,w462,w100])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_4 : b5_12_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_12_5 : List State := [(1,[w301,w203,w10,w134,w456]),(1,[w301,w240,w10,w115,w176]),(1,[w301,w240,w10,w183,w462]),(1,[w301,w339,w203,w462,w465]),(1,[w301,w482,w10,w134,w462]),(1,[w301,w514,w211,w153,w433]),(1,[w309,w448,w127,w153,w446]),(1,[w339,w203,w10,w462,w314]),(1,[w339,w203,w422,w309,w162]),(1,[w384,w203,w10,w96,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_5 : b5_12_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_12_6 : List State := [(1,[w422,w211,w153,w362,w446]),(1,[w422,w514,w211,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_12_6 : b5_12_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_13_0 : List State := [(1,[w3,w301,w90,w456,w153]),(1,[w28,w301,w90,w96,w153]),(1,[w90,w193,w203,w309,w271]),(1,[w90,w201,w203,w309,w153]),(1,[w90,w203,w309,w52,w112]),(1,[w90,w203,w309,w425,w153]),(1,[w90,w203,w309,w456,w153]),(1,[w90,w211,w390,w153,w462]),(1,[w90,w309,w127,w462,w187]),(1,[w90,w309,w448,w348,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_0 : b5_13_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_13_1 : List State := [(1,[w90,w309,w492,w510,w153]),(1,[w90,w309,w517,w127,w153]),(1,[w90,w384,w203,w10,w162]),(1,[w90,w422,w138,w153,w327]),(1,[w90,w422,w309,w278,w376]),(1,[w90,w422,w390,w348,w153]),(1,[w90,w514,w309,w390,w153]),(1,[w107,w203,w422,w309,w153]),(1,[w203,w10,w309,w340,w462]),(1,[w203,w422,w309,w135,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_1 : b5_13_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_13_2 : List State := [(1,[w203,w422,w309,w153,w131]),(1,[w300,w90,w203,w462,w532]),(1,[w301,w10,w250,w127,w153]),(1,[w301,w58,w90,w61,w153]),(1,[w301,w90,w10,w30,w153]),(1,[w301,w90,w10,w462,w373]),(1,[w301,w90,w203,w10,w355]),(1,[w301,w90,w203,w10,w470]),(1,[w301,w90,w203,w163,w176]),(1,[w301,w90,w203,w462,w503])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_2 : b5_13_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_13_3 : List State := [(1,[w301,w90,w211,w390,w462]),(1,[w301,w90,w232,w10,w462]),(1,[w301,w90,w394,w10,w462]),(1,[w301,w90,w422,w137,w153]),(1,[w301,w90,w514,w523,w153]),(1,[w301,w146,w514,w211,w153]),(1,[w301,w193,w211,w153,w446]),(1,[w301,w203,w10,w52,w42]),(1,[w301,w203,w235,w10,w271]),(1,[w301,w203,w428,w134,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_3 : b5_13_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_13_4 : List State := [(1,[w301,w203,w514,w96,w162]),(1,[w301,w203,w514,w241,w153]),(1,[w301,w211,w127,w462,w446]),(1,[w301,w240,w10,w517,w153]),(1,[w301,w339,w422,w153,w279]),(1,[w301,w339,w491,w211,w153]),(1,[w301,w422,w211,w153,w454]),(1,[w301,w514,w428,w153,w376]),(1,[w339,w203,w10,w127,w502]),(1,[w339,w203,w10,w448,w452])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_4 : b5_13_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_13_5 : List State := [(1,[w339,w203,w422,w10,w367]),(1,[w339,w203,w422,w362,w532]),(1,[w339,w422,w10,w138,w265]),(1,[w339,w422,w10,w138,w362]),(1,[w389,w422,w309,w340,w153]),(1,[w422,w10,w346,w127,w362]),(1,[w422,w115,w134,w153,w293]),(1,[w422,w309,w340,w153,w278]),(1,[w422,w309,w390,w134,w153]),(2,[w339,w203,w309,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_13_5 : b5_13_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_14_0 : List State := [(1,[w10,w309,w122,w452,w153]),(1,[w39,w240,w309,w153,w162]),(1,[w39,w275,w309,w153,w19]),(1,[w39,w482,w309,w278,w19]),(1,[w49,w301,w422,w211,w183]),(1,[w90,w10,w362,w278,w42]),(1,[w90,w193,w203,w390,w153]),(1,[w90,w203,w309,w167,w19]),(1,[w90,w203,w309,w453,w153]),(1,[w90,w211,w390,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_0 : b5_14_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_14_1 : List State := [(1,[w90,w309,w345,w452,w153]),(1,[w90,w389,w10,w257,w462]),(1,[w90,w389,w10,w278,w42]),(1,[w90,w389,w309,w428,w153]),(1,[w90,w389,w422,w309,w138]),(1,[w90,w422,w153,w362,w279]),(1,[w90,w422,w362,w278,w279]),(1,[w90,w422,w390,w153,w216]),(1,[w95,w203,w422,w309,w153]),(1,[w203,w10,w96,w462,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_1 : b5_14_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_14_2 : List State := [(1,[w203,w422,w309,w518,w153]),(1,[w203,w422,w309,w527,w153]),(1,[w203,w444,w309,w153,w433]),(1,[w301,w10,w115,w134,w271]),(1,[w301,w10,w134,w278,w462]),(1,[w301,w10,w452,w153,w419]),(1,[w301,w10,w483,w153,w42]),(1,[w301,w10,w484,w517,w127]),(1,[w301,w58,w90,w10,w162]),(1,[w301,w90,w10,w402,w456])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_2 : b5_14_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_14_3 : List State := [(1,[w301,w90,w10,w485,w456]),(1,[w301,w90,w203,w10,w466]),(1,[w301,w90,w203,w401,w462]),(1,[w301,w90,w203,w514,w176]),(1,[w301,w90,w211,w116,w462]),(1,[w301,w90,w240,w428,w462]),(1,[w301,w90,w389,w10,w81]),(1,[w301,w90,w389,w157,w462]),(1,[w301,w90,w422,w153,w374]),(1,[w301,w90,w422,w211,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_3 : b5_14_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_14_4 : List State := [(1,[w301,w90,w422,w245,w153]),(1,[w301,w90,w456,w153,w157]),(1,[w301,w90,w462,w19,w373]),(1,[w301,w90,w482,w309,w462]),(1,[w301,w107,w203,w10,w462]),(1,[w301,w110,w203,w462,w42]),(1,[w301,w203,w96,w428,w162]),(1,[w301,w203,w235,w211,w153]),(1,[w301,w203,w259,w10,w153]),(1,[w301,w203,w514,w428,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_4 : b5_14_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_14_5 : List State := [(1,[w301,w235,w211,w153,w19]),(1,[w301,w339,w422,w241,w153]),(1,[w301,w422,w428,w144,w153]),(1,[w316,w90,w422,w211,w153]),(1,[w320,w422,w10,w153,w42]),(1,[w339,w10,w247,w448,w127]),(1,[w339,w203,w10,w153,w69]),(1,[w339,w203,w422,w138,w532]),(1,[w339,w491,w10,w153,w278]),(1,[w422,w10,w122,w362,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_5 : b5_14_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_14_6 : List State := [(1,[w422,w309,w134,w144,w153]),(2,[w28,w90,w309,w153]),(2,[w203,w309,w96,w462]),(2,[w301,w90,w211,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_14_6 : b5_14_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_15_0 : List State := [(1,[w15,w318,w90,w10,w153]),(1,[w39,w90,w211,w462,w296]),(1,[w39,w240,w309,w402,w19]),(1,[w90,w203,w10,w462,w297]),(1,[w90,w203,w422,w309,w186]),(1,[w90,w203,w422,w309,w404]),(1,[w90,w218,w422,w309,w153]),(1,[w90,w240,w309,w428,w153]),(1,[w90,w309,w153,w19,w507]),(1,[w90,w389,w10,w362,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_0 : b5_15_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_15_1 : List State := [(1,[w90,w389,w211,w448,w153]),(1,[w193,w203,w309,w122,w153]),(1,[w203,w10,w462,w446,w296]),(1,[w203,w309,w153,w112,w446]),(1,[w203,w309,w492,w153,w446]),(1,[w203,w340,w492,w127,w153]),(1,[w203,w389,w514,w428,w153]),(1,[w203,w422,w309,w96,w402]),(1,[w203,w422,w326,w340,w153]),(1,[w301,w39,w240,w400,w10])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_1 : b5_15_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_15_2 : List State := [(1,[w301,w90,w10,w139,w462]),(1,[w301,w90,w10,w153,w529]),(1,[w301,w90,w10,w207,w462]),(1,[w301,w90,w153,w462,w489]),(1,[w301,w90,w203,w20,w469]),(1,[w301,w90,w203,w184,w462]),(1,[w301,w90,w203,w299,w462]),(1,[w301,w90,w203,w462,w327]),(1,[w301,w90,w203,w465,w520]),(1,[w301,w90,w211,w153,w43])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_2 : b5_15_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_15_3 : List State := [(1,[w301,w90,w309,w462,w376]),(1,[w301,w90,w389,w10,w176]),(1,[w301,w90,w422,w153,w375]),(1,[w301,w90,w481,w211,w153]),(1,[w301,w203,w10,w517,w456]),(1,[w301,w203,w96,w462,w20]),(1,[w301,w203,w526,w340,w153]),(1,[w301,w339,w193,w211,w153]),(1,[w301,w339,w211,w127,w462]),(1,[w301,w482,w10,w42,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_3 : b5_15_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_15_4 : List State := [(1,[w309,w122,w517,w127,w153]),(1,[w325,w339,w203,w422,w162]),(1,[w339,w422,w10,w362,w376]),(1,[w422,w309,w340,w395,w153]),(1,[w422,w482,w309,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_15_4 : b5_15_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_16_0 : List State := [(0,[w203,w422,w116,w127,w183,w42]),(1,[w39,w309,w153,w19,w75]),(1,[w39,w482,w309,w153,w42]),(1,[w90,w10,w344,w247,w462]),(1,[w90,w193,w10,w362,w278]),(1,[w90,w193,w389,w10,w278]),(1,[w90,w203,w242,w309,w153]),(1,[w90,w203,w309,w153,w111]),(1,[w90,w203,w309,w278,w42]),(1,[w90,w203,w309,w462,w187])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_0 : b5_16_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_16_1 : List State := [(1,[w90,w203,w422,w309,w359]),(1,[w90,w203,w422,w319,w153]),(1,[w90,w203,w448,w153,w363]),(1,[w90,w211,w115,w127,w271]),(1,[w90,w309,w115,w456,w153]),(1,[w90,w384,w203,w10,w271]),(1,[w90,w389,w422,w153,w327]),(1,[w90,w422,w211,w402,w296]),(1,[w90,w514,w211,w138,w153]),(1,[w94,w203,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_1 : b5_16_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_16_2 : List State := [(1,[w203,w309,w122,w452,w153]),(1,[w203,w422,w309,w96,w462]),(1,[w203,w422,w309,w153,w43]),(1,[w203,w422,w514,w153,w363]),(1,[w240,w309,w153,w42]),(1,[w301,w39,w110,w211,w462]),(1,[w301,w39,w240,w10,w364]),(1,[w301,w39,w240,w514,w162]),(1,[w301,w58,w10,w122,w153]),(1,[w301,w90,w10,w153,w443])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_2 : b5_16_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_16_3 : List State := [(1,[w301,w90,w10,w187,w478]),(1,[w301,w90,w10,w271,w376]),(1,[w301,w90,w153,w19,w504]),(1,[w301,w90,w203,w10,w460]),(1,[w301,w90,w203,w96,w502]),(1,[w301,w90,w211,w153,w504]),(1,[w301,w90,w211,w462,w117]),(1,[w301,w90,w211,w462,w162]),(1,[w301,w90,w211,w462,w478]),(1,[w301,w90,w339,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_3 : b5_16_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_16_4 : List State := [(1,[w301,w90,w389,w211,w462]),(1,[w301,w90,w396,w211,w402]),(1,[w301,w90,w514,w390,w153]),(1,[w301,w91,w203,w10,w462]),(1,[w301,w110,w444,w211,w153]),(1,[w301,w240,w10,w173,w162]),(1,[w301,w240,w40,w153,w20]),(1,[w301,w240,w514,w515,w153]),(1,[w301,w339,w10,w153,w507]),(1,[w301,w339,w10,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_4 : b5_16_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_16_5 : List State := [(1,[w301,w339,w240,w10,w462]),(1,[w301,w482,w514,w10,w162]),(1,[w301,w514,w10,w241,w153]),(1,[w301,w514,w241,w115,w153]),(1,[w309,w122,w127,w153,w42]),(1,[w339,w203,w10,w502]),(1,[w339,w203,w309,w448,w153]),(1,[w339,w203,w422,w390,w153]),(1,[w339,w203,w491,w340,w153]),(1,[w339,w422,w10,w138,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_5 : b5_16_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_16_6 : List State := [(1,[w339,w491,w211,w127,w153]),(1,[w422,w309,w134,w257,w153]),(1,[w422,w309,w340,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_16_6 : b5_16_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_17_0 : List State := [(1,[w3,w339,w203,w422,w138]),(1,[w28,w301,w10,w153,w445]),(1,[w28,w301,w104,w10,w153]),(1,[w39,w203,w235,w309,w153]),(1,[w39,w203,w309,w153,w148]),(1,[w39,w203,w340,w153,w315]),(1,[w90,w203,w153,w462,w293]),(1,[w90,w203,w309,w462,w189]),(1,[w90,w203,w389,w462,w465]),(1,[w90,w203,w390,w448,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_17_0 : b5_17_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_17_1 : List State := [(1,[w90,w203,w422,w309,w81]),(1,[w90,w203,w514,w309,w278]),(1,[w90,w309,w115,w453,w153]),(1,[w90,w309,w452,w138,w153]),(1,[w90,w384,w203,w211,w153]),(1,[w90,w389,w222,w462,w19]),(1,[w90,w422,w211,w153,w412]),(1,[w92,w203,w422,w309,w153]),(1,[w203,w422,w514,w309,w402]),(1,[w203,w514,w309,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_17_1 : b5_17_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_17_2 : List State := [(1,[w235,w309,w115,w127,w153]),(1,[w301,w10,w96,w462,w488]),(1,[w301,w10,w448,w135,w153]),(1,[w301,w90,w10,w61,w153]),(1,[w301,w90,w211,w344,w462]),(1,[w301,w90,w278,w462,w465]),(1,[w301,w90,w422,w211,w511]),(1,[w301,w90,w422,w352,w153]),(1,[w301,w90,w462,w488,w42]),(1,[w301,w121,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_17_2 : b5_17_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_17_3 : List State := [(1,[w301,w203,w40,w96,w162]),(1,[w301,w203,w173,w100,w433]),(1,[w301,w211,w127,w134,w462]),(1,[w301,w211,w153,w112,w446]),(1,[w301,w240,w10,w153,w520]),(1,[w301,w338,w203,w10,w462]),(1,[w301,w339,w422,w211,w362]),(1,[w301,w514,w211,w134,w153]),(1,[w309,w115,w448,w134,w153]),(1,[w318,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_17_3 : b5_17_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_17_4 : List State := [(1,[w325,w339,w422,w211,w153]),(1,[w339,w203,w422,w10,w265]),(1,[w339,w203,w491,w309,w153]),(1,[w339,w394,w422,w309,w153]),(1,[w339,w491,w10,w211,w153]),(1,[w389,w422,w211,w134,w153]),(1,[w422,w309,w144,w153,w19]),(2,[w320,w90,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_17_4 : b5_17_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_18_0 : List State := [(1,[w39,w90,w389,w422,w364]),(1,[w39,w230,w309,w153,w19]),(1,[w39,w309,w448,w134,w153]),(1,[w90,w10,w448,w348,w257]),(1,[w90,w203,w309,w271]),(1,[w90,w203,w309,w448,w402]),(1,[w90,w203,w309,w494,w153]),(1,[w90,w203,w422,w153,w190]),(1,[w90,w203,w422,w309,w153]),(1,[w90,w203,w422,w390,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_0 : b5_18_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_18_1 : List State := [(1,[w90,w203,w422,w402,w363]),(1,[w90,w203,w491,w153,w363]),(1,[w90,w309,w116,w127,w462]),(1,[w90,w389,w309,w462,w19]),(1,[w90,w389,w422,w309,w278]),(1,[w90,w422,w153,w279,w296]),(1,[w90,w491,w211,w153,w296]),(1,[w203,w309,w428,w153,w446]),(1,[w203,w422,w514,w309,w462]),(1,[w301,w10,w448,w518,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_1 : b5_18_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_18_2 : List State := [(1,[w301,w86,w422,w211,w153]),(1,[w301,w90,w61,w153,w19]),(1,[w301,w90,w61,w211,w153]),(1,[w301,w90,w203,w10,w132]),(1,[w301,w90,w203,w10,w487]),(1,[w301,w90,w203,w20,w176]),(1,[w301,w90,w203,w96,w456]),(1,[w301,w90,w203,w112,w176]),(1,[w301,w90,w422,w211,w52]),(1,[w301,w90,w482,w462,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_2 : b5_18_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_18_3 : List State := [(1,[w301,w102,w203,w10,w462]),(1,[w301,w203,w514,w428,w278]),(1,[w301,w203,w526,w492,w153]),(1,[w301,w240,w10,w122,w462]),(1,[w301,w240,w27,w153,w19]),(1,[w301,w428,w115,w134,w462]),(1,[w301,w482,w10,w173,w42]),(1,[w301,w514,w428,w138,w153]),(1,[w309,w115,w452,w153,w446]),(1,[w320,w90,w10,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_3 : b5_18_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_18_4 : List State := [(1,[w339,w203,w10,w362,w42]),(1,[w339,w422,w211,w127,w362]),(1,[w339,w491,w509,w10,w153]),(1,[w422,w514,w211,w153,w296]),(1,[w482,w514,w10,w153,w296]),(2,[w90,w309,w456,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_18_4 : b5_18_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_19_0 : List State := [(0,[w90,w203,w422,w139,w153,w42]),(1,[w28,w301,w90,w153,w532]),(1,[w39,w90,w389,w309,w462]),(1,[w90,w10,w448,w348,w362]),(1,[w90,w203,w309,w448,w462]),(1,[w90,w203,w309,w495,w153]),(1,[w90,w203,w422,w309,w403]),(1,[w90,w203,w422,w390,w462]),(1,[w90,w203,w491,w309,w402]),(1,[w90,w309,w211,w153,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_0 : b5_19_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_19_1 : List State := [(1,[w90,w309,w495,w127,w153]),(1,[w90,w409,w10,w153,w278]),(1,[w203,w309,w340,w448,w153]),(1,[w203,w340,w492,w153]),(1,[w203,w422,w309,w96,w173]),(1,[w203,w422,w309,w144,w153]),(1,[w203,w422,w309,w515,w153]),(1,[w240,w309,w326,w153,w19]),(1,[w301,w10,w134,w153,w477]),(1,[w301,w39,w90,w462,w489])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_1 : b5_19_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_19_2 : List State := [(1,[w301,w90,w10,w456,w153]),(1,[w301,w90,w203,w10,w175]),(1,[w301,w90,w203,w10,w499]),(1,[w301,w90,w203,w16,w462]),(1,[w301,w90,w203,w80,w462]),(1,[w301,w90,w203,w271,w532]),(1,[w301,w90,w211,w462,w417]),(1,[w301,w90,w422,w153,w213]),(1,[w301,w90,w422,w211,w156]),(1,[w301,w203,w96,w197,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_2 : b5_19_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_19_3 : List State := [(1,[w301,w203,w235,w10,w362]),(1,[w301,w203,w422,w144,w157]),(1,[w301,w211,w115,w462,w446]),(1,[w301,w240,w153,w157,w42]),(1,[w301,w339,w10,w278,w462]),(1,[w301,w422,w10,w153,w269]),(1,[w301,w422,w483,w153,w446]),(1,[w302,w90,w203,w10,w462]),(1,[w339,w203,w10,w138,w42]),(1,[w339,w203,w491,w492,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_3 : b5_19_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_19_4 : List State := [(1,[w339,w422,w10,w211,w362]),(1,[w389,w422,w10,w278,w446]),(1,[w422,w115,w134,w153,w363]),(1,[w422,w211,w134,w138,w153]),(1,[w422,w309,w96,w153,w376]),(1,[w422,w309,w153,w376,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_19_4 : b5_19_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_20_0 : List State := [(0,[w203,w422,w10,w138,w183,w42]),(1,[w10,w122,w452,w153,w296]),(1,[w28,w301,w90,w153,w445]),(1,[w39,w482,w309,w153,w315]),(1,[w58,w339,w10,w115,w127]),(1,[w90,w10,w309,w138,w462]),(1,[w90,w203,w309,w153,w176]),(1,[w90,w203,w462,w42,w296]),(1,[w90,w203,w491,w309,w462]),(1,[w90,w211,w138,w153,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_0 : b5_20_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_20_1 : List State := [(1,[w90,w309,w115,w462,w189]),(1,[w90,w309,w211,w153,w112]),(1,[w90,w309,w211,w492,w153]),(1,[w90,w309,w448,w484,w153]),(1,[w90,w309,w452,w153,w278]),(1,[w90,w309,w452,w456,w153]),(1,[w90,w389,w211,w115,w462]),(1,[w90,w389,w422,w10,w280]),(1,[w90,w389,w514,w10,w278]),(1,[w90,w422,w309,w138,w187])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_1 : b5_20_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_20_2 : List State := [(1,[w101,w203,w422,w309,w153]),(1,[w193,w203,w309,w96,w153]),(1,[w203,w235,w10,w153,w362]),(1,[w203,w235,w309,w127,w153]),(1,[w203,w422,w309,w98,w153]),(1,[w203,w422,w309,w153,w328]),(1,[w203,w514,w96,w138,w153]),(1,[w203,w514,w309,w428,w153]),(1,[w301,w10,w96,w462,w376]),(1,[w301,w10,w144,w456,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_2 : b5_20_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_20_3 : List State := [(1,[w301,w21,w90,w211,w462]),(1,[w301,w39,w240,w20,w162]),(1,[w301,w90,w10,w144,w462]),(1,[w301,w90,w10,w456,w187]),(1,[w301,w90,w125,w211,w462]),(1,[w301,w90,w203,w25,w462]),(1,[w301,w90,w203,w157,w520]),(1,[w301,w90,w211,w127,w81]),(1,[w301,w90,w211,w462,w421]),(1,[w301,w90,w211,w462,w516])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_3 : b5_20_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_20_4 : List State := [(1,[w301,w90,w389,w390,w462]),(1,[w301,w101,w422,w211,w153]),(1,[w301,w203,w10,w456,w446]),(1,[w301,w203,w96,w492,w153]),(1,[w301,w203,w153,w111,w445]),(1,[w301,w203,w235,w96,w153]),(1,[w301,w203,w514,w173,w100]),(1,[w301,w230,w10,w173,w19]),(1,[w301,w240,w173,w174,w19]),(1,[w301,w240,w526,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_4 : b5_20_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_20_5 : List State := [(1,[w301,w482,w10,w362,w42]),(1,[w301,w482,w10,w488,w42]),(1,[w301,w482,w514,w211,w153]),(1,[w301,w514,w483,w153,w19]),(1,[w318,w240,w10,w153,w19]),(1,[w329,w39,w203,w10,w162]),(1,[w339,w203,w10,w309,w462]),(1,[w339,w203,w422,w340,w362]),(1,[w339,w389,w491,w10,w153]),(1,[w389,w422,w10,w122,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_5 : b5_20_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_20_6 : List State := [(1,[w422,w309,w340,w390,w153]),(1,[w422,w514,w522,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_20_6 : b5_20_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_21_0 : List State := [(1,[w28,w301,w10,w134,w153]),(1,[w39,w58,w90,w309,w153]),(1,[w39,w309,w510,w153,w19]),(1,[w90,w203,w6,w462,w296]),(1,[w90,w203,w157,w363,w462]),(1,[w90,w203,w309,w40,w462]),(1,[w90,w203,w309,w271,w19]),(1,[w90,w211,w138,w153,w112]),(1,[w90,w268,w309,w153,w278]),(1,[w90,w384,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_0 : b5_21_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_21_1 : List State := [(1,[w90,w389,w422,w211,w402]),(1,[w90,w422,w241,w153,w362]),(1,[w90,w422,w309,w138,w189]),(1,[w90,w422,w309,w153,w373]),(1,[w90,w422,w509,w309,w153]),(1,[w203,w526,w340,w115,w127]),(1,[w240,w422,w309,w134,w153]),(1,[w301,w10,w122,w452,w402]),(1,[w301,w10,w122,w496,w153]),(1,[w301,w39,w240,w10,w160])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_1 : b5_21_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_21_2 : List State := [(1,[w301,w58,w10,w96,w153]),(1,[w301,w76,w90,w10,w153]),(1,[w301,w90,w10,w211,w81]),(1,[w301,w90,w10,w262,w153]),(1,[w301,w90,w10,w279,w462]),(1,[w301,w90,w10,w456,w189]),(1,[w301,w90,w193,w211,w271]),(1,[w301,w90,w203,w10,w120]),(1,[w301,w90,w203,w10,w473]),(1,[w301,w90,w203,w96,w459])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_2 : b5_21_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_21_3 : List State := [(1,[w301,w90,w203,w462,w533]),(1,[w301,w90,w203,w502,w42]),(1,[w301,w90,w240,w10,w81]),(1,[w301,w90,w240,w157,w462]),(1,[w301,w90,w389,w422,w176]),(1,[w301,w90,w422,w208,w153]),(1,[w301,w90,w422,w402,w279]),(1,[w301,w90,w491,w153,w279]),(1,[w301,w95,w203,w10,w462]),(1,[w301,w203,w10,w93,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_3 : b5_21_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_21_4 : List State := [(1,[w301,w203,w10,w122,w271]),(1,[w301,w203,w96,w153,w43]),(1,[w301,w203,w462,w465,w446]),(1,[w301,w240,w10,w518,w153]),(1,[w301,w240,w514,w241,w153]),(1,[w301,w422,w514,w153,w279]),(1,[w301,w482,w10,w138,w42]),(1,[w301,w482,w514,w153,w42]),(1,[w301,w514,w428,w153,w278]),(1,[w308,w90,w203,w422,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_4 : b5_21_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_21_5 : List State := [(1,[w325,w90,w389,w10,w462]),(1,[w325,w482,w309,w153,w19]),(1,[w329,w203,w10,w173,w19]),(1,[w339,w203,w309,w115,w462]),(1,[w339,w203,w422,w309,w362]),(1,[w339,w203,w491,w10,w502]),(1,[w339,w240,w491,w10,w153]),(1,[w422,w211,w138,w144,w153]),(1,[w422,w309,w122,w134,w153]),(1,[w422,w309,w134,w153,w421])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_5 : b5_21_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_21_6 : List State := [(1,[w482,w10,w309,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_21_6 : b5_21_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_22_0 : List State := [(1,[w28,w422,w309,w153,w42]),(1,[w39,w309,w153,w19,w370]),(1,[w58,w90,w309,w153,w112]),(1,[w67,w203,w10,w462,w296]),(1,[w90,w10,w344,w452,w187]),(1,[w90,w203,w153,w293,w112]),(1,[w90,w203,w153,w363,w465]),(1,[w90,w203,w287,w153,w293]),(1,[w90,w203,w309,w153,w380]),(1,[w90,w203,w309,w402,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_0 : b5_22_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_22_1 : List State := [(1,[w90,w203,w422,w333,w153]),(1,[w90,w309,w243,w127,w153]),(1,[w90,w309,w449,w127,w153]),(1,[w90,w384,w203,w10,w362]),(1,[w90,w389,w10,w448,w348]),(1,[w90,w389,w422,w211,w462]),(1,[w90,w422,w10,w278,w191]),(1,[w90,w422,w211,w153,w293]),(1,[w90,w422,w309,w138,w191]),(1,[w90,w422,w309,w456,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_1 : b5_22_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_22_2 : List State := [(1,[w90,w514,w211,w153,w296]),(1,[w102,w203,w422,w309,w153]),(1,[w301,w10,w122,w127,w271]),(1,[w301,w10,w122,w452,w462]),(1,[w301,w10,w153,w42,w75]),(1,[w301,w10,w278,w462,w446]),(1,[w301,w90,w10,w211,w176]),(1,[w301,w90,w10,w412,w502]),(1,[w301,w90,w10,w456,w191]),(1,[w301,w90,w116,w128,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_2 : b5_22_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_22_3 : List State := [(1,[w301,w90,w203,w10,w336]),(1,[w301,w90,w203,w16,w173]),(1,[w301,w90,w203,w147,w462]),(1,[w301,w90,w203,w462,w535]),(1,[w301,w90,w211,w462,w446]),(1,[w301,w90,w240,w10,w176]),(1,[w301,w90,w252,w211,w153]),(1,[w301,w90,w389,w96,w462]),(1,[w301,w90,w390,w153,w462]),(1,[w301,w90,w422,w255,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_3 : b5_22_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_22_4 : List State := [(1,[w301,w90,w491,w241,w153]),(1,[w301,w104,w422,w153,w42]),(1,[w301,w203,w153,w445,w43]),(1,[w301,w203,w514,w96,w362]),(1,[w301,w339,w203,w340,w462]),(1,[w301,w389,w10,w96,w462]),(1,[w301,w422,w514,w241,w153]),(1,[w301,w482,w153,w42,w532]),(1,[w301,w514,w96,w241,w153]),(1,[w301,w514,w211,w483,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_4 : b5_22_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_22_5 : List State := [(1,[w422,w309,w122,w247,w153]),(1,[w422,w309,w344,w134,w153]),(1,[w422,w514,w211,w390,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_22_5 : b5_22_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_23_0 : List State := [(1,[w10,w309,w448,w134,w153]),(1,[w39,w482,w514,w309,w153]),(1,[w90,w10,w278,w412,w462]),(1,[w90,w10,w344,w348,w462]),(1,[w90,w10,w456,w153,w296]),(1,[w90,w195,w203,w309,w153]),(1,[w90,w203,w309,w402,w112]),(1,[w90,w203,w309,w448,w477]),(1,[w90,w203,w309,w462,w433]),(1,[w90,w203,w309,w462,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_0 : b5_23_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_23_1 : List State := [(1,[w90,w203,w422,w387,w153]),(1,[w90,w203,w423,w309,w153]),(1,[w90,w203,w491,w309,w173]),(1,[w90,w384,w203,w96,w153]),(1,[w90,w422,w153,w363,w279]),(1,[w90,w422,w390,w257,w153]),(1,[w90,w491,w482,w309,w153]),(1,[w198,w422,w309,w153,w446]),(1,[w203,w309,w96,w153,w462]),(1,[w203,w422,w309,w462,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_1 : b5_23_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_23_2 : List State := [(1,[w203,w482,w309,w153,w42]),(1,[w203,w491,w10,w153,w289]),(1,[w240,w514,w309,w153]),(1,[w301,w10,w134,w519,w153]),(1,[w301,w10,w153,w446,w507]),(1,[w301,w10,w241,w515,w153]),(1,[w301,w10,w448,w144,w153]),(1,[w301,w39,w514,w241,w153]),(1,[w301,w58,w90,w10,w362]),(1,[w301,w90,w10,w153,w508])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_2 : b5_23_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_23_3 : List State := [(1,[w301,w90,w10,w484,w477]),(1,[w301,w90,w138,w157,w462]),(1,[w301,w90,w193,w153,w279]),(1,[w301,w90,w203,w176,w177]),(1,[w301,w90,w203,w462,w489]),(1,[w301,w90,w240,w211,w462]),(1,[w301,w90,w389,w10,w502]),(1,[w301,w90,w390,w153,w112]),(1,[w301,w90,w447,w211,w153]),(1,[w301,w90,w462,w489])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_3 : b5_23_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_23_4 : List State := [(1,[w301,w96,w428,w483,w153]),(1,[w301,w110,w203,w40,w462]),(1,[w301,w203,w10,w518,w456]),(1,[w301,w203,w96,w428,w362]),(1,[w301,w203,w134,w157,w462]),(1,[w301,w240,w10,w96,w462]),(1,[w301,w240,w10,w153,w43]),(1,[w301,w339,w203,w309,w462]),(1,[w301,w394,w10,w153,w42]),(1,[w301,w422,w211,w153,w289])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_4 : b5_23_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_23_5 : List State := [(1,[w301,w491,w514,w211,w153]),(1,[w301,w509,w514,w10,w153]),(1,[w325,w240,w10,w153,w314]),(1,[w339,w203,w10,w462,w296]),(1,[w339,w203,w422,w138,w157]),(1,[w339,w203,w514,w10,w362]),(1,[w339,w422,w10,w362,w278]),(1,[w384,w203,w10,w134,w153]),(1,[w422,w10,w122,w362,w189]),(1,[w422,w211,w390,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_5 : b5_23_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_23_6 : List State := [(2,[w309,w122,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_23_6 : b5_23_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_24_0 : List State := [(0,[w90,w422,w10,w138,w153,w224]),(1,[w39,w203,w309,w433,w162]),(1,[w39,w240,w309,w173,w19]),(1,[w39,w309,w483,w153,w19]),(1,[w49,w301,w514,w211,w153]),(1,[w90,w203,w211,w462,w296]),(1,[w90,w203,w309,w448,w348]),(1,[w90,w203,w326,w153,w315]),(1,[w90,w203,w422,w309,w181]),(1,[w90,w214,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_0 : b5_24_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_24_1 : List State := [(1,[w90,w381,w211,w390,w153]),(1,[w90,w389,w211,w452,w153]),(1,[w90,w389,w222,w422,w162]),(1,[w90,w389,w309,w127,w462]),(1,[w90,w389,w309,w153,w42]),(1,[w90,w422,w153,w279,w413]),(1,[w90,w422,w153,w363,w412]),(1,[w90,w422,w211,w362,w278]),(1,[w90,w422,w309,w395,w153]),(1,[w90,w514,w522,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_1 : b5_24_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_24_2 : List State := [(1,[w203,w309,w96,w153,w112]),(1,[w203,w309,w96,w492,w153]),(1,[w203,w326,w492,w153,w19]),(1,[w203,w422,w10,w346,w362]),(1,[w203,w422,w309,w96,w162]),(1,[w203,w422,w309,w402,w42]),(1,[w240,w514,w10,w153,w362]),(1,[w240,w514,w309,w127,w153]),(1,[w301,w10,w144,w153,w42]),(1,[w301,w10,w346,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_2 : b5_24_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_24_3 : List State := [(1,[w301,w39,w235,w211,w153]),(1,[w301,w39,w240,w16,w153]),(1,[w301,w58,w90,w96,w153]),(1,[w301,w63,w422,w153,w279]),(1,[w301,w90,w10,w138,w502]),(1,[w301,w90,w10,w271,w278]),(1,[w301,w90,w10,w402,w507]),(1,[w301,w90,w10,w462,w191]),(1,[w301,w90,w193,w241,w153]),(1,[w301,w90,w203,w10,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_3 : b5_24_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_24_4 : List State := [(1,[w301,w90,w203,w433,w176]),(1,[w301,w90,w203,w532,w176]),(1,[w301,w90,w211,w153,w271]),(1,[w301,w90,w211,w448,w187]),(1,[w301,w90,w227,w10,w462]),(1,[w301,w90,w444,w211,w462]),(1,[w301,w90,w462,w42,w376]),(1,[w301,w96,w241,w428,w153]),(1,[w301,w203,w10,w445,w176]),(1,[w301,w203,w309,w96,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_4 : b5_24_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_24_5 : List State := [(1,[w339,w203,w309,w173,w19]),(1,[w339,w389,w422,w10,w362]),(1,[w422,w309,w96,w138,w153]),(1,[w422,w309,w347,w127,w153]),(1,[w422,w482,w309,w340,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_24_5 : b5_24_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_25_0 : List State := [(1,[w39,w339,w203,w502,w19]),(1,[w90,w10,w362,w278,w502]),(1,[w90,w10,w428,w362,w278]),(1,[w90,w203,w10,w502,w296]),(1,[w90,w203,w309,w115,w496]),(1,[w90,w203,w309,w431,w153]),(1,[w90,w240,w309,w153,w42]),(1,[w90,w309,w448,w127,w187]),(1,[w90,w339,w203,w10,w502]),(1,[w90,w389,w422,w211,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_0 : b5_25_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_25_1 : List State := [(1,[w90,w422,w390,w153,w279]),(1,[w90,w422,w482,w309,w488]),(1,[w203,w309,w448,w134,w153]),(1,[w203,w422,w309,w97,w153]),(1,[w203,w422,w390,w134,w153]),(1,[w211,w115,w134,w452,w153]),(1,[w240,w309,w153,w173,w19]),(1,[w301,w90,w10,w241,w462]),(1,[w301,w90,w10,w265,w456]),(1,[w301,w90,w96,w456,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_1 : b5_25_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_25_2 : List State := [(1,[w301,w90,w203,w10,w176]),(1,[w301,w90,w203,w462,w476]),(1,[w301,w90,w211,w462,w465]),(1,[w301,w90,w211,w462,w488]),(1,[w301,w90,w241,w115,w462]),(1,[w301,w90,w389,w10,w456]),(1,[w301,w90,w422,w153,w74]),(1,[w301,w90,w435,w211,w153]),(1,[w301,w90,w491,w211,w362]),(1,[w301,w203,w235,w239,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_2 : b5_25_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_25_3 : List State := [(1,[w301,w422,w514,w211,w362]),(1,[w301,w482,w40,w153,w42]),(1,[w301,w482,w514,w10,w362]),(1,[w301,w482,w514,w10,w488]),(1,[w301,w514,w522,w428,w153]),(1,[w309,w115,w134,w153,w462]),(1,[w309,w115,w134,w518,w153]),(1,[w309,w122,w452,w153,w19]),(1,[w318,w90,w203,w10,w162]),(1,[w325,w90,w491,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_3 : b5_25_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_25_4 : List State := [(1,[w339,w203,w309,w452,w153]),(1,[w339,w240,w422,w10,w362]),(1,[w384,w203,w392,w10,w153]),(1,[w389,w422,w10,w96,w362]),(2,[w301,w90,w483,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_25_4 : b5_25_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_26_0 : List State := [(1,[w28,w90,w10,w153,w362]),(1,[w28,w90,w309,w127,w153]),(1,[w39,w240,w309,w153,w314]),(1,[w90,w10,w138,w462,w296]),(1,[w90,w10,w309,w153,w507]),(1,[w90,w10,w309,w211,w462]),(1,[w90,w203,w390,w452,w153]),(1,[w90,w211,w390,w462]),(1,[w90,w211,w448,w138,w153]),(1,[w90,w309,w448,w127,w189])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_0 : b5_26_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_26_1 : List State := [(1,[w90,w384,w10,w153,w376]),(1,[w90,w386,w203,w10,w153]),(1,[w90,w422,w309,w510,w153]),(1,[w90,w514,w211,w390,w153]),(1,[w203,w309,w452,w153,w446]),(1,[w203,w422,w96,w153,w293]),(1,[w203,w422,w309,w134,w402]),(1,[w203,w491,w309,w122,w153]),(1,[w203,w491,w309,w153,w42]),(1,[w203,w514,w96,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_1 : b5_26_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_26_2 : List State := [(1,[w301,w10,w173,w19,w370]),(1,[w301,w10,w448,w519,w153]),(1,[w301,w10,w484,w517,w153]),(1,[w301,w10,w517,w452,w153]),(1,[w301,w39,w10,w162,w370]),(1,[w301,w39,w90,w390,w462]),(1,[w301,w39,w240,w532,w162]),(1,[w301,w90,w8,w153,w507]),(1,[w301,w90,w10,w502,w488]),(1,[w301,w90,w196,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_2 : b5_26_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_26_3 : List State := [(1,[w301,w90,w203,w10,w463]),(1,[w301,w90,w211,w134,w462]),(1,[w301,w90,w254,w10,w462]),(1,[w301,w90,w422,w241,w362]),(1,[w301,w90,w526,w211,w153]),(1,[w301,w203,w10,w96,w271]),(1,[w301,w203,w235,w10,w138]),(1,[w301,w203,w235,w153,w532]),(1,[w301,w240,w10,w515,w153]),(1,[w301,w428,w122,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_3 : b5_26_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_26_4 : List State := [(1,[w301,w482,w10,w462,w42]),(1,[w301,w482,w514,w96,w153]),(1,[w309,w115,w134,w153,w112]),(1,[w309,w122,w448,w127,w153]),(1,[w320,w90,w422,w153,w42]),(1,[w339,w491,w211,w153]),(1,[w360,w203,w10,w153,w42]),(1,[w514,w309,w115,w452,w153]),(2,[w422,w309,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_26_4 : b5_26_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_27_0 : List State := [(1,[w3,w301,w90,w203,w456]),(1,[w39,w90,w389,w309,w162]),(1,[w90,w10,w348,w257,w462]),(1,[w90,w193,w389,w309,w153]),(1,[w90,w203,w309,w128,w462]),(1,[w90,w203,w309,w452,w402]),(1,[w90,w203,w309,w496,w153]),(1,[w90,w203,w481,w309,w153]),(1,[w90,w309,w153,w278,w462]),(1,[w90,w309,w448,w153,w417])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_0 : b5_27_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_27_1 : List State := [(1,[w90,w339,w203,w10,w456]),(1,[w90,w381,w389,w211,w153]),(1,[w90,w422,w211,w362,w183]),(1,[w90,w422,w211,w362,w296]),(1,[w90,w482,w309,w462]),(1,[w203,w309,w153,w42,w100]),(1,[w203,w389,w235,w10,w153]),(1,[w203,w422,w309,w134,w462]),(1,[w203,w422,w309,w278,w446]),(1,[w240,w10,w309,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_1 : b5_27_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_27_2 : List State := [(1,[w301,w90,w10,w212,w462]),(1,[w301,w90,w193,w211,w362]),(1,[w301,w90,w203,w8,w462]),(1,[w301,w90,w210,w422,w153]),(1,[w301,w90,w211,w81,w19]),(1,[w301,w90,w211,w247,w462]),(1,[w301,w90,w279,w462,w19]),(1,[w301,w90,w422,w138,w154]),(1,[w301,w90,w422,w462,w489]),(1,[w301,w90,w428,w138,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_2 : b5_27_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_27_3 : List State := [(1,[w301,w90,w444,w211,w173]),(1,[w301,w96,w211,w428,w153]),(1,[w301,w203,w10,w176,w446]),(1,[w301,w203,w340,w428,w153]),(1,[w301,w203,w428,w462,w42]),(1,[w301,w240,w157,w173,w19]),(1,[w301,w320,w90,w10,w153]),(1,[w301,w339,w203,w462,w42]),(1,[w301,w422,w10,w144,w153]),(1,[w301,w448,w134,w153,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_3 : b5_27_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_27_4 : List State := [(1,[w301,w482,w96,w428,w153]),(1,[w301,w514,w241,w153]),(1,[w325,w90,w203,w462,w314]),(1,[w339,w203,w422,w340,w138]),(1,[w389,w422,w10,w362,w42]),(1,[w389,w422,w514,w211,w153]),(1,[w422,w10,w144,w153,w362]),(1,[w422,w309,w96,w153,w278]),(1,[w482,w514,w309,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_27_4 : b5_27_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_28_0 : List State := [(1,[w26,w240,w309,w153,w19]),(1,[w28,w301,w90,w153,w157]),(1,[w29,w301,w90,w10,w153]),(1,[w39,w240,w10,w309,w162]),(1,[w39,w240,w309,w531,w153]),(1,[w90,w193,w309,w153,w376]),(1,[w90,w203,w10,w153,w410]),(1,[w90,w203,w309,w42,w176]),(1,[w90,w203,w309,w127,w271]),(1,[w90,w203,w309,w153,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_0 : b5_28_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_28_1 : List State := [(1,[w90,w203,w309,w452,w462]),(1,[w90,w203,w340,w492,w153]),(1,[w90,w203,w389,w309,w462]),(1,[w90,w203,w396,w309,w402]),(1,[w90,w203,w424,w309,w153]),(1,[w90,w203,w491,w309,w162]),(1,[w90,w211,w390,w115,w462]),(1,[w90,w309,w153,w278,w112]),(1,[w90,w309,w390,w153,w462]),(1,[w90,w309,w452,w153,w187])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_1 : b5_28_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_28_2 : List State := [(1,[w90,w389,w10,w344,w452]),(1,[w90,w422,w211,w138,w183]),(1,[w90,w422,w211,w153,w363]),(1,[w90,w422,w211,w344,w362]),(1,[w121,w203,w422,w309,w153]),(1,[w203,w235,w10,w138,w153]),(1,[w203,w309,w96,w515,w153]),(1,[w203,w309,w153,w42,w111]),(1,[w203,w309,w340,w452,w153]),(1,[w203,w309,w448,w517,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_2 : b5_28_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_28_3 : List State := [(1,[w203,w514,w309,w153,w100]),(1,[w301,w10,w122,w138,w462]),(1,[w301,w10,w153,w42,w370]),(1,[w301,w67,w422,w211,w153]),(1,[w301,w90,w30,w115,w153]),(1,[w301,w90,w127,w462,w489]),(1,[w301,w90,w203,w309,w81]),(1,[w301,w90,w203,w363,w462]),(1,[w301,w90,w211,w223,w462]),(1,[w301,w90,w211,w462,w314])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_3 : b5_28_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_28_4 : List State := [(1,[w301,w90,w211,w462,w376]),(1,[w301,w90,w218,w10,w462]),(1,[w301,w90,w240,w422,w176]),(1,[w301,w90,w309,w456,w153]),(1,[w301,w90,w422,w483,w153]),(1,[w301,w90,w462,w488,w532]),(1,[w301,w110,w514,w211,w153]),(1,[w301,w133,w422,w211,w153]),(1,[w301,w203,w10,w144,w456]),(1,[w301,w203,w10,w462,w493])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_4 : b5_28_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_28_5 : List State := [(1,[w301,w203,w96,w462,w446]),(1,[w301,w203,w422,w10,w142]),(1,[w301,w235,w211,w153]),(1,[w301,w240,w10,w173,w314]),(1,[w304,w90,w422,w138,w153]),(1,[w325,w90,w389,w462,w19]),(1,[w339,w203,w309,w428,w153]),(1,[w339,w203,w422,w309,w138]),(1,[w339,w309,w115,w452,w153]),(1,[w422,w10,w344,w134,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_28_5 : b5_28_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_29_0 : List State := [(1,[w58,w90,w10,w153,w362]),(1,[w58,w90,w309,w127,w153]),(1,[w90,w10,w115,w256,w153]),(1,[w90,w10,w309,w278,w462]),(1,[w90,w203,w309,w40,w162]),(1,[w90,w203,w422,w309,w511]),(1,[w90,w203,w422,w462,w293]),(1,[w90,w244,w422,w309,w153]),(1,[w90,w309,w211,w448,w153]),(1,[w90,w309,w390,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_0 : b5_29_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_29_1 : List State := [(1,[w90,w309,w390,w492,w153]),(1,[w90,w384,w203,w10,w138]),(1,[w90,w384,w203,w153,w532]),(1,[w90,w389,w211,w462]),(1,[w90,w422,w10,w362,w283]),(1,[w90,w422,w153,w373,w296]),(1,[w90,w422,w309,w278,w187]),(1,[w90,w422,w309,w390,w153]),(1,[w90,w422,w390,w248,w153]),(1,[w203,w96,w428,w153,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_1 : b5_29_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_29_2 : List State := [(1,[w203,w309,w122,w153,w42]),(1,[w301,w39,w90,w153,w504]),(1,[w301,w40,w483,w153,w19]),(1,[w301,w90,w10,w353,w462]),(1,[w301,w90,w10,w462,w75]),(1,[w301,w90,w10,w502,w376]),(1,[w301,w90,w202,w10,w462]),(1,[w301,w90,w203,w10,w277]),(1,[w301,w90,w203,w14,w462]),(1,[w301,w90,w203,w309,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_2 : b5_29_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_29_3 : List State := [(1,[w301,w90,w211,w127,w502]),(1,[w301,w90,w240,w96,w462]),(1,[w301,w90,w414,w211,w153]),(1,[w301,w90,w422,w50,w241]),(1,[w301,w90,w422,w211,w164]),(1,[w301,w90,w422,w482,w176]),(1,[w301,w90,w482,w462,w532]),(1,[w301,w90,w490,w211,w153]),(1,[w301,w203,w10,w456,w519]),(1,[w301,w203,w10,w462,w450])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_3 : b5_29_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_29_4 : List State := [(1,[w301,w203,w428,w515,w462]),(1,[w301,w203,w514,w96,w138]),(1,[w301,w211,w462,w19,w446]),(1,[w301,w240,w10,w127,w176]),(1,[w301,w240,w514,w10,w402]),(1,[w301,w240,w514,w173,w19]),(1,[w301,w389,w10,w462,w446]),(1,[w301,w514,w211,w153,w112]),(1,[w309,w448,w517,w127,w153]),(1,[w325,w90,w389,w10,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_4 : b5_29_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_29_5 : List State := [(1,[w339,w203,w10,w362,w502]),(1,[w389,w422,w309,w153,w446]),(1,[w422,w309,w122,w348,w153]),(1,[w422,w309,w134,w153,w376]),(1,[w422,w309,w211,w153,w446]),(2,[w90,w211,w462,w296]),(2,[w301,w90,w30,w153]),(2,[w301,w90,w462,w373]),(2,[w301,w339,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_29_5 : b5_29_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_30_0 : List State := [(1,[w3,w301,w422,w144,w153]),(1,[w28,w301,w90,w10,w153]),(1,[w28,w301,w90,w10,w176]),(1,[w90,w10,w309,w390,w462]),(1,[w90,w193,w203,w309,w278]),(1,[w90,w203,w153,w42,w293]),(1,[w90,w203,w309,w153,w119]),(1,[w90,w203,w309,w344,w452]),(1,[w90,w203,w309,w428,w402]),(1,[w90,w203,w422,w309,w52])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_0 : b5_30_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_30_1 : List State := [(1,[w90,w203,w462,w532,w296]),(1,[w90,w309,w115,w128,w462]),(1,[w90,w309,w115,w452,w402]),(1,[w90,w309,w115,w496,w153]),(1,[w90,w389,w422,w211,w162]),(1,[w90,w389,w422,w428,w362]),(1,[w90,w422,w153,w278,w293]),(1,[w90,w422,w309,w278,w189]),(1,[w90,w482,w309,w153,w462]),(1,[w203,w389,w514,w96,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_1 : b5_30_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_30_2 : List State := [(1,[w203,w422,w309,w42,w162]),(1,[w203,w422,w514,w390,w153]),(1,[w203,w482,w514,w309,w153]),(1,[w203,w514,w309,w122,w153]),(1,[w240,w309,w153,w19,w42]),(1,[w240,w422,w309,w340,w153]),(1,[w301,w10,w122,w452,w478]),(1,[w301,w10,w211,w462,w446]),(1,[w301,w10,w448,w134,w402]),(1,[w301,w10,w518,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_2 : b5_30_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_30_3 : List State := [(1,[w301,w58,w90,w10,w138]),(1,[w301,w58,w90,w153,w532]),(1,[w301,w63,w10,w278,w462]),(1,[w301,w63,w203,w10,w462]),(1,[w301,w90,w4,w211,w462]),(1,[w301,w90,w10,w211,w502]),(1,[w301,w90,w10,w257,w478]),(1,[w301,w90,w10,w462,w524]),(1,[w301,w90,w203,w81,w465]),(1,[w301,w90,w203,w176,w476])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_3 : b5_30_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_30_4 : List State := [(1,[w301,w90,w203,w390,w462]),(1,[w301,w90,w209,w10,w462]),(1,[w301,w90,w211,w153,w69]),(1,[w301,w90,w240,w10,w502]),(1,[w301,w90,w390,w462]),(1,[w301,w90,w422,w153,w378]),(1,[w301,w90,w422,w211,w158]),(1,[w301,w107,w422,w211,w153]),(1,[w301,w203,w96,w428,w138]),(1,[w301,w203,w235,w10,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_4 : b5_30_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_30_5 : List State := [(1,[w301,w203,w514,w147,w153]),(1,[w301,w240,w10,w462,w446]),(1,[w301,w240,w422,w157,w183]),(1,[w301,w275,w10,w153,w42]),(1,[w301,w339,w203,w10,w271]),(1,[w301,w422,w10,w519,w153]),(1,[w301,w482,w10,w278,w42]),(1,[w309,w448,w127,w153,w42]),(1,[w339,w203,w422,w153,w327]),(1,[w339,w203,w514,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_5 : b5_30_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_30_6 : List State := [(1,[w339,w422,w211,w362]),(1,[w422,w211,w138,w153,w446]),(1,[w422,w309,w96,w211,w153]),(1,[w422,w309,w116,w134,w153]),(2,[w482,w309,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_30_6 : b5_30_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_31_0 : List State := [(1,[w39,w90,w203,w309,w160]),(1,[w39,w90,w309,w153,w507]),(1,[w39,w90,w309,w211,w462]),(1,[w90,w203,w10,w153,w192]),(1,[w90,w203,w309,w173,w462]),(1,[w90,w309,w115,w127,w271]),(1,[w90,w309,w115,w452,w462]),(1,[w90,w389,w10,w362,w462]),(1,[w90,w389,w211,w462,w19]),(1,[w90,w389,w514,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_0 : b5_31_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_31_1 : List State := [(1,[w90,w422,w211,w265,w153]),(1,[w90,w422,w309,w153,w413]),(1,[w90,w422,w390,w153,w293]),(1,[w90,w482,w309,w153,w112]),(1,[w90,w482,w309,w492,w153]),(1,[w193,w203,w309,w134,w153]),(1,[w203,w309,w340,w428,w153]),(1,[w203,w389,w96,w428,w153]),(1,[w203,w422,w10,w346,w138]),(1,[w203,w491,w309,w96,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_1 : b5_31_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_31_2 : List State := [(1,[w301,w10,w122,w153,w87]),(1,[w301,w10,w448,w134,w462]),(1,[w301,w39,w240,w309,w162]),(1,[w301,w90,w96,w241,w462]),(1,[w301,w90,w203,w422,w176]),(1,[w301,w90,w211,w81,w153]),(1,[w301,w90,w211,w483,w462]),(1,[w301,w90,w230,w10,w462]),(1,[w301,w90,w422,w153,w369]),(1,[w301,w90,w422,w383,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_2 : b5_31_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_31_3 : List State := [(1,[w301,w90,w509,w10,w502]),(1,[w301,w110,w203,w40,w162]),(1,[w301,w203,w309,w462,w446]),(1,[w301,w240,w10,w402,w42]),(1,[w301,w339,w422,w153,w373]),(1,[w389,w422,w10,w122,w278]),(1,[w422,w10,w309,w144,w153]),(1,[w422,w122,w127,w153,w293]),(2,[w203,w235,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_31_3 : b5_31_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_32_0 : List State := [(1,[w39,w339,w203,w491,w162]),(1,[w90,w202,w422,w309,w153]),(1,[w90,w203,w309,w153,w503]),(1,[w90,w203,w309,w173,w20]),(1,[w90,w203,w389,w462,w42]),(1,[w90,w203,w491,w390,w153]),(1,[w90,w240,w514,w309,w153]),(1,[w90,w381,w389,w10,w362]),(1,[w90,w389,w10,w153,w327]),(1,[w90,w389,w10,w362,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_32_0 : b5_32_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_32_1 : List State := [(1,[w90,w389,w422,w211,w412]),(1,[w90,w422,w138,w153,w279]),(1,[w90,w422,w153,w362,w373]),(1,[w90,w422,w211,w362,w187]),(1,[w90,w422,w309,w153,w191]),(1,[w90,w422,w326,w390,w153]),(1,[w90,w422,w362,w363,w278]),(1,[w203,w326,w340,w153,w19]),(1,[w203,w422,w10,w138,w357]),(1,[w203,w422,w10,w362,w289])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_32_1 : b5_32_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_32_2 : List State := [(1,[w203,w422,w309,w123,w153]),(1,[w301,w58,w10,w134,w153]),(1,[w301,w90,w10,w477,w189]),(1,[w301,w90,w194,w211,w153]),(1,[w301,w90,w203,w502,w532]),(1,[w301,w90,w211,w115,w477]),(1,[w301,w90,w211,w258,w462]),(1,[w301,w90,w214,w10,w462]),(1,[w301,w90,w278,w462,w42]),(1,[w301,w90,w389,w462,w465])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_32_2 : b5_32_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_32_3 : List State := [(1,[w301,w90,w422,w153,w489]),(1,[w301,w90,w422,w211,w151]),(1,[w301,w90,w422,w362,w279]),(1,[w301,w203,w10,w50,w515]),(1,[w301,w203,w10,w271,w446]),(1,[w301,w240,w10,w367,w19]),(1,[w301,w339,w10,w462,w488]),(1,[w301,w389,w514,w428,w153]),(1,[w301,w422,w10,w357,w153]),(1,[w301,w482,w514,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_32_3 : b5_32_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_32_4 : List State := [(1,[w301,w482,w514,w153,w532]),(1,[w301,w514,w96,w153,w376]),(1,[w339,w203,w10,w138,w456]),(1,[w339,w203,w309,w462,w19]),(1,[w339,w203,w422,w309,w278]),(1,[w389,w422,w514,w10,w362]),(1,[w482,w10,w153,w362,w42]),(1,[w482,w309,w127,w153,w42]),(2,[w309,w448,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_32_4 : b5_32_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_33_0 : List State := [(1,[w63,w422,w10,w362,w278]),(1,[w90,w10,w452,w362,w278]),(1,[w90,w193,w309,w138,w153]),(1,[w90,w203,w10,w271,w410]),(1,[w90,w203,w10,w309,w81]),(1,[w90,w203,w309,w153,w185]),(1,[w90,w203,w389,w10,w408]),(1,[w90,w203,w422,w278,w293]),(1,[w90,w384,w203,w10,w278]),(1,[w90,w389,w10,w448,w257])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_0 : b5_33_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_33_1 : List State := [(1,[w90,w389,w422,w173,w314]),(1,[w90,w394,w422,w10,w362]),(1,[w90,w422,w211,w138,w187]),(1,[w90,w422,w211,w362,w189]),(1,[w90,w422,w211,w462,w296]),(1,[w90,w422,w390,w153,w362]),(1,[w203,w309,w96,w448,w153]),(1,[w203,w309,w134,w153,w462]),(1,[w203,w309,w134,w518,w153]),(1,[w203,w309,w492,w122,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_1 : b5_33_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_33_2 : List State := [(1,[w203,w309,w492,w153,w42]),(1,[w203,w422,w10,w138,w289]),(1,[w203,w422,w309,w173,w42]),(1,[w203,w422,w309,w351,w153]),(1,[w203,w422,w340,w153,w315]),(1,[w203,w491,w514,w309,w153]),(1,[w301,w10,w96,w456,w153]),(1,[w301,w39,w90,w211,w271]),(1,[w301,w90,w10,w173,w507]),(1,[w301,w90,w10,w278,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_2 : b5_33_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_33_3 : List State := [(1,[w301,w90,w153,w504]),(1,[w301,w90,w203,w10,w502]),(1,[w301,w90,w203,w71,w462]),(1,[w301,w90,w203,w153,w504]),(1,[w301,w90,w422,w153,w190]),(1,[w301,w90,w422,w390,w402]),(1,[w301,w90,w483,w153,w462]),(1,[w301,w115,w134,w157,w462]),(1,[w301,w203,w10,w153,w150]),(1,[w301,w203,w514,w96,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_3 : b5_33_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_33_4 : List State := [(1,[w301,w203,w514,w173,w433]),(1,[w301,w235,w211,w115,w153]),(1,[w301,w240,w40,w173,w19]),(1,[w301,w240,w514,w10,w173]),(1,[w301,w240,w514,w428,w153]),(1,[w301,w309,w122,w452,w153]),(1,[w301,w338,w422,w211,w153]),(1,[w301,w422,w10,w32,w153]),(1,[w301,w514,w241,w127,w153]),(1,[w318,w90,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_4 : b5_33_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_33_5 : List State := [(1,[w422,w309,w115,w134,w187]),(2,[w90,w389,w309,w462]),(2,[w301,w90,w61,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_33_5 : b5_33_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_34_0 : List State := [(1,[w3,w301,w90,w138,w462]),(1,[w28,w301,w90,w309,w153]),(1,[w39,w90,w203,w313,w153]),(1,[w39,w90,w309,w278,w462]),(1,[w39,w90,w390,w153,w315]),(1,[w39,w240,w153,w19,w293]),(1,[w39,w309,w144,w153,w19]),(1,[w39,w509,w10,w153,w314]),(1,[w90,w193,w240,w309,w153]),(1,[w90,w203,w10,w309,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_0 : b5_34_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_34_1 : List State := [(1,[w90,w203,w252,w309,w153]),(1,[w90,w203,w309,w153,w327]),(1,[w90,w203,w309,w428,w173]),(1,[w90,w203,w422,w153,w293]),(1,[w90,w203,w422,w264,w153]),(1,[w90,w203,w492,w153,w293]),(1,[w90,w309,w211,w115,w462]),(1,[w90,w309,w448,w128,w153]),(1,[w90,w384,w10,w153,w278]),(1,[w90,w389,w10,w448,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_1 : b5_34_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_34_2 : List State := [(1,[w90,w389,w422,w278,w279]),(1,[w90,w422,w153,w363,w376]),(1,[w90,w422,w211,w138,w189]),(1,[w146,w203,w309,w153,w42]),(1,[w193,w309,w115,w134,w153]),(1,[w203,w10,w340,w492,w153]),(1,[w203,w235,w10,w153,w296]),(1,[w203,w309,w134,w153,w112]),(1,[w203,w422,w309,w153,w419]),(1,[w203,w422,w309,w153,w493])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_2 : b5_34_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_34_3 : List State := [(1,[w203,w491,w10,w153,w327]),(1,[w301,w10,w122,w153,w507]),(1,[w301,w10,w122,w247,w452]),(1,[w301,w22,w90,w211,w462]),(1,[w301,w58,w90,w10,w278]),(1,[w301,w90,w10,w462,w379]),(1,[w301,w90,w115,w462,w489]),(1,[w301,w90,w203,w40,w475]),(1,[w301,w90,w211,w348,w462]),(1,[w301,w90,w211,w452,w189])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_3 : b5_34_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_34_4 : List State := [(1,[w301,w90,w422,w211,w178]),(1,[w301,w90,w422,w390,w462]),(1,[w301,w90,w462,w532,w376]),(1,[w301,w90,w483,w153,w112]),(1,[w301,w90,w514,w483,w153]),(1,[w301,w102,w422,w211,w153]),(1,[w301,w203,w96,w428,w278]),(1,[w301,w203,w173,w100,w20]),(1,[w301,w203,w514,w153,w111]),(1,[w301,w230,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_4 : b5_34_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_34_5 : List State := [(1,[w301,w240,w10,w134,w462]),(1,[w301,w339,w422,w395,w153]),(1,[w301,w514,w10,w456,w153]),(1,[w339,w10,w115,w452,w362]),(1,[w422,w10,w144,w265,w153]),(1,[w422,w309,w96,w390,w153]),(1,[w422,w309,w134,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_34_5 : b5_34_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_35_0 : List State := [(1,[w9,w301,w90,w203,w462]),(1,[w90,w203,w10,w362,w271]),(1,[w90,w203,w10,w390,w462]),(1,[w90,w203,w309,w183,w462]),(1,[w90,w203,w309,w430,w153]),(1,[w90,w203,w389,w10,w271]),(1,[w90,w203,w447,w309,w153]),(1,[w90,w309,w138,w153,w462]),(1,[w90,w309,w448,w452,w153]),(1,[w90,w339,w491,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_0 : b5_35_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_35_1 : List State := [(1,[w90,w389,w10,w462,w216]),(1,[w90,w389,w422,w153,w279]),(1,[w90,w422,w211,w138,w191]),(1,[w90,w422,w241,w153,w296]),(1,[w203,w422,w309,w153,w450]),(1,[w203,w422,w309,w340,w402]),(1,[w203,w514,w309,w96,w153]),(1,[w301,w10,w448,w134,w477]),(1,[w301,w10,w517,w456,w153]),(1,[w301,w90,w10,w362,w507])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_1 : b5_35_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_35_2 : List State := [(1,[w301,w90,w10,w462,w370]),(1,[w301,w90,w104,w10,w153]),(1,[w301,w90,w203,w10,w456]),(1,[w301,w90,w203,w43,w176]),(1,[w301,w90,w203,w157,w271]),(1,[w301,w90,w206,w422,w138]),(1,[w301,w90,w211,w462,w373]),(1,[w301,w90,w211,w462,w475]),(1,[w301,w90,w278,w279,w462]),(1,[w301,w90,w384,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_2 : b5_35_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_35_3 : List State := [(1,[w301,w90,w514,w211,w402]),(1,[w301,w94,w203,w10,w462]),(1,[w301,w203,w10,w340,w462]),(1,[w301,w203,w235,w153,w157]),(1,[w301,w235,w422,w211,w153]),(1,[w301,w339,w10,w462,w376]),(1,[w301,w394,w514,w10,w153]),(1,[w302,w90,w422,w211,w153]),(1,[w325,w90,w203,w309,w462]),(1,[w325,w90,w389,w422,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_3 : b5_35_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_35_4 : List State := [(1,[w329,w203,w10,w153,w42]),(1,[w339,w203,w10,w462,w502]),(1,[w339,w389,w422,w10,w278]),(1,[w339,w422,w309,w153,w376]),(1,[w422,w10,w122,w348,w362]),(2,[w58,w90,w309,w153]),(2,[w301,w211,w462,w446]),(2,[w301,w240,w10,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_35_4 : b5_35_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_36_0 : List State := [(1,[w28,w301,w90,w422,w176]),(1,[w39,w203,w309,w462,w433]),(1,[w90,w193,w309,w153,w278]),(1,[w90,w203,w10,w138,w271]),(1,[w90,w203,w10,w290,w296]),(1,[w90,w203,w309,w452,w478]),(1,[w90,w203,w309,w517,w153]),(1,[w90,w203,w444,w309,w462]),(1,[w90,w211,w115,w344,w462]),(1,[w90,w309,w138,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_0 : b5_36_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_36_1 : List State := [(1,[w90,w309,w448,w153,w376]),(1,[w90,w360,w422,w211,w153]),(1,[w90,w389,w422,w362,w363]),(1,[w90,w422,w138,w153,w224]),(1,[w90,w422,w309,w247,w278]),(1,[w90,w422,w390,w153,w314]),(1,[w90,w422,w390,w153,w376]),(1,[w90,w422,w482,w309,w278]),(1,[w203,w309,w428,w122,w153]),(1,[w203,w309,w428,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_1 : b5_36_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_36_2 : List State := [(1,[w203,w422,w134,w153,w293]),(1,[w203,w422,w309,w153,w288]),(1,[w203,w422,w309,w340,w462]),(1,[w301,w10,w241,w173,w19]),(1,[w301,w90,w10,w138,w507]),(1,[w301,w90,w10,w283,w462]),(1,[w301,w90,w10,w485,w478]),(1,[w301,w90,w153,w532,w507]),(1,[w301,w90,w203,w10,w471]),(1,[w301,w90,w203,w502,w503])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_2 : b5_36_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_36_3 : List State := [(1,[w301,w90,w211,w19,w469]),(1,[w301,w90,w241,w462,w19]),(1,[w301,w90,w268,w153,w279]),(1,[w301,w90,w422,w219,w153]),(1,[w301,w90,w428,w278,w462]),(1,[w301,w90,w514,w211,w462]),(1,[w301,w203,w10,w462,w454]),(1,[w301,w203,w96,w173,w100]),(1,[w301,w422,w211,w402,w446]),(1,[w301,w422,w309,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_3 : b5_36_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_36_4 : List State := [(1,[w301,w448,w134,w153,w157]),(1,[w301,w482,w514,w10,w278]),(1,[w309,w115,w452,w153,w42]),(1,[w309,w340,w115,w452,w153]),(1,[w339,w193,w203,w10,w362]),(1,[w339,w203,w309,w462]),(1,[w339,w203,w491,w10,w402]),(1,[w339,w203,w491,w173,w19]),(1,[w339,w422,w10,w247,w257]),(1,[w389,w422,w10,w96,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_4 : b5_36_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_36_5 : List State := [(1,[w389,w422,w10,w134,w362]),(1,[w422,w309,w138,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_36_5 : b5_36_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_37_0 : List State := [(1,[w28,w90,w309,w153]),(1,[w49,w301,w203,w10,w176]),(1,[w90,w10,w153,w362,w507]),(1,[w90,w193,w203,w309,w153]),(1,[w90,w203,w153,w363,w42]),(1,[w90,w203,w309,w153,w87]),(1,[w90,w203,w428,w153,w293]),(1,[w90,w203,w435,w309,w153]),(1,[w90,w203,w491,w309,w362]),(1,[w90,w309,w127,w153,w507])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_0 : b5_37_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_37_1 : List State := [(1,[w90,w309,w211,w173,w19]),(1,[w90,w309,w278,w462,w19]),(1,[w90,w309,w428,w483,w153]),(1,[w90,w384,w10,w211,w153]),(1,[w90,w384,w240,w10,w153]),(1,[w90,w389,w211,w127,w462]),(1,[w90,w389,w422,w157,w362]),(1,[w90,w389,w422,w367,w19]),(1,[w90,w422,w309,w153,w75]),(1,[w90,w422,w362,w278,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_1 : b5_37_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_37_2 : List State := [(1,[w90,w422,w390,w153,w363]),(1,[w203,w96,w428,w138,w153]),(1,[w203,w309,w96,w462]),(1,[w301,w10,w122,w278,w462]),(1,[w301,w10,w456,w519,w153]),(1,[w301,w90,w61,w115,w153]),(1,[w301,w90,w157,w278,w462]),(1,[w301,w90,w203,w10,w168]),(1,[w301,w90,w203,w10,w272]),(1,[w301,w90,w203,w211,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_2 : b5_37_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_37_3 : List State := [(1,[w301,w90,w203,w309,w502]),(1,[w301,w90,w211,w271]),(1,[w301,w90,w390,w115,w462]),(1,[w301,w90,w422,w153,w504]),(1,[w301,w90,w422,w211,w171]),(1,[w301,w90,w482,w428,w462]),(1,[w301,w95,w422,w211,w153]),(1,[w301,w110,w203,w444,w162]),(1,[w301,w193,w235,w211,w153]),(1,[w301,w203,w10,w134,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_3 : b5_37_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_37_4 : List State := [(1,[w301,w203,w153,w111,w43]),(1,[w301,w203,w235,w10,w153]),(1,[w301,w240,w10,w42,w162]),(1,[w301,w491,w526,w211,w153]),(1,[w301,w509,w526,w10,w153]),(1,[w301,w514,w96,w138,w153]),(1,[w329,w203,w422,w10,w183]),(1,[w339,w203,w491,w10,w462]),(1,[w339,w203,w526,w10,w362]),(1,[w389,w422,w10,w278,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_4 : b5_37_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_37_5 : List State := [(1,[w422,w122,w127,w153,w363]),(1,[w422,w211,w153,w446,w296]),(1,[w422,w309,w115,w350,w153]),(1,[w422,w309,w122,w144,w153]),(1,[w422,w309,w134,w153,w278]),(1,[w422,w309,w153,w278,w446]),(2,[w301,w90,w211,w81]),(2,[w301,w90,w279,w462]),(2,[w482,w514,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_37_5 : b5_37_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_38_0 : List State := [(0,[w39,w422,w211,w138,w183,w19]),(1,[w39,w240,w309,w153,w42]),(1,[w39,w339,w203,w10,w502]),(1,[w67,w203,w422,w309,w153]),(1,[w90,w10,w138,w353,w462]),(1,[w90,w10,w462,w376,w296]),(1,[w90,w193,w211,w153,w362]),(1,[w90,w203,w309,w157,w462]),(1,[w90,w203,w309,w492,w278]),(1,[w90,w203,w426,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_0 : b5_38_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_38_1 : List State := [(1,[w90,w203,w526,w309,w153]),(1,[w90,w309,w127,w153,w89]),(1,[w90,w309,w211,w452,w153]),(1,[w90,w309,w390,w448,w153]),(1,[w90,w309,w448,w349,w153]),(1,[w90,w384,w203,w153,w157]),(1,[w90,w389,w10,w211,w462]),(1,[w90,w389,w10,w247,w452]),(1,[w90,w422,w138,w153,w293]),(1,[w90,w422,w390,w349,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_1 : b5_38_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_38_2 : List State := [(1,[w133,w203,w422,w309,w153]),(1,[w203,w309,w96,w115,w462]),(1,[w203,w340,w492,w153,w19]),(1,[w240,w514,w10,w153,w296]),(1,[w301,w10,w122,w518,w153]),(1,[w301,w39,w240,w162,w163]),(1,[w301,w90,w10,w153,w168]),(1,[w301,w90,w10,w412,w462]),(1,[w301,w90,w127,w153,w504]),(1,[w301,w90,w203,w10,w84])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_2 : b5_38_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_38_3 : List State := [(1,[w301,w90,w203,w10,w459]),(1,[w301,w90,w203,w10,w467]),(1,[w301,w90,w203,w42,w476]),(1,[w301,w90,w203,w174,w475]),(1,[w301,w90,w203,w462,w224]),(1,[w301,w90,w203,w462,w521]),(1,[w301,w90,w211,w462,w100]),(1,[w301,w90,w422,w276,w153]),(1,[w301,w104,w10,w153,w42]),(1,[w301,w203,w10,w456,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_3 : b5_38_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_38_4 : List State := [(1,[w301,w240,w10,w153,w31]),(1,[w301,w240,w514,w10,w162]),(1,[w301,w339,w203,w462,w532]),(1,[w301,w422,w153,w279,w446]),(1,[w301,w491,w211,w153,w446]),(1,[w301,w514,w211,w241,w153]),(1,[w301,w514,w211,w448,w153]),(1,[w309,w96,w115,w452,w153]),(1,[w339,w203,w309,w127,w462]),(1,[w339,w203,w309,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_4 : b5_38_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_38_5 : List State := [(1,[w360,w203,w514,w10,w153]),(1,[w422,w309,w123,w127,w153]),(1,[w422,w309,w390,w153,w446]),(1,[w482,w309,w115,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_38_5 : b5_38_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_39_0 : List State := [(1,[w26,w301,w90,w211,w462]),(1,[w39,w90,w309,w211,w162]),(1,[w39,w203,w309,w511,w19]),(1,[w90,w10,w448,w348,w189]),(1,[w90,w193,w309,w211,w153]),(1,[w90,w203,w10,w387,w153]),(1,[w90,w203,w309,w153,w136]),(1,[w90,w203,w309,w173,w162]),(1,[w90,w203,w309,w428,w162]),(1,[w90,w203,w444,w309,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_0 : b5_39_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_39_1 : List State := [(1,[w90,w211,w153,w462,w296]),(1,[w90,w211,w390,w462,w19]),(1,[w90,w309,w115,w452,w478]),(1,[w90,w339,w422,w211,w362]),(1,[w90,w389,w422,w153,w224]),(1,[w90,w389,w422,w211,w362]),(1,[w203,w389,w391,w10,w153]),(1,[w203,w422,w309,w122,w278]),(1,[w298,w90,w203,w309,w462]),(1,[w301,w10,w96,w241,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_1 : b5_39_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_39_2 : List State := [(1,[w301,w10,w122,w452,w362]),(1,[w301,w39,w482,w514,w162]),(1,[w301,w58,w90,w153,w157]),(1,[w301,w90,w10,w73,w462]),(1,[w301,w90,w203,w309,w456]),(1,[w301,w90,w203,w492,w502]),(1,[w301,w90,w211,w115,w271]),(1,[w301,w90,w211,w433,w162]),(1,[w301,w90,w211,w462,w296]),(1,[w301,w90,w240,w462,w465])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_2 : b5_39_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_39_3 : List State := [(1,[w301,w90,w422,w402,w373]),(1,[w301,w90,w491,w153,w373]),(1,[w301,w203,w526,w428,w153]),(1,[w301,w339,w422,w390,w153]),(1,[w301,w339,w482,w10,w462]),(1,[w301,w422,w514,w153,w373]),(1,[w301,w482,w153,w42,w20]),(1,[w301,w514,w483,w115,w153]),(1,[w309,w428,w115,w134,w153]),(1,[w329,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_3 : b5_39_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_39_4 : List State := [(1,[w337,w203,w422,w10,w278]),(1,[w339,w482,w10,w115,w452]),(1,[w339,w491,w211,w153,w19]),(1,[w422,w309,w345,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_39_4 : b5_39_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_40_0 : List State := [(1,[w28,w90,w10,w153,w296]),(1,[w39,w90,w203,w309,w271]),(1,[w90,w203,w309,w153,w507]),(1,[w90,w203,w309,w153,w520]),(1,[w90,w203,w309,w211,w462]),(1,[w90,w203,w309,w243,w153]),(1,[w90,w203,w309,w429,w153]),(1,[w90,w203,w309,w449,w153]),(1,[w90,w203,w309,w462,w20]),(1,[w90,w203,w309,w462,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_0 : b5_40_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_40_1 : List State := [(1,[w90,w203,w422,w153,w363]),(1,[w90,w203,w422,w309,w152]),(1,[w90,w203,w492,w153,w363]),(1,[w90,w203,w514,w153,w293]),(1,[w90,w254,w422,w309,w153]),(1,[w90,w309,w115,w153,w87]),(1,[w90,w309,w127,w278,w462]),(1,[w90,w309,w153,w462,w488]),(1,[w90,w309,w247,w448,w153]),(1,[w90,w384,w203,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_1 : b5_40_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_40_2 : List State := [(1,[w90,w389,w491,w10,w362]),(1,[w90,w422,w10,w353,w265]),(1,[w90,w422,w10,w353,w362]),(1,[w90,w422,w522,w309,w153]),(1,[w90,w482,w309,w448,w153]),(1,[w193,w203,w309,w340,w153]),(1,[w203,w309,w153,w42,w433]),(1,[w203,w422,w10,w350,w362]),(1,[w203,w422,w309,w153,w415]),(1,[w301,w58,w90,w10,w81])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_2 : b5_40_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_40_3 : List State := [(1,[w301,w90,w40,w211,w462]),(1,[w301,w90,w198,w10,w462]),(1,[w301,w90,w203,w10,w62]),(1,[w301,w90,w203,w462,w293]),(1,[w301,w90,w211,w462,w42]),(1,[w301,w90,w211,w462,w469]),(1,[w301,w90,w220,w10,w462]),(1,[w301,w90,w451,w211,w153]),(1,[w301,w203,w422,w514,w176]),(1,[w301,w203,w462,w42,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_3 : b5_40_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_40_4 : List State := [(1,[w301,w235,w10,w153,w376]),(1,[w301,w240,w10,w173,w42]),(1,[w301,w482,w153,w42,w43]),(1,[w301,w482,w309,w153,w42]),(1,[w301,w514,w96,w153,w278]),(1,[w301,w514,w522,w96,w153]),(1,[w320,w39,w90,w10,w153]),(1,[w320,w90,w10,w153]),(1,[w339,w203,w10,w153,w502]),(1,[w339,w203,w10,w243,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_4 : b5_40_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_40_5 : List State := [(1,[w339,w203,w491,w10,w173]),(1,[w339,w203,w491,w428,w153]),(1,[w339,w422,w309,w138,w153]),(1,[w339,w482,w10,w448,w127]),(1,[w339,w491,w482,w10,w153]),(1,[w422,w10,w96,w362,w278]),(1,[w422,w482,w309,w153,w446]),(1,[w482,w309,w40,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_40_5 : b5_40_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_41_0 : List State := [(1,[w1,w301,w90,w211,w462]),(1,[w3,w301,w90,w203,w462]),(1,[w10,w448,w134,w153,w362]),(1,[w26,w312,w90,w10,w153]),(1,[w39,w203,w340,w492,w153]),(1,[w39,w240,w10,w162,w296]),(1,[w90,w10,w362,w278,w462]),(1,[w90,w10,w452,w362,w187]),(1,[w90,w203,w309,w153,w89]),(1,[w90,w203,w319,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_0 : b5_41_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_41_1 : List State := [(1,[w90,w203,w414,w309,w153]),(1,[w90,w203,w422,w309,w164]),(1,[w90,w203,w490,w309,w153]),(1,[w90,w309,w211,w428,w153]),(1,[w90,w309,w448,w138,w153]),(1,[w90,w309,w456,w153]),(1,[w90,w381,w203,w390,w153]),(1,[w90,w389,w10,w278,w462]),(1,[w90,w389,w422,w153,w293]),(1,[w90,w389,w422,w428,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_1 : b5_41_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_41_2 : List State := [(1,[w90,w491,w10,w362,w278]),(1,[w146,w203,w514,w309,w153]),(1,[w203,w309,w96,w173,w19]),(1,[w203,w309,w153,w42,w445]),(1,[w203,w309,w340,w153,w42]),(1,[w203,w422,w309,w462,w42]),(1,[w203,w514,w309,w153,w433]),(1,[w240,w10,w309,w153,w42]),(1,[w301,w48,w90,w203,w422]),(1,[w301,w55,w90,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_2 : b5_41_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_41_3 : List State := [(1,[w301,w58,w90,w10,w153]),(1,[w301,w90,w10,w462,w507]),(1,[w301,w90,w138,w462,w465]),(1,[w301,w90,w193,w153,w373]),(1,[w301,w90,w203,w51,w462]),(1,[w301,w90,w203,w397,w422]),(1,[w301,w90,w203,w445,w176]),(1,[w301,w90,w211,w52,w112]),(1,[w301,w90,w211,w425,w153]),(1,[w301,w90,w422,w211,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_3 : b5_41_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_41_4 : List State := [(1,[w301,w193,w10,w144,w153]),(1,[w301,w203,w235,w309,w153]),(1,[w301,w339,w514,w211,w153]),(1,[w301,w422,w30,w153,w42]),(1,[w301,w482,w514,w153,w157]),(1,[w312,w90,w203,w10,w462]),(1,[w320,w90,w10,w153,w19]),(1,[w339,w203,w422,w492,w153]),(1,[w339,w309,w115,w127,w462]),(1,[w422,w10,w144,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_4 : b5_41_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_41_5 : List State := [(1,[w422,w514,w10,w362,w278]),(2,[w301,w90,w241,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_41_5 : b5_41_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_42_0 : List State := [(1,[w28,w301,w90,w10,w168]),(1,[w39,w203,w361,w153,w19]),(1,[w39,w240,w309,w153,w315]),(1,[w39,w482,w309,w19,w162]),(1,[w63,w203,w422,w309,w278]),(1,[w90,w10,w309,w462,w488]),(1,[w90,w10,w362,w278,w112]),(1,[w90,w193,w203,w387,w153]),(1,[w90,w198,w422,w309,w153]),(1,[w90,w203,w4,w309,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_0 : b5_42_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_42_1 : List State := [(1,[w90,w203,w309,w153,w124]),(1,[w90,w203,w422,w309,w158]),(1,[w90,w220,w422,w309,w153]),(1,[w90,w240,w422,w153,w293]),(1,[w90,w389,w10,w278,w112]),(1,[w90,w389,w422,w10,w364]),(1,[w90,w422,w153,w362,w413]),(1,[w90,w422,w153,w363,w278]),(1,[w90,w422,w211,w390,w153]),(1,[w90,w422,w309,w138,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_1 : b5_42_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_42_2 : List State := [(1,[w90,w422,w309,w153,w379]),(1,[w193,w309,w122,w127,w153]),(1,[w203,w309,w96,w452,w153]),(1,[w203,w422,w134,w153,w363]),(1,[w203,w422,w309,w153,w454]),(1,[w203,w491,w10,w340,w153]),(1,[w203,w491,w309,w134,w153]),(1,[w301,w90,w10,w462,w377]),(1,[w301,w90,w10,w499,w153]),(1,[w301,w90,w203,w10,w179])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_2 : b5_42_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_42_3 : List State := [(1,[w301,w90,w203,w10,w368]),(1,[w301,w90,w203,w10,w410]),(1,[w301,w90,w203,w10,w468]),(1,[w301,w90,w203,w40,w176]),(1,[w301,w90,w203,w462,w465]),(1,[w301,w90,w241,w127,w462]),(1,[w301,w90,w462,w465,w489]),(1,[w301,w90,w462,w488,w489]),(1,[w301,w92,w203,w10,w462]),(1,[w301,w203,w10,w452,w119])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_3 : b5_42_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_42_4 : List State := [(1,[w301,w203,w235,w197,w153]),(1,[w301,w240,w10,w362,w42]),(1,[w301,w240,w173,w19,w532]),(1,[w301,w240,w514,w211,w153]),(1,[w301,w275,w514,w10,w153]),(1,[w301,w309,w448,w134,w153]),(1,[w301,w339,w211,w153,w462]),(1,[w301,w339,w394,w10,w462]),(1,[w301,w482,w10,w42,w176]),(1,[w301,w482,w514,w483,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_4 : b5_42_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_42_5 : List State := [(1,[w301,w514,w211,w153,w446]),(1,[w320,w90,w10,w153,w42]),(1,[w339,w422,w482,w10,w362]),(1,[w389,w422,w211,w153,w446]),(1,[w422,w10,w115,w350,w257]),(1,[w422,w211,w122,w138,w153]),(1,[w422,w309,w115,w135,w153]),(1,[w422,w309,w122,w127,w189]),(1,[w422,w309,w127,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_42_5 : b5_42_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_43_0 : List State := [(0,[w203,w422,w115,w128,w183,w42]),(1,[w28,w39,w90,w309,w153]),(1,[w49,w203,w309,w153,w42]),(1,[w58,w90,w10,w153,w296]),(1,[w90,w10,w211,w390,w462]),(1,[w90,w193,w309,w390,w153]),(1,[w90,w193,w384,w211,w153]),(1,[w90,w203,w309,w153,w131]),(1,[w90,w203,w309,w153,w343]),(1,[w90,w203,w309,w278,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_0 : b5_43_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_43_1 : List State := [(1,[w90,w203,w389,w462,w532]),(1,[w90,w203,w428,w153,w363]),(1,[w90,w309,w115,w153,w507]),(1,[w90,w309,w153,w462,w376]),(1,[w90,w309,w257,w452,w153]),(1,[w90,w381,w389,w10,w278]),(1,[w90,w389,w10,w452,w362]),(1,[w90,w389,w422,w390,w362]),(1,[w90,w422,w211,w266,w153]),(1,[w90,w422,w309,w138,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_1 : b5_43_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_43_2 : List State := [(1,[w90,w422,w309,w153,w370]),(1,[w90,w422,w390,w153,w373]),(1,[w203,w96,w428,w153,w296]),(1,[w203,w235,w309,w153,w19]),(1,[w203,w422,w50,w309,w96]),(1,[w240,w422,w10,w362,w183]),(1,[w301,w10,w115,w260,w153]),(1,[w301,w10,w134,w456,w153]),(1,[w301,w10,w456,w153,w446]),(1,[w301,w39,w241,w153,w20])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_2 : b5_43_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_43_3 : List State := [(1,[w301,w39,w482,w20,w162]),(1,[w301,w63,w10,w462,w488]),(1,[w301,w90,w10,w153,w179]),(1,[w301,w90,w10,w456,w462]),(1,[w301,w90,w10,w462,w489]),(1,[w301,w90,w10,w488,w477]),(1,[w301,w90,w110,w211,w462]),(1,[w301,w90,w203,w10,w170]),(1,[w301,w90,w203,w96,w271]),(1,[w301,w90,w211,w279,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_3 : b5_43_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_43_4 : List State := [(1,[w301,w90,w278,w462,w532]),(1,[w301,w90,w389,w309,w462]),(1,[w301,w90,w422,w153,w279]),(1,[w301,w203,w10,w98,w462]),(1,[w301,w203,w50,w96,w428]),(1,[w301,w240,w10,w173,w176]),(1,[w301,w240,w10,w398,w19]),(1,[w301,w240,w514,w153,w42]),(1,[w301,w339,w211,w153,w112]),(1,[w301,w422,w93,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_4 : b5_43_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_43_5 : List State := [(1,[w301,w514,w96,w211,w153]),(1,[w309,w122,w127,w153,w462]),(1,[w325,w90,w203,w309,w162]),(1,[w325,w240,w309,w153,w19]),(1,[w339,w193,w203,w10,w138]),(1,[w339,w203,w422,w10,w502]),(1,[w339,w422,w309,w153,w278]),(1,[w389,w422,w514,w10,w278]),(1,[w422,w10,w115,w350,w362]),(1,[w422,w309,w115,w518,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_5 : b5_43_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_43_6 : List State := [(1,[w422,w309,w122,w153,w417]),(1,[w514,w309,w448,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_43_6 : b5_43_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_44_0 : List State := [(0,[w39,w422,w10,w138,w183,w216]),(1,[w26,w301,w240,w10,w162]),(1,[w39,w482,w309,w153,w20]),(1,[w90,w203,w309,w197,w153]),(1,[w90,w203,w309,w278,w112]),(1,[w90,w203,w309,w518,w153]),(1,[w90,w203,w309,w527,w153]),(1,[w90,w203,w422,w309,w151]),(1,[w90,w203,w422,w309,w160]),(1,[w90,w203,w491,w309,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_0 : b5_44_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_44_1 : List State := [(1,[w90,w204,w422,w309,w153]),(1,[w90,w309,w448,w153,w278]),(1,[w90,w309,w448,w456,w153]),(1,[w90,w384,w203,w309,w153]),(1,[w90,w422,w138,w153,w363]),(1,[w90,w422,w211,w153,w413]),(1,[w90,w422,w309,w247,w187]),(1,[w90,w422,w390,w153,w278]),(1,[w90,w422,w483,w153,w362]),(1,[w90,w482,w10,w309,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_1 : b5_44_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_44_2 : List State := [(1,[w203,w309,w452,w153,w42]),(1,[w203,w422,w309,w96,w278]),(1,[w301,w10,w448,w153,w415]),(1,[w301,w10,w494,w134,w153]),(1,[w301,w39,w90,w483,w462]),(1,[w301,w39,w240,w40,w162]),(1,[w301,w90,w10,w138,w477]),(1,[w301,w90,w115,w153,w504]),(1,[w301,w90,w153,w462,w373]),(1,[w301,w90,w203,w428,w475])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_2 : b5_44_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_44_3 : List State := [(1,[w301,w90,w203,w475,w42]),(1,[w301,w90,w203,w475,w469]),(1,[w301,w90,w211,w257,w462]),(1,[w301,w90,w211,w462,w187]),(1,[w301,w90,w422,w241,w153]),(1,[w301,w90,w437,w211,w153]),(1,[w301,w90,w482,w10,w81]),(1,[w301,w90,w482,w157,w462]),(1,[w301,w90,w491,w510,w153]),(1,[w301,w203,w96,w462,w100])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_3 : b5_44_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_44_4 : List State := [(1,[w301,w203,w211,w462,w446]),(1,[w301,w203,w240,w10,w176]),(1,[w301,w203,w309,w340,w462]),(1,[w301,w203,w405,w10,w153]),(1,[w301,w203,w428,w153,w445]),(1,[w301,w240,w153,w42,w532]),(1,[w301,w389,w235,w10,w153]),(1,[w301,w422,w514,w523,w153]),(1,[w309,w115,w134,w452,w153]),(1,[w309,w122,w127,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_4 : b5_44_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_44_5 : List State := [(1,[w312,w90,w203,w10,w173]),(1,[w320,w90,w203,w10,w153]),(1,[w339,w203,w422,w428,w362]),(1,[w339,w203,w526,w10,w138]),(1,[w339,w422,w10,w247,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_44_5 : b5_44_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_45_0 : List State := [(1,[w28,w320,w90,w10,w153]),(1,[w39,w240,w514,w309,w153]),(1,[w63,w389,w422,w10,w278]),(1,[w86,w203,w422,w309,w153]),(1,[w90,w10,w309,w462,w376]),(1,[w90,w10,w348,w138,w462]),(1,[w90,w203,w10,w462,w293]),(1,[w90,w203,w309,w116,w462]),(1,[w90,w203,w309,w153,w68]),(1,[w90,w203,w309,w492,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_0 : b5_45_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_45_1 : List State := [(1,[w90,w203,w422,w363,w278]),(1,[w90,w203,w452,w153,w293]),(1,[w90,w211,w153,w362,w502]),(1,[w90,w211,w390,w127,w462]),(1,[w90,w309,w127,w153,w477]),(1,[w90,w309,w211,w462,w19]),(1,[w90,w339,w203,w309,w462]),(1,[w90,w382,w422,w309,w153]),(1,[w90,w384,w203,w197,w153]),(1,[w90,w389,w10,w448,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_1 : b5_45_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_45_2 : List State := [(1,[w90,w389,w422,w96,w362]),(1,[w90,w389,w422,w281,w19]),(1,[w90,w422,w211,w153,w191]),(1,[w90,w422,w211,w348,w362]),(1,[w90,w482,w309,w115,w462]),(1,[w90,w514,w10,w362,w278]),(1,[w203,w235,w422,w309,w153]),(1,[w203,w240,w309,w153,w42]),(1,[w203,w309,w96,w428,w153]),(1,[w203,w422,w309,w278,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_2 : b5_45_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_45_3 : List State := [(1,[w301,w58,w90,w309,w153]),(1,[w301,w90,w8,w462,w376]),(1,[w301,w90,w10,w278,w507]),(1,[w301,w90,w30,w127,w153]),(1,[w301,w90,w193,w211,w153]),(1,[w301,w90,w203,w35,w462]),(1,[w301,w90,w203,w81,w42]),(1,[w301,w90,w203,w444,w469]),(1,[w301,w90,w203,w462,w534]),(1,[w301,w90,w211,w362,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_3 : b5_45_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_45_4 : List State := [(1,[w301,w90,w211,w462,w189]),(1,[w301,w90,w422,w23,w153]),(1,[w301,w90,w434,w211,w153]),(1,[w301,w203,w10,w502,w446]),(1,[w301,w211,w462,w19,w100]),(1,[w301,w235,w10,w138,w153]),(1,[w337,w422,w10,w153,w278]),(1,[w339,w203,w10,w362,w462]),(1,[w339,w203,w389,w10,w462]),(1,[w339,w203,w422,w10,w456])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_4 : b5_45_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_45_5 : List State := [(1,[w339,w203,w491,w10,w162]),(1,[w339,w203,w514,w309,w153]),(1,[w339,w309,w448,w127,w153]),(1,[w339,w422,w211,w153,w362]),(1,[w422,w10,w138,w153,w327]),(1,[w422,w309,w134,w153,w187]),(1,[w422,w309,w138,w153,w446]),(1,[w482,w514,w10,w309,w153]),(2,[w90,w309,w153,w507]),(2,[w90,w309,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_45_5 : b5_45_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_46_0 : List State := [(1,[w28,w301,w10,w153,w446]),(1,[w39,w309,w395,w153,w19]),(1,[w39,w394,w10,w153,w314]),(1,[w39,w394,w10,w362,w19]),(1,[w90,w10,w462,w488,w296]),(1,[w90,w193,w211,w138,w153]),(1,[w90,w203,w309,w96,w462]),(1,[w90,w203,w309,w153,w43]),(1,[w90,w203,w422,w153,w294]),(1,[w90,w203,w422,w309,w178])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_0 : b5_46_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_46_1 : List State := [(1,[w90,w203,w491,w153,w327]),(1,[w90,w203,w514,w153,w363]),(1,[w90,w309,w115,w278,w462]),(1,[w90,w389,w10,w344,w462]),(1,[w90,w389,w10,w428,w362]),(1,[w90,w389,w422,w211,w138]),(1,[w203,w422,w514,w309,w278]),(1,[w203,w514,w309,w134,w153]),(1,[w240,w422,w309,w153,w446]),(1,[w301,w10,w122,w153,w478])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_1 : b5_46_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_46_2 : List State := [(1,[w301,w10,w122,w519,w153]),(1,[w301,w10,w134,w257,w462]),(1,[w301,w10,w134,w462,w187]),(1,[w301,w10,w138,w462,w446]),(1,[w301,w10,w483,w515,w153]),(1,[w301,w63,w422,w211,w153]),(1,[w301,w90,w10,w153,w507]),(1,[w301,w90,w10,w456,w486]),(1,[w301,w90,w10,w462,w512]),(1,[w301,w90,w96,w138,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_2 : b5_46_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_46_3 : List State := [(1,[w301,w90,w203,w174,w176]),(1,[w301,w90,w203,w465,w475]),(1,[w301,w90,w206,w422,w153]),(1,[w301,w90,w427,w211,w153]),(1,[w301,w90,w482,w211,w462]),(1,[w301,w198,w10,w462,w446]),(1,[w301,w203,w10,w448,w131]),(1,[w301,w203,w10,w462,w289]),(1,[w301,w203,w122,w157,w462]),(1,[w301,w230,w514,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_3 : b5_46_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_46_4 : List State := [(1,[w301,w240,w10,w162,w516]),(1,[w301,w339,w203,w428,w462]),(1,[w301,w422,w211,w153,w43]),(1,[w301,w514,w428,w483,w153]),(1,[w309,w122,w452,w153]),(1,[w309,w448,w127,w134,w153]),(1,[w312,w39,w240,w10,w153]),(1,[w337,w203,w422,w10,w153]),(1,[w339,w10,w115,w257,w452]),(1,[w339,w203,w10,w138,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_4 : b5_46_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_46_5 : List State := [(1,[w339,w203,w10,w153,w327]),(1,[w339,w203,w10,w362,w112]),(1,[w339,w203,w10,w502,w19]),(1,[w339,w389,w422,w309,w153]),(1,[w339,w422,w309,w211,w153]),(1,[w482,w514,w309,w115,w153]),(1,[w491,w309,w115,w134,w153]),(2,[w301,w90,w211,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_46_5 : b5_46_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_47_0 : List State := [(1,[w28,w90,w203,w309,w153]),(1,[w90,w203,w309,w448,w278]),(1,[w90,w203,w309,w462,w162]),(1,[w90,w203,w422,w313,w153]),(1,[w90,w203,w422,w390,w278]),(1,[w90,w203,w514,w309,w402]),(1,[w90,w211,w127,w348,w462]),(1,[w90,w309,w115,w518,w153]),(1,[w90,w309,w390,w452,w153]),(1,[w90,w309,w448,w127,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_0 : b5_47_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_47_1 : List State := [(1,[w90,w389,w422,w153,w363]),(1,[w90,w389,w422,w362,w42]),(1,[w90,w422,w211,w344,w187]),(1,[w90,w422,w309,w483,w153]),(1,[w90,w422,w390,w153,w296]),(1,[w90,w482,w10,w462,w296]),(1,[w91,w203,w422,w309,w153]),(1,[w203,w422,w10,w350,w138]),(1,[w203,w491,w526,w309,w153]),(1,[w240,w514,w309,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_1 : b5_47_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_47_2 : List State := [(1,[w301,w10,w448,w134,w257]),(1,[w301,w90,w10,w65,w153]),(1,[w301,w90,w10,w456,w477]),(1,[w301,w90,w10,w488,w478]),(1,[w301,w90,w61,w153,w112]),(1,[w301,w90,w203,w27,w462]),(1,[w301,w90,w203,w475,w176]),(1,[w301,w90,w211,w130,w462]),(1,[w301,w90,w211,w241,w462]),(1,[w301,w90,w211,w448,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_2 : b5_47_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_47_3 : List State := [(1,[w301,w90,w389,w462,w42]),(1,[w301,w90,w418,w211,w153]),(1,[w301,w90,w422,w211,w265]),(1,[w301,w90,w458,w211,w153]),(1,[w301,w90,w462,w489,w19]),(1,[w301,w90,w491,w390,w153]),(1,[w301,w90,w509,w10,w462]),(1,[w301,w203,w514,w153,w445]),(1,[w301,w240,w10,w19,w176]),(1,[w301,w240,w40,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_3 : b5_47_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_47_4 : List State := [(1,[w301,w240,w514,w10,w362]),(1,[w301,w389,w514,w96,w153]),(1,[w301,w422,w211,w362,w446]),(1,[w301,w422,w514,w390,w153]),(1,[w301,w482,w514,w309,w153]),(1,[w301,w514,w211,w452,w153]),(1,[w307,w90,w203,w10,w462]),(1,[w309,w428,w122,w127,w153]),(1,[w309,w492,w115,w134,w153]),(1,[w329,w203,w514,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_4 : b5_47_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_47_5 : List State := [(1,[w334,w90,w203,w10,w153]),(1,[w339,w203,w10,w138,w112]),(1,[w339,w203,w422,w173,w314]),(1,[w339,w240,w422,w309,w153]),(1,[w389,w422,w10,w134,w278]),(1,[w389,w422,w309,w122,w153]),(1,[w389,w422,w309,w153,w42]),(1,[w422,w10,w344,w134,w187]),(1,[w422,w309,w211,w122,w153]),(1,[w422,w309,w211,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_5 : b5_47_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_47_6 : List State := [(1,[w422,w326,w390,w153,w19]),(2,[w301,w514,w483,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_47_6 : b5_47_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_48_0 : List State := [(1,[w39,w90,w211,w390,w462]),(1,[w39,w90,w389,w462,w216]),(1,[w39,w339,w491,w211,w153]),(1,[w90,w202,w422,w153,w293]),(1,[w90,w203,w153,w363,w502]),(1,[w90,w203,w309,w153,w477]),(1,[w90,w203,w309,w344,w462]),(1,[w90,w203,w309,w387,w153]),(1,[w90,w203,w326,w492,w153]),(1,[w90,w203,w422,w309,w353])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_0 : b5_48_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_48_1 : List State := [(1,[w90,w203,w422,w317,w153]),(1,[w90,w203,w422,w363,w183]),(1,[w90,w203,w428,w462,w296]),(1,[w90,w203,w491,w309,w278]),(1,[w90,w203,w514,w309,w462]),(1,[w90,w211,w138,w456,w153]),(1,[w90,w240,w422,w153,w363]),(1,[w90,w309,w448,w127,w462]),(1,[w90,w389,w309,w115,w452]),(1,[w90,w389,w422,w157,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_1 : b5_48_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_48_2 : List State := [(1,[w90,w389,w422,w309,w402]),(1,[w90,w422,w309,w187,w189]),(1,[w90,w422,w309,w211,w402]),(1,[w90,w422,w362,w278,w532]),(1,[w90,w422,w428,w362,w278]),(1,[w110,w203,w444,w309,w153]),(1,[w203,w309,w122,w517,w153]),(1,[w203,w422,w153,w363,w446]),(1,[w203,w444,w309,w173,w19]),(1,[w301,w10,w261,w518,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_2 : b5_48_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_48_3 : List State := [(1,[w301,w10,w448,w134,w362]),(1,[w301,w39,w90,w30,w153]),(1,[w301,w39,w90,w462,w373]),(1,[w301,w39,w339,w211,w462]),(1,[w301,w90,w10,w138,w478]),(1,[w301,w90,w40,w211,w162]),(1,[w301,w90,w202,w462,w532]),(1,[w301,w90,w203,w18,w462]),(1,[w301,w90,w203,w422,w368]),(1,[w301,w90,w203,w444,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_3 : b5_48_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_48_4 : List State := [(1,[w301,w90,w203,w483,w462]),(1,[w301,w90,w389,w10,w408]),(1,[w301,w90,w390,w462,w19]),(1,[w301,w90,w432,w211,w153]),(1,[w301,w90,w483,w115,w462]),(1,[w301,w90,w483,w462]),(1,[w301,w110,w203,w96,w462]),(1,[w301,w203,w10,w97,w462]),(1,[w301,w203,w514,w428,w402]),(1,[w301,w235,w10,w153,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_4 : b5_48_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_48_5 : List State := [(1,[w301,w240,w309,w173,w19]),(1,[w301,w240,w514,w96,w153]),(1,[w301,w334,w90,w10,w153]),(1,[w301,w339,w10,w456,w153]),(1,[w301,w389,w96,w428,w153]),(1,[w301,w482,w10,w153,w327]),(1,[w303,w90,w203,w10,w462]),(1,[w304,w90,w203,w422,w138]),(1,[w320,w90,w422,w10,w153]),(1,[w339,w203,w10,w448,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_5 : b5_48_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_48_6 : List State := [(1,[w339,w422,w211,w153,w314]),(1,[w339,w422,w211,w362,w19]),(1,[w384,w203,w10,w153,w446]),(1,[w422,w309,w115,w144,w153]),(2,[w90,w309,w278,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_48_6 : b5_48_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_49_0 : List State := [(1,[w15,w39,w240,w309,w153]),(1,[w28,w90,w309,w153,w19]),(1,[w39,w90,w482,w309,w462]),(1,[w63,w203,w422,w309,w153]),(1,[w90,w10,w138,w153,w327]),(1,[w90,w203,w10,w81,w296]),(1,[w90,w203,w10,w305,w462]),(1,[w90,w203,w157,w462,w296]),(1,[w90,w203,w309,w515,w153]),(1,[w90,w203,w409,w10,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_0 : b5_49_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_49_1 : List State := [(1,[w90,w209,w422,w309,w153]),(1,[w90,w240,w422,w309,w402]),(1,[w90,w384,w203,w387,w153]),(1,[w90,w389,w10,w173,w314]),(1,[w90,w389,w309,w448,w127]),(1,[w90,w389,w422,w309,w462]),(1,[w90,w422,w157,w362,w278]),(1,[w90,w422,w305,w211,w153]),(1,[w90,w422,w309,w153,w283]),(1,[w90,w422,w309,w153,w507])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_1 : b5_49_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_49_2 : List State := [(1,[w90,w422,w309,w211,w462]),(1,[w90,w448,w127,w153,w293]),(1,[w90,w482,w309,w452,w153]),(1,[w203,w309,w96,w462,w19]),(1,[w203,w309,w492,w134,w153]),(1,[w301,w39,w90,w211,w475]),(1,[w301,w90,w193,w390,w153]),(1,[w301,w90,w203,w10,w262]),(1,[w301,w90,w203,w10,w462]),(1,[w301,w90,w203,w428,w469])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_2 : b5_49_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_49_3 : List State := [(1,[w301,w90,w211,w271,w19]),(1,[w301,w90,w309,w138,w462]),(1,[w301,w90,w422,w233,w153]),(1,[w301,w90,w428,w462,w488]),(1,[w301,w90,w514,w153,w279]),(1,[w301,w96,w428,w153,w376]),(1,[w301,w203,w10,w96,w81]),(1,[w301,w203,w391,w10,w153]),(1,[w301,w203,w514,w51,w153]),(1,[w301,w203,w514,w428,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_3 : b5_49_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_49_4 : List State := [(1,[w301,w240,w96,w428,w153]),(1,[w301,w394,w526,w10,w153]),(1,[w301,w422,w153,w373,w446]),(1,[w301,w422,w199,w153,w446]),(1,[w301,w514,w10,w153,w75]),(1,[w339,w10,w115,w127,w502]),(1,[w339,w203,w491,w211,w153]),(1,[w339,w422,w482,w10,w138]),(1,[w422,w309,w144,w153]),(1,[w482,w309,w153,w19,w516])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_49_4 : b5_49_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_50_0 : List State := [(1,[w28,w90,w309,w153,w42]),(1,[w39,w339,w203,w462,w314]),(1,[w49,w203,w514,w309,w153]),(1,[w58,w90,w203,w309,w153]),(1,[w90,w203,w309,w153,w328]),(1,[w90,w203,w422,w176,w296]),(1,[w90,w203,w422,w361,w153]),(1,[w90,w240,w422,w309,w462]),(1,[w90,w309,w390,w428,w153]),(1,[w90,w389,w422,w211,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_0 : b5_50_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_50_1 : List State := [(1,[w90,w422,w138,w153,w373]),(1,[w90,w422,w153,w293,w376]),(1,[w90,w422,w248,w258,w153]),(1,[w90,w422,w309,w153,w377]),(1,[w203,w309,w448,w153,w446]),(1,[w203,w422,w390,w153,w446]),(1,[w301,w10,w241,w153,w42]),(1,[w301,w10,w428,w144,w153]),(1,[w301,w90,w10,w81,w488]),(1,[w301,w90,w10,w247,w456])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_1 : b5_50_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_50_2 : List State := [(1,[w301,w90,w10,w390,w462]),(1,[w301,w90,w157,w462,w488]),(1,[w301,w90,w203,w45,w462]),(1,[w301,w90,w210,w422,w402]),(1,[w301,w90,w211,w13,w462]),(1,[w301,w90,w211,w153,w380]),(1,[w301,w90,w211,w248,w462]),(1,[w301,w90,w211,w402,w462]),(1,[w301,w90,w240,w309,w462]),(1,[w301,w90,w389,w10,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_2 : b5_50_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_50_3 : List State := [(1,[w301,w90,w422,w362,w373]),(1,[w301,w90,w514,w241,w153]),(1,[w301,w182,w422,w211,w153]),(1,[w301,w203,w10,w96,w176]),(1,[w301,w203,w10,w250,w153]),(1,[w301,w203,w96,w153,w111]),(1,[w301,w203,w462,w532,w446]),(1,[w301,w235,w211,w127,w153]),(1,[w301,w240,w10,w167,w19]),(1,[w301,w422,w10,w144,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_3 : b5_50_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_50_4 : List State := [(1,[w301,w422,w211,w98,w153]),(1,[w301,w482,w10,w517,w153]),(1,[w301,w514,w211,w428,w153]),(1,[w339,w203,w422,w362,w363]),(1,[w339,w203,w491,w153,w42]),(1,[w339,w394,w491,w10,w153]),(1,[w339,w422,w309,w390,w153]),(1,[w340,w492,w115,w127,w153]),(1,[w422,w10,w134,w362,w278]),(1,[w422,w309,w122,w128,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_4 : b5_50_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_50_5 : List State := [(1,[w482,w10,w153,w42,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_50_5 : b5_50_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_51_0 : List State := [(1,[w28,w90,w422,w309,w153]),(1,[w39,w90,w389,w211,w462]),(1,[w39,w339,w203,w10,w364]),(1,[w70,w301,w90,w211,w462]),(1,[w90,w10,w344,w138,w462]),(1,[w90,w203,w309,w173,w314]),(1,[w90,w203,w389,w428,w462]),(1,[w90,w203,w452,w153,w363]),(1,[w90,w309,w211,w127,w462]),(1,[w90,w309,w211,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_0 : b5_51_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_51_1 : List State := [(1,[w90,w326,w390,w153,w19]),(1,[w90,w389,w309,w153,w462]),(1,[w90,w389,w422,w10,w353]),(1,[w90,w389,w491,w10,w278]),(1,[w90,w422,w153,w363,w413]),(1,[w90,w422,w211,w153,w297]),(1,[w90,w422,w309,w402,w376]),(1,[w110,w203,w309,w153,w100]),(1,[w203,w422,w309,w346,w153]),(1,[w203,w491,w309,w340,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_1 : b5_51_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_51_2 : List State := [(1,[w301,w10,w122,w134,w462]),(1,[w301,w10,w122,w253,w153]),(1,[w301,w10,w144,w153,w462]),(1,[w301,w90,w10,w138,w271]),(1,[w301,w90,w10,w153,w530]),(1,[w301,w90,w10,w456,w478]),(1,[w301,w90,w203,w10,w290]),(1,[w301,w90,w203,w47,w462]),(1,[w301,w90,w203,w428,w81]),(1,[w301,w90,w203,w465,w469])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_2 : b5_51_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_51_3 : List State := [(1,[w301,w90,w211,w402,w112]),(1,[w301,w90,w211,w462,w433]),(1,[w301,w90,w211,w462,w502]),(1,[w301,w90,w211,w462,w532]),(1,[w301,w90,w222,w462,w216]),(1,[w301,w90,w235,w211,w153]),(1,[w301,w90,w422,w390,w362]),(1,[w301,w90,w422,w483,w402]),(1,[w301,w90,w491,w211,w502]),(1,[w301,w122,w127,w157,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_3 : b5_51_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_51_4 : List State := [(1,[w301,w122,w452,w153,w532]),(1,[w301,w203,w10,w153,w371]),(1,[w301,w235,w10,w211,w153]),(1,[w301,w235,w240,w10,w153]),(1,[w301,w422,w10,w144,w462]),(1,[w309,w96,w115,w127,w462]),(1,[w325,w90,w422,w390,w153]),(1,[w325,w509,w10,w153,w19]),(1,[w339,w10,w448,w127,w362]),(1,[w339,w203,w422,w157,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_4 : b5_51_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_51_5 : List State := [(1,[w339,w203,w422,w367,w19]),(1,[w339,w203,w422,w428,w138]),(1,[w422,w10,w362,w278,w446]),(1,[w422,w309,w122,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_51_5 : b5_51_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_52_0 : List State := [(1,[w39,w339,w422,w211,w362]),(1,[w39,w482,w309,w402,w19]),(1,[w58,w90,w309,w153,w19]),(1,[w90,w193,w211,w153,w296]),(1,[w90,w203,w153,w363,w503]),(1,[w90,w203,w309,w153,w478]),(1,[w90,w203,w309,w497,w153]),(1,[w90,w203,w388,w10,w153]),(1,[w90,w203,w451,w309,w153]),(1,[w90,w211,w127,w462,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_0 : b5_52_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_52_1 : List State := [(1,[w90,w211,w462,w296]),(1,[w90,w240,w309,w153,w462]),(1,[w90,w309,w448,w127,w477]),(1,[w90,w389,w309,w153,w112]),(1,[w90,w389,w309,w492,w153]),(1,[w90,w389,w422,w309,w173]),(1,[w90,w422,w153,w278,w413]),(1,[w90,w422,w309,w153,w190]),(1,[w90,w422,w309,w211,w173]),(1,[w90,w422,w309,w278,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_1 : b5_52_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_52_2 : List State := [(1,[w90,w422,w309,w390,w402]),(1,[w90,w422,w390,w153,w315]),(1,[w90,w482,w309,w428,w153]),(1,[w203,w10,w309,w96,w462]),(1,[w203,w240,w514,w309,w153]),(1,[w203,w309,w134,w452,w153]),(1,[w203,w309,w428,w134,w153]),(1,[w203,w422,w309,w153,w289]),(1,[w203,w422,w309,w347,w153]),(1,[w203,w514,w428,w153,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_2 : b5_52_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_52_3 : List State := [(1,[w240,w10,w153,w362,w42]),(1,[w240,w309,w127,w153,w42]),(1,[w301,w10,w122,w247,w462]),(1,[w301,w10,w144,w153,w112]),(1,[w301,w39,w90,w61,w153]),(1,[w301,w90,w10,w138,w480]),(1,[w301,w90,w30,w153]),(1,[w301,w90,w96,w153,w507]),(1,[w301,w90,w96,w211,w462]),(1,[w301,w90,w153,w279,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_3 : b5_52_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_52_4 : List State := [(1,[w301,w90,w203,w10,w420]),(1,[w301,w90,w203,w30,w153]),(1,[w301,w90,w203,w340,w462]),(1,[w301,w90,w203,w462,w373]),(1,[w301,w90,w211,w462,w129]),(1,[w301,w90,w396,w211,w153]),(1,[w301,w90,w422,w211,w165]),(1,[w301,w90,w422,w483,w462]),(1,[w301,w90,w428,w462,w376]),(1,[w301,w90,w462,w373])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_4 : b5_52_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_52_5 : List State := [(1,[w301,w90,w482,w96,w462]),(1,[w301,w203,w10,w462,w445]),(1,[w301,w203,w462,w100,w20]),(1,[w301,w203,w514,w428,w173]),(1,[w301,w339,w211,w462]),(1,[w389,w422,w309,w96,w153]),(1,[w422,w309,w122,w153,w376]),(1,[w422,w309,w134,w261,w153]),(1,[w422,w309,w153,w42,w376]),(2,[w240,w309,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_5 : b5_52_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_52_6 : List State := [(2,[w339,w203,w10,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_52_6 : b5_52_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_53_0 : List State := [(0,[w39,w203,w422,w139,w183,w19]),(1,[w28,w301,w90,w10,w402]),(1,[w63,w422,w309,w153,w278]),(1,[w90,w193,w203,w153,w293]),(1,[w90,w203,w422,w309,w271]),(1,[w90,w211,w115,w452,w189]),(1,[w90,w240,w309,w153,w112]),(1,[w90,w240,w309,w492,w153]),(1,[w90,w309,w448,w153,w189]),(1,[w90,w389,w10,w367,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_0 : b5_53_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_53_1 : List State := [(1,[w90,w389,w422,w153,w373]),(1,[w90,w422,w306,w153,w376]),(1,[w90,w422,w309,w139,w153]),(1,[w90,w422,w309,w207,w153]),(1,[w90,w422,w309,w257,w278]),(1,[w90,w422,w309,w390,w462]),(1,[w90,w491,w309,w153,w376]),(1,[w110,w203,w309,w153,w42]),(1,[w203,w422,w326,w153,w315]),(1,[w300,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_1 : b5_53_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_53_2 : List State := [(1,[w301,w10,w115,w485,w518]),(1,[w301,w10,w518,w456,w153]),(1,[w301,w39,w394,w10,w162]),(1,[w301,w46,w90,w211,w462]),(1,[w301,w58,w90,w10,w52]),(1,[w301,w90,w10,w81,w376]),(1,[w301,w90,w10,w153,w504]),(1,[w301,w90,w10,w278,w477]),(1,[w301,w90,w10,w457,w153]),(1,[w301,w90,w153,w279,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_2 : b5_53_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_53_3 : List State := [(1,[w301,w90,w157,w462,w376]),(1,[w301,w90,w203,w56,w462]),(1,[w301,w90,w211,w127,w478]),(1,[w301,w90,w211,w431,w153]),(1,[w301,w90,w287,w211,w153]),(1,[w301,w90,w438,w153,w42]),(1,[w301,w90,w482,w10,w502]),(1,[w301,w90,w514,w211,w362]),(1,[w301,w339,w203,w10,w81]),(1,[w301,w339,w203,w157,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_3 : b5_53_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_53_4 : List State := [(1,[w301,w422,w211,w462,w446]),(1,[w301,w482,w40,w153,w20]),(1,[w301,w482,w514,w515,w153]),(1,[w309,w340,w448,w127,w153]),(1,[w339,w203,w422,w211,w362]),(1,[w422,w514,w309,w153,w376]),(1,[w482,w309,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_53_4 : b5_53_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_54_0 : List State := [(0,[w222,w422,w10,w138,w183,w19]),(1,[w28,w301,w90,w10,w462]),(1,[w39,w509,w309,w153,w19]),(1,[w58,w90,w422,w309,w153]),(1,[w67,w203,w422,w153,w293]),(1,[w90,w203,w309,w402,w42]),(1,[w90,w203,w422,w309,w155]),(1,[w90,w203,w422,w390,w153]),(1,[w90,w203,w491,w340,w153]),(1,[w90,w381,w389,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_0 : b5_54_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_54_1 : List State := [(1,[w90,w389,w10,w452,w278]),(1,[w90,w389,w422,w390,w278]),(1,[w203,w235,w309,w153]),(1,[w301,w10,w96,w138,w462]),(1,[w301,w39,w211,w462,w446]),(1,[w301,w39,w240,w10,w176]),(1,[w301,w90,w61,w127,w153]),(1,[w301,w90,w201,w211,w153]),(1,[w301,w90,w203,w10,w65]),(1,[w301,w90,w203,w10,w286])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_1 : b5_54_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_54_2 : List State := [(1,[w301,w90,w203,w197,w462]),(1,[w301,w90,w203,w491,w176]),(1,[w301,w90,w204,w10,w462]),(1,[w301,w90,w222,w211,w462]),(1,[w301,w90,w240,w462,w42]),(1,[w301,w90,w390,w127,w462]),(1,[w301,w90,w422,w153,w36]),(1,[w301,w90,w422,w176,w376]),(1,[w301,w90,w422,w211,w159]),(1,[w301,w96,w428,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_2 : b5_54_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_54_3 : List State := [(1,[w301,w203,w526,w96,w153]),(1,[w301,w211,w134,w452,w153]),(1,[w301,w240,w514,w153,w532]),(1,[w301,w339,w203,w10,w176]),(1,[w301,w422,w10,w153,w406]),(1,[w332,w90,w203,w10,w462]),(1,[w339,w203,w491,w10,w362]),(1,[w339,w394,w422,w10,w362]),(1,[w389,w422,w514,w309,w153]),(1,[w422,w309,w122,w349,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_3 : b5_54_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_54_4 : List State := [(1,[w491,w309,w122,w127,w153]),(2,[w90,w203,w309,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_54_4 : b5_54_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_55_0 : List State := [(1,[w10,w448,w134,w153,w296]),(1,[w17,w301,w90,w211,w462]),(1,[w28,w49,w301,w10,w153]),(1,[w39,w90,w389,w422,w280]),(1,[w90,w10,w246,w127,w153]),(1,[w90,w115,w452,w153,w293]),(1,[w90,w203,w309,w153,w271]),(1,[w90,w203,w309,w448,w187]),(1,[w90,w203,w422,w50,w309]),(1,[w90,w203,w422,w278,w413])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_0 : b5_55_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_55_1 : List State := [(1,[w90,w203,w422,w306,w153]),(1,[w90,w203,w492,w153,w315]),(1,[w90,w232,w422,w309,w153]),(1,[w90,w309,w115,w153,w478]),(1,[w90,w309,w115,w497,w153]),(1,[w90,w309,w122,w452,w153]),(1,[w90,w389,w422,w10,w281]),(1,[w90,w394,w422,w309,w153]),(1,[w90,w422,w211,w138,w402]),(1,[w90,w422,w390,w344,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_1 : b5_55_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_55_2 : List State := [(1,[w90,w448,w127,w153,w363]),(1,[w203,w309,w96,w127,w462]),(1,[w203,w309,w96,w153,w42]),(1,[w203,w422,w309,w134,w278]),(1,[w203,w514,w309,w340,w153]),(1,[w301,w10,w123,w452,w153]),(1,[w301,w10,w517,w134,w153]),(1,[w301,w57,w90,w10,w153]),(1,[w301,w88,w203,w10,w462]),(1,[w301,w90,w10,w456,w480])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_2 : b5_55_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_55_3 : List State := [(1,[w301,w90,w96,w278,w462]),(1,[w301,w90,w105,w10,w153]),(1,[w301,w90,w203,w10,w416]),(1,[w301,w90,w203,w10,w501]),(1,[w301,w90,w203,w27,w162]),(1,[w301,w90,w203,w422,w476]),(1,[w301,w90,w203,w475,w433]),(1,[w301,w90,w203,w492,w462]),(1,[w301,w90,w211,w81,w462]),(1,[w301,w90,w211,w128,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_3 : b5_55_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_55_4 : List State := [(1,[w301,w90,w309,w153,w507]),(1,[w301,w90,w309,w211,w462]),(1,[w301,w90,w428,w483,w462]),(1,[w301,w90,w482,w10,w456]),(1,[w301,w99,w203,w10,w462]),(1,[w301,w203,w10,w122,w456]),(1,[w301,w203,w10,w239,w153]),(1,[w301,w203,w10,w511,w42]),(1,[w301,w203,w249,w10,w153]),(1,[w301,w339,w203,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_4 : b5_55_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_55_5 : List State := [(1,[w301,w339,w526,w211,w153]),(1,[w301,w422,w211,w97,w153]),(1,[w301,w422,w241,w153,w446]),(1,[w301,w482,w10,w122,w462]),(1,[w301,w514,w10,w153,w370]),(1,[w309,w96,w448,w127,w153]),(1,[w309,w448,w134,w153]),(1,[w309,w492,w122,w127,w153]),(1,[w329,w90,w422,w211,w153]),(1,[w339,w203,w10,w115,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_5 : b5_55_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_55_6 : List State := [(1,[w339,w203,w10,w448,w138]),(1,[w339,w203,w422,w153,w293]),(1,[w339,w203,w491,w96,w153]),(1,[w389,w422,w10,w153,w327]),(1,[w422,w10,w122,w348,w189]),(1,[w422,w309,w115,w134,w402]),(1,[w422,w309,w153,w278,w42]),(1,[w514,w309,w115,w134,w153]),(2,[w203,w340,w492,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_55_6 : b5_55_6.all (holds 14 4 prev4) = true := by decide +kernel
def b5_56_0 : List State := [(1,[w28,w301,w339,w10,w153]),(1,[w39,w203,w309,w52,w19]),(1,[w41,w90,w203,w309,w153]),(1,[w90,w193,w211,w390,w153]),(1,[w90,w203,w309,w452,w278]),(1,[w90,w203,w409,w10,w153]),(1,[w90,w203,w422,w153,w413]),(1,[w90,w203,w437,w309,w153]),(1,[w90,w211,w153,w112,w296]),(1,[w90,w309,w153,w42,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_0 : b5_56_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_56_1 : List State := [(1,[w90,w309,w344,w452,w153]),(1,[w90,w389,w10,w247,w462]),(1,[w90,w389,w309,w462]),(1,[w90,w389,w422,w96,w278]),(1,[w90,w422,w153,w279,w412]),(1,[w90,w422,w390,w345,w153]),(1,[w90,w482,w309,w462,w19]),(1,[w193,w203,w309,w153,w446]),(1,[w203,w309,w122,w153,w462]),(1,[w203,w444,w309,w462,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_1 : b5_56_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_56_2 : List State := [(1,[w301,w39,w90,w211,w81]),(1,[w301,w39,w90,w279,w462]),(1,[w301,w90,w61,w153]),(1,[w301,w90,w138,w462,w42]),(1,[w301,w90,w146,w211,w462]),(1,[w301,w90,w194,w211,w462]),(1,[w301,w90,w203,w61,w153]),(1,[w301,w90,w203,w81,w532]),(1,[w301,w90,w203,w462,w111]),(1,[w301,w90,w211,w127,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_2 : b5_56_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_56_3 : List State := [(1,[w301,w90,w211,w153,w502]),(1,[w301,w90,w211,w452,w462]),(1,[w301,w90,w422,w30,w153]),(1,[w301,w90,w422,w462,w373]),(1,[w301,w90,w441,w211,w153]),(1,[w301,w110,w203,w96,w162]),(1,[w301,w203,w428,w122,w462]),(1,[w301,w203,w462,w42,w100]),(1,[w301,w203,w514,w483,w153]),(1,[w301,w240,w10,w153,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_3 : b5_56_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_56_4 : List State := [(1,[w301,w389,w391,w10,w153]),(1,[w301,w514,w241,w153,w19]),(1,[w301,w514,w483,w127,w153]),(1,[w339,w203,w422,w10,w364]),(1,[w422,w309,w115,w134,w462]),(1,[w422,w309,w390,w122,w153]),(1,[w422,w309,w390,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_56_4 : b5_56_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_57_0 : List State := [(1,[w28,w301,w90,w10,w173]),(1,[w28,w301,w90,w30,w153]),(1,[w39,w240,w153,w363,w19]),(1,[w39,w339,w203,w422,w364]),(1,[w49,w301,w203,w10,w520]),(1,[w90,w10,w344,w247,w452]),(1,[w90,w10,w448,w362,w278]),(1,[w90,w203,w211,w390,w462]),(1,[w90,w203,w309,w253,w153]),(1,[w90,w203,w422,w137,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_0 : b5_57_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_57_1 : List State := [(1,[w90,w203,w422,w311,w153]),(1,[w90,w203,w434,w309,w153]),(1,[w90,w211,w127,w462,w187]),(1,[w90,w384,w203,w10,w410]),(1,[w90,w389,w10,w428,w278]),(1,[w90,w389,w10,w462,w314]),(1,[w90,w389,w10,w462,w376]),(1,[w90,w389,w422,w278,w42]),(1,[w90,w389,w422,w309,w162]),(1,[w90,w422,w208,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_1 : b5_57_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_57_2 : List State := [(1,[w90,w422,w309,w211,w162]),(1,[w90,w422,w309,w354,w153]),(1,[w90,w514,w309,w153,w376]),(1,[w203,w309,w122,w153,w112]),(1,[w203,w309,w153,w42,w112]),(1,[w203,w309,w153,w462,w446]),(1,[w203,w340,w492,w115,w153]),(1,[w203,w422,w309,w42,w176]),(1,[w203,w422,w309,w93,w153]),(1,[w203,w422,w340,w492,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_2 : b5_57_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_57_3 : List State := [(1,[w301,w41,w240,w10,w153]),(1,[w301,w58,w10,w153,w446]),(1,[w301,w90,w10,w81,w138]),(1,[w301,w90,w10,w211,w271]),(1,[w301,w90,w10,w278,w478]),(1,[w301,w90,w10,w462,w480]),(1,[w301,w90,w127,w462,w373]),(1,[w301,w90,w203,w10,w83]),(1,[w301,w90,w203,w10,w285]),(1,[w301,w90,w203,w114,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_3 : b5_57_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_57_4 : List State := [(1,[w301,w90,w240,w10,w271]),(1,[w301,w90,w381,w211,w153]),(1,[w301,w90,w422,w231,w153]),(1,[w301,w96,w428,w153,w278]),(1,[w301,w203,w96,w462,w532]),(1,[w301,w203,w237,w10,w153]),(1,[w301,w203,w422,w10,w64]),(1,[w301,w203,w462,w42,w111]),(1,[w301,w203,w514,w428,w162]),(1,[w301,w339,w211,w115,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_4 : b5_57_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_57_5 : List State := [(1,[w301,w339,w422,w483,w153]),(1,[w301,w422,w526,w211,w153]),(1,[w301,w482,w526,w10,w153]),(1,[w308,w90,w203,w422,w153]),(1,[w309,w115,w134,w153,w42]),(1,[w312,w90,w422,w211,w153]),(1,[w339,w203,w10,w452,w362]),(1,[w339,w203,w10,w492,w153]),(1,[w422,w309,w122,w138,w153]),(1,[w422,w309,w127,w153,w419])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_57_5 : b5_57_5.all (holds 14 4 prev4) = true := by decide +kernel
def b5_58_0 : List State := [(0,[w422,w10,w115,w127,w183,w224]),(1,[w39,w339,w203,w309,w462]),(1,[w58,w90,w309,w153]),(1,[w67,w422,w211,w153,w296]),(1,[w90,w10,w138,w278,w462]),(1,[w90,w10,w309,w456,w153]),(1,[w90,w201,w389,w10,w153]),(1,[w90,w203,w389,w10,w81]),(1,[w90,w203,w389,w157,w462]),(1,[w90,w203,w427,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_0 : b5_58_0.all (holds 14 4 prev4) = true := by decide +kernel
def b5_58_1 : List State := [(1,[w90,w203,w482,w309,w462]),(1,[w90,w211,w115,w462,w296]),(1,[w90,w222,w422,w390,w153]),(1,[w90,w309,w456,w153,w19]),(1,[w90,w389,w422,w10,w367]),(1,[w90,w389,w422,w362,w532]),(1,[w90,w422,w309,w144,w153]),(1,[w90,w422,w483,w153,w296]),(1,[w90,w491,w309,w138,w153]),(1,[w182,w203,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_1 : b5_58_1.all (holds 14 4 prev4) = true := by decide +kernel
def b5_58_2 : List State := [(1,[w203,w422,w309,w153,w445]),(1,[w203,w514,w309,w153,w112]),(1,[w203,w514,w309,w492,w153]),(1,[w240,w309,w115,w153,w42]),(1,[w298,w301,w90,w211,w462]),(1,[w301,w10,w452,w144,w153]),(1,[w301,w10,w462,w376,w446]),(1,[w301,w58,w90,w10,w179]),(1,[w301,w90,w10,w519,w153]),(1,[w301,w90,w203,w10,w408])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_2 : b5_58_2.all (holds 14 4 prev4) = true := by decide +kernel
def b5_58_3 : List State := [(1,[w301,w90,w203,w397,w10]),(1,[w301,w90,w211,w462,w217]),(1,[w301,w90,w268,w211,w153]),(1,[w301,w90,w309,w278,w462]),(1,[w301,w90,w389,w462,w532]),(1,[w301,w90,w422,w50,w211]),(1,[w301,w90,w422,w211,w161]),(1,[w301,w203,w10,w96,w502]),(1,[w301,w203,w147,w153,w42]),(1,[w301,w203,w514,w10,w50])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_3 : b5_58_3.all (holds 14 4 prev4) = true := by decide +kernel
def b5_58_4 : List State := [(1,[w301,w211,w462,w446]),(1,[w301,w240,w10,w176]),(1,[w301,w339,w422,w211,w402]),(1,[w301,w422,w144,w153,w532]),(1,[w301,w482,w10,w518,w153]),(1,[w301,w514,w211,w153,w100]),(1,[w339,w193,w203,w309,w153]),(1,[w339,w422,w491,w211,w153]),(1,[w339,w491,w211,w115,w153]),(1,[w384,w203,w235,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_4 : b5_58_4.all (holds 14 4 prev4) = true := by decide +kernel
def b5_58_5 : List State := [(1,[w422,w10,w134,w362,w187]),(1,[w422,w482,w309,w122,w153]),(1,[w422,w482,w309,w153,w42]),(1,[w422,w514,w309,w138,w153]),(1,[w482,w309,w326,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb5_58_5 : b5_58_5.all (holds 14 4 prev4) = true := by decide +kernel
def table5 : List (List State) := [(b5_0_0 ++ b5_0_1 ++ b5_0_2 ++ b5_0_3 ++ b5_0_4),(b5_1_0 ++ b5_1_1 ++ b5_1_2 ++ b5_1_3 ++ b5_1_4 ++ b5_1_5),(b5_2_0 ++ b5_2_1 ++ b5_2_2 ++ b5_2_3 ++ b5_2_4 ++ b5_2_5),(b5_3_0 ++ b5_3_1 ++ b5_3_2 ++ b5_3_3 ++ b5_3_4),(b5_4_0 ++ b5_4_1 ++ b5_4_2 ++ b5_4_3 ++ b5_4_4 ++ b5_4_5 ++ b5_4_6),(b5_5_0 ++ b5_5_1 ++ b5_5_2 ++ b5_5_3 ++ b5_5_4 ++ b5_5_5),(b5_6_0 ++ b5_6_1 ++ b5_6_2 ++ b5_6_3 ++ b5_6_4 ++ b5_6_5),(b5_7_0 ++ b5_7_1 ++ b5_7_2 ++ b5_7_3 ++ b5_7_4 ++ b5_7_5),(b5_8_0 ++ b5_8_1 ++ b5_8_2 ++ b5_8_3 ++ b5_8_4),(b5_9_0 ++ b5_9_1 ++ b5_9_2 ++ b5_9_3 ++ b5_9_4 ++ b5_9_5 ++ b5_9_6),(b5_10_0 ++ b5_10_1 ++ b5_10_2 ++ b5_10_3 ++ b5_10_4 ++ b5_10_5),(b5_11_0 ++ b5_11_1 ++ b5_11_2 ++ b5_11_3 ++ b5_11_4),(b5_12_0 ++ b5_12_1 ++ b5_12_2 ++ b5_12_3 ++ b5_12_4 ++ b5_12_5 ++ b5_12_6),(b5_13_0 ++ b5_13_1 ++ b5_13_2 ++ b5_13_3 ++ b5_13_4 ++ b5_13_5),(b5_14_0 ++ b5_14_1 ++ b5_14_2 ++ b5_14_3 ++ b5_14_4 ++ b5_14_5 ++ b5_14_6),(b5_15_0 ++ b5_15_1 ++ b5_15_2 ++ b5_15_3 ++ b5_15_4),(b5_16_0 ++ b5_16_1 ++ b5_16_2 ++ b5_16_3 ++ b5_16_4 ++ b5_16_5 ++ b5_16_6),(b5_17_0 ++ b5_17_1 ++ b5_17_2 ++ b5_17_3 ++ b5_17_4),(b5_18_0 ++ b5_18_1 ++ b5_18_2 ++ b5_18_3 ++ b5_18_4),(b5_19_0 ++ b5_19_1 ++ b5_19_2 ++ b5_19_3 ++ b5_19_4),(b5_20_0 ++ b5_20_1 ++ b5_20_2 ++ b5_20_3 ++ b5_20_4 ++ b5_20_5 ++ b5_20_6),(b5_21_0 ++ b5_21_1 ++ b5_21_2 ++ b5_21_3 ++ b5_21_4 ++ b5_21_5 ++ b5_21_6),(b5_22_0 ++ b5_22_1 ++ b5_22_2 ++ b5_22_3 ++ b5_22_4 ++ b5_22_5),(b5_23_0 ++ b5_23_1 ++ b5_23_2 ++ b5_23_3 ++ b5_23_4 ++ b5_23_5 ++ b5_23_6),(b5_24_0 ++ b5_24_1 ++ b5_24_2 ++ b5_24_3 ++ b5_24_4 ++ b5_24_5),(b5_25_0 ++ b5_25_1 ++ b5_25_2 ++ b5_25_3 ++ b5_25_4),(b5_26_0 ++ b5_26_1 ++ b5_26_2 ++ b5_26_3 ++ b5_26_4),(b5_27_0 ++ b5_27_1 ++ b5_27_2 ++ b5_27_3 ++ b5_27_4),(b5_28_0 ++ b5_28_1 ++ b5_28_2 ++ b5_28_3 ++ b5_28_4 ++ b5_28_5),(b5_29_0 ++ b5_29_1 ++ b5_29_2 ++ b5_29_3 ++ b5_29_4 ++ b5_29_5),(b5_30_0 ++ b5_30_1 ++ b5_30_2 ++ b5_30_3 ++ b5_30_4 ++ b5_30_5 ++ b5_30_6),(b5_31_0 ++ b5_31_1 ++ b5_31_2 ++ b5_31_3),(b5_32_0 ++ b5_32_1 ++ b5_32_2 ++ b5_32_3 ++ b5_32_4),(b5_33_0 ++ b5_33_1 ++ b5_33_2 ++ b5_33_3 ++ b5_33_4 ++ b5_33_5),(b5_34_0 ++ b5_34_1 ++ b5_34_2 ++ b5_34_3 ++ b5_34_4 ++ b5_34_5),(b5_35_0 ++ b5_35_1 ++ b5_35_2 ++ b5_35_3 ++ b5_35_4),(b5_36_0 ++ b5_36_1 ++ b5_36_2 ++ b5_36_3 ++ b5_36_4 ++ b5_36_5),(b5_37_0 ++ b5_37_1 ++ b5_37_2 ++ b5_37_3 ++ b5_37_4 ++ b5_37_5),(b5_38_0 ++ b5_38_1 ++ b5_38_2 ++ b5_38_3 ++ b5_38_4 ++ b5_38_5),(b5_39_0 ++ b5_39_1 ++ b5_39_2 ++ b5_39_3 ++ b5_39_4),(b5_40_0 ++ b5_40_1 ++ b5_40_2 ++ b5_40_3 ++ b5_40_4 ++ b5_40_5),(b5_41_0 ++ b5_41_1 ++ b5_41_2 ++ b5_41_3 ++ b5_41_4 ++ b5_41_5),(b5_42_0 ++ b5_42_1 ++ b5_42_2 ++ b5_42_3 ++ b5_42_4 ++ b5_42_5),(b5_43_0 ++ b5_43_1 ++ b5_43_2 ++ b5_43_3 ++ b5_43_4 ++ b5_43_5 ++ b5_43_6),(b5_44_0 ++ b5_44_1 ++ b5_44_2 ++ b5_44_3 ++ b5_44_4 ++ b5_44_5),(b5_45_0 ++ b5_45_1 ++ b5_45_2 ++ b5_45_3 ++ b5_45_4 ++ b5_45_5),(b5_46_0 ++ b5_46_1 ++ b5_46_2 ++ b5_46_3 ++ b5_46_4 ++ b5_46_5),(b5_47_0 ++ b5_47_1 ++ b5_47_2 ++ b5_47_3 ++ b5_47_4 ++ b5_47_5 ++ b5_47_6),(b5_48_0 ++ b5_48_1 ++ b5_48_2 ++ b5_48_3 ++ b5_48_4 ++ b5_48_5 ++ b5_48_6),(b5_49_0 ++ b5_49_1 ++ b5_49_2 ++ b5_49_3 ++ b5_49_4),(b5_50_0 ++ b5_50_1 ++ b5_50_2 ++ b5_50_3 ++ b5_50_4 ++ b5_50_5),(b5_51_0 ++ b5_51_1 ++ b5_51_2 ++ b5_51_3 ++ b5_51_4 ++ b5_51_5),(b5_52_0 ++ b5_52_1 ++ b5_52_2 ++ b5_52_3 ++ b5_52_4 ++ b5_52_5 ++ b5_52_6),(b5_53_0 ++ b5_53_1 ++ b5_53_2 ++ b5_53_3 ++ b5_53_4),(b5_54_0 ++ b5_54_1 ++ b5_54_2 ++ b5_54_3 ++ b5_54_4),(b5_55_0 ++ b5_55_1 ++ b5_55_2 ++ b5_55_3 ++ b5_55_4 ++ b5_55_5 ++ b5_55_6),(b5_56_0 ++ b5_56_1 ++ b5_56_2 ++ b5_56_3 ++ b5_56_4),(b5_57_0 ++ b5_57_1 ++ b5_57_2 ++ b5_57_3 ++ b5_57_4 ++ b5_57_5),(b5_58_0 ++ b5_58_1 ++ b5_58_2 ++ b5_58_3 ++ b5_58_4 ++ b5_58_5)]
def prev5 := atBucket table5
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid5 : table5.all (fun b => b.all (holds 14 4 prev4)) = true := by
  simp only [table5,List.all_cons,List.all_nil,List.all_append,cb5_0_0,cb5_0_1,cb5_0_2,cb5_0_3,cb5_0_4,cb5_1_0,cb5_1_1,cb5_1_2,cb5_1_3,cb5_1_4,cb5_1_5,cb5_2_0,cb5_2_1,cb5_2_2,cb5_2_3,cb5_2_4,cb5_2_5,cb5_3_0,cb5_3_1,cb5_3_2,cb5_3_3,cb5_3_4,cb5_4_0,cb5_4_1,cb5_4_2,cb5_4_3,cb5_4_4,cb5_4_5,cb5_4_6,cb5_5_0,cb5_5_1,cb5_5_2,cb5_5_3,cb5_5_4,cb5_5_5,cb5_6_0,cb5_6_1,cb5_6_2,cb5_6_3,cb5_6_4,cb5_6_5,cb5_7_0,cb5_7_1,cb5_7_2,cb5_7_3,cb5_7_4,cb5_7_5,cb5_8_0,cb5_8_1,cb5_8_2,cb5_8_3,cb5_8_4,cb5_9_0,cb5_9_1,cb5_9_2,cb5_9_3,cb5_9_4,cb5_9_5,cb5_9_6,cb5_10_0,cb5_10_1,cb5_10_2,cb5_10_3,cb5_10_4,cb5_10_5,cb5_11_0,cb5_11_1,cb5_11_2,cb5_11_3,cb5_11_4,cb5_12_0,cb5_12_1,cb5_12_2,cb5_12_3,cb5_12_4,cb5_12_5,cb5_12_6,cb5_13_0,cb5_13_1,cb5_13_2,cb5_13_3,cb5_13_4,cb5_13_5,cb5_14_0,cb5_14_1,cb5_14_2,cb5_14_3,cb5_14_4,cb5_14_5,cb5_14_6,cb5_15_0,cb5_15_1,cb5_15_2,cb5_15_3,cb5_15_4,cb5_16_0,cb5_16_1,cb5_16_2,cb5_16_3,cb5_16_4,cb5_16_5,cb5_16_6,cb5_17_0,cb5_17_1,cb5_17_2,cb5_17_3,cb5_17_4,cb5_18_0,cb5_18_1,cb5_18_2,cb5_18_3,cb5_18_4,cb5_19_0,cb5_19_1,cb5_19_2,cb5_19_3,cb5_19_4,cb5_20_0,cb5_20_1,cb5_20_2,cb5_20_3,cb5_20_4,cb5_20_5,cb5_20_6,cb5_21_0,cb5_21_1,cb5_21_2,cb5_21_3,cb5_21_4,cb5_21_5,cb5_21_6,cb5_22_0,cb5_22_1,cb5_22_2,cb5_22_3,cb5_22_4,cb5_22_5,cb5_23_0,cb5_23_1,cb5_23_2,cb5_23_3,cb5_23_4,cb5_23_5,cb5_23_6,cb5_24_0,cb5_24_1,cb5_24_2,cb5_24_3,cb5_24_4,cb5_24_5,cb5_25_0,cb5_25_1,cb5_25_2,cb5_25_3,cb5_25_4,cb5_26_0,cb5_26_1,cb5_26_2,cb5_26_3,cb5_26_4,cb5_27_0,cb5_27_1,cb5_27_2,cb5_27_3,cb5_27_4,cb5_28_0,cb5_28_1,cb5_28_2,cb5_28_3,cb5_28_4,cb5_28_5,cb5_29_0,cb5_29_1,cb5_29_2,cb5_29_3,cb5_29_4,cb5_29_5,cb5_30_0,cb5_30_1,cb5_30_2,cb5_30_3,cb5_30_4,cb5_30_5,cb5_30_6,cb5_31_0,cb5_31_1,cb5_31_2,cb5_31_3,cb5_32_0,cb5_32_1,cb5_32_2,cb5_32_3,cb5_32_4,cb5_33_0,cb5_33_1,cb5_33_2,cb5_33_3,cb5_33_4,cb5_33_5,cb5_34_0,cb5_34_1,cb5_34_2,cb5_34_3,cb5_34_4,cb5_34_5,cb5_35_0,cb5_35_1,cb5_35_2,cb5_35_3,cb5_35_4,cb5_36_0,cb5_36_1,cb5_36_2,cb5_36_3,cb5_36_4,cb5_36_5,cb5_37_0,cb5_37_1,cb5_37_2,cb5_37_3,cb5_37_4,cb5_37_5,cb5_38_0,cb5_38_1,cb5_38_2,cb5_38_3,cb5_38_4,cb5_38_5,cb5_39_0,cb5_39_1,cb5_39_2,cb5_39_3,cb5_39_4,cb5_40_0,cb5_40_1,cb5_40_2,cb5_40_3,cb5_40_4,cb5_40_5,cb5_41_0,cb5_41_1,cb5_41_2,cb5_41_3,cb5_41_4,cb5_41_5,cb5_42_0,cb5_42_1,cb5_42_2,cb5_42_3,cb5_42_4,cb5_42_5,cb5_43_0,cb5_43_1,cb5_43_2,cb5_43_3,cb5_43_4,cb5_43_5,cb5_43_6,cb5_44_0,cb5_44_1,cb5_44_2,cb5_44_3,cb5_44_4,cb5_44_5,cb5_45_0,cb5_45_1,cb5_45_2,cb5_45_3,cb5_45_4,cb5_45_5,cb5_46_0,cb5_46_1,cb5_46_2,cb5_46_3,cb5_46_4,cb5_46_5,cb5_47_0,cb5_47_1,cb5_47_2,cb5_47_3,cb5_47_4,cb5_47_5,cb5_47_6,cb5_48_0,cb5_48_1,cb5_48_2,cb5_48_3,cb5_48_4,cb5_48_5,cb5_48_6,cb5_49_0,cb5_49_1,cb5_49_2,cb5_49_3,cb5_49_4,cb5_50_0,cb5_50_1,cb5_50_2,cb5_50_3,cb5_50_4,cb5_50_5,cb5_51_0,cb5_51_1,cb5_51_2,cb5_51_3,cb5_51_4,cb5_51_5,cb5_52_0,cb5_52_1,cb5_52_2,cb5_52_3,cb5_52_4,cb5_52_5,cb5_52_6,cb5_53_0,cb5_53_1,cb5_53_2,cb5_53_3,cb5_53_4,cb5_54_0,cb5_54_1,cb5_54_2,cb5_54_3,cb5_54_4,cb5_55_0,cb5_55_1,cb5_55_2,cb5_55_3,cb5_55_4,cb5_55_5,cb5_55_6,cb5_56_0,cb5_56_1,cb5_56_2,cb5_56_3,cb5_56_4,cb5_57_0,cb5_57_1,cb5_57_2,cb5_57_3,cb5_57_4,cb5_57_5,cb5_58_0,cb5_58_1,cb5_58_2,cb5_58_3,cb5_58_4,cb5_58_5,Bool.and_self]
theorem done5 : ∀ t w, (t,w) ∈ prev5 (slot t w) → w.Nodup → refused 5 t w :=
  fun t w => certify (by decide) done4 (eachBucket _ _ valid5 (slot t w)) t w
def b6_0_0 : List State := [(0,[w222,w422,w10,w115,w127,w183,w19]),(1,[w39,w90,w309,w153,w19,w376]),(1,[w39,w339,w203,w422,w309,w153]),(1,[w90,w10,w448,w127,w153,w296]),(1,[w90,w203,w389,w422,w96,w153]),(1,[w90,w203,w422,w309,w127,w189]),(1,[w90,w203,w422,w309,w130,w153]),(1,[w90,w203,w422,w309,w448,w153]),(1,[w90,w222,w422,w138,w153,w19]),(1,[w90,w339,w203,w422,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_0 : b6_0_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_0_1 : List State := [(1,[w90,w422,w10,w138,w153,w278]),(1,[w203,w389,w422,w10,w122,w153]),(1,[w203,w389,w422,w10,w153,w42]),(1,[w301,w39,w90,w203,w162,w163]),(1,[w301,w39,w90,w203,w462,w433]),(1,[w301,w39,w90,w203,w462,w532]),(1,[w301,w63,w422,w10,w153,w278]),(1,[w301,w90,w10,w115,w462,w189]),(1,[w301,w90,w10,w211,w153,w112]),(1,[w301,w90,w10,w448,w484,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_1 : b6_0_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_0_2 : List State := [(1,[w301,w90,w10,w452,w153,w278]),(1,[w301,w90,w10,w452,w456,w153]),(1,[w301,w90,w110,w422,w211,w153]),(1,[w301,w90,w203,w10,w462,w446]),(1,[w301,w90,w203,w309,w153,w462]),(1,[w301,w90,w203,w422,w10,w353]),(1,[w301,w90,w203,w422,w25,w153]),(1,[w301,w90,w203,w422,w157,w183]),(1,[w301,w90,w203,w422,w162,w516]),(1,[w301,w90,w203,w491,w10,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_2 : b6_0_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_0_3 : List State := [(1,[w301,w90,w203,w514,w10,w462]),(1,[w301,w90,w240,w10,w153,w112]),(1,[w301,w90,w389,w422,w10,w402]),(1,[w301,w90,w389,w422,w173,w19]),(1,[w301,w90,w422,w8,w153,w376]),(1,[w301,w90,w422,w10,w139,w153]),(1,[w301,w90,w422,w10,w207,w153]),(1,[w301,w90,w422,w10,w257,w278]),(1,[w301,w90,w422,w115,w153,w279]),(1,[w301,w90,w422,w153,w42,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_3 : b6_0_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_0_4 : List State := [(1,[w301,w90,w422,w211,w153,w189]),(1,[w301,w90,w422,w211,w247,w127]),(1,[w301,w90,w491,w10,w153,w376]),(1,[w301,w110,w203,w10,w153,w42]),(1,[w301,w110,w203,w444,w10,w153]),(1,[w301,w203,w10,w96,w115,w452]),(1,[w301,w203,w422,w10,w118,w129]),(1,[w301,w203,w422,w153,w157,w446]),(1,[w301,w422,w514,w10,w153,w376]),(1,[w325,w90,w203,w10,w153,w314])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_4 : b6_0_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_0_5 : List State := [(1,[w339,w203,w422,w115,w127,w157]),(1,[w339,w203,w422,w491,w10,w153]),(1,[w422,w10,w115,w344,w134,w153]),(2,[w39,w240,w309,w153,w19]),(2,[w90,w193,w203,w309,w153]),(2,[w301,w203,w235,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_0_5 : b6_0_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_1_0 : List State := [(1,[w26,w90,w203,w309,w153,w19]),(1,[w39,w90,w203,w422,w153,w363]),(1,[w39,w90,w384,w203,w10,w153]),(1,[w39,w203,w309,w153,w19,w112]),(1,[w39,w203,w309,w340,w153,w19]),(1,[w39,w203,w422,w309,w462,w19]),(1,[w39,w240,w10,w309,w153,w19]),(1,[w39,w422,w309,w122,w127,w153]),(1,[w90,w10,w309,w115,w452,w153]),(1,[w90,w203,w389,w10,w428,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_0 : b6_1_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_1_1 : List State := [(1,[w90,w203,w422,w10,w362,w183]),(1,[w90,w203,w422,w10,w362,w296]),(1,[w90,w203,w422,w309,w153,w417]),(1,[w90,w203,w422,w491,w309,w153]),(1,[w90,w203,w491,w309,w153,w19]),(1,[w90,w384,w203,w10,w115,w153]),(1,[w90,w422,w10,w115,w362,w278]),(1,[w203,w10,w115,w134,w452,w153]),(1,[w301,w39,w90,w422,w390,w153]),(1,[w301,w39,w90,w482,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_1 : b6_1_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_1_2 : List State := [(1,[w301,w39,w509,w10,w153,w19]),(1,[w301,w63,w203,w422,w10,w153]),(1,[w301,w90,w203,w10,w271]),(1,[w301,w90,w203,w10,w402,w42]),(1,[w301,w90,w203,w153,w462,w532]),(1,[w301,w90,w203,w309,w153,w112]),(1,[w301,w90,w203,w309,w492,w153]),(1,[w301,w90,w203,w422,w10,w171]),(1,[w301,w90,w203,w422,w19,w176]),(1,[w301,w90,w203,w422,w96,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_2 : b6_1_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_1_3 : List State := [(1,[w301,w90,w203,w422,w309,w173]),(1,[w301,w90,w203,w422,w532,w162]),(1,[w301,w90,w203,w444,w153,w42]),(1,[w301,w90,w209,w422,w10,w153]),(1,[w301,w90,w211,w127,w452,w153]),(1,[w301,w90,w240,w422,w10,w402]),(1,[w301,w90,w240,w422,w173,w19]),(1,[w301,w90,w389,w422,w10,w462]),(1,[w301,w203,w10,w96,w448,w127]),(1,[w301,w203,w422,w153,w42,w20])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_3 : b6_1_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_1_4 : List State := [(1,[w301,w203,w514,w10,w115,w452]),(1,[w301,w203,w514,w96,w115,w153]),(1,[w301,w325,w90,w203,w422,w162]),(1,[w301,w422,w10,w122,w134,w153]),(1,[w301,w422,w10,w134,w153,w421]),(1,[w339,w203,w422,w10,w153,w362]),(1,[w339,w203,w422,w309,w127,w153]),(2,[w90,w422,w211,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_1_4 : b6_1_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_2_0 : List State := [(1,[w3,w301,w90,w422,w138,w153]),(1,[w39,w90,w203,w422,w309,w402]),(1,[w70,w301,w90,w203,w10,w462]),(1,[w90,w203,w10,w448,w138,w153]),(1,[w90,w203,w10,w462,w296]),(1,[w90,w203,w422,w10,w138,w183]),(1,[w90,w203,w422,w10,w138,w296]),(1,[w90,w203,w422,w10,w153,w363]),(1,[w90,w203,w422,w10,w344,w362]),(1,[w90,w203,w422,w153,w532,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_0 : b6_2_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_2_1 : List State := [(1,[w90,w203,w422,w309,w40,w153]),(1,[w90,w203,w422,w309,w153,w421]),(1,[w90,w203,w422,w309,w153,w516]),(1,[w90,w309,w115,w127,w153,w42]),(1,[w90,w389,w422,w10,w115,w348]),(1,[w90,w389,w422,w10,w153,w314]),(1,[w90,w389,w422,w10,w153,w376]),(1,[w90,w389,w422,w10,w362,w19]),(1,[w90,w422,w10,w362,w278]),(1,[w203,w422,w10,w96,w153,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_1 : b6_2_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_2_2 : List State := [(1,[w203,w422,w10,w309,w153,w446]),(1,[w203,w422,w309,w122,w127,w153]),(1,[w203,w422,w309,w134,w153,w19]),(1,[w301,w10,w96,w115,w127,w462]),(1,[w301,w39,w10,w153,w19,w370]),(1,[w301,w39,w90,w203,w10,w140]),(1,[w301,w58,w90,w203,w10,w153]),(1,[w301,w90,w10,w243,w127,w153]),(1,[w301,w90,w10,w449,w127,w153]),(1,[w301,w90,w10,w462,w488,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_2 : b6_2_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_2_3 : List State := [(1,[w301,w90,w203,w10,w153,w271]),(1,[w301,w90,w203,w10,w367,w19]),(1,[w301,w90,w203,w10,w428,w138]),(1,[w301,w90,w203,w10,w448,w187]),(1,[w301,w90,w203,w96,w515,w153]),(1,[w301,w90,w203,w422,w147,w153]),(1,[w301,w90,w203,w422,w153,w373]),(1,[w301,w90,w203,w422,w462,w42]),(1,[w301,w90,w240,w422,w10,w462]),(1,[w301,w90,w422,w153,w373])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_3 : b6_2_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_2_4 : List State := [(1,[w301,w90,w422,w211,w344,w153]),(1,[w301,w203,w422,w10,w134,w278]),(1,[w301,w203,w422,w153,w42,w43]),(1,[w301,w203,w422,w309,w122,w153]),(1,[w301,w203,w422,w309,w153,w42]),(1,[w301,w203,w444,w40,w153,w19]),(1,[w301,w203,w514,w10,w448,w127]),(1,[w301,w422,w10,w122,w127,w362]),(1,[w301,w422,w10,w122,w247,w153]),(1,[w301,w422,w10,w344,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_4 : b6_2_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_2_5 : List State := [(1,[w325,w90,w389,w422,w153,w19]),(1,[w339,w203,w491,w10,w115,w127]),(1,[w422,w10,w122,w127,w348,w153]),(1,[w422,w10,w122,w247,w127,w153]),(2,[w301,w90,w211,w462,w19]),(2,[w301,w90,w389,w10,w462]),(2,[w301,w240,w10,w173,w19]),(2,[w339,w203,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_2_5 : b6_2_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_3_0 : List State := [(0,[w39,w203,w422,w115,w128,w183,w19]),(1,[w26,w90,w203,w422,w309,w153]),(1,[w39,w90,w203,w422,w309,w462]),(1,[w39,w90,w422,w211,w390,w153]),(1,[w39,w203,w422,w153,w19,w293]),(1,[w49,w301,w203,w514,w10,w153]),(1,[w90,w203,w309,w115,w452,w153]),(1,[w90,w203,w422,w10,w309,w402]),(1,[w90,w203,w422,w138,w153,w532]),(1,[w90,w203,w422,w309,w13,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_0 : b6_3_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_3_1 : List State := [(1,[w90,w203,w422,w309,w402,w153]),(1,[w90,w203,w422,w390,w115,w153]),(1,[w90,w389,w422,w10,w362]),(1,[w90,w422,w10,w127,w362,w187]),(1,[w90,w422,w10,w138,w153,w296]),(1,[w203,w235,w10,w115,w127,w153]),(1,[w203,w422,w309,w134,w153]),(1,[w203,w422,w514,w10,w153,w362]),(1,[w203,w422,w514,w309,w127,w153]),(1,[w298,w301,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_1 : b6_3_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_3_2 : List State := [(1,[w301,w39,w90,w514,w211,w153]),(1,[w301,w39,w203,w10,w52,w19]),(1,[w301,w90,w10,w462,w488]),(1,[w301,w90,w203,w10,w448,w130]),(1,[w301,w90,w203,w10,w452,w278]),(1,[w301,w90,w203,w10,w462,w465]),(1,[w301,w90,w203,w10,w462,w488]),(1,[w301,w90,w203,w40,w173,w19]),(1,[w301,w90,w203,w127,w462,w42]),(1,[w301,w90,w203,w448,w153,w157])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_2 : b6_3_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_3_3 : List State := [(1,[w301,w90,w203,w514,w10,w173]),(1,[w301,w90,w203,w514,w428,w153]),(1,[w301,w90,w211,w153,w19,w433]),(1,[w301,w90,w422,w153,w278,w42]),(1,[w301,w90,w422,w390,w153,w19]),(1,[w301,w90,w482,w10,w462,w19]),(1,[w301,w193,w203,w10,w153,w446]),(1,[w301,w203,w10,w96,w153,w462]),(1,[w301,w203,w10,w448,w127,w446]),(1,[w301,w203,w422,w10,w130,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_3 : b6_3_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_3_4 : List State := [(1,[w301,w203,w422,w514,w153,w157]),(1,[w301,w203,w444,w10,w462,w19]),(1,[w301,w325,w90,w422,w211,w153]),(2,[w90,w203,w422,w153,w363]),(2,[w90,w384,w203,w10,w153]),(2,[w301,w90,w10,w138,w462]),(2,[w301,w90,w211,w462]),(2,[w301,w203,w514,w96,w153]),(2,[w422,w309,w122,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_3_4 : b6_3_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_4_0 : List State := [(0,[w39,w422,w10,w115,w127,w183,w216]),(1,[w39,w90,w203,w309,w19,w162]),(1,[w39,w90,w422,w138,w153,w314]),(1,[w39,w90,w422,w482,w309,w153]),(1,[w39,w203,w309,w452,w153,w19]),(1,[w90,w203,w309,w452,w153]),(1,[w90,w203,w422,w10,w309,w462]),(1,[w90,w203,w422,w96,w153,w362]),(1,[w90,w203,w422,w309,w115,w402]),(1,[w90,w203,w422,w309,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_4_0 : b6_4_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_4_1 : List State := [(1,[w301,w39,w10,w483,w153,w19]),(1,[w301,w39,w90,w211,w153,w462]),(1,[w301,w39,w110,w203,w462,w19]),(1,[w301,w39,w203,w422,w514,w162]),(1,[w301,w90,w10,w115,w127,w477]),(1,[w301,w90,w203,w10,w134,w462]),(1,[w301,w90,w203,w10,w253,w153]),(1,[w301,w90,w203,w173,w462,w19]),(1,[w301,w90,w203,w422,w10,w281]),(1,[w301,w90,w203,w422,w10,w412])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_4_1 : b6_4_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_4_2 : List State := [(1,[w301,w90,w203,w428,w462,w19]),(1,[w301,w90,w203,w451,w10,w153]),(1,[w301,w90,w389,w422,w10,w173]),(1,[w301,w90,w389,w422,w428,w153]),(1,[w301,w90,w422,w10,w211,w162]),(1,[w301,w90,w514,w10,w153,w376]),(1,[w301,w203,w10,w96,w153,w112]),(1,[w301,w203,w10,w115,w452,w42]),(1,[w301,w203,w240,w514,w10,w153]),(1,[w301,w203,w422,w10,w42,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_4_2 : b6_4_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_4_3 : List State := [(1,[w301,w203,w422,w10,w93,w153]),(1,[w301,w422,w10,w96,w138,w153]),(1,[w339,w203,w422,w10,w153,w314]),(1,[w339,w203,w422,w10,w362,w19]),(1,[w422,w10,w115,w134,w153,w362]),(1,[w422,w211,w115,w122,w127,w153]),(2,[w90,w203,w422,w309,w402]),(2,[w301,w58,w90,w10,w153]),(2,[w301,w203,w96,w428,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_4_3 : b6_4_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_5_0 : List State := [(0,[w90,w203,w422,w116,w127,w153,w42]),(1,[w39,w90,w203,w309,w153,w462]),(1,[w39,w203,w240,w309,w153,w19]),(1,[w39,w203,w422,w309,w278,w19]),(1,[w90,w203,w389,w10,w462,w19]),(1,[w90,w203,w422,w10,w265,w153]),(1,[w90,w203,w422,w309,w115,w462]),(1,[w90,w203,w422,w309,w153,w293]),(1,[w90,w203,w514,w309,w153,w19]),(1,[w90,w309,w448,w127,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_0 : b6_5_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_5_1 : List State := [(1,[w90,w422,w211,w153,w362,w19]),(1,[w203,w389,w422,w10,w96,w153]),(1,[w203,w422,w309,w130,w153,w19]),(1,[w301,w39,w90,w211,w153,w20]),(1,[w301,w39,w90,w211,w153,w112]),(1,[w301,w39,w110,w203,w10,w162]),(1,[w301,w90,w10,w448,w127,w187]),(1,[w301,w90,w203,w10,w81,w19]),(1,[w301,w90,w203,w10,w115,w131]),(1,[w301,w90,w203,w10,w115,w253])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_1 : b6_5_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_5_2 : List State := [(1,[w301,w90,w203,w10,w173,w475]),(1,[w301,w90,w203,w10,w247,w462]),(1,[w301,w90,w203,w157,w462,w19]),(1,[w301,w90,w203,w422,w10,w271]),(1,[w301,w90,w203,w422,w96,w278]),(1,[w301,w90,w203,w422,w173,w433]),(1,[w301,w90,w203,w422,w173,w532]),(1,[w301,w90,w203,w422,w402,w157]),(1,[w301,w90,w203,w491,w153,w157]),(1,[w301,w90,w240,w422,w10,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_2 : b6_5_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_5_3 : List State := [(1,[w301,w90,w240,w422,w428,w153]),(1,[w301,w90,w422,w10,w144,w153]),(1,[w301,w90,w491,w10,w138,w153]),(1,[w301,w110,w203,w96,w153,w19]),(1,[w301,w203,w10,w173,w19,w100]),(1,[w301,w203,w10,w448,w134,w153]),(1,[w301,w203,w422,w10,w153,w445]),(1,[w301,w203,w514,w10,w153,w112]),(1,[w301,w240,w10,w153,w173,w19]),(1,[w301,w422,w482,w10,w122,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_3 : b6_5_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_5_4 : List State := [(1,[w301,w422,w482,w10,w153,w42]),(1,[w301,w422,w514,w10,w138,w153]),(1,[w339,w203,w422,w10,w138,w19]),(1,[w422,w10,w115,w127,w153,w327]),(2,[w90,w203,w422,w309,w462]),(2,[w90,w422,w211,w390,w153]),(2,[w301,w90,w203,w462,w465])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_5_4 : b6_5_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_6_0 : List State := [(1,[w39,w90,w203,w309,w153,w20]),(1,[w39,w90,w203,w309,w153,w112]),(1,[w39,w90,w203,w309,w492,w153]),(1,[w39,w90,w203,w422,w309,w173]),(1,[w90,w10,w115,w452,w153,w296]),(1,[w90,w203,w389,w422,w10,w138]),(1,[w90,w203,w389,w422,w153,w532]),(1,[w90,w203,w422,w10,w362,w187]),(1,[w301,w10,w96,w448,w127,w153]),(1,[w301,w21,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_0 : b6_6_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_6_1 : List State := [(1,[w301,w39,w90,w203,w40,w162]),(1,[w301,w39,w203,w10,w96,w462]),(1,[w301,w58,w90,w10,w115,w127]),(1,[w301,w58,w90,w422,w10,w153]),(1,[w301,w90,w10,w448,w127,w189]),(1,[w301,w90,w10,w462,w376]),(1,[w301,w90,w125,w203,w10,w462]),(1,[w301,w90,w203,w10,w428,w278]),(1,[w301,w90,w203,w10,w462,w314]),(1,[w301,w90,w203,w10,w462,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_1 : b6_6_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_6_2 : List State := [(1,[w301,w90,w203,w422,w10,w155]),(1,[w301,w90,w203,w422,w153,w111]),(1,[w301,w90,w203,w422,w278,w42]),(1,[w301,w90,w203,w422,w309,w162]),(1,[w301,w90,w381,w389,w10,w153]),(1,[w301,w90,w422,w10,w402,w278]),(1,[w301,w90,w422,w211,w153,w433]),(1,[w301,w90,w422,w211,w153,w532]),(1,[w301,w203,w10,w452,w153,w446]),(1,[w301,w203,w96,w428,w115,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_2 : b6_6_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_6_3 : List State := [(1,[w301,w203,w422,w10,w141,w19]),(1,[w301,w203,w422,w10,w153,w119]),(1,[w301,w240,w514,w10,w153]),(1,[w301,w389,w422,w514,w10,w153]),(1,[w301,w422,w115,w134,w153,w157]),(1,[w301,w514,w10,w115,w452,w153]),(1,[w339,w203,w514,w10,w115,w127]),(2,[w90,w422,w482,w309,w153]),(2,[w301,w90,w422,w153,w279]),(2,[w301,w90,w491,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_3 : b6_6_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_6_4 : List State := [(2,[w301,w422,w514,w211,w153]),(2,[w301,w482,w514,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_6_4 : b6_6_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_7_0 : List State := [(1,[w7,w90,w203,w422,w309,w153]),(1,[w39,w90,w389,w422,w153,w314]),(1,[w39,w90,w389,w422,w362,w19]),(1,[w39,w203,w422,w309,w122,w153]),(1,[w39,w203,w422,w309,w153,w42]),(1,[w39,w389,w422,w309,w153,w19]),(1,[w39,w422,w309,w211,w153,w19]),(1,[w90,w203,w309,w428,w153]),(1,[w90,w203,w422,w10,w138,w187]),(1,[w90,w203,w422,w10,w309,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_0 : b6_7_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_7_1 : List State := [(1,[w90,w203,w422,w10,w362,w189]),(1,[w90,w203,w422,w10,w462,w296]),(1,[w90,w203,w422,w309,w153,w362]),(1,[w90,w309,w115,w452,w153]),(1,[w90,w422,w211,w153,w19,w296]),(1,[w203,w422,w309,w153,w19,w100]),(1,[w301,w10,w448,w134,w153]),(1,[w301,w39,w90,w203,w162,w469]),(1,[w301,w39,w90,w462,w488,w19]),(1,[w301,w90,w10,w153,w278,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_1 : b6_7_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_7_2 : List State := [(1,[w301,w90,w10,w448,w153,w417]),(1,[w301,w90,w203,w10,w42,w162]),(1,[w301,w90,w203,w10,w127,w502]),(1,[w301,w90,w203,w10,w448,w452]),(1,[w301,w90,w203,w40,w428,w153]),(1,[w301,w90,w203,w96,w448,w153]),(1,[w301,w90,w203,w422,w8,w153]),(1,[w301,w90,w203,w422,w10,w367]),(1,[w301,w90,w203,w422,w362,w532]),(1,[w301,w90,w232,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_2 : b6_7_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_7_3 : List State := [(1,[w301,w90,w394,w422,w10,w153]),(1,[w301,w90,w422,w10,w138,w265]),(1,[w301,w90,w422,w10,w138,w362]),(1,[w301,w90,w422,w10,w173,w376]),(1,[w301,w90,w422,w116,w128,w153]),(1,[w301,w90,w422,w211,w153,w129]),(1,[w301,w90,w422,w428,w153,w376]),(1,[w301,w203,w10,w153,w42,w100]),(1,[w301,w203,w10,w462,w19,w446]),(1,[w301,w203,w422,w309,w96,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_3 : b6_7_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_7_4 : List State := [(1,[w301,w422,w10,w96,w153,w278]),(2,[w90,w203,w309,w153,w462]),(2,[w301,w90,w422,w241,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_7_4 : b6_7_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_8_0 : List State := [(1,[w28,w301,w90,w10,w115,w153]),(1,[w90,w193,w203,w10,w309,w153]),(1,[w90,w203,w10,w448,w153,w296]),(1,[w90,w203,w309,w492,w153,w19]),(1,[w90,w203,w422,w10,w138,w189]),(1,[w90,w203,w422,w309,w128,w153]),(1,[w90,w203,w491,w309,w115,w127]),(1,[w90,w360,w203,w422,w10,w153]),(1,[w90,w422,w211,w115,w127,w183]),(1,[w90,w422,w309,w115,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_0 : b6_8_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_8_1 : List State := [(1,[w90,w422,w309,w390,w127,w153]),(1,[w301,w10,w115,w134,w153,w42]),(1,[w301,w22,w90,w203,w10,w462]),(1,[w301,w39,w90,w203,w10,w475]),(1,[w301,w39,w90,w203,w428,w462]),(1,[w301,w39,w90,w203,w531,w462]),(1,[w301,w39,w90,w482,w462,w19]),(1,[w301,w39,w203,w240,w10,w162]),(1,[w301,w39,w203,w422,w20,w162]),(1,[w301,w39,w482,w10,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_1 : b6_8_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_8_2 : List State := [(1,[w301,w41,w90,w203,w10,w153]),(1,[w301,w90,w10,w115,w127,w478]),(1,[w301,w90,w10,w153,w278,w112]),(1,[w301,w90,w10,w247,w448,w127]),(1,[w301,w90,w10,w452,w153,w187]),(1,[w301,w90,w193,w211,w153,w19]),(1,[w301,w90,w203,w10,w153,w31]),(1,[w301,w90,w203,w10,w153,w69]),(1,[w301,w90,w203,w10,w153,w465]),(1,[w301,w90,w203,w10,w173,w100])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_2 : b6_8_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_8_3 : List State := [(1,[w301,w90,w203,w422,w138,w532]),(1,[w301,w90,w203,w437,w10,w153]),(1,[w301,w90,w203,w514,w10,w162]),(1,[w301,w90,w211,w127,w462,w19]),(1,[w301,w90,w389,w10,w448,w153]),(1,[w301,w90,w491,w10,w153,w278]),(1,[w301,w203,w10,w96,w515,w153]),(1,[w301,w203,w10,w153,w42,w111]),(1,[w301,w203,w10,w448,w517,w153]),(1,[w301,w339,w10,w115,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_3 : b6_8_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_8_4 : List State := [(1,[w301,w422,w514,w10,w153,w278]),(1,[w339,w203,w526,w10,w115,w127]),(2,[w90,w203,w309,w153,w112]),(2,[w90,w203,w309,w492,w153]),(2,[w301,w90,w193,w211,w153]),(2,[w301,w90,w211,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_8_4 : b6_8_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_9_0 : List State := [(0,[w90,w203,w422,w10,w138,w153,w42]),(1,[w1,w301,w90,w203,w10,w462]),(1,[w90,w193,w203,w309,w115,w153]),(1,[w90,w203,w422,w10,w138,w191]),(1,[w90,w203,w422,w10,w344,w138]),(1,[w90,w203,w422,w309,w452,w153]),(1,[w90,w389,w422,w10,w344,w127]),(1,[w90,w422,w309,w115,w247,w153]),(1,[w203,w422,w309,w153,w19,w42]),(1,[w301,w39,w240,w153,w157,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_0 : b6_9_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_9_1 : List State := [(1,[w301,w55,w90,w203,w10,w462]),(1,[w301,w90,w10,w211,w448,w153]),(1,[w301,w90,w203,w10,w81,w153]),(1,[w301,w90,w203,w10,w127,w119]),(1,[w301,w90,w203,w10,w127,w456]),(1,[w301,w90,w203,w115,w452,w532]),(1,[w301,w90,w203,w115,w462,w42]),(1,[w301,w90,w203,w422,w10,w141]),(1,[w301,w90,w203,w422,w14,w153]),(1,[w301,w90,w203,w434,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_1 : b6_9_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_9_2 : List State := [(1,[w301,w90,w203,w462,w475,w19]),(1,[w301,w90,w203,w462,w532]),(1,[w301,w90,w240,w10,w448,w153]),(1,[w301,w90,w389,w422,w10,w162]),(1,[w301,w90,w422,w10,w153,w279]),(1,[w301,w90,w422,w10,w257,w189]),(1,[w301,w90,w422,w10,w362,w376]),(1,[w301,w90,w422,w444,w211,w153]),(1,[w301,w90,w482,w10,w127,w462]),(1,[w301,w90,w482,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_2 : b6_9_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_9_3 : List State := [(1,[w301,w90,w514,w10,w138,w153]),(1,[w301,w203,w10,w122,w153,w42]),(1,[w301,w203,w235,w10,w115,w153]),(1,[w301,w203,w422,w514,w309,w153]),(1,[w301,w203,w444,w10,w153,w42]),(1,[w301,w339,w203,w10,w115,w452]),(1,[w301,w422,w10,w122,w348,w153]),(1,[w301,w422,w10,w134,w153,w376]),(1,[w301,w422,w10,w211,w153,w446]),(1,[w318,w90,w203,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_3 : b6_9_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_9_4 : List State := [(1,[w339,w203,w10,w115,w448,w127]),(1,[w339,w203,w422,w10,w138,w153]),(1,[w339,w203,w422,w428,w115,w127]),(1,[w339,w491,w10,w115,w127,w153]),(1,[w422,w309,w115,w127,w134,w153]),(2,[w203,w422,w309,w122,w153]),(2,[w203,w422,w309,w153,w42]),(2,[w301,w90,w10,w153,w507]),(2,[w301,w90,w10,w211,w462]),(2,[w301,w90,w240,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_9_4 : b6_9_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_10_0 : List State := [(1,[w39,w339,w203,w491,w153,w19]),(1,[w90,w203,w10,w153,w362,w42]),(1,[w90,w203,w309,w127,w153,w42]),(1,[w90,w203,w389,w422,w10,w278]),(1,[w90,w203,w422,w309,w115,w348]),(1,[w90,w203,w422,w309,w153,w314]),(1,[w90,w203,w422,w309,w153,w376]),(1,[w90,w203,w422,w309,w326,w153]),(1,[w90,w211,w115,w127,w153,w462]),(1,[w90,w389,w422,w10,w153,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_0 : b6_10_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_10_1 : List State := [(1,[w90,w422,w10,w115,w362,w189]),(1,[w90,w422,w211,w116,w127,w153]),(1,[w90,w422,w211,w127,w153,w421]),(1,[w90,w422,w482,w10,w153,w362]),(1,[w90,w422,w482,w309,w127,w153]),(1,[w203,w422,w10,w96,w138,w153]),(1,[w301,w39,w90,w10,w456,w153]),(1,[w301,w39,w203,w153,w100,w20]),(1,[w301,w39,w339,w203,w10,w462]),(1,[w301,w39,w482,w10,w153,w314])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_1 : b6_10_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_10_2 : List State := [(1,[w301,w39,w482,w10,w362,w19]),(1,[w301,w39,w482,w10,w488,w19]),(1,[w301,w90,w10,w115,w128,w462]),(1,[w301,w90,w10,w115,w452,w402]),(1,[w301,w90,w10,w115,w452,w485]),(1,[w301,w90,w10,w115,w496,w153]),(1,[w301,w90,w203,w10,w115,w477]),(1,[w301,w90,w203,w10,w173,w42]),(1,[w301,w90,w203,w10,w448,w129]),(1,[w301,w90,w203,w211,w115,w452])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_2 : b6_10_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_10_3 : List State := [(1,[w301,w90,w203,w309,w448,w153]),(1,[w301,w90,w203,w422,w153,w176]),(1,[w301,w90,w203,w422,w390,w153]),(1,[w301,w90,w203,w427,w10,w153]),(1,[w301,w90,w203,w428,w127,w462]),(1,[w301,w90,w203,w482,w10,w462]),(1,[w301,w90,w222,w422,w211,w153]),(1,[w301,w90,w240,w422,w10,w162]),(1,[w301,w90,w422,w10,w138,w376]),(1,[w301,w90,w422,w10,w153,w412])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_3 : b6_10_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_10_4 : List State := [(1,[w301,w90,w422,w10,w241,w153]),(1,[w301,w90,w422,w153,w532,w376]),(1,[w301,w90,w422,w241,w115,w153]),(1,[w301,w90,w422,w390,w153]),(1,[w301,w90,w482,w10,w462]),(1,[w301,w90,w491,w211,w127,w153]),(1,[w301,w182,w203,w422,w10,w153]),(1,[w301,w203,w422,w10,w153,w327]),(1,[w301,w203,w422,w96,w153,w532]),(1,[w301,w240,w10,w153,w19,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_4 : b6_10_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_10_5 : List State := [(1,[w301,w240,w422,w10,w153,w183]),(1,[w301,w339,w193,w203,w10,w153]),(1,[w301,w339,w203,w10,w448,w127]),(1,[w301,w389,w422,w10,w134,w153]),(1,[w301,w422,w10,w96,w211,w153]),(1,[w301,w422,w10,w116,w134,w153]),(1,[w301,w422,w482,w10,w96,w153]),(1,[w301,w422,w514,w211,w127,w153]),(1,[w301,w482,w514,w10,w127,w153]),(1,[w301,w514,w428,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_5 : b6_10_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_10_6 : List State := [(1,[w339,w203,w422,w10,w115,w417]),(2,[w301,w90,w422,w211,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_10_6 : b6_10_6.all (holds 14 5 prev5) = true := by decide +kernel
def b6_11_0 : List State := [(1,[w17,w301,w90,w203,w10,w462]),(1,[w39,w90,w309,w211,w153,w19]),(1,[w39,w203,w422,w309,w153,w315]),(1,[w49,w301,w90,w422,w211,w153]),(1,[w90,w146,w203,w422,w309,w153]),(1,[w90,w203,w309,w428,w153,w19]),(1,[w90,w203,w389,w10,w127,w462]),(1,[w90,w203,w389,w10,w153,w42]),(1,[w90,w203,w422,w10,w278,w296]),(1,[w90,w203,w422,w309,w153,w363])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_0 : b6_11_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_11_1 : List State := [(1,[w90,w203,w422,w309,w278]),(1,[w90,w211,w115,w127,w153,w112]),(1,[w90,w309,w115,w452,w153,w19]),(1,[w90,w422,w10,w344,w247,w127]),(1,[w90,w422,w115,w127,w153,w279]),(1,[w90,w422,w211,w115,w257,w153]),(1,[w90,w422,w309,w153,w19,w376]),(1,[w203,w422,w309,w96,w115,w153]),(1,[w203,w422,w514,w10,w138,w153]),(1,[w301,w10,w448,w134,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_1 : b6_11_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_11_2 : List State := [(1,[w301,w39,w90,w203,w502,w19]),(1,[w301,w39,w110,w203,w422,w162]),(1,[w301,w39,w203,w96,w153,w20]),(1,[w301,w39,w240,w10,w19,w162]),(1,[w301,w39,w482,w10,w138,w19]),(1,[w301,w39,w482,w514,w153,w19]),(1,[w301,w90,w10,w115,w127,w271]),(1,[w301,w90,w10,w115,w452,w462]),(1,[w301,w90,w10,w127,w138,w462]),(1,[w301,w90,w113,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_2 : b6_11_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_11_3 : List State := [(1,[w301,w90,w203,w10,w112,w162]),(1,[w301,w90,w203,w10,w448,w456]),(1,[w301,w90,w203,w211,w448,w127]),(1,[w301,w90,w203,w418,w10,w153]),(1,[w301,w90,w203,w422,w10,w265]),(1,[w301,w90,w203,w422,w10,w488]),(1,[w301,w90,w203,w458,w10,w153]),(1,[w301,w90,w203,w491,w309,w153]),(1,[w301,w90,w389,w422,w10,w412]),(1,[w301,w90,w422,w138,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_3 : b6_11_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_11_4 : List State := [(1,[w301,w90,w422,w211,w134,w153]),(1,[w301,w90,w491,w10,w211,w153]),(1,[w301,w240,w422,w10,w122,w153]),(1,[w301,w240,w422,w10,w153,w42]),(1,[w301,w339,w203,w526,w10,w153]),(1,[w301,w422,w514,w10,w211,w153]),(1,[w312,w90,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_11_4 : b6_11_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_12_0 : List State := [(1,[w39,w203,w422,w309,w96,w153]),(1,[w39,w240,w10,w153,w362,w19]),(1,[w39,w240,w309,w127,w153,w19]),(1,[w90,w203,w10,w115,w344,w462]),(1,[w90,w203,w422,w10,w309,w162]),(1,[w90,w203,w422,w96,w138,w153]),(1,[w90,w203,w422,w138,w153,w157]),(1,[w90,w203,w422,w309,w349,w153]),(1,[w90,w203,w422,w309,w428,w153]),(1,[w90,w203,w422,w309,w531,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_0 : b6_12_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_12_1 : List State := [(1,[w90,w309,w115,w448,w127,w153]),(1,[w90,w389,w422,w10,w278,w19]),(1,[w90,w389,w422,w211,w127,w153]),(1,[w203,w389,w422,w514,w10,w153]),(1,[w203,w422,w10,w134,w153,w362]),(1,[w203,w422,w309,w340,w153]),(1,[w301,w24,w90,w203,w10,w462]),(1,[w301,w39,w90,w203,w444,w162]),(1,[w301,w39,w482,w10,w531,w153]),(1,[w301,w90,w193,w203,w10,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_1 : b6_12_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_12_2 : List State := [(1,[w301,w90,w203,w10,w348,w462]),(1,[w301,w90,w203,w10,w362,w42]),(1,[w301,w90,w203,w10,w452,w189]),(1,[w301,w90,w203,w10,w494,w127]),(1,[w301,w90,w203,w96,w115,w462]),(1,[w301,w90,w203,w173,w19,w433]),(1,[w301,w90,w203,w173,w19,w532]),(1,[w301,w90,w203,w432,w10,w153]),(1,[w301,w90,w203,w444,w153,w433]),(1,[w301,w90,w203,w514,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_2 : b6_12_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_12_3 : List State := [(1,[w301,w90,w422,w10,w212,w153]),(1,[w301,w90,w422,w10,w462,w488]),(1,[w301,w90,w422,w127,w153,w373]),(1,[w301,w90,w422,w211,w127,w362]),(1,[w301,w90,w422,w211,w247,w153]),(1,[w301,w90,w422,w428,w138,w153]),(1,[w301,w90,w491,w509,w10,w153]),(1,[w301,w90,w514,w10,w153,w278]),(1,[w301,w90,w514,w211,w153]),(1,[w301,w110,w203,w514,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_3 : b6_12_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_12_4 : List State := [(1,[w301,w203,w422,w10,w138,w144]),(1,[w301,w203,w422,w10,w402,w446]),(1,[w301,w203,w422,w10,w517,w153]),(1,[w301,w203,w422,w173,w19,w446]),(1,[w301,w203,w422,w428,w515,w153]),(1,[w301,w339,w203,w10,w153,w462]),(1,[w301,w482,w10,w127,w153,w42]),(1,[w303,w90,w203,w422,w10,w153]),(2,[w301,w90,w10,w278,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_12_4 : b6_12_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_13_0 : List State := [(1,[w5,w301,w90,w203,w10,w462]),(1,[w9,w301,w90,w203,w422,w402]),(1,[w39,w90,w203,w309,w153,w117]),(1,[w39,w90,w203,w309,w153,w162]),(1,[w39,w110,w203,w309,w153,w19]),(1,[w90,w10,w247,w448,w127,w153]),(1,[w90,w203,w422,w309,w12,w153]),(1,[w90,w389,w422,w10,w115,w257]),(1,[w90,w389,w422,w10,w153,w296]),(1,[w90,w389,w422,w10,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_0 : b6_13_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_13_1 : List State := [(1,[w90,w422,w10,w127,w278,w187]),(1,[w90,w422,w211,w115,w127,w187]),(1,[w203,w422,w10,w153,w362,w446]),(1,[w203,w422,w309,w127,w153,w446]),(1,[w301,w10,w115,w127,w462,w446]),(1,[w301,w10,w122,w127,w452,w153]),(1,[w301,w39,w110,w422,w211,w153]),(1,[w301,w39,w203,w10,w462,w446]),(1,[w301,w39,w240,w10,w153,w20]),(1,[w301,w39,w394,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_1 : b6_13_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_13_2 : List State := [(1,[w301,w39,w482,w153,w19,w20]),(1,[w301,w88,w203,w422,w10,w153]),(1,[w301,w90,w115,w127,w462,w42]),(1,[w301,w90,w193,w203,w10,w462]),(1,[w301,w90,w203,w10,w138,w42]),(1,[w301,w90,w203,w10,w173,w176]),(1,[w301,w90,w203,w10,w398,w19]),(1,[w301,w90,w203,w10,w462,w475]),(1,[w301,w90,w203,w211,w153,w462]),(1,[w301,w90,w203,w422,w71,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_2 : b6_13_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_13_3 : List State := [(1,[w301,w90,w203,w422,w162,w163]),(1,[w301,w90,w203,w422,w462,w532]),(1,[w301,w90,w203,w491,w492,w153]),(1,[w301,w90,w203,w514,w153,w42]),(1,[w301,w90,w211,w153,w462]),(1,[w301,w90,w339,w422,w211,w153]),(1,[w301,w90,w389,w10,w115,w462]),(1,[w301,w90,w389,w422,w211,w153]),(1,[w301,w90,w422,w10,w211,w362]),(1,[w301,w90,w422,w211,w153,w217])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_3 : b6_13_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_13_4 : List State := [(1,[w301,w90,w422,w211,w223,w153]),(1,[w301,w99,w203,w422,w10,w153]),(1,[w301,w193,w203,w235,w10,w153]),(1,[w301,w203,w10,w96,w448,w153]),(1,[w301,w203,w10,w134,w153,w462]),(1,[w301,w203,w10,w134,w518,w153]),(1,[w301,w240,w514,w10,w115,w153]),(1,[w301,w339,w203,w10,w153,w112]),(1,[w301,w422,w10,w115,w134,w187]),(1,[w339,w203,w491,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_13_4 : b6_13_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_14_0 : List State := [(1,[w39,w90,w203,w309,w402,w19]),(1,[w39,w203,w309,w153,w19,w446]),(1,[w39,w203,w422,w514,w309,w153]),(1,[w39,w240,w10,w153,w19,w296]),(1,[w90,w10,w115,w127,w153,w327]),(1,[w90,w10,w309,w115,w127,w462]),(1,[w90,w193,w211,w115,w127,w153]),(1,[w90,w193,w384,w203,w10,w153]),(1,[w90,w203,w10,w448,w127,w348]),(1,[w90,w389,w422,w10,w115,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_0 : b6_14_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_14_1 : List State := [(1,[w90,w389,w422,w10,w278]),(1,[w90,w422,w211,w115,w127,w189]),(1,[w90,w422,w309,w153,w376]),(1,[w203,w422,w309,w340,w127,w153]),(1,[w301,w10,w115,w452,w518,w153]),(1,[w301,w39,w10,w144,w153,w19]),(1,[w301,w39,w90,w203,w462,w216]),(1,[w301,w39,w203,w10,w96,w162]),(1,[w301,w39,w203,w462,w19,w446]),(1,[w301,w90,w10,w211,w115,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_1 : b6_14_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_14_2 : List State := [(1,[w301,w90,w10,w448,w128,w153]),(1,[w301,w90,w203,w10,w19,w469]),(1,[w301,w90,w203,w10,w309,w462]),(1,[w301,w90,w203,w127,w462,w532]),(1,[w301,w90,w203,w153,w42,w433]),(1,[w301,w90,w203,w153,w42,w532]),(1,[w301,w90,w203,w211,w153,w112]),(1,[w301,w90,w203,w422,w40,w173]),(1,[w301,w90,w211,w115,w462,w19]),(1,[w301,w90,w211,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_2 : b6_14_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_14_3 : List State := [(1,[w301,w90,w240,w10,w115,w462]),(1,[w301,w90,w240,w422,w211,w153]),(1,[w301,w90,w275,w422,w10,w153]),(1,[w301,w90,w389,w422,w153,w42]),(1,[w301,w90,w389,w491,w10,w153]),(1,[w301,w90,w422,w10,w353,w153]),(1,[w301,w90,w422,w153,w278,w532]),(1,[w301,w90,w422,w211,w115,w187]),(1,[w301,w90,w422,w483,w153,w19]),(1,[w301,w90,w514,w211,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_3 : b6_14_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_14_4 : List State := [(1,[w301,w193,w10,w115,w134,w153]),(1,[w301,w203,w10,w134,w153,w112]),(1,[w301,w203,w422,w10,w350,w153]),(1,[w301,w203,w422,w153,w42,w446]),(1,[w301,w203,w491,w10,w153,w446]),(1,[w301,w203,w514,w10,w448,w153]),(1,[w301,w339,w203,w422,w10,w402]),(1,[w301,w339,w203,w422,w173,w19]),(1,[w301,w422,w10,w134,w138,w153]),(1,[w325,w90,w422,w10,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_4 : b6_14_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_14_5 : List State := [(1,[w339,w203,w422,w340,w115,w127]),(1,[w339,w203,w491,w10,w115,w153]),(2,[w203,w422,w309,w96,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_14_5 : b6_14_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_15_0 : List State := [(1,[w39,w90,w203,w309,w448,w153]),(1,[w39,w90,w203,w422,w390,w153]),(1,[w39,w110,w203,w422,w309,w153]),(1,[w39,w203,w309,w96,w153,w19]),(1,[w39,w422,w309,w153,w278,w19]),(1,[w39,w482,w309,w153,w19]),(1,[w90,w203,w10,w153,w462,w296]),(1,[w90,w203,w389,w422,w153,w157]),(1,[w90,w203,w422,w309,w138,w153]),(1,[w90,w222,w422,w10,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_0 : b6_15_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_15_1 : List State := [(1,[w90,w339,w203,w422,w309,w153]),(1,[w90,w389,w222,w422,w10,w153]),(1,[w90,w422,w115,w127,w153,w224]),(1,[w90,w422,w211,w115,w153,w417]),(1,[w90,w422,w211,w127,w153,w362]),(1,[w301,w39,w90,w10,w162,w376]),(1,[w301,w39,w90,w203,w10,w81]),(1,[w301,w39,w90,w203,w157,w462]),(1,[w301,w39,w203,w422,w162,w446]),(1,[w301,w39,w482,w40,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_1 : b6_15_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_15_2 : List State := [(1,[w301,w90,w10,w138,w153,w462]),(1,[w301,w90,w10,w448,w452,w153]),(1,[w301,w90,w203,w10,w456,w19]),(1,[w301,w90,w203,w96,w173,w19]),(1,[w301,w90,w203,w153,w42,w445]),(1,[w301,w90,w203,w235,w10,w153]),(1,[w301,w90,w203,w268,w10,w278]),(1,[w301,w90,w203,w309,w115,w462]),(1,[w301,w90,w203,w422,w10,w140]),(1,[w301,w90,w203,w422,w10,w167])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_2 : b6_15_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_15_3 : List State := [(1,[w301,w90,w203,w422,w309,w362]),(1,[w301,w90,w203,w491,w10,w502]),(1,[w301,w90,w240,w422,w153,w42]),(1,[w301,w90,w240,w491,w10,w153]),(1,[w301,w90,w422,w4,w211,w153]),(1,[w301,w90,w422,w10,w462,w376]),(1,[w301,w90,w422,w211,w153,w157]),(1,[w301,w90,w422,w428,w153,w278]),(1,[w301,w90,w428,w115,w127,w462]),(1,[w301,w90,w514,w10,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_3 : b6_15_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_15_4 : List State := [(1,[w301,w203,w10,w96,w462]),(1,[w301,w203,w422,w40,w153,w20]),(1,[w301,w203,w422,w211,w122,w153]),(1,[w301,w203,w422,w514,w515,w153]),(1,[w301,w339,w203,w422,w10,w462]),(1,[w301,w339,w422,w211,w153,w19]),(1,[w301,w422,w122,w127,w153,w532]),(1,[w339,w203,w422,w10,w115,w257]),(1,[w339,w203,w422,w10,w153,w296]),(1,[w422,w211,w115,w127,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_15_4 : b6_15_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_16_0 : List State := [(1,[w39,w90,w203,w491,w309,w153]),(1,[w39,w422,w309,w390,w153,w19]),(1,[w90,w203,w309,w115,w153,w42]),(1,[w90,w203,w309,w153,w19,w112]),(1,[w90,w203,w422,w10,w390,w153]),(1,[w90,w203,w422,w309,w462,w19]),(1,[w90,w240,w422,w10,w153,w362]),(1,[w90,w240,w422,w309,w127,w153]),(1,[w90,w422,w211,w390,w153,w19]),(1,[w90,w422,w309,w115,w348,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_0 : b6_16_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_16_1 : List State := [(1,[w90,w422,w309,w122,w127,w153]),(1,[w203,w389,w422,w10,w134,w153]),(1,[w203,w422,w10,w96,w153,w296]),(1,[w203,w514,w428,w115,w127,w153]),(1,[w301,w39,w90,w203,w10,w176]),(1,[w301,w39,w203,w514,w428,w153]),(1,[w301,w39,w482,w10,w462,w19]),(1,[w301,w90,w10,w138,w153,w112]),(1,[w301,w90,w10,w448,w153,w376]),(1,[w301,w90,w193,w203,w10,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_1 : b6_16_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_16_2 : List State := [(1,[w301,w90,w203,w10,w162,w516]),(1,[w301,w90,w203,w10,w462,w100]),(1,[w301,w90,w203,w96,w452,w153]),(1,[w301,w90,w203,w153,w157,w462]),(1,[w301,w90,w203,w396,w10,w153]),(1,[w301,w90,w203,w422,w10,w165]),(1,[w301,w90,w203,w462,w465,w19]),(1,[w301,w90,w381,w203,w10,w153]),(1,[w301,w90,w389,w10,w173,w19]),(1,[w301,w90,w422,w96,w241,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_2 : b6_16_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_16_3 : List State := [(1,[w301,w90,w422,w211,w483,w153]),(1,[w301,w149,w203,w10,w153,w19]),(1,[w301,w203,w10,w428,w122,w153]),(1,[w301,w203,w10,w428,w153,w42]),(1,[w301,w203,w422,w10,w122,w402]),(1,[w301,w240,w422,w10,w96,w153]),(1,[w301,w338,w203,w422,w10,w153]),(1,[w301,w339,w422,w482,w10,w153]),(1,[w301,w422,w10,w138,w144,w153]),(1,[w301,w422,w211,w115,w122,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_3 : b6_16_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_16_4 : List State := [(1,[w318,w90,w203,w422,w10,w153]),(1,[w325,w339,w203,w422,w153,w19]),(1,[w339,w203,w10,w115,w127,w42]),(1,[w339,w203,w422,w10,w115,w362]),(2,[w203,w422,w514,w309,w153]),(2,[w301,w90,w203,w309,w462]),(2,[w301,w240,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_16_4 : b6_16_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_17_0 : List State := [(1,[w39,w90,w389,w422,w278,w19]),(1,[w39,w309,w115,w134,w153,w19]),(1,[w90,w203,w309,w153,w42]),(1,[w90,w203,w422,w309,w344,w127]),(1,[w90,w203,w422,w444,w309,w153]),(1,[w90,w422,w115,w127,w153,w293]),(1,[w90,w422,w309,w344,w127,w153]),(1,[w203,w422,w514,w10,w153,w296]),(1,[w301,w10,w115,w127,w134,w462]),(1,[w301,w39,w90,w203,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_0 : b6_17_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_17_1 : List State := [(1,[w301,w39,w203,w428,w462,w19]),(1,[w301,w39,w339,w203,w462,w19]),(1,[w301,w90,w10,w115,w138,w462]),(1,[w301,w90,w10,w127,w153,w507]),(1,[w301,w90,w10,w211,w173,w19]),(1,[w301,w90,w10,w278,w462,w19]),(1,[w301,w90,w10,w428,w483,w153]),(1,[w301,w90,w203,w10,w19,w176]),(1,[w301,w90,w203,w10,w115,w271]),(1,[w301,w90,w203,w10,w433,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_1 : b6_17_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_17_2 : List State := [(1,[w301,w90,w203,w10,w462,w296]),(1,[w301,w90,w203,w40,w153,w42]),(1,[w301,w90,w203,w153,w157,w112]),(1,[w301,w90,w203,w287,w10,w153]),(1,[w301,w90,w203,w422,w138,w157]),(1,[w301,w90,w203,w422,w278,w532]),(1,[w301,w90,w203,w428,w462]),(1,[w301,w90,w203,w514,w10,w362]),(1,[w301,w90,w227,w422,w10,w153]),(1,[w301,w90,w240,w10,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_2 : b6_17_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_17_3 : List State := [(1,[w301,w90,w389,w10,w452,w153]),(1,[w301,w90,w389,w422,w390,w153]),(1,[w301,w90,w422,w10,w153,w488]),(1,[w301,w90,w422,w10,w362,w278]),(1,[w301,w90,w422,w211,w258,w153]),(1,[w301,w203,w10,w118,w452,w19]),(1,[w301,w203,w422,w10,w122,w462]),(1,[w301,w203,w422,w115,w134,w157]),(1,[w301,w422,w10,w115,w350,w153]),(1,[w301,w422,w10,w122,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_3 : b6_17_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_17_4 : List State := [(1,[w301,w422,w10,w134,w153,w278]),(1,[w301,w422,w10,w153,w278,w446]),(1,[w301,w422,w482,w514,w10,w153]),(1,[w339,w203,w422,w10,w362]),(2,[w90,w203,w309,w448,w153]),(2,[w90,w203,w422,w390,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_17_4 : b6_17_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_18_0 : List State := [(1,[w15,w26,w301,w90,w10,w153]),(1,[w39,w90,w389,w422,w211,w153]),(1,[w39,w203,w422,w309,w153,w433]),(1,[w39,w240,w309,w115,w153,w19]),(1,[w39,w422,w482,w309,w153,w19]),(1,[w70,w301,w90,w422,w211,w153]),(1,[w90,w10,w309,w448,w127,w153]),(1,[w90,w203,w222,w422,w309,w153]),(1,[w90,w203,w309,w40,w153,w19]),(1,[w90,w203,w422,w96,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_0 : b6_18_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_18_1 : List State := [(1,[w90,w203,w422,w153,w19,w293]),(1,[w90,w203,w422,w309,w11,w153]),(1,[w90,w203,w422,w309,w153,w278]),(1,[w90,w384,w203,w10,w127,w153]),(1,[w301,w10,w115,w122,w452,w153]),(1,[w301,w39,w90,w203,w491,w162]),(1,[w301,w39,w240,w153,w19,w532]),(1,[w301,w39,w339,w203,w10,w162]),(1,[w301,w39,w422,w10,w144,w153]),(1,[w301,w58,w90,w10,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_1 : b6_18_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_18_2 : List State := [(1,[w301,w90,w10,w127,w153,w89]),(1,[w301,w90,w10,w211,w452,w153]),(1,[w301,w90,w203,w10,w462,w42]),(1,[w301,w90,w203,w10,w462,w469]),(1,[w301,w90,w203,w222,w10,w462]),(1,[w301,w90,w203,w309,w173,w19]),(1,[w301,w90,w203,w422,w10,w159]),(1,[w301,w90,w203,w422,w42,w176]),(1,[w301,w90,w203,w514,w96,w153]),(1,[w301,w90,w230,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_2 : b6_18_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_18_3 : List State := [(1,[w301,w90,w240,w10,w452,w153]),(1,[w301,w90,w389,w422,w10,w362]),(1,[w301,w90,w422,w115,w153,w373]),(1,[w301,w90,w422,w482,w10,w402]),(1,[w301,w90,w422,w482,w173,w19]),(1,[w301,w203,w10,w96,w115,w462]),(1,[w301,w203,w96,w428,w115,w153]),(1,[w301,w203,w422,w10,w340,w153]),(1,[w301,w203,w422,w309,w134,w153]),(1,[w301,w203,w514,w10,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_3 : b6_18_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_18_4 : List State := [(1,[w301,w203,w514,w96,w127,w153]),(1,[w301,w240,w10,w127,w173,w19]),(1,[w301,w339,w203,w422,w10,w173]),(1,[w301,w339,w203,w422,w428,w153]),(1,[w301,w422,w10,w123,w127,w153]),(1,[w301,w482,w10,w115,w153,w42]),(1,[w325,w90,w389,w10,w153,w19]),(1,[w422,w10,w115,w134,w153,w296]),(2,[w90,w203,w491,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_18_4 : b6_18_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_19_0 : List State := [(1,[w39,w90,w203,w10,w309,w462]),(1,[w39,w90,w309,w153,w278,w19]),(1,[w39,w203,w422,w309,w153,w129]),(1,[w90,w203,w309,w452,w153,w19]),(1,[w90,w203,w422,w10,w153,w191]),(1,[w90,w203,w422,w10,w348,w362]),(1,[w90,w203,w491,w10,w309,w153]),(1,[w90,w389,w422,w10,w247,w127]),(1,[w90,w422,w309,w138,w153]),(1,[w203,w422,w309,w115,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_0 : b6_19_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_19_1 : List State := [(1,[w298,w301,w90,w422,w211,w153]),(1,[w301,w39,w90,w203,w400,w422]),(1,[w301,w39,w90,w203,w422,w469]),(1,[w301,w39,w90,w211,w115,w462]),(1,[w301,w39,w90,w422,w483,w153]),(1,[w301,w90,w10,w115,w452,w478]),(1,[w301,w90,w10,w456,w153]),(1,[w301,w90,w203,w10,w52,w112]),(1,[w301,w90,w203,w10,w425,w153]),(1,[w301,w90,w203,w10,w456,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_1 : b6_19_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_19_2 : List State := [(1,[w301,w90,w203,w96,w428,w153]),(1,[w301,w90,w203,w309,w452,w153]),(1,[w301,w90,w203,w422,w153,w445]),(1,[w301,w90,w203,w422,w173,w216]),(1,[w301,w90,w203,w462,w19,w42]),(1,[w301,w90,w240,w422,w10,w362]),(1,[w301,w90,w389,w422,w96,w153]),(1,[w301,w90,w422,w10,w278,w376]),(1,[w301,w90,w422,w211,w348,w153]),(1,[w301,w90,w422,w482,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_2 : b6_19_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_19_3 : List State := [(1,[w301,w203,w422,w10,w135,w153]),(1,[w301,w203,w422,w10,w153,w131]),(1,[w301,w203,w422,w526,w10,w153]),(1,[w301,w339,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_19_3 : b6_19_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_20_0 : List State := [(1,[w39,w90,w309,w390,w153,w19]),(1,[w90,w203,w115,w127,w157,w462]),(1,[w90,w203,w309,w448,w127,w153]),(1,[w90,w203,w422,w211,w153,w362]),(1,[w90,w203,w422,w309,w118,w153]),(1,[w90,w203,w422,w309,w153,w100]),(1,[w90,w203,w422,w309,w278,w19]),(1,[w90,w203,w422,w390,w127,w153]),(1,[w90,w203,w491,w309,w115,w153]),(1,[w90,w381,w203,w389,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_0 : b6_20_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_20_1 : List State := [(1,[w90,w422,w10,w115,w278,w189]),(1,[w90,w422,w309,w127,w257,w153]),(1,[w203,w422,w10,w134,w138,w153]),(1,[w203,w422,w10,w309,w122,w153]),(1,[w203,w422,w10,w309,w153,w42]),(1,[w301,w39,w90,w422,w211,w402]),(1,[w301,w39,w240,w10,w153,w162]),(1,[w301,w39,w275,w10,w153,w19]),(1,[w301,w39,w482,w10,w278,w19]),(1,[w301,w44,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_1 : b6_20_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_20_2 : List State := [(1,[w301,w90,w10,w115,w153,w87]),(1,[w301,w90,w10,w127,w278,w462]),(1,[w301,w90,w10,w127,w462,w477]),(1,[w301,w90,w10,w153,w462,w488]),(1,[w301,w90,w10,w247,w448,w153]),(1,[w301,w90,w203,w10,w127,w89]),(1,[w301,w90,w203,w10,w167,w19]),(1,[w301,w90,w203,w10,w452,w456]),(1,[w301,w90,w203,w10,w453,w153]),(1,[w301,w90,w203,w115,w462,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_2 : b6_20_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_20_3 : List State := [(1,[w301,w90,w203,w422,w428,w402]),(1,[w301,w90,w203,w441,w10,w153]),(1,[w301,w90,w211,w115,w127,w462]),(1,[w301,w90,w211,w153,w19,w112]),(1,[w301,w90,w240,w422,w96,w153]),(1,[w301,w90,w389,w10,w428,w153]),(1,[w301,w90,w422,w211,w153,w216]),(1,[w301,w203,w10,w153,w42,w433]),(1,[w301,w203,w422,w10,w518,w153]),(1,[w301,w203,w422,w134,w153,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_3 : b6_20_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_20_4 : List State := [(1,[w301,w203,w444,w10,w153,w433]),(1,[w301,w482,w10,w40,w153,w19]),(1,[w325,w90,w203,w309,w153,w19]),(1,[w325,w203,w491,w10,w153,w19]),(1,[w339,w203,w389,w422,w10,w153]),(2,[w90,w389,w422,w211,w153]),(2,[w301,w10,w122,w452,w153]),(2,[w301,w90,w203,w462,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_20_4 : b6_20_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_21_0 : List State := [(1,[w28,w301,w422,w10,w153,w42]),(1,[w34,w301,w90,w203,w10,w462]),(1,[w39,w339,w203,w422,w153,w314]),(1,[w39,w339,w203,w422,w362,w19]),(1,[w90,w203,w10,w115,w253,w153]),(1,[w90,w203,w10,w153,w362,w502]),(1,[w90,w203,w10,w428,w153,w362]),(1,[w90,w203,w389,w422,w309,w153]),(1,[w90,w203,w422,w10,w344,w187]),(1,[w90,w203,w422,w309,w127,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_0 : b6_21_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_21_1 : List State := [(1,[w90,w203,w422,w309,w153,w183]),(1,[w90,w203,w422,w309,w153,w296]),(1,[w90,w203,w422,w309,w211,w153]),(1,[w90,w389,w422,w10,w344,w153]),(1,[w90,w422,w10,w115,w348,w257]),(1,[w90,w422,w211,w115,w153,w362]),(1,[w301,w39,w90,w203,w422,w280]),(1,[w301,w39,w90,w422,w211,w462]),(1,[w301,w39,w240,w10,w402,w19]),(1,[w301,w90,w10,w211,w428,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_1 : b6_21_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_21_2 : List State := [(1,[w301,w90,w10,w448,w138,w153]),(1,[w301,w90,w193,w203,w10,w162]),(1,[w301,w90,w203,w422,w10,w475]),(1,[w301,w90,w203,w422,w51,w153]),(1,[w301,w90,w203,w422,w428,w462]),(1,[w301,w90,w203,w428,w153,w433]),(1,[w301,w90,w203,w428,w153,w532]),(1,[w301,w90,w240,w10,w428,w153]),(1,[w301,w90,w422,w211,w19,w162]),(1,[w301,w90,w422,w514,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_2 : b6_21_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_21_3 : List State := [(1,[w301,w90,w482,w514,w10,w153]),(1,[w301,w193,w203,w10,w122,w153]),(1,[w301,w203,w10,w96,w173,w19]),(1,[w301,w203,w10,w153,w42,w445]),(1,[w301,w203,w10,w448,w127,w42]),(1,[w301,w203,w422,w10,w96,w402]),(1,[w301,w203,w422,w10,w173,w446]),(1,[w301,w203,w422,w428,w153,w446]),(1,[w301,w203,w444,w514,w10,w153]),(1,[w301,w339,w10,w115,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_3 : b6_21_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_21_4 : List State := [(1,[w301,w422,w482,w10,w134,w153]),(1,[w339,w203,w422,w10,w247,w127]),(1,[w422,w10,w309,w115,w134,w153]),(2,[w90,w203,w10,w309,w462]),(2,[w301,w422,w211,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_21_4 : b6_21_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_22_0 : List State := [(1,[w3,w301,w90,w203,w422,w138]),(1,[w39,w90,w203,w10,w462,w296]),(1,[w39,w90,w422,w10,w362,w278]),(1,[w39,w90,w482,w309,w153,w19]),(1,[w39,w203,w444,w309,w153,w19]),(1,[w39,w339,w203,w422,w138,w19]),(1,[w90,w203,w240,w422,w309,w153]),(1,[w90,w203,w422,w153,w362,w363]),(1,[w90,w203,w422,w309,w122,w153]),(1,[w90,w203,w422,w309,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_0 : b6_22_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_22_1 : List State := [(1,[w90,w203,w422,w309,w153,w42]),(1,[w90,w389,w422,w309,w153,w19]),(1,[w90,w422,w10,w115,w348,w362]),(1,[w90,w422,w10,w309,w153,w376]),(1,[w90,w422,w211,w115,w128,w153]),(1,[w90,w422,w309,w153,w278]),(1,[w90,w422,w309,w211,w153,w19]),(1,[w203,w422,w10,w138,w144,w153]),(1,[w301,w10,w448,w127,w153,w446]),(1,[w301,w21,w90,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_1 : b6_22_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_22_2 : List State := [(1,[w301,w39,w90,w203,w422,w176]),(1,[w301,w39,w90,w211,w462]),(1,[w301,w39,w90,w278,w462,w19]),(1,[w301,w39,w482,w10,w153,w42]),(1,[w301,w90,w125,w422,w211,w153]),(1,[w301,w90,w203,w10,w153,w111]),(1,[w301,w90,w203,w10,w173,w129]),(1,[w301,w90,w203,w10,w257,w462]),(1,[w301,w90,w203,w10,w278,w42]),(1,[w301,w90,w203,w10,w462,w187])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_2 : b6_22_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_22_3 : List State := [(1,[w301,w90,w203,w268,w10,w153]),(1,[w301,w90,w203,w309,w428,w153]),(1,[w301,w90,w203,w422,w10,w161]),(1,[w301,w90,w203,w422,w309,w138]),(1,[w301,w90,w205,w422,w10,w153]),(1,[w301,w90,w309,w115,w452,w153]),(1,[w301,w90,w422,w138,w153,w532]),(1,[w301,w90,w422,w211,w153,w462]),(1,[w301,w90,w422,w390,w115,w153]),(1,[w301,w90,w422,w482,w10,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_3 : b6_22_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_22_4 : List State := [(1,[w301,w90,w422,w482,w428,w153]),(1,[w301,w193,w10,w122,w127,w153]),(1,[w301,w203,w10,w96,w452,w153]),(1,[w301,w203,w10,w448,w130,w19]),(1,[w301,w203,w10,w462,w446]),(1,[w301,w203,w422,w10,w96,w462]),(1,[w301,w203,w422,w10,w153,w43]),(1,[w301,w203,w514,w428,w153,w19]),(1,[w301,w339,w203,w10,w448,w153]),(1,[w301,w422,w10,w115,w135,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_4 : b6_22_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_22_5 : List State := [(1,[w301,w422,w10,w122,w127,w189]),(1,[w301,w422,w10,w127,w144,w153]),(1,[w325,w90,w203,w422,w309,w153]),(1,[w422,w10,w122,w127,w153,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_22_5 : b6_22_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_23_0 : List State := [(0,[w39,w90,w422,w211,w138,w153,w19]),(0,[w39,w422,w211,w115,w127,w183,w19]),(1,[w39,w90,w203,w309,w173,w19]),(1,[w39,w90,w203,w462,w19,w296]),(1,[w39,w90,w389,w10,w153,w314]),(1,[w39,w90,w389,w10,w362,w19]),(1,[w39,w90,w389,w422,w10,w362]),(1,[w39,w203,w422,w309,w134,w153]),(1,[w39,w422,w309,w138,w153,w19]),(1,[w49,w90,w203,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_0 : b6_23_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_23_1 : List State := [(1,[w90,w10,w115,w127,w278,w462]),(1,[w90,w203,w10,w115,w452,w296]),(1,[w90,w203,w10,w127,w348,w462]),(1,[w90,w203,w389,w514,w10,w153]),(1,[w90,w203,w422,w4,w309,w153]),(1,[w90,w203,w422,w153,w157,w362]),(1,[w90,w203,w514,w10,w309,w153]),(1,[w90,w422,w10,w153,w362,w412]),(1,[w90,w422,w10,w344,w127,w362]),(1,[w90,w422,w10,w344,w247,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_1 : b6_23_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_23_2 : List State := [(1,[w90,w422,w115,w127,w153,w363]),(1,[w90,w422,w211,w127,w138,w153]),(1,[w90,w422,w211,w138,w153,w19]),(1,[w301,w39,w90,w203,w96,w462]),(1,[w301,w39,w90,w203,w157,w162]),(1,[w301,w39,w203,w10,w153,w148]),(1,[w301,w39,w203,w10,w448,w129]),(1,[w301,w39,w240,w422,w10,w162]),(1,[w301,w90,w10,w115,w153,w507]),(1,[w301,w90,w10,w115,w247,w452])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_2 : b6_23_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_23_3 : List State := [(1,[w301,w90,w10,w153,w462,w376]),(1,[w301,w90,w10,w257,w452,w153]),(1,[w301,w90,w203,w10,w362,w502]),(1,[w301,w90,w203,w10,w462,w189]),(1,[w301,w90,w203,w96,w462,w19]),(1,[w301,w90,w203,w211,w448,w153]),(1,[w301,w90,w203,w422,w10,w188]),(1,[w301,w90,w203,w422,w153,w184]),(1,[w301,w90,w203,w422,w162,w176]),(1,[w301,w90,w225,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_3 : b6_23_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_23_4 : List State := [(1,[w301,w90,w422,w211,w153,w20]),(1,[w301,w90,w422,w211,w153,w112]),(1,[w301,w110,w203,w422,w40,w153]),(1,[w301,w203,w10,w462,w19,w100]),(1,[w301,w203,w422,w10,w362,w446]),(1,[w301,w203,w514,w10,w452,w153]),(1,[w301,w240,w422,w514,w10,w153]),(1,[w301,w339,w203,w422,w10,w162]),(1,[w301,w422,w10,w115,w518,w153]),(1,[w301,w422,w10,w122,w153,w417])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_4 : b6_23_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_23_5 : List State := [(1,[w301,w514,w10,w448,w127,w153]),(1,[w339,w203,w422,w10,w115,w138]),(1,[w422,w309,w115,w122,w127,w153]),(1,[w422,w309,w115,w134,w153,w19]),(2,[w301,w90,w203,w10,w271])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_23_5 : b6_23_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_24_0 : List State := [(1,[w39,w90,w203,w309,w452,w153]),(1,[w39,w90,w203,w422,w162,w296]),(1,[w39,w240,w422,w309,w153,w19]),(1,[w90,w203,w10,w138,w456,w153]),(1,[w90,w203,w389,w10,w462]),(1,[w90,w203,w514,w309,w115,w153]),(1,[w90,w203,w514,w309,w153]),(1,[w90,w309,w448,w127,w153]),(1,[w90,w422,w211,w153,w362]),(1,[w90,w422,w482,w10,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_0 : b6_24_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_24_1 : List State := [(1,[w301,w22,w90,w422,w211,w153]),(1,[w301,w39,w90,w203,w10,w502]),(1,[w301,w39,w90,w203,w462,w162]),(1,[w301,w39,w90,w422,w211,w173]),(1,[w301,w39,w203,w514,w153,w100]),(1,[w301,w39,w230,w10,w153,w19]),(1,[w301,w39,w339,w203,w422,w162]),(1,[w301,w90,w10,w448,w153,w278]),(1,[w301,w90,w10,w448,w456,w153]),(1,[w301,w90,w115,w127,w462,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_1 : b6_24_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_24_2 : List State := [(1,[w301,w90,w193,w203,w10,w271]),(1,[w301,w90,w201,w203,w10,w153]),(1,[w301,w90,w203,w10,w81]),(1,[w301,w90,w203,w10,w448,w402]),(1,[w301,w90,w203,w10,w494,w153]),(1,[w301,w90,w203,w157,w462]),(1,[w301,w90,w203,w422,w153,w327]),(1,[w301,w90,w203,w422,w428,w173]),(1,[w301,w90,w203,w422,w531,w173]),(1,[w301,w90,w203,w514,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_2 : b6_24_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_24_3 : List State := [(1,[w301,w90,w203,w514,w153,w532]),(1,[w301,w90,w389,w10,w462,w19]),(1,[w301,w107,w203,w422,w10,w153]),(1,[w301,w203,w10,w452,w153,w42]),(1,[w301,w203,w422,w10,w138,w446]),(1,[w301,w203,w422,w153,w532,w446]),(1,[w301,w240,w10,w115,w173,w19]),(1,[w301,w422,w122,w127,w153,w157]),(1,[w339,w203,w422,w10,w138]),(1,[w339,w203,w422,w309,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_3 : b6_24_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_24_4 : List State := [(1,[w339,w422,w10,w115,w247,w127]),(2,[w90,w203,w10,w462,w296]),(2,[w90,w422,w10,w362,w278]),(2,[w301,w90,w422,w153,w373])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_24_4 : b6_24_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_25_0 : List State := [(1,[w1,w301,w90,w422,w211,w153]),(1,[w22,w90,w203,w422,w309,w153]),(1,[w28,w301,w90,w10,w127,w153]),(1,[w39,w90,w203,w309,w153,w314]),(1,[w39,w203,w309,w134,w153,w19]),(1,[w39,w203,w491,w10,w153,w314]),(1,[w90,w10,w448,w127,w348,w153]),(1,[w90,w203,w422,w10,w153,w297]),(1,[w90,w203,w422,w10,w162,w296]),(1,[w90,w203,w422,w309,w390,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_0 : b6_25_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_25_1 : List State := [(1,[w90,w389,w422,w10,w115,w278]),(1,[w90,w389,w422,w309,w153]),(1,[w90,w422,w309,w116,w127,w153]),(1,[w90,w422,w309,w127,w153,w421]),(1,[w90,w422,w309,w211,w153]),(1,[w203,w422,w10,w309,w96,w153]),(1,[w203,w422,w309,w122,w153,w19]),(1,[w301,w10,w122,w517,w127,w153]),(1,[w301,w55,w90,w422,w211,w153]),(1,[w301,w90,w10,w127,w153,w477])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_1 : b6_25_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_25_2 : List State := [(1,[w301,w90,w10,w211,w462,w19]),(1,[w301,w90,w193,w203,w211,w153]),(1,[w301,w90,w203,w10,w130,w462]),(1,[w301,w90,w203,w10,w176]),(1,[w301,w90,w203,w10,w448,w462]),(1,[w301,w90,w203,w222,w462,w19]),(1,[w301,w90,w203,w422,w10,w398]),(1,[w301,w90,w203,w422,w35,w153]),(1,[w301,w90,w203,w422,w115,w176]),(1,[w301,w90,w203,w422,w444,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_2 : b6_25_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_25_3 : List State := [(1,[w301,w90,w240,w10,w462,w19]),(1,[w301,w90,w389,w422,w10,w138]),(1,[w301,w90,w389,w422,w153,w532]),(1,[w301,w90,w422,w40,w211,w153]),(1,[w301,w90,w422,w211,w153,w173]),(1,[w301,w95,w203,w422,w10,w153]),(1,[w301,w203,w10,w96,w428,w153]),(1,[w301,w203,w422,w10,w96,w173]),(1,[w301,w203,w422,w10,w144,w153]),(1,[w301,w203,w422,w10,w515,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_3 : b6_25_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_25_4 : List State := [(1,[w301,w203,w422,w122,w127,w157]),(1,[w301,w203,w514,w428,w153]),(1,[w301,w339,w10,w448,w127,w153]),(1,[w301,w422,w10,w134,w153,w187]),(1,[w301,w422,w10,w138,w153,w446]),(1,[w325,w90,w389,w422,w10,w153]),(1,[w339,w203,w10,w115,w127,w452]),(2,[w90,w389,w422,w10,w362]),(2,[w203,w422,w309,w134,w153]),(2,[w301,w90,w10,w462,w488])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_25_4 : b6_25_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_26_0 : List State := [(1,[w90,w10,w115,w257,w452,w153]),(1,[w90,w193,w203,w10,w153,w362]),(1,[w90,w193,w203,w309,w127,w153]),(1,[w90,w203,w10,w173,w19,w296]),(1,[w90,w203,w10,w309,w153,w462]),(1,[w90,w203,w422,w10,w348,w138]),(1,[w90,w203,w422,w309,w116,w153]),(1,[w90,w203,w422,w309,w153,w187]),(1,[w90,w203,w422,w309,w153,w315]),(1,[w90,w240,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_0 : b6_26_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_26_1 : List State := [(1,[w203,w422,w10,w134,w153,w296]),(1,[w203,w422,w514,w309,w153,w19]),(1,[w301,w10,w122,w127,w153,w42]),(1,[w301,w39,w90,w203,w10,w456]),(1,[w301,w39,w339,w422,w211,w153]),(1,[w301,w90,w10,w115,w278,w462]),(1,[w301,w90,w203,w10,w138,w456]),(1,[w301,w90,w203,w10,w153,w176]),(1,[w301,w90,w203,w211,w462]),(1,[w301,w90,w203,w309,w462,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_1 : b6_26_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_26_2 : List State := [(1,[w301,w90,w203,w422,w10,w186]),(1,[w301,w90,w203,w422,w10,w404]),(1,[w301,w90,w203,w422,w10,w469]),(1,[w301,w90,w203,w422,w309,w278]),(1,[w301,w90,w203,w448,w127,w532]),(1,[w301,w90,w211,w462]),(1,[w301,w90,w218,w422,w10,w153]),(1,[w301,w90,w240,w422,w153,w532]),(1,[w301,w90,w422,w10,w138,w187]),(1,[w301,w90,w422,w96,w153,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_2 : b6_26_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_26_3 : List State := [(1,[w301,w193,w203,w10,w96,w153]),(1,[w301,w203,w10,w115,w122,w452]),(1,[w301,w203,w235,w10,w127,w153]),(1,[w301,w203,w422,w10,w98,w153]),(1,[w301,w203,w422,w153,w100,w20]),(1,[w301,w203,w514,w10,w428,w153]),(1,[w301,w422,w211,w127,w134,w153]),(1,[w301,w491,w10,w115,w134,w153]),(1,[w422,w514,w211,w115,w127,w153]),(2,[w90,w203,w309,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_26_3 : b6_26_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_27_0 : List State := [(1,[w17,w301,w90,w422,w211,w153]),(1,[w39,w90,w203,w10,w309,w162]),(1,[w39,w90,w203,w309,w428,w153]),(1,[w39,w90,w203,w309,w531,w153]),(1,[w39,w90,w309,w115,w452,w153]),(1,[w39,w90,w309,w138,w153,w19]),(1,[w90,w203,w10,w309,w153,w112]),(1,[w90,w203,w10,w309,w492,w153]),(1,[w90,w203,w309,w153,w19,w516]),(1,[w90,w203,w309,w492,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_0 : b6_27_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_27_1 : List State := [(1,[w90,w203,w422,w153,w157,w363]),(1,[w90,w203,w422,w309,w96,w153]),(1,[w90,w203,w422,w309,w153,w189]),(1,[w90,w422,w10,w247,w127,w278]),(1,[w90,w422,w10,w309,w138,w153]),(1,[w300,w90,w203,w422,w153,w532]),(1,[w301,w10,w115,w448,w134,w153]),(1,[w301,w39,w240,w10,w162]),(1,[w301,w90,w10,w115,w518,w153]),(1,[w301,w90,w10,w448,w127,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_1 : b6_27_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_27_2 : List State := [(1,[w301,w90,w193,w211,w115,w153]),(1,[w301,w90,w203,w10,w40,w462]),(1,[w301,w90,w203,w10,w118,w452]),(1,[w301,w90,w203,w10,w271,w19]),(1,[w301,w90,w203,w242,w10,w153]),(1,[w301,w90,w203,w422,w10,w359]),(1,[w301,w90,w203,w422,w27,w153]),(1,[w301,w90,w268,w10,w153,w278]),(1,[w301,w90,w422,w10,w138,w189]),(1,[w301,w90,w422,w10,w153,w373])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_2 : b6_27_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_27_3 : List State := [(1,[w301,w90,w422,w241,w127,w153]),(1,[w301,w90,w422,w482,w10,w162]),(1,[w301,w94,w203,w422,w10,w153]),(1,[w301,w203,w422,w10,w50,w96]),(1,[w301,w203,w422,w96,w153,w20]),(1,[w301,w203,w422,w309,w340,w153]),(1,[w301,w240,w422,w10,w134,w153]),(1,[w301,w325,w482,w10,w153,w19]),(1,[w301,w339,w203,w10,w115,w462]),(1,[w301,w339,w203,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_3 : b6_27_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_27_4 : List State := [(1,[w301,w422,w10,w144,w153]),(1,[w301,w422,w10,w211,w122,w153]),(1,[w301,w422,w10,w211,w153,w42]),(1,[w301,w422,w428,w115,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_27_4 : b6_27_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_28_0 : List State := [(1,[w39,w203,w309,w448,w153,w19]),(1,[w90,w110,w203,w309,w153,w19]),(1,[w90,w203,w10,w127,w462,w296]),(1,[w90,w203,w10,w138,w153,w42]),(1,[w90,w203,w10,w153,w42,w296]),(1,[w90,w203,w422,w211,w138,w153]),(1,[w90,w422,w309,w115,w127,w187]),(1,[w203,w422,w309,w96,w127,w153]),(1,[w203,w422,w309,w153,w446]),(1,[w301,w10,w115,w452,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_0 : b6_28_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_28_1 : List State := [(1,[w301,w24,w90,w422,w211,w153]),(1,[w301,w39,w203,w10,w456,w19]),(1,[w301,w39,w203,w235,w10,w153]),(1,[w301,w39,w203,w422,w10,w140]),(1,[w301,w58,w90,w10,w153,w112]),(1,[w301,w90,w10,w115,w452,w362]),(1,[w301,w90,w10,w127,w462,w421]),(1,[w301,w90,w10,w448,w127,w462]),(1,[w301,w90,w146,w203,w10,w462]),(1,[w301,w90,w203,w10,w13,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_1 : b6_28_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_28_2 : List State := [(1,[w301,w90,w203,w10,w153,w380]),(1,[w301,w90,w203,w10,w402,w462]),(1,[w301,w90,w203,w10,w448,w173]),(1,[w301,w90,w203,w211,w115,w462]),(1,[w301,w90,w203,w422,w10,w81]),(1,[w301,w90,w203,w422,w10,w280]),(1,[w301,w90,w203,w422,w18,w153]),(1,[w301,w90,w203,w422,w157,w462]),(1,[w301,w90,w203,w422,w483,w153]),(1,[w301,w90,w203,w514,w10,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_2 : b6_28_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_28_3 : List State := [(1,[w301,w90,w211,w115,w462]),(1,[w301,w90,w422,w10,w138,w191]),(1,[w301,w90,w422,w10,w456,w153]),(1,[w301,w90,w422,w483,w153]),(1,[w301,w92,w203,w422,w10,w153]),(1,[w301,w203,w10,w122,w517,w153]),(1,[w301,w203,w422,w173,w19,w100]),(1,[w301,w203,w422,w514,w10,w402]),(1,[w301,w203,w422,w514,w173,w19]),(1,[w301,w339,w203,w422,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_3 : b6_28_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_28_4 : List State := [(1,[w301,w339,w203,w491,w10,w153]),(1,[w301,w339,w394,w422,w10,w153]),(1,[w301,w422,w10,w115,w144,w153]),(1,[w339,w203,w422,w10,w127,w421]),(1,[w339,w203,w422,w96,w115,w127]),(2,[w301,w90,w10,w462,w376]),(2,[w301,w240,w514,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_28_4 : b6_28_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_29_0 : List State := [(0,[w39,w90,w422,w10,w138,w153,w216]),(1,[w5,w301,w90,w422,w211,w153]),(1,[w15,w301,w90,w203,w10,w462]),(1,[w39,w422,w10,w362,w278,w19]),(1,[w46,w90,w203,w422,w309,w153]),(1,[w90,w193,w309,w115,w127,w153]),(1,[w90,w203,w10,w115,w452,w189]),(1,[w90,w203,w10,w428,w138,w153]),(1,[w90,w203,w10,w452,w153,w362]),(1,[w90,w203,w309,w118,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_0 : b6_29_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_29_1 : List State := [(1,[w90,w203,w422,w10,w138,w402]),(1,[w90,w203,w422,w309,w344,w153]),(1,[w90,w203,w422,w514,w309,w153]),(1,[w90,w211,w115,w127,w452,w153]),(1,[w90,w309,w115,w127,w153,w462]),(1,[w90,w339,w203,w10,w115,w452]),(1,[w90,w389,w422,w309,w115,w127]),(1,[w90,w422,w10,w138,w153,w216]),(1,[w90,w422,w115,w127,w153,w373]),(1,[w90,w422,w211,w115,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_1 : b6_29_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_29_2 : List State := [(1,[w90,w422,w211,w127,w153,w296]),(1,[w90,w422,w309,w115,w127,w189]),(1,[w90,w422,w309,w390,w153]),(1,[w301,w90,w193,w422,w211,w153]),(1,[w301,w90,w203,w10,w402,w112]),(1,[w301,w90,w203,w10,w448,w477]),(1,[w301,w90,w203,w10,w462,w433]),(1,[w301,w90,w203,w10,w462,w502]),(1,[w301,w90,w203,w10,w462,w532]),(1,[w301,w90,w203,w96,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_2 : b6_29_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_29_3 : List State := [(1,[w301,w90,w203,w96,w153,w42]),(1,[w301,w90,w203,w127,w157,w462]),(1,[w301,w90,w203,w173,w19,w20]),(1,[w301,w90,w203,w173,w19,w112]),(1,[w301,w90,w203,w422,w10,w153]),(1,[w301,w90,w203,w422,w10,w176]),(1,[w301,w90,w203,w422,w173,w162]),(1,[w301,w90,w203,w422,w211,w402]),(1,[w301,w90,w203,w422,w428,w162]),(1,[w301,w90,w203,w452,w153,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_3 : b6_29_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_29_4 : List State := [(1,[w301,w90,w389,w422,w10,w278]),(1,[w301,w90,w422,w211,w257,w153]),(1,[w301,w90,w422,w211,w402]),(1,[w301,w90,w422,w309,w153,w376]),(1,[w301,w198,w422,w10,w153,w446]),(1,[w301,w203,w10,w96,w462,w19]),(1,[w301,w203,w422,w10,w462,w446]),(1,[w301,w203,w422,w134,w153,w157]),(1,[w301,w203,w422,w514,w10,w462]),(1,[w301,w203,w482,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_4 : b6_29_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_29_5 : List State := [(1,[w301,w203,w514,w428,w115,w127]),(1,[w301,w422,w211,w153,w19,w446]),(1,[w301,w482,w10,w153,w19,w516]),(1,[w325,w203,w422,w10,w153,w314]),(1,[w422,w10,w309,w122,w127,w153]),(2,[w90,w203,w309,w428,w153]),(2,[w90,w309,w115,w452,w153]),(2,[w301,w10,w448,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_29_5 : b6_29_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_30_0 : List State := [(1,[w2,w301,w90,w203,w10,w462]),(1,[w28,w301,w90,w10,w153]),(1,[w39,w203,w309,w153,w19,w100]),(1,[w70,w90,w203,w422,w309,w153]),(1,[w90,w110,w203,w422,w309,w153]),(1,[w90,w203,w309,w428,w115,w153]),(1,[w90,w203,w422,w10,w305,w153]),(1,[w90,w203,w422,w309,w345,w153]),(1,[w90,w240,w422,w10,w153,w296]),(1,[w90,w309,w115,w127,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_0 : b6_30_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_30_1 : List State := [(1,[w90,w339,w203,w10,w448,w127]),(1,[w90,w422,w10,w309,w153,w278]),(1,[w90,w422,w10,w344,w348,w153]),(1,[w90,w422,w309,w115,w153,w417]),(1,[w90,w422,w309,w153,w278,w19]),(1,[w301,w39,w90,w211,w462,w19]),(1,[w301,w39,w90,w389,w10,w462]),(1,[w301,w39,w203,w10,w433,w162]),(1,[w301,w39,w203,w462,w19,w100]),(1,[w301,w39,w240,w10,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_1 : b6_30_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_30_2 : List State := [(1,[w301,w39,w482,w309,w153,w19]),(1,[w301,w90,w10,w115,w462,w478]),(1,[w301,w90,w96,w115,w452,w153]),(1,[w301,w90,w193,w203,w10,w362]),(1,[w301,w90,w203,w10,w118,w129]),(1,[w301,w90,w203,w10,w448,w348]),(1,[w301,w90,w203,w10,w462,w129]),(1,[w301,w90,w203,w422,w10,w50]),(1,[w301,w90,w203,w422,w10,w403]),(1,[w301,w90,w203,w422,w45,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_2 : b6_30_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_30_3 : List State := [(1,[w301,w90,w203,w422,w153,w533]),(1,[w301,w90,w203,w422,w211,w462]),(1,[w301,w90,w203,w428,w153,w157]),(1,[w301,w90,w203,w462,w19,w532]),(1,[w301,w90,w203,w491,w10,w402]),(1,[w301,w90,w203,w491,w173,w19]),(1,[w301,w90,w389,w10,w127,w462]),(1,[w301,w90,w389,w10,w153,w42]),(1,[w301,w90,w422,w10,w247,w257]),(1,[w301,w90,w422,w211,w153,w117])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_3 : b6_30_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_30_4 : List State := [(1,[w301,w90,w422,w211,w153,w162]),(1,[w301,w90,w422,w211,w462]),(1,[w301,w203,w10,w448,w153,w446]),(1,[w301,w203,w422,w10,w96,w162]),(1,[w301,w203,w422,w10,w402,w42]),(1,[w301,w203,w422,w153,w42,w100]),(1,[w301,w240,w514,w10,w127,w153]),(1,[w301,w339,w203,w10,w173,w19]),(1,[w301,w422,w10,w122,w128,w153]),(1,[w339,w422,w309,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_30_4 : b6_30_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_31_0 : List State := [(1,[w39,w90,w203,w422,w309,w278]),(1,[w90,w203,w422,w6,w153,w296]),(1,[w90,w389,w422,w10,w127,w362]),(1,[w90,w389,w422,w10,w247,w153]),(1,[w90,w422,w309,w390,w153,w19]),(1,[w203,w422,w10,w138,w153,w446]),(1,[w203,w422,w10,w153,w362,w42]),(1,[w203,w422,w309,w127,w153,w42]),(1,[w298,w90,w203,w422,w309,w153]),(1,[w301,w10,w115,w122,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_0 : b6_31_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_31_1 : List State := [(1,[w301,w39,w90,w10,w138,w462]),(1,[w301,w39,w90,w203,w96,w162]),(1,[w301,w39,w203,w10,w162,w446]),(1,[w301,w39,w203,w514,w96,w153]),(1,[w301,w90,w10,w115,w452,w376]),(1,[w301,w90,w10,w211,w127,w462]),(1,[w301,w90,w10,w211,w153,w42]),(1,[w301,w90,w193,w203,w96,w153]),(1,[w301,w90,w203,w10,w115,w496]),(1,[w301,w90,w203,w10,w127,w478])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_1 : b6_31_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_31_2 : List State := [(1,[w301,w90,w203,w10,w431,w153]),(1,[w301,w90,w203,w153,w42,w20]),(1,[w301,w90,w203,w153,w42,w112]),(1,[w301,w90,w203,w422,w47,w153]),(1,[w301,w90,w203,w422,w153,w535]),(1,[w301,w90,w203,w422,w157,w173]),(1,[w301,w90,w203,w422,w176]),(1,[w301,w90,w203,w491,w10,w462]),(1,[w301,w90,w240,w10,w127,w462]),(1,[w301,w90,w240,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_2 : b6_31_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_31_3 : List State := [(1,[w301,w90,w422,w96,w138,w153]),(1,[w301,w90,w422,w138,w153,w157]),(1,[w301,w90,w422,w211,w153,w279]),(1,[w301,w90,w422,w211,w402,w19]),(1,[w301,w90,w422,w482,w211,w153]),(1,[w301,w101,w203,w422,w10,w153]),(1,[w301,w203,w40,w428,w153,w19]),(1,[w301,w203,w422,w10,w97,w153]),(1,[w301,w203,w422,w153,w42,w111]),(1,[w301,w203,w422,w211,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_3 : b6_31_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_31_4 : List State := [(1,[w301,w339,w203,w10,w452,w153]),(1,[w301,w422,w10,w122,w452,w153]),(1,[w301,w422,w514,w522,w10,w153]),(1,[w301,w482,w10,w153,w42]),(1,[w325,w422,w10,w138,w153,w19]),(1,[w339,w203,w422,w309,w115,w127]),(1,[w339,w203,w491,w10,w127,w153]),(2,[w301,w90,w203,w462,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_31_4 : b6_31_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_32_0 : List State := [(0,[w90,w203,w422,w115,w128,w153,w42]),(1,[w15,w301,w90,w203,w10,w173]),(1,[w39,w90,w203,w444,w309,w153]),(1,[w39,w203,w422,w309,w340,w153]),(1,[w90,w203,w10,w153,w112,w296]),(1,[w90,w203,w422,w10,w309,w278]),(1,[w90,w422,w10,w211,w153,w362]),(1,[w90,w422,w211,w138,w153]),(1,[w90,w422,w211,w248,w127,w153]),(1,[w301,w39,w58,w90,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_0 : b6_32_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_32_1 : List State := [(1,[w301,w39,w203,w96,w428,w153]),(1,[w301,w39,w240,w10,w153,w314]),(1,[w301,w39,w240,w10,w362,w19]),(1,[w301,w90,w10,w448,w127,w477]),(1,[w301,w90,w202,w422,w153,w532]),(1,[w301,w90,w203,w96,w462]),(1,[w301,w90,w203,w153,w42,w43]),(1,[w301,w90,w203,w211,w452,w153]),(1,[w301,w90,w203,w222,w422,w162]),(1,[w301,w90,w203,w309,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_1 : b6_32_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_32_2 : List State := [(1,[w301,w90,w203,w309,w153,w42]),(1,[w301,w90,w203,w422,w340,w153]),(1,[w301,w90,w422,w211,w127,w189]),(1,[w301,w90,w422,w211,w130,w153]),(1,[w301,w90,w422,w211,w241,w153]),(1,[w301,w90,w422,w211,w448,w153]),(1,[w301,w90,w422,w482,w153,w42]),(1,[w301,w90,w422,w509,w10,w153]),(1,[w301,w96,w428,w115,w127,w153]),(1,[w301,w203,w10,w134,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_2 : b6_32_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_32_3 : List State := [(1,[w301,w203,w10,w428,w134,w153]),(1,[w301,w203,w422,w10,w134,w402]),(1,[w301,w203,w422,w40,w173,w19]),(1,[w301,w203,w422,w514,w10,w173]),(1,[w301,w203,w422,w514,w428,w153]),(1,[w301,w203,w491,w10,w122,w153]),(1,[w301,w203,w491,w10,w153,w42]),(1,[w301,w240,w10,w127,w153,w42]),(1,[w301,w339,w203,w422,w10,w362]),(1,[w301,w422,w10,w122,w153,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_3 : b6_32_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_32_4 : List State := [(1,[w301,w422,w10,w134,w261,w153]),(1,[w301,w422,w10,w153,w42,w376]),(1,[w325,w90,w203,w491,w153,w19]),(1,[w325,w339,w203,w10,w153,w19]),(1,[w422,w309,w115,w134,w153]),(2,[w301,w90,w422,w390,w153]),(2,[w301,w90,w482,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_32_4 : b6_32_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_33_0 : List State := [(1,[w3,w301,w90,w203,w422,w153]),(1,[w28,w301,w90,w422,w153,w42]),(1,[w39,w90,w10,w362,w278,w19]),(1,[w39,w90,w203,w153,w19,w293]),(1,[w39,w90,w389,w10,w278,w19]),(1,[w39,w203,w422,w309,w19,w162]),(1,[w39,w339,w203,w491,w10,w153]),(1,[w90,w193,w203,w389,w10,w153]),(1,[w90,w203,w10,w127,w462,w187]),(1,[w90,w203,w422,w153,w362,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_0 : b6_33_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_33_1 : List State := [(1,[w90,w203,w422,w309,w115,w278]),(1,[w90,w203,w422,w309,w153,w433]),(1,[w90,w203,w422,w309,w153,w532]),(1,[w90,w422,w10,w153,w278,w412]),(1,[w90,w422,w10,w153,w362,w376]),(1,[w90,w422,w10,w247,w257,w153]),(1,[w90,w422,w10,w309,w211,w153]),(1,[w90,w422,w309,w127,w153,w376]),(1,[w90,w422,w482,w309,w153,w19]),(1,[w301,w39,w90,w203,w462,w465])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_1 : b6_33_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_33_2 : List State := [(1,[w301,w39,w240,w514,w153,w19]),(1,[w301,w90,w10,w115,w462,w417]),(1,[w301,w90,w10,w127,w462,w488]),(1,[w301,w90,w10,w448,w153,w189]),(1,[w301,w90,w203,w10,w81,w462]),(1,[w301,w90,w203,w10,w128,w462]),(1,[w301,w90,w203,w10,w130,w117]),(1,[w301,w90,w203,w10,w130,w162]),(1,[w301,w90,w203,w10,w448,w162]),(1,[w301,w90,w203,w10,w452,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_2 : b6_33_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_33_3 : List State := [(1,[w301,w90,w203,w10,w496,w153]),(1,[w301,w90,w203,w10,w502]),(1,[w301,w90,w203,w153,w157,w465]),(1,[w301,w90,w203,w400,w422,w10]),(1,[w301,w90,w203,w422,w56,w153]),(1,[w301,w90,w203,w422,w211,w173]),(1,[w301,w90,w203,w514,w153,w157]),(1,[w301,w90,w422,w10,w162,w376]),(1,[w301,w90,w422,w153,w279,w19]),(1,[w301,w90,w422,w211,w153,w417])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_3 : b6_33_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_33_4 : List State := [(1,[w301,w90,w422,w483,w115,w153]),(1,[w301,w90,w448,w127,w153,w532]),(1,[w301,w90,w482,w10,w115,w452]),(1,[w301,w90,w491,w211,w153,w19]),(1,[w301,w102,w203,w422,w10,w153]),(1,[w301,w203,w422,w10,w134,w462]),(1,[w301,w203,w422,w10,w278,w446]),(1,[w301,w339,w203,w422,w96,w153]),(1,[w301,w422,w514,w211,w153,w19]),(1,[w301,w482,w514,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_4 : b6_33_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_33_5 : List State := [(1,[w339,w203,w422,w10,w127,w362]),(2,[w90,w203,w422,w309,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_33_5 : b6_33_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_34_0 : List State := [(1,[w15,w301,w39,w240,w10,w153]),(1,[w24,w90,w203,w422,w309,w153]),(1,[w26,w301,w90,w203,w10,w462]),(1,[w39,w90,w389,w422,w10,w278]),(1,[w39,w90,w422,w309,w153,w376]),(1,[w49,w39,w203,w309,w153,w19]),(1,[w90,w193,w203,w10,w138,w153]),(1,[w90,w203,w10,w115,w462,w296]),(1,[w90,w203,w422,w153,w293]),(1,[w90,w203,w422,w211,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_0 : b6_34_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_34_1 : List State := [(1,[w90,w203,w422,w309,w153,w129]),(1,[w90,w309,w428,w115,w127,w153]),(1,[w90,w422,w10,w348,w257,w153]),(1,[w90,w422,w211,w127,w153,w187]),(1,[w90,w422,w309,w345,w127,w153]),(1,[w301,w39,w90,w203,w475,w19]),(1,[w301,w39,w90,w422,w153,w279]),(1,[w301,w39,w90,w491,w211,w153]),(1,[w301,w39,w203,w428,w153,w433]),(1,[w301,w39,w240,w10,w531,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_1 : b6_34_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_34_2 : List State := [(1,[w301,w39,w422,w514,w211,w153]),(1,[w301,w39,w482,w514,w10,w153]),(1,[w301,w90,w10,w115,w127,w81]),(1,[w301,w90,w10,w173,w19,w376]),(1,[w301,w90,w193,w10,w153,w376]),(1,[w301,w90,w195,w203,w10,w153]),(1,[w301,w90,w203,w10,w42,w176]),(1,[w301,w90,w203,w10,w127,w271]),(1,[w301,w90,w203,w10,w153,w502]),(1,[w301,w90,w203,w10,w243,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_2 : b6_34_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_34_3 : List State := [(1,[w301,w90,w203,w10,w452,w462]),(1,[w301,w90,w203,w153,w462,w465]),(1,[w301,w90,w203,w422,w197,w153]),(1,[w301,w90,w203,w423,w10,w153]),(1,[w301,w90,w203,w491,w10,w173]),(1,[w301,w90,w203,w491,w428,w153]),(1,[w301,w90,w389,w422,w153,w157]),(1,[w301,w90,w422,w96,w153,w278]),(1,[w301,w90,w422,w153,w157,w279]),(1,[w301,w90,w422,w211,w153,w421])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_3 : b6_34_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_34_4 : List State := [(1,[w301,w90,w422,w211,w153,w516]),(1,[w301,w90,w422,w309,w138,w153]),(1,[w301,w90,w482,w10,w448,w127]),(1,[w301,w90,w491,w482,w10,w153]),(1,[w301,w203,w10,w122,w448,w127]),(1,[w301,w203,w422,w10,w115,w131]),(1,[w301,w203,w422,w10,w122,w362]),(1,[w301,w203,w514,w10,w153,w100]),(1,[w301,w339,w203,w10,w428,w153]),(1,[w301,w339,w422,w211,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_4 : b6_34_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_34_5 : List State := [(1,[w301,w491,w10,w122,w127,w153]),(1,[w339,w422,w482,w10,w115,w127]),(1,[w422,w309,w115,w127,w153,w446]),(2,[w203,w422,w309,w340,w153]),(2,[w301,w90,w514,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_34_5 : b6_34_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_35_0 : List State := [(0,[w39,w203,w422,w116,w127,w183,w19]),(1,[w39,w90,w203,w309,w153,w100]),(1,[w39,w90,w203,w309,w278,w19]),(1,[w39,w203,w422,w309,w153,w20]),(1,[w39,w309,w122,w127,w153,w19]),(1,[w49,w301,w39,w203,w10,w162]),(1,[w90,w203,w10,w428,w153,w296]),(1,[w90,w203,w389,w10,w115,w452]),(1,[w90,w203,w422,w10,w187,w189]),(1,[w90,w203,w422,w10,w402,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_0 : b6_35_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_35_1 : List State := [(1,[w90,w389,w422,w211,w153,w19]),(1,[w90,w422,w10,w247,w127,w187]),(1,[w90,w422,w211,w115,w127,w402]),(1,[w90,w422,w211,w115,w153,w296]),(1,[w90,w422,w211,w390,w115,w153]),(1,[w90,w514,w211,w115,w127,w153]),(1,[w203,w422,w10,w122,w153,w362]),(1,[w301,w10,w115,w134,w153,w462]),(1,[w301,w10,w115,w134,w518,w153]),(1,[w301,w10,w122,w452,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_1 : b6_35_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_35_2 : List State := [(1,[w301,w39,w90,w203,w81,w19]),(1,[w301,w39,w90,w422,w241,w153]),(1,[w301,w39,w240,w10,w115,w162]),(1,[w301,w39,w240,w153,w19,w20]),(1,[w301,w58,w90,w10,w127,w153]),(1,[w301,w90,w10,w115,w153,w478]),(1,[w301,w90,w10,w122,w452,w153]),(1,[w301,w90,w203,w10,w40,w162]),(1,[w301,w90,w203,w10,w456]),(1,[w301,w90,w203,w115,w157,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_2 : b6_35_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_35_3 : List State := [(1,[w301,w90,w203,w422,w10,w181]),(1,[w301,w90,w203,w422,w96,w402]),(1,[w301,w90,w203,w422,w492,w153]),(1,[w301,w90,w214,w422,w10,w153]),(1,[w301,w90,w240,w422,w153,w157]),(1,[w301,w90,w309,w115,w127,w462]),(1,[w301,w90,w422,w10,w278,w187]),(1,[w301,w90,w422,w10,w390,w153]),(1,[w301,w90,w422,w211,w13,w153]),(1,[w301,w90,w422,w211,w248,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_3 : b6_35_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_35_4 : List State := [(1,[w301,w90,w422,w211,w402,w153]),(1,[w301,w90,w514,w522,w10,w153]),(1,[w301,w203,w10,w96,w127,w462]),(1,[w301,w203,w10,w96,w153,w42]),(1,[w301,w203,w96,w428,w127,w153]),(1,[w301,w339,w422,w211,w153]),(1,[w301,w389,w422,w10,w153,w446]),(1,[w301,w422,w10,w115,w134,w402]),(1,[w301,w422,w10,w153,w278,w42]),(1,[w301,w422,w428,w122,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_4 : b6_35_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_35_5 : List State := [(1,[w301,w514,w10,w115,w134,w153]),(1,[w325,w90,w10,w138,w153,w19]),(1,[w339,w422,w10,w115,w127,w257]),(2,[w301,w90,w211,w153,w462]),(2,[w339,w203,w491,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_35_5 : b6_35_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_36_0 : List State := [(1,[w39,w422,w10,w138,w153,w314]),(1,[w49,w301,w203,w10,w173,w19]),(1,[w90,w203,w10,w309,w448,w153]),(1,[w90,w203,w309,w326,w153,w19]),(1,[w90,w203,w389,w10,w448,w127]),(1,[w90,w203,w422,w10,w138,w353]),(1,[w90,w422,w10,w153,w376,w296]),(1,[w203,w422,w10,w309,w134,w153]),(1,[w301,w10,w115,w134,w153,w112]),(1,[w301,w10,w122,w448,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_0 : b6_36_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_36_1 : List State := [(1,[w301,w39,w90,w193,w211,w153]),(1,[w301,w39,w90,w203,w400,w10]),(1,[w301,w39,w90,w203,w462,w314]),(1,[w301,w39,w90,w211,w127,w462]),(1,[w301,w39,w422,w211,w153,w20]),(1,[w301,w44,w90,w422,w211,w153]),(1,[w301,w46,w90,w203,w10,w462]),(1,[w301,w90,w10,w127,w462,w376]),(1,[w301,w90,w10,w153,w42,w376]),(1,[w301,w90,w10,w344,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_1 : b6_36_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_36_2 : List State := [(1,[w301,w90,w203,w10,w141,w19]),(1,[w301,w90,w203,w10,w153,w119]),(1,[w301,w90,w203,w10,w162,w469]),(1,[w301,w90,w203,w10,w344,w452]),(1,[w301,w90,w203,w10,w428,w402]),(1,[w301,w90,w203,w10,w448,w417]),(1,[w301,w90,w203,w422,w96,w462]),(1,[w301,w90,w203,w422,w157,w162]),(1,[w301,w90,w222,w422,w153,w216]),(1,[w301,w90,w422,w10,w278,w189])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_2 : b6_36_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_36_3 : List State := [(1,[w301,w90,w422,w211,w115,w402]),(1,[w301,w90,w422,w211,w153,w446]),(1,[w301,w90,w422,w482,w10,w362]),(1,[w301,w90,w422,w482,w10,w488]),(1,[w301,w90,w482,w10,w153,w462]),(1,[w301,w110,w203,w444,w153,w19]),(1,[w301,w203,w10,w122,w153,w462]),(1,[w301,w203,w422,w10,w42,w162]),(1,[w301,w203,w514,w10,w122,w153]),(1,[w301,w422,w10,w115,w134,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_3 : b6_36_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_36_4 : List State := [(1,[w329,w90,w203,w422,w10,w153]),(1,[w339,w422,w10,w115,w127,w362]),(1,[w422,w10,w122,w127,w153,w296]),(2,[w90,w389,w422,w10,w278]),(2,[w90,w422,w309,w153,w376]),(2,[w301,w90,w211,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_36_4 : b6_36_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_37_0 : List State := [(1,[w1,w90,w203,w422,w309,w153]),(1,[w26,w301,w240,w10,w153,w19]),(1,[w34,w301,w90,w422,w211,w153]),(1,[w39,w90,w203,w309,w153,w42]),(1,[w39,w90,w203,w491,w153,w314]),(1,[w39,w240,w309,w153,w19]),(1,[w39,w339,w203,w10,w153,w314]),(1,[w39,w339,w203,w10,w362,w19]),(1,[w39,w339,w203,w422,w10,w362]),(1,[w90,w193,w203,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_0 : b6_37_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_37_1 : List State := [(1,[w90,w203,w10,w153,w362,w462]),(1,[w90,w203,w10,w452,w138,w153]),(1,[w90,w203,w309,w127,w153,w462]),(1,[w90,w203,w422,w153,w157,w296]),(1,[w90,w203,w491,w10,w153,w362]),(1,[w90,w203,w491,w309,w127,w153]),(1,[w90,w422,w10,w309,w390,w153]),(1,[w90,w422,w309,w115,w128,w153]),(1,[w203,w422,w309,w115,w122,w153]),(1,[w203,w422,w309,w115,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_1 : b6_37_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_37_2 : List State := [(1,[w203,w422,w309,w340,w153,w19]),(1,[w301,w39,w90,w10,w153,w507]),(1,[w301,w39,w90,w10,w211,w462]),(1,[w301,w39,w90,w203,w10,w364]),(1,[w301,w39,w90,w203,w514,w162]),(1,[w301,w39,w90,w240,w10,w462]),(1,[w301,w39,w90,w389,w462,w19]),(1,[w301,w39,w203,w514,w153,w433]),(1,[w301,w39,w240,w40,w153,w19]),(1,[w301,w90,w193,w203,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_2 : b6_37_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_37_3 : List State := [(1,[w301,w90,w193,w203,w153,w532]),(1,[w301,w90,w203,w10,w173,w462]),(1,[w301,w90,w203,w10,w428,w462]),(1,[w301,w90,w203,w10,w452,w173]),(1,[w301,w90,w203,w10,w531,w462]),(1,[w301,w90,w203,w422,w10,w502]),(1,[w301,w90,w203,w422,w114,w153]),(1,[w301,w90,w203,w428,w153,w462]),(1,[w301,w90,w422,w96,w211,w153]),(1,[w301,w90,w422,w211,w115,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_3 : b6_37_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_37_4 : List State := [(1,[w301,w90,w422,w309,w153,w278]),(1,[w301,w90,w422,w482,w96,w153]),(1,[w301,w90,w482,w10,w153,w112]),(1,[w301,w90,w514,w211,w153,w19]),(1,[w301,w193,w203,w10,w134,w153]),(1,[w301,w203,w10,w122,w153,w112]),(1,[w301,w203,w10,w153,w42,w112]),(1,[w301,w203,w10,w153,w462,w446]),(1,[w301,w203,w235,w10,w153]),(1,[w301,w203,w240,w10,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_4 : b6_37_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_37_5 : List State := [(1,[w301,w203,w422,w514,w10,w162]),(1,[w301,w203,w491,w10,w96,w153]),(1,[w301,w422,w10,w122,w138,w153]),(1,[w301,w422,w10,w127,w153,w419]),(2,[w39,w482,w309,w153,w19]),(2,[w301,w203,w10,w96,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_37_5 : b6_37_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_38_0 : List State := [(0,[w39,w90,w203,w422,w139,w153,w19]),(1,[w7,w301,w90,w203,w10,w462]),(1,[w39,w339,w203,w10,w138,w19]),(1,[w90,w203,w10,w153,w362,w112]),(1,[w90,w203,w309,w127,w153,w112]),(1,[w90,w203,w389,w10,w153,w462]),(1,[w90,w203,w422,w211,w390,w153]),(1,[w90,w203,w422,w309,w134,w153]),(1,[w90,w389,w422,w10,w348,w153]),(1,[w90,w422,w211,w153,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_38_0 : b6_38_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_38_1 : List State := [(1,[w90,w422,w309,w115,w452,w153]),(1,[w90,w422,w309,w127,w138,w153]),(1,[w90,w422,w309,w138,w153,w19]),(1,[w203,w96,w428,w115,w127,w153]),(1,[w203,w422,w10,w153,w446,w296]),(1,[w300,w90,w203,w422,w10,w153]),(1,[w301,w39,w90,w389,w10,w162]),(1,[w301,w39,w90,w422,w211,w362]),(1,[w301,w90,w10,w456,w153,w19]),(1,[w301,w90,w193,w389,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_38_1 : b6_38_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_38_2 : List State := [(1,[w301,w90,w203,w10,w12,w462]),(1,[w301,w90,w203,w10,w173,w20]),(1,[w301,w90,w203,w10,w173,w112]),(1,[w301,w90,w203,w422,w211,w162]),(1,[w301,w90,w203,w422,w428,w362]),(1,[w301,w90,w203,w428,w153,w20]),(1,[w301,w90,w203,w428,w153,w112]),(1,[w301,w90,w203,w452,w153,w157]),(1,[w301,w90,w203,w481,w10,w153]),(1,[w301,w90,w422,w10,w153,w191])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_38_2 : b6_38_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_38_3 : List State := [(1,[w301,w90,w422,w10,w247,w138]),(1,[w301,w203,w422,w10,w123,w153]),(1,[w301,w203,w422,w10,w127,w119]),(1,[w301,w240,w10,w115,w153,w42]),(1,[w301,w339,w203,w10,w462,w19]),(1,[w301,w514,w96,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_38_3 : b6_38_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_39_0 : List State := [(0,[w39,w203,w422,w10,w138,w183,w19]),(1,[w17,w90,w203,w422,w309,w153]),(1,[w39,w90,w422,w309,w138,w153]),(1,[w90,w10,w115,w344,w452,w153]),(1,[w90,w203,w389,w10,w153,w112]),(1,[w90,w203,w422,w10,w348,w189]),(1,[w90,w203,w422,w309,w247,w153]),(1,[w90,w203,w422,w482,w309,w153]),(1,[w90,w240,w422,w309,w153,w19]),(1,[w90,w389,w422,w10,w153,w216])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_0 : b6_39_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_39_1 : List State := [(1,[w90,w422,w309,w115,w153,w376]),(1,[w203,w422,w309,w40,w153,w19]),(1,[w301,w10,w448,w517,w127,w153]),(1,[w301,w90,w10,w115,w462,w488]),(1,[w301,w90,w10,w153,w278,w42]),(1,[w301,w90,w115,w127,w157,w462]),(1,[w301,w90,w115,w452,w153,w532]),(1,[w301,w90,w193,w10,w138,w153]),(1,[w301,w90,w203,w10,w153,w185]),(1,[w301,w90,w203,w10,w162,w176])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_1 : b6_39_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_39_2 : List State := [(1,[w301,w90,w203,w10,w362,w462]),(1,[w301,w90,w203,w211,w462,w19]),(1,[w301,w90,w203,w389,w10,w462]),(1,[w301,w90,w203,w396,w10,w402]),(1,[w301,w90,w203,w422,w10,w456]),(1,[w301,w90,w203,w422,w96,w173]),(1,[w301,w90,w203,w422,w515,w153]),(1,[w301,w90,w203,w424,w10,w153]),(1,[w301,w90,w203,w491,w10,w162]),(1,[w301,w90,w203,w514,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_2 : b6_39_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_39_3 : List State := [(1,[w301,w90,w211,w462,w19]),(1,[w301,w90,w309,w448,w127,w153]),(1,[w301,w90,w389,w10,w462]),(1,[w301,w90,w422,w153,w278,w279]),(1,[w301,w90,w422,w211,w153,w362]),(1,[w301,w90,w422,w390,w127,w153]),(1,[w301,w121,w203,w422,w10,w153]),(1,[w301,w203,w422,w10,w96,w362]),(1,[w301,w203,w422,w10,w173,w42]),(1,[w301,w203,w422,w428,w122,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_3 : b6_39_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_39_4 : List State := [(1,[w301,w203,w422,w428,w153,w42]),(1,[w301,w240,w10,w173,w19]),(1,[w301,w339,w203,w422,w10,w138]),(1,[w301,w339,w203,w422,w153,w532]),(1,[w301,w422,w10,w122,w251,w153]),(1,[w325,w339,w203,w422,w10,w153]),(1,[w339,w203,w422,w115,w127,w42]),(1,[w339,w203,w422,w309,w153]),(1,[w339,w422,w10,w115,w127,w376]),(2,[w90,w203,w309,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_4 : b6_39_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_39_5 : List State := [(2,[w301,w90,w203,w428,w462]),(2,[w339,w203,w422,w10,w362]),(3,[w301,w90,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_39_5 : b6_39_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_40_0 : List State := [(1,[w39,w90,w10,w138,w153,w314]),(1,[w39,w90,w203,w10,w162,w296]),(1,[w39,w482,w10,w309,w153,w19]),(1,[w90,w113,w203,w422,w309,w153]),(1,[w90,w193,w203,w10,w153,w296]),(1,[w90,w203,w10,w115,w462,w189]),(1,[w90,w203,w10,w448,w127,w296]),(1,[w90,w203,w389,w422,w10,w402]),(1,[w90,w203,w389,w422,w173,w19]),(1,[w90,w203,w422,w10,w139,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_0 : b6_40_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_40_1 : List State := [(1,[w90,w203,w422,w127,w153,w293]),(1,[w90,w203,w422,w153,w363]),(1,[w90,w203,w491,w10,w153,w314]),(1,[w90,w384,w203,w10,w153]),(1,[w90,w389,w422,w10,w309,w153]),(1,[w90,w422,w10,w211,w138,w153]),(1,[w203,w422,w10,w115,w127,w289]),(1,[w301,w10,w448,w127,w153,w42]),(1,[w301,w39,w10,w241,w153,w19]),(1,[w301,w39,w90,w10,w278,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_1 : b6_40_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_40_2 : List State := [(1,[w301,w39,w203,w96,w153,w100]),(1,[w301,w90,w10,w115,w134,w462]),(1,[w301,w90,w10,w115,w253,w153]),(1,[w301,w90,w10,w115,w257,w452]),(1,[w301,w90,w10,w138,w462]),(1,[w301,w90,w10,w153,w112,w376]),(1,[w301,w90,w203,w10,w115,w81]),(1,[w301,w90,w203,w10,w138,w462]),(1,[w301,w90,w203,w10,w153,w327]),(1,[w301,w90,w203,w10,w362,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_2 : b6_40_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_40_3 : List State := [(1,[w301,w90,w203,w10,w428,w173]),(1,[w301,w90,w203,w10,w502,w19]),(1,[w301,w90,w203,w10,w531,w173]),(1,[w301,w90,w203,w422,w10,w511]),(1,[w301,w90,w203,w444,w40,w153]),(1,[w301,w90,w244,w422,w10,w153]),(1,[w301,w90,w389,w422,w309,w153]),(1,[w301,w90,w422,w211,w128,w153]),(1,[w301,w90,w422,w309,w211,w153]),(1,[w301,w90,w422,w428,w483,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_3 : b6_40_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_40_4 : List State := [(1,[w301,w146,w203,w10,w153,w42]),(1,[w301,w203,w422,w10,w153,w419]),(1,[w301,w203,w422,w10,w153,w493]),(1,[w301,w203,w422,w96,w153,w446]),(1,[w301,w203,w514,w96,w153]),(1,[w301,w240,w10,w40,w153,w19]),(1,[w301,w422,w10,w122,w153,w278]),(1,[w301,w422,w10,w448,w134,w153]),(1,[w301,w482,w514,w10,w115,w127]),(1,[w339,w203,w422,w10,w115,w452])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_4 : b6_40_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_40_5 : List State := [(1,[w339,w203,w422,w10,w127,w138]),(1,[w422,w309,w122,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_40_5 : b6_40_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_41_0 : List State := [(1,[w5,w90,w203,w422,w309,w153]),(1,[w39,w90,w203,w309,w153,w315]),(1,[w39,w90,w422,w138,w153,w216]),(1,[w90,w203,w10,w309,w115,w462]),(1,[w90,w203,w389,w422,w10,w462]),(1,[w90,w203,w422,w153,w363,w19]),(1,[w90,w203,w422,w309,w115,w187]),(1,[w90,w203,w422,w309,w402]),(1,[w90,w203,w514,w10,w153,w362]),(1,[w90,w203,w514,w309,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_0 : b6_41_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_41_1 : List State := [(1,[w90,w384,w203,w10,w153,w19]),(1,[w90,w389,w422,w309,w115,w153]),(1,[w90,w422,w10,w153,w362,w278]),(1,[w90,w422,w211,w115,w153,w189]),(1,[w90,w422,w309,w115,w349,w153]),(1,[w90,w422,w309,w127,w153,w278]),(1,[w90,w422,w309,w211,w115,w153]),(1,[w90,w491,w309,w115,w127,w153]),(1,[w203,w389,w422,w10,w153,w446]),(1,[w301,w39,w90,w203,w20,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_1 : b6_41_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_41_2 : List State := [(1,[w301,w39,w90,w203,w112,w162]),(1,[w301,w58,w90,w10,w153]),(1,[w301,w90,w10,w115,w247,w462]),(1,[w301,w90,w10,w138,w462,w19]),(1,[w301,w90,w10,w494,w127,w153]),(1,[w301,w90,w193,w203,w10,w278]),(1,[w301,w90,w203,w10,w115,w176]),(1,[w301,w90,w203,w10,w138,w112]),(1,[w301,w90,w203,w10,w183,w462]),(1,[w301,w90,w203,w10,w430,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_2 : b6_41_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_41_3 : List State := [(1,[w301,w90,w203,w10,w448,w257]),(1,[w301,w90,w203,w10,w462,w520]),(1,[w301,w90,w203,w153,w433,w20]),(1,[w301,w90,w203,w153,w532,w112]),(1,[w301,w90,w203,w422,w10,w52]),(1,[w301,w90,w203,w422,w50,w96]),(1,[w301,w90,w203,w422,w173,w174]),(1,[w301,w90,w203,w422,w173,w314]),(1,[w301,w90,w211,w127,w153,w462]),(1,[w301,w90,w240,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_3 : b6_41_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_41_4 : List State := [(1,[w301,w90,w422,w211,w452,w153]),(1,[w301,w110,w203,w422,w153,w100]),(1,[w301,w203,w96,w428,w153]),(1,[w301,w203,w422,w10,w122,w138]),(1,[w301,w203,w422,w10,w153,w450]),(1,[w301,w203,w422,w10,w362,w42]),(1,[w301,w203,w422,w514,w211,w153]),(1,[w301,w203,w482,w514,w10,w153]),(1,[w301,w203,w514,w10,w96,w153]),(1,[w301,w203,w514,w96,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_4 : b6_41_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_41_5 : List State := [(1,[w301,w203,w514,w428,w115,w153]),(1,[w301,w339,w422,w10,w153,w376]),(1,[w325,w389,w422,w10,w153,w19]),(1,[w339,w203,w422,w10,w448,w127]),(1,[w422,w309,w122,w127,w153,w19]),(1,[w422,w514,w309,w115,w127,w153]),(2,[w90,w422,w309,w138,w153]),(2,[w301,w90,w10,w456,w153]),(2,[w301,w339,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_41_5 : b6_41_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_42_0 : List State := [(1,[w26,w301,w90,w203,w10,w162]),(1,[w39,w90,w422,w309,w153,w278]),(1,[w39,w203,w422,w309,w153,w117]),(1,[w39,w203,w482,w309,w153,w19]),(1,[w55,w90,w203,w422,w309,w153]),(1,[w90,w203,w10,w243,w127,w153]),(1,[w90,w203,w309,w153,w173,w19]),(1,[w90,w203,w422,w10,w310,w153]),(1,[w90,w203,w422,w309,w153,w157]),(1,[w90,w203,w422,w309,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_0 : b6_42_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_42_1 : List State := [(1,[w90,w309,w492,w115,w127,w153]),(1,[w90,w389,w422,w10,w127,w278]),(1,[w90,w389,w422,w211,w115,w127]),(1,[w90,w422,w10,w115,w348,w189]),(1,[w90,w422,w10,w344,w127,w187]),(1,[w90,w422,w211,w390,w153]),(1,[w203,w10,w122,w448,w127,w153]),(1,[w301,w39,w90,w203,w10,w160]),(1,[w301,w39,w203,w10,w462,w433]),(1,[w301,w90,w10,w115,w462,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_1 : b6_42_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_42_2 : List State := [(1,[w301,w90,w193,w10,w153,w278]),(1,[w301,w90,w203,w10,w448,w362]),(1,[w301,w90,w203,w10,w452,w117]),(1,[w301,w90,w203,w10,w452,w162]),(1,[w301,w90,w203,w10,w452,w478]),(1,[w301,w90,w203,w10,w517,w153]),(1,[w301,w90,w203,w422,w10,w156]),(1,[w301,w90,w203,w422,w127,w176]),(1,[w301,w90,w203,w422,w278,w279]),(1,[w301,w90,w203,w462,w465])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_2 : b6_42_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_42_3 : List State := [(1,[w301,w90,w211,w127,w153,w112]),(1,[w301,w90,w389,w514,w10,w153]),(1,[w301,w90,w422,w10,w247,w278]),(1,[w301,w90,w422,w211,w153,w314]),(1,[w301,w90,w422,w211,w153,w376]),(1,[w301,w90,w422,w211,w362,w19]),(1,[w301,w90,w448,w127,w153,w157]),(1,[w301,w203,w10,w115,w134,w452]),(1,[w301,w203,w422,w10,w138,w42]),(1,[w301,w203,w422,w514,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_3 : b6_42_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_42_4 : List State := [(1,[w301,w422,w40,w211,w153,w19]),(1,[w329,w39,w203,w10,w153,w19]),(1,[w339,w203,w422,w10,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_42_4 : b6_42_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_43_0 : List State := [(0,[w90,w222,w422,w10,w138,w153,w19]),(1,[w39,w90,w389,w309,w153,w19]),(1,[w39,w203,w309,w153,w19,w433]),(1,[w39,w203,w422,w309,w402,w19]),(1,[w90,w203,w10,w452,w153,w296]),(1,[w90,w203,w309,w115,w153,w462]),(1,[w90,w203,w309,w130,w153,w19]),(1,[w90,w203,w309,w448,w153,w19]),(1,[w90,w203,w422,w390,w153,w19]),(1,[w90,w422,w10,w115,w257,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_0 : b6_43_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_43_1 : List State := [(1,[w90,w422,w211,w115,w344,w153]),(1,[w90,w422,w482,w309,w153]),(1,[w203,w422,w10,w122,w138,w153]),(1,[w301,w39,w90,w203,w422,w364]),(1,[w301,w90,w10,w115,w127,w502]),(1,[w301,w90,w10,w138,w456,w153]),(1,[w301,w90,w10,w428,w153,w376]),(1,[w301,w90,w10,w452,w153,w421]),(1,[w301,w90,w96,w115,w127,w462]),(1,[w301,w90,w110,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_1 : b6_43_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_43_2 : List State := [(1,[w301,w90,w202,w422,w10,w153]),(1,[w301,w90,w203,w10,w11,w462]),(1,[w301,w90,w203,w10,w153,w87]),(1,[w301,w90,w203,w10,w462,w216]),(1,[w301,w90,w203,w422,w153,w279]),(1,[w301,w90,w203,w491,w211,w153]),(1,[w301,w90,w240,w514,w10,w153]),(1,[w301,w90,w422,w10,w153,w75]),(1,[w301,w90,w422,w153,w279]),(1,[w301,w90,w422,w482,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_2 : b6_43_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_43_3 : List State := [(1,[w301,w90,w422,w482,w153,w532]),(1,[w301,w90,w491,w211,w153]),(1,[w301,w110,w203,w422,w153,w42]),(1,[w301,w203,w422,w122,w153,w532]),(1,[w301,w203,w422,w153,w42,w532]),(1,[w301,w203,w422,w309,w153,w446]),(1,[w301,w339,w203,w422,w10,w278]),(1,[w301,w422,w10,w122,w127,w402]),(1,[w301,w422,w10,w138,w153,w42]),(1,[w301,w422,w10,w211,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_3 : b6_43_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_43_4 : List State := [(1,[w301,w422,w514,w211,w153]),(1,[w301,w482,w514,w10,w153]),(1,[w301,w514,w10,w122,w127,w153]),(1,[w325,w90,w203,w422,w153,w314]),(1,[w339,w203,w10,w115,w127,w462]),(1,[w339,w203,w422,w309,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_43_4 : b6_43_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_44_0 : List State := [(1,[w15,w39,w90,w203,w309,w153]),(1,[w39,w90,w203,w389,w10,w462]),(1,[w39,w90,w203,w514,w309,w153]),(1,[w39,w90,w240,w309,w153,w19]),(1,[w39,w90,w309,w448,w127,w153]),(1,[w39,w90,w389,w422,w153,w216]),(1,[w39,w90,w422,w211,w153,w362]),(1,[w39,w339,w203,w422,w10,w138]),(1,[w90,w203,w10,w309,w173,w19]),(1,[w90,w203,w10,w462,w19,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_0 : b6_44_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_44_1 : List State := [(1,[w90,w203,w287,w10,w153,w296]),(1,[w90,w203,w309,w115,w153,w112]),(1,[w90,w203,w309,w153,w462]),(1,[w90,w203,w309,w492,w127,w153]),(1,[w90,w203,w389,w422,w10,w173]),(1,[w90,w203,w389,w422,w428,w153]),(1,[w90,w203,w422,w153,w362,w532]),(1,[w90,w203,w422,w428,w153,w362]),(1,[w90,w422,w10,w362,w278,w19]),(1,[w90,w422,w309,w115,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_1 : b6_44_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_44_2 : List State := [(1,[w203,w422,w514,w10,w309,w153]),(1,[w203,w514,w96,w115,w127,w153]),(1,[w301,w39,w90,w203,w19,w469]),(1,[w301,w39,w90,w203,w309,w462]),(1,[w301,w39,w90,w240,w462,w19]),(1,[w301,w39,w90,w389,w422,w162]),(1,[w301,w39,w240,w10,w153,w42]),(1,[w301,w90,w10,w116,w452,w153]),(1,[w301,w90,w10,w153,w376,w507]),(1,[w301,w90,w10,w448,w127,w257])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_2 : b6_44_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_44_3 : List State := [(1,[w301,w90,w10,w448,w134,w153]),(1,[w301,w90,w10,w452,w485,w153]),(1,[w301,w90,w146,w422,w211,w153]),(1,[w301,w90,w193,w211,w127,w153]),(1,[w301,w90,w203,w10,w157,w462]),(1,[w301,w90,w203,w422,w6,w153]),(1,[w301,w90,w203,w422,w96,w162]),(1,[w301,w90,w203,w422,w241,w153]),(1,[w301,w90,w203,w422,w362,w363]),(1,[w301,w90,w203,w422,w402,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_3 : b6_44_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_44_4 : List State := [(1,[w301,w90,w203,w491,w153,w42]),(1,[w301,w90,w422,w211,w428,w153]),(1,[w301,w90,w422,w211,w531,w153]),(1,[w301,w90,w422,w241,w153]),(1,[w301,w90,w422,w309,w390,w153]),(1,[w301,w203,w10,w115,w122,w462]),(1,[w301,w203,w491,w514,w10,w153]),(1,[w301,w339,w203,w10,w127,w462]),(1,[w301,w339,w203,w10,w153,w42]),(1,[w301,w422,w10,w122,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_4 : b6_44_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_44_5 : List State := [(1,[w339,w203,w10,w115,w127,w112]),(1,[w339,w203,w422,w211,w115,w127]),(2,[w90,w422,w309,w153,w278]),(2,[w301,w39,w90,w211,w462]),(2,[w301,w203,w10,w462,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_44_5 : b6_44_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_45_0 : List State := [(1,[w15,w301,w90,w422,w211,w153]),(1,[w39,w90,w389,w422,w309,w153]),(1,[w39,w90,w422,w309,w211,w153]),(1,[w39,w203,w491,w309,w153,w19]),(1,[w39,w360,w203,w10,w153,w19]),(1,[w90,w10,w115,w127,w348,w462]),(1,[w90,w10,w448,w127,w153,w362]),(1,[w90,w203,w10,w309,w452,w153]),(1,[w90,w203,w10,w448,w127,w187]),(1,[w90,w203,w309,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_0 : b6_45_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_45_1 : List State := [(1,[w90,w203,w309,w492,w153]),(1,[w90,w203,w491,w10,w138,w153]),(1,[w90,w422,w10,w138,w353,w153]),(1,[w90,w422,w10,w257,w138,w153]),(1,[w203,w422,w10,w115,w127,w350]),(1,[w203,w422,w10,w309,w340,w153]),(1,[w203,w422,w514,w309,w115,w153]),(1,[w301,w39,w90,w10,w211,w162]),(1,[w301,w39,w90,w203,w16,w153]),(1,[w301,w39,w90,w240,w10,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_1 : b6_45_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_45_2 : List State := [(1,[w301,w39,w203,w10,w511,w19]),(1,[w301,w90,w10,w448,w127,w362]),(1,[w301,w90,w193,w10,w211,w153]),(1,[w301,w90,w193,w211,w153]),(1,[w301,w90,w193,w240,w10,w153]),(1,[w301,w90,w203,w10,w118,w462]),(1,[w301,w90,w203,w10,w153,w136]),(1,[w301,w90,w203,w10,w173,w117]),(1,[w301,w90,w203,w10,w173,w162]),(1,[w301,w90,w203,w10,w428,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_2 : b6_45_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_45_3 : List State := [(1,[w301,w90,w203,w40,w153,w20]),(1,[w301,w90,w203,w211,w127,w462]),(1,[w301,w90,w203,w252,w10,w153]),(1,[w301,w90,w203,w422,w126,w153]),(1,[w301,w90,w203,w422,w157,w362]),(1,[w301,w90,w203,w422,w367,w19]),(1,[w301,w90,w203,w422,w428,w138]),(1,[w301,w90,w203,w514,w515,w153]),(1,[w301,w90,w211,w127,w462]),(1,[w301,w90,w422,w153,w157,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_3 : b6_45_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_45_4 : List State := [(1,[w301,w90,w422,w211,w12,w153]),(1,[w301,w203,w10,w115,w452,w446]),(1,[w301,w203,w10,w134,w153,w42]),(1,[w301,w203,w10,w153,w100,w433]),(1,[w301,w203,w422,w10,w122,w278]),(1,[w301,w422,w211,w153,w19,w100]),(1,[w339,w203,w10,w428,w115,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_45_4 : b6_45_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_46_0 : List State := [(1,[w2,w301,w90,w422,w211,w153]),(1,[w3,w90,w203,w422,w138,w153]),(1,[w39,w90,w240,w422,w309,w153]),(1,[w39,w389,w422,w10,w153,w314]),(1,[w39,w389,w422,w10,w362,w19]),(1,[w90,w203,w422,w115,w153,w293]),(1,[w90,w203,w422,w127,w153,w363]),(1,[w90,w203,w422,w309,w348,w153]),(1,[w90,w422,w10,w211,w153,w296]),(1,[w203,w422,w309,w122,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_0 : b6_46_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_46_1 : List State := [(1,[w203,w422,w309,w153,w42]),(1,[w301,w10,w115,w452,w153,w42]),(1,[w301,w39,w90,w138,w462,w19]),(1,[w301,w39,w90,w203,w462,w100]),(1,[w301,w90,w10,w153,w507]),(1,[w301,w90,w10,w211,w462]),(1,[w301,w90,w40,w211,w153,w19]),(1,[w301,w90,w193,w203,w153,w157]),(1,[w301,w90,w203,w10,w153,w507]),(1,[w301,w90,w203,w10,w153,w520])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_1 : b6_46_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_46_2 : List State := [(1,[w301,w90,w203,w10,w211,w462]),(1,[w301,w90,w203,w10,w243,w153]),(1,[w301,w90,w203,w10,w247,w452]),(1,[w301,w90,w203,w10,w429,w153]),(1,[w301,w90,w203,w10,w449,w153]),(1,[w301,w90,w203,w10,w452,w421]),(1,[w301,w90,w203,w10,w462,w20]),(1,[w301,w90,w203,w10,w462,w112]),(1,[w301,w90,w203,w240,w10,w462]),(1,[w301,w90,w203,w422,w462,w465])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_2 : b6_46_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_46_3 : List State := [(1,[w301,w90,w203,w444,w173,w19]),(1,[w301,w90,w203,w447,w10,w153]),(1,[w301,w90,w240,w10,w462]),(1,[w301,w90,w482,w10,w448,w153]),(1,[w301,w203,w10,w122,w448,w153]),(1,[w301,w203,w422,w10,w96,w138]),(1,[w301,w203,w422,w10,w153,w415]),(1,[w301,w203,w422,w40,w153,w42]),(1,[w301,w203,w422,w514,w10,w362]),(1,[w301,w325,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_3 : b6_46_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_46_4 : List State := [(1,[w301,w339,w422,w10,w138,w153]),(1,[w301,w422,w10,w346,w127,w153]),(1,[w301,w422,w482,w10,w153,w446]),(2,[w90,w203,w389,w10,w462]),(2,[w90,w203,w514,w309,w153]),(2,[w90,w309,w448,w127,w153]),(2,[w90,w422,w211,w153,w362]),(2,[w301,w90,w203,w10,w81]),(2,[w301,w90,w203,w157,w462]),(2,[w339,w203,w422,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_46_4 : b6_46_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_47_0 : List State := [(0,[w90,w422,w10,w115,w127,w153,w224]),(1,[w28,w301,w39,w90,w10,w153]),(1,[w90,w203,w309,w153,w19,w42]),(1,[w90,w203,w309,w428,w127,w153]),(1,[w90,w203,w422,w116,w128,w153]),(1,[w90,w203,w422,w309,w153,w216]),(1,[w90,w203,w422,w309,w340,w153]),(1,[w90,w422,w309,w115,w153,w278]),(1,[w203,w422,w309,w127,w134,w153]),(1,[w301,w39,w90,w203,w433,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_0 : b6_47_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_47_1 : List State := [(1,[w301,w39,w90,w203,w532,w162]),(1,[w301,w90,w10,w115,w452,w187]),(1,[w301,w90,w10,w138,w153,w42]),(1,[w301,w90,w10,w448,w484,w127]),(1,[w301,w90,w96,w448,w127,w153]),(1,[w301,w90,w203,w10,w122,w462]),(1,[w301,w90,w203,w10,w153,w89]),(1,[w301,w90,w203,w27,w153,w19]),(1,[w301,w90,w203,w127,w462,w465]),(1,[w301,w90,w203,w422,w153,w224])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_1 : b6_47_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_47_2 : List State := [(1,[w301,w90,w203,w422,w211,w362]),(1,[w301,w90,w203,w422,w475,w19]),(1,[w301,w90,w203,w444,w10,w462]),(1,[w301,w90,w203,w462,w19,w20]),(1,[w301,w90,w211,w115,w153,w462]),(1,[w301,w90,w422,w211,w138,w153]),(1,[w301,w90,w422,w211,w362]),(1,[w301,w90,w422,w482,w10,w278]),(1,[w301,w203,w422,w10,w162,w446]),(1,[w301,w203,w422,w10,w462,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_2 : b6_47_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_47_3 : List State := [(1,[w301,w203,w422,w514,w96,w153]),(1,[w301,w203,w514,w10,w153,w433]),(1,[w301,w422,w309,w115,w134,w153]),(1,[w316,w90,w203,w422,w10,w153]),(2,[w90,w389,w422,w309,w153]),(2,[w90,w422,w309,w211,w153]),(2,[w301,w90,w203,w10,w176]),(2,[w301,w203,w514,w428,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_47_3 : b6_47_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_48_0 : List State := [(1,[w28,w301,w90,w10,w153,w19]),(1,[w39,w203,w309,w122,w153,w19]),(1,[w39,w203,w422,w309,w153,w446]),(1,[w90,w203,w10,w309,w428,w153]),(1,[w90,w203,w389,w10,w448,w153]),(1,[w90,w203,w422,w309,w19,w162]),(1,[w90,w309,w115,w127,w452,w153]),(1,[w90,w339,w203,w491,w10,w153]),(1,[w90,w384,w203,w10,w115,w127]),(1,[w90,w384,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_0 : b6_48_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_48_1 : List State := [(1,[w90,w389,w422,w10,w257,w153]),(1,[w90,w422,w10,w138,w153,w362]),(1,[w203,w422,w309,w153,w19,w516]),(1,[w301,w10,w96,w115,w452,w153]),(1,[w301,w39,w10,w122,w452,w153]),(1,[w301,w39,w90,w203,w462,w42]),(1,[w301,w39,w90,w203,w462,w469]),(1,[w301,w39,w203,w147,w153,w19]),(1,[w301,w39,w482,w10,w19,w162]),(1,[w301,w90,w10,w115,w348,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_1 : b6_48_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_48_2 : List State := [(1,[w301,w90,w10,w115,w452,w189]),(1,[w301,w90,w10,w122,w127,w462]),(1,[w301,w90,w10,w428,w138,w153]),(1,[w301,w90,w10,w448,w127,w376]),(1,[w301,w90,w115,w452,w153,w157]),(1,[w301,w90,w193,w203,w10,w153]),(1,[w301,w90,w203,w10,w153,w124]),(1,[w301,w90,w203,w153,w157,w42]),(1,[w301,w90,w203,w435,w10,w153]),(1,[w301,w90,w203,w491,w10,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_2 : b6_48_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_48_3 : List State := [(1,[w301,w90,w211,w115,w153,w112]),(1,[w301,w90,w422,w10,w138,w402]),(1,[w301,w90,w422,w10,w153,w379]),(1,[w301,w90,w422,w211,w462,w19]),(1,[w301,w110,w203,w422,w96,w153]),(1,[w301,w110,w203,w514,w153,w19]),(1,[w301,w203,w10,w173,w19,w446]),(1,[w301,w203,w10,w428,w515,w153]),(1,[w301,w203,w10,w448,w153,w42]),(1,[w301,w203,w422,w10,w153,w454])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_3 : b6_48_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_48_4 : List State := [(1,[w301,w203,w422,w96,w428,w153]),(1,[w301,w203,w491,w10,w134,w153]),(1,[w301,w203,w514,w96,w115,w127]),(1,[w301,w339,w203,w422,w153,w157]),(1,[w301,w422,w10,w96,w241,w153]),(1,[w301,w422,w10,w517,w127,w153]),(2,[w90,w240,w422,w309,w153]),(2,[w301,w90,w203,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_48_4 : b6_48_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_49_0 : List State := [(1,[w9,w301,w90,w203,w422,w153]),(1,[w28,w301,w90,w10,w153,w42]),(1,[w34,w90,w203,w422,w309,w153]),(1,[w39,w90,w203,w309,w153,w129]),(1,[w39,w90,w422,w309,w390,w153]),(1,[w39,w309,w448,w127,w153,w19]),(1,[w90,w193,w203,w309,w153,w19]),(1,[w90,w203,w389,w422,w10,w162]),(1,[w90,w203,w422,w10,w278,w412]),(1,[w90,w203,w422,w10,w344,w348])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_0 : b6_49_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_49_1 : List State := [(1,[w90,w203,w422,w10,w402,w296]),(1,[w90,w203,w422,w173,w19,w296]),(1,[w90,w203,w422,w309,w153,w462]),(1,[w90,w203,w514,w10,w138,w153]),(1,[w90,w422,w309,w127,w153,w187]),(1,[w203,w422,w10,w122,w153,w296]),(1,[w203,w422,w10,w138,w153,w42]),(1,[w203,w422,w10,w153,w42,w296]),(1,[w301,w10,w428,w115,w134,w153]),(1,[w301,w39,w422,w211,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_1 : b6_49_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_49_2 : List State := [(1,[w301,w67,w203,w422,w10,w153]),(1,[w301,w90,w10,w127,w456,w153]),(1,[w301,w90,w10,w278,w462]),(1,[w301,w90,w10,w344,w127,w462]),(1,[w301,w90,w203,w10,w115,w502]),(1,[w301,w90,w203,w10,w153,w131]),(1,[w301,w90,w203,w10,w153,w343]),(1,[w301,w90,w203,w10,w278,w462]),(1,[w301,w90,w203,w10,w448,w138]),(1,[w301,w90,w203,w10,w462,w477])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_2 : b6_49_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_49_3 : List State := [(1,[w301,w90,w203,w153,w462,w42]),(1,[w301,w90,w203,w173,w174,w19]),(1,[w301,w90,w203,w422,w153,w293]),(1,[w301,w90,w203,w422,w428,w278]),(1,[w301,w90,w203,w426,w10,w153]),(1,[w301,w90,w203,w491,w96,w153]),(1,[w301,w90,w203,w526,w10,w153]),(1,[w301,w90,w422,w10,w138,w462]),(1,[w301,w90,w422,w10,w153,w370]),(1,[w301,w90,w422,w153,w19,w373])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_3 : b6_49_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_49_4 : List State := [(1,[w301,w90,w422,w211,w153,w373]),(1,[w301,w133,w203,w422,w10,w153]),(1,[w301,w203,w235,w10,w153,w19]),(1,[w301,w240,w10,w153,w19,w516]),(1,[w301,w325,w240,w10,w153,w19]),(1,[w301,w339,w422,w10,w153,w278]),(1,[w301,w422,w10,w115,w153,w415]),(1,[w301,w422,w10,w122,w153,w189]),(1,[w301,w422,w10,w122,w247,w127]),(1,[w301,w482,w10,w153,w19,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_4 : b6_49_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_49_5 : List State := [(1,[w325,w203,w422,w309,w153,w19]),(1,[w422,w211,w115,w127,w134,w153]),(2,[w301,w39,w240,w10,w162]),(2,[w301,w422,w10,w144,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_49_5 : b6_49_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_50_0 : List State := [(1,[w21,w90,w203,w422,w309,w153]),(1,[w26,w301,w90,w422,w211,w153]),(1,[w49,w301,w203,w10,w153,w42]),(1,[w90,w10,w115,w127,w462,w296]),(1,[w90,w125,w203,w422,w309,w153]),(1,[w90,w203,w309,w153,w462,w19]),(1,[w90,w203,w422,w10,w153,w412]),(1,[w90,w203,w422,w309,w127,w278]),(1,[w90,w203,w422,w309,w153,w20]),(1,[w90,w203,w422,w309,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_0 : b6_50_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_50_1 : List State := [(1,[w90,w203,w422,w309,w492,w153]),(1,[w90,w422,w10,w211,w390,w153]),(1,[w90,w422,w309,w115,w127,w402]),(1,[w90,w422,w309,w390,w115,w153]),(1,[w90,w514,w309,w115,w127,w153]),(1,[w203,w422,w309,w118,w153,w19]),(1,[w203,w422,w309,w153,w19,w446]),(1,[w301,w39,w90,w444,w211,w153]),(1,[w301,w39,w482,w10,w153,w20]),(1,[w301,w90,w110,w203,w462,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_1 : b6_50_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_50_2 : List State := [(1,[w301,w90,w203,w10,w197,w153]),(1,[w301,w90,w203,w10,w278,w112]),(1,[w301,w90,w203,w10,w518,w153]),(1,[w301,w90,w203,w173,w475,w19]),(1,[w301,w90,w203,w422,w10,w364]),(1,[w301,w90,w203,w422,w42,w162]),(1,[w301,w90,w203,w444,w10,w173]),(1,[w301,w90,w203,w444,w428,w153]),(1,[w301,w90,w422,w10,w247,w187]),(1,[w301,w90,w422,w211,w11,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_2 : b6_50_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_50_3 : List State := [(1,[w301,w90,w422,w211,w153,w278]),(1,[w301,w90,w422,w241,w153,w19]),(1,[w301,w90,w422,w483,w127,w153]),(1,[w301,w203,w10,w127,w462,w446]),(1,[w301,w203,w10,w153,w42,w446]),(1,[w301,w203,w40,w96,w153,w19]),(1,[w301,w203,w422,w10,w96,w278]),(1,[w301,w203,w422,w10,w134,w362]),(1,[w301,w482,w10,w115,w127,w42]),(1,[w302,w90,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_3 : b6_50_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_50_4 : List State := [(1,[w339,w193,w203,w10,w115,w127]),(1,[w339,w203,w422,w115,w127,w532]),(2,[w203,w422,w309,w153,w446]),(2,[w301,w90,w211,w115,w462]),(2,[w301,w90,w422,w483,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_50_4 : b6_50_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_51_0 : List State := [(1,[w28,w301,w90,w203,w10,w153]),(1,[w39,w90,w203,w389,w462,w19]),(1,[w39,w482,w10,w153,w362,w19]),(1,[w39,w482,w309,w127,w153,w19]),(1,[w90,w10,w115,w452,w153,w362]),(1,[w90,w193,w203,w422,w309,w153]),(1,[w90,w203,w10,w115,w127,w271]),(1,[w90,w203,w389,w422,w10,w412]),(1,[w90,w203,w422,w138,w153,w42]),(1,[w90,w203,w422,w153,w42,w296])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_0 : b6_51_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_51_1 : List State := [(1,[w90,w203,w491,w10,w153,w296]),(1,[w90,w389,w222,w422,w153,w19]),(1,[w90,w422,w10,w138,w153,w314]),(1,[w90,w422,w10,w138,w153,w376]),(1,[w90,w422,w10,w247,w138,w153]),(1,[w90,w422,w115,w127,w153,w327]),(1,[w90,w422,w309,w115,w127,w462]),(1,[w90,w422,w482,w10,w309,w153]),(1,[w203,w422,w309,w96,w153]),(1,[w203,w422,w309,w96,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_1 : b6_51_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_51_2 : List State := [(1,[w301,w39,w10,w456,w153,w19]),(1,[w301,w39,w90,w203,w10,w271]),(1,[w301,w39,w90,w240,w422,w162]),(1,[w301,w39,w203,w428,w153,w20]),(1,[w301,w90,w10,w428,w153,w278]),(1,[w301,w90,w10,w452,w153,w376]),(1,[w301,w90,w110,w203,w10,w162]),(1,[w301,w90,w203,w10,w115,w456]),(1,[w301,w90,w203,w10,w116,w462]),(1,[w301,w90,w203,w10,w452,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_2 : b6_51_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_51_3 : List State := [(1,[w301,w90,w203,w10,w492,w153]),(1,[w301,w90,w203,w422,w10,w152]),(1,[w301,w90,w203,w422,w153,w465]),(1,[w301,w90,w203,w422,w173,w100]),(1,[w301,w90,w254,w422,w10,w153]),(1,[w301,w90,w422,w522,w10,w153]),(1,[w301,w90,w482,w10,w115,w462]),(1,[w301,w203,w10,w452,w518,w153]),(1,[w301,w203,w240,w10,w153,w42]),(1,[w301,w203,w422,w10,w278,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_3 : b6_51_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_51_4 : List State := [(1,[w301,w203,w422,w40,w96,w153]),(1,[w301,w339,w422,w211,w127,w153]),(1,[w301,w422,w211,w127,w153,w446]),(1,[w422,w309,w340,w115,w127,w153]),(2,[w90,w422,w309,w390,w153]),(2,[w301,w90,w422,w211,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_51_4 : b6_51_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_52_0 : List State := [(0,[w90,w422,w211,w115,w127,w153,w42]),(1,[w39,w90,w203,w389,w10,w162]),(1,[w39,w90,w422,w211,w138,w153]),(1,[w39,w203,w309,w492,w153,w19]),(1,[w39,w203,w422,w309,w173,w19]),(1,[w39,w422,w309,w115,w134,w153]),(1,[w44,w90,w203,w422,w309,w153]),(1,[w49,w301,w203,w422,w10,w183]),(1,[w90,w10,w115,w344,w127,w462]),(1,[w90,w203,w10,w309,w462,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_0 : b6_52_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_52_1 : List State := [(1,[w90,w203,w422,w115,w153,w363]),(1,[w90,w203,w422,w309,w153,w173]),(1,[w90,w203,w422,w428,w138,w153]),(1,[w90,w211,w115,w448,w127,w153]),(1,[w90,w339,w203,w422,w10,w362]),(1,[w90,w422,w10,w115,w257,w189]),(1,[w90,w422,w10,w348,w138,w153]),(1,[w90,w422,w211,w390,w127,w153]),(1,[w90,w422,w482,w309,w115,w153]),(1,[w301,w39,w90,w203,w309,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_1 : b6_52_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_52_2 : List State := [(1,[w301,w39,w90,w422,w153,w373]),(1,[w301,w39,w90,w422,w482,w162]),(1,[w301,w39,w203,w10,w50,w19]),(1,[w301,w39,w203,w153,w100,w433]),(1,[w301,w39,w240,w10,w127,w162]),(1,[w301,w39,w240,w309,w153,w19]),(1,[w301,w46,w90,w422,w211,w153]),(1,[w301,w90,w10,w127,w257,w462]),(1,[w301,w90,w10,w127,w462,w187]),(1,[w301,w90,w10,w448,w348,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_2 : b6_52_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_52_3 : List State := [(1,[w301,w90,w10,w462,w19,w376]),(1,[w301,w90,w10,w517,w127,w153]),(1,[w301,w90,w193,w203,w309,w153]),(1,[w301,w90,w203,w10,w96,w462]),(1,[w301,w90,w203,w10,w153,w43]),(1,[w301,w90,w203,w414,w10,w153]),(1,[w301,w90,w203,w422,w10,w164]),(1,[w301,w90,w203,w428,w115,w462]),(1,[w301,w90,w203,w490,w10,w153]),(1,[w301,w90,w240,w422,w241,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_3 : b6_52_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_52_4 : List State := [(1,[w301,w90,w422,w211,w118,w153]),(1,[w301,w90,w422,w211,w153,w100]),(1,[w301,w90,w422,w482,w153,w157]),(1,[w301,w90,w422,w491,w211,w153]),(1,[w301,w90,w491,w211,w115,w153]),(1,[w301,w110,w203,w40,w153,w19]),(1,[w301,w146,w203,w514,w10,w153]),(1,[w301,w203,w422,w122,w153,w157]),(1,[w301,w203,w514,w10,w134,w153]),(1,[w301,w240,w422,w10,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_4 : b6_52_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_52_5 : List State := [(1,[w301,w339,w422,w10,w211,w153]),(1,[w301,w422,w10,w115,w134,w257]),(1,[w301,w422,w514,w211,w115,w153]),(1,[w301,w482,w514,w10,w115,w153]),(1,[w422,w309,w115,w127,w153,w42]),(2,[w28,w301,w90,w10,w153]),(2,[w301,w90,w422,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_52_5 : b6_52_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_53_0 : List State := [(1,[w39,w146,w203,w309,w153,w19]),(1,[w39,w482,w10,w153,w19,w296]),(1,[w90,w203,w10,w115,w344,w452]),(1,[w90,w203,w10,w448,w153,w362]),(1,[w90,w203,w309,w115,w448,w153]),(1,[w90,w203,w389,w10,w115,w462]),(1,[w90,w203,w389,w422,w211,w153]),(1,[w203,w422,w309,w115,w134,w153]),(1,[w203,w422,w514,w309,w153]),(1,[w301,w10,w122,w127,w153,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_0 : b6_53_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_53_1 : List State := [(1,[w301,w39,w90,w10,w462,w488]),(1,[w301,w63,w203,w422,w10,w278]),(1,[w301,w90,w193,w203,w197,w153]),(1,[w301,w90,w198,w422,w10,w153]),(1,[w301,w90,w203,w4,w10,w462]),(1,[w301,w90,w203,w10,w118,w162]),(1,[w301,w90,w203,w10,w448,w278]),(1,[w301,w90,w203,w10,w462,w117]),(1,[w301,w90,w203,w10,w462,w162]),(1,[w301,w90,w203,w10,w462,w478])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_1 : b6_53_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_53_2 : List State := [(1,[w301,w90,w203,w96,w115,w452]),(1,[w301,w90,w203,w115,w462,w465]),(1,[w301,w90,w203,w309,w462]),(1,[w301,w90,w203,w422,w10,w158]),(1,[w301,w90,w203,w422,w96,w362]),(1,[w301,w90,w203,w422,w173,w42]),(1,[w301,w90,w203,w422,w281,w19]),(1,[w301,w90,w203,w422,w401,w153]),(1,[w301,w90,w203,w448,w153,w532]),(1,[w301,w90,w220,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_2 : b6_53_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_53_3 : List State := [(1,[w301,w90,w422,w10,w483,w153]),(1,[w301,w90,w422,w127,w153,w279]),(1,[w301,w90,w422,w153,w157,w278]),(1,[w301,w90,w422,w211,w115,w257]),(1,[w301,w90,w422,w211,w127,w402]),(1,[w301,w90,w422,w211,w153,w183]),(1,[w301,w90,w422,w211,w153,w296]),(1,[w301,w90,w422,w482,w483,w153]),(1,[w301,w203,w422,w514,w10,w138]),(1,[w301,w203,w422,w514,w153,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_3 : b6_53_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_53_4 : List State := [(1,[w301,w240,w10,w153,w42]),(1,[w301,w240,w514,w10,w153,w19]),(1,[w301,w325,w90,w203,w462,w19]),(1,[w301,w339,w203,w422,w340,w153]),(1,[w301,w389,w422,w10,w122,w153]),(1,[w301,w389,w422,w10,w153,w42]),(1,[w301,w422,w10,w115,w134,w362]),(1,[w301,w422,w10,w134,w144,w153]),(1,[w422,w10,w115,w134,w257,w153]),(1,[w422,w309,w96,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_4 : b6_53_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_53_5 : List State := [(2,[w301,w90,w203,w422,w176]),(2,[w301,w482,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_53_5 : b6_53_5.all (holds 14 5 prev5) = true := by decide +kernel
def b6_54_0 : List State := [(1,[w7,w301,w90,w422,w211,w153]),(1,[w39,w90,w203,w422,w153,w293]),(1,[w39,w203,w422,w309,w153,w314]),(1,[w49,w301,w90,w203,w10,w462]),(1,[w90,w203,w309,w448,w153]),(1,[w90,w203,w389,w422,w153,w42]),(1,[w90,w203,w389,w491,w10,w153]),(1,[w90,w203,w422,w390,w153]),(1,[w90,w389,w422,w211,w115,w153]),(1,[w90,w422,w10,w127,w362,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_0 : b6_54_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_54_1 : List State := [(1,[w90,w422,w10,w153,w278,w296]),(1,[w90,w422,w211,w127,w348,w153]),(1,[w90,w422,w211,w247,w127,w153]),(1,[w203,w422,w10,w115,w346,w127]),(1,[w301,w10,w115,w134,w452,w153]),(1,[w301,w10,w122,w127,w153,w112]),(1,[w301,w39,w203,w153,w433,w20]),(1,[w301,w90,w10,w153,w19,w507]),(1,[w301,w90,w113,w203,w10,w462]),(1,[w301,w90,w203,w10,w153,w477])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_1 : b6_54_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_54_2 : List State := [(1,[w301,w90,w203,w10,w344,w462]),(1,[w301,w90,w203,w10,w428,w362]),(1,[w301,w90,w203,w96,w448,w127]),(1,[w301,w90,w203,w422,w20,w162]),(1,[w301,w90,w203,w422,w153,w534]),(1,[w301,w90,w203,w422,w211,w138]),(1,[w301,w90,w203,w422,w299,w153]),(1,[w301,w90,w203,w444,w462,w19]),(1,[w301,w90,w211,w153,w462,w19]),(1,[w301,w90,w389,w10,w115,w452])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_2 : b6_54_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_54_3 : List State := [(1,[w301,w90,w422,w10,w187,w189]),(1,[w301,w90,w422,w10,w211,w402]),(1,[w301,w90,w422,w211,w115,w362]),(1,[w301,w90,w422,w211,w122,w153]),(1,[w301,w90,w422,w211,w127,w462]),(1,[w301,w90,w422,w211,w153,w42]),(1,[w301,w203,w10,w127,w134,w462]),(1,[w301,w203,w10,w153,w112,w446]),(1,[w301,w203,w444,w10,w173,w19]),(1,[w301,w203,w444,w428,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_3 : b6_54_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_54_4 : List State := [(1,[w301,w325,w90,w203,w10,w162]),(1,[w301,w339,w203,w422,w309,w153]),(1,[w307,w90,w203,w422,w10,w153]),(1,[w339,w203,w491,w10,w153,w19]),(2,[w90,w422,w211,w138,w153]),(2,[w301,w90,w203,w96,w462]),(2,[w422,w309,w115,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_54_4 : b6_54_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_55_0 : List State := [(0,[w203,w422,w10,w115,w127,w183,w42]),(1,[w28,w301,w90,w422,w10,w153]),(1,[w39,w203,w309,w428,w153,w19]),(1,[w39,w309,w115,w452,w153,w19]),(1,[w39,w422,w309,w153,w19,w376]),(1,[w90,w203,w10,w138,w153,w462]),(1,[w90,w203,w422,w10,w153,w293]),(1,[w90,w203,w491,w309,w153]),(1,[w90,w203,w514,w10,w153,w296]),(1,[w90,w422,w10,w138,w265,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_55_0 : b6_55_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_55_1 : List State := [(1,[w90,w422,w309,w448,w127,w153]),(1,[w301,w39,w10,w153,w19,w75]),(1,[w301,w39,w203,w10,w452,w117]),(1,[w301,w39,w482,w153,w19,w532]),(1,[w301,w90,w10,w115,w127,w507]),(1,[w301,w90,w10,w115,w456,w153]),(1,[w301,w90,w203,w10,w515,w153]),(1,[w301,w90,w203,w422,w10,w151]),(1,[w301,w90,w203,w422,w10,w160]),(1,[w301,w90,w203,w422,w153,w363])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_55_1 : b6_55_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_55_2 : List State := [(1,[w301,w90,w203,w422,w362,w42]),(1,[w301,w90,w203,w422,w402,w532]),(1,[w301,w90,w203,w491,w10,w138]),(1,[w301,w90,w203,w491,w153,w532]),(1,[w301,w90,w204,w422,w10,w153]),(1,[w301,w90,w384,w203,w10,w153]),(1,[w301,w90,w389,w10,w448,w127]),(1,[w301,w90,w422,w10,w153,w283]),(1,[w301,w90,w422,w10,w153,w507]),(1,[w301,w90,w422,w10,w211,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_55_2 : b6_55_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_55_3 : List State := [(1,[w301,w90,w422,w10,w257,w138]),(1,[w301,w90,w482,w10,w452,w153]),(1,[w301,w203,w10,w122,w452,w153]),(1,[w301,w203,w10,w448,w517,w127]),(1,[w301,w203,w422,w428,w134,w153]),(1,[w301,w422,w10,w134,w257,w153]),(1,[w301,w422,w309,w122,w127,w153]),(1,[w325,w90,w203,w491,w10,w153]),(1,[w332,w90,w203,w422,w10,w153]),(2,[w301,w90,w203,w10,w502])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_55_3 : b6_55_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_56_0 : List State := [(1,[w39,w90,w203,w153,w363,w19]),(1,[w39,w90,w422,w362,w278,w19]),(1,[w39,w203,w422,w309,w531,w153]),(1,[w39,w389,w422,w10,w278,w19]),(1,[w90,w203,w10,w138,w153,w112]),(1,[w90,w203,w309,w127,w452,w153]),(1,[w90,w203,w389,w10,w173,w19]),(1,[w90,w203,w422,w309,w257,w153]),(1,[w90,w422,w309,w115,w153,w189]),(1,[w203,w422,w309,w340,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_0 : b6_56_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_56_1 : List State := [(1,[w301,w10,w448,w127,w134,w153]),(1,[w301,w39,w90,w10,w462,w376]),(1,[w301,w39,w110,w203,w10,w462]),(1,[w301,w39,w240,w514,w10,w153]),(1,[w301,w86,w203,w422,w10,w153]),(1,[w301,w90,w10,w115,w453,w153]),(1,[w301,w90,w10,w452,w138,w153]),(1,[w301,w90,w203,w10,w462,w417]),(1,[w301,w90,w203,w96,w153,w462]),(1,[w301,w90,w203,w157,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_1 : b6_56_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_56_2 : List State := [(1,[w301,w90,w203,w309,w115,w452]),(1,[w301,w90,w203,w422,w138,w42]),(1,[w301,w90,w203,w422,w157,w278]),(1,[w301,w90,w203,w422,w173,w176]),(1,[w301,w90,w203,w422,w309,w402]),(1,[w301,w90,w203,w422,w398,w19]),(1,[w301,w90,w339,w203,w10,w462]),(1,[w301,w90,w382,w422,w10,w153]),(1,[w301,w90,w422,w10,w153,w377]),(1,[w301,w90,w514,w211,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_2 : b6_56_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_56_3 : List State := [(1,[w301,w203,w10,w115,w462,w446]),(1,[w301,w203,w10,w448,w127,w134]),(1,[w301,w203,w235,w10,w115,w127]),(1,[w301,w203,w235,w422,w10,w153]),(1,[w301,w203,w422,w96,w153,w100]),(1,[w301,w203,w422,w211,w153,w446]),(1,[w301,w235,w10,w115,w127,w153]),(1,[w301,w240,w422,w10,w173,w19]),(1,[w301,w339,w203,w514,w10,w153]),(1,[w301,w422,w10,w144,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_3 : b6_56_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_56_4 : List State := [(1,[w301,w422,w115,w134,w153,w532]),(2,[w90,w203,w422,w153,w293])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_56_4 : b6_56_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_57_0 : List State := [(1,[w15,w90,w203,w422,w309,w153]),(1,[w39,w90,w193,w203,w309,w153]),(1,[w39,w339,w203,w309,w153,w19]),(1,[w39,w482,w309,w115,w153,w19]),(1,[w67,w203,w422,w10,w153,w296]),(1,[w90,w203,w389,w10,w452,w153]),(1,[w90,w203,w389,w422,w390,w153]),(1,[w90,w203,w422,w10,w362,w278]),(1,[w90,w203,w422,w309,w153,w117]),(1,[w90,w203,w422,w309,w153,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_0 : b6_57_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_57_1 : List State := [(1,[w90,w240,w422,w10,w309,w153]),(1,[w90,w389,w422,w211,w153]),(1,[w203,w422,w309,w326,w153,w19]),(1,[w301,w10,w122,w452,w153]),(1,[w301,w10,w428,w122,w127,w153]),(1,[w301,w39,w10,w448,w134,w153]),(1,[w301,w39,w90,w203,w40,w462]),(1,[w301,w39,w90,w462,w19,w376]),(1,[w301,w90,w10,w116,w127,w462]),(1,[w301,w90,w110,w203,w422,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_1 : b6_57_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_57_2 : List State := [(1,[w301,w90,w115,w127,w462,w465]),(1,[w301,w90,w203,w10,w127,w81]),(1,[w301,w90,w203,w10,w173,w314]),(1,[w301,w90,w203,w10,w462,w421]),(1,[w301,w90,w203,w10,w462,w516]),(1,[w301,w90,w203,w96,w153,w112]),(1,[w301,w90,w203,w309,w448,w127]),(1,[w301,w90,w203,w422,w10,w178]),(1,[w301,w90,w203,w422,w309,w462]),(1,[w301,w90,w203,w462,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_2 : b6_57_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_57_3 : List State := [(1,[w301,w90,w211,w115,w448,w153]),(1,[w301,w90,w389,w10,w153,w462]),(1,[w301,w90,w422,w10,w402,w376]),(1,[w301,w90,w422,w173,w19,w376]),(1,[w301,w90,w422,w211,w390,w153]),(1,[w301,w110,w203,w10,w153,w100]),(1,[w301,w203,w10,w115,w452,w518]),(1,[w301,w203,w10,w428,w153,w446]),(1,[w301,w203,w422,w10,w134,w138]),(1,[w301,w203,w422,w10,w346,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_3 : b6_57_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_57_4 : List State := [(1,[w301,w203,w422,w514,w10,w278]),(1,[w301,w203,w444,w514,w153,w19]),(1,[w301,w339,w389,w422,w10,w153]),(1,[w301,w422,w211,w115,w153,w446]),(1,[w312,w39,w90,w203,w10,w153]),(2,[w301,w90,w203,w10,w456]),(2,[w301,w339,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_57_4 : b6_57_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_58_0 : List State := [(1,[w2,w90,w203,w422,w309,w153]),(1,[w39,w90,w203,w389,w422,w162]),(1,[w39,w90,w422,w211,w153,w296]),(1,[w90,w201,w10,w115,w127,w153]),(1,[w90,w203,w10,w309,w127,w462]),(1,[w90,w203,w10,w309,w153,w42]),(1,[w90,w203,w10,w309,w462]),(1,[w90,w203,w309,w153,w19,w433]),(1,[w90,w203,w389,w422,w10,w362]),(1,[w90,w203,w422,w10,w138,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_0 : b6_58_0.all (holds 14 5 prev5) = true := by decide +kernel
def b6_58_1 : List State := [(1,[w90,w203,w422,w10,w173,w296]),(1,[w90,w203,w422,w309,w402,w19]),(1,[w90,w203,w422,w428,w153,w296]),(1,[w90,w240,w422,w309,w115,w153]),(1,[w90,w389,w422,w10,w153,w362]),(1,[w90,w389,w422,w309,w127,w153]),(1,[w90,w422,w10,w344,w138,w153]),(1,[w90,w422,w211,w115,w258,w153]),(1,[w90,w422,w309,w211,w127,w153]),(1,[w203,w422,w444,w309,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_1 : b6_58_1.all (holds 14 5 prev5) = true := by decide +kernel
def b6_58_2 : List State := [(1,[w301,w39,w90,w422,w162,w376]),(1,[w301,w39,w482,w10,w402,w19]),(1,[w301,w58,w90,w10,w153,w19]),(1,[w301,w90,w10,w211,w153,w462]),(1,[w301,w90,w203,w10,w115,w87]),(1,[w301,w90,w203,w10,w127,w176]),(1,[w301,w90,w203,w10,w153,w478]),(1,[w301,w90,w203,w10,w452,w138]),(1,[w301,w90,w203,w422,w16,w153]),(1,[w301,w90,w203,w422,w211,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_2 : b6_58_2.all (holds 14 5 prev5) = true := by decide +kernel
def b6_58_3 : List State := [(1,[w301,w90,w203,w462,w19,w516]),(1,[w301,w90,w203,w514,w10,w402]),(1,[w301,w90,w203,w514,w173,w19]),(1,[w301,w90,w240,w10,w153,w462]),(1,[w301,w90,w389,w10,w153,w112]),(1,[w301,w90,w422,w10,w211,w173]),(1,[w301,w90,w422,w10,w278,w462]),(1,[w301,w90,w422,w10,w362,w412]),(1,[w301,w90,w422,w211,w116,w153]),(1,[w301,w90,w422,w211,w153,w187])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_3 : b6_58_3.all (holds 14 5 prev5) = true := by decide +kernel
def b6_58_4 : List State := [(1,[w301,w90,w422,w482,w309,w153]),(1,[w301,w90,w482,w10,w428,w153]),(1,[w301,w91,w203,w422,w10,w153]),(1,[w301,w203,w96,w428,w153,w19]),(1,[w301,w203,w422,w10,w153,w289]),(1,[w301,w203,w491,w526,w10,w153]),(1,[w301,w203,w514,w428,w127,w153]),(1,[w301,w339,w240,w422,w10,w153]),(1,[w301,w389,w422,w10,w96,w153]),(1,[w301,w422,w10,w96,w153,w376])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_4 : b6_58_4.all (holds 14 5 prev5) = true := by decide +kernel
def b6_58_5 : List State := [(1,[w301,w422,w10,w153,w376,w446]),(1,[w301,w422,w211,w153,w446]),(1,[w325,w90,w422,w138,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb6_58_5 : b6_58_5.all (holds 14 5 prev5) = true := by decide +kernel
def table6 : List (List State) := [(b6_0_0 ++ b6_0_1 ++ b6_0_2 ++ b6_0_3 ++ b6_0_4 ++ b6_0_5),(b6_1_0 ++ b6_1_1 ++ b6_1_2 ++ b6_1_3 ++ b6_1_4),(b6_2_0 ++ b6_2_1 ++ b6_2_2 ++ b6_2_3 ++ b6_2_4 ++ b6_2_5),(b6_3_0 ++ b6_3_1 ++ b6_3_2 ++ b6_3_3 ++ b6_3_4),(b6_4_0 ++ b6_4_1 ++ b6_4_2 ++ b6_4_3),(b6_5_0 ++ b6_5_1 ++ b6_5_2 ++ b6_5_3 ++ b6_5_4),(b6_6_0 ++ b6_6_1 ++ b6_6_2 ++ b6_6_3 ++ b6_6_4),(b6_7_0 ++ b6_7_1 ++ b6_7_2 ++ b6_7_3 ++ b6_7_4),(b6_8_0 ++ b6_8_1 ++ b6_8_2 ++ b6_8_3 ++ b6_8_4),(b6_9_0 ++ b6_9_1 ++ b6_9_2 ++ b6_9_3 ++ b6_9_4),(b6_10_0 ++ b6_10_1 ++ b6_10_2 ++ b6_10_3 ++ b6_10_4 ++ b6_10_5 ++ b6_10_6),(b6_11_0 ++ b6_11_1 ++ b6_11_2 ++ b6_11_3 ++ b6_11_4),(b6_12_0 ++ b6_12_1 ++ b6_12_2 ++ b6_12_3 ++ b6_12_4),(b6_13_0 ++ b6_13_1 ++ b6_13_2 ++ b6_13_3 ++ b6_13_4),(b6_14_0 ++ b6_14_1 ++ b6_14_2 ++ b6_14_3 ++ b6_14_4 ++ b6_14_5),(b6_15_0 ++ b6_15_1 ++ b6_15_2 ++ b6_15_3 ++ b6_15_4),(b6_16_0 ++ b6_16_1 ++ b6_16_2 ++ b6_16_3 ++ b6_16_4),(b6_17_0 ++ b6_17_1 ++ b6_17_2 ++ b6_17_3 ++ b6_17_4),(b6_18_0 ++ b6_18_1 ++ b6_18_2 ++ b6_18_3 ++ b6_18_4),(b6_19_0 ++ b6_19_1 ++ b6_19_2 ++ b6_19_3),(b6_20_0 ++ b6_20_1 ++ b6_20_2 ++ b6_20_3 ++ b6_20_4),(b6_21_0 ++ b6_21_1 ++ b6_21_2 ++ b6_21_3 ++ b6_21_4),(b6_22_0 ++ b6_22_1 ++ b6_22_2 ++ b6_22_3 ++ b6_22_4 ++ b6_22_5),(b6_23_0 ++ b6_23_1 ++ b6_23_2 ++ b6_23_3 ++ b6_23_4 ++ b6_23_5),(b6_24_0 ++ b6_24_1 ++ b6_24_2 ++ b6_24_3 ++ b6_24_4),(b6_25_0 ++ b6_25_1 ++ b6_25_2 ++ b6_25_3 ++ b6_25_4),(b6_26_0 ++ b6_26_1 ++ b6_26_2 ++ b6_26_3),(b6_27_0 ++ b6_27_1 ++ b6_27_2 ++ b6_27_3 ++ b6_27_4),(b6_28_0 ++ b6_28_1 ++ b6_28_2 ++ b6_28_3 ++ b6_28_4),(b6_29_0 ++ b6_29_1 ++ b6_29_2 ++ b6_29_3 ++ b6_29_4 ++ b6_29_5),(b6_30_0 ++ b6_30_1 ++ b6_30_2 ++ b6_30_3 ++ b6_30_4),(b6_31_0 ++ b6_31_1 ++ b6_31_2 ++ b6_31_3 ++ b6_31_4),(b6_32_0 ++ b6_32_1 ++ b6_32_2 ++ b6_32_3 ++ b6_32_4),(b6_33_0 ++ b6_33_1 ++ b6_33_2 ++ b6_33_3 ++ b6_33_4 ++ b6_33_5),(b6_34_0 ++ b6_34_1 ++ b6_34_2 ++ b6_34_3 ++ b6_34_4 ++ b6_34_5),(b6_35_0 ++ b6_35_1 ++ b6_35_2 ++ b6_35_3 ++ b6_35_4 ++ b6_35_5),(b6_36_0 ++ b6_36_1 ++ b6_36_2 ++ b6_36_3 ++ b6_36_4),(b6_37_0 ++ b6_37_1 ++ b6_37_2 ++ b6_37_3 ++ b6_37_4 ++ b6_37_5),(b6_38_0 ++ b6_38_1 ++ b6_38_2 ++ b6_38_3),(b6_39_0 ++ b6_39_1 ++ b6_39_2 ++ b6_39_3 ++ b6_39_4 ++ b6_39_5),(b6_40_0 ++ b6_40_1 ++ b6_40_2 ++ b6_40_3 ++ b6_40_4 ++ b6_40_5),(b6_41_0 ++ b6_41_1 ++ b6_41_2 ++ b6_41_3 ++ b6_41_4 ++ b6_41_5),(b6_42_0 ++ b6_42_1 ++ b6_42_2 ++ b6_42_3 ++ b6_42_4),(b6_43_0 ++ b6_43_1 ++ b6_43_2 ++ b6_43_3 ++ b6_43_4),(b6_44_0 ++ b6_44_1 ++ b6_44_2 ++ b6_44_3 ++ b6_44_4 ++ b6_44_5),(b6_45_0 ++ b6_45_1 ++ b6_45_2 ++ b6_45_3 ++ b6_45_4),(b6_46_0 ++ b6_46_1 ++ b6_46_2 ++ b6_46_3 ++ b6_46_4),(b6_47_0 ++ b6_47_1 ++ b6_47_2 ++ b6_47_3),(b6_48_0 ++ b6_48_1 ++ b6_48_2 ++ b6_48_3 ++ b6_48_4),(b6_49_0 ++ b6_49_1 ++ b6_49_2 ++ b6_49_3 ++ b6_49_4 ++ b6_49_5),(b6_50_0 ++ b6_50_1 ++ b6_50_2 ++ b6_50_3 ++ b6_50_4),(b6_51_0 ++ b6_51_1 ++ b6_51_2 ++ b6_51_3 ++ b6_51_4),(b6_52_0 ++ b6_52_1 ++ b6_52_2 ++ b6_52_3 ++ b6_52_4 ++ b6_52_5),(b6_53_0 ++ b6_53_1 ++ b6_53_2 ++ b6_53_3 ++ b6_53_4 ++ b6_53_5),(b6_54_0 ++ b6_54_1 ++ b6_54_2 ++ b6_54_3 ++ b6_54_4),(b6_55_0 ++ b6_55_1 ++ b6_55_2 ++ b6_55_3),(b6_56_0 ++ b6_56_1 ++ b6_56_2 ++ b6_56_3 ++ b6_56_4),(b6_57_0 ++ b6_57_1 ++ b6_57_2 ++ b6_57_3 ++ b6_57_4),(b6_58_0 ++ b6_58_1 ++ b6_58_2 ++ b6_58_3 ++ b6_58_4 ++ b6_58_5)]
def prev6 := atBucket table6
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid6 : table6.all (fun b => b.all (holds 14 5 prev5)) = true := by
  simp only [table6,List.all_cons,List.all_nil,List.all_append,cb6_0_0,cb6_0_1,cb6_0_2,cb6_0_3,cb6_0_4,cb6_0_5,cb6_1_0,cb6_1_1,cb6_1_2,cb6_1_3,cb6_1_4,cb6_2_0,cb6_2_1,cb6_2_2,cb6_2_3,cb6_2_4,cb6_2_5,cb6_3_0,cb6_3_1,cb6_3_2,cb6_3_3,cb6_3_4,cb6_4_0,cb6_4_1,cb6_4_2,cb6_4_3,cb6_5_0,cb6_5_1,cb6_5_2,cb6_5_3,cb6_5_4,cb6_6_0,cb6_6_1,cb6_6_2,cb6_6_3,cb6_6_4,cb6_7_0,cb6_7_1,cb6_7_2,cb6_7_3,cb6_7_4,cb6_8_0,cb6_8_1,cb6_8_2,cb6_8_3,cb6_8_4,cb6_9_0,cb6_9_1,cb6_9_2,cb6_9_3,cb6_9_4,cb6_10_0,cb6_10_1,cb6_10_2,cb6_10_3,cb6_10_4,cb6_10_5,cb6_10_6,cb6_11_0,cb6_11_1,cb6_11_2,cb6_11_3,cb6_11_4,cb6_12_0,cb6_12_1,cb6_12_2,cb6_12_3,cb6_12_4,cb6_13_0,cb6_13_1,cb6_13_2,cb6_13_3,cb6_13_4,cb6_14_0,cb6_14_1,cb6_14_2,cb6_14_3,cb6_14_4,cb6_14_5,cb6_15_0,cb6_15_1,cb6_15_2,cb6_15_3,cb6_15_4,cb6_16_0,cb6_16_1,cb6_16_2,cb6_16_3,cb6_16_4,cb6_17_0,cb6_17_1,cb6_17_2,cb6_17_3,cb6_17_4,cb6_18_0,cb6_18_1,cb6_18_2,cb6_18_3,cb6_18_4,cb6_19_0,cb6_19_1,cb6_19_2,cb6_19_3,cb6_20_0,cb6_20_1,cb6_20_2,cb6_20_3,cb6_20_4,cb6_21_0,cb6_21_1,cb6_21_2,cb6_21_3,cb6_21_4,cb6_22_0,cb6_22_1,cb6_22_2,cb6_22_3,cb6_22_4,cb6_22_5,cb6_23_0,cb6_23_1,cb6_23_2,cb6_23_3,cb6_23_4,cb6_23_5,cb6_24_0,cb6_24_1,cb6_24_2,cb6_24_3,cb6_24_4,cb6_25_0,cb6_25_1,cb6_25_2,cb6_25_3,cb6_25_4,cb6_26_0,cb6_26_1,cb6_26_2,cb6_26_3,cb6_27_0,cb6_27_1,cb6_27_2,cb6_27_3,cb6_27_4,cb6_28_0,cb6_28_1,cb6_28_2,cb6_28_3,cb6_28_4,cb6_29_0,cb6_29_1,cb6_29_2,cb6_29_3,cb6_29_4,cb6_29_5,cb6_30_0,cb6_30_1,cb6_30_2,cb6_30_3,cb6_30_4,cb6_31_0,cb6_31_1,cb6_31_2,cb6_31_3,cb6_31_4,cb6_32_0,cb6_32_1,cb6_32_2,cb6_32_3,cb6_32_4,cb6_33_0,cb6_33_1,cb6_33_2,cb6_33_3,cb6_33_4,cb6_33_5,cb6_34_0,cb6_34_1,cb6_34_2,cb6_34_3,cb6_34_4,cb6_34_5,cb6_35_0,cb6_35_1,cb6_35_2,cb6_35_3,cb6_35_4,cb6_35_5,cb6_36_0,cb6_36_1,cb6_36_2,cb6_36_3,cb6_36_4,cb6_37_0,cb6_37_1,cb6_37_2,cb6_37_3,cb6_37_4,cb6_37_5,cb6_38_0,cb6_38_1,cb6_38_2,cb6_38_3,cb6_39_0,cb6_39_1,cb6_39_2,cb6_39_3,cb6_39_4,cb6_39_5,cb6_40_0,cb6_40_1,cb6_40_2,cb6_40_3,cb6_40_4,cb6_40_5,cb6_41_0,cb6_41_1,cb6_41_2,cb6_41_3,cb6_41_4,cb6_41_5,cb6_42_0,cb6_42_1,cb6_42_2,cb6_42_3,cb6_42_4,cb6_43_0,cb6_43_1,cb6_43_2,cb6_43_3,cb6_43_4,cb6_44_0,cb6_44_1,cb6_44_2,cb6_44_3,cb6_44_4,cb6_44_5,cb6_45_0,cb6_45_1,cb6_45_2,cb6_45_3,cb6_45_4,cb6_46_0,cb6_46_1,cb6_46_2,cb6_46_3,cb6_46_4,cb6_47_0,cb6_47_1,cb6_47_2,cb6_47_3,cb6_48_0,cb6_48_1,cb6_48_2,cb6_48_3,cb6_48_4,cb6_49_0,cb6_49_1,cb6_49_2,cb6_49_3,cb6_49_4,cb6_49_5,cb6_50_0,cb6_50_1,cb6_50_2,cb6_50_3,cb6_50_4,cb6_51_0,cb6_51_1,cb6_51_2,cb6_51_3,cb6_51_4,cb6_52_0,cb6_52_1,cb6_52_2,cb6_52_3,cb6_52_4,cb6_52_5,cb6_53_0,cb6_53_1,cb6_53_2,cb6_53_3,cb6_53_4,cb6_53_5,cb6_54_0,cb6_54_1,cb6_54_2,cb6_54_3,cb6_54_4,cb6_55_0,cb6_55_1,cb6_55_2,cb6_55_3,cb6_56_0,cb6_56_1,cb6_56_2,cb6_56_3,cb6_56_4,cb6_57_0,cb6_57_1,cb6_57_2,cb6_57_3,cb6_57_4,cb6_58_0,cb6_58_1,cb6_58_2,cb6_58_3,cb6_58_4,cb6_58_5,Bool.and_self]
theorem done6 : ∀ t w, (t,w) ∈ prev6 (slot t w) → w.Nodup → refused 6 t w :=
  fun t w => certify (by decide) done5 (eachBucket _ _ valid6 (slot t w)) t w
def b7_0_0 : List State := [(1,[w90,w203,w422,w10,w115,w138,w153]),(1,[w90,w203,w422,w10,w127,w153,w296]),(1,[w90,w222,w422,w115,w127,w153,w19]),(1,[w301,w39,w90,w203,w10,w153,w129]),(1,[w301,w39,w90,w203,w514,w10,w153]),(1,[w301,w90,w10,w115,w127,w462]),(1,[w301,w90,w193,w203,w10,w153,w19]),(1,[w301,w90,w203,w10,w115,w127,w462]),(1,[w301,w90,w203,w10,w115,w153,w42]),(1,[w301,w90,w203,w10,w153,w19,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_0_0 : b7_0_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_0_1 : List State := [(1,[w301,w90,w203,w10,w448,w127,w19]),(1,[w301,w90,w203,w422,w10,w115,w129]),(1,[w301,w90,w203,w422,w10,w153,w462]),(1,[w301,w90,w203,w422,w309,w115,w153]),(1,[w301,w90,w422,w10,w115,w348,w153]),(1,[w301,w90,w422,w10,w122,w127,w153]),(1,[w301,w325,w203,w422,w10,w153,w19]),(2,[w90,w203,w422,w10,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_0_1 : b7_0_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_1_0 : List State := [(1,[w2,w301,w90,w203,w422,w10,w153]),(1,[w39,w90,w203,w309,w115,w153,w19]),(1,[w39,w339,w203,w10,w115,w127,w19]),(1,[w90,w203,w422,w10,w309,w127,w153]),(1,[w301,w39,w90,w389,w422,w10,w153]),(1,[w301,w90,w203,w10,w115,w127,w112]),(1,[w301,w90,w203,w10,w448,w153]),(1,[w301,w90,w203,w422,w10,w127,w278]),(1,[w301,w90,w203,w422,w10,w153,w20]),(1,[w301,w90,w203,w422,w10,w153,w112])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_1_0 : b7_1_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_1_1 : List State := [(1,[w301,w90,w203,w422,w211,w115,w127]),(1,[w301,w90,w422,w10,w344,w127,w153]),(1,[w325,w90,w422,w10,w115,w127,w153]),(2,[w90,w203,w422,w309,w115,w153]),(2,[w301,w39,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_1_1 : b7_1_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_2_0 : List State := [(1,[w49,w301,w39,w203,w10,w153,w19]),(1,[w90,w203,w422,w10,w115,w344,w127]),(1,[w301,w39,w90,w240,w422,w10,w153]),(1,[w301,w39,w240,w10,w115,w153,w19]),(1,[w301,w90,w203,w10,w40,w153,w19]),(1,[w301,w90,w203,w10,w428,w115,w127]),(1,[w301,w90,w203,w422,w10,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_2_0 : b7_2_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_3_0 : List State := [(1,[w26,w301,w90,w203,w10,w153,w19]),(1,[w39,w90,w203,w389,w422,w10,w153]),(1,[w90,w203,w422,w211,w115,w127,w153]),(1,[w301,w39,w90,w10,w153,w278,w19]),(1,[w301,w39,w203,w422,w10,w173,w19]),(1,[w301,w39,w203,w422,w428,w153,w19]),(1,[w301,w90,w10,w115,w127,w452,w153]),(1,[w301,w90,w203,w10,w452,w153,w19]),(1,[w301,w90,w203,w422,w10,w153,w173]),(1,[w301,w90,w203,w422,w127,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_3_0 : b7_3_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_3_1 : List State := [(1,[w301,w90,w422,w482,w10,w115,w153]),(1,[w301,w203,w422,w10,w115,w153,w446]),(3,[w90,w203,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_3_1 : b7_3_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_4_0 : List State := [(1,[w90,w203,w389,w422,w10,w153,w19]),(1,[w301,w39,w10,w448,w127,w153,w19]),(1,[w301,w39,w146,w203,w10,w153,w19]),(1,[w301,w90,w10,w448,w127,w153]),(1,[w301,w90,w203,w10,w448,w127,w153]),(1,[w301,w90,w422,w10,w127,w257,w153]),(2,[w301,w39,w240,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_4_0 : b7_4_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_5_0 : List State := [(1,[w39,w203,w422,w10,w309,w153,w19]),(1,[w90,w203,w422,w10,w127,w153,w187]),(1,[w301,w39,w203,w422,w10,w153,w314]),(1,[w301,w39,w203,w422,w10,w362,w19]),(1,[w301,w90,w422,w115,w127,w153,w532]),(1,[w301,w203,w422,w514,w10,w153]),(1,[w325,w90,w10,w115,w127,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_5_0 : b7_5_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_6_0 : List State := [(1,[w39,w203,w422,w309,w153,w19]),(1,[w90,w203,w422,w10,w115,w127,w402]),(1,[w90,w203,w422,w10,w115,w153,w296]),(1,[w90,w203,w422,w10,w138,w153]),(1,[w90,w203,w514,w10,w115,w127,w153]),(1,[w301,w21,w90,w203,w422,w10,w153]),(1,[w301,w39,w203,w422,w10,w138,w19]),(1,[w301,w39,w203,w422,w514,w153,w19]),(1,[w301,w90,w125,w203,w422,w10,w153]),(1,[w301,w90,w203,w10,w115,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_6_0 : b7_6_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_6_1 : List State := [(1,[w301,w90,w203,w422,w153,w19,w532]),(1,[w301,w90,w203,w422,w211,w153]),(1,[w301,w90,w422,w10,w211,w153,w19]),(1,[w301,w90,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_6_1 : b7_6_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_7_0 : List State := [(1,[w5,w301,w90,w203,w422,w10,w153]),(1,[w39,w90,w203,w422,w309,w153,w19]),(1,[w203,w422,w10,w115,w127,w134,w153]),(1,[w301,w39,w90,w203,w422,w153,w162]),(1,[w301,w39,w90,w422,w153,w19,w376]),(1,[w301,w39,w110,w203,w422,w153,w19]),(1,[w301,w39,w203,w422,w10,w531,w153]),(1,[w301,w39,w422,w10,w138,w153,w19]),(1,[w301,w90,w193,w203,w10,w115,w127]),(1,[w301,w90,w193,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_7_0 : b7_7_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_7_1 : List State := [(1,[w301,w90,w203,w422,w10,w257,w153]),(1,[w301,w90,w203,w422,w115,w127,w532]),(1,[w301,w90,w203,w422,w153,w42]),(1,[w301,w90,w203,w491,w10,w153]),(1,[w301,w203,w422,w10,w118,w127,w19]),(1,[w301,w422,w10,w115,w127,w153,w42]),(2,[w301,w90,w10,w115,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_7_1 : b7_7_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_8_0 : List State := [(1,[w39,w90,w422,w115,w127,w153,w314]),(1,[w39,w339,w203,w422,w10,w115,w127]),(1,[w301,w39,w90,w203,w422,w402,w19]),(1,[w301,w39,w90,w203,w491,w153,w19]),(1,[w301,w39,w203,w422,w153,w19,w20]),(1,[w301,w39,w339,w203,w10,w153,w19]),(1,[w301,w44,w90,w203,w422,w10,w153]),(1,[w301,w90,w203,w422,w10,w153,w117]),(1,[w301,w90,w203,w422,w10,w153,w162]),(1,[w301,w422,w10,w96,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_8_0 : b7_8_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_8_1 : List State := [(2,[w301,w39,w90,w203,w462,w19]),(2,[w301,w90,w203,w10,w115,w452])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_8_1 : b7_8_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_9_0 : List State := [(1,[w203,w422,w514,w10,w115,w127,w153]),(1,[w301,w39,w203,w10,w134,w153,w19]),(1,[w301,w90,w203,w10,w173,w19]),(1,[w301,w90,w203,w422,w10,w402,w19]),(1,[w301,w90,w203,w422,w115,w173,w19]),(1,[w301,w90,w203,w422,w444,w153,w19]),(1,[w301,w90,w240,w422,w10,w115,w153]),(1,[w301,w90,w389,w422,w10,w127,w153]),(1,[w301,w90,w422,w10,w116,w127,w153]),(1,[w301,w90,w422,w10,w127,w153,w421])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_9_0 : b7_9_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_9_1 : List State := [(1,[w301,w203,w422,w10,w115,w122,w127]),(1,[w301,w203,w422,w10,w122,w153,w19]),(1,[w301,w203,w422,w10,w134,w153]),(1,[w301,w203,w422,w444,w10,w153,w19]),(2,[w301,w39,w90,w203,w10,w162]),(2,[w301,w90,w193,w203,w10,w153]),(2,[w301,w90,w203,w10,w448,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_9_1 : b7_9_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_10_0 : List State := [(1,[w26,w301,w90,w203,w422,w10,w153]),(1,[w301,w39,w10,w115,w452,w153,w19]),(1,[w301,w39,w203,w422,w40,w153,w19]),(1,[w301,w90,w10,w115,w127,w462,w19]),(1,[w301,w90,w203,w10,w452,w153]),(1,[w301,w90,w203,w222,w422,w153,w19]),(1,[w301,w90,w203,w422,w10,w127,w189]),(1,[w301,w90,w203,w422,w10,w130,w153]),(1,[w301,w90,w203,w422,w10,w448,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_10_0 : b7_10_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_11_0 : List State := [(1,[w90,w203,w389,w422,w10,w115,w127]),(1,[w301,w39,w90,w10,w115,w452,w153]),(1,[w301,w39,w90,w10,w138,w153,w19]),(1,[w301,w39,w90,w203,w422,w40,w153]),(1,[w301,w39,w203,w422,w10,w462,w19]),(1,[w301,w90,w203,w10,w153,w19,w516]),(1,[w301,w90,w203,w422,w10,w153,w417]),(1,[w301,w90,w203,w422,w10,w362]),(1,[w301,w90,w203,w491,w10,w153,w19]),(1,[w301,w339,w203,w422,w10,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_11_0 : b7_11_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_11_1 : List State := [(2,[w301,w90,w203,w10,w153,w462]),(2,[w301,w339,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_11_1 : b7_11_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_12_0 : List State := [(1,[w90,w203,w422,w10,w115,w127,w348]),(1,[w90,w203,w422,w10,w115,w153,w189]),(1,[w90,w203,w422,w10,w153,w296]),(1,[w90,w422,w211,w115,w127,w153]),(1,[w301,w39,w90,w203,w10,w115,w452]),(1,[w301,w39,w90,w203,w153,w157,w19]),(1,[w301,w39,w203,w10,w448,w153,w19]),(1,[w301,w90,w203,w422,w10,w40,w153]),(1,[w301,w90,w203,w422,w10,w153,w421]),(1,[w301,w90,w203,w422,w10,w153,w516])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_12_0 : b7_12_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_12_1 : List State := [(1,[w301,w90,w203,w422,w96,w153]),(1,[w301,w90,w422,w10,w115,w127,w187]),(1,[w301,w203,w422,w10,w96,w127,w153]),(1,[w301,w422,w10,w115,w134,w153]),(2,[w301,w90,w203,w10,w153,w112]),(2,[w301,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_12_1 : b7_12_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_13_0 : List State := [(1,[w39,w90,w203,w10,w138,w153,w19]),(1,[w39,w90,w422,w309,w115,w127,w153]),(1,[w301,w39,w90,w193,w203,w10,w153]),(1,[w301,w39,w90,w203,w10,w448,w127]),(1,[w301,w39,w90,w203,w153,w462,w19]),(1,[w301,w90,w193,w10,w115,w127,w153]),(1,[w301,w90,w203,w10,w118,w153,w19]),(1,[w301,w90,w203,w10,w428,w153]),(1,[w301,w90,w203,w422,w10,w13,w153]),(1,[w301,w90,w203,w422,w10,w402,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_13_0 : b7_13_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_13_1 : List State := [(1,[w301,w90,w203,w422,w211,w115,w153]),(1,[w301,w90,w422,w10,w115,w127,w189]),(1,[w301,w90,w422,w211,w115,w153]),(1,[w301,w203,w422,w514,w10,w127,w153]),(2,[w301,w90,w203,w422,w10,w402]),(2,[w301,w90,w203,w422,w173,w19]),(2,[w301,w203,w422,w10,w122,w153]),(2,[w301,w203,w422,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_13_1 : b7_13_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_14_0 : List State := [(1,[w90,w203,w422,w10,w115,w344,w153]),(1,[w298,w301,w90,w203,w422,w10,w153]),(1,[w301,w39,w90,w203,w10,w19,w162]),(1,[w301,w39,w203,w10,w153,w19,w100]),(1,[w301,w39,w482,w10,w115,w127,w19]),(1,[w301,w90,w203,w10,w428,w115,w153]),(1,[w301,w90,w203,w422,w10,w115,w402]),(1,[w301,w90,w203,w422,w10,w153,w446]),(1,[w301,w90,w203,w422,w96,w127,w153]),(1,[w301,w90,w422,w10,w115,w153,w417])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_14_0 : b7_14_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_14_1 : List State := [(1,[w301,w90,w422,w10,w153,w278,w19]),(1,[w301,w90,w422,w115,w127,w153,w157]),(1,[w301,w325,w90,w203,w422,w153,w19]),(1,[w301,w339,w422,w10,w115,w127,w153]),(2,[w301,w90,w203,w422,w10,w462]),(2,[w301,w90,w422,w211,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_14_1 : b7_14_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_15_0 : List State := [(1,[w90,w203,w10,w115,w127,w153,w462]),(1,[w301,w39,w90,w203,w10,w115,w129]),(1,[w301,w39,w90,w203,w10,w153,w462]),(1,[w301,w39,w203,w240,w10,w153,w19]),(1,[w301,w39,w203,w422,w10,w278,w19]),(1,[w301,w39,w339,w203,w422,w10,w153]),(1,[w301,w90,w203,w422,w10,w115,w462]),(1,[w301,w90,w203,w514,w10,w153,w19]),(1,[w301,w203,w422,w10,w127,w153,w42]),(2,[w301,w39,w90,w203,w422,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_15_0 : b7_15_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_15_1 : List State := [(2,[w301,w90,w422,w482,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_15_1 : b7_15_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_16_0 : List State := [(1,[w39,w203,w422,w10,w153,w362,w19]),(1,[w39,w203,w422,w309,w127,w153,w19]),(1,[w90,w203,w10,w115,w127,w153,w112]),(1,[w301,w39,w90,w203,w10,w153,w20]),(1,[w301,w39,w90,w203,w10,w153,w112]),(1,[w301,w90,w10,w115,w127,w153,w42]),(1,[w301,w90,w203,w422,w115,w127,w157]),(1,[w301,w90,w203,w422,w491,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_16_0 : b7_16_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_17_0 : List State := [(0,[w39,w90,w203,w422,w115,w128,w153,w19]),(1,[w90,w203,w389,w422,w10,w153]),(1,[w90,w422,w10,w115,w127,w348,w153]),(1,[w90,w422,w10,w115,w247,w127,w153]),(1,[w301,w39,w90,w203,w422,w10,w402]),(1,[w301,w39,w90,w203,w422,w173,w19]),(1,[w301,w39,w203,w422,w10,w122,w153]),(1,[w301,w39,w203,w422,w10,w153,w42]),(1,[w301,w39,w389,w422,w10,w153,w19]),(1,[w301,w90,w203,w10,w462,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_17_0 : b7_17_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_17_1 : List State := [(1,[w301,w90,w203,w422,w10,w153,w362]),(1,[w301,w90,w203,w422,w127,w153,w42]),(1,[w301,w90,w203,w422,w309,w127,w153]),(1,[w301,w90,w422,w10,w127,w153,w376]),(2,[w301,w39,w90,w422,w211,w153]),(2,[w301,w90,w203,w422,w10,w173]),(2,[w301,w90,w203,w422,w428,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_17_1 : b7_17_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_18_0 : List State := [(0,[w39,w90,w422,w10,w115,w127,w153,w216]),(1,[w39,w90,w203,w422,w153,w362,w19]),(1,[w39,w203,w422,w10,w153,w19,w296]),(1,[w90,w203,w422,w309,w115,w127,w153]),(1,[w90,w203,w422,w309,w153]),(1,[w90,w222,w422,w10,w115,w127,w153]),(1,[w90,w422,w10,w115,w127,w153,w216]),(1,[w301,w39,w90,w203,w422,w10,w462]),(1,[w301,w39,w90,w422,w211,w153,w19]),(1,[w301,w90,w203,w422,w10,w115,w173])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_18_0 : b7_18_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_18_1 : List State := [(1,[w301,w90,w203,w422,w10,w118,w127]),(1,[w301,w90,w203,w422,w10,w128,w153]),(1,[w301,w90,w203,w422,w10,w138]),(1,[w301,w90,w203,w422,w10,w173,w19]),(1,[w301,w90,w203,w422,w153,w532]),(1,[w301,w90,w203,w422,w428,w153,w19]),(1,[w301,w90,w203,w491,w10,w115,w127]),(2,[w90,w203,w422,w10,w153,w362]),(2,[w90,w203,w422,w309,w127,w153]),(2,[w301,w203,w422,w10,w96,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_18_1 : b7_18_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_19_0 : List State := [(0,[w90,w203,w422,w10,w115,w127,w153,w42]),(1,[w7,w301,w90,w203,w422,w10,w153]),(1,[w301,w39,w90,w203,w422,w153,w314]),(1,[w301,w39,w90,w203,w422,w362,w19]),(1,[w301,w39,w90,w422,w482,w10,w153]),(1,[w301,w90,w10,w448,w127,w153,w19]),(1,[w301,w90,w193,w203,w10,w115,w153]),(1,[w301,w90,w203,w422,w10,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_19_0 : b7_19_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_20_0 : List State := [(1,[w39,w90,w203,w422,w153,w19,w296]),(1,[w90,w203,w10,w428,w115,w127,w153]),(1,[w301,w39,w90,w203,w422,w138,w19]),(1,[w301,w90,w203,w422,w10,w115,w348]),(1,[w301,w90,w203,w422,w10,w153,w314]),(1,[w301,w90,w203,w422,w10,w153,w376]),(1,[w301,w90,w203,w422,w10,w362,w19]),(1,[w301,w90,w422,w10,w153,w376]),(1,[w301,w90,w422,w482,w10,w127,w153]),(1,[w301,w422,w10,w122,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_20_0 : b7_20_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_20_1 : List State := [(2,[w301,w90,w10,w115,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_20_1 : b7_20_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_21_0 : List State := [(1,[w39,w422,w10,w115,w127,w153,w314]),(1,[w90,w203,w422,w309,w153,w19]),(1,[w203,w422,w10,w115,w122,w127,w153]),(1,[w301,w39,w90,w203,w153,w19,w433]),(1,[w301,w39,w90,w203,w153,w19,w532]),(1,[w301,w39,w90,w203,w422,w10,w173]),(1,[w301,w39,w90,w203,w422,w428,w153]),(1,[w301,w39,w90,w203,w422,w531,w153]),(1,[w301,w39,w203,w422,w153,w19,w446]),(1,[w301,w39,w482,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_21_0 : b7_21_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_21_1 : List State := [(1,[w301,w90,w203,w10,w127,w153,w462]),(1,[w301,w90,w203,w422,w10,w138,w19]),(1,[w301,w90,w422,w10,w115,w128,w153]),(1,[w301,w203,w422,w10,w115,w122,w153]),(1,[w301,w203,w422,w10,w115,w153,w42]),(2,[w301,w90,w203,w10,w448,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_21_1 : b7_21_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_22_0 : List State := [(1,[w39,w203,w422,w309,w115,w153,w19]),(1,[w301,w39,w90,w203,w422,w115,w162]),(1,[w301,w39,w203,w422,w10,w96,w153]),(1,[w301,w90,w110,w203,w422,w153,w19]),(1,[w301,w90,w203,w10,w127,w153,w112]),(1,[w301,w90,w203,w422,w10,w278]),(1,[w301,w90,w203,w422,w10,w428,w153]),(1,[w301,w90,w203,w422,w10,w531,w153]),(1,[w301,w90,w203,w514,w10,w115,w127]),(1,[w301,w90,w422,w10,w115,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_22_0 : b7_22_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_22_1 : List State := [(1,[w301,w90,w422,w10,w127,w138,w153]),(1,[w301,w90,w422,w10,w138,w153,w19]),(1,[w339,w203,w422,w10,w115,w127]),(2,[w301,w90,w203,w422,w10,w162])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_22_1 : b7_22_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_23_0 : List State := [(0,[w90,w222,w422,w10,w115,w127,w153,w19]),(1,[w90,w203,w389,w422,w10,w115,w153]),(1,[w301,w39,w90,w203,w10,w153,w117]),(1,[w301,w39,w90,w203,w10,w153,w162]),(1,[w301,w39,w110,w203,w10,w153,w19]),(1,[w301,w90,w203,w10,w127,w462]),(1,[w301,w90,w203,w10,w153,w42]),(1,[w301,w90,w203,w422,w10,w12,w153]),(1,[w301,w90,w203,w422,w10,w115,w162]),(1,[w301,w90,w203,w422,w115,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_23_0 : b7_23_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_23_1 : List State := [(1,[w301,w90,w203,w422,w153,w19,w20]),(1,[w301,w90,w422,w10,w115,w153,w376]),(1,[w301,w203,w422,w10,w40,w153,w19]),(1,[w301,w422,w10,w115,w127,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_23_1 : b7_23_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_24_0 : List State := [(1,[w39,w339,w203,w422,w115,w127,w19]),(1,[w90,w203,w422,w10,w309,w153,w19]),(1,[w90,w422,w10,w115,w344,w127,w153]),(1,[w301,w39,w90,w10,w115,w127,w462]),(1,[w301,w39,w90,w203,w10,w402,w19]),(1,[w301,w39,w90,w203,w444,w153,w19]),(2,[w301,w90,w10,w448,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_24_0 : b7_24_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_25_0 : List State := [(1,[w34,w301,w90,w203,w422,w10,w153]),(1,[w39,w90,w203,w422,w10,w309,w153]),(1,[w90,w203,w422,w10,w127,w348,w153]),(1,[w90,w203,w422,w10,w247,w127,w153]),(1,[w90,w203,w422,w115,w127,w153,w42]),(1,[w301,w39,w90,w203,w10,w448,w153]),(1,[w301,w39,w90,w203,w422,w462,w19]),(1,[w301,w39,w203,w422,w10,w127,w117]),(1,[w301,w39,w203,w422,w309,w153,w19]),(1,[w301,w90,w10,w115,w452,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_25_0 : b7_25_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_25_1 : List State := [(1,[w301,w90,w203,w10,w115,w448,w127]),(1,[w301,w90,w203,w422,w10,w138,w153]),(1,[w301,w90,w203,w422,w428,w115,w127]),(1,[w301,w90,w422,w10,w127,w153,w278]),(1,[w301,w90,w422,w10,w138,w153]),(1,[w301,w90,w422,w10,w211,w115,w153]),(1,[w301,w90,w491,w10,w115,w127,w153]),(1,[w301,w422,w514,w10,w115,w127,w153]),(2,[w301,w203,w422,w514,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_25_1 : b7_25_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_26_0 : List State := [(1,[w39,w90,w203,w422,w309,w115,w153]),(1,[w90,w203,w422,w96,w115,w127,w153]),(1,[w301,w39,w90,w203,w127,w462,w19]),(1,[w301,w39,w90,w203,w422,w10,w162]),(1,[w301,w39,w90,w422,w153,w278,w19]),(1,[w301,w90,w10,w115,w448,w127,w153]),(1,[w301,w90,w146,w203,w422,w10,w153]),(1,[w301,w90,w203,w10,w153,w173,w19]),(1,[w301,w90,w203,w422,w10,w115,w417]),(1,[w301,w90,w203,w422,w10,w462,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_26_0 : b7_26_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_26_1 : List State := [(1,[w301,w90,w240,w422,w10,w127,w153]),(1,[w301,w90,w422,w428,w115,w127,w153]),(2,[w39,w203,w422,w309,w153,w19]),(2,[w90,w203,w422,w10,w138,w153]),(2,[w301,w90,w203,w10,w115,w462]),(2,[w301,w90,w203,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_26_1 : b7_26_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_27_0 : List State := [(1,[w90,w339,w203,w422,w10,w115,w127]),(1,[w90,w422,w10,w115,w127,w257,w153]),(1,[w90,w422,w309,w115,w127,w153]),(1,[w301,w39,w203,w10,w115,w452,w19]),(1,[w301,w39,w203,w10,w153,w19,w433]),(1,[w301,w90,w203,w10,w115,w153,w462]),(1,[w301,w90,w203,w10,w130,w153,w19]),(1,[w301,w90,w203,w10,w448,w153,w19]),(1,[w301,w90,w203,w422,w10,w344,w127]),(1,[w301,w90,w203,w422,w153,w157])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_27_0 : b7_27_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_27_1 : List State := [(2,[w301,w90,w203,w422,w153,w42]),(2,[w301,w90,w203,w491,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_27_1 : b7_27_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_28_0 : List State := [(1,[w301,w39,w90,w10,w448,w127,w153]),(1,[w301,w39,w203,w422,w10,w153,w433]),(1,[w301,w39,w422,w482,w10,w153,w19]),(1,[w301,w90,w203,w10,w115,w153,w112]),(1,[w301,w90,w203,w422,w10,w11,w153]),(1,[w301,w90,w203,w422,w10,w153,w278]),(1,[w301,w90,w203,w422,w127,w153,w532]),(1,[w301,w90,w422,w10,w115,w138,w153]),(1,[w301,w90,w422,w10,w153,w278]),(2,[w301,w90,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_28_0 : b7_28_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_29_0 : List State := [(1,[w301,w39,w90,w203,w422,w153,w100]),(1,[w301,w39,w90,w203,w422,w278,w19]),(1,[w301,w39,w203,w422,w10,w153,w129]),(1,[w301,w39,w203,w422,w514,w10,w153]),(1,[w301,w203,w422,w10,w115,w127,w134]),(2,[w301,w90,w203,w10,w173,w19]),(2,[w301,w203,w422,w10,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_29_0 : b7_29_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_30_0 : List State := [(1,[w15,w301,w39,w90,w203,w10,w153]),(1,[w39,w90,w10,w115,w127,w153,w314]),(1,[w90,w422,w10,w211,w115,w127,w153]),(1,[w301,w39,w90,w203,w10,w115,w462]),(1,[w301,w39,w90,w203,w422,w211,w153]),(1,[w301,w39,w110,w203,w422,w10,w153]),(1,[w301,w90,w203,w422,w10,w118,w153]),(1,[w301,w90,w203,w422,w10,w153,w100]),(1,[w301,w90,w203,w422,w10,w278,w19]),(1,[w301,w90,w203,w422,w211,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_30_0 : b7_30_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_30_1 : List State := [(1,[w301,w90,w203,w491,w10,w115,w153]),(1,[w301,w90,w339,w203,w422,w10,w153]),(1,[w301,w90,w422,w211,w127,w153]),(1,[w301,w325,w90,w203,w10,w153,w19]),(1,[w339,w203,w422,w10,w115,w127,w19]),(2,[w301,w90,w203,w10,w452,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_30_1 : b7_30_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_31_0 : List State := [(1,[w301,w39,w10,w115,w134,w153,w19]),(1,[w301,w39,w90,w203,w422,w153,w42]),(1,[w301,w39,w90,w203,w491,w10,w153]),(1,[w301,w90,w203,w10,w153,w19,w42]),(1,[w301,w90,w203,w10,w428,w127,w153]),(1,[w301,w90,w203,w422,w10,w115,w257]),(1,[w301,w90,w203,w422,w10,w127,w402]),(1,[w301,w90,w203,w422,w10,w153,w183]),(1,[w301,w90,w203,w422,w10,w153,w296]),(1,[w301,w90,w203,w422,w10,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_31_0 : b7_31_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_31_1 : List State := [(1,[w301,w90,w422,w10,w115,w153,w278]),(1,[w301,w90,w422,w10,w211,w153]),(1,[w301,w90,w422,w211,w115,w127,w153]),(1,[w301,w203,w422,w10,w127,w134,w153]),(2,[w301,w90,w203,w422,w10,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_31_1 : b7_31_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_32_0 : List State := [(1,[w17,w301,w90,w203,w422,w10,w153]),(1,[w203,w422,w10,w115,w127,w153,w446]),(1,[w301,w39,w90,w203,w115,w462,w19]),(1,[w301,w39,w90,w482,w10,w153,w19]),(1,[w301,w39,w203,w10,w122,w153,w19]),(1,[w301,w39,w203,w444,w10,w153,w19]),(1,[w301,w90,w203,w10,w115,w127,w42]),(1,[w301,w90,w203,w422,w10,w115,w362]),(1,[w301,w90,w203,w422,w10,w122,w153]),(1,[w301,w90,w203,w422,w10,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_32_0 : b7_32_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_32_1 : List State := [(1,[w301,w90,w203,w422,w10,w153,w42]),(1,[w301,w90,w203,w422,w444,w10,w153]),(1,[w301,w90,w389,w422,w10,w153,w19]),(1,[w301,w203,w422,w10,w153,w19,w516]),(2,[w90,w203,w422,w10,w153,w296]),(2,[w90,w422,w211,w115,w127,w153]),(2,[w301,w90,w203,w422,w96,w153]),(2,[w301,w422,w10,w115,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_32_1 : b7_32_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_33_0 : List State := [(1,[w301,w39,w90,w203,w10,w173,w19]),(1,[w301,w39,w203,w422,w10,w134,w153]),(1,[w301,w90,w203,w10,w115,w130,w19]),(1,[w301,w90,w203,w222,w422,w10,w153]),(1,[w301,w90,w203,w422,w309,w153]),(1,[w301,w90,w422,w10,w127,w153,w187]),(2,[w301,w90,w203,w10,w428,w153]),(2,[w301,w90,w422,w211,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_33_0 : b7_33_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_34_0 : List State := [(1,[w39,w203,w422,w10,w138,w153,w19]),(1,[w90,w203,w10,w115,w127,w452,w153]),(1,[w301,w39,w90,w203,w10,w452,w153]),(1,[w301,w39,w90,w422,w138,w153,w19]),(1,[w301,w39,w240,w422,w10,w153,w19]),(1,[w301,w90,w203,w10,w153,w462,w19]),(1,[w301,w90,w203,w422,w115,w153,w532]),(1,[w301,w90,w203,w422,w153,w19,w516]),(1,[w301,w90,w203,w514,w10,w115,w153]),(1,[w301,w90,w422,w10,w115,w127,w402])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_34_0 : b7_34_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_34_1 : List State := [(1,[w301,w90,w514,w10,w115,w127,w153]),(1,[w301,w203,w422,w10,w118,w153,w19]),(1,[w301,w203,w422,w10,w153,w19,w446]),(1,[w301,w203,w422,w10,w153,w446]),(1,[w301,w339,w203,w422,w10,w153,w19]),(1,[w339,w203,w422,w10,w115,w127,w153]),(3,[w301,w90,w203,w10,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_34_1 : b7_34_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_35_0 : List State := [(1,[w90,w203,w422,w10,w115,w127,w278]),(1,[w90,w203,w422,w10,w153,w362,w19]),(1,[w90,w203,w422,w309,w127,w153,w19]),(1,[w301,w39,w90,w203,w10,w153,w314]),(1,[w301,w39,w90,w203,w10,w362,w19]),(1,[w301,w39,w90,w203,w422,w10,w362]),(1,[w301,w39,w482,w10,w127,w153,w19]),(1,[w301,w90,w203,w422,w10,w127,w173]),(1,[w301,w90,w203,w514,w10,w153]),(1,[w301,w90,w422,w10,w115,w127,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_35_0 : b7_35_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_35_1 : List State := [(1,[w301,w203,w422,w10,w96,w153,w19]),(1,[w301,w203,w422,w10,w115,w127,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_35_1 : b7_35_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_36_0 : List State := [(1,[w39,w90,w203,w309,w153,w19]),(1,[w39,w90,w203,w422,w138,w153,w19]),(1,[w90,w203,w422,w115,w127,w153,w532]),(1,[w301,w39,w90,w115,w127,w462,w19]),(1,[w301,w39,w90,w203,w10,w138,w19]),(1,[w301,w39,w90,w203,w422,w96,w153]),(1,[w301,w39,w90,w203,w514,w153,w19]),(1,[w301,w39,w422,w10,w115,w134,w153]),(1,[w301,w90,w193,w203,w10,w127,w153]),(1,[w301,w90,w203,w389,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_36_0 : b7_36_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_36_1 : List State := [(1,[w301,w90,w203,w422,w10,w116,w153]),(1,[w301,w90,w203,w422,w10,w153,w187]),(1,[w301,w90,w389,w422,w10,w153]),(1,[w301,w203,w422,w514,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_36_1 : b7_36_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_37_0 : List State := [(0,[w39,w90,w422,w211,w115,w127,w153,w19]),(1,[w39,w422,w309,w115,w127,w153,w19]),(1,[w90,w203,w422,w10,w153,w19,w296]),(1,[w90,w422,w10,w115,w127,w153,w362]),(1,[w90,w422,w211,w115,w127,w153,w19]),(1,[w301,w39,w90,w203,w10,w428,w153]),(1,[w301,w39,w90,w203,w10,w531,w153]),(1,[w301,w39,w90,w389,w422,w153,w19]),(1,[w301,w39,w90,w422,w211,w115,w153]),(1,[w301,w39,w203,w422,w153,w19,w100])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_37_0 : b7_37_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_37_1 : List State := [(1,[w301,w90,w203,w10,w115,w448,w153]),(1,[w301,w90,w203,w240,w422,w10,w153]),(1,[w301,w90,w203,w422,w10,w96,w153]),(1,[w301,w90,w203,w422,w10,w153,w189]),(1,[w301,w90,w203,w422,w10,w247,w127]),(1,[w301,w90,w203,w422,w96,w153,w19]),(1,[w301,w90,w203,w422,w127,w153,w157]),(1,[w301,w90,w203,w422,w428,w115,w153]),(1,[w301,w90,w240,w422,w10,w153]),(1,[w301,w203,w422,w10,w115,w134,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_37_1 : b7_37_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_37_2 : List State := [(1,[w301,w325,w90,w203,w422,w10,w153]),(1,[w301,w422,w10,w115,w122,w127,w153]),(1,[w301,w422,w10,w115,w134,w153,w19]),(2,[w90,w203,w389,w422,w10,w153]),(2,[w301,w90,w203,w10,w462,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_37_2 : b7_37_2.all (holds 14 6 prev6) = true := by decide +kernel
def b7_38_0 : List State := [(1,[w39,w90,w203,w422,w309,w153]),(1,[w90,w203,w422,w10,w115,w127,w183]),(1,[w90,w203,w422,w10,w115,w127,w296]),(1,[w301,w39,w90,w203,w10,w115,w162]),(1,[w301,w39,w90,w203,w153,w19,w20]),(1,[w301,w39,w90,w203,w153,w19,w112]),(1,[w301,w39,w90,w240,w422,w153,w19]),(1,[w301,w90,w110,w203,w10,w153,w19]),(1,[w301,w90,w203,w422,w4,w10,w153]),(2,[w301,w90,w203,w422,w10,w138])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_38_0 : b7_38_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_38_1 : List State := [(2,[w301,w90,w203,w422,w153,w532])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_38_1 : b7_38_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_39_0 : List State := [(1,[w39,w90,w203,w389,w422,w153,w19]),(1,[w90,w203,w422,w10,w309,w153]),(1,[w301,w39,w90,w203,w422,w127,w162]),(1,[w301,w39,w203,w10,w428,w153,w19]),(1,[w301,w39,w422,w10,w153,w19,w376]),(1,[w301,w90,w203,w10,w127,w173,w19]),(1,[w301,w90,w203,w422,w10,w115,w138]),(1,[w301,w90,w203,w422,w10,w344,w153]),(1,[w301,w90,w389,w422,w10,w115,w127]),(1,[w301,w90,w422,w10,w448,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_39_0 : b7_39_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_40_0 : List State := [(0,[w39,w203,w422,w10,w115,w127,w183,w19]),(1,[w90,w203,w389,w422,w10,w127,w153]),(1,[w90,w203,w422,w10,w116,w127,w153]),(1,[w90,w203,w422,w10,w127,w153,w421]),(1,[w90,w203,w422,w309,w115,w153]),(1,[w90,w422,w10,w115,w127,w153,w314]),(1,[w90,w422,w10,w115,w127,w153,w376]),(1,[w301,w22,w90,w203,w422,w10,w153]),(1,[w301,w39,w90,w203,w10,w462]),(1,[w301,w39,w90,w203,w40,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_40_0 : b7_40_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_40_1 : List State := [(1,[w301,w90,w203,w10,w127,w452,w153]),(1,[w301,w90,w203,w422,w10,w127,w117]),(1,[w301,w90,w203,w422,w10,w127,w162]),(1,[w301,w90,w203,w422,w309,w153,w19]),(1,[w301,w90,w422,w10,w115,w153,w189]),(1,[w301,w90,w422,w10,w115,w247,w127]),(2,[w90,w203,w422,w309,w153]),(2,[w301,w90,w422,w10,w153,w376]),(2,[w301,w422,w10,w122,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_40_1 : b7_40_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_41_0 : List State := [(1,[w90,w203,w422,w10,w115,w257,w153]),(1,[w90,w203,w422,w309,w115,w153,w19]),(1,[w301,w39,w90,w203,w10,w462,w19]),(1,[w301,w39,w482,w10,w115,w153,w19]),(1,[w301,w90,w203,w10,w115,w127,w452]),(1,[w301,w339,w203,w422,w10,w115,w127]),(2,[w90,w203,w422,w309,w153,w19]),(2,[w301,w39,w482,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_41_0 : b7_41_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_42_0 : List State := [(1,[w301,w39,w90,w203,w422,w10,w138]),(1,[w301,w39,w90,w203,w422,w153,w433]),(1,[w301,w39,w90,w203,w422,w153,w532]),(1,[w301,w90,w203,w10,w115,w452,w19]),(1,[w301,w90,w203,w10,w153,w19,w433]),(1,[w301,w90,w422,w10,w211,w127,w153]),(1,[w301,w203,w422,w10,w96,w115,w127]),(1,[w325,w90,w422,w115,w127,w153,w19]),(2,[w301,w90,w203,w422,w10,w278]),(2,[w339,w203,w422,w10,w115,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_42_0 : b7_42_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_43_0 : List State := [(1,[w15,w301,w90,w203,w422,w10,w153]),(1,[w39,w90,w203,w10,w309,w153,w19]),(1,[w39,w90,w203,w422,w10,w153,w362]),(1,[w39,w90,w203,w422,w309,w127,w153]),(1,[w90,w203,w422,w10,w115,w127,w187]),(1,[w90,w203,w422,w10,w309,w115,w153]),(1,[w301,w39,w90,w10,w153,w19,w376]),(1,[w301,w39,w203,w422,w10,w19,w162]),(1,[w301,w39,w240,w10,w153,w19]),(1,[w301,w90,w10,w115,w127,w153,w462])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_43_0 : b7_43_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_43_1 : List State := [(1,[w301,w90,w203,w422,w10,w115,w278]),(1,[w301,w90,w203,w422,w10,w153,w433]),(1,[w301,w90,w203,w422,w10,w153,w532]),(1,[w301,w90,w203,w422,w115,w153,w157]),(1,[w301,w90,w422,w482,w10,w153,w19]),(1,[w301,w203,w422,w514,w10,w115,w127]),(2,[w301,w90,w203,w10,w127,w462]),(2,[w301,w90,w203,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_43_1 : b7_43_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_44_0 : List State := [(1,[w39,w203,w389,w422,w10,w153,w19]),(1,[w90,w203,w422,w10,w115,w127,w189]),(1,[w301,w39,w90,w422,w10,w153,w376]),(1,[w301,w39,w203,w10,w153,w19,w112]),(1,[w301,w39,w203,w10,w448,w127,w19]),(1,[w301,w39,w203,w422,w10,w115,w129]),(1,[w301,w39,w422,w10,w122,w127,w153]),(1,[w301,w46,w90,w203,w422,w10,w153]),(1,[w301,w90,w10,w115,w127,w153,w112]),(1,[w301,w90,w203,w422,w10,w127,w421])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_44_0 : b7_44_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_44_1 : List State := [(1,[w301,w90,w203,w422,w10,w153,w129]),(1,[w301,w90,w203,w422,w96,w115,w127]),(1,[w301,w90,w203,w422,w514,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_44_1 : b7_44_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_45_0 : List State := [(1,[w39,w90,w422,w115,w127,w153,w216]),(1,[w90,w203,w422,w10,w115,w153,w417]),(1,[w90,w203,w422,w10,w127,w153,w362]),(1,[w90,w203,w422,w115,w127,w153,w157]),(1,[w90,w422,w10,w309,w115,w127,w153]),(1,[w301,w39,w90,w203,w10,w153,w100]),(1,[w301,w39,w90,w203,w10,w278,w19]),(1,[w301,w39,w203,w422,w10,w153,w20]),(1,[w301,w90,w110,w203,w422,w10,w153]),(1,[w301,w90,w203,w10,w115,w173,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_45_0 : b7_45_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_45_1 : List State := [(1,[w301,w90,w203,w10,w118,w127,w19]),(1,[w301,w203,w422,w10,w122,w127,w153]),(1,[w301,w203,w422,w10,w134,w153,w19]),(2,[w301,w90,w422,w10,w138,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_45_1 : b7_45_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_46_0 : List State := [(1,[w39,w90,w309,w115,w127,w153,w19]),(1,[w90,w193,w203,w10,w115,w127,w153]),(1,[w301,w39,w90,w203,w422,w10,w278]),(1,[w301,w90,w10,w115,w452,w153]),(1,[w301,w90,w203,w10,w115,w452,w153]),(1,[w301,w90,w422,w309,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_46_0 : b7_46_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_47_0 : List State := [(1,[w90,w203,w10,w115,w127,w153,w42]),(1,[w301,w39,w90,w203,w10,w127,w462]),(1,[w301,w39,w90,w203,w10,w153,w42]),(1,[w301,w39,w90,w203,w444,w10,w153]),(1,[w301,w39,w90,w203,w462,w19]),(1,[w301,w39,w203,w10,w452,w153,w19]),(1,[w301,w90,w203,w10,w115,w452]),(1,[w301,w90,w203,w10,w127,w462,w19]),(1,[w301,w90,w203,w422,w309,w115,w127]),(1,[w301,w90,w203,w491,w10,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_47_0 : b7_47_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_47_1 : List State := [(2,[w90,w422,w309,w115,w127,w153]),(2,[w301,w90,w203,w422,w153,w157])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_47_1 : b7_47_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_48_0 : List State := [(1,[w90,w422,w10,w115,w127,w153,w278]),(1,[w301,w39,w90,w203,w10,w162]),(1,[w301,w90,w10,w428,w115,w127,w153]),(1,[w301,w90,w193,w203,w10,w153]),(1,[w301,w90,w203,w10,w448,w127]),(1,[w301,w90,w203,w422,w10,w134,w153]),(1,[w301,w90,w422,w211,w127,w153,w19]),(1,[w301,w203,w422,w10,w130,w153,w19]),(1,[w301,w422,w10,w115,w127,w153,w446]),(2,[w301,w90,w422,w10,w153,w278])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_48_0 : b7_48_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_49_0 : List State := [(0,[w39,w90,w203,w422,w116,w127,w153,w19]),(1,[w301,w24,w90,w203,w422,w10,w153]),(1,[w301,w39,w10,w122,w127,w153,w19]),(1,[w301,w39,w90,w422,w10,w138,w153]),(1,[w301,w90,w203,w10,w462]),(1,[w301,w90,w203,w422,w10,w127,w362]),(1,[w301,w90,w203,w422,w10,w247,w153]),(1,[w301,w90,w203,w422,w153,w173,w19]),(1,[w301,w90,w240,w422,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_49_0 : b7_49_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_50_0 : List State := [(1,[w203,w422,w10,w115,w127,w153,w42]),(1,[w301,w39,w203,w422,w153,w19,w532]),(1,[w301,w39,w422,w10,w211,w153,w19]),(1,[w301,w90,w203,w10,w153,w462]),(1,[w301,w90,w422,w482,w10,w115,w127]),(1,[w301,w203,w422,w10,w153,w19,w100]),(1,[w301,w339,w203,w422,w10,w153]),(2,[w301,w90,w422,w211,w127,w153]),(3,[w301,w90,w422,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_50_0 : b7_50_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_51_0 : List State := [(1,[w39,w90,w203,w422,w10,w138,w153]),(1,[w90,w203,w422,w10,w115,w153,w362]),(1,[w90,w422,w10,w115,w127,w153,w296]),(1,[w203,w422,w10,w96,w115,w127,w153]),(1,[w301,w39,w90,w203,w422,w153,w157]),(1,[w301,w39,w339,w203,w422,w153,w19]),(1,[w301,w90,w203,w10,w153,w112]),(1,[w301,w90,w203,w422,w10,w115,w187]),(1,[w301,w90,w203,w514,w10,w127,w153]),(1,[w301,w90,w389,w422,w10,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_51_0 : b7_51_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_51_1 : List State := [(1,[w301,w90,w422,w10,w115,w127,w257]),(1,[w301,w90,w422,w10,w115,w134,w153]),(2,[w301,w90,w422,w10,w211,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_51_1 : b7_51_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_52_0 : List State := [(1,[w90,w203,w422,w10,w115,w128,w153]),(1,[w301,w39,w90,w203,w96,w153,w19]),(1,[w301,w39,w90,w422,w10,w153,w278]),(1,[w301,w39,w203,w422,w10,w153,w117]),(1,[w301,w39,w203,w482,w10,w153,w19]),(1,[w301,w90,w203,w422,w10,w115,w130]),(1,[w301,w90,w203,w422,w10,w153,w157]),(1,[w301,w90,w203,w422,w10,w402]),(1,[w301,w90,w203,w422,w173,w19]),(1,[w301,w90,w422,w10,w115,w127,w362])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_52_0 : b7_52_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_52_1 : List State := [(1,[w301,w90,w422,w10,w115,w247,w153]),(1,[w301,w203,w422,w10,w122,w153]),(1,[w301,w203,w422,w10,w153,w19,w42]),(1,[w301,w203,w422,w10,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_52_1 : b7_52_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_53_0 : List State := [(0,[w39,w90,w203,w422,w10,w138,w153,w19]),(1,[w90,w203,w422,w10,w127,w138,w153]),(1,[w90,w203,w422,w10,w138,w153,w19]),(1,[w301,w39,w90,w389,w10,w153,w19]),(1,[w301,w39,w203,w422,w10,w402,w19]),(1,[w301,w90,w203,w10,w115,w462,w19]),(1,[w301,w90,w203,w10,w127,w153,w42]),(1,[w301,w90,w203,w422,w10,w462]),(1,[w301,w90,w203,w422,w211,w153,w19]),(1,[w301,w90,w422,w115,w127,w153,w42])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_53_0 : b7_53_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_53_1 : List State := [(1,[w301,w90,w422,w211,w153,w19]),(1,[w301,w203,w422,w10,w115,w127,w42]),(1,[w301,w339,w203,w422,w10,w115,w153]),(2,[w301,w90,w203,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_53_1 : b7_53_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_54_0 : List State := [(1,[w39,w90,w203,w10,w153,w362,w19]),(1,[w39,w90,w203,w309,w127,w153,w19]),(1,[w301,w39,w90,w10,w211,w153,w19]),(1,[w301,w39,w90,w203,w422,w162]),(1,[w301,w39,w90,w240,w10,w153,w19]),(1,[w301,w39,w90,w422,w211,w127,w153]),(1,[w301,w90,w203,w10,w428,w153,w19]),(1,[w301,w90,w203,w422,w153,w19,w42]),(1,[w301,w90,w203,w422,w428,w127,w153]),(1,[w301,w90,w203,w422,w482,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_54_0 : b7_54_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_54_1 : List State := [(1,[w301,w90,w422,w10,w153,w19,w376]),(1,[w301,w90,w422,w96,w115,w127,w153]),(1,[w301,w90,w422,w211,w115,w153,w19]),(1,[w301,w90,w422,w482,w10,w153]),(1,[w301,w203,w422,w10,w96,w115,w153]),(1,[w301,w203,w422,w10,w115,w130,w19]),(2,[w301,w203,w422,w10,w153,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_54_1 : b7_54_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_55_0 : List State := [(1,[w39,w90,w203,w389,w10,w153,w19]),(1,[w49,w301,w90,w203,w422,w10,w153]),(1,[w301,w39,w90,w203,w10,w127,w117]),(1,[w301,w39,w90,w203,w10,w127,w162]),(1,[w301,w39,w90,w203,w309,w153,w19]),(1,[w301,w39,w90,w422,w10,w211,w153]),(1,[w301,w39,w90,w422,w482,w153,w19]),(1,[w301,w39,w203,w491,w10,w153,w19]),(1,[w301,w39,w240,w10,w127,w153,w19]),(1,[w301,w90,w113,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_55_0 : b7_55_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_55_1 : List State := [(1,[w301,w90,w203,w422,w115,w127,w42]),(1,[w301,w90,w422,w10,w115,w127,w376]),(1,[w301,w203,w422,w514,w10,w115,w153]),(1,[w301,w422,w10,w122,w127,w153,w19]),(1,[w325,w422,w10,w115,w127,w153,w19]),(2,[w301,w90,w203,w514,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_55_1 : b7_55_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_56_0 : List State := [(1,[w39,w90,w203,w10,w153,w19,w296]),(1,[w70,w301,w90,w203,w422,w10,w153]),(1,[w90,w203,w491,w10,w115,w127,w153]),(1,[w90,w422,w309,w115,w127,w153,w19]),(1,[w301,w39,w90,w203,w422,w153,w216]),(1,[w301,w39,w90,w422,w211,w153]),(1,[w301,w90,w203,w422,w10,w115,w452]),(1,[w301,w90,w203,w422,w10,w127,w138]),(1,[w301,w90,w203,w422,w10,w173]),(1,[w301,w90,w203,w422,w10,w348,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_56_0 : b7_56_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_56_1 : List State := [(1,[w301,w90,w203,w422,w96,w115,w153]),(1,[w301,w90,w203,w422,w153,w157,w19]),(1,[w301,w90,w203,w422,w428,w153]),(1,[w301,w203,w422,w10,w127,w153,w446]),(2,[w39,w90,w203,w309,w153,w19]),(2,[w301,w90,w389,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_56_1 : b7_56_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_57_0 : List State := [(1,[w1,w301,w90,w203,w422,w10,w153]),(1,[w39,w90,w203,w422,w10,w153,w296]),(1,[w39,w90,w422,w211,w115,w127,w153]),(1,[w90,w203,w10,w115,w448,w127,w153]),(1,[w90,w203,w422,w10,w153,w362]),(1,[w90,w203,w422,w309,w127,w153]),(1,[w90,w203,w422,w428,w115,w127,w153]),(1,[w301,w39,w90,w203,w422,w19,w162]),(1,[w301,w39,w90,w203,w422,w309,w153]),(1,[w301,w39,w203,w10,w153,w19,w446])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_57_0 : b7_57_0.all (holds 14 6 prev6) = true := by decide +kernel
def b7_57_1 : List State := [(1,[w301,w55,w90,w203,w422,w10,w153]),(1,[w301,w90,w203,w422,w10,w153,w216]),(1,[w301,w90,w203,w422,w10,w448,w127]),(1,[w301,w203,w422,w10,w96,w153]),(2,[w301,w90,w240,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_57_1 : b7_57_1.all (holds 14 6 prev6) = true := by decide +kernel
def b7_58_0 : List State := [(1,[w301,w39,w203,w10,w96,w153,w19]),(1,[w301,w39,w203,w422,w10,w153,w446]),(1,[w301,w39,w422,w10,w153,w278,w19]),(1,[w301,w90,w203,w422,w10,w19,w162]),(1,[w301,w90,w203,w422,w10,w309,w153]),(2,[w39,w90,w203,w422,w309,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb7_58_0 : b7_58_0.all (holds 14 6 prev6) = true := by decide +kernel
def table7 : List (List State) := [(b7_0_0 ++ b7_0_1),(b7_1_0 ++ b7_1_1),(b7_2_0),(b7_3_0 ++ b7_3_1),(b7_4_0),(b7_5_0),(b7_6_0 ++ b7_6_1),(b7_7_0 ++ b7_7_1),(b7_8_0 ++ b7_8_1),(b7_9_0 ++ b7_9_1),(b7_10_0),(b7_11_0 ++ b7_11_1),(b7_12_0 ++ b7_12_1),(b7_13_0 ++ b7_13_1),(b7_14_0 ++ b7_14_1),(b7_15_0 ++ b7_15_1),(b7_16_0),(b7_17_0 ++ b7_17_1),(b7_18_0 ++ b7_18_1),(b7_19_0),(b7_20_0 ++ b7_20_1),(b7_21_0 ++ b7_21_1),(b7_22_0 ++ b7_22_1),(b7_23_0 ++ b7_23_1),(b7_24_0),(b7_25_0 ++ b7_25_1),(b7_26_0 ++ b7_26_1),(b7_27_0 ++ b7_27_1),(b7_28_0),(b7_29_0),(b7_30_0 ++ b7_30_1),(b7_31_0 ++ b7_31_1),(b7_32_0 ++ b7_32_1),(b7_33_0),(b7_34_0 ++ b7_34_1),(b7_35_0 ++ b7_35_1),(b7_36_0 ++ b7_36_1),(b7_37_0 ++ b7_37_1 ++ b7_37_2),(b7_38_0 ++ b7_38_1),(b7_39_0),(b7_40_0 ++ b7_40_1),(b7_41_0),(b7_42_0),(b7_43_0 ++ b7_43_1),(b7_44_0 ++ b7_44_1),(b7_45_0 ++ b7_45_1),(b7_46_0),(b7_47_0 ++ b7_47_1),(b7_48_0),(b7_49_0),(b7_50_0),(b7_51_0 ++ b7_51_1),(b7_52_0 ++ b7_52_1),(b7_53_0 ++ b7_53_1),(b7_54_0 ++ b7_54_1),(b7_55_0 ++ b7_55_1),(b7_56_0 ++ b7_56_1),(b7_57_0 ++ b7_57_1),(b7_58_0)]
def prev7 := atBucket table7
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid7 : table7.all (fun b => b.all (holds 14 6 prev6)) = true := by
  simp only [table7,List.all_cons,List.all_nil,List.all_append,cb7_0_0,cb7_0_1,cb7_1_0,cb7_1_1,cb7_2_0,cb7_3_0,cb7_3_1,cb7_4_0,cb7_5_0,cb7_6_0,cb7_6_1,cb7_7_0,cb7_7_1,cb7_8_0,cb7_8_1,cb7_9_0,cb7_9_1,cb7_10_0,cb7_11_0,cb7_11_1,cb7_12_0,cb7_12_1,cb7_13_0,cb7_13_1,cb7_14_0,cb7_14_1,cb7_15_0,cb7_15_1,cb7_16_0,cb7_17_0,cb7_17_1,cb7_18_0,cb7_18_1,cb7_19_0,cb7_20_0,cb7_20_1,cb7_21_0,cb7_21_1,cb7_22_0,cb7_22_1,cb7_23_0,cb7_23_1,cb7_24_0,cb7_25_0,cb7_25_1,cb7_26_0,cb7_26_1,cb7_27_0,cb7_27_1,cb7_28_0,cb7_29_0,cb7_30_0,cb7_30_1,cb7_31_0,cb7_31_1,cb7_32_0,cb7_32_1,cb7_33_0,cb7_34_0,cb7_34_1,cb7_35_0,cb7_35_1,cb7_36_0,cb7_36_1,cb7_37_0,cb7_37_1,cb7_37_2,cb7_38_0,cb7_38_1,cb7_39_0,cb7_40_0,cb7_40_1,cb7_41_0,cb7_42_0,cb7_43_0,cb7_43_1,cb7_44_0,cb7_44_1,cb7_45_0,cb7_45_1,cb7_46_0,cb7_47_0,cb7_47_1,cb7_48_0,cb7_49_0,cb7_50_0,cb7_51_0,cb7_51_1,cb7_52_0,cb7_52_1,cb7_53_0,cb7_53_1,cb7_54_0,cb7_54_1,cb7_55_0,cb7_55_1,cb7_56_0,cb7_56_1,cb7_57_0,cb7_57_1,cb7_58_0,Bool.and_self]
theorem done7 : ∀ t w, (t,w) ∈ prev7 (slot t w) → w.Nodup → refused 7 t w :=
  fun t w => certify (by decide) done6 (eachBucket _ _ valid7 (slot t w)) t w
def b8_1_0 : List State := [(1,[w301,w39,w422,w10,w115,w127,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_1_0 : b8_1_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_2_0 : List State := [(2,[w301,w39,w203,w422,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_2_0 : b8_2_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_3_0 : List State := [(1,[w301,w39,w90,w203,w422,w10,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_3_0 : b8_3_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_6_0 : List State := [(1,[w301,w39,w90,w422,w10,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_6_0 : b8_6_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_7_0 : List State := [(1,[w301,w90,w203,w422,w10,w115,w127,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_7_0 : b8_7_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_8_0 : List State := [(1,[w301,w90,w203,w422,w10,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_8_0 : b8_8_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_9_0 : List State := [(1,[w301,w39,w203,w422,w10,w127,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_9_0 : b8_9_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_10_0 : List State := [(1,[w301,w39,w90,w10,w115,w127,w153,w19]),(3,[w301,w90,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_10_0 : b8_10_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_11_0 : List State := [(1,[w301,w39,w90,w203,w422,w127,w153,w19]),(1,[w301,w90,w203,w422,w10,w115,w127,w153]),(1,[w301,w90,w422,w10,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_11_0 : b8_11_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_15_0 : List State := [(1,[w301,w39,w203,w422,w10,w115,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_15_0 : b8_15_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_16_0 : List State := [(0,[w39,w90,w203,w422,w10,w115,w127,w153,w19]),(1,[w90,w203,w422,w10,w115,w127,w153,w19]),(1,[w301,w39,w203,w422,w10,w153,w19]),(2,[w301,w39,w90,w203,w422,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_16_0 : b8_16_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_17_0 : List State := [(1,[w301,w39,w90,w203,w422,w115,w153,w19]),(2,[w301,w90,w203,w422,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_17_0 : b8_17_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_20_0 : List State := [(1,[w301,w90,w422,w10,w115,w127,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_20_0 : b8_20_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_22_0 : List State := [(1,[w39,w90,w203,w422,w115,w127,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_22_0 : b8_22_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_24_0 : List State := [(2,[w301,w90,w203,w422,w10,w115,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_24_0 : b8_24_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_26_0 : List State := [(1,[w301,w39,w90,w203,w10,w115,w127,w19]),(1,[w301,w39,w90,w203,w422,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_26_0 : b8_26_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_28_0 : List State := [(1,[w301,w90,w203,w422,w10,w127,w153,w19]),(2,[w90,w203,w422,w10,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_28_0 : b8_28_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_29_0 : List State := [(1,[w301,w90,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_29_0 : b8_29_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_30_0 : List State := [(1,[w301,w39,w90,w203,w422,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_30_0 : b8_30_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_31_0 : List State := [(1,[w301,w90,w203,w422,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_31_0 : b8_31_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_32_0 : List State := [(2,[w301,w39,w90,w203,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_32_0 : b8_32_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_33_0 : List State := [(1,[w301,w39,w90,w203,w422,w10,w115,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_33_0 : b8_33_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_34_0 : List State := [(1,[w301,w90,w203,w422,w10,w115,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_34_0 : b8_34_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_36_0 : List State := [(2,[w301,w90,w203,w422,w10,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_36_0 : b8_36_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_38_0 : List State := [(1,[w301,w90,w203,w422,w10,w115,w127])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_38_0 : b8_38_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_39_0 : List State := [(2,[w301,w39,w90,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_39_0 : b8_39_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_40_0 : List State := [(1,[w39,w90,w203,w422,w10,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_40_0 : b8_40_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_42_0 : List State := [(1,[w90,w203,w422,w10,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_42_0 : b8_42_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_44_0 : List State := [(1,[w39,w90,w203,w10,w115,w127,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_44_0 : b8_44_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_45_0 : List State := [(1,[w301,w39,w90,w203,w422,w10,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_45_0 : b8_45_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_46_0 : List State := [(1,[w301,w39,w90,w203,w10,w153,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_46_0 : b8_46_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_47_0 : List State := [(1,[w39,w203,w422,w10,w115,w127,w153,w19]),(1,[w301,w39,w90,w203,w10,w127,w153,w19]),(1,[w301,w39,w90,w422,w115,w127,w153,w19]),(1,[w301,w39,w203,w422,w10,w115,w127,w19])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_47_0 : b8_47_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_49_0 : List State := [(1,[w301,w39,w90,w203,w422,w115,w127,w19]),(2,[w301,w90,w203,w422,w10,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_49_0 : b8_49_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_50_0 : List State := [(1,[w301,w90,w203,w422,w10,w115,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_50_0 : b8_50_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_53_0 : List State := [(1,[w301,w39,w90,w203,w10,w115,w153,w19]),(1,[w301,w39,w90,w203,w422,w10,w153]),(2,[w301,w90,w203,w422,w10,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_53_0 : b8_53_0.all (holds 14 7 prev7) = true := by decide +kernel
def b8_56_0 : List State := [(2,[w301,w90,w422,w10,w115,w127,w153])]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem cb8_56_0 : b8_56_0.all (holds 14 7 prev7) = true := by decide +kernel
def table8 : List (List State) := [[],(b8_1_0),(b8_2_0),(b8_3_0),[],[],(b8_6_0),(b8_7_0),(b8_8_0),(b8_9_0),(b8_10_0),(b8_11_0),[],[],[],(b8_15_0),(b8_16_0),(b8_17_0),[],[],(b8_20_0),[],(b8_22_0),[],(b8_24_0),[],(b8_26_0),[],(b8_28_0),(b8_29_0),(b8_30_0),(b8_31_0),(b8_32_0),(b8_33_0),(b8_34_0),[],(b8_36_0),[],(b8_38_0),(b8_39_0),(b8_40_0),[],(b8_42_0),[],(b8_44_0),(b8_45_0),(b8_46_0),(b8_47_0),[],(b8_49_0),(b8_50_0),[],[],(b8_53_0),[],[],(b8_56_0),[],[]]
def prev8 := atBucket table8
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem valid8 : table8.all (fun b => b.all (holds 14 7 prev7)) = true := by
  simp only [table8,List.all_cons,List.all_nil,List.all_append,cb8_1_0,cb8_2_0,cb8_3_0,cb8_6_0,cb8_7_0,cb8_8_0,cb8_9_0,cb8_10_0,cb8_11_0,cb8_15_0,cb8_16_0,cb8_17_0,cb8_20_0,cb8_22_0,cb8_24_0,cb8_26_0,cb8_28_0,cb8_29_0,cb8_30_0,cb8_31_0,cb8_32_0,cb8_33_0,cb8_34_0,cb8_36_0,cb8_38_0,cb8_39_0,cb8_40_0,cb8_42_0,cb8_44_0,cb8_45_0,cb8_46_0,cb8_47_0,cb8_49_0,cb8_50_0,cb8_53_0,cb8_56_0,Bool.and_self]
theorem done8 : ∀ t w, (t,w) ∈ prev8 (slot t w) → w.Nodup → refused 8 t w :=
  fun t w => certify (by decide) done7 (eachBucket _ _ valid8 (slot t w)) t w
theorem initialND : raw.Nodup := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
theorem initialOK : raw.sublists.all (fun v => (List.range 9).all (fun t =>
  !eligible 14 8 t v || (prev8 (slot t (sortSignals v))).contains (t,sortSignals v))) = true := by decide +kernel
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
  have ok := eligibleYes (P:=14) (by decide) hv rk lim
  have lt := (live_size r).1
  have belongs := List.all_eq_true.mp (List.all_eq_true.mp initialOK v mem) t (List.mem_range.mpr (by omega))
  have hh : (t,sortSignals v) ∈ prev8 (slot t (sortSignals v)) := by simpa [ok] using belongs
  exact done8 t _ hh ((sorted_perm v).nodup_iff.mpr hv) k lim ((sorted_set v).symm ▸ rk)
end ValueNext

end PEqualNP.Outside.V_meta_123896__k9

theorem PEqualNP.Outside.V_meta_123896__k9 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096484 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096484 (5 * i.val + j.val)) C →
  9 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_123896__k9.ValueNext.upper, fun C h _ r => PEqualNP.Outside.V_meta_123896__k9.ValueNext.lower C h r⟩
