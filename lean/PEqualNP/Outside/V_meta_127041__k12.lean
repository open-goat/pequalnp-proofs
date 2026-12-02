import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

/- Circuit normalization, certificate structure and two-descent lemmas adapted
from MiguelTorresPerez, pequalnp-proofs PR 140914 (Apache-2.0). -/
namespace PEqualNP.Outside.V_meta_127041__k12
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
abbrev CutV := Nat
def CutP (_u : Bool) (_R : List Nat) (_T : Nat) (_c : CutV) : Prop := False
def permN (_l : List Nat) (x : Nat) : Nat := x
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5)
theorem permN_inj (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat} (h : W (permN l a) = W (permN l b)) : W a = W b := h
theorem perm_sound {u T k} (l : List Nat) (_h : symOK T l = true) (s : List Nat)
    (hi : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) :
    Impossible u (W T) k (s.map W).toFinset := by
  have e : permN l = id := rfl
  rw [e, List.map_id] at hi
  exact hi
-- In a live frontier, equal rows must remain equal at the output.
theorem liveRows {u T k S} (h : Live u T k S) (p n : Row)
    (agree : ∀ x ∈ S, bit p x = bit n x) : bit p T = bit n T := by
  induction h using Live.ind with
  | stop _ => exact agree _ (Finset.mem_singleton_self _)
  | @binary k U a b d hd ha hb hab hf tail ih =>
    apply ih
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [bit_bin, bit_bin, agree a (Finset.mem_insert_self ..),
        agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))]
    · exact agree x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))

def isolatedPair (S : Finset Sig) (a : Sig) (p n : Row) : Prop :=
  ∀ x ∈ S, x ≠ a → bit p x = bit n x

-- The mixed binary operations are unate in each argument.
private def boolGate (d : Nat) (a b : Bool) : Bool :=
  if d = 0 then a && b else if d = 1 then a || b else if d = 2 then a && !b else !a && b

private theorem boolGate_direction : ∀ (d : Fin 4) (a b c e : Bool),
    boolGate d a c ≠ boolGate d (!a) c →
    boolGate d b e ≠ boolGate d (!b) e →
    (boolGate d a c = boolGate d b e ↔ a = b) := by decide +kernel

private theorem boolGate_flip (d : Nat) (hd : allowed true d) (a b : Bool) :
    boolGate d a b = boolGate (flipOp d) b a := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases a <;> cases b <;> rfl

private theorem bit_gate (r : Row) (d : Nat) (a b : Sig) :
    bit r (bin d a b) = boolGate d (bit r a) (bit r b) := bit_bin r d a b

private theorem flip_bool {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem liveDirection {T k S} (run : Live true T k S) (tight : S.card = k + 1)
    {x : Sig} (xin : x ∈ S) {p n q m : Row}
    (pt : bit p T = true) (nt : bit n T = false) (qt : bit q T = true) (mt : bit m T = false)
    (ip : isolatedPair S x p n) (iq : isolatedPair S x q m) :
    bit p x = bit q x := by
  induction k generalizing S x with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    rw [Finset.mem_singleton.mp xin, pt, qt]
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hf, tail⟩ := run
    let z := bin d a b
    have hz : z ∉ U := fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have sz := live_size tail
    rw [Finset.card_insert_of_notMem hz] at sz
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert z U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hz]
      omega
    have ap : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have bp : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    have inc : ∀ w ∈ U, w ∈ insert a (insert b U) :=
      fun w h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    change Live true T k (insert z U) at tail
    have xpn : bit p x ≠ bit n x := by
      intro h
      have hp : ∀ w ∈ insert a (insert b U), bit p w = bit n w := by
        intro w hw
        by_cases he : w = x
        · simpa only [he] using h
        · exact ip w hw he
      have h' := liveRows tail p n (by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [show z = bin d a b from rfl, bit_gate, bit_gate, hp _ ap, hp _ bp]
        · exact hp _ (inc _ hw))
      rw [pt, nt] at h'
      contradiction
    have xqm : bit q x ≠ bit m x := by
      intro h
      have hp : ∀ w ∈ insert a (insert b U), bit q w = bit m w := by
        intro w hw
        by_cases he : w = x
        · simpa only [he] using h
        · exact iq w hw he
      have h' := liveRows tail q m (by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [show z = bin d a b from rfl, bit_gate, bit_gate, hp _ ap, hp _ bp]
        · exact hp _ (inc _ hw))
      rw [qt, mt] at h'
      contradiction
    rcases Finset.mem_insert.mp xin with hx | hx
    · subst x
      have iso (r s : Row) (i : isolatedPair (insert a (insert b U)) a r s) :
          isolatedPair (insert z U) z r s := by
        intro w hw hne
        exact i w (inc w (Finset.mem_of_mem_insert_of_ne hw hne))
          (fun he => ha (he ▸ Finset.mem_of_mem_insert_of_ne hw hne))
      have hdir := ih tail eq (Finset.mem_insert_self z U) (iso _ _ ip) (iso _ _ iq)
      have differing (r s : Row) (tr : bit r T = true) (ts : bit s T = false)
          (i : isolatedPair (insert z U) z r s) : bit r z ≠ bit s z := by
        intro he
        have h' := liveRows tail r s (by
          intro w hw; by_cases e : w = z
          · simpa only [e] using he
          · exact i w hw e)
        rw [tr, ts] at h'
        contradiction
      have dlt : d < 4 := by rcases hd with h | h <;> omega
      have hpz := differing p n pt nt (iso _ _ ip)
      have hqz := differing q m qt mt (iso _ _ iq)
      change bit p (bin d a b) ≠ bit n (bin d a b) at hpz
      change bit q (bin d a b) ≠ bit m (bin d a b) at hqz
      change bit p (bin d a b) = bit q (bin d a b) at hdir
      rw [bit_gate, bit_gate, flip_bool xpn, ← ip b bp (Ne.symm hab)] at hpz
      rw [bit_gate, bit_gate, flip_bool xqm, ← iq b bp (Ne.symm hab)] at hqz
      rw [bit_gate, bit_gate] at hdir
      exact (boolGate_direction ⟨d, dlt⟩ _ _ _ _ hpz hqz).mp hdir
    · rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        have iso (r s : Row) (i : isolatedPair (insert a (insert b U)) b r s) :
            isolatedPair (insert z U) z r s := by
          intro w hw hne
          exact i w (inc w (Finset.mem_of_mem_insert_of_ne hw hne))
            (fun he => hb (he ▸ Finset.mem_of_mem_insert_of_ne hw hne))
        have hdir := ih tail eq (Finset.mem_insert_self z U) (iso _ _ ip) (iso _ _ iq)
        have differing (r s : Row) (tr : bit r T = true) (ts : bit s T = false)
            (i : isolatedPair (insert z U) z r s) : bit r z ≠ bit s z := by
          intro he
          have h' := liveRows tail r s (by
            intro w hw; by_cases e : w = z
            · simpa only [e] using he
            · exact i w hw e)
          rw [tr, ts] at h'
          contradiction
        have hr := (flip_flip hd).1
        have dlt : flipOp d < 4 := by rcases hr with h | h <;> omega
        have hpz := differing p n pt nt (iso _ _ ip)
        have hqz := differing q m qt mt (iso _ _ iq)
        change bit p (bin d a b) ≠ bit n (bin d a b) at hpz
        change bit q (bin d a b) ≠ bit m (bin d a b) at hqz
        change bit p (bin d a b) = bit q (bin d a b) at hdir
        rw [bit_gate, bit_gate, boolGate_flip d hd, boolGate_flip d hd,
          flip_bool xpn, ← ip a ap hab] at hpz
        rw [bit_gate, bit_gate, boolGate_flip d hd, boolGate_flip d hd,
          flip_bool xqm, ← iq a ap hab] at hqz
        rw [bit_gate, bit_gate, boolGate_flip d hd, boolGate_flip d hd] at hdir
        exact (boolGate_direction ⟨flipOp d, dlt⟩ _ _ _ _ hpz hqz).mp hdir
      · have iso (r s : Row) (i : isolatedPair (insert a (insert b U)) x r s) :
            isolatedPair (insert z U) x r s := by
          intro w hw hne
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rw [show z = bin d a b from rfl, bit_gate, bit_gate,
              i a ap (fun h => ha (h ▸ hx)), i b bp (fun h => hb (h ▸ hx))]
          · exact i w (inc w hw) hne
        exact ih tail eq (Finset.mem_insert_of_mem hx) (iso _ _ ip) (iso _ _ iq)

abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
private def signedKw (l : List Nat) (q : KwD) : Bool :=
  let p := q.1
  let n := q.2.1
  let p' := q.2.2.2.1
  let n' := q.2.2.2.2.1
  l.any fun a => (a.testBit p != a.testBit p') &&
    l.all (fun w => Nat.beq w a ||
      ((w.testBit p == w.testBit n) && (w.testBit p' == w.testBit n')))

private theorem signedKw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup)
    (size : l.length = k + 1) (q : KwD) (hT : kwOK T q = true) (h : signedKw l q = true) :
    Impossible true (W T) k (l.map W).toFinset := by
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, _⟩, hq⟩, hm⟩, _⟩, tp⟩, tq⟩, _⟩, tn⟩, _⟩, tm⟩ := hT
  obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hh
  obtain ⟨ne, all⟩ := hh
  intro g hg run
  have tight := List.toFinset_card_of_nodup nd
  rw [List.length_map, size] at tight
  have bound := live_size run
  have hg' : g = k := by omega
  subst g
  let p : Row := ⟨q.1,hp⟩
  let n : Row := ⟨q.2.1,hn⟩
  let pp : Row := ⟨q.2.2.2.1,hq⟩
  let nn : Row := ⟨q.2.2.2.2.1,hm⟩
  have eqs : ∀ w ∈ (l.map W).toFinset, w ≠ W a → bit p w = bit n w ∧ bit pp w = bit nn w := by
    intro w hw hne
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    rcases all b hb with hba | he
    · exact False.elim (hne (congrArg W (Nat.eq_of_beq_eq_true hba)))
    · simpa only [bit_W, p, n, pp, nn] using he
  have ain : W a ∈ (l.map W).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (f := W) ha)
  apply ne
  have ans := liveDirection run tight ain (p := p) (n := n) (q := pp) (m := nn)
    (by simpa only [bit_W, p] using tp) (by simpa only [bit_W, n] using tn)
    (by simpa only [bit_W, pp] using tq) (by simpa only [bit_W, nn] using tm)
    (fun w hw hne => (eqs w hw hne).1) (fun w hw hne => (eqs w hw hne).2)
  simpa only [bit_W, p, pp] using ans


def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwD))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then false
  else bif Nat.blt i n1 then
    if Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => bif u then signedKw (kidRaw rest a b z ka kb) q else false
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwD))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwD))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwD))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwD))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwD))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwD))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwD)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simpa only [symOK, List.all_eq_true, Nat.blt_eq] using hsym
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          have hq := get16_mem hg
          let q := qm
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hkwu
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          cases u
          · exact False.elim (Bool.noConfusion hi)
          · exact signedKw_sound (kidRaw_nd nk) hlen' q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    exact False.elim (Bool.noConfusion hi)
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwD)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwD)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwD)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def rawTarget : Nat := 2531923698902859644
def rootIDs : List Nat := [0, 1, 2, 3, 4, 5]
def ess : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,0,16),(5,2,34)]
theorem baseGood : baseOK rawTarget rootIDs ess = true := by decide +kernel
def unpackWords : List Nat → List Nat
  | [] => []
  | v::vs =>
    let m := 18446744073709551616
    let a := Nat.div v m
    let b := Nat.div a m
    Nat.mod v m :: Nat.mod a m :: Nat.mod b m :: Nat.div b m :: unpackWords vs
def signalValues : List Nat := [
0xa0a0a0a0a0a0a0a0,0xffffccccffffcccc,0x5050505050505050,0xffffff00ffffff00,0x3333000033330000,0xfff0fff0fff0fff0,0xf000f000f000f00,0x3300330033003300,0xffccffccffccffcc,0xff000000ff00,0xffff0f00ffff0f00,0x5555444455554444,
0xffffcccc00000000,0xffffffccffffffcc,0xffffffffa0a0a0a0,0xfcfcfcfcfcfcfcfc,0x5f5f00005f5f0000,0x5555000055550000,0x3030303030303030,0x5f5f5f5f00000000,4294954188,0x3333330033333300,0xffffa0a0ffffa0a0,0xaaaa8888aaaa8888,
0xffff000000000000,56075093029632,0xf0f0f3f0f0f0f3f0,0xf0f0fff0f0f0fff0,0xffff00000000,0xf0f00000f0f00000,0xffffaaaaffffaaaa,0xf0f00000f0f0,0xfffff0f0fffff0f0,0xa0aaa0aaa0aaa0aa,0xafaaafaaafaaafaa,0xf3f0f3f0f3f0f3f0,
0xcccccccc00000000,0x5f5f4c4c5f5f4c4c,0xfffffff0fffffff0,0xff33ff00ff33ff00,0xb0b0b0b0b0b0b0b0,0xffffffffaaaaaaaa,0xccccffccccccffcc,0xf0f00000f0f0000,0x4444444444444444,0xfcfcfcfcf0f0f0f0,3435973836,0xffa0ffa0ffa0ffa0,
0xfcfcfcfc00000000,4042322160,0x8888888888888888,0xf0ff0000f0ff0000,0xaaa0aaa0aaa0aaa0,0xaaaaffffaaaaaaaa,0x5f005f005f005f00,0xc0c0c0c0c0c0c0c,0x5555555500000000,0xaaaa0000aaaa0000,0x300030003000300,0x5550555055505550,
0xcfcccfcccfcccfcc,0x30303030f0f0f0f0,0xfffcfffcfffcfffc,0xff000000ff0000,0xfffffffff0f0f0f0,4244438268,0xf0f0f000f0f0f00,2863311530,0xf0f0f0f000000000,0x5454545454545454,4294901760,0xf0f0f0f00000000,
0x2222222222222222,0xc0c0c0c0c0c0c0c0,0xa2a2a2a2a2a2a2a2,0xffff3300ffff3300,0xf4f4f4f4f4f4f4f4,0xa8a8a8a8a8a8a8a8,0xffffccccffff0000,0xaa00aa00aa00aa00,0xeeeeeeeeeeeeeeee,0xffff0000ffffcccc,0xdddddddd00000000,0x22222222aaaaaaaa,
0xffff0300ffff0300,0xffffcfccffffcfcc,0x5500550055005500,0xaaaaaaaa00000000,0xffaaffaaffaaffaa,0x33330000ffff0000,0xffff4444ffff4444,0xaf00af00af00af00,0xaaaaa0a0aaaaa0a0,4278255360,0xcccc0000cccc,0xaa00aa00aa00aa,
0xffffffffcccccccc,0xffff0000fffff0f0,0xffff0c0cffff0c0c,0xff0fff00ff0fff00,0xffff8888ffff8888,0xffffc0c0ffffc0c0,0xeeeeeeeeaaaaaaaa,0xff00ff00000000,0xa0a0a0a0a0a0a0a,0x3333333300000000,0xff00ff0000000000,0xffff00000f0f0000,
0xf0000000f00,0xf3f30000f3f30000,0xbbbb0000bbbb0000,0x5555505055555050,0xaaaaaaaaa0a0a0a0,0xafa0afa0afa0afa0,0xaaaa0000aaaa,0xcc00cc00cc00cc,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0xffffffffff00ff00,0xffffffffffff0000,
0xaeaeaeaeaeaeaeae,0xa0a0aaaaa0a0aaaa,0xffffaa00ffffaa00,0xfafafafafafafafa,0xffff000033330000,0xffff0000ffffff00,0xf0c0f0c0f0c0f0c,0xafafaaaaafafaaaa,0xcc00ff00cc00ff00,0x3f3f00003f3f0000,0xff50ff50ff50ff50,0x7777000077770000,
0x5f505f505f505f50,0xf000f000f000f0,0xf000f000f000f000,0xff000000ff000000,0xa0a0a0a0aaaaaaaa,0xffffffff22222222,0x3330333033303330,0x5555555544444444,0xffffaf00ffffaf00,0xa0a0b0b0a0a0b0b0,0xfff00000fff0,0xaaaa0000aaaaaaaa,
0xafafafafaaaaaaaa,0x33003300ff00ff00,0xffffcc00ffffcc00,0xffccffccff00ff00,0xff330000ff330000,0xffff00ccffff00cc,0xf0f0c0c0f0f0c0c,0x33ff000033ff0000,0x5555555550505050,0xaaaaaaaa88888888,0xffffccff00000000,0xaaaabbaaaaaabbaa,
0x3333030033330300,0xffff000000ff0000,0xf300f300f300f300,0xff0cff0cff0cff0c,0xbb00bb00bb00bb00,0xff44ff44ff44ff44,0x55ff000055ff0000,0xff00ff00ffffff00,0xcf00cf00cf00cf00,0xffaaff00ffaaff00,0xf0f0c0f0f0f0c0f0,0xff00ff0033003300,
0xff00ff00ffccffcc,0xff00ff000f000f00,0xff00ff00fff0fff0,0xff000f00ff000f00,0xff00ff00ff00,0xffcc0000ffcc,0xf000f00ff00ff00,0xf00ff000f00ff00,0xf000ff00f000ff00,0x3f003f003f003f00,0xaa00ff00aa00ff00,0x7700770077007700,
0xff88ff88ff88ff88,0xffc0ffc0ffc0ffc0,0xf0f0c0c0f0f0c0c0,0x3f330f003f330f00,0xffff0f0cffff0f0c,0xff30ff30ff30ff30,0xddddccccddddcccc,0xaaaa88aaaaaa88aa,0xffffffff00003300,0xffffcf00ffffcf00,0xff00ff000000ff00,0xff003300ff003300,
0xff00ffccff00ffcc,0xff00fff0ff00fff0,0x3300ff003300ff00,0xc0c0f0f0c0c0f0f0,0x5500ff005500ff00,0xff55ff00ff55ff00,0xa0a0f0f0a0a0f0f0,0xffccff00ffccff00,0xfff0ff00fff0ff00,0xfff0fff0ff00ff00,0xffffff00ff00ff00,4294967244,
0xfcfffcff00000000,0xffff0f00ffffff00,0x5555554455555544,0xaaaaaa88aaaaaa88,0xffffffcc00000000,0xf0f0a0a0f0f0a0a0,0xfffffcfcfffffcfc,0xabaaabaaabaaabaa,0xf0f0f0c0f0f0f0c,0x5c5c5c5c5c5c5c5c,0xfffffffcfffffffc,0xf0f000f0f0f000f0,
0xf3f3f0f0f3f3f0f0,0xdcdcdcdcdcdcdcdc,0xaaaaa0aaaaaaa0aa,0xa8aaa8aaa8aaa8aa,0xffffffff03000300,0x5050404050504040,0xdcdcccccdcdccccc,0xaaa0bbb0aaa0bbb0,0x3030000030300000,0x4c4c4c4c4c4c4c4c,0xecececececececec,0xf0f00000f0f0f0f0,
0xff00ff00ffffffcc,0xaaaaafaaaaaaafaa,0xfcff0000fcff0000,0x5555555055555550,0xa000ff00a000ff00,0xff5fff00ff5fff00,0x5f5f5f005f5f5f00,0xb3a0b3a0b3a0b3a0,0xdfdfccccdfdfcccc,0xffffaaa0ffffaaa0,0xffaaff88ffaaff88,0xaaaaaaa0aaaaaaa0,
52982716575792,56294136348672,88304527626320,93458488382720,0xf0000000f000,0xf0f0f0f0f0f0,0xff0000000000,0xff00cc00ff00cc,0x1010101010101010,0x1111000011110000,0xc0f0c0f0c0f0c0f0,0x3333000000000000,
0xbbbbaaaabbbbaaaa,0xccccffff00000000,0x5050000050500000,0x8c8c8c8c8c8c8c8c,0x8080808080808080,0xccccccccc0c0c0c0,0xfcfcccccfcfccccc,0xfff00000fff00000,0xffffcccccccccccc,0xffffeeeeffffeeee,4294770684,0xff00ff0000003300,
56079371271936,0x5f0000005f00,0xa0a2a0a2a0a2a0a2,0xafaeafaeafaeafae,0xa0a0a0aaa0a0a0aa,0xafafafaaafafafaa,0xfcf0fff0fcf0fff0,0xeeeeffffaaaaaaaa,0x50ff000050ff0000,0x5500770055007700,0x5554555455545554,0x5555000055554444,
0x5555000055555050,0x5555404055554040,0xaa00bb00aa00bb00,0xff55ff44ff55ff44,0x555f0000555f0000,0x5f4c5f4c5f4c5f4c,0xa0a0ffa0a0a0ffa0,0xb3b3a0a0b3b3a0a0,0xffffffa0ffffffa0,0xaaa8aaa8aaa8aaa8,0xfffcfffc00000000,0xffffcfcf00000000,
0xffffeeee00000000,0xff0fff0cff0fff0c,0xffffffccff00ff00,0xaaaababaaaaababa,0xaaaabbbbaaaaaaaa,56079387983820,0xa3a0a3a0a3a0a3a0,0xffffafa0ffffafa0,0xaaaabb88aaaabb88,251662080,2694881440,4294967040,
0xaaaaffaaaaaaffaa,0xcccc00cccccc00cc,0xffff00ff00000000,0x33000000330000,0x500050005000500,0xa000a000a000a00,0xc000c000c000c00,0xf0000000f000000,0xf000f0000000000,0xc0ccc0ccc0ccc0cc,0xf0fff0ff00000000,0xffffffff0f000f00,
0x2020202020202020,0x3300000033000000,0x3333222233332222,0x3333333322222222,0x3333333330303030,0x50505050f0f0f0f0,0x5050f0f05050f0f0,0x5555550055555500,0xa0a00000a0a00000,0xaaaaaa00aaaaaa00,0xcccccc00cccccc00,0xcccccccc88888888,
0xccccfcfcccccfcfc,0xccccffffcccccccc,0xccffccccccffcccc,0xd0d0d0d0d0d0d0d0,0xf0f0f000f0f0f000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0fff0fff0,0xf0fcf0fcf0fcf0fc,0xfcf0fcf0fcf0fcf0,0xffccccccffcccccc,0xfff0fff0f0f0f0f0,0xffffff0000000000,
0x3333ff003333ff00,0x5050555050505550,0xa0a0aaa0a0a0aaa0,0xf0f000f0f0f0f0f0,0xf0f0a0f0f0f0a0f0,0xf0f0f5f0f0f0f5f0,0xf0f0fff0f0f0f0f0,0xaaaaffaaaaaaaaaa,0xff00ffffff00,0x3033000030330000,0xa0aaa0aaaaaaaaaa,0xa0aaaaaaa0aaaaaa,
0xa2aaa2aaa2aaa2aa,0xaaaaaaaaa0aaa0aa,0xccccccccc0ccc0cc,0xf0ffc0ccf0ffc0cc,0xfcffccccfcffcccc,0xcccccccccfcccfcc,0xaaaaaaaaafaaafaa,0xaeaaaeaaaeaaaeaa,0xafaaaaaaafaaaaaa,0xafaaafaaaaaaaaaa,0xf0f30000f0f30000,0xf0fff000f0fff00,
0x1313000013130000,0x5150515051505150,0xa2a0a2a0a2a0a2a0,0xccccff00ccccff00,0x3333333033333330,0x5050ff505050ff50,0xaaaaff00aaaaff00,0xdfdf0000dfdf0000,0xffffffff80808080,0xf3f3f3f0f3f3f3f0,0xffffff00ffffffcc,0xffffff00fffffff0,
0xffffff44ffffff44,0xffffffc0ffffffc0,0xffffffccffffff00,0xafaf8c8cafaf8c8c,0x50505f5050505f50,0x555f444c555f444c,0x5f5f0f005f5f0f00,0x5f5f5f4c5f5f5f4c,0xafafaf8cafafaf8c,65280,855651072,858980352,
1347440720,4291624908,4293984240,730144440490,876173328588,0xf0000000f0,0xff00000000,37529424241186,93823560581120,0xa0a00000a0a0,0xaa000000aa00,0xcc000000cc00,
0xf0f000000000,0xfafa0000fafa,0xfcfc0000fcfc,0xaaaa00aaaaaa00aa,0xffffffff0000ff00,0xffaa0000ffaa,0xffff0000aaaa,0xffff0000cccc,0xffff0000f0f0,0xffff0000ff00,0xa000a000a000a,0xc000c000c000c,
0xf0000000f0000,0xf000f00000000,9570295239278626,0x30003000300030,0x33003300000000,0x50005000500050,0xa000a000a000a0,0xf000f0f0f0f0f0,0x303000003030000,0xf0a0f0a0f0a0f0a,0xf0f0a0a0f0f0a0a,0xf0f0f0f0a0a0a0a,
0xf0f0f0f0c0c0c0c,0xf0f0f0f0f000f00,0xf0fffff00000000,0x1100110011001100,0x2200220022002200,0x2222000022220000,0x3000300030003000,0x3030f0f03030f0f0,0x30f030f030f030f0,0x3300330000000000,0x88aa88aa88aa88aa,0xbbaabbaabbaabbaa,
0xccff0000ccff0000,0xccffccff00000000,0xffffffff33003300,0x3322332233223322,0x8888aaaa8888aaaa,0xffffffff33330000,0x3333303033333030,0x3333333333003300,0x3333333333330000,0x4040404040404040,0x5000500050005000,0x5050505000000000,
0xafaf0000afaf0000,0xafafafaf00000000,0xffff5050ffff5050,0xffffffff50505050,0x50f050f050f050f0,0x5544554455445544,0x5555000000000000,0x55550000ffff0000,0x7070707070707070,0xa000a000a000a000,0xa0a0a0a000000000,0xa0a0a0a0f0f0f0f0,
0xa0f0a0f0a0f0a0f0,0xaa88aa88aa88aa88,0xaaaafafaaaaafafa,0xaaaaffff00000000,0xccc0ccc0ccc0ccc0,0xccccccccffccffcc,0xccccccccffffcccc,0xcccceeeecccceeee,0xcceecceecceeccee,0xccfcccfcccfcccfc,0xccffccffcccccccc,0xcfcfcccccfcfcccc,
0xddccddccddccddcc,0xdddd0000dddd0000,0xe0e0e0e0e0e0e0e0,0xeecceecceecceecc,0xeeeecccceeeecccc,0xf030f030f030f030,0xf050f050f050f050,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xf0f0000000000000,0xf0f00000ffff0000,0xf0f03030f0f03030,
0xf0f05050f0f05050,0xf0f0f0f00000f0f0,0xf0f0f0f000f000f0,0xf0f0f0f030303030,0xf0f0f0f050505050,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0fcfcfcfc,0xf0f0f0f0fffff0f0,0xf0f0fcfcf0f0fcfc,0xf0f0fffff0f0f0f0,0xf0faf0faf0faf0fa,0xf0fff0f0f0fff0f0,
0xf0fff0fff0f0f0f0,0xf2f2f2f2f2f2f2f2,0xf5f0f5f0f5f0f5f0,0xf5f50000f5f50000,0xf8f8f8f8f8f8f8f8,0xfaf0faf0faf0faf0,0xfafa0000fafa0000,0xfafaaaaafafaaaaa,0xfafafafaf0f0f0f0,0xfcccfcccfcccfccc,0xfcfc0000fcfc0000,0xfcfcf0f0fcfcf0f0,
0xff00cc00ff00cc00,0xff550000ff550000,0xffcc0000ffcc0000,0xffccffcc00000000,0xffccffcccccccccc,0xffeeffeeffeeffee,0xfff0f0f0fff0f0f0,0xfff0fff000000000,0xfffafffafffafffa,0xffff000055550000,0xffff0000aaaa0000,0xffff0000cccc0000,
0xffff0000f0f00000,0xffff0000ff000000,0xffff0000ffffaaaa,0xffff00aaffff00aa,0xffff00f0ffff00f0,0xffff00ffffff0000,0xffff0a0affff0a0a,0xffff0f0f00000000,0xffff0f0fffff0000,0xffff2222ffff2222,0xffff5500ffff5500,0xffffaaaa00000000,
0xffffaaaaaaaaaaaa,0xffffaaaaffff0000,0xfffff000fffff000,0xfffff0f0f0f0f0f0,0xffffff00ffff0000,0xffffffaaffffffaa,0xffffffffffccffcc,0xfffffffffff0fff0,0xffffffffffffcccc,0xffffffffffffff00,3705461980,0xff00ff0003000300,
0xffff000003030000,0xffff0000fffffcfc,0xff00ff00fffcfffc,4294962926,4294966524,3298534884096,56075093081856,56281251459888,69269232566016,0x770000007700,0xaf000000af00,0xbb000000bb00,
0xf3000000f300,0xff0000000f00,0xff0000003300,0xaaaa00aaaaaaaaaa,0xff00cc00ff00,0xff00f000ff00,0xff500000ff50,0xffa00000ffa0,0xffffffff0000,0xff00ffff00ff00,0xffff0000ffff00,0x30003000f000f00,
0x3000300ff00ff00,0xb000b000b000b00,0xc000f000c000f00,0xc00ff000c00ff00,0x3f3300003f330000,0xf0ff0000ffff0000,0xf3ff0000f3ff0000,0xf5ff0000f5ff0000,0xfaff0000faff0000,0xffff0000f0ff0000,0xffff0000ffff0f00,0xffff0500ffff0500,
0xffff0a00ffff0a00,0xffff0c00ffff0c00,0xffff0f00ffff0000,0xffffc0ccffffc0cc,0xf0ff000000ff0000,0xf003f000f003f00,0xf030f000f030f00,0xf0f0f0ff0f0f0f0,0xf0ff0f00f0ff0f0,0xff00ff00ff00ff0,0x1010101050505050,0x1300130013001300,
0x20202020a0a0a0a0,0x22220000aaaaaaaa,0x2300230023002300,0xcf00cf000f000f00,0xff30ff30fff0fff0,0x3030333030303330,0x3030ff303030ff30,0x30ff000030ff0000,0xaaaaaaaa88aa88aa,0xd0f0d0f0d0f0d0f0,0xddff0000ddff0000,0xddffddff00000000,
0xf0f0f0f0c0f0c0f0,0xffff0000ccff0000,0xffffffff22002200,0xffff0000ffff3300,0xffff2200ffff2200,0xf0f0f0f0f3f0f3f0,0xf2f0f2f0f2f0f2f0,0xaaaaaaaabbaabbaa,0x3310331033103310,0x3320332033203320,0x3f000f003f000f00,0x5151505051515050,
0xa2a2a0a0a2a2a0a0,0xa8a8aaaaa8a8aaaa,0xaaaaaaaa8888aaaa,0xcc00ff00ff00ff00,0xccc0fff0ccc0fff0,0xcf00ff00cf00ff00,0xd0d0f0f0d0d0f0f0,0xdd00ff00dd00ff00,0xddddffff00000000,0xee00ff00ee00ff00,0xf0f0f0f0c0c0f0f0,0xfc00ff00fc00ff00,
0xfcfcffff00000000,0xff00ff00cc00ff00,0xffffffff03030000,0xffffffff22220000,0xff00ff00ff33ff00,0xff03ff00ff03ff00,0xff11ff00ff11ff00,0xff22ff00ff22ff00,0xff30ff00ff30ff00,0xff33ff00ff00ff00,0xffc0fff0ffc0fff0,0xfff3fff0fff3fff0,
0xf0f0f0f0f3f3f0f0,0xf2f2f0f0f2f2f0f0,0xaaaaaaaabbbbaaaa,0xababaaaaababaaaa,0xcc00ff000000ff00,0xff33ff00ffffff00,0x3333202033332020,0x33333333cccccccc,0x3333cccc3333cccc,0x333f0000333f0000,0x33cc33cc33cc33cc,0x3c3c3c3c3c3c3c3c,
0xc000ff00c000ff00,0xff3fff00ff3fff00,0x4400ff004400ff00,0x4f004f004f004f00,0x5000ff005000ff00,0x5050000050505050,0x7300730073007300,0x7350735073507350,0x7373000073730000,0x8c8ccccc8c8ccccc,0xaf00af00ff00ff00,0xaf00ff00af00ff00,
0xaf8caf8caf8caf8c,0xafafaf00afafaf00,0xbf00bf00bf00bf00,0xbfbf0000bfbf0000,0xcccccccc8c8c8c8c,0xdcdcdcdc00000000,0xef00ef00ef00ef00,0xefccefccefccefcc,0xff00af00ff00af00,0xff00ff00af00af00,0xffff0000afaf0000,0xffff0000ffff5050,
0xffff4040ffff4040,0xffff8c8cffff8c8c,0xff00ff00ff50ff50,0xff00ff50ff00ff50,0xff10ff10ff10ff10,0xff40ff40ff40ff40,0xff50ff00ff50ff00,0xff50ff50ff00ff00,0xff8cff8cff8cff8c,0xffafff00ffafff00,0xffdcffdcffdcffdc,0xffffff50ffffff50,
0xccccccccdcdcdcdc,0x5050707050507070,0x5454444454544444,0x5454545450505050,0xab00ab00ab00ab00,0xff54ff54ff54ff54,0x55005f0055005f00,0x5555444444444444,0xaa00af00aa00af00,0xff55ff50ff55ff50,0x5555545455555454,0x5555555555445544,
0x5555555555505550,0x5555555555554444,0x55555555aaaaaaaa,0x5555aaaa5555aaaa,0x5577000055770000,0x55aa55aa55aa55aa,0x5700570057005700,0x5757000057570000,0x5a5a5a5a5a5a5a5a,0x5d5d5d5d00000000,0x5f005f00ff00ff00,0x5f00ff005f00ff00,
0x5f5f0000ffff0000,0x5f5fffff00000000,0x5fff00005fff0000,0x5fff5fff00000000,0x6666666666666666,0x8800ff008800ff00,0xff77ff00ff77ff00,0x7f007f007f007f00,0x7f7f00007f7f0000,0x7f7f7f7f00000000,0xa0a08080a0a08080,0xb300b300b300b300,
0xb3b30000b3b30000,0xdf00df00df00df00,0xdfccdfccdfccdfcc,0xdfdfdfdf00000000,0xff005f00ff005f00,0xff00ff005f005f00,0xff5f0000ff5f0000,0xff5fff5f00000000,0xffff00005f5f0000,0xffff5f5f00000000,0xffffffff0000a0a0,0xffffffff00a000a0,
0xffffffff20202020,0xffffffffa000a000,0xffffffffa0a00000,0xffff0000ffffa0a0,0xffff00a0ffff00a0,0xffff2020ffff2020,0xffff4c4cffff4c4c,0xffff8080ffff8080,0xffffa000ffffa000,0xffffa0a0ffff0000,0xffffececffffecec,0xff00ff00ffa0ffa0,
0xff00ffa0ff00ffa0,0xff20ff20ff20ff20,0xff4cff4cff4cff4c,0xff80ff80ff80ff80,0xffa0ff00ffa0ff00,0xffa0ffa0ff00ff00,0xffecffecffecffec,0xffff5f00ffff5f00,0xa0a0a2a2a0a0a2a2,0xa0a0f0f0a0a0a0a0,0xa0a0ffffa0a0a0a0,0xffffffffa2a2a2a2,
0xa8a8a8a8a0a0a0a0,0xffffa8a8ffffa8a8,0xffa8ffa8ffa8ffa8,0xa8a8fcfca8a8fcfc,0xaaa0aaa0aaaaaaaa,0xaaa0aaaaaaa0aaaa,0xaaa0fff0aaa0fff0,0xaaa2aaa2aaa2aaa2,0xaaaa0000aaaa8888,0xaaaa0000aaaaa0a0,0xaaaa8080aaaa8080,0xaaaa8888aaaaaaaa,
0xaaaa8a8aaaaa8a8a,0xffaaffa0ffaaffa0,0xaaaaa8a8aaaaa8a8,0xaaaaaa00aaaaaaaa,0xaaaaaaaaaa88aa88,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaaaaa8888,0xffb0ffb0ffb0ffb0,0xffbbff00ffbbff00,0xcccccfcccccccfcc,0xccccfffcccccfffc,0xddddcccc00000000,
0xececfcfcececfcfc,0xf000f300f000f300,0xf0f0fff0fff0fff0,0xf0f0fffcf0f0fffc,0xfff3ff00fff3ff00,0xfcfccccc00000000,0xfffcfffcff00ff00,0xfcfcfffcfcfcfffc,0xff00cf00ff00cf00,0xffddffdd00000000,0xfff30000fff30000,0xffff0000000f0000,
0xffff000000330000,0xffffdddd00000000,0xfffffcfc00000000,0xffffffff00002222,0xffffffff00003030,0xffffffff00220022,0xffff0000ffffffcc,0xffff0000fffffff0,0xffff000cffff000c,0xffffaa88ffffaa88,0xffffccc0ffffccc0,0xff00ff30ff00ff30,
0xfff0ffc0fff0ffc0,0xfff0fff0f3f0f3f0,0xfff4fff4fff4fff4,0xfffcfffcfff0fff0,0xffffff00ff0fff00,0xffffff00ff33ff00,0xffff3300ffffff00,0xffffbb00ffffbb00,0xffffff0cffffff0c,0xffffff88ffffff88,0xaaaaaaffaaaaaaaa,0xaaaafafaaaaaaaaa,
0xaaaeaaaeaaaeaaae,0xaaafaaaaaaafaaaa,0xaaafaaafaaaaaaaa,0xafafaeaeafafaeae,0xafafafafa0a0a0a0,0xafafffffaaaaaaaa,4294954956,0xffffcf00ffff0f00,0x3333230033332300,0xbf33af00bf33af00,0xffff2300ffff2300,0xffffaf00ffffff00,
0xffffaf8cffffaf8c,0xffffef00ffffef00,0xffffefccffffefcc,0x5050515050505150,0x5050735050507350,0xffffab00ffffab00,0x5550777055507770,0x5555454455554544,0x5555774455557744,0x5f554f445f554f44,0x5f5c5f5c5f5c5f5c,0x5f5f4c4c00000000,
0x5f5f4f4f00000000,0xa0a0a2a0a0a0a2a0,0xffffffffa0a0b0b0,0xa0a0b3a0a0a0b3a0,0xaaaa8a88aaaa8a88,0xffff4f00ffff4f00,0xffff0300ffffff00,0xffffffcc00003300,0xffff0300ffff0f00,0xffff0b00ffff0b00,0xffffcfcc00000000,0xf0f0f7f0f0f0f7f0,
0xf0f0fff0f0f0f3f0,0xafaa8f88afaa8f88,0x5f5f4f4c5f5f4f4c,43690,52428,61680,11141290,13369548,15728880,16711680,168430090,202116108,
252641280,572662306,808464432,1145324612,1426085120,1431633920,2290649224,2852170240,2863267840,3233857728,3422604288,3435921408,
4008636142,4026593280,4042260480,4210752250,4278190080,4289396650,4294945450,4294963440,0xa0a00000a0a,0xc0c00000c0c,0xf0f00000000,75058848482372,
0x888800008888,0xaaaa00000000,0xaaaaaaaaaaaa,0xc0c00000c0c0,0xcccc00000000,0xcccccccccccc,0xeeee0000eeee,0x44004400440044,0x55000000550000,0x55005500000000,0x88008800880088,0xaa000000aa0000,
0xaa00aa00000000,0xaa00aaaaaaaaaa,0xaaaaaa00aaaaaa,0xc000c000c000c0,0xcc000000cc0000,0xcc00cc00000000,0xcc00cccccccccc,0xcccccc00cccccc,0xee00ee00ee00ee,0xf0000000f00000,0xf000f000000000,0xf0f0f000f0f0f0,
0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000000000,0xff0000ffff0000,0xff00aa00ff00aa,0xff00f000ff00f0,0xff00ff00aa00aa,0xff00ff00cc00cc,0xff00ff00f000f0,0xff00ff00ff0000,0xffffff00000000,0x202020202020202,
0x303030300000000,0x404040404040404,0x505000005050000,0x505050500000000,0x808080808080808,0xa0a00000a0a0000,0xa0a0a0a00000000,0xa0a0a0aaaaaaaaa,0xa0aaaaa0a0aaaaa,0xaaa0aaa0aaa0aaa,0xc0c00000c0c0000,0xc0c0c0c00000000,
0xc0c0c0ccccccccc,0xc0ccccc0c0ccccc,0xccc0ccc0ccc0ccc,0xe0e0e0e0e0e0e0e,0xf0f000000000000,0xf0f0000ffff0000,0xf0f0f0f0f0f0000,0xfff00000fff0000,0xfff0fff00000000,0x1111111100000000,0x2222222200000000,0x2222aaaa2222aaaa,
0x22aa22aa22aa22aa,0x2a2a2a2a2a2a2a2a,0x3030303000000000,0x3232323232323232,0x3333ffff00000000,0x33ff33ff00000000,0x3f3f3f3f00000000,0x4400440044004400,0x4444000044440000,0x4444444400000000,0x44444444cccccccc,0x4444cccc4444cccc,
0x44cc44cc44cc44cc,0x5500000055000000,0x5500550000000000,0x55005500ff00ff00,0x5555555555005500,0x5555555555550000,0x5555ffff00000000,0x55ff55ff00000000,0x7777777700000000,0x8800880088008800,0x8888000088880000,0x8888888800000000,
0x88888888aaaaaaaa,0x88888888cccccccc,0x8888cccc8888cccc,0x88cc88cc88cc88cc,0x8a8a8a8a8a8a8a8a,0xaa000000aa000000,0xaa00aa0000000000,0xaa00aa00aaaaaaaa,0xaa00aa00ff00ff00,0xaa00aaaaaa00aaaa,0xaa0aaa0aaa0aaa0a,0xaa22aa22aa22aa22,
0xaaaa000000000000,0xaaaa0000ffff0000,0xaaaa0a0aaaaa0a0a,0xaaaa2222aaaa2222,0xaaaaaaaa0000aaaa,0xaaaaaaaa00aa00aa,0xaaaaaaaa0a0a0a0a,0xaaaaaaaa22222222,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xaaaaaaaaeeeeeeee,0xaaaaaaaafafafafa,
0xaaaaaaaaffaaffaa,0xaaaaaaaaffffaaaa,0xaaaaeeeeaaaaeeee,0xaaeeaaeeaaeeaaee,0xaafaaafaaafaaafa,0xaaff0000aaff0000,0xaaffaaaaaaffaaaa,0xaaffaaff00000000,0xaaffaaffaaaaaaaa,0xbabababababababa,0xbbbbbbbb00000000,0xbbbbbbbbaaaaaaaa,
0xc000c000c000c000,0xc0c00000c0c00000,0xc0c0c0c000000000,0xc0c0c0c0cccccccc,0xc0c0c0c0f0f0f0f0,0xc0c0ccccc0c0cccc,0xc4c4c4c4c4c4c4c4,0xc8c8c8c8c8c8c8c8,0xcc000000cc000000,0xcc00cc0000000000,0xcc00cc00cccccccc,0xcc00cc00ff00ff00,
0xcc00cccccc00cccc,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0xcc88cc88cc88cc88,0xcccc000000000000,0xcccc0000cccccccc,0xcccc0000ffff0000,0xcccc0c0ccccc0c0c,0xcccc4444cccc4444,0xcccc8888cccc8888,0xccccc0c0ccccc0c0,0xcccccccc0000cccc,
0xcccccccc00cc00cc,0xcccccccc0c0c0c0c,0xcccccccc44444444,0xcccccccccc00cc00,0xcccccccccccc0000,0xcccccccceeeeeeee,0xccccccccfcfcfcfc,0xcececececececece,0xcfcf0000cfcf0000,0xcfcfcfcf00000000,0xcfcfcfcfcccccccc,0xdd00dd00dd00dd00,
0xddddddddcccccccc,0xeaeaeaeaeaeaeaea,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeeee0000eeee0000,0xeeeeaaaaeeeeaaaa,0xeeeeeeee00000000,0xeeeeeeeecccccccc,0xf0000000f0000000,0xf000f00000000000,0xf000f000f0f0f0f0,0xf000f000ff00ff00,
0xf000f0f0f000f0f0,0xf0f0f0f0f000f000,0xf0f0f0f0f0f00000,0xf0f0f0f0fafafafa,0xf0f0fafaf0f0fafa,0xf0f0ffff00000000,0xf3f3f3f300000000,0xf3f3f3f3f0f0f0f0,0xf500f500f500f500,0xf5f5f0f0f5f5f0f0,0xf5f5f5f500000000,0xf5f5f5f5f0f0f0f0,
0xfa00fa00fa00fa00,0xfaaafaaafaaafaaa,0xfafaf0f0fafaf0f0,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfc00fc00fc00fc00,0xfcfcfcfccccccccc,0xfefefefefefefefe,0xff00000000000000,0xff000000ff00ff00,0xff000000ffff0000,0xff005500ff005500,
0xff00aa00ff00aa00,0xff00f000ff00f000,0xff00ff0055005500,0xff00ff00aa00aa00,0xff00ff00cc00cc00,0xff00ff00f000f000,0xff00ff00ff000000,0xff00ff00ffaaffaa,0xff00ffaaff00ffaa,0xff00ffff00000000,0xff00ffffff00ff00,0xff0aff0aff0aff0a,
0xff0f0000ff0f0000,0xff0fff0f00000000,0xff0fff0fff00ff00,0xff22ff22ff22ff22,0xff33ff3300000000,0xff33ff33ff00ff00,0xff55ff5500000000,0xff55ff55ff00ff00,0xffaa0000ffaa0000,0xffaaaaaaffaaaaaa,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,
0xffaaffaaff00ff00,0xffff3030ffff3030,0xffff333300000000,0xffff3333ffff0000,0xffff555500000000,0xffff5555ffff0000,0xfffff0f000000000,0xfffff0f0ffff0000,0xfffffafafffffafa,0xffffffff0000aaaa,0xffffffff0000cccc,0xffffffff0000f0f0,
0xffffffff00aa00aa,0xffffffff00cc00cc,0xffffffff00f000f0,0xffffffff00ff0000,0xffffffff0a0a0a0a,0xffffffff0c0c0c0c,0xffffffff0f0f0000,0xffffffff30303030,0xffffffff44444444,0xffffffff55005500,0xffffffff55550000,0xffffffff88888888,
0xffffffffaa00aa00,0xffffffffaaaa0000,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xffffffffcccc0000,0xffffffffeeeeeeee,0xfffffffff000f000,0xfffffffff0f00000,0xfffffffffafafafa,0xfffffffffcfcfcfc,0xffffffffff000000,0xffffffffffaaffaa,
0xffffffffffffaaaa,0xfffffffffffff0f0,3722300620,4244425932,4278124286,4294905600,0xf000000ff00,0xf000f000f00,0xf00ff00ff00,0xf0c00000f0c,56075948667648,0xa0aa0000a0aa,
0xc0cc0000c0cc,0xcf000000cf00,0xcfcc0000cfcc,0xf0ff00000000,0xf3f00000f3f0,0xff000000ffcc,0xff000000fff0,0xff000f00ff00,0xff003300ff00,0xff005500ff00,0xff00aa00ff00,0xff00ccccffcc,
0xff00f0f0fff0,0xff0c0000ff0c,0xff300000ff30,0xff440000ff44,0xff880000ff88,0xffc00000ffc0,0xffcc0000ff00,0xffccffccffcc,0xfff00000ff00,0xfff0fff0fff0,0xfffc0000fffc,0xccffcc00ccffcc,
0xf0fff000f0fff0,0x300030033003300,0x3000f0003000f00,0x300330003003300,0x300ff000300ff00,0x303030003030300,0x5000f0005000f00,0x500ff000500ff00,0x700070007000700,0xa000f000a000f00,0xa00ff000a00ff00,0xc0c0f0c0c0c0f0c,
0xc0cff0c0c0cff0c,0xf0003000f000300,0xf000f0000000f00,0xf000f0003000300,0xf000f000f00ff00,0xf000f000f0c0f0c,0xf000f000f0f0f00,0xf000f003f003f00,0xf000f005f005f00,0xf000f00af00af00,0xf000f00cf00cf00,0xf000f00cfcccfcc,
0xf000f00ff000f00,0xf000f00fff0fff0,0xf000f00ffff0f00,0xf000f0c0f000f0c,0xf005f000f005f00,0xf00af000f00af00,0xf00cf000f00cf00,0xf00cfcc0f00cfcc,0xf00ff000000ff00,0xf00ff000f000f00,0xf00ff00ff00ff00,0xf00fff00f00fff0,
0xf040f040f040f04,0xf050f000f050f00,0xf080f080f080f08,0xf0a0f000f0a0f00,0xf0c0f000f0c0f00,0xf0c0f0c0f000f00,0xf0c0f0cffccffcc,0xf0cffcc0f0cffcc,0xf0f03000f0f0300,0xf0f0f000f000f00,0xf0f0f00ffffff00,0xfcc0fcc0fcc0fcc,
0xfff0f000fff0f00,0x1100330011003300,0x1100ff001100ff00,0x1133000011330000,0x11ff000011ff0000,0x1f001f001f001f00,0x1f1f00001f1f0000,0x20202020aaaaaaaa,0x2200330022003300,0x2200ff002200ff00,0x22222222a2a2a2a2,0x2222aaaaaaaaaaaa,
0x22aa22aaaaaaaaaa,0x2a2a2a2aaaaaaaaa,0x2f002f002f002f00,0x3000330030003300,0x3000ff003000ff00,0x30303030b0b0b0b0,0x3030f0f0f0f0f0f0,0x30f030f0f0f0f0f0,0x3300030033000300,0x3300330000003300,0x3300330003000300,0x330033003300ff00,
0x3300330033303330,0x3300330033333300,0x330033003f003f00,0x3300330077007700,0x33003300bb00bb00,0x33003300f300f300,0x33003300f3f0f3f0,0x33003300ff003300,0x33003300ffccffcc,0x33003300ffff3300,0x3300333033003330,0x33003f0033003f00,
0x3300770033007700,0x3300bb003300bb00,0x3300f3003300f300,0x3300f3f03300f3f0,0x3300ff000000ff00,0x3300ff0033003300,0x3300ff00ff00ff00,0x3300ffcc3300ffcc,0x3303330033033300,0x3311330033113300,0x3322330033223300,0x3330330033303300,
0x3330333033003300,0x33303330fff0fff0,0x3330fff03330fff0,0x3333000000330000,0x3333000003030000,0x3333000033333030,0x3333000033333300,0x3333000033ff0000,0x333300003f3f0000,0x3333000077770000,0x33330000bbbb0000,0x33330000f3f30000,
0x33330000f3f3f0f0,0x33330000ff330000,0x33330000ff33ff00,0x33330000ffffcccc,0x3333220033332200,0x3333330033003300,0x33333300ffffff00,0x3377000033770000,0x33bb000033bb0000,0x33f033f033f033f0,0x33f3000033f30000,0x33ff000000ff0000,
0x33ff000033330000,0x33ff0000ffff0000,0x33ff00cc33ff00cc,0x33ff330033ff3300,0x3700370037003700,0x3737000037370000,0x3b003b003b003b00,0x3b3b00003b3b0000,0x3f0033003f003300,0x3f003f000f000f00,0x3f003f0033003300,0x3f003f00ff00ff00,
0x3f00ff003f00ff00,0x3f0c3f0c3f0c3f0c,0x3f0f33003f0f3300,0x3f303f303f303f30,0x3f3f00000f0f0000,0x3f3f000033330000,0x3f3f0000ffff0000,0x3f3f0c0c3f3f0c0c,0x3f3f3f003f3f3f00,0x3fff00003fff0000,0x4444ff444444ff44,0x4f444f444f444f44,
0x5050505040404040,0x5050505054545454,0x5050505055505550,0x5050505055555050,0x5050505070707070,0x5050545450505454,0x5050555550505050,0x5050f0f050505050,0x5050f0f0f0f0f0f0,0x5050ffff50505050,0x5054505450545054,0x5055505050555050,
0x5055505550505050,0x50f050f0f0f0f0f0,0x5151515150505050,0x5450545054505450,0x5454505054545050,0x5454545444444444,0x5500ff000000ff00,0x5500ff00ff00ff00,0x5544ffcc5544ffcc,0x5550505055505050,0x5550555050505050,0x5550fff05550fff0,
0x5555050055550500,0x5555505050505050,0x5555555540404040,0x5555555554545454,0x5555555555555050,0x5555ff005555ff00,0x55ff000000ff0000,0x55ff0000ffff0000,0x55ff44cc55ff44cc,0x5f000f005f000f00,0x5f005f000f000f00,0x5f550f005f550f00,
0x5f5f00000f0f0000,0x5f5f50505f5f5050,0x5f5f5f5f4c4c4c4c,0x5f5f5f5f50505050,0x70707070f0f0f0f0,0x7700330077003300,0x7700770033003300,0x77007700ff00ff00,0x7700ff007700ff00,0x7733000077330000,0x7744774477447744,0x7755330077553300,
0x7770777077707770,0x7777000033330000,0x77770000ffff0000,0x7777444477774444,0x7777770077777700,0x77ff000077ff0000,0x8888ff888888ff88,0x8f008f008f008f00,0x8f888f888f888f88,0xa0a00000a0a0a0a0,0xa0a00000aaaaaaaa,0xa0a0a0a080808080,
0xa0a0a0a0a0a0aaaa,0xa0a0a0a0a0aaa0aa,0xa0a0a0a0a2a2a2a2,0xa0a0a0a0a8a8a8a8,0xa0a0a0a0aaa0aaa0,0xa0a0a0a0aaaaa0a0,0xa0a0a0a0b0b0b0b0,0xa0a0a8a8a0a0a8a8,0xa0a0aaaaa0a0a0a0,0xa0a0aaaaaaaaaaaa,0xa0a8a0a8a0a8a0a8,0xa0aaa0a0a0aaa0a0,
0xa0aaa0aaa0a0a0a0,0xa2a2a2a2a0a0a0a0,0xa2a2a2a2aaaaaaaa,0xa2a2aaaaa2a2aaaa,0xa8a0a8a0a8a0a8a0,0xa8a88888a8a88888,0xa8a8a0a0a8a8a0a0,0xa8a8a8a888888888,0xa8a8a8a8aaaaaaaa,0xaa00ff000000ff00,0xaa00ff00ff00ff00,0xaa22aa22aaaaaaaa,
0xaa88ffccaa88ffcc,0xaaa0a0a0aaa0a0a0,0xaaa0aaa0a0a0a0a0,0xaaaa0a00aaaa0a00,0xaaaa0a0aaaaaaaaa,0xaaaa2222aaaaaaaa,0xaaaa888888888888,0xaaaaa0a0a0a0a0a0,0xaaaaa0a0aaaaaaaa,0xaaaaa2a2aaaaa2a2,0xaaaaaaaa80808080,0xaaaaaaaa8a8a8a8a,
0xaaaaaaaaa0a0aaaa,0xaaaaaaaaa2a2a2a2,0xaaaaaaaaa8a8a8a8,0xaaaaaaaaaaaaa0a0,0xaf000f00af000f00,0xaf00af000f000f00,0xafaa0f00afaa0f00,0xb0b0b0b0f0f0f0f0,0xb0b0f0f0b0b0f0f0,0xb0f0b0f0b0f0b0f0,0xbb003300bb003300,0xbb00bb0033003300,
0xbb00bb00ff00ff00,0xbb00ff00bb00ff00,0xbb330000bb330000,0xbb33aa00bb33aa00,0xbb88bb88bb88bb88,0xbbaa3300bbaa3300,0xbbb0bbb0bbb0bbb0,0xbbbb000033330000,0xbbbb0000ffff0000,0xbbbb8888bbbb8888,0xbbbbbb00bbbbbb00,0xbbff0000bbff0000,
0xc0c0ffc0c0c0ffc0,0xcc00cf00cc00cf00,0xcccc0c00cccc0c00,0xcccccccc8888cccc,0xcccccccc88cc88cc,0xccccccccc0c0cccc,0xccccffcc0000ff00,0xccccffccffccffcc,0xcf000f00cf000f00,0xcf00cf00ff00ff00,0xcfc0cfc0cfc0cfc0,0xcfcc0f00cfcc0f00,
0xcfcccfcc0f000f00,0xcfcccfccffccffcc,0xcfccffcccfccffcc,0xcfcfcf00cfcfcf00,0xcfcfcfcccfcfcfcc,0xddccffccddccffcc,0xddffccccddffcccc,0xeeccffcceeccffcc,0xf000ff000000ff00,0xf000ff00ff00ff00,0xf030f030f0f0f0f0,0xf0b0f0b0f0b0f0b0,
0xf0c0ffccf0c0ffcc,0xf0f03030f0f0f0f0,0xf0f0b0b0f0f0b0b0,0xf0f0f0f0a0a0f0f0,0xf0f0f0f0a0f0a0f0,0xf0f0f0f0b0b0b0b0,0xf0f0ff00f0f0ff00,0xf0f0fff00000ff00,0xf3003300f3003300,0xf300f30033003300,0xf300f300ff00ff00,0xf300ff00f300ff00,
0xf3330000f3330000,0xf3c0f3c0f3c0f3c0,0xf3f03300f3f03300,0xf3f0f3f033003300,0xf3f0f3f0fff0fff0,0xf3f0fff0f3f0fff0,0xf3f3000033330000,0xf3f30000ffff0000,0xf3f3c0c0f3f3c0c0,0xf3f3f300f3f3f300,0xf500ff00f500ff00,0xf5f0fff0f5f0fff0,
0xf700f700f700f700,0xf7f0f7f0f7f0f7f0,0xf7f70000f7f70000,0xfa00ff00fa00ff00,0xfaf0fff0faf0fff0,0xfb00fb00fb00fb00,0xfbf0fbf0fbf0fbf0,0xfbfb0000fbfb0000,0xfcccffccfcccffcc,0xfdfdfdfd00000000,0xfefefefe00000000,0xff000300ff000300,
0xff000f000f000f00,0xff000f00ff00ff00,0xff00330033003300,0xff003300ff00ff00,0xff003f00ff003f00,0xff007700ff007700,0xff00bb00ff00bb00,0xff00f300ff00f300,0xff00ff0000000f00,0xff00ff000f00ff00,0xff00ff003300ff00,0xff00ff003f003f00,
0xff00ff005500ff00,0xff00ff0077007700,0xff00ff00aa00ff00,0xff00ff00bb00bb00,0xff00ff00cf00cf00,0xff00ff00f000ff00,0xff00ff00f300f300,0xff00ff00ff000f00,0xff00ff00ff003300,0xff33000033330000,0xff330000ffff0000,0xff33cc00ff33cc00,
0xff3f0000ff3f0000,0xff770000ff770000,0xffbb0000ffbb0000,0xffff00000fff0000,0xffff000033ff0000,0xffff00003f3f0000,0xffff000055ff0000,0xffff000077770000,0xffff0000aaff0000,0xffff0000bbbb0000,0xffff0000cfcf0000,0xffff0000f3f30000,
0xffff0000ff0f0000,0xffff0000ff330000,0xffffffff02020202,0xffff0000ffff00cc,0xffff0000ffff00f0,0xffff0000ffff0c0c,0xffff0000ffff3030,0xffff0000ffff4444,0xffff0000ffff5500,0xffff0000ffff8888,0xffff0000ffffaa00,0xffff0000ffffc0c0,
0xffff0000ffffcc00,0xffff0000fffff000,0xffff0044ffff0044,0xffff0088ffff0088,0xffff00c0ffff00c0,0xffff00ccffff0000,0xffff00ccffffcccc,0xffff0404ffff0404,0xffff0808ffff0808,0xffff0c0cffff0000,0xffff0c0cffffcccc,0xffff0cccffff0ccc,
0xffff4400ffff4400,0xffff4444ffff0000,0xffff4444ffffcccc,0xffff44ccffff44cc,0xffff8800ffff8800,0xffff8888ffff0000,0xffff8888ffffcccc,0xffff88ccffff88cc,0xffffa0a0fffff0f0,0xffffaa00ffff0000,0xffffaa00ffffff00,0xffffc000ffffc000,
0xffffc0c0ffff0000,0xffffc0c0ffffcccc,0xffffc0c0fffff0f0,0xffffc4c4ffffc4c4,0xffffc8c8ffffc8c8,0xffffcc00ffff0000,0xffffcc00ffffcccc,0xffffcc00ffffff00,0xffffcc0cffffcc0c,0xffffcc44ffffcc44,0xffffcc88ffffcc88,0xffffcccc00ff00cc,
0xffffcccc0f0f0c0c,0xffffcccc33330000,0xffffccccccffcccc,0xffffcccccfcfcccc,0xffffccccffff00cc,0xffffccccffff0c0c,0xffffccccffff4444,0xffffccccffff8888,0xffffccccffffc0c0,0xffffccccffffcc00,0xffffccccfffffcfc,0xffffccccffffffcc,
0xffffe0e0ffffe0e0,0xffffee00ffffee00,0xffffeeccffffeecc,0xff00ff00ff00ffcc,0xff00ff00ff00fff0,0xff00ff00ff0cff0c,0xff00ff00ff0fff00,0xff00ff00ff30ff30,0xff00ff00ff44ff44,0xff00ff00ff55ff00,0xff00ff00ff88ff88,0xff00ff00ffaaff00,
0xff00ff00ffc0ffc0,0xff00ff00ffccff00,0xff00ff00fff0ff00,0xff00ff00fffffff0,0xff00ff0cff00ff0c,0xff00ff44ff00ff44,0xff00ff88ff00ff88,0xff00ffc0ff00ffc0,0xff00ffccff00ff00,0xff00ffccffccffcc,0xff00fff0ff00ff00,0xff00fff0fff0fff0,
0xff00fffcff00fffc,0xff04ff04ff04ff04,0xff05ff00ff05ff00,0xff08ff08ff08ff08,0xff0aff00ff0aff00,0xff0cff00ff0cff00,0xff0cff0cff00ff00,0xff0cff0cffccffcc,0xff0cffccff0cffcc,0xff0fff00ff00ff00,0xff0fff00ffffff00,0xff30ff30ff00ff00,
0xff30fff0ff30fff0,0xff33ff30ff33ff30,0xff44ff00ff44ff00,0xff44ff44ff00ff00,0xff44ff44ffccffcc,0xff44ffccff44ffcc,0xff50ff50fff0fff0,0xff50fff0ff50fff0,0xff55ff00ff00ff00,0xff55ff00ffffff00,0xff70ff70ff70ff70,0xff88ff00ff88ff00,
0xff88ff88ff00ff00,0xff88ff88ffccffcc,0xff88ffccff88ffcc,0xffa0ffa0fff0fff0,0xffa0fff0ffa0fff0,0xffaaff00ff00ff00,0xffaaff00ffffff00,0xffc0ff00ffc0ff00,0xffc0ffc0ff00ff00,0xffc0ffc0ffccffcc,0xffc0ffc0fff0fff0,0xffc0ffccffc0ffcc,
0xffc4ffc4ffc4ffc4,0xffc8ffc8ffc8ffc8,0xffcc0f0cffcc0f0c,0xffcc3300ffcc3300,0xffcccfccffcccfcc,0xffccff00ff00ff00,0xffccff00ffccffcc,0xffccff00ffffff00,0xffccff0cffccff0c,0xffccff44ffccff44,0xffccff88ffccff88,0xffccffc0ffccffc0,
0xffccffcc0000ffcc,0xffccffcc0f0c0f0c,0xffccffcc33003300,0xffccffccccccffcc,0xffccffcccfcccfcc,0xffccffccff00ffcc,0xffccffccff0cff0c,0xffccffccff44ff44,0xffccffccff88ff88,0xffccffccffc0ffc0,0xffccffccffccff00,0xffccffccfffcfffc,
0xffccffccffffffcc,0xffccfffcffccfffc,0xffcfff00ffcfff00,0xffcfffccffcfffcc,0xffd0ffd0ffd0ffd0,0xffddff00ffddff00,0xffddffccffddffcc,0xffe0ffe0ffe0ffe0,0xffeeff00ffeeff00,0xffeeffccffeeffcc,0xfff00f00fff00f00,0xfff03330fff03330,
0xfff0f3f0fff0f3f0,0xfff0ff00ff00ff00,0xfff0ff00fff0fff0,0xfff0ff00ffffff00,0xfff0ff30fff0ff30,0xfff0ff50fff0ff50,0xfff0ffa0fff0ffa0,0xfff0fff00000fff0,0xfff0fff00f000f00,0xfff0fff033303330,0xfff0fff0f0f0fff0,0xfff0fff0ff00fff0,
0xfff0fff0ff30ff30,0xfff0fff0ff50ff50,0xfff0fff0ffa0ffa0,0xfff0fff0ffc0ffc0,0xfff0fff0fff0ff00,0xfff0fff0fffcfffc,0xfff0fff0fffffff0,0xfff0fffcfff0fffc,0xfff5ff00fff5ff00,0xfff5fff0fff5fff0,0xfff8fff8fff8fff8,0xfffaff00fffaff00,
0xfffafff0fffafff0,0xfffcff00fffcff00,0xfffcffccfffcffcc,0xfffcfff0fffcfff0,0xfffcfffcffccffcc,0xffff0f000f000f00,0xffff330033003300,0xffff3330ffff3330,0xffff3f00ffff3f00,0xffff7700ffff7700,0xfffff300fffff300,0xfffff3f0fffff3f0,
0xffffff000000ff00,0xffffff000f0f0f00,0xffffff0033333300,0xffffff00ff55ff00,0xffffff00ffaaff00,0xffffff00ffccff00,0xffffff00fff0ff00,0xffffff00ffff0f00,0xffffff00ffff3300,0xffffff30ffffff30,0xffffffccffccffcc,0xfffffff0ff00ff00,
0xfffffff0fff0fff0,0xfffffff0ffffff00,0xffff0f0000000000,0xffffafaaffffafaa,0xffffffffffff0f00,0xf0f0f0f0f4f4f4f4,0xf0f0f0f0f5f0f5f0,0xf0f0f0f0f5f5f0f0,0xf0f0f4f4f0f0f4f4,0xf0f0fcfcf0f0f0f0,0xf0f4f0f4f0f4f0f4,0xf0fcf0fcf0f0f0f0,
0xf4f0f4f0f4f0f4f0,0xf4f4f0f0f4f4f0f0,0xf4f4f4f4f0f0f0f0,0xf8f8f8f8f0f0f0f0,0xfaf0faf0f0f0f0f0,0xfafaf0f0f0f0f0f0,0xfcf0fcf0f0f0f0f0,0xfcfcf0f0f0f0f0f0,0xfcfcfcfcf4f4f4f4,0xcccccccccfcfcccc,0xccccccccddccddcc,0xccccccccddddcccc,
0xaaaaaaaaaeaeaeae,0xaaaaaaaaafafaaaa,0xaaaaaaaababababa,0xaaaaaeaeaaaaaeae,0xaaaaafafaaaaaaaa,0xaaaaeeeeaaaaaaaa,0xaaeeaaeeaaaaaaaa,0xababababaaaaaaaa,0xacacacacacacacac,0xaeaeaaaaaeaeaaaa,0xaeaeaeaeaaaaaaaa,0xafafa0a0afafa0a0,
0xafafaaaaaaaaaaaa,0xafafafaf8c8c8c8c,0xafafafafaeaeaeae,0xafafafafafaaafaa,0xafafafafafafaaaa,0xd0d0d0d050505050,0xdcdcdcdc50505050,0xdddddddd88888888,0xe0e0e0e0a0a0a0a0,0xeaeaeaeaaaaaaaaa,0xececececa0a0a0a0,0xeeaaeeaaaaaaaaaa,
0xeeeeaaaaaaaaaaaa,0xeeeeeeee44444444,0xeeeeeeeeaeaeaeae,0xefefefefaaaaaaaa,1600080972,56079387983616,0x3000300fffcfffc,0xf0ffff00f0ffff0,0x3333030033333300,0x33330300ffff0f00,0x33330f0033330f00,0x33ff030033ff0300,
0x3f330f00ff33ff00,0x3f330f00ffff0f00,0x3f3f0f003f3f0f00,0x3f3f0f0c3f3f0f0c,0x3fff0f003fff0f00,0x505f0000505f0000,0x5350535053505350,0x55505f5055505f50,0xaaaab8b8aaaab8b8,0xaaaabb00aaaabb00,0x55555f5055555f50,0x5750575057505750,
0x5754575457545754,0x5757444457574444,0x5f545f545f545f54,0x5f555f505f555f50,0x5f5f00005f5f4c4c,0x5f5f00005f5f5050,0x5f5f40405f5f4040,0x5f5f44445f5f4444,0xa000b300a000b300,0xff5fff4cff5fff4c,0x5f5f5f505f5f5f50,0x5fff0f005fff0f00,
0x7777070077770700,0x7f770f007f770f00,0xa0a0afa0a0a0afa0,0xaaa0afa0aaa0afa0,0xaaa8fffcaaa8fffc,0xaaaa0a00aaaaaaaa,0xbbbb0b00bbbb0b00,0xbfbb0f00bfbb0f00,0xeeecfffceeecfffc,0xf3f30300f3f30300,0xf3ff0300f3ff0300,0xffffcccc03030000,
0xff330f00ff330f00,0xff33cf00ff33cf00,0xfff30f00fff30f00,0xfffcfffc03000300,0xffff0300ffff3300,0xffff0700ffff0700,0xffff0f000f0f0f00,0xffff0f000fff0f00,0xffff0f0033330300,0xffff0f003f330f00,0xffff0f00ffff0300,0xffff0f00ffff0f0c,
0xffff0f00ffff3f00,0xffff0f00ffff5f00,0xffff0f00ffffaf00,0xffff0f00ffffcf00,0xffff0f00ffffcfcc,0xffff0f00fffffff0,0xffff0f04ffff0f04,0xffff0f08ffff0f08,0xffff0f0cffff0f00,0xffff0f0cffffffcc,0xffff0fccffff0fcc,0xffff2f00ffff2f00,
0xffff4f44ffff4f44,0xffff8f00ffff8f00,0xffff8f88ffff8f88,0xffffaf00ffff0f00,0xffffcf00ffffff00,0xffffcfc0ffffcfc0,0xffffcfccffff0f00,0xffffcfccffffffcc,0xf0f0f3f0f3f0f3f0,0xf2f0f3f0f2f0f3f0,0xaaaaafa0aaaaafa0,0xaaaafaffaaaaaaaa,
0xaba0aba0aba0aba0,0xaba8aba8aba8aba8,0xafa8afa8afa8afa8,0xafaaafa0afaaafa0,0xafacafacafacafac,0xafafafa0afafafa0,0xdddddddd80808080,0xdfdfdfdf80808080,0xaaaabbb8aaaabbb8,0xa0a0b3b0a0a0b3b0,0x5f5f4f445f5f4f44
]
def signalBank := toC16 signalValues
def primary : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320]
def getSignal (b : Nat) : Nat := get16D signalBank (b - 1)
def unpackState : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => if Nat.beq w 0 then [] else
    getSignal (Nat.mod w 2048) :: unpackState n (Nat.div w 2048)
def rootMask (w : Nat) : List Nat :=
  (List.range 6).filterMap fun i => if tbF w i then primary[i]? else none
def insSorted (w : Nat) : List Nat → List Nat
  | [] => [w]
  | x::xs => if Nat.blt w x then w::x::xs else x::insSorted w xs
def sortedSignals : List Nat → List Nat
  | [] => []
  | w::ws => insSorted w (sortedSignals ws)
def unpackStates (l : List Nat) := l.map fun w =>
  sortedSignals (rootMask w ++ unpackState 10 (Nat.div w 64))
def dirWords : List Nat := [
1862965,13778960,1855490,1847300,13849030,13828100,10108930,1843205,1855555,6122805,13781040,1847365,11173890,13830180,13778952,3993405,1851395,3992885,13647920,1863485,
13303810,1846581,1928485,13779398,1896245,13850070,1862957,1843204,6115330,1928501,6057269,13882310,4025645,13795332,1895733,1862973,1863477,1855554,13779025,3960117,
3960125,1847301,13651984,8588580,6107140,1855491,1851394,3985410,13812166,15908880,1862933,13783510,15979470,13697060,11018280,6041620,3977220,1862956,1859592,1862948,
1863469,13850054,1862949,13828550,13811728,1921026,15978950,13849550,13849026,13779024,13778961,13816262,13849542,3952650,3993397,15876120,13816790,1849380,3944460,8539440,
13849046,13779017,283075,15909318,1912836,13115440,1888258,1982466,3992893,13881798,274885,1928493,1896253,15908945,6041604,8921136,6123309,15946190,13781032,9969700,
3960637,298805,3956745,3952642,6049810,10244098,13783120,15876112,13830213,1843269,13797412,1863468,11440195,1988610,6053905,13812678,10113090,8253245,6109220,1847332,
1859593,3944452,13848584,15946182,3979300,3969030,13849038,15892500,13717958,13713862,13811793,13647888,13779016,10125314,331045,15876104,13832260,1862961,6122797,6156085,
1914916,1880068,11157506,8921124,1859600,10108944,13647912,1879861,1929005,3956744,1859601,13783044,4025653,1921032,13816278,15913414,1855504,8397285,6098950,6090037,
15810600,15925260,11161602,13781008,8921128,1847316,4018178,13783494,13882318,13648326,13778992,15914454,8219965,4058925,13883350,13570115,15979462,8252725,11436035,1847364,
13117480,6074372,13848580,13647953,6049794,11018248,1853442,8924460,1888272,13778968,15400970,15958020,1863453,6074384,4018184,1875972,1871874,13778946,6119432,13778953,
13830148,6037525,8187189,6122789,13828104,13861830,298797,13717508,13681094,15946702,15978958,10113026,13860868,15892934,1871876,13701124,298293,15980510,3940365,1850677,
1862941,13811729,11206658,13779394,1882148,10158084,15945800,13828165,13783056,1912101,1862960,13828546,1961765,13828098,13647880,13717512,4026157,11178050,13649968,6106421,
13781073,1854773,15908881,13830149,281905,15892484,13795782,3960101,15925702,13779918,1855496,4096002,15810568,13783048,13654064,15880670,9109508,9060368,1986562,13828132,
15878200,15876177,1855498,8245250,15779888,1851459,3977021,3952715,13830212,1849445,1857538,11440130,1859589,6123325,3992869,15925252,6082576,3943733,13850062,8552456,
1861672,4025637,9977904,13883334,6037509,13565955,299016,13860869,15781904,1895717,13799428,9109512,13271042,13849558,6076452,1847308,3969026,3944525,8674608,13699108,
6053904,270789,13781168,9109506,13813873,13813808,1862932,8555812,13649960,1880084,1921034,13783506,1879349,15777808,13795344,13812694,13817302,13849028,13812686,3960085,
15749136,1859588,3992876,6040885,13651972,3960108,9969733,10231845,6103045,15894645,335140,1855506,8237060,6123301,11173955,272805,12206082,15829028,4058941,8187709,
1845285,6041685,13832196,13828101,15896580,13828164,3985475,3977285,6115395,6107205,3979365,6109285,3977228,13656565,13779413,3944456,13781105,9060354,15910960,15911025,
3992853,1849348,9076738,13664292,15778246,1921097,1862953,1850668,3985424,6119433,8585232,15876550,15909838,9190700,1847093,3977013,15847878,15892492,1896229,10108936,
331792,1884162,1961781,1928484,6074388,15913430,13713448,1879332,13796294,13778949,13717544,13651970,13651976,1921028,13781000,13647976,2031620,9977923,1850644,8138780,
8220477,15927340,11309058,12206090,6156093,6049875,8219957,11423746,10375170,1861669,9186613,6155573,277225,1989910,2023190,2055430,6098946,298813,9977858,1921091,
8539432,1847333,13648341,1912100,13829574,6139908,1912840,13811720,15958982,9060360,8921205,13666340,13861829,15946186,4009261,13832646,9979944,13713869,13828547,1867778,
13861318,13882326,3940357,15910342,8923331,1861078,13303812,13717520,13779414,1851458,6086672,1916930,1896213,6090549,1896237,15876116,1928997,8924469,13783112,6037508,
3940356,15745072,4058413,13680688,13647984,1862924,13780997,15814660,13862917,1846572,13680656,13664272,1862867,1857666,6117506,1847397,8154429,8924452,3973125,12222470,
3979308,15368210,9973764,8536515,3946532,15958085,14303250,6043684,3976501,15908944,3975205,6105125,15960101,13830181,13781041,11173891,9190709,4058421,1851197,13783121,
10375235,10108994,6107156,6103044,3985418,6115346,11051048,6249750,15819245,6049808,15909333,3989513,6119441,15908888,13254658,281909,6041616,331061,15960100,1861673,
15960165,15945736,13830245,13115408,10108995,9969668,8239140,3993373,6122773,6041669,15894564,15878192,15927332,3952707,9076803,13863013,1888323,13862948,13781104,11177986,
13717956,13751238,1854741,1843237,4025613,1862925,11206664,6049802,6115336,11083784,13784006,13779405,8924306,8921144,6066182,11034632,6076533,9190712,8923526,3968309,
1945381,15843782,15777832,15925256,13781072,8457508,13812693,15876565,13647952,13781187,13656533,9979952,13715586,15847428,15912964,1910821,1908741,13828558,6037520,13778965,
13882306,6053896,6053897,8921137,13303811,13647921,13797445,1888022,13850664,13862949,13848648,9981954,13254672,13828117,274434,1883445,10125316,13718478,13784014,13713901,
13570050,4014082,4152590,10112270,15400962,8154421,13850566,13680753,1961269,13849054,13811785,13115432,9109514,298277,3992877,13850050,1855508,1888337,9111592,9076752,
13781096,6037524,1843220,13681606,9109510,13812674,6225922,15876558,1884177,13795349,8978468,8929328,1900549,1895716,1843208,10240067,1858834,11018313,6118662,13115473,
8146970,8924972,3940421,15910358,15876169,15280168,15247408,6109301,15892561,12101668,12085288,6053969,3956809,13117488,11020328,9971748,283074,10236005,10108931,3991593,
11284585,15908953,15958021,13848592,6121521,13381745,13383728,11316533,11286568,10237988,1862053,1862833,1862313,10113091,1847302,13834340,15945801,3985474,3977284,15913041,
6115394,6107204,10375234,8183824,3973124,1855494,3981314,6111234,10371074,1849508,1850613,1850028,3977222,8922613,8922093,8921573,13830308,8179728,10112278,14303248,
15960228,3952648,8212488,10112798,12206088,3969028,6098948,12222468,3984693,10111043,10377218,8663525,3985414,13779931,13779411,8171536,15892496,8204296,13830798,13830278,
9060419,9326594,8801585,11190274,10110978,13722085,8921193,9187133,13714413,15960068,8921201,13781658,13781138,13723125,15910928,335660,6121603,13381648,6117378,6109188,
15245328,3991683,11284488,3987458,3979268,12083208,15278088,1861763,10235908,1862283,1862803,8537035,8537555,1914981,1912901,1882213,3944517,13860933,1880133,1878406,
10002886,1879316,1883412,1928461,1883436,6107144,13781650,1859609,1882229,8424748,13150866,13117456,6148098,15909830,1863460,3948555,11423811,6074449,11157512,15368202,
11018699,13830790,13303814,9076742,8924472,10005126,9971716,1882067,6075347,6042067,1871669,6098229,4099349,1903925,1871157,1847304,4100162,3952646,15811021,15818760,
1863452,15810632,10112790,13860870,13781136,15909845,13814448,9112868,13812701,13656080,10112262,13781122,13795397,9977969,13828102,13778962,10127396,8949526,9979906,1890261,
6083541,13861827,9077701,1874596,13304262,8921572,10109382,3948546,13815824,13830598,9970118,13697478,1867781,13861838,13850628,6070288,13258754,15913422,1878053,1875973,
3940360,8921125,13882308,1851408,3948547,13815888,8553414,9183269,11157507,13813206,15909326,13812182,13815816,15777841,1920262,6119878,6087638,6053968,13815889,1860558,
3989958,1843268,15814728,13652048,15880272,13830165,1845252,10233892,13799492,13799504,1855492,1851397,1887541,1879869,3993365,1896221,3993381,1846589,13849027,1883957,
9342261,4009988,13795396,1880132,6070276,1888322,1921090,1850101,13639716,13797540,6066180,1937412,12255236,1904644,281901,13830806,15894572,15878184,1986626,15212584,
8138764,3993389,298789,9187376,8138772,3944468,8854828,15913032,6041612,8588588,13862916,13438978,9109571,13813776,13148176,4018243,6074437,3960109,298285,13797477,
13781097,6076517,13689845,1847306,6107160,11020324,13849538,8925188,8921157,8953892,9187364,13697093,3985432,1855500,6115352,1851409,15892548,3993388,4025644,15401026,
1843206,13307970,3973132,1867780,15876168,1908740,6103060,1845284,8925232,13307906,8925220,2002709,13656072,13778950,13815812,10178568,3956753,13813190,9207857,13680689,
1851403,9109515,13816786,13652004,8412472,13729829,1998850,13127696,13697029,13797397,9076740,8945700,8921104,13647977,1871888,11206660,1884176,6070292,1851440
]
def dirDecode (x : Nat) : KwD :=
  let p := Nat.mod x 64
  let n := Nat.mod (Nat.div x 64) 64
  let q := Nat.mod (Nat.div x 4096) 64
  let m := Nat.div x 262144
  (p,n,n,q,m,p)
def directions : List KwD := dirWords.map dirDecode
def proofTabs : Tabs := ([],directions,[[]],[2,3,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,36,37,40,41,44,45,48,49,53,56,57,61],[0,1,7,15,23,31,32,33,34,35,38,39,42,43,46,47,50,51,52,54,55,58,59,60,62,63])
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proofTabsOK : TabsP true rootIDs rawTarget proofTabs := mkTabsP (by simp [proofTabs, Tabs.cuts]) (by decide +kernel)
def PM : List Nat := [
4,8,16,32,64,256,512,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,
33554432,67108864,134217728,268435456,536870912,1073741824,68719476736,137438953472,1099511627776,2199023255552,17592186044416,35184372088832,281474976710656,562949953421312,9007199254740992,72057594037927936,144115188075855872,2305843009213693952
]
def QM : List Nat := [
1,2,128,32768,8388608,2147483648,4294967296,8589934592,17179869184,34359738368,274877906944,549755813888,4398046511104,8796093022208,70368744177664,140737488355328,1125899906842624,2251799813685248,4503599627370496,18014398509481984,
36028797018963968,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904,9223372036854775808
]
def cutsF := toC16 proofTabs.cuts
def kwsF := toC16 proofTabs.kws
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem conf : DagCfg true rootIDs rawTarget ess proofTabs 0 979 67108863 38 26 67108864 0x4000001000000400_0001000000400000_1000000400000100_0000400000100000_0400000100000040_0000100000040000_0100000040000010_0000040000010000_0040000010000004_0000010000004000_0010000004000001_0000004000001000_0004000001000000_4000001000000400_0001000000400000_1 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff PM QM cutsF kwsF := mkDagCfg baseGood proofTabsOK (by decide +kernel)
def d2 : List (List Nat) := []
theorem l2 : LevelN true rawTarget 2 d2 := LevelN_nil true rawTarget 2
def x2 := toC16 d2
theorem n2 : 0 = d2.length := rfl
def psa3_0 : List Nat := [
1639844256
]
def dsa3_0 := unpackStates psa3_0
def paa3_0 : List Nat := [
]
def wsza3_0 : List Nat := [
]
def wsa3_0 := unpackWords wsza3_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa3_0 : LevelN true rawTarget 3 dsa3_0 := levelStep_fast (nx := x2) (decHints (toC16 paa3_0) 0 wsa3_0) conf l2 n2 rfl (by decide +kernel)
def d3 := dsa3_0
theorem l3 : LevelN true rawTarget 3 d3 := lsa3_0
def x3 := toC16 d3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem n3 : 1 = d3.length := by decide +kernel
def psa4_0 : List Nat := [
60131124706,38119421282,1615607714,246547238,29384358,4030202946,1990342,1615647238,246679974,3541410,3672482,29231532,120550,18666982,54758,
3776762438,1728262,226292933510,1728326,4028644168
]
def dsa4_0 := unpackStates psa4_0
def paa4_0 : List Nat := [
5,33,18,27,396,156,979,42,392,234
]
def wsza4_0 : List Nat := [
0x872df5452d3df45433e20df3900200e1290df11960020e0200118800776
]
def wsa4_0 := unpackWords wsza4_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa4_0 : LevelN true rawTarget 4 dsa4_0 := levelStep_fast (nx := x3) (decHints (toC16 paa4_0) 41 wsa4_0) conf l3 n3 rfl (by decide +kernel)
def d4 := dsa4_0
theorem l4 : LevelN true rawTarget 4 d4 := lsa4_0
def x4 := toC16 d4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem n4 : 20 = d4.length := by decide +kernel
def psa5_0 : List Nat := [
5095502,11145351,1446023,539755845,1075316038,3759670598,4982094,1443143,11273543,3540307,540411203,542508357,1494471,11324871,539767557,
3759682310,4982438,1818759,18839,1722759,280967,1853831,1074150818,4028760710,4981414,114903,4028760518,4981222,1612981731,1612195299,
1612195298,3490457027,1577190,1708231,7082214,2372967,1586535,1586534,1717575,114983,1989198,1447206,4028761290,4981994,2952922338,
51002868962,4056286424,1445795,108007331,169138,169202,4028760582,4981286,4295107312,9664069986,17432934,7516324194,72746140002,3539299,540410209,
14942566,403302,141158,4466534,10087,8005477,272229,11282277,4597606,115047,115111,115175,446054,52839,537265572,
1574310,538445220,3759670692,564004260,537003428,540018084,564135332,21890467,1705351,20317575,5637541,24511909,33949093,538576261,3759801733,
34211237,56103273861,263589,20448678,7079334,2382695,285541,115239,405030,142886,4468262,11815,4599334,115303,115367,
115431,115495,115559,566182,4994990,538534,1849254,2952921314,37849530594,1099825378,38666482,30933234,37224682,108265702,10763108578,
1099432162,1101267170,11141350,1442022,27001062,24248550,108396774,18481382
]
def dsa5_0 := unpackStates psa5_0
def paa5_0 : List Nat := [
0,5,4,14,2,23,7,1,18,33,42,3,48,16,169,57,208,59,20,151,
234,146,12,27,115,26,46,387,388,132,6,465,95,223,246,623,993,624,430,21
]
def wsza5_0 : List Nat := [
0xb4c84c0e5b0b3b5b5b3b8c4c0e5b0020204433201e3203310e811811e8118818,0xcb0df808202000e8208809b202000e9b209b9b10e3b113b8c3b3b0e183b3b5b5,0x5511cd3df5155153b3b1b1b4b84b0e1b002020440e0ab202000eab20abab2020,0x3dfa14a4a644661c60c082020080820201e8200810408820882005c0b0401181,0xe51181511e59c15110ea140ea9d3df4a7720771180e1dd3df510e5db11aa118d,0x40e6b0b0b205c000b40e06b0b0b550b2b0e5fd3df2b5bc0ac022e0556b3d3df3,0x1a4a11a4a420140df0bc0ac02080e040e0556b4d3df1e52b0e59c153356b6b0b,0x33bbbb9bb99339933bbbb9bb9911816c172df16c16c7b1a1aa1a1bf0df334420,
0xaa1aa4a47711771e17711777b7b17b11332033207177272df7b3df10b1df3399,0x2074207411772174_77117721740e7400e674cccc7b7b77440df7b118111e50e1,0x332034202c4042020340420204_4204420342034993_329343300e63474770420,0xb1b2b22b02b022b2b4b1b2b2b0b51b2b52b240202e6740dfeb34eb0e63420332,0x2030e4205c00b00420340023c3c020e023c200411202122b02021b2b4b2b4b1,0x420200420200420208b3df0042020040420204_40420200e0b0e4612b3c0b0e42,0xc203320339933291e300e6332033009b3df020205c0df1b4b0b6b4b41b4b2c40,0xfbfb5d3dfdb5db190dfed3df6541b5db4b6442033992033203_320332033202c2,
0xe1647c60c61c3369330e963369330e961b1b55fbfb4bcb4b1ecb5fb1b5db4bcb,0x8b4ab3df8bc40df47c60c61c47c60c61c33eb648b68b8b68b8b7711667761770,0x33eb633eb6330c11df3306330633066
]
def wsa5_0 := unpackWords wsza5_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa5_0 : LevelN true rawTarget 5 dsa5_0 := levelStep_fast (nx := x4) (decHints (toC16 paa5_0) 874 wsa5_0) conf l4 n4 rfl (by decide +kernel)
def psa5_1 : List Nat := [
108527846,108658918,38797542,1075445958,3759800518,24903910,11272422,108789990,108921062,3539186,540410082,4718834,541589730,48496882,4029546698,
4032823506,105644274,4027318482,542507236,1102971108,3592242,540463138,155250,24182,3694194,53366,315494,1986522,154546,15057830,
115702,568294,11145638,1446310,109318566,4723122,1445670,16125734,31199014,115766,53494,315622,28181671,1079116962,4027057286,
541990,48645414,542054,48776550,542118,49038758,568614,3776709414,566231846,28181287,237110062,237241126,38929190,13108006,38011686,
5243686,21758758,31327014,1442598,9962278,106431270,1075446534,3759801094,11272998,525094,48890662,3785491206,1835814,5112614,28181286,
3539762,540410658,542507812,1495334,11325734,1448998,18488358,3759813574,1456678,1450790,1451622,115958,53622,315750,24238,
810662,116022,116086,116142,3028394,6305202,800178,8271282,4028763590,4984294,2246310,2639510,2236774,2629974,6824294,
8566,1974614,1450342,3023206,270694,116214,53686,315814,116278,53750,2150898,4057072710,7516324962,14943334,5375082,
30934118,48366670,1967182,4057203782,4032824390,4027712582,4027319366,4027057222
]
def dsa5_1 := unpackStates psa5_1
def paa5_1 : List Nat := [
1,23,2,5,4,7,0,16,42,48,14,3,57,115,27,18,68,151,46,41,
199,26,207,59,51,63,324,58,287,71,6,61,70,389,231,466,467,221,20,468,
87,320,91,33,22,72,146,153,325,628,235,390,984,21
]
def wsza5_1 : List Nat := [
0x60e5f50df454552422d6522dbdb56baa6b2a0df1ddb1d0daafca90dffc5aaab5,0x6460e500653d2c2aab2cab0e5aaab53d42a6460e5aa654b4b4455225e3df6544,0x9c9c8cfb8c8c2fbfb2fbfbebeb242df52ebdb26e0df54b4206460e500654b420,0x655252252e253b7b4bcb0df64654d4d2200272df01e23320e0650bb003c9c32,0xe38bb882bbbb2bbbb4b42055bb3df50055006500550053000e354b4206460e50,0x40068b8b4aaab8b8b2caa68b8b4aa68b8b40b17912b1b0b0b9772e00c0053001,0xb90e20e322880e237b3b3b7b3b3b007b3b7b3b4b4342df6b0df3c2e056b3e9b6,0x17b91b01b93b17b912b1b9513c91b01b9512912b1b0e911791b01b90b17912b1,
0x10e090b17112b372dfcb3df3d3df14d3df0b8c0df313b0b10d0df77912b1b93b,0xdf1b90b17414c643171090b17112b0b17912b1b9117112bcb10b17112bcb1317,0x17912b1b94411776062e47760b64742df40b47472d640b17912b1b90b1791db3,0x3e1cb6d3dfcb10b0b11cb711cb19911771b01b2e9771b0b1b90b1795d15d2b0b,0x64aaab2caa60e411776a640b17414c64eb3df6d66d60e4117760640b17414c64,0x17d3df1310c3df112bfb3df470eac5c5caa64180dfab0dfaa649b9b62e47760b,0x5b403007c7c530df035b6c6b6c6c6b6b3c3df6c6b2c3df0b17112b1e0331c3df,0x1e30e00e34b331e10e3883828825b5b7c7c005b5b00ad3ebeb00bc5b5bbc0063,
0x40d177a40b17414c004b42056b1e0644c3dfcc00cccc7d7d1e0551e04e0df200,0xc33009d005303c0e0db1e39d8321e825c3df5b005b1c8d1c001c1c8d1c5c5c4,0xecec0e20e322880e23382833828830dc0330dc0033000c0c7b03b003b1e00c00,0xe20e322880e238833bc86c3df81e28830e82233838838dcec3302
]
def wsa5_1 := unpackWords wsza5_1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa5_1 : LevelN true rawTarget 5 dsa5_1 := levelStep_fast (nx := x4) (decHints (toC16 paa5_1) 860 wsa5_1) conf l4 n4 rfl (by decide +kernel)
def psa5_2 : List Nat := [
4028630090,116334,116398,155366,24295,116462,116526,5034510,2623886,238684582,18614702,1706382,2478,1968526,238815654,
6293926,1182118,788902,526758,1837478,2099626,555536974,1981142,3029734,4078310,24374,286502,116726,2952922374,7516325138,
1443079,14943510,5375258,30934294,37225742,116775,116839,116903,10472915042,1102053474,11141222,1441894,4027973702,27000934,24248422,
18481254,38797414,1075445830,3759800390,24903782,11272294,3539058,540409954,3670130,4030201938,6177685602,540541026,102629490,102760562,1617428578,
35520626,1617035346,16917856338,22819111010,2954887266,103284850,542507108,4302962800,565444712,4326031464,1450598,1459046,3592882,540463778,1449638,
116982,1844135,226291360654,533414,1844134,54070,316198,572582,1847783,1984214,3032806,572646,24265446,11143334,1444006,
11274406,3672242,1617430690,1464038,1464102,1446630,3674866,1464166,18934,4737522,2116082,11146150,1446822,572967,11155238,
1455910,1445222,117046,276519,14390,276518,311015,117111,1451046,1558950,1443366,1075447302,3759801862,11273766,3540530,
540411426,542508580,3551026,540421922,542519076,1495910,11326310,1447782
]
def dsa5_2 := unpackStates psa5_2
def paa5_2 : List Nat := [
5,14,1,4,2,0,33,23,18,42,7,48,46,27,21,115,57,58,156,59,
6,223,235,68,51,256,257,53,3,146,393,321,16,988,325,144,87,469,998,985,
986,131,391,994,253,390,629,995,34,95,993,363,12,153,250,630,631,996,633,634,
31,22,20
]
def wsza5_2 : List Nat := [
0xcc11a619b0e1dba74774b00e7008074b8c3df902e9bf0df0907c3df9bc9eb1df,0x778074b00e70074b800dc5e0881c75c774b2b71b774b11a65c9b0e1ac1df6611,0x4b09fcfc990080909900e7008074b3300e30080310f0ec7372df7c0077006c70,0x7001e78dcbd3df775d3df00e7008020b00e7008027a0df4b4b770b0b1e07c77c,0xb0d00cab01eab080ab172dffbeb0b0b770b0b1e05b25b0b770b0b1e074b5b0b7,0xdf4334d333d0e3002d070333d0e3002d020a1da1d00bbbb9c3dfbb4bb0094bbb,0x2b221b2b2b1b1e211a65c9b44220022a009b44116611a669b44339c0dfa434e0,0x16644113611664411661e53b3b45443a420f35113511351108c48c008c422002,
0x1664411740df6111e6113611664411361_16644cc411881df469c611664411361,0xd3115361166441136_885544004d305500306d0e5450045d4430116644db1db61,0x2200448d3df4229409c0220044223085421e06c32253022004422302c5411e67,0x42230e02244301e21e022cb0220044223085421e0dd3df322530220044db2db0,0xd3b11421df0e611cb63b3b0c0c223b3b22cb0e255f80df5223b3b223a4422004,0x2bdbd22cbac3df8cb0df00adad35300c3b2230f0e022cb08d3b119d0e611cb68,0xeb7bdd7b7beb7b7bbc1e7b872dfebebfbddafbacd3c3caa3cfbfba3cbc3df3b2,0xbfd0b2bedeca1c15b1e2113585421e06c32253022004422301e135114435cd7b,
0x5b5b2b2b4c8b8b4c1b1bacac0ded7d0b0e3df8b5b0b1e2b8b8b2b1b5b9dac0e1,0x5b1e0220022009c06f0df18b8b45b660e4fd0b686b42006b0220022006b42200,0x511351135223522352c541353511351135111e6354b0dfbb0df8b8b45b00440b,0x1350c00f227b1df000f02200220044223022006b4220011352200443_51166443,0x6b6b4c6b6b4c1b1b7d3df8b531df6b1b6b6bf71df1e21e135113511352e1351e,0x859b232351e2352c59b13135881e531c356d51c0e5690df5d351e13511351135,0x1e1352c59b131351e1358535358542353_52235853235
]
def wsa5_2 := unpackWords wsza5_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa5_2 : LevelN true rawTarget 5 dsa5_2 := levelStep_fast (nx := x4) (decHints (toC16 paa5_2) 1048 wsa5_2) conf l4 n4 rfl (by decide +kernel)
def psa5_3 : List Nat := [
3676018,1455846,3684082,3759813638,1457190,1451686,1449062,3677298,1464230,1444451,110889571,117223,52903,117287,1464293,
574215,5123815,1447111,574311,117367,48498595,5126435,546083,5125283,546147,5123555,28192227,9972195,535011,1845731,
117415,117479,574599,11144263,111021127,1444935,11154247,1454919,117519,1714439,1718599,1710343,1722503,117607,117671,
1706503,117735,117783,54295,5479,28972359,54375,117863,54247,117927,54439,117991,118055,118119,118183,
118247,1704647,111542983,743,28967623,18088647,1966791,118311,118375,118439,118503,118567,118631,13223,118695,
118759,118823,118887,11879,118951,119015,52967,119079,1708807,20321031,1755847,54183,119143,119207,119271,
53415,119335,9063,53031,53095,18983,11273031,525127,49152839,1835847,5112647,28181319,111149191,534215,1844935,
52775,12199,119399,119463,11326663,119527,5543,119591,542727,1853447,542791,1853511,53159,53223,1705683,
20317907,1779,24774355,12977891,19269347,538576579,41607759555,263907
]
def dsa5_3 := unpackStates psa5_3
def paa5_3 : List Nat := [
0,14,4,2,3,1,26,71,18,95,146,33,22,27,5,7,51,394,37,470,
62,46,16,11,165,164,30,61,29,80,91,154,471,23,6
]
def wsza5_3 : List Nat := [
0x1ab7b4b0b1120553b3b3320110b0b332011201e120881e02420552011201e520,0xf5c0df6c4393344b3b33bbed0df1120112011761120110e2b1ab7b4b0b110e2b,0x176cbcb1b1b5b1b5b1b112044002020e0730df4302031b0e14b0b33bb7c3e80d,0x441120441120e04044302011201120a031202011201124e02020dbdb0020201,0x20112080e0302090403020803b0302090403020cc3df04030201120112044112,0x1120031120112011_201120112011206b6b2011208b8b20552011209040302011,0x1df30b750df7b11080df230df6b6b201120eb0403020904030201_12011201120,0x1201120112011201_120201120a0112020112011201_12011201120110b0b0e388,
0xc2c1c1120110cfb0cfb1120904030201120_9040302011761176_1120a01120201,0x3020904030208800_332020115b1b5b1b114c3c4c3c1176117611761176112c1,0x2020112011201120_80312020112038b2024e0202090440020208_800332020994,0x33767649b3676a0e0332020403020a0312020a0312020eb01120aa0033202011,0x2088003320205520_55205c5c205520552090403020a63176761176dc3df69b9b,0x80352020803520
]
def wsa5_3 := unpackWords wsza5_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa5_3 : LevelN true rawTarget 5 dsa5_3 := levelStep_fast (nx := x4) (decHints (toC16 paa5_3) 725 wsa5_3) conf l4 n4 rfl (by decide +kernel)
def psa5_4 : List Nat := [
50734565059,119667,16143779,54579,13292835,16537059,54643,10802531,1967891,12846883,3016483,13371171,4721955,808995,119731,
6424851,30279971,26872083,111416163,1446755,111283107,1444771,1464485,311973,558762721,538577605,41607760581,264933,50734566085,540412641,
312037,6426453,46272357,26873685,6033265,538597,1075850981,1464550,119798,1456550,543014,1853734,19062,281190,1854054,
9971494,534310,1845030,3548978,540419874,542517028,543078,1853798,576550,1561638,546342,13110694,5246374,1445286,9964966,
527782,1838502,5115302,119926,119990,11154726,1455398,4732210,1464614,1449574,6823078,7350,1973398,1449126,3021990,
38804646,269478,120054,54710,316838,1464678,120118,1464742,11143398,1444070,18483430,11274470,4720882,120182,24265510,
1728014,1450022,4726834,24438,286566,120246,1459110,839026,1451110,4727922,576934,10881626,120286,1989646,1981262,
120350,1448422,5260326,541734
]
def dsa5_4 := unpackStates psa5_4
def paa5_4 : List Nat := [
1,0,4,2,57,14,5,132,3,48,59,58,18,27,42,87,46,144,22,51,
188,395,26,21,143,6,23,71,81,29,80,68,156,69,230,391,16,7,24,20
]
def wsza5_4 : List Nat := [
0x64b520df1b100212100215521003c2c3c2c00211c1c0cbb00211b137d1df2121,0x554ccb554ccb0021002188002100_212121002121218b7b8b7b212100660e33b3,0x21211b9b21211b9b21211b9b21211b121211b121210021db8553321db8553321,0xdb800332100211b12121880021a11df5c862df101df21211bec3df3021211b9b,0x71df4e044aa5b5b94943b0dfa5b49477211e077210e3fc3df83833833ac39ceb,0x948a34941b0d3df21211b13021210021ab4379494779477941b4eb090941b0bd,0xaa3394948a34948a34948a31218a34948a3afba55948a31218a3494ab4aa3394,0xe08b08b7b5e021006600664b65e0552155210021772_177215e088aafbafbaab4,
0xbc5b2b77213e021ab1372121770cbb7721772155211e055211b0beb8e01b0b32,0xf0b0be62df0e0b2bbb2b2b0b0bd62df2b0e0bb50df6c6c2155216b6b0e2b1e6b,0x215521360df9c1df7c7c00cccb332177210b0b1d3df3c0df30b0b7b0b0b5e3d,0x6c81df6e3df5c633b633b333b663b3b04b64b004b0e602b005b2b2b5b8a34940,0x839434839434215504b64b004b1e63b1b63b68c8c3b3b
]
def wsa5_4 := unpackWords wsza5_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa5_4 : LevelN true rawTarget 5 dsa5_4 := levelStep_fast (nx := x4) (decHints (toC16 paa5_4) 595 wsa5_4) conf l4 n4 rfl (by decide +kernel)
def d5 := ((dsa5_0 ++ dsa5_1) ++ (dsa5_2 ++ (dsa5_3 ++ dsa5_4)))
theorem l5 : LevelN true rawTarget 5 d5 := (LevelN_append (LevelN_append lsa5_0 lsa5_1) (LevelN_append lsa5_2 (LevelN_append lsa5_3 lsa5_4)))
def x5 := toC16 d5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem n5 : 621 = d5.length := by decide +kernel
def psa6_0 : List Nat := [
1460903,2247406,1076105510,2232622,1446183,10883358,18353118,14158799,1077021639,1444839,427742,34527,73183,1611009202,1445031,
3673267,6425755,6032539,73247,1314967,7737495,921751,1052823,659599,397470,9179294,135326,4295102618,10227870,70783127,
70914191,4255,71045263,266383,71176343,1183895,790679,8261783,528535,73311,1447847,16863,1196503,803287,8274391,
1708495,10359247,1446375,1515175,3409239,540280135,1312087,538182983,918871,537789767,1049943,537920839,656719,537527629,394590,
537265486,1574238,538445134,132446,537003342,3147102,540017998,34604375,571475271,3278159,1375,10749263,1705295,263503,30016855,
566887751,1181015,538051911,787799,537658695,525655,1836375,1074005319,3758359879,34847,296975,34911,297039,1077562119,13087,
275215,1192727,537367,1848087,3758371591,34999,297127,662375,400246,14687094,138102,4463478,12196726,28711798,7031,
1448807,269159,3677043,30153590,4594550,73463,73527,73591,73655,539751,1850471,657063,537527973,2885287,394934,
537265830,1574582,538445478,132790,537003686,3147446,540018342,24643254
]
def dsa6_0 := unpackStates psa6_0
def paa6_0 : List Nat := [
0,1,4,18,2,3,5,7,14,119,53,50,6,131,183,128,21,170,16,129,
8,11,31,24,33,110,98,143,95,169,364,26,23,204,421,1436,1474,70,186,63,
543,32,990,61,983,984,1403,545,982,1462,397,187,1514,44,1365,1364,1426,1530,28,9,
13,20
]
def wsza6_0 : List Nat := [
0x41661411dc4df1e17611b40e121e0105165df0449e5df044b55df4008f5df40e,0x800f8abdbabdb9b1b9b1b445141141e1767b1b1454454411454544767b1b4461,0x4418b58b118b8b231df8b118b8bbcbc1454114576447b1b882e48abdb1b9b440,0xf088b95df0880db0db441b9b9b1b3350051e05522e0442b0502b2b00202b2b00,0x12df14b74b110e4bd12df0b7114b4b4c12df290df0b61df54004885520e0d85d,0x117721b443b0b50b3b3b0b0b4b0b3b3b0b0b40b10bab0b110b0b4b0b110b0b4e,0x20e0b85df088d95df0885eb01b01b1e4cccc9f2df41120f28f2df7f2df010f22,0x5050caf2df4116c6c20e011c0dfcd5df0156c01b444a1df360dfebeb0488ebeb,
0x11200190e011002b0502b2b00202b2b00100c0114020110050c44150c5114511,0x3e1201090e011001120115d3df01091e011001120114d3df01091e011ce3df00,0x10cb2a11001ea127c2110e2bb07c7c2112212dc2110e2bb0dc112290e1201010,0x1100110cb20110015ba5b110e5ba115b390df440dfa110e5b0ea10a01100aa1,0x1090110020200100_1090110020110010_9011002001004010_901100201100109,0x911002020110010a0110020110010a0110020110010900_1002020975df0112b0,0x40df5050404404010ab0119b0201190091e09ec24e0aa1100202011285df1e09,0x20111e09911002020110010a0110020110010901_1002011001121e0188c011e,
0x1e080505040440401c050402001c001c050402001c00a75df005040e0aa11002,0x55cd3df051e0335e3df00331df630dffbfb04fbfb21e0fb05050404404004882,0x2c0df0fc0e030033200350e0330e0320200355dd3df05fc2e037e3df00332003,0xe0330e03202033bd3df03052e0300332033ad3df03051e0330e032020330350,0x7332200502020330_0440050e32030303346a1df330320203051e03003320305,0xbb02e23c21d23c52c52e22c0d2bb02e232722322022bb00e723223272330e2bb,0x9d3df23300cb2603001e63060330066330cb2633001e63c22d23c2c2c52e2032,0x3050330020330030_500300230cb20030030503300330cb2033003060030066,
0x6040305033002020_0300305033002033_0030503300200300_30500300202003,0x3060030020203d0300306033002033_0030500300202003_0030503300200300_3d,0x6e0550300202020031e0553300202033003_0600300202003003_0603300203300,0x3e01d254d020e04b5df00330e051e0205bf2df20385df1e03350051e05022df2,0x2020033b0503b3b7d020331e05d1e0202d254d0209b5df006d00330050e05d,0x20e08d4b0df08d6b09006b00202006b6b3006b0906b6b00206b6b003b0507d3b,0xe03350051e05ec22e0306033002033003_0500300202000e30030503300203300,0xcc5df050400331e01e3df1e0202e3df254c020e06d1e0330e051e0205b50df22,
0x2a64df422014154100a14df0130412020e09c012d5df059d1e01120e0485df01,0x26cf4df01805df0640e15df40acac023a4df2ac27429a4df421107e44df21274,0x540401e120255df01355df0ad409f5df401120c25df01e25df05404011664411,0xc0105222df09d1e01123e01050404cd400ed4001120dd010540e01120cd01bd0,0x150401120726df010540401120ed010540401121e010504bd40e030412020119,0x4cbf5df4011201a5df010ad40e01120118c015040112011dd010540e011208c0,0x5c5df1e09c0e082e04ccf5dfab05a0df0e0204c5df1e0db5df0e080e06a0df0,0x50df001042020140e0455e04df0500f24df0020141155d04df15140e015e0202,
0x70e2177c54df272422c64df422014724df8118524df80e5824df1404c034df1,0xdf2255e94df2527baa4df7b232410200e70e2177d54df27564df1e2d64df7211,0x225c5c7b7b0100e2b94df2255f94df250a4df22ba4df5255c7b25c0d00e2394,0x260e0166705df06515df1e0425df6011664411260e0166605df060400325df4,0xb45df05c45df00ef5df501e121e0155a45df050fddf5dffd030411e63e3df211,0x1121e0155d45df050440301b12121e0155
]
def wsa6_0 := unpackWords wsza6_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_0 : LevelN true rawTarget 6 dsa6_0 := levelStep_fast (nx := x5) (decHints (toC16 paa6_0) 2150 wsa6_0) conf l5 n5 rfl (by decide +kernel)
def psa6_1 : List Nat := [
561514150,21890739,558761635,1705623,20317847,1719,24774295,9963175,19269287,538576519,41607759495,263847,50734564999,525991,1836711,
3540659,540411555,5637813,542508709,20448950,557319846,35063,10389735,73719,1720919,17015,538591815,279143,35127,297255,
539815,1850535,35191,13404519,1074150630,539879,16137511,539943,549479,148150,6174163622,17079,3031719,35255,13273511,
1515559,1449191,428534,35319,35383,11962919,1515623,2889717,1447911,5642229,73911,73975,1457511,540007,549735,
8783911,8783923,1082525731,2885671,1074137126,1073874982,1077676067,1116866595,13109287,5244967,1443879,9963559,526375,1837095,5113895,
3672115,409018,540071,1515815,35447,13011559,74103,549799,549863,16530919,540135,35511,12880551,35575,10783463,
11010742,270926514,8127155,805962406,269091494,656039,537526949,11797159,2884263,44171943,19923623,17040039,268829362,393910,537264806,
1074135718,44303030,9175734,7865014,1573558,538444454,14680758,18350774,20054710,270664358,2228903,271057558,2622103,17302183,57982190258,
131766,4026663574,6174147238,537002662,1073873574,7516324530,4295099058,17957558
]
def dsa6_1 := unpackStates psa6_1
def paa6_1 : List Nat := [
0,1,2,4,3,5,14,7,26,55,22,9,18,28,32,76,51,11,8,71,
81,12,21,16,29,30,84,181,166,1484,65,91,25,54,23,6,1490,95,1462,1288,
44,61,1474,1412,1426,246,94,140,194,41,70,1359,1358,1390,1515,1392,1483,1447,1485,1536,
1517,1489,1467,1518,1519,1491,1538,1539,1540,1520,1541,165,1106,1455,1320,1290,80,104,201,63,
1001,307,45,1002,1274,20
]
def wsza6_1 : List Nat := [
0x213030e0cd019c04bd1e01130e0ad012c0402001b0213031e01449d048d0040,0x402001130e0ed0144dd040200ac0402030385df006a5df0044ac5df0402001b,0xfc5df0402001130ed2e01ad00e4020800f201131e0144fd0402001131e01442c,0x14420f0410f1e01b1b00223030bc009b5df00440d5df04ce5df1e01131e0144,0x1b0213031e014460f0450f1e01b0213031e01449c0440f1e01b0213030e030f,0x1b021303030f2e01cd00e40e0870f401130ab5df2e01f65df00e40208106df2,0x20f0e060f1e0104a0f009d40090f4001130dd0e0fd1e010402d45df20080f20,0xf0e050f1e01bd044a0f044008d990df00b0fd61df001131e014402001b021303,
0xb0213030e070f014490f04b0f00401130e000f014480f0402201b020e1303010,0x32e08a5df0040201130e01101444d5df040200ac01131e0140201131e0140201,0x1b0213030e0110140e01b1b00223030e0bc1e040e01130e011014020ac04020,0x304b5df0e06040208606df26e03033e049c001f5df1e0c0f0e033e042c0e02b0,0xed5df0fb3c0e0113001440420e0431df0e0223030bc0e06040e08706df404020,0x823b75b2a90df3b5b4b4b3b78b8bd0f8b4b4b6c44df4b728b24b11303001fbfb,0x5df80e428289b9b8b889b445d5df8428286ba24c4b3b4b3b88e0f83b3b63b6b2,0xf2a11552211350155cc0520204e30df288b1e868428f06df289b9b8b1e89bb6,
0x115ba5baa1fbfbdd5dfafb20ea113001440420e01155225b15b5a15501fa52af,0xb0c7b2b7b2b20b1111fdb11fdbdb1447d5dfdb43c0edb113001446d5df0420e0,0x5c0b5c0b00b0b0060b66bdc6b0c7b2b7b2b20b665c660b5c0b00b0b00b66b0c6,0xecebecebeb14eb7b0eeb1130014020e01130e0f014020e01107d0f3173232366,0x60dc00c222b0b7b0b30f24df221f20322df0e632e0fc0600c00c222b0b7b0b11,0x1130fc01dc0201130db5df0140203040f0411df2422df21f0e632e00d066fc06,0x30e0c95df0e06042008806df206630e01d060420826633e06e40df402022020,0x90020044004c2314df0e0649009940990049_40300922e0493c0a2af3df00402,
0xcf4df0e06001c03b22d2d31f31f37232dab2840df0233e44df0e36771c324b3,0xe06441c04c2902032e0493c0a299244cf2df4099244044e020ab00e2220df320,0x9042030e00d0e06442b0a80df299042034e04402b02b20b20b902030e0e75df0,0x1d1e03c0a23e0223030e01a5df0e0644004c6b99042030e01d0e06441c03b29,0x27275d0df8a1df41fdc0df77a1df741f7731e01c0df4df2df02b20b99003030e,0x906df2000e40040220abf61df51f36be61df0e0b85df0e0644ab0227751f0e72,0xec5df03d00113001442c04206c6c61f0402030e0260df61f04040202545df200,0xd0e06401c03b7b6b02031e06401c7b3b299042030e0442c002b01130013d3d,
0x6631e06965df00e42008a06df2066306c6c06448d5df0420e0c0f0b41df030e,0xe011309b0df001449d5df0420e0113030014d4dcd5df04d20e0113001440420e,0x11abab5ab0e51a1f5bb0e5504dfbb51122300140201b0113031e0144ad5df041,0x3012412101551135_121155b04df1521010100e71271213130e1304124401155,0x130110e642189b0130120e6422824df1289b00e1301141210102303_0122040e,0x564df0e3711073173233211_75110e57512570e5f64df75301141210130114121,0xd3316d371f3371f1107733173233211070e31372328b1b3210300e71131735d3,0x4df33435d30a4df0e3447ccb37cec03894df3343cb33cb1103317323321106d6,
0xe103317323180dfab0df11033143cb37d7d0337d732332337c7ccbcb0100e3b9,0xdf2525221175cb8c0e1a60df412121551181f117518c0e15b558c4df1520e120,0x1cc052511dfad0df23011412100e175cb8c0e2142241155117558c0e21550f4,0x5750df52155905df252522725df2211552211350155cc052002115522115591f,0x55d0515df0e051155225b15b511a15501fa520eaf0f2a11552281f211a20df2,0x2202011552211350e0191f055120df20821b0211e5be3df311035110155b05df,0x14020530dfbb11ab0e511440df5bb155415dfbb50ebb511552211352e0105020,17965824
]
def wsa6_1 := unpackWords wsza6_1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_1 : LevelN true rawTarget 6 dsa6_1 := levelStep_fast (nx := x5) (decHints (toC16 paa6_1) 2138 wsa6_1) conf l5 n5 rfl (by decide +kernel)
def psa6_2 : List Nat := [
44434102,15991478,4457142,9831094,10224310,6947510,18875062,72876726,3146422,540017318,24642230,12190390,28705462,20185782,14811830,
5374643,14549671,576455333,10879639,44565171,44696243,21889715,14418599,6423191,19530407,5243559,14156455,16384679,1704599,20316823,
695,24773271,18088599,1966743,10748583,12845735,16515751,19661479,12976807,1442471,9962151,11928231,69075623,13238951,3015335,
16122535,13370023,19268263,538575495,10355367,262823,69599911,69862055,524967,1835687,3539635,44827315,44958387,10093235,6030003,
542507685,30147254,20447926,45089462,7078582,15860406,4588214,16777910,19006134,13501110,74167,74231,74295,74359,74423,
74487,16419687,35703,74551,14191527,35767,74615,666471,404342,142198,20720487,11127,273255,535399,3298919,
22135,546407,74679,74743,74807,429046,35831,74871,166966,35895,550055,74935,74999,666535,404406,
142262,11191,273319,535463,1846183,75063,75127,5776359,664551,402422,7873526,140278,6956022,9207,271335,
4334567,533479,5120999,75191,75255,8783719,2885479,1074136934
]
def dsa6_2 := unpackStates psa6_2
def paa6_2 : List Nat := [
0,1,2,4,3,5,7,28,10,18,26,55,44,22,84,30,29,39,194,72,
65,25,34,6,27,50,14,94,8,21,104,9,37,1518,368,140,81,153,149,69,
43,126,63,120,425,95,54,73,61,80,51,549,85,165,550,11,1288,166,181,17,
67,32,201,16,12,20
]
def wsza6_2 : List Nat := [
0x15522300155335df052011300144e25df0420021e1300140201e1300150200d2,0x41e1300140700711300_1402011300140201e130011d0200d21e130014020021,0x20021e130011b1b355df01b200211300140200290cb131301101407b0c45df0e,0xe20df5c6541244244115522_300155a55df052011300140cb011300144555df04,0x1130965df01402011652240fcb21422497c27c30306c7b01130402000e10edb1,0x3001402044113001_0040201130014020_1130f65df0140201130b65df014020e0,0x140202d0402030e04b5df0040201130014020_0211300140201131e010420a211,0x252211080dfebeb14eb960dfeb11309b0df0014020113001402_01130e0ab5df0,
0x8c8ccd5df08c2090113030e0110140e011550e2a20df25750df5c2155bd5df25,0x2022020113011010c0c00c00113001404d011303d3d001fb0140201130301101,0x115d4b5d4b114b144b1c0e4b1131e00e1042202a21133e01fb011e40df440440,0xd2b7d2b112b13b3bdd5df2b3b20e2b116d5b6d5b115b145b9b0e5b11301120e0,0x5df0011301101402202_11303011013b3bed5df03b9b0113019ca14a200a20117,0x2130301101407b06c002d011308d0110140209900223030e06b5df1e0407b0ce,0x44d202202090213031e010400a41131e010420a211308d01120113011442090,0x1402011440df2c2c142c1c2c1131e0140201130014020660df01133e01361df4,
0xbc01130014020bc097c213033e010cb0df04047b7bac0d61df0f80df41122300,0x113001db05c04b30df2030f06df0040201130a06df0140201130106df014020,0x300140701130011b0203011214220113_0014020cccc300cc40201130014020bc,0x4020113001402011_3011014020113011_0140201130110140_2011301101402011,0xe101021130110140cb0113011014020021_1300140201130110_1502011301101,0x1402011300140201_155221135110155c05df0520021106113163_23323012412,0x2883081084020dc9d0288300840201131e010420a290213030110140e0113011,0x6b14020ad0760df030e040701130011b020dc8028831e080420a2dc9def2df80,
0x211ecbbbb11b020cd7f0df26b8b0e6b40206bd28bbdab6b68b8b632332118b6b,0x9c10f00f10f00f0e01cdfded1ca211ecbbbb1407011552211ec5bb155dd05700,0x5d05df05204c5110631841df323ab63013c3b12100e13001402011300140209c,0xf31e00e10fd2020f1c903c1303011013b0ac06c001130011b020111e51135015,0xb0af3df00402030e04020113011015020903c13031e0100c00b50df43c11722d,0x36373a70df2fcfc30f323fc2a0df2ab02336373ab2300b002411e03000b20e09,0xf2df4c30e01d070171df23e020580df00e24c320e05dd00704c230f3232ab00e,0xb50f03030e0aa1df09b4e0223032e040ac01f5df000b02030e04070531df020f,
0x3df0022032e04060f00b0b003034e09b02b20b0b042033e0140ed020f20b0,0x20e04200a134df200fb300423e04200e30df5f3df20e0ad0b41df030e01b07,0x4b0dfbb0df632328b060e3fb3623f34df233740df304
]
def wsa6_2 := unpackWords wsza6_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_2 : LevelN true rawTarget 6 dsa6_2 := levelStep_fast (nx := x5) (decHints (toC16 paa6_2) 1724 wsa6_2) conf l5 n5 rfl (by decide +kernel)
def psa6_3 : List Nat := [
1073874790,1092618086,21497703,13109095,5244775,1077020487,1443687,9963367,1117783879,526183,1836903,5113703,1080821606,550119,550183,
550247,550311,35935,35951,1447975,12064822,4593718,1449255,75319,1450407,419898,75383,1577006,22548519,1708047,
1445927,7082030,1588782,1719823,16521767,1448487,35999,36023,36079,36087,659175,397046,9178870,134902,4295102194,
4460278,10227446,28839670,6819559,6426327,30281447,26873559,3831,28970711,11144935,1445607,265959,4722419,7999221,27791094,
4591350,36151,6065459,75447,6458711,36215,75511,75575,75639,75703,1461351,75767,75831,75895,1461415,
75959,76023,1448551,3676787,36279,10128819,1461479,691687,36343,14454311,36407,18222645,1611009586,1445415,3673651,
7999029,76087,76151,1461543,76215,1461607,76279,76343,11010550,270926322,8126963,45351399,805962214,269091302,9127461350,
655847,1611268579,537526757,9395896806,11796967,20578791,19923431,74580455,24117735,17039847,268829170,13959037414,393718,2953183718,537264614,
1611006450,9175542,7864822,1618477554,1573366,538444262,14680566,18350582
]
def dsa6_3 := unpackStates psa6_3
def paa6_3 : List Nat := [
0,1,4,2,3,14,5,7,21,83,33,180,16,8,135,26,187,23,111,20,
1426,279,41,11,35,81,1080,12,70,1551,43,57,159,181,370,39,371,75,45,1412,
85,10,40,103,86,149,427,18,34,62,110,98,166,278,30,32,55,552,121,61,
553,9,36,56,13,1118,68,1339,1394,1507,1524,1508,1399,1413,1556,1558,112,158,162,63,
1441,142,1079,1081,1102,1212,31,24,22
]
def wsza6_3 : List Nat := [
0xdc3c3c000b5b403021e0504302c300b5b0030660e35d260e050a3004b925df30,0x3021e0300403021e05043004bc06df30403021e043006db06df3043c33c20ec,0x21e05043004be06df300b0403022e08d5047d40303445df300d06df300dcdc4,0xe04b016df400b5b403021e05043004b2c300b0b45b35b200103df1e00b5b403,0x44c303300bdd1df44002022e0865df1e03006d116df30431df0e0332021e0504,0xf6c30cd2b4bd3bdad5cad5c0e05cb6c9d2b5c4b2c35c0b0403021e04c4c0044c,0x3ed200b5b403021e01c70df4304b3dd03021e05409d0cd340860df021e05d40d,0x5b1ffcdb8c8cdbdb58c5cb6ccbfd2b1d2b0d0fc47c37c207c7c303df203df4ed,
0x22e0e75df0553a5df05506c0fd330d5d2b8c0e12d3c0dfcb1d2b02d1e12002d5,0x378f0dfca1df72775523e03d03b4e40df01d00d0c1f0fc112011019a1df03055,0xb3b209b13b1149c1b99c503df7b9894df9946b1b96b00f1120e040403df01711,0xdf37b3b3b22e013b0404030320f30f20fdb10f0403020f50df04b5df0040303,0x3049c703df99c471df7b9b94df9940f6b1b99f0df24603df37b97b2c7b7b4b3,0xd450f40303330f3db55200630df3dec450f3010f040940df0204d06b5df0040f,0x30e14130011314df01acac20104030acac201e1203eab11205520e0ec3d8d3b7,0xb0e211374df21674df2bb2bcfa4dfbc211072211d44df2160f2723174df32201,
0x811215df8186615df88735df6811663311260011bf4df010603535df30110bbb,0xe011835df010403316df301120e011b25df01040330530df8118b0e61170f68,0xf002e5df042f5df03001120e090f01fd5df0403001120e01180f010403301e12,0x112011d0f0100c0f04b0f03001120e0cc01a0f04030044112011475df01285d,0xf0e0e0f1e01040380f300f0f3001120e011e0f010403001120e011cc0104030,0x20e0112c5df01041e01120875df0e0395df1e010403c35df300516df3001120d,0x101f0403301120b0f1e0110403001120c0f1e0a0f00e104030001f304d03120,0x3001120e011685df01043303001120e011626df01a26df0403301120e011f0f,
0xf010040301120e011785df0144040300f80df4113320e0117e5df0104335f5df,0x120e01101440403001120119b010430e01120e011885df01403044112011575d,0xe0ebeb23e0eb040303726df30e0dd4303d1f21e01cc0e0403001120110140301,0x523e05040303c25df30112011985df010430e01120110140301120119b010430,0xdf3055aa2aa3e0505cba11f311f3cf4df3011201101403011_20119b010430e05,0x70f8115e5df81842b0e8112011a85df010430e0116620e01903df04803df3805,0x1120119b010430e02013143100fb015522e090f050403435df300716df30011,0x28b06221160f0e2731f31f3b4df1220118b21f008b0112011014030112_001403,
0xe055a22df0ea22e0175df05551f0550a0c0c235df300816df2b0041f41f118b2,0xe01120e01106d0df8baf0df001121f0e620e01101cc5df066461f61f335df30,0x10430e05523e05040303135df300326df3001120110160301_166201151f01063,0xdf010430e01120119b010430e05521e05040303035df300526df300112011cc0,0x6110c0c60c6611ff3df618b6688611332011cf3df010430e011209b0df011f85,0x100e7131731a04df1211534df212013143100fb00e12011204df41340e04116,0x11201314310011fb0120131431101171f01661126130e1631f04df1011634df,0x5fb011200e14310011b34df0120131431101181f010320201330041e02013140,
0x1fb01200e14310011e34df012013511514533414df133214df500714dfeb0e01,0x66776200e14310011c34df012011511514531371f50081feb0e01200e1431001,0xdf3211071191f212732a1f32110791f212732bb4df321176110e6711344df613,0xc2110722112723324d2310200e711954df2127220c4df7211072e21272323eb4,0x711272211077211774df212730e2a1f32110bbbb211474df212bbbc0e21c4dfb,0x100e2794df0e241e23c4df4246b1b26b00f00e2294df0e241b0e22c4df1b2110,0xdf1102117a4df21241b0e21c1c021c1c3a4df21c2730e24c4df30e26b6b1b1b0,403569328
]
def wsa6_3 := unpackWords wsza6_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_3 : LevelN true rawTarget 6 dsa6_3 := levelStep_fast (nx := x5) (decHints (toC16 paa6_3) 2077 wsa6_3) conf l5 n5 rfl (by decide +kernel)
def psa6_4 : List Nat := [
20054518,21365223,17433078,270664166,2228711,271057366,2621911,17301991,13958775270,131574,4026663382,2952921574,6174147046,537002470,4295098866,
1610744306,17957366,15991286,13963100646,4456950,2957246950,541327846,1615069682,45482486,45613558,9830902,45744630,10224118,28836342,6947318,
1617560050,18874870,3146230,540017126,12190198,28705270,20185590,14811638,45875702,5374451,14549479,46006773,10879447,6816231,74711527,
46137831,14418407,74842599,74973671,75104743,6422999,30278119,46268903,26870231,19530215,20709863,14156263,16384487,75235815,1704407,
503,28967383,18088407,1966551,75366887,10748391,12845543,16515559,19661287,11141607,75497959,75629031,75760103,12976615,75891175,
1442279,11928039,13238759,3015143,16122343,13369831,76022247,19268071,538575303,10355175,262631,11272679,43385331,3670515,1617428963,
4719091,10093043,64881139,65274355,43647475,6029811,66978291,43909619,786931,2953576931,537657827,46399989,46531062,30147062,7078390,
27787766,46662134,15860214,14942710,46793206,46924278,13963231718,4588022,2957378022,541458918,1615200754,16777718,19005942,13500918,76407,
76471,76535,76599,76663,76727,76791,76855,76919
]
def dsa6_4 := unpackStates psa6_4
def paa6_4 : List Nat := [
0,1,2,4,3,5,1426,21,22,18,7,6,30,29,26,50,51,69,10,1324,
1575,27,1474,14,58,16,1327,37,54,1005,1561,1294,1276,1562,87,42,1564,68,1325,28,
185,310,1504,95,1435,1436,81,8,61,65,80,84,1577,555,280,12
]
def wsza6_4 : List Nat := [
0xe3bb4df311eb4df3113a323223300e142100116f4df00e103118a4df313a20e3,0xe1a60df1422e17d4df2155112c11a510b0e15b15219c4df1e16d4df20e10aa2,0xa5eb0b22111f4df21242422115511a550b2211fe4df2125252f4df2211a5eb0b,0x21135115c0105206c2011552211355c014c05203c20300e142100118f4df00e1,0x52211352e010502029c201155222c2118c257c511df4df212525b16df2211552,0x3df31103511505df010500f16df501155225b15b511105df818528d16df28115,0xe1052020530df711cd0e511ac511315df715575a03df7615df775790211e5ee,0xfb0420201e13011d15df010420e011223011915df010420e01155221135004c0,
0x209021303011bc010400401133e010402029b201130118b0104202011308b01,0x5df010520e0113011135df010420e0113011035df010420e01130e0fb00e1042,0x20e0201e13011935df010420e0026df20113011435df010420e0115522301123,0xe0115511351105001_15511355011d35df0105200870df6c20113011c35df0104,0x45df01041e0226df401e13011645df0104cc0e0126dfcc0113011445df010420,0x113011455df010420e0201e13011255df010c20df20e0426df20900b13130119,0xe4113011b55df010420e01155223011955df010520e0113011855df01040b0e0,0x11165df010420e01130042011065df0100110eab1e20df0ca511c55df412420,
0xec0e01130116010420e011306010420e011a522eb0b11465df212424221130dc,0x1130116010420e01130116010420e0113011185df010420e0113030bb01fc04,0xdf1e01130116010420e044113011675df010e04222f5df02001130116010420e,0x5df010420e0113011875df010e04224f5df02009021303011bb0104222df03f5,0x3011e85df010421e02113011b85df010420e0113011c85df010420e0113011e7,0x10420e01130116010420e00d0402032e0095df0e0420e01130116010420e011,0x7c0c11595df2125252211080df4b11495df4b14b4960df0e4b1130dc011395df,0x5df010c80df20e090113030111d01041e011301c01cb6010420e011550e28c25,
0x200626df2001130113a5df0104940df0e011301c01cb2d010420e011303011d9,0x113013d6010420e02011301cb601042020e01133e01cb601104b03df202b25df,0x8b2009b2001130e0116010420e01130111a5df010e50df1e01130116010420e0,0xd2b11ca5df2b12b46d0e2b115d1b5d1b11aa5df1b11b44d0e1b1133e01040202,0xe011740df3b13dfa5df3b13b420e3b23b115b85b8112b5df8188d20e8117d2b7,0x41e0113011db5df010420e011303011bb0104ec0e011303011fb5df0108d6d0,0xd4009021303011bb01041e00d01130111c5df010420e09900223030e03b5df2e,0x1130e0110100e402e25df20e01130c03df011440090213033e01041e0bc4009,
0x6e5df7144744d0e71130e0fd5df00e100e4220200a26df201131e040102fb20e,0x18e5df014404225f5df0200113011442200_1130114400113011_4420e011ac711,0x1130016040011301_104001130ad0114420e01130114400f80df4112230ad01,0x42020e01130118f5df010420e011301c0119e5df010420e090213030fc00e104,0x20e0113011516df01042020e04b30df2030e0d06df0e0420e0113011af5df010,0xdbbdbddb3cdb119c01105db20220113011816df010ab0c0e0113011716df0104,0x2011309b01042020113011526df010420e0113011326df010420e01155113550,0x130e01104022090213030119d010400401133e010402028b201130119b010420,
0x20301e1d36df21240020113011536df010420e06b6b306b6be26df06b0420e01,0x40420e0b20df0e7b307b1607b0420e011553011695df010520e01130112d0140,0x95df014020113011995df014020e0113011895df01440420e0113011795df014,0x1130116014020221_130111d015020113011a
]
def wsa6_4 := unpackWords wsza6_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_4 : LevelN true rawTarget 6 dsa6_4 := levelStep_fast (nx := x5) (decHints (toC16 paa6_4) 2085 wsa6_4) conf l5 n5 rfl (by decide +kernel)
def psa6_5 : List Nat := [
666599,404470,142326,76164071,11255,27012071,273383,76983,77047,77111,37303,299431,77175,77239,77303,
77367,77431,77495,666663,404534,142390,6827047,11319,273447,535591,77559,77623,692711,37367,77687,
77751,77815,77879,813235,77943,78007,2498547,663527,401398,139254,35004406,47063015,8183,24256487,270311,
2105331,794611,8265715,35135478,78071,78135,1575726,1610746674,1706767,1444647,4721459,7080750,78199,813299,2369007,
1582575,1582574,1713615,796147,537667043,78263,659687,397558,2363623,135414,35262710,3936487,3281127,4343,1446119,
4067559,266471,790771,4329715,5116147,35393782,78327,13687,275815,1610748466,1446439,4723251,813363,813427,813491,
37407,37435,37487,37499,3955239,23095,547367,551399,78391,37559,37563,78455,147066,5389946,8164090,
37630,78519,78583,5258919,540327,78639,78703,168758,37687,154222,23151,78775,78831,1986142,8164218,
37758,78910,78967,79031,693166,37822,1446503,5378682
]
def dsa6_5 := unpackStates psa6_5
def paa6_5 : List Nat := [
0,1,2,3,4,5,23,7,22,6,55,59,14,27,16,1426,87,10,38,18,
99,158,21,62,1441,1474,20,51,46,1436,26,8,44,63,1322,1580,33,53,37,115,
1484,121,1007,1008,1009,1010,1306,1587,557,558,373,31,106,24,28,12,11
]
def wsza6_5 : List Nat := [
0x115522114511ef4df0155052002110711f44df4174244240123120e1a34df01,0x214040113c5df0130e01143e0103030202202011_40112c01302011402c01302,0x105c20e0b20df6b026b6b406b14b06b30209bd03df02114011d95df0130908b,0x20e011401101330320e08b0214040110133031e011401101330320e0114011db,0x320e0114011013020114011eb015c020114011db5df013020114011fa5df0130,0x1302011552211451_1015505200211071_1417424424012312_0e100e1401101330,0xbd01140110130201141e0103203c28b0214040110130e011401101302011400,0xdf010322e0a3202840014b0e0320e041e00e300e20321e01834df00a02042e03,
0x40114b010320e011554011f95df010520e07b7b407b14b07b0320e0114011e95,0x4df00e15ab110e051140110a5df010320e01140114b010320e011554003001e1,0xff4df010520b26df506c6c11440511054df4144245c4df1455401015210011d3,0x11554011db010520e0115540db010520e0111e540117c01052050111e5114511,0x1155da1df0e08b00155404011eb01051e0115543e01051e07c9c008ce50df00,0x20115540118c0105bc050ac011ab54011050011ab0e54011055300ac011ab54,0x363b66cc0b330e6d84df0e633b0e69d4df3b61140110150201140112a5df015,0x26df21e00e302040f50df0e0c75df0e0326e020fbbb0e28471e0805df0e05202,
0xb320e0b003a33202842e0dc00e320e0f26df201b1b43e01b030202d15df200e,0xcec1007b7bfbbb40031e03a3320284001485df0e0320e030b20b60e0bb06df0e,0x8b0e0d75df1e020e0661d4e6cc0bf70df1e6e84df1e63b0e6fd4df560dec61f,0x40dcb040e02d5df0e037e0e03df0fc840e0dc0e031e0ea1df0e02d1e0d70df04,0x4df0e4724ee4df2441e00e300e20321e01c34df001140114b010322e02d7e01d,0x20236df2022723b90e20e32380c23230e217d4df224479c0df77240c20741e4,0xa3204028034b0022e03a33202840013d0e032024e020cdbb0e284701cf4df1e,0x2023d2004d21e03a33202840014b0e0322e030330220224006bb85df0e0322e,
0x223f3df44ccb04001eb0e031e0cbcbdd894c0c20c1e8320e8003a33202845e03,0x32020e0a3204028033e0a3204028333e03a33202841e00e31e04f3df005a0df0,0x4001db1e022e0c22df302202911df40012c003020e03a332028400540df4d0e0,0x11470e010520436df20e09f3df7e08f3df47f3dfcb04001ebde0f03df06f3df8,0x39b331b1b2241e01b01be60df30202915df200536df2009b013df0011fbbb22,0x409b31140031e011ab040031e011fbbb4003009b3115d5d41e010320e0636df2,0x2830e020513df413df233313dfa02040e0140df013112316d213df113df1126d,0x32003c736df20e0a3202211df43e03203c2003a3320284001003020e0a32040,
0x140040df030650df01140113a5df015020431dfbb0dffa1df330207d7d41e01b,0x127721e2b0e7257151125751175_57525700f81df3202d41df401b14b0030201e,0x2112330e2114010302011401_0300200147411244_8d07221411247448d2207171,0x1451050022031214_0101131214010123_22322753b922112330e2322322753b92,0x3120e1753b9121219d51215511bf3df1e1751912121211401_03002001155221,0x5b0e5c36df5b5ba36df211a20df0e5b555b3120e1753b9120e19d1140103020e,0xf0302001030112022_4010501120552211_0ad45101120501e5110ad4515b55b11,0x1b93034c0e9103011202240302_0101211401140110_130201140e01101331e5d,
0x11c2b2b1c836df2e2b1bc1c1c2b1b1b99d60df9c3b0e9465df290495df09221b,4785
]
def wsa6_5 := unpackWords wsza6_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_5 : LevelN true rawTarget 6 dsa6_5 := levelStep_fast (nx := x5) (decHints (toC16 paa6_5) 1966 wsa6_5) conf l5 n5 rfl (by decide +kernel)
def psa6_6 : List Nat := [
1970782,79102,8131898,1054006,19141942,660782,11801902,10884382,5438,5510430,10360110,267566,19404086,1185078,791862,
529718,6034746,79166,79230,431094,37879,79294,79351,79415,79479,5257319,538727,28457067,269485298,269092074,
298059000,275645682,270664938,271058138,44291982578,132346,4026664154,6174147818,537003242,49929127154,12885034226,2416051442,1610745074,1073874162,60934980856,
4295099640,9831674,14812410,1443047,24904935,4719859,1967323,79547,1052595,19140531,659371,11800491,397242,135098,77598643,
4027,10358699,266155,77729715,19402675,1183667,790451,528307,13504442,38071,158522,79611,38135,8017575,22191,
158586,79675,21665063,38191,79735,79799,79863,805962278,269091366,655911,2416575013,537526821,11797031,19923495,17039911,
268829234,67377693234,393782,537264678,9664070194,2416312884,47448630,9175606,7864886,1573430,538444326,14680630,18350646,20054582,21365287,
270664230,2228775,271057430,2621975,17302055,131638,4026663446,6174147110,537002534,4295098930,2416050740,17957430,15991350,4457014,47579702,
9830966,10224182,28836406,6947382,18874934,3146294,540017190,24642102
]
def dsa6_6 := unpackStates psa6_6
def paa6_6 : List Nat := [
1,0,5,2,4,3,12,7,21,20,87,6,16,18,133,33,147,41,42,251,
14,110,204,83,23,22,1118,68,312,27,70,51,101,37,95,32,1484,432,559,311,
1021,1024,1025,229,103,24,252,248,45,561,1030,120,28,31
]
def wsza6_6 : List Nat := [
0xe015110e3410100315155410_12100312233410a2a00a0e2936df1ea37ba26ca,0x3015100313341035_3003572331b0b5131011e0415131010300410e0151313341,0x1210033554101510_03133412b1015130115541417c1015100313341035_300353,0x41015100314101f80df55100313340e100511531310e38c40e15500913341410,0x510031410040e1004a5df1055151311001744_00154df4077fb47433401510031,0x10e3513143e1510e30041015131004101559c15130041005a5df10551530e101,0x85b6602060020262200_220099022982290e28513142e1f70df510e3513143e15,0x2ac4df20e022006602925b8260e28022813df00713df613df00926bc2ac261e2,
0x8266282622020092000e20e60e2626223f4df2690e2dc2e20e6020e0cc20262,0x90e2dc2007b2268bfc26262628b22020090e20085b6628262200ec20e090e20,0xe2601e2ef3df0c00885b913df2282822020090e2cc00d032df6620d2622020,0x3df2282822020090e2001b1df86621c2622880098660061c661e822861d1d2b2,0x1c22b1df661e826221100983b3b0040e3b1e12213b3300e2009922002671dfa1,0x282821df00e898660085b0c68826020090e2fc220022bc62ac662622002261e2,0xbabab9b9b6a22df6648ff3df14b5e14b4b160b330b020091e282602000a1df1e,0x26268b20042e12b13df14c0df33abab9b9b6d70df6648ec14b5e14b4b160b330,
0x350410e053541510e055341510500350e2c0e20df6c5372020091e27b8bc13df,0xe035115141020030e20012d210e24210700374ad3374717435050050_4135050,0x355140e100914155412b50530554151417c5050035514105003_5514100304df5,0x211259c0e1905003553415500_353558c511540e1009141554105003_321410500,0x8504df1211519105003551_41020030e20012d211e2bbbb009e90df9948404df1,0x71df211e2503041010320e06d0df033412c5df013f5df01bbbb00d13dfe80df4,0x485df1051135030410100_503041db5df010e0500355141020030e200511df7,0x203002003100110e70377904df0703400400413d101511300413d10151130041,
0x5003014100500301_13414100e31350e1f24df1141330301410350_030122004,0x477fb474343007704d43fb474d70072000e27022377744df2727410050030141,0x40474434317437700172e4040474334342b4301410e70477f54df470e4700170,0x14cb4394df4cb5441b41b0014047443430016b6b4046b6b674df46b45d45d001,0x45441b3c3c143c474434344dbdb1b1b1014cb4b94df4cb51e455db1b4dbd30df,0xb0e04c200300bc4df0e0341005003110100_14047443180dfab0df00146d6d0,0xe30022007220b33032320e34f4df3300721b0b0e0a60df50030e0322007d0072,0x37d3007b32a2032320e3002233004201211_3134100500301007_21b0b33035350,
0xc20821e822b1301e2704df4001420121e120022334c04c20eb2ebeb3eb300223,0x138d3004101511315c1e0410151130033410_1511322004213530df80090e2000,0xdf1138d3004101511315c1e0410151131300223_3410121130022330_042210121,0x4101511315c2b10b040410151e151e041015119d19d00410151131e04101d80,0
]
def wsa6_6 := unpackWords wsza6_6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_6 : LevelN true rawTarget 6 dsa6_6 := levelStep_fast (nx := x5) (decHints (toC16 paa6_6) 1855 wsa6_6) conf l5 n5 rfl (by decide +kernel)
def psa6_7 : List Nat := [
12190262,20185654,78250550,14811702,5374515,14549543,78381619,10879511,78512679,78643735,21889587,78774835,6816295,14418471,6423063,
30278183,26870295,19530279,20709927,14156327,16384551,78905895,1704471,20316695,567,24773143,28967447,79036951,18088471,1966615,
79168039,10748455,12845607,16515623,19661351,11141671,12976679,1442343,79299111,11928103,13238823,3015207,16122407,13369895,19268135,
538575367,10355239,262695,79430195,3539507,79561267,10093107,6029875,60555829,5636661,7995957,61473333,61866549,65798709,43778613,
66716213,1180213,538051109,79692342,20447798,7078454,27787830,15860278,4588086,16777782,19006006,13500982,79927,79991,80055,
80119,80183,80247,80311,80375,80439,664743,11805863,402614,140470,9399,10364071,271527,6038707,13509814,
80503,80567,80631,80695,80759,80823,80887,80951,81015,81079,667879,405750,143606,12535,274663,
81143,81207,81271,432246,39031,81335,170166,39095,81399,1207605,81463,81527,664295,402166,7873270,
140022,6955766,8951,271079,2106101,1188597,8266485,81591
]
def dsa6_7 := unpackStates psa6_7
def paa6_7 : List Nat := [
0,1,2,4,3,20,5,6,7,21,18,26,22,10,252,30,29,35,36,27,
50,14,60,107,37,95,69,13,89,123,158,44,313,192,220,562,377,135,206,81,
155,8,61,65,80,84,51,143,111,43,31,24,28,55,1118,130,19,66,64,1032,
16
]
def wsza6_7 : List Nat := [
0x1e20dfdb8614424211662230_1060021130104002_11301040071e130104c00202,0x4002001130401002_0011862210f7124240e2113010400200113_0400210110e8b,0x2113010400211301044fd5df040211303b0104002113011e65df014002113010,0x30104002113010e0444e5df0402113010443e5df040244113010e0442e5df040,0x6a5df00400211303b0104002113010400_2021130e010400211303b010400211,0x3b01040025c5c303b0104002113010400_21130e0117a5df014002eb0402032e,0x2a20df26750dfdb12626211080df9b19b49b9b960df11871df6c17c47c6c2113,0x11308c0ab0400211303010c80df002a01130301040e011308c0ab0400211660e,
0x19c404022020113010e50df0e01132e0acab019c4040220201130104_00940df,0x1d5b15b45b5b0d11fc4bfc4b14b44b4bec11dcbbcc0b40bbb20bbc1132e0acab,0x4002113030102d000d11dcbbcc0b40bbb20bbc113d1b3d1b11b2d1b1b2111d5b,0x104002a02130301040e0eb01130104002aa00223030e06b5df1e040e0113010,0xdf919499ec11301040020560df1132e0b40df101332df40402202011300a0df,0x3022001130e0440400e21130110100e21130e13df0224d41122301040021144,0xdf023df104002a02130300cb0df00300230f13df0221130112230224_41130220,0x44616df0402204b30df20305d0e06df05d4002113011006df014002201130123,
0x6df0402fbfb30fb044f26df040211301044a26df0402201130108b00db113010,0x30104022026d0e2b3010400211301040_071130104020300e1242021130104463,0x130104020f40df0c110c0c3010407011301040_2011301040201130_1040220211,0x1130104020116622_113610602008d110813832337d3011412110301241_21101,0xf114430106020300e1242204d4112230104020a02130301040e0eb0113010402,0x4020113010402011_30104020cbcb30e04009d6d0e2b30104020a0530df40223d,0x7d3012412110113010_40201130104020ad4cbcb30e0409d01130104020113010,0x1130104020a02130301040e0113010402011662_2113610602008d11081383233,
0xb2111c6b00406b2116b8223388bd381c23200ad42021b301040021130104c020,0x21e12c7b10407b2112c7b10407b7116677112c67710607b702cdcd1c6b10406,0xe50e38bd0e357711323df1301040e1001130e04002fdfd30104002edddeddd,0xf005870df21e9115500f59551130e5006609052211550_3553383357733115_355,0x1e03c5303900f00e500a3e01003030e040e0115530e04005115511305500d80d,0x1130e044005030e03c53030053c0e5300552
]
def wsa6_7 := unpackWords wsza6_7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_7 : LevelN true rawTarget 6 dsa6_7 := levelStep_fast (nx := x5) (decHints (toC16 paa6_7) 1546 wsa6_7) conf l5 n5 rfl (by decide +kernel)
def psa6_8 : List Nat := [
81655,5259047,540455,81711,81775,2883943,44171623,80085351,23331175,24117607,268829034,24696455526,52613742954,34628567398,393582,
10737811814,35165438310,2416312678,1611006310,1074135398,58250887530,537264492,80216430,9175406,25821543,7864686,1618477414,1573230,538444140,14680430,
18350446,20054382,275644774,7209319,271057230,2621775,23593319,34628305254,131438,4026663246,10737549670,12885033318,2416050534,1610744166,1073873254,
4295098730,537002348,17957230,15991150,4456814,80347502,9830766,10223982,80478574,23462247,6947182,1617559910,18874734,3146094,540017004,
12190062,20185454,80609646,14811502,12058983,5374315,21102951,16908647,553779557,80740711,80871783,47710567,5636455,21627239,81002855,
7995751,81133931,81264999,10879311,81396047,81527143,23200103,81658219,3670375,20840807,4718951,81789287,35520871,6422863,81920335,
22544743,25166183,25035111,22282599,22020455,82051431,1704271,367,82182479,82313551,18088271,1966415,82444647,22151527,22413671,
21496167,25297255,25428327,82575719,20971879,13107559,82706791,82837863,82968935,24379751,83100007,5243239,21234023,17170791,25952615,
23724391,6291815,21758311,23855463,83231079,26214759,19399015,1180007
]
def dsa6_8 := unpackStates psa6_8
def paa6_8 : List Nat := [
1,0,2,4,3,5,7,6,63,16,10,31,24,70,163,34,107,14,72,41,
131,40,97,50,130,64,39,213,89,36,21,1098,205,45,23,83,1036,42,87,84,
37,106,314,142,128,105,43,127,35,38,123,86,20,12,27,8
]
def wsza6_8 : List Nat := [
0xb3b0102402031010241_122130e1aa1410e241122130e1aa1410e20030e1419d1,0x13140200200834df01314121e1410e2003141120e14f24df10e200409b220319,0xf03206060500e56050260844df0631412116b6b1146b4126b226b00314020020,0x6036602602016306_60203286885c6680c4c0c882860c660201630b660200944d,0x2201c160366036020ab3ab67b7b6602632327b1633004c30e630e2602030b1,0xdf62e8680e2632327b163300b44df30e630e200660e02a0dff04df10101e302,0x30b18b8b3038b8b06c62b22b30b132b32b23223631330b1602332e682885c6e,0xb139938cf84df8c347c397c966001010e302602030b13030231402002018b06c,
0xab0df9013180df432df030962b22b30b132b32b23993431930b133933439330,0x65070e0202005f4df0231402011020155_003550201b1020e01602013030240,0x11b350102001e59c0520e0351002010031402_00201402065970e020202502055,0x4b02001121550e24b3511000e10e25020552e05bc00202bf3df020ac50205500,0x5500580df0e0a04df30301e102005022550e02c3501010050705500bb1bb50,0x50211530df050e0ad5003c390df440df503c03c001121550e24b3511000e10e2,0x355101020040201560df3101024020310102_004020e0310102122151553111b3,0x314020020e01402031010200402011b3101020050205500_3101025020550011b,
0x711407011b3177010700402031_010255003030e102005020870df1b31010200,0x1502055003101024_0203101024070310_107cc02011b310102001171413711b31,0x2114020310201402_03102012040e0e20dfdc650402bd0402030e10200f55df0,0x250223101ee5df0140203101024011_31531df11211402031020e011221413131,0x659702020ec50e06d0df02231002c5df01014020310e010240203100f75df010,0x1024020310e0102402065009702020ec4020650097020202_40203101024020e0,0x102402031010200440e00d3131b04df1011fc102409b220319b3b01024020310,0x101440200440e00d31319c1011fc10240203101020044004c0df031904df303e,
0x3101024020310102_4020310102402031_00e75df0102402031014402_004044203,0x2402031010211410e2131f50df0e1085df1141124020310102_40203101024020,0x50e05bcdc02022ac402d01dcb0cb02d40201dcb0cb0243b23b31532df3b3b13b,0x2031010860df4a2a313da01a2407031010250203_101014a2a313da01a250205,0x1db2412130e1014d410e25020310101412130e1014d410e2405b5b30e15b2cc,0xe2402eb3101eb240e030e10760df402eb3101eb240207d2c01020046d2db1c5d,0x8d46d2db1c5d01db240200bab0babfbfb0240207bfb0fb0cd412130e1001410,0xb30e15b24020310108d40207d2c0102004070bb1bbb1b04b025020e70df4b04b,
0x5022310101402031_0102402031010240_5b5
]
def wsa6_8 := unpackWords wsza6_8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_8 : LevelN true rawTarget 6 dsa6_8 := levelStep_fast (nx := x5) (decHints (toC16 paa6_8) 1719 wsa6_8) conf l5 n5 rfl (by decide +kernel)
def psa6_9 : List Nat := [
26345831,26476903,786791,83362151,8257895,1442151,9961831,26607975,524647,1835367,5112167,83493227,83624299,10092907,6029675,
60686701,42860909,61342061,24510829,61997421,33948013,43778413,538575181,34210157,262509,542114149,538050917,537657701,1074004325,3758358885,
83755374,7078254,83886446,15860078,4587886,16777582,19005806,13500782,35651950,81839,81903,81967,82031,82095,82159,
82223,82287,82351,82415,399022,136878,84022951,5807,84154023,19404455,1185447,792231,530087,6035115,13506222,
82479,10095,10103,1451879,10087,172270,41199,82543,544487,282349,290285,82615,394678,2360743,132534,
3933607,3278247,1463,4064679,263591,263597,1181109,263605,1836469,1074005413,3758359973,263589,82679,23415,1448615,
8002229,282413,1199925,282477,1199989,1207861,290413,41247,41277,41327,41341,21623,41391,827815,82735,
82799,41463,41469,82871,82927,82991,83055,402990,140846,16918055,9775,1189415,796199,534055,83119,
83183,83255,83319,83375,83447,83503,41531,41533
]
def dsa6_9 := unpackStates psa6_9
def paa6_9 : List Nat := [
0,1,2,3,4,5,14,6,7,69,26,91,10,8,64,13,104,98,62,302,
24,32,73,110,154,20,354,16,29,30,33,11,81,197,436,158,438,137,21,143,
566,422,567,1518,568,111,37,77,54,31,569,40,1046,167,12,1053,1058,22,50,571,
437,572,27,18
]
def wsza6_9 : List Nat := [
0x2e21155114040e01033004045e00e233114040e012312140e0123123b40103b2,0x3000e302040e0110300e23123b40103b2302040e0110300e2302042e01103030,0x213b1dfac1ac121131b21b40b20df1b1b01b233004045e00e21e0224040e0110,0x3df223fbec22fb40ec423dffbdc22cc33120e1401012312b1440dfbc1bc12b31,0x60df32322322850c72232e238b28b40723df8b8b623df33223fc2ef1df40fc52,0x220e0304040020021314_0221823df0220304040e0220e3120e1850c71dc221a,0x4040110d0e0990df0220304040020e0220304040120e0220304040923df0220e,0xf90921e022004040400d2e0220304041e02020e0e80df33404040121e0220150,
0xf13d1401013d39294090339230204002dc06df2d03b30df02391d229401d432d,0x2e36df2232023140211212_3121401033123929_409033923121590df040101230,0x1214010211231214_0102112312140101_15d631214060124d1714010173240202,0x1214060113121401011f40df4b4b1214b4b4010114031214010_1131214010113,0x1103202ab31214010113121400e105121551109b45101e1812146d0814115d63,0x1401011302040e01103202ab33114040e0115122401011312_1401011302040e0,0x6780df0112530df331b23dfa23df117d7d4040f01011403140211211cc33120e,0x3063225b514df20222c1c640611485df0e0300261163e40df132bb1208d9b040,
0x6b003032c5df9d0622606b6b030032322df9d20222c1c642e066030302e20660,0x17ba71dfad57717b17113cbcb3266263c63c1e6014df4c00114df3c2b72b706b,0xa77aa5cac23df32b7223121aec0dfb90dfc30df5ca123171ad7b17b175171551,0x40e23b3b40103002006c0d70dfbd0040401200d23df0703040401237b7a740df,0x2e2850c70e2322924df320bdb3230e211220e4822cd24db208114488064df48,0x1b1b0030020e0322a24df204020b33765df032e021e022dd20550e20b45112e,0x2bdb2db0b5ca3ed0b20e0322f24df2020b40110030020e0300e2d24df202240e,0x230034008d9b040123e0624df5e0220505e14df42ba0401e3110030e0aa4c0b7,
0xb40020e021e05b230034032c1c340223e025b22033490df401000e2021e0bb20,0x424df03024df43a049e022bb0230033720df220df34041e0202005b2034030,0x324df7cd4c00dd52e02020302e301e3df0e0e24df1e0c24df00223e0124df43,0x34dfed42e033e03202ab401100302026d3df00b24df234b4b31e01e3f14df2b0,0xc21140e03033df0220226640e06b06b0cb3cb302e24e0f23df334df00e23df02,0xf06c04d040401b27c10f1051f0df4010ffd0200f06c0304040a32dffd620df27,0x324040120f320f11233df133df404000f220304040127c24002108c04002ee0d,0x1131214010110e030e2020b40110030205b433df32402333df315b140100e12,
0x2140101e140e030eb040114010d80df0203121401011312_140101133eb14040e,0x13121400e105121551109b45101e1812146d0814113121401011_312140101131,0x10113121401011302040e01103202ab33eb14040e0115122401011312_140101,0x12140101e140103020312140101e140103021e03202a80df401100302031bb14,0x1bd8c733df40eb633df19c118c9c9c533df3
]
def wsa6_9 := unpackWords wsza6_9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_9 : LevelN true rawTarget 6 dsa6_9 := levelStep_fast (nx := x5) (decHints (toC16 paa6_9) 1765 wsa6_9) conf l5 n5 rfl (by decide +kernel)
def psa6_10 : List Nat := [
39159,83575,83639,83703,17050791,404662,142518,11447,13380775,273575,83767,83831,83895,83959,84023,
36463,11823,11831,11815,84079,84143,401582,139438,85074087,8367,85205159,23863463,1188007,794791,532647,
84207,84271,84343,84399,14590695,41719,1076104038,2231150,2624350,1444711,10881886,84471,2242734,2635934,5415731,
41783,84535,435062,41847,1074151398,540647,41918,14270,276398,84606,47972598,24731844838,35782894,25821430,1076101350,
21364974,275644658,7209206,17432822,270663914,2228462,271057114,2621662,85852406,85983478,86114542,23593206,17301742,570425580,86245628,
24696193266,131322,4026663130,6174146794,537002218,35165176050,12885033202,2416050418,1610744050,1073873138,59769082,26083578,59900154,23462134,1442023,
18481383,4718835,12058870,37861458150,548929766,86376694,86507766,86638838,14942454,86769910,5374202,21102838,14549230,86900982,87032046,
1620312306,25690362,32899322,16908534,87163132,5636342,21627126,7995638,87294174,10879198,61735162,87425270,87556342,23199990,62390522,
1077674214,27525370,43254010,3670262,6815982,20840694,4718838,14418158
]
def dsa6_10 := unpackStates psa6_10
def paa6_10 : List Nat := [
1,2,7,4,0,5,3,16,14,27,6,46,31,63,8,11,182,58,122,25,
76,20,12,23,83,213,33,72,151,71,162,9,37,207,205,248,379,18,39,1093,
32,1106,1118,89,145,51,45,440,198,1426,24,40,98,110,1226,1267,1450,41,61,225,
1092,573,1122,1121,424,423,428,82,439,1115,13,574,22,29,30,26
]
def wsza6_10 : List Nat := [
0x3223213313400601_0040034046414003_4046414003404641_40034006d406414,0x1034340460e400343404450df4140df4003404641400551_1003504541441004_2,0xe464ab0e4730df6141d0f3404641400553404_5414003404641400_34046414ac4,0x48006d0e4641480086e40df06180148d7d4348780df40e0601034041e0bbbb30,0x4dffb3ba3ba49d9d446468314df12c5df488118488464861860df411f0fe0f83,0x2032200601034040_060380df1103404006adad61881bbfb8bb1e8534df4b4463,0x641430e4004614116010340_4006010340e045010550047d35041e0201031b4,0x5340400601034040_0641430e40046141166ab03430e4005011340400601_03404,
0x4df7700340040641400_3464144060103404_000e46141b50df340044641450e05,0xe76070073e0bd0669a7009d4df7067767700767762e7e74df0b669a77b31df89,0x3b43b3b4e55df488dd4c88c55df1666e5df466a0e3b076700760077cd0b669a0,0x4df50e00cbc00bc06414076700760077836df0b66977a7880e78edfb7a50df3b,0xbb0e5a33df933df0055cd0b559aa0e50e0bb0e5050e0833df1e0bd0559aa00fd,0x46143b3b0034009a5df40664610e4000e900b5c2500d55df601610e60550e055,0xb1e1cc1211664df219b9b0034046414004203_231331000e70ed573b00dd4c066,0x34df3db2cb231313cbfd31b4211611611217a2e16116f5df61dc9b21122e1290,
0xf3dbcbcb930b0b334931b40e9db3144df3db9cb930b30b3cbfd31b490b0bdb3f,0xc0c23127b7bc33df7bf64df127bb33df330393180df0b000b331b4933db3244d,0xcc10e2121e15290b9b9b110e0323134231231303_003042231300ec034230e00,0xb121330e032232134233cb4df3100250e0515520e5252231303003042_2112110,0x1223e05200b4e0df1152525050e02500e52008b8b22321217b7b117b7b1127,0x2e1212330e0322fc3213423101210010e2115290b11050015002552520e52201,0xf1e231303220031b420e0322321342312313_0322100131b42008b8b22fc3210d,0x520e521e010f5015250021e52520323001331b42a11df21d221d11d221e92200,
0x1c520551ca510e52d050015220040f6c0520f30f20f5a5510e51050015250025,0x2200122100211e255128d2ac50510552500255200f5715df525205001551c40f,0x1100220a1e155104305001125000e520e520500a0e530f5500225a510e5160df,0x12b22b0022be33dfd33df2b7c22550015152525251e20e521100ab011464df,0x4231b08c0013238c70f22eb2bcc2beb12b12b260f22beb50f2b7c2202bf33df1,0xb101f2c882e188b8280f4b344df14b3da5ca2e14c4c1fb4b614b1431e0302313,0x4b13d90f5ca1e154b14b43882e189b8280f4b10f14b3da5ca2e1dcdc1fb4b614,0x40e231b0032c2c330322c22c1314239b1e0ec3023134231b004d114d4d08b022,
0x526b6b320df0d1e03023134231b1e0354df3023134231bac310e0a0f3020e343,0x3c00554df8b02235a06b116b6b5d5d6b553c0df16b1431e0454df8b033131e6b,0x20012211e922112150e20e121210ec312312112d2d5d11290bbc0cb0fb0f005,0xe33c453c3caa2313030031b420e0323134231b2313030031b420e0323134231b,0x13238c70f22eb2bb44df2beb12b12b260f22beb50f2b7c222b2b00ab0e3000,0x342310030330411df564df301140e2012100121e0b1152121e0302313423108c,0x120e12200120e121190b00954df301e300043df31140e29c9c00854df3023001,0x20d9c9c00a54df302300134231b050025001557c2211012122001211_521190b0,
0xf0e23e32131310c429b1052500155143df22032300134231b00a0f3033001142,0x25b6c10015b6c243df5b1225b5bc0f5bc44df5bc0f21c25b15b15b1c8b5bea0d,0xc23001331b420323130031b421e3343df32200ab333ce15df41805df4105b26c,0x32322130031b427e32200ab390f33ab535df41410322f
]
def wsa6_10 := unpackWords wsza6_10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_10 : LevelN true rawTarget 6 dsa6_10 := levelStep_fast (nx := x5) (decHints (toC16 paa6_10) 2111 wsa6_10) conf l5 n5 rfl (by decide +kernel)
def psa6_11 : List Nat := [
6422750,22544630,25166070,87687414,25034998,22282486,22020342,87818486,19529966,20709614,14156014,16384238,87949550,1704158,254,
18088158,1966302,88080622,10748142,12845294,16515310,19661038,12976366,1442030,88211694,11927790,13238510,88342766,3014894,16122094,
18481390,13369582,19267822,538575054,10354926,262382,88473846,22151414,22413558,21496054,88604918,25297142,25428214,20971766,13107446,
88735990,24379638,5243126,88867062,21233910,88998134,89129206,17170678,554041574,25952502,23724278,89260278,6291702,21758198,89391350,
23855350,26214646,19398902,1179894,538050790,89522422,26345718,26476790,786678,537657574,8257782,1077018854,1442038,9961718,18481398,
26607862,524534,89653494,1835254,5112054,1442022,1077805286,18481382,1074004198,3758358758,4718842,4718834,28442874,6029562,43909370,
69730554,17449091314,89784572,29229308,565444844,84670,84734,84798,84862,151482,806835,84926,3691702,21694,84990,
43966,306094,85054,151546,85115,23479,85182,85246,85310,85374,159866,85435,12076135,17519,4741814,
23230,39230,85502,85566,44030,85630,85694,44094
]
def dsa6_11 := unpackStates psa6_11
def paa6_11 : List Nat := [
4,1,7,2,0,31,5,71,72,63,3,89,61,51,41,76,80,25,20,6,
70,18,39,16,10,123,145,30,45,35,64,128,14,155,162,40,12,11,283,284,
29,65,107,98,205,317,97,154,126,32,174,1110,95,109,575,168,73,218,135,441,
22,151,60,199,576,1111,28,442,103,221,34,86,24,1562,577,36,82,1053,230,340,
409,122,23,83,13,27
]
def wsza6_11 : List Nat := [
0x4df0120113005421020_113007d4211e44df0120113007d4210e0202211300542,0x5421020113005421_022364df2011300342100e2011300342102011_3005421125,0x204c311300542100e2011300542100e2003113005421020_1130054210201130_0,0x1960df4c4cd12df230dfad1020113005429d2e08d000e2020303031b05423310,0x1b21b1131b0c1b1bbc0c2132fc0df1e3464df331131bf0df13e3663114cad4c1,0x11dd00bc42630df05c02011300cd4210bd0113040054bdab0102011004005421,0xb1131b0c1b1bbc0c2331e0fd5c012ed0211300303d504210cc0110e054cc1020,0xfdc215b3b5b11ec5bdc5b5b00fdc3b11bcc1b111c1b0c1b1bbc0ccc1c1c11b21,
0xb30f210e2b220f2b2b1132b20f443df10f2b2b4b10f615b25b115b5bdc5b5b00,0xc04005450fecec6c776cfd5c7126c7211376c30543df4b730f240f7271136c04,0x54233abab0060f3e00e203300d26df420e0540e2102011300cd421050f011e,0x30b4643df10e0113020b421820113005bb2ab010203100400540e29d01020113,0x310841df011306b0b428820fcfc3005bb2b20dfdb1020dbdb3005421020118b0,0x52c200109c0df22030302b3054210e0113005480f009920fcfc70f097c6b0b4,0x1820113005bb200110e022030304d338421e020117b007c90f8490f00201130b,0xe288201130b8c08c200201130b052c210203c3c30b052c2183b0113005bb80f,
0xbb0f215d201130c0f0bb0f3b1020a0fa0f30b052c2ab50020310b0b8c58c08c,0x1f21020113eb3801f215df0ff0f2206118beb67ce0fd0f303dd0f615d0011302,0x2011300542102011_30054210201130c0f0b4743dfebeb10eb2203eb3eb2b3380,0x203c3c3038420b0b1e011332c22c2ab011e01004020b40e210e0113320b4210,0x41ab4e022311e040f16df4141fbfb1e022117b007ce0f4343000e20113038421,0x30300336b36b6b34200dbdb209e3df20220330303833425e0117b7b00b26df41,0x4207701120207230_37033874b6b34200112002303036bc31df3421e011202002,0x36df42004d2421e820823038bb34b3bb2001120023030384b3421020303c3c38,
0x2e36b6b3cf4df344df323231e099221e03097c236df432b3431e0110e0233000,0xb520df6d2b4b4b6d4b4b36dac00d0d0200220023003014df35c954df039c009c,0xcb54df739c779c2e34b4b3005df444df323237740f7ac2b11f2c44dfac4b34d8,0xe2008d00110020e021f1e0332847144df0340e270d0d7277227723773b14df35,0x12843df02113dd0303d1d0421e060f00111e021f1e0136df420047244df0240,0xdbdb0200220023003904df31f54df037b007b2e36b6b3635df644df323232e01,0x91d00102011304201d10943df22011303305421e9242df22939392b391d31f20,0xc12df31132d2da43df1f0df20020e09900117b0436df40e3491f2919113931f2,
0x22fb2233e2b43df22715dffb0e233664df3323232332324e32a1fe20df12d22d,0x5441f9b0209b9b3005422010201130_054220103b0111c00543b3b0a11df2fb,0x1c00543b3b033117b11e3cb8baa33161136741df61151f6651f1e61041f0118b,0x6102011304010201_130054222e01c0df022117b00e80df43805df4300103b011,0x2011300542ab01099342df6b0df008b10066400546fbfb1099001170f069c054,0x43df8bbbbba43ac301a1130eacb8ba326161130e6e64df66110e68b631e6100e,0xb9b300540103b0111c00543b3b010201130401161f61f1d43df211ff64df3acc,0x411fa5df141a113aa404161130e611ed771df641e6102011300e43df409b0209,
0xb9b300540102011300544e022117b04c0df04340e54df03a131041411a13100e,0x4df081fa71fa0cb0cb071f1b054aa0cbcb1020113005422010_201130409b0209,0x1020113005422010a0180dfcb11cb0054aa01020113005422081f027
]
def wsa6_11 := unpackWords wsza6_11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_11 : LevelN true rawTarget 6 dsa6_11 := levelStep_fast (nx := x5) (decHints (toC16 paa6_11) 2006 wsa6_11) conf l5 n5 rfl (by decide +kernel)
def psa6_12 : List Nat := [
6073402,135610,90313142,6427038,4542,266670,90444214,1184182,790966,8262070,528822,10097082,6952438,1447399,16127463,
6297078,12233974,44279,3163318,540034214,17591,279719,85751,143734,12663,274791,85815,85879,85950,86014,
10489654,6950710,3902,266030,17174326,1183542,790326,537661222,8261430,528182,5115702,86071,17662,1197302,804086,
8275190,553191,1080427686,1073874086,3146926,12190894,48104615,1075840167,27657391,13108391,5244071,21759143,8859550887,537658535,8258743,
1442983,9962663,525479,1836199,5112999,5375162,1967262,13239470,3015854,1077806246,11274814630,17726,10765614,17790,12862830,
553255,1527911,17854,13387182,44350,555483950,36569910,573440806,7602990,3146542,27657007,537658151,525095,1835815,1704734,
830,11928366,538575630,262958,4326190,27657006,525102,1835822,36700982,573571878,1180470,538051366,787254,537658150,525110,
1835830,1074004774,3758359334,525094,1835814,86206,90840118,7230,269358,90971190,1186870,793654,531510,5119030,44542,
306670,1077825574,13310,275438,1192950,537590,1848310,3758371814
]
def dsa6_12 := unpackStates psa6_12
def paa6_12 : List Nat := [
4,1,2,0,3,16,23,48,7,5,41,31,83,6,70,45,27,61,72,89,
150,40,76,115,51,32,46,24,1179,8,120,26,122,1149,18,285,81,68,154,80,
318,178,242,14,71,20,106,22,25,315,59,13,65,84,1161,443,1177,1180,1181,111,
141,97,44,28,369,10,1151,127,91,9,581,42,29,582,1159,249,179,1173,30,283,
1174,1055,1054,585,21
]
def wsza6_12 : List Nat := [
0xa01e1574df01a04b03aa000b19114b9a911a99a0e9a10f43df88011202200b38,0xabaa0b7c010a04b1003000b3aa0aa10a0114b000b3aa010e0a0aa114b000b3a,0xac2e0aa118c00053df216df34b0034b0010e0114b4ba8b3aa07b7ba0114b8bab,0xac114bacac442df91fa0011a00a4b04b04b7bbb4b3aa6e0118c8c00316df3131,0x24cec0df4c9c9c02e3780df0d39c971df43432320c32e13c10f3c23c0c3c1aca,0x34340f30c31103134320e31e1031330f3230c3110c3c0c20f9c9c1d4c9c4c44c,0xc11031343237c32103031342e31103134320e37c32b101031340e30c31e1031,0x11031330f32311031343237c32103031340e3110313432311992_211091393233,
0x802b150f50f10f3c23c301e1874df01802000b1080112000b301080112000b30,0x8b307b7b801128bab0ab0b7c0108021003000b301080112000b301e1974df5c1,0x202027bbb234e0112d2d31307c2e0882100303130e088112d0323010e011225c,0x10a0114b000b30115c5c13d2252b334340f125c1e0881e02032db230e0118008,0x8952b2260f60f2424223e0118c8c3130e0aa118c034b003010e0114b4b5c8b30,0xe92270f1e28992b22110e29ebbb42b2b42e2b950e2b112b42b42b2b42422422,0x2f61df7f5df4120e18952b0e1213dad1219b119b0e19b419d19b119b0e19b0e2,0x110e242490fbc4224228311df52b221280f4244ddb6c9b770df226c4b29a35df,
0x2a0f5d6c345df36cfe3df9b245df36c9b4120e18952b120e13d4224228952b22,0x2422b0f153df8952b22112424a80dfc31df422422b0f5d8952b2332112434324,0xf4ddb446f3df6c221e4891e411625df0e490fbc4224228952b22112424ebbb42,0x74df5b5bfb5bfb5b5bfb5bfb5b5b115b5bfb5bfb5b44234df6c3e252b4e2365d,0xddb9bcc4cc9dccd0f9bcc9b1dfd0fcc2270f1e2922920e922c0fc0f2e295b5be,0x6df226d2e21124246d6d4db8bb2bc52beb3deb2ebbb9bdbaddb2db4d9bdbbb4,0x1b664050e03100b301b0084df01b4640505066b00b30228243f0df42544224f,0x84df01b86c80df02b0203100b301b0284df01b8680202066b00b30e01b0184df,
0xfe0f5d0d8120df52b23320d0d24343242a0f5d4224228952b221124242eb1b03,0x4df01b5b6ad0fb09d03100b301b0484df01b5b65b0fb0fb066b00b30422422e0,0xbf0f80f48c0df96020f3ab5b1b0684df01b4640180df5505066b00b301b058,0xe6094df6646566cb66b006655001c0040e0313000b4650e0494df00405066b30,0xc422112c224244c1dbd0f3df1f35df3bd141e101f194df01f19656140e104650,0xc2c74474774a911f94770e411f15df0e44c1d42c2c472c2c77dcdc7a911f9552,0x894df01b4640505066b00b30742df2e021f004040505056b00b30447f3dfbd2,0x3100b32e051f3e04055003400b30cd6bdd6bcd4646b5056b31f66b41f31f6b1b,
0x6ecec667da84df6cb7d0e6ed664466ec6567d50e6cb7d6001b01c01b66405500,0xf10253dfcb700f1b1b770e1b4641b7451b571b56cd0471dfdc700f1b1e6fd3e,0xab0bcb7bdd7bcb4cb4050b58bcb41fab0ab0b0e1b770e1b6641b74551b71b70,0x6692e03148b301b01c01b4690e05566b48b300b0bcb01c00ecb40558b8bab4ab,0x4550031145df3884df003060ed00e64450842df066b045df350030e01b01c01b,0xf347353df6b4300770e040407450570557b76d611df530e060fd061f3df06604,0x7d3df70721f1e071c70040707061f1e05547b3431e0772e04074550707df5d,0xf5dcdddc5125df577144df445450e08d3df70751f3e0707061f1e0ef5df34343,
0x225dff0f77244df2e41e748d8d43f3df47ed74577571f571c75ec97ec1e5b84d,0xb3072e3df77a94df748d8d48f3df77fd3e7024df71f779791e4ff5dfc84df4,0xf03b08023b003000b303b0803b3b2000b301e3b4a4df03b80203000b10801120,0xe0883b3b2d0e35df3200303b0751df03b3b2288b307b7b803b3b28bab0ab0b81,0xb303b0a03b3b4b000b32e0881e0209f5df32db230e03b3b8008202027bbb230,0xfcfc5000b30660df453df4db8bb2bcebdf0dfebbbebbb81f03b0a04b3b00300,0xbc432e04004505057bbb530e090fcfc555c8b30553df0e0405fc003000b30e04,0x1e05a4df5e0124df1e03431d1c0437e04550034
]
def wsa6_12 := unpackWords wsza6_12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_12 : LevelN true rawTarget 6 dsa6_12 := levelStep_fast (nx := x5) (decHints (toC16 paa6_12) 2062 wsa6_12) conf l5 n5 rfl (by decide +kernel)
def psa6_13 : List Nat := [
14910,801334,539190,5126710,14814814,1445479,6032987,5377658,1969758,86270,4858654,9022,271150,1188662,795446,
533302,9854,271982,1189494,796278,534134,86334,44606,1224246,44670,831094,44734,306862,86398,44767,
44798,44847,44862,86455,6964846,1617577574,18031,804455,44911,1224551,44983,44990,86511,141550,23472359,
10479,1190119,796903,534759,86575,86639,10268662,45047,10268718,45103,45179,45182,144826,13758,2110906,
9875614,45215,86711,86775,270667238,2231783,271060438,2624983,134646,4026666454,6174150118,537005542,4295101938,4460022,3575,
1969623,3018215,265703,6295030,11668982,176374,45303,176438,45367,149174,18103,139638,8567,8574,794998,
8566,86839,86895,271057998,2622543,33686638,6685806,298976358,30540903,132206,4026664014,62814028902,12885034086,2416051302,1610744934,
1073874022,4295099498,15991918,1135,1967183,30671975,6292583,1180775,787559,525415,1967198,3015790,4064366,1967214,5506158,
1967182,176494,45423,133550,2479,2494,264622,2478
]
def dsa6_13 := unpackStates psa6_13
def paa6_13 : List Nat := [
1,2,5,4,0,3,7,6,23,42,16,51,129,68,70,122,106,22,27,20,
76,10,24,12,21,46,254,286,9,288,31,14,13,186,32,45,380,231,87,18,
243,249,83,444,445,114,53,1205,37,133,447,448,69,110,98,587,130,120,82,63,
1426,1206,101,123,1207,1209,11,25,588,589,1229,1223,591,1231,1230,1232,1233,1234,1235,136,
228,167,593,372
]
def wsza6_13 : List Nat := [
0x10b140e33b3b633613131840df9b140e3663b3b8b34133433b3633b3b1333c43,0x2df514c4c1e16120dfa711bd4bd1ad5ad54150e101210011e27111e3661e3134,0x7beb00eb7b7bc01df7beb7b7bab7beb7b5c7b0151001562a561dff80df5115a4,0xcd001b1b551b6c231df0e1b037b31beb00eb3430121220010e211fb15c11207b,0x1b1b03231bcd00aa43ab303531b653dfa033434303531b6c00a34301b51b006c,0x3036310334343036_3001340e30053351b6ca3a39ba40e3551b6c00842df34343,0x3920df3008c340e300633613139b140e366008b3434303751df3001143ee0df,0x43433b3533b3ba340e366008b3434303630013431b1b032300aa43035300a343,
0x1d753df1d59c10e9c015100156100d50d0010d3b3633b3b1343ab33b353a3b33,0xe00b2010e0ed06207010e00bdddd4b4b2da53df62a7045415953df853df51d1,0xc2011340400501034_0400558b4e0a7110e05b5010e062a7010e05b228b5e0711,0x5010340400345011e04201022004bb32041e0501034041e0c53dfb53df003e0,0x1df0443404003450103_40400541430e400451417c558b03430e400201134040,0xd5010e062a7010e05b5012e062a7010e00b0034045410e41e034045414bb450b,0x22b302001e2001b4df20222b4df22acac3d0200e22b03d53df30013430fd001f,0x2b4b4df2b2b001e2b002b442dfdb20300f00f333b4df330033cb2b2bcb0033c4,
0x5410e400340010f405410e40151001562a71101210010e262271100e2bacac2b,0x622711012112110062a70e05b5011e0122004d0062070e00b2011e01003404,0x22114d100912bc2012112110022110_032042414bb40062a711015115110022,0xedb390dfdbcc4101e220f3004320420e4bb40022110b00b206b26b16b8e0df6b,0x2bc5d0121121e53df0034045410e4003404541430f43ddb00cb0e2002b20db20,0x40022bb4bb160dfcc41034340452e4000b6b0b6b06b450df6b10e6b00220e191,0x4045414002211003_20424144bb0034045414002211_00320424144bb340030f43,0x43002e2000e201c2414240f00228b4df1e250f21e00e201c2414420df40f003,
0x70f11331e6006d0ab4df114bdb4df4b1160f100fb4df4b00664b7071c1c22461,0x12e30306ad0df360013313902df3c3430014b4b1104b06670f18c75d71c1c541,0xc4df31cbf11df3cb190f90f1180f80f113364b164b9e366008b338b6d341433,0x54b4b2d2d4b4c62a74c010f4154151e42df3abab36a0fa0f663361331a04df10,0x1062a70e010e01201022006207b0f0e010e0150380df110e062a7010e05b54c1,0x6207228c4df0213e00b015073e02a7072e0720702200cc4df2e0207070e0750,0x29bc0d0f010e0120102200b0f1e06207010e00b0062a75011e05b012200c0f0,0x207010e0ff0df0e10e211f0f1e1622711000e127c9b201022004d902ce0f2c09,
0x11f0060f2e071e10e00b2011220001f0050f1e0620e020e00b20702200e0f2e0,0x52df0815df0eb1df0731df0e10e21121f1e1622711000e127c9b00228b06d0e0,0xf53df95010e062a7010e05b5010e062a7010e05b3d020e0cb20031f2e020e020,0x3df51151162a711001515117c9b201022099092c2c90241f28cbc5dd0f010e01,0x515117c9b558b4e0a7110e05b20111e0620e050e05b5070e0ed0028c7010e006,0x7dfbfb7d1ae3df1921f1191163df17d21192110e211992e1251151162a711001,0x101009d9d651f55ba715b680df05b9b8d8d0b0b651f20b0710b226b00b9b6b0b,0xb36df2900605dc50a0911019d011e02c92c96095cdc020e01901102218d9fbab,
0xdf2911f921e9604df1901f91df3dfcb231f9cb1fbfb1c0f91f0f191e19bf3df1,0xec08020880cc2020e061f5010e062a701002010223e06207011e02e9dcdc9de3,0x88ecec80241f20880cc2020e0261f820e022bd4df8000e4df00820f80ec2e4df,0xc433883fcbe3df385e4df3fc8871f83233838331e280d30df233c4320e022800,0xdf88044df022039d3df838ed4df33fc3e3df386e4df3fc8871f8322e31e24033,0x4df883e4df88ef3df827e4df8223d3dfababad4df2cd4df881f1e4df81f8dd4,0x2e85c5c8ee3df284e4df821e87
]
def wsa6_13 := unpackWords wsza6_13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_13 : LevelN true rawTarget 6 dsa6_13 := levelStep_fast (nx := x5) (decHints (toC16 paa6_13) 2137 wsa6_13) conf l5 n5 rfl (by decide +kernel)
def psa6_14 : List Nat := [
86974,146166,15095,33686814,6685982,132382,6174147854,537003278,12885034262,2416051478,1610745110,1073874198,4295099674,17958174,1311,
3015951,263439,6292759,1180951,787735,525591,1967390,5506334,87038,87102,176542,45471,176622,45551,176670,
45599,45693,45694,160122,87163,41975,42039,42095,87223,87287,17313063,142646,11575,13249831,273703,
87351,87415,87471,87543,87607,87671,87727,93593895,139566,8495,93724967,23732519,1188135,794919,532775,
87791,87855,87927,87983,176950,45879,177006,45935,177054,45983,45751,1445095,10882270,88055,278573,
42173,88119,88183,146038,14967,1986654,88254,88318,46078,308206,88382,37093494,23462006,1441895,3670131,
12058742,14942326,5374074,94371958,30933110,94503022,37224558,21102710,14549102,16908406,5636214,21626998,7995510,42991738,28573818,
10879070,94634102,94765174,48234606,31064174,94896222,23199862,62128250,62259322,1077674086,8862302314,1614545010,28311674,62914682,63045754,
1619656818,63176826,63307898,63438970,63570042,3670134,6815854,20840566
]
def dsa6_14 := unpackStates psa6_14
def paa6_14 : List Nat := [
1,2,5,0,6,3,4,7,24,21,16,14,9,58,33,122,27,34,20,147,
28,18,29,8,272,45,41,145,42,126,12,13,449,35,37,116,32,23,1288,144,
250,156,1273,133,53,84,594,46,80,130,1452,225,1247,198,11,595,36,47,127,375,
218,277,105,31,22
]
def wsza6_14 : List Nat := [
0xb9e4df4b114bae4df4b1724b4003133126b2c1e69c0df77616164e0df1640f36,0xe4224c36df4411551df5154b4b14bbe4df4b172a4003153151e42df2e10e214,0x10e2100e12241101210010e2001172241104540_045000e42a0e404240040e200,0xdf1e272e201210040e2000e1224110220101e2bd4df20e02270e2ab0e2012100,0xd022002e1210e21e172245e122007b00d0e0ab4df1e1041e10220e01122008b4,0x12d690df012eb4110151001572a4110151001572a4110220e0223c2002200e21,0x110520e01155721e501510045870df112eb4110550100e507255ab0e5012d100,0x1511017121220010e211ef0df14c11200511515151172a43e155007b01e1a4,
0x1172241e106363df263df76001611360626180dfab0df00661e236017151a5,0x1322003862115010_6303002010220038_62032e0151001572a41101210010e2,0x500155363020040e20098b44291e205c55c005c54d5b03d53d03530013630323,0x6303531300630353_1350106303100100_0e107147c1b1b5316c1600630353130,0xe3005dbb5dbb0bb5bb140dfbb0063035313002211_0062032313386300_5010030,0x16c000ea0fb2acb01b5313501063031e0630353130063035313ab31063630350,0x3862031e0635011e03501063031e00e400e48c1b1b537b3446d6d950df6c0353,0x60e300201163030020102c6b06b00531360e300351319c501063030020102200,
0x33531350cb0acacfb2acb0cb00aac5010630300531360e300351319c557b063,0x201022003862033e0630353130022110_0620323133850106_303000e351311630,0xb0b43b33bcb0e4006300305313035_3001363032300132_2003862115010630_300,0x6b0231304540045000e4244a40b0b0e40bfb3b448c434437f4df30b0b7d1b0,0x6300ba5df305310e30151630013a11df50c550c5b5b50c78d10c555b5b002c6b,0x6300305313002211_0062003022bc321331000e2b0fb248c007d1b023132b400,0x3530013116303230_01322110038621c1211c1c10e211dc4df11c11e64df12120,0x33032300432244003862ab3032340331e29d6038620323009b3229b9b0038620,
0x2200302232131100_62310022006b022bc324211725df1102c1df825dfad01224,0xb463df3beb47c41f4df0e1595df0e17d4df10b0b2b5df1b0b0bbd3b3b4543300,0xf2eb47c411bd5df1101c0dfdd5df1b0bd224330b0b3b3b2e10b1b0b344df13b3,0x42b433002200005df3022321311006233a16df3100221cdcd110563df012880d,0xd5b72002200105df1b02232422f4df2b11b16df112b9c4df2b00d16dfad00122,0xf12d71df2b3300220323131100_623102001221223f4df5b225bac4df5b0e0224,0x23c1dfcc10231322031e038621e02201b234dd4f4df2b112bbc4df2b0e0744d,0x31231322031e038621e0220323131100623_120102201005f4dfcc00cc00844df,
0x1003022415df320411df515df302211220060e20022003022f05df3213110062,0xf30223233002452df615df3211220060e2dcdc00405df3022320022131100623,0x52df715df707712720070e2763df663df0db2db004db22db400db4224400505d,0x622dd863dfdc0323002213110062_3801210010e20011721e124071d720e700,0xe0b36df1e0729d21e0ecec0210110220011a36df1e1720e040320e300221122,0x22bc3200221311006238_01210010e20011721e12420ab202110028d815dfec21,0x3c9130e16b6719c072700172271007963df22092900760df922eded0098b2203,0x233fc5e3137b9130e11b6711b33fc1e3fdfd333c91313116738150f33fc5e313,
0x722710078b220929009b9229b9b0098b2200af4df302300120f22110010f00f2,0x2110010f00f2203233100132211_0038223e34c4c31007b913110067110727001,0xa64df61610727001722710078b22092900492230f30f0098b22032300120f2,0x322110038620322e05df23130022113800624e3a31df3322007b30d33e80df11,3289089
]
def wsa6_14 := unpackWords wsza6_14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_14 : LevelN true rawTarget 6 dsa6_14 := levelStep_fast (nx := x5) (decHints (toC16 paa6_14) 2196 wsa6_14) conf l5 n5 rfl (by decide +kernel)
def psa6_15 : List Nat := [
4718710,14418030,6422622,22544502,25165942,95027318,25034870,22282358,22020214,95158390,19529838,95289454,95420510,20709486,14155886,
16384110,95551598,95682654,1704030,126,95813726,95944798,96075870,18088030,48365662,96206942,96338014,1966174,96469102,10748014,
12845166,16515182,96600174,19660910,12976238,1441902,96731246,11927662,96862318,96993390,13238382,97124462,97255534,3014766,4029546574,
16121966,13369454,19267694,538574926,10354798,262254,4026794062,97386606,97517686,22151286,22413430,21495926,97648758,25297014,25428086,
20971638,13107318,97779830,24379510,5242998,21233782,97910902,17170550,25952374,30670966,98041974,23724150,98173046,98304118,6291574,
4032823382,6180307046,543162470,21758070,23855222,26214518,19398774,1179766,4027711574,6175195238,538050662,98435190,26345590,26476662,786550,
4027318358,6174802022,537657446,8257654,1077018726,1441910,9961590,98566262,26607734,524406,4027056214,37355638,1835126,5111926,1441894,
1076756582,76507119718,1077805158,1074004070,3758358630,63832186,43384954,63963258,64094330,3670138,3670130,43516026,10092666,65142906,43647098,
66060410,4301389914,6029434,2097274,4028629082,6176112746,538968170,12886999154
]
def dsa6_15 := unpackStates psa6_15
def paa6_15 : List Nat := [
1,5,0,2,4,21,24,22,6,34,29,9,36,35,26,10,62,50,30,18,
13,51,147,20,45,65,32,64,68,53,133,7,12,80,126,123,86,212,76,229,
87,42,33,103,97,215,14,167,61,107,91,39,221,219,139,319,128,452,220,382,
74,247,245,40,378,184,1247,344,275,255,289,290,143,66,92,19,1282,95,25,105,
1229,79,54,453,155,454,60,199,1283,43,28,72,31,1212,89,456,110,98,1258,1058,
233,311,256,433,374
]
def wsza6_15 : List Nat := [
0x325500263344c0212320011332600413e21100cb23c23300174df43e54df43,0x2641021200321133002bd4100cf4df201200321133002bd4104e2015df22d0f2,0x3211330023410212_0032113300234102_1200321133002641_02120032113300,0x12b00301f1133002bf0fe0f1021200321133002_6410212003211330_026410212,0x2300321133002641_0212003211330026_4102b12b00301f1100332bf0fe0f102b,0x3a2641021200321133_0026410212003211_3300264102120032_11330026410212,0x30b113331f000b0bbd31f1021200321133002_64121f2e211f1e2123232110e,0x6b16b0041f6b1133006beddd10861df1cd003cd113300cda63df552df100b10b,
0xf108180080e18338cc4dfdc0e00e81dc106b2d6b0041f6b2d2d33006beddd2d0,0xec0e31dc106b16b0036b1133006beddd10fd1fd0030c0df113300fdb63df871d,0x1200221e14d4df400226410a1a003a11336c00aa00f6c103130030e13351f300,0x71f23d2120032113300210f410261f9b9b200329b9b335d4df40022649b8b202,0x2641021200940df21e100210f410211df120f00320f11330020fc63df652df1,0xf4d11e2780df3d201971df2fc00322330f30f3300240f62430f021200221e10,0x107b17b00db7b11dbdb9d4df5d007b7b81f5d105b15b0060f5b1160f60f005b5,0xc10a1a00eba11ebeb6c00aa00f6c18b7b07b17b007b7b1e170f5d007b7b81f5d,
0x33005b50f4d103b13b003b1f1133003ba1f91f10a1a00eba11ebeb6c00aa00f6,0x3130030e13351f3033164df3181071700371133ab078e0dfab105b15b0035b11,0x21200eb211ebeb8d4df40022641c1f3b13b003b1f80f80f33003ba1f91f80f0,0x1330026418b8b22d1f3e212332211ed4df4122112641021200_32113300210f41,0x11011303e10e4df100ec1100e18b2021230221e170f4002264121f2021200321,0x10011b4109120082113300267c18b5b05b15b805b5b1e170f4d05b50f4d18b10,0xe1f4b02124b4b3211334b4b26410261f9b1200829b9b330031b49b021200321e,0x26d6df1f23c2336d6d0b1b43021200321e1000b1b41091200f1f2113300267c1,
0x268c12202f70df0e2323290f90f0e3726490f021200321e10026411e27c1df21,0x3e23232110e37d3941221e5112500cb25c50d0d003940d02120081b110d0d00,0x2f12f3240f12f4c08d1200321e10011b02f108d12003211dbdb00db1b02f1220,0x932f102651df29d9d32b11339d9d3932f18d8d1e4c1124c0032b3cd63df33002,0x32119c9c00267c109120032119c9c00267c12b2b0020e2b2232b32b110e3fb3,0x120081b1133001d21d102120031b113300268c102120031b113300268c109120,0x71700842f1133a0f0a0f7a0f103130080e133fc4df300041df33264df318109,0x19c9c0031b4102120031b113300268c18b60212301b1b1e12e4df1d0061d21d1,
0x1021200331e10011b4102120032113300_2641021200321133_002641021200321,0x13e4df400211b41071700331e1ab0142fab101101100331e10d4df100ec1100e,0x394ac02120c0c32acac330c0c394ac021200881e1008c18c18b2021220221e,0xd4df300ecdb4df33464df33dc03e21100cb23c2330022f434322120032acac33,0x4e4df40020c4df40403e71100cb73c733ab0fb4dfab3ab4e31100cb03c0331,0x224b4b2e233232110e3933411e21e51100cbcb551e05c4df40408b4e211301e2,0x30b4122001e23232110e30b3a80df411e20022fc0e2323223110e30b30b0b341,0xdc122001e23232110e393fb4100e2320c0c110e390c0c4122001e23232110e39,
0x412217d4199002299823911337c3377c133002e3130e1339e4df1e32d4df2e31,0x4df344df3fc8fc87e29f4df1e2323c233ee4df4337431e2001e233221e1ce4df,0x14df33d505df23ff3df5cfc315df25cfe4df33df4df336d4df30b105df0b3de4,0x13b3b0073b77fbfb37d83b113372fbc37fbbc3bc1262f62f2252f52f2e232231,0x520dfc0fc0f33be4dfbc37fbbc3bcc0fb0fb0f001e7878b0f113372fab3ab3ab,0xdf413b2412211f22003e282f1e2332e195e4df413b2413b3bc1f3b77fbfb37d8,0x3002bb41052c51500551e1005bb1c11e2d1f22001e282f1e21e1de4df41226e4,0x41051500551e1005bb1c1e1f4b4b2124b4b3211334b4b264171f202120032113,
0x30ba05df0b0b64df964df318181e2b40df0201332df21003223113300240fbb2,0x4b229b9b2e23223b04df30b05df23404dfcb1415df2cb0f4df33905df338c4df,0x300adf63dfe63df1051500db511dbdb005bb1c1051500601df51e100561c124b,0x1e5005bb1c1e0212003211330026_4102120032113300_2bb410ad1ad003ad113,0x1052c51500555c0e1005bb1c102d0f2120032113300264102e5115df1e52c2c0,0xcc5c0e1a2f0cc032df1b4dfa2f1012c01092f92f00115c0e13d4df100ec1100e,0x52b4dfc2f18b5052c515500e50e17e4df1c0055bb1c1b2fb2f0cc2ccc1cc00cc,0x831df2cbb1500d2fd2f5c0e100c2f
]
def wsa6_15 := unpackWords wsza6_15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_15 : LevelN true rawTarget 6 dsa6_15 := levelStep_fast (nx := x5) (decHints (toC16 paa6_15) 2553 wsa6_15) conf l5 n5 rfl (by decide +kernel)
def psa6_16 : List Nat := [
2418016370,1612710002,16913530994,1075839090,88446,88510,88574,88638,88702,88766,8830,5513822,270958,1188470,795254,
533110,88830,17278,541558,48254,310382,88894,3691766,21758,88958,23207606,7870,4071086,269998,13115062,
1187510,794294,532150,89022,271279,9150,271278,48318,274927,1192439,537063,2109947,18167,48382,17150,
1196790,89086,89150,89214,1444007,4589750,7997622,6817966,2238,1444014,264366,11667638,1181878,788662,1444022,
526518,1444006,22270,22334,4741878,23294,39294,89278,20845302,14422766,4862,99095262,12980974,266990,20976374,
1184502,791286,529142,2102010,89342,89406,22398,89470,89534,89598,89662,48510,6077818,6427550,5054,
99357614,267182,99488694,1184694,791478,8262582,529334,89726,39358,48703,14142,1446951,17175606,44407,17911,
280039,89783,11511,273639,535783,89847,89918,89975,90046,90110,3454,31198574,265582,6294902,1183094,
789878,63888428390,537660774,8260982,527734,5115254,48766,835190
]
def dsa6_16 := unpackStates psa6_16
def paa6_16 : List Nat := [
0,1,2,5,4,3,21,24,22,14,6,20,8,46,18,32,36,11,120,111,
101,27,59,51,12,9,68,13,34,33,216,127,97,53,133,44,383,63,1318,40,
1032,1247,134,367,198,85,1325,110,98,196,232,1455,31,7,16,28,26
]
def wsza6_16 : List Nat := [
0xe0015df1e0336011dc06607c7c1e1413b4df41166c636110e60e3113671dffb3,0x6c6e6db1e3831df32b1dffb33e6115df1e63311dc1e61e16c4dffb14b4dffb11,0x1050112022110740_1030112033224010_5011202209b40105011202211406611,0x1005540401252112_5221050112022401_08c0112022110740103_0112022117b74,0xb2b110740c0011500520200e24b40e055110b02240401030112255403b010502,0xe0115005202023c24b40105011201109b4010f40df0c0c0231df2b112b00c0c2,0x14240805df02105011201107403b0103021001e3ec4110401030112033_221140,0x5011201140103011_2033221140103011_20117b742e01c0df033110b00e80df1,
0x30df550202028403b0105021009d4df4110405fc112fca60df11050112011401,0x107001050112040e0115005202024b40e055110b0114040103011221140e0107,0x74ab8b0125df08babab4c4cbbab002b02b0db60e2b9c074abf15dfad58c0df,0x9c0743008b0225df08babab4c4cbb141df002b2b00668e4df025dfec4dd4dfbb,0x2955db565df4b4b22bcac105b0bcac105b08b0525df08b5f0dfbb302020330e2,0x20dfa111c150a57b20d5ac60e52252bcdb0d22544df26be61df2bda227d4df0e,0x332209b402d2dbb9c1df8b0925df08bbbbb302020330e29c4011222c1df1d23d,0x112033220740108c0112011074010501_1201107401030112_22e35b4010301120,
0xc0df6ba1b00992e29eb96b2c6b2c1ba1ba2e29eb96b5b0df6b2c1ba1ba001030,0xf25df50201109b40113d0130e011452df022401b1b073df1b0e13c36ba1b11d3,0x105021004009b42e0780df9015e40df051120020cc70401050112009b401055,0x244e055110b07c0cb4df42004200103011221b5b401280df36b11a1b2e0df03b,0x4df6b00cf4df2c1ba1ba00115005202023c24b42e01150500520200223c2ebeb,0x112040105011204005d5d054d4d550052002214df293d02db2c0db2e2ebeb9e4,0x3322110743301030_11203322117b74334e033110b06d0221142e54df42001050,0x1030112033224010_3020113322401030_1120332240103011_2033224010301120,
0x3403b0103021001e34040103011001e34012321120e30e2a20df27d0df750df3,0x600111e02020330e24b44e033110b06d022404200103011221e340103011201e,0x1120110740105011_2040105011204010_5011202240166c6361166821df0e3fb,0x1120332211074330_105011a0110740108c01120110740105011cd0110740103,0x7dcb81050112011074010e05055112011074010f80df03011203322110743103,0x1221155b4011c3011a5b115c05c73b0105021000b4df4110074018581128cb18,0x5005202021c24b42e033110b0b11fa4df4140e055110b011ea4df42004010301,0x921df5050202cc01050112009b40a35df105b0105011201140105_0112040e011,
0x40110152e0114011015020e01140118d015020e01e19d49dcc9943e0998d099,0x201141e010520dd23b0214040110150e0114011015020114_0110150203b0214,0x120332211702df7433010301120110_7401140110130201_0501120401140110_15,0xc73b010302100ca4df41107b74018381128cb187dcb810301120117b74010301,0xb1974dfcb2cb80033110b01142401030112211d80df5b4011c3011a5b115c7b5,0x20207b1c24b42e033110b0b1141403b2e0332100da4df411041401e833110b8c,0x55110b040401050112048e020422840e0110e0830df
]
def wsa6_16 := unpackWords wsza6_16
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_16 : LevelN true rawTarget 6 dsa6_16 := levelStep_fast (nx := x5) (decHints (toC16 paa6_16) 1948 wsa6_16) conf l5 n5 rfl (by decide +kernel)
def psa6_17 : List Nat := [
48830,835254,48887,48958,835382,18366,1198006,804790,8275894,1445543,5377722,1969822,11931310,49022,10796910,
49086,12894126,9278,271406,1188918,795702,533558,35646,1531943,90238,90302,49150,13418478,90366,1705502,
1598,13239854,538576398,263726,31327798,568198694,1181238,538052134,788022,537658918,525878,1836598,1074005542,3758360102,49214,
311342,12094,274222,49278,311406,90430,6014,3020654,268142,100931446,1185654,792438,530294,5117814,90494,
14078,90558,49406,311534,1077825702,49470,573750,13374,275502,1193014,537654,1848374,3758371878,15422,801846,
539702,5127222,1447463,5379642,90622,9918,272046,1189558,796342,534198,39422,38270,90686,7294,1973342,
269422,1186934,793718,531574,2104442,90750,22462,90814,90878,49534,1229174,49598,836022,49662,311790,
90942,553703,23543,547815,543591,553767,527783,44151,90999,91063,5943,18487079,268071,42231,42295,
42359,7351,91127,1444071,42423,21105267,14551659,2683
]
def dsa6_17 := unpackStates psa6_17
def paa6_17 : List Nat := [
0,1,2,4,3,5,6,27,24,14,18,20,7,28,26,11,46,44,32,16,
8,58,36,9,22,120,29,97,34,33,21,42,57,198,30,81,37,84,101,51,
76,47,458,61,23,152,65,1351,80,1352,1059,1179,12,106,132,373,322,1426,1455
]
def wsza6_17 : List Nat := [
0x45df22c21df6c228b62002400b665df171df20044110b0113030104011201130,0x3010501122114bb301040112011eb830e055110b030301050112030531df222,0x799229fc1b2c8b620022924040242cbcb1e055110b0b113130e044110b011320,0xd7c5c1df0d7c4c2524c4c20e50e24c22e64df20e52517115b775b0e71775b75b,0x106b01120110830a0104011003108301_040112b01108301d370df47c8b7c0d1,0xe044110b030301050112230a0104021003030104_011203010c80df0112031083,0x30992299fc91b2c8b620022924040242cbcb1040112030e0114004202022d30,0x1040116011083010ac0113d0310830106b0112b0110830104011203_01040112,
0x3dfb5d1fbe71df5dfb1040112b0110830f50df2e04d004040e02b0690dffb083,0xc811c50116bb110c00c8a010406100310830aa006d3e042e03408301fb4fb11,0x32b0030a010500100314bb301050112b2b114bb30a8105061bbbb194df0c10c0,0xe011400460602b1c6a0df2d30a2e044610031c74df310030e044110b011b74df,0x48d3430e04d00110040e07d1e06641c894df3432e0110e046600aa4df344fb30,0xbc30104011200bc30a0104021003030104_0112032e06d00111e07d1e0ba4df3,0x1108301050112055_2211083550a01040610030301040112b030a01040210030,0x6bb110c00c8a010ac02100311008301dbacdb112dbcc1db8e0dfccdb106b0112,
0x173df202021c27b32e06b6b110b011a74df32003010501122116bbb3011c5011,0x110830106b0112030104011200bc30104011203ae0209a4df322db30e0110e0,0x4202027b3010401120301b7bdcdf0dfdc2dc7ba0104021003110083_01040112,0xc7b301050112b2b114bb30a01040ec1003110eb8301040112b011eb830e01140,0x111e0424df1e0348d343b032e0110e046600344b50df30e011400460ec0eb1ce,0xe0830df2020eb1c27b30e06b6b110b011320030106b0112011eb832e0655df00,0x7115b775b0e715b75b7991e21b2c8b60e290924040240e27e020322db30e0110,0x3010500752df116630a010400161df6100303010401160_3010501160556630_1,
0x5522301040116030_1040112030104011_2030e0114004606067b30e044110b03,0x3200105011221e530a0105021001e5303012521120e50e24c25750df51050112,0xdf3c53c113c3c9d0e5440df3c00111e02020550e27b34e055110b0580df02230,0x6630104011603010_4011203010501120_5522301040112030_104011203013c530,0x6b0112030a01040610030301040112b030e055110b0303010501120301_05011,0xb21e10140242212c1dfad11b58b64b224b0e29429d9b224b273df901df67b7b1,0xb63b2f06df228c8c0e214b2c69b225cbd4b59b63b3b110e21242422111b58b63,0x9b5c225c5cdddd5c4b54b59b69b63b3b4b0dfbb0df42240e292424cd22cd1b58,
0xdf0144042030e01e1ed01402030e01e1da5df01402030e042240e294b2ced0df,0xe03030e01103b3b001043b43b202303b07b826df0201e1fd01402030e01e1ea5,0xdfcb150200eab11b50eab71e1014020301e10b5df01402030a020e19c5df0140,0x66c21e12b5dfcb14064ab22abab16c123c0df373df5d20df69c6ebab221e11b5,0xb14b54b2c9b69b62e21cbbd4b473df4b59b69b6001e1ed0140242211ad11b58b,0x4420e715b9c1b522081df42421fd0240240e26cccdb1b28b6590df28c8c2e29c,0x141124420e715b9c1b524141141775b9c711b50e142
]
def wsa6_17 := unpackWords wsza6_17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_17 : LevelN true rawTarget 6 dsa6_17 := levelStep_fast (nx := x5) (decHints (toC16 paa6_17) 1913 wsa6_17) conf l5 n5 rfl (by decide +kernel)
def psa6_18 : List Nat := [
11930219,264811,21236339,101714547,1182323,789107,526963,91195,91259,91323,46135,15159,46191,18223,91383,
91447,14559335,10359,11937895,272487,10102899,91511,91575,91631,91695,91767,91831,91895,91951,7151,
21240807,101850087,1186791,793575,531431,10099691,92015,92079,5259111,540519,92151,92207,42487,42543,41591,
1446567,3674803,5255463,536871,92279,1461671,1449319,92343,41079,5251175,8311,270439,532583,39479,39543,
1449383,1534183,1074024677,14158159,1077020999,1444199,7997813,282925,1200437,92477,92541,42621,278701,1196213,2113721,
92605,22525,49847,545127,23351,547623,92663,2807,264935,527079,1837799,92727,49911,5259175,540583,
545191,92791,37943,10615,272743,24914279,92855,39607,92919,92983,93047,6819687,3959,1445735,266087,
11276135,93111,93175,93239,93303,807475,39675,38331,42655,39735,93367,554407,49951,4337391,798455,
536295,5343,267471,1184983,791767,529623,39775,38383
]
def dsa6_18 := unpackStates psa6_18
def paa6_18 : List Nat := [
0,1,2,3,4,5,14,8,6,27,26,7,18,46,16,33,58,12,21,1474,
37,20,197,11,30,131,214,9,144,41,166,1469,233,460,36,150,81,28,53,1379,
459,120,381,451,61,68,60,39,65,601,290,253,1471,1084,142,366,1080,1518,1043,1473,
113,165,291,153,1064,603,431,308,1426,1044,1378,22,23
]
def wsza6_18 : List Nat := [
0x31123370e6c13b7ab1df51b313210e319931990b513117337dcdc313b7c11df5,0xb52211ab1330e2b1222b9b22131122510e91990b52211ab1330e2b1222b9b221,0x2040101120304010_1120304010112030_403311232332231e9e74df93392b9b0,0x844df10e50d9b8c13020101140115510c3087c0e5b1744df20e5fc9bec20e103,0xdb1ddb1ddb0e1030204011302010400e103020400e1030204051215512111c1c,0x11400e103020400e103020400e17b37b77b2d7b1b0211030e040400e1db3db7,0x27c11b70df7c0e10c50200e5b12c5fc573df3a23d9ca11aec0dfb90df3d30201,0x4d11840df4d3020101140302010_1140110c0c3302ab00e5b1222b9bec20e1030,
0xb3020e0110320402233852df0e0114040502210114_03020e0110320402230201,0xe28dcb7d6d722315d115d111c1c2c50d673df8c1302010114037b77b17b112d7,0xe0320110030202b50df403223aa9cacb2870e28dcb7d6d7223223aa9cacb2870,0xad0669d06604b06b4028281e10130204030201011400e103020403020101141,0xdd0e06333c0a44df4cbcd02211550011c0dfed5df01050bd4088664b6b6b4b1e,0x4b224078781e101302044e0206b0e0ad0e06333c0b44df4cbcd0223e0206b0e0,0x40661e0434df0664c066030302400221e00e64b773df1e0dd0668b06605b0df0,0x1302c0df0ed0040401e101302040110e01032040a21e1013020401e14c013020,
0x6030302400220531df022e030ac0401e101302040110e01032040a21b020e10,0xb20ebeb00330241e02f24df0e02404062261e0fd06030302400220661e0a14df,0xcf3df02d36df0201b1b3003200e2a52df1e04b5df003300e240e0eb030eb22e,0xe240e0290df0b61df30e210f6600914df06600f066204df0338e5df03300e240,0x50e1770e312c5331b3bb33bb7bb2e3bb2c5331b0bc3210f110011335f5df0300,0xb0873df0500bb001e54040123211230e2b10b52b9b1030112040103011_204013,0x1030112040103011_204010bc05c01100d70df0e5c4010bc05011001e5401b0b,0x301221204020f0e0fd0e0631e0973df3c3c4077118b0150e011ae5df01fb0224,
0x4040f30f40f30f1101501411dfed012240110130112041e0103112040a21101,0xe0104b50f01004040330e00e104b50f011722df2240771b0110153e010505004,0x3260f20202240a0e36df0220f2e0500df1df1f5df00acac401101501122401b1,0xd90df0022407780f070f331e0603260f20202240a0f36df0280f070f331e060,0x40114c013011204011cb5df013303112040e01190f013011204031e06d40df4b,0x1013011204011eb5df0130112043e0103031120024002201b0118b0130210040,0xdf01fb022401100f013303112040e01190f0130112040119d0130116b6b20401,0x110504b00a0f00e1a73df022407878118b0150e011fb02240118b0150e0113f5,
0x1b3e010504b00a0f01fb0e040401e31b0118b0151e01b73df0e04043e0168b0,0x223c0f40e0081df3014c003020202911df40110150112240113c5df015011224,0xe23b8103011204012321_123220b53b0e83311ab13e83b800730df3018b5e0fb0,0xbab30e211232323220b52020df3b8105011224010301_120401230e23311230b0,0x3773cc230df21ab00bd24cc2202dfbb8cd0f22b0f223232f50df1e23230b5223,0x30b5223b83cc23b0f2311326b6b22924df2332c73df7f5df22330b5894df37a3,0xb5223b8223311ab13e23b81350e122330b51e313311b3210e310b51e31232112,0x3010201140123211230b5223b81132230e2323220
]
def wsa6_18 := unpackWords wsza6_18
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_18 : LevelN true rawTarget 6 dsa6_18 := levelStep_fast (nx := x5) (decHints (toC16 paa6_18) 1919 wsa6_18) conf l5 n5 rfl (by decide +kernel)
def psa6_19 : List Nat := [
93423,38431,46263,46327,23599,15215,46367,50047,39863,93495,1447015,42743,42807,1450471,50103,
312231,93559,11383,273511,93623,93691,93755,93815,554919,13109159,5244839,1443751,9963431,526247,1836967,
5113767,4720563,28444587,538919,4340011,801075,554983,538151,21819,93883,537767,4338859,799923,21883,93947,
536039,1846759,4337131,27667947,798195,537669091,10747,272875,1446247,27005287,4723059,807603,94011,94075,94139,
817587,39931,38523,1783,263911,94199,94263,1847,263975,50167,50231,23023,1202663,37231,3375,
1183015,789799,1445159,527655,36527,22575,1461735,94327,94391,14428135,10231,12986343,272359,94455,94519,
94575,94647,94711,94775,2359,264487,94839,94903,94959,7087,20978599,1186727,793511,102898599,531367,
95023,95087,95159,23735,36591,95223,95287,556071,36655,95351,95415,95471,95543,95607,556263,
556327,1449767,36719,95671,95735,95791,39991,95863
]
def dsa6_19 := unpackStates psa6_19
def paa6_19 : List Nat := [
0,1,2,3,4,22,5,14,32,20,9,11,26,12,18,8,142,6,76,25,
7,33,91,46,196,64,44,1384,1386,1388,1389,110,81,16,90,78,17,34,55,51,
65,165,127,13,37,77,314,193,38,82,24,29,21,10
]
def wsza6_19 : List Nat := [
0x321220e1229b66c6b1060e0112240103011204_01030112040303b010e0214040,0x40565df10420df0123211239b6226c6b313b3132211d73dfc90df20e19b630e1,0x27070bab0bab777c6b4b4bd60dfab0e4b7c470df4b1101601122401101_301120,0x3e07078c3772002400820df7d0119c5df0160112240118c5df01301120402002,0x4040103011204010_301120403b010332d5df03210040401033cc5df0311204,0x20402210fb011204019c3ac112ac340df9c1030112040103011_20403b0103021,0x2a80df0e35e03202002402aa235e032020402bb32e0bc32020402533e030220,0xf3df4e05b2040409f4df02256e03220040403bb33e03202040280e33e0320204,
0xc5e033202b06b040f34df421b032e0bc3202040250e33e032020402a003300a,0x221b30e0110320204028000c1e03320904040e00c0033002b0204040360df0e0,0x3df87b288103011204011965df0130112040e08c2e0337702bf20df040af4df0,0x551c550b0b552b525cc5cc5581c850e1b551b0b0b2bb2b86b1b7b8c44df7b2e7,0xdf421b01a3a112a8ba8ba11b65df01301120405a1ca0e50b0b28d9a8ba8ba8ba,0x4040e02c00ecec002b0dc04042e03cbe04040244df431b0e02c9e02b02040144,0xf0130112042e03c3e05b5b00404040e02c3e05b0904042e03c00fcfc002b2b00,0x302772002401e20e34e04c302772002401e23b011075df01302100404011f65d,
0x30230df21120401e20b0b1211910e211e26b1d32e00d302112040220e34e04c,0x103002112040e02d2d0201df11904040123211230ecb19b6cb1d10301120401,0x40d54df40b00705df064e03d00331190db00940c54df4200605df02103011204,0x119005b4040805df02000e3002112040100e30ebeb20403b5e03d0033213e040,0xdd05df061e033119005b4040c05df023b4e033211e0404040b05df061e04d033,0x4010302011401030_2011401060221140_1030201142e0402df0fbfb1190e04049,0x320202842e0113030032020022aa242e0334d0901105b4040e05df0210602211,0x3f73df34c0d302772002e24010330e5df30631df01140401030201140e011300,
0x1100401030112040_1030112040103011_2040103011204063_0df0e0ad0260df0,0x1030112066401030_2011401030112040_10301120403b010302100404010e50df,0x33211e04040f54df40b5e0331190db040e54df421e0301120401030ebeb2040,0x2211401060201140_1030201140103020_1140e03311904040e033119040403b4e,0x6640401030201140e011300320202840e011300320202840e033001140401060,0x48e0765df003320e0db02540064df42980df0e0110e0330202028401060dc011,0x301120401030201140e011300320202840e0331190404010301_1204010302011,0x20202842e033119005b4040021030112040_1030201144e0331190db040420010,
0xab772b4b4b2be44df4246d00b1b1b5c1b350b82bb6b4b7b87b27b8005d5d3003,0x4010301120401030_201140e0331190404010301_120401030201142e05c05c06d,274731298
]
def wsa6_19 := unpackWords wsza6_19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_19 : LevelN true rawTarget 6 dsa6_19 := levelStep_fast (nx := x5) (decHints (toC16 paa6_19) 1736 wsa6_19) conf l5 n5 rfl (by decide +kernel)
def psa6_20 : List Nat := [
17399,556519,50335,540903,3167,265295,1182807,789591,103156823,8260695,527447,11142183,1442855,50487,40031,
14831,22639,13151,95903,95967,1450535,96055,96119,11063,1452839,273191,96183,96247,12343,274471,
96311,96375,46455,96439,42871,96503,50551,312679,96567,16521959,1448679,96631,16951,279079,12279,
274407,34615,14166695,10935,12855975,273063,96695,16394791,10807,10758695,272935,96759,96823,96887,46519,
96951,97015,42935,97079,40119,97143,97207,97271,97335,97399,97455,9583,97519,97583,97647,
46575,46623,97711,97775,50591,50671,18399,10749519,50735,50799,10159,34671,6959,97839,8047,
97903,97967,98031,46703,98095,98159,42991,98223,38575,98287,36783,98351,98415,98479,46751,
863,9951,18463,50847,18527,50911,13407,63,50975,51039,12127,46815,51103,46879,98527,
14175,40159,46943,38623,40223,8863,23647,47007
]
def dsa6_20 := unpackStates psa6_20
def paa6_20 : List Nat := [
0,1,3,2,4,50,14,18,5,33,19,35,6,185,163,9,21,105,128,192,
220,20,8,66,131,142,32,1395,292,12,139,172,1426,1474,54,164,60,49,313,25,
360,319,376,87,26
]
def wsza6_20 : List Nat := [
0x1d04022000c3e0202022303042e0200230303fb42e02211ab00eb4040f05df03,0x12e02022311e040402210e02022113040e00c3e020e0a24df1e03300274df4bb,0x4045b115df011e02022113042e02200110e0eb4040015df0312e02211330040,0x1e0374df4bb00835df0345b215df09111e02000e230303fb40e0ce3df3e0113e,0x99662c2c1e0474df4bb00935df0345b315df0904d3df0e0475df5e099661c1c,0x4040102030114010_20113044e08811abab004045b415df0805d3df0e0675df5e,0xdf6200266300304c3c0401020113040102_011304010e020113040701020e031,0x211300304c3c040115c0120113040115c012011304011485df0120113042e0b4,
0x20113040102011304011c95df012011304070116c012031004042e0780df1200,0x2011304010201130_4010201130401020_1130401020113040_7010203100404010,0x102011304070116c01203100404011db5df0120113040102011_304011fa5df01,0x10201130401020113040e0183df6062083df026630030330407c7c6020663040,0x31130402b0102011304070102_0310040401020113_040702b01020310040402b0,0x2011304010201130_4070102031004040_10c80df0113040401020113_04010200,0x1304010201130401_0201130407010203_1004040701020110_0404010201130401,0x2011304010201130_4010201130401020_1130401020113040_102011304010201,
0x4010201130401020_1130401020113040_1020113040102011_304010201130401,0x10b20b113acba10b20b113acba1020113040102011_3040102011304010_20113,0x20e04040108c0201130401020113_04010b20b113acba1020113040102011304,0x3113040b02df3b1020031130401020_1130401020113040_102003113040771e,0x1020113040102011_3040102011304010_2011304010201130_401020113040102,0x1020031130401020_1130401020113040_1020531130401020_113040102011304,0x5df0020203030401020_1130401020113040_1020113040102011_3040102011304,0x3030401020113040e04c5df002020303040e011ab5df0120113040f50df2e04b,
0x116b04010201130408c0e020acac3040e010201130409c06c5df09c2e30df20,0xb514bc20df4b1134bcc4bcc4b2b01020bcbc3040db0961df0dbdb2a1df040102,0x3b3b30402b0102011304010201_130401dc970dfec113ec552dfdc1525116b57,0x3df1525116b57b5152511357b519b29b1138bfc8b1525116b57b5532df3b3b02,0x19b29b1138bfc8b11b81b111b0e81b1b0d11b80d28
]
def wsa6_20 := unpackWords wsza6_20
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_20 : LevelN true rawTarget 6 dsa6_20 := levelStep_fast (nx := x5) (decHints (toC16 paa6_20) 1537 wsa6_20) conf l5 n5 rfl (by decide +kernel)
def psa6_21 : List Nat := [
47071,991,48415,98607,98671,98735,36847,98799,38703,98863,43055,98927,98991,47151,99055,
99119,99183,5295,99247,6319,34735,8111,51183,51247,51311,99311,99375,47215,99439,99503,
9647,99567,5487,99631,36911,99695,36975,37039,99759,6383,99823,99887,37103,751,13231,
11887,47279,38767,43119,99951,100015,5871,100079,100143,47343,47407,100207,100271,6511,100335,
100399,43183,47471,47535,1519,1967567,100463,48559,100527,7919,100591,51375,15279,9071,100655,
100719,6575,100783,100847,37167,100911,100975,101039,9455,101103,101167,101231,101295,101359,51439,
10355535,262991,4326223,27657039,525135,1835855,101423,101487,101551,101615,101679,5103,101743,101807,101871,
101935,101999,102063,20316303,37748879,104071311,37879951,104202383,27394191,175,104333455,104464527,24772751,18088079,1966223,
102127,102191,12207,5551,102255,47599,102319,102383
]
def dsa6_21 := unpackStates psa6_21
def paa6_21 : List Nat := [
0,1,4,2,3,30,5,18,29,62,26,60,14,22,61,50,80,65,84,155,
95,94,81,167,135,54,8,51,73,39,24,40,206,78,140,17,128,42,77,67,
121,74,88,6,148,91,34,37,87,184,170,103,274,247,310,385,352,185,105,131,
11
]
def wsza6_21 : List Nat := [
0xc02013631130e60e3ac37d0df5d613631130e60e3ac365d4d14b44b1134b9c4b,0x4011302010bc0116d020eb01b04011302010ab0110020106c01130201040111,0xb81848116b85b85b81b0401130201510f511353b53b5154511fb53b53b5eb01b,0x2070104011002020_1040113020107b0116b02020bb040113020187b811385b85,0x1b04011002020eb01b0401130207d010bc011002020107c01130202010401130,0x2c118d2ccc8c154511fb53b510ab011601df020eb01b07c01130202070383df0,0x110020201040111c020104011302010dc0118d02019ddcad113ad652df9d18c4,0x201b0401130660df020104011fb022e0db1b0146c041131c0304c3c020701040,
0x100202010ab0110020104011302_01040113020bb04011300560df2010ab01130,0xfcec022e0db1b0146c0411300304c3c020e0104011302010401_100207010401,0x949116d9cb91e0db1b01ab483df0ab112e04c3c022e0db1b0140e1df04113003,0x511fb53b53b5104011302010401_13020154511353b53b5bba4a1130ba5c8b0b1,0x7b8116b85b85b87515ab511553b53b5104011b01df0202070104011002_020154,0x104011bd0202070104011002_0201848116b85b85b8104011302010401_1302018,0xe60d4d12b7b2b1132b0c2b0c2b19491139cb91a4a1130b8b0b184811885b85b8,0x1130b8b0b12b42b1132b0c2b0c2b197c91139cb9cb913631130e60e31164df30,
0xd116b1dcd1d2d5ccd1deb0b1ba4a1130ba583df8b0bbba4a1130ba5c8b0b1a4a,0xa14dda4113a0b3a020df6c1df08b0bbb2b7b2b1132b0c2b2b683df0c2bbb2d42,0x3020207010401100_2020107b0116b0202010401130201_0401130200baa0bdb1b,0x3020104011302010_40116b02020107b0113a1df02020104011bd02020107c011,0xc42c11fb2c3b53b510dc0110020af1df01b0401130207010401_1002020104011,0x20209b9b005b5df1e04040303020107b0116b0202013d43d116b3dcc8ccc8c12,0xfcec022e08b5df9e020209b0e07b5df1e0441e030202077006b5df3e0403300,0x100662070ed01040111c020775e04004331e02004c3c0209b4e0404004303003,
0x2020701040310020209b010530df4403170df113033207010d02df8c0df60e01,0x3b57010ab0110020701040111c0209b01040113020701040e0161dff91df3100,0x10401130209b0107b0116b020209b81848116b85b85b8783df5154511fb53b5,0x10403100202070e05c5df005f0df0403300202070e011bb5df0140310020209b,0xa0df0e0403130df00202070e0104031002020700b07c5df00b99403300202070,0x20207000f0961df02a1df00f002020701040fd1002020701040310_02020704,0x166314e6ac10e67b0df4b14b44b4ba32dffd14b4b9c4b9c4b70ed010403931df,0xb1b014dd041130030fcec02070eb01b040310020207d010bc00d100202076166,
0x919490d199cb9cb9197b91139cb9cb972e0db1b0146c04311e02004c3c022e0d,0x70bbba4a310b0b8b0ba5c8b0bbba4a1130ba5c8b0b7
]
def wsa6_21 := unpackWords wsza6_21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_21 : LevelN true rawTarget 6 dsa6_21 := levelStep_fast (nx := x5) (decHints (toC16 paa6_21) 1685 wsa6_21) conf l5 n5 rfl (by decide +kernel)
def psa6_22 : List Nat := [
102455,102519,102583,102647,102711,40311,102775,43255,102839,102903,47671,102967,103031,103095,16394855,
10871,10758759,272999,103159,14166759,10999,12856039,273127,34807,3287335,10551,272679,14711,276839,103223,
103287,51511,313639,103351,43319,103415,47735,103479,103543,12407,274535,103607,103671,12471,274599,
103735,103799,40375,103863,103927,103991,104055,104119,104183,10295,12986407,272423,104247,104311,104375,
3283239,6455,4069671,268583,104439,18615,280743,43383,40439,47799,40503,40567,104503,11959,274087,
38007,104567,5252455,1189223,796007,533863,40631,3279399,2615,4065831,264743,41143,104631,41655,43447,
104695,104759,10423,11937959,272551,104823,104887,47863,43511,43575,8439,270567,104951,105015,44215,
556711,105079,12727,274855,105143,17975,280103,44471,15031,105207,45815,47927,105271,105335,11639,
13249895,273767,105399,105463,43639,47991,48055,3127
]
def dsa6_22 := unpackStates psa6_22
def paa6_22 : List Nat := [
0,1,2,3,4,35,39,5,10,34,40,89,107,31,6,72,18,126,22,36,
43,130,64,8,44,28,38,20,91,103,62,123,26,32,461,121,30,304,29,455,
55,51,11,462,154,605,606,607,608,609,24,97
]
def wsza6_22 : List Nat := [
0x308820401030113b0409b8103088204010701_12040103011eb04010db0112040,0x401930113b06b9197011206b91030fbfb2040163011204b6163011204b69b810,0x5b0107011004040107_0112040107011204_0103011204010301_1204010301120,0xc80df0113b040401030113b040103002113b04010301120405b010700100404,0x409b810308820409b550df803002882040e01070113b0407c01030210040401,0xb0409b5bb75df80e01070080040409b80010708820409b5ba75df80103028004,0x63011204b67c0e0cc0302c1b004040e0301b1beb04010db01120409b81030883,0x1120401030112040_1030112040193011eb06b919db011206b966301b1b204b61,
0xe0301b1beb040e0301b1b204010701120405b010450df0860df100404010db0,0xe010dc330202027b40e0db01b1beb040e0301b1b0c0407c0e0cc03021b00404,0x1030112040103011_2040103011201140_10701120401030fbfb2040103011204,0x1030112040107011_204010701120405b0107001004040107_0110040107011204,0xc3cfc7b37b3bcb27bec2ec7b0010dc330202027b40e080941df3300220202240,0xb40e010c22df33020202911df40e0c75df00105a0df0302200d84df4cb3c0403,0xb5003011250b500d75df0010983df4e0e84df48c3c040e010883df8c1e0208c7,0x40e0301120401030bbbb204010301128b114c8b1030113b8b4c8b1030abab250,
0x3003202020d40e030110c040e03300110c040405b2e0302c1004040e030110c0,0x22401030bbbb2040e0113003202020d40e033c52df01140401070221140e011,0x5c150df5cfc1c37b3bcb21c1d21d1c00110e0330202021c40e0880e033002202,0x7b40e0110e0330202026c40e0085df00111e03022f24df1e0f84df4cb5c0405c,0x4b6103011204010301_12040163011204b600110e0330202021c46e0302c0e02c,0xb011204010701120405b61030cb1004b64b619c39c11cb9c3d2d3d2d16301120,0x1552ba2ba2ba663011252ba2ba003011250b51030bbbb250b5167011204b610d,0x52526c0b5663011252ba2ba003011eb50b50b5003011891df50b50b55ba00302,
0x30acac250b54d510302ab550b50b51030abab250b51030bbbb250b0e51135532,0x56630fbfb252ba2ba4da1030cbab552ba2ba2ba1630abab252ba2baa83dfac10,0x11206b900110e0330202026c406630110c04b64b6551105551df330252526c0b,0x6b96b91bc7bc11140dfbc6d5d6d5d197011206b9103011204010301_120401930,0xb4c8b10301128b4c8b197011206b9107011204010701_120405b91070650df100,0x1930113b8b8d7d8d7d10301128
]
def wsa6_22 := unpackWords wsza6_22
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_22 : LevelN true rawTarget 6 dsa6_22 := levelStep_fast (nx := x5) (decHints (toC16 paa6_22) 1519 wsa6_22) conf l5 n5 rfl (by decide +kernel)
def psa6_23 : List Nat := [
1969175,3017767,265255,105527,105591,48631,105655,10679,4073895,272807,105719,15351,277479,49335,1447527,
16127591,43703,49719,49783,105783,105847,11703,13381031,273831,105911,105975,106039,40695,106103,106167,
106231,106295,106359,106423,12855,274983,106487,106551,106615,106679,106743,106807,106871,106935,106999,
107063,107127,9527,10364199,271655,107191,107255,107319,107383,107447,107511,103547479,37618263,103940711,20709991,
14156391,16384615,1704535,27394647,631,104596055,18088535,1966679,10748519,12845671,16515687,104727143,19661415,12976743,1442407,
24248935,11928167,13238887,3015271,16122471,105120359,13369959,19268199,538575431,10355303,262759,107575,107639,107703,107767,
107831,107895,43767,107959,108023,108087,48119,108151,108215,540967,5128487,108279,108343,108407,108471,
12919,275047,108535,108599,108663,108727,108791,51575,313703,108855,108919,108983,109047,51639,12983,
275111,109111,109175,109239,109303,109367,109431,103678375
]
def dsa6_23 := unpackStates psa6_23
def paa6_23 : List Nat := [
0,1,2,4,3,5,36,34,6,123,35,24,97,18,39,64,10,20,22,126,
8,65,50,89,107,81,14,72,28,86,105,30,29,130,232,255,43,33,11,135,
26,91,44,463,305,84,134,610,384,19,66,386,1462,95,49,128,73,94,61,80,
51,60,148,385,189,13
]
def wsza6_23 : List Nat := [
0xb17b2d7b1188c1df8c7c8c7c8c7c12521180e50e2041df22264df20e58520df,0x75011861b0b1b0b0040dbdb6b696961040118696962b0b104021661b0b1b0b1b,0xb5b962b610402166094df91169643d1123da60df1104011261196104_01126961,0xb0b10502c166194df1b110b1b0b1b0b17501126111b0b1b0b9c5b10405b5b265,0x89bb83dfdc6776ccfb4d15bcbcacebeb89b9b81b01b0b17401186111b0b1b0b2,0xe0110e044020202ec30774407116b08b78b766105d440262627b9614d5bcebeb,0x20302b010402c1003030102d011ab0303010401120301_0401120301040112_030,0x2030105011203010_40112030e040dbdb1c03010fc0112030104011803_0105011,
0x3030104011203010_40112030112c5df0150112230104011_2030111a5df015011,0x8b713b4011200c3b10501120309c5b10405b5b203010501120302b010402100,0x10530df4402170df1120223010501120_553010fc0112030104011203_01750112,0x1040210030302b0104011203010401_1203010500752df11223010501122302b0,0x1120301040112030_175011208b713b4011200c3b105011203010fc01120302b0,0x50e0112230105011223_01050112230108d0e01122301a5a11227d6d7d6d1040,0xc3ccdbb10501122308d0e050bdbd2230ad2e09d004050e022301050112230e01,0x5011003030155155_11222e5a20df10e51bb5bbbb5b1df113c3ccdbb1bb5bb113,
0xdddd302b0362df0fb050110030304a0df0fb0501122301060f0112230302b010,0x83df0ac1100eda6ed32e0ccfb015721df0ac11229ba62c301050110030105011,0x210f7b10f7b15c55c11abab00f5c00f5c14c54c119b9bfd4cfd4c1e0ccfb015c,0xebec5ec11abab40f30f4ec0df40f30febdc5dc11229b20fb90df20f17b57b112,0x1003030ad010501122302b2b009d3e052e0303010501122301_05011abab3030,0x20202911df30e050dbdb1c1c309c5b0010505b5b2230e010501188302b01050,0xc2acb0ea00501122cbacba0040112acbacba0010730df41e02247b30e0105d44,0x6961040112611961_0501188969610401_1869696aa10e06c6c22cbacba10406c6,
0xf004040202032e0441e0203027b30e050f50f400420202020df3010501122119,0x24b00303010404b4b203010404b4b2032e044116b03030e040116b030fb1295d,0x11200c3b0c3b0040116b030d83df1d10401d1d203010404b4b8030300d01040,0x2111c0300d010402c4b0030303010404b4b20303017404b4b808b78b73b3b4,0x6b04c0df030364df321e044116b03030e040116b030e04e83df4002112030e04,0x1200c3b0c3b0040116b030e040111c0300d0e04021003030e040112034e04411,0x4411c52df03030e040112030e040112030307740116b08b78b73b3b401
]
def wsa6_23 := unpackWords wsza6_23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_23 : LevelN true rawTarget 6 dsa6_23 := levelStep_fast (nx := x5) (decHints (toC16 paa6_23) 1553 wsa6_23) conf l5 n5 rfl (by decide +kernel)
def psa6_24 : List Nat := [
37618071,103809447,20709799,14156199,16384423,1704343,439,18088343,1966487,10748327,12845479,16515495,104858023,104989095,19661223,
12976551,1442215,11927975,13238695,3015079,16122279,31195559,13369767,19268007,105251239,538575239,10355111,262567,109495,109559,
109623,50295,40759,51703,109687,109751,109815,109879,109943,110007,110071,110135,8275927,50423,110199,
51767,4087,266215,1443431,9963111,525927,1836647,5113447,534439,106044199,531239,106176359,532327,557223,557287,
557351,557415,557479,5495,110263,759,13239,11895,110327,4919,51959,110391,110455,48183,110519,
9079,52023,525143,38142807,1835863,12215,5559,110583,110647,110711,110775,110839,13047,51831,51895,
110903,110967,111031,111095,111159,111223,27394327,311,18088215,1966359,23799,23863,52087,111287,23927,
43831,52151,18295,23991,1848407,18679,111351,24055,951,111415,111479,111543,2551,13815,557543,
529575,48632999,530599,48765095,532391,557607,533927,1844647
]
def dsa6_24 := unpackStates psa6_24
def paa6_24 : List Nat := [
0,2,3,1,4,64,20,22,26,5,32,10,39,50,29,34,91,30,84,9,
152,164,94,51,6,8,18,138,140,14,130,38,72,126,86,73,128,54,222,61,
80,44,159,105,121,11,293,95,37,87,612,71,386,189,184,55,281,103,141,17,
67,56
]
def wsza6_24 : List Nat := [
0x233604040e0220133604040e02233604040e0220133604040e0ab02233004040,0xd5d2b2b2233f83df2b9c2b9c2b0022336040404d2e07b5df1e02210604040e02,0xc1c3360404040fb2e02233004040403e1993363580df30e1a20df11464df1e16,0x22337d04040e0bbbb337d04040ac2e01c1c3360404040ac2e02233604042e01,0x6bcc6bcc6b1e02c2e02233bc00421df774df4100d35df0142e0bbbb33004040e,0x88d81e77b7b3367cb7cb7cb71e3b223363bdc3bdc3bdc3b6b6b2233093df6bcc,0x7b7b33604040401e77b7b3367cb7974dfcb1562df7cb71e8223368874df8d18,0xbfb008b5df1e02f3df1e0221100404042e07b7b33bc0404042e02233bc04042e,
0xb00220b0b604042e09933604040fb2e02213004040404d0e02233f21df04040f,0xe02233604046e02210e0174040e0330e022010101a40e0ecec33604040b20df0,0x3360334040302055_105540e09933604040e0224c4c852df0404030203c3c1040,0xab0e020331044e033004040e02233604040e0309055114040302_0551040e022,0x2e140fb4e0990300404042e09933664040ab0e022336040409d0e0903311404,0x402240e00b0b20020110101142e00b0b20020110101140e00b0b202002011010,0x20020110101140e033200210101a42e0220e010010401142e00b0b0e02001100,0x210101a40e033200210101140e033200210101140e03320020110101140e033,
0xb0b200210101a40e00b0b20020110101a40e04c4c20022b110101140e03320,0x5df00202001101042e03320200210100118b8b140e0adad200210101ec1df40e,0xb8b8bec42e0332020021010011fc9b142e03320200210100118b8b140e032c29,0xdf40e033200210101a40e0332002101010c403020105542e03300bb0e012e0b,0xe0332002101010c40e0332002101018b40e0332002101010c42e022e0bd0bdbc,0x6e02020021010011fc9b140e033200210101a4008803320208210_180118ba840,0x20021010011fc9b1405e3df7e02002111e04026b3b242e05b5df1e0202010104,0x42e0223e010401740e033200210101a44e033002002111e04026b3b242e03320,
0x540e033002002101015b40e0330020cd201101015b40293df193df3020011055,0x1e5403020103c3c40e033002002101015b40e0330020cd2101015b403020105,0x1a40e0332002101010c40e0332002101010c4030201055403020_10554030201,0x96d5d2b2b3322b2b20d2b0d2b0d022df9c2b0033200210101a40ab2e02002101,0x332000e0dfdb0104015b42e0330e0210e04025b4011332e1910e91e1f74df2e1,0xe1b33201b210eb1b5c1beba5c1b1e022e0ed0eddd40e0330e01d10e01da40e0,0x14b6c4b176c0e4b33004b2107c4b6c4b7c5b6c4b1e1b201b2d1011b5c1b1a5c,0xab03020105547e0211004025b40e033200fd107c0407c5b404b4b33204bfddb,
0x40e020103342e0330e0211004025b40ab0e033200210101a409d030e01155404,0xb3d1a9b3d9bbe040d74df742e0221e010401742e0200210101dd40e022003340,0x4df428040362df2e0330022e010084df4eb8040e0150df023b2d9b13bdbeb3d9,0x40e0331e0db0db040384df418040e0331e02010db0284df418044e0335e04018,0x40e03027f0df2d20f11bf20dfeb10f00f1a10f00fac0e02c2c200210101662df,0x1e0330e01d8c8c00402840e0330020020f8c8c0010eb8
]
def wsa6_24 := unpackWords wsza6_24
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_24 : LevelN true rawTarget 6 dsa6_24 := levelStep_fast (nx := x5) (decHints (toC16 paa6_24) 1884 wsa6_24) conf l5 n5 rfl (by decide +kernel)
def psa6_25 : List Nat := [
557671,543719,557735,5479,557799,530663,106567911,1553383,4063975,228590311,262887,11272935,4326119,525031,5112551,
743,40895207,5505767,12714727,8520423,15598311,15729383,228721383,13223,11879,557863,557927,557991,4068135,267047,
530151,48895719,530791,106699111,525799,37357031,532199,558119,558183,558247,526311,1837031,5113831,9063,530855,
49027495,533735,1074004807,78114980679,3758359367,525127,525159,1835847,1835879,541031,529383,49157095,11272359,26607783,524455,
3785490567,38142119,1835175,5111975,28180647,12199,5543,541095,1851815,38843,40827,111803,111867,111931,1787,
263915,263923,1779,263907,111995,21947,112059,22011,4327219,8521523,817843,112123,817907,112187,807731,
817971,818035,38907,40891,818099,16255283,2099507,112251,112315,112379,4987,11932523,267115,21238643,1184627,
791411,105780083,529267,112443,112507,112571,818547,112635,112699,6032475,3003,5507995,10357675,265131,19401651,
1182643,789427,105909171,527283,112763,1967131,22717,112829
]
def dsa6_25 := unpackStates psa6_25
def paa6_25 : List Nat := [
0,2,3,1,4,26,8,21,14,22,6,98,11,9,5,32,110,10,33,29,
94,81,137,30,12,68,62,91,71,294,25,17,76,51,1474,1043,34,39,152,1462,
13,323,143,54,159,86,222,38,18,20,193,204,78,28,138,316,1071,278,1176,61,
293,80,289,154,1460,292,121,1045,1046,113,77,420,307,1067,1062,1463,1461,200,259,1464,
64,1179,1075,90,43,24,40,355,75,1038,1037,426,435,196,615,277,175,42,233
]
def wsza6_25 : List Nat := [
0xa6a0d0e0302c2881014b400d0e06b05b20188101140e0309d02088f20df01540,0x4000b0b025b5b2200210018c187c0160f7b060f2e12b2b8d44df1b00bf4df7b6,0x140e0330e070f1e070f4b40e033009b002001064b40e0ab09b002101393df14b,0x2b02b2b08ab2b07b1b1b2b29a66a18b3c13c2b3c2b3e00b0b20200201101002e,0xf1e0294df4600645df0ad4002b2b08801b1b2b29a66a18b3c13c2b2b562df3c,0xf2e01a4df4600055df0ad2cb8b2400ad3df0e0095df008337c0e07b0e020118,0xe03002200db00db883a4df4100255df01400fd3df0e0195df3e0881e02002119,0x7b6a6a5e0225e0106a4df4100755df011944e08829d02021001101ac9c114b43,
0x331e14000b0b025b5b2200210018c187c01db7b0db2e12b2b8e44df1b00cf4df,0x112babab001b1b12a42df066221884e181b7ba60e080b00b025b2c225b100101,0xdf4100955df00e141e00b0b00b0fb0f01100d90dfa0f887a4df4600855df0a40,0x12b2b141e080b029d2c21001331ac9c141e00b0b0c0f2c0f5b5b2e0885b5b8a4,0x6a6a00d0f0d0f0b0b022c2c210010b0b12b2b141e030b00b022c670df2100188,0xb0b025b5b220021001814df183c5df01db7b0db2e14c4c8f44df1b00ef4df7b,0xb0b09b5b5b9b5e08c087c0807b07b2e9b2b2b8054df112df00ff4df7b1e9b0,0xb493df28b0df5a614b1c500302002101014b40e00b0360df220020110101e140,
0x5df00331e02011dd1e0394df46504055ab51bbd29a610ccd1cdbdcdbd55ab52f,0xfcb994df00f6593dfcb00fcb0033cb02cb1d26cb10ed1dfded651ded1d006a,0xc8b20f8b00338b028bbcbca8b1010fbc10f14bbc10fbcacac332cbcb26cb6ac,0x996c9553395991b4b10ca55c4b5c14b4b5c4b9c9c331e8ba8b2d9c20f8b20f2d,0xdf25115151e11c0e5abab255215151693df14b1c530f30f331e9a9a30f6c96c1,0x93df2151514b1c0e5ab5211b12112a60e1df0df111b221dfa655893df52fb793,0x5ab0c991b0c115540f0c40f240f0c55ab5291b4b10ca65c4b5c15c4b55352fb9,0xdb2e14b4b8254df1b55005df7b6a6afbfb992299a65df1e9a66c96c16c90c0c5,
0xd5040e0335e010484df41504050b0b525b5b225521551c14df189c5df51db7b5,0x11594df4600745df06a0df40e033200210101662df40e0333e02d040584df42,0xdf7e0e0f1e040694df4200845df0240e0cc3e022e0114041e0cc4e022e0e0f1e,0x1f022002f0f10cc0110013d3b03d14c4c2e1654df1b00205df3b63d63d007e3,0x5df3b1e23e06b6b00231f21f2200210a0f110103e1404e3df0011f004f3df20,0x6e3df09f3df0041f002002c24dff0f3e03b03b5a4df200655df2e2754df1b003,0x52dfd24df1e011684df465044e06b6b231f21f20e021e011001e24022408e3df,0x332002101014b42e050f0033002002101014b40e050f006b6b0022e0a93dfa,
0x51f4041e0bd3df0e03b5df0033007b0e080f1e040794df4200945df0242e011f,0xc3e0e24df1e040a94df425040e050f00330020e0dd1e011fd465040e03020e01,0xc94df46fb042e0cc00331e0dd1e04061f4250404a0df0e03020e0151f4044e0c,0xf5e0d65df0071f1e040d94df4984dffb040e001f3e02200c65df0071f1e01140,0xb025b5b2200210018c187c01db7b0db2e14c4c8854df1b00405df7b6a6a1e041,0xdf025b5b25e090f8c007b07b1e22a4df200155df8954df1b00505df7b1e200b0,0x1b566551c561f1c21c0e56c5df55ab52fb1b56581fafd1c61c500e3df0b0b0c5,0x3104037273367eb791f6b6b0206b6b10400d030203310401e57c5df55ab5fbfb,
0x400b1fa1f042e0d1f3032c1f02331940df010b1fa1f0404d0204d4d104030203,0x331e0200211e1f2e0e94df4600a45df0ad2cb8b2405d2e0d1f3032c1f02131e0,0xf1f132d5df016d3b06d2e12b2b3764df1b00b15df3b6a6a0cd3df0e0ac5df3e0,0xf003b03b1e2f94df200b45df3864df1b00c15df3b1e206b6b02dcdc220021001,0x33104030203310660df04037273367eb70dd3df6b6b0d5df02dcdc25e0e1ff1,0xd8d40a55df00e142e07d7d20002f0e80df1040355df011940e03020331040302,0xf0404030203310402_033404037273367eb70020336d04040e07d6b20dc0e0338,0x2033100560df40d93df020338d8d4040e0c93df02f7d020101940402033b93d,
0x40e04d02033580df6e54df4140bbbb20330a1df040403bb2bb331bb3312fbb3,0x7eb7302033104030203_310403020331040e02e5df1e0203322f22f00674df460,0x73367e93df42f5d737276377eb7eb7223ec2ec336ec32fec32fec81f63727336,0x72676762b1dfeb0e7223352f7eb7eb70022703352f74040373b73366eb7342f2,0x40bbbb20336d01140403bb2bb331bb12fbb3020331040302033_101140773327,0x2f1bf93df750df630fc220331011403020e0fc2331040113020331_0403020331,0x5d030fc220130e03b224040225d030530df22033101140310a3df12133120e16,0x23300114044e02200330011404030fc23b0331103b2240301a3df22033101140,
0x333b3bdb1e3b62f30e3b372a3df227336766eb70033fc2200210100e14b44e02,0x91f6b6b0206b6b10400d0302033104033b3a3df33b372f72f
]
def wsa6_25 := unpackWords wsza6_25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_25 : LevelN true rawTarget 6 dsa6_25 := levelStep_fast (nx := x5) (decHints (toC16 paa6_25) 2431 wsa6_25) conf l5 n5 rfl (by decide +kernel)
def psa6_26 : List Nat := [
43901,112893,112957,291885,282989,264941,264949,264933,283053,1209461,1209525,1200629,1209589,2101109,14333,
276141,2109181,113022,22782,113086,113150,38974,40958,52222,576502,113214,14782,113278,18750,280878,
10046,272174,18814,280942,113342,52286,22078,3518,265646,4328878,527790,1183158,789942,527798,527782,
52350,838774,52414,838838,52478,838902,113406,13630,41022,113470,113534,22846,113598,113662,20848246,
14425710,7806,12983918,269934,20979318,1187446,794230,532086,4593462,17176374,7358,793782,7350,22910,22974,
7997686,6818030,2302,1444078,264430,1181942,788726,1444086,526582,1444070,17214,1196854,24126,286254,113726,
113790,23207990,8254,270382,13115446,1187894,794678,532534,52542,314670,17342,541622,113854,52606,9342,
271470,1188982,795766,533622,113918,113982,114046,52670,10619514,114110,114174,5510366,114238,114302,114366,
114430,1980638,114494,114558,114622,6654,10361326,268782
]
def dsa6_26 := unpackStates psa6_26
def paa6_26 : List Nat := [
0,1,2,4,3,69,5,27,59,111,58,57,37,11,6,149,18,153,7,20,
24,46,12,144,13,195,8,32,9,145,16,241,188,291,10,179,31,280,38,40,
113,1552,1553,322,162,464,87,156,282,29,276,365,617,618,619,19,66,429,21,214,
41,306,49,23,1577,132,620,22,230,30
]
def wsza6_26 : List Nat := [
0xb040213030bc040230df2bcbc2030104011203014c2b4ce12df21124cd31df4c,0x3df105c4004216b2c0df00300cc9b0305d4d4d0862df101df00210030305bfbf,0xf2b00515df68d6c8d6c3e07d7d400421e06b306ba0f6d422df305b071df1e04a,0x7c7cce5df5c4dbdb40bd0bd6badad6b01016c606c1e6b0a4df9d00c45df1564d,0x3df6b045c0209d490df305a3dfed203020ddcdddcd5bdc2c0402130305ced3df,0x4227b23c3b002f5df1e000f00f11200ed303fd615df0af0df0a0dfdc2030e06a,0xc2b2b2c2b2b241e2b7a3df2c7b250df715df2c2b10f10f226f5df22424242242,0x8c020fab11ab0305040552030104_01120301070111b0307f5df0e2eb1df5d2b2,
0x70111b032e04004202020c30e04030f30f2030504020f2552030104011203010,0xdf88c0abab00303090bf5df098c88c0ab0ab0301040112030104_011204b03010,0x20305b011206df01402100304b03011106df014011204b030e090cf5df098a3,0x6df0948402020301040_1120305b090706df0988402200303090606df0948402,0x40f85b090ec0988402200303090f06df09484020203011a06df0140112030908,0xe0223090b0b0e948490b42920b920b0d9a3df0350df988fc884488bb82840f8,0xb0b0e040400b42020b022f90dfaa3df0b3080fc00e844208b0303090ec09486,0xc0b420b0b2134df20bec0b2bb60bbb2e20d0d2f34df2b0b0b525df6fb8bfb8b0,
0x58b030305040552030e07711ba3df030301070111b0301e0b4dbdb45f3df40bf,0x3050405520301040_11204b0301040112030e044118b030301040112030e0445,0x11b0301040112030104_0112030104011203_010701100ca3df61109b301040112,0x1b0305b010701b10030307710bc1df01100301070111b03010701b0113010701,0xf0140204b0e01170071b01b01b0c30e07711da3df030301060111b1b30106011,0x1323002aacacaa1016ea3df0eb112a0211a4b9b030031e19c39ccc113011826d,0xbb6abba22a074dfa1ce16df1ca2006eb3beb3baacacaa00a0066118ba08b01d1,0xa0e3b10401120301040112030a7c7caebdbdbebebaaeb2aa2f04df21f16dfa2,
0x41120020cc9b030104011204b030104020114b0301150f0160e011fa3df0223,0xaa16df02300210601122a650df305b010402100304b032e00b3df60f014e40df,0xb0011400420204b220c32e0114040042020026c0df221c1c232e044118b001d3,0x4dbdb440042002714df260f50f02bb60bb2e21c1c1e44df2b00cf4df6fb3bfb3,0x77cbcb00d62df772e0cb6d09b301060111b1ba7301070111b04b030070f70f0,0xcb002b3df1b3df7f1df02020cb80f09b30cb0d26dfcb0e0e62dfcb72e03709b3,0xdf4402020280f302d0504025003030445_0405520305040552_0301040112030cb,0x70551b030e0554004202020c32e044558b00e80df30300250e0552230e050730,
0xd90df110030e055400420204b220c30504055204b0302d050701b50030307750,0x1003030441040112_03010360df9c1df90f90f00436df001120bbfd22301070ab,0x1070111b030e0114004202020c32e044118b001d30300210e01122302d010402,0x1e70e11b7d21dfab71b7b690736df0948402020305040_552030104011204b030,0xb43d113b4127b240e23c411241227b7b0e239c07b7b31123127b239c07b11231,0x9b36602dc11206612423011201260e21109b3611206613b4c01df40e3b3b3df3,0x120166122bf3df211a20df6622e61166104dfbb0e63d3d5b212530df260e2110,0x2100444b3df2124230112012423_0112013c43cab7113c412423011201242301,
390859064067
]
def wsa6_26 := unpackWords wsza6_26
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_26 : LevelN true rawTarget 6 dsa6_26 := levelStep_fast (nx := x5) (decHints (toC16 paa6_26) 1864 wsa6_26) conf l5 n5 rfl (by decide +kernel)
def psa6_27 : List Nat := [
19405302,1186294,793078,530934,6035962,114686,1971294,17470,114750
]
def dsa6_27 := unpackStates psa6_27
def paa6_27 : List Nat := [
2,1,0,3,4,37,5,301,18,27
]
def wsza6_27 : List Nat := [
0xdf1102001130030020df42020200334242115b3df2126242110033103_0421102,0x42020215650e0a20df061150e67750df15954211527580106b3df330e0420170,0x103042110200f36df003030
]
def wsa6_27 := unpackWords wsza6_27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa6_27 : LevelN true rawTarget 6 dsa6_27 := levelStep_fast (nx := x5) (decHints (toC16 paa6_27) 120 wsa6_27) conf l5 n5 rfl (by decide +kernel)
def d6 := ((((dsa6_0 ++ (dsa6_1 ++ dsa6_2)) ++ ((dsa6_3 ++ dsa6_4) ++ (dsa6_5 ++ dsa6_6))) ++ ((dsa6_7 ++ (dsa6_8 ++ dsa6_9)) ++ ((dsa6_10 ++ dsa6_11) ++ (dsa6_12 ++ dsa6_13)))) ++ (((dsa6_14 ++ (dsa6_15 ++ dsa6_16)) ++ ((dsa6_17 ++ dsa6_18) ++ (dsa6_19 ++ dsa6_20))) ++ ((dsa6_21 ++ (dsa6_22 ++ dsa6_23)) ++ ((dsa6_24 ++ dsa6_25) ++ (dsa6_26 ++ dsa6_27)))))
theorem l6 : LevelN true rawTarget 6 d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append lsa6_0 (LevelN_append lsa6_1 lsa6_2)) (LevelN_append (LevelN_append lsa6_3 lsa6_4) (LevelN_append lsa6_5 lsa6_6))) (LevelN_append (LevelN_append lsa6_7 (LevelN_append lsa6_8 lsa6_9)) (LevelN_append (LevelN_append lsa6_10 lsa6_11) (LevelN_append lsa6_12 lsa6_13)))) (LevelN_append (LevelN_append (LevelN_append lsa6_14 (LevelN_append lsa6_15 lsa6_16)) (LevelN_append (LevelN_append lsa6_17 lsa6_18) (LevelN_append lsa6_19 lsa6_20))) (LevelN_append (LevelN_append lsa6_21 (LevelN_append lsa6_22 lsa6_23)) (LevelN_append (LevelN_append lsa6_24 lsa6_25) (LevelN_append lsa6_26 lsa6_27)))))
def x6 := toC16 d6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem n6 : 3465 = d6.length := by decide +kernel
def psa7_0 : List Nat := [
54847,54911,54975,1335223,24511,55039,55103,55167,55231,55295,55359,936631,19135,55423,55487,
55551,1073143,24575,679983,24639,55615,417918,24703,55679,55743,55807,150270,19199,55871,55935,
1315127,921911,9572670,1052983,659759,397630,2363710,7475487,7475518,135486,7606590,11538750,4415,5509407,266543,
1184055,790839,528695,10621246,55999,56063,56127,6556639,9309151,1313783,920567,1051639,658415,13896671,13896701,
396286,7474143,134142,4852733,9047007,22023159,3279839,16387055,3071,5508063,12717023,10750959,265199,22154231,1182711,
789495,527351,56191,56255,56319,1313975,920759,9440415,9440443,2493627,1051831,658607,396478,134334,4852895,
9047227,22285495,14159023,3263,8522911,12848303,265391,22416567,1182903,789687,527543,2100411,56383,2101407,4255,
4287,56447,1316791,13637535,13637559,923575,1054647,661423,399294,137150,14030775,20715439,6079,15603615,16521135,
268207,1185719,792503,530359,56511,24767,1204407,24831
]
def dsa7_0 := unpackStates psa7_0
def paa7_0 : List Nat := [
0,1,2,3,4,5,6,13,8,11,53,17,54,18,9,10,7,99,79,119,
105,16,160,50,3651,47,67,12,28,25,77,38,44,56,3810,3815,43,37,20,3684,
3686,3688,3592,3628,113,3587,3626,398,3624,118,1271,39,73,78,1578,3664,258,1928,41,326,
116,2895,109,45,981,472,473,131,474,31,24,3593,3591,987,3809,3811,32,163,992,63,
327,3588,3586,3814,3816,170,475,15,3578,34
]
def wsza7_0 : List Nat := [
0xdedf1e05c05c221c3b83b13b33b1123b2c3b2c1e3b100b0b095c95c81c81c23b,0xdc0171edf0e04dedf0e036d01c01c23b23b2b01030110040e0cc0181edf0e03,0x10e03030202202011401b1b0e013020e07d01030302022020e0106d0112040e,0xb0b80b10b38d1128dfb0e0b010b10b0b96c96c8eb8eb20b1b01030112040e0ec,0x8c003c70df0eb0eb20b20b1030119d040e0a3edf01165edf0117c0e06c06c22e,0xf0304b4b2041e04bceedf0e03030202202010ad0112040e093edf01175edf011,0x5004bcdf2004e01ef80010501120552241e01011e0950202bacdf209c4bdb0d,0xf5df200936df21e010a05011001e540e083edf01185edf01161edf0e05dedf1e,
0x11401b1b00113d3df010322e0d06df011316df011bd03cf5df022836df0229,0x1030112040e073edf01195edf0110e03f1ddf0221d01ef0223bcdf2005e01ef2,0x4b2041e04b51edf0e06dedf1e03e1ddf0222d01ef0222bcdf2006e01ef2001b0,0xc06aacdf6007e01ef2001030116040cd0e01012e0303863acdf609c4b4b0304b,0x7df200297df21e0103c00dd116040e063edf011a5edf01141edf0e07dedf1e03,0xe01ef2001140bbbb0010300200867df011177df011e57df033387df033ed0255,0x4b1b01030112040e053edf011b5edf0110019ddf0338901ef033029acdf2008,0x4b238df14b4b938df4b4b1528df133e58df4b33268df4b2118df100178df4c0e,
0xe009ddf0339901ef033028acdf2009e01ef20034b2b224b409c2b0e4b04b24b,0xedf0b80e8ddf233a901ef00e30e89c4b4b030024b4b2041e04b31edf0e08dedf,0xdf5b22fa9df41e2183811830eab1fd5ab0e843edf011c5edf3b1121edf080b9d,0xb21125b5e275b25b22f59df411469df2c11a59df42fb779dffb24d49df25b049,0x33edf011d5edf3b1111edf020badedf0b2029a1ddf3223d01ef01e2125b25b25,0xddf033b901ef03391ddf0224d01ef00e201200fc60df929211290e215b76ac22,0xf033c901ef03381ddf0225d01ef00e201030112040e023edf011e5edf01100d8,0xedf060bcdedf0b60650580e64c030cb24c4c2041e04c01edf0e0bdedf0e0c8dd,
0x88bdf0b2020f255606221636116369b9b661fd5610f6613edf011f5edf3b11f0,0x62212521120e51e24d3df20e10e2565e6bdf2236bdf011f6bdf3b11c5bdf020b,0x521120e50e21256ac45edf2203edf01106edf3b11e0edf020bddedf0b2095560,0xdf0e0ededf1e03030202201030112040e0f2edf01116edf0110e030302022012,0x86220220112e2195682132231e2013b1959586862200b0b01030112041e01d0e,0x2216380e630f5ab0e626bd6df62112e219568117d3df2123231e2013b1959586,0x58686110120e12e219568123230e2013b1959586862202201_63611638d3df266,0x129211293e2592922412c14fbfb45b5b9240f6ac6223122e19568121224e1959,
0x3b72df6225989b2207adf1e250f223232232322110e232322270df2c5b5ab622,0x5505540f6ac6220ddbdf0e21232321123224b27323225b5ab617adf221232112,0x3b15b5ab623b46cdf2212521120e51e26d3df20e122956322013b100b0b020f2,0x95868622123211230e212323225b5ab6db2212321123260f60f2210e23232211,0x3000e3123211230e219568db225989b22123211232e21956822013b100b0b095,0xe1222e31951e3013b1300395953000e32b31331214e31952e310100b0b09595,0x23ba401ef3b20959586861e23311bc12e211e26822013b120022002868622135,0xa50df68830f5f411ef0e810f2211322323233e250f1e295682200b0b0d001ef0,
0x11605540e0e2edf01126edf011c0edf0e0fdedf1e0506622618380e21951183,0xe00eedf1e03030220201030112040e0d2edf01136edf011fc0e0303022020105,0x3df01180f003a70f0070f991100aa0a22002f3df001030112040e00d01b0edf0,0xb0302b2b004002b0e0390f0090fcb32b2b02b002200914df0010a01100aa40ad,0xb0a32002113341e0132e0ee4df0115f4df0110505226886ba4df0e0125df0e02,0x13340e011cd3df01033e0c06df011416df01105052268864b5df0e0156df0e02,0x2b0a320021133401032e0767df011277df0110505226886da7df002b0a320021,0x224b8df00a33121121e1402b0101011138df0e1a38df1e1515221e1f88df01,
0x9df0e4879df4e40e25b5b21232400e2011205b8df2010301100402b0a3003311,0x3351229b39b0e32b41445b5b4244211445b5b4a0f05b44e59df411569df41195,0xf011b5bdf0e098bdf0e0e4bdf0551cbdf0552265561330e1335b5332b3a2e311,0x122332240e021d1120db202b010a050200211001e5110b0f450026bdf01107bd,0xe0d0f011c0f0117c0e05052268861032e0a3111e04033113e0222b212a330e21,0x52268862b2b00e0f1e0300334e03340e052edf3e0222b010a330200211003340,0xc011fc0e07c1e05052268862b010a330200211003340e0cc01d0f0e0f0f1e050,0xdf97d0df33cd9bcbcb9b113351229b339b2b010a330200211003340e00d011c,
0x108b030e011009d3df43cb040db0011001d1d7b0dfcb1391313cbcb3112e3a2,0xeedf1e0505001e32b010a332e01100334040e00d01c0f0e001f1e0505001e32b,0xf0f01101f011fc0e0505001e32b010a333e0100334040e05bedf01a0edf0e04,0xe011003340e009fdf01179fdf011f7fdf0e0505001e32b010a352e011003340e,0x320021100114040e07dfdf011cdfdf0117cfdf0e0fefdf4e02268862b010a352,0x1e00e311f40e09201ef0e07301ef0e0c001ef0e0b401ef1e05052268862b4e03,0x2b010a330d81df011808841e01011e09595268028821e0e0f0011a330032002,0xedf0e05eedf1e03020220201030112040e0b2edf01156edf0112d0e030202202,
0xe0de4df0116f4df0113706061e29a4df0e0425df0e0103002112040e03d0160,0x722e0b06df011516df0113706061e2a56df007b6b770211774001772e3df072,0xa6df37b106b011204076b0200110036b22da6df007b6b7702117740111e3df01,0x1bc77ba0e7070c771177d70df0e0c5575f07df0713112376b7b7b0036b1137be,0x117740e010700200667df011377df0113706061e2427df0e02a7df0e0174d4d1,0x17740021f101211038df0e1b38df0e13716161e17d7df011188df0117b6b7702,0x224a0f0744d59df411669df411859df0e4979df0e45b5b46461e27b6b0e71122,0x7bdf011a5bdf0e0a8bdf1e0706061e21451f51f45b41f41f4431f0e4211240c4,
0xe021ddf01180f003add0e022107b6b0e700211207722110b0f470016bdf0111,0x3706061e2137b6b7332112377301130db3710a01120aa1100a6b4e3df0a024,0xe0dc0171f0e081f0e03706061e2107b6b0e700211207740e071f01161f0118c,0xe700211207740e03d011dc0112d0e08c0e03706061e2107b6b0e70021120774,0xe03d0161f0e091f1e0706061e2107b6b70e01120774040db00110e0722107b6b,0x4bedf011bcedf01150edf0e09eedf0e0371e05995107b6b0e70021120774040,0x211607740e081f01191f0112d0e0706061e2a1f0107b6b0e70e02100774040e,0xe011227740e0f8fdf01189fdf011e7fdf0e09afdf0e0371e05995107b6b0e70,
0x211bc0580df04031f421e06dfdf011ddfdf0116cfdf2e06061e200107b6b0e7,0x202077211f40e08201ef0e08301ef0e0a001ef0e0d401ef0e03706061e25e077,0x786861e2107ba3e3df70704dc72df11000c740e0110e07005500117b6b772e02,0xfe3df08b4510dfee3df0a11007dddf1e01000f7900211202241e01011e0359,0xf010f3df005f3df0e0a0a1e01e8b12e07e3df0e08f3df2e0aa115e0ce3df4b1f,0x9e3df006f3df0e0a0a8b3b3b10c1fc1f0be3dfb1f00de3dfa1e8b1f3df013f3d,0xe035072600288206e3df19f3df018b008b8e3df8b07f3df08bae3df014f3df01,0x21f2e0108ba703c2e011003c8b3c8b40e092edf01176edf01110edf0e0aeedf0,
0x11030302022021e0925df0e01030112040e05d01ffddf0e0303020220200a1f,0x1b11575df013020875df00114001b1101b775df0011401b1b0e013021e0117d,0x2e0a06df011616df011ad33bd03302022021e0756df0e0114001b040df4b3720,0x67df011477df01103039d22ed00e2021e08a7df0e011401b1b0011bf3df01032,0x1b1b1131214010122e1313121210106d7df011388df01e140bbbb00103002005,0x220201b1b44145b4112448a0df05b44c59df411769df4110e45b45b42422424,0x1b00105011205522110a40df450006bdf01127bdf01100d4bdf0552cbdf05502,0x1030112040e0ec010e0303020220201b1b1030112040e011d1f01db0030201b,
0x30112040db0011001b1b001030112040e05d011ec0110e0303020220201b1b0,0xcedf0110e03031e030301b1b001030112040e05d01d1f0e0303020220201b1b1,0xe0e8fdf01199fdf0110e03031e030302b01b1b00103021004040e03bedf011c,0x220201b0e03311bc04040e05dfdf011edfdf0114e020220204a0df0105011224,0xb09595868620221b0e011300320202a80df42e08001ef0e0f401ef1e0303020,0x6edf0110e07c1e05052200eb88ebd72df0b10b3e1f112e1f22fb0e0b010b100b,0xd8fdf011a9fdf0110e05051e01e32b0bbbb0010a330e011003340e072edf0119,0xe062edf011a6edf0110e08c0e0330706061e22b0bbbb0010a350e011003340e0,
0x1b1b00106b77002112040
]
def wsa7_0 := unpackWords wsza7_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_0 : LevelN true rawTarget 7 dsa7_0 := levelStep_fast (nx := x6) (decHints (toC16 paa7_0) 4541 wsa7_0) conf l6 n6 rfl (by decide +kernel)
def psa7_1 : List Nat := [
811255,1315319,3805663,3805679,922103,1053175,659951,397822,135678,4854239,25039351,3281391,4607,15733215,266735,
21500407,1184247,791031,528887,56575,1375,263519,1407,263503,263535,56639,19263,543543,24895,549175,
24959,549239,25023,549303,25087,549367,56703,56767,1317751,924535,7039,4332407,7031,56831,25151,
287279,15487,277615,1312439,1050295,1727,263855,263863,1719,263847,15551,277679,56895,408830,15615,
1326391,15679,25215,56959,156350,25279,1336055,25343,57023,1318135,924919,1055991,662767,400638,2366703,
2366718,138494,7609598,7423,4070639,269551,1187063,793847,531703,57087,57151,1336119,25407,57215,1316855,
923639,1054711,661487,661501,399358,137214,15472637,25171959,6143,268271,25303031,1185783,792567,530423,57279,
57343,1326455,15743,25471,1312823,8390703,919607,5769263,5769275,1050679,657455,395326,133182,3934267,22546487,
2111,264239,4327471,526383,25430071,1181751,788535,526391
]
def dsa7_1 := unpackStates psa7_1
def paa7_1 : List Nat := [
0,2,1,3,9,4,10,25,28,5,8,17,11,44,43,18,55,30,85,7,
6,104,12,13,47,54,3651,56,49,29,67,114,20,24,127,96,84,32,73,78,
94,38,15,102,39,75,22,65,31,3820,3834,4164,3838,4168,40,174,139,61,159,3567,
1165,3562,1179,63,1181,3819,3583,4101,138,1048,1036,3644,1037,1028,200,259,1051,3758,1029,74,
112,3706,1086,1084,3710,1074,4116,4310,4311,1124,1120,1114,1121,1096,4120,1095,3718,51,171,1144,
60,2890,184,37,45,16,1112,328,3568,3781,3835,1083,1177,201,1173,1180
]
def wsza7_1 : List Nat := [
0x11010d25df00ebeb3e0cbcb01225c05050e04dfdf022fdfdf0224e09b09b1e1,0xb565df03b7b030105067b010e07b00465df003b7b66016650063011e06030301,0x3010110103b5df0e0b56df0e033b13b5067b3b3b003b7b3b3b555df3b3b33b13,0x10e06030301011010327df0e0ea7df0e03b7b6601665066204df060313e06030,0xdf266c38df6622363ab11268df61120ec0062788df0663b7b66016650e060300,0x555d08b0e56759df0e5a79df1e58b58b51511515364b116503b4b0e606166f28,0x6c590e0695bdf0e0b8bdf0e0c4bdf0993cbdf099010110103b7b0e658b551661,0xb104b7b104df04b00330151e04b0e0310e0230df13b7b0e60900166109911660,
0x50e0fb060060f0030103b7b0e603001661051e066d0e0303010110104b0304b4,0xb0e06003b7b0e603001661051e0670f0e06d1e0303010110103b7b6030016610,0x60300e72df16005051e0600edf0e0deedf1e03031e030303b7b603001661050f,0x3031e030303b7b0e603001661050e060f0670f0e0303010110103b4b004df60,0xe065cfdf0e00ffdf5e010110103b7b66006090e0661151e06d7fdf0e0aafdf1e,0x3003011010190f50e07201ef0080f0e0303010110103b7b66003301665c05051,0x1e01e3f72df6ec43441ecec14117470e4024600b0b01b91b9a9ba9b10111e066,0x9093444b0fcfc0e04df1b00214df91e3a0f04ba14df04b614df00d14df0e0909,
0xe0604df4b324df04b3003804df30124df03b0f04bc14df04ba04df00f14df0e0,0x24df1e0704df00524df4e0300330e0d0f4e0014df5300414df0336b2c350c0f6,0x332e066001e351e06246edf066dfddf0e0eeedf1e090911008aa84b4b0e0f004,0x314df91e321f11f0714df00e14df0e09091e01e33b4b4b6a0f62e060301ff0f,0xf30224df03d0fb0f0b04df00024df0e0909114df300514df4b0fcfc0f04df1b0,0x333e06001e35051e06efddf0e0feedf1e09091e01e3031f4b624df04b1e0904d,0x1e06266edf066cfddf0e00fedf0e0330cb09b09b1e13b4b611f62e060301ff0f,0x61051e06286edf0660e06d1e0303010110103b7b0e60360dfcb670df00166105,
0x6630030110101ac52e080f0e0f401ef1e0303010110103b7b66ebeb006030016,0xb31d2211d220d41f3c0b00b0b00b20b0b1b0c1b0cadbadb10bebeb00b24df1e0,0xd0b311d10b3c0d0b0b1ac3c0b00b0b00b0b0501ef0b0b1b0c1b0cadbadb10b20,0xef0e00c00c11db0ba0b203022bc052e017edf027d0e00c00c11db0ba0e0b2231,0xcc01c1c1053e01c9d00330db0db10b10b00223003bcbc01003ac52e08d001501,0x9cdf100ae01ef13e0cccc030010101ac52e0ad003501ef00330db0db10b10b00,0x5501ef0e0303010159cdf100be01ef100eb0e0301c1c1050e061c0e030301014,0xfa00202b022102253e021e01b2b51f151f168cdf10ebeb3e0300310101ac52e0,
0x15df11e0202b0220052e061f029fddf0e01fedf1e02bbbbb09cdf100ce01e,0x16f5df100a36df11e02253e02cc371f03301011012e0af4df02030101fd4df1,0x100de01ef1002253e0281f022030101834df100044df13e0e16df02b26df0301,0xf501ef006a01ef0014e02d2023cc032210010bd6c052e091f020e030101f8cdf,0x1f102ddf01a34df10f34df16e0331e0bb00bb10634df5100934df0113d50ad00,0xdf01bb90bb2e1442534df1b00734df9a9ba9b1e02601efb1f81f069ddf71f00a,0x30221051e022e030101e8cdf100ee01ef10e06603cbcb330031001434df12d34,0x2e0303c1f0047cdf30203022802250f3edf0e044edf1e022e0303a817cdf8020,
0xe02fedf3e0838cdf800fe01ef1004b020309b2005220501cedf0e06cedf1e02,0x48cdf3000f01ef1b1e0544df005a0df0e0bb08050e3edf0e054edf2e07fddf,0xf15e0644df007c7c1e0bbbb0050500cedf0e07cedf2e08fddf0e03fedf2e0d1f,0x1e1f00e10100f4df0e02f4df0e0bf4df028e4df033a05df03301dd4df100115d,0x7df1e02d57df033487df033987df01257df100397df11e02252e0f1f020303bc,0x3d901ef0330118cdf1001f01ef1002252e02d202f0220303011010a67df0e0c6,0xf01ef33e02d22f1f0223003221bc010bd6c050d3edf0e064edf1e020068ddf03,0x500bd6c050fbedf0e08cedf1e020078ddf033e901ef0338d01ef0028cdf3002,
0x836b2c350e08d000701ef0033f901ef039d01ef1e04b2e02d212f0223003121e,0x1f0254df10664df100e0f0e0654df3e0221e030031122f2e0c44df5a00054df0,0xdf9a9ba9b754df00954df0032f02f0454df0a1f30a01ef29ddf264df0352ddfe,0xf30764df3006603cbcb33003100142f12e54df015c905c2e1442a44df1b00e44,0xf001901ef12f0554df0334df31a01ef39ddf364df03ad01ef62ddf564df0354d,0xbcb35e022f42f009091e3d44df300154df2b44df1b00f44df91e3d54df00f54d,0x174df003030101050c0f0063b2e030301f7cdf1003f01ef10e031f66c54df03c,0x4df1e0301100505021f0063b2e0303bd01ef0008cdf3004f01ef300f50df3b00,
0x7474044052f426fddf040b4fedf0b40f7ddf4332a01ef0339baa44b4b3b0e027,0x50df17462f0e7cd48b577577659df573cb79df3c75c49df78b715117243422a4,0x2c1474740440445fddf040b5fedf0b4041b41011472f7574df772f8b62f8b710,0x82f0230100d4e0df4df027e4df033b05df033010110e08c4674df48c1b3d1b41,0x301018f01ef102282f023022100d053e0200e7ddf0333a01ef0330101102250,0x4fddf040b6fedf0b4042b02ba88492f0974df092f3e30df30101050e063b2e03,0xdf440e7bdf4285bdf040bc8bdf0b40a2f4948081424342284_74740440d8edf42,0xdf423fddf040b7fedf0b401b2b4808142494221499_1172244dd7946bdf04476b,
0x23010e012e0005df020303010110e0242b422147474b3edf04474edf44039e,0x1051e022e0303010146cdf10203022100560df52e089edf020e0303010110225,0x2b1b2ba8a8140440227224744_23410e40440421b2b1b2ba8a81400b0b0203022,0x4742434410440421b2b1b2ba8a81404402272247422184df424310e40440421b,0x3c3c58b8b1b7d2f8c2f8173212ed6b26b217e21b9c1bdca9bab2f26b6b0e2722,0x837adf17321224c0e24c229c1b4da24c27adf4c2271b72217477cd41b5775725,0x404200b0b0a2f499099d2f8c2f8140debdf1444c7371744c7cd41e74c8b2be2f,0xa8a81424342214724dd70e4a60df28b2be2f8fb1424942214991172244dd7904,
0x422147274fb428c8c9c1b4da680df4243422147224740_4404200b0b01b2b1b2b,0xb126b6bed226bed6b06b6b052f6b2202206b6b01b9c1bdc6b6b0c1f06b6b36b3,0x4240044004a8a8142494221172247_404404240041b2b1b2b4004344b6b26b36,0x41fd74714474044000b0b0b701ef441b2b1b2ba8a810e433225c472247474044,0xb088414213122130e121b99ba0110024200b0b01b91b9a9ba9b11fdfd2234431,0x11e0205df020303011010f2f00202b0228052e0f9edf022fddf0e08fedf1e02,0x301c6cdf1005f01ef1002030221052e06aedf0200f0e03030110102250023011,0xe0d35df0e07b02030221050e08bedf021fddf0e09fedf0e0a7ddf0334a01ef03,
0x84a41b5df0e0266df0e0ab0e2500230e0984df3e0505df0202b02b1184a4f2f0,0xe0287df0202b02b1184a4db7df00ab0e25022884df02035e0826df0202b02b11,0x32ab250202ab1e2e28df0e2d38df1e29c2dc1ab22c26b6b8df02ab0e2502034,0x79df52559df0e5c79df1e503f503f0e178b7ab131502ab11b68df1ab107b8df1,0x275bdf0e0d8bdf0e094bdf0994cbdf099118494258b5ab0e20e55d00e8b1e56,0x7d0e02b02b1184a42131ab211501210fb102090ab0e2001e92206c591e058bdf,0x6b2030ab0e20052e023f0200f0e07d1e02b02b1184a42030ab0e20052e013f02,0x200f0e02b02b0034344b02030ab2005052e0fb0213f0e033f1e09c0dc0032c3,
0x184a4209000e20052e08afdf0227fdf0e02b02b003434202b0ab0e20052e033f,0xe0e801ef0e02b02b1184a40033ab0e2005052e0eefdf029bfdf0e01ffdf4e01,0xeeddf0e0cfedf1e0909119baa9b00223003784df10011001390f52e032f0e08d,0x203022a02253e021e01b2b1b2b18a014a420300e10e20052e0c2edf02223f022,0x221053e0220f0e0301011010225010f02330312e0605df02030101101043f00,0x84df003030101052e0deddf0e0dfedf1e030101b6cdf1006f01ef1002210f023,0xdf33808c1005b5b03105030f1e0e94df0014e0330808141443f0e0945df2e0e,0x50e053f1e016e03308081414d66df00f81df0105030f005b010e0f65df20078,
0x5b330035b300b6df305b01050e0794df0e05b14e035b4d03d1fa6df005b5b031,0x22c16b005b5b031050e0a94df2e013e03308081414227df0e04b7df0e05b3133,0x58b8b58581717001050e0894df005b0010220d28df201ce38df1c02332bb0b2f,0x141455394df5540f40f63f63f58b55151540fbb1755d013e5459df0e5d79df0e,0x33030fb30e0494df1e07c7c1e01010bb00e1406c513e065bdf0e0e8bdf3e0808,0x33080814140053f005b5b0300101054e09d0033080814143373f335b5b33131,0xf0e0ffedf0e0330e0d1f0e0dc2c1b6b0030f005b5b0300101054e020f0e09d0e,0x5b5b00bb0105050e0fb3e04d03d11e083f007c7c1e011005052e061f2e02cedd,
0x4143e05b5b031e01010010850df41f050e091f0e021e010f0033808c10050f00,0x154e017fdf0e0bafdf0e0331e02b41b40050f005b5b1e0108054e020f2e08081,0x2e033080814140050f5e0105c05054e08bfdf2e080814140083f005b5b031e01,0x3e0094df300330073f30101001144152e0b1f0e0ad
]
def wsa7_1 := unpackWords wsza7_1
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_1 : LevelN true rawTarget 7 dsa7_1 := levelStep_fast (nx := x6) (decHints (toC16 paa7_1) 4434 wsa7_1) conf l6 n6 rfl (by decide +kernel)
def psa7_2 : List Nat := [
526375,15807,25535,25599,1326583,15871,3801783,12583607,15205047,17564343,8389295,8389303,13632183,13763255,7340727,
918199,5767863,9437879,9568951,2491063,1049271,656047,656055,656039,13894327,5898935,393911,393918,393910,11403959,
2359991,7471799,6685367,131767,131774,131766,10486455,7602871,52429495,11535031,39453367,9700023,15336119,15467191,39584439,
4850359,5636791,10617527,17695415,3932855,28312247,9044663,3670711,16253623,2097847,17826487,14025399,703,262831,524975,
11666103,1180343,787127,3277495,39715511,4063927,262839,4326071,524983,695,52560567,5505719,12714679,8520375,15598263,
15729335,262823,524967,11135,3287927,11127,25791,11199,1190839,11191,9215,795639,9207,8390511,919415,
5769071,1050487,657263,395134,132990,18876286,3278687,1919,264047,4327279,526191,15730543,1181559,788343,526199,
526183,7079806,25855,25919,25983,26047,26111,812535,26175,812599,26239,812663,26303,812727,26367,
1206007,26431,1206071,674863,19519,1199159,26495,1206135
]
def dsa7_2 := unpackStates psa7_2
def paa7_2 : List Nat := [
0,2,1,3,4,5,8,9,6,10,17,43,11,13,12,19,85,75,7,47,
20,28,44,88,74,49,35,56,25,16,38,36,54,24,124,1265,1192,1083,22,1112,
1202,1289,102,40,73,78,60,55,29,30,1203,1209,18,3651,77,175,1372,1272,1288,1227,
90,82,209,1212,114,1231,1210,3365,3478,189,4101,4164,4168,4148,118,4344,1368,1373,1374,66,
3439,1165,1181,1166,329,330,1287,168,107,112,125,109,1198,21,476,104,1285,1201,1200,41,
37,45,1211,108,116,1232,1226,1233,1230,3264,1252,113,3367,1295,3448,260,4180,79,1118,1323,
93,34,1344,1357,62,1362,1363,1364,3172,1375,202,120,4097,190,161,148,160
]
def wsza7_2 : List Nat := [
0x1ef0601ef994df0071f061f051f594df00544dfab12ddf0ab1674df7dbcdf17,0x1001294df10c94df013b003b2e1aa1394df100494df16868c601ef0e081f026,0xf2e0a2edf2e029eddf0e000fdf0e03303b03b1e15e0194dff84df0071f0694df,0xa1f1e03bb1b06ab6ab1717000a4df003391f91f030e0110103b0f94df41b980d,0x4e08eddf0e010fdf0e03bb001ab001767005a4df001b01b01010690df742e03c,0xf026e4df033c05df0330101ad4df100215df13e06a4df005a0df0e0b41df0e04,0x41e020097ddf0335a01ef033010196cdf1007f01ef1002242e09c023010e0b1,0x5b5b0b0301040e090b030301019d4df100315df11e0dd003014e0229c0230221,
0x2301d0a65df0022c1fcbfbaafbfb2a21b0c1b0c68b68b0cbcb230d10dfc1cbcb,0xd1f3308b08b0db0cb022d010d65df002242e0be4df022ed02200c00c118ba6a0,0x303010174c7fb06b3010a75df006b6b40fd26b2e26b23123d2975df00e245e0,0x2551a5df0512e02240e0909d1f2b32b3010114c1fb5c0023010e06b6b42e026b,0xdf60e0255ca5df050e02a4df00fa5df0e022554553e02021b5e1f1e1f100f100,0x11012e0966df00ac0022f1f0e542e09e4df0229f4df022053b3b6d4df100415,0x102b6df002243e022af4df0220301015d4df100515df14e022d33b26df03301,0x1012d4df100715df10e023014e034d33101bc45e0301014d4df100615df11e03,
0xe85e4df1803f4df0811202830361e8238838b08b03360df33221141e02022b30,0x3bf1f3b3b422f12f055e05503b811802009b00a84df00b17df0e0228802f52c0,0x6b22bf4df0220303011013e0203031d11987df00e1012e0ab7df00cc002b2b22,0xdf001e232231082df21032fdb040226bce4df202214e23232121202000e242e0,0x209d7df6b4df009903003142f7d10116d5d242e022030302e1b58df0030108b8,0x72f1b0062f568680990030352f7d02113e2434df3628df232744df1b18df2120,0x4df60cf8df6a010112240e090902b32b302e1023012e032b2b312213b523b1e2,0x2c282f52c10f6606603e4df022cf4df7222e4df133d05df03381e62366366a48,
0xf1b8d11ba2f892f82e177151b311b104121b111b14141384df101c9df110220e,0xb240f4227b447b221441430fc1f407b2e420e47b47b41411414222e121c27b20,0xb17b11e4f99df40f44534df7be49df47b4a44df1149df411284df4a09df12e46,0xfc3e0be9df0e049947b447b7b447b144172f12b2f413b443b2e11c1c100f8d17,0x1303013171c11adf11311347adf112242e06b22df4df02203030101db0023010,0x21e17b52c81190912b32b30131e123113101031131150f50f1c27b52c8100122,0x88d2f808809c4df022ef4df722850561e82388388ae74df80c1bdf8a03c2f312,0xf122ff4df7221b55838001255c2bdf151510101c74df10dfbdf110220e8282f5,
0xcbdf0550101101022552e12728d155880df5a2f892f88c4df0e14f4df0e16c4d,0x1a74df092bdf12e06b260f02250052210015511220cbdb0452e020084bdf0555,0xf7270f8d158581e06bbdf60f0f2f0734df56cbdf05bdfe2f050e44df173bdf01,0xe099002b2b2e0100162f1213f0112f3b503f03b7c4df11cc4df115c4df17dc4d,0x13177123113ebcdf112243e022005df02203030101cb0023010e011e0e3cdf1,0xa112a21b0c1b0c68b68b00123113fcfc1011221122a60df27b52c81001121303,0x23f1231130e1010221e17b52c80e120213030131e12311310102211271b5681a,0x818025510ddf059b00374df0040ddf0e0221aa112a21b51b5686811271b56800,
0x1400110023011010cc00a0ddf0e02253b3b51e08b4df022105df0220503b401,0xf0021121e0dc0203030140011002_301022ddf00221e07b4df022205df0220303,0x864df0042ddf0e02233f021e0dc022ed02200c00c1140a8b6a02301d1d0080,0x22004b4df022405df022fa4df033e05df03300e1400da4df01815df011e02301,0x205052263f02114068b68b1e053f0203030e0464df1e030309d0530df30e143f,0xf0e010100112021b51b52210f86602f50e610fd2f662366060631e0dc022ec02,0x177151f003049ddf0013e022605df02203221001400cbdb00233030ac0046dd,0xf0e01ae0332203b8b008b40f2f01100173f022d2d0090f00100e35e031010014,
0x2f012e020e0e34df2e010110100e34e02b301221001401e102300144df0059dd,0x223b663b70f41420f01b021e01b01ae033229b009b03bdb4df41003d4df0140e,0x55223b3b1e0eb4df46007d4df01422f03f05020234df000eddf8e03c03c020f5,0xf0e03012e06b230032210010ca0dfb80df04002ad00301006e3df0e0ae4df5e0,0xcbdb043e020e030301011010e083f22b1f0223003221001011043e020e0ffdd,0x32fdb042e017edf0220220e03030e08d01ef0e03032e06b2fd0223003221001,0x1e06b230032210010cbdb040e0ad020e03103d19d2e06b22ec0223003121e040,0x3031e030304caa4c501df2a251b1b522866830f030fdbdb2dbdb36c16c1560df,
0xb4df41008d4df0143e024e01011012e06b22ec022500522116fb4c8b43e020e0,0x23014e09930300301101002e140b0f007201ef003012e0a0f0e033229b009bf,0x7680df1c7a0a0b701ef773710e70e09099032b2b3011001221e1405c5c1e093f,0x5d3400cc00c0f0e0e801ef0030e09d01ef0e07702201b1b73bc866815d1c11c7,0x6a01ef00100604df0e0fe4df3e0221e03003117d2e00c4df4600bd4df0ab36d,0x77143e030301011016e0331e03b003b102c4df4100ed4df011bc400ac00d0f4e,0xf568681e0e0ffd00ac390f030cc180f011016e030033003100110011aa11,0x101221aa145e023010099032b2b330031001dc1252f013b503b2e177270f1b,
0xe01173c3c001b1b13c2f066331224e121b586a0a0123113110e09900937c7c31,0x22b2b7a01ef02b11e09900bdbd01100d90df43f223c4df46000e4df0843e0230,0x1221aa143e023011e0990a3f3a3f2b2b2e0222b2b4c4df41001e4df00e143e0,0xddf63f003030e00b00b9903f0ff0f3100199177145e093011e0a0f9037c7c310,0xb2f1b0013f51e31e0ed0b3f21901efec020d34df379ddf0333f0b3f0ad01ef62,0xf011874df023f100704df99305df032b2b35e07ddc005051e31c4df300cd4df2,0xc013b503b2e1aa240f1b0060f5686893f0e09c0e0f8c073f03061f30064df153,0x10cbdb042e082edf0220220e030301011010099032b2b3300310015b4df12e,
0x14e09930300301101002e140e0b0f00a201ef003012e083f22c3f0223003221,0xf1b00725df568681e0825df08c2e0fc3f020244df389ddf030a64df192ddf011,0xbb1bbb6ab6ab1017099032b2b330031001525df12a25df013b503b2e1772625d,0xbb11008b76722735dfa23e3f221e3f22cb8d0df340dfa0aa0d3f200ea8c0a1b,0xbb0bb1e037371e06b22f35df0223003222e00d6c043e021e0afedf008c0e0bb,0xf00444dfbb99ddf0bb0cc080f0037371e06b2f3f022500522003fb4c343e020e,0x32b2b330031e0a35df02e35df0205052e3772b35df1b00c35df51e31e0c0ff3,0x17174e0c45df0e04d2e010100100d6c048e0efedf008c00330e0ab0ab1717099,
0xe0f64dfaba2ddf0ab17173e004f4e0109b009b645df4100845df014be0ab0ab,0x1445df10a45df013b003b2e1771545df100745df168681e0d0f04f00ac090f,0x3e03010405b0bdd003010e02780df031003d275df1090b5e0345df00b45df001,0x4fb86df10e05b5b0b0301040e0955df0e0312e090b030301012f5df100b36df1,0x30010090b03030101f47df100497df13e03010405b0b00655df0e0313e031001,0xf003001002ebeb203232101c08df200278df10090b5b5b0b0301040e0a55df00,0x1d30df4f10df07b4490b2e47b47b4141609df1442c9df1443010405b0b00755d,0xe15d06c450090b2e0505010142bdf100efbdf1005b5b0b0e424f447b47b41414,
0xb0e044f003030101040e090b2e0303010101f105b5b0b0e034f1e0501010550,0xe090b2e0303010154f10001f1005b5b0011f1e03030101040e0ad0e01005b5b,0xe090b22e03030e0bd01ef0e056cdf3009f01ef3005b5b0b0e0dd00303010104,0x66edf000b057ddf1e010014faf01ef109d9d0b0e021f1e03011004040e046edf,0x6edf000b21e09c0e031003dbf01ef105b5b0bdd1df0031f0033003b0104040e0,0x80df30b10b10b40ad90900b0b005b5b0b182df3e03030031010010cbdb040e08,0xb5b0b0e021f003050e01140e090b2e03031e066cdf300cf01ef3005b5b0b0b3c,0x31f1e033109b04040e090b1e067ddf0e08a01ef1e010176cdf100df01ef1005,
0xf1e03030031010011f90df890df147e0303010186cdf100ef01ef1005b5b0b0e,0xef0e09c047ddf03081f30174df1d2ddf0144f1974df0ff01ef2ccdf64f13e011,0x5df3031f031001155df1021f013b503b2e1aa124f1b0034f56868b0f11f0f401,0x1f1775b5b1e064f003030101047e0303010154f100b24df00b55df032b2b305,0xb74f7065df774f36d3716d171c50f771c707703ca1f0aa01bbb1bbb6ab6ab170,0xb0ab1717f50df0b00165df00303042f0e042e090b1e0bdbbbdbb1100ab7675b0,0x90b1e08c007c37c3010110105b0b00265df004d0f0f0101042e090b1e0330e0a,0x50221084f6c43e0202001b0ccd1cd164cdf105b0b1e0365df003030101042e0,
0x9b9b65cdf1000011ef61e055229b0410043e020200aa01ef00cd1cd1b4cdf102,0x9b9b75cdf1001011ef600205022601df042e032edf022b6edf02290fdf0e00c,0x5cdf1002011ef11e05522a4fa4f09b4042e02dfdf0220efdf02294f00ca01ef0,0xda01ef0e010145cdf1003011ef11e0a0f04d33010101bc44e001fdf0e0301013,0x2030221041e0202002b3010115cdf1004011ef17e033109b01bc4044e0d0f00,0x368b8b4b5c5c1e033229b04041e020200ea01ef0e010125cdf1005011ef1005c,0x1ef4b4b34b2fb3fb2284b84fc50df41f4b22edf4b4b084edf00e4b2020e4b30,0x8b8b4b14b2fb5fb228841f34b4b41f4bb8fdf4b4b049fdf00e4b2020e4b303cd,
0xb43e0eb0eb94f0055dd01ef0034b1b4b20721df0229b043e0eb0ebc1fdf00550,0xe06b6b020300e1eb99eb748df00eb303368df0124bd3f4b0e20b4fb4f05229b9,0xd01ef0034b34b006b6b02033010101c4f42e02262fdf0e03030114b14b301040,0x1040e09eb9eb002b32b30114b14b006b6b020350e0113c4f42e022c0f0e0303e,0xd4fd4f002050221140e09eb9eb002b32b3fd01ef0034b34b4a0df0203022
]
def wsa7_2 := unpackWords wsza7_2
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_2 : LevelN true rawTarget 7 dsa7_2 := levelStep_fast (nx := x6) (decHints (toC16 paa7_2) 4874 wsa7_2) conf l6 n6 rfl (by decide +kernel)
def psa7_3 : List Nat := [
57407,419774,26559,57471,57535,57599,157694,26623,57663,57727,923703,1054775,661551,399422,11409463,
11409470,137278,10491966,6207,268335,11671607,1185847,792631,530487,57791,57855,57919,57983,58047,924983,
1056055,1056061,662831,400702,138558,15342909,19537199,7487,19668271,269615,1187127,793911,531767,58111,58175,
58239,58303,58367,926135,926139,1057207,663983,401854,139710,17703355,8639,270767,1188279,795063,532919,
26687,58431,58495,58559,58623,921655,1052727,659503,397374,2363439,135230,3936303,17829935,3280943,4159,
4067375,266287,1183799,790583,528439,58687,58751,15935,278063,58815,924215,1055287,662063,399934,137790,
14031391,6719,268847,1186359,793143,530999,15604279,58879,58943,59007,59071,59135,59199,921335,1052407,
2100983,3839,3831,682095,26751,59263,59327,937079,19583,59391,59455,59519,937143,19647,59583,
59647,924279,2497147,1055351,662127,399995,399998,137854
]
def dsa7_3 := unpackStates psa7_3
def paa7_3 : List Nat := [
0,1,2,3,4,19,5,15,17,49,8,47,11,40,10,56,52,9,13,7,
39,73,75,35,54,100,102,78,88,66,96,67,6,103,3651,20,36,38,121,12,
112,34,86,31,141,176,117,107,92,24,93,263,64,161,74,168,332,177,3610,4097,
171,191,260,60,21,82,101,18,217,3697,3987,190,4164,4057,4168,333,22,3887,97,3895,
3902,261,2884,37,45,3080,136,172,478,3873,3995,120,218,401,29,30,25,114,4148,148,
189,160,77,118,1421,1420,175,237,178,16
]
def wsza7_3 : List Nat := [
0x245b183ec11aec4c8088012edf011c6edf81121f8886ddf8339a01ef0335caa8,0xdf8b31f1122d0df731f5b5b78b2c4c4c2c2c94c9789df5b5ba49df5b8b4c22c,0x517d51f0e530302526b51bd1b6d1125d5b75b75885598941f7761b82520711d,0xb04ba0b0b819c39c11252c0e53b93b9557b37b302522561f9c39c7d7d252c550,0x1d9bdf7771f7680b50b071839b116c9b4c8088002edf011d6edf811a4fdf0e84,0xb50b0711c62b112eb6622115b2b775b6f5bdf57886bdf875e5bdf51137bdf81,0xb511cbc2b112eb5b75b7f1edf57894edf875e1edf511e6edf81125fdf771b4b8,0x3cb11252c1e51010e53030252251cb3cb1125112c5500551a5fdf0e530302526,
0xb11665df2b12b322b2bfb865df22bcb9b9bcbcb19b11b61bbcafca6c00e2b1cb,0xba0b075180e12deb12b32beb2fb259b9b5519b11b1d1bbca5ca6c00eeb110d2,0xc2c2c14c15b5b8b8b1b5b91f0b81f0b45b31215bfb775b711c123e11b4b1b4ba,0xfb2fb7fb1fb1d1bfca0fbb7adffbfb1cd282df0d1122d765df720d5b71b2c4c4,0x551817771f766b1f6691f0b81f0b070a1f277117fb75b0fb40c7adf05b0e1fb3,0xa0ba0b0710301120115bfb5b7070f407c0711c62b112eb6622115b2b775b6588,0xb758857101771b4b1b4b85580711c32b112eb5bfb775b758855181771b4b1b4b,0x280df61b115ca5bfb5b71bd7c771d1bfca70f780f712b32b21ebeb5b75bfb775,
0x22daebeb2deb59b9b5519b121f9beb55eb9b1b1d1bbc9beb5cd01ef5eb9b0eb1,0xb2b0d2bcb9b9bcbcb19b141f2b2b001e2b0aa01ef02b2bafca6c02b12b62b112,0xcb1c881ccbc3fdfcb1c80501ef81ccb1b4b1b4ba0ba0b01c2b2b33118c2b0d22,0x107701b61b6a5ca5c001c1c1132b1c322b21ccdfb1c1c2020dfcd1ccb88cb51f,0xf3d5eded5516b107701bdd1bdda8da8d03d123211230e21001b65ca5225516b,0x2e0d1edf011f6edf01186fdf0e04b00b0b8281c1f3c1f112091df90f3d90f3d9,0x30224cdf2006011ef2001030112042e0fd0157fdf0e030302202010bc0116c04,0xceca9b5b6df001030112040e0b1edf01107edf01128fdf0076ddf033ba01ef03,
0xbc2ab6ceca9bdb8df00114011965df0103ab4e0906df011716df011060bc226,0x18bc8df01402ab11097df2abeb8df20114010300ab1e0467df011577df01101d,0x9df411299df0e4d1f4d1f0e24c8b4c31abab124010101e1258df0e14b14b2218,0x115abdf0034bdf0667cbdf066220b868148b411abab424cd08b1e4b59df41186,0xb8a8123211abab4011207c20106011abab021e6110bd461e0d5bdf01147bdf0,0xfd011a0f011b0f0e04b04b220b8a8103011abab0242e0a0f01e1f0e04b04b22,0x4b04b003838103011abab0042e0fd01f1f0e04b04b003838103011abab0242e,0xe1f011f1f0117c0e01d0bc003ec39b80f01030011e04042e0c1edf018afdf0e,
0x2e022fdf0111efdf011c1fdf0e000f3e0ca01ef0e0226ceca9b106011abab42e,0x2e062fdf0e0d0f0e032fdf0e01501ef1e04b04b220b8a8003311c0fc0f08c404,0x91edf01127edf01180edf0e0b0f1e0606225caa5c00113003abab02003a80df4,0x242e0fd0115cedf011feddf0e0b0f1e0dd0dd228dedaed10302211200242e0,0x302026b56b51cb3cb11a502f72c550055101551b4b1b4b20ba008a7103020e12,0x2b6b6df001030112041e0909acfdf007b3020225254d030992043e09cbfdf0e0,0xf001e130c00536df30c7b6df30114011b65df0100c25e09d04d30c0fc06c06d0,0x121e1558df113310b10b070709091140100c0022e09093308c06c05d0ebfb8d,
0xe412f12f48b11244cc45b022e4949799df448b8b40b40b45b45b0c0c1321401,0xc0c1123307c3012e0adad061120cc0221107422e0909cabdf006600b00b07071,0x4043e0909eefdf00332e0707100c0c03112043e0909e0f003300b00b0707130,0xd06112243e090990fdf0e000f0e0330e0dd01ef1e05d0eb80f010e00c0c03210,0x1ef0e03300b00b0bd01c000c0c118c04043e09d04d7c2e0fc06c06d02b10ada,0xedf0e0e0f0e0330cc0cc020200110c0c0300202023c42e001fdf0e0f0f3e035,0x9aeddf0e0e0f0e03308d08d03d03d101e322f22f031120cc0c65df41b4e09093,0xe0707101b0112002f742e0ac9ac90034b1b0a0ba0b070711010e3003112045e0,
0x40e03b9a201ef0e03030202252510721df011601df043e090900f0034b0020b0,0xf81df320201f400bb175df0e0324e011030302026b9c6bcb8b6df004d0309920,0x42f532f50e16c8df3e032023c40bbbb0130021e011030302026b56b5cc8df1e0,0x4252f2c52f2c302040e0bbbb010300e293b3b9b58df009303860df22368df022,0xf382df0e108adf2044bbbb4148b8b4242410f242d08b1e411f99df0e48b48b42,0x20f020f02026b56b53223228b623f5c22bbbb2123233c10f11adf22322362f62,0xcf6ddf00330310d9ddf0020e0bbbb0100602020660e23c05d461e0116bbdf0e0,0xdf005001ef00302011bbbb311321210da0df40107c101130e010010320204023,
0x202023c42e01172f0e030302026b56b50030f30f0103300220202242e013b82e,0xf11b3c301f5ca23c10f210f3c11b701ef3c3c311f282f6b680df00bbbb010330,0xbbbb0100302200e65df4a40f042e011e801ef0e03031e042f532f540f40f482d,0xb010360e02233c42e011afedf0e0d0f1e03030e0ed01ef0e06b56b500075df00,0xbcb5e033208c0201f4042e011efedf0e0f0f3e0da01ef1e02026b9c6bcb00bbb,0xfddf0e072f1e030302026b56b500bbbb3003202023c42e07c2e030302026b9c6,0xbfb74c808801180881b4b1b4ba0ba0b056b70030f30f010330202023c42e011f,0xbbbb010330e0ab0382f42e00e1a0f0e0d0f0e04b04b220e070761f839b7d7d29,
0x70700475df00bbbb010032e0375df4340f042e0111901ef0e04b04b2e070700,0xd3b4d7b37b3020229c2cb1e092f0e00c02020211f42e01900f0f00330e00b00b,0xb91140db0103002003b93b97b37b302022525001140db011675df010322e03b9,0xb443b93b90e48b48b424222c22cdbdb1131214010121e17b37b3121215153b93,0x112066221105d46003b93b9007b20f7b20f02022525dbdb44148b4112442d08,0x1030112040e03b93b9007b37b30202252510dbdb30112040e07c00dbdb00106,0xd01ef0e03535801df0dbdb00103021004040e03b93b9007b37b31e03535dbdb0,0xe0ea01ef1e020229c2cba2fa2f001060112240e03b93b92eedf3e07b37b30e0f,
0xdf6e05501ef0e07b37b3020229c2cbdbdb1e033118c04040e03b9d3b4d7eedf6,0x7dbdb03b30e0df2011407c1e09d3b37b20dbdb1e011300320202ce0df40e0cee,0xf4bb2f4b220e0707db81839b1129bfb74c80880ac9ac9881b4b1b4ba0ba0b052,0xc0112042e03b93b900337b000b00b07074a0df0103011ab042e03b93b900b2,0x302022525b20df3bdb092f0303b3b2042e0193b0e0c2f3c2f302026b56b5db01,0x4edf1e01012e03dc2c2cdf20682df0582df0110130112040e03b03b91e07b37b,0xe0606df011816df011d26df0302fe5df200c36df21e010301120405eddf0e0a,0x1142e0385df011a85df01103c0f2d2f022085df200f85df200806df0e0016df,
0x3022020367df0e0d67df0e0267df011677df01103a87df02d47df200597df21e,0xf02450ff75df060011edddf0100f003b01ef000e01ef1e01143e0101ad3e2f03,0xe030273cdf2007011ef20e07e3df0e0485df5e066118c8c1e0d75df4a00185d,0xe85df23e010130c03112ab0202b6d0404eddf0e0b4edf0e02eddf01137edf011,0x885df00585df0234df16501ef2101ef985df011bddfe2f093ddfd2f0285df20,0x330032002b75df21b85df028c608c2e26b6b1c75df1b00e75df6a5ca5c685df0,0x3b538df3b01928df100f38df00103468df02808df100378dfac2e03b3b037b7b,0x1dddf0e020fdf1e030253cdf2008011ef200302042e0f70df0e300e2c28df10,
0xe01011e07b30243cdf2009011ef23e0730df3302020211f401eddf0e0c4edf2e,0x1147edf011ecddf0e030fdf0e07b01ef03cca0111efa0100e301120407dddf0,0xf01032024e0406df011916df011f26df030202346df20e0103011a042e00dddf,0x211ef2010301120fb042e0dcddf01157edf0110e0302020211ef20114011995d,0x41e01011e07b30202b311ef20ac030acac2043e0ac8cddf0e040fdf1e030202f,0x6011206642e07cddf01167edf0115cddf0e050fdf1e06dc291cdf2010301120,0x1f20114011d95df010320e022e0306df011a16df011036df0302026e5df20e01,0xe060fdf1e030202debdf2010301120070f42e04cddf01177edf0110e030202a,
0xdc2cd5df22e0103011202241e01012e030202ddbdf20103011201143e011cddf,0xc6650f6cc1e6dc821df6f6df650f50f611664660110a5df010625e01011b6dc2,0xb6dc2dc29f7df100100e16646601060022e01011b6f2f2f2f2147df22e016118,0xf2b8adf24160f11260f660f0e68bf19df1b8ba8adf60f6612166466010125e11,0x6d462e01011e0b1f613f203f27c20148b4112440d08b2e41411e41b8b13f203,4609226301645329
]
def wsa7_3 := unpackWords wsza7_3
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_3 : LevelN true rawTarget 7 dsa7_3 := levelStep_fast (nx := x6) (decHints (toC16 paa7_3) 4180 wsa7_3) conf l6 n6 rfl (by decide +kernel)
def psa7_4 : List Nat := [
6783,268911,1186423,793207,531063,16259707,2103931,59711,59775,59839,937207,19711,59903,59967,921143,
2494011,2494013,1052215,658991,396862,134718,9834046,9702973,20844087,14421551,3647,12979759,265775,20975159,1183287,
790071,527927,2100795,15863358,60031,60095,60159,60223,937271,19775,937335,19839,5767671,9437687,9568759,
2490871,1049079,655855,655863,655847,13894135,5898743,393719,393726,393718,11403767,2359799,7471607,6685175,131575,
131582,131574,4456951,4456958,4456950,10486263,7602679,11534839,4588023,9699831,40632823,15335927,15466999,4850167,7995895,
10617335,17695223,3932663,9044471,6816239,6816247,6816231,40763895,16253431,2097655,17826295,14025207,511,1442287,262639,
11665911,1180151,786935,3277303,1442295,4063735,262647,4325879,524791,503,40894967,5505527,12714487,8520183,15598071,
15729143,1442279,262631,786939,786931,4588030,4588022,9055223,11263,11255,3943479,11327,11319,26815,8191,
1187831,8183,60287,1051447,658223,396094,2362159,133950
]
def dsa7_4 := unpackStates psa7_4
def paa7_4 : List Nat := [
0,1,2,3,5,4,6,8,12,9,10,11,13,7,24,21,20,125,40,78,
25,16,17,112,1415,22,3651,82,15,158,1083,161,1480,38,1551,18,28,3496,3510,3485,
1470,1478,1500,3077,3488,36,34,4057,127,2918,32,53,47,19,88,31,4368,3849,4097,1534,
190,1469,29,1464,90,97,1483,1506,4384,1513,3385,1468,1577,1580,1590,1591,1606,2988,3022,44,
56,52,1585,1444,99,1450,63,3105,3101,3095,3099,3096,4366,3497,3495,4367,3706,3511,3097,4369,
3850,225,4371,237,1587,1456,1588,1458,55,109,1462,30,1471,1467,1576,1466,1465,41,37,45,
1481,1479,1482,114,108,116,1502,1499,1505,1504,3076,3081,3079,1603,3078,3085,1511,3086,3088,1509,
1512,3278,3333,113,4382,3386,3384,3424,4383,3710,4116,1602,3487,1566,4194,3492,54,3080,1589,4385,
35,4388,4067,4389,39,1510,4195,77,79,118,43,1604,4391,1605,74,1643,334,1666,51
]
def wsza7_4 : List Nat := [
0x44505443e01011e00b41e058bdf4010401120445443e01011e00b4cb2cb26d20,0x1013e0cb2cb221f2010401122445443e01011e00b41e05abdf408c010402100,0x427d5446e03cddf0e07501ef0e00b4cb2cb26bbdf24e044115b0580df050524e,0x440df440e4b7b01ef4b0e41e4b31f44b10c1120c4454fb0b40b0e0111e020204,0xc29123211230e210b467022001910bbbb00b40b476762214b8d4b44b114b4b84,0x1c1c00b40b51f79d79d01c193911299b99b9099001910bbbb00b40b41f79c79,0x1f0302de5df200d36df200db001bd37b112460df61f1c61f1cadbbbbadad1bb1,0x11ac0e030242cdf200b011ef20011501181f010322023e0206df011b16df0117,
0x1caddf0e070fdf1e030232cdf200c011ef2001030112052e00cddf01187edf0,0x7edf011baddf0e080fdf0e06c01ef030222cdf200d011ef2001030112052e0bc,0xf0110488ce5df200e36df700db0e0d76df0e01091f33011202250e0cbddf0119,0x4486b107df4004b1d8df04112c0e45011ba5df010400da5df5e0106df011c16d,0xf200697df700fd8df00182c8508846b115b086b002d8df8014112c44046b4411,0x608df100478df1002f8df00e12c0e4501044e0067df011777df011045b5bb47d,0x11059df0e5e79df2e588d8adf1540e16b0e45010101e1728df0e1048df1e1488,0xf0e031f0488a011ef4015b1fb1f55a1f55115585585cd041e5259df511969df5,
0x1f0488dd4010401100fd1df2e41103b541e045bdf01157bdf01125bdf0e0f8bd,0x11886b450115b084fb80e0104011006b2e452e002f011f1f011e1f0e0d1f0e0c,0x20042f700104011006b0e452e032f01122f011ed0e045b5be1f20012f7001848,0xc0e0ed1e048872f200dd7001040e0116b0e452e032f0e062f0e052f01048802f,0xbc0122f0e092f1e0400f1f40082fe50df00104011006b0e452e0bc01152f011a,0xf1e0dbddf01aaddf0e0b0fdf1e0400c1cdf4002111ef300104011006b0e452e0,0x52e062f01192f011ac0e0400d1f400b2f970df008c01040010e00e45050a2fa2,0xe452e08bddf011c9fdf011eaddf0e0400e1cdf4004111ef300104011006b0e4,
0x1f513e09bddf0112efdf0111bddf0e0fd2e088f1cdf2005111ef7001040110e0,0xf0e0bbddf0e08501ef1e048802cdf2006111ef75e044119a5df5b005b800850a,0xd04011006b450e01100fb0400c1f4004b00115e06b1e47d52e0ebddf0e09301e,0x4226776104011006b0e452e042f01182f01112f0e0b2f1e04c2fc2f72f40108,0x1e04041f229c97910302211008452e05bddf011b7edf0116addf0e0c0fdf1e04,0xdf1e04051f229dbb7bb103020e1008450661e0bc0115cedf0115addf0e0d0fdf,0x1011e00b482cb06d200dd70010301120028452e0daddf011c7edf011ac0e039f,0x11e2f010324e000f01d2f030202be5df200046df2003c0010401170445443e0,
0x5df200146df21e01030112052e0cc0146ddf0e03020221cdf200c111ef200115,0x211cdf200d111ef2001152e01103f010322e0ff5df011d16df011f2f030202ae,0x21e0986df0e0321e03c00c96df2e01030112050e02addf011d7edf0110e03020,0xe5df200846df21e0118a6df010326e0313f33202eb55e0302024e5df200746df,0x116df0622101630370e6111d6df6163630e6060391f33112251e01011b302023,0x854b33f045e04408622611307df01005b0e01e8df00116623f4ab0e6df5df260,0x11877df0110310f22a87df022947df200797df23e0ad8df00db001b1b1182c8,0x8df100578df100d17df0113e8df01e153e01014c33d26df033022022e0f57df,
0xf0010321e06a5df004e8df0e01e138b20f313211207b3b0501001124e1312124,0xd7df4c5df010aa030032860dfdc202243f30f152e011030302e20434df01858d,0x30373fdc01222e1558df20f11b75df2e18df1263f1053f1040f05a5df15e8dfc,0x2e211ca8df010322da8df023e031b1b3211284181e193f0b0083f476760aa00,0x3e26df03360e711af8df7173730e72a5df70109df77020221150e0a0a01b31b3,0x2120b20b2525aaadf22110eab1a3f4ab50f770770bf5df011f16df911af5df23,0x2b5252baadf25112e219b12b0c0bec20bc3f6b3f62e299240b320b20511c29df,0xd5df22e51512bad0df70f2b52b112552560fcd502b1e5f49df511a69df5110e5,
0xb21e5e3f5534df13a9dfb99dfd3f51799df70f55c75df2349df52daadf219df5,0x23e0d9adf0e05aa52b552b2b552b255293f21f3f5285582e29b9b2fcec22b22,0xe23230e2e95df20eaadf2201153e01014c33f26df03302023b0110e9df01032,0x1185adf2123230e202032232204f04f9b12b4ab62002112303023299b22f0adf,0xa1bdf6163630e6c95df6002bdf660314f32111e22b4ab622a0a21b31b30230e2,0xf2124242020cccdf22110e61a3f46624f60660ad5df011026df911640470e611,0x244880df4c3f6b3f69d5df0e2216df0e27d5df211126df9110b446360011b2bd,0x244221107b3b0541e015bdf01167bdf0110e0402029111ef2011442e2191ec,
0xbdf34f0121f80f00e75df293bdf02b111efe2bdff36df22e010144c80f404112,0x8454f088d5df22dd5df226d5df29fd5df915cec246461e044f0734df1bbbdf2b,0x1910b40b47676001174f212323200d220220aa001b1b2e0200283f2164f0233f,0x311200207b3b052e094f01184f0110e03020290f20112e21910b40b476762e2,0x761e005f0834df1f4fe4fd4f01c4fa0f00085df2b4f020da4f22e010138ba0f3,0x20e021e06ccdf1e0aa031b1b33003200263f2115f0284082e29915c0b00fc476,0xdccdf2201152e04d5df011226df011921df33036df03302027b01183cdf0103,0x230e2020112211a60df12b4ab6200221230302329911c5cdf2123230e2a95df2,
0x7676001125f212323220d22020111e22b4ab60e210123030230e2110acdf2123,0x1104085026261100ddf01045b053ddf1e0112e21910b40b476762e21910b40b4,0x6df0110404225076761135f010310f10f00b0f1e01148841e05c5df011326df0,0x1103371f033025002201160ddf010322020db0003ddf4e01142e03c5df01142,0xc0f0103030250022011f0ddf0103200595df0063ddf2e0111e02c5df011526df,0x25005b5df02946df020e01141ddf01032251ddf020095df0073ddf2e012211e0,0xb4f30055f3008c08d30e245f11000c5df011726df0117b5df033236df03300e,0x73771e040f011d0f0110404001140225_076761e075f01165f011030e0d85df1e,
0xf0103fb0020e0200221010b40b41150f67723f40e750f24f711d5ddf71737070,0xe35e0320200250299200d6ddf0e038bfdf0025e01018b31120025007b3b01185,0x103020294f20095f2000e34e01b302112002501e21188ddf01036cfdf0020e00,0x22992299250e01d0e0b5f0e0324e0100138be0f30320021107b3b054e0a5f0,0xf476761e0f5f1de5f0d5fe0f00385df275f0205f20c5f26e0113003300320022,0x1106f010e0321e0aa031b1b33003200240f21706df0284082e2991e3f0b0044,0x87785c5250c00b11ccddf012e00b22e0a0a031b31b1b302112002e25016f16f0,0xcc5df5700ee5df0254b54f0411fdddf010db00fd4e00e01ef5e06c06c00c411,
0xca0dfb80df050117eddf0103c00aeddf1e0321e08e3df0e0506df5e04411881e,0xdff2f303112002022052e011bfddf010e030edf1e0325e01330d2f3031120020,0x8b36f30311200207b3b052e0cc011a5f0110e03020226f20090f22e010133191,0x34e010138bf0f30311200207b3b052e0cc0185f0e03020284f20046f24e01013,0x138b01f303211e05007b3b052e03addf011ecedf0110e031e0a0cdf3002211ef,0xdf140b0b411677660f060f3b1116fdf3b10e3b323bb0cdf23b3b560df8c3e010,0xdf52e0e9ddf011d9fdf0110e031e0c0cdf3003211ef3002d3d3d2d501df1280,0x520080f021e0d5f01176f0110202c4f20066f24e01014721df041122756f2d65,
0x3001ef0e0244df003101ef1e03201fe0115b005b8008dc5df52000f5df0270f,0x299254e01d00c34df00e2f0e030202e4f20086f25e0aa30300302202002e250e,0x230f9b29b99680df9b9909099b501ef0e9320e95e0113003300320022_0022992,0x43f30f3500234df004201ef1e0d34df00d501ef1e032e09901100b0b93eb6776,0xf501ef1e021e0804df0e0e06df3e0111e0300322dc2e0fc5df57003f5df09c3,0x2f0cdf2006211ef27e0331e08008201d5df52005f5df022eb5003c008401ef2e,0x2a6f20a4f24e01138b0303200220296f3d227d54e01addf0e00601ef1e03020,0x2173f0284082e29915c0b00fc476761e000f03c1f5fb5fe5f014d36f00db2b0f,
0x20e0aa031b1b331b200202111e254e011b6f010321e0aa031b1b330032002c0f,0x1ef01031e02296c6c000b0b2314f077332114e210b4672020114601ef2123232,0x601ef0101b23e0aa00c6fc6f02200d90df45f112d5df57007f5df0652e011560,0x117601ef010323e0aa0d6f3d6f1b1b2e0111b1b3d5df52008f5df00e254e0116,0x3e6fe6f32002aa299252e0aa8601ef0a0323e0aa038b1b3200211296f3d252e0,0xf035f0a85df265f081f2f4f74fd4f2995df017f25f07f2d95df0e0f6f0f6faa0,0x5df21d0f0284082e2991d3f0b0034f4767606f03d3df0b6f003f01d00f076ff0,0xc801efd0f01eefdf01f00b85df0b3ddf0015f3027f300aa031b1b3300320021c,
0xe0dcc0f004041e30d5df3004f5df1f3f0b0064f41e31e0006df0334df15901ef,0x202a0f2011f23e01018b31120025007b3b011fb032e0904dfaa626df031b1b35,0x200220f2101f025b405b2e2991ec5df0b001f5df476761e0e0f01f0f014d7c00,0x38b11f30311200207b3b052e095f01146f0110e03020226f200aa031b1b33003,0xfc476761e0c5f0044df117f86f07f0166f11f00f85df255f020da6f22e0101,0xe21198ddf0130acfdf00200aa031b1b33003200253f2127f0284082e29915c0b,0x20bd37f052e0c9ddf011f7edf0110e0303020220200e34e01b302112002501,0xdf1a601ef5101ef856df0107c34d030295df2d3ddf022023e010130e1df03112,
0x330032002356df21956df0284082e2991456df0b00556df476761e0656df0144,0x110e0303020220200e35e0320200250299200f6ddf0030cbfdf00200aa031b1b,0x107c34d030695df2e3ddf022023e01147f01130031120020bd37f052e0cc0110,0xf21a66df0284082e2991666df0b00766df476761e0866df01f4df14301ef47f0,0x47b05443e01011e07c000b457f257f26d20090f20e0aa031b1b330032002566d,0xddf01108edf0111e0ed007c0e048200ffbdf2008211ef7001044476df4011204,0xdf0110e041e000cdf4009211ef34e0101444c186df404111e04407b3b052e0a9,0xdb0b0f00b76df40386df43e010144c67f40411000e456f2d452e0b9ddf011e9f,
0x3e4991976df100a76df2e41e0c76df0444df1b601ef6101efe76df01fd67f00,0xf1e0302024fbdf200d211ef20e0aa001b1b6e0876df01f76df01776df04086df,0xe030202847df200897df200ae6df0e00e8df0e01030112051e0166ddf0e0e0fd,0x22468df022308df100678df6c1e01be8df2e0313f33202eb50e033a86df03024,0x79df1e52b52523dadf25302052e05d0e300e21aa1428df100148df001031e1df,0xadf0e2323122121fbadf221e52b9c0df0e2b5252577f25cd02b3e5949df0e5f,0xb52b3e024bdf0e009bdf3e0202c211ef203223222b2ab61e25d0e323eb77f229,0x1e05d5d1e0786df00202084b0e2eb03
]
def wsa7_4 := unpackWords wsza7_4
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_4 : LevelN true rawTarget 7 dsa7_4 := levelStep_fast (nx := x6) (decHints (toC16 paa7_4) 5225 wsa7_4) conf l6 n6 rfl (by decide +kernel)
def psa7_5 : List Nat := [
15993662,23202615,3935023,3279663,2879,4066095,265007,13110071,1182519,789303,527159,4328251,16780094,60351,26879,
9727,271855,4351,528631,4343,1053239,660015,397886,7475743,135742,17961534,9048607,4671,5509663,266799,
1184311,791095,528951,8524347,19010110,26943,27007,27071,60415,27135,60479,60543,409214,15999,1075767,
27199,671407,16063,60607,151166,20095,1075831,27263,682671,27327,60671,1053303,660079,5902973,5902974,
397950,6689406,135806,10883679,4735,18092639,266863,1184375,791159,529015,10621565,5509758,5439,4855102,5438,
60735,60799,60863,1075959,27391,669807,14463,60927,1049847,656623,394494,132347,132350,132346,9700603,
21628151,1279,263407,24380663,1180919,787703,525559,8520955,2098429,4853691,4031,4027,27455,27519,60991,
1068727,675503,20159,1076151,27583,655919,655927,655911,13894199,5898807,393783,393790,393782,11403831,2359863,
7471671,6685239,56492599,131639,131646,131638,10486327,7602743
]
def dsa7_5 := unpackStates psa7_5
def paa7_5 : List Nat := [
0,2,1,3,6,5,4,12,13,8,11,16,7,19,21,10,20,22,9,109,
99,15,90,125,79,55,3651,38,108,82,25,62,32,127,49,66,1721,3404,37,47,
50,18,3376,1837,4399,3856,3428,112,24,4411,45,114,101,136,28,17,1775,1792,92,100,
73,3056,3052,4398,3435,3053,51,4401,4168,3439,2918,1551,78,1698,1690,31,1703,3037,87,238,
298,334,211,1931,93,2874,1932,106,27,46,116,2843,3664,192,1756,1749,113,53,1739,44,
56,1415,1773,1776,1782,1789,1786,1781,266,239,1788,1785,1790,3868,336,103,1112,1832,1095,1833,
1830,1829,41,1842,1862
]
def wsza7_5 : List Nat := [
0x5e032d0e010130f10040f13e03eb0e30101016b64e030f0e020f1e0301011d10,0xf0fdf0e0310e032e0eb310106016b0050f0e03fb0012e03eb330030101016b6,0x6b64e03d0e02d1e03010160f1001d13e03941df0e300110101163e04ba2edf1e,0x6b36b4916b70f170f2e6b11fdf0e6b316beebdf16b6b680df1e03eb0e3010101,0xf0301100686df694c064e056ddf0e021fdf1e031e0febdf3000311ef3004c4ca,0xef33e03eb0e30101016b62e050f003d0e03010120f10080f11e0886df1e05a0d,0xdf1003311ef13e03eb331e01136b64e096ddf0e0dafdf1e031e01fbdf3002311,0xef11e0345df7e033105b00e80df16b6060786df013e069ddf0e090f3e01012fb,
0x10106016bfb037e0303033101015c62e049ddf00a0f0e0301013fbdf1004311,0x1e030301011012e03eb0e30101016b64e040f0e080f1e03010160f10e0eb330e,0xe023e0a2c4d14d1b0f1001d13e0782df3300110101bc0df64e036ddf0e031fdf,0xf0e041fdf2e071006ebdf1005311ef9000c0882df0e0d86df000c0c1073b61b4,0xf6e07ebdf5006311ef33e06c6c1e0296df3e0cb0e86df6b64e02a7edf0e016dd,0x7311ef11e0196df1e06c6c1e0396df5e0096df6f86df4c064e026ddf0e051fd,0xd0f0a6df30310100116b0820df5d064e02e7edf4e02d00c0f0e0301014ebdf10,0x1720df220df115c64e0a0f0e00601ef1e0301015ebdf1008311ef19e03eb1e3,
0xf0090fe0f00895df104ddf01996df103a6df16e03d0fe0f303194df303310011,0x1796df17be96df7b1696dfa00896df194941e0f0f0b34df02601ef4101efd96d,0x55df0e0b96df030033094dff84df01a6df0f0f31001596df10f96df0170071e,0x78df20e020239b3322116020339a6df03010e0202830101747df100997df13e0,0x1f01b0e62622e61b6161beadf1639b0e3210e2602033213e2832121208df2007,0x311ef10213122131b10b49b0e3111c334e11eadf11261b741df0e1b622161160,0x21e08301016d10209b9bdb2e011f00221073b112205d61b0e02021e08db0101a,0x3010121f1006d1002030e09b32210601103fb0e01002039b0e3022101161e020,
0x122130e1a20dfa2e1df31f9111c331edbdf1e12039b0e3022101161e02021e08,0x41f02039b0e301200336061e02021e0831e0fdbdf300c311ef30021641df13,0x11ebdf100e311ef1002039b330022113361e02021e0831e00ebdf300d311ef3,0xd601ef0e08301012ebdf100f311ef17e033225b00711606011f010e02024e01,0x9b32db221db6051f51ffb8380dbdb1e02239b0e300310100e15c64e077ddf0e,0xe02021e0a2c61f161f1b0f1006d1002039b0e3022101161e02022e03010121f1,0x2021e0d40df3e1df71009dbdf1000411ef900209bdb1e0aa6df00221073b61b4,0xe0c0f00c70df301018dbdf1001411ef10020f80dfdb1e0ba6df002200cb063e0,
0x4b1063e023e0670df301017dbdf1002411ef11e0201e3ca6df30221063e02021,0x1df3303010101162e04b22e0383010152bdf1003411ef100b20df4b4b02e304b,0x33010101060df62e0223d0e04301ef1e030301017b2b7b2b41f0e04b6df00b2,0x1b1b0e1a82df020982df33022101160e04b7c4b7c1e08383010112b12b0e0202,0x2b105aa0e1211b12211b1e19c11b1b1e16611661749df618c089df8c16649df1,0x5e0202030381f0110e021a1221a111b2c9c1a7d71f10011001e5ddf012b61fdf,0xf91f12130c3568df30e10e20302210660df063e02020e0303011022602030011,0xfdf2b10130330e13113111b50b411fb6df113131211210c0c1328df2191f248d,
0x14b04b102b2b0838332e10c6df1131311313118d21b50b4100122b5ddf012b71,0xf3bdf12277bdf022d3bdf042b19bdf2b40a1f4550e42131312213111b50b71f1,0x42b81fdf2b404330e424542240e5449c6df44220e4550e414bdf14096bdf041,0x33b1f0110e0243422430e450b495ddf140d4edf04175ddf12218edf02255ddf,0x1102260203001009d0c57df0e0e67df0e0b57df022977df022957df033587df,0x2030221009d6045ddf0e0e4edf0e025ddf02228edf0220034ddf033fa01ef033,0xe2c1f228df0e2638df0e2028df0e2348df0e2f18df233f58df233668df212212,0xedf00e1254ddf012b91fdf2b1024ddf1330b01ef00e30e13210e21b50b421210,
0x312213111b50b4ac0e120202b2b0130330e12131221311221b50b415ddf110f4,0x94221200e2448b50b0e4243430e4a57df140f67df0411202430390e402b2b021,0xb224bb3340bbb490b2fadfbb43240e28b50b0e4242424128df0e2738df5e2323,0x30b220b30b0b220b0b2d6dfe1f33d1f40bbf8df2e0b20b390b3fadf0b0b2bb3b,0xb44248b42248b1e458bd1fe1f549df146269df641126268c8c641b64bc0e420b,0x202b2b0a1f455ad55bc0e4091cdf1442434224344220e450b402f2e4243f1f4f,0x31312f449402f4424542240e5443d6df4422448b550e4c3bdf140a6bdf041120,0xb0e4ac14012f041120202b2b0430390e4243422438b5440b0e412bd21cccc14,
0x42243448b50b0e4ac44960df2dc2dc22f22fdc291df3dc330e424342243448b5,0x3323342331e0df190df0e328b51e3d4ddf3309cedf00e320202b2b02302e3243,0xef04490e423523322441e38b51e3e4ddf33059fdf00e320202b2b02302e3ec32,0xef041430392e433225b23e40b0e4f4ddf140adfdf0411202400414ddf4401b01,0x949f41df4422344343431e48b50b0e405ddf1405301ef041100174ddf140e601,0x248b431c340b3331f22438411ef447411ef14411243942bb30ebb8b50b4bb4fb,0x1213122130e132f1e127b20abab0a5a59494ac4e127b20abab0a5a594940044,0x2210e09d6df022dd6df0227d6df0e0fd6df0e042f0333e6df03300e1600511ef,
0x17507ad6df1132f0e17b7b20abab05411efa0072f59494ec02062f3300e152f,0xa4df22e6df02388330035b5df301e6df0310018d6df12ed6df016d6df100e6df,0xc002131221311b82df2a59417b7b1127b20abab0a82fa82f949bd0e04b4b3e0d,0xb2b045a34d491442131221311c82df0a5941cdcd112cd20abab0a92fa92f949c,0x203303012e020203d87df011010a2f0024542240e5448b5901df41001120202,0xd18df207c448df7c0203768df012112002030221063e0202fc0e03011010226,0x3030101064e043ddf0e0a1fdf1e0302e1301060e0ce6df0033ee6df0301022,0x5b4114a2f0e0dc7df0e0200e3001221064e033ddf0e0b1fdf0e08302e100b2f,
0xdf0e2548df0e255271e21e088225be90df5b5b63bdd0520e0507df0e05b5e055,0x1fd2f00e75e6249df0e6189df3e671441881e27cb7763bc2f0520e0271e2c18,0x7de0df755607df55220e50e73b3b575759c575ad0e52dcdf5722e6225b676776,0xed73b0e72205d60e75e083bdf0e029bdf0e05507411425225b3e52521e52b0df,0x2f3b5ecbdfed3b59c7f2bdf75203b883b3b003b6b5df500e2f005225b07fd1df,0xdf523f8f6df23f22f6df3b13fbf6df13f3b1f6df57ff6df573b882e3b03f53bf,0xfb5054b4b3e5ea4df253f521e5c2f7243f57dd5b533f55b4f6df557f6df553f6,0x7df0200227cb775b063b03f055e05563f0e07411425225b0e52255cb70e5057,
0xdf0e055003aa3208800225b07cb7763bd2f055e0fc0e063f0e05507411488224,0x75e0fc2e0773f83f83f73fec020883e0720e05056063b43f055e013ddf0e0d1f,0x5b5b050563b33f055e093ddf0e01001ef0e055003aa33e0225b07cb7763bf2f0,0x741143e0225b070776060e2f0580df5e053ddf2e0741142088776df50050022,0x870022883e0707cb0e75c63b53f051e0f3ddf0e0a301ef1e0544df0e0b2f0055,0x20e05b2e0cb76063bed0700fb07008828cb5225b863b207df051c1cdb0db880,0xb07df322017df322907df0e3317df1e3133042f03717df03062f3306c01ef306,0xd07df055e0f2ddf0e0e1fdf0e03307040cb6df16072f10ec3230e152f2210e3,
0xdf0357055bb6dfaaac6df520388330037b5df300517df00322107507c07df6a0,0xa07df12117df31807df13417df312e37b7b20abab0979738833003e07df30217,0x60917df055e0e2ddf0e0f1fdf0e033070bd010134b4b3e3fa4df2617df321331,0x2088300322105760e17df055e0fc0e09dfdf0e033070cc010120883300221057,0x12e020303e87df01101093f0020a0225b07762c0a771e00c00c2e05300974114,0xdf0e03030110103212600e20211e2618df0e2323868df21202000e2602202300,0xe03030110102262e02030010e02020303f87df011010e0220230221063e02a0d,0x23223110fa3f121000ffd0602002214e2323212020020200_2030221061e02020,
0xf1011e10dfd10df262e022030302e10b3f02958df0023001093f000a8df0e01e,0xf02113e2b75df3828df23258dfa3f220200b3f28d7df0204b4b030031860dfc3,0x38302e1002030011e03883122125251e2e3fa00d3f5949404b4b00303287dfc3,0xdf022a77df7b22757df133687df03340e929393930bdf9910112260e04b04b08,0xa31a10621aae29df1aa1161617e6df107fadf110220e0b2f3f50bbb990990857,0x26266e39df61b1b8a9df61b1b611616222e123c21b2ca0d1a7d4bc42e17b7b15,0x299df04f616e6df6819df13e62621b661b22110f04f16162d0df0b0df601b2e6,0x3c1147df0d11b11b12e6a44df2c99df62e27df6c75df1b9a9df159df137df61b,
0x20300113e0dfadf0e064b4b61b661b1b661b1661e3f12037df615b665b2e13c,0xb3c1101adf113130e12bdc6df1040bdf12b02263e02020303391df1181f011fd,0x4b04b183830132e1213130e12b02b03113118d8d3c21b50b4100122130301317,0xf1f40440047df022b77df7b22450590e4243434cecdf4431c31221e11b50b411,0xedcdf110220e12a5492b112b2b27b2a5a5949400213131101_011220e42f3f544,0xd4bc4f37df0e1077df0e1d37df122c77df7b22a5543400215151101014c6df10,0x2110f14f101551122000ffd0652e02020e050501101022552e127b20d155ad57,0x42e0e44df23bbdf020e75df535bdf055abdf14f013c6df013bdf13e020250052,
0xf12447df01dd5b5547df05be37df11247df11c37df17b347df7b2f27df0d1545,0xdf0220303b01df11b1f01100f0203001009d1e04ecdf1e04b4b00882e01001d3,0xb4100112130301317b7b213130e12bdb6df10decdf12b02262e0b37df022d77,599311886786997
]
def wsa7_5 := unpackWords wsza7_5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_5 : LevelN true rawTarget 7 dsa7_5 := levelStep_fast (nx := x6) (decHints (toC16 paa7_5) 4744 wsa7_5) conf l6 n6 rfl (by decide +kernel)
def psa7_6 : List Nat := [
11534903,56623671,9699895,32899639,15335991,15467063,4850231,56754743,56885815,10617399,17695287,3932727,9044535,4719159,16253495,
2097719,17826359,14025271,575,262703,11665975,1180215,786999,3277367,9962039,4063799,262711,4325943,524855,567,
57016887,5505591,12714551,8520247,15598135,15729207,262695,1180221,1180213,4859063,9407,9399,15479031,12543,12535,
27967,8959,795383,8951,671535,16191,13893999,5898607,393583,393598,393582,11403631,2359663,7471471,6685039,
57278831,131439,131454,131438,10486127,7602543,11534703,33161583,9699695,25690479,15335791,16908655,16908663,16908647,15466863,
4850031,33292655,10617199,17695087,3932527,9044335,28442991,16253295,2097519,17826159,14025071,5243247,11665775,1180015,786799,
3277167,383,4063599,262511,4325743,524655,367,57409903,5505391,12714351,8520047,15597935,15729007,5243255,5243239,
1180023,1180007,786807,786791,524663,524647,262525,262509,4855471,5823,5807,20223,28159,1471,525751,
1463,400062,137918,4856479,6847,268975,1186487,793271
]
def dsa7_6 := unpackStates psa7_6
def paa7_6 : List Nat := [
0,1,2,3,4,10,5,6,8,13,11,20,12,9,19,15,7,38,49,29,
93,30,104,92,17,18,16,73,113,24,43,1831,100,1899,3651,53,90,82,34,52,
1202,2140,2100,101,96,1415,1112,22,3987,77,79,2013,80,240,3337,74,2139,2008,3505,4120,
75,116,1937,1832,25,134,4164,1833,39,108,1975,36,40,2024,2049,2017,88,3878,2071,1468,
2134,2135,148,2157,2141,3781,2156,2158,2159,161,1834,160,337,264,109,1839,4097,21,1936,210,
1118,1120,157,118,4008,1957,1956,485,190,2001,175,1992,2154,2004,2005,41,37,45,31,2022,
2023,2015,2018,2016,2041,2020,2021,2047,2043,2040,2048,2045,2046,106,3321,127,3330,137,2119,3339,
2075,1095,1445,3371,299,1469,3338,2155,3880,2070,124,227,62,60,1205,2214,28
]
def wsza7_6 : List Nat := [
0x1a67800123231e200d2e0df111e25b6fb70e210123030230e2123230e23b03b0,0x7df011e77df0110600b402727106000beaddf00113b223b9b19b1a6a687870e2,0xe0110b3e07b07b3300b00be27df4a00200210e1fe1f0e02fd001160b0b61e0c2,0x240022010300227fdf00111e0b27df011f77df01103030c24002201030027c3,0x7df033787df03300e24006d6df02a97df020103002f7fdf0012211e04c010303,0x221d403b2b2b3b10f10f003000f0e02eb08c30e21c1100f1f011187df01180,0x2f30057b57b939320112000e2403b223b02f02f001031e020e031e0110303202,0x2d008addf1e0220022101a6a6119c78832f60e89c20f818383b03b030e822f01,
0x3327ddf030695df00faddf1e022e01010311220d87df2024005ccb01033030,0x2401e2001033a8ddf030295df000bddf1e020e35e032020024022b2b200e6ddf,0xb0b0337df4200a47df02137df424e01010e0c85df2e0220200e34e0930211200,0x3b01ef5e06b06b0ac6110b880b42f424ac0a12e0aa2b01ef0a029e033110b000,0xdf0e0167df5e066110b0b1e0437df4800c47df02462f547df061002d0052f2e0,0x30022e01300311220e87df2020091df491df040110103d00feddf0e0300209e3,0xcb043e01010e0303022021e0101300311220f87df202022042e011e080edf0e0,0x3003210030f0e04005ccb043e01010e0303003033e010130031120c72f20205c,
0x30330303bbcbc3b9b19b16aa611788782f082fcb12ccbcb32ccb220deb3e0101,0xf0243e01014e022023e010160061e040f01130f011060683b3b7401e32e01010,0x242e04001ef0e0a64df007101ef0e030025e033110b601df00b537df4200e47d,0x1130030320022022b2b221d45e0a54df2e0303022024e05530300302202002e,0x110aa2b34d788728b50f250f2b2b60f50f2b2b02b01d2bf601ef2b1d32b2b23e,0xf2e0637df4800057df016f3ab8b34003d0070f1e092f000701ef0e031e02b2b0,0x4200357df0224d400234df006201ef5e020a04df0e0967df3e0111e030032280,0x4e01130030320c0220290fbc22ce0df45e0a2f3e0303022026e0335e020837df,
0x87df020b600b2e22b2b142fa00147df687872e03d100f0102d3fd035d72f0202,0x32320e055022f0399312f3200220113e244e0103002055039933_00320024c212,0xdf4800457df0744e01030e0222b6b6b00aa23a0f088332114e21a67820202212,0xd992e01199a37df4200657df00e242e01090020e055006d6d02200b2f1c11937,0xb242e05030020e055034e1df0e0df320c0211290fbc242e01030020e05507d37,0x2f11901ef010b85df32bddf03d2f30f03030e03c03c5503c2fc2f320025522b2,0xf55087df039935e080f4c006061e3737df300157df1037dfa00447df61e32e09,0x237dfa00647df62e01015d6c003033033e01010c2300305ccb0407c020e0b04d,
0xdf02ca7df02010302028fdf0e0550200221023993_300360b062e32b2b183b3b7,0x2024b04b0eb08c30e21c1100e2f0119a7df011907df033ba7df03300e24007d6,0x10095df33bddf0306c25d024b04b3e0101300311200204b4b043e01010e03030,0x2002f2f21aa7df020b600b2e22b2b16a7dfa007a7df687872e0864df19101ef0,0xe030302024b04b012211e0b0f0103030240022010_302057fdf0e055039933003,0x301ef010595df34bddf0306c25d024b04b3e0101300311200204b4b043e01010,0x9330032002b0f21bb7df021b601b2e22b2b18b7dfa009b7df687872e01f4df14,0x5c7df73b5cc0f240df3b773b003b9b19b100e3b6c03b03f303f3877027055039,
0xb0b13f0d7df0b00e0b0d0f2c04ae0c1fdf006c00630e00b72271c0f3c0f1177,0x1e0b7e0110b13f23f0b00e0bac7df40b00cc7df00b4de00b72272e01011e011,0xb2b2b19c7df0b00bc7df0b33f0b33f0b2e0f64df0a101ef0e02d0fd0052f23f,0xdf107b648df7b01031353f02122155055ae043f01ec7df010b9a5df0fc7df03e,0x2202040e055d0ddf0e042fdf1e030302e2300220400550e063f00300200818,0x33780e1818fb101bdf1831210e21403e19393121e10510120550550073f00303,0x412aa1212211e23180e183f6fb9c881e1518df0e1848df0e1418df133068df1,0x5baa9df45b5b42e2a126e15baca8d1aa3f793f71e1318df0e1948df0e16a1212,
0xb445b5b42bbe0f2422429dd30df24b3f05b1e411f39df0e4289df0e4d39df45b,0x8d11212455404f14f3f41e3f45bd3f45b679dfe0f41e2455440b4df41c3f4415,0x5b115b9b5df5b134f15b2112527df2124f121b111b1e1ed7df4cc3e7dfcc414f,0x22a0adf2232321221e190bdf20231210660df00404e131312124b010121002e1,0x5523223225b6fb726b6b2908df129ba48df9b21236b36e1df22568df3228b9d,0xf1e1616870e1717718fcdf173a0f311222e15b6fb73e193931212112ad121212,0x3120e1a6785e1a6a687870e1212120e123170e183f67720f71e17f7df0e1b48d,0x6f7df0e1838df0e14f7df0e1c48df0e1a61717001212122116c6df120ecdf121,
0xe2ab8b102c461e01163bdf0e039bdf5e02e26121665e18d166880df6a3f793f7,0x11e058bdff0f015c6df233bdf21055001b4df0144f0011e0602bbf0f20220660,0xdf1b674f11b5f7df11af7df113f7df04bcf7df4b001f8d11717055064f1054f0,0x312124b0101211c6df10becdf103e1991ab5df6194f162112627df2184f120f6,0xdf1e1313591df22668df122abab12120e1a4f1120fcdf10131210e00d404e131,0xfa4f3122e15b6fb74e131312120e12121212013120e15b6fb71e1be7df0e1d48,0x2e1011bdbddf10322306b6b019b9b1a6ba2878722a6781e2b4f2232320e1260,0xf4ae4f0212100d4f00c4fc4f0e020060e161b1b61e1bd7df0e1e48df1e1611b4,
0xe1313124001101012c1edf12e0201b00110ad7df107bf48df7b013311b01be3,0x1f001e21e1311321124e13131212011fcd0400110110fbd1011210310e22e14c,0x31f0bdf4f01221055030032bb31f2020dc01dd00130202ab8b142e0110303022,0x121b611b2e135f3a28df13125f215f121e104fa0064f6878701100550030305f,0xf010eb010125bedf103122e1b0f0e1058df1e1313bb240011010127c10399321,0x28c3310e21c20e1f2f0e1158df0e1a07df133168df13312114008d6df01878d,0x855f330e017b7b1031320202100e2400fc6df01978df020ebeb1e045f00303c5,0xf0e132121124004b4b01010011236e1a6a6819c71132f61189c20f8181201181,
0xb010320221768df202402ab8b100c6ddf003337ddf031006bddf1e020e32e141,0xdf0e1458df0e19312212112401e103a0df10331e012300110566df107b358df7,0x33201b101b1b09e7df46b00508df01d3f42e4f6e0ee6df0e00e20e3130e1356,0x114e0105e1a1ac6211b881b01f414ac0a1006b6b0aa12155135f10051f0011e,0x1ae3df0e1b28df11b75df0e161f4e166111b1b1e1ae7df4100708df01462f74f,0x1001121e1dc1131311321221868df2120351df251df0400e10110a1edf10112,0x3003210220029bdbdb1011fcd040e011bd3e0300e25e13131132121120110401,0x11001103e16aa631788721cc0cc4b4b0dcc4b19b9b11cd127b557b3e037b03,
0x7df4100a08df010d0f2c042e01001127e1611631132240f3e13b3b105ccb0401,0x133000e2153f20220212142e0155c2edf2e052fdf0030027e13365f6e12112ce,0x2bb85f202202ab8b142e01175f0e021f1e030302e2007b525df01a58df07b130,0x38b788728b9d29d8b118b71f72fdf71f8b34d8b2260f05500dc01dd001300330,0xe0606ee7df4800d08df01401e31e005f0e095f1e0302e306b6b09b19b16baa8b,0xf46b00f08df0147e00e20c04df505338df0e025f01ec0011e032e080f0e081f1,0x11fcd040e011c0ddf4e0300e215510434df0191f00133001bb41df01b200f7d,0x70550a5f10f4f010303a1f85f012217b557b3e037b0330032bb0220029babdb1,
0x521e1399341f31558df1321124c21258df121b611b1e104b4b001fa0014f6878,0x67826b6b02ad1212210e5151399355f335215225256b16b1adad403c03c55050,0x312211b2f1c111f7df4100018df014005500510104e1aa13a0f3118811224e1a,0x55010123e17d37d99192e121992f7df4100218df00e140055010124e16d6d1,0xe1dfc80df3352bb52256bab8b1403c03c550525e13b5fb5f3312112211dbdb14,0x4f222e0dc00dd0e03003302bbb1f202202ab8b244e075f0e030302e20e515137,0xe2dbdb2f3fa0054f6878745f0e063f0bda5f0d4f030ce6df395fb1f02fb6df2b,0xe01152ddf0e070f1e0303001e31e03993e66df3051f032002ed20ec021b601b2,
0x5f10ec010303d2f81f0133105500a35df01ec0013003600181f001223ab8b142,0x5e02e21e13993876df6161f161e140f4c116162e13b3b124fa0084f61e105501,0xf0122105500445df0091f4e0332bbc1f202002ab8b14042e011e0ddf0e03ffdf,0xf111b111b1e1de7df100b08df134f10094f187870550918df0051f3e0eefdfc1,0x32020d1f2022f90df890df242e022ddf2e030302e25e165f41f1211243f1161,0x73f032ddfa18df030ddf030de6df3e801efd1f020c6df2afcdf221e0dc003030,0x3993596df3091f032002ed20ec021b601b2e2dbdb2c3fa0044f68787c2ddf0e0,0x31f00b1f0e0302e3021e0bb22003b4df00d1f0e0300330403ab8b3407c025e0,
0x2399301b01beb5df30c1f02e3fe7df800e08df704b4b0e0fa00f0f61e0a1ffc,0x12114009d6df01e88df010eb010118bedf102d04df00968df22e0844df2078df,0x2fdf1e030302022b22b28c3310e21c20e1e2f0e1988df0e1b07df133d88df133,0x2a1f01122b1055004b4df01c88df00130033021022022b2b142e01180ddf0e09,0x88df121b611b1e104b4b0488dfa00588df687870550688df10888df0103031fc,0xd5f40771e00e10fc3e0c5f3c5f38772271e139930c5df31b88df132112f1f21a,0xfc0070ddf0e0a2fdf0e0630e01b7227e5f0798df0e5f3d5f3077898df7070ab,0xf2c042e00e10fc3e021f006c0e030302e25e01b1b998df1b0e00e1b4d42e010e,
0xa2f0e0dd0e030302e24e0f5f01001033003223a8df20220c4a8df202271f0d0,0xbddf0370f06f01e23e0f5f0030030320c06f200e27a8df20290fbc22020df45e,0x61e2c98df22b1a8df2b2b98dfa00d98df687872e03d944df000f0ed00895df3f,0x55df0e0f98df039933294df00e98df32002ed2784df09a8df5a8df2a8df02060,0x21102c46005052e0909002e2145b4242211244b3f05b22445453e45b45b42e21,0x5052e0939302e2103011201100330240e0eb08c31c27c0022106020221120662,0xe09393001e3501032e0210e06404033005052e09393001e310302022112040e0,0x33202211004040e05057e02e2001062e01122064033005052
]
def wsa7_6 := unpackWords wsza7_6
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_6 : LevelN true rawTarget 7 dsa7_6 := levelStep_fast (nx := x6) (decHints (toC16 paa7_6) 5118 wsa7_6) conf l6 n6 rfl (by decide +kernel)
def psa7_7 : List Nat := [
531127,12720829,20287,20351,28223,28287,61055,15345199,9791,9775,61119,9710775,11455,11447,9707695,
8383,8367,61183,421566,28351,61247,61311,61375,396158,2362238,7474046,6687613,134014,7605118,11537278,
5376891,21105527,14551919,2943,11930479,265071,21236599,1182583,789367,527223,10095483,10619774,61439,61503,61567,
145598,14527,421630,28415,409598,16383,421694,28479,11403518,2359550,7471358,6684926,33554686,131323,131326,
131322,10486014,7602430,11534590,12058871,255,262383,17170679,1179895,786679,524535,12058878,12058870,58327294,58458366,
9699582,15335678,15466750,4849918,28573950,10617086,17694974,3932414,9044222,16253182,2097406,17826046,14024958,17170686,11665662,
1179902,786686,3277054,58589438,4063486,262398,4325630,524542,254,58720510,5505278,12714238,8519934,15597822,15728894,
262382,17170678,1179894,786678,524534,20415,20479,28799,4543,2101694,4542,61631,61695,136702,10491383,
5631,267759,1185271,792055,529911,11671038,61759,7614839
]
def dsa7_7 := unpackStates psa7_7
def paa7_7 : List Nat := [
4,2,0,1,7,3,5,8,16,6,11,25,45,10,12,9,31,41,52,66,
13,67,15,37,46,17,27,90,82,19,20,109,3651,63,168,176,30,21,2401,174,
97,1480,51,61,102,50,43,3282,3300,3312,18,39,3270,4376,178,157,2100,202,3781,4279,
28,47,3022,2351,2342,2918,2339,2334,2341,2338,2343,2455,1839,2017,2452,2457,1210,210,209,2464,
171,2465,2466,32,227,38,1899,1835,2249,2243,2263,92,3987,4057,2264,2280,2359,2295,116,2863,
4420,3285,3280,3283,3281,3887,3303,3301,3299,3718,3318,3313,4280,3888,4282,488,44,56,267,2346,
2345,2308,2309,2344,2318,2332,2966,2861,2875,3895,2335,172,2468,2439,1766,1154,2353,2364,113,2481,
2379,69,70,217,1842,1483,2458,80,2024,2470,1212,340,2478,490,491,2440,2451,2456,408,106,
297,2516,120,26,29
]
def wsza7_7 : List Nat := [
0x25202025c21cdcd22335225120e1212181f05e2174df0e25d7df229b59b522e1,0xf2322fa8df2261f0df0280c22d205edf22d2a1f2a1f2e291f591f570c9119213,0x2330b8df23221b8df22d70df202e22b22b2e2659b0e29119325222d22d33ea8d,0xb59b522e12232521133112b8df1202e22b22b2e2b1f229b59b522e132d40df0e,0x22b22b2e29b59b52122e13d2b2b252112b13b8df12b1202e2323d2bdd22b1e29,0x1214b14b1530e12e3c1f0e35353102233232336aedf32d82df2325221331200e,0x2b2b227b4df23d1f2235225521321121ed4b302e233a0ddf0e24301ef1e25252,0x33b1e32bbbb2e1fa224c8df6797922b2b25c8df32d1f2325253dd1fd23314b32,
0xe22b22b2e29b59b52122e11e359b9b52c5df538c8df351331c1f137c8df313b6,0xb3b61e2f1f233bd8df2332623b02191932623c286fdf22e82df2325221331200,0x2b1f112f211213e232352253312212460df02f203e23230e2525212112123363,0x8df213b623b2e14b4b332fa229d8df679792e2374df3b101ef232f06df522f25,0xe3f1f0e3de8df1e3633b022e3233f9edf3222b2b259b9b552251221bd7df13cd,0x2352255213211219c96f302e233ffcdf0e2b2fdf1e25252122e1633c363b3b61,0x8df6797922b2b2ae8df32ce8df2325253dd1fd23311322b2b228b4df230f8df2,0x1e359b9b55c5df53fe8df351331c27df13ee8df313b633b1e32bbbb242fa229e,
0x1ab389dfab1052f1440e132f82df5522133121100e22b22b2e29b59b52122e1,0xbc2fdfeb124d1550e1314133141edb116411410110b39df033b69df0b33a39df,0x2554b01ef2552112315133150edb346dbcb2112efcdf23338edf4b33dfcdf21e,0xfdf0e2bdcdf2555b01ef25521123252331202e2cfcdf23348edf2335d22cdcdf,0xe2e2fdf0e2adcdf2556b01ef255210511ef123252331202e26d239ecdf0e2d2,0xb052f16b6b06b491b11b07d9df1b1b13252331200e27fcdf23358edf2338ecdf,0x31b6b1e81b1b66b1b1b6b1b01b1b0939df033c69df0b33839df01bab489dfab1,0x2f885858858588330e858851e80b0b0e841adfdb55fb9880bd2adf8831b6b1b3,
0x2f5c97385c01df58583385882b89b58852e83388a5adfdb55fb90e8e5adf1e86,0x43bdf21beb49bdfeb1b282f1668cbdf26690e1b3951e936b633790c833975597,0x1b61b331b0e69f8df81b1b88f8df80e31b1b6b68521b1b253bdf23387bdf4b33,0xdb55fb98f411ef88385833850e830e85858833f5cdf4b388d5cdfdb55fb90e83,0xd2f533c2f533b2f0e5a2f0e53b700f7592f55385833850e8385858833881acdf,0xc77277213f23303f4b33b2f155f2f25597e2f1e7353375570e5380c776b61e5,0xe36b680c7783233213f23eb43feb32d2f35533f2559723f73e3757750e836b68,0x50e836b680c7727726d23323f4b335d27ebe2feb724d15500f25590e75373371,
0x750e836b680c779c779c6d7303f9c7ed63fed79cc2f75553f9c0e50e73757337,0x32e536b61e525528fcdf536ecdf25eb13fdfeb524dcdf3559b01ef23e5375733,0xe836b680c778d778d43f8d3363f691df335d77a2f75573f8d0e50e77d535537,0xe536b61e525523fcdf233f9fdf4b33cecdf557dcdf355bb01ef23e537573375,0x724fcdf2334efdf4b33eecdf1724ffdf2718dcdf172cb01ef27190e73560e377,0xfcdf274b1701ef4b729dcdf155eb01ef25592e75533fa0df30e831e1b80c7727,0xf7ac4d7552e733577575751e862f87786b680c772772bfcdf27ebb301efeb725,0xc7772f7375733750e836b680c77ac77ac33fac3353ffe0df33f2fac783f73f83,
0xdf2332ecdf0e223fdf1e262611977937570e836b633750c877337792fcb55fb5,0x331ecdf0e233fdf1e293f293f1110f774b32521133225502991e2fecdf23378e,0x88edf2335d0e212f1e2a3f2a3f1120f77eb3252591df0e32202991e26d233fd2,0x303bdf26eb59bdfeb6282f16630f2669966325233b3fb3f2102991e2aecdf233,0x23660e3661f6df3b0e6ef8df1e6df8df60e366366969266223bdf23397bdf4b3,0x669692662fdcdf23398edf4b33ddcdf26eb43fdfeb624d1662659991cdf16776,0xd0e252121bb230403311e05b242e030340f00c3f0401017b03660e3663b3e633,0xe1339df018b589df8b10d3f14d19df0110b9df4110b0b32523310e203e23239,
0x3fdf2c1215e1bdf2111e01ef5114b0b11e3f11414114140e10b0b1e14fbdb100,0x8b689df8b1004f140142e1f3f115151151511c21df0b41891220e1accdf212c5,0x12219ccdf212c63fdf2c129b52150e13141414133144e14fbdb0e1001239df01,0x3313e030300c3f04404401010e05b24007b3f9df0103151515133151_141890e,0x33b29df018b989df8b10d3f1440440141e10b0b0e164fbdb00b0b34adf0e1304,0x4112b02b108b8b004f1440440144e164fbdb01136adf2e114f11414114141001,0xdf033d69df0b33a19df09aba89dfab9094091b4e966b3d0df6b9931414141331,0xe69df0b33719df04abb89dfab409009111efb4464414144396b93396b0990b19,
0x31e61b9cb9a633a61c46a0e6880df5c6a3443113324f43443b3b0440919df033,0xdf0b33119df017bc89df7b1039392e14b4b144f21bb34fbb126131363313e636,0x13149b9b441146c5df61150f11633133b633b619df0e1369df0e1419df133f69,0xdf43129df64019df46429df64696949b9b2e480f6470f4669b6df154f4660fbc,0x62b2b3e69b4df3b0f631661dd7df13a0f61d27df1690f61519df46029df64319,0x4b1164fbdb4b0b30403312e0f09df033079df0330e040401010093cdf012407b,0x4040142e164fbdb1131413314100113d09df018bd89df8b1014040140e14e0df,0xb341ca80f1a1b9cb901102e14b4b16a51a164f1120314133140e130308b8b01,
0xb041ca74f1a1b9cb92e14b4b19d21bb64fbb126a51a1201e3d29df13a11a2e13,0xa552258ccdf2abb83fdfbba26ad1bdf5aa2e01efaa52031a1331a2e130b307b7,0xf19d0e1aa1a1820df5b7da3aa313aa4aa46b30307b7b041caa0f3a6b4c4c6b5a,0xa2cfafdf2ca56a5aa52011a1331a2e13cc315b5b141ca70f1a1b9cb92e184f84,0x13131203a1e3114aa4430b36b8b8b6b41ca90f3a6b4c4c6b5aa554b4b5bccdf5,0x6a51a1201e1aa333c33791df2e130b3100101050f111b9cb92e14b4b1cccdf1e,0x110b94f0b1141cab0f1a1b9cb91e1fccdf11ebc301efeb0e1674df4b14bf3f11,0xe0c09df033179df0330e040401010dcad0102407b1133a11a1a1a2e1abab114f,
0x30ec4c0f040b4f1849df03e10b0b144f80f14141ada4f12e030340043310011,0x2b2b0400440041001ed7df13d4f013b003b1e0b09df0c4f35a9dfd99df039df,0xdb4e144114141000e1209df018be89df8b1014040140e1fcfc4b1e14fbdb4b0b,0x32f0e0f89df3e03b05b263b3b919131144133140e130308b8b014040145e14fb,0xdf033d0f0e04040107c240110306c6c00e4f00333c00e3b2e042f033279df033,0x311312e0e0f038b7df0e0099df1e04040105b2401103040330e12e0e1f033379,0x6a7df0e0199df0e0c07df044ba9df04400e105b24110cb6df016411ef0103040,0x305f43443b3b111e454f31e41417d03004400e1f4f3310e0488df033579df033,
0x11efcbcb10cb1fb0ecb34431dd3df040449df141001b4f048bf0f8b409009113,0x7b7b03cb4ccb1001130308b8b040092df4c649df14c33cb4cd21df91ecb64c01,0xe0599df1e041010100110b05b2410b0b1300e43e0303ec0e043310100107b240,0x4044e0456df0e0699df1e040133101000e105b241e10015f000e4044e0666df0,0x3b2e05ba011ef2330f2332e035f025f2e0a01c433103b1bcb3b05b5c212a300e,0x40043310100108c045f45f024300be3df0e0359df3e0c75df0e001f6e033003b,0xb41e031e030300404c65df40ca9df4043310100108c01102433032e0311f0040,0xabab8b8c7c7c8c8c37c37b7b47b0447b5b4331ab8b117c8c1bb0adbb17b7b5bb,
0x1c44aa49dfa7badc3391bcb9121f0211efbb17b07b0bbdc7b7bbba8babab8b8b,0x3033e04004331155f2e048b8b1021f8c0248babab8b2f0df39e1df3331f7b7b,0x1e105b24ae03031e04465f2e0333c003c100103b9111ef210dc5b0212e03032e,0x43e02b2b0075f0e0625df00e99df0e0404f94df40da9df40440011010011010d,0xd0b0babc4f0b041f0bab00b0b40b040b440b10b0110d10b4b14b0b0b10bcc4b,0xac49dfa0bafca0b91bcb9185f10bf211ef4b10b00b14bfc0e0bcc4ba00b0b00d,0xe0a211ef2400709df01485f0d405b20e400b0b033ab0ab051f0b94f0b51f1c44,0x105b210e04df0e0069df3e0330a44df0061f1e0bb4df00a5f4e04004401195f4,
0xb151f1031f7c0246e0534df0071f2e06c6c443e03b003b10106c3bc211ef21fc,0xb140f07ba4f7b060f74f141413e0334e0b5f1e0400404400410011_010011aba,0x3f99df0340044004ec40c0f041001e0f13679df01d0f10299df013b003b2e10b,0xf0e107e16a1a110b2b2b0ab0ab03141041441140133147e19b41402b2b3e011f,0x9df0105b24110b35f25f0ab0ab0311c44ad49dfa1a1a101bcb6ba1331ab311e,0xb0a311ef20e105b29b0e02b2b2e0300c5fc5f0401100cdf4f33009311ef24009,0x4e5fe5f440100133101abab107c240e02b2b2e030441e06c6c00d5f3e033103,0x5f44003d03d2b2b2e02b04f5ff5f44010012b2b1010b0b105b240e02b2b4e03,
0x95fe0f0037df0016f3e01e4b211ef400809df4d4f07b06f7b058bdfa0f324f44,0x34f70f141410f04df2b2b479df3e0b44df37a9df0340041e0ac5df4026f041e0,0x45bc0f5b415b5b13e7df1306f5b1fb7df15bf0f5b13b5b5b3b2e1cccc1ad40f1,0x439df48bf0f8b45abdf90f31e45b2b2b3e5b235df5b41f5b5b45b5b445b5b4ec,0x3e0b35df361f0340044004976df0001f3e04e7df0316f0355fd0f2e02e40b0b4,0x1f03c3baa5df00e4f3b2e10b0b1b111efa111ef539df1cabdf50f1313102b2b,0x4102b2b3e0545df071f0e00e3df0d5f3e065fec010015e7df1326f019c7df3c0,0x1f016e7df10a5f013b003b1e1639df1ab41fab11574df0b0be3f16bbdfb0f141,
0x111e0255df0e075f0b5f11f04004696df4071f044394df0015f41001b98df106,0x30e1991df6b9df1689122112215ccdf212c93fdf2c1255236fd01df36f1bc112,0x214ccdf212ca3fdf2c1255210f310f1bc1124b0b31192df51e17b9df1133133b,0x255220f220f2bc102bb2319b9b551df511331363b11346f16fb9df1689122112,0xbb726a500f2aa91a720329b9b56f56f25331263b22026c9df265e29d0e222f0e,0x1b771b1b30b307b7b06b01ca66f1ba1b292df76b177114b4b13ccdf27bbb3fdf,0x6d9df3e0d75df0e0cd9df6e03300bdbd2e05bc2cdf2330f23440df037a7337a,0xd2e1b0b0b1b5d9df07b9d9df7b060f66f1b0ed9df0bc6b6b1b6b1b300ce3df0e,
0xb006bcc5df6b0bd9df06b1b001bae7df1b38d9df01b437df1b0ad9df01bbd00b,0x332352331203e23e3cdf0e25252121570df202b2b3e0eb4df3dd9df036b006b6,0x2661133222e9df21062e23230e26262121bb23252331201e23230e2525212112,0x203e23230e25252121bb23302331e9df2352121d2325212560df25c223262331,0x230e25251e202f27d2325213220221d2203e23230e25251e2bb23252331221d2,0xdf0e255333c2076ffd9df2103e23234e2121810df23262331176f650df03e23,0xf5cbb2bb2e0dfbb7b2233522512121d1181f05e2874df286f2286f25252121a4,0xfdf11492df232523312392df203e23230e2525212112bb2331f1d2025dc33121,
0x33113346f34689122113152521514b4b315115a5
]
def wsa7_7 := unpackWords wsza7_7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_7 : LevelN true rawTarget 7 dsa7_7 := levelStep_fast (nx := x6) (decHints (toC16 paa7_7) 5262 wsa7_7) conf l6 n6 rfl (by decide +kernel)
def psa7_8 : List Nat := [
12671,12663,28863,1208503,3903,790327,790334,3902,790326,28927,6685886,132286,23463095,7603375,2098367,
1215,263343,4326575,525487,25953463,1180855,787639,525495,525479,4064446,5506238,28991,831,262959,262974,
830,262958,7231,4332606,7230,20543,544823,6688382,134782,11538015,4853343,3711,8523359,265839,1183351,
790135,527991,5508734,9023,9022,12723006,9855,9854,8529534,61823,61887,61951,10496239,10495,10479,
62015,134647,134654,134646,3583,3575,132207,132222,132206,1151,1135,132383,132382,132414,1311,
1343,29055,6696247,11583,11575,6693167,8511,8495,62079,147582,16511,62143,62207,62271,134398,
7605502,11537662,3327,13241583,265455,23727351,1182967,789751,527607,10620157,10620158,62335,62399,28031,62463,
27647,62527,62591,16447,160190,29119,151678,20607,160254,29183,10485886,7602302,11534462,127,1966175,
3014767,262255,6291575,1179767,786551,524407,16253051,2097275
]
def dsa7_8 := unpackStates psa7_8
def paa7_8 : List Nat := [
2,0,1,3,6,5,4,8,16,10,13,7,9,19,25,11,12,17,15,52,
114,116,41,45,37,136,20,108,22,27,29,38,24,35,51,102,21,2813,2825,244,
219,66,2401,2577,3651,70,67,34,173,31,2918,2561,2562,2563,3902,106,2574,2568,3134,80,
2578,2579,171,174,2584,179,211,268,18,2804,335,2717,2751,2785,4148,2538,2545,2546,3142,1486,
1485,492,2988,342,2567,150,2573,2572,2585,2598,2599,3185,2031,178,2030,3206,343,493,494,93,
53,495,985,3235,77,3243,79,2691,2686,3922,2719,2708,2718,2710,2320,2721,40,2321,2707,2709,
2722,2711,2720,3731,2754,2752,2737,2323,2759,2738,2324,2736,2760,2757,2739,2742,2755,2756,3668,2788,
2786,2325,2792,2774,2326,2793,2775,2776,2789,2787,2790,2791,3914,2814,2811,3987,2812,2815,3725,2827,
2830,3781,2824,2828,2829,28,496,497,3915,90,403,2502,2495,2486,2335,3923,3732,3924,139,82,
498
]
def wsza7_8 : List Nat := [
0xdf064ddf100102e1592df21231132201101850df0163e12120e13131010017b1,0x5b515b2e01b1b2d09df4b1101f574742e11f4df2f0f121a95df32cddf131db6,0x71771121b2176bf2fdf6b71031340172bec19913aa331130110be7df02ce9df1,0xe2770e32ec3ec3bb5331331121b233231331132bec273722730e828b78b7bb58,0x3b268b08b11f600b0b4b0cb4db42e01b1b0107b73fdf7b015314b304b0162350,0xb22fb22e023b260621f0e0660cb4db42e01b1b1e0110202016204b02204b2e02,0x66fc0b0b00b0ae6262660b0b41f2e622fb66fb066031f106160df6d616004b4,0x60ce7df024f9df60537df066f9df605b692df65b2e03b3b011f68b5f9df8b67d,
0x66799df020206993e6fb4df2af9df620b61f61f0b0b660b51f0b67f9df60b06,0x51f60660de7df028f9df60ac7dffb69f9df6fb5b665b2e03b3b0b4cdf21f071f,0x3000b584009914cdf102bd3fdf2b0103131030e06993e6645df6bf9df7e641f,0x501b3b449d44343443430e49b61adf3b1e4580e4220e434344008d0030303003,0x500e50051adf0e09b71adf3b0e00b554011022a2bdf102b79bdf2b01081f1010,0xd1d203003009b9b3b20b584000d0030030110220313_10301b3bbd1e0ad1e0500,0xddcb0516c63cdf110cfbdf113e01ef3200e20b58422b0adf2232029b9b200e2c,0x300303009b9b3b20b584011022fd102bbd2b01031310301b3b91f770df00ed0,
0x3a1f40adf320b50e311322f3cdf132bf3fdf2b319fbdf31313313c00f000d003,0x33005bed0c1f0e0a1f50adf0200846e094ddf1c7c1e310f33e86dfed3b1f002e,0xf3e0303003030330e09b21e00b584002204cdf10e0100303060df30f0020f00,0x3311b3b000d0030300303009b9b40f00b58406c6c0e0fd0e036c36c030ca0df4,0xf0e3c1f5dd3300339b9b3b2330b50e31132234cdf132b1bfdf2b31afbdf3131,0x30b1ffbdd009b9b3b21e08401102255cdf0016ffdf10e011010a4ddf01b3b331,0x4e0303003030330e03b050f3b000b5840110ebcdf2e031310301b3b0020f1e03,0x479d41ccdf0e08d0fbcdf60adf0bfbdf030509df330c6df0b4ddf30b701ef50f,
0xf3020f030330c98df0310f305b591f5b05d3df0d1f3e0e09df4b54bad57f8df7,0xb9b30f3b50f3b30f0b3b37c33b84000f03b1d1b01bcd3b40f1b3b1e03aa3796d,0xb9b3b792df00d1f000b033f0df3030833003038f01ef003b2e0220e03033b3b9,0xf003030030300892df20b584011022d3cdf102b04fdf2b0103131030e01b1009,0x60f5887307700e268edf1b70b3cdf177b14fdf7b710313403716992df0e0e1ad,0x7b24fdf7b315fbdf312e31677a2adf7737377373877883b23be1f8268b8b6bb5,0x1e3b2adf33f86df82adf392adf773e3626f1f3268b8b6bb560f55e322c3cdf13,0xc44df66c3adf1e61c4df66d3adf4e63663368812f4e602f13300fd30df366d16,
0x1f83be2adf3b842adf68b53adf8b66fbdf866709df338386014df0e6c2adf6e6,0x613adf63fc5df3693adf63866832f8603adf68637df8673adf6822f5622f1e8e,0xb67fbdf32adf66809df2e35e6e65df60c4df6f3adfb3adf33adf663aa3686df3,0xf36a3adf631e612f32f6737df6683adf0e65651e347cdff1f352adf68b63adf8,0x4df66f2adf2e6375df6d44df604adfe3adf43adf663aa3096df6623adf660d5d,0x3b068b8b60b0b4b0cb4db41e021b1b0a3cdf107b34fdf7b015314b304b016611,0x6634df6694adf2e60b0b3e65b665b060642f107c066d164c04b04c4c04b2e02d,0x837df0664adf605b52f65b2e03b3b024adf68b54adf8b67d066fc0b0b00b06e,
0xc4df2d84adf62d0b62f62f0b0b660b1d5df0b674adf60b06600f7df02d44adf6,0x82f03009b3b8c8c8b00b58401102210102bbd2b01031310306b3d672f72f3e62,0x3008c8c3d003bc4adf3b00b5840111e0874df1010d0e031310306b3d003082f,0xa81fa01050e024380f343322431e4220e4580e494a370f38411ef441e0300303,0x2030b5843032e01d0020080f50502200e500b5adf0022000b55400919012b2b1,0x1030e02030220322003395adf03300b5831e090f092f30030e0c4ddf1e020302,0x200e0c0075adf0e080f8400a0e02030c303022031e00b58400919012b2b1a3a3,0x3133133932330c3233024e320b51e3919312b2b1a3a313313320a21df30c0552,
0xb25e0840091900110011_01020e0332330c523322003e30b51e3919312b2b1a3a,0x303002230c30033003033e00b5840e01100974df1018d00a3a31034e0332022f,0xbb560f58873077091b9017b7b1a3a340371600200b030c30833022031d1e090a,0x2f1e893b3b868b8b63ebdfa66909df3383827373e01df22738778823b268b8b6,0x36632d5df3616adf638b2f66d5adf81f7df82f5adf68937df8606adf68a2f56a,0x92e6266d2fd2f6368866d90df170df2266c2f13166993e63c4df226adf623aa3,0x2204b2e023b268b8b60b0b4bacb4db41e091b9017b7b153a4b304b016b2f0e69,0x46adf60a37df0656adf605b52f65b1e093b3b068b8b67da66fc0b0b00b0204b0,
0x10e0166993e64c4df276adf620baa0b0b660b3d5df0b666adf60b06602f7df02,0xb5840110919012b2b1a3a310306b3d0e6992e626f2f0bf2faa6a2e62206aae2f,0x14c0304c4c03009b3b0b5840110219012b2b1a3a310301b3b20302203008c8b0,0x12289edf21a92df0203a303022031e00b58400919012b2b1a3a3103046cdf2e0,0xdf1b262e122fd0e1f0f1e131310101b01b2b32020e1560df614e23232020212,0x1f7adf2103f12131321c6df035ddf12201b21990e1203f1123113310210010ac,0xd5df3228adf230220b37df0218adf205b525b1e21221f09df4b1113f57474199,0x5010123f00c92df1213a31102201b92df060e19192e1a3a31011e02b1e23aa34,
0x2552e021b273f055eb5cb4db463f0e053f0e043f02233f1b224b554341120500,0xd9bdf83f02e1212511522011055_0022193f83f101652e12120e151510107b12,0xf01b99adf1b2a3f73f054542e1a74df24bbdf121cd5df571f1513c6df0e3bdf1,0x117b0e19911aa2e101103f7df02a9adf102f6df5b5b9adf15bc3f0089adf00b3,0x9adf01d3f03e12123921df132201101193fd3f10163e12120e1313101080cdf0,0x1b2a3f4b11e3f574742e1c74df2c101ef121f06df39dfdf1314c6df065ddf10c,0xe24b524240e200e200204f2019913aa3311301104f7df02f3f105b515b2e01b,0xbdf2b01011010501b3b5202555e244f255eb5cb4db434f0e224f0e243f0e214f,
0xcbadf0021e050025000e5006cadf003b254f3b02000b55401102212bdf102b89,0xf24264f409904badf208badf021e025c6df004bdf52e7bdf54f0099005c4df02,0x6df5b5dbadf25b84f24d3df2bcadf9cadf7badf22b3f229badf2274f44f2df8d,0xb0103131030debdf0e01b3b12e2aa26d5df52bbadf250220c37df02abadf203f,0xf02a4f0023551df03300230030e03b294f3b020b58401102222bdf102b44fdf2,0x747b4f409905badf201cadf02030326c6df085ddf32ebadf2094f02099006c4d,0x5df32e4f230220d37df02d4f205b525b26d3df2acadf3e274f4b54bc4f58f8df,0x25f055eb5cb4db434f02215f02263f0e005f0e04b554343e0f4f001e23aa37d,
0xdadf0055f25f0ef8df54545f49092e0a0a05050e6bdf35f020502200e502021e,0x55f7df02adadf50e37df05cdadf504f6df5b5fdadf25b84f029dadf02c3f00b,0x5f0e022000b55400919012b2b1a1a01051e07c4df2edadf021e08d5df50ddadf,0xf8df74775f49092e0a3a330300eadf0065f0e0992e0200aa05005502200e5003,0x39d5df30b5f036f7df02a5f30f37df0395f305b525b02021e055f4b54b85f59,0x33022030e065f0e00b58400919012b2b1a3a31030ddbdf2e0108c4df2c5f0230,0xab144111b1b1f1bdf146b54fdf6b415535b104fc041440992e0203d92dfa3300,0xb41441f5f122e5f1b22451570e4243443d5f4424aa44224255b0e4249ca0f454,
0x103e12123113220b01df101460df0163e12120e13131010017b1220e42bb544a,0x1b2a19df4b1116f574742e1e74df2d101ef121c95df36cddf131b67df006f100,0x246f1e2525740e24224236f2419913aa3311301107f7df0226f105b515b2e01b,0xe10df0262e12291bdf0e164fdf1e13131010e01b03240e2bb544ab41e2f5f0e,0xf21a0bdf1213132438df066f122002199119c4df1256f1123113310591df1001,0xf3296f230220047df0286f205b525b1e217b7b1b19df4b1176f57474199170bd,0xdf6b41a0f4550e4213a31102201a91df060e19192e1a3a31012e01e23aa3ad5d,0xf1e464f40e20e45445471bdf144b6bdf44151bdf122a7bdf1b2231bdf146b99b,
0x14415edf44161bdf122a8edf1b2241bdf146b74fdf6b414550e424542240e545,0x2131220162e121bdf122b8edf122ac0e1313100124542240e50e42454ab81bdf,0xfadf133fb01ef13310bd6df012131220162e1bc1210bdf0e184fdf1e13131001,0x155cb0e41c2cdf044213122010060e1f0bdf122c8edf12200bdf0e194fdf0e15,0xe4b4f40e244bb54434144176f122b7bdf1b2216f146ba9bdf6b41a0f4559cbdf,0xe4c2f44243422430e420e434430e4221b20e458441b02fa6f424542240e575f1,0x2236f1b22ac146bd5f6b41451570e4243422430e42434434b6f44b6f220e4580,0x3c443cbc42e5f3c4c6fd6fc6f43c453c530e4243422430e42bb544ab41441bc1,
0xe32bb51e3133101bdf3226f136bc4fdf6b3125151e3243422430e42bb544ab4,0x4ab44d444d46f4d22d6fb91df22ac0e454d530e490f323323342331e0df190df,0x322440e32bb51e3133186f1220afdf1b2230bdf3325151e3245422430e42bb54,0x322fb20e423e4ab4144196f1225efdf1b2250bdf4417ffdf10e411470e423523,0xe49d1e4bb544ab4144111bdf146bd301ef6b4156f141b3701ef1b41451572e43,0xabab220eab53fadfabab7ab2737ab4227b0f2fadfe6f4e6fb0f4422344343431,0x30e024b5471001121b216b6b14b54b57474002ab3ab70f70f42bb522ab3b0f4,0x2211617e92df1e160bdf122e8edf122afadf0e1d4fdf1e1515004774203022,
0x50041b74203022030e00e24b5471001bc1221b2216b6b14b54b57a6f74002131,0xdf74112131006e1df0e21151617f92df1e1bc12266f1229fadf0e1e4fdf1e151,0x15150046b74203022030e0210014b5472b002b2b21b2ac107b7b014b54b57f20,0x570070df0e421310022f6ff6f106170a2df1e120bdf122f8edf122ac0e106f1e,0x6b3145150042c10111ef72c4243422430e42bb541a2df1441121b216b6b1454b,0xd1bdf32332a2df50e2c20b572c2c713318fadf12209edf1b226fadf136bf4fdf,0xe15c650fadf0e1c6bdf0e1eeadf122c7bdf122e3f1107f1510107b123320022,0xe1611fadf0e125edf0e1feadf12219edf122c0f0e1310107b121512201550022,
0xb554ceadf001d6bdf100c4f025aadf102bb9bdf2b0117f0510501b1b21312200,0xf100d0f026aadf102b05fdf2b010310301b1b20502200e50032bdf00227c2000,0xdf1223aadf102bc9bdf2b0127f051050e020302203002cd0b584deadf00135ed,0x4aadf102b15fdf2b01031030e020502200e51e022000b55485f00ccadf022d7b,0x1551010e0220e15c65117b31f10120302203000b584e0f00dcadf02229edf122,0x5cdf00227c2000b55411b1b42f0e021512201551e113f12208bdf1221107f155,0xb554100e2f0e020502200e501100201f102b1abdf2b0117f0551551050e0e,0xf107b23f7b014b554341120502200e50e021212b2b127f0553a2df551052e022,
0x502200e52e021b217b7b137f055eb5cb4db4e0f0e0f4f0e0d0f02204f1b22c0,0x52e02021e0029df055eb5cb4db4e0f0024f02257f02253f0e047f1e055454002,0xb5cb4db415f0e057f0e0d0f0233f1c05d67f5d01c0554450df41c1c20502200e,0xdf122f3f157b55fdf7b514b553351120502200e52e021c21c5d5d1c129df055e,0x5c5c90f52552026e521217b7b1229df255eb2e5a5f355acedf553fcadf5220de,0x5c5c0429df055eb5cb4db405f0e047f0e014f02267f77f22c0f0e0554d80df4,0xf553d4f3221afdf1b228aadf552b3bfdf2b554b553351120502240e52e0277f2,0xdf1b22aaadf1e02424112550e2004e521b252b2b5529df255eb2e595f35569fd,
0x5522fb2580df22e021b20110629df00110cb4db4b5f0e0bdfdf0e0e4f0226ef,0xb4c5f0e06301ef0e05dadf006be301ef6b00a4f001b5701ef1b004b55434113e,0xa8adf87f587fcc00222e0500e52e06b6b0ad001bebbdf1b00729df055eb5cb4d,0x55eb55dc55dc550d01ef55225520e59c9c24b2204b5537feb5cccc4bcc224bcc,0x2592f250e2555b55dcdc552dc29c97f97f9c4d9df2
]
def wsa7_8 := unpackWords wsza7_8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_8 : LevelN true rawTarget 7 dsa7_8 := levelStep_fast (nx := x6) (decHints (toC16 paa7_8) 5780 wsa7_8) conf l6 n6 rfl (by decide +kernel)
def psa7_9 : List Nat := [
9699454,15335550,15466622,4849790,29753470,10616958,17694846,3932286,9044094,16253054,2097278,17825918,14024830,6291582,11665534,
1179774,786558,3276926,3014782,4063358,262270,4325502,524414,126,1966206,5505150,12714110,8519806,15597694,15728766,
1966174,3014766,262254,6291574,1179766,786550,524406,2097274,8831,8830,29247,7871,7870,12799,2239,
2238,29311,4863,4862,5055,2102206,5054,62655,62719,5183,16127023,267311,11670583,1184823,791607,
529463,11670590,62783,62847,62911,11519,11511,62975,63039,29375,1209015,3455,789879,789886,3454,
789878,63103,3775,4066991,265903,21761719,1183415,790199,528055,4067006,5508798,9279,9278,63167,25663,
63231,63295,1599,263727,263742,1598,263726,6015,4331390,6014,20671,544951,5695,5510687,267823,
1185335,792119,529975,5510718,63359,63423,63487,63551,9919,9918,12723902,7295,7294,8526974,63615,
63679,63743,63807,63871,63935,63999,29439,19327
]
def dsa7_9 := unpackStates psa7_9
def paa7_9 : List Nat := [
0,2,1,5,3,6,9,15,8,13,10,11,12,19,4,17,24,21,22,28,
7,16,37,44,47,20,56,101,25,2918,134,74,106,45,52,2401,92,29,139,109,
136,18,96,79,2688,36,41,1500,69,345,30,179,2539,60,226,86,265,105,38,1782,
1857,2041,113,3022,2985,2951,2992,117,1227,40,203,3000,3001,3002,2988,43,173,77,300,102,
269,53,4428,1721,116,2887,2886,2885,2891,70,1792,3028,2721,100,1862,1506,2993,2759,3004,2854,
2049,3007,88,1231,2711,2742,2776,2792,2856,157,2974,2943,3023,2982,2950,2989,2999,2975,3024,2983,
2990,2976,2855,3025,2984,2991,3026,3027,2455,3030,266,239,2785,3038,2751,3054,127,2717,3083,49,
161,3736,4215,3136,346,347,103,2527,2546,1521,1520,3930,2577,76,499,348,349,2564,2599,2062,
2061,2565,500,2647,350,351
]
def wsza7_9 : List Nat := [
0x1b31e09e8df02218bdf0229d8df0e02abdf0e000f0300e1b2205b3b31b1b1515,0xc8df02228bdf02210f00e17df033acbdf03300e12204c3b30110203022eb031b,0x9b7df0e03abdf0e0917df033bcbdf03300e12205b3b301102030220e10331e04,0x7df033dcbdf03300e12205b3b30bc6df01b411ef0102030211210331e020f02,0x1e3535ec02061f0300e130f22103300588df02248bdf0227a7df0e04abdf0e0d,0x2260f0223c6df032b50f2b3081f13340f0332233ff6df1b0e3553371f3322332,0x33dc3322bb0e3d21df5bbbb9511efbbbb22bbbbcc3bbbb391f233210015c6df1,0x200e33e02024d0e032210331000e122073b307702bb3bb1001120202b2b081f1,
0xe100c1f1e0b1f1e0a1f5e0766df0e0aabdf2e010101b6b1001e1605b3b9b1661,0xadf3b13bdc26e0d1f5e0556df0e0babdf0e0990122101b6b1000e12205b3b9b1,0x1e205bd8adf3b23b222e0e1f05d2e0dc04f0df322101b6cbb1bdcdc112205bb8,0x3e0e75df0e070f0e06b006b6b006b1e5df6b0002f006b3322001b1bf1f06b0e0,0x322022e0290f0030300322101001_33112209c080f80f03b3200de3df0e055bdf,0x13311227c012f7c1775b7c31e021e0202003030032210_100133112209c01103b,0xadf7c15b77c32b4b4b2b2b24b29c4c4c9c9c24c2773703375b32254b2b514c9c,0x22f9c03b32b4b4b2b2f0df29e1df224c7737dc335b2256cbb519c3311227c02a,
0x2baadf3b10a0f5b03b12e02022e02020030033003221132f2e01e32232b2bdb0,0x300110100110330e1ac1e105b3b3ae02023e03342f2e022eb00eb10011b0112,0x656051b0fac11633111c162f1c1667b6bc1c33e0aa0052f0e0725df005bbdf6e,0x1c30660acb0fb0fac224ba74df60c0f64b0fcdc4df67b72f6fc7b06067b67b63,0x24b04b0fc6ebbdf6fc066d6851df7b3656cbb51ac1633111c18cadf1c17b66bc,0xf1e0ec4df00a2f8e0301192f4e01e30dadf3b30082f08b37dac305b3b306602,0xf1e01b001b10101b0113dadf3b117b05b3b10214df0e056bdf3e0220e44df00d,0x4e0c2f7e030031001101001330e14b4b11fc0b2f4c03b36e0734df00e0f8e0b1,
0xf1b340f01bf2f11e6bdf11e2f16e7bdf62d2f07d9bdf708cf19df135353e022,0x3530aa3e090f26bbdf020992e04d30f0f03100120f1258bdf0110f105abdf010,0x16aa01aa14b04b01e1210991199131030_313312210e31103f2e19cadf10e20e1,0x4b021096d12e1df93106cbb37d0df12210e3119eadf1e1acadf10e2110b3541,0xa2e020099030110023f30f220033aeadf3b30013f05332205b3b3116e1f5d04b,0xb4b0e12204c3b30e0aa2e0200d00d99092e0221099beadf3b0e12205b3b90e0a,0xa2e0a00990301001aa10331660e1aa05b3b30e0aa4e0200990301001221_03314,0xdf7badf1243f132bdf289adf1133f11369df029df139c6df571f350001f001fa,
0xdf3183f12e3af7df1273f31247df1363f317f6df1b353f21b03ff2f1bcadf6ca,0xfe2f199adf7b11fa3f11f7bf69df129df135351aa3e1cc4df293f121992e1dd5,0xb317b7b1498df5260f7b5347df17bc3f7b18f6df1b3b3f7b1b9dadf1143f1162,0xf07e3f70679df229df21e37baa3e7bb74df2dbbdf7b27b992e7bfd5df37bd3f7,0x47df0014f009f6df0304f03adadf3373f332dadf1dadfecadf3060f0f3f2a9ad,0xf135350314dfaa38bdf3e0f44df20cbdf020992e00e5df3024f031e092f20f04,0xb50f5b5bf6df1b334f5b1bbdadf1133f119badf1bca3fbc212fd2f1c89df429d,0xbaa3e5b535df2c0f5b25b992e5b4d35bf0f5b315b5b1cf7df12e3f5b12c7df55,
0xf6df0344f03cdadf3363f33abadf36c3f627aadf32b50f2b3299df529df21e35,0xf125250aa3e0c35df2d0f020992e0a76df3070f031e0df7df0214f0232f10f0c,0xebdf6df1b002f01bddadf1183f11bbadf16d3f62daadfcaadf9aadf154f629d,0xf0e0f007a6df0e0d1f0786df0e0a1f042f4d01001ef7df1224f01bc7dfeb070f,0xbedadf1193f114dadf14bc0f4b1cbadf1672f61f99df729df135350aa3e0745d,0x96df00e0f0e0494df00c1f01001d98df10d0f01ff7df10a2f01ef6df1b364f01,0xf84f2b9adf6b74f34f74f6be8adfc8adf21e31e0355df0e052f0c2f90f009908,0xe6b008df6b204f6b2547df6b6b44f6b6bf1f00f6bfdadf3353f33dbadf384fb3,
0xb38585006baa3e6b1d4df264f6b26bee3df99ccbdf2e6bf75df36b5dbdf6b31,0x8c0b002c38585214122140e1a4f1e126207700b30b3858594f4e126207700b3,0x1ebdf041001208df12fdbdf01747df100ebdf011b301b0eadf11a4f0e1662077,0xf012b65fdf2b10490521f500e12c110aa3e02d4df22ebdf02499440043e5df40,0xd360df0e9161f12210e911829df10e9ab594f110011faadf12259edf02229ad,0x214122142e122c4f62207700b30b385851e1b4f12262207700bcb0b385850021,0x8df12febdf01847df101fbdf011b301b1e1ebadf16c4f6207708c0b002c38585,0x1ba5ddf1b06612c110aa3e04d4df23fbdf02499440044e5df402fbdf04100130,
0x1bcfbdf1131f6929df10b980df1ab51001b4f11001219adf012b75fdf2b10440,0x5852e1262e4f0177100bfb0b385850011bfbdf1144d4fd4f140e19fbdf1afbdf,0x1b2e1662c9adf07f4f708c0b002c38585214122142e1262017f4f7100b30b38,0xf0cdf02499440046e5df40d0cdf041001408df12a0cdf01947df10c0cdf011b3,0xe0a29df3b0b4e005f005fe4f0e09dfdf0e04401b01b073b02c100aa3e05d4df2,0x13036c53509adf0e155edf1e126207700b403358500201e415f15f0422101b0,0x1b312cdf01bf8adf11a1cdf0e166207708c1002c3353521312210e32e1262077,0x2cdf020992e0ce5df30f1cdf031001608df12c1cdf01b47df10e1cdf01107df,
0x345bb51e198adf12269edf62278adf01785fdf7100b30385450e0aa3e06d4df2,0x3cdf4e03322001b1b1e02205b7d9df3b23b6b40f03214122142e12620770138d,0xf16d2cdf6268adf07f2cdf708c1002c34545200fe3df0e0b2cdf3e0185df0e02,0x44004ee5df4013cdf041001708df12e2cdf01c47df1003cdf011b301b1e188ad,0x44010110204022103b2e01d029d0e0404010180f00aa3e07d4df233cdf02499,0x225f0220e0404010170204022103b0e048adf02279edf022007c9df0440c01ef,0x2211e00c3b00adad01d021e9df0e04ad4ad10111f020402211e00c3b2e01d02,0xc40c10c70cec0204012003b1e00c3b2e058adf0222dedf0220e04041e070204,
0xe018adf0222afdf0220e04041e022f02280df30b2258bd02226fdf0c2b7adf0c,0xe04422eb01f9df3b1003b2e028adf0227efdf0224e0101a0f02030221182d3b2,0x7adf7c07cbd7c700224004101018d0df163b4e038adf0e035f1e04040101b2f0,0x10214122140e1274a2df0b3580110026204b4b00b30b385852b2b0c03b01e2c,0xcb0bcb88b88b2b6630df02040221004c3b2e0d7adf02299edf0220e040401017,0xb2e01d0220220e0404010170102646_22161c220e61c606601d02262204b4b00b,0x20e95df49cddf040dc6df1c5ddf011012e0b40df2245f0224004221001014c03,0x2f3cdf011b301b2e1662b29df0b00a2bdf385851e0f7adf01f4df24301ef45f0,
0xb4b20970df02210e03b3e02022e030b455f155f1700aa0499440041001908df1,0xb30381052b2b2db475f2275f4dbdb77cc3ab51001120202b2b065f465f405814,0xd22540edb2cd7bd0c3d355a2df0dbdb097adf022a9edf6220cd4ba4fdf4bcd0d,0x2430e2550e4242bbd0c3d3440440a7adf0223afdf62244230340042b2b2db4c,0x85f017710136a2df36c5bb51e177adf122b9edf62201725fdf7100b403fb5450,0x1100110016c5bb51e187adf1228efdf6220e10012525002131221d80df2e1262,0x2020033a5f2e022eb00eb1001223f9df3b10a0f5b03b0113322eb22e126295f,0x47df10a4cdf011b301b1e157adf1674cdf6285f0794cdf708c1002c3fb5fb5ae,
0x250aa3e08d4df2f4cdf02fb99fbfb00fbb5f30b4cdf031001a08df1284cdf01e,0xdf01cc7dfeb0e4cdf0eb1b001b1e167adf16c4cdf627f9df95f154f100f0f125,0xc9df1441c01ef0440140e10aa3e0845df005cdf7e0a5fb5f01001b08df12d4c,0x1129d012bc5f2b1014040141662141_2214119b3ab50e12de9df012b95fdf2b10,0x3c2213c5c227adf3c23c3cb5fdf3c3c43c13c63c2141221411225c29b3ab5100,0xcec42442121e462adf40e29b30e400442ce9df042bc5fdf2b40240404407d7d4,0xb4024040440662141_221411225c29b3ab512d2d1b0adf129d0e142d42d141bcb,0x1109ffdf00e10010121662430e21144225c2449b30e400442ee9df042b5bfdf2,
0xb3ab5100147adf11d5f0e1404014166114422eb211225c21e1ab5100112cf9df,0x4663c25ce5f9b646ab51637adf1c11c5c6bc1c61122411414140e16e5f020df9,0xb385852e126207700b30b38585001165d219b143f0df41ab44122142e120e141,0xcdf011b301b2e16620770eb9df0b0042bdf38585214122142e12f5f207700b30,0xe09d4df286cdf02499440042f5df4076cdf041001c08df1256cdf01f47df1066,0x1faa14141aa1411aa9b3ab510011a9e9df012bd5fdf2b101404014160110aa3,0x214122141127a2df41f41f100b38514b4b1124b29d0177100bfb0bfb8db8db00,0x6f416f405816621cb1221cb112f5f9b3dd51001120202b2b0130b406f106f166,
0xdf08b7e5fdf78b08b30381450028b48b228b48b8b26cc3ab51001120202b2b01,0x28b48b228b41e8b26f8b225c2207703d38d3458a2df518b8b1122d8edf6227e9,0xb3b0ec42442523e436f4225c207703d38d36e428e9df047f5fdf74023031e400,0x220054df00c7cdf1e0cd4df00d7cdf4e04004405546f4e0d2adf3b447dac405,0x1e8b26f8b627cdf625e9df0757cdf70cb9df8b0082f345450414df0e007cdf3e,0x2499440043f5df4097cdf048b008b56f5247cdf05057df8b077cdf08b1b301b,0xe03031e403adf36f46e9df0767cdf70db9df200f3f31e40aa3e0bd4df2b7cdf,0x37cdf3e0154df2e7cdf0249941e04f5df40a7cdf041e046f56f0157df0087cdf,
0x139a2df36c5bb52e12239edf6224e9df01706fdf7100b403cb5450e0514dfaa,0xdf00d8cdfae01b001b101034adf3b117b05b3b021cb1221cb1e166f122622077,0x10a8cdf011b301b1e166f1678cdf623e9df0798cdf708c1002c3cb5cb56e0934,0x3e0ed4df2c8cdf02cb99cb1e05f5dfcb0b8cdf0cb1001f08df1288cdf01357df,0x2141221411225c217719b3ab5100112225f022012bc5f2b10140401414b4b0aa,0x122411414140e14b4b11639cdf619b3ab51000e1d5f11035f00e140401414b4b,0x44214122141107adf114140e1214122141e19b3ab50e120202b2b014040142e,0x13e49b32e420202b2b02404044044ec42442124e429b32e420202b2b02404044,
0xe14040142e14422eb25e1ab50e120210017b9df1102c01ef0110120e12430e21,0x1ab4221417adf2e1214141122411414143e19b3ab50e1001e1adf110a701ef00,0xdb8db002141221411270df20b3851661126207700bcb0bcb88b88b0011219b14,0x2b2b0130b476f176f0e1214122141141f00b38514b4b1124b207700bfb0bfb8,0xc3ab51ed005edf0ed1120202b2b0540405815521312210e3119b3dd510011202,0xe526207703d38d345aa2df515511262077051f351f381450025452254ed55edc,0x4acdf05457df505acdf051b301b2e566207705b9df51f0013f34545254522542,0xe5adf3b43b00aa3e00e4df27acdf02499440047f5df406acdf041e0018df52,
0x36c5bb50e145edf1e126207700b40335452e0aa2e020021f21f042e023f30f22,0xcdf01b86f11cacdf0e166207708c1002c3353521312210e386f4e12620770130,0x20992e08f5df30facdf031001218df12dacdf01657df10eacdf01207df1b31b,0x414b4b0e0aa2e0200d00d99092e022109936adf3b0e13b00aa3e01e4df20bcdf,0x202b2b0a6f4a6f40141662141221411779b3ab51001120202b2b096f496f401,0x2841001120202b2b00b30b3158088cc385f1df882141221411269b3ab5100112,0x21641dfc60df0b10b12210b1001120202b2b0430b98585110b6ddd51128482,0xb30b385850e15d0b385002141221414b4b1124b207700b30b3858511000b385,
0x1001120202b2b00b30b315808831f6cc3891f66fd14141fdfd141661126a0770,0xf110b10b110b10b100110fd202b2b0430b181b81b1131f60b6ddd56628482284,0x221414b4b112d50df20717e3cdf010b30b3858511ba2df601010b3850011dbcd,2339899380289
]
def wsa7_9 := unpackWords wsza7_9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_9 : LevelN true rawTarget 7 dsa7_9 := levelStep_fast (nx := x6) (decHints (toC16 paa7_9) 5679 wsa7_9) conf l6 n6 rfl (by decide +kernel)
def psa7_10 : List Nat := [
29503,3519,64063,64127,64191,64255,64319,64383,7807,5951,5943,2303,28543,8255,28607,
9343,2687,2683,64447,10367,10359,27711,7167,7151,16255,64511,64575,64639,64703,64767,
4799,13374127,266927,23859895,1184439,791223,529079,2101947,2101949,64831,64895,64959,12607,19903,16127,
65023,65087,65151,65215,7551,19275119,269679,1187191,793975,531831,1187197,65279,65343,65407,8319,
8311,65471,65535,65599,29567,815991,65663,7615,269743,26222007,1187255,794039,531895,269757,65727,
65791,19391,65855,65919,65983,66047,20735,545015,9046367,3279199,2431,5507423,12716383,10357103,264559,
19401079,1182071,788855,526711,6031739,12716413,66111,66175,66239,66303,20799,16575,66367,66431,66495,
66559,29631,29695,29759,20863,2815,2807,16319,20927,29823,29887,27775,20991,27839,29951,
66623,10623,10615,3967,3959,66687,30015,66751
]
def dsa7_10 := unpackStates psa7_10
def paa7_10 : List Nat := [
0,2,1,3,5,8,6,4,9,11,12,17,10,13,15,19,20,18,49,1899,
2100,47,38,28,53,90,113,75,191,46,16,25,3987,3781,44,112,37,2266,2283,1807,
56,1978,2246,1960,2183,77,93,39,34,43,73,157,7,4148,24,4057,32,412,50,85,
109,96,54,27,1383,352,1551,22,502,99,2863,82,92,271,3944,3743,65,3945,86,127,
190,161,175,3750,138,4225,104,74,88,3340,1112,67,3957,2139,125,413,3347,4432,1755,4294,
3970,3768,270,414,4296,3971,4298,41,40,2075,4164,35,4097,160,1415,29
]
def wsza7_10 : List Nat := [
0xf0e11ccdf11313113130e101b204b4b013030132e19d43c60118f01ef0e1,0xb0b112ccdf11313113132e18bb203b3b0949455b55b2e188103b3b094945656,0x34905a5a007073b253522531001120204b4b09494165055590df3b10f45470df,0x3301012e022be9df0e0ad1e03030101120f704b88120902212e0bb7bbb7b1e0,0x4b0e1501df8383d3d180880228000b0b091c91c56564c0e84c84c4b000c0c0e,0x91c91c5a5a0e123b3b94654b4b30f020302210e01b7b1b7b1e02b32b30100e17,0x9c559c9c28203b3b010f40f94540f9c5f1df00213122130110bb7bbb7b00b0b0,0xe03030101050f010bd070e03b0211ef0102535225315511_28203b3b094941653,
0xf900d2bdf45656050f17111ef13e0202360f032210011e09c9df022c9edf0220,0x8c9df0384df2e701efe101ef7ccdf02070f3cd0307e6df1f5ddf03e1882f29d,0x5df3b13b019ca2df9456560e01b1b032b2b330031001318df128ccdf01a40a1e,0xf9d13c6088f211ef0e1213122132e128203b13b6ccdf01949456562e1282086,0xdf915656001e190f33113131000e1309df014b36fdf4b1013030131e18330df8,0x6011b311ef0e1bb131bbbb132e128103b3b0909456562e188540df03b3b097f1,0x562e128203b3b0909156560021a0f33122130e120204b4b0132b30132e19d13c,0x4a060e2c2739df1949b0f142c9c110166bdf11213122132e128203b3b0909456,
0xb2b33113af5df3118dcdf1132212ada2df2a01100880009df010b46fdf0b1033,0x24a5adf0e31acdf341adf323d5cdf21e352d6dfa4411ef5aab6df949b0f42132,0xdcdf321331418df124dcdf31757df137dcdf3132b2b33113ff8df316dcdf134a,0xbb8bb000b0b034c0f92dcdf195a560e2c29c0f880df92c51131b1b3e32e4df29,0x113e020230032218f1df012e02020e0303010101d0f07003b10219122190110,0xf2e0484df2f101ef0202a5df3fcddf0308b15c03e1882839df90043bdf45656,0x12012e0df560df94ea2df50e01b1b032b2b330031001518df126ecdf01e0f40e,0xe030301011283f2701811213122134b114b3d23d203b13b4ecdf01949456560e,
0xbdf4565612122e03e4df005fcdf0e030033019f1df0112e0226f8df0e056fdf1,0xf103fcdf01a40a01b1b05f8df202fcdf02030329b16c02e203b3b0939df90053,0x909156560e12a60df680df94fa2df5111e032b2b3bf5df304fcdf031001857d,0x10e01b01b2e02b32b30100e1703e1afcdf113131131301100e280fcdf0100b0b,0x1700110213131221_30110bb8bb000b0b0909150560e12940b2df51120300122,0x2e0bc02ed8df0e066fdf1e030170011020302212e04f8df022d9edf022ac0e03,0x1f8df022e9edf022dd8df0e076fdf0e0cc03017008e6df01a411ef0102030221,0x1fa11fa2040225b04aa41e0bc02201f022ac0e0f0f1e040a70161620302210e0,
0xe0a6fdf1e0400707034342040225b04aa41e0bc02bd8df0e021f1e040a70701,0xde8df02221f022ac0e040a7031fa31fa6b02040e0a20044041e02f8df02cd8df,0xe0225b5b44041e0ee8df0224afdf022fd8df0e04007034342040225b04aa41e0,0x3e044225b00ea2e0fe8df0229efdf0221e8df2e0a70c39df7791df0016162040,0x4400223e0a04aa41e03f8df0e0f301ef0e00f8df0e0f701ef1e040aadd701616,0x565620e05b2e04a22002d8df0a00707020db040e02200a40022001d8df040070,0x20a0f330e0220041b2df1e07e8df0220aedf0226d8df0e0b6fdf1e0404113370,0xdf2b2b00122102b2b1e06e8df0221aedf0225d8df0e0c6fdf0e032b060a701e1,
0xe01e1df0e20042b2df1e0bc0226c0224d8df0e0d6fdf1e07c041170565620f40,0xf41f1e01010a2e0bc2e023d8df0e0e6fdf0e0330cb0ad39df79980df01e12030,0x51f0043b2df1e02e8df0222aedf022ac0e05c1e0dc04117056560030ddf1e041,0xe061f61f002210a3e07b07bac0e0cd0e0330ab0ae39df790010012030e02251f,0x8c41e00d8df0223aedf022fc8df0e0f6fdf1e0437b01ef04418c70ed8c565622,0xaa1e0ec8df0224aedf022dc8df0e007fdf1e04045a70aa161620402271f048c,0xef033017005e6df01d411ef01020302212e0fc02ec0e0303017001102030225b,0x81f0228b0e03030170011020302210e0ac8df0225aedf0220d00f17df0333c01,
0x300707003302030220e12e0fc02f77df0e0303017001102030220e12e0fc022,0x7c8df0225afdf022db8df0e0303007003306b02030125e0bc8df02287df0e03,0x191f700110e033225b2e08c8df022aefdf022fb8df4e0170700110204022111e,0x56560122eb8df01097df0070e02230031012e0cc8df009c8df0e0a1f1e030301,0x20e030301017001102030e0225e02c8df0227aedf0228b0e02eedf1e04041170,0x26c0228b0e0afedf1e07c07c11708cb58af1df020302212e01c8df0228aedf02,0x2230032210011e0fc0220220e030301010d1fc1f07001102030b1f0e25e0fc02,0x206a5df33dddf030f1f152ddf03e1882f39df90063bdf456560112e00c22e1f0,
0x15001b1b032b2b330031001618df12b0ddf01a40a1e05c8df01f4df2ade1f0,0x5515020970df0221e04b2df41e00c8df0229aedf0228b0e090fdf1e0403abab7,0x4d220e54d00b0b0cb8df022aaedf0b228b04d0bf2fdf0b4d00b303ab502f0beb,0x5d00b0b0bb8df022baedf0b228b05d0ba4fdf0b5d00b4045602f0b66061620b3,0x220e5b05b5b1e09b8df022caedf0228b0e0f0f1e030405b70161620b35d220e6,0x411ef010e044220e5b05b5b1e0ab8df022befdf022dc7df4e05b707016162040,0x11020302210e01d02cb7df0e047fdf0e0a17df0334c01ef033017004e6df01e,0x2bb7df0e067fdf1e0303007070033020_30211212e09b02ec0e012f1e03030170,
0x3030070033020302_11212e0058df02ec0e0303017001106b02030123e06b8df0,0x23e0558df023d7df0e0cffdf5e0170700110204022_02111e0258df02db7df0e0,0x1b68df1e07070e0223003100e12e08b8df0022f0e030301191f700110e033211,0x22023e09b02246edf0226b7df0e077fdf1e040411705656012110e0307b8df0,0xab50b6d1b1b030011b1b13e01b5b7df0e087fdf1e0303010170011000f02030e,0xe0403cbcb700150203022027d7d3e09b02217edf022ec0e05c1e0dc0dc11700b,0x303cb54c84c8eb55150207c022020032f41e09b022a7edf0223b7df0e097fdf1,0x8404564c84c8660616283825525_808809b02268edf8222b7df080ba7fdf0b808,
0xc7fdf1e03040a7016162838266268_08809b022d8edf8221b7df080bb7fdf0b80,0x281f0228b0e012f1e030301700110207c02aa200aa1e09b02201f0220b7df0e0,0x101111ddf12e00a8df0022f0e0a1f1e0303011dd700110203021120e12e09b02,0x3300e170e02032e0db322100e142f22003303007dddf0e0170111e02230030e,0x382f03300e170072f0162f0106b6b0052f1e0300330100e1bf1df14e0c3edf1e,0xdf750df5cd6df1e16b020db3300e1fb2210e01d022a2f0220d0e092f0e0cc03,0xadf7b2ffd070e07b0dffd219131fdb2f2213112211337c01ef1331e1a20df97d,0xe1700dd6df011511ef0106b020770df0308d122fbc2f4b8df002200330fbd5,
0x32511ef0306b020db3300e1fb2210e01d029a7df0e0e2f0e0017df033d2f033,0x120e0400f88df02aa7df0e048fdf0e0117df0339c01ef03300337070330ed6df,0x20d00317df033f2f03300e1700fd6df013511ef0106b020db330e0161dff91df,0xef0330033703300e6df034511ef0306b020db3300e1fb2210e0988df022e2f02,0x6b020db340e0cf1dfc2f22110400a88df0227afdf022da7df00417df033bc01,0xefdf0222d7df0e00001ef0e0517df0e0cc01ef1e00e1707001e6df015511ef01,0xf033ec01ef03301e1dd7002e6df016511ef0106b4e0330e1fb221e0b88df022d,0x52f0022db330030e1fb1010e0aa8df0e03401ef0e0c88df0e0a801ef0e0617d,
0xfb2210e0d88df022d2f022ba7df0e0f2f0e0cc0300e17003e6df017511ef012e,0xfdf1e07c07c1170668cb58fb120305b8df0108d2200337070e06b020db3300e1,0x1e0dc0dc1170660bab50b203005b2dfb1f0e20e041e01d0226c0223a7df0e058,0x604d6df018511ef050203006b2df227d7d0e041e0288df0229bedf0220d0e05c,0x7b2df220032f0e41e0088df022abedf0221a7df0e068fdf0e0cc04404366706,0x50b78fdf0b50707df133fc01ef033653c553c3c203f43ceb0e572f515502040,0x30a404550e3203f4533503662f3162530e522530550f78df022bbedf8220a7df,0x162332332261ddf323371ddf33420660e78df022cbedf822f97df030b88fdf0b,
0xdf0044d1ddf041e0d78df022dbedf022e97df0e098fdf1e04382f04400447016,0x2e0c78df022ebedf0228b0e092f1e03030170011020db040e022b1ddf0200c1d,0x203011211212e09b022a2f022b97df0e0a8fdf1e0303017001102030_11220e1,0xe03402b1e0220e02b66705151662033e02021e09494552250eb6705151eb56b,0x887df2e0411705ab5ab66202d002f3df2e07d7df022bcedf022427df0e09afdf,0x1b261df0e0411705cb5cb6630f02032e06d7df022ccedf0220e05c1e04040022,0x151eb56d1b1b0300914df3e01b26c01b1b327df0e0aafdf1e04041e0268df01b,0x1ef2e08b2dfcbcb7051512032e09b0220221e09494256d01ef5250ebcb22705,
0x3fbd0705ab5ab0012ddf005a0df4e09b2e02227df0e0bafdf0e0340e0df1df7d,0xdf02230031e09b0220221e05c00a0ddf0e040429b2df8d01ef02987df3e01101,0xd01ef9d01ef62ddf020404464dff1f02e3882149df90073bdf45e31e00c2272d,0x1b032b2b330031e023f0d35df233f82ddf020ea5df40eddf041e023f0984df2a,0x1df33030e01d0e01b6d22e03031ab2df10101000e17000d6df01a511ef01001b,0x2e09b0e01b6d21e02d42d408d0bb2dfbd01ef1e0117056566b6b1e0c2ddf00b2,0x4b094942255cd01ef54bebab870dfd0f240df4b5051eb5f50df0e0d2ddf00303,0xf0e03400220db2dfdd01ef0e0cb2dfabab705001243f343f4b004b4b2028b01e,
0xe0332e022ec0e0ad1e030310101001120f704b884b20721df3e07b07b8b0e053,0xb0e033f1e01c01c368df0e0ef1df0eb2dfed01ef00113490df70500cb000c0c0,0x7b1b7b0d3e02b32b31fb2df22101000e1704b114b000c0c0e0332e00e26c0e08,0x2d1c2d1c08d2200c2dffd01ef0011705006801df063f63f0020151df330e01b,0x102033e02022e04942271f08c8ced1705656ed8c4a0df02032e01b7b1b7b8b3e,0x56562e0202360f031e0127df022dcedf0220e030322100110010d1fc1f07001,0x70f3cd031001c18df1213ddf01a40a73f1093ddf03e1882249df90083bdf4011,0x13fbd070565601b1b032b2b330031e0027df0a84df24901ef3201ef23ddf020,
0xe40df031e0d17df022ecedf0221e05c0003ddf0e04040022a87df3e01c2df011,0xf02b3ddf020da5df40e01ef04d85df73f02e3882349df90093bdf45e32e02023,0x1e0c17df0b84df25901ef4201efc3ddf020d76df453f04da8df0e051ddf0e18d,0x90f334e0be6df0e0cafdf1e0303101010011bc0df70011001b1b032b2b33003,0x34e026c0e0ae6df0e0dafdf3e0400468df0e0e21df002c2df011380f7056561e,0xdb0e31e02021e0cc0332b33142f22101000e1700cc6df01b511ef012e0730df3,63902253571
]
def wsa7_10 := unpackWords wsza7_10
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_10 : LevelN true rawTarget 7 dsa7_10 := levelStep_fast (nx := x6) (decHints (toC16 paa7_10) 5159 wsa7_10) conf l6 n6 rfl (by decide +kernel)
def psa7_11 : List Nat := [
66815,21055,14015,66879,30079,30143,12031,5343,5375,66943,30207,67007,14591,67071,67135,
30271,67199,67263,30335,67327,6655,67391,5247,267375,1184887,791671,529527,67455,67519,8703,
270831,1188343,795127,532983,795131,67583,67647,67711,11391,11383,30399,30463,30527,30591,1210231,
30655,1983,264111,4327343,526255,1181623,26347447,788407,526263,526247,4327355,14655,30719,13887,30783,
30847,13503,11775,273903,21119,545399,4479,8524127,266607,1184119,26481015,790903,528759,8524155,30911,
30975,31039,31103,21183,31167,67775,67839,67903,31231,21247,31295,67967,31359,1855,1847,
68031,31423,31487,21311,3391,3375,31551,19967,31615,31679,10239,10231,2367,2359,7103,
7087,13951,68095,68159,4991,68223,31743,31807,68287,68351,68415,31871,68479,68543,31935,
31999,32063,68607,68671,68735,32127,7999,270127
]
def dsa7_11 := unpackStates psa7_11
def paa7_11 : List Nat := [
0,2,3,1,4,8,5,9,6,12,11,19,13,15,10,17,38,20,82,21,
2401,1551,28,7,79,52,25,2918,47,24,22,137,4057,90,37,40,96,56,44,77,
16,1641,1623,54,49,41,211,18,109,74,78,271,356,3987,3781,101,116,92,88,3434,
3439,29,3440,3441,2519,511,102,512,4423,108,3116,269,117,100,1165,55,1083,4148,4028,1173,
3531,85,125,515,32,4042,4168,4097,3489,296,1415,112,93,30
]
def wsza7_11 : List Nat := [
0x90e8011dfa3bdf889b818088dc8300e23e03033e0cc60033003c2df011405858,0xf2d5802d82d552d32e814ddf88100110019e6df080beafdf0b802233839310a,0x4ddf1a10017e6df0a0bfafdf0ba0260811332e01efa3aa9911aacb7bb3bdf3a5,0xf040580b84c2df53023e03030e02023310100160f040012b03aa31ed3df0a04,0x120212121020e180f1cb61170dc83023e03030e0ad1e06060033b87df1e0117,0x1122270df3cb6d2adf25802825521174ddf112121100133ec6df010b0bfdf0b1,0xd3df02084ddf120e3bd021dc6df020b1bfdf0b20900911568df12212263e01ef,0x1549dfa6ac3bdf61ad6df190f11bf8df585b1bdf822b4ddf0e294ddf2a4ddf1f,
0x1f4ddf123b13b2e11b21b2128df13d4ddf21a57df12e4ddf219639122113131e,0xf13312102118d3df1190f0e1cb61bd6df1e10dc815e4df305ddf132112df5df2,0x6e5adf258028255213b0f0df2e13121ba0f220e13b03b100b0b01b21b2125c2d,0xe611010c11d20df3d32231020c4ddf123b03b100b0b0cc0cc8121233221122cb,0xd316110018c6df133fcedf0337c6df010b2bfdf0b10a63310e6802911649df10,0x63322968822362505b0f21282831211001130300b0b0a6a63312855911a61153,0x2331010010cd4002b10322310016c6df1330dedf0334c6df020b3bfdf0b20a60,0x4b4b1134b302b2b0a6a6331285581e1a600583022e02c6df0331dedf0330e020,
0x83022e01c6df0332dedf0330e0ad1e060633c87df1e0110cd4050b51c8831211,0x80e13a600583121100113eb6df010b4bfdf0b10120233121020e133cb60711dc,0x68df10e322112233cb6250517cdf2bb282831211771137302b2b0a6a63312855,0x22e1cb60110511ef0e1dc3d32231001133bd033db6df020b5bfdf0b20bb6066,0x285522e13131e1a6a6005253d4d131530df221e130300b0b0120216c2df33121,0xb0c0f6c0f617c2df33221122cb625053acdf2828283123e137302b2b0a6a6331,0x5d63e235251001130300b0b0a6a633526c8555d60e56cdd532231001130300b0,0x632002230300b0b0a6a633553e25d63e24d232232002230300b0b0a6a6534e23,
0x6c81e55d60e56cdd0e5221001130310011_00133fa0df36c8551e7c0e56cdd532,0xc0e0233101001400d0fd0f055332552100110010c6df1506901ef051a6a65252,0x303ab0e02331010014002b2b03021e0303fc0e0233101001400110_330323e03e,0x233111e0400e0fed04d0300e23e0303826df0e02133e0404002b2b0300e23e0,0x19c400fd6d0e0222e03036b6df1e0336b01001404008c2c03063e03035b6df0e,0x84010b0b1027b6df02536df003340e03320021e08b6df0e0f0f3e0210101001,0x30e0202331010014002b2b030db1e1b3e0303ab0e07eedf0e021b33101b1b80,0x2b2b0b60df001f9e03ab0e0efedf0e0221d1d10bb00bb4070b0b70d03023e03,
0xa0024bdf602b2b058581e0102df30320022e03030e0202331001100102b2b040,0x321f03011f269ddf021001428df1356ddf019609ae6df102dddf03e1773949df,0xacac33760df08c2df9900148b34bdf01c14b4b1c03b3b021b1b220022e01f4df,0x2b8c0aca331e0f14b0b1eb2beb7b44bdf2ba9beb12b02b03ce0ab0e0c1fdf0e0,0xb8eb2ba49dfeb662beb002b0c2b13fd0ea8c0b4b4b0b0b4b4b0bab08c2b73fdf,0x94010b0b1c36d0e62c0b4b4b0b0b34b3ab02c2b25fdf2b2c0a6331ed6684b0,0x303d76df0e06336b6b661e04020b0b6300e63e0303ab0e086fdf1e06336b0661,0x10014017710000f002022e0c66df0e0bbfdf1e020110101001401e1300e63e0,
0xa66df0e0dbfdf1e02113e04040222f20f20010f000e2024e0ec0e031f1e02101,0x19c0040f1e0221e0fa6df3e090100202df10404064bdf0113c1e030f1e024e0,0x6df0e0bffdf1e0200111e04027723e02020021e0b66df4e02101001100fd6d04,0x4074bdf0117710010f000e2024e0ec0e02101010014017710030f000e26e058,0x6df2e0210100110011771_4017710040f5e0223e0d66df1e0106b00e80df10014,0xf106dddf03e14b4b1b49dfa0054bdf1509df1751f7158583e020241f2022e02b,0xf2040f024b6df0e000f03b6df1b6df0b94df41f01001e98df1030f019009de6d,0x101090800840609df410042bdf010e0220e00b6df022e011040711e02002a96d,
0x17710047ddf00360df0e057ddf1e067ddf5e0366edf0e0466df0e0ebfdf0e022,0xc4084bdf01100161f0e077ddf002022e033366df0e0fbfdf1e02021010100140,0x94bdf0bb177bb3387ddf030e09c2df7d7d4e01d00ec0e05c0e0223310091c001,0xa4bdf7a9bfb1707131e0ac2df7e0166df0e00cfdf0e0bcbc33bb071f9900148b,0x181f7fb1070c71370ea707700770066df074b1cfdf4b70bca33171701fb7fb7b,0xddf77077003c339edf73c0f56df074b2cfdf4b70aa120f17978708fb7c49dffb,0x3cfdf2e090bb090100940709df410062bdf0bb9c7b7ddf79c3c7c7ddf73c77d7,0x4040809df420072bdf060008ddf1e028ddf1e048ddf5e03f9edf0e0d56df0e0,
0xd1d1010014014b4b11e018ddf1e038ddf1e058ddf5e0e56df0e04cfdf2e0995e,0x96df0e0f0f0e010f0e0210101001191f4014b4b1002e23e0300ab0e031f1e021,0x4011300e2024e0fc0e0a1f0e01b20133101001401e11e00e20694df20221e0c,0x2024e0956df0e0bcfdf0e01b200133e040401e2302200da6df1e01b1b0033104,0x101001401e100300e26e0486df0e0fffdf0e01b20033111e0401e2aa0df0300e,0x1e13e0223e0a56df2e01336b00910014040b4bdf02e1000e2024e0fc0e020133,0xe0330e202002004a6df0e07401ef1e0e84df0e000f001b20110101001191f40,0xccfdf0e02201331009bb00bb40c4bdf0110010230ea6dfdb2db01b033101b1b4,
0xe07d7d7e0fc0e05c0e0223310091c001c40d4bdf01100130e001f8e0256df0e0,0xf1a9b0e101187c3ae0056df0e0dcfdf0e066338071f9900148be4bdf08181830,0xe1010c1187c310ea101100770f46df014becfdf4b106a331a1201e13cb7bf4bd,0x1101145edf1100770e46df014bfcfdf4b10aa3133139396090e13d49df1181f0,0xd46df0e00dfdf0e0cccc0201df338090100940909df410082bdf0836e1b8ddf,0x101001401771302e26e0ab0e0a1f0e0c70df2331010014014b4b134e0f8ddf7e,0x7b633109559119b4100ddbdf0147b0a302e26e0a46df0e01dfdf0e0670df233,0xe0fefdf6e0663300911e0332b9df4500adbdf0148b1cbdf0632e05b05b2e00ea,
0xe0a26df1e02233109009093b9df4100bdbdf01402cbdf013002f3df6e04b5df0,0xb5df0e00ffdf6e0223b3b109009094b9df4100cdbdf01403cbdf010d039e05c2,0x634e05b2e00ea07bbc33109559339b4100debdf0147b0ab20df3b3b2e030e03,0x6e01b5df0e01ffdf2e0402df0e0bcbc3300911e08b9df45008ebdf0148b4cbdf,0xe0bc2df0b26df3e0223310016b006b0908c2c0ab9df4100aebdf01405cbdf013,0x9ebdf1e49df11a5df006cbdf05bdfc2bdf158581e0b40df3039e05c0046ddf1,0x1f01001628df1379ddf01817df6b00eddf06b9ca5df0010ddf92e17739b9df10,0x1002e14003b3b3e0945df0b1f0e02e3df07a01ef0e0e94df06a01ef00e34df1,
0x1ef002233106b006b90bb9df4100bebdf014061f032e03b2e0202021b0201331,0xa01efa07bac33109559870df2c9b410080cdf0147b0a34e03b4e0cc2df0e08a0,0xf00acac33601df0911e03c9df450010cdf0148b7cbdf0632e05b05b0ab3e0aaa,0xe021f0e0200220200210011_0100117711771403_6e0ab0e0c1f3e0361dfca01e,0x1d17df133eddf0196091e102b2b01773f49dfa0015bdf658584e0d1f4e033ec,0xf0143e03b3b0866df30d1f0321b1b2ef5df20f9ddf0220021001f57df10e9ddf,0x2e030e0d9ddf00ab0e0b1f5e0dc2dfda01ef00221010900913c4c9df410020cd,0xcdf01400d0d0030e03b03b0fc3e02ec2df2021b1b20133101002e140e0db0df,
0x4f0df0d032e03b03b0ab3e0db0e1bea01ef1b0db2331090091b1b5c9df41003,0x2b2b04032e05b05b2e04c4c001b01ef002233109059e1f09b410091cdf0140,0x2b2b0059dfa0025bdf658582e03032e030300200220023318f1df01100102b2b,0x21b1b22002f1f201bddf021001728df13aaddf01b67df10ad016b606b2e17730,0x16b009e1f008c2c0bc9df410041cdf018a9df410e03b3b3e02a4df35201ef03,0xfe29df102b01ef035bdf158582e03039e05c008addf3e0d26df3e022331940df,0xdf01dc7df6b0c1f06b507df6b03b01ef06b2e1773ac9df10031cdf19a9df159d,0xa4df06201ef009a6df0e0a8ddf0a86df0e027ddf0c85dff1f01001828df132bd,
0x4e0338a5df0e02ffdf0e0200220200219f1df01101001177117714003b3b3e04,0xf01438df13bd0196091e102b2b01773259dfa0045bdf658582e09e4df00bbddf,0x14c3e03b3b07a5df30abddf0321b1b2106df209bddf0220021001067df108bdd,0xa5df0e03ffdf4e037ddf1e022101090090a1df013ccc9df410051cdf01aa9df4,0x61cdf014030e03b03b2e02fc2df2021b1b20133101002e146e030e06bddf006,0x50f45000c01458b08cbdf0532e03b03b2e0db1b1b0db23311e091b1bdc9df410,0xe04ffdf0e08b008b8b008be26df8b00cb01ef008b22335091002f02f08b0d2df,0xf03f9df41000c01410033e0303002020023310_100160f002b2b04036e02a5df0,
0xdf0e0202020021010100180f117714039e05c4e0f26df1e02233108d008d9070,0xe06ffdf6e0225b5b1090099034adf41000c01411e03cddf3e033f95df0e05ff,0x41b1b030e03b03b2e02a0f2021b1b20133101001a91df2e1405b2e030e0e95df,0xb0f01409cbdf0132e03b03b2e0db1b1b0db233108d008d1b1b36adf41000c01,0x23310100101a1df02b2b04036e0c95df0e07ffdf4e0663310950901d2df9b410,0xd0b4b4b0b12f312f302b2b022c6aa6331ed8558eb2beb0eb2b33e03030020200,0x11502df17714039e05c2e0036df1e02233109009090cd9b410064cdf01400136,0x120f178558fb7fb1fb700acddf3e05b5bb95df0e08ffdf0e0202020021010100,
0x2331090094c9339b410068cdf0140019c751f79c07705b37004b4b023c276aa7,0x9d09d2e0202021b020133101004e14032e05b0e0a95df0e09ffdf0e04c4c1e02,0x14002d2df3101105b75b004b4b021216aa121331295590e1311a651df8530e0,0x95599b4147b0a32e09d09d4e04c4c002c01ef00223310900990119b4100bacdf,0x4d032e05b05b2e0a07b6133e040679df4a47b0a32e05b05b2e0a07b63310
]
def wsa7_11 := unpackWords wsza7_11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_11 : LevelN true rawTarget 7 dsa7_11 := levelStep_fast (nx := x6) (decHints (toC16 paa7_11) 4848 wsa7_11) conf l6 n6 rfl (by decide +kernel)
def psa7_12 : List Nat := [
1187639,794423,532279,68799,32191,21375,32255,16639,32319,2100319,3167,3199,68863,3007,1087,
263215,1180727,787511,8258615,525367,68927,68991,8767,270895,533039,1188407,795191,533047,69055,69119,
11071,11063,12351,12343,69183,69247,32383,294511,69311,6911,15604447,269039,1186551,793335,531191,
15604471,12287,12279,10943,10935,10815,10807,69375,69439,69503,69567,69631,69695,10879,11007,
10559,69759,12415,12479,69823,69887,69951,10303,70015,6463,70079,70143,70207,11967,9599,
9583,2623,70271,70335,10431,8447,32447,12735,70399,70463,11647,3135,70527,70591,10687,
70655,70719,70783,5759,267887,11711,32511,21439,12863,32575,32639,9535,639,262767,32703,
16703,32767,12927,32831,21503,12991,447,262575,32895,4095,1663,15730271,263791,4327023,525935,
15730287,10175,10159,6975,6959,8063,8047,32959
]
def dsa7_12 := unpackStates psa7_12
def paa7_12 : List Nat := [
0,2,1,3,19,4,15,5,17,8,10,11,6,12,9,13,117,36,93,92,
20,100,35,49,52,66,74,34,88,47,1265,24,38,18,124,82,1415,40,21,177,
39,3987,4057,28,3781,139,273,43,67,44,358,217,359,32,3543,4097,1321,1083,1112,107,
55,56,29,30,2547,86,3540,1010,3548,3545,3544,995,3546,3549,2519,145,1664,1999,90,404,
172,78,1391,1551,73,1899,102,417,224,4148,216,518,346,121,22,103,347,104,1259,2100,
114,3142,141,520,350,101,4104,26
]
def wsza7_12 : List Nat := [
0x9b02b992b0791df50799df51500122e05c05c4e08c722111e0299df50b58c00b,0xe0acddf000b000b8c710102b992b1adf99df5158c00b3e05c05c4e00b0b0022,0x22d87df1e011079442c5023e02029c0030300322101001_066050e0226e05a4df,0x22102b009b03d2dfec9df510052cdf0150acbdf0123e02029c0e0ec0e0307007,0x795df0e0affdf0e0303030031010100113b3b15026e09c0e0fc2e0136df1e033,0x95df0e0bffdf0e0303070e0768df3e01100fc9df590062cdf00d50330070f5e0,0x2b02b0d9df510072cdf0150bcbdf01006dddf0e05e3df0e05dddf1e021d0e06,0xf5e0225e06d9df5900b2cdf015bcccbdf0226e0595df0e0cffdf6e03322102b0,
0xf0110011e013b3b206601e1359df0b0055bdf191b91b22e0485df0e090f2e080,0x395df00bdddf003003506df30d0f033c0f05c01ef03b28df12b0f01167df10a0,0xdf0e03c0f3030330334b6c01ef303104d2df122101006e1500ae4df2e0f021e0,0x2dfd91df220011001d9df590082cdf01b500aa0df3a0df2e024e0495df0e0eff,0x92cdf01ba9df5100dcbdf0122e0bd3e0295df0e0fffdf0e00e307d40df1e05d,0xf0e00001ef1e04e3df6e0236df0e0cc01ef0e03322102b3e0561df112d9df510,0xd3e09c0e0cd4e07722002b2b1e0f0f5900c2cdf015bcecbdf0722e0bd3e0095d,0xe02001ef6e077025e0508d9df50b00e2cdf035bc1dbdf0701f01f20080f0e0b,
0x1f1e077225e0ad9df50b0003cdf035bc3dbdf076c02004f3df0e0b0f3e0b85df,0xe02b2b1e050bd9df590013cdf01504dbdf022006f3df0e0a0f3e09c0e0cd2e01,0x5e050cd9df520023cdf025bc5dbdf020e07f3df0e0d0f3e09c0e0cd6e02221f1,0xadfaddd9df590033cdf015bc6dbdf072e08f3df0e090f3e09c1e011f1e02221f,0xb002209f3df0e0e0f00895df0e09401ef1e06a4df0e070f5e0771e02b2b1e070,0x2101001011050200af3df0e06eddf005c05c2e00b08c7229031f2bf0f5958c00,0x1df251df05022022e023c003030032210100105b5b05022020e02dd003030032,0x2805df0e030322101003f60da0df506c022022e02505df00303003123e050035,
0x150051f2d05022022e02a65df0070300322112e0091df41f051e0200975df0,0xe0221e0a75df1e030033003101010011ad051f2d055e02d65df00331e0229b01,0x3aa10100103d3d050630df022022e02286edf0220030300322101_001066050,0x361f03300322100110010ab8b005b5b0504d0ea0a1e0cba3c0e0ceedf0e0303,0x2b2e13b3b205b5b0459df0b0065bdf791b91b1e071f0220222e022e7edf0220,0x1efbeddf0234b4b3300381f30fc031001d28df12ceddf01227df1037fdf012b7,0x2e0202003003300322191f0110010ab8b005b5b0500aa2e071f0ed22601ef410,0x20fddf01a1f10ec019b709b2e13b3b205b5b0559df0b0075bdf791b91b2e0202,
0x1b1f005b60500aa3e0fd28101ef0234b4b330031b5df30abfdf031001e28df1,0x2022e02289edf02200303003221010010c1f065b05023e020200303003221010,0xf00303003123e05006605022022e0226aedf022fd0030300322101001_0660502,0x30032210100101105023e0202ed0030300322101001_0660506c022022e02e54d,0x30506c2e021e020200303003123e050033050e0775df1e02252e021e02020030,0xe0df011055e020200331e0229b0100150011050e021e02020070300322112e03,0x6051e0a875df1e0203d1f3010221052e0222e08a4df2e030033003101010011c,0x759df0b0095bdf791b91b1e0102df2022e0202003003300322_10011001066006,
0x3b5df308cfdf031001f28df1200edf01327df1008fdf012b702b2e13b3b20660,0x2e020200361f03300322100110010ab8b00110500aa3e03c2e1f0234b4b33003,0xedf01427df1018fdf012b702b2e13b3b20110859df0b00a5bdf791b91b2e0202,0xab8b00110500aa3e09a4df21301ef0234b4b3300381f30fc031001038df1250,0x3b3b20110959df0b00b5bdf791b91b2e02022e0202003003300322191f011001,0xef0234b4b330034b5df309cfdf031001138df12a0edf01a1f10ec012b702b2e1,0x10c1f061050e023e02020030300322101001b1f00160500aa3e0ba4df22301,0x1001066050e023e0202003030032210_1001066050e023e02020030300322101,
0x4616f1f5d80023e0202003030032210_100105b5b050e023e020200303003221,0x300322113e09442c0ab8b05008807b27b26d2df820e870b0b730c221b991b10c,0x2022e0202003304b4b00d1f221b001b100114410ab8b053e02022e0202007007,0xc220463b6f1f5d84da1e0cb20a2e0a0a0030033003aa100110010660066053e0,0xd006d300322113e03b443b0ab8b0500880027b220e86d0b0b6d30c220d990d10,0x11055e022e000f1e0333e0cbcb0d000d10013b443b0ab8b053e02022e0202006,0x37c7c330cbcb100110066050550df2e0a20000f2e0302f02f330cbcb1001100,0x4e0660066052e07b27b220e0700b322f022112f12f11006606054e0a20000f0e,
0xfdf0e010f330033010100110132f05b5b053e02022e020200700322f0072212c,0x11054e0cb29e010f3300330031010011_001132f0660066054e0cbcb2e03c0001,0x20e0307c33022100110066050e07d27d20022e0360df3304b33022100110110,0xcfb05040047b27b226b44352f52f336b221b09142f40862c66beb41e07d27d20,0x162f01100110140f30f11cccc15be020200320f3e0229b00142f009b1882c01,0x660b59df0b00d5bdf791b91b5e022072f0032fdf1e03c0062fdf0e0300330033,0xb4b33003906df3022fdf03100182f121d01467df1012fdf012b702b2e1cccc20,0xce4df5e0330033003101001_10011490df188101cfb0500aa3e072f202fdf0234,
0x22100110188150e0a0a0e022e034b4b33001221001101e154e00e20a1edf4e0,0x8dcdc28288380338dc32212c0998dc99640dcab695d81e0a0a0e020e037c7c33,0x320f00b0b6ac0b22184111cab150fdb16060dbacac693cdf61db608800282dc8,0xe3fdfbb403434033bb1410411492f115b3b0eb448844884ab1c1cabab21c266,0x280df44340334bb37b7b10411bb411680bb1c61eb44004224bbc3fdfbb443cbb,0x42bb40403c60df34b4b33bb41221041147d2df1e10eb4400422044bbbb44bbbb,0xc60f68b0c5d84004a0a0e42bb4437c7c33bb221041141680702df6eb0e4a0a0e,0x9dfdb164c64cdb6088002820c880c0c282887807380c3221901b1b80c60f0462,
0xb4488442828bfbfb8b8b2fb26630b07764cb2f221b841b1fb8b1db006a2f612e,0x5b8d08d5b8d5b40047b0e26b243c6b0a5fdf6b40340336b221041142203b5b1e,0x16b4122086116fb6beb44cccc47b23b0e22d2606070b0b732d221b991b141f8d,0xc2fc2f336b221041141100e1eb440047b20246b6b4426b2443403346b3221041,0x27b221606070b0b731221b991b130e12001902df0b71b9449d29d24426b40403,0xb0db66e2fdb640049d29d24426b443d2fd2f336b22104114086166beb441147b,0x4c1248488b8bdb6db0db66e2fdb648847b27b22fb6670b0b734c221b991b18bd,0x3007700b2f221009b9b0060f1442c0ab8b0506c648847b27b224c6670b0b73,
0x944701df53e00e20203c0057fdf0e03003302210011003d3d053e02022e0202,0x100110010660066053e0221d01e2020fd00ec0e0700730868df00e211e87df1e,0x8fdf0e0530df33003301170df2210011011011053e02022e0202003003300322,0x3e02020021e0ec0e070073008d2df2211f87df1e09441b506c1e02021e021e02,0x211097df2e09442c0ab8b053e02022e0202003003300322_1001100106600660_5,0x2e0202007007300302_00197df2e05034430ab8b053e02022e020200700730032,0x11013b3b15040047b27b226b4470b0b736b2231f1b94eb9ab6beb46c3e0202,0x1e0222b002b10fe9df510044cdf0156e06bfdf0e03c00cbfdf0e030300330101,
0x26e0040df0030033003cbcb10011001188101cfb056e0200ed00fc2e033336df,0xf510054cdf01ca9df519e021e0acfdf0e039d2df34b033001221001101e153e0,0x30032210011001188101cfb058e021e0fc4e033436df1e0229b009b102b00f9d,0x5be02020033536df2e0229b009b100150f5100a2f010ac4c05be02020037c03,0x1050f51ac0506cbe02021e033736df2e0125e0504f9df50b0084cdf020f0ac4c,0x771e0229b9b1e0df9df590085cdf010ac4c052e05c05c020e08c70b0229b999b,0x1ef0e0dd00a201ef0e03030033001101001101e1500cf3df0e042edf8e020200,0xdf00d801ef2e0300330e0113e0501e350e0465df00aa1e030011054e0aa00500,
0xe101cfb056e07001ef1e0332e012b01010501150814df3e0aa006001ef0e0a25,0x565df4d04d0e0a03c80df3010aa1052e0aa4e0b25df2e0300330030110101000,0xb5e0220e0f2f1e0dd00e1f0e0300330033010011_001101ac0df3b113b3b150e0,0x7df126bedf01567df10e8fdf012b702b2e13b3b20660c59df0b0006bdf791b91,0x110140f30f2e1500aa3e0825df2f2f0234b4b33003a06df305dfdf0310016d,0x791b91b5e0220de4df00a001ef1e0325df00b201ef0e0310f033003300110011,0x21ddf17d7df127bedf01667df10f8fdf012b702b2e12120660d59df0b0016bdf,0x140f30f2e1500aa3e0225df29001ef0234b4b33003b06df306dfdf031ad3df00,
0xb91b5e0220ee4df00c001ef1e0025df00c201ef0e03003300330162f01100110,0xdf03100182f121d01767df1009fdf012b702b2e12120660e59df0b0026bdf791,0x3301010011092f0e13b1500aa3e0f15df2b001ef0234b4b33003c06df307df,0x3e02200d001ef0e0e15df00d201ef0e0303
]
def wsa7_12 := unpackWords wsza7_12
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_12 : LevelN true rawTarget 7 dsa7_12 := levelStep_fast (nx := x6) (decHints (toC16 paa7_12) 4735 wsa7_12) conf l6 n6 rfl (by decide +kernel)
def psa7_13 : List Nat := [
33023,33087,33151,33215,33279,5311,6335,8127,33343,9663,33407,19455,33471,33535,6399,
767,33599,33663,33727,70847,4927,70911,70975,5887,28671,33791,71039,71103,6527,1535,
7935,33855,33919,33983,2047,6591,9471,863,263007,895,16767,5119,191,16831,34047,
71167,34111,71231,2175,71295,13567,21567,13055,34175,319,34239,959,2559,71359,71423,
71487,25727,71551,71615,71679,71743,71807,71871,20031,71935,8895,71999,27903,28095,72063,
28735,72127,72191,72255,1023,72319,72383,2751,72447,72511,72575,6271,72639,72703,72767,
4223,72831,72895,72959,7679,73023,34303,34367,7743,73087,34431,73151,34495,8863,991,
8522399,5295,6319,8111,9647,6383,751,5871,6511,1519,7919,264175,4327407,526319,6575,
9455,262991,263023,5103,34341039,4325551,27656367,524463
]
def dsa7_13 := unpackStates psa7_13
def paa7_13 : List Nat := [
0,2,3,1,9,10,4,8,17,13,6,5,29,22,11,60,30,50,12,38,
25,65,15,28,118,96,43,94,77,108,105,62,47,124,44,84,56,3781,4148,49,
2100,67,20,16,1265,203,173,32,177,1049,202,54,74,39,24,40,134,88,34,148,
227,303,140,73,78,184,2605,2627,200,3644,270,192,2654,2659,80,51,171,236,138,4138,
3621,4175,102,274,1272,4164,4168,348,4192,1393,349,3167,240,2582,3185,2583,3206,4215,522,351,
4225,1112,2099,3759,3761,3757,1024,2153,113,259,1025,90,1083,82,330,93,524,361,41,37,
3235,258,2651,3243,79,526,527,528,402,298,245,530,339,112,338,2200,419,3760,1051,2201
]
def wsza7_13 : List Nat := [
0xe08b8b00e001ef0e0d15df00e201ef0e0202002206b1101001101502df141160,0x110144164e05500f001ef0e0c15df00f201ef0e0202002200110100_110144164,0x2201010011015d5d164e055000101ef0e0b15df000301ef0e02020022010100,0x21b24a77a11b149b10446cdf419b4419b43e055001101ef0e01d0041f0e02020,0x20115e0a1adf670006cdf0cb25b1b2600440ad2df433808044a401ef4403b3b4,0x6cdf0115b1b16006d6e051f00330ba4df007301ef1e05f4df00b401ef4e02002,0x9a4df008301ef1e06f4df00d401ef0e0222e030fdb0a00a100110c1adf61002,0x85e0338d1e0bc1e07f4df0061f0e0200220022010011_00110188117d4166e033,
0x8803381d80880880501ef889c3b3b9c281f2ad5c775c181ad1041481f71f9dec,0xe03301d00a1f1e091f001501ef0e09c009c200220113e040f07005c25b1b2600,0x1e164e0cccc01d00b1f0e0780df03501ef00221e050f05c005c1010100112b66,0x15510144161e0bd2dfcc5508d8d0e0925df2e0334501ef032992200110013310,0xc07c01c1fc1f1101014414162e0fb5fbcc8d001d2e0555501ef052dbdb220100,0x9f4df008501ef3e020c0e07c01cb5e074410c447c62e0333e07501ef1e03b20,0x20022002250f0210011001100114_4114410cdbd066e03302a4df009301ef1e,0x22092202001100110103e166e0335e0bc00aeddf00e1f00af4df00d1f007eddf,
0xb44c64e0333e0d601ef0020db2202010011010144162e0355e0c601ef00360df,0xf0cb0144cb60f2d62e0331e04b0e601ef04b2f1ff1f224c20a07160f0cb0144c,0x22002100110140f0114411eb0cdbd067e0a84df00a301ef2e027c3e07b00160,0xd2df0552e03029922001100133101e164e0335e0bc00feddf0e0bf4df2e02002,0x7470f9b740419b75b402f479b41e0fb5fb2e0502dbdb22010015510144161e0c,0x45b338484df40b301ef4807dcf4df45b1701ef47d5b2402245b2241cb07745b7,0x384df40c301ef4804427c03b43b3b4140115b1480f9b140419b1449b404405b4,0x2e164e0330e0bc0e0df4df1e0200202201001101_014811471f06004405b5b448,
0x502dbdb2201001551014415561e012f0552e03022c2992200110013310a91df,0x41b0404241b224170aa41babcb49b10432f4cb22f9bab41b4cb9b41e0fb5fb2e,0x2f4142f9b142b42b9b404401b441b338e74df40d301ef4804ef4df41b3701ef4,0xe301ef480ebff4df42b5701ef4eb2b23b042b42b8c7c4a40a12d1b1149b1045,0x4b02002204b220100114b0110184114eb4b0560df6004401b2d2d1b338c74df4,0x1ef04b272f72f224c2001100110103e163e04b4b0330e0bc0e04b005df0062f0,0x408080119701ef1103b3b1212121a77a12122e14e0df3b0ba71e0353e04b0870,0x44dd9b43e0331e04b0a701ef04b282f82f224c2010011010144144c60011038b,
0x6cdf0cbab5b1bcb600440338080eb4b701ef4eb03b3b422b24a77a11b149b19b,0x74df00f301ef1e0105df00f701ef0e023e08c7c01007b7b00abcb002adf6100d,0x330a2f00bc1e0205df0092f0e0200220022010011_00110188117d4166e03303,0xeaedf01967df1019fdf01fc0b0fc2e14410bbbb0069df3b0056bdf0b7fc7fc5e,0xf0fe4df05801ef0201efd2f002002886df20c2f02e06df208dfdf021001b2f10,0x201103f4e0c2adf670007cdf0cb25b1b2600f2f0e2f0e0b64df01201ef00075d,0x20201013f1100110105e1606d6e0654df002201ef3e0305df002801ef4e02002,0xf6cdf0a61e0f2f2e03558bedf5e0c64df001401ef2e06801ef00223f90f22002,
0xc1e0a64df002401ef2e09801ef3e02020e0dd2dfbf1df11a68df3e022adf6700,0x1ef1e0405df00a801ef0e0200220022010011_001101441144162e0a0f1e0355a,0x20022011b68df4e070f670032f0cb25b1b262e0a0f0e033f2e0330864df00340,0xc2043fa707070f675b4c6006d0e0a0f3e0330a2f00a1f1e0505df00e801ef4e0,0x202201001101018811eb600724df0e004edf00331e04b06901ef04b03b3b024,0xf005401ef0e030290f29022001100133101e164e033053f00bc0e0605df1e020,0x221e07b007b33107b014adf610058cdf01da9df61980df1e03a0df050e0344d,0xdf007401ef2e02db02022010011010144112d63e050e0244df006401ef0e030e,
0xb8b8b1080f6167e053f00b1f2e0223e07b007b101080f610052f0112b67e0144,0x9401ef8e07b7b1e0a4adf670019cdf0180adf2b62e073f2e08b063f03b07b777,0xed2df356e041f2e0200220011001cccc101e1600924df0e014edf4e0234df00,0x201001101014411eb62e0358e0040df200220021001cccc100118810ed9d061e,0x1e0200202200210011_0100118811eb0ed9d064e0332e0bc0e0705df1e0200202,0x600880fd2df31e803b3b82fda77a83f83f1fdec1ed8d0dfec83e0334e0805df,0x24df0e024edf1e0334e0905df7e022002113e0d4adf670069cdf05c200f0cdbd,0x314100e10e2df9b49b400fe0227e010100135adf6100c9cdf0112b0cdbd0600c,
0x20110e02e2df3300700cb600e458b01e2df58080347c3b3b7c22c24cb77cb413,0xf51e030229093e2dfdb0cb00cb0133101000e161e0550b02df51e0307c1c1c7c,0x2dfec80e05504e2df51e0ffddf3e03026c6c2201001013310188161e0550380d,0x5c600e88b8b080806e2df8389c3b3b9c22c2ad5c775c861df1331ad100e15e,0x50f05c005c33101000e161e0552e09b0df0309c1c1c9c20110e07e2df3340f07,0x552e0ae2df0db0df02dbdb22010015510144161e0552e09e2df030229098e2df,0xb2e030093b2ce2df90b0193f93f10133100b0b2e1be2df60e0fb03582edf50fb,0x10133101e161e0552e030091c2d02df90b01a0e0b0f33000b0b717161e08b8,
0xdf50fb552e05029db2292010010155101e161e0552e030edf3e030296c229201,0xf6bc0f6b30210f10f2292c220e0713c6b06b33a01a1a3ca3c6b60e0fb035a2e,0x50ee0df2e03020b909a3f1c1e012a1df033a01a1a3c3c61e08b8b06b512f2e0c,0x1055103e161e0550801df2e080edf3e0302992151df22010011033103e161e05,0xd7100d10d770d0d3b3f0b0d700fb035c2edf50fb552e0502992b21df2201001,0x112013313be0f0e104e13700df9ac3f7745508080372992271a072b0f3372d0f,0x1140e161e0554e0302992201001331_01180e16011455080803120b93b9a3f3b,0x2a17022e3f33a2a101d3f4ea3b3f0ba470df0e035052e08b029922010018b8b1,
0xb100b00b10b0b13310e0b110104f11f3f4e1310bac3faa455080803a01c1ca29,0x26c6c229201001c0f13310180e1de2df60114550155180801e13123b91192c10,0xe133b0ba70e08b5052e0302dbdb2292010016b13310140e1ee2df61e0554e030,0x33a00b0bc5adf61002acdf00ea601148b8b080803103b3b122c2107722133124,0x44161e0554e03026c6c2201001013310188161e0552e03021c90900b011e0e3f,0xc0201100d90df13f3300d0f6700d3f0a61e055052e0302dbdb22010010133101,0x33101880e161e08b8b2e03003b3b02043f06bb0f3370d0f6761e0552e03001c1,0xe161e055052e0302db929220100133101440e161e0554e03026c9292201001,
0x3063f03b007703310e0f6161e0552e03014f214f99092e0331099e0f610004f,0x15d5d1602f3df0e0552e0303e1df01c0e0330086adf67005bcdf0161e08b8b2e,0xec80e0554e03026c6c22010013310188161e055054e030224f24f22010013310,0xc1c02011330096adf67006bcdf05c600e88b8b0883803b3b82fd0778331fdec1,0x15510144161e0552e030fe2df292e03310b6adf61008bcdf0161e0552e03001,0x4473f480808b403b3b42407748b8b149b19b49b400fb0fb552e0502dbdb22010,0xadf6100cbcdf01606d00fb0fb51e05001c1c020115500d6adf6700abcdf0cb60,0xfb0fb51e05026c6c22010015510188160e0fb0fb51e0500f2df2db2e05510f6,
0xb59fdf6b3c54f0b6b54f2e3c44f44f36b34f34f6b269df3b6b6ba6bdf0b2a2a0,0xef6b3210f10f226b6b2116df26badfdf6b21e6b738df3c39cedf6b3cf67df3c6,0xf131e5cdf31e1369df10b1e6bdf0b73d6dfa9511ef7a6b8b8b3e6b3f4df35301,0x38df13acedf0b1077df10b69fdf0b1607df7b0b0d01ef37bf3f0e1cacdf151ad,0xc4e1a20df19750df71553e14f4df36301ef1312c2c2e1216df0b1bdfdf12e0b8,0xdf30bbbb0569df3b0007bdf0b1e21145edf113164f264f2c2c12c10b0b3310e2,0x921e0416df20cdfdf021e0dc03ac03277df0079fdf0e00b00b1e2b1adf20016c,0x36cdf30bbbb0669df1f2df0017bdf97a7a0a14df5551f3e0ca4df3c401ef0329,
0xdf30f0ddfdf030f1001a78dfa3bcedf0a377df1089fdf017b907b1e1d1adf100,0x7b2e18830bbbb0769df3b0027bdf0b7a7a0553e0aa4df3e401ef030992e0516,0x361f0329922002616df20edfdf021001b78df13ccedf01477df1099fdf017b0b,0xf0e00b00b2e20030bbbb0869df3b0047bdf0b1e20550575df0e0afddf007a4df,0x553e091f32501ef0329929c009c716df201efdf021e0dc03ac03577df00b9fd,0xdc03ac03777df00c9fdf0e00b00b2e0c4430bbbb0969df112df0057bdf0b1e0c,0x3b0067bdf74f7a7a0553e03a4df39501ef030c990c1e0c16df0c02efdf00c1e0,0x1965df0d9fdf060ddf17b74f07b2e14430e9df0665dfbb16fdfbb83cdf0a69df,
0xeddf3284f84f22002e16df2b65df03efdf006ddf21001098df13ecedf01877df,0x9df3b5b5b87bdf0b72720550675df0bf3df07601ef0bfddf0e1f0c84df3d1f0b,0xdc73ac5b7a77df75bf9fdf5b7a4f0b5ba4f1e7e2adf75b5b02f35b94f94f5bc6,0xbdf0b2a2a5b553e5b584df32701ef5b3299225b5b2f16df25b4efdf5b275b5b7,0xfab1b0afdf1bab7b0b1b7b1eab22fab1b1b27cdf31bb4fb4f1bd69df3b1b1bb7,0x3e1bf74df34701ef1b329921e1b026df21b5efdf1b2ab1b1babdca3ac1bab77d,0xfdf2b17b0b2b7b1e142f12b2b78cdf32b3d3d2bf69df12b2be7bdf0b7a7a1b55,0xef2b38c998c1e2b126df8c2b6efdf2b8c12b2b1598dfa30dedf2bac77df12b1a,
0x2e1ebeb31e9df03d26fdf3d0079df3b4b4b08bdf0b7a7a2b553e2bd74df36701,0x4b2226df24b7efdf4b214b4b1698df132dedf4b1d77df14b2afdf4b17b0b4b7b,0xb21b11c4f1b01b01e1bf0f1b1bddf0f2f0f1b4b553e4b774df362f4b3299224b,0xb101f101f2b1b1b01b1b00e30d8edf1b1b00f1bc701ef1b00f80802b2b03b3b1,0x3d411feb4c4c2b339edf1e2bd701ef2b2b222b2bc7ddf1e2b7b2ba712b01f2b2,0xf0eeb874df4d4b4deb4b22b3beb2eb4d2100fa7131f21f111febebdd11f14d4d,0xdf30bbbb0279df2f2df0018bdf0bd4f7bd4f7b4b4b3389edf4beb21f31f31f21,0x9efdf08cab00abdc7b3ac07be77dfab04afdf0ab7b0b07b1eab12adfab00e6c,
0x830bbbb0379df3b0028bdf0b7a7a0553e0474df30801ef038c998c1e0326df8c,0x92f0329922002526df20aefdf021001dc13ac01f77df105afdf01fc0b0fc2e18,0xfdf0e00b00bf2adf20037cdf2e20bbbb0479df3b0038bdf0b1e20553e0b54df3,0xe0d64df03801ef00196df00e4f002002626df20cefdf0203fb2f2e0087df006a,0x200222e0113e01e2601e260c14dff4f0475df0c54df07801ef4801ef2bedf0,0x3b0048bdf0b720f720f0f4f3e0553e08801ef0e0e64df000901ef0e0223f90f2,0x6df20defdf021001dc13ac01187df107afdf0120f0b020f2e14430bbbb0579df,0xc4c20c4f00770003adf62600dd60033f55e2f3e0964df3b801ef032992200272,
0xb0088cdf08c13adf674c0600824df0e02cedf1e0331e04b07901ef04b03b3b04,0x4e0c2f1e030f9edf0e0d34df002901ef2e0220028ddf1e005f3e0110044adf63,0xe0334df003901ef6e038ddf1e005f3e0b4adf63b0029cdf0223adf682adf4c06,0x20020023a8df3e0111e025b8233adf674b00ed9d0600a24df0e03cedf1e0e4f2,0x3e0d2f000e306aedf6e0064df2e0200
]
def wsa7_13 := unpackWords wsza7_13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_13 : LevelN true rawTarget 7 dsa7_13 := levelStep_fast (nx := x6) (decHints (toC16 paa7_13) 5205 wsa7_13) conf l6 n6 rfl (by decide +kernel)
def psa7_14 : List Nat := [
1835183,175,5505199,12714159,8519855,15597743,15728815,70385839,10871,10999,10551,12407,12471,10295,6455,
11959,2615,10423,8439,12727,11639,3127,10679,1185399,792183,530039,11703,1212151,12855,1212215,
9527,66847351,787063,8258167,3277431,4063863,262775,4326007,524919,1835639,631,5505655,12714615,8520311,15598199,
70124151,15729271,262759,803127,12919,819255,12983,67240375,8257975,3277239,4063671,262583,4325815,524727,5112247,
439,5505463,12714423,8520119,15598007,70255031,15729079,262567,4087,26609271,525943,525927,759,4919,526327,
524471,1835191,526455,5113975,545847,13047,69992759,1835319,5112119,311,5505335,12714295,8519991,15597879,15728951,
70517047,951,2551,743,526311,524455,1835175,4987,3003,8520763,3518,7806,2302,8254,9342,
13502846,6654,5510270
]
def dsa7_14 := unpackStates psa7_14
def paa7_14 : List Nat := [
0,2,3,1,8,9,5,10,4,13,6,11,12,17,24,34,32,36,20,19,
15,39,35,40,86,21,37,121,103,74,25,108,77,1899,1551,1265,92,141,22,38,
79,43,3987,4057,4148,4164,4168,27,29,4241,124,4097,4169,152,138,1118,30,1341,28,1353,
1692,2208,172,139,93,362,1112,118,212,64,1083,2918,2401,224,44,1661,1997,210,97,209,
66,4102,148,4220,4098,4103,4221,4242,113,4101,1372,67,69,1121,4008,1922,4078,1576,1052,2227,
107,531,275,532,336,533,100,406,534,535,88,130,304,411,101,1989,1652,1335,536,273,
53,18,2000,1665,1666,4162,134,2157,1342,47,2212,1343,1344,2130,2226,4023,537,305,2551,2001,
4166,2158,1355,1696,1356,1357,2133,157,1708,4243,159,1368,3437,1177,2584,2159,2213,2160,1697,1179,
1181,2214,1698,2577,2139,1379,2140,4246,2210,2217,266,239,112,357,109,237,538,539,90
]
def wsza7_14 : List Nat := [
0xdf00334e022f7e020023a8df5e0e4adf820079cdf0243adf82c30df00cb3b080,0x6061e203adf20047cdf309b9b0679df0b0058bdf61e20d24df0e04cedf1e02be,0x2072f77eaedf3e0cd36d0329921e062f2052f021e0b68df438df042f0032f0e0,0xdf028080220cccc2722b02b03200b0b324c23ea8df202061ddf1e2136e230b62,0xdacdf064c4c8081e077072e03005c5c022e0161dff91df0300f5adf82004ac,0x22b2b28081e0770ee0df2e030dc2dc990900b8df1e0b1ddf0013009946adf80b,0x27e1dfc80df22082f3e017002dd5d28081e0770801df4e03027d7d222e01300,0x2e07005c5c02082f0e0700e6adf8200bbcdf028080e0ec0378bedf70ec772e07,
0xf034eedf036c00fc0e06062e255328b8b2879df0b0098bdf61e272f00ec0ec77,0x2df00a8bdf94a4a0773e0915df37301ef0329922002b46df60fefdf061e0a38d,0xc900d091001b38df139eedf01c97dfa09afdf0a1b901b2e155318b8b1979df3f,0x2e155709b9b0a79df0b00b8bdf64a4a0773e0a15df38301ef030990e0f00e0f7,0x1d0729922002c46df200ffdf021001c38df17deedf01d97df10aafdf011b601b,0xf036c00fc0e06062e255358b8b5c79df0b00d8bdf61e2555df077beedf3e08c7,0xe8bdf14a4a0773e0ed32d0329922002c56dff0f01ffdf0f0f1e0d38df03bfed,0x1001e38df192fffedf01fa7dffd0bafdf0fd1b001b2e15592f58b8b5d79df10,
0x6062e0c55309b9b0e79df4f2df00f8bdf61e0c0a2fa2f3e000f03d7e07c000d0,0x3e0f25df39301ef030c990c0c000c01f608d061e0048df03b0fdf036c00fc0e0,0x10dafdf011bb2f01b1e190adf1511fdf5109b9b0f79df0b0009bdfb2f4a4a077,0x3e08c01d002c2fc2f22794df00b6ddf210f203d021001148df1021fdf01eb7df,0x7b1b001b2e1c5531c2b2b1c189df1c0029bdf1ce2fd2fe2fd2f655df0e0f0fdf,0x4a4a0773e0035df0a301ef7e07c000d001c001c548df1c3d1fdf01c11f7b08d0,0xdf1082fdf0120f102d011b601b1e1a0adf1572fdf5112b2b1289df0b0039bdf6,0x52fdf3e08cce4df01d002fdf029922894df00c6ddf2f66df203ffdf021001748,
0x4abfcab413f6ab13f2e403f03f34f2ff2f4489df0babab49bdf64242755df0e0,0x135df3b301efab329922abab2076df2ab4ffdfab24abab4848df4313fdfab46c,0x5f2dfcb1b2e130f30f35f9df1cbcb93cdf1789df0bcbcb69bdf14a4aab773eab,0x23f0b0bcbcb0b7c0bcb0dcb0b1cbcb1948df1383fdfcb10c7df1cbfafdfcb11b,0xf30f1133f33f1989df0bbbbb79bdf64a4acb773ecb335dfcbc301efcbcb0b23f,0xdf2bb6ffdfbb21bbbb1a48df143ff3fdfbb11c7df1bb1bfdfbb11b6bb1b2e130,0xdb9c9cdba89df0b4b4ba9bdf62a2abb53f53f3ebb8cbb1dbbbb29922bbbb2176,0x64b7ffdf4b6db4b4bdbb48dfdb3c4fdf4bdb6ca4bfc4ba1b64b1b2edb63f63f3,
0x94cdf1c89df13b3bd9bdf64a4a4b773e4b435df3d301ef4b3299224b4b2276df,0x13b3b1c48df1355fdf3b13c7dfa3b3bfdf3ba1b63b1b2e140f40f32e9df13b3b,0xf0b6b6b1abdf64a4a3b773e3b635df3e301ef3b3ac99acac3b3bac7c63b0d3b6,0x13c5fdf6b14c7df16b5bfdf6b11b66b1b1e1b0adf140fb5fdf40f312c2c1d89d,0x3f21f021f9c6b773e6b8c31d6b3299226b6b2376df26b9ffdf6b216b6b1d48df,0xb8b50f350f34b8b9c8ba4fdf4b9c63b60b0b6331183f9c8b4b8b9c4b21f9c9c7,0xb03b025fdf3b3b2293f3b03b03b3b337b3ba44a31f3b3b131f031f3b33b8b4b4,0xc260b0b613b12ca44a41f2c2c11da0df41f041f2c3b3b6b4b4b6b501df343f33,
0xbdf6b3f1bb3f1b2c2c336b2b2b6b6b2b2c2ba5fdf6b2c6ba3f2b2c2b6b2c23b2,0xdbe48dfdb3a6fdf0db6c7b0fc07b1b601b2edb553db8b8bdbf89df6f2df002a,0x200233112e0c3fc3f0800773e0835df3f301ef03ac99acac00ac7c600d06db0,0x7fdf016c10fc011b601b2e155309b9b0099df0b003abdf64a4a33032e03ed006,0x33111e0220220800773e08c31d0329922002576df20cffdf021001058df136,0x60f2e155309b9b0199df0b004abdf6460f460fe3f2e031e030300d3f2602002,0xdf33401ef0329922002676df200001ef021001158df1348fdf016c10fc0160f6,0xb50f350f336b8b8b60b0b666b3383f8b8b4451f251f8b8b73f51f8b0773e0935,
0x1e08d0086fdf002204f3e033f3f3e0116f9df80b00a4cdf0ac4bb6bdb808b008,0xdf0e0c8fdf8e0303006614f2e033f3f1e0ef9df80b0095cdf023bb6b38be0303,0xd113c23c5534f3c53e0771e061f0e0145df0024f0e020200266e0111e2800df3,0x73adf820077cdf022dd5d280055033050571f581f571f00b0b52bc6505055d5,0xfc0adfbc800f14df0e019fdf3e033070f002d1e054f006d4e0200260e044f4e,0xe0112ab4b22ce0df4bb6b64f87e0444df009d2e0229e01164adf80b00a8cdf0f,0xdf820089cdf02271f2bb6b284e0335e02d0057fdf0e084f2e0200202600674f5,0xb8b2299df0b005abdf61e20e24df0e029fdf1e0334e094f6e02600674f3e0f4a,
0x20773e0ed32d032992200201f608d061e0a4f0332f03097df6c006062e255328,0xacdf0280225cccc00200e23200b0b324c63fa8df202071ddf1e233114e230b62,0xadf80b00eacdf064c4c81e0774e03005c5c062e0cf1dfe91df330006adf82005,0xf260b4f3e033112ab4b281e0772e030dc2dc990901b8df1e0c1ddf0033119956,0xe03005c5c060b4f003300a6adf82007bcdf0281e0772e028fdf3e03024e1dfe0,0x8b8b2399df0b008abdf61e200ec0ec772e070280f80f262e07711255281e0774,0x6d0329921e0f76df6091f061e044fa4f0197df42f006061e283adf20087cdf32,0xdf90f4a4a00c4f5e000f1e0221e0107b01001801551800024df776afdf3e0cd3,
0x358df1a0fdbfdf016c7df10bffdf011b90f01b2e155a0f12b2b1599df0b00aab,0x222e01337b01001801e1800e4fe4f3e08c01d002d4fd4f220027c200d021001,0xbcfdf017c7df10fffdf011b90f01b2e155312b2b1699df0b00babdf90f4a4ade,0x47b7b0f4f818001800773e0245df07401ef00200220027c200d021001458df13,0x5f2e0ff9df8400a5cdf019f9df8300e4cdf0382e0cc0cc2e093f000b0b337b4,0xe0e45df0015f6e022011010017b01e180800ef3df0e03dfdfde004f1e0337b7b,0x1f5bcd86df5050d7ddf55bcbc22a44a15d7b53c13c5534f3c53c53e07700a1f0,0x48ddf3e0221125f4e093adf840097cdf0fdd0adfdd5d380800550330505bc5b,
0xcdf011bc80800124df0e08dfdf3e0330f64df009d1e0a45df00c1f0e0296df1e,0x4b115baf9df8100f4cdf0187e0b0f003d0e035f9e01b001b107b074adf8100b8,0x5cdf0184e0335e03d00cbfdf0e055f0e06bfdf0045f5e0221001107b007b1ab,0xabdf14a4ace065f00c4f0045f7e0107b007b45adf8100d9cdf011bcbf9df8100,0x6df7c0100175f1352f0111f7b08d07b1b001b2e1553f4f100b4cdf1799df100c,0xc00100e1aa6df1010b8ddf1e122044331337b34e131e1a40773e000f03d7e053,0xe0774e0ba6df1e0f8ddf0022110085fd1f330016adf84006acdf0a8080115ccc,0x7b01ab4b18081e077ee0991e0337b0580df066adf8100facdf00e180ea9df812,
0x95f00991e0337b0c6adf81009bcdf018081e0772e0acfdf5e095f3e022100133,0xf300d4cdf3899df300fabdf2e300ec0ec778e0221001777b015518081e0776e0,0xe058ddf0736df62f2e025f75f0ec7df0091f3e01e3a3adf92adf00a7cdf38f9d,0xadf300b5cdf3999df3000bbdf2e30224df77cefdf3e0074df0a5f3e0396df0,0x3df00dffdf00f45df09d7e014f01f2e0758df0391f0305f11f2e01e3e0adf553,0x100110011b5fad2e184e0e1f1e0925df1e0202020020110101002e18007700ff,0xb110adf119701ef11a99df0b001bbdf64a4ac5f6e0d25df1e020200220020110,0x4df00a6ddf21bd3df0031ddf1f98df1061f015d7df109801ef011b601b2e12b2,
0x5cdf1b99df0b002bbdf64a4a1e0f1fc5f0e25dfc25df02992b96df20a1f0220a,0x201ef01858df1884df0d501ef0f0ddf11b601b2e1551f0adf1184df5b501ef5c,0xf03001ef0c34dfb0f0299210f203d02986df2e5f0f501ef0d5f21001198df104,0x607b2e155101adf15f601ef51c99df0b003bbdf64a4a1e0955df0204df08601e,0x2992c86df206201ef022a94df00e6ddf2100120f102d01958df100701ef017b,0xb5255b215a44a1bdad13c53c1f5f3c1555b3c51e0a55df0e04001ef0a54df70f,0x1e01106f2e0b3adf8400b7cdf0fd2b5fad280055002b2b0adbdbdad1e52500b0,0xc7cdf022dd5d2800324df0e00201ef0070f0e02d4e0505df1e022e0200216f,
0xdf0115b81e0424df0e02201ef0070f3e054f7e0200216f1e026f2e080c3adf82,0xd8cdf011bc82e0b0f0e03d4e046f0036f1e0221e0101b001b1084adf8100c8c,0x20201101001102e15b82e0b0f1e035f0056f0036f7e01b001b108094adf810,0x601b2e12b2b1155a0fe99df0b005bbdf64a4a5e0b55df3e08a4df1e0e1f00202,0x8c001d002992496df2015f0220021001a98df1024f01a58df1a0fd801ef011b,0x8002b2b01e2ba3f1e2b00b0b2b24b2b2a44a14b12b02f102f2b2b115b02f2b5e,0x3301ef7e084f00905df3e02002021166f4e005adf840099cdf064f2ab4b225b,0xf64a4a9e055f1e02276f8e010011055adf8100e9cdf011ab4b115b800f24df0e,
0x120f102d0196f10e801ef011b601b2e12b2b186f15b701ef51f99df0b006bbd,0x5e191adf1e10b6a41e0f1f0e0e1f0805df8c0299210f203d02246f00f6ddf210,0x7acdf0a25b80112b02b0065df1505e001ef10113300b0b124c21120442211212,0xcdf01e15b84e0165df1e0f001ef1e03305c5c02002110085fd1f1e026adf8400,0x1101012b2b11bd84e0265df1e00101ef1e033dc2dc996e010109976adf81000b,0xf220021001101015511bd84e0a201ef3e0a6f1e01101ef1e03327d7d22002100,0xbbdf61e25e0a6f1e07727d7d220021001101012b2b115b86e0f1f3e077280f80,0xf21e066f20f0b6f006d0e06061e215adf200a9cdf221adf2581f521a9df0b009,
0x4a4a0034df000401ef0d55df0e061f094fed029925a6df009d002c94df0007dd,0xd00d58df10c1f011b001b1e165adf100f9cdf131adf15b1f512a9df100abbdf1,0x5ddfa1bdf1e0e55df0e0a1f065f00f2e076f10f0056f0017ddf01001ba8df009,0xdff1adf084dfc501efa6cdf3a9dfc29df0a5dfccddfbbbdfb2bdfaf8df1d6dfd,0x8df684df5901efe501ef01ddf307dfba5dffdddf00ddf85adf7d3df4601ef0ac,0x6df1e3df6601ef88ddfd96dfe5f1601efd5fca8dfcd3df5601ef41ddf398df29,0xf15b5b39cdf1f5f86f14a9df0b5b5bebbdf64a4a1a4df304df9601efa501ef8a,0x5b674df0b0bb7ddf5b15b5b11a8df15b81f5b1798dfa4c6f4a1b65b1b1e1c4ad,
0xbbdf61e21e5b974df0e5b8701ef5b874df0e5b7701ef5b2992e96df25bb1f5b2,0xd011ddf006f96f006062e22b2b2f3adfd3adfa2adf20c6f0d7cdf26a9df0b00f,0x64dfcd006d01801ef02992f96df20c1f020544df0008ddf2e0e6f7a8dfd6f006,0x1ef0e7cdf27a9df0b000cbdf61e21e0174df0524df005801ef6801ef2801ef00,0xf2e0e6f8a8dfd6f026fb6f006061e225adf200b9cdf204adfe3adfb2adf20790,0x4df0624df007801ef8801ef4801ef022fcd029926a6df00a5f0e0644df0018dd,0x6eb17f2e407f07f3ebf6ff6febed9df0bebeb8cbdf642420134df00f801ef027,0xebeb23a5df2ebdb01efeb24ebeb4068df439b01efeb4687df4ebbb01efeb417f,
0xf0e155309b9b03d9df0b00a2cdf6427f427feb773eebd05df3eb01efeb329922,0x95df20dc01ef021001168df139c01ef01787df10bc01ef01060695adf117c01e,0x33001b98eb1bcdf064c4c800773e0e05df3ec01ef0324e3df995c01ef220021,0xb2e155109b9b0609df0b008fbdf647b47b0030dc66c01ef90dc99090e0d1ddf0,0x20af01ef02b36df20df01ef021001278df109f01ef01497df10cf01ef011b601,0xd0f37f00c0f6fb4dfb4d5e0275df0315df0ff01efef01efbf01ef002992b86df,0x4dfb00fb478dffb32111ef0fb697dffb04111ef0fb47f6047f2efb55309b9b0,0xef0d0f0b00c0f64a4a0773e0415df36111ef034d994d4d004de36df4d05111ef,
0xef021001578df132211ef01797df103211ef011b601b2e15530865df9b9b7111,0x155109b9b0d0f0b00c0f14a4a0773e0515df36211ef0329922002346df204211,0x22002746df203311ef021001678df112f0311ef01897df102311ef011b001b2e,0x1b001b2e155309b9b0d0f0b00c0f14a4a057f57f3e0615df12f4311ef012f200,0x311ef0320022002846df20e311ef021001778df13c311ef01997df10d311ef01,0x511ef133ca7df0e13511ef0e1717df1227511ef122bd6df10010773e0715df3f,0xa97df104511ef0167f6067f2442e3f131d3f220e1800e1d1f331011e88df1331,0x12946df215511ef122e155309b9b0cb6df0b009411ef61001878df132511ef01,
0xc24140511ef141414130b677f44224334277fa1773e1815df36511ef13299221,4686941780772
]
def wsa7_14 := unpackWords wsza7_14
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa7_14 : LevelN true rawTarget 7 dsa7_14 := levelStep_fast (nx := x6) (decHints (toC16 paa7_14) 5071 wsa7_14) conf l6 n6 rfl (by decide +kernel)
def d7 := (((dsa7_0 ++ (dsa7_1 ++ dsa7_2)) ++ ((dsa7_3 ++ dsa7_4) ++ (dsa7_5 ++ dsa7_6))) ++ (((dsa7_7 ++ dsa7_8) ++ (dsa7_9 ++ dsa7_10)) ++ ((dsa7_11 ++ dsa7_12) ++ (dsa7_13 ++ dsa7_14))))
theorem l7 : LevelN true rawTarget 7 d7 := (LevelN_append (LevelN_append (LevelN_append lsa7_0 (LevelN_append lsa7_1 lsa7_2)) (LevelN_append (LevelN_append lsa7_3 lsa7_4) (LevelN_append lsa7_5 lsa7_6))) (LevelN_append (LevelN_append (LevelN_append lsa7_7 lsa7_8) (LevelN_append lsa7_9 lsa7_10)) (LevelN_append (LevelN_append lsa7_11 lsa7_12) (LevelN_append lsa7_13 lsa7_14))))
def x7 := toC16 d7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem n7 : 1900 = d7.length := by decide +kernel
def psa8_0 : List Nat := [
4415,3071,3263,6079,4607,7423,6143,2111,703,695,1919,6207,7487,8639,4159,
6719,6783,3647,511,503,2879,4671,4735,1279,575,567,383,367,6847,2943,
255,254,5631,1215,3711,3327,127,126,5183,3775,5695,4799,7551,7615,2431,
5247,8703,1983,4479,7999,1087,8767,6911,5759,639,447,1663,2047,191,2175,
319,2751,6271,4223,7679,7743,175,631,439,311
]
def dsa8_0 := unpackStates psa8_0
def paa8_0 : List Nat := [
0,2,3,1,8,6,9,5,15,12,10,13,11,117,112,20,17,19,1020,1022,
1042,1049,1069,1073,1094,1097,1118,1120,1184,28,44,1186,1203,1206,1225,1229,1290,1294,1303,1312,
1336,1331,1380,47,56,1383,1398,1403,1417,1421,49,1442,1435,1459,1453,1490,1496,1513,1523,1599,
1567,1583,1600,1630,1621,1652,1645,1680,1689,1717,1708,1784,1751,1768,1785,1858,1821,1840,1859,1876,
1870,1916,1901,1959,1933,1934,1935,2000,1994,2027,2016,2050,2042,38,1004,993,1006,988,1007,984,
1008,979,999,1028,989,1029,985,1030,980,1001,994,1057,986,1058,981,1002,996,991,1085,983,
1003,998,992,987,1170,1151,1172,1143,1174,1135,1175,1164,1192,1144,1194,1137,1195,1166,1153,1214,
1139,1215,1168,1157,1147,1240,1160,1149,1169,1162,1150,1141,1368,1354,1370,1346,1371,1372,1363,1389,
1348,1390,1391,1365,1356,1409,1410,1366,1359,1350,1427,1367,1361,1352,1479,1465,1481,1482,1483,1474,
1502,1503,1504,1476,1469,1530,1532,1470,1477,1472,1613,1478,1473,1669,1671,1673,1674,1662,1698,1700,
1701,1664,1726,1728,1666,1797,1667,1894,1895,1896,1897,1923,1925,1927,1991,1992,2012,2088,2089,2090,
2091,2113,2115,2117,2183,2184,2207,2286,2287,2288,2306,2307,2325,2535,2619,2686,2730,2414,2415,2432,
2628,2692,2734,2629,2839,2693,2735,2536,2698,2738,2699,2739,2700,2740,2742,2862,2743,2863,2744,2745,
2233,2725,1027,1011,1018,1014,1019
]
def wsza8_0 : List Nat := [
0xf182f1c0adf172f10a9df1b62f75a9df1b52f7639df442f5b39df432f59cf7b1,0xdf131fcf31e1ecf1b71bdcf74ccf5bcf45acf8b125adf1a2f375adf192f370ad,0x1104df1212215f3df13ff3df214f3df12004df2197399f3df8f3df18b17b17f3,0x7829df9b03c8df2b2f2cc8df232f21aa3e11f3df3204df1320b0b221122f3df2,0x3f360adf50adf414df0f2f0bdadfd0adfc14df0e2f0f99df0d2f76a9df0c2f,0x880f04df1b00114df71e29aadfab015adf05adf614df013f3dbadf85adfa14df,0xfd04df0ab09b0c04df03b14df03b04df00d14df0e0707014df22814df0e26630,0x4dfaa514df3e0904df3f14df032704df0b0b314df22002a04df20e14df02e04d,
0xadf434df043f0599dfbb0539df033f5c39df0c2f52c8df123f1dc8df152f1080,0xdfe4adff24df073f3ebadf95adf234df063f340adf30adfe24df053f0cdadfe0,0x10534df01724df90b834df092e16630880a24df100b24df0b4545daadfcb0f4a,0x524df0cb0bbb2e0424df0b0634df00b1704df00c24df1924df13334df01824df,0x439df093f1d39df0e2f11c8df183f0ec8df172f00aa3e0324df3734df03624df,0xfc4adf744df0c3f3fbadfa5adfa44df0b3f3af9dfdb0e99df0a3f27a9df043f2,0x4df01244df10c44df0197092e16630880444df1b00544df745451badfeb0d4ad,0xff34df0eb0db00e34df3e44df0320b0b22002144df20d44df021001344df13b4,
0xf0f3f28a9df063f2339df0e3f1e39df003f10c8df1d3f0fc8df192f00aa0044d,0x45455badf0c064adffb020adf10adfd54df004f0ddadff0adf264df0b3f0d99d,0xc54df1954df1a164df01854df10364df0197092e166a0880a54df1b00b54df7,0x1654df554df00cafb3e0454dfa564df0a20b0b22002754df20464df021804df0,0x601adf654f6f89df1b44f3c9a9df1b34f3c129df424f2cf39df414f2c0a8df1c,0xc362b2b6c94df1b66f94df74545d6adf6a2f6d8adf674f657adf4c65f9df664f,0xf265a4df621661b94df133a4df61a94df164a4df6197691e1e94dfd94df14c61,0xf3c619df5c0ea8df284f60d8df214f66aa3e6894df36a4df6320b0b22662994d,
0xdf6c04f9df3f9df4b4df0c4f0edadf11adf7b4df0b4f0e89df0a4f3caa9df094,0xdf0e07072e266308801b4df1b002b4df71e286adf013f0e8adf0d4f04dadfd7a,0xdf3ab4df0320b0b22002da4df209b4df021e00b4dffa4df06c05c3ea4df008b4,0x5f0189df7c0029df0f4f2c049df094f2cda8df1e4f61d8df134f60aa3e0ca4,0x536adf073f0f8adf025f038adf8c02f9df1f9dfac4df015f0fdadf21adffc4df,0x10016c4df10cc4df015c4df100d4df0190092e166108807c4df1008c4df1454,0xf6e01c4df00c4df03d4df2d4dfec4df3e04c4df3c4df08c07c02c4df001d4df0,0x9df9c0d89df055f2ba9df005f2f19df045f1149df0b4f1ca8df135f02d8df154,
0xdf8f05df87f4df0ee4df1b005f4df74545e5adf0c3f009adf065f098adfac09e,0xdf210018e4df13d05df017e4df1bd4df0015df0df4df197092e16630f4df0ad4,0xd15df0b05df0ed4dfdd4df0ccbcac09c320b0b220022e4df2cd4df0115df0305,0xff4df75f384df249df105df9a4df9f4dff84dfbf4df594df0aa0fd4df0e34df0,0xdf3f4df315df6d3df915df7d4df72bdfccbc505df85f974dfca9df705dfdb4df,0xf1f4df894df415df8f4dffe4dfde4df0e4df805df6f4df4f4dfce4df5e4df205,0x9e4dfca4dff15df515dfef4df6e4df1e4df905dfcf4df2f4df1f3dfa15dfaf4d,0xe4df324dfc15df605df3e4df0c4df615df405dfbe4df904dfb15df005dfae4df,
0x4f1aa8df9a8df235df195f073bdf4d8dfd35df174f09d4df454dfe15df215df4,0xbadfdc0fe9df0c5f041adf065f0b89df0b5f2ea9df025f2d19df0a5f1449df0d,0x535df01e25df10935df0197092e16610880035df1b00135df7454564adfec05,0xdf0c35dfb35df735df0020b0b2d25df20635df02c25df20a35df021001f25df1,0xbf5f1d119df4e5f0d549df4d5f0d988dffc1654df554df0dc0ec2e0b25df09d4,0xadf882f819adf826f842adf864f3b5adf816f303adf2d8c79df1b06f1dfa9df1,0xe55df18865df8197892e12b2b3265df165df12d8fc1065df1b88365df7454562,0xf5b8aa3e8ad4df3a65df8320b0b22882d55df28965df821881f55df13665df81,
0xf3bfadf93adf4d0b79df056f1d0b9df046f1d409df3d0798df236f5b5d8df2d5,0xdf71e202adf0f2f029adf076f0e1adfd1adf775df0c4f30cadfc5adf975df066,0xdf021e0375df03a75df03275df175df04d03d007072e26630880475df1b00575,0x46f0d698df086f86d8df0f5f80aa3e0bd4df3d75df0320b0b22002075df20c75,0xb6f071adf015f7dd5adf0a6f7df0bdf24adf6d0079df5d0019df096f0d649df0,0x1585df10c85df0190092e16630880785df100885df1454591adf053f039adf0,0x8df616f6b0aa3e0cd4df3e85df035e0485df385df06d05d01001685df13b85df,0xbdf98adf8d0879df0e6f23b9df0a6f2d09df0d6f1849df066f1398df6c6f6b8d,
0xdf16e95df610880795df1b00995df7454531adf004f049adf0f6f09e9df9d072,0xa95df2495df201a5df021001695df10f95df01595df100a5df0197091e1895,0xdf107f6bad8df126f6bb25df0e0c95df2e0ed4dfdd4df08d09d020b0b221c4df,0xf5adfaf6f7d1badfad0679df0b27f25b9df0bb6f2b09df017f1a49df076f1198,0x5df100b5df0197092e16630880ba5df1b00ca5df74545af9dfbd00f9dfac5f7d,0xad0bd00fd4df32b5df0320b0b220028a5df201b5df021001aa5df13fa5df019a,0xf057f01d9dfdd0009df3b47f1b49df3b37f1a68df948dfcd10aa0044dff34df0,0xdd0cd745455c9df062f059adf077f03c9df044f306adf067f31c9df006f051ad,
0x1fc5df134d5df01ec5df105d5df01dc5df979d5df092e166308801d5df0d5df1,0x83bdfbd8df4f5df737f00aa3e00e4df37d5df0300b0b2e0cc5df706d5df07100,0x5df056f00eadf61adffe5df097f01e9dffd01f8dfed0388df288df8e5df787f0,0xf069adf0b7f0cb9dfbb9dfbe5df0a4f31cadf16adfde5df0a7f38b9df7b9dfae,0x4e5df000f5df003e5df2e5df0fd0ed3e766308806e5df3007e5df2e7eb9df0d2,0xf157f00aa3e01e4df32f5df0300b0b2e01e5df701f5df071e05e5df03ee5df03,0x24adf00f0ef8df0d7f1e49df097f1088dff78df216df1c7f093bdfed8df146d,0xf0a3f079adf0f7f02b9df1b9df226df055f32cadf26adfb26df0e7f3079df10f,
0xa16df197092e1663a06df0d55df8d26df8416df0806df1b00f06df745454b9d,0x2002485df385df030f00f20f010f21001206df13c26df01106df1075df0e26df,0xf8c5df0aa08a5df0144df0b36df0926df0495df02e4df3536df0826df320b0b2,0xff0bdf30f20f916df08fab5dff49dfd16dfdd5df316df116df3c5df246df716d,0xdf526dfed3df736dfbf5df426df326df85fa74df03bdfb1bdfd36df136df9f5d,0xf994df236df516df906df706dfcc5df626df016dfe06df606dfff5dfe16dfd06,0xda4dfe36df336dfb16df006df1e5df726df816dfc06df2f3df836df616dfb06d,0x24dfa36df126dfdf5df2c4df436df026df506dfa04df936dfc16df406df306df,
0x8dfc78df356df118f0a3bdf0e8dff56df167f0c25df754dfc36df036dfef5df4,0x9df456df0e6f01eadf81adfa56df0e7f038adf40f0cf8df028f1159df0a7f1d7,0x6df610880056df1b00256df14545da9df0f3f089adf038f0189df50f0a79df97,0xf2df5df20c56df021001f46df10956df01e46df10b56df0190091e1156df1685,0xe8df576df177f0d25df0e0656df3e03e4df0d56df0020024c4df3c4df040f050,0x1adf0f7f0daadf60f0af8df058f1359df0b7f1a78df978dfc66df148f0b3bdf2,0x30880966df1b00b66df14545599df70f0c89df0b5f346adf038f3779df027f0a,0xdf20276df021001866df13076df01766df10176df019009a66df11f66df0e166,
0x2969df90f2f28df80f50aa3e04e4df3376df03624df524df060f070f22002ef5,0x598f5859df524f356adf588f3659df5e5f5b1adf578f5459df547f26b9df568f,0xb71b196df7e86dfd86df290f280f5a59dfb59df296df542f5abadf99adf496df,0x6df52e2c86df53596df25b86df52696df2597395ccf5a96df0e53531e5f86df1,0xdfa0f0e38df9a8f95e8df968f95aa3e55e4df3896df5320b0b22552ff5df2579,0xf066adf0c8f0d49dfc49dfda6df096f02eadfc1adf0b6df0b8f01f8dfb0f01e9,0x8a6df9dc5df00ba6dfaa6df9a6df93b93b9259df033f0a9adf0d8f0059df0f4,0xb6df3e07a6df93fa6df096a6df4b01b6df04b3e5df2e5df0a0f0b0f3e9663088,
0xf0c38df1e8f08e8df178f00aa3e06e4df33b6df030724df04b6df3e0006df002,0xadf009f0749df045f376adf0f8f3409dfd0f0ff8df0d7f29b9df0b8f293adfc0,0x4b2e16639c6df0e55df87e6df81d6df07c6df1b00fc6df74545949df093f0b9,0x585df09e6df0dd6df210011c6df136e6df01275df175df0f0fc0fe0f0d0f14b7,0x9a5df0244df05f6df04e6df0595df07e4df3fe6df03e6df320b0b22002106df2,0xf6d6df08fbb5dfab9df0e6df1a6dfbfadff0fe0fdc6dff76df4d6df686df0aa0,0xdfb86dfcd6dfcc6dfbd6df3e3df1f6dffb6dfad6df75f484dfc1bdfbe6dfcb6d,0xf2f6df3d6dfac6dfa94dfce6df2d6df8c6df6c6dfec5df1e6df0d6dfec6df5c6,
0x9d6df3c6df2c6dfea4df7f6dfde6df8d6df6a6df4e5df2e6df5d6dfbc6df4f3d,0xf6dfae6df766df824df4f6dffd6dfe46df5c4dfee6dfed6df4c6dfb04df3f6df,0xf8f0df8df028f2db9df0c8f2d7adf01f0a38df119f1be8df188f1e25df854df6,0x49df0e3f0c9adf029f0619df11f0f09dfe09dfb17df0d6f03eadff1adfa37df0,0x10c37df0197091e1c07df1b94df6f27df6417df10880907df1b00117df745453,0x4df0137df0227df2306df20e37df0210010b4dffa4df031f01f21f011f12c6df,0x7df2e0695df0ae4df9e4df8e4df0147df047df237df0727df020b0b2f46df26c,0x5df427df3a6df4dadf31f21ff07df186df617df886dff25df0954df0937df0d2,
0xdfe07dff17df5e3df437df407dfc17dfa17dfe45dfb37df927dfdb6df817dffb,0xfb07dff55dfa27df317dfa07df807dffc5df527df217df017df707dfc86df027,0x1c6df375dfd37dfb27df917df7a6df5e5df627df717dfd07df5f3df537df517d,0x37df327df406df206df685dff37dfc27df127df607dfc04df637dfe17df3c6df,0xd8f29aadf41f0838df139f1de8df198f1aa5df344df837df827df866df924df7,0xdf51f0e19dfaa5f096adfa29f0c09df017f012adf009f0bf8df0b58f2fb9df0b,0x607df13057df014c6df10157df0107072e16630880c47df1b00d47df74242829,0xf40aa3e0be4df3357df0320b0b22002506df20257df02e04dfd04df041f051f1,
0x7df459f44e8df3e8df177df487f243bdf0c9dfb77df449f2f28df71f2969df61,0xdf377df484f33cadfa6adf577df469f37e8df6e8df277df436f44eadf22adf77,0x4a67df1b71be67df7e86dfd86df261f471f2ce8df4b2f4d9adf479f4ae8df9e8,0x707df43677df245c6df42877df243b733bc67df0e4077df4b67df434f67df31e,0xdf1b49f11d9df81f14aa3e4ce4df3a77df4320b0b22442606df24977df424224,0x1dd8dfcd8df397df186f15eadf32adf697df189f1948df91f1f38df1ba8f1559,0x1a67df4f86df53a7df4b87df51e8df123f1e9adf1a9f1fd8df1e4f1b6adf199f,0xdf31b7df1197df3887df1065df1ca7df1097df11d5df0d5df181f1bb1fa1f91f,
0x7df13597df1b16c6df11b797df1b19339a87df1ecf17b7df1297df1987df1c94,0xa7df567df1aa3e1de4df3997df131b111b1b111b706df1b1897df11b11b1b180,0xdf0b7df487dfb97dfa97df455dfdb7dfba7df287dfa68dfb1fa1fc87dfd76df2,0xfeb7dfda7dff97df8a6df6e5df8a7dfe97dfd97df8e3df6b7df687dfc97dfd84,0xc47dff04df8b7df1a7dfa07df907df1b4dfcb7df2b7df0a7df8c6df7c6df475d,0x24df9b7df6a7df056df7c4df3b7df5a7df906df806df785dffb7dfea7df4a7df,0x7dffa7dfba5df444dfab7dfaa7df795dffe4dfee4df0c7df4b7df9a7df966dfa,0x1f0188df0c7f22c9df089f2d38df0e8f1759df059f103adfc1f1035dfa54dfbb,
0x87df1b009c7df745459d8df083f0f9adf0c9f07d8df035f3c6adf0b9f3988dfd,0x21001b07df13cc7df019c6df10dc7df0197092e1663265df165df1c1f1d1f08,0x19f1959df269f157adfe1f10aa3e00f4df3fc7df0320b0b22002a06df20ec7df,0x8df498dffd7df1c6f16eadf52adf6e7df1b9f1e78df118f24c9df199f2b38df2,0x2e1987df1b71bed7df7b67df454dd7df53d8df1d3f10aadf1d9f10a8dff1f159,0xf123e7df21ac6df127e7df21971e7df917f3df1ce7df11e94dfd94df1e1f1f1f,0xf4df1ae7df9e7df5e7df1120b0b2156df214e7df12b06df218e7df121221c07d,0xf1c9f1b78df0b48f26c9df0ba9f2938df239f1c59df279f1acf02f6e1895df11,
0x71b9f7df7c67df4548f7df59cf12f1ba8dfa95f1e6adfad9f1298df107f172ad,0x7df13ef7df21bc6df12ff7df2197399f3df8f3df102f112f113131e1a87df1b,0xe12f4df3108df13a66df20bdf7df0b22112c06df21008df121014df22bf7df1d,0xf57eadf82adf238df5f9f5f18df537f77c9df5e9f7477df71f2396df80f51aa3,0xf51af5528df428df328df514f34cadff6adf038df50af3228df128df028df5d5,0x7df535d28df31e5b87df1b71bc28df771f280f5738df638df2628df532f51aad,0xd06df25438df52e2e07df53138df25cc6df52338df2597398f7df0e5e28df5dd,0x7df91f1187df768f5f59df7e9f53d5dfcd15aa3e53f4df3538df5320b0b22552,
0xf35cadf07adfb48df13af3418df318df018df1f5f18eadf92adfd48df12af149,0xc28df5d18dfe18dfa18df152f1bbadf2aadfa48df14af1918df818df518df134,0x7df1365df1168df1648df1b1fa1f91f1cd7c58df158df1e67df4196df5858df4,0x719a6df97258df399f7df1dcf1c68df1848df1ed7df1f94df3668df1748df39c,0xf4df3058df1310b0b2e1e06df71f48df171771017df13c48df71ec6df17e48df,0xf118df955df478df068df048df5b7dfb1fa1f087df486df758df728df1aa3e14,0xb18dfc18dfde3df178dfb68df448df718df618df394df278df568df248df218d,0x58df0d6dffc6df575df578df268df458dfba6dfaa6df7e5df878dfd58df358df,
0x5df678df368df958dfd47df114dfd68df658df217df117df2b4df378df768df5,0xdf968dfe58dfb66dfb24dfe68dfb58df256df8c4df868dfa58df016dff06df88,0x5dffc1135dfb54df078df468dfca5df544dff68dff58df995df6f4df5f4df778,0xadfa88df05af3bc7dfd1f03c7df057f2ac9df02af2f77df078f1269df0f9f156,0x7df1b00648df74545f08df072f03aadf06af0e08dfd08dfc08df054f36cadf17,0x21001317df13b88df011d6df10d88df0197092e1663d1f0fc1098dfc88df109,0x288f1569df20af11a4df1c10aa3e07f4df3f88df0320b0b22002416df20e88df,0xd7df3d7df2d7df116f19eadfc2adf3a8df15af12c7df167f2dc9df13af2e77df,
0xf2e1197df1b71b748df7f67df454d28df5b08df192f14aadf17af12e7dff1f14,0x1221417df132a8df212d6df124a8df2197391fcf18a8df11f1f11c37a8df1a8d,0x8f1869df21af1df3df7b11aa3e18f4df36a8df1320b0b22112516df215a8df12,0xdf174f347adf17af31d7df126f1f2adf16af11c7df177f20d9df14af2d77df29,0x17b1fb8dfab8df113131e1297df1b71b848df7077df454e28df5cf7df12f1de7,0x320b0b22112616df21db8df121221517df13bb8df213d6df12cb8df21973912f,0x630880e97df900358df73b93b949f90a6df9e59df9e9f91aa3e1af4df3eb8df1,0xaf3067dff57dfe57df046f0deadf23adf4f8df08af0ea6dfb0f0ce5dfed02e96,
0xf8f8df0467df0c2f06aadf0aaf0367df267df167df094f3acadf67adf2f8df09,0xb0b2e0816df706f8df071e0717df933f8df095d6df4b05f8df04bb0f9ed79f8d,0x880f97df1b00458df7454559f0f96df1169df1f9f00aa3e0cf4df37f8df0300,0xf77adf509df0baf30f6df5e6dfd0f0ab6df097f28d9df08af2875df3d02e1663,0x3d0a09df709df04b704bd57df0e2f07aadf0caf0c57dfb57dfa57df0b4f3bcad,0xaa3e0df4df3909df0320b0b22002a16df20809df021001917df13609df01d0f1,0xf09af25b4df5c02e166308800a7df1b00558df7454569f0e96df1469df10af00,0xfe27df11f0ff6dfef6dfdf6df066f0feadf53adf819df0baf09b6df0a7f2bd9d,
0x100111f15c3c19df719df08d6df10919df019709957df003f08aadf0daf0337d,0x1d3bdfc3bdf769df11af00aa3e0ef4df3b19df0320b0b22002b16df20a19df02,0xf9b0bf7df11929df0e166308801a7df1b00658df7424279f0d96dfc96dfb96df,0x1fadf83adfd29df0caf08b6df7b6df6b6df0b7f253bdf0e9df139df0aaf2714d,0x51f0647df547df447df0d4f3ecadfc7adfb29df0daf3cf6dfbf6dfaf6df076f0,0x20f29df0251f19b0239dfa29df0e17df13c29df019d6df10e29df010707f47df,0x38df638df20c54dfaa729df3e0005df3039df032c24df0b0b629df22002c16df,0x3b90f396df24bcf4e3bdf0e43431e43a7df1b71b858df761f477df461f490f27,
0x69df4a8f1b8f5df7eaf1bd59df74224027df43a69df24cd6df42b69df243b73,0xf24c69df4239f4024df41bf4669df419f4cb4df30bf4369df3e8f4085df4faf4,0x958df789f0cd5df89c9df82af045454aa3e4205df3d69df4320b0b22442e16d,0x13179df01dd6df10279df019709b8f17f5df07d9df08af3e166308804a7df1b0,0x3f0baadf03bf0b76df005f3f7adf02bf3636dfa26df10f0a85df5d01001127df,0xf63af145450aa3e0305df3479df0320b0b2200210f25d0579df379df0c76df04,0x19009c8f16f5df0ad9df09af3e166108805a7df1b00a58df199f1bd5df6cc9d,0xf0a6f040bdfe3adf689df02bf0bc4df7c01001227df10289df01ed6df10589df,
0xf389df0026df20789df02a76df063f0caadf04bf0756df50f0846df746df646d,0xdf1fc9df14af145455e0a95df0405df0989df889df489df00200250f27c0a89d,0x10899df019009d8f15f5df0fd9df0aaf3e166308806a7df1b00b58df1a9f1ad5,0x6f060bdf14adf999df03bf0034dfbb01314df00629df1327df13799df01fd6df,0x2002126df20a99df02e66df70f0066df025f028adf04bf0546df446df346df0b,0x7df181f1bdd0c58df158df145450aa3e0605df3b99df0370f2bb0c99df699df0,0xd9df011e6df103d9df01bb6df987f4eaf4109df990092e166308805b7df81f49,0x195df05bf08c9df01b001b1b001b626df1b04d9df01bdd3d5df01001527df132,
0x3e0805df35d9df0348f0934df07bf0ec9df018f22f5d4df06bf22fbc9df0c7f0,0x4c7df347f0eaf0688df588df488df38a7df39d5df00878dfd58df258df2e30aa,0x6df003e9df00a0fea6df0a0f0fd09f8df8f8df01e31e7df66308806c7df5c7df,0xdf06d9df00834df063bdf3e0726df004e9df00fdce5df2e0627df032e9df032e,0xdd9dfed9dfcd9df028f06d4df0abf09d9df008fd7fcb5df0295df09bf8bf5e9,0xaf09a7df1b00e58df745450aa3e0905df36e9df0358f0b34dfc34dfa34df0bbf,0xdf10ce9df01f8f1f75df043adf0baf197092e16630880b9f0c65df2bb2adf2b5,0xb0b22002826df20de9df02e7f2095df0d3adf02bf21001727df13ae9df013e6,
0xaa2e09d09c3ee9dfbe9df08b5df0b3f00badf0cbf0d95df9d0815dfc05df9c02,0x73adf0caf197092e16630880c9f0b65df1e2adf16af0aa7df1b00f58df745450,0x2f7f2f85df004adf03bf21001827df13cf9df014e6df10df9df0109f1e75df0,0xf9df03ea5dfbd03a5df065f388adf0cbf3844dfdb020b0b22002926df20ef9df,0xf12d8098dfc88df1ca7df1b88168df745450aa0bd0db000adfbf9df00b05df3f,0x13adf81007df536f4faf4219df57e6df18aeadf8197892e12b2b3c1fbc7df1c1,0xd565df820b0b22882946df786f1b5bf1bd79df7d26df28beadf821881a27df13,0x7f8f44df8ebf8d2adf8c6fd50df425df3dbfd50dfa2adf32e8f05df3ceadf832,
0x2e5f6bfaf6b898df2dc7df0865df8aeadf8d88df0da7df1b00268df71e28aa80,0xe0b27df03a3adf03c0f5e6df0f0fc0fe0f04d0a09df709df007072e26635d7df,0x34d875df020b0b22002a46df796f08bf0e79df7e26df2c85df03fadf0279df21,0x525df3fbf033adf30b5df0c44df0ffadf0df9df00a5df0015df39fadf0ce9df,0x965df8beadf8e88df0ea7df100368df145450aa017f0054df00cf063adf0d6f,0xdf0809df190092e1663ad7df9d7df7d7df106f05bf0d98dfc98dfa98df1ec7df,0x9df379df01001c27df1334adf01107df4b56f08bf0319df4b9e6df1c75df03fa,0xef9df01a5df0115df3d0bdf0de9df36da85df6e000fa26df030f00f20f06d057,
0x450aa027f0254df02cf0f3adf0e6f0825df01cf0c3adf01b5df0d44df031bdf0,0xe6df105fadf0197092e1661d9f17a4df137adf17af10880fa7df1b00468df745,0x2036df2090bdf021514df00729df1d27df1084adf0129f1bb4df0b7adf0daf1a,0x25df032bdf81bdf78adf0cbf020b0b2656df2094adf0238f24d4df018adf04bf,0xf0435dfec0f54dffb2e0c95df0215df0a1bdf91bdfa4adf00f6f0325df225df1,0x2e7df1e1f14c67a8df1a8df162b2b61b7df1b66668df74545ec0fb0b4adf74ad,0x621661747df584f40bf4229df5f27df167cadf61ce6df166fadf6197691e1e1f,0xbdf9cadf6620b0b2166df6e4f1b6bf1b099df6856df268cadf62236df26a0bdf,
0xdf63cf627adf2e64c1a4df2e64a5df635f6dbf66f9df6e95df6415df613bdfd1,0x1b8dffa8df23e7df23a4df67cadf62a8df208802b7df1b00768df71e295f6664,0x6c0c19df719df0de6df007fadf0e07071e21f7df0f7dfee7df224f00bf02b8df,0x9df0956df2cc4df00dadf0289df2336df20b0bdf021e001fe27df031f01f21f0,0x5df0f15df515dfd05df023bdfe1bdf2dadf0ae9df020b0b2266df0f4f0abf019,0x4df09dadf084adf06c5b4df2e05a5df075f784df45f04cff1bdffbf07f9df0f9,0x7df100868df14545a5f0764df964df864df05cf087adfa7adf97adf0535df016,0x91e15f7df4f7df3f7df144f06bf06b8df5b8df4b8df14e7df168cadf6108803b,
0xc0bdf001001847df9a4f0abf0329df9137df100dadf01ee6df108fadf01900,0xcf12bdf1cf09f9df00615df002bdf3e040f756df040f08c0a89df389df0436df,0x5b5f0c64df07cf008adf0635df0e094adf08cbc4df2e07a5df085fc74df55f06,0x5b7b8df15e7df169cadf61fc7df0a65df8ceadf8f88df04b7df1b00968df7454,0x29df1237df102dadf01fe6df1d75df09fadf0909df197091e16f7df164f5bdbf,0x399df22ec4df00489df2536df2e85df0d0bdf0479df21001947df1c4f0fbf04,0x4df0b2bdf0ff9df08dd95df08d0ccbcac0ee9dfbe9df020b0b2466df215f01cf,0x4a96df5e3bdf45c5f0d64df08cf068adf0735df0e0a4adf0acc05df02b5df0e4,
0x973902fcf7df102f18b1fb8dfab8df1ce7df1318a8df31e17b7df1b71bc68df7,0x12557df2b2f41bf4739df21814df22929df1537df135dadf212f6df12cfadf21,0xdf382bdf13676df123f1b7bf1b1a9df1f66df20bcbadf0b22112836df2101bdf,0x1e28bdf3df1e35df1d3f22f3cf22f35adf11aa14b5df183f1ebf180adf3e1a15,0x408df508df308df242f01bf05c8df6c8df4c8df3e266308808b7df1b00d68df7,0xbdf0241ff47df041f0ab0239dfa29df0637df036dadf033f6df00dfadf0e0707,0xf3e0b15df392bdf03776df033fd40dfbbfd40df2a9df020b0b22002936df2011,0x100e68df0b4545ab714df0f35df0e3fa5cfa45adf00aa05b5df093f00cf090ad,
0xdf808df608df162f07bf08c8df9c8df7c8df1df7df11cbadf0e166308809b7df,0xd2f0bbf0839df01001737df137dadf014f6df10efadf014b6df90b63bdf09708,0x15df3a2bdf0360fe66df060f0cb0bc99df699df2e0a36df0b021bdf00b657df0,0x68df74545cb034df0045df0f3fa7cfa55adf00aa06b5df0a3f02cf0a0adf3e0c,0xadf015f6df10ffadf019709908df182f5bebf5bac8df3e16630880ab7df1b00f,0xf3a9df220b0b22002b36df2031bdf02757df1f2f00cf0939df11001837df138d,0xaa0adea5df0ad0eb000adfbf9df00d15df3b2bdf03876df253fc70df2cfc70d,0xf6bc8df3e166a0880bb7df1b00078df74545eb844df0145df004fa8cfa65adf0,
0xf113f05cf0a39df11001937df1a9dadf016f6df1010bdf019709a08df1a2f63c,0xac2bdf0a976df273f670df7cf670df4a9df220b0b22002c36df2051bdf02857d,0x38df0cf54df0dc435df0dc00cab4adf74adf07b5df0c3f08cf0b0adf3e0e15df,0x7df665df13adfb88dfcb7df597df4d5df2d9df378dfc48df677df596dfa69df1,0xdf2e9df3f8dfef7dfff3df5dadfbb8df2f7dffe7df084dffcadf3b8df0b8dfcc,0xb14df6dadfc29df31f337df21f7f6df6e6dfa75df20bdfa3adf609dffa6dfee5,0xdadf799df366df284df1dadf299dfe36dfc26dfb85df61bdf34adf179df057df,0xadffa5dfb44df8dadfcf9df6a5df984df684df33bdf3dadf8f9df076df334df7,
0xdf3d9df578dfe48df877df696dfb69df338dfb84dfa64dfb64dfadadfccadfdc,0xfcfadfcb8df7e7df4a4df6fadf4a8df6d7dfb45df2fadf998dfeb7df797df5d5,0x37df8b4df20bdf7fadf919dff0f0f6dfe0f1b6df0f5df3e9df5f8dfff7df004d,0x8fadf589dfc46dfb46dfd45df9bf4fadff79df157dfd14dfdfadfe29dfd37dfc,0xf0fadf055df725df625df4cfafadfeeadf176df534dfefadf899dfb56df0d4df,0x678dff48df977df796dfc69df438df935df364df10bdf5fadf255df154df00bd,0xa4dfa0bdf5a8dfbd7df8d7df345df70bdfe98dfb98dffb7df897df6d5df4d9df,0x545df9bf80bdf419df2b6df1f5df4e9df6f8df008df104df01bdfdb8df8e7df5,
0xf20f257dfe14df11bdff29dff37dfe37df9b4df61bdfb0bdfa19df307df207df,0x25df6cfe0bdf30bdf276df634df21bdfa99dfc56df1d4dfc0bdf789df30f636d,0x6dfd69df538dfa35df464df51bdf90bdf945df354df41bdf50bdf745dfa25df9,0xdf9e7df6a4df13bdfd1bdf6a8df0c7df997df7d5df5d9df778df058dfa77df89,0xf3b6df2f5df6e9df7f8df108df204df82bdfeb8df7f7df074df42bdf8b8dfae7,0xdf039dfb47dfa47df274df4cf52bdf529df147df047dfab4df23bdfe1bdfb19d,0x6df474df6cf62bdf499dfd56df3d4df2d4df02bdf989df889df357dff14df92b,0x5dfb35df564dfc2bdfa1bdf91bdfcc815dfbc376df734dfa2bdfb99df666df56,
0x674dfe64dfd2bdf22bdfc3
]
def wsa8_0 := unpackWords wsza8_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa8_0 : LevelN true rawTarget 8 dsa8_0 := levelStep_fast (nx := x7) (decHints (toC16 paa8_0) 7374 wsa8_0) conf l7 n7 rfl (by decide +kernel)
def d8 := dsa8_0
theorem l8 : LevelN true rawTarget 8 d8 := lsa8_0
def x8 := toC16 d8
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem n8 : 70 = d8.length := by decide +kernel
def psa9_0 : List Nat := [
63
]
def dsa9_0 := unpackStates psa9_0
def paa9_0 : List Nat := [
]
def wsza9_0 : List Nat := [
0xd3df804df9f3df2f3df1f3df3e3df404df8f3df7f3df0f3df9e3df004df6f3df,0x3df4e3df504dfcf3df5f3df3d3df014dfbf3df4f3df8d3dfc04dfaf3df3f3dfe,0xdfee3dfde3df9d3df514dfd04dfef3dfce3dfbe3dffd3df614df904dfdf3dfae,0xfad3dfe04df204df6e3df5e3df0e3df714dfa04df104dffe3df4d3df114dfff3,0x314df704df1e3dfcd3dfbd3df814dff04df604df8e3df5d3df214df304df7e3d,0xdd3df7d3df414dfb04df2e3df6d3df
]
def wsa9_0 := unpackWords wsza9_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem lsa9_0 : LevelN true rawTarget 9 dsa9_0 := levelStep_fast (nx := x8) (decHints (toC16 paa9_0) 70 wsa9_0) conf l8 n8 rfl (by decide +kernel)
def d9 := dsa9_0
theorem l9 : LevelN true rawTarget 9 d9 := lsa9_0
def x9 := toC16 d9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem n9 : 1 = d9.length := by decide +kernel
def circuitWitness : Circuit := ⟨[⟨.and, [2,4]⟩, ⟨.not, [0]⟩, ⟨.and, [6,7]⟩, ⟨.or, [8,1]⟩, ⟨.and, [0,2]⟩, ⟨.or, [10,5]⟩, ⟨.and, [9,11]⟩, ⟨.not, [12]⟩, ⟨.or, [1,2]⟩, ⟨.or, [14,4]⟩, ⟨.or, [15,3]⟩, ⟨.and, [13,16]⟩], 17⟩
theorem witness_legal : PEqualNP.MetaComplexity.FanInTwo circuitWitness := by simp [PEqualNP.MetaComplexity.FanInTwo, circuitWitness]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, circuitWitness.eval (List.ofFn x) = fOf rawTarget x := witOK_sound witness_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf rawTarget) 12 := ⟨circuitWitness, witness_legal, by decide, witness_ok⟩
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem binaryLower : LowN true rootIDs rawTarget 10 := lowSearch baseGood l9 (by decide +kernel)
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf rawTarget) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := rawTarget) (Tp := rawTarget) (V := 12)
    (p0 := 4) (p1 := 60) (p2 := 61) (p3 := 63)
    (by decide +kernel) (by decide +kernel) baseGood binaryLower h hlt
end PEqualNP.Outside.V_meta_127041__k12
theorem PEqualNP.Outside.V_meta_127041__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531923698902859644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2531923698902859644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_127041__k12.upper, PEqualNP.Outside.V_meta_127041__k12.lower⟩
