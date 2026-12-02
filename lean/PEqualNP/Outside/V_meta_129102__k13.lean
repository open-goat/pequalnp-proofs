import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129102__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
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
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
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
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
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
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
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
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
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
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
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
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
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
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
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
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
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
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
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
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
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
  set kwms := toC16 (t.kws.map mkKwM)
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
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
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
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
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
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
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
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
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
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 9982943851654580874
def w7 : Nat := 723401728380766730
def w8 : Nat := 11719107999768421026
def w9 : Nat := 11574427654092267680
def w10 : Nat := 5787213827046133840
def w11 : Nat := 14717988160923552832
def w12 : Nat := 14142644529479861316
def w13 : Nat := 18374966859414961920
def w14 : Nat := 11529390970613309440
def w15 : Nat := 5832250510525092080
def w16 : Nat := 5764695485306654720
def w17 : Nat := 18397485201154441040
def w18 : Nat := 12610271374108307200
def w19 : Nat := 11596945995831746800
def w20 : Nat := 17294086455919964160
def w21 : Nat := 18062524867779689130
def w22 : Nat := 768438411859724970
def w23 : Nat := 18085043209519168250
def w24 : Nat := 18229723555195321596
def w25 : Nat := 868082074056920076
def w26 : Nat := 17940362863843014904
def w27 : Nat := 13474975696904305408
def w28 : Nat := 4919131752989213764
def w29 : Nat := 12249977906276641280
def w30 : Nat := 9259612766895915200
def w31 : Nat := 17216886076613765802
def w32 : Nat := 18446462603027742720
def w33 : Nat := 4919244341261937322
def w34 : Nat := 13889313184910721216
def w35 : Nat := 13527405908887011328
def w36 : Nat := 15408433634571829440
def w37 : Nat := 71776943711649984
def w38 : Nat := 16927600444109941482
def w39 : Nat := 18410996206198128512
def w40 : Nat := 3038499190065523434
def w41 : Nat := 35747665647960144
def w42 : Nat := 55169920081854656
def w43 : Nat := 18398892232440938240
def w44 : Nat := 35747596928483392
def w45 : Nat := 9259665749612490992
def w46 : Nat := 21392424652505164
def w47 : Nat := 8608499332443244680
def w48 : Nat := 8608349214746279936
def w49 : Nat := 14757245141270676548
def w50 : Nat := 14178669461036646592
def w51 : Nat := 18446533246649843776
def w52 : Nat := 13816762185012936704
def w53 : Nat := 13527480967735493700
def w54 : Nat := 4919056694140731392
def w55 : Nat := 18446537661876225092
def w56 : Nat := 9838338564826909900
def w57 : Nat := 12731941063123595504
def w58 : Nat := 12297641735351828480
def w59 : Nat := 187647121205930
def w60 : Nat := 13889171897666519104
def w61 : Nat := 4557365764209705988
def w62 : Nat := 71776411135705156
def w63 : Nat := 18446650250148948650
def w64 : Nat := 6148820867675914240
def w65 : Nat := 18446674533894045888
def w66 : Nat := 4557361348983324672
def w67 : Nat := 18446550907555369040
def w68 : Nat := 12659337080509235200
def w69 : Nat := 18374967589559402410
def w70 : Nat := 13889359544787725034
def w71 : Nat := 3038428546443422378
def w72 : Nat := 4919326022949991668
def w73 : Nat := 4919061109367112708
def w74 : Nat := 9259542123273814144
def w75 : Nat := 13889101254044418048
def w76 : Nat := 211930866303168
def w77 : Nat := 3038287259199220266
def w78 : Nat := 16927529800487840426
def w79 : Nat := 13527547196131213440
def w80 : Nat := 4919273040233415876
def w81 : Nat := 12297900026095135466
def w82 : Nat := 12297688095228832298
def w83 : Nat := 15046614663075745872
def w84 : Nat := 5497769246392582144
def w85 : Nat := 2459715994191571626
def w86 : Nat := 5497853135693827148
def w87 : Nat := 17072196900484849824
def w88 : Nat := 10127469664407388160
def w89 : Nat := 14757170082422194176
def w90 : Nat := 9187150071525757008
def w91 : Nat := 4919281870686178508
def w92 : Nat := 6149008514797120170
def w93 : Nat := 11574339349564641360
def w94 : Nat := 14757320200119158920
def w95 : Nat := 11574515958619894000
def w96 : Nat := 5497782492071726092
def w97 : Nat := 23925373025976320
def w98 : Nat := 18430136779496816576
def w99 : Nat := 3038516850971048698
def w100 : Nat := 18410996386586754986
def w101 : Nat := 9187061766998130688
def w102 : Nat := 7668058320836127338
def w103 : Nat := 9187132410620231744
def w104 : Nat := 16927342153366634496
def w105 : Nat := 17216744789369563690
def w106 : Nat := 4629771061636907072
def w107 : Nat := 12297783022596030592
def w108 : Nat := 9259588483150817962
def w109 : Nat := 9838113388281462784
def w110 : Nat := 16348887891858090730
def w111 : Nat := 7378772688332303018
def w112 : Nat := 8102099357864587376
def w113 : Nat := 10344486871501832192
def w114 : Nat := 18446612720724707464
def w115 : Nat := 17361500193894199408
def w116 : Nat := 18374967443530514312
def w117 : Nat := 150117696964744
def w118 : Nat := 17868014964358770928
def w119 : Nat := 17361464872083148880
def w120 : Nat := 9838387132317104376
def w121 : Nat := 9838122218734225416
def w122 : Nat := 10127624197330734220
def w123 : Nat := 12731870419501494448
def w124 : Nat := 5714786453487026176
def w125 : Nat := 17650997757264326896
def w126 : Nat := 17361447211177623616
def w127 : Nat := 75058848482372
def w128 : Nat := 17361376567555522560
def w129 : Nat := 264913582878960
def w130 : Nat := 14178673876263027908
def w131 : Nat := 3472540227093983472
def w132 : Nat := 14757183328101338124
def w133 : Nat := 6872211557990727680
def w134 : Nat := 9259626012575059148
def w135 : Nat := 12297917687000660730
def w136 : Nat := 4629925594560253132
def w137 : Nat := 15914683491453522000
def w138 : Nat := 17723336826295808240
def w139 : Nat := 12297866911897275596
def w140 : Nat := 12297904441321516782
def w141 : Nat := 578725797930994700
def w142 : Nat := 6727546665606908940
def w143 : Nat := 15408221703705526272
def w144 : Nat := 13816949832134142634
def w145 : Nat := 12297652773417781770
def w146 : Nat := 6148891511298015296
def w147 : Nat := 14757382013288497344
def w148 : Nat := 17506330657267317498
def w149 : Nat := 13455342791504362234
def w150 : Nat := 9982802564410378762
def w151 : Nat := 11574498297714368736
def w152 : Nat := 9838334149600528584
def w153 : Nat := 11574251045037015040
def w154 : Nat := 5787125522518507520
def w155 : Nat := 5787390436101386480
def w156 : Nat := 225176545447116
def w157 : Nat := 12297679264776069666
def w158 : Nat := 2459565876494606882
def w159 : Nat := 16204198715729174752
def w160 : Nat := 15914838024376868060
def w161 : Nat := 18082228416801733360
def w162 : Nat := 17364456273855836410
def w163 : Nat := 12153149036796881064
def w164 : Nat := 70932776479359228
def w165 : Nat := 18384537154654240546
def w166 : Nat := 18377781652132396810
def w167 : Nat := 2814792717434890
def w168 : Nat := 47851476196393130
def w169 : Nat := 18432388630850633676
def w170 : Nat := 18442521884633399280
def w171 : Nat := 3674993371882992384
def w172 : Nat := 1080880403494997760
def w173 : Nat := 6076574518398440532
def w174 : Nat := 18158790778715962368
def w175 : Nat := 12288259087233755784
def w176 : Nat := 1084258154755919628
def w177 : Nat := 9847833801217706154
def w178 : Nat := 17577817561837401072
def w179 : Nat := 12295014589755599520
def w180 : Nat := 6147507294877799760
def w181 : Nat := 11577242446809702570
def w182 : Nat := 57421771435671756
def w183 : Nat := 18433514547937607632
def w184 : Nat := 17303093792615755808
def w185 : Nat := 1084522862180368332
def w186 : Nat := 13775712468136176
def w187 : Nat := 18429010879589711808
def w188 : Nat := 17352634144442609872
def w189 : Nat := 9570295239278626
def w190 : Nat := 15046755950319947984
def w191 : Nat := 58547688522645712
def w192 : Nat := 67555025218437360
def w193 : Nat := 66429108131463404
def w194 : Nat := 18420003542893920160
def w195 : Nat := 11822129413226538
def w196 : Nat := 18428729679490842624
def w197 : Nat := 281200098869184
def w198 : Nat := 17348130476094714048
def w199 : Nat := 18432107379212156928
def w200 : Nat := 17347865768670265344
def w201 : Nat := 18442520853841248000
def w202 : Nat := 17072280789786094828
def w203 : Nat := 18229445395933298688
def w204 : Nat := 17578393774649966592
def w205 : Nat := 12259548201515919906
def w206 : Nat := 13889366167627297008
def w207 : Nat := 18442240478376099840
def w208 : Nat := 18229670572478745804
def w209 : Nat := 3472328296227680304
def w210 : Nat := 3689292520605548544
def w211 : Nat := 1085086035472220160
def w212 : Nat := 70444242538480810
def w213 : Nat := 1085097073453959690
def w214 : Nat := 17293998493647544320
def w215 : Nat := 18442502162126794240
def w216 : Nat := 18446462598732840960
def w217 : Nat := 18373260048001068714
def w218 : Nat := 18374873399500515840
def w219 : Nat := 18446650248717314730
def w220 : Nat := 71776119061217280
def w221 : Nat := 17361553175263355040
def w222 : Nat := 18442427395268979200
def w223 : Nat := 18446686902527511552
def w224 : Nat := 17339035177126502560
def w225 : Nat := 18374948167432072704
def w226 : Nat := 18446462602775101440
def w227 : Nat := 70457780208292090
def w228 : Nat := 18446725016648871594
def w229 : Nat := 18226291996584102912
def w230 : Nat := 18446649518561733120
def w231 : Nat := 1080968365767417600
def w232 : Nat := 18422818335611355050
def w233 : Nat := 18446650250064734890
def w234 : Nat := 1083783158484852490
def w235 : Nat := 12749885092619395232
def w236 : Nat := 17197820544983690922
def w237 : Nat := 17434841536477003776
def w238 : Nat := 18084954904991541930
def w239 : Nat := 18446724286493289984
def w240 : Nat := 18370444568088866304
def w241 : Nat := 18446744069414584320
def w242 : Nat := 1152640031240683520
def w243 : Nat := 17149969068787297792
def w244 : Nat := 71776119363141632
def w245 : Nat := 18424132250580462250
def w246 : Nat := 18379095567101504010
def w247 : Nat := 17365775342864343210
def w248 : Nat := 67572617672921328
def w249 : Nat := 18014585430653053440
def w250 : Nat := 67818912035696880
def w251 : Nat := 14699973487531969536
def w252 : Nat := 18374702972597702400
def w253 : Nat := 18062436906849446570
def w254 : Nat := 17365599787422842880
def w255 : Nat := 71777214277877760
def w256 : Nat := 17294068863465480192
def w257 : Nat := 71795905975549952
def w258 : Nat := 17365618479120515072
def w259 : Nat := 67553994694721536
def w260 : Nat := 1080949673784528384
def w261 : Nat := 1080874905852971520
def w262 : Nat := 18374950366488883200
def w263 : Nat := 18422724875696908970
def w264 : Nat := 67815682455170560
def w265 : Nat := 18441940234107023086
def w266 : Nat := 1152640029932060672
def w267 : Nat := 1152656587030986752
def w268 : Nat := 18446744073456906480
def w269 : Nat := 17365863670213570800
def w270 : Nat := 17294086455935693040
def w271 : Nat := 18442502161842630144
def w272 : Nat := 1081125598329368064
def w273 : Nat := 67553994712481792
def w274 : Nat := 18379170292082732544
def w275 : Nat := 17294084256863153664
def w276 : Nat := 18442240478359322624
def w277 : Nat := 17365863605789061360
def w278 : Nat := 17294087486727844080
def w279 : Nat := 17294087485369938160
def w280 : Nat := 18442502849047883424
def w281 : Nat := 1152640030099832832
def w282 : Nat := 17365863648739389690
def w283 : Nat := 17294086799522590800
def w284 : Nat := 143833713401069568
def w285 : Nat := 18084954903644121770
def w286 : Nat := 18302890573394144768
def w287 : Nat := 18446727516357980400
def w288 : Nat := 24013678895452240
def w289 : Nat := 23925374452039680
def w290 : Nat := 4042322160
def w291 : Nat := 18014673391583296000
def w292 : Nat := 264917625139440
def w293 : Nat := 75059993789508
def w294 : Nat := 18086174632754216960
def w295 : Nat := 5836383643454341120
def w296 : Nat := 18325408571804675584
def w297 : Nat := 1248923528435073024
def w298 : Nat := 18374966855388368640
def w299 : Nat := 67555029245030640
def w300 : Nat := 1296775004620324864
def w301 : Nat := 71776123356119040
def w302 : Nat := 18374966855136706560
def w303 : Nat := 18374686479671623680
def w304 : Nat := 1152651024914188800
def w305 : Nat := 17365774612708761600
def w306 : Nat := 17294091953561990400
def w307 : Nat := 1085097030503631360
def w308 : Nat := 17362960550146908320
def w309 : Nat := 47944936110839210
def w310 : Nat := 71776120503992320
def w311 : Nat := 360381428761908480
def w312 : Nat := 18086661716405435136
def w313 : Nat := 18446744072277895850
def w314 : Nat := 6124988953138320640
def w315 : Nat := 18446462602943528960
def w316 : Nat := 6124983455496294400
def w317 : Nat := 280379743338240
def w318 : Nat := 18446481290715730176
def w319 : Nat := 17361553518865981680
def w320 : Nat := 17723071912628715520
def w321 : Nat := 5788532897402388480
def w322 : Nat := 6148820866244280320
def w323 : Nat := 17723336826211594480
def w324 : Nat := 6845487926529232640
def w325 : Nat := 15948877959197150208
def w326 : Nat := 12297847318530145018
def w327 : Nat := 17435107571046346992
def w328 : Nat := 13546752910908107434
def w329 : Nat := 18158419873913023146
def w330 : Nat := 262709978263278
def w331 : Nat := 18446687778714209484
def w332 : Nat := 1152651755069770410
def w333 : Nat := 18446725308711104238
def w334 : Nat := 1152656522556215040
def w335 : Nat := 1152726815063559918
def w336 : Nat := 18442520785104994032
def w337 : Nat := 14916148468702563840
def w338 : Nat := 18442516386991373040
def w339 : Nat := 6148909172119326800
def w340 : Nat := 18442428081116326560
def w341 : Nat := 1080968709370044240
def w342 : Nat := 17365598692207165440
def w343 : Nat := 18086362279875422890
def w344 : Nat := 1009069022735560430
def w345 : Nat := 75060263339076
def w346 : Nat := 1081126616773488366
def w347 : Nat := 17365598692291051520
def w348 : Nat := 1080949965846761028
def w349 : Nat := 18158773186261478400
def w350 : Nat := 17365598692206837760
def w351 : Nat := 17293822573129236480
def w352 : Nat := 868294004923223244
def w353 : Nat := 18374705171654512896
def w354 : Nat := 225179981368524
def w355 : Nat := 868152718756957260
def w356 : Nat := 289431334974407748
def w357 : Nat := 93459914446080
def w358 : Nat := 1085367505901322240
def w359 : Nat := 17365775342863687840
def w360 : Nat := 18374873399511657130
def w361 : Nat := 18374948167447670510
def w362 : Nat := 17365775707935908000
def w363 : Nat := 1085311211967139020
def w364 : Nat := 1085169925800873036
def w365 : Nat := 1085348741425065710
def w366 : Nat := 1085172133447749198
def w367 : Nat := 18374949189649886958
def w368 : Nat := 1080879303966592512
def w369 : Nat := 18379188984065621760
def w370 : Nat := 17365598692206182400
def w371 : Nat := 17365775299914014880
def w372 : Nat := 18374874129656097450
def w373 : Nat := 18432369938867744460
def w374 : Nat := 1083689698570406410
def w375 : Nat := 17361641477096079360
def w376 : Nat := 18379171456018869760
def w377 : Nat := 17294068863700364800
def w378 : Nat := 1085102592318504960
def w379 : Nat := 22606304011898960
def w380 : Nat := 1085190896846110720
def w381 : Nat := 67642987490857200
def w382 : Nat := 18422730373338935210
def w383 : Nat := 1085185379329006170
def w384 : Nat := 14920370636303552010
def w385 : Nat := 17361376563513262080
def w386 : Nat := 1085086035219578880
def w387 : Nat := 18374910783466294272
def w388 : Nat := 71776849216798890
def w389 : Nat := 17510192166801027840
def w390 : Nat := 18374892091483405056
def w391 : Nat := 71776119077928960
def w392 : Nat := 1152740060944816890
def w393 : Nat := 18379189027015950090
def w394 : Nat := 17294017185630433536
def w395 : Nat := 18379170335033060874
def w396 : Nat := 17294073261579101184
def w397 : Nat := 57496539367228620
def w398 : Nat := 1138371445220200140
def w399 : Nat := 1148517893343828720
def w400 : Nat := 18084943865409740960
def w401 : Nat := 17339123481654128880
def w402 : Nat := 18084767257870336000
def w403 : Nat := 18374961361772935680
def w404 : Nat := 18062524866437491370
def w405 : Nat := 360293467831665920
def w406 : Nat := 275955859520250
def w407 : Nat := 70644700037184250
def w408 : Nat := 723490034255813210
def w409 : Nat := 18446738554592361210
def w410 : Nat := 4294901760
def w411 : Nat := 18446479091658919680
def w412 : Nat := 88305875046480
def w413 : Nat := 18374878897142542080
def w414 : Nat := 5860679916954079312
def w415 : Nat := 16186184042611273968
def w416 : Nat := 22518343081676880
def w417 : Nat := 18446550904607887440
def w418 : Nat := 17361552488058101760
def w419 : Nat := 17361376567640391680
def w420 : Nat := 1107615071590812170
def w421 : Nat := 17339123139398922400
def w422 : Nat := 17362783942439403520
def w423 : Nat := 1083695196212432650
def w424 : Nat := 18422812837969328810
def w425 : Nat := 17339128637040948640
def w426 : Nat := 1431633920
def w427 : Nat := 9838338565972217036
def w428 : Nat := 12250071366191087360
def w429 : Nat := 11574515959967314160
def w430 : Nat := 6869413299549638400
def w431 : Nat := 288305143009526784
def w432 : Nat := 18374702975282056960
def w433 : Nat := 18446462601596108800
def w434 : Nat := 345726914445198540
def w435 : Nat := 5764700982864794880
def w436 : Nat := 5764695485390542080
def w437 : Nat := 12250065868549061120
def w438 : Nat := 6124900990865900800
def w439 : Nat := 18446537369632916480
def w440 : Nat := 1224997790627664128
def w441 : Nat := 12610359335038549760
def w442 : Nat := 18446550561005260800
def w443 : Nat := 18446468096374867200
def w444 : Nat := 6052912667385938944
def w445 : Nat := 18302890573662580224
def w446 : Nat := 18446556058647287040
def w447 : Nat := 17361646978780427760
def w448 : Nat := 17294102948846042880
def w449 : Nat := 15875412990549347328
def w450 : Nat := 17654374426109603840
def w451 : Nat := 18014678889225322240
def w452 : Nat := 11529478932885729280
def w453 : Nat := 11597033958104166640
def w454 : Nat := 17678299799130009600
def w455 : Nat := 18299810772855880944
def w456 : Nat := 2350932813658730736
def w457 : Nat := 18014673390241098240
def w458 : Nat := 288305435067302980
def w459 : Nat := 18446727516526407920
def w460 : Nat := 17294102948678270720
def w461 : Nat := 17723342345244569840
def w462 : Nat := 6148914689804861440
def w463 : Nat := 1175457438800810064
def w464 : Nat := 1081144286285725440
def w465 : Nat := 12682042725772536490
def w466 : Nat := 12682048588313438890
def w467 : Nat := 1148435428713435120
def w468 : Nat := 18446742978476179200
def w469 : Nat := 18446726485550100480
def w470 : Nat := 263886817259520
def w471 : Nat := 12659524727630441130
def w472 : Nat := 18446744073709486080
def w473 : Nat := 12297917688348080890
def w474 : Nat := 17293822573218693120
def w475 : Nat := 14987925609981595374
def w476 : Nat := 13835273854911824964
def w477 : Nat := 1152652098672397050
def w478 : Nat := 18379183529373923850
def w479 : Nat := 12297829383904668330
def w480 : Nat := 18442503123929984736
def w481 : Nat := 18442433578758352800
def w482 : Nat := 18445880875190906604
def w483 : Nat := 18442221709083733742
def w484 : Nat := 18433214372387942094
def w485 : Nat := 18379170352213192206
def w486 : Nat := 12658122850304700330
def w487 : Nat := 18446655746359340970
def w488 : Nat := 18230514997409074380
def w489 : Nat := 18446650250065062570
def w490 : Nat := 18446479095702163200
def w491 : Nat := 18230550327540509934
def w492 : Nat := 864774984676166724
def w493 : Nat := 17361376566208102400
def w494 : Nat := 18084954900780810240
def w495 : Nat := 18014585430736961280
def w496 : Nat := 361789168633774080
def w497 : Nat := 18084767253659648000
def w498 : Nat := 6147506951280416000
def w499 : Nat := 12320347380615129770
def w500 : Nat := 1013009672410427118
def w501 : Nat := 18374386239696465646
def w502 : Nat := 18446518674681508608
def w503 : Nat := 17361564213497735850
def w504 : Nat := 1085273682509212330
def w505 : Nat := 1085102528145657600
def w506 : Nat := 18445242875181181610
def w507 : Nat := 6148914326158726400
def w508 : Nat := 12321754755493440170
def w509 : Nat := 12659530246579202730
def w510 : Nat := 17361623820199194350
def w511 : Nat := 17339035178468679840
def w512 : Nat := 17339123138056724640
def w513 : Nat := 18422818334185269930
def w514 : Nat := 18442521884381737200
def w515 : Nat := 12320347725554711290
def w516 : Nat := 18378908604574924800
def w517 : Nat := 1152651755059284490
def w518 : Nat := 71776120492851200
def w519 : Nat := 1152652120131504650
def w520 : Nat := 12320435686484933370
def w521 : Nat := 1012833064433110606
def w522 : Nat := 17361376567639736320
def w523 : Nat := 18084954905075755690
def w524 : Nat := 1085348745197842158
def w525 : Nat := 71865112141517040
def w526 : Nat := 71776123104460800
def w527 : Nat := 17361639273491525358
def w528 : Nat := 18442505391707320560
def w529 : Nat := 1152651067864517130
def w530 : Nat := 72038829039480558
def w531 : Nat := 18229705894020312300
def w532 : Nat := 18442521541030772640
def w533 : Nat := 17577746848416838560
def w534 : Nat := 18446639212082995360
def w535 : Nat := 1085086036819640320
def w536 : Nat := 864774692613934080
def w537 : Nat := 216193673153483520
def w538 : Nat := 18374686483949813760
def w539 : Nat := 71865155091845370
def w540 : Nat := 71776120420106240
def w541 : Nat := 14974414673658433230
def w542 : Nat := 13889317600204473540
def w543 : Nat := 13835273562849592320
def w544 : Nat := 3458818390712398080
def w545 : Nat := 18446649520004508160
def w546 : Nat := 1085190533368405770
def w547 : Nat := 17365863605873930480
def w548 : Nat := 361783650948239440
def w549 : Nat := 1085350952844718320
def w550 : Nat := 72041036686356720
def w551 : Nat := 18014398513676288000
def w552 : Nat := 18014673387388928000
def w553 : Nat := 18014678889141436160
def w554 : Nat := 360568345738673920
def w555 : Nat := 18084778291894028810
def w556 : Nat := 18374691977313649920
def w557 : Nat := 18446744073418763946
def w558 : Nat := 18374774441944043520
def w559 : Nat := 12659524727546227370
def w560 : Nat := 17294086456171626240
def w561 : Nat := 17294102948594384640
def w562 : Nat := 264914930299120
def w563 : Nat := 4899991162510656512
def w564 : Nat := 5764607524376412160
def w565 : Nat := 5764695483964456960
def w566 : Nat := 87962272419840
def w567 : Nat := 5497642026240
def w568 : Nat := 72076285752381696
def w569 : Nat := 4278255360
def w570 : Nat := 18691982889216
def w571 : Nat := 5787125522602721280
def w572 : Nat := 10127694840952835276
def w573 : Nat := 5787125521171087360
def w574 : Nat := 361695345073192960
def w575 : Nat := 6124895493223874560
def w576 : Nat := 8574909766462092032
def w577 : Nat := 18085043208171727530
def w578 : Nat := 14920371757255805952
def w579 : Nat := 280376891211520
def w580 : Nat := 18374686482523750400
def w581 : Nat := 18374950366656655360
def w582 : Nat := 67818909351342320
def w583 : Nat := 578937728864668876
def w584 : Nat := 17723071908586455040
def w585 : Nat := 6845575887459454720
def w586 : Nat := 11574427655439708400
def w587 : Nat := 6124988951712235520
def w588 : Nat := 13473286821273844474
def w589 : Nat := 17271286634891636394
def w590 : Nat := 216228857257145088
def w591 : Nat := 18369900232255139566
def w592 : Nat := 17298044697780879360
def w593 : Nat := 187649984473770
def w594 : Nat := 12297917344745454250
def w595 : Nat := 18446738210989734570
def w596 : Nat := 6148908828516700160
def w597 : Nat := 12320347724212513530
def w598 : Nat := 18446650592319941370
def w599 : Nat := 18378908604322283520
def w600 : Nat := 18379189044211875840
def w601 : Nat := 18446463629540720880
def w602 : Nat := 16492926078720
def w603 : Nat := 6148826363886306560
def w604 : Nat := 1148698280712011520
def w605 : Nat := 18379190075004026880
def w606 : Nat := 67553994426286080
def w607 : Nat := 12321755120565660330
def w608 : Nat := 12659618551106808490
def w609 : Nat := 17293822573380960000
def w610 : Nat := 18442520853589524480
def w611 : Nat := 67553998452817920
def w612 : Nat := 17293822573144965120
def w613 : Nat := 18374779939586069760
def w614 : Nat := 18442240478124441600
def w615 : Nat := 17361640450330521600
def w616 : Nat := 1085086039514480640
def w617 : Nat := 1085097076148841130
def w618 : Nat := 17361376567808163840
def w619 : Nat := 17361553175431785130
def w620 : Nat := 18445331179708807930
def w621 : Nat := 1085273685204052650
def w622 : Nat := 17361641137535774880
def w623 : Nat := 1085102571095985930
def w624 : Nat := 361695346504826880
def w625 : Nat := 17289300204476886766
def w626 : Nat := 361695345157406720
def w627 : Nat := 17294086451893370880
def w628 : Nat := 432064089351454720
def w629 : Nat := 18014673391667183360
def w630 : Nat := 70369822130240250
def w631 : Nat := 12681855078651330560
def w632 : Nat := 5764887899841560320
def w633 : Nat := 5764695488242712320
def w634 : Nat := 1152640029898506240
def w635 : Nat := 17338858569413427200
def w636 : Nat := 1107604033614315520
def w637 : Nat := 1083959766197927850
def w638 : Nat := 17339139675023015850
def w639 : Nat := 22518345776558320
def w640 : Nat := 11596945997173944560
def w641 : Nat := 12249977907702726400
def w642 : Nat := 9838263507123752140
def w643 : Nat := 12297641736783462400
def w644 : Nat := 360287970273525760
def w645 : Nat := 6124895494649937920
def w646 : Nat := 17721934948886180080
def w647 : Nat := 1080863910820577280
def w648 : Nat := 360293469173863680
def w649 : Nat := 1080880407521591040
def w650 : Nat := 384213343299502080
def w651 : Nat := 18422724877122972330
def w652 : Nat := 12659618548243496960
def w653 : Nat := 1152657617521213440
def w654 : Nat := 1085086035388006400
def w655 : Nat := 17654379923667742720
def w656 : Nat := 6872211556643307520
def w657 : Nat := 8574984533252780800
def w658 : Nat := 5787213825698693120
def w659 : Nat := 18373277983784500986
def w660 : Nat := 18062249259728240640
def w661 : Nat := 18062524863574179840
def w662 : Nat := 18378908608601456640
def w663 : Nat := 67553998705459200
def w664 : Nat := 67555029497610480
def w665 : Nat := 12658210811234942890
def w666 : Nat := 6126396328022201600
def w667 : Nat := 18379188979787366400
def w668 : Nat := 18062530365337829290
def w669 : Nat := 18379188980040007680
def w670 : Nat := 1152641125099438080
def w671 : Nat := 18374686483966525440
def w672 : Nat := 18084767256522915840
def w673 : Nat := 18378925161421209600
def w674 : Nat := 17365880162887987440
def w675 : Nat := 17293822573145026800
def w676 : Nat := 67553998452879600
def w677 : Nat := 18422537228575703040
def w678 : Nat := 1152640029882777600
def w679 : Nat := 18446743708631760810
def w680 : Nat := 18085043205308416000
def w681 : Nat := 361700864106168320
def w682 : Nat := 12659530243715891200
def w683 : Nat := 18422537230001766400
def w684 : Nat := 18422818331321958400
def w685 : Nat := 18442521880339415040
def w686 : Nat := 1080880403243335680
def w687 : Nat := 17365863666171248640
def w688 : Nat := 18379188984066604800
def w689 : Nat := 17361658034195005440
def w690 : Nat := 13889313185112837324
def w691 : Nat := 18379189048490131200
def w692 : Nat := 18442505391958978800
def w693 : Nat := 67818908009165040
def w694 : Nat := 72057589742960640
def w695 : Nat := 12321754755499010730
def w696 : Nat := 17365863605790044400
def w697 : Nat := 17294087486712115440
def w698 : Nat := 18374967950353367040
def w699 : Nat := 57421774858276044

def s0_T : Nat := 9114861777597660798
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,4,14,1,5,3,2,17,12,13,8,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w6,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w7,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [8448]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [205163978892336]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 7957419012188434030
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,32,64]
def s1_QM : List Nat := [1,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,0,2,3]]
def s1_d_1 : List (List Nat) := [[w8,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w9,w3,w4],[w7,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12801]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7992322441884626666
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_2
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,1)]),(2,[(0,0,2)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,1)]),(0,[(3,0,2),(3,3,1)]),(1,[(2,0,2),(3,3,1)]),(1,[(2,0,2)]),(0,[(0,1,2)])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s2_QM : List Nat := [1,4,16,256,4096,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 11 11 63 10 6 64 18300341342965825 1152921504606846975 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,2,4,11,3,6,12,10,5,7,14,15,19,8,9],[24,16,28,29,20,21,30,13]]
def s2_d_3 : List (List Nat) := [[w10,w3,w11,w2],[w3,w12,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [947]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w10,w9,w3,w4,w13],[w14,w3,w4,w2,w13],[w15,w3,w4,w2,w13],[w16,w3,w4,w2,w13],[w10,w3,w4,w2,w17],[w10,w3,w18,w4,w2],[w19,w3,w4,w2,w13],[w19,w3,w4,w13],[w10,w3,w4,w20,w13],[w3,w4,w2,w21,w13],[w22,w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 20 [2463726438987305777,4915825]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 11 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[w9,w3,w4,w2,w13],[w10,w3,w4,w2,w13],[w3,w4,w20,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 11) (nx := s2_x_4) (decHints s2_P 66 [1010409572060435712,12701858903110275156,1010085578631160240,12685421459509306886,4468177795534076706,2]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
theorem s2_n_5 : 3 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 3) (nx := s2_x_5) (decHints s2_P 16 [11390080786175640033,8395]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 553388248247699374
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32,128,256,512,1024]
def s3_QM : List Nat := [1,16,64,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [36832]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 434041037028460038
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8,16,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[w23,w24],[w7,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w3,w2,w24],[w7,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12306]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 481329554681366190
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,128,512,1024]
def s6_QM : List Nat := [1,16,64,256,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s6_d_3 : List (List Nat) := [[w3,w4,w26,w13],[w3,w27,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w3,w4,w2,w13],[w28,w3,w4,w2,w13],[w29,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 8 [1141977346]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 16 [1432177761641837906,122910]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 30962719891783790
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32,64]
def s7_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [2016]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 786453085251308266
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64,128,512,2048]
def s8_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3327647950551526958
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32]
def s9_QM : List Nat := [1,16,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 4369 65535 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T : Nat := 31150169444494058
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (57421771435671756,5,[0,2,4],false) := mkSlice (w := 2) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(57421771435671756,5,[0,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(67555025218437360,4,[0,1,4],false),(17361376567555522560,4,[0,1,3],false),(71776119077928960,4,[0,1,2],false),(1085102592571150095,4,[0,1,4,3],false),(868082074056920076,3,[0,4,3],false),(13889313184910721216,3,[4,3,0],true)]
set_option maxRecDepth 16384 in
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_10
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(2,[(3,0,1)]),(2,[(0,0,1),(1,4,2)]),(2,[(0,0,1)]),(0,[(0,0,1),(0,4,2)]),(0,[(0,0,1),(3,4,2)]),(1,[(2,0,3)]),(0,[(0,0,3),(3,4,1)]),(0,[(0,1,3),(0,4,0)]),(0,[(0,0,1),(3,4,3)]),(1,[(0,0,3)]),(0,[(0,1,3),(2,4,0)]),(0,[(3,0,3),(3,4,1)]),(3,[(3,0,2),(3,3,1)]),(1,[(3,0,3)]),(0,[(0,0,3)]),(1,[(1,0,3)]),(0,[(3,0,2),(0,4,1)]),(3,[(3,0,1),(3,3,2)]),(0,[(3,0,1),(3,4,2)]),(0,[(3,0,1),(3,4,3)]),(2,[(3,0,1),(3,4,3)]),(0,[(0,1,3),(1,4,0)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(0,[(2,0,3),(0,1,2)]),(0,[(3,0,3)]),(3,[(1,0,1)]),(0,[(0,0,2),(3,4,1)]),(3,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,0,2),(3,0,2)]),(0,[(3,0,2),(1,4,3)]),(7,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,2,3),(0,4,0)]),(0,[(3,0,3),(3,4,2)]),(0,[(0,0,2),(3,4,3)]),(2,[(0,0,3)]),(0,[(0,1,3),(3,4,0)]),(0,[(3,0,2),(3,4,1)]),(3,[(3,0,1)]),(0,[(0,2,3),(2,4,0)]),(3,[(3,0,1),(1,3,2)]),(0,[(3,0,2),(3,4,3)]),(0,[(0,1,2),(3,4,0)]),(3,[(2,0,2)]),(0,[(0,2,3)]),(0,[(0,2,3),(3,0,2)]),(0,[(0,0,3),(3,4,2)]),(0,[(3,0,3),(0,0,3)]),(3,[(2,0,2),(3,3,1)]),(7,[(0,1,2)]),(0,[(3,0,3),(1,4,2)]),(2,[(1,0,2),(0,4,3)]),(2,[(1,1,2),(0,0,3)]),(2,[(2,1,2),(0,0,3)]),(3,[(3,0,2),(1,3,1)]),(0,[(0,1,3),(0,4,2)]),(0,[(0,1,2),(3,4,3)]),(0,[(0,2,3),(0,1,2)]),(3,[(0,1,2)]),(3,[(3,1,2)]),(0,[(0,1,3),(3,4,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6,7,9,11,13,15,17,18,19,21,22],[0,2,4,8,10,12,14,16,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,64,128,512,2048,8192,32768,131072,262144,524288,2097152,4194304]
def s10_QM : List Nat := [1,4,16,256,1024,4096,16384,65536,1048576,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 75 75 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[6,1,4,8,2,3,9,10,7,0,20,24,11,5,35,49],[26,16,13,47,75,63,23,18,21,126,33,25,77,55,28,34],[57,109,37,76,79,83,86,92,122,40,87,89,95,31,88,90],[144,45,78,81,84,99,112,132,153,157,17,19,22,41,82,91],[116,121,52,128,129,135,145,151,177,61,80,85,94,105,106,111],[38,113,118,119,127,136,141,148,149,150,152,156,180,182,30,36],[32,50,58,12,93,97,98,102,103,104,117,120,44,138,139,142],[143,146,147,154,155,158,160,161,163,171,172,173,174,179,183,186],[187,189,56,70,100,101,107,108,110,114,115,123,124,125,130,133],[134,137,140,159,164,167,168,170,175,178,181,190,48,220,221,64],[288,54,131,62,165,166,169,176,184,185,188,194,195,197,96,162],[42,191,192,193,196,199,200,203,204,206,210,215,216,217,218,219],[224,227,230,231,237,240,249,252,253,254,261,263,265,274,292,72],[68,14,15,27,29,39,46,51,53,43,198,201,202,205,208,209],[59,211,212,213,214,60,223,225,226,228,229,232,233,234,235,238],[241,243,245,247,248,251,256,257,258,259,260,269,271,277,278,280],[282,69,287,289,71,290,291,295,296,297,298]]
def s10_d_3 : List (List Nat) := [[w30,w31,w13,w32],[w33,w3,w34,w13],[w3,w35,w36,w13],[w37,w3,w35,w34],[w28,w38,w39,w32],[w40,w28,w13,w32],[w41,w3,w4,w32],[w42,w3,w43,w32],[w44,w3,w4,w32],[w34,w31,w39,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 10 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w28,w3,w2,w39,w32],[w28,w45,w3,w13,w32],[w46,w3,w2,w39,w32],[w47,w3,w4,w2,w13],[w48,w3,w49,w2,w13],[w48,w3,w50,w13,w32],[w28,w3,w34,w13,w51],[w28,w3,w52,w34,w13],[w28,w30,w3,w13,w32],[w3,w53,w4,w2,w13],[w54,w3,w34,w13,w55],[w54,w3,w35,w34,w13],[w56,w31,w2,w13,w32],[w57,w4,w31,w13,w32],[w54,w34,w31,w13,w32],[w54,w30,w3,w13,w32],[w54,w3,w50,w13,w32],[w54,w58,w3,w34,w13],[w33,w3,w4,w2,w13],[w59,w54,w3,w34,w13],[w28,w3,w60,w13,w32],[w61,w28,w3,w13,w32],[w62,w28,w3,w34,w32],[w3,w35,w34,w13,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 10) (nx := s10_x_3) (decHints s10_P 14 [13840363972225346816,9177288]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w64,w3,w35,w34,w13],[w3,w35,w34,w13,w65],[w66,w3,w35,w34,w13],[w28,w3,w34,w13,w67],[w28,w3,w68,w34,w13],[w28,w3,w34,w69,w32],[w28,w3,w70,w13,w32],[w28,w3,w36,w13,w32],[w71,w28,w2,w13,w32],[w72,w3,w34,w13,w32],[w73,w3,w34,w13,w32],[w28,w3,w34,w39,w32],[w28,w74,w38,w13,w32],[w28,w75,w38,w13,w32],[w76,w77,w28,w13,w32],[w28,w34,w78,w13,w32],[w71,w28,w34,w13,w32],[w3,w79,w34,w13,w32],[w37,w28,w3,w34,w32],[w80,w3,w34,w13,w32],[w28,w81,w34,w13,w32],[w28,w82,w34,w13,w32],[w28,w3,w83,w13,w32],[w84,w3,w34,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 10) (nx := s10_x_3) (decHints s10_P 10 [1148692549913836828,32015]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := [[w85,w86,w2,w13,w32],[w3,w34,w87,w13,w32],[w9,w34,w31,w13,w32],[w88,w3,w34,w13,w32],[w77,w3,w4,w13,w67],[w3,w68,w34,w89,w13],[w85,w68,w4,w2,w13],[w88,w3,w68,w34,w13],[w90,w3,w4,w13,w32],[w10,w34,w31,w13,w32],[w91,w3,w34,w13,w65],[w66,w91,w3,w34,w13],[w64,w58,w3,w50,w13],[w58,w3,w4,w36,w13],[w92,w93,w3,w4,w13],[w92,w3,w34,w4,w13],[w58,w3,w34,w94,w13],[w37,w58,w3,w34,w4],[w58,w34,w31,w13,w32],[w58,w3,w34,w31,w13],[w58,w34,w89,w31,w13],[w85,w58,w34,w89,w13],[w66,w3,w34,w49,w13],[w3,w49,w83,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 10) (nx := s10_x_3) (decHints s10_P 8 [601367302148]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_3 : List (List Nat) := [[w66,w3,w60,w49,w13],[w92,w95,w3,w4,w13],[w59,w3,w4,w36,w13],[w3,w70,w89,w13],[w59,w3,w34,w31,w13],[w95,w4,w31,w13,w32],[w64,w34,w31,w13,w32],[w54,w3,w36,w13,w32],[w56,w3,w50,w13,w32],[w96,w56,w3,w13,w32],[w30,w3,w89,w13,w32],[w30,w3,w50,w13,w32],[w3,w50,w13,w43,w32],[w97,w3,w50,w13,w32],[w64,w3,w13,w98,w32],[w42,w64,w3,w13,w32],[w85,w95,w4,w13,w32],[w3,w89,w36,w13,w32],[w99,w3,w4,w13,w32],[w3,w4,w2,w100,w32],[w3,w4,w38,w39,w32],[w3,w4,w39,w32,w65],[w46,w3,w34,w39,w32],[w3,w34,w89,w39,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_3 : LevelN true s10_T 4 s10_d_4_3 := levelStep_fast (nl := 10) (nx := s10_x_3) (decHints s10_P 19 [16082628811276655376,1005062544467816768,9437819456654908468]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_4 : List (List Nat) := [[w101,w3,w34,w89,w13],[w102,w3,w4,w13,w32],[w103,w3,w4,w13,w32],[w37,w74,w3,w4,w32],[w74,w34,w31,w13,w32],[w40,w3,w4,w13,w32],[w3,w34,w89,w104,w13],[w77,w3,w4,w13,w51],[w3,w34,w105,w13,w32],[w3,w52,w34,w89,w13],[w88,w3,w52,w34,w13],[w66,w106,w3,w89,w13],[w106,w34,w31,w13,w32],[w107,w3,w34,w89,w13],[w3,w34,w4,w100,w32],[w108,w3,w34,w89,w13],[w109,w34,w31,w13,w32],[w3,w89,w110,w13,w32],[w111,w4,w2,w13,w32],[w85,w57,w4,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_4 : LevelN true s10_T 4 s10_d_4_4 := levelStep_fast (nl := 10) (nx := s10_x_3) (decHints s10_P 13 [4624370117971389612,1872]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := ((s10_d_4_0 ++ s10_d_4_1) ++ (s10_d_4_2 ++ (s10_d_4_3 ++ s10_d_4_4)))
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append (LevelN_append s10_l_4_0 s10_l_4_1) (LevelN_append s10_l_4_2 (LevelN_append s10_l_4_3 s10_l_4_4)))
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 116 = s10_d_4.length := by decide +kernel
def s10_d_5_0 : List (List Nat) := [[w28,w74,w3,w2,w13,w32],[w28,w112,w3,w2,w13,w32],[w28,w109,w3,w2,w13,w32],[w28,w48,w3,w2,w13,w32],[w86,w0,w3,w2,w13,w32],[w0,w3,w4,w2,w39,w32],[w3,w4,w2,w39,w32],[w101,w3,w4,w2,w13,w32],[w113,w3,w4,w2,w13,w32],[w91,w0,w3,w2,w13,w32],[w109,w3,w4,w2,w13,w114],[w48,w109,w3,w4,w2,w13],[w85,w109,w4,w2,w13,w32],[w91,w109,w3,w2,w13,w32],[w0,w3,w49,w2,w13,w32],[w0,w3,w4,w115,w13,w32],[w0,w3,w4,w2,w116,w32],[w117,w48,w3,w4,w2,w13],[w45,w0,w3,w4,w13,w32],[w48,w3,w4,w118,w13,w32],[w48,w45,w3,w4,w13,w32],[w45,w3,w4,w13,w32],[w48,w58,w3,w4,w2,w13],[w59,w48,w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 44 [11196937107644623284,9436029619198441519,10132111371158411571,13504261442432725235,39945]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := [[w0,w3,w4,w2,w13,w67],[w0,w3,w68,w4,w2,w13],[w0,w3,w4,w119,w13,w32],[w0,w3,w4,w2,w69,w32],[w0,w95,w3,w4,w13,w32],[w120,w3,w4,w2,w13,w32],[w121,w3,w4,w2,w13,w32],[w28,w122,w3,w2,w13,w32],[w28,w3,w4,w2,w13,w51],[w28,w3,w52,w4,w2,w13],[w106,w28,w3,w34,w13,w32],[w3,w52,w4,w2,w13,w32],[w3,w52,w4,w2,w13],[w106,w3,w89,w2,w13,w32],[w28,w3,w123,w34,w13,w32],[w124,w3,w4,w2,w13,w32],[w3,w123,w89,w2,w13,w32],[w28,w56,w3,w2,w13,w32],[w28,w3,w57,w4,w13,w32],[w54,w3,w4,w2,w13,w55],[w54,w3,w35,w4,w2,w13],[w54,w28,w3,w34,w13,w32],[w54,w4,w31,w2,w13,w32],[w54,w56,w3,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 42 [17930874175471260419,14497707066399071024,6610208450101971658,954094393522891803,319433]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := [[w54,w3,w4,w125,w13,w32],[w54,w3,w57,w4,w13,w32],[w3,w57,w4,w13,w32],[w54,w58,w3,w4,w2,w13],[w59,w54,w3,w4,w2,w13],[w54,w3,w34,w2,w13,w32],[w54,w3,w34,w13,w32],[w28,w3,w34,w13,w32,w55],[w28,w3,w89,w2,w13,w55],[w28,w3,w49,w2,w13,w32],[w28,w3,w4,w126,w13,w32],[w62,w28,w3,w4,w2,w32],[w28,w3,w94,w2,w13,w32],[w127,w3,w35,w4,w2,w13],[w127,w28,w3,w34,w13,w32],[w28,w3,w35,w34,w13,w32],[w28,w3,w35,w89,w2,w13],[w3,w35,w4,w2,w13,w63],[w64,w3,w35,w4,w2,w13],[w3,w35,w34,w2,w13,w32],[w3,w35,w34,w13,w32],[w28,w9,w3,w34,w13,w32],[w28,w3,w4,w2,w13,w67],[w28,w3,w68,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 77 [4302684580164465363,4904965983279520694,5497853968779270925,11538024659949505212,3394901967285485341,12896391492637793690,782270711099740889,10733119908599804848,15203078327242046031]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3 : List (List Nat) := [[w28,w10,w3,w34,w13,w32],[w28,w58,w3,w34,w13,w32],[w28,w58,w3,w89,w2,w13],[w28,w3,w34,w13,w32,w63],[w28,w3,w4,w119,w13,w32],[w28,w3,w4,w2,w69,w32],[w59,w28,w3,w34,w13,w32],[w59,w28,w3,w89,w2,w13],[w28,w95,w3,w4,w13,w32],[w28,w64,w3,w34,w13,w32],[w77,w28,w3,w2,w13,w32],[w28,w3,w75,w2,w13,w32],[w66,w28,w3,w2,w13,w32],[w28,w3,w34,w128,w13,w32],[w129,w28,w3,w34,w13,w32],[w28,w3,w34,w130,w13,w32],[w28,w74,w3,w34,w13,w32],[w28,w3,w34,w38,w13,w32],[w28,w34,w38,w13,w32],[w77,w28,w3,w34,w13,w32],[w77,w28,w34,w13,w32],[w28,w3,w75,w34,w13,w32],[w28,w3,w34,w13,w32,w65],[w76,w28,w3,w34,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_3 : LevelN true s10_T 5 s10_d_5_3 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 86 [17779303944804299076,2099234753957923762,12470672726163414575,14190872451984573215,6723720799315509612,1243547050243617823,1042134059038404839,5695891687976470047,7814307407257989561,420638619679]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4 : List (List Nat) := [[w66,w28,w3,w34,w13,w32],[w28,w89,w31,w2,w13,w32],[w85,w28,w3,w2,w13,w32],[w85,w28,w89,w2,w13,w32],[w131,w28,w3,w2,w13,w32],[w72,w3,w4,w2,w13,w32],[w73,w3,w4,w2,w13,w32],[w28,w3,w132,w2,w13,w32],[w84,w3,w4,w2,w13,w32],[w86,w3,w34,w13,w32],[w86,w3,w89,w2,w13,w32],[w9,w3,w4,w13,w67],[w10,w133,w3,w4,w13,w32],[w134,w3,w4,w2,w13,w32],[w133,w95,w3,w4,w13,w32],[w133,w58,w3,w4,w2,w13],[w133,w3,w34,w4,w13,w32],[w9,w3,w4,w38,w13,w32],[w9,w3,w34,w89,w13,w32],[w3,w4,w87,w2,w13,w32],[w9,w4,w31,w2,w13,w32],[w85,w9,w4,w2,w13,w32],[w9,w3,w135,w4,w13,w32],[w88,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_4 : LevelN true s10_T 5 s10_d_5_4 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 57 [7799195932636630788,3705845418699899714,221791492696384492,2144719493451038560,17392693265409896731,1010391446565]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5 : List (List Nat) := [[w122,w3,w34,w13,w32],[w3,w34,w4,w13,w67],[w64,w3,w68,w4,w2,w13],[w136,w3,w4,w2,w13,w32],[w3,w68,w34,w4,w13,w32],[w3,w68,w89,w4,w2,w13],[w88,w3,w68,w4,w2,w13],[w136,w3,w68,w4,w2,w13],[w3,w68,w34,w4,w13],[w77,w10,w3,w4,w13,w32],[w66,w10,w3,w4,w13,w32],[w10,w3,w34,w89,w13,w32],[w3,w4,w137,w2,w13,w32],[w10,w4,w31,w2,w13,w32],[w85,w10,w4,w2,w13,w32],[w85,w58,w4,w2,w13,w32],[w91,w58,w3,w34,w13,w32],[w91,w58,w3,w89,w2,w13],[w91,w3,w34,w2,w13,w32],[w91,w3,w34,w13,w32],[w91,w3,w89,w2,w13,w32],[w95,w58,w3,w4,w13,w32],[w56,w58,w3,w4,w2,w13],[w64,w58,w3,w4,w138,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_5 : LevelN true s10_T 5 s10_d_5_5 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 85 [8138909336429007172,245147164863962931,9295063532679098208,7160601295172243702,12954098278008749359,15568678587916164935,5530870108380209964,4268181765538201876,176969989092447]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6 : List (List Nat) := [[w64,w95,w58,w3,w4,w13],[w64,w58,w3,w34,w4,w13],[w25,w64,w58,w3,w4,w13],[w92,w58,w3,w4,w2,w13],[w92,w3,w4,w2,w13],[w58,w3,w34,w4,w13,w63],[w58,w3,w94,w4,w2,w13],[w66,w58,w3,w4,w2,w13],[w58,w3,w34,w89,w2,w13],[w58,w3,w34,w4,w13,w65],[w66,w58,w3,w34,w4,w13],[w58,w3,w34,w89,w13,w32],[w58,w3,w34,w89,w13],[w58,w4,w31,w2,w13,w32],[w58,w3,w4,w31,w2,w13],[w58,w89,w4,w31,w2,w13],[w85,w58,w89,w4,w2,w13],[w58,w3,w139,w4,w2,w13],[w58,w3,w140,w4,w2,w13],[w3,w34,w94,w13,w32],[w3,w60,w49,w4,w13,w32],[w3,w60,w4,w13,w32],[w3,w34,w49,w13,w32],[w109,w3,w49,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_6 : LevelN true s10_T 5 s10_d_5_6 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 97 [17752908328270426368,3743405138992726051,6846445552391881235,1016255568125299477,5461843063255029196,4558761231073272752,4900830137513215445,9723273614195760891,13854199522071110403,702866956106008005]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7 : List (List Nat) := [[w85,w3,w49,w2,w13,w32],[w3,w60,w49,w13,w32],[w3,w34,w4,w69,w32],[w64,w92,w3,w4,w2,w13],[w59,w56,w3,w4,w2,w13],[w59,w64,w95,w3,w4,w13],[w59,w64,w3,w34,w4,w13],[w3,w70,w4,w13,w32],[w59,w66,w3,w34,w4,w13],[w59,w3,w34,w89,w13],[w59,w3,w4,w31,w2,w13],[w64,w4,w31,w2,w13,w32],[w64,w3,w57,w4,w13,w32],[w54,w3,w4,w138,w13,w32],[w54,w95,w3,w4,w13,w32],[w54,w64,w3,w34,w13,w32],[w56,w3,w4,w138,w13,w32],[w56,w95,w3,w4,w13,w32],[w64,w30,w3,w4,w13,w32],[w30,w56,w3,w4,w13,w32],[w30,w3,w4,w13,w32],[w141,w56,w3,w4,w13,w32],[w56,w3,w89,w2,w13,w32],[w64,w3,w50,w4,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_7 : LevelN true s10_T 5 s10_d_5_7 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 125 [4542648439264404464,12322098125602470583,13974882884036287659,297790707016344560,3462739281296668480,6561197235321703183,415950882727088133,16077744893510936000,1503955383896334413,4558711881127874781,5549266404815074361,17541199176277408611,4573195361183521171,1209]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_8 : List (List Nat) := [[w64,w3,w50,w13,w32],[w96,w64,w3,w4,w13,w32],[w95,w3,w135,w4,w13,w32],[w96,w3,w4,w13,w32],[w95,w3,w89,w4,w13,w32],[w64,w3,w4,w36,w13,w32],[w3,w4,w36,w13,w32],[w64,w3,w34,w89,w13,w32],[w64,w142,w3,w4,w13,w32],[w142,w3,w4,w13,w32],[w85,w64,w4,w2,w13,w32],[w3,w89,w38,w2,w13,w32],[w3,w4,w104,w2,w13,w32],[w3,w4,w38,w128,w13,w32],[w3,w4,w143,w2,w13,w32],[w129,w77,w3,w4,w13,w32],[w3,w4,w78,w2,w13,w32],[w71,w3,w4,w2,w13,w32],[w3,w144,w4,w2,w13,w32],[w108,w3,w4,w2,w13,w32],[w3,w34,w31,w2,w13,w32],[w3,w75,w34,w89,w13,w32],[w131,w3,w34,w89,w13,w32],[w3,w135,w34,w4,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_8 : LevelN true s10_T 5 s10_d_5_8 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 93 [17897071427424882432,1011637881263827891,13128840595378797631,8664877300789918571,5557338530775081459,6482783639061361735,7160809006498240863,8016444531064307899,17841695199740244041,1901263710375205]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_9 : List (List Nat) := [[w145,w3,w34,w4,w13,w32],[w3,w34,w132,w13,w32],[w3,w34,w4,w39,w32],[w101,w3,w34,w4,w13,w32],[w74,w3,w4,w38,w13,w32],[w74,w3,w4,w13,w32,w65],[w74,w3,w34,w89,w13,w32],[w3,w75,w4,w38,w13,w32],[w3,w34,w89,w38,w13,w32],[w3,w34,w4,w104,w13,w32],[w3,w34,w4,w143,w13,w32],[w77,w106,w3,w4,w13,w32],[w76,w77,w3,w4,w13,w32],[w77,w3,w34,w89,w13,w32],[w3,w34,w4,w13,w51],[w3,w52,w34,w4,w13,w32],[w3,w52,w34,w4,w13],[w66,w106,w3,w4,w13,w32],[w106,w3,w34,w89,w13,w32],[w3,w34,w4,w78,w13,w32],[w71,w3,w34,w4,w13,w32],[w107,w3,w34,w4,w13,w32],[w146,w3,w34,w4,w13,w32],[w3,w34,w89,w13,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_9 : LevelN true s10_T 5 s10_d_5_9 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 133 [13128057446050722289,4523370286923772186,2144677005905771359,18113268769914879551,17319823665479514884,17615767252441587683,2014218474237202640,505053390288911967,15321696905879351,17753523014951003894,5709547538616377136,17532252700320870144,1954367629017632546,434330659475651951,21765]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_10 : List (List Nat) := [[w37,w3,w34,w4,w32],[w3,w81,w34,w4,w13,w32],[w82,w3,w34,w4,w13,w32],[w3,w144,w34,w4,w13,w32],[w108,w3,w34,w4,w13,w32],[w66,w3,w34,w89,w13,w32],[w66,w3,w34,w89,w13],[w109,w3,w34,w89,w13,w32],[w3,w34,w89,w31,w13,w32],[w3,w34,w31,w13,w32],[w85,w3,w34,w89,w13,w32],[w54,w3,w34,w89,w13,w32],[w3,w34,w89,w147,w13,w32],[w109,w4,w31,w2,w13,w32],[w3,w89,w4,w83,w13,w32],[w85,w54,w4,w2,w13,w32],[w85,w3,w4,w148,w13,w32],[w85,w3,w4,w83,w13,w32],[w3,w4,w83,w13,w32],[w3,w57,w89,w4,w13,w32],[w3,w149,w4,w2,w13,w32],[w150,w3,w4,w2,w13,w32],[w151,w3,w140,w4,w13,w32],[w151,w3,w4,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_10 : LevelN true s10_T 5 s10_d_5_10 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 124 [6913860444003940267,17806976470772305415,8495743489644410627,1154134750728045815,13348914969571194193,95684816054579376,4610554676985003359,12821668415337902580,14994085109064331541,17748422746907012357,5061873359707762772,1024691540670308598,4302679550783942461,2998]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_11 : List (List Nat) := [[w152,w3,w4,w2,w13,w32],[w80,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_11 : LevelN true s10_T 5 s10_d_5_11 := levelStep_fast (nl := 116) (nx := s10_x_4) (decHints s10_P 2 [29171]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_d_5 : List (List Nat) := (((s10_d_5_0 ++ (s10_d_5_1 ++ s10_d_5_2)) ++ (s10_d_5_3 ++ (s10_d_5_4 ++ s10_d_5_5))) ++ ((s10_d_5_6 ++ (s10_d_5_7 ++ s10_d_5_8)) ++ (s10_d_5_9 ++ (s10_d_5_10 ++ s10_d_5_11))))
set_option maxRecDepth 16384 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append (LevelN_append s10_l_5_0 (LevelN_append s10_l_5_1 s10_l_5_2)) (LevelN_append s10_l_5_3 (LevelN_append s10_l_5_4 s10_l_5_5))) (LevelN_append (LevelN_append s10_l_5_6 (LevelN_append s10_l_5_7 s10_l_5_8)) (LevelN_append s10_l_5_9 (LevelN_append s10_l_5_10 s10_l_5_11))))
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 266 = s10_d_5.length := by decide +kernel
def s10_d_6_0 : List (List Nat) := [[w28,w0,w3,w2,w13,w32],[w74,w0,w3,w4,w2,w13,w32],[w74,w3,w4,w2,w13,w32],[w112,w0,w3,w4,w2,w13,w32],[w112,w3,w4,w2,w13,w32],[w109,w0,w3,w4,w2,w13,w32],[w109,w3,w4,w2,w13,w32],[w0,w3,w4,w2,w13,w32,w114],[w117,w0,w3,w4,w2,w13,w32],[w48,w0,w3,w4,w2,w13,w32],[w48,w3,w4,w2,w13,w32],[w0,w9,w3,w4,w2,w13,w32],[w10,w0,w3,w4,w2,w13,w32],[w0,w58,w3,w4,w2,w13,w32],[w0,w3,w4,w2,w13,w32,w63],[w59,w0,w3,w4,w2,w13,w32],[w64,w0,w3,w4,w2,w13,w32],[w0,w3,w4,w128,w2,w13,w32],[w129,w0,w3,w4,w2,w13,w32],[w106,w28,w3,w4,w2,w13,w32],[w106,w3,w4,w2,w13,w32],[w28,w3,w123,w4,w2,w13,w32],[w3,w123,w4,w2,w13,w32],[w54,w28,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 266) (nx := s10_x_5) (decHints s10_P 298 [14220337585826371857,13381866823382030289,4095635979164152631,3709729567827704211,12937790026023346022,4008084053808989207,17754169639806181945,17422692695518968697,3766132153658424321,12257848275244989625,985355997497204427,3421377555063590267,17374237697535363033,10628268418867000080,17856980037241204751,12686359709083185058,1387461834872778928,2387412768605788060,2067453886185937455,13488040928351320845,17452627248949999030,13038799930370683618,17956805486643887183,4755043852945167241,3682655698436895155,1446889070610035739,4123502388450505499,13183436472230760226,17505972304123992881,1065482015]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := [[w54,w3,w4,w2,w13,w32],[w28,w3,w4,w2,w13,w32,w55],[w127,w28,w3,w4,w2,w13,w32],[w28,w3,w35,w4,w2,w13,w32],[w3,w35,w4,w2,w13,w32],[w28,w9,w3,w4,w2,w13,w32],[w28,w10,w3,w4,w2,w13,w32],[w28,w58,w3,w4,w2,w13,w32],[w28,w3,w4,w2,w13,w32,w63],[w59,w28,w3,w4,w2,w13,w32],[w28,w64,w3,w4,w2,w13,w32],[w28,w3,w34,w2,w13,w32],[w28,w3,w34,w13,w32],[w28,w3,w89,w2,w13,w32],[w28,w3,w4,w128,w2,w13,w32],[w129,w28,w3,w4,w2,w13,w32],[w86,w3,w4,w2,w13,w32],[w10,w9,w3,w4,w13,w32],[w153,w3,w4,w2,w13,w32],[w133,w9,w3,w4,w2,w13,w32],[w133,w3,w4,w2,w13,w32],[w9,w58,w3,w4,w2,w13,w32],[w64,w9,w3,w4,w2,w13,w32],[w9,w3,w34,w4,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 266) (nx := s10_x_5) (decHints s10_P 431 [16430806069833741839,2278185589422626288,13335018793053711272,17536914084277891248,15804807964813020534,9363658700195761931,1302160357796727327,3766131966285576031,4588526041113244409,17523411810888864756,12985904070596046130,1094921390405147929,17373812824781841403,2238884638169571265,2288094403977388286,1305402051440222047,214271843831493106,1964051889882667793,8769704197501624132,6129808049733752813,4547426100279900735,17589728083690000828,6860663450254960083,10878831738847437814,2288376053353544303,18117899885058653662,13898896873426403269,3743097599435275217,4598722016210534172,224706183617815544,3201825410106999600,4689588561758854415,17990181298020365875,1365547379948134948,7040845232600643126,2517568644585900356,17741072243215254576,10644812987175731287,2441004573289295875,1319345939037769524,17981481808251901681,310525104768511766,16147357495314023759,4845955886917763650,3414588412463551284,4570965536629058641,18358361200603289102,1636]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := [[w9,w3,w89,w4,w2,w13,w32],[w129,w9,w3,w4,w13,w32],[w122,w3,w4,w2,w13,w32],[w154,w3,w4,w2,w13,w32],[w10,w3,w4,w2,w13,w67],[w3,w4,w2,w13,w67],[w10,w3,w68,w4,w2,w13,w32],[w10,w3,w68,w4,w2,w13],[w3,w68,w4,w2,w13,w32],[w3,w68,w4,w2,w13],[w10,w58,w3,w4,w2,w13,w32],[w10,w64,w3,w4,w2,w13,w32],[w10,w3,w34,w4,w13,w32],[w10,w3,w89,w4,w2,w13,w32],[w10,w3,w4,w128,w13,w32],[w109,w58,w3,w4,w2,w13,w32],[w91,w58,w3,w4,w2,w13,w32],[w91,w3,w4,w2,w13,w32],[w153,w58,w3,w4,w2,w13,w32],[w155,w58,w3,w4,w2,w13,w32],[w155,w3,w4,w2,w13,w32],[w64,w58,w3,w4,w2,w13,w32],[w64,w58,w3,w4,w2,w13],[w58,w3,w4,w2,w13,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 266) (nx := s10_x_5) (decHints s10_P 482 [17762185871428355827,9155264657488819319,4567527707645447688,3680638349456113713,574712488332976438,7025393847293142562,1238498377532743523,3796597422706700342,17309081797682634592,1009733219931256866,7697179738689369603,16293603301531889910,16158391992895241985,16162069068573974657,233117084746474273,4770634470431338571,11461951264728828738,12101235060633519119,16153292563627033280,10732083086163444673,14033994631129481062,14106118671250623219,4338285908784825026,199085286448415430,2878435955751209760,7138520079644443700,684269195475505535,4567731886775838707,17802556356640699463,2004241745975391975,5656313646195652594,1017872542341400116,1460016954989404211,11804756043796512639,4885065433066698415,12239114572310501684,648483001607359226,2615237081266380762,243496901306680139,237286995969420025,1796973498093729283,12698165849310270178,2806356163538751236,3373441458540442479,14625580909405993903,136325122]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := [[w58,w3,w34,w4,w2,w13,w32],[w58,w3,w34,w4,w13,w32],[w25,w58,w3,w4,w13,w32],[w58,w3,w89,w4,w2,w13,w32],[w58,w3,w89,w4,w2,w13],[w156,w58,w3,w4,w2,w13],[w3,w34,w4,w13,w32,w63],[w3,w94,w4,w2,w13,w32],[w3,w49,w4,w2,w13,w32],[w3,w49,w2,w13,w32],[w3,w4,w119,w13,w32],[w3,w4,w2,w69,w32],[w59,w64,w3,w4,w2,w13],[w59,w3,w34,w4,w13,w32],[w59,w3,w89,w4,w2,w13],[w54,w64,w3,w4,w2,w13,w32],[w64,w56,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 266) (nx := s10_x_5) (decHints s10_P 444 [15776729909330786163,12265398555267262704,6031364003210129633,7998490778095628911,4300849592807960578,4630742456140265722,12949433437386947072,737362661645446995,860344886516036528,16937503896682573695,13775369689317962010,11795965372406935219,16078101018701264527,1216677829385190624,18150058144045245777,13812786395229818875,13764601417647456319,6561761927227248660,4615675800932695473,5471973680686336260,943136659566921728,10308705321040571243,7715266050656583754,17870813417055476720,16725820182574608141,4504127732488085025,7396306839196795362,12173262923759488015,16287301045824946656,1089691188324327938,9358616296903796766,1006240091254940222,17951170191638114159,9275429413920563339,3461844106035726344,386173429080918671,15954846469970457647,3390660278269178927,483063199528141556,1322697250460011663,10519721900418064910,484277706700636011,16072941453516475535,14698552760663670768,18158160805262901227,16315023]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := [[w56,w3,w4,w2,w13,w32],[w154,w64,w3,w4,w2,w13,w32],[w64,w3,w4,w138,w13,w32],[w64,w95,w3,w4,w2,w13,w32],[w64,w95,w3,w4,w13,w32],[w95,w3,w4,w2,w13,w32],[w95,w3,w4,w13,w32],[w64,w3,w34,w4,w2,w13,w32],[w64,w3,w34,w4,w13,w32],[w25,w64,w3,w4,w13,w32],[w64,w3,w89,w4,w2,w13,w32],[w3,w4,w38,w2,w13,w32],[w77,w3,w4,w2,w13,w32],[w3,w75,w4,w2,w13,w32],[w66,w3,w4,w2,w13,w32],[w3,w34,w89,w2,w13,w32],[w3,w34,w4,w128,w13,w32],[w129,w3,w34,w4,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 266) (nx := s10_x_5) (decHints s10_P 516 [11472359161750884897,1085641513137987392,10327018584518282129,11461926098570021874,2880245755175563441,12721521020603662384,12698166006146069176,2157400271966189812,3766962325881290928,13545691251168264672,18414964840003767179,702285081461112861,13331606057288764299,7133757885657647416,17510009589805024139,4087214436995446281,17756901574707493771,12682576061314874259,8152379355261880,1733665348956195766,16100388318144902211,854541121073672465,6108223645942487311,13326194110412595823,804443116966035680,289427872946446084,14198460989393125552,796577959425037508,2085195153757297484,8012879184073320698,14938986314229626687,17965412591895385971,3984829285807583517,10454900313234151235,15526460840390260559,17831141700626510718,1287942760646375284,7852310724648105532,17798278971910194067,90376424627097885,6877059819888514884,8669271437723479816,9006024766372990720,4641239237426214927,391657175796236866,16149434465923318788,4827923943976138065,3611950462674215220,5982188354174836755,63332681251614788,5812831688028196867,264380611573904196,11231280]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := [[w74,w3,w34,w4,w13,w32],[w3,w34,w4,w38,w13,w32],[w77,w3,w34,w4,w13,w32],[w106,w3,w34,w4,w13,w32],[w3,w75,w34,w4,w13,w32],[w3,w34,w4,w13,w32,w65],[w76,w3,w34,w4,w13,w32],[w66,w3,w34,w4,w13,w32],[w3,w34,w89,w13,w32],[w109,w3,w89,w4,w2,w13,w32],[w3,w89,w4,w31,w2,w13,w32],[w3,w4,w31,w2,w13,w32],[w85,w3,w89,w4,w2,w13,w32],[w85,w3,w4,w2,w13,w32],[w54,w3,w89,w4,w2,w13,w32],[w3,w75,w89,w4,w2,w13,w32],[w131,w3,w89,w4,w2,w13,w32],[w131,w3,w4,w2,w13,w32],[w3,w140,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 266) (nx := s10_x_5) (decHints s10_P 513 [2161379624639062899,14943539430253998930,15921329021186870844,8590401675847527523,17662887335990098271,17662960814424934396,13987605750073504285,6072838115678172928,17815432942616672079,16692019890406810141,16101767187013268720,1103803437792063537,2158069960147154231,7197348084864638755,17745059887207900012,16096742424364310384,5971973175130404657,14436519074149535,8032131411017506659,3593591590807988987,8842544150137761801,1158573011564174832,1011957375301911813,17727027066107081183,8007927009777464633,771807685660118111,1013083277146316656,8301673770235556164,774613630824231391,16102707810927136624,2161392981529980993,4746603920320749490,6061269237265341938,10338278912910836191,4746608132334612488,3593597003010146375,1433574175204826890,4746524665515861262,6987407248504782792,1387635494831783743,4248723353020773810,18270835346190300463,4908351638861910760,17667501784357080667,5976608273256003922,13986282543844275503,4746578439881104895,3613785832544845765,16085804395333894623,12763792206749211969,3407808194687596214,3390765410465833718,18078607721237360870,505639138087788384,2158223609685104371,17943221701653165044,276397519013127181,802203892536178179,18280411118833340171,10395438397340521757,9226504623103736200,524840]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := [[w157,w3,w4,w2,w13,w32],[w3,w135,w4,w2,w13,w32],[w145,w3,w4,w2,w13,w32],[w3,w132,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 266) (nx := s10_x_5) (decHints s10_P 128 [10991321042744625954,2486136571421139218,17371318206489036927,10991320783132872656,17429634829662495810,9840439971148665121,612697297427514409,7953195379865022504,4726678446582817312,2882911241752217108,2]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := ((s10_d_6_0 ++ (s10_d_6_1 ++ s10_d_6_2)) ++ ((s10_d_6_3 ++ s10_d_6_4) ++ (s10_d_6_5 ++ s10_d_6_6)))
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append s10_l_6_0 (LevelN_append s10_l_6_1 s10_l_6_2)) (LevelN_append (LevelN_append s10_l_6_3 s10_l_6_4) (LevelN_append s10_l_6_5 s10_l_6_6)))
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 130 = s10_d_6.length := by decide +kernel
def s10_d_7_0 : List (List Nat) := [[w0,w3,w4,w2,w13,w32],[w28,w3,w4,w2,w13,w32],[w9,w3,w4,w2,w13,w32],[w10,w3,w4,w2,w13,w32],[w58,w3,w4,w2,w13,w32],[w3,w4,w2,w13,w32,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 130) (nx := s10_x_6) (decHints s10_P 382 [5166890035040596449,17933069364804033661,11186396252401746480,15047601565688626108,14717291760088858868,1851508442263007099,3402456441405165855,2976788862911535450,3321881719894649423,3598909511197376047,4755043717830998863,2251326893713348321,14055243939341201846,3117915150332539233,17551286476150350073,7402934785869357298,1090137969282403887,16491132965762626226,6857611136151282353,1581577249308827648,7048993518650065588,15648677262069293361,10516163760684349142,15523685784386306290,12890517042913243084,4998714411829352146,17487731160600431119,5070846940892496033,15149843231403944734,3436799978925826472,16197624041584198671,2281703766970718593,2885695223906698227,2266431080901781055,2270061372711759884,1012193564486189310,14420739881986994688,4504128170168266960,2165615865043772402,76034700454274024,16303279424225282078,972853142162]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := [[w59,w3,w4,w2,w13,w32],[w64,w3,w4,w2,w13,w32],[w3,w34,w4,w2,w13,w32],[w3,w34,w4,w13,w32],[w25,w3,w4,w13,w32],[w3,w89,w4,w2,w13,w32],[w156,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 130) (nx := s10_x_6) (decHints s10_P 372 [10660619693857049634,3373233788906512431,15051761259462492713,16302610503504934580,2587351019574953458,2318826600325327935,797342555872045102,12029373638368023537,14266119072006488132,17350978884033477784,6192456150941371200,6849459428270786504,9272998498267971368,802226741095201803,4044936298850319368,3319667251863746332,17430514897889545551,16543161877971009651,16277688145562104722,4747116100087321666,6849483753635778117,18261873228787897423,15979318919843471846,17604357987134339903,8003268041318035284,6071205370882498064,5692780765857584356,10189378648571977232,15672271549971822463,16546770390332812826,1247431066693657073,18419511648096255762,8008793088017667495,2323383596294172176,12614067431009412354,16543131289795039760,3395469911995507090,2586524216129478942,255262]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := [[w3,w4,w128,w2,w13,w32],[w129,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_2 : LevelN true s10_T 7 s10_d_7_2 := levelStep_fast (nl := 130) (nx := s10_x_6) (decHints s10_P 121 [16946499142482355916,3130836472939541220,17586802907711275552,193908974682235922,13199784465389469730,3117655206623765650,3206296997544730658,9408655472143180046,5642841639411290338,4747404821040873823,2171493581059936095,530163284869604]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (s10_d_7_0 ++ (s10_d_7_1 ++ s10_d_7_2))
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append s10_l_7_0 (LevelN_append s10_l_7_1 s10_l_7_2))
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 15 = s10_d_7.length := rfl
def s10_d_8 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 15) (nx := s10_x_7) (decHints s10_P 34 [13972837050383864219,17589330350986621177,15269770928523743489,513019203]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 2170205185142300190
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,16]
def s11_QM : List Nat := [1,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,1,2,5]]
def s11_d_1 : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w3,w1,w2],[w1,w2],[w158,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 3 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 3) (nx := s11_x_2) (decHints s11_P 5 [274960]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3182967604875373612
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32]
def s12_QM : List Nat := [1,2,16,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 31 3 5 32 1057 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3]]
def s12_d_1 : List (List Nat) := [[w4,w159],[w160,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 2 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w4,w1,w2],[w158,w4,w2],[w9,w4,w2],[w10,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 2) (nx := s12_x_1) (decHints s12_P 2 [16]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 4 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 4) (nx := s12_x_2) (decHints s12_P 4 [12816]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 552825289704212396
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[1,3,0],false),(14757395258967641292,3,[3,2,0],true),(71777214294589695,3,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,1,2)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(1,[(0,0,2)]),(0,[(2,0,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128,256,512,1024]
def s13_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[1,2,3,0,7,4,5,13,10,11,8,6,12,9,14,16],[17,18,19,15,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44]]
def s13_d_3 : List (List Nat) := [[w3,w161,w24,w13],[w3,w162,w24,w13],[w163,w26,w24,w13],[w164,w163,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [4]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 4 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w3,w4,w2,w5,w13],[w3,w4,w2,w13,w165],[w3,w4,w2,w13,w166],[w167,w3,w4,w2,w13],[w168,w7,w4,w2,w13],[w3,w4,w2,w161,w13],[w29,w3,w2,w24,w13],[w25,w29,w3,w2,w13],[w29,w3,w4,w2,w169],[w29,w3,w4,w2,w170],[w3,w4,w2,w162,w13],[w168,w3,w2,w24,w13],[w168,w25,w3,w2,w13],[w168,w3,w4,w2,w169],[w168,w171,w3,w4,w2],[w168,w3,w4,w2,w170],[w168,w172,w3,w4,w2],[w163,w3,w4,w2,w13],[w163,w4,w2,w13],[w164,w3,w4,w2,w13],[w163,w3,w2,w24,w13],[w163,w2,w24,w13],[w173,w2,w24,w13],[w3,w2,w174,w24,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 51 [12916773663894017538,1885359681409389360,16461265923201885200,573260832]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w164,w3,w2,w24,w13],[w175,w3,w4,w2,w13],[w176,w3,w4,w2,w13],[w177,w3,w4,w2,w13],[w177,w4,w2,w13],[w3,w4,w2,w178,w13],[w179,w3,w4,w2,w13],[w179,w4,w2,w13,w170],[w179,w4,w2,w13],[w180,w4,w2,w13,w170],[w181,w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 12 [4049511291494919]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ s13_d_4_1)
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 s13_l_4_1)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 35 = s13_d_4.length := by decide +kernel
def s13_d_5 : List (List Nat) := [[w158,w3,w4,w2,w13],[w7,w3,w4,w2,w13],[w29,w3,w4,w2,w13],[w168,w3,w4,w2,w13],[w3,w4,w2,w24,w13],[w3,w2,w24,w13],[w25,w3,w2,w13],[w3,w4,w2,w13,w169],[w171,w3,w4,w2,w13],[w3,w4,w2,w13,w170],[w172,w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 35) (nx := s13_x_4) (decHints s13_P 233 [1022407902742253104,8193511181293519362,1162495300572668693,6578410015859873163,8768792286824215915,13452502035583775537,13925167498849533115,72389660023921696,1014454657051787778,336438144639585340,89511774843429134,2167000746945536286,2440989633627777824,13983169006215962912,3293538783224409034,4597838557320577536,1517169924287696183,1014719627994026261,4648214453]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 11 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 11) (nx := s13_x_5) (decHints s13_P 26 [4252369033928718384,1707263405923283083,155]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 12046936591486112
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,7,10,11,14,15,17,19,21],[0,1,2,3,4,6,8,9,12,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,128,1024,2048,16384,32768,131072,524288,2097152]
def s14_QM : List Nat := [1,2,4,8,16,64,256,512,4096,8192,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_7 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [118752]) s14_cfg (LevelN_nil true s14_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 17958289060908280
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,6,7,10,11,14,15,16,17,18,19,20,21],[0,1,2,8,9,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,64,128,1024,2048,16384,32768,65536,131072,262144,524288,1048576,2097152]
def s15_QM : List Nat := [1,2,4,256,512,4096,8192,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_7 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [135136]) s15_cfg (LevelN_nil true s15_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 200976200024851146
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,64,128,512]
def s16_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,1,3]]
def s16_d_3 : List (List Nat) := [[w7,w4,w2,w13],[w182,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 4 [12816]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 3237011625050123500
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s17_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1504]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 12385087956713516
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32]
def s18_QM : List Nat := [1,2,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 8191 3 13 8192 67117057 549755813887 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2016]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 623758066183571624
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [8,32,128,2048]
def s19_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 4095 4 12 4096 68736258049 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 215613122155512574
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,512]
def s20_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 12316407014408104684
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12649795381162220
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s22_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (281470681808895,4,[2,1,0,3],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (14757395258967641292,3,[4,3,2],true) := mkSlice (w := 2) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (4919131752989213764,3,[4,3,2],true) := mkSlice (w := 2) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (9838263505978427528,3,[4,3,2],true) := mkSlice (w := 3) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (93823560602965,3,[2,1,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_14 : SliceProp true s22_R s22_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_15 : SliceProp true s22_R s22_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s22_B s9_B s9_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,6,[2,1,3,4],false),(6148914691236517205,5,[1,2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(47851476196393130,4,[1,2,4],false),(12297641735351828480,4,[1,2,3],false),(71776119077928960,4,[0,1,2],false),(3689348814741910323,4,[2,0,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[2,1,0,3],false),(14757395258967641292,3,[4,3,2],true),(4919131752989213764,3,[4,3,2],true),(9838263505978427528,3,[4,3,2],true),(93823560602965,3,[2,1,3],false),(3472328296227680304,3,[0,3,4],false),(67555025218437360,3,[0,1,4],false)]
set_option maxRecDepth 16384 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_15
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(6,[(2,0,1)]),(0,[(0,0,3)]),(4,[(0,1,2)]),(0,[(0,0,1)]),(0,[(0,0,1),(1,4,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,12,13,14,15,18,19,21],[0,1,4,8,9,10,11,16,17,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,64,128,4096,8192,16384,32768,262144,524288,2097152]
def s22_QM : List Nat := [1,2,16,256,512,1024,2048,65536,131072,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 21 21 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[6,4,2,14,1,3,7,0,8,5,11,10,15,13,9,16],[21,23,24,32,12,22,27,28,25,26,42,30,31,17,33,34],[35,38,39,43,44,29,18,36,37,40,41,20,45,46,47,49],[52,53,19,48,50,51,54,55,56,57]]
def s22_d_3 : List (List Nat) := [[w2,w169,w183,w32],[w128,w2,w165,w169],[w4,w184,w128,w13],[w185,w158,w2,w13],[w186,w3,w4,w187],[w188,w169,w170,w32],[w189,w185,w2,w13],[w186,w3,w169,w170]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 8 = s22_d_3.length := rfl
def s22_d_4_0 : List (List Nat) := [[w190,w2,w13,w169,w32],[w4,w2,w13,w183,w32],[w191,w4,w2,w13,w32],[w2,w165,w169,w32],[w192,w4,w2,w165,w32],[w4,w184,w2,w13,w32],[w4,w128,w2,w13,w165],[w158,w128,w2,w13,w169],[w193,w4,w2,w13,w32],[w2,w194,w169,w32],[w168,w4,w2,w187,w32],[w3,w2,w187,w169,w32],[w195,w4,w2,w187,w32],[w3,w4,w2,w196,w187],[w197,w3,w4,w2,w187],[w185,w3,w4,w2,w13],[w186,w3,w4,w2,w13],[w188,w2,w13,w169,w32],[w189,w2,w169,w170,w32],[w189,w128,w2,w13,w169],[w3,w198,w169,w170,w32],[w3,w2,w199,w169,w170],[w3,w200,w2,w13,w169],[w3,w128,w2,w169,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 8) (nx := s22_x_3) (decHints s22_P 31 [7731285328453655387,1953341829691435947,5430193171809950634,212908971]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w185,w3,w2,w13,w169],[w186,w3,w2,w13,w169]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 8) (nx := s22_x_3) (decHints s22_P 2 [52155]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4 : List (List Nat) := (s22_d_4_0 ++ s22_d_4_1)
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append s22_l_4_0 s22_l_4_1)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 26 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w4,w190,w2,w13,w32],[w4,w2,w13,w165,w32],[w158,w2,w13,w169,w32],[w182,w158,w2,w13,w32],[w192,w158,w4,w2,w13,w32],[w158,w4,w128,w2,w13],[w129,w158,w4,w2,w13],[w4,w202,w2,w13,w32],[w4,w2,w13,w194,w32],[w9,w2,w13,w169,w32],[w182,w9,w2,w13,w32],[w9,w4,w128,w2,w13],[w129,w9,w4,w2,w13],[w168,w34,w4,w2,w13,w32],[w168,w4,w128,w2,w13],[w3,w4,w2,w13,w187,w32],[w3,w4,w2,w187,w32],[w3,w34,w2,w13,w169,w32],[w164,w3,w4,w2,w32],[w3,w4,w2,w203,w13],[w3,w4,w2,w204,w13],[w182,w3,w2,w169,w32],[w3,w4,w198,w2,w13,w32],[w3,w4,w128,w2,w13,w169]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 26) (nx := s22_x_4) (decHints s22_P 269 [3943662625099549559,13668830687937630387,6560384648247752382,13596709298059587851,1014208634050098708,3655116072789164259,11036931339731217339,12732595661276334899,1888041834040208176,12805829070659719436,797431915118007361,3679055083408593675,12876276849329782298,12806428886684113201,13556331933745657905,15000251211735313195,3703739769284751808,1568593209265961997,4503793941249403066,9684238565949049611,2477931239323120056,3649165431550292250,14716411980931683254]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w3,w4,w2,w13,w199],[w189,w2,w13,w169,w32],[w3,w2,w169,w170,w32],[w3,w198,w2,w13,w169,w32],[w3,w128,w2,w13,w169],[w3,w2,w13,w199,w169],[w182,w205,w2,w13,w32],[w182,w192,w3,w2,w32],[w182,w3,w128,w2,w13],[w3,w206,w4,w2,w13,w32],[w3,w4,w2,w13,w207],[w3,w4,w128,w2,w208,w13],[w3,w4,w128,w2,w13,w201]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 26) (nx := s22_x_4) (decHints s22_P 136 [2162769814726773515,12760862731793062971,3522009848245371056,12817299669630811153,631220460317637480,13839222730478695420,12684874540839177225,721377213689826217,3576389228699934992,3328688101502556942,9811993068376556336,2747347508416992]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ s22_d_5_1)
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 s22_l_5_1)
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_5 : 37 = s22_d_5.length := by decide +kernel
def s22_d_6_0 : List (List Nat) := [[w158,w4,w2,w13,w32],[w9,w4,w2,w13,w32],[w168,w4,w2,w13,w32],[w3,w34,w4,w2,w13,w32],[w3,w4,w2,w24,w13,w32],[w25,w3,w4,w2,w13,w32],[w209,w3,w4,w2,w13,w32],[w3,w4,w2,w13,w169,w32],[w3,w2,w13,w169,w32],[w182,w3,w4,w2,w13,w32],[w182,w3,w2,w13,w32],[w3,w89,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 37) (nx := s22_x_5) (decHints s22_P 443 [7270124008558706919,10815313601016935947,13518094326943649977,16649329209532059947,910193881613255744,3103464042613379523,4702931297662441867,3034199926625956190,43166834593730622,15219465542288490978,2769094497383900359,12913628169125975394,12229392053373010096,9376749949951837830,9608533999696200120,7039830894011541348,13296437836221666914,4903162572604072369,4263275413214032055,9703491080846785365,1879884176800234118,1992498965877191714,13993211868751225386,5787636408078076552,3251057842896027909,1993560876934898401,11313573307168457936,7521614210970763744,1375768520143733347,2162343214289663522,18096417038160429874,2167324464470105602,4747389971812700642,6127590080933939095,6981987167212025478,329019]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 : List (List Nat) := [[w210,w3,w4,w2,w13,w32],[w3,w4,w2,w13,w170,w32],[w192,w3,w4,w2,w13,w32],[w3,w4,w128,w2,w13,w32],[w3,w4,w128,w2,w13],[w129,w3,w4,w2,w13],[w211,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 37) (nx := s22_x_5) (decHints s22_P 240 [2306614351975761780,12746700838108445014,8175287334440808787,1020103414209723683,12706068301864902152,2891991173121012801,15146135587648505168,5134870063684397093,267584388249260727,16537780941976064944,11435398980927049859,200842889219193147,3725564564750906057,64465274276676488,5964988027020262381,10402914683382262046,7226041516209223811,3139789052369524362,61606857112]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6 : List (List Nat) := (s22_d_6_0 ++ s22_d_6_1)
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append s22_l_6_0 s22_l_6_1)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 19 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 19) (nx := s22_x_6) (decHints s22_P 39 [16675525926426358247,913328213193504690,14005152657733890588,40852768775628]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 3237222404865191072
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,7,[2,1,3,4],false) := mkSlice (w := 1) s23_B s2_B s2_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,7,[2,1,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[5,7,10,11,13,14,15,18,19,21,22,23,26,27,29],[0,1,2,3,4,6,8,9,12,16,17,20,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,128,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912]
def s23_QM : List Nat := [1,2,4,8,16,64,256,512,4096,65536,131072,1048576,16777216,33554432,268435456,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [118752]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 2893606913523066920
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [8,32]
def s24_QM : List Nat := [1,2,4,16,64,128]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 63 2 6 64 65 4095 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,3,2]]
def s24_d_1 : List (List Nat) := [[w0,w9],[w7,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 2 = s24_d_1.length := rfl
def s24_d_2 : List (List Nat) := [[w0,w3,w2],[w7,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 2) (nx := s24_x_1) (decHints s24_P 2 [16]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 2 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (decHints s24_P 4 [4896]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 210546495264129772
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,512]
def s25_QM : List Nat := [1,2,16,256,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2]]
def s25_d_5 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 9 [530506187805152]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 13229229419200490
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,6,[1,3,2,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21],[0,2,4,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152]
def s26_QM : List Nat := [1,4,16,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [126944]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 4538571777592016636
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s27_QM : List Nat := [1,2,256,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [53216]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 4485090715960753726
def s28_R : List Nat := [0,1,2]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,16,32]
def s28_QM : List Nat := [1,64,128]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 7 5 3 8 4681 32767 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,0,3,2]]
def s28_d_1 : List (List Nat) := [[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_1 : LevelN true s28_T 1 s28_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 0) rfl rfl (by decide +kernel)
def s28_x_1 := toC16 s28_d_1
theorem s28_n_1 : 1 = s28_d_1.length := rfl
def s28_d_2 : List (List Nat) := [[w4,w1,w2],[w7,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_2 : LevelN true s28_T 2 s28_d_2 := levelStep_fast (nl := 1) (nx := s28_x_1) (decHints s28_P 1 [0]) s28_cfg s28_l_1 s28_n_1 rfl (by decide +kernel)
def s28_x_2 := toC16 s28_d_2
theorem s28_n_2 : 2 = s28_d_2.length := rfl
def s28_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 2) (nx := s28_x_2) (decHints s28_P 4 [801]) s28_cfg s28_l_2 s28_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 3380566053639302890
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s29_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s29_B s9_B s9_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s29_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,4,3]]
def s29_d_4 : List (List Nat) := [[w3,w4,w20,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [2]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 1) (nx := s29_x_4) (decHints s29_P 8 [155216386528]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 49392123915500
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s30_B s7_B s7_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s30_QM : List Nat := [1,2,16,256,512,4096,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [3552]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 1079191527864536826
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s31_B s12_B s12_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s31_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1504]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 48110917990935712
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,5,[2,1,4,3],false) := mkSlice (w := 1) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,5,[2,1,4,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[5,7,10,11,13,14,15,17,19,21,23],[0,1,2,3,4,6,8,9,12,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [32,128,1024,2048,8192,16384,32768,131072,524288,2097152,8388608]
def s32_QM : List Nat := [1,2,4,8,16,64,256,512,4096,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [1504]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 287671815721845758
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s33_B s11_B s11_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s33_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2272]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 790393795055717112
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s34_B s28_B s28_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,16,32,64,128,512,2048]
def s34_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [1504]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 774630955838081728
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s35_B s12_B s12_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [64,128,512,2048]
def s35_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 4095 4 12 4096 68736258049 281474976710655 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [1504]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 2929636260306233512
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s36_B s1_B s1_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [8,32,128,2048,8192]
def s36_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [2016]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 12297899845706508992
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s37_B s21_B s21_L (by decide +kernel)
def s37_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[6,7,9,11,13,14,15,17,19,21,23,25,27,29,31],[0,1,2,3,4,5,8,10,12,16,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [64,128,512,2048,8192,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s37_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 12304021926451391168
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s38_B s5_B s5_L (by decide +kernel)
def s38_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [64,128,512,2048,8192,32768]
def s38_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_3 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 12948046500200494
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_Z : List SliceD := []
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := fun _ h => by cases h
def s39_C : List (Nat × List (Nat × Nat × Nat)) := []
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide)) (by decide +kernel)
def s39_PM : List Nat := [2,4,8,32]
def s39_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 0 0 4095 4 12 4096 68736258049 281474976710655 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := []
def s39_d_3 : List (List Nat) := [[w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def stop_T : Nat := 1104875047078612480
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,9,13),(3,1,9),(4,4,20),(5,16,48)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,9,[3,4,5,0,2],false) := mkSlice (w := 2) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,3,5,0,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446462603027742720,8,[1,3,5,0,2],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[1,4,3,0,2],false) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,8,[1,4,3,2,5],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3689292520605548544,7,[3,5,0,2],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4919131752989213764,7,[3,4,2,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,4,5,0,2],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (14757170082422194176,6,[3,5,0,2],false) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3674993371882992384,6,[4,0,5,2],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14757395255531667456,6,[3,4,0,2],false) := mkSlice (w := 34) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (6148820867675914240,6,[1,2,5,3],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (6124988953138320640,6,[1,4,2,5],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4919056694140731392,5,[2,3,5],false) := mkSlice (w := 18) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (17361641481138401520,6,[1,4,3,5,0],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4294967295,6,[3,4,1,2,0],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18374686483949813760,5,[1,0,5,2],false) := mkSlice (w := 24) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4278255360,5,[1,4,0,2],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4294901760,5,[3,1,2,0],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3689348813882916864,5,[4,3,0,2],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (17361641477096079360,5,[1,4,3,0],false) := mkSlice (w := 36) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (858993459,5,[3,4,2,0],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1229782938247303441,5,[4,2,5,3],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (5787213827046133840,5,[1,4,3,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (6148914689804861440,5,[1,4,3,2],false) := mkSlice (w := 32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (13889313184910721216,5,[3,4,5,0],false) := mkSlice (w := 6) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (858980352,4,[3,2,0],false) := mkSlice (w := 16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (855651072,4,[4,0,2],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3674937296789962752,4,[0,5,2],false) := mkSlice (w := 24) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4278190080,4,[1,0,2],false) := mkSlice (w := 24) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (13889313181676863488,4,[3,4,0],false) := mkSlice (w := 38) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (6124895494649937920,4,[1,2,5],false) := mkSlice (w := 24) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (5787213825698693120,4,[1,4,3],false) := mkSlice (w := 36) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (4629771061636907072,4,[3,4,5],false) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1224997790627664128,4,[4,2,5],false) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1229764173535182848,4,[2,5,3],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (4919131751843889152,4,[3,4,2],false) := mkSlice (w := 34) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1085102592571150095,5,[3,4,5,1,0],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3435973836,4,[3,4,2,0],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (281470681808895,4,[3,1,0,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (281470681743360,4,[3,1,0,2],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (65535,4,[3,1,0,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (217020518514230019,4,[3,4,5,0],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (18374966855136706560,4,[1,0,4,2],false) := mkSlice (w := 40) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,4,1,0],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (1085086035472220160,4,[3,5,1,0],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,4,5,0],false) := mkSlice (w := 12) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (280375465082880,3,[1,0,2],false) := mkSlice (w := 40) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (65280,3,[1,0,2],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (14757170078986272768,3,[2,0,3],true) := mkSlice (w := 50) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (3689292519746568192,3,[2,0,3],true) := mkSlice (w := 48) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (3435921408,3,[3,2,0],false) := mkSlice (w := 18) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (217020518463700992,3,[3,4,0],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (217017207094444032,3,[3,5,0],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (6124988951712235520,3,[1,4,2],false) := mkSlice (w := 40) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (5764695485306654720,3,[1,4,5],false) := mkSlice (w := 12) stop_B s9_B s9_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,9,[3,4,5,0,2],false),(3689348814741910323,8,[4,3,5,0,2],false),(18446462603027742720,8,[1,3,5,0,2],false),(18446744069414584320,8,[1,4,3,0,2],false),(6148914691236517205,8,[1,4,3,2,5],false),(3689292520605548544,7,[3,5,0,2],false),(4919131752989213764,7,[3,4,2,5],false),(18374966859414961920,7,[1,4,5,0,2],false),(14757170082422194176,6,[3,5,0,2],false),(3674993371882992384,6,[4,0,5,2],false),(14757395255531667456,6,[3,4,0,2],false),(6148820867675914240,6,[1,2,5,3],false),(6124988953138320640,6,[1,4,2,5],false),(4919056694140731392,5,[2,3,5],false),(17361641481138401520,6,[1,4,3,5,0],false),(4294967295,6,[3,4,1,2,0],false),(18374686483949813760,5,[1,0,5,2],false),(4278255360,5,[1,4,0,2],false),(4294901760,5,[3,1,2,0],false),(3689348813882916864,5,[4,3,0,2],false),(17361641477096079360,5,[1,4,3,0],false),(858993459,5,[3,4,2,0],false),(1229782938247303441,5,[4,2,5,3],false),(5787213827046133840,5,[1,4,3,5],false),(6148914689804861440,5,[1,4,3,2],false),(13889313184910721216,5,[3,4,5,0],false),(858980352,4,[3,2,0],false),(855651072,4,[4,0,2],false),(3674937296789962752,4,[0,5,2],false),(4278190080,4,[1,0,2],false),(13889313181676863488,4,[3,4,0],false),(6124895494649937920,4,[1,2,5],false),(5787213825698693120,4,[1,4,3],false),(4629771061636907072,4,[3,4,5],false),(1224997790627664128,4,[4,2,5],false),(1229764173535182848,4,[2,5,3],false),(4919131751843889152,4,[3,4,2],false),(1085102592571150095,5,[3,4,5,1,0],false),(3435973836,4,[3,4,2,0],false),(281470681808895,4,[3,1,0,2],false),(281470681743360,4,[3,1,0,2],false),(65535,4,[3,1,0,2],false),(217020518514230019,4,[3,4,5,0],false),(18374966855136706560,4,[1,0,4,2],false),(1085102592318504960,4,[3,4,1,0],false),(1085086035472220160,4,[3,5,1,0],false),(17294086455919964160,4,[1,4,5,0],false),(280375465082880,3,[1,0,2],false),(65280,3,[1,0,2],false),(14757170078986272768,3,[2,0,3],true),(3689292519746568192,3,[2,0,3],true),(3435921408,3,[3,2,0],false),(217020518463700992,3,[3,4,0],false),(217017207094444032,3,[3,5,0],false),(6124988951712235520,3,[1,4,2],false),(5764695485306654720,3,[1,4,5],false)]
set_option maxRecDepth 16384 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_55
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(5,[(2,0,2)]),(3,[(2,0,3),(2,2,3)]),(5,[(0,0,3)]),(3,[(2,0,3),(0,2,4)]),(5,[(2,0,3)]),(3,[(2,0,3)]),(0,[(3,3,4)]),(1,[(3,3,4)]),(5,[(3,2,3)]),(42,[(0,0,3)]),(53,[(0,0,2)]),(0,[(3,3,4),(0,0,1)]),(0,[(3,3,4),(0,1,2)]),(0,[(2,0,3),(0,1,4)]),(3,[(2,2,3),(1,3,4)]),(0,[(2,0,3)]),(0,[(1,3,4),(0,5,0)]),(1,[(1,3,4),(0,5,1)]),(3,[(1,3,4),(0,5,2)]),(5,[(1,2,3),(0,4,0)]),(6,[(0,0,2)]),(3,[(2,2,3)]),(10,[(2,0,2)]),(49,[(3,1,2)]),(49,[(1,0,1),(0,3,2)]),(6,[(0,0,2),(0,1,3)]),(1,[(1,3,4)]),(3,[(1,3,4)]),(5,[(1,2,3)]),(3,[(2,2,3),(2,5,1)]),(3,[(1,1,3),(3,5,2)]),(5,[(1,1,2),(3,4,0)]),(3,[(3,1,4),(2,2,3)]),(5,[(3,1,3),(2,0,2)]),(0,[(2,0,3),(0,1,2)]),(49,[(1,0,1)]),(5,[(2,0,2),(1,2,3)]),(5,[(2,0,2),(1,1,3)]),(0,[(2,1,2),(2,0,3)]),(3,[(0,0,2),(1,3,4)]),(19,[(1,2,3),(0,4,1)]),(0,[(0,0,4)]),(0,[(3,0,4),(3,5,4)]),(3,[(0,2,4)]),(0,[(0,0,4),(0,1,2)]),(2,[(0,1,4),(1,2,3)]),(5,[(0,0,3),(1,1,2)]),(49,[(0,0,2)]),(5,[(0,0,3),(1,2,3),(1,1,2)]),(5,[(1,2,3),(1,1,2)]),(5,[(0,0,3),(1,2,3)]),(13,[(0,0,1),(1,3,2)]),(0,[(2,0,4)]),(6,[(2,0,2),(0,1,3)]),(2,[(2,1,4),(1,2,3)]),(5,[(2,0,3),(1,1,2)]),(49,[(3,0,2)]),(13,[(3,0,1),(3,3,2)]),(5,[(2,0,3),(1,2,3),(1,1,2)]),(5,[(2,0,3),(1,2,3)]),(0,[(2,0,4),(0,1,2)]),(0,[(0,1,4),(3,5,0)]),(0,[(0,1,4)]),(2,[(1,2,3)]),(5,[(1,1,2)]),(0,[(0,1,4),(0,1,2)]),(3,[(0,1,4)]),(11,[(0,1,2)]),(20,[(0,1,2)]),(35,[(0,0,2)]),(50,[(1,0,1),(0,3,2)]),(13,[(3,0,1)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,5,3)]),(3,[(1,1,3)]),(5,[(1,2,3),(3,4,0)]),(13,[(0,0,2)]),(13,[(3,0,2)]),(11,[(2,1,2)]),(3,[(1,3,4),(0,1,2)]),(0,[(0,0,1)]),(5,[(3,1,3),(1,2,3)]),(0,[(0,1,2),(3,5,4)]),(2,[(3,2,4)]),(3,[(3,1,4)]),(5,[(3,1,3)]),(0,[(0,1,2),(3,5,0)]),(3,[(3,1,2)]),(5,[(2,0,1)]),(50,[(1,0,1)]),(5,[(1,2,3),(1,1,3)]),(13,[(2,0,2)]),(6,[(0,1,3),(1,4,0)]),(13,[(1,1,2)]),(2,[(1,2,4)]),(5,[(1,1,3)]),(0,[(0,0,1),(0,5,2)]),(0,[(0,1,2),(0,5,0)]),(0,[(2,1,2)]),(32,[(0,0,2)]),(0,[(3,3,4),(0,5,0)]),(3,[(3,3,4),(0,5,2)]),(3,[(2,2,3),(0,5,4)]),(0,[(0,0,4),(2,5,3)]),(5,[(2,0,2),(0,4,3)]),(49,[(0,0,2),(2,3,1)]),(45,[(1,1,3)]),(53,[(1,1,2)]),(0,[(3,3,4),(3,5,0)]),(5,[(3,2,3),(3,4,0)]),(3,[(3,3,4)]),(52,[(0,0,2),(1,3,1)]),(0,[(3,3,4),(0,5,1)]),(5,[(3,2,3),(1,1,2)]),(44,[(1,1,3)]),(5,[(3,2,3),(2,0,2)]),(13,[(3,0,1),(1,3,2)]),(5,[(2,0,3),(2,0,2)]),(3,[(3,3,4),(2,2,3)]),(6,[(3,0,3)]),(1,[(2,2,3)]),(5,[(2,1,2)]),(6,[(3,0,3),(2,0,2)]),(3,[(3,3,4),(0,0,2)]),(0,[(3,3,4),(0,0,4)]),(0,[(3,3,4),(0,0,4),(0,1,2)]),(49,[(2,0,1)]),(0,[(2,0,4),(3,3,4)]),(0,[(2,0,4),(3,3,4),(0,1,2)]),(5,[(2,0,3),(3,2,3),(1,1,2)]),(5,[(2,0,3),(3,2,3)]),(0,[(3,3,4),(0,1,4)]),(0,[(3,3,4),(0,1,4),(0,1,2)]),(3,[(3,3,4),(0,1,2)]),(6,[(0,0,3),(3,4,2)]),(0,[(3,3,4),(0,0,2)]),(6,[(0,0,3)]),(53,[(0,0,2),(1,3,1)]),(3,[(3,3,4),(1,1,3)]),(5,[(1,1,2),(2,4,3)]),(5,[(3,2,3),(1,1,3)]),(13,[(1,0,2)]),(0,[(2,1,2),(3,3,4)]),(5,[(0,0,2)]),(5,[(0,0,2),(0,0,3)]),(3,[(0,2,3),(0,0,2)]),(3,[(0,2,3)]),(0,[(0,0,4),(0,1,4)]),(5,[(0,0,2),(1,4,1)]),(13,[(1,0,1)]),(50,[(0,0,2)]),(6,[(0,0,2),(0,1,2),(0,1,3)]),(27,[(0,0,2)]),(3,[(0,2,3),(0,2,4)]),(0,[(2,0,4),(3,5,1)]),(0,[(2,0,4),(0,1,4)]),(2,[(1,2,3),(0,5,1)]),(5,[(1,1,2),(0,4,0)]),(3,[(0,2,3),(1,5,1)]),(3,[(1,2,3),(0,5,4)]),(3,[(0,1,4),(1,1,3)]),(3,[(1,2,3),(1,1,3)]),(3,[(2,1,3),(1,5,3)]),(6,[(0,0,1),(0,4,3)]),(6,[(0,1,3),(0,4,0)]),(3,[(0,1,2),(1,5,3)]),(0,[(2,1,4)]),(3,[(1,2,3)]),(13,[(0,1,2)]),(3,[(2,1,2),(1,1,3)]),(3,[(2,2,3),(1,1,3)]),(3,[(2,1,3)]),(3,[(2,2,3),(2,1,3)]),(27,[(2,0,1)]),(13,[(2,1,2)]),(31,[(2,0,2)]),(0,[(2,1,3),(0,2,4),(2,0,3)]),(5,[(2,0,2),(1,1,2)]),(47,[(1,0,1)]),(6,[(0,0,1),(0,4,2)]),(3,[(2,2,3),(0,1,4)]),(0,[(2,0,3),(0,1,2),(0,1,4)]),(3,[(3,1,2),(2,2,3)]),(0,[(2,1,4),(2,0,3)]),(0,[(0,2,4),(2,0,3)]),(6,[(0,2,3)]),(6,[(0,2,3),(0,4,0)]),(0,[(2,2,4),(2,0,3)]),(13,[(3,1,2)]),(33,[(0,1,2)]),(32,[(3,0,2)]),(30,[(2,0,2)]),(10,[(3,2,3),(0,4,0)]),(12,[(0,1,3),(1,4,0)]),(3,[(2,2,3),(0,0,2)]),(0,[(2,0,3),(0,0,4)]),(3,[(2,2,3),(0,2,4)]),(3,[(2,2,4),(2,2,3)]),(31,[(1,0,1)]),(5,[(2,0,2),(2,4,3)]),(12,[(0,2,3)]),(0,[(1,1,3)]),(0,[(0,0,4),(1,1,3)]),(3,[(0,2,4),(1,1,3)]),(0,[(2,0,4),(1,1,3)]),(0,[(0,2,4),(1,1,3)]),(0,[(2,2,4),(1,1,3)]),(0,[(0,0,2),(1,1,3)]),(5,[(0,0,3),(1,4,2)]),(6,[(0,0,2),(0,1,2)]),(5,[(3,1,3),(3,4,0)]),(2,[(1,2,3),(0,5,4)]),(32,[(2,0,1)]),(3,[(2,1,3),(0,0,2)]),(13,[(1,1,2),(0,1,2)]),(3,[(2,1,3),(0,2,4)]),(44,[(2,1,3)]),(3,[(0,0,2)]),(3,[(2,2,4)]),(3,[(0,1,4),(1,5,3)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(0,[(0,0,2)]),(0,[(0,2,4)]),(5,[(2,1,2),(0,0,3)]),(3,[(0,0,2),(1,5,3)]),(6,[(3,0,2)]),(19,[(1,2,3)]),(5,[(1,1,2),(0,4,3)]),(3,[(0,0,2),(0,2,4)]),(3,[(2,2,4),(0,0,2)]),(3,[(0,2,4),(1,5,3)]),(0,[(0,0,4),(0,5,1)]),(30,[(3,0,1),(1,3,2)]),(0,[(0,0,4),(3,5,1)]),(0,[(0,0,4),(0,5,2)]),(0,[(0,0,2),(3,5,4)]),(0,[(0,0,4),(3,5,2)]),(0,[(0,0,4),(0,1,4),(0,1,2)]),(3,[(3,1,2),(0,2,4)]),(10,[(0,0,3),(1,1,2)]),(13,[(0,0,1),(3,3,2)]),(13,[(0,0,1),(1,1,2)]),(13,[(0,0,1)]),(0,[(2,1,4),(0,0,4)]),(3,[(3,2,4)]),(13,[(0,0,1),(1,0,1)]),(10,[(0,0,3)]),(0,[(2,1,2),(0,0,4)]),(6,[(0,1,3),(3,0,2)]),(30,[(1,1,2)]),(0,[(3,0,4),(1,5,3)]),(3,[(3,2,4),(1,5,3)]),(0,[(3,0,4),(3,5,2)]),(13,[(2,0,1),(3,3,2)]),(5,[(1,1,2),(3,0,3)]),(8,[(1,1,2),(3,0,3)]),(0,[(2,0,4),(1,5,3)]),(5,[(2,0,3),(1,4,2)]),(5,[(3,1,2)]),(0,[(2,0,4),(0,1,2),(0,1,4)]),(3,[(2,2,4),(1,1,3)]),(50,[(3,0,2)]),(0,[(0,1,4),(1,5,3)]),(31,[(1,0,2)]),(30,[(1,1,2),(0,3,0)]),(32,[(0,1,2)]),(10,[(0,1,3),(1,4,2)]),(3,[(3,1,4),(3,5,2)]),(3,[(0,1,2),(1,1,3)]),(0,[(0,1,4),(0,5,0)]),(0,[(0,1,4),(1,5,0)]),(0,[(3,0,1),(0,5,4)]),(5,[(2,0,3),(0,0,1)]),(0,[(0,2,4),(0,5,1)]),(0,[(0,1,2),(0,5,4)]),(0,[(0,1,4),(0,5,2)]),(0,[(0,1,4),(3,5,2)]),(0,[(0,1,4),(0,0,2)]),(0,[(0,0,2),(0,1,2)]),(49,[(1,0,2)]),(3,[(1,1,3),(0,5,4)]),(3,[(1,1,3),(0,5,2)]),(49,[(2,0,2)]),(10,[(0,0,1),(1,4,2)]),(49,[(1,1,2)]),(10,[(0,0,1)]),(0,[(2,1,4),(1,5,3)]),(0,[(2,1,4),(3,5,0)]),(3,[(2,1,4)]),(0,[(0,2,4),(0,1,2)]),(20,[(2,1,2),(1,1,3)]),(0,[(2,2,4),(1,5,3)]),(0,[(2,2,4)]),(0,[(2,2,4),(3,5,0)]),(0,[(2,2,4),(3,5,1)]),(0,[(2,2,4),(0,0,2)]),(0,[(2,2,4),(0,1,2)]),(0,[(0,0,1),(1,5,3)]),(29,[(1,0,1)]),(35,[(0,1,2)]),(0,[(3,0,1),(1,5,3)]),(3,[(2,1,2),(1,5,3)]),(3,[(2,1,2),(3,5,4)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,0,2),(3,5,1)]),(3,[(3,1,3)]),(5,[(3,1,3),(1,4,2)]),(5,[(1,1,3),(2,4,2)]),(0,[(0,1,2),(1,5,4)]),(0,[(3,0,1),(0,5,2)]),(0,[(0,1,2),(2,5,4)]),(0,[(0,1,2),(1,5,0)]),(0,[(2,1,2),(1,5,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,10,11,14,20,22,25,26,28,41,46,48,50,52,54,56],[1,4,6,8,12,13,15,16,18,24,29,31,34,40,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,1024,2048,16384,1048576,4194304,33554432,67108864,268435456,2199023255552,70368744177664,281474976710656,1125899906842624,4503599627370496,18014398509481984,72057594037927936]
def stop_QM : List Nat := [2,16,64,256,4096,8192,32768,65536,262144,16777216,536870912,2147483648,17179869184,1099511627776,1152921504606846976,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 370 370 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[11,17,18,15,16,12,31,29,32,13,20,23,49,21,7,14],[27,9,6,2,26,47,4,5,3,24,39,28,30,25,40,8],[33,10,1,0,37,44,35,103,45,50,245,22,162,54,19,134],[112,36,42,34,58,46,60,123,41,38,55,56,52,132,120,213],[51,127,53,81,111,306,43,91,125,109,113,84,77,99,66,133],[163,57,122,79,147,65,105,195,119,75,220,227,130,155,197,48],[275,59,234,87,370,206,102,64,76,373,375,284,229,249,391,208],[374,193,235,558,170,259,205,101,371,378,380,384,254,459,110,212],[177,151,224,377,385,462,465,182,372,376,383,386,414,422,439,457],[172,543,273,167,388,390,393,397,430,437,445,446,447,450,460,461],[641,642,379,389,395,415,418,419,436,454,483,542,576,594,606,651],[338,199,202,139,150,301,382,401,402,407,408,409,412,417,421,318],[431,340,444,452,453,455,458,463,469,471,475,485,492,512,513,522],[531,557,566,568,578,580,595,601,609,615,640,200,141,387,398,403],[405,416,426,427,433,441,448,472,478,500,539,540,561,562,569,588],[610,616,634,644,647,648,652,655,664,666,694,131,825,228,276,381],[320,392,396,399,404,406,410,411,420,423,432]]
def stop_d_1 : List (List Nat) := [[w212,w213]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_1 : LevelN true stop_T 1 stop_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 0) rfl rfl (by decide +kernel)
def stop_x_1 := toC16 stop_d_1
theorem stop_n_1 : 1 = stop_d_1.length := rfl
def stop_d_2 : List (List Nat) := [[w214,w215,w216],[w213,w217,w218],[w212,w2,w219],[w220,w221,w215],[w214,w222,w223],[w224,w225,w226],[w224,w215,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 1) (nx := stop_x_1) (decHints stop_P 7 [17897248146463469516,133]) stop_cfg stop_l_1 stop_n_1 rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 7 = stop_d_2.length := rfl
def stop_d_3_0 : List (List Nat) := [[w227,w2,w32,w228],[w20,w229,w230],[w231,w4,w232,w233],[w234,w4,w13,w233],[w235,w236,w237,w13],[w20,w2,w238,w239],[w20,w128,w238,w239],[w20,w240,w219,w241],[w20,w215,w219,w241],[w20,w240,w216,w219],[w214,w128,w225,w216],[w20,w215,w216,w219],[w242,w243,w2,w219],[w242,w2,w225,w219],[w244,w2,w225,w245],[w244,w2,w225,w246],[w128,w247,w225,w216],[w248,w247,w225,w32],[w244,w2,w247,w225],[w128,w2,w249,w239],[w2,w249,w238,w239],[w2,w249,w217,w219],[w2,w249,w238,w228],[w250,w243,w238,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 7) (nx := stop_x_2) (decHints stop_P 16 [14754671021338589279,13104570222877905652,13696197]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_1 : List (List Nat) := [[w2,w238,w218,w223],[w221,w217,w13,w219],[w221,w238,w13,w228],[w213,w217,w13,w219],[w213,w238,w13,w228],[w213,w251,w238,w218],[w2,w217,w218,w219],[w2,w238,w218,w228],[w236,w238,w252,w216],[w3,w217,w252,w216],[w3,w238,w252,w223],[w128,w2,w253,w239],[w2,w254,w225,w219],[w255,w2,w215,w219],[w256,w215,w219,w241],[w257,w2,w215,w219],[w2,w258,w225,w219],[w221,w240,w13,w216],[w2,w240,w218,w216],[w213,w236,w128,w218],[w213,w3,w229,w218],[w231,w128,w225,w216],[w220,w128,w221,w225],[w221,w13,w215,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 7) (nx := stop_x_2) (decHints stop_P 24 [5752211410962404343,1959613101617697021,17419659460272717119,30661601210338]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_2 : List (List Nat) := [[w221,w225,w215,w216],[w259,w221,w225,w216],[w260,w128,w225,w216],[w220,w2,w215,w219],[w2,w218,w215,w216],[w256,w215,w216,w219],[w2,w218,w222,w223],[w251,w214,w222,w216],[w214,w229,w218,w216],[w214,w128,w218,w223],[w261,w229,w218,w216],[w261,w128,w218,w223],[w3,w240,w262,w216],[w3,w240,w252,w216],[w2,w240,w263,w216],[w128,w2,w263,w239],[w250,w3,w240,w216],[w264,w3,w2,w216],[w250,w3,w128,w239],[w224,w13,w265,w226],[w224,w128,w225,w216],[w2,w263,w215,w216],[w231,w4,w263,w226],[w266,w2,w225,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_2 : LevelN true stop_T 3 stop_d_3_2 := levelStep_fast (nl := 7) (nx := stop_x_2) (decHints stop_P 39 [13285352938700921135,14741110308011701713,3444220144733877567,6759001801783377097,17677155569073594205,9655488786511900549,1428029007]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_3 : List (List Nat) := [[w267,w2,w225,w219],[w224,w225,w32,w268],[w244,w269,w225,w219],[w244,w270,w225,w219],[w244,w260,w2,w241],[w244,w2,w271,w219],[w244,w272,w2,w219],[w273,w2,w274,w219],[w266,w275,w2,w219],[w244,w2,w274,w219],[w244,w260,w2,w216],[w221,w225,w276,w216],[w244,w277,w225,w219],[w244,w278,w225,w219],[w279,w2,w218,w223],[w244,w2,w280,w219],[w244,w260,w2,w219],[w281,w2,w225,w219],[w244,w282,w225,w219],[w244,w283,w225,w219],[w284,w285,w286,w287],[w284,w2,w285,w239],[w224,w225,w32,w287],[w288,w2,w225,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_3 : LevelN true stop_T 3 stop_d_3_3 := levelStep_fast (nl := 7) (nx := stop_x_2) (decHints stop_P 11 [13102729864439783215,16695376074193]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_4 : List (List Nat) := [[w289,w2,w263,w239],[w244,w2,w263,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3_4 : LevelN true stop_T 3 stop_d_3_4 := levelStep_fast (nl := 7) (nx := stop_x_2) (decHints stop_P 0 []) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3 : List (List Nat) := ((stop_d_3_0 ++ stop_d_3_1) ++ (stop_d_3_2 ++ (stop_d_3_3 ++ stop_d_3_4)))
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append (LevelN_append stop_l_3_0 stop_l_3_1) (LevelN_append stop_l_3_2 (LevelN_append stop_l_3_3 stop_l_3_4)))
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 98 = stop_d_3.length := by decide +kernel
def stop_d_4_0 : List (List Nat) := [[w290,w3,w291,w32,w223],[w2,w291,w32,w219,w223],[w2,w291,w32,w219,w228],[w3,w291,w32,w223,w287],[w292,w3,w291,w32,w223],[w293,w2,w294,w13,w219],[w2,w23,w218,w32,w223],[w221,w23,w13,w32,w228],[w213,w251,w23,w218,w32],[w2,w23,w218,w32,w228],[w227,w251,w2,w32,w219],[w3,w23,w252,w32,w223],[w16,w2,w32,w239,w241],[w16,w2,w216,w32,w239],[w16,w243,w216,w32,w287],[w293,w295,w2,w13,w219],[w10,w2,w296,w13,w216],[w154,w10,w2,w13,w239],[w293,w213,w154,w13,w216],[w297,w10,w236,w298,w32],[w299,w300,w10,w243,w32],[w301,w10,w243,w2,w216],[w10,w2,w302,w32,w239],[w10,w243,w252,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 21 [12363209027817548561,14060163381763088607,1106795859552891115,25589]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w10,w2,w218,w32,w223],[w213,w10,w251,w218,w32],[w10,w243,w303,w32,w287],[w10,w243,w262,w216,w32],[w10,w243,w252,w216,w32],[w10,w2,w303,w32,w239],[w251,w20,w128,w230],[w4,w214,w128,w13,w230],[w304,w4,w128,w13,w230],[w4,w128,w305,w13,w230],[w231,w4,w128,w13,w230],[w4,w306,w128,w13,w230],[w4,w306,w128,w230],[w307,w4,w128,w218,w13],[w4,w279,w2,w13,w230],[w4,w128,w247,w232,w219],[w4,w128,w308,w13,w219],[w4,w221,w13,w232,w233],[w231,w4,w128,w232,w219],[w234,w4,w128,w13,w219],[w213,w4,w128,w218,w232],[w213,w4,w128,w13,w263],[w4,w2,w218,w232,w233],[w4,w2,w13,w263,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 47 [4587990401451030443,14569010640380934845,17364243594852301500,14757349285593832839,1118580219780581935,18316092344093440127,97398740]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w309,w310,w4,w2,w219],[w311,w2,w312,w32,w313],[w314,w4,w221,w13,w226],[w314,w4,w2,w218,w226],[w314,w243,w128,w216,w287],[w292,w314,w243,w128,w216],[w314,w4,w221,w13,w315],[w314,w4,w2,w218,w315],[w316,w243,w2,w216,w32],[w317,w16,w2,w32,w318],[w314,w4,w319,w13,w226],[w317,w314,w128,w2,w318],[w4,w221,w320,w13,w219],[w293,w321,w2,w13,w219],[w213,w64,w251,w2,w218],[w289,w251,w2,w218,w219],[w293,w213,w154,w322,w13],[w64,w251,w2,w323,w218],[w64,w324,w251,w2,w219],[w64,w325,w2,w218,w219],[w64,w325,w2,w218],[w64,w324,w3,w325,w2],[w64,w326,w325,w2,w13],[w2,w249,w217,w32,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 24 [16076702897717832731,8842186815055054816,17833693634603193335,179388195]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w235,w236,w327,w13,w32],[w328,w236,w2,w237,w13],[w297,w236,w2,w329,w13],[w243,w20,w2,w238,w216],[w243,w20,w128,w238,w216],[w243,w20,w128,w219,w241],[w20,w128,w225,w219,w241],[w243,w20,w128,w216,w219],[w330,w20,w128,w13,w219],[w3,w4,w214,w13,w233],[w214,w128,w13,w219,w331],[w332,w128,w13,w219,w331],[w214,w128,w13,w216,w333],[w20,w128,w225,w216,w219],[w334,w4,w20,w128,w219],[w334,w3,w20,w128,w331],[w214,w2,w225,w32,w241],[w243,w214,w2,w32,w219],[w332,w243,w2,w32,w219],[w242,w1,w2,w13,w219],[w214,w2,w225,w216,w32],[w242,w2,w13,w219,w333],[w335,w2,w13,w32,w219],[w214,w2,w225,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 37 [929132195788092735,14713819391102023759,5548223583094621385,6614864236205821132,17653212512302963583,13432057]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w332,w2,w225,w32,w219],[w20,w225,w336,w32,w219],[w248,w20,w225,w32,w219],[w244,w20,w2,w225,w219],[w332,w337,w2,w32,w219],[w332,w251,w2,w218,w32],[w251,w20,w338,w32,w219],[w339,w243,w20,w216,w32],[w244,w2,w225,w170,w219],[w2,w225,w340,w32,w219],[w2,w225,w245,w32],[w2,w225,w246,w32,w219],[w2,w225,w246,w32],[w192,w244,w2,w225,w219],[w341,w4,w342,w13,w219],[w330,w2,w343,w13,w216],[w292,w1,w343,w13,w216],[w330,w2,w342,w13,w219],[w344,w2,w342,w13,w219],[w2,w342,w225,w216,w219],[w345,w2,w342,w13,w219],[w346,w2,w342,w13,w219],[w2,w342,w225,w13,w219],[w2,w342,w225,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 19 [11599318587258560347,1987484029632705807,4106499128609103]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w251,w2,w342,w218,w219],[w4,w319,w342,w13,w219],[w4,w247,w238,w13,w216],[w1,w128,w247,w13,w216],[w330,w172,w128,w13,w219],[w128,w247,w13,w219,w331],[w128,w247,w13,w216,w333],[w172,w128,w225,w216,w219],[w2,w247,w225,w216,w32],[w293,w2,w347,w13,w219],[w348,w2,w13,w32,w219],[w2,w247,w349,w32,w219],[w2,w247,w13,w32,w228],[w251,w2,w247,w218,w32],[w2,w247,w225,w32,w219],[w348,w2,w247,w13,w32],[w2,w247,w225,w13,w32],[w2,w247,w225,w32],[w4,w350,w247,w13,w219],[w248,w172,w225,w32,w219],[w244,w172,w2,w225,w219],[w172,w2,w218,w32,w228],[w310,w172,w251,w2,w219],[w243,w351,w2,w238,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 38 [12708979329505228303,6722907081694578161,16124529154660040463,18200718378630053829,1987769353955880797,12918555]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w243,w128,w2,w249,w216],[w128,w2,w238,w13,w239],[w352,w221,w238,w13,w219],[w352,w213,w238,w13,w219],[w243,w2,w249,w238,w216],[w251,w2,w249,w238,w219],[w243,w2,w238,w302,w216],[w2,w238,w13,w239,w241],[w2,w238,w13,w216,w239],[w2,w238,w13,w239],[w243,w238,w13,w216,w287],[w292,w243,w238,w13,w216],[w243,w2,w238,w303,w216],[w2,w238,w353,w13,w216],[w250,w1,w238,w13,w216],[w354,w221,w238,w13,w219],[w354,w213,w238,w13,w219],[w251,w2,w238,w218,w216],[w355,w221,w238,w13,w219],[w356,w221,w238,w13,w219],[w251,w221,w238,w13,w219],[w293,w221,w238,w13,w219],[w356,w213,w238,w13,w219],[w213,w251,w238,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 51 [9727299915598579823,895357880375835151,13551256911327975215,17712642984623299825,13904247405969526693,6680522436596665497,9005351602619948537,10156654849489343519]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w293,w213,w238,w13,w219],[w213,w4,w238,w218,w13],[w357,w213,w4,w238,w13],[w251,w2,w238,w218,w219],[w4,w319,w238,w13,w219],[w3,w251,w238,w252,w216],[w243,w128,w2,w253,w216],[w3,w351,w2,w240,w216],[w3,w351,w128,w2,w239],[w128,w2,w285,w286,w216],[w284,w2,w285,w286,w241],[w358,w128,w2,w225,w219],[w3,w2,w240,w302,w216],[w3,w128,w2,w302,w239],[w2,w254,w13,w219,w333],[w4,w128,w359,w13,w219],[w213,w4,w128,w360,w13],[w128,w2,w361,w13,w219],[w255,w128,w2,w225,w219],[w4,w128,w362,w13,w219],[w255,w231,w4,w128,w219],[w2,w240,w13,w219,w241],[w2,w13,w215,w219,w241],[w2,w225,w215,w219,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 44 [10511221815794582031,5403615502695956368,1106463973149702607,1976290725860039933,14948289397193371983,16032811018267848954,10349131103100437750,1744]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w259,w2,w225,w219,w241],[w256,w128,w225,w219,w241],[w257,w128,w2,w225,w219],[w2,w240,w13,w216,w219],[w243,w128,w221,w13,w216],[w243,w128,w2,w218,w216],[w231,w1,w128,w13,w216],[w231,w3,w4,w13,w226],[w4,w221,w285,w13,w233],[w231,w3,w4,w13,w233],[w213,w3,w251,w128,w218],[w363,w128,w221,w13,w219],[w213,w363,w128,w13,w219],[w231,w128,w13,w219,w331],[w364,w128,w221,w13,w219],[w306,w128,w13,w219,w331],[w213,w128,w218,w13,w331],[w365,w128,w221,w13,w216],[w128,w221,w2,w225,w216],[w231,w128,w13,w216,w333],[w366,w128,w221,w13,w216],[w220,w128,w221,w13,w333],[w128,w221,w225,w13,w216],[w128,w221,w225,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 72 [648460965443628397,17419025079646777197,17956398947949661976,5730221203635510040,13343063954375122429,8024600882634342841,14316833199819383226,12617862396214192372,8049890496769799366,10501778552972763580,1794228169]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_9 : List (List Nat) := [[w128,w2,w367,w13,w219],[w220,w128,w2,w225,w219],[w2,w13,w215,w216,w219],[w2,w225,w215,w216,w219],[w259,w2,w225,w216,w219],[w256,w128,w225,w216,w219],[w368,w128,w225,w216,w219],[w4,w128,w221,w369,w219],[w220,w231,w4,w128,w219],[w231,w4,w128,w218,w216],[w4,w221,w370,w13,w219],[w4,w128,w371,w13,w219],[w4,w221,w13,w222,w216],[w4,w306,w128,w218,w216],[w213,w4,w128,w372,w13],[w214,w128,w13,w373,w216],[w251,w2,w218,w222,w216],[w4,w214,w13,w222,w216],[w251,w214,w128,w218,w216],[w4,w214,w218,w13,w226],[w261,w251,w128,w218,w216],[w261,w4,w218,w13,w226],[w3,w240,w13,w216,w287],[w3,w243,w128,w262,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_9 : LevelN true stop_T 4 stop_d_4_9 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 74 [14946024066899573787,11443395027985705204,15479348773908970351,17077438213978572534,14713196006382226636,14179808289536277597,16107719944073704444,8862179863828330913,18027797286885195583,11664161156937796741,16089387589938322940,489694286299217]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_10 : List (List Nat) := [[w3,w243,w128,w252,w216],[w292,w3,w240,w13,w216],[w243,w128,w2,w263,w216],[w3,w2,w240,w303,w216],[w3,w128,w2,w303,w239],[w250,w3,w243,w128,w216],[w224,w128,w13,w265,w216],[w128,w2,w225,w263,w216],[w231,w4,w128,w263,w216],[w4,w224,w13,w263,w226],[w374,w4,w13,w263,w226],[w244,w375,w2,w225,w219],[w2,w225,w376,w32,w219],[w377,w2,w225,w32,w219],[w244,w378,w2,w225,w219],[w224,w13,w265,w32,w268],[w224,w2,w225,w32,w241],[w379,w2,w225,w32,w241],[w244,w2,w225,w263,w241],[w289,w2,w225,w263,w241],[w231,w4,w263,w32,w268],[w299,w243,w2,w32,w219],[w299,w3,w2,w32,w239],[w299,w2,w225,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_10 : LevelN true stop_T 4 stop_d_4_10 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 54 [11168873581989967247,12817241177865713295,11168366183671602674,15488637642869665563,18429679013799550796,17920350248940724072,2160056155319164901,1128988831678533557,6898140211372039669,16103585206356539326,30859851953]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_11 : List (List Nat) := [[w301,w2,w225,w219],[w244,w2,w225,w302,w219],[w4,w370,w359,w13,w219],[w269,w225,w32,w219],[w270,w2,w225,w32,w219],[w270,w225,w32,w219],[w255,w221,w2,w225,w32],[w244,w255,w2,w225,w219],[w231,w2,w225,w32,w241],[w380,w221,w2,w225,w32],[w260,w2,w225,w32,w241],[w248,w221,w225,w32,w241],[w244,w221,w2,w225,w241],[w257,w221,w2,w225,w32],[w381,w2,w225,w32,w241],[w243,w2,w382,w32,w241],[w250,w243,w2,w32,w219],[w310,w243,w2,w218,w216],[w383,w4,w285,w13,w32],[w231,w3,w4,w13,w315],[w243,w306,w2,w32,w219],[w213,w243,w2,w218,w32],[w3,w384,w2,w218,w32],[w213,w236,w2,w218,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_11 : LevelN true stop_T 4 stop_d_4_11 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 50 [6772376999076567961,14199669697568896271,18226348476813657557,1971907444258298221,17417021126280502043,7813179040334901152,61113011098998299]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_12 : List (List Nat) := [[w381,w243,w2,w32,w219],[w310,w243,w2,w218,w219],[w2,w218,w263,w32,w228],[w2,w225,w271,w32,w219],[w272,w2,w225,w32,w219],[w244,w385,w2,w225,w219],[w4,w279,w218,w13,w287],[w2,w274,w32,w219],[w275,w2,w32,w219],[w2,w225,w274,w32,w219],[w275,w2,w225,w32,w219],[w244,w386,w2,w225,w219],[w231,w2,w225,w216,w32],[w220,w221,w2,w225,w32],[w260,w2,w225,w216,w32],[w221,w225,w336,w216,w32],[w248,w221,w225,w216,w32],[w244,w221,w2,w225,w216],[w213,w2,w218,w387,w32],[w250,w2,w225,w32,w219],[w244,w2,w303,w225,w219],[w277,w225,w32,w219],[w4,w370,w371,w13,w219],[w278,w2,w225,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_12 : LevelN true stop_T 4 stop_d_4_12 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 84 [1121800220361562971,8043703879952109466,17743990116402051825,6655013050689851235,2807166833247241487,14247519343572022543,2157710958627827605,12617956892932529468,13103381295014196662,1109007487393831153,18189224275356927738,13096027159953130767,215148438257464773]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_13 : List (List Nat) := [[w278,w225,w32,w219],[w220,w244,w2,w225,w219],[w310,w2,w218,w387,w219],[w279,w2,w13,w219,w331],[w381,w2,w225,w216,w32],[w214,w2,w218,w32,w223],[w2,w218,w338,w32,w223],[w381,w2,w218,w32,w223],[w261,w2,w218,w32,w223],[w251,w279,w2,w218,w216],[w260,w2,w13,w32,w219],[w231,w2,w225,w32,w219],[w388,w221,w2,w225,w32],[w2,w225,w280,w32,w219],[w260,w2,w225,w32,w219],[w221,w225,w336,w32,w219],[w248,w221,w225,w32,w219],[w244,w221,w2,w225,w219],[w231,w2,w389,w32,w219],[w231,w2,w13,w32,w228],[w231,w2,w390,w32,w219],[w391,w231,w4,w128,w219],[w310,w231,w4,w2,w219],[w4,w221,w350,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_13 : LevelN true stop_T 4 stop_d_4_13 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 54 [1016591951650682127,12635723602755275868,13454332327177665736,11743349195549832625,17419869548599900255,16073242587953166661,18018650712247744757,575437226045104032]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_14 : List (List Nat) := [[w392,w4,w218,w13,w32],[w4,w214,w218,w13,w315],[w261,w4,w218,w13,w315],[w337,w2,w393,w32,w219],[w337,w306,w2,w32,w219],[w213,w337,w2,w218,w32],[w306,w2,w225,w32,w219],[w394,w2,w13,w32,w219],[w306,w2,w390,w32,w219],[w213,w2,w218,w225,w32],[w2,w225,w395,w32,w219],[w396,w2,w225,w32,w219],[w248,w213,w225,w32,w219],[w244,w213,w2,w225,w219],[w293,w310,w213,w2,w13],[w397,w310,w213,w2,w13],[w384,w2,w218,w13,w32],[w213,w384,w2,w218,w32],[w213,w251,w218,w338,w32],[w381,w213,w251,w218,w32],[w310,w213,w251,w2,w218],[w398,w2,w13,w32,w219],[w242,w2,w13,w373,w219],[w381,w2,w225,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_14 : LevelN true stop_T 4 stop_d_4_14 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 23 [10361881545211169327,17709761435021811188,14757447314718808913,394952060699]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_15 : List (List Nat) := [[w242,w251,w2,w218,w219],[w251,w214,w338,w32,w219],[w399,w4,w13,w32,w219],[w310,w251,w2,w338,w219],[w397,w2,w347,w13,w219],[w251,w2,w347,w218,w219],[w310,w261,w251,w2,w219],[w282,w225,w32,w219],[w283,w2,w225,w32,w219],[w283,w225,w32,w219],[w244,w388,w2,w225,w219],[w285,w286,w32,w287],[w2,w285,w286,w32,w239],[w284,w2,w285,w286,w216],[w4,w400,w285,w13,w226],[w339,w243,w2,w303,w32],[w243,w2,w263,w32,w287],[w224,w13,w265,w32,w287],[w2,w225,w263,w32,w287],[w288,w2,w13,w265,w32],[w231,w4,w263,w32,w287],[w4,w401,w13,w263,w287],[w243,w2,w382,w216,w32],[w2,w263,w32,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_15 : LevelN true stop_T 4 stop_d_4_15 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 62 [18184968064661966671,14251013980073975133,1106578493739583228,1135184250152216005,6564941285207024885,13906147642329660559,6849163553101968066,5722099644839566846,4567764179075407355,12885325547685518070,5849197114805]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_16 : List (List Nat) := [[w289,w243,w2,w263,w216],[w224,w2,w225,w216,w32],[w379,w2,w225,w216,w32],[w2,w225,w263,w32,w239],[w244,w2,w225,w263,w216],[w289,w2,w225,w263,w216],[w250,w3,w2,w32,w239]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_16 : LevelN true stop_T 4 stop_d_4_16 := levelStep_fast (nl := 98) (nx := stop_x_3) (decHints stop_P 23 [2157454978503070175,1106588036390862699,15122926311799856629,17744029643115023507,880483]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := ((((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3)) ++ ((stop_d_4_4 ++ stop_d_4_5) ++ (stop_d_4_6 ++ stop_d_4_7))) ++ (((stop_d_4_8 ++ stop_d_4_9) ++ (stop_d_4_10 ++ stop_d_4_11)) ++ ((stop_d_4_12 ++ stop_d_4_13) ++ (stop_d_4_14 ++ (stop_d_4_15 ++ stop_d_4_16)))))
set_option maxRecDepth 16384 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3)) (LevelN_append (LevelN_append stop_l_4_4 stop_l_4_5) (LevelN_append stop_l_4_6 stop_l_4_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_4_8 stop_l_4_9) (LevelN_append stop_l_4_10 stop_l_4_11)) (LevelN_append (LevelN_append stop_l_4_12 stop_l_4_13) (LevelN_append stop_l_4_14 (LevelN_append stop_l_4_15 stop_l_4_16)))))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 391 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w314,w4,w128,w2,w291,w216],[w314,w4,w2,w291,w402,w216],[w290,w314,w4,w291,w216,w32],[w357,w4,w2,w291,w32,w241],[w292,w314,w4,w291,w32,w241],[w357,w4,w2,w291,w216,w32],[w354,w314,w2,w291,w216,w32],[w314,w4,w291,w216,w32,w287],[w292,w314,w4,w291,w216,w32],[w317,w314,w4,w23,w32,w287],[w314,w4,w2,w403,w216,w32],[w290,w3,w251,w291,w216,w32],[w251,w2,w291,w404,w32,w241],[w4,w20,w128,w23,w13,w219],[w4,w20,w402,w23,w13,w219],[w317,w4,w20,w23,w32,w219],[w4,w214,w23,w13,w32,w219],[w332,w4,w23,w13,w32,w219],[w4,w247,w23,w13,w32,w219],[w292,w4,w128,w23,w13,w219],[w4,w128,w221,w23,w13,w219],[w4,w128,w2,w285,w13,w219],[w251,w2,w291,w23,w32,w219],[w251,w2,w291,w32,w219,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 15 [1814770351632044255,107071521485041]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w292,w3,w251,w291,w32,w241],[w251,w2,w291,w216,w32,w219],[w354,w2,w291,w13,w32,w219],[w4,w291,w13,w32,w219,w287],[w317,w4,w2,w291,w32,w219],[w251,w2,w291,w32,w219],[w293,w2,w291,w13,w32,w219],[w357,w4,w2,w291,w32,w219],[w3,w251,w291,w216,w32,w287],[w317,w3,w4,w291,w32,w287],[w292,w3,w251,w291,w216,w32],[w4,w2,w294,w13,w219],[w354,w405,w2,w13,w32,w219],[w293,w405,w2,w13,w32,w219],[w406,w4,w2,w402,w13,w219],[w4,w221,w402,w23,w13,w219],[w4,w2,w402,w285,w13,w219],[w4,w221,w402,w13,w219,w241],[w4,w221,w402,w13,w216,w219],[w213,w4,w402,w13,w216,w219],[w301,w4,w2,w23,w13,w219],[w251,w2,w23,w218,w32,w241],[w3,w251,w23,w252,w32,w241],[w4,w23,w218,w13,w32,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 50 [18234826886386613567,11041998375765534477,18234813005547163894,364226626580247504,11470493387488998719,2373976998171310587,1805364742697787163,1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w4,w23,w262,w13,w32,w219],[w354,w221,w23,w13,w32,w219],[w354,w213,w23,w13,w32,w219],[w407,w4,w2,w13,w32,w219],[w251,w2,w23,w218,w216,w32],[w355,w221,w23,w13,w32,w219],[w251,w221,w23,w13,w32,w219],[w293,w221,w23,w13,w32,w219],[w408,w4,w221,w13,w32,w219],[w231,w4,w23,w13,w32,w219],[w4,w306,w23,w13,w32,w219],[w213,w251,w23,w13,w32,w219],[w293,w213,w23,w13,w32,w219],[w213,w4,w23,w218,w13,w32],[w357,w213,w4,w23,w13,w32],[w251,w2,w23,w218,w32,w219],[w227,w4,w2,w13,w32,w219],[w310,w4,w2,w23,w13,w219],[w4,w319,w23,w13,w32,w219],[w4,w23,w13,w263,w32,w287],[w3,w251,w23,w252,w216,w32],[w4,w2,w13,w263,w32,w409],[w16,w243,w2,w216,w32,w241],[w317,w16,w1,w2,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 43 [12326828376256827145,18320529561799853303,4548142453921937696,5544915475051387775,2279373129451043755,147992419]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w16,w243,w2,w216,w32],[w330,w16,w2,w13,w216,w32],[w16,w1,w13,w216,w32,w287],[w317,w16,w1,w2,w216,w32],[w317,w16,w4,w2,w32,w219],[w317,w16,w3,w4,w32,w287],[w410,w16,w243,w2,w32],[w354,w314,w18,w2,w216,w32],[w292,w314,w18,w4,w216,w32],[w295,w4,w2,w13,w219],[w330,w18,w2,w13,w216,w32],[w292,w18,w1,w13,w216,w32],[w354,w18,w2,w13,w32,w219],[w292,w18,w4,w13,w32,w219],[w293,w18,w2,w13,w32,w219],[w154,w10,w243,w2,w13,w216],[w330,w154,w10,w2,w13,w216],[w172,w154,w314,w4,w216],[w154,w4,w221,w13,w216,w219],[w213,w154,w4,w13,w216,w219],[w10,w314,w4,w216,w32,w411],[w412,w172,w314,w4,w216,w32],[w354,w172,w10,w314,w216,w32],[w314,w4,w2,w413,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 75 [17784993173462650726,7074982525255307216,16127655938852453647,17658421662659326368,8052349161237712848,18013267751049584886,17487250826041707668,13454691904979029041,17442189614725359754,13282798350073198624,10]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w10,w314,w4,w252,w32,w241],[w314,w4,w2,w413,w216,w32],[w317,w10,w314,w4,w32,w287],[w10,w314,w4,w252,w216,w32],[w290,w297,w10,w236,w13,w32],[w297,w414,w236,w2,w13,w32],[w297,w10,w236,w327,w13,w32],[w297,w10,w415,w236,w13,w32],[w10,w236,w298,w32,w241],[w317,w10,w1,w20,w32,w241],[w317,w10,w4,w20,w32,w219],[w332,w10,w4,w13,w32,w219],[w317,w10,w1,w20,w216,w32],[w410,w10,w243,w20,w32],[w10,w4,w247,w13,w32,w219],[w10,w243,w2,w303,w32,w241],[w416,w243,w2,w32,w241],[w299,w10,w243,w32,w241],[w301,w10,w243,w2,w32,w241],[w301,w10,w1,w2,w13,w216],[w301,w10,w4,w2,w13,w219],[w10,w243,w2,w302,w216,w32],[w10,w251,w2,w218,w32,w241],[w10,w1,w252,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 52 [7866396540248027051,14739557487425318269,1087087270147443983,11669629413214626303,6853631030408785197,11183548059635954170,17420802336355365695,781544696627]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w292,w10,w243,w13,w32,w241],[w4,w2,w13,w263,w32,w417],[w10,w4,w252,w13,w32,w219],[w354,w213,w10,w13,w32,w219],[w293,w213,w10,w13,w216,w32],[w10,w251,w2,w218,w216,w32],[w231,w10,w4,w13,w32,w219],[w10,w4,w306,w13,w32,w219],[w213,w10,w251,w13,w32,w219],[w293,w213,w10,w13,w32,w219],[w213,w10,w4,w218,w13,w32],[w357,w213,w10,w4,w13,w32],[w10,w251,w2,w218,w32,w219],[w310,w10,w4,w2,w13,w219],[w10,w243,w13,w216,w32,w287],[w10,w1,w303,w13,w32,w287],[w10,w1,w262,w13,w216,w32],[w10,w1,w252,w13,w216,w32],[w292,w10,w243,w13,w216,w32],[w10,w243,w2,w303,w216,w32],[w29,w251,w20,w226,w241],[w4,w20,w128,w2,w13,w230],[w4,w20,w128,w13,w230],[w251,w20,w2,w32,w230]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 93 [10791205229398457183,18050954623980779871,17973744185541529494,12665801998801030916,13957534600904260339,6643926344570294160,12750226767369385774,9011610132607381751,306240436600607199,8704520735303399296,8579739697358281164,8111510111964558911,9386642631]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w4,w214,w2,w13,w32,w230],[w304,w4,w2,w13,w32,w230],[w4,w2,w342,w13,w230],[w172,w4,w128,w13,w230],[w4,w2,w305,w13,w32,w230],[w4,w128,w418,w2,w13,w230],[w4,w128,w418,w13,w230],[w307,w4,w128,w13,w230],[w4,w128,w2,w218,w13,w230],[w231,w4,w2,w13,w32,w230],[w4,w306,w2,w13,w32,w230],[w4,w306,w2,w32,w230],[w4,w419,w2,w13,w230],[w307,w4,w2,w218,w13,w32],[w381,w4,w2,w13,w32,w230],[w310,w4,w2,w218,w13,w230],[w310,w4,w2,w13,w230],[w172,w4,w128,w232,w219],[w4,w2,w247,w232,w32,w219],[w412,w172,w4,w232,w32,w219],[w420,w4,w2,w13,w32,w219],[w4,w421,w13,w32,w219,w409],[w4,w2,w422,w13,w219],[w423,w4,w128,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 186 [1565502225003050425,8623174855634692872,8680666201334216207,4897118651467647736,14519687601632688520,17072050988342897419,9803803160034151963,12614162211718102143,16266666235414490357,12362042091795642496,13389084862612012827,17062502206081216405,12360353540148808832,13726949750767033259,12807901721571619082,12805843459067934714,12369990664769182577,10312978749631893367,1114636491125078400,8623174739641713654,2286155279]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w4,w2,w308,w13,w32,w219],[w412,w423,w4,w13,w32,w219],[w4,w128,w221,w13,w232,w219],[w213,w4,w128,w13,w232,w219],[w4,w128,w2,w218,w232,w219],[w4,w128,w2,w13,w263,w219],[w231,w4,w2,w232,w32,w219],[w234,w4,w2,w13,w32,w219],[w4,w2,w218,w232,w32,w409],[w4,w2,w403,w232,w32,w219],[w4,w2,w13,w424,w32,w219],[w4,w2,w413,w232,w32,w219],[w4,w2,w13,w382,w32,w219],[w4,w425,w2,w13,w32,w219],[w213,w4,w2,w218,w232,w32],[w213,w4,w2,w13,w263,w32],[w309,w4,w2,w218,w32,w219],[w310,w4,w2,w218,w232,w219],[w426,w4,w2,w218,w232,w219],[w289,w4,w2,w13,w263,w219],[w289,w4,w2,w13,w219],[w426,w4,w2,w13,w263,w219],[w314,w64,w4,w2,w216,w411],[w292,w172,w314,w64,w4,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 61 [17301563942508753593,6853221724065992652,10340651251494659825,15644934644052946818,13876364168492002284,5695768593173779966,8771243301756403399,146645940025167]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w311,w64,w4,w2,w249,w241],[w314,w64,w4,w2,w252,w241],[w317,w314,w64,w4,w2,w287],[w314,w64,w4,w2,w252,w216],[w172,w154,w314,w322,w4],[w314,w64,w324,w4,w2,w241],[w357,w322,w64,w4,w2,w218],[w357,w64,w4,w2,w323,w13],[w172,w314,w322,w64,w427,w2],[w314,w64,w428,w4,w2,w323],[w314,w322,w64,w324,w4,w2],[w172,w314,w322,w64,w429,w4],[w314,w322,w64,w430,w4,w2],[w431,w311,w2,w13,w32,w313],[w311,w4,w2,w249,w32,w313],[w314,w4,w2,w432,w433,w32],[w314,w3,w4,w128,w216,w411],[w172,w314,w4,w128,w216,w219],[w292,w172,w314,w4,w32,w219],[w311,w1,w128,w2,w13,w216],[w311,w1,w2,w249,w32,w241],[w352,w314,w2,w249,w32,w241],[w314,w4,w128,w2,w249,w216],[w356,w314,w2,w249,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 33 [1047843404923977247,16911368082300513195,15059210076280938369,13295171827000126379,12]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w314,w4,w2,w249,w238,w216],[w434,w314,w2,w249,w32,w241],[w357,w4,w2,w238,w13,w216],[w314,w4,w238,w13,w216,w287],[w292,w314,w4,w238,w13,w216],[w317,w314,w4,w2,w238,w216],[w314,w4,w128,w13,w219,w287],[w314,w4,w128,w221,w13,w216],[w213,w314,w4,w128,w13,w216],[w314,w4,w128,w2,w218,w216],[w314,w1,w128,w13,w216,w287],[w314,w3,w4,w128,w252,w216],[w292,w314,w1,w128,w13,w216],[w317,w314,w1,w128,w2,w216],[w435,w243,w2,w32,w241],[w436,w243,w2,w32,w241],[w314,w4,w221,w13,w32,w268],[w314,w4,w2,w218,w32,w268],[w314,w437,w4,w2,w32,w241],[w292,w314,w243,w2,w32,w241],[w316,w4,w2,w13,w32,w219],[w314,w4,w221,w13,w32,w287],[w314,w4,w2,w218,w32,w287],[w438,w4,w2,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 62 [5098345287051095190,18358291511199335963,14902247000100959800,14776258654828502891,17430533849173340661,17958373709716396834,256524708357413793,251]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w317,w213,w314,w4,w2,w32],[w354,w314,w2,w218,w32,w219],[w426,w314,w4,w2,w218,w216],[w310,w314,w4,w2,w218,w216],[w314,w4,w221,w13,w32,w409],[w314,w4,w2,w218,w32,w409],[w314,w4,w2,w403,w32,w219],[w314,w4,w2,w413,w32,w219],[w213,w314,w4,w2,w218,w32],[w397,w314,w2,w218,w32,w219],[w293,w314,w2,w218,w32,w219],[w310,w314,w4,w2,w218,w219],[w316,w1,w2,w13,w216,w32],[w314,w243,w2,w216,w32,w287],[w317,w314,w339,w4,w2,w32],[w314,w437,w4,w2,w216,w32],[w292,w314,w243,w2,w216,w32],[w314,w2,w13,w226,w439,w241],[w440,w16,w441,w2,w32,w241],[w440,w16,w128,w2,w13,w216],[w292,w440,w16,w13,w32,w241],[w317,w440,w16,w2,w32,w241],[w314,w2,w13,w32,w442,w331],[w16,w2,w13,w216,w32,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 47 [17417369109757222747,17009754539708680733,14505828273700060864,13149086286217695102,17973210384087066101,17932578213942796081,1119973202242696753,13]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w440,w16,w13,w216,w32,w287],[w292,w440,w16,w13,w216,w32],[w317,w440,w16,w2,w216,w32],[w317,w16,w314,w4,w32,w287],[w314,w4,w2,w291,w294,w216],[w314,w2,w13,w32,w443,w331],[w357,w405,w4,w13,w32,w287],[w317,w405,w314,w4,w32,w287],[w172,w314,w4,w20,w128,w216],[w311,w440,w128,w2,w13,w216],[w311,w444,w2,w13,w32,w241],[w311,w314,w2,w445,w32,w241],[w431,w314,w2,w249,w32,w241],[w311,w440,w2,w249,w32,w241],[w128,w2,w13,w446,w331],[w314,w4,w128,w447,w13,w216],[w314,w4,w128,w319,w13,w216],[w292,w314,w4,w128,w13,w287],[w317,w314,w4,w128,w2,w287],[w440,w314,w128,w13,w216,w287],[w292,w440,w314,w128,w13,w216],[w317,w440,w314,w128,w2,w216],[w357,w314,w2,w225,w32,w241],[w314,w4,w319,w13,w32,w268]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 48 [12668893066699862095,1004603574515797496,14564461202528473349,12804269898422374293,2735877528595052401,9364912297477066598,14564066982311868781]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w357,w314,w2,w225,w216,w32],[w314,w4,w319,w13,w32,w287],[w440,w316,w2,w13,w216,w32],[w317,w314,w2,w32,w318],[w299,w243,w2,w63,w241],[w4,w221,w323,w13,w32,w219],[w4,w2,w320,w13,w219],[w213,w429,w4,w13,w32,w219],[w322,w4,w128,w221,w13,w219],[w213,w322,w4,w128,w13,w219],[w64,w4,w20,w13,w219,w287],[w292,w64,w4,w20,w13,w219],[w317,w64,w4,w20,w2,w219],[w64,w4,w214,w2,w13,w219],[w332,w64,w4,w2,w13,w219],[w64,w4,w20,w13,w219,w409],[w412,w64,w4,w20,w13,w219],[w317,w64,w3,w4,w20,w287],[w321,w4,w2,w13,w219],[w292,w172,w64,w4,w13,w219],[w64,w4,w2,w247,w13,w219],[w412,w172,w64,w4,w13,w219],[w64,w4,w2,w218,w13,w287],[w64,w4,w2,w262,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 77 [16094758640383463647,16104324679270595745,5901139776102333857,2184519060083248941,15951626523617070893,10186992391575681462,12358352508217662327,12356390406571237410,13401402930014649339,63530594553]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w64,w4,w2,w252,w13,w219],[w64,w4,w448,w2,w219],[w250,w64,w4,w2,w13,w219],[w231,w64,w4,w2,w13,w219],[w64,w4,w2,w218,w13,w409],[w64,w4,w2,w403,w13,w219],[w64,w4,w2,w413,w13,w219],[w64,w4,w306,w2,w13,w219],[w213,w64,w4,w2,w218,w13],[w357,w213,w64,w4,w2,w13],[w289,w4,w2,w218,w13,w219],[w381,w64,w4,w2,w13,w219],[w64,w4,w319,w2,w13,w219],[w64,w4,w285,w13,w287],[w64,w4,w2,w13,w263,w287],[w356,w154,w322,w2,w238,w13],[w293,w154,w322,w2,w13,w219],[w154,w322,w4,w221,w13,w219],[w213,w154,w322,w4,w13,w219],[w322,w3,w449,w2,w13],[w154,w3,w325,w2,w13],[w64,w324,w3,w251,w2,w241],[w322,w3,w4,w401,w2,w13],[w64,w427,w2,w323,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 61 [13374455027083431856,14950151880159710922,2854041480739639055,16860085545961769090,1090135109301825968,12374954077781761922,12348514068203486238,64270]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w64,w427,w429,w2,w13,w219],[w64,w251,w2,w323,w13,w219],[w293,w64,w2,w323,w13,w219],[w64,w4,w20,w323,w13,w219],[w64,w4,w221,w323,w13,w219],[w64,w4,w2,w450,w13,w219],[w64,w4,w2,w323,w218,w13],[w64,w4,w2,w451,w219],[w64,w452,w4,w2,w13,w219],[w64,w324,w4,w2,w13,w219],[w64,w429,w251,w2,w13,w219],[w293,w64,w429,w2,w13,w219],[w64,w429,w4,w20,w13,w219],[w172,w64,w429,w4,w13,w219],[w64,w429,w4,w221,w13,w219],[w213,w64,w429,w4,w13,w219],[w64,w453,w4,w2,w13,w219],[w64,w428,w4,w20,w2,w219],[w64,w428,w4,w2,w218,w219],[w64,w325,w2,w13,w219],[w322,w64,w2,w13,w219,w228],[w322,w64,w251,w2,w218,w219],[w322,w64,w251,w2,w218],[w293,w322,w64,w2,w13,w409]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 73 [3394353686866157483,13819184659818004419,1131139558594837257,13531832237576431903,2161269847630647785,17070324409899448171,12816985017826933111,12370094494574311286,164657234048886]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w293,w213,w322,w64,w2,w13],[w64,w4,w2,w454,w13,w219],[w64,w430,w4,w2,w13,w219],[w64,w4,w323,w285,w13],[w64,w4,w2,w323,w13,w263],[w64,w428,w3,w4,w20,w323],[w64,w3,w325,w2,w323,w13],[w322,w64,w324,w3,w251,w2],[w64,w429,w3,w325,w2,w13],[w64,w3,w325,w2,w455,w13],[w456,w64,w3,w325,w2,w13],[w64,w251,w2,w457,w241],[w458,w2,w343,w13,w32,w313],[w356,w2,w249,w13,w32,w313],[w251,w2,w249,w238,w32,w313],[w434,w2,w249,w13,w32,w313],[w251,w2,w249,w32,w313],[w356,w311,w2,w13,w32,w313],[w4,w2,w13,w263,w32,w459],[w4,w460,w2,w32,w219],[w4,w221,w461,w13,w32,w219],[w462,w4,w128,w221,w13,w219],[w463,w3,w236,w298,w32,w241],[w328,w236,w2,w327,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 72 [9847967973159322127,16915433234221497378,8843885165027982272,17851295983884481375,12653374365464283405,15057573207709503738,17753500578563091126,18189419649444871110,15758622522950604280,2612731376]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w297,w235,w236,w2,w13,w32],[w297,w3,w236,w2,w237,w13],[w4,w20,w128,w21,w13,w219],[w4,w128,w2,w21,w13,w219],[w354,w2,w21,w13,w32,w219],[w4,w21,w13,w32,w219,w287],[w317,w4,w2,w21,w32,w219],[w293,w2,w21,w13,w32,w219],[w317,w3,w4,w21,w32,w287],[w4,w20,w2,w342,w13,w219],[w3,w4,w20,w128,w216,w411],[w172,w4,w20,w128,w216,w219],[w243,w20,w2,w253,w32,w241],[w243,w351,w2,w253,w32,w241],[w464,w1,w2,w253,w32,w241],[w243,w2,w253,w32,w241],[w465,w243,w2,w32,w241],[w243,w20,w2,w404,w32,w241],[w243,w2,w404,w32,w241],[w466,w243,w2,w32,w241],[w467,w4,w2,w32,w219],[w243,w20,w2,w238,w32,w241],[w1,w20,w2,w238,w13,w216],[w4,w20,w2,w238,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 78 [10356904726484868877,905167218563364999,15059209637474929917,3419059777992342588,15059991345163074919,7142706190924856380,6570085508090876358,15052633246032287067,18234050130564462015,14250690958860]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w20,w128,w2,w13,w219,w331],[w4,w20,w128,w13,w219,w287],[w4,w20,w128,w2,w219,w468],[w3,w128,w2,w13,w331,w469],[w3,w20,w128,w2,w331,w468],[w243,w20,w128,w238,w32,w241],[w464,w1,w20,w238,w32,w241],[w1,w20,w128,w238,w13,w216],[w464,w3,w4,w20,w238,w216],[w4,w20,w128,w238,w13,w219],[w243,w20,w238,w32,w241],[w4,w20,w238,w13,w219,w241],[w4,w20,w238,w13,w216,w219],[w3,w4,w238,w13,w216,w469],[w470,w3,w4,w238,w13,w216],[w317,w3,w4,w20,w238,w216],[w3,w20,w208,w201,w216],[w464,w3,w1,w20,w128,w216],[w464,w3,w4,w20,w128,w219],[w1,w20,w128,w13,w219,w241],[w20,w128,w13,w219,w333,w241],[w332,w4,w128,w13,w219,w241],[w1,w20,w128,w13,w216,w219],[w332,w3,w4,w128,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 59 [31251353510791420,1139681602130802188,7044139788316768397,18162851000342339462,868087456787641869,13452499248380293455,16121463278675865802,17324434137211662785,37405]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w317,w3,w4,w20,w128,w219],[w3,w4,w214,w128,w13,w219],[w332,w3,w4,w128,w13,w219],[w20,w128,w13,w219,w331],[w20,w128,w13,w216,w219,w333],[w4,w20,w128,w13,w219,w469],[w4,w214,w128,w13,w216,w219],[w332,w4,w128,w13,w216,w219],[w4,w20,w128,w219,w468],[w3,w20,w128,w13,w331,w469],[w317,w3,w4,w20,w128,w469],[w3,w128,w13,w331,w469],[w3,w20,w128,w331,w468],[w334,w3,w4,w20,w128,w216],[w317,w3,w1,w20,w128,w216],[w471,w243,w20,w32,w241],[w243,w20,w2,w32,w219,w241],[w214,w2,w13,w32,w333,w241],[w20,w2,w225,w32,w219,w241],[w332,w4,w2,w13,w219,w472],[w292,w3,w243,w20,w32,w241],[w243,w20,w2,w216,w32,w219],[w330,w20,w2,w13,w32,w219],[w332,w4,w2,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 126 [14526679315730264268,16914617190390992767,17809197272006452976,14756483763815739272,18216153931632523964,898375194325257245,13118407059940532447,11681768685808088866,12325239774737646655,14776105837132712972,2048310628579040364,14756641312504920607,12806987990035838556,6633464404521703125,2264081294874386911,14060057011510063610,18212771431469415628,1227046]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w339,w4,w20,w13,w32,w219],[w473,w4,w20,w13,w32,w219],[w243,w20,w2,w32,w219],[w1,w214,w2,w13,w32,w219],[w332,w1,w2,w13,w32,w219],[w242,w3,w4,w2,w13,w219],[w3,w4,w214,w13,w32,w409],[w3,w4,w474,w2,w13,w219],[w332,w28,w2,w13,w32,w219],[w214,w2,w13,w32,w219,w331],[w332,w2,w13,w32,w219,w331],[w214,w2,w13,w216,w32,w333],[w20,w2,w225,w216,w32,w219],[w354,w332,w2,w13,w32,w219],[w334,w4,w20,w2,w32,w219],[w171,w214,w2,w13,w32,w219],[w332,w171,w2,w13,w32,w219],[w214,w2,w13,w32,w219,w333],[w332,w2,w13,w32,w219,w333],[w20,w2,w225,w13,w32,w219],[w20,w2,w225,w32,w219],[w231,w4,w2,w13,w32,w219],[w242,w4,w2,w13,w219],[w332,w475,w2,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 117 [15057452189466832043,14728520045703879515,14541075294099065292,14755234143721158075,9868154223721625898,18213904451737615249,17704127004243119334,17360473382571482020,13371953386427641216,14703441329012184506,16209248765942807375,2440916885660700251,17415907184983538075,16090549976699972893,2440894702591802145,2290356090395416827,468654539445]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w332,w476,w2,w13,w32,w219],[w332,w4,w283,w13,w32,w219],[w4,w306,w2,w13,w32,w219],[w332,w251,w2,w13,w32,w219],[w293,w332,w2,w13,w32,w219],[w332,w4,w128,w13,w32,w219],[w211,w332,w4,w13,w32,w219],[w332,w4,w2,w218,w13,w32],[w357,w332,w4,w2,w13,w32],[w477,w4,w2,w13,w32,w219],[w477,w4,w20,w13,w32,w219],[w4,w20,w218,w13,w32,w409],[w4,w2,w13,w478,w32,w219],[w251,w20,w2,w218,w32,w219],[w4,w20,w13,w338,w32,w219],[w310,w4,w20,w2,w13,w219],[w4,w20,w447,w13,w32,w219],[w339,w1,w20,w13,w216,w32],[w3,w243,w20,w216,w32,w287],[w317,w339,w3,w4,w20,w32],[w292,w3,w243,w20,w216,w32],[w334,w3,w20,w2,w32,w331],[w479,w243,w20,w2,w32],[w2,w225,w170,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 81 [1237112839571555769,10306430963694829199,13262848814585293726,14625337521075712433,14757175562632548831,12389998466121191903,2291261224898469836,2030368020467416259,2048310020275970806,12768232004281024742,6600504618732467189,24456314767]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w2,w13,w340,w32,w219,w333],[w2,w13,w480,w32,w219],[w341,w4,w2,w13,w32,w219],[w4,w2,w13,w481,w32,w219],[w2,w13,w340,w482,w32,w219],[w2,w13,w245,w483,w32],[w4,w2,w13,w245,w32,w409],[w213,w4,w2,w13,w245,w32],[w2,w13,w246,w484,w32,w219],[w2,w13,w246,w32,w219,w333],[w2,w13,w246,w32,w333],[w4,w2,w13,w246,w32,w409],[w213,w4,w2,w13,w246,w32],[w2,w13,w246,w484,w32],[w2,w13,w485,w32,w219],[w192,w2,w225,w32,w219],[w330,w486,w2,w13,w216,w32],[w292,w486,w1,w13,w216,w32],[w354,w486,w2,w13,w32,w219],[w292,w486,w4,w13,w32,w219],[w293,w486,w2,w13,w32,w219],[w4,w2,w342,w13,w411,w219],[w292,w172,w4,w342,w13,w219],[w4,w2,w342,w13,w219,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 87 [4581779051870396303,13803392742681065883,6614976408021766034,2157996984830208859,16554618562524425181,8841100146359082480,12637977920484553183,13371523605167531453,6593540002371777973,6582999445096741695,15779999426616695579,18157190972687528415,4228347279]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w4,w2,w342,w247,w13,w219],[w412,w172,w4,w342,w13,w219],[w1,w2,w342,w343,w13,w216],[w4,w2,w342,w343,w13,w219],[w1,w2,w343,w13,w216],[w4,w2,w343,w13,w216,w219],[w292,w3,w4,w343,w13,w216],[w1,w2,w342,w13,w216,w219],[w1,w2,w342,w13,w219],[w344,w3,w2,w342,w13,w216],[w330,w3,w2,w342,w13,w216],[w292,w3,w1,w342,w13,w216],[w292,w3,w4,w342,w13,w219],[w2,w342,w13,w219,w331],[w2,w342,w13,w216,w219,w333],[w292,w4,w2,w342,w13,w219],[w292,w4,w342,w13,w219],[w2,w342,w488,w13,w219],[w171,w2,w342,w13,w219],[w2,w342,w13,w219,w333],[w4,w221,w2,w342,w13,w219],[w412,w4,w2,w342,w13,w219],[w4,w2,w342,w13,w219,w489],[w4,w2,w342,w218,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 113 [868664729060570639,17730502928116020751,2159595579100569117,16969670005877369646,16959869481083134431,17946675525790863339,8006870125110041744,11507892618066271743,1121668435264591577,13816884270382634457,11065625456997160831,7934768665661762925,1108154061784329131,16096138717223067126,17946722426589084129,8723297616549973856,18152794166802735352,7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w357,w4,w2,w342,w13,w219],[w172,w1,w128,w238,w13,w216],[w172,w4,w128,w238,w13,w219],[w3,w4,w238,w13,w216,w411],[w172,w4,w238,w13,w216,w219],[w4,w128,w247,w13,w219,w241],[w172,w4,w128,w13,w411,w219],[w3,w128,w13,w411,w331],[w3,w4,w128,w247,w13,w216],[w172,w1,w128,w13,w216,w219],[w3,w4,w128,w247,w13,w219],[w261,w4,w128,w13,w216,w219],[w4,w128,w247,w13,w216,w219],[w172,w128,w13,w219,w331],[w172,w128,w13,w216,w219,w333],[w1,w2,w247,w13,w216,w32],[w4,w2,w247,w13,w32,w219],[w330,w172,w2,w13,w32,w219],[w172,w473,w4,w13,w32,w219],[w1,w2,w247,w13,w32,w219],[w28,w2,w247,w13,w32,w219],[w354,w261,w2,w13,w32,w219],[w2,w247,w13,w32,w219,w331],[w354,w2,w247,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 111 [1081072946499352847,11599127431164026630,6194554731881087111,14387624410613150151,9579422076345644913,17334040367416078768,18311065421316296456,9207451509484220895,6985341088917741564,17433961223306473911,14631599114690752029,17158151010006397625,13767270519272438729,18131458973243121365,546431206224569]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w2,w247,w13,w216,w32,w333],[w172,w2,w225,w216,w32,w219],[w4,w2,w347,w13,w219],[w261,w251,w2,w13,w32,w219],[w293,w261,w2,w13,w32,w219],[w261,w4,w128,w13,w32,w219],[w4,w2,w247,w13,w490,w219],[w2,w247,w491,w13,w32,w219],[w492,w2,w247,w13,w32,w219],[w251,w2,w247,w13,w32,w219],[w171,w2,w247,w13,w32,w219],[w2,w247,w13,w32,w219,w333],[w2,w247,w13,w32,w333],[w293,w2,w247,w13,w32,w219],[w4,w247,w282,w13,w32,w219],[w4,w128,w247,w13,w32,w219],[w211,w4,w247,w13,w32,w219],[w4,w2,w247,w218,w13,w32],[w357,w4,w2,w247,w13,w32],[w172,w2,w225,w13,w32,w219],[w172,w2,w225,w32,w219],[w172,w4,w218,w13,w32,w409],[w172,w341,w4,w13,w32,w219],[w172,w251,w2,w218,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 132 [17428733268364057949,17415595224321865138,17713204751071260445,3140119309526477792,11209528870504692409,1107636961626586895,8006822557606940575,6565983917440098065,6772445298648112477,16136672282108034831,1148694921242278641,16139875621121621967,17365615205936069873,17978635729585566175,17358485886762454557,1051044472190638560,2016764489192837116,18212308373156658203,17714300070871822815,2160237498070064992,17866307135675505422,738085833924576]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w381,w172,w4,w13,w32,w219],[w310,w172,w4,w2,w13,w219],[w172,w4,w319,w13,w32,w219],[w243,w351,w2,w238,w32,w241],[w1,w351,w2,w238,w13,w216],[w4,w351,w2,w238,w13,w219],[w464,w1,w2,w249,w32,w241],[w464,w1,w2,w238,w13,w216],[w464,w4,w2,w238,w13,w219],[w1,w385,w2,w238,w13,w216],[w4,w385,w2,w238,w13,w219],[w358,w1,w2,w238,w13,w216],[w358,w4,w2,w238,w13,w219],[w243,w128,w2,w249,w32,w241],[w1,w128,w2,w249,w13,w216],[w243,w128,w2,w238,w13,w216],[w330,w128,w2,w238,w13,w216],[w1,w2,w238,w13,w216,w226],[w1,w128,w238,w13,w216,w287],[w292,w1,w128,w238,w13,w216],[w4,w2,w238,w13,w226,w219],[w4,w128,w238,w13,w219,w287],[w292,w4,w128,w238,w13,w219],[w4,w493,w2,w238,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 71 [18253579800543230749,14684281503058168844,11078498909152123840,3310359033973631932,17510803543836253984,14177897733833410105,17991896723651361205,3082755502126099904,13531346671795829775,14]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w4,w2,w238,w13,w219,w233],[w4,w128,w221,w238,w13,w219],[w213,w4,w128,w238,w13,w219],[w292,w3,w4,w238,w13,w226],[w243,w2,w249,w238,w32,w241],[w1,w2,w249,w238,w13,w216],[w4,w2,w249,w238,w13,w219],[w243,w2,w249,w32,w241],[w311,w1,w2,w238,w13,w216],[w311,w4,w2,w238,w13,w219],[w1,w2,w494,w238,w13,w216],[w4,w2,w494,w238,w13,w219],[w1,w2,w495,w238,w32,w241],[w4,w2,w495,w238,w32,w313],[w496,w1,w2,w238,w13,w216],[w496,w4,w2,w238,w13,w219],[w243,w2,w238,w302,w32,w241],[w1,w2,w238,w302,w13,w216],[w4,w2,w238,w302,w13,w219],[w243,w2,w238,w13,w216,w241],[w330,w2,w238,w13,w216,w241],[w4,w221,w238,w13,w219,w241],[w243,w2,w238,w13,w216],[w330,w2,w238,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 131 [4624618540900272476,18052780605752745856,6930466969793395648,17757743890160812767,868298603469017040,13573865150396692271,14485487061038829673,2344599156617232059,16099333852110188745,12886821203660896258,14352792021359262394,1135176239488562885,3311447258402571996,6887346099011239088,207113003802484591,1061844570770053990,17963817215595578079,29288566720]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w1,w238,w13,w216,w287],[w292,w1,w2,w238,w13,w216],[w292,w1,w238,w13,w216],[w1,w2,w497,w238,w13,w216],[w1,w2,w238,w13,w216,w233],[w1,w2,w238,w303,w13,w216],[w317,w1,w2,w238,w13,w216],[w4,w238,w13,w219,w287],[w292,w4,w2,w238,w13,w219],[w4,w221,w238,w13,w216,w219],[w213,w4,w238,w13,w216,w219],[w4,w2,w497,w238,w13,w219],[w4,w2,w238,w303,w13,w219],[w317,w4,w2,w238,w13,w219],[w4,w2,w238,w218,w13,w216],[w4,w221,w2,w238,w13,w219],[w4,w221,w238,w13,w219],[w412,w4,w2,w238,w13,w219],[w213,w4,w238,w13,w219],[w4,w2,w285,w238,w13,w219],[w4,w2,w238,w218,w13,w219],[w357,w4,w2,w238,w13,w219],[w3,w4,w238,w262,w13,w216],[w3,w4,w238,w252,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 139 [11171385647245820639,14455371641503324928,13906274383486094283,13100612583424772366,9925373788736632833,13905349542351475423,66444694786248927,77369476311941634,10971316330120212488,11077779248727896252,16078124361077257631,7002522457032684562,14780399542199185935,9308364422273564904,17709314115831927519,14486953755739463981,18235883842282065115,53770484898773242,1631]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w292,w3,w4,w238,w13,w233],[w4,w2,w238,w13,w263,w216],[w250,w3,w4,w238,w13,w216],[w243,w128,w2,w253,w32,w241],[w1,w128,w2,w253,w13,w216],[w4,w128,w2,w253,w13,w219],[w3,w243,w351,w128,w2,w216],[w498,w2,w208,w13,w216],[w499,w2,w208,w13,w216],[w500,w2,w285,w13,w32,w241],[w1,w128,w2,w285,w13,w216],[w128,w2,w285,w286,w32,w241],[w128,w2,w285,w501,w13,w216],[w2,w285,w286,w32,w241],[w358,w1,w128,w2,w13,w219],[w358,w128,w2,w13,w219,w333],[w213,w358,w4,w128,w13,w219],[w3,w243,w128,w2,w302,w216],[w4,w2,w254,w13,w219],[w4,w128,w269,w13,w219],[w4,w128,w2,w360,w13,w219],[w255,w128,w2,w13,w219,w333],[w255,w4,w128,w221,w13,w219],[w255,w213,w4,w128,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 133 [1359808426382457608,864729469664751808,2512811107849219568,5743210198032592369,12369994050062496753,1509074953178909708,868345275575759119,18090110858897980411,5484077718162709376,12908124793291875039,1043516742833258929,17658433249847867919,16956322757909365293,7494798630245571437,3417156185687991007,15688327645160390103,16107162120641690045,3312998819233827106,13992111038353374338,2512757389085024027,10]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w500,w128,w2,w13,w219,w241],[w243,w128,w2,w13,w219,w241],[w365,w128,w2,w13,w219,w241],[w128,w2,w225,w13,w219,w241],[w128,w2,w225,w219,w241],[w231,w4,w128,w13,w219,w241],[w4,w306,w128,w13,w219,w241],[w213,w4,w128,w218,w13,w241],[w500,w128,w2,w13,w216,w219],[w243,w128,w2,w13,w216,w219],[w330,w128,w2,w13,w219],[w1,w128,w221,w13,w216],[w1,w128,w2,w218,w13,w216],[w3,w4,w128,w262,w13,w219],[w473,w4,w128,w2,w13,w219],[w3,w4,w128,w252,w13,w219],[w231,w3,w4,w128,w13,w216],[w3,w4,w306,w128,w13,w216],[w213,w3,w4,w128,w303,w13],[w317,w213,w3,w4,w128,w13],[w250,w3,w4,w128,w13,w219],[w3,w4,w128,w221,w13,w233],[w4,w128,w221,w285,w13,w219],[w231,w3,w4,w128,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 111 [1952018886675324699,13407140185016120031,6641667880708615665,16072904084414094445,14042709687563842850,14448663167652196799,13056743533567917006,3312290989738946785,8029104054862675059,13529111308870229490,13596615453795482561,17370251881968536753,1983610096401259401,9493458266874577167,3092877307177379574,3665676043092680653,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w3,w4,w306,w128,w13,w219],[w213,w3,w4,w128,w218,w13],[w357,w213,w3,w4,w128,w13],[w3,w4,w128,w319,w13,w219],[w128,w2,w13,w502,w219],[w363,w128,w2,w13,w219],[w128,w221,w2,w13,w219,w331],[w128,w221,w13,w219,w331],[w213,w128,w13,w219,w331],[w128,w2,w218,w13,w219,w331],[w365,w128,w2,w13,w216,w219],[w128,w221,w2,w13,w216,w333],[w128,w221,w13,w216,w333],[w220,w128,w2,w13,w219,w333],[w128,w2,w218,w13,w216,w333],[w128,w2,w225,w13,w216,w219],[w128,w2,w225,w216,w219],[w4,w128,w2,w369,w219],[w4,w128,w503,w2,w13,w219],[w386,w4,w128,w221,w13,w219],[w504,w4,w128,w221,w13,w216],[w4,w128,w2,w218,w13,w287],[w213,w4,w128,w221,w13,w216],[w231,w4,w128,w13,w216,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 193 [3665697094610451192,13454945548977828556,2204355550722314682,3313860837053823771,10500701751285832163,15217084521831840027,9158945040413620367,2016508920952107441,18157418145859690270,13581090222384910107,11528249351717707547,13970646263134270666,6065784026708177343,17415901632360388891,10677456065263531053,17418308038598336027,16641292977831900205,12173706657620095417,16076473549349581279,18249394488738904898,1016683686220522541,1947012988269493357,1987263851818646542,18129551740863962894,17832145840396278683,16076473565883929901,1981241871203025234,15367091114082732284,194979829]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w220,w4,w128,w221,w13,w219],[w4,w128,w221,w218,w13,w216],[w4,w306,w128,w13,w216,w219],[w220,w213,w4,w128,w13,w219],[w213,w4,w128,w218,w13,w216],[w505,w4,w128,w13,w219],[w4,w2,w370,w13,w219],[w4,w128,w277,w13,w219],[w4,w128,w2,w372,w13,w219],[w4,w2,w13,w222,w216,w219],[w128,w2,w218,w13,w373,w216],[w4,w2,w218,w13,w222,w216],[w4,w214,w128,w218,w13,w216],[w261,w4,w128,w218,w13,w216],[w500,w3,w2,w13,w216,w226],[w4,w128,w2,w13,w263,w287],[w500,w3,w128,w13,w216,w287],[w3,w243,w128,w13,w216,w287],[w3,w1,w128,w262,w13,w216],[w3,w1,w128,w252,w13,w216],[w292,w500,w3,w128,w13,w216],[w292,w3,w243,w128,w13,w216],[w1,w128,w2,w13,w263,w216],[w3,w243,w128,w2,w303,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 134 [4818663782170681115,13137808798501732135,18216147085761952241,3312488645838533933,9288423000453934197,13218541782905303480,16102377046037608895,13819185075850806354,17878033045202174505,16962014084620649773,3314583422099201020,16125685715422076837,5971690840016256082,3311130232796203005,13847998324159203573,15704527314321781343,3311763766394280432,7124443055037272016,16099808874981658500,15448155190790583394,62803746290]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_32 : List (List Nat) := [[w250,w3,w1,w128,w13,w216],[w128,w2,w13,w263,w265,w216],[w4,w2,w13,w263,w506,w216],[w4,w224,w128,w13,w263,w216],[w374,w4,w128,w13,w263,w216],[w507,w128,w2,w13,w331],[w508,w128,w2,w13,w331],[w375,w2,w225,w32,w219],[w509,w243,w2,w302,w32],[w510,w2,w13,w32,w219],[w378,w2,w225,w32,w219],[w243,w511,w2,w32,w241],[w243,w2,w263,w32,w241],[w224,w2,w13,w265,w32,w241],[w379,w2,w13,w265,w32,w241],[w2,w225,w263,w32,w241],[w289,w2,w13,w263,w265,w241],[w231,w4,w2,w263,w32,w241],[w4,w224,w13,w263,w32,w268],[w374,w4,w13,w263,w32,w268],[w250,w3,w243,w2,w32,w241],[w243,w512,w2,w302,w32,w241],[w243,w512,w2,w513,w32,w241],[w243,w512,w2,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_32 : LevelN true stop_T 5 stop_d_5_32 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 193 [13792555121718144496,7778437299168488950,7124531207926590962,6417053597052555148,2724498552919113228,6602547219343130818,1088563853139491343,17415914220265256378,6569674727223055917,16554903542194445403,7880012488112339344,3311752930308086619,13092445363176692726,2016517502759800469,13958280004244791067,15055755792298133205,7052368791410183182,10323972138394755571,6586789468797199798,1670263399413146326,8277395310683255519,5832414089694359026,13046662431281279711,13239405187244617959,17686444407369610679,7434864035544000301,6602836030284063455,9633449015006788127,3255436167210347821,194031778335]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_33 : List (List Nat) := [[w4,w221,w13,w514,w32,w219],[w515,w4,w2,w13,w32,w219],[w3,w243,w2,w516,w32,w241],[w299,w1,w2,w13,w32,w219],[w299,w3,w243,w2,w216,w32],[w299,w2,w13,w32,w219,w333],[w299,w213,w4,w13,w32,w219],[w301,w1,w2,w13,w219],[w301,w3,w243,w2,w216],[w301,w2,w13,w219,w333],[w301,w4,w221,w2,w13,w219],[w301,w213,w4,w2,w13,w219],[w243,w2,w302,w32,w219],[w2,w225,w302,w32,w219],[w4,w221,w269,w13,w32,w219],[w4,w2,w359,w13,w32,w219],[w4,w370,w269,w13,w219],[w269,w13,w32,w219,w333],[w4,w359,w269,w13,w32,w219],[w270,w2,w13,w32,w219,w333],[w517,w4,w2,w13,w32,w219],[w213,w4,w270,w13,w32,w219],[w270,w13,w32,w219,w333],[w517,w4,w270,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_33 : LevelN true stop_T 5 stop_d_5_33 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 153 [8587790222458220781,17658463703179144539,6624116850608277293,14295849518878108430,3744280587963389124,3124191354625975734,13743064035542000171,13218873439397213854,3314585237674746085,1990229153053105047,1971185298066600671,1004784000565622719,10687850619373088079,11231143091110874923,3312248551395805083,16552382063069067463,1052535387931410128,9438467216693238621,17091927938384556767,13093581991753636651,46060210]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_34 : List (List Nat) := [[w213,w4,w2,w360,w13,w32],[w518,w4,w2,w360,w13,w219],[w2,w361,w13,w32,w219],[w255,w221,w2,w13,w32,w333],[w255,w2,w225,w32,w219],[w4,w2,w362,w13,w32,w219],[w255,w231,w4,w2,w32,w219],[w519,w4,w2,w13,w32,w219],[w243,w221,w2,w13,w32,w241],[w231,w1,w2,w13,w32,w241],[w231,w3,w4,w13,w32,w268],[w243,w2,w218,w32,w241],[w231,w2,w13,w32,w333,w241],[w366,w221,w2,w13,w32,w241],[w380,w221,w2,w13,w32,w333],[w221,w2,w225,w13,w32,w241],[w221,w2,w225,w32,w241],[w231,w4,w2,w218,w32,w241],[w231,w4,w2,w13,w219,w472],[w4,w306,w2,w218,w32,w241],[w381,w2,w13,w32,w333,w241],[w310,w2,w218,w13,w333,w241],[w214,w2,w13,w373,w32,w241],[w381,w2,w13,w373,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_34 : LevelN true stop_T 5 stop_d_5_34 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 142 [13484586091577224691,1111715169974197977,16139875615183060943,8277588824712134002,1971185298066298303,13992105379969456987,6582950876401344283,1093133184009181979,3655097647188320063,13789296781227172336,16551208438016095667,13127260302861115888,2157706285912188341,13327139619210140608,10311866532111038063,12806565045250788347,6354009592563627959,17417252503660805659,14247466576123730843,18214725196515636940,180317368]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_35 : List (List Nat) := [[w310,w2,w218,w13,w373,w241],[w251,w214,w2,w218,w32,w241],[w4,w214,w218,w13,w32,w268],[w251,w2,w218,w338,w32,w241],[w381,w251,w2,w218,w32,w241],[w261,w251,w2,w218,w32,w241],[w261,w4,w218,w13,w32,w268],[w1,w2,w13,w382,w32,w241],[w3,w243,w2,w252,w32,w241],[w339,w4,w2,w218,w13,w32],[w231,w3,w4,w13,w32,w287],[w437,w4,w2,w13,w32,w219],[w1,w448,w2,w32,w219],[w243,w221,w2,w13,w216,w32],[w231,w1,w2,w13,w216,w32],[w243,w2,w303,w32,w219],[w250,w1,w2,w13,w32,w219],[w520,w4,w2,w13,w32,w219],[w243,w2,w218,w216,w32],[w310,w1,w2,w218,w13,w216],[w521,w221,w2,w13,w32,w219],[w243,w221,w2,w13,w32,w219],[w231,w1,w2,w13,w32,w219],[w4,w221,w285,w13,w32,w409]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_35 : LevelN true stop_T 5 stop_d_5_35 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 111 [7689818254146277243,3311792999823549169,8480764903264725973,3311428979743725227,13367492616657231861,12952173497416862385,13026998311300806069,10788755093409593841,7330315239319543286,12805340885838329435,3599609614287876533,6586078146308715295,13589128076353816566,2662115312517513695,17417066535857617243,44219]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_36 : List (List Nat) := [[w231,w28,w2,w13,w32,w219],[w231,w3,w4,w13,w32,w409],[w383,w3,w4,w221,w13,w32],[w1,w306,w2,w13,w32,w219],[w28,w306,w2,w13,w32,w219],[w4,w522,w2,w523,w13,w219],[w213,w243,w2,w13,w32,w219],[w213,w1,w2,w218,w13,w32],[w213,w28,w2,w218,w13,w32],[w213,w3,w251,w2,w218,w32],[w243,w2,w218,w32,w219],[w381,w1,w2,w13,w32,w219],[w310,w1,w2,w218,w13,w219],[w310,w1,w2,w13,w219],[w251,w2,w218,w263,w32,w219],[w310,w4,w2,w13,w263,w219],[w3,w4,w279,w2,w13,w219],[w524,w2,w13,w32,w219],[w385,w2,w225,w32,w219],[w4,w214,w218,w13,w32,w287],[w261,w4,w218,w13,w32,w287],[w310,w4,w2,w218,w13,w287],[w525,w4,w2,w218,w13,w32],[w526,w4,w2,w252,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_36 : LevelN true stop_T 5 stop_d_5_36 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 114 [13542808793103325483,14249328936439642556,14696860491413583291,1814370738498563163,3310937166569160684,12997915643168799171,12867592435185070513,6582964762796542961,17383642784541399910,17433911005860804909,11164875689834168095,13094661999179864865,13155823044933842353,16076544567400264117,16117078646082090898,13832012358934646098,259603579194045]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_37 : List (List Nat) := [[w2,w369,w32,w219,w333],[w4,w221,w2,w369,w32,w219],[w448,w2,w32,w219,w333],[w4,w448,w221,w2,w32,w219],[w527,w2,w13,w32,w219],[w386,w2,w225,w32,w219],[w231,w2,w13,w32,w219,w331],[w364,w221,w2,w13,w32,w219],[w221,w2,w387,w13,w32,w219],[w231,w2,w13,w216,w32,w333],[w366,w221,w2,w13,w216,w32],[w220,w221,w2,w13,w32,w333],[w221,w2,w225,w13,w216,w32],[w221,w2,w225,w216,w32],[w354,w231,w2,w13,w32,w219],[w220,w231,w4,w2,w32,w219],[w231,w4,w2,w218,w216,w32],[w4,w221,w13,w528,w32,w219],[w4,w2,w371,w13,w32,w219],[w4,w221,w277,w13,w32,w219],[w306,w2,w13,w32,w219,w331],[w354,w306,w2,w13,w32,w219],[w4,w306,w2,w218,w216,w32],[w522,w2,w13,w219,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_37 : LevelN true stop_T 5 stop_d_5_37 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 165 [16135568828187581436,11214227958719166866,5971635650496899883,3110680417988957617,13096115167987641325,12805336526741293461,13094658881138587061,13092445422608788981,15649430025910992833,3124402323898260315,9205390596749078009,17713134224953517041,2157701128553190445,11240123710484454336,3313048407521051359,16076588627692669417,12727981396425031570,18018636354182450833,18429259307529738797,3310393911924431785,15182111203932445689,15825470261696781518,15011955458652158350,17954520403182338750,5971716326109680685,125319]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_38 : List (List Nat) := [[w213,w2,w218,w13,w32,w331],[w213,w2,w387,w13,w32,w219],[w250,w213,w4,w13,w32,w219],[w529,w4,w2,w13,w32,w219],[w213,w4,w278,w13,w32,w219],[w213,w4,w2,w372,w13,w32],[w354,w213,w2,w218,w13,w32],[w250,w2,w13,w32,w219,w333],[w530,w2,w13,w32,w219],[w2,w303,w225,w32,w219],[w277,w13,w32,w219,w333],[w4,w370,w277,w13,w219],[w4,w371,w277,w13,w32,w219],[w278,w2,w13,w32,w219,w333],[w278,w13,w32,w219,w333],[w529,w4,w278,w13,w32,w219],[w518,w4,w2,w372,w13,w219],[w2,w367,w13,w32,w219],[w220,w2,w225,w32,w219],[w381,w2,w13,w32,w219,w331],[w310,w2,w218,w13,w219,w331],[w310,w2,w13,w219,w331],[w2,w218,w387,w32,w219],[w381,w2,w13,w216,w32,w333]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_38 : LevelN true stop_T 5 stop_d_5_38 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 159 [17488109890864520977,3311038448805693997,1034681510985276293,13093571202796772249,17356621568644593073,6772459448073843124,13093573401819024987,13384613098258026729,11736230580530707577,11736243173531154312,13448557647818796536,17992358518970299829,12747820936923423789,6591631581167071673,1971356376343175003,17418589509789621083,13095239420626073901,1872119874238656949,16139715988379922873,5345193184995155362,12762254524697078043,17637722824039837925,62862079261]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_39 : List (List Nat) := [[w310,w2,w218,w13,w216,w333],[w354,w2,w13,w338,w32,w219],[w4,w279,w2,w13,w216,w219],[w214,w2,w13,w373,w216,w32],[w381,w2,w13,w373,w216,w32],[w310,w2,w218,w13,w373,w216],[w251,w214,w2,w218,w216,w32],[w251,w2,w218,w338,w216,w32],[w381,w251,w2,w218,w216,w32],[w261,w251,w2,w218,w216,w32],[w4,w279,w2,w218,w13,w216],[w2,w531,w13,w532,w32,w219],[w231,w2,w531,w13,w32,w219],[w221,w2,w533,w13,w32,w219],[w231,w171,w2,w13,w32,w219],[w231,w2,w13,w32,w219,w333],[w366,w221,w2,w13,w32,w219],[w388,w221,w2,w13,w32,w333],[w221,w2,w225,w13,w32,w219],[w221,w2,w225,w32,w219],[w355,w231,w2,w13,w32,w219],[w231,w4,w2,w13,w534,w219],[w231,w535,w4,w2,w13,w219],[w231,w213,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_39 : LevelN true stop_T 5 stop_d_5_39 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 123 [13896470126453791564,6675738310927490252,1963835196396724044,18065933693989048155,12732484717057859490,16874415692935834385,13192832331627475679,12889082182071168506,10572741437152025587,18378956545000707359,12806367268361030445,17419869547489402353,6583054243398114299,18154486985590682335,16094593130758609691,17418251064057116850,12334789501080304800,17418712655102492187,11226117044344396795,114377]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_40 : List (List Nat) := [[w536,w231,w2,w13,w32,w219],[w537,w231,w2,w13,w32,w219],[w231,w251,w2,w13,w32,w219],[w293,w231,w2,w13,w32,w219],[w231,w4,w128,w13,w32,w219],[w231,w211,w4,w13,w32,w219],[w231,w4,w2,w13,w32,w409],[w231,w4,w2,w538,w32,w219],[w391,w231,w4,w2,w32,w219],[w231,w4,w2,w218,w32,w219],[w388,w231,w4,w2,w32,w219],[w535,w4,w2,w218,w13,w219],[w383,w4,w2,w13,w32],[w213,w4,w2,w218,w13,w32],[w4,w221,w13,w338,w32,w219],[w310,w4,w221,w2,w13,w219],[w4,w221,w282,w13,w32,w219],[w4,w214,w218,w13,w32,w409],[w261,w4,w218,w13,w32,w409],[w310,w4,w2,w218,w13,w409],[w539,w4,w2,w218,w13,w32],[w213,w4,w2,w413,w13,w32],[w540,w4,w2,w413,w13,w219],[w541,w2,w13,w393,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_40 : LevelN true stop_T 5 stop_d_5_40 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 70 [5904990637392604665,12889297923848665387,12889022718847966478,8480789108705002943,17010587036153725367,6704784488089221213,15722009245576068187,2072714519979503093,12820882459678602383,14250198375907377594,103931806]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_41 : List (List Nat) := [[w541,w306,w2,w13,w32,w219],[w213,w337,w2,w13,w32,w219],[w213,w541,w2,w218,w13,w32],[w213,w4,w2,w218,w393,w32],[w542,w306,w2,w13,w32,w219],[w213,w4,w306,w2,w218,w32],[w543,w306,w2,w13,w32,w219],[w544,w306,w2,w13,w32,w219],[w251,w306,w2,w13,w32,w219],[w171,w306,w2,w13,w32,w219],[w306,w2,w13,w32,w219,w333],[w293,w306,w2,w13,w32,w219],[w4,w306,w128,w13,w32,w219],[w211,w4,w306,w13,w32,w219],[w4,w306,w2,w218,w32,w219],[w388,w4,w306,w2,w32,w219],[w213,w171,w2,w218,w13,w32],[w213,w2,w218,w13,w32,w333],[w213,w2,w225,w13,w32,w219],[w213,w2,w225,w32,w219],[w293,w213,w2,w218,w13,w32],[w381,w213,w4,w13,w32,w219],[w310,w213,w4,w2,w13,w219],[w213,w542,w2,w218,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_41 : LevelN true stop_T 5 stop_d_5_41 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 87 [14041990457591724331,7142137000423599605,17063290795396154079,3141589958694977481,11253917919226074399,10144372204067537631,14042043713037120952,14042042613797877179,14042219300689554936,18166281866866193852,13817520564620753947,13959965737229349345,13894413343498810821,14245117480553632252,14]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_42 : List (List Nat) := [[w213,w2,w218,w13,w373,w32],[w397,w213,w2,w218,w13,w32],[w213,w251,w2,w218,w13,w32],[w213,w251,w2,w218,w32],[w213,w4,w218,w13,w338,w32],[w381,w213,w4,w218,w13,w32],[w213,w4,w128,w218,w13,w32],[w211,w213,w4,w218,w13,w32],[w213,w4,w2,w218,w13,w545],[w310,w213,w4,w2,w218,w13],[w213,w546,w4,w2,w13,w32],[w213,w4,w283,w13,w32,w219],[w214,w2,w13,w373,w32,w219],[w381,w2,w13,w373,w32,w219],[w310,w2,w218,w13,w373,w219],[w310,w2,w13,w373,w219],[w381,w171,w2,w13,w32,w219],[w310,w171,w2,w218,w13,w219],[w310,w171,w2,w13,w219],[w381,w2,w13,w32,w219,w333],[w310,w2,w218,w13,w219,w333],[w310,w2,w13,w219,w333],[w251,w214,w2,w218,w32,w219],[w242,w4,w2,w218,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_42 : LevelN true stop_T 5 stop_d_5_42 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 94 [5905821906352692315,15194882553513366239,14608183030883348163,16135531168827047630,15194880076109706450,16091909862355447286,3312375932962915794,3311760641182850845,17706834099897760125,12974660514393726253,13957798261614657777,3311748477840200702,1088535151909271965,12478902499101827508,8093525088305806991,3046606361907935]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_43 : List (List Nat) := [[w4,w214,w13,w338,w32,w219],[w310,w4,w214,w2,w13,w219],[w397,w2,w13,w338,w32,w219],[w251,w2,w218,w338,w32,w219],[w310,w4,w2,w13,w338,w219],[w251,w2,w13,w338,w32,w219],[w293,w2,w13,w338,w32,w219],[w381,w251,w2,w218,w32,w219],[w381,w261,w4,w13,w32,w219],[w381,w310,w4,w2,w13,w219],[w4,w2,w347,w218,w13,w219],[w397,w261,w2,w13,w32,w219],[w261,w251,w2,w218,w32,w219],[w310,w261,w4,w2,w13,w219],[w310,w4,w2,w547,w13,w219],[w310,w4,w279,w2,w13,w219],[w4,w2,w350,w13,w219],[w282,w13,w32,w219,w333],[w4,w350,w282,w13,w219],[w283,w2,w13,w32,w219,w333],[w283,w13,w32,w219,w333],[w388,w2,w225,w32,w219],[w1,w285,w13,w32,w287],[w285,w501,w13,w32,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_43 : LevelN true stop_T 5 stop_d_5_43 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 132 [18357156747518137055,5561377997991971885,14627079020286431967,17713466150575217435,18361984906261880657,3312881117227449645,17428927456812407789,13957166393025167303,4610691024745803262,6772419338862272116,12818053080215674364,8843580610338735541,8705209529534775239,12962168746321784311,16094557878517482469,11050456189382816482,3310622638197136155,6569391876869086030,13092723577342958366,17131970126572284341,11223240432196706139]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_44 : List (List Nat) := [[w2,w285,w286,w216,w32],[w548,w4,w2,w285,w13,w32],[w4,w400,w285,w13,w32,w287],[w548,w4,w285,w13,w32,w287],[w4,w285,w13,w226,w287],[w549,w3,w4,w13,w226],[w339,w243,w2,w13,w216,w32],[w339,w1,w2,w303,w13,w32],[w339,w4,w2,w13,w263,w32],[w1,w2,w13,w263,w32,w287],[w3,w243,w2,w303,w32,w287],[w2,w13,w263,w265,w32,w287],[w4,w224,w13,w263,w32,w287],[w374,w4,w13,w263,w32,w287],[w289,w4,w2,w13,w263,w287],[w288,w4,w2,w13,w263,w32],[w4,w2,w13,w263,w226,w287],[w550,w3,w4,w2,w13,w226],[w3,w243,w2,w262,w216,w32],[w1,w2,w13,w382,w216,w32],[w3,w243,w2,w252,w216,w32],[w243,w2,w263,w216,w32],[w289,w1,w2,w13,w263,w216],[w224,w2,w13,w265,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_44 : LevelN true stop_T 5 stop_d_5_44 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 141 [13093620940598418203,2375004167756459509,18018636355071226089,6592757435064872493,9421797322071225615,13383589514015466207,9863691911110065017,11207339180792685175,15122836089028063687,14968244284696702457,17856606457876590066,17704435061389766189,11226961480947557661,18150315659018232543,7124478431374077485,16009733398863949308,3313979783753956447,1016422830938508047,17500807033693328831,2247846390231578033,13142738324029320691,17500930314639433573,3312045399513287010,63]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_45 : List (List Nat) := [[w379,w2,w13,w265,w216,w32],[w2,w225,w263,w216,w32],[w289,w2,w13,w263,w265,w216],[w231,w4,w2,w263,w216,w32],[w4,w401,w2,w13,w263,w216],[w250,w3,w243,w2,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_45 : LevelN true stop_T 5 stop_d_5_45 := levelStep_fast (nl := 391) (nx := stop_x_4) (decHints stop_P 42 [16086626924060691548,17970171048555836658,3311753155734887248,2265079668138531615,3310397261134630559,5728347780339948415,18315570562156342775,18051235662074852127,1004904046416]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ (stop_d_5_6 ++ stop_d_5_7)) ++ (stop_d_5_8 ++ (stop_d_5_9 ++ stop_d_5_10)))) ++ (((stop_d_5_11 ++ (stop_d_5_12 ++ stop_d_5_13)) ++ (stop_d_5_14 ++ (stop_d_5_15 ++ stop_d_5_16))) ++ ((stop_d_5_17 ++ (stop_d_5_18 ++ stop_d_5_19)) ++ (stop_d_5_20 ++ (stop_d_5_21 ++ stop_d_5_22))))) ++ ((((stop_d_5_23 ++ stop_d_5_24) ++ (stop_d_5_25 ++ (stop_d_5_26 ++ stop_d_5_27))) ++ ((stop_d_5_28 ++ (stop_d_5_29 ++ stop_d_5_30)) ++ (stop_d_5_31 ++ (stop_d_5_32 ++ stop_d_5_33)))) ++ (((stop_d_5_34 ++ (stop_d_5_35 ++ stop_d_5_36)) ++ (stop_d_5_37 ++ (stop_d_5_38 ++ stop_d_5_39))) ++ ((stop_d_5_40 ++ (stop_d_5_41 ++ stop_d_5_42)) ++ (stop_d_5_43 ++ (stop_d_5_44 ++ stop_d_5_45))))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 (LevelN_append stop_l_5_6 stop_l_5_7)) (LevelN_append stop_l_5_8 (LevelN_append stop_l_5_9 stop_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_11 (LevelN_append stop_l_5_12 stop_l_5_13)) (LevelN_append stop_l_5_14 (LevelN_append stop_l_5_15 stop_l_5_16))) (LevelN_append (LevelN_append stop_l_5_17 (LevelN_append stop_l_5_18 stop_l_5_19)) (LevelN_append stop_l_5_20 (LevelN_append stop_l_5_21 stop_l_5_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_23 stop_l_5_24) (LevelN_append stop_l_5_25 (LevelN_append stop_l_5_26 stop_l_5_27))) (LevelN_append (LevelN_append stop_l_5_28 (LevelN_append stop_l_5_29 stop_l_5_30)) (LevelN_append stop_l_5_31 (LevelN_append stop_l_5_32 stop_l_5_33)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_34 (LevelN_append stop_l_5_35 stop_l_5_36)) (LevelN_append stop_l_5_37 (LevelN_append stop_l_5_38 stop_l_5_39))) (LevelN_append (LevelN_append stop_l_5_40 (LevelN_append stop_l_5_41 stop_l_5_42)) (LevelN_append stop_l_5_43 (LevelN_append stop_l_5_44 stop_l_5_45))))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 1086 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w10,w251,w2,w291,w32,w241],[w10,w4,w2,w291,w538,w32,w241],[w10,w4,w2,w291,w13,w216,w32],[w406,w10,w4,w2,w13,w216,w32],[w314,w4,w128,w2,w291,w32,w241],[w314,w4,w128,w2,w23,w13,w216],[w314,w4,w2,w291,w402,w32,w241],[w314,w4,w2,w291,w23,w216,w32],[w314,w4,w291,w32,w241,w268],[w290,w314,w4,w291,w32,w241],[w314,w4,w2,w551,w291,w32,w241],[w314,w4,w2,w552,w291,w32,w241],[w314,w4,w2,w291,w216,w32,w241],[w314,w4,w2,w291,w216,w32],[w410,w314,w4,w2,w291,w32],[w314,w4,w2,w402,w23,w13,w216],[w314,w4,w2,w402,w13,w216],[w314,w4,w2,w553,w32,w241],[w357,w4,w2,w23,w13,w32,w241],[w292,w314,w4,w23,w13,w32,w241],[w406,w314,w4,w2,w13,w32,w241],[w317,w314,w4,w2,w23,w32,w241],[w357,w4,w2,w23,w13,w216,w32],[w314,w4,w23,w13,w216,w32,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 172 [18059935572507607525,17870779334766908833,20599957491288625,3273342683813628207,831712105711643228,11732669436628350987,11929292749971197578,14857197852212694364,9366041707850807509,5728859304954553990,2270366798362674430,7872011086032438920,12365031597599098473,13144519583113897472,7980017949425253216,585280206101425942,2013949125039179807,770543202482485937,1903]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w292,w314,w4,w23,w13,w216,w32],[w314,w4,w2,w13,w216,w32,w409],[w406,w314,w4,w2,w13,w216,w32],[w317,w314,w4,w2,w23,w216,w32],[w16,w251,w2,w291,w32,w241],[w3,w251,w291,w32,w241,w268],[w290,w3,w251,w291,w32,w241],[w3,w251,w2,w552,w291,w32,w241],[w464,w3,w4,w20,w23,w32,w241],[w3,w4,w20,w128,w23,w13,w216],[w554,w3,w4,w20,w2,w32,w241],[w3,w4,w20,w2,w402,w13,w216],[w4,w20,w2,w23,w13,w32,w219],[w4,w20,w404,w23,w13,w32,w241],[w554,w3,w4,w20,w23,w32,w241],[w3,w4,w20,w402,w23,w13,w216],[w3,w4,w20,w402,w13,w216],[w4,w20,w23,w13,w32,w219,w241],[w470,w3,w4,w23,w13,w32,w241],[w406,w3,w4,w20,w13,w32,w241],[w317,w3,w4,w20,w23,w32,w241],[w4,w20,w23,w13,w216,w32,w219],[w4,w20,w23,w13,w32,w219],[w3,w4,w23,w13,w216,w32,w469]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 154 [17579835626540940863,8018693284612214955,15114575014976913911,11671881213255218634,6655384626534675231,12257791497649003548,13961935932389089503,11669076029355450818,2048130871312788781,2039280510074675114,2066357671317035903,17867178741419700047,12350747243777680900,13162803085433333419,17874693883094805178,5722593864310556173,17764000545485420137,14754045288164536069,11799900438780]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w470,w3,w4,w23,w13,w216,w32],[w3,w4,w20,w13,w216,w32,w409],[w406,w3,w4,w20,w13,w216,w32],[w317,w3,w4,w20,w23,w216,w32],[w172,w3,w4,w402,w13,w216],[w3,w4,w23,w13,w216,w32,w411],[w172,w4,w23,w13,w216,w32,w219],[w172,w4,w23,w13,w32,w219],[w406,w172,w3,w4,w13,w216,w32],[w464,w3,w4,w2,w291,w32,w241],[w3,w4,w128,w2,w291,w13,w216],[w4,w128,w2,w23,w13,w216,w219],[w4,w128,w2,w23,w13,w219],[w292,w3,w4,w128,w23,w13,w216],[w406,w3,w4,w128,w2,w13,w216],[w554,w3,w4,w2,w291,w32,w241],[w3,w4,w2,w291,w402,w13,w216],[w4,w2,w291,w23,w13,w32,w219],[w290,w16,w4,w291,w13,w32,w241],[w16,w4,w2,w291,w538,w32,w241],[w16,w4,w2,w291,w13,w216,w32],[w410,w16,w4,w2,w291,w13,w32],[w4,w2,w291,w404,w13,w32,w241],[w3,w4,w291,w538,w32,w241,w268]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 149 [10735678450958126251,7046633039870340044,12808737253436599134,8133466807990340266,9828683978845674882,7026302475505658207,632990881493870209,13261728274089900335,11074906883566794766,66290521097214751,14781728184615276367,12257393068632352879,14961079045103586445,9268964435007996006,2844982880240415]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w290,w3,w4,w291,w538,w32,w241],[w4,w2,w291,w13,w32,w219,w241],[w292,w3,w4,w291,w13,w32,w241],[w317,w3,w4,w2,w291,w32,w241],[w4,w2,w291,w13,w216,w32,w219],[w4,w2,w291,w13,w32,w219],[w3,w4,w291,w13,w216,w32,w287],[w292,w3,w4,w291,w13,w216,w32],[w317,w3,w4,w2,w291,w216,w32],[w3,w4,w2,w294,w13,w216],[w405,w4,w2,w13,w216,w32,w219],[w405,w4,w2,w13,w32,w219],[w292,w405,w3,w4,w13,w216,w32],[w4,w2,w402,w23,w13,w216,w219],[w4,w2,w402,w23,w13,w219],[w292,w3,w4,w402,w23,w13,w216],[w406,w3,w4,w2,w402,w13,w216],[w4,w2,w402,w13,w219,w241],[w4,w2,w402,w13,w216,w219],[w3,w4,w402,w13,w216,w287],[w292,w3,w4,w2,w402,w13,w216],[w292,w3,w4,w402,w13,w216],[w4,w2,w23,w13,w263,w32,w241],[w250,w3,w4,w23,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 271 [17766189526557072223,8019659567468240723,3580840841583755513,1122162855579463521,1193981121212764008,1953179054371266576,3231328744844853089,16284787128921967347,12680797765424331507,10086686698884941413,12697929101361527435,7113878408282378047,1960666074236118662,12824558387732637240,12824558007659233408,356312900540506009,13616192260189718776,9190680325004373208,9915553749449611951,16999732400752341001,12392657156757843640,12369981565900403177,18147569096799010744,13454062646406618107,616914719063785482,12839676508544938432,12682394011378056106,15761120612411157178,14096530418944896948,51]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w407,w3,w4,w2,w13,w32,w241],[w4,w512,w23,w13,w513,w32,w241],[w299,w3,w4,w23,w13,w216,w32],[w301,w3,w4,w2,w23,w13,w216],[w4,w2,w23,w302,w13,w32,w219],[w4,w221,w23,w13,w32,w219,w241],[w4,w2,w23,w218,w13,w32,w241],[w292,w3,w4,w555,w13,w32,w241],[w3,w4,w23,w252,w13,w32,w241],[w3,w4,w2,w556,w13,w32,w241],[w4,w385,w2,w23,w13,w32,w219],[w4,w23,w13,w32,w219,w287],[w292,w4,w2,w23,w13,w32,w219],[w4,w221,w23,w13,w216,w32,w219],[w213,w4,w23,w13,w216,w32,w219],[w4,w2,w497,w23,w13,w32,w219],[w406,w4,w2,w23,w13,w32,w219],[w4,w2,w285,w23,w13,w216,w32],[w4,w2,w23,w303,w13,w32,w219],[w317,w4,w2,w23,w13,w32,w219],[w4,w2,w23,w218,w13,w216,w32],[w4,w221,w2,w23,w13,w32,w219],[w4,w221,w23,w13,w32,w219],[w412,w4,w2,w23,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 168 [9445722957046535099,2003242080879518635,2033967532023539739,18363471794945111727,18124954338895796493,17478241468350148840,16991378257163808704,12691421304154392304,10218458578710753713,2889916546179784475,18102227618432609072,13933894499697212562,2394500270002387099,14485734818935534175,1117377375956894939,17442196134069005554,15613704982265567773,15110052755962531468,142627520630156]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w213,w4,w23,w13,w32,w219],[w4,w2,w285,w23,w13,w32,w219],[w4,w2,w285,w13,w32,w219],[w4,w2,w23,w218,w13,w32,w219],[w357,w4,w2,w23,w13,w32,w219],[w3,w4,w23,w303,w13,w32,w287],[w317,w3,w4,w23,w13,w32,w287],[w3,w4,w23,w262,w13,w216,w32],[w292,w3,w4,w555,w13,w216,w32],[w3,w4,w23,w252,w13,w216,w32],[w3,w4,w2,w303,w13,w32,w409],[w3,w4,w2,w403,w13,w216,w32],[w3,w4,w2,w556,w13,w216,w32],[w4,w2,w23,w13,w263,w216,w32],[w250,w3,w4,w23,w13,w216,w32],[w407,w3,w4,w2,w13,w216,w32],[w16,w1,w2,w13,w216,w32,w241],[w16,w4,w2,w13,w32,w219,w241],[w317,w16,w3,w4,w2,w32,w241],[w16,w1,w2,w13,w216,w32],[w16,w4,w2,w13,w216,w32,w219],[w16,w4,w2,w13,w32,w219],[w16,w3,w4,w13,w216,w32,w287],[w317,w16,w3,w4,w2,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 226 [1048390794568302728,15416981792684629965,10362599062714728952,3156882719423446168,1265760780041136952,9382106447526146575,1018719685167947288,9320472133390810264,4259824781441020383,18432978264322443708,13903505840727093703,12298124369497354540,3185727974009712339,13308612901984268539,1130455953220822527,16099380323816095667,17685908212510214321,7049756209749132970,1953269654110317299,17756200053943290827,1222462836147609472,1095248938074595174,11036922947583300088,3580840403741992491,8024421622514978662,1576370396977]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w410,w16,w1,w2,w13,w32],[w314,w18,w4,w2,w216,w32],[w295,w3,w4,w2,w13,w216],[w18,w1,w2,w13,w216,w32],[w18,w4,w2,w13,w216,w32,w219],[w18,w4,w2,w13,w32,w219],[w292,w3,w18,w4,w13,w216,w32],[w10,w4,w2,w249,w13,w32,w241],[w311,w10,w4,w2,w13,w32,w241],[w10,w4,w2,w238,w13,w216],[w10,w441,w1,w2,w13,w32,w241],[w10,w314,w441,w4,w2,w32,w241],[w154,w10,w314,w4,w2,w13,w216],[w154,w10,w1,w2,w13,w216],[w154,w10,w4,w2,w13,w216,w219],[w154,w4,w2,w238,w13,w216],[w314,w441,w4,w2,w32,w241],[w172,w154,w314,w4,w32,w241],[w154,w314,w4,w2,w13,w216],[w154,w3,w4,w20,w13,w216],[w172,w154,w3,w4,w13,w216],[w154,w4,w2,w13,w219,w241],[w154,w4,w2,w13,w216,w219],[w154,w3,w4,w13,w216,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 420 [14657078012754303899,2188756478476488651,17878197597773400095,1134820137227544614,7188272750168751536,9224979246785231646,18306963714197586358,9345928450176215176,10367566098675661571,64880055191966394,7356659762980677646,2808433521832361487,8879869175669963407,17370272473903390873,10000395529832339728,6328973307455851499,1124967557898461189,1220722450696506881,18126875551008362376,10441605081925126160,17982797169599511342,18134777444758563600,2192052046816586747,821377705788025771,840867164898164742,1036478303481268235,10874974477755267499,7522888902977650790,14611555893280158287,1035834969511714826,7695163620269876907,12351887974340781739,2191764438496225963,13744617382805613483,11592152926601014144,7362973346800699801,10282210254277032192,11095495756833561595,17941210113817288927,10353787340365000502,38557169941483259,40453970476116907]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w292,w154,w3,w4,w13,w216],[w172,w10,w314,w4,w216,w32],[w464,w10,w314,w4,w2,w32,w241],[w10,w314,w4,w128,w2,w13,w216],[w412,w314,w4,w2,w13,w32,w241],[w357,w10,w4,w2,w13,w32,w241],[w292,w10,w314,w4,w13,w32,w241],[w317,w10,w314,w4,w2,w32,w241],[w314,w4,w2,w13,w216,w32,w417],[w412,w314,w4,w2,w13,w216,w32],[w357,w10,w4,w2,w13,w216,w32],[w10,w314,w4,w13,w216,w32,w287],[w292,w10,w314,w4,w13,w216,w32],[w317,w10,w314,w4,w2,w216,w32],[w10,w236,w2,w13,w32,w557],[w297,w10,w236,w2,w13,w32,w241],[w297,w10,w236,w2,w13,w32],[w10,w236,w13,w32,w241,w268],[w290,w10,w236,w13,w32,w241],[w10,w4,w20,w13,w32,w219,w241],[w317,w10,w3,w4,w20,w32,w241],[w3,w4,w20,w13,w216,w32,w417],[w10,w4,w20,w13,w216,w32,w219],[w10,w4,w20,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 243 [17272676454567166432,17272670966242037120,11885006493658561200,16583650811448674408,16160417949165805809,13022188057929681280,800658671678462647,9365336656182356747,17415678406769773240,2065771769315955144,12857733988698152796,2158538241513918970,10163794490723810637,982014581853100941,10164889138805981402,15266019425260736397,17785241667366278595,15123029209381813736,15623216710727486409,1220731482840611256,7866958474312945244,971505781525339181,14252434727231188237,17785490933610108885,3174662833209044253,14725870062317254379,17662978077968089259,6922051100425461120,2270085159347185681,949690160773]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w10,w3,w4,w13,w216,w32,w469],[w317,w10,w3,w4,w20,w216,w32],[w410,w10,w1,w20,w13,w32],[w10,w3,w4,w13,w216,w32,w411],[w412,w172,w3,w4,w13,w216,w32],[w172,w10,w4,w13,w216,w32,w219],[w172,w10,w4,w13,w32,w219],[w464,w10,w1,w2,w13,w32,w241],[w10,w4,w128,w2,w13,w216,w219],[w10,w1,w2,w303,w13,w32,w241],[w10,w4,w2,w13,w263,w32,w241],[w416,w1,w2,w13,w32,w241],[w299,w10,w1,w13,w32,w241],[w301,w10,w1,w2,w13,w32,w241],[w301,w10,w3,w4,w2,w13,w216],[w10,w1,w2,w302,w13,w216,w32],[w10,w4,w2,w302,w13,w32,w219],[w3,w4,w2,w413,w13,w32,w241],[w10,w4,w221,w13,w32,w219,w241],[w10,w4,w2,w218,w13,w32,w241],[w10,w3,w4,w252,w13,w32,w241],[w292,w10,w1,w13,w32,w241],[w317,w10,w1,w2,w13,w32,w241],[w3,w4,w2,w303,w13,w32,w417]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 198 [12658436259945664427,16269359233245191677,14193852759023935328,15893024574871501391,12745152837879121141,1216499151295373769,11172865592671438433,2486233823255254475,16072638003147409561,8969820002828988897,7821834146040806780,3323079138333392236,12740924945131711789,2055849046235532990,14343714248926089672,717446589006327985,17994280615826551547,9442341984184270365,13482490984325264299,2373873887785507663,2159724371283456384,15049828977979023262,9010307697024563152,8138509073101473917,17297056761299827996,6682811821202545578,251]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w3,w4,w2,w558,w13,w216,w32],[w3,w4,w2,w413,w13,w216,w32],[w292,w10,w4,w13,w32,w219],[w10,w4,w221,w13,w216,w32,w219],[w213,w10,w4,w13,w216,w32,w219],[w10,w4,w2,w303,w13,w32,w219],[w317,w10,w4,w2,w13,w32,w219],[w10,w4,w2,w218,w13,w216,w32],[w559,w4,w2,w13,w32,w219],[w10,w4,w221,w13,w32,w219],[w213,w10,w4,w13,w32,w219],[w10,w4,w2,w218,w13,w32,w219],[w357,w10,w4,w2,w13,w32,w219],[w10,w1,w13,w216,w32,w287],[w10,w3,w4,w303,w13,w32,w287],[w317,w10,w3,w4,w13,w32,w287],[w10,w3,w4,w262,w13,w216,w32],[w10,w3,w4,w252,w13,w216,w32],[w292,w10,w1,w13,w216,w32],[w10,w1,w2,w303,w13,w216,w32],[w10,w4,w2,w13,w263,w216,w32],[w317,w10,w1,w2,w13,w216,w32],[w29,w251,w20,w32,w241,w268],[w290,w29,w251,w20,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 317 [13957730425887633435,116844211092830398,13815512165620974810,2274873199713028671,17662872493483563781,2158384510980849696,13588259305544605662,15689441666213732125,12761825656802707185,12747863916938131834,3683946823338688738,1766170484746955537,13316525080337646113,17442249980882420145,16775080808310710048,1983908190070185461,4548059613801673183,1274832619596283567,17359960518954974153,12815163995079802653,17421023389819199249,14036681121024741149,12618519149864153537,17428702829212536348,15123022614964736713,18154537501377559220,1133987916271427544,8138302554921442807,14924349787187218831,1117387265817049375,17423848476610507191,13699372865704550256,14343854621947670451,6684746677588063729,6655218288544210011,1258575067567165019,9147337906394635023,4257508837766814743,3255358354855784718,8578812918902094519,1893839089]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w299,w29,w251,w2,w32,w241],[w464,w29,w4,w20,w2,w32,w241],[w29,w4,w20,w128,w2,w13,w216],[w29,w4,w20,w128,w13,w216],[w4,w20,w2,w13,w32,w230],[w29,w4,w2,w342,w13,w216],[w172,w29,w4,w128,w13,w216],[w172,w4,w2,w13,w32,w230],[w4,w128,w2,w13,w230,w241],[w4,w128,w2,w13,w216,w230],[w4,w128,w2,w13,w230],[w29,w4,w128,w13,w216,w287],[w292,w29,w4,w128,w2,w13,w216],[w292,w29,w4,w128,w13,w216],[w4,w418,w2,w13,w32,w230],[w307,w4,w2,w13,w32,w230],[w4,w2,w218,w13,w32,w230],[w172,w3,w4,w128,w232,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 472 [17561629610011725613,8273910429465686448,1689097312038227883,18383126016170007311,17826389030531924767,4902999476935554857,8392364754013782215,1085712693959440731,2318780964442019256,2159491496139496219,8989691509752854527,8359489557341015144,16967030174631643831,1036046129911038187,4903482623234275172,8178842285106491591,17878028293651303943,9286850957957750829,12364762349520825847,16999681867492997527,1949635046309358471,13339102340355487864,124302816925968762,12805963462177434480,1953279894649048702,4511692991241389031,16185023226460291295,16970040286463359664,207033034262650360,17878032691697298933,9740871596039442477,1060719185642914023,1030612342737963035,12370111761311288747,17031366641121407463,1234036819092228443,17503255352366007007,9345453024243052589,13262705471438461723,18159322392136943029,207072677893558317,3310629571831536526,9807696693648615568,17011706638778874203,1359948561338014481,1278743976458100608,2390838630360866935,9529618670818537953,8475623044844119924,130895373716151]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w172,w4,w2,w232,w32,w219],[w3,w4,w421,w128,w13,w216],[w4,w421,w2,w13,w32,w219],[w3,w4,w2,w422,w13,w216],[w423,w3,w4,w128,w13,w216],[w423,w4,w2,w13,w32,w219],[w4,w128,w2,w13,w232,w219],[w4,w221,w2,w13,w232,w32,w219],[w4,w2,w13,w232,w32,w219,w409],[w412,w4,w2,w13,w232,w32,w219],[w213,w4,w2,w13,w232,w32,w219],[w4,w2,w218,w232,w32,w219],[w4,w2,w13,w263,w32,w219],[w314,w322,w4,w128,w2,w13],[w172,w314,w64,w4,w128,w241],[w172,w314,w64,w4,w2,w216],[w311,w64,w4,w2,w13,w241],[w464,w314,w64,w4,w2,w241],[w435,w64,w4,w2,w13,w241],[w357,w64,w4,w2,w13,w241],[w292,w314,w64,w4,w2,w13,w241],[w317,w314,w64,w4,w2,w241],[w357,w64,w4,w2,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 493 [1359955206319116697,11490949947019292948,3492551757629301,14358615445080523878,8623345952268794032,1565017438661716852,12804251612495274014,1359937007909940721,3312226304388088279,13308355993954711425,2064652214629939112,14373540436700849676,3141590224421011649,1359937555882049761,13695184375815609224,18084335769131385109,4896232416067893639,9131559378543621888,17947653173516302215,7347350044671139595,2090283690632174482,2011996293326626609,2512764697933065720,12790577181804945171,2512745926136557834,17425855082635464374,514218711193074170,9380431856376999083,13356444077834969823,574356008396254229,11686269436752440823,1275048324913750129,17436014787613815015,2126212217405760185,1159996721102743032,3712077054695579920,28875889532858594,8073118742537484153,12733178494868266503,9225061017891227232,7084024665381986116,12808111587355326510,16585620970921588920,13239087619049122482,2209928687522240442,9808383350544239499,8133985505515146763,3311569021134399350,8896780802671214643,8603969748227853067,12355186742506600363,15881495603062]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w314,w64,w4,w2,w13,w216,w287],[w292,w314,w64,w4,w2,w13,w216],[w317,w314,w64,w4,w2,w216],[w314,w64,w441,w4,w2,w241],[w154,w314,w322,w4,w2,w13],[w172,w154,w314,w64,w4,w241],[w314,w64,w4,w2,w553,w241],[w314,w64,w429,w4,w2,w13,w241],[w314,w64,w428,w4,w2,w241],[w357,w322,w64,w4,w2,w13],[w314,w322,w64,w427,w2,w13],[w314,w322,w64,w4,w2,w323,w13],[w314,w322,w64,w429,w4,w2,w13],[w314,w322,w64,w428,w4,w2],[w172,w314,w322,w64,w4,w2],[w314,w64,w4,w560,w2,w241],[w311,w4,w2,w13,w32,w313],[w314,w4,w128,w2,w13,w433],[w435,w4,w2,w13,w32,w313],[w314,w4,w561,w2,w32,w313],[w314,w4,w2,w13,w433,w32,w459],[w562,w314,w4,w2,w13,w433,w32],[w314,w4,w2,w320,w13,w241],[w314,w462,w4,w2,w320,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 375 [4840797328328338203,2016123013300284292,7689630712626835936,13527533667576870519,6321567039519457766,16981855256969133749,462017769573976761,17764001687251364752,12733172273167862649,7384205804817790400,13141516613508097672,17720516096761038775,31778891370623789,8455238969355384679,16203691905939647246,12747223204325984758,11060293109938251626,16072908269038276247,12372283141744491058,3665783521987231915,16674408297542135292,9288510060750908913,16606882916595851008,3665800572811933313,52841577067444333,3312128510839716731,7147219308624875507,28898915594070710,13452263879168727735,3108734821381742,6970371221037278771,17798483793728135656,12733297765986800685,8579053239396002672,16980557324629773835,16969210112066831066,3412636614432066315,724596]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w172,w314,w3,w4,w128,w216],[w314,w3,w4,w2,w216,w32,w411],[w172,w314,w4,w2,w216,w32,w219],[w292,w172,w314,w3,w4,w216,w32],[w311,w1,w128,w2,w13,w32,w241],[w311,w3,w4,w128,w2,w13,w216],[w311,w3,w4,w2,w249,w32,w241],[w311,w1,w2,w13,w32,w241],[w314,w4,w128,w2,w249,w32,w241],[w314,w4,w128,w2,w238,w13,w216],[w314,w4,w2,w249,w238,w32,w241],[w314,w4,w2,w249,w32,w241],[w314,w4,w2,w238,w13,w216,w241],[w314,w4,w2,w238,w13,w216],[w464,w314,w3,w4,w128,w2,w216],[w314,w4,w128,w2,w13,w219,w241],[w357,w3,w4,w128,w2,w13,w216],[w314,w4,w128,w2,w13,w216,w219],[w314,w3,w4,w128,w13,w216,w287],[w292,w314,w3,w4,w128,w13,w216],[w317,w314,w3,w4,w128,w2,w216],[w435,w1,w2,w13,w32,w241],[w314,w4,w2,w457,w32,w241],[w436,w1,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 305 [5231480999627984390,7152524771554184804,11592090608316932342,6846366402239330445,3313135333113108981,2016099209254309684,17922722103248682165,16108498434120176685,7833949710710470210,14752867020743425206,7435287931011884742,13367860133944587254,16068857335969191023,3311950311915255874,17816147130099820196,7980026516105573421,16999694047692482198,6919493985560029542,5827545133333058751,16133070330919857676,4818691840865692226,801894281541019151,13959692426160421099,16616507701419789310,1005112915450742560,16070301368163756846,17771707412246950226,12381571841555121453,16068956170517556728,5827487690844124498,17762204960526970361,7398275291094676781,13069645664905727479,16097491000246448304,1034533242449324114,17373674720082456799,13526576977340477197,14630800276231844123,13095517031228009675,2243276981]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w314,w4,w221,w2,w13,w32,w241],[w314,w4,w2,w218,w32,w219,w241],[w314,w4,w2,w218,w32,w241],[w438,w3,w4,w2,w13,w32,w241],[w314,w473,w4,w2,w13,w32,w241],[w314,w3,w4,w2,w252,w32,w241],[w292,w314,w1,w2,w13,w32,w241],[w317,w314,w1,w2,w32,w241],[w314,w4,w2,w13,w32,w219,w287],[w292,w314,w4,w2,w13,w32,w219],[w314,w4,w221,w2,w13,w216,w32],[w213,w314,w4,w2,w13,w216,w32],[w317,w314,w4,w2,w32,w219],[w314,w4,w2,w218,w216,w32,w219],[w314,w4,w2,w218,w216,w32],[w314,w4,w221,w2,w13,w32,w219],[w314,w4,w2,w13,w32,w219,w409],[w412,w314,w4,w2,w13,w32,w219],[w213,w314,w4,w2,w13,w32,w219],[w314,w4,w2,w218,w32,w219],[w316,w3,w4,w2,w13,w216,w32],[w314,w1,w2,w13,w216,w32,w287],[w314,w339,w4,w2,w13,w216,w32],[w317,w314,w3,w4,w2,w32,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 290 [3313448331400163611,413153449464585125,12761993762613977447,16073729412602847595,13191531197036436306,3251031263804730867,15361206378229347039,6561000343765498811,6593816198845738782,14305182776791578203,445292669573606901,12690474585888579807,314004147033723314,6598078216375820160,242053633814539008,6948884557785535246,13799580904386216823,18383571709203953525,7124536305507055149,1014999935782806964,13398497160791965471,13746979901971431527,14295233909612746289,3311765861734396350,12695099730154135398,2012148257603055889,17708630642716644963,12686740681624299053,18114286881546637569,7665935711792717809,9216104223674819295,7124534506452383987,1006588898701587919,9637891253875785956,8571959909437960927,16105422241788121567,3993890930]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w438,w3,w4,w2,w13,w216,w32],[w314,w473,w4,w2,w13,w216,w32],[w314,w3,w4,w2,w252,w216,w32],[w292,w314,w1,w2,w13,w216,w32],[w317,w314,w1,w2,w216,w32],[w563,w314,w2,w13,w226,w241],[w405,w16,w4,w2,w13,w216,w32],[w564,w314,w18,w4,w2,w32,w241],[w16,w314,w18,w4,w2,w216,w32],[w311,w16,w4,w2,w13,w32,w241],[w16,w314,w441,w4,w2,w32,w241],[w440,w564,w16,w2,w13,w32,w241],[w440,w565,w16,w2,w13,w32,w241],[w440,w16,w128,w2,w13,w32,w241],[w16,w314,w4,w128,w2,w13,w216],[w566,w314,w4,w2,w13,w32,w241],[w440,w16,w2,w13,w216,w32,w241],[w357,w16,w4,w2,w13,w32,w241],[w292,w16,w314,w4,w13,w32,w241],[w317,w16,w314,w4,w2,w32,w241],[w314,w4,w2,w13,w216,w32,w442],[w566,w314,w4,w2,w13,w216,w32],[w440,w16,w2,w13,w216,w32],[w357,w16,w4,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 167 [16933942377295379339,5971583087909209520,2823184185474554629,16554048905252590303,17705936081530582515,16140158191478928685,5827437113295359312,6655428605431952093,15947491532513025581,6682211963140161538,14471317807627131830,17908079231016673781,14474524057416854689,6281946187772502517,2157699987745726342,16094858031994277259,17759714188249134706,8277480989895261965,1953285902606994198,4403948999288499697,12817069614326045467,1977016911679401466,16120403933285600283,7489732226879743346,18579697]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w16,w314,w2,w13,w216,w32,w331],[w16,w314,w4,w13,w216,w32,w287],[w292,w16,w314,w4,w13,w216,w32],[w317,w16,w314,w4,w2,w216,w32],[w410,w440,w16,w2,w13,w32],[w314,w4,w2,w291,w294,w32,w241],[w405,w314,w4,w2,w291,w216,w32],[w405,w314,w4,w2,w294,w13,w216],[w314,w4,w2,w294,w13,w216],[w405,w314,w4,w128,w2,w13,w216],[w290,w405,w314,w4,w13,w216,w32],[w314,w4,w2,w13,w32,w443,w241],[w357,w405,w4,w2,w13,w32,w241],[w292,w405,w314,w4,w13,w32,w241],[w317,w405,w314,w4,w2,w32,w241],[w314,w4,w2,w13,w216,w32,w443],[w567,w314,w4,w2,w13,w216,w32],[w357,w405,w4,w2,w13,w216,w32],[w405,w314,w2,w13,w216,w32,w331],[w405,w314,w4,w13,w216,w32,w287],[w292,w405,w314,w4,w13,w216,w32],[w317,w405,w314,w4,w2,w216,w32],[w172,w314,w4,w351,w2,w32,w241],[w172,w314,w4,w20,w128,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 131 [14415780452498275855,8006682016189510021,8277361163729579506,1005726932311138156,17730248480937526911,6650774754730927802,7958669096779964301,13141761775356030448,7398128519016876730,1189499738200013103,9363357397712338479,2303360247988402868,17414029151358689096,16105153328718093298,1751720089670459250,12386013258849055147,4636168517830279665,1727714228]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w172,w314,w4,w20,w2,w216,w32],[w464,w314,w4,w20,w2,w32,w241],[w314,w4,w20,w128,w2,w13,w216],[w314,w4,w20,w128,w13,w216],[w172,w314,w4,w2,w342,w538,w241],[w172,w314,w4,w2,w342,w13,w216],[w314,w4,w2,w342,w13,w216],[w172,w314,w4,w128,w2,w13,w216],[w172,w314,w4,w128,w13,w216],[w311,w440,w128,w2,w13,w32,w241],[w311,w314,w2,w208,w13,w32,w241],[w311,w314,w4,w128,w2,w13,w216],[w568,w311,w314,w2,w13,w32,w241],[w311,w314,w4,w2,w249,w32,w241],[w311,w440,w2,w13,w32,w241],[w569,w311,w314,w4,w2,w32,w241],[w314,w4,w128,w13,w287,w241],[w4,w128,w2,w13,w216,w446],[w357,w314,w4,w128,w2,w13,w216],[w357,w4,w128,w2,w13,w216],[w314,w4,w128,w2,w13,w216,w287],[w314,w4,w128,w13,w216,w287],[w292,w314,w4,w128,w2,w13,w216],[w292,w314,w4,w128,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 245 [435836491562118976,3505521348277344,4901965311755372143,14358615442543732236,317209606773174272,8594663348650832960,8392258553746033835,17849657978860205253,3310261228725686131,3312607993882926980,7506921477446917208,14318832846330292031,14178675899997931108,8285139755589498566,6700545582984226607,13218261614414531339,8844913226030952624,893683563874907751,17057940503646449145,8278096949034411547,16653038960237063030,13783257159555772849,6982705340501790203,16072982580076133046,5185736668745300048,1041702067507629559,15920133548971]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w314,w4,w128,w2,w216,w468],[w317,w314,w4,w128,w2,w216],[w440,w435,w2,w13,w32,w241],[w171,w314,w561,w2,w32,w241],[w440,w436,w2,w13,w32,w241],[w570,w357,w314,w2,w13,w32,w241],[w314,w4,w319,w2,w13,w32,w241],[w357,w314,w4,w2,w218,w32,w241],[w438,w314,w4,w2,w13,w32,w241],[w292,w440,w314,w2,w13,w32,w241],[w317,w440,w314,w2,w32,w241],[w2,w13,w32,w446,w331],[w570,w357,w314,w2,w13,w216,w32],[w314,w4,w2,w447,w13,w216,w32],[w314,w4,w319,w2,w13,w216,w32],[w357,w314,w4,w2,w218,w216,w32],[w357,w314,w4,w2,w13,w32,w287],[w440,w314,w2,w13,w216,w32,w287],[w316,w314,w4,w2,w13,w216,w32],[w292,w314,w4,w2,w13,w32,w287],[w317,w314,w4,w2,w32,w287],[w314,w4,w2,w13,w216,w226,w287],[w438,w314,w4,w2,w13,w216,w32],[w292,w440,w314,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 253 [2179961076874077708,4558802189265682919,4933600669629598708,1043638260482308011,9837319495886859115,14323352014319015525,13238063285181772533,6583254863757342311,14322789068382231711,16094575886777509302,13092449472717123730,16094485378520283921,16075055392008944592,8277569033563389010,16552900925469025718,13143600339848233457,12391405981104046581,16698804146565919207,2967292598826689969,12805018932032823519,1274707364640545557,6604579377703249337,16094763433634172703,18010376178223674258,13789166836351295334,15577376849405014455,1482493010687948831,6576414445652625392,13093764497652185119,1006589087192693749,1006589114224179182,7881786088340975749,16730304661539991033]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w317,w440,w314,w2,w216,w32],[w1,w560,w2,w63,w241],[w4,w512,w2,w13,w513,w63,w241],[w299,w1,w2,w13,w63,w241],[w4,w2,w323,w13,w32,w219],[w429,w4,w2,w13,w32,w219],[w322,w4,w128,w2,w13,w219],[w322,w4,w221,w2,w13,w32,w219],[w213,w322,w4,w2,w13,w32,w219],[w322,w3,w4,w128,w323,w13],[w322,w3,w4,w2,w320,w13],[w322,w429,w3,w4,w128,w2,w13],[w322,w429,w3,w4,w128,w13],[w322,w3,w4,w20,w128,w2,w13],[w322,w3,w4,w20,w128,w13],[w322,w3,w4,w2,w342,w13],[w172,w322,w3,w4,w128,w13],[w64,w4,w20,w2,w253,w13,w241],[w464,w64,w3,w4,w20,w2,w241],[w64,w4,w2,w253,w13,w241],[w64,w465,w4,w2,w13,w241],[w64,w4,w20,w2,w238,w13,w241],[w64,w4,w20,w238,w13,w241],[w64,w471,w4,w20,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 401 [2242330380331650651,8277435088026596792,6587850754679486060,11177383550210274758,836274656764627838,12365597317532457822,11172722019016582533,11226290366679739291,17497908787565759365,1124663303970187565,10440104702594947975,2887145096752470315,15848872844312370958,10572236478316814368,1981619029509616313,2454791177708417712,13833688195219513117,11212714037448543789,18356522457839475609,16069692207996057901,17003342657316050834,17936742180806275075,9803817606444980525,2854046293204961435,16297449726551992178,11199734217941365376,15168688868031465371,15687400286130778660,8536706932373159860,8623174440831706718,12819273097558849536,33772579682414270,2189285325467484279,7353968587640108663,16581757288958523199,7352983179285279680,2159018627503103548,12733479922956296080,13296420530355202176,141066416]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w64,w4,w20,w2,w13,w219,w241],[w470,w64,w3,w4,w2,w13,w241],[w292,w64,w3,w4,w20,w13,w241],[w317,w64,w3,w4,w20,w2,w241],[w64,w4,w20,w2,w13,w216,w219],[w64,w4,w20,w2,w13,w219],[w64,w3,w4,w2,w13,w216,w469],[w470,w64,w3,w4,w2,w13,w216],[w64,w3,w4,w20,w13,w216,w287],[w292,w64,w3,w4,w20,w13,w216],[w317,w64,w3,w4,w20,w2,w216],[w64,w479,w4,w20,w2,w13],[w321,w3,w4,w2,w13,w216],[w64,w4,w2,w343,w13,w241],[w172,w64,w4,w238,w13,w241],[w64,w3,w4,w2,w13,w216,w411],[w172,w64,w4,w2,w13,w216,w219],[w172,w64,w4,w2,w13,w219],[w292,w172,w64,w3,w4,w13,w216],[w64,w4,w2,w249,w238,w13,w241],[w64,w4,w2,w249,w13,w241],[w311,w64,w4,w2,w238,w13,w241],[w64,w4,w2,w285,w13,w241],[w64,w4,w375,w2,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 278 [6393627898630842027,12804493469048027826,3312073367511818017,7393144340388120297,13804341447621801999,11736248094997475761,14654958497392373233,3310810695200321978,10583365861569940026,12892510534338489854,16681869142187013934,7907670102419897217,18157139740252437294,17708688696810434488,16169753008585336332,3967097079158300849,1946450031568193638,1110896528223569247,9286534969142317310,7527656386210704886,18306884436452409784,18427175163200436368,16282553056978198299,7402716210005044767,13145478920182822719,52280315031056874,12837711037747492367,16321651548820142120,2963512041616344944,16945270852494633401,558348006002]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w571,w3,w4,w2,w13,w216],[w378,w64,w4,w2,w13,w219],[w64,w4,w2,w13,w263,w241],[w250,w64,w3,w4,w2,w13,w241],[w289,w3,w4,w2,w13,w216],[w64,w4,w2,w302,w13,w219],[w64,w4,w221,w2,w13,w219,w241],[w64,w4,w2,w218,w13,w219,w241],[w64,w4,w2,w218,w13,w241],[w64,w3,w4,w2,w252,w13,w241],[w64,w4,w385,w2,w13,w219],[w64,w4,w2,w13,w219,w287],[w292,w64,w4,w2,w13,w219],[w386,w64,w4,w2,w13,w219],[w64,w4,w221,w2,w13,w216,w219],[w213,w64,w4,w2,w13,w216,w219],[w64,w4,w2,w303,w13,w219],[w317,w64,w4,w2,w13,w219],[w64,w4,w2,w218,w13,w216,w219],[w64,w4,w2,w218,w13,w216],[w64,w4,w221,w2,w13,w219],[w64,w4,w2,w13,w219,w409]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 494 [16323149209297158178,10533833826707339696,2819941861580118825,11187495195036404992,1006443889283992439,6981158256175651773,8770439060897079874,2318834405394870887,11210193023420068448,210299927628838135,153396962597478496,18359409208523954976,7429657355208342797,4682565895518386107,7429666914785359852,2317667016383525607,13383618067873956480,9399700833264865145,779368543897577723,11074599693114179819,16078556250315291035,578580173405927586,2493755713889823515,18086939934318360347,10583193162432060411,2368930903815237117,2486757318720037627,2921941955333530215,3959235241706486194,153386541257439515,17437983632262896416,2429905287566719046,3006479445875908640,3312443426774563260,14535209530849436362,8080153111298676635,9120597502889719302,17437596605634184987,1973139741628036111,2267130336262140343,3310681467317403903,14997803756520847242,2376101586624636940,17442164252965337529,8644991475805863712,10356057146160685791,16266650564040511711,1983864420620278192,9197158700029964776,531320]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w412,w64,w4,w2,w13,w219],[w213,w64,w4,w2,w13,w219],[w64,w4,w2,w218,w13,w219],[w357,w64,w4,w2,w13,w219],[w64,w4,w2,w285,w13,w216],[w64,w3,w4,w385,w13,w287],[w64,w3,w4,w2,w303,w13,w287],[w317,w64,w3,w4,w2,w13,w287],[w64,w3,w4,w2,w262,w13,w216],[w64,w3,w4,w2,w252,w13,w216],[w64,w559,w4,w2,w13,w216],[w64,w3,w4,w448,w2,w216],[w64,w4,w2,w13,w263,w216],[w250,w64,w3,w4,w2,w13,w216],[w154,w322,w4,w2,w238,w13],[w356,w154,w64,w2,w238,w13,w241],[w154,w322,w572,w3,w2,w13],[w64,w3,w441,w4,w20,w2,w241],[w154,w322,w4,w2,w13,w219],[w154,w322,w427,w3,w2,w13],[w154,w322,w3,w4,w323,w13],[w154,w322,w429,w3,w4,w2,w13],[w154,w322,w429,w3,w4,w13],[w154,w322,w3,w251,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 444 [14779577686195634411,16266659359191168795,13295109485131083248,14535383845953011745,2291630390654733963,16771954902392643460,8080498828004684208,11076164045612703584,17792767494211739423,10345576764274599488,3111422893071119071,13186798582559045147,9807603695424883121,1016421950263771071,10064695688974021343,8771237527448357666,925333763278186530,16080272956147819022,11178598559328118706,12852300466288600871,11736173018709521857,3314562101840575155,2489259269671804755,16179034018206091403,2486517354749991712,2915970268577432103,8048463021395911391,17435575070478770827,1018067677771408027,14568581518435945990,11150826782235465979,43551324320046843,13374334069292736171,18139649439369371583,12325959361491877817,10284762359477799694,12819934708363169721,17985881603548155839,3313438624588737325,18139649848933854155,12374935183644668649,13262814547219755241,2210000783537011599,5619085577350605704,70926531505486843,12352580666218359723,11077936832979913401,13600003557482477995,112808975510443]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w154,w322,w3,w4,w20,w2,w13],[w154,w322,w3,w4,w20,w13],[w172,w154,w322,w3,w4,w13],[w64,w3,w449,w2,w13,w241],[w64,w3,w251,w2,w553,w241],[w64,w453,w3,w4,w2,w13,w241],[w64,w429,w4,w2,w13,w219,w241],[w64,w427,w429,w3,w2,w13,w241],[w426,w322,w427,w3,w2,w13],[w64,w452,w3,w4,w2,w13,w241],[w64,w324,w3,w4,w2,w13,w241],[w64,w429,w3,w251,w2,w13,w241],[w64,w429,w3,w4,w20,w13,w241],[w64,w428,w3,w4,w20,w2,w241],[w64,w3,w325,w2,w13,w241],[w571,w322,w3,w4,w2,w13],[w289,w322,w3,w4,w2,w13],[w322,w64,w427,w2,w13,w219],[w573,w64,w4,w2,w13,w219],[w322,w64,w4,w2,w323,w13,w219],[w64,w4,w2,w323,w13,w219],[w574,w64,w4,w2,w13,w219],[w322,w64,w429,w4,w2,w13,w219],[w64,w429,w4,w2,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 336 [12348881975294790328,16573359514991638187,12360243528854464129,8787620922919021238,16991433642858167398,13744625112538925748,12356605683512009194,9493846583167692680,17787284388947345072,547076366640201757,18099392936628663007,14536435121302188633,14684469793487698891,13383776399940630971,13220802392770591164,8770793431988576265,2360695424395803063,2854006298115212278,2504809678867735017,10924485912624207655,13590492486199420793,12830607695239652562,18108167181151973257,12469896700423549179,11212189764044721840,14041998183215410681,17900733163612533284,14041944053092154413,14533694968506235896,3009213182401194027,8618554843619035341,18090592615561925112,11212164253866766571,9276339873416142626,2291256858424504347,16135322132881052153,513330417369026]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w575,w64,w4,w2,w13,w219],[w64,w428,w4,w2,w13,w219],[w322,w64,w251,w2,w13,w219],[w293,w322,w64,w2,w13,w219],[w322,w64,w4,w20,w2,w13,w219],[w172,w322,w64,w4,w2,w13,w219],[w322,w64,w4,w221,w2,w13,w219],[w322,w64,w4,w2,w13,w219,w409],[w412,w322,w64,w4,w2,w13,w219],[w213,w322,w64,w4,w2,w13,w219],[w322,w64,w4,w2,w218,w13,w219],[w322,w64,w4,w2,w218,w13],[w357,w322,w64,w4,w2,w13,w219],[w322,w64,w427,w3,w2,w323,w13],[w322,w64,w427,w429,w3,w2,w13],[w322,w64,w576,w3,w2,w13],[w322,w64,w427,w3,w20,w2,w13],[w172,w322,w64,w427,w3,w2,w13],[w322,w64,w4,w2,w285,w13],[w573,w64,w3,w4,w323,w13],[w575,w64,w3,w4,w2,w323,w13],[w64,w428,w3,w4,w2,w323,w13],[w322,w64,w3,w251,w2,w323,w13],[w322,w64,w3,w4,w20,w323,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 335 [3155248789601140578,2268044166561980200,11225705263750101439,155241885743036823,3310496943007297639,1052603950474065725,3312885438136832735,10924459172747516732,16072953105245510414,10173059618364307154,13374451829479369079,17995753951681326585,16837602181761702675,4588374146368379312,13631818497600197617,17018528784228036082,2940056652021050870,13817852386496020400,7795150550818824442,17994619592143590111,11325973600041442080,144160405157777080,2102610112959978386,4683496966149944031,13364185935100903938,9941436688909544953,8102081801421289319,17383879101764774686,13148434447926687729,1438584381385743257,11511115006682187935,8762817383360545503,16990596751506476988,18426948135507573168,17874268132787334032,14842459250984410413,9371561713067819552,9287087203149864834,16103103675926848114,8485836868270018258,4336403297388932599,14042112289934467807,11818992870853]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w322,w64,w3,w4,w2,w450,w13],[w322,w64,w559,w4,w2,w13],[w322,w64,w3,w4,w2,w451],[w322,w64,w452,w3,w4,w2,w13],[w322,w64,w324,w3,w4,w2,w13],[w322,w64,w429,w3,w251,w2,w13],[w322,w64,w429,w3,w4,w20,w13],[w172,w322,w64,w429,w3,w4,w13],[w322,w64,w4,w2,w13,w263],[w322,w64,w453,w3,w4,w2,w13],[w322,w64,w428,w3,w4,w20,w2],[w322,w64,w3,w325,w2,w13],[w64,w3,w325,w2,w13],[w322,w64,w3,w4,w2,w454,w13],[w322,w64,w430,w3,w4,w2,w13],[w321,w322,w3,w4,w2,w13],[w64,w251,w2,w577,w13,w241],[w64,w3,w578,w2,w13,w241],[w64,w3,w251,w560,w2,w241],[w64,w4,w20,w2,w404,w13,w241],[w64,w4,w2,w404,w13,w241],[w64,w4,w2,w457,w13,w241],[w64,w3,w4,w401,w2,w13,w241],[w4,w2,w253,w13,w32,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 270 [12826823519874040543,1044872527684183497,11253923895215617947,3312286988959122402,16117251719408102316,3313737689377668146,3310676650558582062,3665806688847079660,155131114241009197,2268037547550245382,18090874846927354303,14533868051364041439,16072954944637618619,8770649421969469666,11058478644953030299,12889228035630046875,12748504978544585678,16112511656138173385,17994021596263199714,15194903213451987213,6196059045455334907,18152862084008427184,13016211543842340790,11208541053478735807,17808070452740798363,8618584135301553709,14684966918230350684,13238816770056894363,17922270334503590775,2483486874981314317,16100719497739034368,54851398721762786,16590201536395034428,7023140518832]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w465,w4,w2,w13,w32,w313],[w4,w20,w238,w13,w32,w313],[w3,w4,w20,w128,w13,w433],[w471,w4,w20,w13,w32,w313],[w3,w4,w20,w13,w433,w32,w459],[w562,w3,w4,w20,w13,w433,w32],[w579,w3,w4,w20,w2,w433,w32],[w4,w2,w343,w13,w32,w313],[w3,w4,w2,w342,w13,w433],[w172,w4,w238,w13,w32,w313],[w172,w3,w4,w128,w13,w433],[w562,w172,w3,w4,w13,w433,w32],[w4,w128,w2,w238,w13,w433],[w4,w2,w249,w238,w13,w32,w313],[w4,w2,w249,w13,w32,w313],[w311,w4,w2,w238,w13,w32,w313],[w3,w4,w128,w13,w433,w459],[w562,w3,w4,w128,w13,w433],[w4,w2,w285,w13,w433,w32],[w3,w4,w493,w13,w32,w459],[w3,w4,w2,w580,w13,w32,w459],[w3,w4,w2,w581,w13,w433,w32],[w3,w4,w2,w432,w13,w433,w32],[w559,w4,w2,w13,w433,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 354 [4352222971290127206,9828561898447005244,16621766886178884454,14611782424819687425,7695168109853455978,4513106007780141996,14746944401723673766,16604259409853205706,13527518116244391360,12891267399376340531,12808737597035066623,13117579283935240207,7523410934881016960,12350590547644620806,2025611244198343910,17987299490095229611,13456669791458274064,12370257859838738575,16104359857472968955,8354598850155014370,7398901775907545823,1923296209439533995,17730391055710727009,13299050655449005613,2025683027404820410,12402362499842374651,12370257860919798443,18018615873885895451,3438649772009560864,9350185310544069495,12880790577727899899,12662621042603897551,12808166639927484174,14965650592307097082,11204958281841211825,8218685357168902855,679]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w3,w4,w460,w2,w433,w32],[w4,w2,w13,w263,w433,w32],[w582,w3,w4,w2,w13,w433,w32],[w3,w251,w2,w320,w13,w241],[w3,w4,w20,w320,w13,w241],[w3,w4,w128,w461,w13,w216],[w3,w4,w2,w320,w13,w216],[w583,w3,w2,w320,w13,w241],[w3,w4,w2,w584,w320,w13],[w3,w4,w2,w320,w302,w13],[w4,w2,w461,w13,w32,w219],[w585,w3,w251,w2,w32,w241],[w586,w3,w4,w128,w13,w216],[w586,w4,w2,w13,w32,w219],[w462,w4,w128,w2,w13,w219],[w462,w4,w512,w2,w13,w513,w32],[w462,w4,w221,w2,w13,w32,w219],[w587,w3,w4,w2,w320,w13],[w322,w3,w4,w128,w461,w13],[w462,w3,w251,w2,w320,w13],[w462,w3,w4,w20,w320,w13],[w583,w462,w3,w2,w320,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 487 [16779899837967206428,18135909670332174256,17996306866513752554,2285321118535110189,18118821306322587139,14372611255952191952,13450478311796554161,16192581532396694649,13900972105329064562,1055996992577385650,2021597774311103260,16945394649095707547,13380689469631280942,3060399022025092217,14035949580747201322,12746816123890743730,12810965103142351306,17199860225795862985,8771237196645674096,12839458465267515554,11707583191783775358,13334643525191447207,1020084227068989842,990561784573125343,10154246137908494850,1645739578836610444,31831786935881307,8685675727308688267,802337522285863559,2306439026971349682,3129176193196011952,3366478167536378385,11068611552011757582,10368094998312452251,3310198744721337197,3312399790110154222,3436951174529331966,15933306370226863851,15523917303145095810,16941586834242779581,11199778670395497371,11187776509543298503,8680455376327468955,8372011880771231352,14537266351999777447,2061314894649211317,1034822528714628251,1547891759]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w322,w586,w3,w4,w128,w13],[w462,w585,w3,w251,w2,w32],[w464,w462,w3,w4,w20,w2,w32],[w463,w588,w236,w2,w13,w32,w241],[w463,w3,w236,w13,w32,w241,w268],[w290,w463,w3,w236,w13,w32,w241],[w3,w415,w236,w2,w13,w32,w241],[w297,w328,w236,w2,w13,w32],[w297,w3,w236,w2,w327,w13,w32],[w297,w3,w415,w236,w2,w13,w32],[w236,w2,w577,w13,w32,w241],[w509,w236,w2,w13,w32,w241],[w3,w236,w589,w2,w13,w32,w241],[w3,w236,w560,w2,w32,w241],[w3,w251,w2,w457,w32,w241],[w251,w2,w457,w32,w241],[w464,w3,w4,w2,w21,w32,w241],[w3,w4,w20,w128,w21,w13,w216],[w4,w20,w2,w21,w13,w32,w219],[w3,w4,w128,w2,w21,w13,w216],[w554,w3,w4,w2,w21,w32,w241],[w4,w2,w21,w13,w32,w219,w241],[w292,w3,w4,w21,w13,w32,w241],[w317,w3,w4,w2,w21,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 237 [13292125819332887170,1644229177627867273,13175201231794934107,15814209064771442389,15181865863525240188,15264873425144851952,12746263035384347063,13092721745425542642,16416387768989693362,1026076608687975920,12622360445137391003,17992991978482626780,17706387721028439312,12275505985543219981,12746790235999518013,13238251698355944636,14030885155547952565,3110681183551288002,3115694462661765979,6637913721779477291,6569392491335527211,16653768133397819951,3319647010591023858,1279270077491366540,13428506920949455886,4472610021464478437,7496247020934271463,3711043002384199153,140766187]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w4,w2,w21,w13,w216,w32,w219],[w4,w2,w21,w13,w32,w219],[w3,w4,w21,w13,w216,w32,w287],[w292,w3,w4,w21,w13,w216,w32],[w317,w3,w4,w2,w21,w216,w32],[w3,w4,w20,w2,w342,w13,w216],[w172,w3,w4,w20,w128,w13,w216],[w172,w4,w20,w2,w13,w32,w219],[w172,w3,w4,w20,w128,w216],[w3,w4,w20,w2,w216,w32,w411],[w172,w4,w20,w2,w216,w32,w219],[w172,w4,w20,w2,w32,w219],[w1,w20,w2,w253,w13,w32,w241],[w464,w171,w3,w20,w2,w32,w241],[w590,w464,w3,w20,w2,w32,w241],[w464,w3,w1,w20,w2,w32,w241],[w1,w351,w2,w253,w13,w32,w241],[w464,w3,w4,w2,w253,w32,w241],[w1,w2,w253,w13,w32,w241],[w464,w3,w1,w351,w2,w32,w241],[w465,w1,w2,w13,w32,w241],[w1,w20,w2,w404,w13,w32,w241],[w20,w2,w404,w591,w13,w32,w241],[w1,w2,w404,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 215 [1961303204200052751,3139774815321600795,6922061158191003241,3891222229951655416,17536030884491369243,16118152138632179501,8150408076252695538,2179990693470794463,16081778022648967903,14756784215310474376,5908662014849507233,14447846748526080472,17500739147425468927,14616649250212982990,13831363081895725272,13836147727089548795,1170362855556891587,8284141768362703974,1109792954059043046,8138008785333581409,16984775187995458684,279061614931243248,8142462431923521122,14052320891809689830,3133528797186873025,13093094274527734652,13093567972319081141,2966677077180]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w2,w404,w591,w13,w32,w241],[w466,w1,w2,w13,w32,w241],[w467,w3,w4,w592,w2,w32,w241],[w467,w3,w4,w2,w216,w32],[w4,w20,w2,w170,w32,w219],[w1,w20,w2,w238,w13,w32,w241],[w3,w4,w20,w2,w238,w13,w216],[w3,w4,w20,w128,w2,w13,w219],[w4,w20,w128,w2,w13,w216,w219],[w593,w4,w20,w128,w2,w13,w216],[w3,w4,w128,w2,w13,w216,w469],[w3,w4,w20,w128,w13,w216,w287],[w3,w4,w20,w128,w2,w216,w468],[w317,w3,w4,w20,w128,w2,w216],[w1,w20,w128,w238,w13,w32,w241],[w464,w3,w4,w20,w238,w32,w241],[w3,w4,w20,w128,w238,w13,w216],[w1,w20,w238,w13,w32,w241],[w3,w4,w20,w238,w13,w216,w241],[w3,w4,w20,w238,w13,w216],[w3,w20,w208,w201,w32,w241],[w3,w4,w20,w128,w201,w216],[w464,w3,w1,w20,w128,w32,w241],[w464,w3,w4,w20,w128,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 275 [5497869692018851197,16336163026777242491,10141174733934675905,13043514531709172667,13092723570300913077,17394772793726519730,1243356410684727357,1756471960458583036,14974692015290053080,9240814705949323440,17500852432035039936,279090088628182789,279187090485223866,14772896512111533947,16122954812894343754,279072689289866755,1431876406001142799,17443531714432417265,13897881117358297405,7205987831085665791,16099541546203954678,18257787186844165139,14200939681458953352,7396614790912212330,1006103802302612992,16139790516586864636,1431987717470055008,9013102618023076856,16197693243854097932,16117270481060344048,8522048598240709139,4665951400661617678,1113646170878250100,12371737782681419261,18092050056483218603,12376241398198034192,14606489344788966414,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w3,w4,w20,w128,w13,w219,w241],[w4,w20,w128,w13,w219,w241],[w3,w4,w128,w13,w469,w241],[w3,w4,w20,w128,w13,w216,w219],[w3,w4,w20,w128,w13,w219],[w4,w20,w128,w13,w216,w219],[w593,w4,w20,w128,w13,w216],[w3,w4,w20,w128,w13,w216,w469],[w3,w4,w128,w13,w216,w469],[w470,w3,w4,w128,w13,w216],[w3,w4,w20,w128,w216,w468],[w317,w3,w4,w20,w128,w216],[w471,w1,w20,w13,w32,w241],[w1,w20,w2,w13,w32,w219,w241],[w20,w2,w13,w32,w219,w333,w241],[w4,w214,w2,w13,w32,w219,w241],[w332,w4,w2,w13,w32,w219,w241],[w3,w594,w4,w2,w13,w32,w241],[w3,w473,w4,w20,w13,w32,w241],[w292,w3,w1,w20,w13,w32,w241],[w317,w3,w1,w20,w2,w32,w241],[w1,w20,w2,w13,w216,w32,w219],[w332,w3,w4,w2,w13,w216,w32],[w3,w4,w20,w13,w32,w219,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 393 [13048017739518383071,8623174237450590058,9223626761483195359,12330427790877758455,14978622399694158028,16693849502267393914,12893845176733037088,18162444909948428032,12401535741477124911,16098860106286965727,356592539176755747,13897860468905860966,50383749701350143,4464828914424078184,8876444969771614145,805970876606784479,17358968899200036336,17846546485166965309,8801123801888487331,13454336169907119662,17431089030111436410,13996618967324521021,13221080952088566692,17805957130931408497,776766375320867389,18357155507561085104,14609931296347816253,16100621608802852474,16100580644690033187,8426865972031311395,17603084003823823687,16117135386752254781,2584916290326917667,792764866429954940,1386534801028881419,14275878702576970796,16999729036410437105,17752288989967277867,16081067210098553661,3412676550954110483,3459674923203505051,4323785022727047487,4466670120208379907,3737830425502404691,18216162808762120406,1957802765200618301,4466670062816668443,5527257102426771202,4465637747662502064,10583309534357081106,738550948187471052]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w292,w3,w4,w20,w13,w32,w219],[w317,w3,w4,w20,w2,w32,w219],[w1,w20,w2,w13,w32,w219],[w3,w4,w214,w2,w13,w32,w219],[w332,w3,w4,w2,w13,w32,w219],[w3,w4,w20,w13,w32,w219,w409],[w412,w3,w4,w20,w13,w32,w219],[w20,w2,w13,w32,w219,w331],[w20,w2,w13,w216,w32,w219,w333],[w4,w20,w2,w13,w32,w219,w469],[w4,w214,w2,w13,w216,w32,w219],[w332,w4,w2,w13,w216,w32,w219],[w4,w20,w2,w13,w32,w219,w287],[w4,w20,w13,w32,w219,w287],[w292,w4,w20,w13,w32,w219],[w4,w20,w2,w32,w219,w468],[w317,w4,w20,w2,w32,w219],[w171,w20,w2,w13,w32,w219],[w20,w2,w13,w32,w219,w333],[w4,w214,w2,w13,w32,w219],[w4,w20,w2,w13,w32,w219,w595],[w332,w4,w20,w2,w13,w32,w219],[w332,w4,w2,w13,w32,w219],[w4,w20,w2,w13,w32,w219,w409]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 422 [17426041901379433439,8038694393336813869,16134477703907611888,17762471518812291619,7386155967582749501,3737736022062921216,4466670082971097966,16077012786068398035,2585052158481899410,17299092542025121267,12620280217800217661,10528836086193266162,17411725000486167519,16114988065959486269,1342881182136146739,12804652792641167297,13898437861897944561,14733335132066823679,13094232968102613452,14707441633149956530,7223194277099331532,16245114921928897503,4464508914845792640,4466670122830922580,12695650728518929538,18216153687129341439,12699579279588758077,6614681036777584663,8678862962746488600,3544681231934963660,1564364033287307489,6561406518897786049,17403103016043114977,14757301617694326845,1405988528722510049,8992781844461961601,1217575783449283783,16103068105279278939,13898570510996977987,16212894567904364415,12806904593417607983,18194816926071668209,14757366870897875803,9294941308160132063,15184200134607353871,4890790714174050993,16122679816303235579,17424519179752246785,1953750578782674204,13958264995151921615,1049712406119193884,16107348447970087903,1131621623913321299,4890721444886077360,8448179316113817082,4466658084333835231,13059860240618741653,525056351624]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w4,w20,w13,w32,w219,w409],[w412,w4,w20,w13,w32,w219],[w213,w4,w20,w2,w13,w32,w219],[w4,w20,w2,w218,w13,w32,w219],[w357,w4,w20,w2,w13,w32,w219],[w3,w20,w2,w13,w32,w331,w469],[w317,w3,w4,w20,w2,w32,w469],[w596,w3,w4,w2,w13,w216,w32],[w3,w2,w13,w32,w331,w469],[w3,w594,w4,w2,w13,w216,w32],[w317,w3,w4,w20,w2,w32,w287],[w3,w1,w20,w13,w216,w32,w287],[w339,w3,w4,w20,w13,w216,w32],[w317,w3,w4,w20,w32,w287],[w3,w4,w20,w13,w216,w226,w287],[w3,w473,w4,w20,w13,w216,w32],[w292,w3,w1,w20,w13,w216,w32],[w3,w20,w2,w32,w331,w468],[w334,w3,w4,w20,w2,w216,w32],[w317,w3,w1,w20,w2,w216,w32],[w479,w1,w20,w2,w13,w32],[w180,w4,w128,w2,w13,w216],[w2,w13,w170,w32,w219,w333],[w4,w221,w2,w13,w170,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 285 [17360463799226518063,12762301204181861693,13898423789443873994,18216157496186313932,2147315822640417873,2147343176627130316,1953987459812953883,15016091414665738267,1106502588856352241,2755624458197529016,4464136069102639901,17415894868925813170,1996798839579653645,17856840672395336539,7812675602551919165,10336357041733094347,14151399878189436103,7196659785934881458,2167748605826514419,1655902854143820851,1690367048002711031,2507598407021874289,3130275189745175244,17754279832394862364,16238612404761271843,17399162322981798081,1207191353596633149,8520239040443788302,15780436261124121567,13743225401891557068,2048043181207329929,6981078721440923126,13889600550988793344,8376908369231259233,1034698141479879692,13358766883661528591,13430824098262676917,11197039062587650485,13746599317116524891,2277916145]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w412,w4,w2,w13,w170,w32,w219],[w4,w2,w13,w340,w32,w219],[w597,w4,w128,w2,w13,w216],[w4,w2,w13,w32,w598],[w3,w4,w128,w2,w13,w599],[w4,w2,w13,w245,w32],[w464,w3,w4,w2,w600,w32],[w192,w172,w4,w2,w32,w219],[w3,w4,w128,w2,w13,w601],[w4,w2,w13,w246,w32,w219],[w4,w2,w13,w246,w32],[w192,w2,w13,w32,w219,w333],[w192,w4,w2,w13,w32,w219,w409],[w192,w213,w4,w2,w13,w32,w219],[w486,w1,w2,w13,w216,w32],[w486,w4,w2,w13,w216,w32,w219],[w486,w4,w2,w13,w32,w219],[w292,w3,w486,w4,w13,w216,w32],[w3,w4,w2,w342,w13,w216,w411],[w172,w4,w2,w342,w13,w216,w219],[w172,w4,w2,w342,w13,w219],[w292,w172,w3,w4,w342,w13,w216],[w1,w2,w342,w343,w13,w32,w241],[w3,w4,w2,w342,w343,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 399 [12760335818003669983,17954544582341681042,16217041935940691517,893807400963671923,14358615445080506470,1289638385832916032,8349970968583494462,7617309311380626206,2469269998282359838,16335191521922887908,16338887783276559889,2091708660754488864,873177026559833055,4903424143238015659,9736245893199552385,13900189028336425980,17954463323407007946,6583016589417326397,2098214837941400543,4463583399342080472,6565809650358673767,6590804705204756766,16077102168344224078,1106511625086465651,6582981852910380472,4464039058801892123,1377527201223367495,17705268365955199967,13957189304873587485,13714550856067693774,4463558444981673850,6921114215909547879,17420423090675286454,3594377676143241021,14356910528573487131,1165193340941229852,11736213503401264641,16662753538433620788,18147041373702817384,988745153266021343,17904359370623761911,2195803374665336893,16105298738602499968,18433172868545102467,11782506823318743952,4463261550894941151,1105701876973952840,704577801462]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w1,w2,w343,w13,w32,w241],[w3,w4,w2,w343,w13,w216],[w4,w2,w342,w13,w219,w241],[w3,w1,w2,w342,w13,w216],[w3,w4,w2,w342,w13,w216,w219],[w3,w4,w2,w342,w13,w219],[w4,w2,w342,w13,w216,w219],[w4,w2,w342,w13,w219],[w593,w4,w2,w342,w13,w216],[w3,w2,w342,w488,w13,w216],[w171,w3,w2,w342,w13,w216],[w3,w2,w342,w13,w216,w331],[w3,w4,w342,w13,w216,w287],[w292,w3,w4,w2,w342,w13,w216],[w292,w3,w4,w342,w13,w216],[w3,w4,w128,w2,w13,w216,w411],[w172,w4,w128,w2,w13,w216,w219],[w292,w172,w3,w4,w128,w13,w216],[w172,w1,w128,w238,w13,w32,w241],[w172,w3,w4,w128,w238,w13,w216],[w172,w1,w238,w13,w32,w241],[w172,w3,w4,w238,w13,w216],[w172,w4,w128,w13,w219,w241],[w172,w3,w4,w128,w13,w216,w411]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 497 [14658293771790613628,12748477467679656907,16602588161904133824,18115745334559727856,933950905504362726,7545981883993427814,8591809173082619384,9727906619098987023,16999830665777366919,13961370807530585784,17502791617126588257,4463566866482174013,14685051178346202808,10970195601056325404,6987167676640393487,17203332622563002639,17756149477094616496,6358509177205755792,17831571048733080422,12684686734591070048,16102918497587150526,665960521921527683,16100812730833832207,1981223314335953555,18127261767718725611,18127262343946434831,5277648183173904655,1049608728637143311,4465450693531498747,13454362842077460585,16103064530917604863,18101364825973488275,6989233366793054203,18113753381109439739,12809579636702024671,14607080989839638735,4666222627328602561,8595469496561854220,9202559846928862155,1088877117992034551,7814527297159740598,898199900575788060,12808491909142551564,1040932702715561855,16072962349429472698,17834175925936455043,18157237341691308093,14928867292052828647,16081783606191014570,17357076639568145016,16096142780265118013,795736084318372720,2025643904271256320,16098117160328921190,7687897688053288339,8133326063587811086,9761696713132799587,13454349712737165191,1045089689408698234,738021534674674663,674332]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w3,w4,w128,w13,w216,w411],[w602,w3,w4,w128,w13,w216],[w172,w3,w4,w128,w13,w216,w219],[w172,w3,w4,w128,w13,w219],[w172,w4,w128,w13,w216,w219],[w593,w172,w4,w128,w13,w216],[w4,w2,w247,w13,w32,w219,w241],[w172,w4,w2,w13,w32,w411,w219],[w603,w3,w4,w2,w13,w216,w32],[w3,w2,w13,w32,w411,w331],[w3,w4,w2,w247,w13,w216,w32],[w172,w1,w2,w13,w216,w32,w219],[w292,w172,w3,w4,w13,w32,w219],[w3,w4,w2,w247,w13,w32,w219],[w172,w1,w2,w13,w32,w219],[w412,w172,w3,w4,w13,w32,w219],[w261,w4,w2,w13,w216,w32,w219],[w4,w2,w247,w13,w216,w32,w219],[w172,w2,w13,w32,w219,w331],[w172,w2,w13,w216,w32,w219,w333],[w172,w4,w13,w32,w219,w287],[w292,w172,w4,w2,w13,w32,w219],[w292,w172,w4,w13,w32,w219],[w261,w4,w2,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 473 [11094471161698839579,8623173930017583543,8379698584705955612,16725377782598642206,2196263210372794224,4196777213425097472,3759933581648853263,11594530557496004470,7251885593887508096,17802285759400405263,1109733744689243993,16104294884143829238,4464654785779036323,11808289855327939434,16103386894011594615,16573355375245884721,13452506627779815281,17959776562592693882,16103966476112780637,13308261215162548083,6192754460852613566,2043258011395645297,1382912337427526081,18211626460486832475,1138087624908708413,1957843937599027279,11114305234503926456,4196780738965536271,8349539416856792157,16116678116241849853,10808256337570297250,16087189865694814687,9557728158701819554,64886260229576832,4465349312269740046,7329146073569519322,17622406725550169478,3459656869023273261,4464713174901313456,17416509423348791642,246077255708650301,18162620863047893040,12961108059617770999,17869172951073002160,8148614115354966589,3106106241041103375,15407575046000557561,4464109427582713333,9765899136069930938,9301540514978403165,15598167960097157345,9759829382582366741,593902791078665053,6583437322978147831,16072927824235632683,5421770692398449747,18433169176193023480,1645452233501501]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w172,w4,w2,w13,w32,w219,w487],[w172,w4,w2,w247,w13,w32,w219],[w4,w2,w247,w13,w32,w219],[w172,w171,w2,w13,w32,w219],[w172,w2,w13,w32,w219,w333],[w172,w4,w221,w2,w13,w32,w219],[w172,w4,w13,w32,w219,w409],[w412,w172,w4,w2,w13,w32,w219],[w412,w172,w4,w13,w32,w219],[w172,w4,w2,w218,w13,w32,w219],[w357,w172,w4,w2,w13,w32,w219],[w172,w3,w473,w4,w13,w216,w32],[w292,w172,w3,w1,w13,w216,w32],[w1,w351,w2,w238,w13,w32,w241],[w3,w4,w351,w2,w238,w13,w216],[w464,w1,w2,w238,w13,w32,w241],[w464,w3,w4,w2,w249,w32,w241],[w464,w3,w4,w2,w238,w13,w216],[w1,w385,w2,w238,w13,w32,w241],[w3,w4,w385,w2,w238,w13,w216],[w358,w1,w2,w238,w13,w32,w241],[w358,w3,w4,w2,w238,w13,w216],[w1,w128,w2,w249,w13,w32,w241],[w3,w4,w128,w2,w249,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 315 [18206432581132738331,2899747186522414360,10572302516295176072,10572960846296232927,4467306720967504863,13767498829579673563,4463451076527644433,1285880349821493020,4463322321648893425,13914200196075740988,14164910992800708383,12758235722862932415,13102615570732081397,16830225652467615157,13821483020325027776,18353259039195906273,17708089687430633952,1106827734490353552,6583102662117178878,13695280706626610143,1755610611811120597,15547515591400681857,15604183120083423621,2123796807738974085,15603486244485330392,10330515616396860609,10655360416370189780,4464683578252194233,16102554358121363612,17705932670832745411,1993192444580985056,14256366987907482591,17714308267795496433,17023026877441629245,5461173366377333727,15266922627353459467,17928301986398990528,4463183487145020733,13587944875350023965,17569632430725184527,13588718930501778749,6947929131665517389,4463570505194057999,16095088747967691869,4464961722878207699,10177564321803602957,16284089124873242283,64]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w1,w128,w2,w238,w13,w216,w241],[w4,w128,w2,w238,w13,w219,w241],[w1,w128,w2,w238,w13,w216],[w4,w128,w2,w238,w13,w216,w219],[w4,w128,w2,w238,w13,w219],[w3,w4,w2,w238,w13,w216,w226],[w3,w4,w128,w238,w13,w216,w287],[w292,w3,w4,w128,w238,w13,w216],[w3,w4,w128,w2,w13,w216,w233],[w1,w2,w249,w238,w13,w32,w241],[w3,w4,w2,w249,w238,w13,w216],[w1,w2,w249,w13,w32,w241],[w311,w1,w2,w238,w13,w32,w241],[w311,w3,w4,w2,w238,w13,w216],[w1,w2,w494,w238,w13,w32,w241],[w3,w4,w2,w494,w238,w13,w216],[w3,w4,w2,w495,w238,w32,w241],[w496,w1,w2,w238,w13,w32,w241],[w496,w3,w4,w2,w238,w13,w216],[w1,w2,w238,w302,w13,w32,w241],[w3,w4,w2,w238,w302,w13,w216],[w1,w2,w238,w13,w216,w241],[w4,w2,w238,w13,w216,w219,w241],[w4,w2,w238,w13,w219,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 373 [6718799464185662219,11177813057049922507,30748910051123099,11330490124936489020,7981468284754321305,13636323338054614518,17371473433496439688,16131117596406692157,11177820043300698323,15267006190386805147,1026257575554846350,16839516593058883756,2164858790858043888,16419892510566892511,3548258028097519089,8422821186533888991,4463964145488901111,16081168292461214701,13606465099873289699,14019951049888841215,18148730229439203761,12806408713119261663,3457386970578042361,2011856366591723219,16140063264254851723,12717670532630144578,13589862425262160575,16099541196956790303,8282331691682785763,18234717989711509295,6920737488972967020,11225990509042746079,10862187498350829318,487305613332771004,5979904955618556344,9285055583157632496,3165465655317029855,13755083319321279634,9493856155910912000,14493133215213944240,8284141766466027003,17572833806388636973,18090866540808178355,4465765380175555504,12739499226459924847,4746563662717586304,16419855870561291139,16073133725214862476,14414247765387797491,11177848483396841139,1431913824896266745,16135248675066863493,2251235483854802403,2063335748575]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w292,w3,w4,w238,w13,w216,w241],[w1,w2,w238,w13,w216],[w4,w2,w238,w13,w216,w219],[w4,w2,w238,w13,w219],[w3,w4,w238,w13,w216,w287],[w292,w3,w4,w2,w238,w13,w216],[w292,w3,w4,w238,w13,w216],[w3,w4,w2,w497,w238,w13,w216],[w3,w4,w2,w238,w13,w216,w233],[w3,w4,w2,w238,w303,w13,w216],[w317,w3,w4,w2,w238,w13,w216],[w1,w128,w2,w253,w13,w32,w241],[w3,w4,w128,w2,w253,w13,w216],[w604,w3,w4,w2,w32,w241],[w3,w1,w351,w128,w2,w13,w216],[w3,w4,w351,w128,w2,w13,w219],[w498,w2,w208,w13,w32,w241],[w498,w4,w128,w2,w13,w216],[w3,w2,w208,w13,w201,w216],[w499,w2,w208,w13,w32,w241],[w499,w4,w128,w2,w13,w216],[w3,w2,w208,w13,w605,w32],[w464,w3,w4,w2,w605,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 455 [4465575475464435723,12739286550491556239,17899134772539338764,18155100466612550973,16419955458807746365,16970054825551019514,2276006996538768888,2205391291689841147,10655342162077588255,17367252082940001790,14052602669479960653,3332088700598242810,16970044086771693595,351112566583723231,2277046756346711032,10393731661041720987,16107692375489247334,7389912191184374532,9431628130398495711,1118845775093190136,4818728116290534908,9259550437482958733,3671155934401262383,5616551823412163375,17572917286757783553,12397989899456400075,1504062903800040128,13906257891753777281,17644613916937681741,17978615530434334656,17978615530505869325,16070303481205367117,4465577573891216644,14899842376622144495,16971817484411452565,6939466695400485855,2158024946456480713,17906661736217047124,17613663901379919949,17778809541175775549,5617700536608096317,4668909488222698337,4667829710869934272,14179280227592654324,16070836743514967547,1511872142100963267,14608183920311122751,5618997871286218944,12738273228792663185,4667774357333954042,13889641383603762974,5616212207010100208,4463290160644833169,922053804534008993,12739751925282483115,14965673538700233916,13245454930582089920,13970392353509263287,14105489278444292547,6973274321415173056,1504196829765828638,5148146591202328778,12952564492987221876,16839170979374811577,14367738506866503875,1088]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w606,w3,w2,w208,w13,w216],[w464,w3,w1,w128,w2,w13,w216],[w464,w3,w4,w128,w2,w13,w219],[w311,w464,w1,w2,w13,w32,w241],[w464,w3,w1,w2,w302,w32,w241],[w464,w607,w4,w2,w32,w241],[w464,w3,w4,w270,w32,w241],[w1,w128,w2,w285,w13,w32,w241],[w3,w4,w128,w2,w285,w13,w216],[w2,w285,w208,w13,w32,w241],[w128,w2,w285,w501,w13,w32,w241],[w4,w128,w2,w285,w13,w216],[w3,w1,w385,w128,w2,w13,w216],[w3,w4,w385,w128,w2,w13,w219],[w1,w2,w285,w13,w32,w241],[w2,w285,w501,w13,w32,w241],[w358,w3,w1,w128,w2,w13,w216],[w358,w3,w4,w128,w2,w13,w219],[w358,w4,w128,w2,w13,w219],[w608,w1,w2,w13,w32,w241],[w3,w1,w609,w2,w32,w241],[w378,w4,w128,w2,w13,w219],[w3,w4,w2,w13,w610,w216],[w611,w3,w4,w2,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 374 [12397860711134482188,13889354966889467660,5695940895624336634,13893534141330288561,14214168632418615216,4464788232471360715,12885888564860070833,15047616025757564410,13743491582415533768,12299546393462639726,18362372806125292650,16126120516710871373,14966921282645261332,14473175797977054426,13454467400648474634,16843136986436061626,3143788606979406737,18149873722652052605,17429627346542190491,8996716670587222098,5616551908479132295,14683072956330799297,14505318076703162806,12877975754121526971,6561229048447677877,3151318557312916315,6570237269817269035,8872366208494312283,13096209190969224059,15267144926688764597,16072977772235919605,17590845109421322276,8134207824997225025,2656976143663743202,5618591792630999473,14684931456379943970,12878090599682259899,2602502145717745074,13678040726043843419,13384092532458596385,10662129972142668921,16297926378659623640,10055261583562340784,13814548435325103394,16297814134885301695,148027636144]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w3,w1,w128,w2,w302,w13,w216],[w3,w4,w128,w2,w302,w13,w219],[w607,w4,w128,w2,w13,w216],[w3,w4,w2,w254,w13,w216],[w3,w4,w612,w2,w13,w216],[w3,w4,w128,w269,w13,w216],[w3,w4,w270,w128,w13,w216],[w255,w4,w128,w2,w13,w219],[w1,w128,w2,w13,w219,w241],[w3,w4,w128,w221,w13,w219,w241],[w128,w2,w13,w219,w331,w241],[w128,w2,w208,w13,w219,w241],[w171,w128,w2,w13,w219,w241],[w128,w2,w13,w219,w333,w241],[w4,w128,w221,w13,w219,w241],[w213,w4,w128,w13,w219,w241],[w4,w128,w2,w218,w13,w219,w241],[w1,w128,w2,w13,w216,w219],[w3,w4,w128,w2,w13,w226,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 480 [3255313415985689567,3245606932932145004,2162262851298519853,4768697258701265885,16079614727057195556,13308739747969115172,1019577263059246632,13672841487594068987,4613491080476894285,4943575949704557156,6920262560719717410,4766015385266971718,2603886810719892619,1018979959598878354,7083584355570961912,2493712497871920093,16105520942808153559,12848199752396806436,858792250734910361,16069492117603879915,13956662267091848467,3310620754860523006,7885127692846661886,8245298955042957753,12843179554493280695,1050005677460124313,16632856474787953051,15052087348688499648,11372655076733196989,15125754490293689017,12804210823123351254,14327576410932719226,5616242523810094997,11032442090445594386,2657015086874103323,9505299403778406814,12695115103991491611,4577939292606367745,17294306969017881593,1045311992977365907,12718307975023687707,17503270192132574913,2656984903268115021,14430657773381919161,2311276763800514995,16803860368944586647,701639924621636017,17936445452453994928,17874254223284044349,17753666597905439504,16135249690695000909,18087352424535604947,12396399466587483245,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w3,w4,w128,w13,w219,w287],[w292,w3,w4,w128,w2,w13,w219],[w292,w3,w4,w128,w13,w219],[w3,w4,w128,w221,w13,w216,w219],[w3,w4,w128,w221,w13,w216],[w213,w3,w4,w128,w13,w216,w219],[w213,w3,w4,w128,w13,w216],[w3,w4,w128,w2,w303,w13,w219],[w317,w3,w4,w128,w2,w13,w219],[w3,w4,w128,w2,w218,w13,w216],[w3,w4,w493,w128,w2,w13,w219],[w3,w4,w128,w2,w13,w219,w233],[w3,w4,w128,w221,w2,w13,w219],[w3,w4,w128,w221,w13,w219],[w412,w3,w4,w128,w2,w13,w219],[w213,w3,w4,w128,w13,w219],[w3,w4,w128,w2,w218,w13,w219],[w357,w3,w4,w128,w2,w13,w219],[w128,w2,w208,w13,w216,w219],[w171,w128,w2,w13,w216,w219],[w128,w2,w13,w216,w219,w331],[w128,w2,w13,w219,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 496 [5620443814956216760,9259438239514683408,3809801253772127259,1058490283328569479,12730133361828318704,13405303898681246129,1026245527666274305,2012242734814285133,247469616073390110,17442164220013310384,2003433365931405328,1057445485183579359,13605747070444767936,17442178513041674673,12433181532098727712,11767337140459003675,18357158897996849324,4754555320316936269,765788858199690271,11592453684430221546,17422317786426894364,13975445635903266753,18245454020304038444,17498943680520020045,8950024526850708509,1974552317585497024,17741050930758034399,11489252654799183683,14231369892133293179,13531379806783140010,7925186553129370046,1095746812113411308,11302450682395643384,15911694383121871036,926855337791602172,18220667714630862047,4540738995624218603,580067167388508400,16107147285644653791,13273479777316893475,9259416824118758670,1985199186202073870,17909695175282520296,2252357896896041261,2246242825079341564,4962742823874503372,14515241264370175476,9449642011982840059,17673496620373853407,11212067848874094669,15113999886211594937,12804209759116507830,12392686934675889818,4962819023590627755,13218548326620838294,16652933795983881937,2797574412733390481,2428033005465988379,11076447664532992539,12355620142841434638,17503798976046636027,8598002782619792461,4962830784787636220,17431644487624536505,6500193383501]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w128,w2,w13,w216,w219,w333],[w4,w128,w2,w13,w226,w219],[w386,w4,w128,w2,w13,w219],[w504,w4,w128,w2,w13,w216,w219],[w4,w128,w2,w13,w219,w287],[w4,w128,w221,w2,w13,w216,w219],[w4,w128,w221,w13,w216,w219],[w213,w4,w128,w2,w13,w216,w219],[w213,w4,w128,w13,w216,w219],[w4,w128,w2,w13,w219,w468],[w220,w4,w128,w2,w13,w219],[w4,w128,w2,w218,w13,w216,w219],[w4,w128,w2,w218,w13,w216],[w4,w128,w2,w613,w13,w216],[w3,w4,w128,w323,w13,w216],[w429,w3,w4,w128,w13,w216],[w322,w3,w4,w128,w13,w287],[w292,w322,w3,w4,w128,w2,w13],[w292,w322,w3,w4,w128,w13],[w3,w1,w128,w2,w13,w216,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 499 [7858249170783443865,4464795524562549244,17419154662536125322,4962715658784334925,16109750659288747519,11187871631615627860,16055255369675889081,1953330484534229686,16941410549608479522,8582483351947623096,2016242704152832939,6115622363902997122,9809574447042641844,124334387718578039,1974069743463432731,9379186998218176748,17449227040126340648,5618725421770831181,2313473529938763652,17013338587197136667,13350040447124040731,121626996547383777,1016499934161121307,13354544545538659551,12806078858613616641,10439831384425319921,9605598463702211483,5617576288842411035,13957139394856487109,5628272813990330062,6115841349736995720,8192530934910190014,18066096564814882713,1953286402103296061,2483483953216845943,5620406714402013296,2814223534283350534,4962819153077626079,16102615090287749567,18359409280283441748,7268603023094428749,16105503364362649523,12830285708221347235,4896649606679174001,12346141138434979820,7371820249097353911,12747286248020206815,10856932847776997233,8574467190061463,16323138556399829479,11685277400684933568,13029162793456676866,11239592846430287065,13294875148771534747,2484220902414710921,12859780257110688375,8645589239078040097,3453061613154442235,14035579149452685747,3573145273486276]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w292,w3,w4,w128,w13,w226],[w559,w4,w128,w2,w13,w216],[w3,w4,w128,w2,w369,w216],[w3,w4,w448,w128,w2,w216],[w292,w386,w3,w4,w128,w13],[w292,w3,w4,w128,w13,w287],[w3,w4,w128,w2,w303,w13,w287],[w317,w3,w4,w128,w2,w13,w287],[w3,w4,w128,w2,w262,w13,w216],[w3,w1,w128,w13,w216,w287],[w3,w128,w208,w13,w216,w287],[w171,w3,w128,w13,w216,w287],[w3,w128,w13,w216,w331,w287],[w3,w4,w128,w262,w13,w216,w287],[w3,w4,w128,w262,w13,w216],[w3,w473,w4,w128,w2,w13,w216],[w3,w4,w128,w2,w252,w13,w216],[w292,w3,w1,w128,w2,w13,w216],[w292,w171,w3,w128,w2,w13,w216],[w292,w3,w128,w2,w13,w216,w331],[w292,w3,w473,w4,w128,w13,w216],[w292,w3,w4,w128,w252,w13,w216],[w3,w4,w128,w252,w13,w216],[w292,w3,w1,w128,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 386 [16420102367840283690,13813049894370983861,3076222130769219505,12808245561053000130,2497032837407734201,6115648895191522076,2462381322710139427,8618513390861820484,3004401895204233448,3325951698282621554,11176939803828298491,11853226286919485339,10830578905913147848,5128402894130430508,17572989937070611362,9807462868669369994,16115654017324941760,13380689005549570916,12911569559466954233,1079486959810965967,11176840242468199321,18094526497864592283,8771237233404620572,13371441398820844279,13222484045898611129,12808849328439037473,2029348882348143145,12322215766899707386,12369996706654156544,5616524930514559463,16078995229105062531,18209955107037258817,7786191664859561789,13957443280571210955,16135460861811630529,8073459985218272612,12747319233366797815,4908494792343603898,123702169189399223,16076667370734354864,4464432522205449572,7290748237532880861,5620040294403477019,471735286]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w292,w3,w128,w208,w13,w216],[w292,w171,w3,w128,w13,w216],[w292,w3,w128,w13,w216,w331],[w3,w1,w128,w2,w303,w13,w216],[w3,w4,w128,w2,w13,w263,w216],[w4,w128,w2,w13,w263,w216],[w3,w4,w2,w13,w614,w216],[w3,w4,w128,w13,w528,w216],[w250,w3,w4,w128,w13,w216],[w507,w4,w128,w2,w13,w216],[w3,w128,w2,w13,w331,w468],[w3,w4,w128,w615,w13,w216],[w505,w3,w4,w128,w13,w216],[w317,w3,w1,w128,w2,w13,w216],[w508,w4,w128,w2,w13,w216],[w3,w4,w2,w370,w13,w216],[w3,w4,w128,w277,w13,w216],[w3,w4,w278,w128,w13,w216],[w220,w3,w128,w2,w13,w331]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 500 [2065934844571622553,12369999431992942364,1079645220495096603,11095738821686074395,12329608895377427403,13221083200901323691,14374571615959322225,2457595093666307873,8769205288692325147,13837114103358683570,5899483635551960004,17992009013131080134,14649125879120867661,11239589032592539576,18118511932163880859,3301383923035305183,5617806087782528882,28693826343330454,8768757026520674754,15842409546126629660,2021597265206483740,10016043672432778139,11179990296960989067,16348996797679801567,3440669999033335728,14607257647148567566,4665948518734677056,12346915196234909556,16072234746804277471,14236123995697104272,2843142508904313024,927809670154866610,13889878334425146335,12739753338053701826,8521936833186155708,8698897050152774670,2064700447956366407,9175204039938565644,3173960708819829191,17420403620866704554,3737736405837021261,4943821122268732256,3436497352633741979,5073984142375527490,4943575948429488740,2370172448246252076,4613491080511208882,4943575948697924196,6920262560719717410,4766015393320035398,2603919796068725899,3174519269770595826,17992456716150694444,5696478419080662797,13889710057876032524,51632]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w4,w2,w577,w13,w32,w219],[w616,w4,w2,w13,w219],[w1,w375,w2,w13,w32,w219],[w375,w2,w13,w32,w219,w333],[w617,w4,w2,w13,w32,w219],[w509,w1,w2,w302,w13,w32],[w509,w1,w2,w13,w216,w32],[w509,w4,w2,w13,w32,w219],[w3,w1,w618,w2,w13,w216],[w3,w4,w618,w2,w13,w219],[w378,w1,w2,w13,w32,w219],[w4,w619,w2,w13,w32,w219],[w378,w2,w13,w32,w219,w333],[w378,w4,w221,w2,w13,w32,w219],[w1,w511,w2,w13,w32,w241],[w1,w2,w13,w263,w32,w241],[w2,w13,w263,w265,w32,w241],[w4,w224,w2,w13,w263,w32,w241],[w4,w2,w13,w263,w620,w32,w241],[w379,w4,w2,w13,w263,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 469 [12830493185163233579,9223972237731606658,2441336027662517122,11597528476078189342,10570477321559543339,12745949687512271147,1009565759941489342,3135261816238152491,16801570505405180781,3141589681451938480,13750247127813659675,1021010189468171989,2441241819098058392,12876285782848123392,3110909088861591682,12877398521965140764,13599097081933509058,13380951921233604620,3110908912117448940,3124138711704083486,642608345606794219,17487779719616143841,11181077852616076353,1021056755947391006,3110613825580915547,1382905149703381688,13371946720656310769,13092723598831635394,11181045904628363954,13093566872679361323,16977263668995261106,12804042764242237739,2882341274058228146,13173794344141058872,10570711054499033778,12876047706276702990,13208493463157519025,16135568824412707836,13382113044972551284,18170877822230250162,16072450902893084546,16983286159299890548,9011968802078246864,13096033269108771852,17858972519525169093,13518414284569914216,17992639980676459790,6569459863680710477,16334808399074028814,15050792794914798002,17491657360789714875,17538074920992503629,37400110337640525]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w374,w4,w2,w13,w263,w32,w241],[w289,w4,w2,w13,w263,w241],[w3,w520,w4,w2,w13,w32,w241],[w250,w3,w1,w2,w13,w32,w241],[w1,w512,w2,w302,w13,w32,w241],[w1,w512,w2,w13,w513,w32,w241],[w1,w512,w2,w13,w32,w241],[w4,w2,w13,w513,w32,w219],[w4,w2,w13,w514,w32,w219],[w3,w515,w4,w2,w13,w216,w32],[w3,w1,w2,w13,w516,w32,w241],[w299,w3,w1,w2,w13,w216,w32],[w299,w3,w4,w2,w13,w32,w219],[w299,w4,w2,w13,w32,w219],[w301,w3,w1,w2,w13,w216],[w301,w3,w4,w2,w13,w219],[w301,w4,w2,w13,w219],[w1,w2,w302,w13,w32,w219],[w2,w302,w13,w32,w219,w333],[w4,w221,w2,w302,w13,w32,w219],[w213,w4,w2,w302,w13,w32,w219],[w4,w2,w269,w13,w32,w219],[w3,w4,w370,w269,w13,w216],[w4,w269,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 443 [16309871758268312557,13990910001157881776,9059890308902348579,8668855908305698091,16108578916553640885,9010995926332364932,17979740803965317343,9807863428560137997,1218361944466770716,3131401604740911793,153140059704047645,3164661647008541360,1237360229745365291,7061681468292259635,1120265165382574520,15181682483167607735,5618730388503461042,3245612660825731048,13455262355403628384,13123491642351991186,13800400423001746097,1052445168295354642,7111954280326814134,12796097818749415583,6582900695144256178,156825814718094891,7053395219373056688,1239367406084645215,3106958044762912591,3114606322078966046,16076473296483377422,10573258650730501524,16336163019142683629,12879928465079721856,5958707470089784834,12880159556846183680,16112519433438803378,1004780701980210068,17103524781378710351,13750249105823077599,1953902866177680946,16105829060543026399,13343650408505127060,17474495639071756690,9644609569877545549,16077885881162301921,7616088489324153236,2027368934514379278,4766007022718829723,12817875735988683300,2441248053966795442,6740926428271514847,10769038872]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w4,w270,w2,w13,w32,w219],[w3,w4,w612,w270,w13,w216],[w4,w270,w13,w32,w219],[w4,w2,w360,w13,w32,w219],[w255,w2,w13,w32,w219,w333],[w255,w4,w221,w2,w13,w32,w219],[w255,w213,w4,w2,w13,w32,w219],[w1,w221,w2,w13,w32,w241],[w231,w3,w4,w2,w13,w32,w241],[w1,w2,w218,w13,w32,w241],[w221,w2,w13,w32,w333,w241],[w231,w4,w2,w13,w32,w219,w241],[w380,w4,w221,w2,w13,w32,w219],[w4,w221,w2,w218,w13,w32,w241],[w4,w306,w2,w13,w32,w219,w241],[w213,w4,w2,w218,w13,w32,w241],[w2,w218,w13,w32,w333,w241],[w381,w4,w2,w13,w32,w219,w241],[w310,w4,w2,w218,w13,w219,w241],[w2,w218,w13,w373,w32,w241],[w4,w214,w2,w218,w13,w32,w241],[w4,w2,w218,w13,w338,w32,w241],[w381,w4,w2,w218,w13,w32,w241],[w261,w4,w2,w218,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 435 [10727311658697537835,1953753006815261373,13966192538442587931,4908476878468021452,15052193532647116326,4472605160197341741,1020921070430106082,11880439519060566497,16337119440126762513,16105391362242449808,2377921102578656804,3683396879247077378,5620424932722795025,742528329427135417,13380951958369295147,16801570230522254002,13196918318331515568,16135568824402071033,13382113044972549796,2105332629556540082,17491648563876762847,2656985835696642637,16109025914136092472,3165232627367133076,9010995926680862162,11880352364319384799,9042590040945769355,17926509604661997800,13165630007023745613,9015744497211257269,15054326681833249661,17415901612961676130,17359038721090859837,17849931025088831392,12805105914987875149,13088831668723863025,5617092555642679777,4273341920365043690,9345444539247666399,1987204679957687277,12354417072978795355,16086504595444669206,1983936026368589876,16135378723135230299,17524595852523450676,8870784064087092045,13236560571894390542,1967610421698737591,13741344739450116955,17013305274916986686,8602938795055439852,13381566182226310939,17359038662048855473,1971269847809239885,5617591487050396687,7689680094879866763,12329375514426559985,17704141294225018353,16139579388885162829,196]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w310,w4,w2,w218,w13,w241],[w437,w3,w4,w2,w13,w32,w241],[w3,w1,w2,w252,w13,w32,w241],[w3,w4,w2,w13,w382,w32,w241],[w1,w385,w2,w13,w32,w219],[w339,w4,w2,w13,w32,w219],[w3,w4,w221,w13,w32,w287],[w3,w4,w2,w218,w13,w32,w287],[w3,w4,w2,w262,w13,w32,w219],[w473,w4,w2,w13,w32,w219],[w3,w4,w2,w252,w13,w32,w219],[w3,w4,w448,w2,w32,w219],[w386,w1,w2,w13,w32,w219],[w1,w221,w2,w13,w216,w32],[w231,w3,w4,w2,w13,w216,w32],[w3,w4,w522,w2,w13,w216,w219],[w3,w4,w306,w2,w13,w216,w32],[w213,w3,w4,w2,w303,w13,w32],[w317,w213,w3,w4,w2,w13,w32],[w1,w2,w303,w13,w32,w219],[w250,w3,w4,w2,w13,w32,w219],[w310,w3,w4,w2,w13,w216,w219],[w1,w2,w218,w13,w216,w32],[w310,w3,w4,w2,w218,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 408 [9134443172636307687,16693561477442728975,16113349486337526706,14186106064520065476,6601083790631342769,6569444722145635163,3471036349974879019,12469904111163375363,3178393454167109760,1047706896927763483,12803988944287823899,10327562651459926145,2012032457684823102,15892581348289077212,3643230797371350520,16076595224851656177,6564937629429842884,3311129806789086063,14277788625592218,12748438884532899315,1016665633029337089,13273480061483955167,2512728901035983329,5620152185881730822,13169896588307517587,16080135600503394786,9359186735718939554,9420347082627689259,5617592590847912747,3124190938765405036,13585589543029553195,3322385824415202331,1981830244965676815,1950331378126556875,5533543512466076895,17637468280794432735,4755722191656166221,13320393155278916639,3809848245702490129,13561709760443446843,10573665634060874433,16094718946581399851,14186199062439901636,1823387970102801082,6930197445005477419,16125751932399305951,9133790120208641588,13132768433176792950,6614747670343968177,3809863983196213022,17056920754506636134,17921923183625915888,17681940340179721293,1760266835785540]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w1,w221,w2,w13,w32,w219],[w4,w221,w2,w285,w13,w32,w219],[w231,w3,w4,w2,w13,w32,w219],[w3,w4,w221,w13,w32,w409],[w3,w4,w2,w218,w13,w32,w409],[w3,w4,w2,w403,w13,w32,w219],[w3,w4,w2,w413,w13,w32,w219],[w3,w4,w306,w2,w13,w32,w219],[w3,w4,w522,w2,w13,w219],[w213,w1,w2,w13,w32,w219],[w213,w3,w4,w2,w218,w13,w32],[w357,w213,w3,w4,w2,w13,w32],[w1,w2,w218,w13,w32,w219],[w4,w2,w218,w13,w263,w32,w219],[w381,w3,w4,w2,w13,w32,w219],[w310,w3,w4,w2,w218,w13,w219],[w310,w3,w4,w2,w13,w219],[w3,w4,w319,w2,w13,w32,w219],[w385,w2,w13,w32,w219,w333],[w621,w4,w2,w13,w32,w219],[w213,w4,w385,w2,w13,w32,w219],[w4,w2,w218,w13,w32,w287],[w4,w2,w262,w13,w32,w219],[w4,w2,w252,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 462 [11227127386301643196,6616700390916211935,16721304329160810331,1117376553295131058,17419035511867159218,3098776168415822925,16107954013333179897,5619826988726218993,16107153872280411924,2198240842130948564,5616063360856288283,2159506278645205053,2462892164550199317,14034277329802231455,16072997105396104702,17779985026822112290,7074575486540380717,16111115247839861232,5617630165213298866,2242225961662681197,9386873344486465416,12330436304477259803,13975829911900781448,1048155398392545760,13266197702151986011,17415956450027326961,16113120738765675853,16109989388944472788,17492740576295909410,13956957350081314125,16085501028432084222,1986340018865292356,3737806388987776502,13390572901515976589,5617938504200752737,17435234821349465085,5616557946019569451,5616011493810835742,2296077082558471612,15338984022145183221,2512858089136734462,4680382907793419771,16491950286218179191,17034581151785050114,7490013274572809231,13957798140152608375,3143441199808971022,6569374353406053873,13957422771365174059,16135653363093000885,12747861931448448228,3683946823338688738,1263307160706296593,6593761068540751138,5616304026117938011,16678322492903055198,16076582168151830800,10572047839057221860,8652280293005269291,10571666979804967303,1283861475461503275,8783390424626699127,447135998175]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w4,w2,w369,w32,w219],[w4,w448,w2,w32,w219],[w4,w503,w2,w13,w32,w219],[w386,w2,w13,w32,w219,w333],[w386,w4,w221,w2,w13,w32,w219],[w221,w2,w13,w32,w219,w331],[w221,w2,w13,w216,w32,w333],[w231,w4,w2,w13,w216,w32,w219],[w535,w4,w221,w2,w13,w216,w219],[w535,w4,w2,w13,w216,w219],[w213,w4,w221,w2,w13,w216,w32],[w4,w221,w2,w303,w13,w32,w219],[w220,w4,w221,w2,w13,w32,w219],[w4,w221,w2,w218,w13,w216,w32],[w4,w306,w2,w13,w216,w32,w219],[w213,w4,w522,w2,w13,w216,w219],[w4,w522,w2,w13,w216,w219],[w213,w2,w13,w32,w219,w331],[w213,w4,w2,w303,w13,w32,w219],[w220,w213,w4,w2,w13,w32,w219],[w213,w4,w2,w218,w13,w216,w32],[w2,w303,w13,w32,w219,w333]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 443 [16080994302907457067,3840992268163136228,1744333384857809378,16293508047471501950,16216947473278743217,2173211730008546857,12804042764242237739,2882341274058228146,13262582492626285368,3147538907238937010,12878521133806082859,18202420419388953265,13096437891822672667,13957414705794443701,17140222976090643214,17415900610150202411,10502307421812241469,3106354136417439502,16080994307908102427,18171491870263326788,16092555490469541087,1030229184151139316,16139825859418520079,16072814787506060612,13255464912182703604,1102802699676726241,16095123169764504799,1948639030078732628,3353509717292870670,12321989867745110811,18424712128349600683,18126903735146511107,12689886645952687019,15588329519580315585,16139532611658822334,17576453447374461940,17086058087176195917,18098265816548302635,17374537398556972255,13064363878309605197,4608554537605212955,14757263399176639334,13819437208140013052,1179379816248031361,9286698409511353339,12370257515772884992,13759868029860780936,13908769297562243519,3110857107133608383,13817520545326898172,12899962015272792289,10286700275410326241,5791052260753802719,423162846720564099,12807486236279357143,18359688458175115541,16523128380567003229,3139112293341704632,12876799447684307755,13404366075664993777,3110680416988561109]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w4,w2,w13,w528,w32,w219],[w250,w4,w2,w13,w32,w219],[w4,w615,w2,w13,w32,w219],[w505,w4,w2,w13,w32,w219],[w4,w2,w277,w13,w32,w219],[w4,w277,w13,w32,w219],[w4,w278,w2,w13,w32,w219],[w4,w278,w13,w32,w219],[w4,w2,w372,w13,w32,w219],[w220,w2,w13,w32,w219,w333],[w2,w218,w13,w32,w219,w331],[w2,w218,w13,w216,w32,w333],[w4,w2,w13,w338,w216,w32,w219],[w381,w4,w2,w13,w216,w32,w219],[w310,w4,w2,w218,w13,w216,w219],[w310,w4,w2,w13,w216,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 451 [3169569561751137067,2441386356843361041,3687209131535000064,3110687412175512033,17425026272547168017,6564860203692146781,1733353074553204961,2166998410416207729,9347353028257218787,16102635965433712923,3326901257289301844,9358817764658221753,15627294937569447410,2314857140319281541,16336844035711628511,13861502077418749457,2174400650994060843,9359181618743215583,6769211380381487794,9354539521514089456,13966192538282221339,2585380832736574668,1216728457328405278,1251434227834151454,1021069965007922657,5618272978567541017,2454463379041006118,1383133809533640448,423334152333102625,12688293748647572156,18361934011920725426,6867419606699422045,13093114068171905819,4463826691297438133,12992321721974389812,1051433399335383479,12876098192339768799,1274766270073081489,12803987802985199025,1576071019695026613,6564870591419363769,6769161760565946651,1088479519399893921,6773345350702917044,3582667447072424881,1576068507678740731,13219757406364704249,6770053050707922625,13194169727392681889,8141101197028097969,1977465027285643271,16652934222259372279,104755633]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w2,w218,w13,w373,w216,w32],[w4,w214,w2,w218,w13,w216,w32],[w4,w2,w218,w13,w338,w216,w32],[w381,w4,w2,w218,w13,w216,w32],[w261,w4,w2,w218,w13,w216,w32],[w310,w4,w2,w218,w13,w216],[w221,w2,w531,w13,w32,w219],[w171,w221,w2,w13,w32,w219],[w221,w2,w13,w32,w219,w333],[w4,w221,w2,w13,w532,w32,w219],[w231,w4,w221,w2,w13,w32,w219],[w231,w4,w2,w13,w32,w219],[w535,w4,w221,w2,w13,w219],[w535,w4,w2,w13,w219],[w213,w4,w221,w2,w13,w32,w219],[w213,w4,w221,w2,w13,w32],[w4,w221,w2,w13,w32,w409],[w4,w221,w2,w218,w13,w32,w219],[w388,w4,w221,w2,w13,w32,w219],[w4,w2,w218,w13,w32,w409],[w4,w2,w403,w13,w32,w219],[w4,w2,w413,w13,w32,w219],[w412,w213,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 440 [16094488348097058271,1049814688729248868,13096210289178450779,16094487497968140529,8172613712471784725,206996592906264491,1276677111973830130,3310750319559702443,12353760831192374017,9756168357638514143,6771068712060837803,16077415329659359217,3312134940071262180,15182125557961975585,12805464230674456049,16263019487825825425,6770521085060444627,2012013213628586866,12358543617550442270,13819875636353755419,6607974661537907681,1084964752744374107,13413372376488407482,2728930669397524977,16266199069305757179,17374073639423598067,2728919410352321597,2728931911176183286,2548458177838669311,1957826908921604907,1265423569209072401,17880943375976932319,6769422428576649821,6727677857964089187,18029562507276924383,14447577893617775453,12699902376357777854,9346411377927868913,1954140257199565597,1993875293688840168,12699899852271761935,13452738883747798657,1968635775615614657,15120976602592293096,1395537370039472625,2012013433477143944,17878596193528961051,12804270420536451933,6769333628667085237,6773191600028645299,13957013544732663044,15151761837451894558,6769387831690637745,13749139737446889411,5034775019175137713,17536444944696557044,1973805844715740699,10570435089099631377,1734415541143189803,12761823791996187368,13749139713452847537,17415931930084495841,17356903729191416925,1737001738809607261,17417702222203465243,1918808650845]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_54 : List (List Nat) := [[w213,w541,w2,w13,w32,w219],[w213,w4,w2,w13,w393,w32,w219],[w213,w4,w306,w2,w13,w32,w219],[w4,w306,w2,w13,w32,w219],[w213,w171,w2,w13,w32,w219],[w213,w2,w13,w32,w219,w333],[w213,w4,w2,w218,w13,w32,w219],[w213,w4,w2,w218,w13,w32],[w357,w213,w4,w2,w13,w32],[w388,w213,w4,w2,w13,w32,w219],[w2,w218,w13,w373,w32,w219],[w171,w2,w218,w13,w32,w219],[w2,w218,w13,w32,w219,w333],[w4,w214,w2,w218,w13,w32,w219],[w4,w2,w218,w13,w338,w32,w219],[w4,w2,w13,w338,w32,w219],[w381,w4,w2,w218,w13,w32,w219],[w381,w4,w2,w13,w32,w219],[w261,w4,w2,w218,w13,w32,w219],[w310,w4,w2,w218,w13,w219],[w310,w4,w2,w13,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_54 : LevelN true stop_T 6 stop_d_6_54 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 496 [16107482366590759352,12996809872700443205,2000827427112623643,17025082073883952607,16076556810768998171,13747392626936379973,6187712741578486225,6771467008084775600,4998418711603629093,12686561541799368159,17750339282044785119,6771256456534324573,12806427204359539093,12365102497620107201,2016519838429289468,13096398317143056142,2016517077556616693,16266933347995819004,17418891875493174768,1016507691563734365,13959001461599836251,16108907336459747022,17415895185606426453,4463544081177363549,16073862045016056167,7340628102717554501,18358191465678372547,6769427447937869149,1953320193738792822,7340616387711886815,2014056751016501692,2012171884742515692,6771421642625970446,6187688266191724502,14944597215788531401,6582885083753869759,1947628653145430827,1088535158999578079,12805336492313522612,3139493886570901941,4464669978934559067,6769402556836740244,8319801140400167845,4465161916843849183,6769402569721642164,1974650250909850549,17704126996381398495,13093567074596232000,9754221885312071089,6043715654797975032,17425348207804112377,15518837474187851613,16105389475484038623,10574398555249819253,9251483286578907435,1130826936562867982,17752610406596837760,17475619245136934175,13371947631171696221,12686554049390170578,16091908002406735135,4463583036287349365,15398298976491806124,14114079325624294897,16106708311643914179,8608734008598983301,6769039841044507504,1147321970859174935,7448377046334193908,6772980493326349327,7340678680198635320,13814540185002684859,16139643626916335537,4971894251332811141,13219208312994405356,13219717588730732017,4465162229319942385,458788482547310524,119239759]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_55 : List (List Nat) := [[w4,w622,w2,w13,w32,w219],[w623,w4,w2,w13,w32,w219],[w4,w2,w447,w13,w32,w219],[w4,w319,w2,w13,w32,w219],[w4,w2,w282,w13,w32,w219],[w4,w282,w13,w32,w219],[w4,w283,w2,w13,w32,w219],[w4,w283,w13,w32,w219],[w388,w251,w2,w32,w219],[w388,w2,w13,w32,w219,w333],[w1,w2,w285,w13,w216,w32],[w3,w4,w285,w13,w32,w287],[w2,w285,w501,w13,w216,w32],[w4,w2,w285,w13,w32,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_55 : LevelN true stop_T 6 stop_d_6_55 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 388 [8350055355938683179,1953285780455667456,1983554658578962731,1983678498869416376,10994053236892219409,1982256597707922412,70792143460834184,17017855841434407352,1284337053163698475,1275002483889159665,3322473716538416398,18163460096151935773,6738024817090617691,8072432427181022744,1289631585410917343,1217585457924037438,882127079835825950,10572529010089231832,4473690187533196891,8205871820547387399,16554499817171852574,16554816474130890257,4466670063267028496,14547008400467026229,17014160574083884478,18430336825788472091,6772716608992032861,6564941055912729576,1034450992306065179,13093582073344252699,12879365557944955313,16081089494663738805,6601082219370033301,9290004308481330523,3101113115474631467,12889064837159662366,16225109554741583495,13817520510055121441,13696817743240191474,12747756459936363193,16094718968830675378,16337283611020866197,2168725721966624705,4133733270513991208,35991426]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_56 : List (List Nat) := [[w4,w285,w13,w32,w287],[w624,w4,w2,w285,w13,w216],[w549,w3,w4,w2,w13,w32],[w3,w1,w385,w13,w32,w287],[w549,w3,w4,w13,w32,w287],[w3,w4,w385,w13,w226,w287],[w339,w1,w2,w13,w216,w32],[w339,w3,w4,w2,w303,w13,w32],[w317,w339,w3,w4,w2,w13,w32],[w3,w4,w2,w252,w13,w32,w287],[w3,w1,w2,w303,w13,w32,w287],[w3,w4,w2,w13,w263,w32,w287],[w4,w2,w13,w263,w32,w287],[w550,w3,w4,w2,w13,w32,w287],[w3,w4,w2,w303,w13,w226,w287],[w3,w4,w2,w262,w13,w216,w226],[w3,w1,w2,w262,w13,w216,w32],[w3,w4,w2,w13,w424,w216,w32],[w437,w3,w4,w2,w13,w216,w32],[w292,w526,w3,w4,w2,w13,w216],[w3,w1,w2,w252,w13,w216,w32],[w3,w4,w2,w13,w382,w216,w32],[w526,w3,w4,w2,w252,w13,w216],[w292,w559,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_56 : LevelN true stop_T 6 stop_d_6_56 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 308 [4472323682330422059,16105683973646234082,16079505818541130901,11597474800378717845,2915837227670412187,11723363384655643176,9417784258196939032,13093567972186119979,3110908911056355817,3142152835590478635,3031251490172509212,1263965655680168718,17476695276433825698,13991735062624889181,11719055190894686754,17297407742225913311,13598842832741262893,1957970913782226428,11051256112096730924,6771608303951420443,3310632478010584233,4746754694429531911,6771649767104519668,7286246663937535129,10028939014657775071,15050990564073665375,1237321520143053501,2982755115342927327,3886788856185434894,15928654251306362335,2504746720946942754,12405018331909957087,12807783100389121819,4768745090628345329,10077750081004691200,1947144794310308274,3299966782317911835,10086809044220487135,3110730188908520671,2454895189653852467]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_57 : List (List Nat) := [[w559,w1,w2,w13,w216,w32],[w559,w625,w2,w13,w216,w32],[w571,w559,w4,w2,w13,w216],[w3,w1,w448,w2,w216,w32],[w1,w2,w13,w263,w216,w32],[w289,w3,w4,w2,w13,w263,w216],[w2,w13,w263,w265,w216,w32],[w4,w224,w2,w13,w263,w216,w32],[w4,w2,w13,w263,w620,w216,w32],[w379,w4,w2,w13,w263,w216,w32],[w374,w4,w2,w13,w263,w216,w32],[w289,w4,w2,w13,w263,w216],[w3,w520,w4,w2,w13,w216,w32],[w250,w3,w1,w2,w13,w216,w32],[w507,w2,w13,w32,w331],[w508,w2,w13,w32,w331],[w3,w4,w370,w277,w13,w216],[w3,w4,w612,w278,w13,w216],[w322,w479,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_57 : LevelN true stop_T 6 stop_d_6_57 := levelStep_fast (nl := 1086) (nx := stop_x_5) (decHints stop_P 359 [602175034150824907,14246495369941429006,12808995736485282482,13371946754253370041,9287770100854261173,2026104351066184539,2493634489253305387,11203181430676398728,2043327096907769282,11181078244041603100,13380689147349809182,6582989824305584562,8139991405034154955,6600877710207849951,14671367550320651022,16108014339799506702,17769925339229304997,3159659944683215453,6773080574693438687,1053595120979303354,16338115925629508395,6769361443209796016,8421706418137216730,13699372802243527125,7115355198307905459,13287674985706421027,17841906789821079039,16654493799793019485,5616595936980438560,12885562759059583932,18040850262878286076,16195473254569374943,13970547888404686257,16221503092451397104,3324185519544460727,1020996661854515775,2173864404244701665,4945205944718862305,14144031552270884646,4909561457749928994,11239592852547594678,4766007078263464516,16942144778687548930,3899539935432776494,140935657]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ ((stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)) ++ ((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ stop_d_6_13)))) ++ (((stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16)) ++ ((stop_d_6_17 ++ stop_d_6_18) ++ (stop_d_6_19 ++ stop_d_6_20))) ++ (((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ stop_d_6_24)) ++ ((stop_d_6_25 ++ stop_d_6_26) ++ (stop_d_6_27 ++ stop_d_6_28))))) ++ ((((stop_d_6_29 ++ (stop_d_6_30 ++ stop_d_6_31)) ++ ((stop_d_6_32 ++ stop_d_6_33) ++ (stop_d_6_34 ++ stop_d_6_35))) ++ ((stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38)) ++ ((stop_d_6_39 ++ stop_d_6_40) ++ (stop_d_6_41 ++ stop_d_6_42)))) ++ (((stop_d_6_43 ++ (stop_d_6_44 ++ stop_d_6_45)) ++ ((stop_d_6_46 ++ stop_d_6_47) ++ (stop_d_6_48 ++ stop_d_6_49))) ++ (((stop_d_6_50 ++ stop_d_6_51) ++ (stop_d_6_52 ++ stop_d_6_53)) ++ ((stop_d_6_54 ++ stop_d_6_55) ++ (stop_d_6_56 ++ stop_d_6_57))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)) (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 stop_l_6_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16)) (LevelN_append (LevelN_append stop_l_6_17 stop_l_6_18) (LevelN_append stop_l_6_19 stop_l_6_20))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 stop_l_6_24)) (LevelN_append (LevelN_append stop_l_6_25 stop_l_6_26) (LevelN_append stop_l_6_27 stop_l_6_28))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_29 (LevelN_append stop_l_6_30 stop_l_6_31)) (LevelN_append (LevelN_append stop_l_6_32 stop_l_6_33) (LevelN_append stop_l_6_34 stop_l_6_35))) (LevelN_append (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38)) (LevelN_append (LevelN_append stop_l_6_39 stop_l_6_40) (LevelN_append stop_l_6_41 stop_l_6_42)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_43 (LevelN_append stop_l_6_44 stop_l_6_45)) (LevelN_append (LevelN_append stop_l_6_46 stop_l_6_47) (LevelN_append stop_l_6_48 stop_l_6_49))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_50 stop_l_6_51) (LevelN_append stop_l_6_52 stop_l_6_53)) (LevelN_append (LevelN_append stop_l_6_54 stop_l_6_55) (LevelN_append stop_l_6_56 stop_l_6_57))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1331 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w28,w2,w577,w13,w32,w241],[w28,w3,w560,w2,w32,w241],[w299,w28,w3,w2,w13,w32,w241],[w16,w4,w2,w23,w13,w32,w241],[w10,w251,w2,w23,w13,w32,w241],[w10,w4,w20,w23,w13,w32,w241],[w10,w4,w2,w291,w13,w32,w241],[w10,w4,w2,w23,w538,w13,w32,w241],[w10,w4,w2,w23,w13,w216,w32],[w314,w4,w128,w2,w23,w13,w32,w241],[w314,w4,w2,w291,w23,w32,w241],[w314,w4,w2,w291,w32,w241],[w314,w4,w2,w402,w23,w13,w32,w241],[w314,w4,w2,w402,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 425 [3137931018284842539,2029894977851185966,11172123404952922891,3326765029776923403,3106405307175878235,1021080569282206478,11725823304490953483,11177383549390949163,8970654915804146462,3110786163564903291,11226290364550441836,14030602567806273643,13093574397274415793,9419764285710710921,12272506561227337259,16537413431097383947,13962663809571675264,13248079133016576705,6426446185430865847,805682245101449461,13067939043675381941,13478810638405184084,8910947253973923259,13525904340391636091,17675402258588307035,16200565765902587347,8140696740078405809,17342740587673489305,10194813240344554196,13483318990046838528,9825740630442304955,13713438786350789093,16539556542340926304,818628593586625467,7389664325797764107,13060190798072024412,826121239548922720,16973706686371360575,13141591153721442221,7588296021381220567,8905787655269453417,842324409727036267,4268122421924488891,18064085571989471414,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w626,w314,w4,w2,w13,w32,w241],[w314,w4,w2,w23,w13,w216,w32,w241],[w314,w4,w2,w23,w13,w216,w32],[w410,w314,w4,w2,w23,w13,w32],[w3,w251,w2,w291,w23,w32,w241],[w3,w251,w2,w291,w32,w241],[w3,w4,w351,w2,w23,w13,w32,w241],[w3,w4,w20,w128,w23,w13,w32,w241],[w3,w4,w20,w2,w402,w13,w32,w241],[w3,w4,w20,w2,w23,w13,w216,w32],[w16,w4,w20,w23,w13,w32,w241],[w3,w4,w351,w20,w23,w13,w32,w241],[w3,w4,w627,w20,w23,w13,w32,w241],[w3,w4,w20,w402,w23,w13,w32,w241],[w3,w4,w20,w402,w13,w32,w241],[w626,w3,w4,w20,w13,w32,w241],[w3,w4,w20,w23,w13,w216,w32,w241],[w3,w4,w20,w23,w13,w216,w32],[w410,w3,w4,w20,w23,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 472 [13237968313301797643,6968110619932231351,834873192123249327,9272923776383279110,832457473512439942,6848597892300404847,7151524531038890778,5063820326221944448,5827545088647820800,17508449299186737164,10876584959845762288,17739116390437033935,7536220366795638981,676077606470567966,5899825892598122080,1033909457007225902,16081277355606889756,13971736206747224384,14034954637714739650,17934772847838872257,2184745982090208658,14616671463276293261,10668454022484247240,1007148979934141581,7119662276126236564,656946965437488172,2025713812563173164,7935091978826293165,13654727191106555259,399417850303542452,6555498585164305468,7255204900447743424,12252975943905527215,14828199101561407573,14582232751737983690,17683615705287469266,6800442449120152567,15441518578673036203,16882670826933676714,7255497695279688545,3108644284218171,13448529190524597771,15189054740175430836,12382961587363314392,7908426939719087374,1098428263731095260,13182757021296233976,7768534053241515844,440334523014811406,4677658652698913798,2660]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w172,w3,w4,w402,w13,w32,w241],[w172,w3,w4,w23,w13,w216,w32],[w464,w3,w4,w2,w23,w13,w32,w241],[w3,w4,w128,w2,w291,w13,w32,w241],[w3,w4,w128,w2,w23,w13,w216],[w3,w4,w2,w551,w23,w13,w32,w241],[w3,w4,w2,w291,w402,w13,w32,w241],[w3,w4,w2,w291,w23,w538,w32,w241],[w3,w4,w2,w291,w23,w13,w216,w32],[w16,w4,w2,w291,w13,w32,w241],[w3,w4,w2,w551,w291,w13,w32,w241],[w3,w4,w2,w551,w13,w32,w241],[w628,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w552,w291,w13,w32,w241],[w3,w4,w2,w291,w538,w32,w241],[w3,w4,w2,w291,w13,w216,w32,w241],[w3,w4,w2,w291,w13,w216,w32],[w410,w3,w4,w2,w291,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 452 [13136449582622722816,13448529875762389168,12260480896522826675,16928176266505357984,16107719946332955072,11777158337398729121,15125944039782720676,5237642318851364784,265798275434304496,11664108128869583605,11664058254619201036,14649306897262368253,766421185692966732,5521940191388151566,5693690651637424804,10017776914065314510,4551764806613581883,5752501626397721533,18060736800493346296,11580174915148851997,9823822988837242314,16570163421938495717,14933764150854023253,7366879293158324434,10105106129432065723,12987321836570950780,13669378996293122891,13478820461355976253,4251463454357748923,15842315746799225675,1036887594635132515,14577291457135076924,4228241039863314642,1005118442691621093,13699887454269298119,16768232585731699892,6141850707894690992,16283428222232162474,15250329595095518508,16930708019693695418,2158919694433586784,7020838001835107947,2264782077302721310,18059505210035861102,4226287530292666298,11704686706084223771,12277312461952891498,6939798962951970912,14852697593967070390,7545981418313105857]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w3,w4,w2,w294,w13,w32,w241],[w405,w3,w4,w2,w13,w216,w32],[w554,w3,w4,w2,w23,w13,w32,w241],[w3,w4,w2,w402,w23,w13,w216],[w554,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w402,w13,w216,w241],[w3,w4,w2,w402,w13,w216],[w3,w4,w2,w553,w13,w32,w241],[w3,w4,w2,w629,w32,w241],[w3,w4,w2,w23,w303,w13,w32,w241],[w4,w2,w23,w302,w13,w513,w32,w241],[w4,w2,w23,w13,w513,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 409 [13117591031468722955,8974597139330736304,6393599516859989052,5433796044945405323,13970061479865332555,1057418769866296995,16098695811008437046,10342781417748022209,12569441896404627049,18410439555015183646,670765924918101658,16789974666560010895,11569516545803092465,11723397228591597050,13309940899916741542,13243055477291993034,5443597730520282456,11309598361176096179,13033433186521301958,11147474770836012042,13450998143774528457,5450414285588810660,15829516876054728411,6847721063030013147,141275278447939072,626158812609388441,2736617083389282480,8050968261275613947,8050988823171021494,12734966691489953451,12732431927151874235,17738707498866314144,5405357748079308001,15795966173854874126,12732435610252764123,3509115815891087586,3594503699167372195,2730058873378327358,5713675377319943667,3257163227823295291,9636554342623533101,9360146795867231597,3712477641069285855,845479022030955064]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w299,w3,w4,w23,w13,w32,w241],[w630,w3,w4,w2,w13,w32,w241],[w301,w3,w4,w2,w23,w13,w32,w241],[w3,w4,w2,w23,w302,w13,w216,w32],[w4,w2,w23,w13,w216,w32,w219,w241],[w4,w2,w23,w13,w32,w219,w241],[w292,w3,w4,w23,w13,w216,w32,w241],[w292,w3,w4,w23,w13,w32,w241],[w406,w3,w4,w2,w13,w32,w241],[w317,w3,w4,w2,w23,w13,w32,w241],[w4,w2,w23,w13,w216,w32,w219],[w4,w2,w23,w13,w32,w219],[w3,w4,w385,w2,w23,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 456 [5425463860917816248,9289386910584151085,4241725483953344970,13297927165119734698,12951151001700190155,12954807410520994749,9350514867357604771,18059939248341561592,165308535263128240,15122926049095643964,10304321518803067812,1982640449798217629,846310851281617859,16839514926352339072,16787177011884891825,1277647874230759912,1983892273055985800,4043084032978203523,470183186612079347,13478060788349591787,10956679320697808048,18138752968201288755,5452401055012396317,12144079035984268619,18059937536068593678,13513698546127456888,8974702624792230075,13803316507959868339,2007439576707676349,12144624394288532363,16922590037115062286,1799101023818326448,1581677168927906635,4511233667928641375,12029126835057064735,16123160225841193439,982311986397904337,8002366563834519516,1982483107160846608,10318733771446279963,13957569416897195786,16096040323857199549,12580820986723366625,11177686412036053791,11664189335505006816,2159442894745591561,16117853070047443086,17336879539306296241,9340393188094938141,16077291575463501595,17330379607938919905,11877359777059041526,3126030]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w3,w4,w23,w13,w216,w32,w287],[w292,w3,w4,w2,w23,w13,w216,w32],[w292,w3,w4,w23,w13,w216,w32],[w3,w4,w2,w497,w23,w13,w216,w32],[w3,w4,w2,w13,w216,w32,w409],[w406,w3,w4,w2,w23,w13,w216,w32],[w406,w3,w4,w2,w13,w216,w32],[w3,w4,w2,w23,w303,w13,w216,w32],[w317,w3,w4,w2,w23,w13,w216,w32],[w10,w4,w2,w21,w13,w32,w241],[w16,w4,w2,w21,w13,w32,w241],[w564,w3,w4,w2,w13,w32,w241],[w3,w631,w4,w2,w13,w32,w241],[w16,w3,w4,w2,w13,w216,w32,w241],[w16,w3,w4,w2,w13,w216,w32],[w410,w16,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 478 [2160619012508780572,10439093977906014429,3182089947997979074,11848965824871836591,1089308030470718218,15852928305023021535,6411627990351612621,16072714696990341709,1054952680884851441,15745111297774849613,18365346011826602228,17978615530505869325,18106145789430406173,2157495778060590223,18102959473697736990,9345453660327018946,13957431237393959470,17648136844513430706,1993487449335995370,628968873032134074,3323091578057149916,1967228728659996906,12898376079882629340,13672278564699763777,17644753410676273592,15110933417116519906,18061598194061655748,16275736313761242108,4603206099925646484,10326670292274847226,11609060960320802573,17361903474138138097,13527421662549619750,13238343247882180805,5814399713400096087,13971729309360458507,9823859714667794616,14828117551933862117,8979067754153535946,4448909273796994684,10044782443801855974,13077481952987998390,3935032868376107192,4353225760444767195,3718877312716957244,6625322470053501915,14924355068035304796,9686315655908220038,1109727788985490230,2157759530780270071,8140273087312682991,7510304792196063110,14751167193889485531,7389152886089626820,603034187950059791]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w314,w18,w4,w2,w32,w241],[w295,w3,w4,w2,w13,w32,w241],[w3,w18,w4,w2,w13,w216,w32],[w10,w4,w2,w238,w13,w32,w241],[w10,w3,w441,w4,w2,w13,w32,w241],[w154,w10,w314,w4,w2,w13,w32,w241],[w154,w10,w3,w4,w2,w13,w216],[w154,w4,w2,w238,w13,w32,w241],[w3,w441,w4,w2,w13,w32,w241],[w154,w314,w4,w2,w13,w32,w241],[w154,w3,w4,w20,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 427 [16190493324133907285,6651266804658937425,17873526746287463526,1011969316884983853,8952046155315592123,822110023880781948,16192144951700468491,1038095156804062817,7539131743366819320,16081906108027764239,16604822360748417794,3927213696430165169,206998519559895067,16106708043334481508,13527438932266354690,13261694283648977088,13477190649127992215,3312409667815719099,793442225404288912,17627013529502726320,14197510813591257133,206972676471387401,16072098780975661245,11169735263241899522,13898142056213176492,207043033634145898,16072787277168250383,9998289797827788818,13387164162305465032,38729025132691642,773134536450026396,13167118009333170187,7066956224469056363,10127658281921719070,13308337680073076860,14106336590047162552,16407430231041522793,13167030969865824944,1359922932535943174,28875506416943282,12707458350899011222,293542851406117552,13114732462584129984,6919335115893621683,7523414661204248670,27465539500]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w172,w154,w3,w4,w13,w32,w241],[w154,w3,w4,w2,w13,w216,w241],[w154,w3,w4,w2,w13,w216],[w314,w68,w4,w2,w13,w32,w241],[w632,w3,w4,w2,w13,w32,w241],[w3,w68,w4,w20,w13,w32,w241],[w633,w3,w4,w2,w32,w241],[w172,w10,w314,w4,w32,w241],[w10,w314,w4,w128,w2,w13,w32,w241],[w10,w314,w4,w2,w13,w216,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 352 [13887606706892965387,16193432090953628341,17899704473923985250,792700124603506989,15820509668205858523,1359871629137558747,14520143120104635911,4336545000725154698,10381129128646045144,18134701552995938094,4696690226821127163,3399815162137276640,7283129479859232412,14488888759532314502,5816024465122864634,13238250496810784342,820697128756054966,16192272349612731152,12731879212771183362,13081702751774754760,12960193380004618416,7381670664761729760,12733479407521237896,4908373153778020532,12734075739000486715,12818090055724198016,3324185050298233522,2585943741926859531,818447572838900510,6031792512426568574,16504432459595591179,9831269263359763915,10425845282200290486,16071952844470307317,1201071863457402130,13298420952536820651,2512831162125266416,2049]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w10,w314,w4,w2,w13,w216,w32],[w410,w10,w314,w4,w2,w13,w32],[w10,w236,w2,w13,w32,w241],[w10,w4,w20,w21,w13,w32,w241],[w10,w3,w4,w20,w13,w216,w32,w241],[w10,w3,w4,w20,w13,w216,w32],[w410,w10,w3,w4,w20,w13,w32],[w172,w10,w3,w4,w13,w216,w32],[w464,w10,w3,w4,w2,w13,w32,w241],[w10,w3,w4,w128,w2,w13,w216],[w10,w3,w4,w2,w303,w13,w32,w241],[w416,w3,w4,w2,w13,w32,w241],[w299,w10,w3,w4,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 468 [4928626973579732070,3310747017562742632,16159247450558558514,2512832698840639842,18083789150571436388,942060884844683999,612128819455864310,4928626973579732134,30018997829109864,15552556519272244886,11293195247207036864,6646606327566916811,4502329747499126029,9380418645839878413,15268788430006574861,9057352334238402967,14050157019701977823,14609873890427474169,815350924352602825,14537813853632259464,6653680712912063162,15890533427466534285,14925737874262590470,17802463679289977549,3310680147830921997,7525787721690889987,7684974068674446015,16610478308710852230,6965949442091250112,3665763014036335182,7528321232877028997,14461303715080311519,9941470637676506721,6393610297652868070,17626059458614377221,13025761081396608827,12402360013153832460,914476534642255940,1011636506753739790,12434449784776757983,9848431203390689551,12911243146733597612,14538939937672934111,13670848727631035529,9490149535516570547,3312353799869094875,12751891667254175955,3525108554789330056,11287349888435133627,4072249982778612906,16730177848403161544,9741499815889]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w301,w10,w3,w4,w2,w13,w32,w241],[w10,w3,w4,w2,w302,w13,w216,w32],[w412,w3,w4,w2,w13,w32,w241],[w10,w4,w2,w13,w216,w32,w219,w241],[w10,w4,w2,w13,w32,w219,w241],[w292,w10,w3,w4,w13,w216,w32,w241],[w292,w10,w3,w4,w13,w32,w241],[w317,w10,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w13,w216,w32,w417],[w412,w3,w4,w2,w13,w216,w32],[w10,w4,w2,w13,w216,w32,w219],[w10,w4,w2,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 447 [18389005641866850972,4818655697155425047,14455455223660714481,4268177187439954119,9853234663352648415,9347177645485120475,11279295490946006830,3675996243803095272,14193263141882903612,17294360780241550415,16172758247962427165,9455390107356384050,11592040598218480619,16824210217754000281,13022896131462373041,17882683608056663684,16935371444594889773,4338069574484144864,9835177658889817907,17999683319011273651,2025681522165048365,3310647346144594076,9015784391309794420,13479468970671778079,17428654278912824927,17375696071148415820,9377302764976191619,17041762320195787547,5533617839733955611,3472326505002912971,9548937627168228063,9853234684746239432,15909894001328512139,15842272105491022862,17014067072005287051,15123565986043518172,8790394123497823684,2157226324042493064,1982483056214086127,84991390288387355,9345455429448183280,17987622371676184371,3312848385591581197,17427892077096787715,4818581339924381636,16100160722246171309,595088615267065938,18383115133416019998,3591023050310030870,16081952395721036216,11592017577754139040,2164155020465872281,16160373381559721757,2163527919078813169]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w10,w3,w4,w13,w216,w32,w287],[w292,w10,w3,w4,w13,w216,w32],[w10,w3,w4,w2,w303,w13,w216,w32],[w317,w10,w3,w4,w2,w13,w216,w32],[w29,w251,w20,w2,w32,w241],[w29,w251,w2,w302,w32,w241],[w29,w4,w351,w20,w2,w13,w32,w241],[w29,w4,w351,w2,w13,w32,w241],[w634,w29,w4,w2,w13,w32,w241],[w29,w4,w20,w128,w2,w13,w32,w241],[w29,w4,w20,w128,w13,w32,w241],[w211,w29,w4,w20,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 423 [9476480174583979178,5971522617110355963,16772803944076837319,17492877381335648769,9596593307859758130,1048717113921764511,3314016955631078915,14906585865697421493,16139683048336666109,5971615827944458770,5576069818241478908,1102779708343057487,15889693929090552311,18253897773094284787,16130921664835612727,2512728774350993490,12335839015425842116,373226073299955188,16624311710201885407,7740416085853666896,17357912993315056507,12470760915584724897,17709350757808019999,15706900761809371402,6248379492214026001,1707962328632594027,16623153923134221179,16073756393718357521,1228985105979939264,3311282756085630740,5074350319646463030,894944927403439716,4667774352627628907,5148155243957930676,13238250547014513735,5391999779594044342,14368246843603599025,5148930542992928576,267016358905267982,12973522722561380411,4903962600695803376,8376887999556400998,19152646509181708,8593073369999767469,4661423824433017972,12682383628344472500,8376887999557841984,1204272054405900]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w29,w4,w20,w2,w538,w32,w241],[w29,w4,w20,w2,w13,w216,w32],[w410,w29,w4,w20,w2,w13,w32],[w29,w4,w2,w342,w13,w32,w241],[w172,w29,w4,w128,w13,w32,w241],[w172,w29,w4,w2,w13,w216,w32],[w464,w29,w4,w2,w13,w32,w241],[w29,w4,w128,w2,w13,w216,w241],[w29,w4,w128,w2,w13,w216],[w29,w4,w561,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 435 [12949739119830783669,16462817179473076291,6943256790997364912,7210656825906306656,1244131441685936475,1261540060396865604,1228996039273636575,892857214400640628,14509355234563612768,2179746927439032128,12734966691489952840,13237706267190932544,56026775837651142,13002086412444741691,1027361584903308211,8071588818844969463,4903395309687946763,13795782678319182023,9531228238960264262,13180334618832018964,7210709602464435813,5097872541297938756,13165904949649585172,12698808474339359415,14276057537365390410,7124426829077038176,8103347981476198211,10923897307192255199,858793258074019614,796713541702511495,5150630916565725367,3310392020753702983,7490023970559942582,1011453897201939433,9131180163200664747,7780043493211398879,7124666220722446215,13478071965944596351,7744901692256422667,265931473070328955,13740838377186440112,19264424861807646]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w29,w4,w560,w2,w32,w241],[w299,w29,w4,w2,w13,w32,w241],[w4,w2,w13,w32,w230,w241],[w292,w29,w4,w2,w13,w32,w241],[w4,w2,w13,w216,w32,w230],[w4,w2,w13,w32,w230],[w29,w4,w2,w13,w216,w32,w287],[w292,w29,w4,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 335 [1202769928837479947,12686606195819940718,7762948719837581792,509948755100531579,9635516527584754544,1566989774060286222,16794742640036902718,1842357719599226369,1982060889438547998,16221404083332517400,491137648739163659,7744919686831717246,9289519666029637857,1767399968919781601,10884663838408530779,16184191096192930094,1274830191769362065,16221432723689103105,491137554836430341,2205849982296136526,7124585487714390496,16196683621219561750,104391048893509105,16077288935544512286,1274942068895516368,1563054415895070833,9332269411041218908,8160877535917649399,5548558895665874817,9314585415779725389,15399169422781049729,6579038951461163236,16104418027734622555,118980450]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w172,w3,w4,w128,w232,w32,w241],[w172,w3,w4,w2,w232,w216,w32],[w3,w4,w635,w2,w13,w32,w241],[w636,w3,w4,w2,w13,w32,w241],[w3,w4,w421,w128,w13,w32,w241],[w211,w3,w4,w421,w13,w32,w241],[w3,w4,w421,w2,w13,w216,w32],[w410,w3,w4,w421,w2,w13,w32],[w3,w4,w2,w422,w13,w32,w241],[w423,w3,w4,w128,w13,w32,w241],[w423,w3,w4,w2,w13,w216,w32],[w464,w3,w4,w2,w232,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 492 [4917380418867250176,12948068023769239051,307215503648571571,13150757482043558288,7210622741045841509,8277413878221508932,16459450177638634563,899748629567010400,1061475400745782396,8392244315594278044,8974702624790461252,5420991770778110779,6981718945360983196,8134757985588561014,14368187356593309252,4255491783639974089,5380051925495122756,17818289014451223355,4268079886088034093,16190691349283697675,13309457087186367552,1035933859935898280,14751049194170947140,9286455696499723444,1261540658628464948,7440246632293987500,432563548702225115,4957536081148788966,9359759355848745022,16432433324448484164,8974597139330736304,13311130597998754828,4878441424497129651,16114130420558416715,13309345557169588082,837864024494001064,5425495303543589932,12728866106020701354,1239615858850186444,2051158683985425475,4690906789359938139,9740710541738972230,8911351582302093636,7980013174158736187,5314466657155171852,239551607]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w637,w3,w4,w2,w13,w32,w241],[w3,w4,w128,w2,w13,w232,w216],[w3,w4,w561,w2,w232,w32,w241],[w3,w4,w638,w2,w13,w32,w241],[w639,w3,w4,w2,w13,w32,w241],[w4,w2,w13,w232,w32,w219],[w640,w3,w4,w2,w13,w32,w241],[w314,w322,w4,w2,w13,w32],[w172,w314,w64,w4,w2,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 411 [12361391949456565947,13009557075519114380,13669352356709092283,897420729404933693,17798242496126403703,14649278203790164091,12970380759998974796,16089185446947737530,17628291201109771122,812691323755136813,13236273592179342091,792647227965128903,8121314759392080820,13478071965944422628,14395975840107127819,5421080006577910856,13669349252135631803,9861551075955356733,4313097678164360411,13670741714966600507,9809148413105355581,4049335381270901427,16826276546274562606,3310956709121957381,10893630123591725383,8277536048089693168,17396858297123286524,16283311313795544877,13477533016582721968,12768686311619738504,15842402524149715891,3114382154137306451,2513997199343554859,10727607718272275425,137662055565549870,13527509283167658270,795823747994681355,6031358659033828096,16597184145125324382,7419130116433140864,9828605006874951179,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w314,w64,w4,w128,w2,w13,w241],[w211,w314,w64,w4,w2,w13,w241],[w314,w64,w4,w2,w13,w216,w241],[w314,w64,w4,w2,w13,w216],[w410,w314,w64,w4,w2,w13],[w154,w314,w64,w4,w2,w13,w241],[w626,w314,w64,w4,w2,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 384 [6395018451917114251,842367447719796838,8903622439521487630,585070459006719929,13211360044346398304,13454063397888229054,9430362476596213866,10932410033084542982,16936737136530098944,792739883859359499,9692556422522954976,13796310539679730571,13478061888343795545,10882420644537679536,2204433778724141854,12353579107571235307,8473573239748392875,626153309252320948,17358685921630873961,15997932526086105133,7566317756718056991,13543590113503568996,12861916426393838711,16969196060284945022,12721261765565238967,3359368793161296136,12746707047232708246,12325925127231946602,3312022654044604633,16169776440990939112,16816455025950589106,13452413575053227649,3311846732088785002,12731686572535057256,16936658508849024592,16143997704666613515,37861548525480292]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w314,w322,w64,w4,w2,w13,w241],[w314,w322,w64,w4,w2,w13],[w426,w314,w64,w4,w2,w13],[w172,w314,w64,w4,w2,w241],[w314,w64,w4,w375,w2,w13,w241],[w378,w314,w64,w4,w2,w13,w241],[w314,w4,w128,w2,w13,w32,w313],[w211,w314,w4,w2,w13,w32,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 400 [42221631970891607,15668277887808271975,1033420614637652856,16955501398186975095,12355759629233750735,17358693667072698283,2189287532100274477,8472079240117678560,8603977085812642527,7127366478502694335,7978569703073735145,12819780902415462070,202502238075677582,3359368793161296190,6608394004178804374,827270396971584267,16194575582999415675,16072051597823376976,9829549150367166610,2357667438570627254,9765340529052029938,15597143569728581813,6662929993694934960,16192823363690950327,15370995254433857202,12747351543925178559,17801337696937365712,8120190032337636331,10284099248680349560,10283947203523295211,7329940423346378390,15760764262540254726,51322316710832056,12731922878152043435,792854733733781738,8907437126106277131,17729280097798588795,10844877568785246509,12733516275420890635,27929349632]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w314,w4,w2,w13,w433,w32],[w314,w4,w2,w461,w13,w32,w241],[w314,w586,w4,w2,w13,w32,w241],[w314,w641,w4,w2,w32,w241],[w314,w462,w642,w2,w13,w32],[w314,w462,w4,w2,w461,w13,w32],[w314,w462,w586,w4,w2,w13,w32],[w314,w462,w641,w4,w2,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 318 [13118546872461551977,16203773983421882465,17955282950989930649,2165267007513076447,15403912035223762550,16937493618352115890,12760868969338220721,1202708539812997918,12689505439135806385,13479469104575328256,15480478500623659745,1015200765690579842,16216260973234830139,12787757929906027440,16553919118419111440,6141594536083591215,16279124100551630427,15055165017855762100,8897308627298058456,16937452215106855182,8761504717383717857,12886423276733995409,2215402752027874000,13741022452445678398,13204017205797246384,793375564922705168,7879983051740089088,16216070348130531373,6128854661583658674,6301065136160378545,16960027218763168606,137182061782808033]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w314,w643,w4,w2,w13,w32],[w314,w462,w4,w128,w2,w13,w32],[w211,w314,w462,w4,w2,w13,w32],[w172,w314,w3,w4,w128,w32,w241],[w172,w314,w3,w4,w2,w216,w32],[w311,w3,w4,w128,w2,w13,w32,w241],[w311,w3,w4,w2,w13,w32,w241],[w314,w4,w128,w2,w238,w13,w32,w241],[w314,w4,w2,w238,w13,w32,w241],[w464,w314,w3,w4,w128,w2,w32,w241],[w464,w314,w3,w4,w2,w32,w241],[w314,w3,w4,w128,w2,w13,w216,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 431 [16149452968929490923,509447162353622676,8149015044310624513,10378093877556573664,24470930481867543,10915418465074124729,796582361901127424,8897864969175323915,13360667215621304329,8750495068310798432,12685248171549395723,6225171743955484848,17730121264090243253,15712484882912906086,7179546524883028872,16088152022079037454,16611074536238384290,16086406669221736325,11736254876041147266,5533631355426829958,12351885563890545845,7690075442613981099,10127576283669315791,11736252584767687548,4448909143956999017,7250529776251658486,2192007132997009214,1006913411858439851,13415642750946167237,16617190358076223664,9664165931598985666,7765628485765790571,6970177702595237499,16099703324460911366,12748476711015005858,18027329342266061056,16617169073356190431,16130220365856860848,13162820614856860082,16408783944966344187,8587917840249437873,13139302429823332582,2784575553320695402,18027328834374595242,8118590635301200043,117307249257227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w314,w3,w4,w128,w2,w13,w216],[w435,w3,w4,w2,w13,w32,w241],[w314,w471,w4,w2,w13,w32,w241],[w314,w3,w4,w561,w2,w32,w241],[w314,w4,w2,w577,w13,w32,w241],[w436,w3,w4,w2,w13,w32,w241],[w314,w509,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 426 [14649167889903171076,7668058716506027771,17942380166602948622,11736099158128385549,293542851265637884,1012486240451112718,10767948399549292036,3311834580036182031,4192277885394951963,15887342649291944671,16767100959238945803,15795966173787501920,3317898580001338331,16105072940686565558,9286625318925286802,13020951313436599942,11664433762110925155,12817450177022899898,13474879695672631483,9361120004282518286,7223783045256634550,5457038640228536076,13887589311916477371,7052843427686297781,8897717634585196555,7497345400231886984,6565982130645677494,12817591098438855452,12903155028458158899,1259718561169639350,12732164242690597211,4256950250693463568,1661283917138165873,14251860681643071246,13191243264450611400,16094470053142165688,8577968654516271794,12817626267879803659,12770883730731896336,12881075324564255923,13165010382782248116,12734973267084896176,798176426121542576,1563277999058130688,8147206411158389083,29409]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w314,w3,w4,w560,w2,w32,w241],[w357,w3,w4,w2,w13,w32,w241],[w314,w4,w2,w13,w32,w219,w241],[w292,w314,w3,w4,w2,w13,w32,w241],[w317,w314,w3,w4,w2,w32,w241],[w357,w3,w4,w2,w13,w216,w32],[w314,w4,w2,w13,w216,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 416 [3183020381416676113,800432077072478507,806447189278280523,12806930411943582475,795860867518413595,801103861466131447,14395692101691718400,14174158194960023992,13153848529058992569,12805341619797302717,16653773071108235749,1972033140379350882,17428700290656989665,4259863957392615531,3679917422555632563,13093854973893742225,194463481508829110,1004596320611840735,14640622946270371630,13476143628849885919,12889322889969077168,12889114787073166267,17562825235582811070,14042128812824595501,12391513787000616369,13480134306912817375,799302601185223099,17751857207620942651,6585866938100403997,16096779182850360031,1838277297015583010,2225023673820045078,5484061409427526001,12781527852027530060,6564941374355454141,7125048850652132894,12118614176480235953,8133909614091678177,10335464135723235675,3538446539761451112,16794824739187138051,1827154398256619285,5489311539126444767,17973685990233681393,14041992838458061357,5315056303409790999,441121926000152897]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w314,w4,w2,w13,w32,w219],[w314,w3,w4,w2,w13,w216,w32,w287],[w292,w314,w3,w4,w2,w13,w216,w32],[w317,w314,w3,w4,w2,w216,w32],[w314,w479,w4,w2,w13,w32],[w563,w314,w2,w13,w32,w241,w268],[w290,w563,w314,w2,w13,w32,w241],[w405,w16,w4,w2,w13,w32,w241],[w16,w314,w18,w4,w2,w32,w241],[w564,w16,w314,w4,w2,w13,w32,w241],[w564,w314,w4,w2,w13,w32,w241],[w314,w631,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 440 [8066474036399634793,13119321675569663758,2202788114734159457,3310673908689658079,14042166661033942956,16168311804248071693,14041972099790258867,16120060581043464879,17314078956695029026,12889047442463256726,7411800321618161141,3615815262370255583,15860317854895365952,18050954365244407407,13544317231542657581,5363434832437983,4899991717862768865,7329453457805014619,7809067918143184731,2168416009006293727,16073866236997694583,15846884472749232850,14324145881637186423,16969196062109722262,521863316671217335,6773949430609048297,1075053387262418011,6642014896107776859,6582946355871570779,16551526557124743391,15352193704483206835,12736981486017896237,15371584554094998229,17983671242769622450,2187462283157673229,7866993996909468525,6599196193436143195,818735206777117485,9823945425720511317,1031527299888470027,7398620275498966203,6150892613792819453,13631824375531144459,3311990513301905160,17090591823437362909,13167030969887536811,12784226286372042342,7398114473588170430,7744919685268791307,12784230857754497029,7690659487809937086,6728462]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w565,w16,w314,w4,w2,w13,w32,w241],[w16,w314,w4,w128,w2,w13,w32,w241],[w16,w314,w4,w375,w2,w13,w32,w241],[w16,w314,w4,w2,w13,w216,w32,w241],[w16,w314,w4,w2,w13,w216,w32],[w410,w16,w314,w4,w2,w13,w32],[w405,w314,w4,w2,w291,w32,w241],[w644,w314,w4,w2,w13,w32,w241],[w405,w314,w4,w2,w294,w13,w32,w241],[w314,w4,w2,w294,w13,w32,w241],[w405,w314,w4,w128,w2,w13,w32,w241],[w405,w314,w4,w13,w32,w241,w268],[w290,w405,w314,w4,w13,w32,w241],[w405,w314,w4,w2,w13,w216,w32,w241],[w405,w314,w4,w2,w13,w216,w32],[w410,w405,w314,w4,w2,w13,w32],[w569,w645,w314,w4,w2,w32,w241],[w314,w4,w2,w646,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 488 [17437243061482748139,16116976474502135085,16108763425485574370,17356617926021812706,3314598234203154519,17671612503838888238,6786361520406089261,10439175585864257759,17754801158643068414,9092188411962768685,17874538843824775903,16077404074171342381,17339104573284313826,7358369409626263085,16969201558057050847,7330054479702199799,17339103886929462918,13886017320014773805,17345063913428205749,16504379270761221933,16072925650211459248,13166194031007072754,1206596779054686432,9275311182409239398,13884792208353191558,794325571934746837,12352102379433977355,13043841266308512619,12733430122816385200,16117090102457133840,3312632569075229682,4588335738779405135,1535974910480527550,13065147718324044501,12747629356164434640,795829104037036208,1925419626087764696,9426837353734001361,17500736911507119902,16091831694946996406,17938645506479400946,15195011686000320301,7057949196759423849,7043398898070527823,7202064370193337862,7408190437617118710,18370992116542075615,17440887011278637,11050540908695513960,9288111695147329115,8070733016543966438,9703967939718628695,6076782448945272150,5967466137480833806,8893301992211920139,12948096368028777323,508366972051785491]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w314,w640,w4,w2,w13,w32,w241],[w172,w314,w4,w20,w2,w32,w241],[w314,w4,w351,w20,w2,w13,w32,w241],[w314,w4,w351,w2,w13,w32,w241],[w634,w314,w4,w2,w13,w32,w241],[w314,w4,w20,w128,w2,w13,w32,w241],[w314,w4,w20,w128,w13,w32,w241],[w211,w314,w4,w20,w13,w32,w241],[w314,w4,w20,w2,w13,w216,w32],[w410,w314,w4,w20,w2,w13,w32],[w647,w314,w4,w2,w13,w32,w241],[w172,w314,w4,w2,w342,w13,w32,w241],[w314,w4,w2,w342,w13,w32,w241],[w172,w314,w4,w128,w2,w13,w32,w241],[w172,w314,w4,w128,w13,w32,w241],[w172,w211,w314,w4,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 498 [7716933549467817451,509948755100531579,16238673302280918384,7740374336458790771,6246695247707585339,12470535473010751534,279083198309457800,16086925987261788035,7761597054793367811,12738070608638030862,5382998679143860150,8143598025439909037,8897823548873393991,12485020178666503019,16457312339237792532,5148931233619067072,4252440848361604878,4756891098443659984,5067957371297587117,12698747632093498539,13004052665710165491,16101622623462142179,5391850765731251715,12738165742034619511,6946339824835428416,1461800252537572960,4612844990391776321,17604639049006702366,9131025434205773885,12974413543646183694,2179746927439600533,8897823599255139400,1206596641638532203,796135358883477004,4271301150210541383,17799315597066891444,7208862233760923709,13164240203217876660,4877463270967742023,16939176483852941067,16469731969552237035,279006642865354176,16087984457108206658,4662727600748118531,4270462140097498283,4465115682215037755,792698421444822192,1025489553127571524,1027020877888490251,18371985607]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w172,w314,w4,w2,w538,w32,w241],[w172,w314,w4,w2,w13,w216,w32],[w410,w172,w314,w4,w2,w13,w32],[w311,w314,w4,w128,w2,w13,w32,w241],[w311,w314,w4,w2,w13,w32,w241],[w464,w314,w4,w2,w13,w32,w241],[w211,w314,w4,w128,w2,w13,w241],[w314,w4,w128,w2,w13,w216,w241],[w314,w4,w128,w2,w13,w216],[w435,w314,w4,w2,w13,w32,w241],[w314,w4,w561,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 455 [16072788772578355968,6248593866509795587,13219160089672726350,13372794781345203123,16160074434969728069,16599019447373544944,2180590901179715905,1029921197338648337,4702294484580570177,308571734680494086,891229002338274368,12375959926992733785,279222137464807270,17849655108625722046,456376951997460541,3353707865521648,4464772635031235350,12350747518870675217,7762992885149857310,7744919960633961228,1457824070497448880,896467144970202091,19264424972125151,27221502034903227,841329291058588508,463273585087145995,13972325121926762096,13123342735672133520,18355183479516000446,825025007128209249,1041490926245739191,14835103020797181956,7053445630019988144,4464880189675875830,10432413980559662913,905444530978676959,927193937607717065,12745345339773292025,7060150115435721802,4464270113076428279,4465059406123622304,17615725755026890625,12731874888637722941,816855802801797046,13899831104294094350,795836071258701301,7387780991964053734,12973576105112593932,1431934418288031670,4270550694688918654,16462639340634969147,17520]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w648,w314,w4,w2,w13,w32,w241],[w649,w314,w4,w2,w32,w241],[w436,w314,w4,w2,w13,w32,w241],[w314,w4,w560,w2,w32,w241],[w314,w4,w2,w13,w514,w32,w241],[w299,w314,w4,w2,w13,w32,w241],[w357,w314,w4,w2,w13,w32,w241],[w357,w4,w2,w13,w32,w241],[w314,w4,w2,w13,w32,w287,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 367 [13238252469901548305,34255143440834230,6593003712085579031,6778453006760827676,13754480464575807000,6593003712085572371,4473734357011296744,13092212017471754727,817042382239807158,1536132123462776075,16194684635089558363,1233523922682972944,16716529537998590395,16226006610455780881,9083961708178510779,815944327869848667,1708755103916601525,8148051018040522558,6191166611256969984,12948096780439612205,4255368450147354387,16238673040289651515,13092271078532650867,7744919233753495222,16073978124004680415,6949070432945246755,6564941357846102357,16651610965076665055,4473570725148890641,1950588284114691511,16221503023892995697,1274819855472780723,15063146561474861038,13164327034527484767,4465049848121898679,1418933718064237361,12685239505824899387,71689049872]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w292,w314,w4,w2,w13,w32,w241],[w317,w314,w4,w2,w32,w241],[w4,w2,w13,w216,w32,w446],[w357,w314,w4,w2,w13,w216,w32],[w357,w4,w2,w13,w216,w32],[w314,w4,w2,w13,w216,w32,w287],[w292,w314,w4,w2,w13,w216,w32],[w314,w4,w2,w216,w32,w468]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 341 [8893257130863420127,66168282014641019,16094457753876094727,12792741782717592611,16250410161175139765,4703057752664772978,4463601254403226382,7634409951332358994,4912964359565702215,17153631637959074139,6583719383534748385,16241921658311556593,10237216446460714869,1233553165226410256,16094626409283653211,4466430497244707042,8172277262312529810,16094487772637017856,7016914351606950626,17416050818068410593,12804267790506086717,12819239127057818037,1275610639978336741,13231032440727664398,17234709400363613685,2584814514513841688,6562126580266753901,16081819200530748865,8652505011636346403,1662976286384930327,8075499712435594207,12768795000090521712,16302451500747438485,13186663275007643121,18387632004471668213,2584870566283501901,8620239295266812190,16221514740702867681,9098363192715128385,1459569022979752417,740]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w317,w314,w4,w2,w216,w32],[w4,w2,w577,w13,w63,w241],[w509,w4,w2,w13,w63,w241],[w3,w4,w560,w2,w63,w241],[w4,w2,w13,w513,w63,w241],[w299,w3,w4,w2,w13,w63,w241],[w429,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 287 [12773353016951574545,7990194271703396837,8378681119689671647,17371989349115174491,8380094857022140989,8867195188080767255,16317361375073122232,16288236408796810119,3150371447638991029,12733848441726034619,12878935619584712887,2894042020734153184,12745381077478935326,2441152681298050553,16293473090048156171,16509803746912493751,12747922232823101875,9995830898465275431,5966795490540254690,16309147628076351013,3222246079638047667,2905538139507744434,11212664815102743822,2814357302258726792,13513256557559555954,1419673142242872444,9224458197579380914,1237130044343683115,36161529712947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w322,w3,w4,w128,w2,w13,w241],[w322,w4,w2,w13,w32,w219],[w322,w3,w4,w2,w323,w13,w32],[w322,w429,w3,w4,w2,w13,w32],[w322,w643,w3,w4,w2,w13],[w322,w3,w4,w20,w2,w13,w32],[w172,w322,w3,w4,w2,w13,w32],[w322,w3,w4,w128,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 362 [5413905417918816002,11077088297119253006,3364908768935580206,16800522432841679479,16389511573749823798,3463517775123922416,2202788114650272224,4463595120593082667,16221415225249438627,3737850298217995779,2527508418360257335,16336844035384181432,4463772100105677712,2365302341070037699,1024625949393039872,13371944089667374648,15132130942327329586,3110664772108210868,2518424730034106849,16806878432201814496,16797547129938832161,1374094823427008786,1229025715285343763,31949478197537639,1458593451929505303,3141589521451258743,2611515491838531601,1253790044982038369,4890759722276316950,12850162719366514547,3737850163764608511,8246921315252166444,16813329293369171936,12355620140294427891,4465449959360054239,52]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w650,w3,w4,w2,w13,w32,w241],[w64,w3,w4,w351,w20,w2,w13,w241],[w64,w3,w4,w351,w2,w13,w241],[w634,w64,w3,w4,w2,w13,w241],[w64,w3,w4,w20,w128,w2,w13,w241],[w64,w3,w4,w20,w128,w13,w241],[w211,w64,w3,w4,w20,w13,w241],[w64,w3,w4,w20,w2,w13,w216,w241],[w64,w3,w4,w20,w2,w13,w216],[w410,w64,w3,w4,w20,w2,w13],[w321,w3,w4,w2,w13,w32,w241],[w64,w3,w4,w2,w342,w13,w241],[w172,w64,w3,w4,w128,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 471 [12683183048595326524,13669378990479226035,16590201514162120253,6648507067119592384,7761466136427006861,17565933135935555259,12954530334010729533,4882964569849580727,14284358289577894852,17743262694815544931,14662449126787413053,12829501392802068661,7053704533205331646,17312926907021639740,17679083431438091325,7352918453512787005,461444430968539915,12370049423334419296,9802941456031516774,819902214813955414,9607375032871542539,792645678001046539,7530212883538423990,10186116804278639304,12892656892831989714,16446571531897945584,16596096656924345924,18393790762109134498,7371490220789073213,17389487942728800271,16083829780732060989,17759407904548414547,4938248337401210173,14750104643067840006,14430771824304639156,14394560939989385395,12733430122640259847,2164930564088126256,9288252984155029734,13020683620932080607,7761022378103779508,13477878911878428430,6980785822779784203,4380730699692051211,817602943261244363,2162550166287780712,813756544549522244,12745388582426867275,821614659664952826,38374641159068683]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w172,w64,w3,w4,w2,w13,w216],[w64,w4,w128,w2,w238,w13,w241],[w64,w4,w2,w238,w13,w241],[w464,w64,w3,w4,w2,w13,w241],[w64,w3,w4,w385,w2,w13,w241],[w358,w64,w3,w4,w2,w13,w241],[w64,w471,w4,w2,w13,w241],[w64,w3,w4,w561,w2,w13,w241],[w64,w4,w2,w577,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 402 [459496070980886630,4463744825355422923,1037537515395098789,6043658638698900074,5241592870892551675,628449926249838662,12322404452857032336,9816909743344453785,12370047032779014204,17719832784644127200,17573213277912013057,16072046044025685053,4463264903306381651,13764757439743516645,3211045826498008,12374638292684748299,10073280762632457163,7224596147447040853,16085798070310330238,13478753466406692163,2935110591312989106,12864377008824607711,8770686275431376828,8488377763660002,2371060316921969419,2934291010736081867,8770904182492368466,2486517519867294343,16790261674057183239,16192273405319003649,16072107227316432529,4929304190857034307,795935415271294470,819855805399174075,13080817799578503947,805791055244646584,12286586940638652430,13191457496073669432,2493720657245905696,12864376345360605851,8487278306076856]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w64,w3,w4,w375,w2,w13,w216],[w571,w3,w4,w2,w13,w32,w241],[w64,w3,w4,w560,w2,w32,w241],[w64,w3,w4,w618,w2,w13,w241],[w378,w64,w3,w4,w2,w13,w216],[w64,w4,w2,w13,w651,w241],[w64,w3,w4,w2,w303,w13,w241],[w289,w3,w4,w2,w13,w32,w241],[w301,w64,w3,w4,w2,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 439 [13669137396225147106,9759865552236154302,13025057507643899378,8377516702889102380,2170930781278341922,13190407449339530364,15842411914715689907,11178128553188319411,2819828557530671543,12881071953493245426,2355581293266669938,11203182232028787235,802216268536126242,13495928763588851170,3148210424578722635,13596942803613694734,2932092514808085687,13308852741705534219,12830194755523251752,14178117788517154303,2820452034976402212,13744337935495391410,12836494648020540301,16173033321788513145,4490626756108093629,137111582031267305,2586287873729429643,13518511044345705147,7454226129652801318,13239653591576722610,2576734353026507385,10127606148629587058,4268246536188304508,13672285096472886491,2853916990722513763,2838357579491910594,2742177267440137058,2356012399715929019,10055175352005397483,7456191001991279685,1163567778920882]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w64,w3,w4,w2,w302,w13,w216],[w64,w4,w2,w13,w216,w219,w241],[w64,w4,w2,w13,w219,w241],[w292,w64,w3,w4,w2,w13,w216,w241],[w292,w64,w3,w4,w2,w13,w241],[w317,w64,w3,w4,w2,w13,w241],[w64,w4,w2,w13,w216,w219],[w64,w4,w2,w13,w219],[w64,w3,w4,w385,w2,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 413 [8520232564725046596,8216265251162413856,12847867186122715751,2894328081472506924,14205008881158270642,16180061867877744131,11038589037365435170,14105874057725602203,13474813457671352867,12684590525088397792,1093970152352942862,16112167933321371283,2890054647933270851,16135180365604217823,16115636436448783056,9673154179372907363,13105583411051804395,16878519348863109901,1058875992885395888,13238257144119934640,13574939261282415148,4333179221893122952,12617694770085397720,2919050831142097393,13792128430020165867,13238251372006833081,5238292244980841980,8135321049491879765,4890678807241815911,1359856199757441918,121606750001159688,1094649489394952587,17834047676934471315,7196501336537609533,16070881909017539006,4463673327679025523,8349500292290012983,551741470540250613,3527982279557710334,4466537149399121401,8349558526585331575,1019721434592132602,15168733566447288352,2315086869534935484,5533554870712454519,1019954594751231170,3347264311536140877,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w64,w3,w4,w2,w13,w216,w287],[w292,w64,w3,w4,w2,w13,w216],[w386,w64,w3,w4,w2,w13,w216],[w64,w3,w4,w2,w303,w13,w216],[w317,w64,w3,w4,w2,w13,w216],[w64,w479,w4,w2,w13],[w154,w64,w4,w2,w238,w13,w241],[w154,w64,w572,w3,w2,w13,w241],[w564,w64,w3,w4,w2,w13,w241],[w64,w3,w441,w4,w2,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 463 [12150967504884792098,17503248810950981883,9259551356336846919,6643642618987475384,4464418207531648591,16072829093773740085,5206587638156230515,1130415329909647437,17450521413494525261,12837654240717710653,1967418808971688655,4463547561599192488,10516379135843834870,15365706144720550175,7196746848177891458,3220076085129478659,5062653103727316556,2892023573768298354,11178505187730356664,12990389591417301431,2452038332193047151,145667557398525478,5533554187812628338,1019954594751231170,5125931171333029368,7453465561162588686,5509253355077796575,16438834022284512076,8536404275938880177,17575094402306376415,163298402845021501,16946679171012225502,8526403841989488274,16141456576347114375,272612684122540210,4464122764854299406,619715025383784568,10793644738193570480,881747860813282062,14044927595948780300,13529351595681368469,4371776539781404810,12955930630664996366,12854335931770192103,7366870721444064958,13167236347359965195,7963172550282816363,13238254927987129014,7363032114184344844,15941683209161358396,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w573,w64,w3,w4,w2,w13,w241],[w64,w3,w652,w4,w2,w13,w241],[w154,w322,w3,w4,w2,w13,w241],[w154,w322,w3,w4,w2,w13],[w154,w64,w3,w251,w2,w13,w241],[w154,w64,w3,w4,w20,w2,w13,w241],[w154,w64,w3,w4,w20,w13,w241],[w172,w154,w64,w3,w4,w13,w241],[w64,w3,w4,w2,w553,w13,w241],[w626,w64,w3,w251,w2,w13,w241],[w626,w64,w3,w4,w20,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 438 [1043476879062827650,9812823884786613426,279929233468848027,8618626053918171147,2363205771672603432,2578065480182931979,13196252668002793906,272753378800484016,14109424384039686064,13898311020437495555,10965872231462948355,13814377192962123947,10410138642062770943,12350835065817915182,13583946292169031152,4467152876573286287,16846839072011254776,16075948454081805810,12364003391893299859,14164911254439395833,15687820264081243083,10790881701087786710,13972810270938888889,9529048066417215627,13882413973930151260,12325801433200898227,6940135724026183158,13117490792753572693,9817389798986956282,801084430289996555,14507184065897958278,10655382626938215093,12731837634710648419,12818940012387665504,12734966691490672816,1814376765081529850,17752199945073134347,1011908062596192573,10792985272395018424,11082053274017397084,15687607464709121382,2204088249441957318,13117766752995674300,830164314319876272,6967069382516146358,9694010342075927307]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w575,w64,w3,w4,w2,w13,w241],[w322,w64,w4,w2,w13,w219,w241],[w322,w64,w427,w3,w2,w13,w241],[w322,w64,w429,w3,w4,w2,w13,w241],[w64,w429,w3,w4,w2,w13,w241],[w64,w428,w3,w4,w2,w13,w241],[w322,w64,w3,w251,w2,w13,w241],[w322,w64,w3,w4,w20,w2,w13,w241],[w322,w64,w3,w4,w375,w2,w13],[w378,w322,w64,w3,w4,w2,w13],[w322,w64,w3,w4,w2,w302,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 470 [1043476896242688610,8244188702657264818,2484212826964910818,17952168260210422332,32214012400927280,17450887865323020427,10529022001265290509,2440994370613396418,13843487121759252713,4332066058535517682,10924341373890929385,2842373638506583886,2923926401110499083,2454108512372657842,13512162534799356139,16078637350884457352,795871292257819283,17359170041025134669,10655385403971067793,8512382398705992333,8915367388535043943,4466646930129931211,33028239031733161,17503067959264180070,13374326891045447997,17959785465153523609,16112573916056886171,11149139068298312851,4510107211524971310,12365648638111357851,14646796271958596523,16072125778736523477,16944910964738710931,7196614676107145963,2355578327313419810,9267016603352965166,13342398957468385794,16288959269430014585,180155246493961729,2820074889987397922,14533756179448771186,8618498264069058085,9378856035087493019,15928709966259572770,11195977527004766246,8771087596218949728,3944917890]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w322,w64,w4,w2,w13,w219],[w322,w64,w427,w3,w2,w13],[w573,w322,w64,w3,w4,w2,w13],[w322,w64,w3,w4,w2,w323,w13],[w574,w322,w64,w3,w4,w2,w13],[w322,w64,w429,w3,w4,w2,w13],[w575,w322,w64,w3,w4,w2,w13],[w322,w64,w428,w3,w4,w2,w13],[w322,w64,w3,w251,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 422 [10566534816707972592,16089740735370175247,16103251547137189283,16102099821591996579,16113329177794316963,6817222639909604048,4465175698345862111,12961090613505417194,5421757480292793841,4465728679675903479,17451722515883944345,16821633431828065085,14536434031186689525,11003384315751680443,16102509683101851502,13492218039827835571,2820610974139083042,17874263157821483047,8772129027531131709,11808302587353528759,17881177141121135349,16130554627019164477,13298430270906707635,9231957577342922639,13374339560904718464,14114037359636111257,18424475146929823616,1049939887794555453,16100973889545030066,14533795761866941379,8618498264069058085,4464430229453965211,16970269811717775242,16139531093693632184,15334842475793481347,8413813868590635780,17839566463927336439,4465635055271223185,1890937959239376764,14533694968406728546,17736907247073568811,16317154650482711101,16674429974290526129,2876460920129970016,8603752300773553959,13590579760126654208,2483863579113789817,13564269772164986726,17994763403402534807,4466388597110184752,12961249486964562908,16823679761183013311,6944525376332340164,465947643464105115]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w322,w64,w3,w4,w20,w2,w13],[w172,w322,w64,w3,w4,w2,w13],[w426,w64,w3,w251,w2,w13],[w426,w64,w3,w4,w20,w2,w13],[w64,w3,w251,w375,w2,w13,w241],[w378,w64,w3,w251,w2,w13,w241],[w564,w64,w3,w4,w20,w2,w13,w241],[w650,w64,w3,w4,w2,w13,w241],[w64,w3,w4,w627,w20,w2,w13,w241],[w64,w3,w4,w627,w2,w13,w241],[w653,w64,w3,w4,w2,w13,w241],[w321,w64,w3,w4,w2,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 423 [9291018250347601768,14114051175999976415,14114113848160828916,4463511293304792955,11212189448328570409,14114044250488796777,59636858090840719,17764034737084149862,4467025220220676669,10655383091393984683,10909836410322124387,6123153995547345375,16583088160530841276,2214751562856668658,13138090177486282985,2188855033773747086,9360340166284042336,3430505660777464294,4465796422521529076,12839612572333996829,11226237794642410681,13175766413743863707,11033426959154247001,11212779429016927147,14536701203115594719,4412955455225706933,13098571862817844891,6633409789548001721,6957318447524453275,16096927455166235615,13042526464996325187,7189542620545200128,14217087715888741550,63891695304882389,15266966048042655804,2863359757915990965,9287119211643194235,2935005553902494322,2723493741862243259,2355578683832738315,3006041874400774190,4326564129388633640,13900278665772785419,16944231061771828403,1036022209053418219,12733380438556229112,2159576672]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w64,w4,w2,w577,w13,w241],[w571,w64,w3,w4,w2,w13,w241],[w64,w3,w4,w560,w2,w13,w241],[w64,w3,w4,w560,w2,w241],[w378,w64,w3,w4,w2,w302,w13],[w289,w64,w3,w4,w2,w13,w241],[w299,w64,w3,w4,w2,w13,w241],[w3,w4,w351,w2,w13,w32,w313],[w634,w3,w4,w2,w13,w32,w313],[w3,w4,w20,w128,w13,w32,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 456 [2486181301235506331,16943719889939171467,11207378649734558443,16094910081503566728,858792807436591600,17879552963329618104,12835468612008897853,12739411742568623806,577300415544819888,738013073994620448,6677443017249262376,13990675788022005992,12734055693613336323,13744833096328461232,13221384863631585456,14365527833183222199,12850192664033449845,6655364903159886560,9809368527884770715,2159953256802672818,11178462821422315265,802334671012792760,16514332470214273038,8253331051966190112,2486593491511814583,12955932227810812651,6263100718207332528,11808192920440602720,4352409143112262241,13599666409931015110,13285255369110370231,16765649971526152368,9996511989768030899,14320152175135853240,8583416372389559795,15259277129610942326,4351540964989757363,7191041769796907974,13237165329037775839,4351543769087103959,8537768756309187547,18070130891503683175,12442451156710894909,12394023431661005414,4466099815507645966,26301]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w211,w3,w4,w20,w13,w32,w313],[w3,w4,w20,w2,w13,w433,w32],[w3,w4,w2,w342,w13,w32,w313],[w172,w3,w4,w128,w13,w32,w313],[w172,w3,w4,w2,w13,w433,w32],[w4,w128,w2,w238,w13,w32,w313],[w4,w2,w238,w13,w32,w313],[w464,w3,w4,w2,w13,w32,w313],[w3,w4,w128,w2,w13,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 423 [7662154494808813754,824358890170420138,7668117245634832910,7024559629634242054,9292727872433411703,8048409446116195119,15267164520074159616,15266937118088194766,4464123568010082991,8121691123019922190,8871100870635336527,765860179240369213,15842272220340200709,8791213519492746858,16420030843229700202,2062895706110353586,16115602012130887339,15476272470411617251,1011814280160743075,5710118345649676138,17420422981310952691,16098765846090934928,11074900977141064675,7191036807966535951,17038290066651830,13453311744254454700,16419908746711076362,16839514926356533253,16117325377007328769,3315462822806207187,16092189091802839051,17934423772417095395,17343567823890331949,12330296484678676306,13527514621341075078,15265720301223111350,13858987653337888691,16621620586264660579,16621726554832463732,16167427842836949680,10511632362776374780,1107484252063338270,13816967474516648083,18044442930911566765,16117431155493125693,458336479971]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w471,w4,w2,w13,w32,w313],[w3,w4,w561,w2,w13,w32,w313],[w4,w2,w13,w651,w32,w313],[w3,w4,w493,w2,w13,w433,w32],[w3,w4,w2,w13,w433,w32,w459],[w562,w3,w4,w2,w13,w433,w32],[w654,w3,w4,w2,w13,w433,w32],[w3,w4,w2,w580,w13,w433,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 396 [978089457942921705,16081953147861011376,18057779267774618016,2162829660670053693,13478071965943988714,16194261324439206667,15712508728803778400,13964307166601140147,15827338398474984097,16509803066835397339,2186845196059156115,17565109268655243751,842419620016086285,16154666799986069691,856774626700483795,135103374611390715,13169599463446003643,13455267823202064079,18104095257174061295,2065653576087954399,12747468550459023240,3178675044839196801,7799509139664350236,16919529018635441119,16014221839978856368,13410499759322685211,122951831443790765,8582730571370490941,774860869798454239,1948420318523669936,17013222035085282590,18108479316388941339,13459820987489778602,14990830541455624879,7430565292873247907,18427317498339634090,16771967655921327217,12880790546841898928,12298199919240323791,7063617787012014182,14111597768628763406,13143416655463239606,13683025988145881327,1287870852217139135,29989254773]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w579,w3,w4,w2,w13,w433,w32],[w3,w251,w2,w461,w13,w32,w241],[w3,w4,w20,w461,w13,w32,w241],[w3,w4,w128,w461,w13,w32,w241],[w3,w4,w375,w461,w13,w32],[w3,w4,w2,w655,w13,w32,w241],[w3,w4,w2,w320,w13,w32,w241],[w3,w4,w2,w320,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 391 [13564185676557807623,12369729277152504684,12343924231580907259,16117163769829160731,7457880356375195603,14390622325861427982,1013808861185230774,12766345381017299755,1351327469910497810,13039011203720131505,7816976898906174156,12817448708844776492,14033464519161876660,1689101308614779154,17819419068391438899,2165004233421315901,1021206789244783360,13219386700445985947,13309461497835103412,16078591881826056372,3522572140105836275,12889933330060075939,4472607357635109680,2513873784431489506,12732996319428312651,16258188929343926459,5420959668250396608,10055254720660785979,12731880716235430743,802216262254702779,8978907223577885738,1020676790834469772,4284300621433752459,989343861823551291,1020051980307034663,16108825141890124586,3179060898139087266,5709986820984659742,17502310598944366124,17486201079896694589,16910803235943128893,32]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w3,w4,w2,w461,w302,w13,w32],[w3,w4,w2,w461,w13,w216,w32],[w585,w3,w4,w2,w13,w32,w241],[w656,w3,w4,w2,w13,w32,w241],[w586,w3,w251,w2,w13,w32,w241],[w586,w3,w4,w20,w13,w32,w241],[w586,w3,w4,w128,w13,w32,w241],[w586,w3,w4,w2,w13,w216,w32],[w643,w3,w4,w2,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 432 [1026466387733392363,1383382625740042769,4267779818297896497,12840099172671498811,16938560525366436542,14639987094093512179,2176016159714626380,2481270032041042705,4463806352451638337,13484642774895725439,12933366764917222379,15805254848307999667,1074986681916896731,8581642199653881265,16999887836668170731,4087214009354058939,16995177768791815095,11182084598415667419,8929281464290734631,16247909021417958508,13383840332124316593,8869495068914465980,7897925533204966779,13381005017954300269,1025477703209409561,9301253432469568275,16238673042317871195,3460750313830969761,12734081376168644235,11180329524851868196,2896554424595606940,990141156912132643,12687837740919442635,10027474245996514878,4517425705620779659,1237130811551970271,3311235514805457203,12834855258554368562,626153240481832494,16794742275527541230,25285237045]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w462,w3,w4,w128,w2,w13,w216],[w462,w4,w2,w577,w13,w32],[w462,w509,w4,w2,w13,w32],[w462,w4,w2,w13,w513,w32],[w299,w462,w3,w4,w2,w13,w32],[w462,w4,w2,w13,w32,w219],[w292,w462,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 315 [13268390810967722754,2481270064241410606,626247138147253752,10380783805760135307,2372746848698473371,12915685890571577975,2207294048705338941,3594187117067903457,2081554792939994547,11579003890509722083,1349569923239514298,16365537758775730750,2179097208795901527,3148282988868214315,1116898063920783886,2514657128754569867,15832558100883408158,3293641726741690291,3135119117484962304,10529944979298718088,17357927661571380062,3954179040258289469,10461458255204692448,17302294491391189022,9347238953564045117,16393118800762769888,15544090395167928320,4196704000635376435,9372422019981654542,9158339371]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w462,w657,w3,w2,w13,w32],[w658,w3,w4,w461,w13,w32],[w587,w3,w4,w2,w461,w13,w32],[w322,w3,w4,w2,w461,w13,w32],[w462,w3,w251,w2,w461,w13,w32],[w462,w3,w4,w20,w461,w13,w32],[w462,w3,w4,w128,w461,w13,w32],[w462,w3,w4,w2,w655,w13,w32],[w462,w3,w4,w2,w320,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 425 [15844203424377830161,12766317246923534000,2211512268120242613,16279363723085942078,1025188069518318449,3328492386314824747,13447942975001899698,1349569918150000144,16221438857215861310,16949365585344719665,12831070808758231827,13065541835266634430,17573022871574601518,3548470935447939899,2211525865600368306,3679883694042770209,16941998789829273617,12762095235821157874,11172891645773225650,6664039350711102300,4407683915932539665,13931069307701242667,1853681742566521269,799445090843765786,795748717338657249,13426663640889645915,2506852085908430704,351037169166988067,12732362997777871395,3059952340174226889,5859493246241124535,13524516053647798753,1707945851003908368,8072449493679952721,2314885440323105442,12818039752459465451,8120196495886561470,4430236342823887371,698666760760142747,12057677863987147523,467570]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w462,w3,w4,w2,w320,w13],[w462,w3,w4,w2,w629,w32],[w322,w586,w3,w4,w2,w13,w32],[w462,w585,w3,w4,w2,w13,w32],[w462,w656,w3,w4,w2,w13,w32],[w462,w586,w3,w251,w2,w13,w32],[w462,w586,w3,w4,w20,w13,w32],[w462,w586,w3,w4,w128,w13,w32],[w462,w640,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 411 [3368326117863399658,16992993928775674379,16946678181835751090,11736272926889872363,17993500958226292914,11201583531603812429,5786545744241187868,11760076718827348154,1020922020564582371,3101623500009089547,2171264014936517546,16424414530193011169,11036931523963052960,9265785040089899,3164659579090026162,1522903104088039723,13540949821788958997,5998086047974288363,12759241689071217461,1261093594688383774,12892433680633526040,16999887837206589998,6282525042781404603,8772645322275089269,1014067948186314766,15543829793751490908,1644065781334586035,15183562584897357023,1013559191122548438,16228775236658633627,9761645732658645105,797519057687513179,16072823167861335921,177664449740678916,15986010831993813120,3856015913399675318,9852506970318406453,1536065287067745723,12878079523621969922,2235922]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w462,w429,w3,w4,w2,w13,w32],[w322,w462,w3,w4,w128,w2,w13],[w643,w3,w4,w20,w2,w13,w32],[w462,w3,w4,w351,w20,w2,w13,w32],[w462,w3,w4,w351,w2,w13,w32],[w634,w462,w3,w4,w2,w13,w32],[w462,w3,w4,w20,w128,w2,w13,w32],[w462,w3,w4,w20,w128,w13,w32],[w211,w462,w3,w4,w20,w13,w32],[w462,w3,w4,w2,w342,w13,w32],[w172,w462,w3,w4,w128,w13,w32],[w464,w462,w3,w4,w2,w13,w32],[w462,w3,w4,w561,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 455 [1024584549763582000,3735656399040449458,1263307532825351443,17302832112892324738,13406689084003974973,3366478732432772640,17879906582047943554,13382856275049738317,8587998264528666777,3125752190327612945,1688858072534454969,8720340452158240641,7198981183906473949,15543002096595594166,15933304141256054717,13503686410878811607,12685039283878984509,8506866926195539408,8481896870959807959,1012061205786592512,28841376447194983,393857108952541030,6157598269459445006,13066945878322885679,8119990887115106928,826315976482425611,8585054922866944823,13189648831668226827,13678513668993831088,552342209304623026,824352248823261808,13218983957367529479,6301713850966963424,18137802969782631077,15544090754915450178,8534514852974056707,351130582211061342,858849094471913081,16193731205310493415,6663987673139186545,552341888716316151,7842416]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w3,w236,w2,w659,w13,w32,w241],[w463,w3,w236,w2,w13,w32,w241],[w3,w236,w2,w13,w32,w557],[w297,w3,w236,w2,w13,w32,w241],[w297,w3,w236,w2,w13,w32],[w3,w236,w375,w2,w13,w32,w241],[w378,w3,w236,w2,w13,w32,w241],[w172,w3,w251,w20,w2,w32,w241],[w172,w3,w251,w2,w302,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 446 [16082599855794175501,3390661871626410192,14033451463083221202,6669002072448356571,13098358565909966684,15183266829725841078,981870462617433043,13166186515346378975,15263468575126177718,13896086275642938035,13898338312655848187,15046766876799590613,14685117843730462936,973390990642570203,16200309584945843502,11587991299307937267,15474615532607560205,10200967559962673360,2518589516317375518,15624064461539585677,16418940908442733512,8921716566647815602,3142329238489361259,12743254962016697643,15047283716050759893,15183236137705787603,16081014022935016400,6582902746450360593,351013776903580459,12743236270318219486,12875814283399679474,14533883163554722485,982398189897310907,16200942761909521710,14471672783024740570,15400544604382673339,12760069020610704339,13093573629230690999,10456781993883660777,13447988877439216445,4407858394543081154,14684878681615838013,3110647301378091931,12876377234162285467,12407784153158236082,3110647300050725675,12876940184098901611,14250466547825491132,15264323948682524085,3102658136520442547,11181130741148564779,4268159257891531605,3344870874752490564,15067592807574582970,7734119206496682695,14141600162412968811,1039027865537398465,2022515817673812897,13190513420720523121,463795]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w3,w251,w2,w577,w13,w32,w241],[w251,w2,w577,w13,w32,w241],[w3,w509,w251,w2,w13,w32,w241],[w3,w578,w2,w13,w32,w241],[w3,w251,w560,w2,w32,w241],[w3,w251,w2,w13,w514,w32,w241],[w299,w3,w251,w2,w13,w32,w241],[w3,w4,w351,w2,w21,w13,w32,w241],[w3,w4,w627,w2,w21,w13,w32,w241],[w3,w4,w20,w128,w21,w13,w32,w241],[w3,w4,w20,w2,w660,w13,w32,w241],[w3,w4,w20,w2,w21,w13,w216,w32],[w410,w3,w4,w20,w2,w21,w13,w32],[w3,w4,w128,w2,w21,w13,w32,w241],[w3,w4,w2,w660,w21,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 397 [2173850271618314027,11178764310646169116,11725054426976736223,1014067665083082698,1279269806619261804,13380541092814197983,12745484342350429372,12766318159517180601,16839488001154093538,12889690595896610321,1503968474718671337,13972894013028741810,13457518506075577365,1708771669717795506,6636543044662410043,2169066722673364603,16337584671115305308,3358346210317616576,4412698717964129247,3137930448634719019,3214213438624239902,5616748154534833307,14033996825335049025,1784799005494143413,16258323483378522305,3124510860646730173,11194958204709723180,8947381496666201180,13912403973322648363,12883880139770217398,9020001534673864387,12784612667195882619,13599949169422226355,3259263724342989753,11173813241891335467,3319910549736329131,1851227374268035356,14155180799361325838,12887285400601697779,16117613086281906830,4353776553498429460,1504163639791139653,777652144335775753,5617400165885658280,14561508946319443057,17006235993290965]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w3,w4,w2,w660,w13,w32,w241],[w3,w4,w2,w661,w21,w13,w32,w241],[w3,w4,w2,w21,w13,w216,w32,w241],[w3,w4,w2,w21,w13,w216,w32],[w410,w3,w4,w2,w21,w13,w32],[w3,w4,w20,w2,w342,w13,w32,w241],[w172,w3,w4,w351,w2,w13,w32,w241],[w172,w3,w4,w20,w128,w13,w32,w241],[w172,w3,w4,w20,w2,w538,w32,w241],[w172,w3,w4,w20,w2,w13,w216,w32],[w172,w3,w4,w20,w128,w32,w241],[w172,w3,w4,w20,w2,w216,w32],[w3,w4,w20,w2,w253,w13,w32,w241],[w464,w3,w4,w20,w2,w13,w32,w241],[w464,w3,w4,w20,w2,w32,w241],[w634,w3,w4,w351,w2,w13,w241],[w3,w4,w351,w2,w253,w13,w32,w241],[w3,w4,w2,w253,w13,w32,w241],[w464,w3,w4,w351,w2,w32,w241],[w634,w3,w4,w20,w128,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 478 [4362998815221255014,4340456894444108940,1061554546078862260,7189501740111349308,10186281568187784694,13929056989540438741,2160906344411782245,17671489090202817521,16635291798868517197,14636241550492913136,9231807556203891532,2471896911167489028,3580840678620009695,1038135024536828086,16621774804523791067,6935620824895638705,12880495644735307944,5421001087904332614,3175105875679698844,14398575215158525291,2656907432667886514,4777739643016399029,2049408468677311992,13422051025067307236,4299420507266474164,18076510244726152251,2656917670115045965,2656992529842179752,4931707407104626169,16077471496575692234,14610877718780996388,13062124933360207538,3904044987376513734,5392148293995463647,14103237414500562900,16007164899440147273,18287373709883821559,5177671744385471549,14613558224364825028,16129857860921904585,14541511640057761751,14616929860934359001,14539574863628323267,897333437704434627,8355932472125743035,4497344076464600287,14296909972832142303,14412046008587647175,14678562985229052103,15053476259524469699,13246885057047409519,9017136588282971210,14831413286481704159,14372052680657062345,5408342519052220867,12514831551692668279,15765650775956795308,12398018608622225863,172]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w3,w465,w4,w2,w13,w32,w241],[w634,w3,w4,w128,w2,w13,w241],[w634,w3,w4,w2,w538,w13,w241],[w3,w4,w20,w2,w404,w13,w32,w241],[w4,w20,w2,w404,w13,w32,w241],[w299,w3,w4,w20,w13,w32,w241],[w3,w4,w2,w404,w13,w32,w241],[w4,w2,w404,w13,w32,w241],[w3,w466,w4,w2,w13,w32,w241],[w467,w3,w4,w20,w2,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 387 [15881437545919112134,11330480271213327590,13153702229599616102,10044728712857606328,14107072678711450638,14295481737289690563,13309434921958982605,15450108522751207880,14616390576419097306,14616937064231617475,10055565202449222083,4928077514959008924,16462642672805823606,10309266787374784368,3176396593977786268,6906768351009921643,1564214579493034795,2481780877300833342,8611130551555002679,1385855496346588129,3247459941704547131,12804009404795727195,1376346077445100981,16336302831445391118,16080153192573378177,17356745953888450003,9453364339071764674,2430742105107970235,12839253385235565451,2585363240868246498,16293487562478314270,2166762614332407345,9417792308007111139,12428824706258182424,6754754562389380748,15817531089982700977,16393634271108084494,16531406517139813136,4943891617340843703,191084355035612]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w467,w3,w4,w2,w32,w241],[w3,w4,w20,w2,w170,w216,w32],[w3,w4,w20,w2,w238,w13,w32,w241],[w211,w3,w4,w20,w128,w13,w241],[w3,w4,w20,w128,w2,w13,w216],[w3,w4,w20,w128,w238,w13,w32,w241],[w3,w4,w20,w238,w13,w32,w241],[w3,w4,w20,w128,w201,w32,w241],[w464,w3,w4,w20,w128,w32,w241],[w3,w4,w20,w128,w13,w216,w241],[w3,w4,w20,w128,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 472 [17603112869403472357,16624311707260523341,12747080847442640464,12809550475839870436,1275448818640791141,11767330628260938852,3809835570432708938,3219093235381476364,1011995986971264107,4950664676080045557,12308584828134013515,10055317701097434123,2440857112678124363,5619015284127961334,5056973686175083731,18389569345819050975,14750639736970216525,1129290873461983940,18091230328489385457,13926501321917369227,11838452827421426730,2616019028878370015,5617190360683771820,17942868323127287892,17754316506115581453,17758904944016712781,13836753950044300813,18070293548676586601,11965493571431607613,10364483736012490854,7524007206357021624,6971825816526734559,12992315106408140358,5315289557066058764,17819133441808648644,11836784369270572109,14539384173691686394,9055785145687788221,14828606233147720860,17735702740289736186,5618094065030463504,14369509659537962996,13231798545501027018,1040706307713837240,17846829051481344684,8516213207834344034,2159987023189353502,468741531186021986,12423818248574596780,16097067259086050015,16083847347424949763,13926220167787799636,2157522243587674352,884004104632601698,892308634959487455,5617267779725608861,17750057754357456722,17630598947173856589,18066159453789799501,8742858274651483169,4871391]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w3,w471,w4,w20,w13,w32,w241],[w3,w4,w20,w13,w514,w32,w241],[w3,w4,w20,w2,w13,w32,w219,w241],[w4,w20,w2,w13,w32,w219,w241],[w3,w4,w2,w13,w32,w469,w241],[w470,w3,w4,w2,w13,w32,w241],[w3,w4,w20,w13,w32,w287,w241],[w292,w3,w4,w20,w13,w32,w241],[w317,w3,w4,w20,w2,w32,w241],[w3,w4,w20,w2,w13,w216,w32,w219],[w3,w4,w20,w2,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 506 [12734865688813587275,17730121292913368064,52580011739948093,7684845255555482628,2164936327680015014,16225392047925447441,5420983163924296881,16114183708106373963,17428662366727683156,4547302875807599867,4240643560836350316,4583622033408257003,1813704582248113146,16238596732908555761,1953406986414485889,2097298910214051039,16102971765406503345,4547016166711193684,17397835742465429978,15398283679428908995,18283398135163199450,1565220535669940507,5421057509856619534,1419957371387595579,10055155988064419249,13863451549551549659,1855790672582790073,15842428238703594459,1268916638539364529,1857579684905369079,813756299830233969,5425445681217940506,5425495297249030519,1492017690811949371,4267654760893572282,5448364460638671630,11299898657704566545,1564351801434437393,1661286313920764446,12976195099483747102,16234902382580798387,4890759932694819295,16084452416186097150,2157631169518311201,16070449190679929202,3665832235612704532,12896075074661455376,13960528941106444303,8524740582786354685,9677662602380072159,7392181566180801096,16109743061139664731,7421683635444908068,1252492304378952399,3103267381920100582,7498971633028600505,5616465624422113286,6115727992359556790,11992352295024981603,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w4,w20,w2,w13,w216,w32,w219],[w4,w20,w2,w13,w32,w219],[w593,w4,w20,w2,w13,w216,w32],[w3,w4,w20,w2,w13,w216,w32,w469],[w3,w4,w2,w13,w216,w32,w469],[w470,w3,w4,w2,w13,w216,w32],[w3,w4,w20,w2,w13,w216,w32,w287],[w3,w4,w20,w13,w216,w32,w287],[w292,w3,w4,w20,w13,w216,w32],[w3,w4,w20,w2,w216,w32,w468],[w317,w3,w4,w20,w2,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 494 [7268552173042186539,1567082104744777150,1185818012336410097,16100376583771069723,17357197654583521652,5138027969732776525,17866709845656072477,5616237005050955085,8509303107033698663,17489088691442137663,17705918820687133056,6590376441829593522,17706311913273931791,5617718125624037298,17325484379806584738,8421633781418180547,8421668965787488699,17736546484170841885,18176378304724968013,2159280301625253315,16075342788076537055,4574600674567721604,17393201816011126396,3567943350095669187,5616296659102233361,16100616570498053892,16130835865685323892,6565021580994549332,8147487930700264079,1254338189863244767,14649306963822637403,8452683742224171340,13938976407694881911,14448918733147127229,13969059709052570381,8024037790843656989,4465056363519745483,9605605898856816933,1286959408581931383,5297604743569333274,2656943083592360442,8421474450701101553,9574590081199468820,1878330978650666427,14433460530486035249,18267971719734053396,3761699545963001633,8602710556837528641,1286941311751914719,16100673734529475807,15866704983974327379,17378939846321600305,5616370559602485069,1823381993591935241,16471156923422339348,1241358737596301730,3624823422453761050,9677658574108029855,1248972603024428529,9574502386631570244,17817451723745451801,1903666509]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w3,w479,w4,w20,w2,w13,w32],[w180,w4,w128,w2,w13,w32,w241],[w180,w4,w2,w13,w216,w32],[w410,w180,w4,w2,w13,w32],[w3,w4,w128,w2,w13,w170,w216],[w3,w4,w2,w13,w207,w216],[w4,w2,w13,w170,w32,w219],[w597,w4,w128,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 337 [434065446534235818,3365969990730543334,8557919853450523371,826313200953174558,3200652008685090062,13018292630433065742,4731617124856576836,10727473864733101643,318249635097719876,12275438496463782116,17590523463617209435,1361387415035726157,296856808316782004,13866552597913272548,289361104844251329,4666222788990000966,8413934439885393076,11593407471928689676,7328962379533233108,1590167473689595483,16446609158761503534,15816151377214982324,3391972348333346228,5617085743413205272,17573524368314489689,10727440811376406836,5616236129766990215,5820373039399887241,13890991750459221590,4903411795389128185,8160720691282198727,5618037432327005207,17561]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w211,w597,w4,w2,w13,w32,w241],[w597,w4,w2,w13,w216,w32],[w410,w597,w4,w2,w13,w32],[w3,w4,w128,w2,w13,w662,w241],[w3,w4,w2,w13,w599,w32],[w299,w3,w4,w2,w13,w600,w32],[w3,w4,w128,w2,w13,w600,w32],[w211,w3,w4,w2,w13,w600,w32],[w663,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 366 [1028703838195223397,892006782240832315,811787526386745526,13140196687353000164,1590053122760138981,4748396975447774431,10727365274161635646,13214097049085107785,12975684295882490053,4630234832655114437,16432609248994541582,14368187337367380079,14101809351735132361,12990484363467798713,13352594858179081288,16437682216784046916,3333195652966605619,16383607137701585590,2180836363834023745,12876555175731221555,15151274221771625270,12331894754236355250,2464492715368327979,7224027060848959715,7733557943793530434,16407145753318484891,16475049509737417152,13352596898331902496,1028714741584520516,7616084649792781115,11683536056870921290,2181679979543405028,16616923196606820579,18323373069570575937,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w192,w172,w3,w4,w2,w216,w32],[w192,w464,w3,w4,w2,w32,w241],[w192,w3,w4,w128,w2,w13,w216],[w3,w4,w2,w13,w32,w601],[w192,w4,w2,w13,w32,w219],[w664,w3,w4,w2,w13,w32],[w3,w486,w4,w2,w13,w216,w32],[w172,w3,w4,w2,w342,w538,w13,w241],[w172,w3,w4,w2,w342,w13,w216],[w3,w4,w2,w342,w343,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 350 [2182607848841994148,10727317483470758929,7253966480202940702,925856922430194404,8603635360141622187,19308858539262988,13309486872614192331,10727418064131608504,4748496513307452495,16432636961996466020,13094013007901129408,6995935484850363237,9097805274423053809,16221490408655307745,11033279069089918529,16268111365165224337,12199672711910326531,16551191383420826081,16551472859270823441,17424962551805849104,16671785568922581581,11212616051997416993,12229118272328493494,17421799530488023482,11880230193242856013,13025761086710369782,7365667109312939020,16210257518694764171,13449587578894954975,4272716961264481464,12155747612154817162,9351629676849931487,18060806180936040074,2025702552335071821,16115186392192694973,1025707847372680356,845352096579506012,3930977460]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w3,w4,w2,w343,w13,w32,w241],[w3,w4,w2,w342,w538,w13,w241],[w3,w4,w2,w342,w13,w216,w241],[w3,w4,w2,w342,w13,w216],[w172,w3,w4,w128,w2,w13,w216],[w172,w3,w4,w128,w238,w13,w32,w241],[w172,w3,w4,w238,w13,w32,w241],[w172,w3,w4,w128,w13,w216,w241],[w172,w3,w4,w128,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 479 [12953162591980444683,17873526047317560160,10114113327556398653,9825744330206269308,13151039457230108299,5407431767941146808,6968440268160613811,881709663172037646,8596039402888905412,14463508439857138507,8680422757336642627,8341167518067569887,13195160716667810503,4336584598359423160,12519367549507187898,2021006044878592987,7541959070333449439,4467489515044250847,17838826251941967477,16094543406740486989,13998277772026275508,903901850934299296,13033149336002501821,13239752409425756361,11836626262052612287,13033359382429360039,15829519060850506669,13025761081367491706,14028348759894273612,9945037724432338561,14600894093808612575,16072964765680520145,5618931734739285284,16911212059890158092,12973476535612601792,4903857803122986484,14186158553748081408,1012009059595903155,805649518901411318,12950248490157431819,5618357790716245171,4332084035145721420,16102752920403034346,2196263239406220740,12054909947623893516,11559192822118905646,5617436650649995804,12089032956026985842,14713786769157440735,5498317647465140417,3311390331960687286,17847833439888172087,17779171168392027213,16076738188323310669,14144628585453898801,14713786769162313200,2160240917496953808,19133426209]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w299,w172,w3,w4,w13,w32,w241],[w3,w4,w2,w13,w32,w411,w241],[w172,w4,w2,w13,w32,w219,w241],[w292,w172,w3,w4,w13,w32,w241],[w172,w3,w4,w2,w13,w216,w32,w411],[w3,w4,w2,w13,w216,w32,w411],[w602,w3,w4,w2,w13,w216,w32],[w172,w3,w4,w2,w13,w216,w32,w219],[w172,w3,w4,w2,w13,w32,w219],[w172,w4,w2,w13,w216,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 494 [1492022397824108561,1563245189377186728,9969593690305884545,1016278291461904401,12040952060917353596,1241607773640930227,13310584006087773147,1734215268374928301,9347251048286314615,1952340229215864031,6563347039062659889,9760924231466358801,3593618322684477789,7497956274341367325,5425446272355565793,6565178956325436033,9389435942777329681,2084126436226889633,14941566580262981114,1951363617510338046,17301433748821184945,1228723972352375885,1880293385911880907,3762607701138257119,8700314676301598228,14749473535134718859,10064896049993790660,9302367213413317134,8798377912346718593,17772575264000754911,13419405208809320584,16094507506131591073,7014969884625729697,12810788073995755377,8789509481384173445,17764348534615730760,16609577488958359192,17878029058154434048,7337735850192227661,7393254690991961526,2189109156527901176,16210250683060807287,7398374008990828815,3141590088558661112,17027533158358507281,17357004025109774769,13246457987246565965,16074948927753679281,13462630484837513684,13640824386512637429,13033168646746985695,5626638430940487551,554519]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w172,w4,w2,w13,w32,w219],[w593,w172,w4,w2,w13,w216,w32],[w172,w3,w4,w13,w216,w32,w287],[w292,w172,w3,w4,w2,w13,w216,w32],[w292,w172,w3,w4,w13,w216,w32],[w3,w4,w351,w2,w238,w13,w32,w241],[w464,w3,w4,w2,w238,w13,w32,w241],[w3,w4,w385,w2,w238,w13,w32,w241],[w358,w3,w4,w2,w238,w13,w32,w241],[w3,w4,w128,w2,w249,w13,w32,w241],[w3,w4,w128,w2,w238,w13,w216,w241],[w3,w4,w128,w2,w238,w13,w216],[w3,w4,w2,w249,w238,w13,w32,w241],[w3,w4,w2,w249,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 516 [16225162793577294683,17925445978138234352,5616920051747977012,17099596499948621754,17358244173026677983,1106725479414177357,17705720714464964889,1106546638145412064,16258643324336857337,9760231906257489392,16095387847129690959,5616394972636772068,542460492469105038,5698766642471462406,1238913289926391411,2168400617487075187,9734386304589245976,17802345810627306938,9301536057357220685,1263971155691041153,11646612419921494316,5616633163533115303,8125865565242056651,16868870644960648977,14246502382527444848,13033272894199116573,1631111280708177405,16100682942939124959,7620317403816009043,5752517791320718396,13478037561655840244,16117164184250025531,18324573234504189296,373551713710563140,13029672160748911772,14484635183526584974,50601740704874683,9417523541496296671,6867414339371082690,4587949461529979574,12947934827151942135,5617053819841339243,14480443909235597167,16071952662983211267,13884750823910048500,11479104815077044403,775146975275234272,16118187287961792763,13331200388709223412,17639667491104658636,7918699364768258305,14937862672586067446,5616235623081872264,17645067390939357044,16080281549335907838,12365765275498483700,10872780101083046623,4278540729216090044,6991239641359675344,10389224786589777439,16077405052820240059,16117098097491734178,8974675669783308259,7413477912030465567,16117164512392817579,15796090981952940450,7019081720795]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w311,w3,w4,w2,w238,w13,w32,w241],[w3,w4,w2,w494,w238,w13,w32,w241],[w496,w3,w4,w2,w238,w13,w32,w241],[w3,w4,w2,w238,w302,w13,w32,w241],[w3,w4,w2,w238,w13,w216,w241],[w3,w4,w2,w238,w13,w216],[w154,w3,w4,w128,w2,w13,w216],[w3,w4,w128,w2,w253,w13,w32,w241],[w3,w4,w351,w2,w201,w32,w241],[w3,w4,w351,w128,w2,w13,w216],[w498,w4,w128,w2,w13,w32,w241],[w3,w4,w128,w2,w13,w201,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 475 [7135354629146655915,17730546654658158507,17583705951904331276,10750053849903222877,987747528435559868,845713308750133288,423057676073659824,17474739326991286776,7639758154048746066,13023449934278283435,15804170109711989424,3318033483228536307,15014421690026310664,10511492755892340191,10961357008451792927,831271330941284491,5977094793449042104,6943970902274912440,17943994425701940664,98508742945321053,77369337667516640,17372036388885815086,17982907803125162333,626153219008358657,7657491365075355824,6771214051617070982,6771251503720423217,16096249845850793488,7500146558522029845,1030370698707146207,3077172075095116795,16145736715324107515,14051146076232813234,13454063738784684729,6773343173307043775,2159264074291594913,5617883447349169280,894832999500809219,14358615378104476774,1245751166257185856,1224158722385016644,18149029308926090736,12749618071265323878,13027998639284270284,18099491637338750911,17272518106504213163,6221266321325865664,13769157361495900262,12746326538807849158,12478983597194036147,16576734555120039031,2728976882271020097,869861009324566368,4957536081127621644,8406828864906512204,10036470009261148871,8368941857930258612,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w499,w4,w128,w2,w13,w32,w241],[w3,w4,w128,w2,w13,w605,w32],[w606,w464,w3,w4,w2,w32,w241],[w606,w3,w4,w128,w2,w13,w216],[w464,w3,w4,w128,w2,w13,w216],[w3,w665,w4,w2,w13,w32,w241],[w311,w464,w3,w4,w2,w13,w32,w241],[w464,w3,w4,w2,w302,w32,w241],[w255,w464,w3,w4,w2,w32,w241],[w3,w4,w128,w2,w285,w13,w32,w241],[w4,w128,w2,w285,w13,w32,w241],[w3,w4,w385,w128,w2,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 475 [13215320529173893318,7713658057128526022,14139960387462185996,5136207777996697929,16597552116083613175,6771665301307286592,16438777024171699010,2464918012000527281,2470717956645865923,13933568459812720116,5935171662122247268,898299079077374732,14627766572814843972,12416341485065135300,10727332725308646557,12736434163992104043,4667774357330877951,12323897470063278878,12343464754323956447,12342317848701127756,17486258199764450266,13144513028206457437,13269257803105434298,14608187332796630762,18090585512246901434,10123103137887336187,13115524110418218155,13669281987960728507,16072427217454065213,934123081443861872,1070500650860541455,2160080613095094967,8774392699365600148,14106531067284076459,6771660001252341315,14329288167103980738,2728975177310758464,14037047809647020477,12730748994973541315,2728911491490352061,11181296985314013886,16319278891222932267,14062614182349699521,2845388496974458665,16302048199024691214,698680124661521904,17438502038021219807,3881953129070800717,14640275235279670819,3294961640652143436,17508621130328997804,60841992817]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w3,w4,w2,w285,w13,w32,w241],[w4,w2,w285,w13,w32,w241],[w358,w3,w4,w128,w2,w13,w216],[w3,w608,w4,w2,w13,w32,w241],[w3,w4,w609,w2,w32,w241],[w3,w4,w128,w375,w2,w13,w216],[w378,w3,w4,w128,w2,w13,w216],[w3,w4,w2,w13,w610,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 398 [16725853634439591979,1602703686367056689,2375868438994416515,13272971821867302028,2455503794876234635,2369754164888080011,4472323697899683371,2441383967719305698,3324748538506588958,2730058856998826808,14638041029769575427,2489236199924554658,13129645654658937412,17830911649273302521,11185853522093699933,17489785376015787931,9359062252166812509,14028968766826668931,2394572570471630791,12759595966826449803,3110618533082314802,2210174575004235231,2441711727443952354,16365555356330615582,12114718362530591173,14000789208639088759,15819753679340973236,17128511170848602763,10037162666671875248,2883625532240579342,15937320655327603888,10027022961957699807,17476071081892758155,2172876435723826013,13508436225478351835,11181047942508952335,14396239756941379527,13669753855308952104,12949177932042190259,9784957469965757]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w611,w3,w4,w2,w13,w32,w241],[w3,w4,w128,w2,w302,w13,w216],[w607,w4,w128,w2,w13,w32,w241],[w3,w4,w2,w254,w13,w32,w241],[w3,w4,w612,w2,w13,w32,w241],[w3,w4,w128,w269,w13,w32,w241],[w3,w4,w270,w128,w13,w32,w241],[w255,w3,w4,w128,w2,w13,w216],[w3,w4,w128,w2,w13,w216,w219,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 468 [1048384872807935419,14101817010031459483,15842427892124204473,4340387544523060146,6769722351532800434,12708588318852326099,17536444593228244701,14036353125338435810,3881871784926149044,13681327832198754236,12065894551821361389,6464392010868629986,18291852238773085782,11188238260766499853,6770279193035817186,16438845506461059250,7393613440471737376,10123008260013012667,11188221841107619037,4878677383004598498,10037201671691623726,16078101623539452811,1039125055921209669,8974720284634800356,17127721693696785563,3333749883711277504,12989021099976303260,796644555872751792,3200822844278467370,12987039116717599300,5443597729972499636,699821783807823426,14535000998780753488,4943663331244383737,12987127094905648162,16407812234933930820,4837486863723743680,6770669751747080770,14645957522079368196,18425423743843910859,12413104051175302237,11196665052952544735,15934391194065584614,5601842216397063323,4382105764440982052,13025271667088171488,12401662948772212412,597009564618]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w3,w4,w128,w2,w13,w219,w241],[w4,w128,w2,w13,w216,w219,w241],[w4,w128,w2,w13,w219,w241],[w593,w4,w128,w2,w13,w216,w241],[w3,w4,w128,w13,w216,w287,w241],[w3,w4,w128,w13,w287,w241],[w292,w3,w4,w128,w13,w216,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 452 [13784578961307904,16085732932709840095,16070822651652605714,4463663200621167282,16803204619729697279,17347497147732330881,16135249088302560093,5437073973975054133,16107353724267313227,10019955810272571189,13278264444222937916,3004625096289750825,1958699158063554569,8584339156306739947,2427917503728562818,2842465303745774140,16112102672082797175,13374452539076491589,11077243060130230521,13301708264740439519,12955368985869719945,16973237930118840753,4576604944253472991,4565609851790904825,3262259253343444473,3881860746732965368,15050874312437554683,9081739487320339064,11068611560037544455,1018009276109692562,801842437871430440,11103022004469986,2355860353512413980,8771237198916747787,3036100091949359810,2497824494237453866,3030405927639085687,5418179991604182058,7273844190428963358,2442272485489454124,2644259131031822826,280545520586633898,13996102091693144240,4391112963695721507,13996127773353188215,2493632658370312627,63744336864223804]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w3,w4,w128,w2,w13,w216,w219],[w3,w4,w128,w2,w13,w219],[w4,w128,w2,w13,w216,w219],[w593,w4,w128,w2,w13,w216],[w322,w3,w4,w128,w2,w13,w216],[w3,w4,w128,w2,w13,w216,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 421 [13784581377227008,16139493764203476191,16072799109015013394,17455394372027091506,1098477052580405276,1138087532814741747,6187720891582172339,16139650639395484080,16108741148565159924,1982487495489483348,6187694260334187999,14579662672675974275,6187793459455582122,16089767036767821672,13784943279824978866,13780466612782110175,4508964275897708039,6769157162160526095,16119893761611228897,18317511388489251925,6187853863910257997,6771431823708085757,11196623633682652934,13374445213644643833,5070483202071567257,17993681371106507154,1124622677950830896,16139540657221984403,6769503955059849317,7340616682942757782,5618086968051322362,13503444365531734011,16124678841584001249,7340839208798502245,17399058094136096559,1431893389239854941,2233863883969257590,3593659863942504093,9201100995879198363,4962736682663881399,9424993849728912880,14686783890650172955,16139531948293940425,6295462882020829171,7928380600986086434,11077088228305477639,212508247453921854,17831403663196875560,17471471312918710109,16991885675467876189,6187853164812906491,5616265793040678832,12958773361682395391,3241233472650241279,18143680166001061115,17508776508135722187,18134776401922734705,9222153184728558843,12344290436142803129,2724]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w386,w3,w4,w128,w2,w13,w216],[w3,w4,w128,w2,w13,w216,w287],[w3,w4,w128,w13,w216,w287],[w292,w3,w4,w128,w2,w13,w216],[w292,w3,w4,w128,w13,w216],[w3,w4,w128,w2,w303,w13,w216],[w3,w4,w128,w2,w13,w216,w468]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 481 [14036312813003995168,18027275658078134500,6770921072187679383,2915976204640854759,3204796782968661471,16080703520843375298,16107311115293634421,722981009844045587,14289671661746975176,5533565379235922625,4962700853210401995,16287371345177257890,4061669095745543664,14160969917300130980,1576223920575805873,9035029582278818691,16076487360645901815,610059568956944725,17993435079532839082,16076895702249839716,7276048458603767429,18098479811613338034,9646578863932124714,16107108362949098153,5533528432100442245,1020268393928510284,14437971595012031660,15388708307579302159,6771465367088659140,13459790844929973029,18268252727518278073,1004789534821443677,13411936154373892808,778970861901733361,12401676444048000479,16117301913764821915,12796379147567331412,6769395921265909233,17243719686891969321,5593802788444640735,3032013247432581855,8493543575992524571,12803622936329173433,5286647317546072511,18095937859505486258,17508789590682676087,17993734146877486941,17472099516461842781,2906474837270628701,3221413268566047502,17508627842883865803,18118776651326921053,12204177338048246523,1755831501852635820,2188967406224044514,530852370366547524,12378528354972745847,868307825775625228,4921384138806441163,3768944115517453563,6770225768096419316,2180392674715649257,71]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w317,w3,w4,w128,w2,w13,w216],[w220,w3,w4,w128,w2,w13,w216],[w211,w666,w4,w2,w13,w32,w241],[w211,w3,w4,w2,w13,w667,w32],[w3,w4,w2,w668,w13,w32,w241],[w559,w4,w2,w13,w32,w241],[w3,w4,w448,w2,w32,w241],[w3,w4,w2,w13,w669,w32,w241],[w670,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 434 [437939034052325383,8848249784160271543,16116034874051950507,1004485095243020484,3312246251698118409,1042959208221112187,17846498360562265003,6115734658148202509,163291663678961530,5497962777440280420,3052877272273695758,11952452540611689284,13123740322213053507,12835670014262779497,4766398158537509311,801891569495112462,4255416422605698645,819867387070297147,16432302485672456198,11199144289373548720,11755015406388922042,2613849632247755204,1011977453635249218,14395975844402432988,9286616199149946472,12927785823461161803,3101620233778380221,3678084252313733902,3683420995018493498,16365540858672131642,16334752329052119825,11759095311304965648,4481611723949609187,12924850573657841227,13311364631700315700,14395975869005464203,13669173308111352360,4261121626799848883,13144795803987663675,10055205049661441995,10035354492166452148,5362012286126601355,2603676803998590478,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w211,w607,w4,w2,w13,w32,w241],[w211,w3,w4,w270,w13,w32,w241],[w211,w3,w4,w2,w671,w13,w241],[w3,w4,w2,w457,w13,w32,w241],[w3,w4,w2,w672,w13,w32,w241],[w3,w4,w2,w577,w13,w216,w32],[w4,w2,w457,w13,w32,w241],[w616,w3,w4,w2,w13,w216]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 365 [12746431161436952165,462100763238745011,5207302641427834432,7735606653246251534,3793221910981425819,4802541720840553250,4950784993832251940,1025429037032825922,7225543699054934940,12809840558281466946,4301424859355132357,11181858998551952177,14042682603681055463,13314828216481990855,13523106944475520789,15826626250251308570,2561311360350761230,14394252137774393523,8770979943489782216,12949834830227159586,3108101732234898035,16084624982747786012,5522764134214743717,11590873129241856715,3521994215991686051,12820098470654816803,5616370338438956469,1290912489784140129,18307668060402739742,15784603994604823040,14029473199745610209,17546925615140102833,4482173575845083741,8270305]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w3,w4,w375,w2,w13,w32,w219],[w4,w375,w2,w13,w32,w219],[w3,w4,w375,w13,w32,w287],[w3,w509,w4,w2,w302,w13,w32],[w3,w509,w4,w2,w13,w216,w32],[w3,w4,w618,w2,w13,w216],[w378,w3,w4,w2,w13,w513,w32],[w299,w378,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 391 [3467256636403529771,16721355450974335872,16367838007495106065,3652998815908860816,3711582782394405867,15793478156440580320,3139909112063648747,11952319400253841694,1022614197012325049,8817469946368892465,2169228548584440291,12817910947083571682,1361110942753010354,11791323107672908350,3328693052259570147,16479200224648244785,11723639101086991159,12878184842903042106,3108111818248523197,3616728614312293059,1919292914519714691,14664250574029845377,15842270118797427912,10025631855840150544,3184802583342426126,17488236227403678179,3908547104341748317,16427545889916160680,4482173631818571298,4085664131725535410,4517642073999807371,3536091118722954069,3129070414963678755,2446470696123730028,4045037149839191176,2384834887041301022,9158369976]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w378,w3,w4,w2,w13,w32,w219],[w378,w4,w2,w13,w32,w219],[w292,w378,w3,w4,w2,w13,w32],[w3,w4,w511,w2,w13,w32,w241],[w3,w4,w2,w13,w673,w32],[w3,w4,w2,w13,w263,w32,w241],[w4,w2,w13,w263,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 357 [3459296515816173571,3680354262168844691,234088083430966065,12733328899429946126,16080153192572027362,3128948369172673635,4520966254911563884,1960054241736866078,3472277387471950307,3106179666310914851,13105240904860688670,16335503567870812850,2172953292487482865,3705455926702218280,13983177794509331217,892312063690973873,16626000856260851167,14468316038273830464,12818384132980064455,3790920976742072555,3117744897004919771,7148307852692731435,16374597737140601059,2180836363671395907,3124194063531328227,16267896813797635614,3906138061883188017,16108386380161077471,14067213075212717008,13480361161660155065,2508760844198943665,16221450328083454819,16289004642383344307,13105329084091678257,3683428505864592888,16362483310913245407,15928654894859234850,206051]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w250,w3,w4,w2,w13,w32,w241],[w3,w4,w674,w13,w32,w241],[w3,w4,w675,w2,w13,w32,w241],[w3,w4,w675,w13,w32,w241],[w676,w3,w4,w2,w13,w32,w241],[w3,w4,w512,w2,w302,w13,w32,w241],[w3,w4,w512,w2,w13,w513,w32,w241],[w3,w4,w512,w2,w13,w32,w241],[w3,w4,w2,w13,w677,w32,w241],[w3,w4,w2,w13,w513,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 400 [14467756326814867387,10055167131312666568,15807055128577154098,14295514975463755563,14060819897633155898,12745944176960613945,4748115495864910308,3595207632119018366,16626000864673149982,13314831583646453314,12992249081332253154,5635661462550825144,10250727175403778740,16392612135561290550,12917980825276079681,4019683427870163675,12865529788918644147,3111208043207834051,3110636883497032749,17450949116360209169,6016159250911587165,12752443987319278523,4464142412771188216,9057005717630017363,9045674438425922437,10066561372415641055,10122999597558083203,16104182309376003228,12109822651737342704,11245166676293684124,15861264268810684867,2533471755641002856,10105106130158118414,11262266965369854844,13491794612749220939,2531284357364846119,3586518102148459362,14677500345581968931,12337802265970822187,1010272185930681778,7196518073229845045,567]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w3,w4,w2,w13,w614,w32,w241],[w3,w4,w2,w13,w514,w216,w32],[w3,w515,w4,w2,w13,w32,w241],[w3,w4,w2,w13,w516,w32,w241],[w299,w3,w4,w2,w13,w216,w32],[w301,w3,w4,w2,w13,w216],[w3,w4,w2,w302,w13,w32,w219],[w4,w2,w302,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 425 [801847101409922571,8974597139332897578,10037240311237606555,8231299974005754699,10799388080028732235,17548286947774022185,14749590846872693853,5598716717945900212,2934541417925457115,9426852728936762251,14468033466952965918,14894446024284945207,5971137280340441267,14258166084791358165,13676226426792435587,10123099868843746251,11280172035128593532,2493905932396209090,6768943379301260083,12915396588732472380,17487744413546165325,14258159719012881245,14258134583162565301,3110768135377379126,3076710833226593041,17573738704393080370,4085663455382786909,1021064075661194123,3679797210745592054,3106985414460294623,3549984272242970910,2174038356826401662,17537070386803187190,2171263946423540829,10604632480812359462,17540497969285386001,2525959950973465437,4268116182755296735,4111278359768314587,3110613107086668467,14258130548403520991,17429526575766167346,1386763297299881053,4235036366837121507,530368703770638]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w3,w4,w2,w302,w13,w32,w287],[w607,w4,w2,w13,w216,w32],[w3,w4,w2,w370,w13,w32,w241],[w3,w4,w2,w269,w13,w216,w32],[w3,w4,w370,w269,w13,w32,w241],[w3,w4,w269,w13,w216,w32],[w678,w3,w4,w2,w13,w32,w241],[w3,w4,w270,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 414 [13441699048315300636,11606797561768063666,12950679287191449826,3126257572611075507,27918860460090894,3739146762315903747,3883262037330965171,3759997594296513566,13525630060042853955,10123012289394162608,13899388816784657452,5238729475552764578,4270058183284012091,3333749883712877627,7684877214557036018,4845809286552772768,4957536081092977334,11665200728152748724,16378955995846827508,5240136676249826465,795818497665614659,12745968365914350667,1020676705314322870,2464793582259356852,2514174850513128259,1021018260197397983,2116115007331920550,4486353386818388451,2176896813255306035,16443801339064835572,10127606806373679921,5420991759993027452,7195585848661457723,4909561475412289179,6929742687379711132,4842167704041565792,3765540029614836918,16089885800740533278,2176052857961755205,292226981806601388]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w3,w4,w612,w270,w13,w32,w241],[w678,w3,w4,w270,w13,w32,w241],[w3,w4,w270,w13,w216,w32],[w3,w4,w2,w671,w13,w216],[w255,w4,w2,w13,w32,w219],[w3,w4,w221,w2,w13,w216,w32,w241],[w3,w4,w221,w2,w13,w32,w219,w241],[w3,w4,w221,w2,w13,w32,w241],[w3,w4,w2,w218,w13,w32,w219,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 382 [12854977858280774070,7753909871077607862,5314497913473352859,14043404665191409119,7297024769952727593,12948100079513463638,16458012738349997123,2370191120350324320,16577234981302321730,2176599674590543425,16446639944055349988,4481614056430771765,6981342668903363044,12890255632990659614,4775468462568784354,4085762338622399326,2177542282429045134,6769441430185166303,3459295660427566893,6769807647616213808,3110613107078998877,6769506247763219935,16076473520090112596,12854696043937142997,251393423939476273,11278099626492382139,3472534915707050924,13608017558969646735,9016473330652148145,11279060616658242432,6771118668113255195,16733330272266455197,14540091032612842994,9809112498849826760,9992746449478731932,14095157269732265611,1985463468490165897,4465260953741570139,1008457466773180838,1950903285624888253,102072167]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w3,w4,w2,w218,w13,w32,w241],[w4,w221,w2,w13,w32,w219,w241],[w213,w4,w2,w13,w32,w219,w241],[w4,w2,w218,w13,w32,w219,w241],[w4,w2,w218,w13,w32,w241],[w3,w4,w2,w262,w13,w32,w241],[w3,w473,w4,w2,w13,w216,w32,w241],[w292,w3,w473,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 400 [17734713251514922587,3547624549613696714,16706997757447057851,16232364358921746274,6592298698174678977,13385227236565290108,10049520546883090884,3320015963452550414,17046897283089273527,1982113512177995291,15411056126437941688,12912333500757160909,4554244635916087297,12806015346500563385,6769954635292286337,6769387143541234685,13475297308194642813,12878059181188193153,1011199841122979458,590958605756134344,2198286302568775808,9345788175554033691,1954102608520551182,1983991070598284767,10570434904459424488,2216153177314736411,2187393025040561585,16108906234196465073,13823200364714755045,1950535487904936369,16203798514940905329,3679447493087792657,8192864994630676961,4967781748739207537,16552388752456748566,1289633548838460176,16564096896531291966,9156132991886319096,1938200605211958805,12731871241705707505,12731976019863122100,4259869543885160864,10047782243533536075,9347799455016630155,13668578710675766043,13384953961429671693,250091425163]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w3,w473,w4,w2,w13,w32,w241],[w292,w3,w4,w2,w252,w13,w32,w241],[w3,w4,w2,w252,w13,w32,w241],[w3,w4,w385,w2,w13,w32,w219],[w3,w4,w2,w13,w32,w219,w287],[w292,w3,w4,w2,w13,w32,w219],[w386,w3,w4,w2,w13,w32,w219],[w3,w4,w221,w2,w13,w216,w32,w219],[w3,w4,w221,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 490 [8952751107670444488,16564023631848180876,10055389988355552187,7052355875886563563,5552517660841382395,1404300931957900216,16117571582702247836,12889227222291560002,18186625396880830750,1565220535669965853,11257648537939870175,13310135541578987377,3130249617505891192,216703566618766285,16126561440811840461,3229611026577939665,13561105082669163487,3544669027309777177,9287172449795801986,1048989860929583147,9494396229070475743,233734040560212776,18329079289256577032,13957431168673431992,1983948120935600818,9292578713449354719,1366243369560175416,1058366769255320088,1945585282849996808,10569950394337058637,13280937116104340153,12806161578254339774,16051601761826418689,15330003874448340180,5558034694184759572,13745462921132236571,6769988721095602401,13447996647684381477,2175941770594525409,3712017411573625600,11952310828569539425,3129823563099131199,4463774088356292638,12876569922751247111,1063333357860455042,13609107178775245571,3139417817332530673,3459733123686986255,15860346782504565376,17417660422471650760,17135303624148922480,134857082673167568,14827200984757621179,17442284078538542260,10330681679962115872,1048174309829119427,12433806308482452136,2407701847334876]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w213,w3,w4,w2,w13,w216,w32,w219],[w213,w3,w4,w2,w13,w216,w32],[w3,w4,w2,w303,w13,w32,w219],[w317,w3,w4,w2,w13,w32,w219],[w3,w4,w2,w218,w13,w216,w32,w219],[w3,w4,w2,w218,w13,w216,w32],[w3,w4,w221,w2,w13,w32,w219],[w3,w4,w2,w13,w32,w219,w409]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 487 [17716882758484689712,4818585648300670409,17470552689564579982,6769394858039451457,12727422826110368357,4904046970828377260,10063920149288383967,9982976364145261070,2242383729710777055,16874075152227418572,16116823262886863280,17489214215563377653,17748156124419055453,3472550136388842541,3707552273063338254,17433743928623446286,2906474596043555627,14258153513000238767,5983400781694521,1854404494307844577,72316198717600153,13092445385752856084,1176248058781217461,17825853670409836078,7268628495410087741,9004348339089956632,410304414416650673,4465061851165561603,2252080326256595287,13136988976239883711,6585869589135956753,7413452073186887391,16226754312548733663,16232364358484488547,17639674449289948785,17391578822323424497,2260238413724770624,1216080827136695793,2159212610726705011,495145055283241297,14775413193074069938,3590227415872505567,14811809174951808461,14823367262552923597,15911694383193965279,10572820111523528188,17311726742631322127,7268558126443532064,9286648713070899482,14836367888068501294,15913499315569539277,16783820182687260300,1984042541490056690,16107154340164082568,13957431168673435621,12819714377505280690,1972697522540408305,17878035471491598047,8912192319506]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w412,w3,w4,w2,w13,w32,w219],[w213,w3,w4,w2,w13,w32,w219],[w3,w4,w2,w218,w13,w32,w219],[w357,w3,w4,w2,w13,w32,w219],[w4,w385,w2,w13,w32,w219],[w4,w2,w13,w32,w219,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 418 [12878485911064497435,13742875472605330641,17018570313262177038,15119949413126892571,16266090218494832116,17013277329296831697,16099609993633795611,1045083296116096853,9417035838157457408,7922131811296837865,11560164234673293456,17044066776036969688,16072936822846426143,10214972707735307346,16107814419965706680,3189096935315340083,16719153969741614111,12154378527418741170,17705459960845657528,6941504938973197888,3544351572652121952,17018529467522216294,3102447377788073830,7983118801627116025,11983502532823901199,7923545187253579256,17356888776815075168,1972824170483290477,13558960850433150561,3561776116252905913,12805522720658732571,16100054067648509537,4464869815178323538,2764631491846660551,12818952200515350966,10629325437516975665,16080994302907457067,3534817403221488662,7922737355027591438,16076473106702655825,3106220068520728086,3106176500536908571,1953202258815195938,5618551882350340907,13534688525642161975,16264779887556320753,1950646938335976320,7922307949498144479,9807469657919590785,12691627543953990066,476846625391025]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w292,w4,w2,w13,w32,w219],[w386,w4,w2,w13,w32,w219],[w4,w221,w2,w13,w216,w32,w219],[w213,w4,w2,w13,w216,w32,w219],[w4,w2,w303,w13,w32,w219],[w4,w2,w13,w32,w219,w468]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 383 [16369225175484017451,13337092654065889712,3322250119438410161,14029189695279313584,12878520471522750750,6290950137438187953,1953398190419271441,1274829934037965602,12914416705205285403,1648055655752499954,17524125937198767674,3106960242713018733,17446400572500926251,9347468888933307997,3139494010261743585,17396826887472884716,175060812652550939,1327982522421681691,1648036104606790429,12837193039118054206,12813220493892152831,17418909470996427745,7923000384444683869,8245517139597531986,12879944091741933083,2800976723124007346,7020531311292658568,18127672331439176499,2012013105654671071,2000145455180603166,6771212735500181262,7922308655127403494,17415908109155441474,1954141942021345901,17522161692429116088,16080994302907487106,3474209414605618982,7922361838320301791,3680351458141346642,12817910938899078642,11178544770738992562,1346958210683853611,8421477423607519279,1979087976289213974,3705885117171757342,8246340704720380273,72340035406471607,296812769]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w317,w4,w2,w13,w32,w219],[w220,w4,w2,w13,w32,w219],[w4,w2,w218,w13,w216,w32,w219],[w4,w2,w218,w13,w216,w32],[w4,w221,w2,w13,w32,w219],[w4,w2,w13,w32,w219,w409]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 388 [1016002727914711825,103879870319223067,12875810786039095553,3142142734141600437,8596792638394014555,3321142911346831841,10635565197029400859,17597497914881420083,3953988321715377005,3135470656866685751,3953926462043840798,16291593471503950521,2100611583731461617,1986846227776529022,1017463164879876793,12772473919108936027,16077388545961080245,5619708244712616308,16101061218737959293,1232827884850231078,16174452730637589299,12889851262146932208,1662139541027402001,16086395479215779446,16231238430471073862,17457886284385215928,1648104245450191981,1950594338613825047,16650090397534384353,1957918479828151794,3387818245949255161,4606087219787895224,4475298670278787504,2098144180155467487,16073858980492506335,13475296878743386694,7922342033915649521,5107034071289159620,7587986874920365566,1995127559421222685,391234528143678747,16137644303653473819,6259915649723775745,9812810485659185585,13301429663670475547,17939893395931500978,9347251118456453709,17878024852591795995,17501466812632406977,1953174318390723949,1953296155723832200,236650928]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w412,w4,w2,w13,w32,w219],[w213,w4,w2,w13,w32,w219],[w4,w2,w218,w13,w32,w219],[w4,w2,w13,w32,w219,w679],[w357,w4,w2,w13,w32,w219],[w388,w4,w2,w13,w32,w219]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 385 [1957688775712385819,12761812530775580443,1946030088635379185,17331222584865057918,9101201884841867597,3137568263674752539,13978831886191353627,17099596155505356587,7924460535517042399,2288374518693099685,12690580004869008892,13745474383002700012,13571279984973409777,11880356749705462257,18167382052364361604,16076473597012468845,18167269227867780694,7922308650580825453,13094358516748443637,7412803708413654449,13338398706125986705,17707803076766793413,17417022527948662381,5074978110770460269,17755124143260071135,16111185630609765997,17934704880879795924,16076466856823584580,13715395822969008982,8071663793119490273,7412719353933546736,1228949495649603099,2187469927130353435,3103232694648419297,8206000047491482353,17501487802437475102,1290085656204269165,12805335845289463831,13094657584057254642,16072814796632809906,512032965563367270,13092445363038264071,6590369023645369777,16076473372939868955,1979080927979049860,1274995270548381502,10511808013353753374,7922361172055103769,17471397124665433863,5697459252774385517,16233064265262687668,16216999739272717746,7922308599041171057,130756894982]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w4,w2,w613,w13,w216,w32],[w3,w4,w2,w323,w13,w216,w32],[w429,w3,w4,w2,w13,w216,w32],[w322,w3,w4,w2,w13,w32,w287],[w292,w322,w3,w4,w2,w13,w32],[w3,w4,w2,w285,w13,w216,w32],[w4,w2,w285,w13,w216,w32],[w3,w4,w385,w2,w13,w32,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 421 [16181818913763734249,5621747835602017889,2017944702235313121,3737767863564405291,5533601002649297719,11593128687180131089,221873897398465187,12865516664554273328,14631567162617309368,16393124913902996556,15171372776841969664,3737764288493048500,1239353199564759864,2531699593736631171,3546653094290070403,9259543845684348978,2887250160110349099,3423331734549657055,3099836434295685632,148252108648557465,15136099230276498208,3110664772108210868,2492564215007408609,13970929615723285803,14785846664498116349,4463855778698303987,12879367779946122199,17546266099902911692,1459498494438111085,2886397390192774355,1021058646842454586,15922192541781210081,7922842667962196429,16221439423095628711,17501607189894787891,12808856494437283693,1264007584968209282,13448508467885869698,14370417079490326802,2482039898759143905]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w3,w4,w385,w13,w32,w287],[w339,w3,w4,w2,w13,w216,w32],[w292,w3,w4,w2,w13,w32,w287],[w3,w4,w2,w303,w13,w32,w287],[w317,w3,w4,w2,w13,w32,w287],[w3,w4,w2,w262,w13,w216,w32,w287],[w3,w4,w2,w262,w13,w216,w32],[w3,w4,w2,w13,w216,w226,w287],[w292,w3,w473,w4,w2,w13,w216,w32],[w3,w473,w4,w2,w13,w216,w32],[w292,w3,w4,w2,w252,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 453 [17523755453469633323,4472606213199329133,3112984225481880290,12261927549895848643,16676252392153604907,14675575524946814433,5747401279274699852,216093676474992772,9718517920198867083,17417703642138051008,14064677993216278109,5616776406012539634,11711293177040398520,9718728474428098698,16107308907838512803,15860811595524902435,12520915850135329962,16081026531650732255,16083909938793807841,16933380526106162822,1239382910930355935,1018242183875903715,17457210469220815075,1953170334468245613,1887885781968797921,17361903620882253020,9161411338941960649,6582899733003535327,17373907556229242641,1459642862544562269,3543237208910459319,18019382442020167450,17428749861904685165,3310348508445617649,1735819978925347324,1498771567252070257,16101360288308409374,10055257110719461765,233616029459811863,2065088355955225016,2030027408302415084,12503364121467305243,2990385353744375594,12292696067858161438,14461670285459438247,11767092034396491213,5570351155744993923,17416779661103193308,5497992507396144989,3311355768177951691,16999821976626954301,18114005447731793291,18340029555839410065,5225541736172400205,1978278563302732252,9718522348966777836,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w3,w4,w2,w252,w13,w216,w32],[w292,w386,w3,w4,w2,w13,w32],[w3,w559,w4,w2,w13,w216,w32],[w559,w4,w2,w13,w216,w32],[w3,w4,w2,w369,w216,w32],[w3,w4,w448,w2,w216,w32],[w3,w4,w2,w13,w263,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 385 [5971561028826072799,17371460043178172171,10479297231141821741,5533601002592007953,14137979975346549083,16103612085745147677,10049555051674300821,1014736942406229774,12878197576645330711,1832393512253985586,1263870045241713379,12912435264926388610,12286350515106687874,3324187760704822808,3102501360495746856,16177796556028693451,3908546687101182768,1380414988140882705,9287182842161998627,3472278058046462122,1349569934859906595,1288625646752969534,6769529374203110174,2536055666262532807,4487461411818449707,7125853745247630899,3184804921957132843,5581612787276071395,12876973439629517598,12286911659369917938,16407015809531900728,12261962668279016993,16221457750778176299,2536057548527779377,17734660114447775275,3895105571098361629,6358504755431358367,12879367836049132305,6372024873514120396,7053499102607793651,8749914533262471392,594951666]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w4,w2,w13,w263,w216,w32],[w3,w4,w2,w13,w528,w216,w32],[w250,w3,w4,w2,w13,w216,w32],[w507,w4,w2,w13,w216,w32],[w3,w4,w615,w2,w13,w216,w32],[w505,w3,w4,w2,w13,w216,w32],[w508,w4,w2,w13,w216,w32],[w3,w4,w2,w277,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 418 [9902838004993564203,7922360739088764459,10871611907502432153,10799386592539439932,2167044042332905000,16081830009258352435,11534152038432849302,3145803029704292480,16361915326135061265,16375441337222034081,2934291469875147425,14180903789538439203,14043310167224958132,17477215786030718762,17374263878622116205,4463686339219681117,4450419767801228136,12830247551204534979,1156932806062596581,1433303958109099566,1577418826354464177,6585420324079006750,1312481628149145696,4689448757996860993,16468409582578053902,293946281289236752,16365602435190534310,17627344802445079712,16075113179601640561,1237384631821603638,2184129130550857290,296781152288189249,3333561132004868324,7922723668562666166,11952344380859343642,4841901983216639553,3910356618564741916,12878784988114597599,16369514495414678732,16445560294566207041,10036468195080674870,70530187]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w3,w4,w277,w13,w216,w32],[w3,w4,w278,w2,w13,w216,w32],[w3,w4,w278,w13,w216,w32],[w322,w3,w479,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 1331) (nx := stop_x_6) (decHints stop_P 173 [4487461411818449707,7125853724309665331,3184804921957132843,4802771526717686243,3126680246372393758,3906555150955602016,4747555748501567043,6770225385530727988,13971061358904773412,3116740730000105290,7148307852692731435,16336295558856797683,16087389337949519425,302618876886008742,31000631795855106,16824005968273149442,8208262420244917025,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)) ++ (stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20))))) ++ ((((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25))) ++ ((stop_d_7_26 ++ (stop_d_7_27 ++ stop_d_7_28)) ++ (stop_d_7_29 ++ (stop_d_7_30 ++ stop_d_7_31)))) ++ (((stop_d_7_32 ++ stop_d_7_33) ++ (stop_d_7_34 ++ (stop_d_7_35 ++ stop_d_7_36))) ++ ((stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39)) ++ (stop_d_7_40 ++ (stop_d_7_41 ++ stop_d_7_42)))))) ++ (((((stop_d_7_43 ++ stop_d_7_44) ++ (stop_d_7_45 ++ (stop_d_7_46 ++ stop_d_7_47))) ++ ((stop_d_7_48 ++ (stop_d_7_49 ++ stop_d_7_50)) ++ (stop_d_7_51 ++ (stop_d_7_52 ++ stop_d_7_53)))) ++ (((stop_d_7_54 ++ stop_d_7_55) ++ (stop_d_7_56 ++ (stop_d_7_57 ++ stop_d_7_58))) ++ ((stop_d_7_59 ++ (stop_d_7_60 ++ stop_d_7_61)) ++ (stop_d_7_62 ++ (stop_d_7_63 ++ stop_d_7_64))))) ++ ((((stop_d_7_65 ++ stop_d_7_66) ++ (stop_d_7_67 ++ (stop_d_7_68 ++ stop_d_7_69))) ++ ((stop_d_7_70 ++ (stop_d_7_71 ++ stop_d_7_72)) ++ (stop_d_7_73 ++ (stop_d_7_74 ++ stop_d_7_75)))) ++ (((stop_d_7_76 ++ stop_d_7_77) ++ (stop_d_7_78 ++ (stop_d_7_79 ++ stop_d_7_80))) ++ ((stop_d_7_81 ++ (stop_d_7_82 ++ stop_d_7_83)) ++ (stop_d_7_84 ++ (stop_d_7_85 ++ stop_d_7_86)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)) (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25))) (LevelN_append (LevelN_append stop_l_7_26 (LevelN_append stop_l_7_27 stop_l_7_28)) (LevelN_append stop_l_7_29 (LevelN_append stop_l_7_30 stop_l_7_31)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_32 stop_l_7_33) (LevelN_append stop_l_7_34 (LevelN_append stop_l_7_35 stop_l_7_36))) (LevelN_append (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39)) (LevelN_append stop_l_7_40 (LevelN_append stop_l_7_41 stop_l_7_42)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_43 stop_l_7_44) (LevelN_append stop_l_7_45 (LevelN_append stop_l_7_46 stop_l_7_47))) (LevelN_append (LevelN_append stop_l_7_48 (LevelN_append stop_l_7_49 stop_l_7_50)) (LevelN_append stop_l_7_51 (LevelN_append stop_l_7_52 stop_l_7_53)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_54 stop_l_7_55) (LevelN_append stop_l_7_56 (LevelN_append stop_l_7_57 stop_l_7_58))) (LevelN_append (LevelN_append stop_l_7_59 (LevelN_append stop_l_7_60 stop_l_7_61)) (LevelN_append stop_l_7_62 (LevelN_append stop_l_7_63 stop_l_7_64))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_65 stop_l_7_66) (LevelN_append stop_l_7_67 (LevelN_append stop_l_7_68 stop_l_7_69))) (LevelN_append (LevelN_append stop_l_7_70 (LevelN_append stop_l_7_71 stop_l_7_72)) (LevelN_append stop_l_7_73 (LevelN_append stop_l_7_74 stop_l_7_75)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_76 stop_l_7_77) (LevelN_append stop_l_7_78 (LevelN_append stop_l_7_79 stop_l_7_80))) (LevelN_append (LevelN_append stop_l_7_81 (LevelN_append stop_l_7_82 stop_l_7_83)) (LevelN_append stop_l_7_84 (LevelN_append stop_l_7_85 stop_l_7_86)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 864 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w28,w314,w2,w13,w32,w241],[w28,w3,w20,w2,w13,w32,w241],[w172,w28,w3,w2,w13,w32,w241],[w28,w3,w375,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 289 [8902626333972720507,12818787617335896894,68089125407838443,13093687472220540672,1080880795886941670,7745183479346757872,13465318113712827259,7736722025195720934,15552812641297229118,6601556859395289289,4497736324522362923,6601444775157398795,9648593548215725835,14318554927870073707,13499476900413159095,16192323788383957733,12875997839845538992,6248378005073213120,4497757170048884331,805699080140248757,15399468147545082813,8952327492836901067,3133563900322806571,3110647223548591483,4407683916234435389,3151159908950137708,3151160447165723320,6582867767331785515,9710526722618399499,7714150552676543340,3155631543279119147,6560437398614518731,7785435177941703435,7812666864033278734,47946538946091]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w378,w28,w3,w2,w13,w32,w241],[w28,w3,w2,w302,w13,w32,w241],[w10,w4,w2,w23,w13,w32,w241],[w314,w4,w2,w23,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 319 [8875323259599158333,804942753862265661,7718654152313343531,13636718437671316331,16337285646785491170,12957616795439654592,12957616808305873586,15976182942774248402,14029804335251108531,12877445767642923190,12876329780755097282,13170426240235390658,13241399527114977977,13242473818442872758,6250352783844095926,6045718955205966638,12731925415049129038,2205389888162616562,12876555277010168875,13597137692888839878,12877681080683379122,16983610424596809410,3953113181501635,11419813608632347147,5428512058619180986,16498010046698553358,598748175121926997,8866075717450488400,6786746922084460469,364434483345155387,9937110863814733392,792764324309285755,820796392569958584,6031819314078020597,9245620783748724725,22811988520464561,3096225154338226917,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w3,w251,w2,w23,w13,w32,w241],[w3,w4,w20,w2,w23,w13,w32,w241],[w3,w4,w20,w23,w13,w32,w241],[w172,w3,w4,w23,w13,w32,w241],[w3,w4,w128,w2,w23,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 374 [8886718858124041851,13894141076146992430,16081364765331288274,5827417184762122832,17420165017433597874,1004954588263621901,3213601956137171749,17658035586706910236,13065986535182431532,13387952780140172211,13963061829363167948,2058179122989175494,14248082682206851103,6104052002757927673,12882459699547822638,11912802443809965236,16910172888631029338,13135649864262827601,7851246651400932260,13112886424142918731,9358299366025809498,14470599608473154906,4490868058814073042,16513607613767101581,16896655700786107569,12665799162205657809,11974873122605851827,17334882019948410415,16522400492723088071,13065986760069397424,5450451441352948659,5412863781815837966,6103853734985721118,6794606877691565371,12682675985588311226,8570432574422301451,142280754812985568,17639672631851634911,6554244197548464385,16162068797394427979,21186192391582896,340667342768508555,59386]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w3,w4,w2,w291,w23,w13,w32,w241],[w3,w4,w2,w291,w13,w32,w241],[w405,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w402,w23,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 308 [12491777807744283365,6863237747542023727,12882459699547822606,6531725100516033716,6102911562924014350,1116704363429645131,10325439693706930896,6615589548502770864,6608439785892401061,17718595751043458491,14174150473093145932,14035407597029804242,10173165843521789784,6031775786007184940,12462782768601085371,16116765544289711691,6906584442917403200,3940551795280350049,6796652377217412538,13073333625716174682,5443809115518028628,5443460291313657212,13023760193736887179,2187287432316400829,16518818478562811467,11700252761167094961,5404525211795251230,8905790200498665456,2242396456593850873,14263147113841994128,6881371590524973131,7255456361394990325,5450686280389222475,144826272]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w3,w4,w2,w402,w13,w32,w241],[w626,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w680,w13,w32,w241],[w681,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 329 [17650979727412345568,14523150889502284256,2202294958860009975,12734781925913170400,17633364107636751112,12955233573668053066,16117040990918144964,15829512996709403041,8858587797961704252,11009467723263379631,5420942291991251340,16478753554176101179,359971537361878448,10511435134630009312,5404852510224259614,2207291907831542240,5449604802221880288,1026173805520435787,5450168789233443809,4018209467970370123,15802622990263829372,1996418289012816715,5425488116467413323,12746114156742381043,2561203145465346867,5425485556243041867,5443880304600959755,4273436094454516620,15716983580279917371,13020552534321466955,2182854022424898356,5417331392678601697,2178117361010467102,16362108639549570635,802]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w3,w4,w2,w23,w538,w13,w32,w241],[w3,w4,w2,w23,w302,w13,w32,w241],[w3,w4,w2,w23,w13,w216,w32,w241],[w3,w4,w2,w23,w13,w216,w32],[w410,w3,w4,w2,w23,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 421 [842379309963604704,5533517422087168080,142238852553723083,9286234738962095872,4949842397941468663,10330078093023397451,1192199380954469298,480431538379504700,6498219326705718542,6608394723362036666,967266133379230270,12849015121480719483,3288958461946799447,16876410548807580079,12817157653577118512,4962214395738010802,963588023070341690,781081661079756272,18329381898944121390,2164593198649535261,10932928034525367499,2204426603029723515,5450686647829987482,3359866435183523322,12914815525340795103,11867912640623430564,11761722966160407280,6728153189620308955,5623424377855586783,3318659248476053674,16174954803071156319,10721324227833310871,13111351324788559903,502984761684700287,14924382153956061551,13969926325977925372,4217889065030580785,12684582461276560880,3316592122407159992,13414775433407843850,720763822115037869,5520483958086872878,5621030004621876409,5394461460471142394,279376046340483658]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w16,w10,w3,w4,w2,w13,w32,w241],[w16,w3,w4,w2,w13,w32,w241],[w3,w18,w4,w2,w13,w32,w241],[w154,w10,w3,w4,w2,w13,w32,w241],[w154,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 370 [8897720508126870357,12167600964616905997,818541725847194506,9274613247448757221,1034861303389272075,795818498965628171,14471627037926606936,2186436977468425671,15891910842174260491,6029435402869918607,16353667323598286606,4491708068567990245,3338787903313307277,10439075108706032651,5717423427817627533,13500583750945617650,16094754908118167781,16547624593485878432,13887061350736707769,818447023709993815,14479275871148499125,806352900093686539,13060023056578372894,17896830721998921296,17337885499339443485,17513928974566922676,9226517868292194528,836559032150964394,13261835021311672502,1009000794966325504,13387118655012327903,16162607588826614528,14523137489210759408,6889396956549623704,12712850285730872164,16155482482148613120,2205689794701355262,6970639410364584416,13886861743358074635,29394145752333443,3165273117151]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w3,w68,w4,w2,w13,w32,w241],[w658,w3,w4,w2,w13,w32,w241],[w3,w682,w4,w2,w13,w32,w241],[w10,w314,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 342 [2157259270776555696,14523150889509314765,16193730996333492999,12744375440172430256,3512157613178686208,9361046294031954665,2161921464232243385,16170288940144139787,14090791486890877747,4255407637367604024,3618839710412125107,13447942975127235342,3102478987195203088,2167325564285823914,6787453701925843426,3119655006081233714,16216241847736666923,4017741979831709219,12933348790738929859,16409915498650514235,18238999268259247025,11723119571844509923,4049496041789985466,1382801774135599390,4259933706842661662,16984736335536567611,11886419245665033808,2157419801049551327,1204184611275086029,13498778120477980027,16696302300138833166,17357399976571141003,16865400852821581341,6354104106871295480,351807990903529951]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w10,w3,w251,w2,w13,w32,w241],[w10,w3,w4,w20,w2,w13,w32,w241],[w10,w3,w4,w20,w13,w32,w241],[w172,w10,w3,w4,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 332 [1005929722853801851,16697026208329596403,14048932118105099856,6636014671932136633,1004557465849462124,6808127573024874483,16697043759981520821,3521552060292632784,4494364687759707567,15253937526237075837,3441583430708170231,822844513741508508,4277209889826499372,796639185664850747,3193520599503323317,13443135330422403295,15485050026537106267,6179132983538145200,12167600964684307109,13117749912126219658,17507055026549820288,12951144511685309893,6031792208786832219,10209391390382595083,3390736312868155147,16275828402249469437,14471693774107294550,13972573271914004053,16972322922784164693,17861803167761223352,12890825927256608285,813756577563850075,13423835531247833269,13050881228618642622,11321469699454483280,16081244109178285579,71583575134066608,16513607613767101532,7192642183045]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w10,w3,w4,w128,w2,w13,w32,w241],[w10,w3,w4,w2,w538,w13,w32,w241],[w10,w3,w4,w2,w302,w13,w32,w241],[w10,w3,w4,w2,w13,w216,w32,w241],[w10,w3,w4,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 453 [13478724705301868619,16193549773141216139,49795438524778944,12685427249662042635,5404525211906186251,13365436710916059360,12220473330051816599,12107008277067701248,9259599505639840906,13025761080778949023,4928135035689222156,10055136344991118859,16155553126403554320,16163431916312233200,13388128110734048145,15784551205106436964,5827775212868797696,7812737487886552565,12751954992290092395,15364939782190719455,2041036692592493645,13500583706366030047,17496721715457217765,829991273061151501,18354514066222740184,62520385767959053,9363510678428643807,4778038602821847818,2157708056030558340,629045853817080623,15820509664858114955,11592340267654658267,4548055885437333728,11079687279332802223,8931497862787217787,13279858001482195433,597693550027726720,2159592629664803720,9664476265597236702,14668474606422384806,8060332880897545417,17887665302616171619,16069839567323959069,10055131190296249553,1026625020238992096,2160304911593467742,3413337294052516031,17899150028493152412,16130995692970487325,17230193694199549425,8993778900470]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w410,w10,w3,w4,w2,w13,w32],[w29,w251,w2,w13,w32,w241],[w29,w4,w20,w2,w13,w32,w241],[w172,w29,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 271 [2203351108802481594,11293068537881060074,7237144829184231756,3317095236840752228,2158878595138457081,16149517040256016462,8889552226383683457,1043461186235612062,12871071261893807723,13897851712379023843,3331370645725122041,7491621977659257759,1034619612946675385,16625571542385157563,12948384080288200624,13276166597840073654,2318777323389956326,4624628164717642463,810149931125749777,16072014875080327903,15050891213790713602,4289084599601937169,6608263479882165745,7744902160460790574,291338949113035627,13740677192677788420,16505247704535863472,16407148603576636339,4254559206100952755,1202659339066608430,15000911320861642251,18548]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w29,w4,w128,w2,w13,w32,w241],[w211,w29,w4,w2,w13,w32,w241],[w29,w4,w375,w2,w13,w32,w241],[w378,w29,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 306 [69771413246686432,17778376895602858464,2204088905735170919,3313154954555724256,1009615193011106864,3310566533784236043,13847989086293516112,52557390439035872,3314371007573608222,10860917782819889153,4661420092252731771,49558484910584891,18149525055761068299,16149510786784026624,12990354807168966289,829190865280499888,13284223886850028000,1995553688463455664,13218260074445345211,12788840520097011824,795830343380855575,16279208709022015835,16244766442782397360,1260692383351638900,12760582011153854907,797536716620240823,3310393369967178209,16190688535861322017,1013504615090555671,1563050223937330699,14848564651381972504,23]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w29,w4,w2,w538,w13,w32,w241],[w29,w4,w2,w302,w13,w32,w241],[w29,w4,w2,w13,w216,w32,w241],[w29,w4,w2,w13,w216,w32],[w410,w29,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 297 [16193587466545949547,16625566043484457904,17561421398506125236,4676628940808141671,206949027089154783,12698769348903429048,2178410621110927843,6248379308674638768,6177547100874935915,12788901790973408571,4175882162499937975,1013563565089173051,8378698870789107979,4689286504220426001,1241651100356382784,16073359921061578516,1362864504047338514,12784478790119502569,4907113035637750678,16069148116230648289,8642821036353392386,1233427419864187361,540176731420758340,3311855325199470526,9177938563614367857,206959493919137942,16069284572056182557,8643217205747384338,4966202342494868704,16806870926737506055,9530917662652721138,1504]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w172,w3,w4,w2,w232,w32,w241],[w3,w4,w421,w2,w13,w32,w241],[w423,w3,w4,w2,w13,w32,w241],[w3,w4,w128,w2,w13,w232,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 320 [7744902094637652917,291391519833418619,7714860494740327172,6031792414763955563,13276166666558794654,3310343516620828902,12790469992731329697,6248380026273600995,13107087960874225259,7749687240923436003,7727679012453772156,13527604795755903038,12973737770449353651,15817518283157703496,574702310613261752,9786567228989049668,16074394209873285343,16553917292387713058,13314532511993740210,12951142772192294854,3311474712356381875,12919661074886576930,6044872921232135862,13420281854634650526,5418443830693441766,4909731828894841438,4631073410803303594,14319117479977025551,5533600889866532528,4270538400689900747,861485305506867982,3311459896909870004,4662423995752123234,5423653912006234847,2163822050952752628,16100450315324141684,1826]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w211,w3,w4,w2,w13,w232,w32,w241],[w3,w4,w2,w13,w683,w32,w241],[w3,w4,w2,w13,w684,w32,w241],[w3,w4,w2,w13,w232,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 320 [30253592526651579,5440961825997732676,809305752345461940,75412272927878644,12747792650593371230,906570756673817420,4951249571787574084,2163710300744102987,7710244209532907636,12699652999281553515,16407148612087909896,14319132037157996211,17590562127676171960,8579885378084058123,12951142772189475761,8350711846692141832,16155778890067091003,16407146767580575411,2192054953254968147,13313639316714110523,3739879704204064710,16083674658758135403,15050804710519552546,13491582974473997887,4266848092293421883,1025452421015462715,4292514567889379,10677638757859848462,5520490981947132750,12623099238329259209,1450967419704237903,4692263592545611806,10019949798892979168,17696944]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w410,w3,w4,w2,w13,w232,w32],[w645,w3,w4,w2,w13,w32,w241],[w587,w3,w4,w2,w13,w32,w241],[w314,w4,w2,w13,w63,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 239 [8278881343402578912,1143932055832120756,10677634356839972928,5520490981947132750,1309971909644780745,4674889282872189668,6874684961900297360,3964608059777895268,17429032676003376566,16797867942734192640,8341729866515059649,3834038849981273312,14394411246534013820,6639114218136866359,12674575807162671955,2586506731535277872,1293432365226648350,8877191029882507491,68977566124664757,5973942876360664320,17298078055718166139,3318580083841499136,17574453125001175263,271579631398413]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w314,w64,w4,w2,w13,w32,w241],[w314,w64,w4,w2,w13,w241],[w314,w4,w2,w13,w32,w313],[w314,w462,w4,w2,w13,w32,w241],[w314,w462,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 342 [4253843399556444240,5768753911605736827,8876120475856571136,5827663350429446238,4146387259243264,12682452531182332401,16535998477578752743,3310956006828180466,3338821335026153219,17428978875215401679,10018451228783206188,5830949740178266037,3665653238241065758,8299561950590797061,16696302299506486512,3665714536121052407,17430534942735936762,16983607588871976236,16695377158932127824,16077384159485393746,7057457082935544882,16506243833320830495,1294256088759079409,13104161943528869456,5830949740178266035,13068810280357782784,17522926576130004711,4274958047938867425,13191571147502515477,1293059189285302507,2237751355528018811,6131339732234346257,6752544374438035473,364434358761141627,1387916936321334096,477123462480943775,6808126416849395568,6359890816842723813,1280]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w172,w314,w3,w4,w2,w32,w241],[w314,w3,w4,w128,w2,w13,w32,w241],[w211,w314,w3,w4,w2,w13,w32,w241],[w314,w3,w4,w375,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 436 [13497487899531915493,827267513880301749,49551738012396411,7714168143247773195,1033219756940243429,17646526236676449643,822784720471572355,13296514814926588779,13285068681843357830,14654790739175858048,6889501053621456075,6220807765891634772,10019947210053301916,378548178312110219,15289140996138340240,16787924878379336415,16149378234192425184,17450868976009797696,4818693324005157632,13164038665113417399,16072849429413095783,13740764695388712770,1011413118488720926,1526140307076000523,13065141190040486527,845475013655049556,13524315110021344752,12731869689474954939,12754393512252846307,5518260554315337918,6968773188873079628,17942387790863446240,49785890683289101,16141168109470878478,59441763261296112,3317860031072054775,6562026707589574880,15476269310278380349,5441814692585878291,4448909309774968907,13483314454610688091,1995582153138736049,9432523441072891918,12817545743432887799,12760868942306285494,1734182978380832277,16245012768448452352,112]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w378,w314,w3,w4,w2,w13,w32,w241],[w314,w3,w4,w2,w13,w216,w32,w241],[w314,w3,w4,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 353 [18433608531842478411,5971503844657558829,1218137300496227864,17370634112396782443,14029792224157368777,13021226709083932102,15820498090972352688,810381806832497627,1013504727475510027,12911247333550131979,1563130867807621297,2168220484830432792,5518260554309846808,5994573036996512588,13308228546282329681,2143070053093028104,412361549785137203,12683277856124373327,13478072274440469259,2162219363083354384,13164277957442671089,10456962195717323671,1526141677930066305,1418980302099914512,1252353640645340657,13155084885109825556,7834376918660848828,3534769777103758191,10018451848030580966,70120298856289248,4819123115697500384,2161836535168496864,3166839782674295281,5052485731720192745,1567210827213043270,3904041864099014640,18828804]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w410,w314,w3,w4,w2,w13,w32],[w563,w314,w2,w13,w32,w241],[w16,w314,w4,w2,w13,w32,w241],[w405,w314,w4,w2,w13,w32,w241],[w645,w314,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 362 [8133544752527694827,5049378037706224,17818015527574876649,14684946475873595409,5113498266742920393,16180035654915630758,16141174971980373907,4818937491788671728,281865205412920032,12747359445248787998,7737734906463630310,2191949345223468318,7124513195120705551,1106581948637523445,6818262575516545216,13319322434612849549,10821580698305896022,13127429759290729183,16793349202785362655,10439294406231053855,10231489708506951260,17932541408762027311,3452305951893282770,3314603616066543197,6800383685404130790,517350332336869599,16858487926142078454,13098632344305578165,17344716017932115542,16088878702804743981,9664455840761951602,818629143391325777,9860005112731491339,13117691786676231198,13290931223164554112,9690613294986452560,8905499655617082079,1038751375702411193,7021363736189563615,16163947370746617614,41629231587540560,440888404715737289,17574458641975261024,442490013485]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w587,w314,w4,w2,w13,w32,w241],[w314,w251,w2,w13,w32,w241],[w314,w4,w20,w2,w13,w32,w241],[w172,w314,w4,w2,w13,w32,w241],[w314,w4,w128,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 378 [1707281502253552917,1017095393195243185,1013664918045356767,16552225095948898320,16653840698404716113,1536130241562538257,12818667836065650462,7714238582312816871,68085822606679886,12614014043776094020,12970638781330088881,13478811550087860710,12747075791466247141,12962399756984837815,1039134205686494134,8068748211002482235,2282499720138997829,17574084879510867446,12485257944966887213,1219614442582803167,9430277846953057851,6608393698459514694,13165912556057978549,5386036031536361955,9302891877129646144,13050986492568057375,2191949357261733462,17559788626113150523,4952821042566133549,10227919992591146763,16410697987465801951,4653027057757928325,12325318699204480780,10583205334525567711,7382208371986658658,12738338531521728006,17775927310522743702,17350412855387187968,905233781717813504,6267516310153906873,18064944019661341620,12349427293222816045,17602529391587456543,16116991084890668871,17614704348010083474,17298173122099793421,17294094176708679981,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w211,w314,w4,w2,w13,w32,w241],[w314,w4,w375,w2,w13,w32,w241],[w378,w314,w4,w2,w13,w32,w241],[w314,w4,w2,w538,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 344 [16140145379553500939,12738354011501016978,15254883030029504006,792902446072191994,1084267319707180929,13117856571890465168,898581787776517728,16203833330751017145,18075620178339102879,18067741174558644269,12325067954573035821,8396825664010894008,1004836735973523471,11037743593306544911,8436064752456097,12788840524385513857,16221503492054936343,4259866621517096371,1156895960204554555,18307448121993336592,1986895667265410817,13164329236828983659,4256943649367126294,8142790571005440225,18256254843601924321,2166766954633562891,12961741305542283551,13213017181957198309,1295313835051256688,13034942696000680673,5787217537552551435,4286035325166185278,4676626741785750334,3310959067281638767,16406678414381024488,4251929886640193857,292129322814]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w314,w4,w2,w302,w13,w32,w241],[w314,w4,w2,w13,w216,w32,w241],[w314,w4,w2,w13,w216,w32],[w410,w314,w4,w2,w13,w32],[w3,w4,w20,w2,w13,w63,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 417 [12746800265478610539,1708243836179534779,4497757078050204539,16077167731493889713,17372429343547006610,4689970400546840849,1241651100356382784,13425476338947147540,1010661390063906293,3310701176811507937,1292921089395478794,12761311359006235409,8905500386688859030,1842353853711880201,3039350418287223108,17357285282242492177,1418980511733379345,1242998149738585870,1086177236425498948,11025082024084838160,8932334804913508575,6498118817735052806,10788754850319868639,17949748186038931291,16109386381441869069,16103233934148781698,1080979556590885026,11736127341271777520,7057157185926595658,7059218627728295783,1084242645904475255,7021920015499524496,10432026002932331231,16505122301326444812,1083447712591876105,18001139773707710464,16553840642336563229,14631102662373693917,796146872611535708,9277631014826761227,5322626986166157512,13324887382429316235,811947401240531582,15351544043120146333,20784385445355097]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w172,w3,w4,w2,w13,w63,w241],[w3,w4,w375,w2,w13,w63,w241],[w378,w3,w4,w2,w13,w63,w241],[w3,w4,w2,w302,w13,w63,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 316 [8866403542654409653,815347133066214155,12829555820774077451,2158843686725664432,2186513406585988416,9277631014826745355,5463063044807950536,8412009305599107252,815184490935290696,3144320853482802843,8122086762373427899,2860572181154113575,12734411399907553915,2670123004980357552,13199532305171752741,13475612451473066864,13527439082797337378,14637397149423381682,8225021328077038283,3326104635121181407,8854276986573098507,12817828320226713778,2894042020734153184,2841244393357052702,13179063158615106894,6608394043369923931,12834866542580486782,8875665551254518572,11736135128098022373,1365120944328036911,2489163157559464162,72722962262245]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w322,w3,w4,w2,w13,w32,w241],[w322,w3,w4,w2,w13,w32],[w64,w3,w4,w20,w2,w13,w32,w241],[w172,w64,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 318 [11009270942870401072,5419150742726130060,1385758145162980851,10461470371073744944,17302294938873094174,3400269456677542701,16155277251558900528,2234545036211531573,16083395366012006045,15998389922171008178,137734665883485855,3310281163366448926,7400191296423714955,11181869246961704860,14937143350667272288,12663864927978763624,5646306374029811622,6159740647908465108,3311565562988750477,10045482063813801643,3368326157038976395,16946472394094063845,6537748584054437387,7357806403301369902,50859786004868600,6607839342938293424,5815656437950233525,831911437882039819,7733842463509196278,5448544043878001708,1032366329757911819,17718597612039495446,6658110522012226947,13097276272724478856,7380324434170971104,1672]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w64,w3,w4,w128,w2,w13,w241],[w211,w64,w3,w4,w2,w13,w241],[w64,w3,w4,w375,w2,w13,w32,w241],[w378,w64,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 372 [13478060786472128139,17717243663931689728,14684881624867216173,17853077067080461488,1090680067109981229,14671861959895206718,3311202256680696267,17566786087443388091,14042009145573944365,819864807650569723,15038583740937126623,12734785272091273325,16198372468745547776,5827852431348513713,16937488288878474507,793175253956693515,17933349981444160992,14684996953345884973,6776786239039270073,15476272476862185656,5440401824355988259,10210559896270764107,14041986949397601243,2895287582721780670,11203771890935167947,8454077896589453751,13308853278667366178,1018007795009749544,2886296925204804135,17564601818823307851,8875675339015785773,2370338210270982670,2934290918118600183,4403995774696983435,1660503673299364972,4448915258507135857,8769083717189045771,2453092366385095323,17448958310165979659,10752245037]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w64,w3,w4,w2,w538,w13,w241],[w64,w3,w4,w2,w302,w13,w32,w241],[w64,w3,w4,w2,w13,w216,w241],[w64,w3,w4,w2,w13,w216],[w410,w64,w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 354 [12951144028116291211,4252436952424624139,12889318398789203424,6188151517399171083,17057889137973834720,5815945968473005920,3312132043059742494,6035357197263615069,2786282772932356948,5778238366023688243,13670354731571428155,16511373105272935741,6322124563935640753,15180239124439378357,6714288860788654637,15194901650501843122,1020297171394780759,2157258078981660719,986303426943574189,990141066154991803,2015044237435649200,779931551662082992,17057786883914576059,3310968957511105425,16072092264774006540,14041978115483106258,15194899057949736639,3301947172396916515,2319331193898852133,10236557716465379510,1065959741363781851,16135603552514733792,11294105851043647442,7795157429789855435,17501796422627943135,7341675966963334701,3310148959691011040,13324900817337180270,138680201976474478,16099806734474529630,9683516414365578034]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w154,w64,w3,w4,w2,w13,w241],[w626,w64,w3,w4,w2,w13,w241],[w645,w64,w3,w4,w2,w13,w241],[w322,w64,w3,w4,w2,w13,w241],[w322,w64,w3,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 297 [10100993963989139632,3312814892460383417,11398034241675316110,3311213226811414102,928549925934774462,16348029461358185374,16806875475929792014,1093804638072614386,9435849409254519519,12711530691390094347,13387966678067884032,13046377325509835671,13740729526585854800,16073063399136723168,16811706455315842354,13285068454210091397,5561365410064270976,3312058428489964729,16096111797104326302,1084811632827918066,16806876382688026112,14830887470683995729,66152375292646339,11082121538550887135,13598886116982356859,3310341488778600236,2699612066967379871,1000607868408487797,6775560008956373950,17987017276107125481,18356376171479293741,16082339834494970626,3388431159828328451,16860683089032900608,4629123189960621554,7423022215286031327,16207942643009732086,10393730599514665055,793723591215411689]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w426,w64,w3,w4,w2,w13],[w64,w3,w251,w2,w13,w241],[w64,w3,w4,w20,w2,w13,w241],[w172,w64,w3,w4,w2,w13,w241],[w64,w3,w4,w375,w2,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 328 [10872497642307322608,215810954988415774,13852495113717075936,17648683791478026729,16077385916367896109,16127423223317789938,8867248448899619843,17057299942901003630,18303718631880310448,16568811185963520029,17299416221876050386,17321147494587342381,3310340004447719213,11546664239215040095,1034619436881141638,15543554783077983675,6179132983538470072,17657240117710458174,16048836220341395773,16072081205335506431,6349601305939382017,6130488756130549259,13236286772091217339,16191860260312496048,14293400289915485872,2184774353434905445,17307304130107162104,6046151021128049979,2442371025366869259,13703875990241712910,8637201156856252424,12866430912771859503,16072937719062378624,3317889292502611475,832799395030764408,14671456033956475522,17994144455639903416,12834992812331622461,6282871065000223214,16192423632582117202,13157520828853936]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w378,w64,w3,w4,w2,w13,w241],[w64,w3,w4,w2,w302,w13,w241],[w3,w251,w2,w13,w32,w313],[w3,w4,w20,w2,w13,w32,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 305 [2815839430407925938,14639989286645730235,12731878123780115211,5932663525089524924,12867133746068785931,16193173796284326528,17005361236503133649,804792895231699179,13254161846008590862,16999838143310317001,17504135002053457346,7617035202454069565,7418236892797049709,16078383944415706576,13514829704602759171,2799471622440595685,12379158956218227659,17447488880727536331,12880644556172308797,4463888578773130832,14878580263337506209,15519191541140744117,10651267874972053747,15811253395135912905,3529013476164046653,8499107741615703903,7812673274073410668,16553840642370147087,2034937783606690814,2065494694183144827,13973011702095598565,6948231651492765265,15826246867907117008,16117437370965085626,7132189035831144211,1314472882802942714,6430634]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w172,w3,w4,w2,w13,w32,w313],[w3,w4,w128,w2,w13,w32,w313],[w211,w3,w4,w2,w13,w32,w313],[w3,w4,w2,w538,w13,w32,w313]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 278 [13437514073028582325,11574267146890722727,6534084084390568927,4490909331848365566,4465932945981054492,16880122498871978546,4464514046304669185,14064173054465650786,11059600096024983520,10596739677407998735,17564285499287396382,514500709431300413,17567903174006619146,2584967982016867441,513144993497103875,2584909986851891998,16182064514793684488,691225006001863601,11574882137761966606,16135846256195604128,3358064698235686194,18057779267774616335,282088547180741181,4465038362713123358,8637997409484124338,2162824562756531433,7469168571077345769,17565098266004153766,13176252469313921084,68182156904061]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w3,w4,w2,w13,w433,w32],[w3,w4,w2,w461,w13,w32,w241],[w586,w3,w4,w2,w13,w32,w241],[w641,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 397 [16204846431149491904,7824663083265020400,17984783811412242681,6999683900926618672,15149541952543931894,9384922121722799071,437761715610710496,804752399545588510,5466045840534220363,16071958434342980539,16875182082494611250,5439305103084030770,3737754097302653836,16875764207994454290,16479572494857743411,5998217727603588594,13020949642305551947,13273198212844479667,12818573542848510132,13023764385795193787,16083375792132792699,12519650381738945075,14895883056169335515,1419174752386794168,10029163131439147835,840963406574827698,16945844438691592923,841814740717734891,2355804727686138859,13741519002977350379,2104270828519336098,3596750689658131889,17527438596685118968,1671032964654533154,16943109412240823058,13104091572645639507,10127488955441463579,3823920110870665153,6608207317348510485,1145528093509377461,2186355880420978160,12836019685617785643,3972863051890286905,3739451026694151857,4108513]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w643,w3,w4,w2,w13,w32,w241],[w462,w3,w251,w2,w13,w32,w241],[w462,w3,w4,w20,w2,w13,w32,w241],[w462,w3,w4,w128,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 404 [10937426060963940528,12847413706133916044,3468399618804092452,628445699377967328,12892044349055679408,1259198436979252889,16151011274470399495,16082356737636241969,1711785039232893251,17357291311385719473,12746826583329809213,12811505883659189075,6876009799177201593,16695604486157166519,13669188759381971920,11177460513358657229,8500200559357303705,13911871502422369553,9421929893649411222,3548475948484225809,1491592935719955329,1752197378030648824,17396943246665340740,12778255021724488993,8072520178607699989,3683308671919162161,17402506066670362853,14628280315113525537,13268488285356877001,3737788829092950590,176839897858450612,12889455562796937951,513166130410470155,11203596445279681424,3605823468196078569,8589259207199153027,8225577501623230688,50587263508519]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w462,w3,w4,w375,w2,w13,w32],[w378,w462,w3,w4,w2,w13,w32],[w462,w3,w4,w2,w302,w13,w32],[w462,w3,w4,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 404 [4301750648006971099,16089969743285138363,14441965559682381107,3764432610658529974,16216241848366873523,12932992013023325731,1255561751365601330,1070568250151453036,2522861191539413219,13527439105316495841,4890640037158206387,14391168411591450164,1070461490964936630,216422453750354403,7794724037528050467,12839253662135411564,13447944967968306882,7829159066401390096,16243400571065822225,14081683932330401313,13524561530121559606,6030572493775133619,5644916251982443835,14869677968115062203,12933049723038428203,6159635710093765431,12746150284113659244,12817840832191389488,15789147710525681901,4128794034595215630,4463317520982533067,13525118994083799812,13308946942742497464,486411016011287304,4890680547104841836,7824662808363055879,13365395129067203609,7784391419650587031,4890681256630425280,5828535337825010488,1020891517715]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w462,w642,w3,w2,w13,w32],[w658,w462,w3,w4,w2,w13,w32],[w462,w3,w4,w2,w461,w13,w32],[w681,w462,w3,w4,w2,w13,w32],[w462,w586,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 436 [1435309846846709371,15815475839835411219,1291174007225920379,16698988508160974827,9914816520783632886,2176157672202770839,16948033528970574715,2522861191539413219,12554421536496171059,16221415063322538674,1288660689920470563,16945691804996592158,4463264312591565582,4463924759835128740,2534475316411314612,13405820995345525739,845460372575882144,12917131919875574747,13405987595560815392,12732444136703178176,3124472373621682871,1289223497303956258,12734529328750047418,17357077822300306928,3131556551923005,4890640013368324282,17488383022020107828,3834060693363165965,3616443338327318291,16360308827833295779,1020922020564755218,3101623500009089547,2171264014936517546,16945691824639488481,3509202070131356339,858818792877142321,3151125403458595771,16369225081839938347,6142345520500096688,13138090738413923307,12731885821255138994,18352483700973809854,804996353749027753,12760760287148999352,1752990462469387989,8650045533680337073,289]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w587,w462,w3,w4,w2,w13,w32],[w462,w641,w3,w4,w2,w13,w32],[w322,w462,w3,w4,w2,w13,w32],[w462,w643,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 301 [13236610730774835685,1022511587962092343,1023783474121728779,16095356128880373808,18325778226331138883,2442391512435010308,1238792778437485854,3536221067793394451,15786765255854874289,1259634273604580827,1228090848367967099,1145340376260482357,12877395195252190704,8207112797292281429,4463122069375637282,17958520880668731764,6043564827243383565,10389807644066254395,17357933159129518942,3810063852182390077,3356272561948929520,14212780010990739089,4517712487764732384,3524931193816738594,12743792437766073840,12869453301626288909,2672075698969710126,11075170886286705410,103384450457630]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w643,w3,w4,w2,w13,w32],[w462,w3,w251,w2,w13,w32],[w462,w3,w4,w20,w2,w13,w32],[w172,w462,w3,w4,w2,w13,w32],[w462,w3,w4,w128,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 321 [16946678062356945664,15998389922199973554,16813330392462803679,13105623887995936257,796572752549737975,15293645901961825777,13372681606829260273,17488576546049053945,12747351544000350989,6123089335431051666,1755023259266577125,4890639946914851715,18154435495201732638,1034619438629779223,13237700765326239163,6179132983270032053,17657240117774342974,18433356966997779773,16075104023965140541,2185200053825614435,16553916186650938161,12733851509044521906,12727184691590536786,6564096605417782768,3310460564585626136,13447942619405948795,16504375169055931984,16504461981600575666,3366496259296141057,16105703764298754947,16072313387541277011,12541312066610137266,8905781303962976991,3357355504357953433,17671559603606689103,49652012176856919,17345344748716647391,32988366657085]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w211,w462,w3,w4,w2,w13,w32],[w462,w3,w4,w2,w538,w13,w32],[w3,w236,w2,w13,w32,w241],[w3,w251,w20,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 265 [16193540324250553138,1011506414210685874,532514420812722362,12829526646634184715,9524533081536623232,12817278166123844576,49552380847865328,13200456714872751998,846360564080538398,8885201706554538766,6043674432887042281,6187979219921210239,12726942178031195360,1287781533671445223,16072650245746583481,17057595690135828835,15977192439913771217,7736168072402042288,1287983579991422315,5903302547737746937,7734570293942203755,6031979592617014542,8965433562055745339,4497843046136384619,12819138235325967163,13014696194658398691,9037788843397204812,15555261448433897836,15929759291542262857,4283189205872483831,332550165484343086]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w172,w3,w251,w2,w13,w32,w241],[w3,w251,w375,w2,w13,w32,w241],[w378,w3,w251,w2,w13,w32,w241],[w3,w251,w2,w302,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 371 [10118317788887930805,7196503970400668779,15842736374426026943,13164328211594723611,4275010833086311254,16623831532488276453,16410945377582082980,16081258961483586514,13534356885606616593,5463181061850526435,15185403328717474775,4463374260512690867,2025631446442946855,13970234157615538557,11613402181288097270,3115694058496595905,13168854327126462060,1013563633259957682,11177003861436248379,1039335316691465441,11199445181131048161,1707111886152104721,8943608397902319996,4256943649361652860,14635767370925076705,13719054266701584817,4473695946659771346,14366320216799915675,15052932882122395926,15842303857376088755,1353809742377638764,14322539095919748801,6248376814120214038,6159532685185584747,14187797033010836795,10118317526629051478,10118318269945056475,7772046711810911035,17394940190525189083,12714751562649532221,12760605806850323529,11177007160289900227,4268124017688006203,19787443217]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w3,w4,w20,w2,w21,w13,w32,w241],[w3,w4,w2,w21,w13,w32,w241],[w16,w3,w4,w20,w2,w13,w32,w241],[w172,w3,w4,w20,w2,w13,w32,w241],[w172,w3,w4,w20,w2,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 372 [17996636500933592293,10184235447442828829,6137398230723104092,8349404675542476168,4300243402369980008,4463262828825129189,4268109602235461031,9591156121993166325,12175734305216820191,6850502585552592725,6664356975063292958,7553633391040302476,13498331915413411270,16662738847489807285,16109114041795917323,17679924577176698641,15615822004599387965,10211966597524565498,17475056549760314843,13086445134785427517,796675018492920518,9030185772678496437,6395638807460286687,6669090366024555550,13886017488054213773,796674001443079785,16549845197097065628,16090029620236248753,13034942693399377283,6877805026848518323,12952180863762590494,16072849453610153651,17574085515082483331,4289746790284752957,12214852061601872860,4281598658041132213,16481554278398004238,12733096077003110064,813837292778752848,13428226705811615925,13165348489664841392,12014098242732213940,2210644877799121850,18035691534535614283,32159805]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w3,w4,w351,w20,w2,w13,w32,w241],[w3,w4,w351,w2,w13,w32,w241],[w634,w3,w4,w20,w2,w13,w32,w241],[w634,w3,w4,w2,w13,w32,w241],[w3,w4,w627,w20,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 466 [11267025363048341983,16112919566346567158,18071453129332355586,14320654737914717501,17859517761747863225,13899387476254655005,2146473763210280441,15320234647800267178,11258013372882132041,14540660613476272583,152552637551463114,4463229819855425734,14314117771071043097,15304761385100173161,15077475166670681673,17926534064883621750,11276060723140887069,4944121830286625932,13889317033191005964,4466076475732313027,14085535067056946473,4464274234607783347,14538679282559130728,11345759829167826035,14035105047077231988,15873846437406328498,11302974290644409675,14316212108849226140,13902574438041111261,5389342945474300624,14193162342929980868,15872053376524459337,14618061807351225500,13505677128423557853,13158161261291364316,13891568317837590731,14104650282486217543,17566815675627553971,15797742644586477629,11316527861300268087,17745378997905943254,4358555211923277414,12469348331496018911,2440683011890273292,13890160908375965890,5013596261891497075,10655313438570695124,15511460603302106182,16092965801539786569,16105243183333447571,16100678488798562675,7769537480245297683,11736762345675495089,4907254093841023451,2445908086735117847,2445908110253044497,29409]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w3,w4,w627,w2,w13,w32,w241],[w653,w3,w4,w20,w2,w13,w32,w241],[w653,w3,w4,w2,w13,w32,w241],[w3,w4,w20,w2,w170,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 321 [13488530142969932587,4301985744801054195,16081830770987512763,10103757470300320531,12262048581577095363,4764234336639901995,1022942409149788467,16225961617045463521,3176925713738661425,12771042654677569964,4257225132126986996,6628473417574912270,14976458519189687000,13932748955467852570,11246387060826316314,17409809465005384177,4464117501000802593,10127526270719812553,15795033428879161539,15795051003548745139,12937449962984390067,13051958571595346488,4463878937007259874,3146374629642154817,16366629887707849697,1383202318822022673,6248378499738034974,7754727845920050795,12747080572568746846,14885486641530401251,12949172404241679433,16074396408899937764,78270355]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w3,w4,w20,w128,w2,w13,w32,w241],[w3,w4,w20,w128,w13,w32,w241],[w211,w3,w4,w20,w2,w13,w32,w241],[w211,w3,w4,w20,w13,w32,w241],[w3,w4,w20,w375,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 497 [11245052721337450719,11268920416121011701,12889262792404959967,5533601002290019021,14319695006051085419,13550759368441974978,13009645036753427626,11262178049594210488,2707753252389030812,17996634498066039466,12255619216331233341,9502445946268828849,1890946439851099322,11808346811741620935,14320336281732303554,17770085545065605584,7831650233080560189,5319992231061750495,8570699713167961590,15044767994641277919,11316592162012663287,13890298394575834180,4295480195639069376,17835344395033152395,10036476092409030717,4367432450013650908,12338530051529066951,14383681638444213215,14155346300058231546,4465217736375839866,13063547624565339274,12746511052581417670,12775485885743219635,13021226695549190320,5533529351942492336,3219278010535136459,2578513868844479658,16130801273958347434,12271082729624613283,14937202179926440668,5408333615098802360,1890946478758998964,839410381380799389,52302396900106028,4931492103969573805,3311915751049801206,7196604879609662459,14144065639609974979,16864903375379111410,14462337469458461377,8362802367144520317,828862106548675741,12137509551873858136,7755663337208595409,13464596558263490225,2831439328112262589,7132034061318202226,16481560665061735185,5409420276313403664,41185]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w378,w3,w4,w20,w2,w13,w32,w241],[w3,w4,w20,w2,w538,w13,w32,w241],[w3,w4,w20,w2,w302,w13,w32,w241],[w3,w4,w20,w2,w13,w216,w32,w241],[w3,w4,w20,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 477 [5452781951273709749,13022861650471643979,13928241920402481908,5421783185003070650,4425979715862073611,2814269341092680044,13020992684216758642,6492552467194530580,13259405699010547819,7731778190974014387,12949739244380437278,10055210551176153539,10035211326029345867,11247583291206053134,9817267623517414475,12949155221043705668,13251115488324041539,7769537557554942899,3680482917730695966,5419164874214988717,3535004294535476154,4463520960698469139,2241340683794992025,1289075421483830802,9502320011052544315,1720901762882359042,5862740993566302033,14749678140179799921,13632135241657535668,11835765147187637014,17410030219090014993,3681564651448035901,3683308693157163551,1859885349647524929,8620979830096180191,1305795136542875415,1419113128246580145,17400168494625197588,15399573001680040993,13863069075120189545,16130887261103732477,9430366409480693985,12961143389846494998,18154409486777531892,18209656118872153414,1106562644637863024,1005908320998770103,12798486072496861510,4465745499554628677,10033447896767118776,10036797074591440860,1031205426917394612,12339284327681065951,18285119429212353503,14543328965354662461,16950970496431954397,42179982052]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w410,w3,w4,w20,w2,w13,w32],[w180,w4,w2,w13,w32,w241],[w3,w4,w128,w2,w13,w170,w32,w241],[w3,w4,w2,w13,w207,w32,w241],[w3,w4,w2,w13,w685,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 386 [14590099423237496698,11974968595079224224,14542720743846339322,476550450022052288,8046813541551666143,11486960674808527460,3311915752633623620,2074765574374362156,884004102217534540,16865488866193191391,5322631012378335936,5321641353689042506,13491410466473143070,16407148586405137979,16086359852135474867,4272689752870006979,4810934722903273822,4921039161058986763,16089966208476709899,12745968357749768387,14750622161945669830,12991559621615602868,11622466539750114227,4950788400546597658,2646067865576950603,7729369097364093515,13059940970813371755,16407148612174941787,14319132037157996211,12987883308504704696,13021115210466112696,10032695765619133252,5599158297095245371,12890511862365697243,6044870722208880310,4259960762865345979,14319410023090645822,7724771467152836279,15795448519942093582,3797857521636625227,4313056718381337419,1025452421015462814,205283]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w3,w4,w2,w13,w170,w216,w32],[w410,w3,w4,w2,w13,w170,w32],[w597,w4,w2,w13,w32,w241],[w3,w4,w2,w13,w662,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 276 [4487461411868793691,4464303085619250246,16437599620954460444,14649282580812815202,4891274528544212164,2167565395992764206,3751749444072914420,13309342737997099236,11737663379601428040,14246033669806247348,7197911780305191360,14114076998133366852,14649282579789131330,11737590387077498052,7729456004997620708,4304098870274995563,12962399756988300046,4484193707559351270,2157642302020305887,3593694635499839299,11258426535391990708,16407146767580575412,2192054944665025363,8965413876487896635,16406867117211356267,4464346024096603459,16409062817112646828,17529168890429683888,4849740955843345469,18238]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w3,w4,w2,w13,w600,w32,w241],[w3,w4,w2,w13,w600,w32],[w192,w172,w3,w4,w2,w32,w241],[w192,w3,w4,w128,w2,w13,w32,w241],[w192,w211,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 345 [4484211186794326891,12819142183740136373,7749631484935713763,17536572249870199676,4445302551197150119,17357757258380091871,3331497396686812071,3725526372393923547,1022567470008077070,16505247704536003124,4484211301544092593,16407993008317754219,15870108720462200625,4298670329808805700,18175949979447587630,5828711885063273275,16623320029924662843,7714186379020788657,9109375763565950315,4671322523637442234,12683340257662600362,4270464390338071628,11357032318447958196,4677186420207114692,17457203375302786548,1027073973437258813,7720873977539114854,16407146337426762508,12255619161838799296,5148938481166928705,708385535462078282,14180428145848348852,13022673670496796900,16079058624509086532,13020687954631941827,11868193672177706166,13405824403986493771,11863805498044884032,68]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w192,w3,w4,w2,w13,w216,w32],[w410,w192,w3,w4,w2,w13,w32],[w3,w486,w4,w2,w13,w32,w241],[w647,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 325 [4612218784390202372,13597568784822715595,15266943540312790092,5237937863776214595,2189001990281577611,4747160410663228388,7945441825121482286,4815437900634182623,16087506255504884062,7671781143902635475,4905233764440476839,12970400228994671680,14684906104333583436,6576534500239777092,10252068934365791756,6155939990372787638,12962928859291903307,832052658545360468,6031792541005515660,1011996804460373435,3509362797878905739,13021226705679527354,2207259448791809616,5450675739130193196,12021197596552563211,12746507135655130762,14175296125002040507,16482001133969269943,5421783322549599664,4664250419202689822,2182850739283473419,16873936731513339180,11863785320294769843,4891837]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w172,w3,w4,w2,w342,w13,w32,w241],[w3,w4,w2,w342,w13,w32,w241],[w686,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w687,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 383 [3191693461745765195,5429157472075255371,12731880980577825806,10965686615129411764,15470114063014038283,13022898168437851835,16479714145402600410,4280739590543485760,15266950541864582459,13887598028894493655,5407623637013171698,4465833463383788363,17344420853986298797,15279491076143231021,2467403097298564683,14034541018685366138,904147163225966528,4953128961358740860,14034390995451305772,4272661762045550786,12991574573185284276,14175725563749381060,10036470357009579171,15829513010902973867,11850304622448997431,11879719548168945012,16478869754832737469,13315108578777152432,1361415055999285444,2646063486414926367,12745944176960686923,16403007812671508964,5421825849174385840,12876677416974857118,13491178421935583682,2585404540340904867,4200534231839094830,14086195047518749564,13669519584055672344,12770883896711263156,3797857521099754260,1430805136557165326,16216981924239421667,215523335729]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w172,w3,w4,w128,w2,w13,w32,w241],[w172,w3,w4,w128,w13,w32,w241],[w172,w211,w3,w4,w13,w32,w241],[w172,w3,w4,w2,w538,w13,w32,w241],[w172,w3,w4,w2,w302,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 440 [5461542865824166064,4362733820895447876,815350591590283851,12732941813498465035,7763479041275530144,12262383883362446380,5457583449780909236,4465182550622118219,1029988290805844904,12316568703055144122,5416786918223425611,15745674429745652780,14576933233670964409,12957101508211754163,16420121208889790656,206896877323071664,13804709293625368396,11580376281576718523,3174006661537014751,5463080528637055199,877150846785024708,13453294678635102698,8404968030557860068,13665098012935053245,13022361404512189396,16478686751912867000,16481121541697092051,5421065437245754273,16481568574983260987,3310340013447045296,12892129026259553240,11728570672279704256,5378632369821574206,4268228600430003536,10055213655743837259,4879795192695522271,13636324065495017652,13059096683419604849,15254508539598089715,4951289835944129467,1025563139836535883,12949155221043705668,2191878990967028547,5466204073173400379,11778120545482169307,12948945602740293339,7722572434958007123,7715708157055417134,11868079990409729201,1013892516034317883,1217017596075065659,41275]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w172,w3,w4,w2,w13,w216,w32,w241],[w172,w3,w4,w2,w13,w216,w32],[w410,w172,w3,w4,w2,w13,w32],[w3,w4,w128,w2,w238,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 428 [1892861271968778880,12775390795920618315,15267055464700588820,3592706667017024284,16075688484805128643,12745655442392307171,11646615062619886278,16076244372097681937,11649156637643814627,12759280344207793649,12254545967310781203,7088567767422510241,5527522898620500896,3575216255520726798,11402545320403919839,15615259240292932145,14248777753981435387,14962855010999143921,17640650277916637353,4463572981425071354,16420069532030459822,15305398530007621485,6565309666433037899,16094480168354792637,16072296328278160496,954183561206692227,4463335374092892692,16420051593060929823,16874496604414661698,13738417764343918001,66016923277501604,11593615249387596986,918075392437955034,5208527518651125276,2209126136943927174,883844741475908876,16477057767989896362,15634744051823933697,16200624270991802848,23149065205984753,14505192319709475561,9912457194526342324,17572876624112366048,4465465213491806387,4463314118475025247,4340356295901306682,10016203680736801759,17572767200806177550,9387511]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w3,w4,w2,w238,w13,w32,w241],[w154,w3,w4,w128,w2,w13,w32,w241],[w3,w4,w351,w128,w2,w13,w32,w241],[w3,w4,w128,w2,w13,w201,w32,w241],[w606,w3,w4,w128,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 435 [815043845675782368,17717411820075014384,442442735734000685,8978147462841821470,137643434928750623,13477215996112660766,11808168009136801968,805582362045538484,17572776722004373688,17572829570475703801,12721271161789369339,16130642312793677568,470326260436844019,11253932539783364080,57363291387501744,792838817911464123,12961598294783437474,10941991147646033418,13884610481972052105,4326567306248571017,4746512602299089052,4464927613070018518,14109156110894745135,13388274570948820435,865287037044966604,4916871600426229148,4464133528191296571,3480707039022981721,14356521413097732548,4367441178327284163,12971738279739931804,5063187709721076687,8531031889889214528,12738070089617312875,5533601003203739846,3480707039021003972,8163578981015335860,13009567102966995991,8849824769335932088,11827781624819818055,5617748247608948548,14645957522079368304,17430229752410129611,5616626941605227581,7353886599577388672,894954215242254007,4268038335433542763,4717261797362365596,5333633549976706094,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w464,w3,w4,w128,w2,w13,w32,w241],[w464,w3,w4,w2,w13,w32,w241],[w211,w3,w4,w128,w2,w13,w241],[w3,w4,w385,w128,w2,w13,w32,w241],[w3,w4,w385,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 453 [14752871747458824880,10035062636254907060,11285048411418217355,8133266328343251787,12350747473891781589,18066959403336261547,12737711227048627266,13385898500486249434,13332026304840154618,4466086247721040570,2178804631468743786,13455353670403874269,15009930230958373738,12356888629002069183,13891573800952118668,13311149267939003207,5238895466986946042,15828986843744807819,13622374508353358903,16153838734854740726,3310236845531606516,12356121317391287865,13622375389218677727,8133232941423443212,12739199764281966789,16088239121818181498,2209994956921885139,5621863957743844679,341557503978692423,16767443129598675787,14685014511122430144,795730518029028107,792827805636250368,14684843794646733535,17058170612106578732,2209782848066480304,16882770029779869515,17438304927956082161,14433823466645885261,14749917958649993673,14533877738744007716,11212603642721082873,4911315702406319655,3009151194403873319,3011234863449777951,2157983649609604910,3680812242968652708,12286729851522782431,2248329952336428568,4018209467970362935,16302488293931008892,12914932000848043569,3594468510474121523,226837074557497843]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w358,w3,w4,w128,w2,w13,w32,w241],[w358,w3,w4,w2,w13,w32,w241],[w3,w4,w128,w375,w2,w13,w32,w241],[w378,w3,w4,w128,w2,w13,w32,w241],[w3,w4,w128,w2,w302,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 489 [13596945945314993088,12847428655508208172,5414390135473187000,4746528100331981643,2282265657189829053,17566768300119828340,13230338941920203805,3684691138509421609,13991010755044911554,3613317224622865449,8951943174965556155,4019395841017809971,4087213739430589323,1503941913336298270,12746070451247336247,9991251354726560434,8210972253780583393,3594503702756634851,2171264015259349683,3539321200460296931,11565446203073901102,4407478635768848546,14658138832934542444,2853959224381456972,13672289153613247246,11766581400527080248,3045598599090147035,5451408662169970866,1503958506658286370,16484508001442136616,14415457072424203440,13022937100159044427,10055213653647142004,803623476568728754,3142172699832106282,1678450860384623468,15842447099360398193,2819009157880761203,13709484080252187178,770228637247201113,14832260893481183090,5486735331434280630,3622057906432422603,1503966748475338195,5618202113364931371,12840643168027486944,4911022263880166180,2934291561299258042,156523035636146404]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w255,w3,w4,w128,w2,w13,w32,w241],[w3,w4,w128,w2,w13,w216,w241],[w3,w4,w128,w2,w13,w216],[w3,w471,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 384 [14180428147275462208,15943785274736853220,5618737768940049631,11260318640744645873,7080937943489127647,7720965143783630235,4930434007330250092,17644274562180899483,11737574413800501325,12988984816092374050,4463083498299587772,779649659570478975,3310285376425820320,5616873700550958869,5616096822295846722,32081550731244146,13362426160787766770,8133443527327480300,4327549325050965177,13464596793421638519,15812694787623111469,5858605716372323035,2442041334130007980,18071015522183279802,2281096159889105485,5616676977116160967,8213089410982834833,14631785218826203642,17572765287746428875,1121132759163620856,17299134316739094512,16070693807463625261,16072543188611365668,13598815749757861412,13362425967521762812,1047947605869198524,18015770014106518751,15781543221363978317,17484063452388243231,16081577961582463549,5616574634070507219,3809837811850600227,8308567594509749749,16162012320417461471,17789301326615797648,11592489938622367021,14523149788411143135,13308146454024453272,809252906309761800,795079447611837343,3356039185461555376,836014292709841967,792832205456516063,9358563081942966752,4064938]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w211,w3,w4,w2,w13,w688,w32,w241],[w211,w3,w4,w561,w2,w13,w32,w241],[w3,w4,w561,w2,w13,w32,w241],[w386,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 369 [5434520029503991989,12991650468487445310,4662427040709954468,813520816161439808,14649281905221091514,3335842020526443340,16481121541761317332,10036850407801244480,16477057723585938571,14173607240513139888,13971490054933791922,12685233534458897597,11578960048255447216,1129607789879806731,13310904085283783367,14463507844352751796,14576820368141625891,5899482465550640067,5619045037176307896,13020112818005543875,9380421953504981172,5319890099172990820,8836693563004431862,13891567213812868063,17348644994957230791,2158006039853505904,14033755251866340485,5421006517500687293,11375119903215180814,5425672308564802103,13022804031108854964,5160296458293586858,13495961910236365034,12818578474181282635,13315108578777152443,13034745290143611076,3809786576120361907,12876551420570285246,12889933330059944624,16302487375045698352,16234137334250185521,215523335729]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w3,w4,w2,w689,w13,w32,w241],[w211,w3,w4,w2,w302,w13,w32,w241],[w255,w211,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w577,w13,w32,w241],[w4,w2,w577,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 462 [11868315488043674411,3324748562230295475,8951549997546185528,1784406456314640579,12937517759833694782,2643977025726176056,2158151432819319994,4265947762317276053,1029956020642833171,7812437506726441441,5616732775253306220,8337212064014683123,12809323501730345514,14750036616962116201,16319273516019698724,5379351478438405296,2934291561299257922,11834135163196023012,339094038591325407,5497962777433923428,18032664371024147470,5617186003398960205,7740681067876918324,4448909138456719588,3045605843650648860,4909174428753609742,13270731561052678955,2168495376240906994,11736143306405785080,3896704308082147883,14045095828591423139,10135292123177192615,2499996632460025643,13455539326912444850,3360708050923731885,16878105680577165987,3722941048881958384,2410756474840800170,11791028851653677361,12809839407936777086,11606596689791136290,1676710852975370794,3540237957046865569,52572945]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w649,w3,w4,w2,w13,w32,w241],[w616,w3,w4,w2,w13,w32,w241],[w378,w3,w4,w375,w2,w13,w32],[w3,w4,w375,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 409 [1277644201868901137,8942117791813696636,1217057201944468913,2139573972217465626,6569444658796770267,8246793226879373802,2500589739790410040,2495523750982793650,3683406907837620538,1021105702943384337,8946614566989773610,12800034058781011378,2932488916288289555,13380697737242654898,9431231486563887538,12761427496338139683,1270892656026890873,8224432918649252394,9533543318685946401,13971486234182365410,13312901858888959158,7785435313465503981,16221485569752116011,14067616613348879907,1639616773475317446,3328421493828493676,7794356659474804273,16082410012492321247,16251987142367196740,16403321451350717235,5506999919080058401,12016365521559303363,1024220467775148396,4675597173715812972,12937496720461467875,16078757438434258484,12992308004339456068,16365562166019141859,249241105]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w3,w509,w4,w2,w13,w32,w241],[w378,w3,w690,w2,w13,w32,w241],[w378,w3,w4,w2,w691,w32,w241],[w3,w4,w2,w691,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 334 [5899482462822272587,12818564712361930940,12829494395853148384,11759092906363903776,8947320117562915339,804890939646282507,15801964835866639484,809262209158593291,13308852821353255647,12519356852926754288,3101655554593960923,13988943240633742303,5407464408037378610,13020103658047583409,5616853051528383392,4045028846590235076,1039219969055460939,5434555153205062796,13596618765789514603,12876868079919086772,16302487375076119216,14174150975147487410,13671358580341479110,12747095580392404685,1022717802359690948,16478869727292320876,5452780851226692432,5413873408212167454,12876718545628869646,16302487375045636274,4472607353340113074,4315769934188851682,7740335558540276193,13395181090316019381,1039104350294880742,13423881063276224059,13492544436]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w378,w3,w4,w560,w2,w32,w241],[w3,w4,w560,w2,w13,w32,w241],[w3,w4,w560,w2,w32,w241],[w3,w4,w618,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 397 [2182850600407600715,5425619477289741355,12830275276745520049,12732435579661918436,3509115679412195554,3594468761107751843,16365537769845662627,3182692735755006737,16265618336392303071,13021226724050803632,14551940878608435984,1431989040676679153,1711785746658095416,13020672614100091276,14042601036668670660,16227245861847031570,4259759549435851057,3679875308710858315,1492022715527929265,16234127222161847473,2167129799310906544,5899482600997523683,841065972909650110,17499349819692108619,14029744426312473901,12881619513916965146,5425619506480464418,5414657998976000369,3612814214560937139,3004658237168364587,12731908002528944827,17501682018703946932,2864890963894152493,3191727411329221260,3180418915445611307,15801964835062821090,16479273230609623218,8302588988383965744,3797856422233157963,3540151130924393650,1021829890870309138,51]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w378,w3,w4,w2,w302,w13,w32],[w378,w3,w4,w2,w13,w216,w32],[w3,w4,w2,w13,w651,w32,w241],[w3,w4,w351,w2,w538,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 337 [3946116575622651699,3725386441592729011,17780970327756716846,3713965746085955101,16081830768900261087,3947056994858482195,1639710561428845356,3676430376410818242,16222778460687180257,14641218044892753969,13599942014006510444,10024503826366476525,4085762717384225675,1593701159435296547,17524598560671869804,3324187749337208141,7787124694187234015,7796623993682990785,16081846163638501996,16365563265530671956,16109622221514609425,3311799666578686561,16797875908839006285,10130787492472372817,5617148003042103776,2193781106472694853,6116093939968313520,10018460437201311534,16155778890067098448,6981815575758507107,14631292817709517686,14141521925020847180,10655309786100026179,8206815521602107158,1148445812]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w3,w4,w2,w13,w692,w32,w241],[w693,w3,w4,w2,w13,w32,w241],[w647,w3,w4,w2,w538,w13,w32,w241],[w3,w4,w2,w303,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 305 [13525633373242605067,16864624085063938276,8956320740414894258,11665603190632189003,10047050582272002878,13106666011200535371,12949177914929492916,16450325469143452468,10108264196333783988,4271862834112776388,5238965389446824884,3768867319548490811,16577200888087925983,4891121295430159937,16689848603237944446,5533523577854713409,11332123000775691084,12737894373337723964,3189688138656408640,8134709585383573316,12876995567418809927,17786392844090019314,16084136436956388893,1459468901384140628,4391913241419457569,10104040702186008803,2383601677400553411,12935831212029522500,16374229742429226004,16375987525609730834,806]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w694,w3,w4,w2,w13,w32,w241],[w695,w4,w2,w13,w32,w241],[w3,w4,w2,w696,w13,w32,w241],[w3,w4,w697,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 287 [14066927169279769523,12818225837309180104,11911443997141585396,4446138271570547935,12937496696995756211,2188998690938228275,16437623029987764452,3883261986568581943,7724867654681486366,4304098870274995563,12819131185569839886,1039018825685054435,2157506727280320059,7052494333729169254,13164022771661870006,13478811567261641558,13241399540512078677,12962407316128708806,13640117096345740262,12950295220540038731,13022357041362219960,5466045977975645368,13165334853322685259,16553840642372823894,10118317789477594037,4484211301243649131,10033521952950074987,5238985560872946491,15824764723286367371,11375042202552908593,1684873598702844609,5320802647759674939]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w3,w4,w2,w13,w698,w32,w241],[w3,w4,w2,w302,w13,w513,w32,w241],[w3,w4,w2,w13,w513,w32,w241],[w699,w3,w2,w302,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 345 [4484211186794326891,12819139984716880821,7749631484935713763,12915879032188070780,5616915684599771366,5845095288613942213,13309184405931274467,12948814555638349235,3522855290134007347,10328308783628235294,3337771165768957525,4255675951883661539,12877681167765891925,15370209044686845638,13069082402292936954,4313106880161526331,5831516358130684757,16072236498466061115,1032325281747982433,13061528779773062642,14328134817406593922,15549539164407771384,3164670689959655622,17676063752973079531,12343116304510678200,16086505822844827682,6608429215175630660,10025123682341743470,6141597980545841330,7268585177653566427,12886688267928203809,12747084387800499942,15624884549772895933,3678661406480324818,14632032713715105387,16623695586156031542,7724637293180558881,7720237647769332588,3633397967482481806]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w3,w4,w2,w302,w13,w514,w32,w241],[w3,w4,w2,w13,w514,w32,w241],[w299,w3,w4,w2,w302,w13,w32,w241],[w299,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 392 [6508003876699515676,3110917187718850600,3947043087927455987,11755014126759623214,3617010770822500835,4909173267760397747,12840804544193209266,16191255057913667762,5457038769640222992,801836494175845134,12881109331802497803,8956300851738525170,2462215877123869771,5452238420071850796,13669239277249866590,3540238002203964340,5443527202496099089,15801964833719339915,15364630695359232843,11760788441778204914,12845442287005447347,12885840540466917619,12331158742693499602,13479047954847972111,1216995420450524978,2532044566724293153,7268578606964420915,14394273761972844996,13406714450191435969,16112995119873997597,6218905698899274516,4464153194859045811,14132822417742707660,2159662593241051825,10273519084643154174,11799780645641268722,1007165176206830207,8349440522719447787,11178544788057469207,18019352075548434083,11761918034902269501,3540237248709765759,12101777363381232033,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w301,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w302,w13,w216,w32],[w607,w4,w2,w13,w32,w241],[w3,w4,w2,w269,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 365 [14031851751130147762,12776134332993670183,13009577370695967922,12837708904421120808,13358203827295828152,17428758698555716281,15194903405470697328,13380953372050190903,2612784549065832882,17452086441456901667,4914592981839925533,2470053830418772498,12877708066340743987,16082409184245411682,17523809894802665828,2603612294289262157,3945917170970713892,1497099203653692619,2792481822794860225,16083309603449128044,11983501576423814756,17127792242029699299,4267358058851274288,5616608358329529059,15789131774908117878,4259931249355483918,12819135586670361531,4259960366003827683,17515710562411274014,3726200368715407201,6248378422683985119,6177547100942044779,14319132234511367739,16623881032302053048,2656925379421170596,11593588214731957424,4313106880160025419,13022357043780995899,5466045977975645368,4189709183647365963]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w3,w4,w269,w13,w32,w241],[w3,w4,w270,w2,w13,w32,w241],[w3,w4,w270,w13,w32,w241],[w3,w4,w2,w671,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 242 [4484211186794326891,11882382457387268581,4953507549601799787,5616971953398395723,13072660206165370102,4286964710629920998,14319413507839878462,16623881019954087607,15797461178257402787,13009578899659307835,15829512993605811656,2180064237443758899,7132121786633965050,4716640123026815795,16505247704535998962,4484211301544092593,17429969487799467627,17739454034290681677,5616898456479314786,16624311707654628423,16408121632720891472,7749687239896702547,12857331901220547452,12746395648390021606,2464389146446259124,12951705730732831667,13309342737593590712,5616907081646060344,53535831]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w255,w3,w4,w2,w13,w216,w32],[w3,w4,w2,w13,w216,w32,w219,w241],[w3,w4,w2,w13,w32,w219,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 353 [3459296360928785155,12913164579995086027,17748120316218850492,17128443784314352099,10038022963246865968,14030248716396966795,3692461201312935014,3126311909762326326,14071150055049145196,5099978306093004486,2656914748893217900,17127721766683352642,1035549432912515072,16155342054527070687,3593925954280415264,10596745524368498715,10722141336418995403,17307982024472236830,1383081945650067277,66150128838328625,16995330488471183547,13308138201091705819,10055145701401942792,3528884774827430368,16207031055706616032,15128401167055380496,1963009789020467936,17503649236174900511,14523149788410669360,13036105179841133720,2656851177403971998,13301185753970056708,4962743280054694324,6115660900869537465,12805789803549236737,7268585161672749491,626241167845955096,18353822744270712971,990141044596269074,145755568]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w4,w2,w13,w216,w32,w219,w241],[w4,w2,w13,w32,w219,w241],[w593,w4,w2,w13,w216,w32,w241],[w3,w4,w2,w13,w216,w32,w287,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 382 [11039194707074922795,1050199848534937075,10608557861394102528,1949550533705642809,12835264593926500787,3543824602109981153,3544630001993257777,2165018523696230942,3620083970254512642,10570476207222030639,1733315318198221099,1092993782861500425,17489255124223325075,1281905186118360962,17295551962681828319,16076473837649993681,1950887370926538100,5616270701357904175,1198765758418837479,17515326964462145011,5827407031331153741,15129368916919448326,13627663801131192818,15128435642521932273,10932905147792006112,5661553028070760249,3682590656588290451,12905924764542062064,1216849331969404465,748124444197663507,800295142306263488,13419217812547842227,3913402344568205586,1239514244220406987,9389427587333988579,1446518726846505762,3722240460256907572,3642049518972549851,12519367647658484522,37458533339]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_69 : List (List Nat) := [[w3,w4,w2,w13,w32,w287,w241],[w292,w3,w4,w2,w13,w216,w32,w241],[w292,w3,w4,w2,w13,w32,w241],[w317,w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_69 : LevelN true stop_T 8 stop_d_8_69 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 489 [805663894684961579,801836046756811022,13524561175835095218,3183564498034897076,13988939942099046187,14175014650025329842,13809126396405148216,4027547534797304804,17631910793479668959,17526618091122526285,15801964833702782541,17531259132387756875,5443597730108285591,5616141893248961499,1386181542663953176,12865618496921510212,15842286400356333752,17487961931487370204,9345843549359431477,3580840803837292979,13438986696919165739,1239381819211755314,3036797423472320739,1382906230927461938,1005191668601922353,4057165491833897928,2052563614529871772,17996634233418554508,17619453087006714429,13675376579347896397,4448109234256251709,12109600791694194815,9983105960751606556,3310450371897782751,17641312166007201733,4464101325162138925,12622212190422313860,11178545225875697937,18019195944897289891,4071150882989567549,8301627197093896099,17449901402323235105,5971524735378461575,1713550507916275194,11808182868042846604,5598271415761586974,2140415660220003467,9286241199244121051,16098875391031293374,17425884847385155569,1431350796649708077,6569444722012553439,2167246562777973777,3982432302317952787,3534841102869204465,968949776979011]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_70 : List (List Nat) := [[w3,w4,w2,w13,w216,w32,w219],[w3,w4,w2,w13,w32,w219],[w4,w2,w13,w216,w32,w219],[w4,w2,w13,w32,w219],[w593,w4,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_70 : LevelN true stop_T 8 stop_d_8_70 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 340 [3528884774827430368,12618506578964639968,4026487644532773088,16081805746953695967,18007978404870098642,5520490781910175536,16090407861566018761,7515931282840294067,17548361648610533147,5616517266724132941,16076486114504138664,16086159540710406641,2163486510909103748,9158985844125635807,15789058645002486803,12743800451372878000,1121924176110231048,860714255153827331,27829799127015182,16801573343916646270,3526856298298159346,16072190243834117625,4129223154580982820,5616516884472304863,12745427766309942889,3527085054980264701,16112053122486892825,3528622170178449792,9286302279928812303,16073711274607833777,11046751236083629283,15130851059562766107,5619682896564266207,10727360547027360713,16082535547554553630,11880260856270844324,2239118143792290579,85317506433748493,17956124597626574895,10966141986403121538,12961239947426234591,16014225040821992949,5617295916444683551,945608922040164186,16112276347184730608,945488876691913380,945705275705581534,2158888551904897342,4463373667499116979,16204600103253685230,2922360944660785]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_71 : List (List Nat) := [[w322,w3,w4,w2,w13,w216,w32],[w3,w4,w385,w2,w13,w216,w32],[w3,w4,w2,w13,w216,w32,w287],[w292,w3,w4,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_71 : LevelN true stop_T 8 stop_d_8_71 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 426 [10719914688018247728,15730493934642346316,1216887671952896227,16149028741386875360,16794742687838428977,1022846109515861817,16069741448785798367,16155277251558903588,13493311335076917298,13033190499541856482,15910643528820076594,9893831585712780257,14108424008633295331,16335897026043792436,9286197161205382673,5616602473510997562,13033192698565222788,2175768727666171444,14799355162591965665,2159652422751154865,3313979798345087183,10727323040937522042,2990153733112011657,731546902267296127,1953614159335345656,12958577918880403243,3913394072779092674,11874526755662474028,13492215709124271307,17526688085180283409,10949155269532928845,17447847516295017695,1259686222081030807,17993251680043971807,11691800096659319629,12805621463164776890,12888080244794936829,16126068587617818616,12875876680450559412,1025891304749711804,16955476539287527388,14519441706178295007,9162770099240177149,1004780719882942648,12616550414434376616,1359891233165395163,16076505567012319513,17517625589558786180,3311503107351710541,3106318445698558766,17488506555919831471,11178544717479258125,16073133700886552540,5616951142772847091,5618380462192706316,3536319656476222035,2392297017840151]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_72 : List (List Nat) := [[w386,w3,w4,w2,w13,w216,w32],[w3,w4,w2,w303,w13,w216,w32],[w3,w4,w2,w13,w216,w32,w468],[w317,w3,w4,w2,w13,w216,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_72 : LevelN true stop_T 8 stop_d_8_72 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 426 [16369544446370329347,3801966400601010177,16087389585704533171,2513936914644349892,3167752316119827679,10974695271124609038,16347835895467560435,14063390603089715891,5616801403572985394,1288907046327886604,11028737911808007699,283478246513053227,217136289095110131,4504970937703338291,3310781527813428447,3801966334017678158,16361933762297902027,16084541056471942179,8885025032792914116,1383207919509512419,16442136702096450275,7328119338503447345,1590784615556310046,4631440124329039071,12878541072677998144,2157605834694439605,14180512182920483079,15798051676294007620,3334692182598693348,3763818376431584479,4702905962114331460,4938240461852084,12758722633126113761,2067517593531194556,3538109529430012895,12793399108082656270,6569445533674746557,1446801167709824758,5616334681509421791,5136094863947592184,1250640992095055351,1852178683827261764,10037944337575097311,4843467777733783857,1985790552060980]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_73 : List (List Nat) := [[w220,w3,w4,w2,w13,w216,w32],[w3,w479,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_73 : LevelN true stop_T 8 stop_d_8_73 := levelStep_fast (nl := 864) (nx := stop_x_7) (decHints stop_P 135 [3459296455418065667,13597269713364988875,16423587693438377532,16375986360898309617,1021018260217585474,3577229427919962598,12912915374829397022,2176896813450256178,16443818931259657716,16099250189895418673,316060724961395057,3366841410079874910,15339047038103761643,14514069129353677057,9763720289333985430,1504]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)) ++ ((stop_d_8_13 ++ stop_d_8_14) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))))) ++ ((((stop_d_8_18 ++ stop_d_8_19) ++ (stop_d_8_20 ++ stop_d_8_21)) ++ ((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ (stop_d_8_25 ++ stop_d_8_26)))) ++ (((stop_d_8_27 ++ stop_d_8_28) ++ (stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31))) ++ ((stop_d_8_32 ++ stop_d_8_33) ++ (stop_d_8_34 ++ (stop_d_8_35 ++ stop_d_8_36)))))) ++ (((((stop_d_8_37 ++ stop_d_8_38) ++ (stop_d_8_39 ++ stop_d_8_40)) ++ ((stop_d_8_41 ++ stop_d_8_42) ++ (stop_d_8_43 ++ (stop_d_8_44 ++ stop_d_8_45)))) ++ (((stop_d_8_46 ++ stop_d_8_47) ++ (stop_d_8_48 ++ stop_d_8_49)) ++ ((stop_d_8_50 ++ stop_d_8_51) ++ (stop_d_8_52 ++ (stop_d_8_53 ++ stop_d_8_54))))) ++ ((((stop_d_8_55 ++ stop_d_8_56) ++ (stop_d_8_57 ++ stop_d_8_58)) ++ ((stop_d_8_59 ++ stop_d_8_60) ++ (stop_d_8_61 ++ (stop_d_8_62 ++ stop_d_8_63)))) ++ (((stop_d_8_64 ++ stop_d_8_65) ++ (stop_d_8_66 ++ (stop_d_8_67 ++ stop_d_8_68))) ++ ((stop_d_8_69 ++ stop_d_8_70) ++ (stop_d_8_71 ++ (stop_d_8_72 ++ stop_d_8_73)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)) (LevelN_append (LevelN_append stop_l_8_13 stop_l_8_14) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_18 stop_l_8_19) (LevelN_append stop_l_8_20 stop_l_8_21)) (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 (LevelN_append stop_l_8_25 stop_l_8_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_27 stop_l_8_28) (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31))) (LevelN_append (LevelN_append stop_l_8_32 stop_l_8_33) (LevelN_append stop_l_8_34 (LevelN_append stop_l_8_35 stop_l_8_36)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_37 stop_l_8_38) (LevelN_append stop_l_8_39 stop_l_8_40)) (LevelN_append (LevelN_append stop_l_8_41 stop_l_8_42) (LevelN_append stop_l_8_43 (LevelN_append stop_l_8_44 stop_l_8_45)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_46 stop_l_8_47) (LevelN_append stop_l_8_48 stop_l_8_49)) (LevelN_append (LevelN_append stop_l_8_50 stop_l_8_51) (LevelN_append stop_l_8_52 (LevelN_append stop_l_8_53 stop_l_8_54))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_55 stop_l_8_56) (LevelN_append stop_l_8_57 stop_l_8_58)) (LevelN_append (LevelN_append stop_l_8_59 stop_l_8_60) (LevelN_append stop_l_8_61 (LevelN_append stop_l_8_62 stop_l_8_63)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_64 stop_l_8_65) (LevelN_append stop_l_8_66 (LevelN_append stop_l_8_67 stop_l_8_68))) (LevelN_append (LevelN_append stop_l_8_69 stop_l_8_70) (LevelN_append stop_l_8_71 (LevelN_append stop_l_8_72 stop_l_8_73)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 318 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w28,w3,w2,w13,w32,w241],[w3,w4,w2,w23,w13,w32,w241],[w10,w3,w4,w2,w13,w32,w241],[w29,w4,w2,w13,w32,w241],[w3,w4,w2,w13,w232,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 318) (nx := stop_x_8) (decHints stop_P 317 [15798201412438724236,18008691148343414396,16353112019784395731,17056609339440967903,17057028656316805873,13713385806041312179,12820545748995470059,14391190730724328167,16985249709497251768,9172975600871110384,16114812811638779915,13059119848833200976,626047560088614067,12516832054091926411,7851181748634209243,10879019402787157413,10122821458320489392,17856507245957450875,10156654047425443269,14407218276344041951,5400024554863843320,17648408681898512059,16697636276733393892,9200000511116008178,9272912251095922014,17345227896760885003,16075868824917049532,1007095133209365905,16697780813862714228,2950899778067331065,9185089033883093871,13749273074448939255,11105305630284150771,13491639595773687792,16697636265752738747,14391186328335659954,16697315214914734008,16085603269891045045,963728667444493473,2292578488285223152,1005116012417978043,12950298364900752381,15797461166981178296,12817086395007974203,3]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w314,w3,w4,w2,w13,w32,w241],[w314,w4,w2,w13,w32,w241],[w3,w4,w2,w13,w63,w241],[w64,w3,w4,w2,w13,w32,w241],[w64,w3,w4,w2,w13,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 318) (nx := stop_x_8) (decHints stop_P 361 [14391190785284062139,6870179353033422776,8021170100466814556,15807176257339165453,8362612426632682933,9579415588015120059,16984115345248685755,3887147123298205940,13451990342718501343,16698135617612935659,13059127962744290130,1652943113162297171,12745252210423755039,2026043349447031635,17775773828528407151,11022198627291069320,69147121994295029,13237967243440823797,16103530293234153398,17849656168523675456,4303461784060916749,7998656886347026235,2160759228453594356,2250591397525535501,17569069006218047713,16983091018703380224,12817155182972239024,13480101529880606902,14684864594391780126,7862710306639629179,14623521223675428491,10038857107205201547,14667321892008676206,16183105681042043004,13513895360320296688,986562074540703883,10031201834238852528,8894269784394206139,14662329277656845195,10078244480786489102,16276005883411479983,16108001606153208560,5777941778676626145,2200863790266813323,8920274663320186927,640037847010626427,2160287319256064479,16127032931297456318,13239659025662720177,14662449125721513468,17158142491439627131,17307068514529566549,213128363029683970,5]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w3,w4,w2,w13,w32,w313],[w462,w3,w4,w2,w13,w32,w241],[w462,w3,w4,w2,w13,w32],[w3,w251,w2,w13,w32,w241],[w3,w4,w20,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 318) (nx := stop_x_8) (decHints stop_P 332 [13533863250465115835,17428700192449485598,16093027176864409523,13254620371285308913,17504846340664717805,8897842357846384413,8970303473685597324,13429517424360413171,4274960470546259454,626190692360592881,13536619658007671435,13528166680721743822,6808298173608998125,6913552624224271323,17128209572914438021,207125244645748210,17128318443277446579,17654918879971826434,16104922806405259309,3313245109093005570,207113003601989568,8880741927557589950,84994343680794414,11457193933232332629,3312335699881045493,6554916962517810257,17056362519041044347,4548063188186177010,2196894798591418235,16077425001115684492,2218991683586209298,10461289498824676063,4284598601018973899,13048632351426035403,13497499167915103222,6863335155096687327,17670782893496466127,16126578782428059064,18383119643429527265,7749801020429963999,3417056699394895740,16099026419185481405,15201541924127682912,16410324440127201503,2512944880366323696,16108141715181940208,3311309968039080482,2512968056132738898,16408903584494792182,2512887843200632816,18168329803134523866,13772816368244236137,16293806861691632083,16078406828234109872,643890]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w3,w4,w2,w13,w170,w32,w241],[w192,w3,w4,w2,w13,w32,w241],[w172,w3,w4,w2,w13,w32,w241],[w3,w4,w128,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 318) (nx := stop_x_8) (decHints stop_P 387 [4484211186794326891,12746237751011292085,7754728185848878011,10104806783866256158,4497842840243239995,4484320987851056826,12991569006908170463,4285731276804737812,13200858709997861771,5232922954730552755,16092403512280103930,13241633744217160242,14101818008985453491,4484202103156488135,16409765601612610443,3311187778393193905,1039019481897295811,4259960625295503845,16406867131183819582,17604345402778398194,9177838075624550679,6096175430289527738,13084351868176370619,14319411313045391035,1589197131547206583,3312596231449648971,13435414117406138196,17493872399927325885,5545256967476725261,13307920471014502581,7862717417325563731,2160144395005664757,14318269986959754591,16099026419453916850,13449633903661202528,16072849429144480934,13421535667036601906,2158555404445203412,15255028167209777697,3311194917173064635,13620343202757402596,13475030353414441931,16121193075152343775,7998550171458732177,17503437245224375803,17482699914381226202,8133374257654341933,13316220288112572614,14684864594049890028,3310401572700582111,16085544149891342149,13281923945444128338,13055366128661678584,18181840779251398431,16114492964740257069,3312752530532726066,16654091505182346148,17321652439110462961,17708025692617645937,780875309]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w211,w3,w4,w2,w13,w32,w241],[w3,w4,w375,w2,w13,w32,w241],[w378,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w538,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 318) (nx := stop_x_8) (decHints stop_P 403 [675341233919409072,14667321892008676283,6209895023279770492,10081860145357998907,13023770670255357087,17081586849180475309,14334969709806489291,16081944456184399247,13087320325614079953,14684864596298036972,13556643784706550970,14553588091736233972,2160202927170006667,18062357965952469909,1287866951439988269,7124601924618467015,9168126781673365420,5699007488822127245,17428664604739302026,12161627485065375152,7794477977670503052,17780612105912891082,3958020593683231005,7124434796034728671,16080299879835033406,1630262414014267234,8277403753169256353,15787137540163707248,17632281793409010462,5899553317980933029,3976100921460967629,1676147524800052348,4272604526364881631,9740713641818664433,3310861832644116299,17780982844351306647,13020105805644223773,14482361515244564660,17428682196923380235,5434766267539189169,16099267820803533676,3197234043032878417,2647926224907974719,2410250092693936971,13507103624781364657,1066095330459431405,8277417862586446832,4268046788192549644,207692448830135797,12975679150938256335,14751484198555992812,14636289255466527928,15505313991604887499,8277420895409087199,4268271351155915263,13203696279838307519,13248259073909174760,14932656206017621837,4297982201715]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w391,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w302,w13,w32,w241],[w255,w3,w4,w2,w13,w32,w241],[w3,w4,w2,w13,w216,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 318) (nx := stop_x_8) (decHints stop_P 374 [4267211178217552699,10104893925790300958,4286438160085076876,10040825881858457358,15797460972107152158,1066047702388891451,6126354043686834256,13596904608573994320,10024514755299974652,10021936196619202846,13047454916403956539,7809556174569990323,13500893754703163243,14942485323717540287,11321471512266126270,3310970028888684277,7817241166611245872,3312334547853631372,13408024693645802648,7740679924401746867,9430346502045096812,3311227843056191482,15289144263073521524,3376475061910266591,12937475514044364735,4286780047853018920,15838031462838154162,661454355047332638,4268141667858193979,8970109684757007500,4262989037857349179,1070529798139469598,10583243118529416763,1039019481905741237,13055613430535533029,13037272100726092262,13502600119617446838,17576902548011594221,9286365029917747501,16069282224435948720,203188770062735521,17983682397888241595,2158275050455412971,15784471151208467373,580391423493463854,13312782196135394507,12819699528706602956,16073659317243198653,16125470498227174978,13780894875164474770,8277575564363823286,12778668960785821105,15789210429942849299,15819853762139110591,153432805310091]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w3,w4,w2,w13,w216,w32],[w410,w3,w4,w2,w13,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 318) (nx := stop_x_8) (decHints stop_P 94 [16069103713278479307,17987903636069354113,16069918651749247773,3311169230416507298,17939705245851316298,580391423436598923,16767161655520906187,4818592313986984945,11109809234210598399,2200912413975028447,18276416297270747871,15842409887700871725,13311999195159175903,10876209367977163964,16069883468786439664,16275778754169402305,16077441277959269558,10017463496297149234,94]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w13,w32,w241]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (decHints stop_P 58 [5745418827738328716,5760943629239778237,8574360609023900606,14663523564460694459,5732197899751977704,13310774811696272624,14930556180980795128,13671382416667228342,12671875658919417597,2227]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17341869026630939135
def wit : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 48) (p2 := 49) (p3 := 57) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129102__k13

theorem PEqualNP.Outside.V_meta_129102__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341869026630939135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17341869026630939135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129102__k13.upper, PEqualNP.Outside.V_meta_129102__k13.lower⟩
